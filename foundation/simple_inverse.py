"""Rank, discriminant and Smith multiplicities of the inverse for simple types.

For height differences all of order D*s the order j in the exported list
stands for the Smith exponent s*j. No enumeration of the sheets is needed.
The special socle count is optional since the number of character monomials
can grow quickly even in small rank.
"""

import csv
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
from math import factorial, prod
from pathlib import Path


@dataclass(frozen=True)
class Inverse:
    name: str
    degree: int
    weights: tuple
    modulus: int
    variables: tuple

    @property
    def mu(self):
        return len(self.weights)

    @property
    def target(self):
        return -sum(e for _, e in self.variables) % self.modulus

    @property
    def normalized_rank(self):
        return (
            factorial(self.mu) * self.degree**self.mu // prod(self.degree - i for i in self.weights)
        )

    @property
    def rank(self):
        return (
            factorial(self.mu)
            * self.degree**self.mu
            // (self.modulus * prod(b for b, _ in self.variables))
        )

    @property
    def top(self):
        """Top weight before taking invariants under the last cyclic group."""
        return self.degree * self.mu * (self.mu + 1) // 2 - sum(b for b, _ in self.variables)

    @property
    def discriminant_power(self):
        return self.rank * self.top // (self.degree * self.mu * (self.mu - 1))

    @property
    def average_coefficient(self):
        """Multiply by the sum of the gap orders at a given height label."""
        return Fraction(max(self.weights), self.degree * (self.mu - 1))

    @cached_property
    def character_table(self):
        """Row j counts each character in weight j in the complete intersection."""
        L, m = self.top, self.modulus
        count = [[0] * m for _ in range(L + 1)]
        count[0][0] = 1
        for b, a in self.variables:
            for j in range(b, L + 1):
                source = count[j - b]
                count[j] = [v + source[(h - a) % m] for h, v in enumerate(count[j])]
        for i in range(1, self.mu + 1):
            d = i * self.degree
            for j in range(L, d - 1, -1):
                count[j] = [v - u for v, u in zip(count[j], count[j - d], strict=True)]
        return tuple(tuple(row) for row in count)

    @property
    def multiplicities(self):
        return {i: row[0] for i, row in enumerate(self.character_table) if row[0]}

    @property
    def least_weight(self):
        return next(j for j, c in enumerate(self.character_table) if c[self.target])

    def dual_monomials(self):
        """Yield multisets of reduced variable indices from the minimal dual list."""
        m, target = self.modulus, self.target

        def extend(start, character, sums, monomial):
            if character == target:
                yield monomial
                return
            for i in range(start, self.mu):
                a = self.variables[i][1]
                if -a % m in sums:
                    continue
                new_sums = sums | {(h + a) % m for h in sums}
                yield from extend(i, (character + a) % m, new_sums, (*monomial, i))

        yield from extend(0, 0, {0}, ())


def profile(name):
    """Return grading and cyclic action after removing the reflections."""
    name = name.upper()
    if len(name) < 2 or not name[1:].isdigit():
        raise ValueError("Use an ADE type such as D5.")
    letter, n = name[0], int(name[1:])
    if letter == "A" and n >= 2:
        D = n + 1
        if n == 2:
            return Inverse(name, 3, (0, 1), 1, ((3, 0), (6, 0)))
        if n == 3:
            return Inverse(name, 4, (0, 1, 2), 2, ((4, 0), (6, 1), (2, 1)))
        return Inverse(name, D, tuple(range(n)), D, tuple((D - i, i) for i in range(n)))
    if letter == "D" and n >= 4:
        if n == 4:
            return Inverse(name, 3, (0, 1, 1, 2), 3, ((3, 0), (1, 1), (4, 1), (6, 0)))
        D = 2 * n - 2
        weights = tuple(sorted([2 * i for i in range(n - 1)] + [n - 2]))
        return Inverse(
            name,
            D,
            weights,
            n - 1,
            tuple((D - 2 * i, -i % (n - 1)) for i in range(n - 1)) + ((2 * n, 1),),
        )
    if letter == "E" and n in (6, 7, 8):
        D, w = {
            6: (12, (0, 3, 4, 6, 7, 10)),
            7: (9, (0, 2, 3, 4, 5, 6, 8)),
            8: (15, (0, 3, 5, 6, 8, 9, 11, 14)),
        }[n]
        return Inverse(name, D, w, D, tuple((D - j, j) for j in w))
    raise ValueError("Use A_n from 2, D_n from 4, or E6, E7, E8.")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("types", nargs="*", metavar="TYPE")
    cli.add_argument("--csv", type=Path, help="export the full nonzero Smith multiplicities")
    cli.add_argument("--socle", action="store_true", help="enumerate minimal character monomials")
    args = cli.parse_args()
    rows = []
    for name in args.types or ("A3", "A4", "D4", "D5", "E6", "E7", "E8"):
        data = profile(name)
        print(
            data.name,
            "degree",
            data.degree,
            "normalized rank",
            data.normalized_rank,
            "inverse rank",
            data.rank,
            "discriminant power",
            data.discriminant_power,
            "coefficient for one label",
            data.average_coefficient,
        )
        if args.socle:
            print("socle dimension", sum(1 for _ in data.dual_monomials()))
        if args.csv:
            rows.extend((data.name, data.degree, j, v) for j, v in data.multiplicities.items())
    if args.csv:
        with args.csv.open("w", newline="", encoding="utf-8") as stream:
            out = csv.writer(stream)
            out.writerow(("type", "D", "weight", "Smith multiplicity"))
            out.writerows(rows)


if __name__ == "__main__":
    main()
