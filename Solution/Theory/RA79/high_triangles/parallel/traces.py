class Selection:
    """Retain only the clauses used in the proof."""
    def __init__(self, indices):
        self.count = 0
        self.indices = set(indices)
        self.kept = {}

    def append(self, row):
        if self.count in self.indices:
            self.kept[self.count] = row
        self.count += 1
