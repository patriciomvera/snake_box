import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2458785 : Store4 := (node (node (node (node (node (lf 548883) (lf 11879702699) (lf 663629) (lf 3162371)) (node (lf 5838675991) (lf 3825639465) (lf 52232909905947) (lf 3424567)) (node (lf 6375596059) (lf 1564735) (lf 6913024067) (lf 3252619)) (node (lf 6912532515) (lf 6912925767) (lf 69826438291535) (lf 139650460008506))) (node (node (lf 1679533) (lf 11879694504) (lf 14698602707) (lf 3178765)) (node (lf 119307817394313) (lf 94902964506261946789871642) (lf 990912328639266970) (lf 3424585)) (node (lf 2214846489) (lf 105015844126878) (lf 1062977070777794724) (lf 3539325)) (node (lf 128104447385737) (lf 180325276221448) (lf 1728691) (lf 125358956118106))) (node (node (lf 10134659219) (lf 1482805) (lf 121510330671253) (lf 3293461)) (node (lf 120409073885339) (lf 855787295844221082) (lf 6376087631) (lf 3539287)) (node (lf 11476967587) (lf 6644359235) (lf 136904835916005) (lf 1245208)) (node (lf 12550791339) (lf 7315497035) (lf 1153058409375531192) (lf 2080894))) (node (node (lf 10182836931263069331474) (lf 1396149973103820838) (lf 118211661586583) (lf 3211559)) (node (lf 10537361557) (lf 8389107765) (lf 140202699612319) (lf 3359079)) (node (lf 125905424130211) (lf 6778626117) (lf 15839346858) (lf 117659824472116)) (node (lf 15906250925) (lf 6376005711) (lf 210015244632158) (lf 15906250925)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 6107603027) (lf 3227907)) (node (lf 118207768879251) (lf 66524279119913) (lf 1558295504352788506) (lf 3359035)) (node (lf 10805829787) (lf 8523341883) (lf 1603340847750594628) (lf 3449251)) (node (lf 127005338443943) (lf 118211393151171) (lf 17114718439) (lf 126458065109076))) (node (node (lf 148439304618014) (lf 3557187619) (lf 14698569875) (lf 3293453)) (node (lf 7969822190145161576584) (lf 11584825526706189451290) (lf 121510733455517) (lf 3260747)) (node (lf 270361) (lf 4228358201) (lf 61029808136231) (lf 3441023)) (node (lf 8560081976655523119240) (lf 113813212455107) (lf 25233924152) (lf 138553095848026))) (node (node (lf 10403111059) (lf 11363464594523139899412) (lf 990909030104334484) (lf 3277079)) (node (lf 120409073868947) (lf 1548349) (lf 8523604055) (lf 3490139)) (node (lf 12013887651) (lf 13624713411) (lf 136355080093924) (lf 98967321215016)) (node (lf 3288703019) (lf 13758980293) (lf 25502392380) (lf 3288703019))) (node (node (lf 117108257235091) (lf 1396149972701069334) (lf 972895731106496662) (lf 3162411)) (node (lf 12684894365) (lf 103916399665325) (lf 1004422578034032798) (lf 3539303)) (node (lf 99517413531813) (lf 125907840311491) (lf 68726792429613) (lf 1474612)) (node (lf 8707709976289488486564) (lf 7449731143) (lf 141304358887647) (lf 8707709976289488486564)))) (node (node (node (lf 145138219417609) (lf 16040452263) (lf 5839151171) (lf 3350935)) (node (lf 117658348609682) (lf 136901614280873) (lf 122610379350171) (lf 3350935)) (node (lf 10671579287) (lf 8523341871) (lf 130307766132933) (lf 3187075)) (node (lf 126455515504802) (lf 117661570228418) (lf 17114718383) (lf 139652204838996))) (node (node (lf 13825851550) (lf 3959840803) (lf 186922681647172) (lf 3244303)) (node (lf 50031738740763) (lf 103916399648939) (lf 139103053717661) (lf 3473749)) (node (lf 1335331) (lf 4094107681) (lf 1612349146650951718) (lf 92369177608216)) (node (lf 1400875) (lf 14698520779) (lf 141303956185305) (lf 136354743648356))) (node (node (lf 14161240211) (lf 103916265447573) (lf 1540282755446358038) (lf 3522841)) (node (lf 981886983952621714) (lf 8389107771) (lf 69825364451415) (lf 3440993)) (node (lf 55528894275619) (lf 14161633475) (lf 136355080077480) (lf 125355600674856)) (node (lf 4094009381) (lf 15906513101) (lf 141304224653501) (lf 4094009381))) (node (node (lf 99516339658901) (lf 3825639449) (lf 119311441764505) (lf 3260721)) (node (lf 14832607389) (lf 139100906021021) (lf 6376005665) (lf 3309935)) (node (lf 810742502202319010) (lf 125358017388738) (lf 15906676941) (lf 116560715481146)) (node (lf 4228259887) (lf 16040714443) (lf 140754603065566) (lf 4228259887)))) (node (node (node (lf 630829) (lf 3288703017) (lf 14430150867) (lf 3514795)) (node (lf 10330428900450345598984) (lf 136351858458792) (lf 122610245001371) (lf 3522881)) (node (lf 14966579351) (lf 69823216705567) (lf 129757943210180) (lf 3416479)) (node (lf 10920724719606218145800) (lf 5436399685) (lf 811091) (lf 1753174))) (node (node (lf 3422724115) (lf 12148170899) (lf 119311307530389) (lf 3178773)) (node (lf 102815008792731) (lf 105015911276699) (lf 1135028616763637916) (lf 3408215)) (node (lf 3422871587) (lf 1597507) (lf 130857454854310) (lf 117657945423896)) (node (lf 11611234467) (lf 14698504387) (lf 140754200363224) (lf 138553901154406))) (node (node (lf 46732801122323) (lf 846777897163571348) (lf 119311441748167) (lf 3277083)) (node (lf 4093878299) (lf 68723570860077) (lf 122610245099727) (lf 3375461)) (node (lf 55528894341157) (lf 6778560579) (lf 16040681643) (lf 138549740404776)) (node (lf 11611234469) (lf 8707854109071898132676) (lf 140754468700348) (lf 11611234469))) (node (node (lf 810733705035423890) (lf 991289) (lf 119311374647448) (lf 3506485)) (node (lf 2214846487) (lf 1135011022429913260) (lf 23622975520) (lf 3391859)) (node (lf 1368103) (lf 1630279) (lf 139104127590605) (lf 126456320278586)) (node (lf 7449468971) (lf 8781650092566125297862) (lf 141304359002361) (lf 7449468971))))) (node (node (node (node (lf 141841429446674) (lf 11879702695) (lf 1712332) (lf 3187075)) (node (lf 5838659603) (lf 3825639449) (lf 1558297154224275530) (lf 3473719)) (node (lf 4228112407) (lf 516155) (lf 6913024035) (lf 3375481)) (node (lf 6912598055) (lf 47834057990211) (lf 69826438291503) (lf 117661971955796))) (node (node (lf 13691617436) (lf 1466419) (lf 14430134467) (lf 3195149)) (node (lf 7969714099905612644488) (lf 11584834534455804051498) (lf 999919527894007962) (lf 3457353)) (node (lf 270367) (lf 139650796044462) (lf 1892455) (lf 3359103)) (node (lf 128105521160329) (lf 1663051) (lf 1720498) (lf 126458467762266))) (node (node (lf 10403094675) (lf 11363464596172608782372) (lf 990910679573217476) (lf 3162391)) (node (lf 102815008776339) (lf 855787295844155546) (lf 8523604059) (lf 3359067)) (node (lf 12013838499) (lf 6644392003) (lf 128108608659625) (lf 136349643374616)) (node (lf 12550758563) (lf 5436448837) (lf 2072701) (lf 138555109113976))) (node (node (lf 10182981046451145187346) (lf 1396149973103820822) (lf 122609976533143) (lf 3309863)) (node (lf 12684861595) (lf 8389107757) (lf 140202699579599) (lf 3408231)) (node (lf 99517413499043) (lf 6778691653) (lf 15973564586) (lf 119858847760436)) (node (lf 12684992677) (lf 7449747535) (lf 210015244632126) (lf 12684992677)))) (node (node (node (lf 13020446866) (lf 12819226795) (lf 5704933443) (lf 3260675)) (node (lf 118208171548823) (lf 3825541145) (lf 12765570287405265141786) (lf 3391803)) (node (lf 10805829783) (lf 516143) (lf 1603340847750594596) (lf 3473785)) (node (lf 127005338427555) (lf 127007486173379) (lf 16040911055) (lf 1736788))) (node (node (lf 1433759) (lf 483379) (lf 8043744303020015894674) (lf 3326221)) (node (lf 7969822190145161560200) (lf 11584834533905444192282) (lf 139103053766861) (lf 3375445)) (node (lf 10805821596) (lf 4228358177) (lf 1612349146651181126) (lf 3473791)) (node (lf 8560118005452542083208) (lf 13893214411) (lf 25233924152) (lf 139652607492186))) (node (node (lf 12013723795) (lf 101716973740197) (lf 990910679573102740) (lf 3375385)) (node (lf 837756402579759250) (lf 4094124085) (lf 6376054815) (lf 3318163)) (node (lf 801734203301724323) (lf 14161584323) (lf 1117020816129425576) (lf 116559507521576)) (node (lf 3020251173) (lf 14832738507) (lf 208915598770236) (lf 3020251173))) (node (node (lf 99516339626131) (lf 1515577) (lf 999917878962077846) (lf 3244331)) (node (lf 14832378013) (lf 103916399665309) (lf 1144036915530088606) (lf 3309933)) (node (lf 125905692598437) (lf 125908377182403) (lf 1639370194458083372) (lf 136351522422836)) (node (lf 1433647) (lf 7449862223) (lf 141304358887615) (lf 1433647)))) (node (node (node (lf 1245321) (lf 16040583343) (lf 5839151123) (lf 3416479)) (node (lf 1253401) (lf 136901614280857) (lf 121510733439179) (lf 3375425)) (node (lf 12819095707) (lf 8523341855) (lf 130307766132901) (lf 3219847)) (node (lf 1384489) (lf 126457663250626) (lf 140203773452495) (lf 119861129461846))) (node (node (lf 1204243) (lf 3959840787) (lf 186922681647124) (lf 3260687)) (node (lf 50031738707987) (lf 103916399648923) (lf 1135028616763703500) (lf 3490133)) (node (lf 2617548835) (lf 1441185969646010416) (lf 131407277777095) (lf 98966247473176)) (node (lf 1342097980676988962) (lf 120410416439491) (lf 141303956185273) (lf 138553766936676))) (node (node (lf 7748434236364146507923) (lf 101716973625493) (lf 1540278906820018198) (lf 3162395)) (node (lf 1286173) (lf 33539064504365) (lf 69825364451407) (lf 3490145)) (node (lf 29140078370853) (lf 945866985711370435) (lf 16040960203) (lf 126455112319016)) (node (lf 7315234853) (lf 14832738501) (lf 141304224522429) (lf 7315234853))) (node (node (lf 117108525703317) (lf 8120639541) (lf 136903762043033) (lf 3375413)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 23623090256) (lf 3342703)) (node (lf 1026915284316102818) (lf 125358554259650) (lf 15906676909) (lf 117660227125306)) (node (lf 7449485359) (lf 14966972615) (lf 140754603065534) (lf 7449485359)))) (node (node (node (lf 147339658756124) (lf 1369121227842879528) (lf 14698586323) (lf 3547567)) (node (lf 101715094462613) (lf 136351858458776) (lf 999920078253867210) (lf 3547567)) (node (lf 14966841503) (lf 8523341855) (lf 129757943210148) (lf 3441021)) (node (lf 128104447402149) (lf 180325276237892) (lf 811059) (lf 136353804124246))) (node (node (lf 5570207763) (lf 12550824099) (lf 121510330785941) (lf 3195157)) (node (lf 120407194837147) (lf 105015911211163) (lf 1135028616360984732) (lf 3424599)) (node (lf 6644097059) (lf 4765294659) (lf 127558852591782) (lf 119856968712216)) (node (lf 12550774955) (lf 981897982156300482) (lf 140754200363192) (lf 139653412798566))) (node (node (lf 29139004497941) (lf 828761849185206420) (lf 122610110881991) (lf 3178789)) (node (lf 2214830101) (lf 68723570860061) (lf 140202699612375) (lf 3391845)) (node (lf 10773132750418941878306) (lf 46734412128323) (lf 15973843146) (lf 139649252048936)) (node (lf 12684992683) (lf 1695823) (lf 139104060407996) (lf 12684992683))) (node (node (lf 954848893111279762) (lf 3825541145) (lf 136354006220952) (lf 3522869)) (node (lf 4228128799) (lf 1135011022429913244) (lf 6913040483) (lf 3424627)) (node (lf 2751782947) (lf 5839052867) (lf 139104127590573) (lf 1523770)) (node (lf 4228243495) (lf 1712209) (lf 17249059068) (lf 4228243495))))) (node (node (node (node (lf 1335443) (lf 12819243183) (lf 1728595) (lf 3195139)) (node (lf 5838725143) (lf 8120639541) (lf 1558297154224275482) (lf 3506487)) (node (lf 6375596055) (lf 4228341807) (lf 13060754226330580041762) (lf 3408249)) (node (lf 10847144907794660253730) (lf 56630687883331) (lf 1648378493358686254) (lf 119860995244116))) (node (node (lf 385055) (lf 434227) (lf 14430134419) (lf 3244301)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 121510733455565) (lf 3195211)) (node (lf 2214830105) (lf 139650796044446) (lf 61029808365639) (lf 3383707)) (node (lf 6789194545579406164104) (lf 1486230763086635074) (lf 2039929) (lf 1785946))) (node (node (lf 12013707411) (lf 11363464596172608782356) (lf 990910679573217428) (lf 3211543)) (node (lf 120407194820755) (lf 846779546229620890) (lf 6376087583) (lf 3391835)) (node (lf 11476983971) (lf 97322144410151951708749891) (lf 136904835915945) (lf 138548666662936)) (node (lf 837765199746654370) (lf 7315529805) (lf 25502392428) (lf 139654620758136))) (node (node (lf 86321931657363) (lf 1396146674166186006) (lf 999917878962176198) (lf 3424553)) (node (lf 14832345243) (lf 68723570810925) (lf 140202699579551) (lf 3424615)) (node (lf 125905692565667) (lf 55531042086981) (lf 1941613) (lf 125356405981236)) (node (lf 15906218149) (lf 5302214727) (lf 210015244501054) (lf 15906218149)))) (node (node (node (lf 1122313) (lf 16040452267) (lf 5704933395) (lf 3285391)) (node (lf 86871620378770) (lf 8120639513) (lf 122610379350227) (lf 3440955)) (node (lf 12819112095) (lf 516127) (lf 1603336999258325028) (lf 3506553)) (node (lf 95668787273890) (lf 127008023044291) (lf 16040911023) (lf 136353669906516))) (node (node (lf 1695903) (lf 417827) (lf 1744981) (lf 3162383)) (node (lf 1269787) (lf 105016045559987) (lf 139103053766813) (lf 3391829)) (node (lf 10805821592) (lf 4228325409) (lf 1612349146651181094) (lf 3506559)) (node (lf 8560118009301034123400) (lf 120410282221763) (lf 25233924152) (lf 126459138850916))) (node (node (lf 14161207443) (lf 101716973740181) (lf 1761367) (lf 3424537)) (node (lf 981871590655615122) (lf 4094124077) (lf 8523604047) (lf 3375457)) (node (lf 1351717) (lf 13624729795) (lf 128108541542568) (lf 117659019165736)) (node (lf 3288703013) (lf 15906480331) (lf 208915598770236) (lf 3288703013))) (node (node (lf 117108525670547) (lf 466997) (lf 999917328870719638) (lf 3260715)) (node (lf 12684861589) (lf 139100906021045) (lf 1144036915530023070) (lf 3342701)) (node (lf 125906229469349) (lf 125908377247941) (lf 1639378441399271468) (lf 138550545711156)) (node (lf 3288719403) (lf 13893198023) (lf 141304358756543) (lf 3288719403)))) (node (node (node (lf 1376393) (lf 1450033) (lf 6107586627) (lf 3449251)) (node (lf 18143619768341) (lf 136901614182553) (lf 121510733373595) (lf 3408193)) (node (lf 14966579355) (lf 8523341883) (lf 128108474179749) (lf 3375485)) (node (lf 26940786663461) (lf 126458200121538) (lf 140203773452463) (lf 125358687682646))) (node (node (lf 1543675923) (lf 12550840499) (lf 1531270608053633044) (lf 3293455)) (node (lf 10404224882845128286226) (lf 103916399583387) (lf 995415378645057692) (lf 3539285)) (node (lf 2885984291) (lf 1441185969646010400) (lf 131407277777063) (lf 102264782405656)) (node (lf 11745468587) (lf 13893198019) (lf 141303956054201) (lf 139653278580836))) (node (node (lf 1220629) (lf 103915996881045) (lf 1540282755446259734) (lf 3195163)) (node (lf 2214830107) (lf 33539064504349) (lf 69825364451359) (lf 3514795)) (node (lf 55528357437477) (lf 1613893) (lf 16040960171) (lf 1376296)) (node (lf 7315365933) (lf 15906480325) (lf 140754468831452) (lf 7315365933))) (node (node (lf 117110136316053) (lf 466985) (lf 136903762026649) (lf 3391797)) (node (lf 1302559) (lf 139100905971869) (lf 23623090208) (lf 3482023)) (node (lf 1026919682631049378) (lf 1026937276964839618) (lf 16980484301) (lf 119859250413626)) (node (lf 3154468903) (lf 16040714439) (lf 140754602934462) (lf 3154468903)))) (node (node (node (lf 1417373) (lf 97318524526761) (lf 14295916739) (lf 3383707)) (node (lf 119307280507017) (lf 136351858360472) (lf 999920078253867162) (lf 3490115)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 127558718357668) (lf 3473789)) (node (lf 128105521160359) (lf 180324605132808) (lf 679987) (lf 138552827412566))) (node (node (lf 1812127763) (lf 12550824083) (lf 121510599237829) (lf 3227925)) (node (lf 102814874558611) (lf 102816351084699) (lf 1826911) (lf 3473751)) (node (lf 6644129827) (lf 6644342851) (lf 1071984270166769830) (lf 125354526933016)) (node (lf 102816082649251) (lf 5436448843) (lf 140754200232120) (lf 2031736))) (node (node (lf 46732801155093) (lf 846776247694688404) (lf 122609976631495) (lf 3227941)) (node (lf 4093911069) (lf 4094074925) (lf 122610245099679) (lf 3424613)) (node (lf 10773348923201055662114) (lf 55531042021443) (lf 15973843114) (lf 102266661453876)) (node (lf 15906218155) (lf 5436465227) (lf 2089087) (lf 15906218155))) (node (node (lf 954862087519248530) (lf 8120639529) (lf 136354006204568) (lf 3359031)) (node (lf 6375612447) (lf 1135011022429847708) (lf 6778806339) (lf 3506547)) (node (lf 3154452519) (lf 5839118407) (lf 1135037413527748780) (lf 136351925076026)) (node (lf 7449468967) (lf 5436465229) (lf 17249059064) (lf 7449468967))))) (node (node (node (node (lf 1597587) (lf 16040468655) (lf 5839167571) (lf 3219847)) (node (lf 10256777031044749778962) (lf 31339638497305) (lf 1558297154224209946) (lf 3522871)) (node (lf 6375858207) (lf 4228341791) (lf 1876069) (lf 3424633)) (node (lf 127004935774371) (lf 56630687948871) (lf 1648386740299874350) (lf 125358553464916))) (node (node (lf 647215) (lf 3959857203) (lf 14698569923) (lf 3260685)) (node (lf 7969822186296669536392) (lf 11584834534455803985946) (lf 139103053766869) (lf 3244363)) (node (lf 270365) (lf 139650795946142) (lf 61029808365607) (lf 3408255)) (node (lf 8560118009301034123428) (lf 1486237360290627659) (lf 3080313) (lf 136354072559706))) (node (node (lf 14161191059) (lf 11363446580124630417428) (lf 972894631594852500) (lf 3227927)) (node (lf 120409073901723) (lf 855786745484361882) (lf 6376054863) (lf 3440987)) (node (lf 12013854883) (lf 13356277955) (lf 136904835899561) (lf 139648178307096)) (node (lf 1417261) (lf 7315497029) (lf 208915598770236) (lf 139654889193596))) (node (node (lf 99516071190675) (lf 1396149973103722518) (lf 999917878962176150) (lf 3457321)) (node (lf 10805813397) (lf 68723570810909) (lf 1144036915530088654) (lf 3457383)) (node (lf 125906229436579) (lf 117111747289283) (lf 68726792429645) (lf 126455917625396)) (node (lf 15906349229) (lf 6375989319) (lf 1720444884026638398) (lf 15906349229)))) (node (node (node (lf 2751668233) (lf 12819226791) (lf 6107619411) (lf 3293443)) (node (lf 117657945956498) (lf 101716973658265) (lf 122610379350219) (lf 3522875)) (node (lf 14966595743) (lf 1040447) (lf 1603340847750348836) (lf 3539321)) (node (lf 126455515512999) (lf 127008023109831) (lf 17114718415) (lf 138552693194836))) (node (node (lf 1695919) (lf 417811) (lf 46734814781461) (lf 3211535)) (node (lf 50031738724379) (lf 105016045559963) (lf 139103053717709) (lf 3424597)) (node (lf 10805805208) (lf 4228259873) (lf 1612345298024710182) (lf 3539327)) (node (lf 8560118009301034107016) (lf 13758980291) (lf 25233924152) (lf 1867876))) (node (node (lf 12013756563) (lf 99517816152213) (lf 1540282755446358086) (lf 3490073)) (node (lf 981886983818403986) (lf 4094124061) (lf 8523603999) (lf 3408225)) (node (lf 29139809902627) (lf 14161600707) (lf 136355080093864) (lf 119858042454056)) (node (lf 7315267629) (lf 14027432133) (lf 141304224653533) (lf 7315267629))) (node (node (lf 117110136283283) (lf 3825639465) (lf 136903762043093) (lf 3309867)) (node (lf 14832345237) (lf 139100906021037) (lf 1144036915261587614) (lf 3285391)) (node (lf 125906229502117) (lf 116561924366530) (lf 16980484325) (lf 139650057355316)) (node (lf 3288719399) (lf 14966972619) (lf 140203773386943) (lf 3288719399)))) (node (node (node (lf 368669) (lf 3288719401) (lf 6107586579) (lf 3482023)) (node (lf 10330428900450345598996) (lf 101716906541208) (lf 122610245066907) (lf 3440961)) (node (lf 12819095703) (lf 69823216705583) (lf 130307497435301) (lf 3391869)) (node (lf 10920724719606218145828) (lf 126458200178887) (lf 1144045712428351662) (lf 126458199326806))) (node (node (lf 1812111379) (lf 12148170915) (lf 186922681532436) (lf 3326223)) (node (lf 10404368998033204142098) (lf 105015911276715) (lf 1135028616763703452) (lf 3359063)) (node (lf 2886000675) (lf 1441185969377509408) (lf 130857454854342) (lf 116558433779736)) (node (lf 102815948431523) (lf 14698537163) (lf 136904835801273) (lf 1884262))) (node (node (lf 29138736029715) (lf 846777897163571364) (lf 122610110882003) (lf 3244315)) (node (lf 1946378261) (lf 68723570860085) (lf 69825364418639) (lf 3309923)) (node (lf 55528894308389) (lf 5704818755) (lf 15906463915) (lf 136350717116456)) (node (lf 11879686315) (lf 15906611405) (lf 140754468831420) (lf 11879686315))) (node (node (lf 117110136348821) (lf 466969) (lf 136354006221012) (lf 3424565)) (node (lf 2214846491) (lf 851282596235411612) (lf 193520355377184) (lf 3359091)) (node (lf 1026919682631073957) (lf 125358554316997) (lf 16980484269) (lf 125356808634426)) (node (lf 4228243499) (lf 16040845519) (lf 140203706269886) (lf 4228243499)))) (node (node (node (lf 1679517) (lf 11879694508) (lf 14295916691) (lf 3227913)) (node (lf 119307280490633) (lf 1531963) (lf 999920078253801626) (lf 3408201)) (node (lf 1318945) (lf 140200551866527) (lf 129757741613220) (lf 3506557)) (node (lf 128105521160357) (lf 180325276237832) (lf 203416228479026) (lf 139652339056726))) (node (node (lf 5570224147) (lf 837768498751226002) (lf 121510599237781) (lf 3277077)) (node (lf 120407060603027) (lf 855787295844221098) (lf 6376087639) (lf 3490135)) (node (lf 11208532131) (lf 5033746499) (lf 130857387475110) (lf 126454038577176)) (node (lf 11745452195) (lf 5167996997) (lf 136904768684216) (lf 2064508))) (node (node (lf 46732801187861) (lf 846777897163456660) (lf 122609976631447) (lf 3162407)) (node (lf 4093878293) (lf 4094074909) (lf 140202699612367) (lf 3457381)) (node (lf 99517145063587) (lf 5704884293) (lf 130857723052202) (lf 116560312827956)) (node (lf 11879686309) (lf 5436465223) (lf 69826438225983) (lf 11879686309))) (node (node (lf 1237015) (lf 8120639513) (lf 1794139) (lf 3408183)) (node (lf 2080595991) (lf 1135011022027194524) (lf 6778806307) (lf 3539315)) (node (lf 6912548903) (lf 6912860231) (lf 1957999) (lf 138550948364346)) (node (lf 7449600047) (lf 663631) (lf 17249042680) (lf 7449600047))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2421549838a8614624c0c26310320982318c631005125fe3ec85a692fb0e0448a489f881e12fc495432d89ea229419685ae90ef227c27a46d38daa1b4a2e6c8770b9925ee42e88c892f316841dc87f1057a128a43cc27910f125de207892a92eb22bc121497385ae1722477c8ef0e2d25c620e85a292df169c2b287d88c27184c38b85c490bb217438b496d85c225924b5c7210cf6090a4b4c5970ab5259e03a80aa92cb234c2e449638b8a234c2f049618fb216a24afc12905c2257627a85c912b721d43674959844a090a4abc06f04b90cae19584f492ab0a6403a829c92a711cc46c49518dea0c3c2f3494f8aca14224a6c83b0d5524ee49d85a692971c8c366494980ba091a4a3c17f0a59187630e86f7044a167a4a2c30f118e250e13089418e521a063848680927f1c2437248838e5a1acc21845ad910616b249ec5ab12771c0c391c61d0e46231a49cc6bf0daa1a1249bc6b90e321be2402c40707020d8c2278805086124d613f85aa8c2b0a3409485ab09ea1854383493385921722460c8c110391ade040812908a21adc30e86cd09e924c602285a2900f101c403492f825213d2496c8bf0e0524ae04084509253089412246198c321afa491c9230489249e2038430924b219c1314923917e19ca432c2910b75207620384328a17207428546998612219230dc61b0d31248626485e08b97101c21988a90b95247e0948096923b08ac131491b84c20654199435986b20dec1ce49198102245e18182628cfb05fc297464b8cfa1c9432541258afe14da02dc12500b6025a302c7130c09188e3118028922b02042294913844a098a488c05b0489221602e8884921f0b2c19a490d850a242e11382cb04851886310801a8fb31f643834909880e241e02e84328fe70d8c28446038c061fca482c381089d220e38686b308651bc621088828b0b00a42c286350d961bc217dc34907920dd217cc2fb003a0be2481c41b0939240638a861d0e461f921e8c04b01190f3e1e883cf0a3123fe41083ba91fb0f4c1b748fb87a60dd247cc79f08de1e423fdc4ad0ff521ae238886a91ef0c0c19a48f5850a16aa40ec81d0b4d1ab635686130d9e13d2479c43511e31ab4477c61311db1c142d346f58e52224c2d346a38dea1a8a475c5650a3123a625f84f491cf0de429f48e5862a2292471c8550e0923860f1802291bf0c3c2f148dd82f214e246dc4ad0fd1236614985bc91af0a4c2dd48d58b8a234e426871491a311cc2df48cf8a32173c22148cd8e361712465c4c9118d232617085c8918f0c3c2f248c589922294461c841089d1aee38486ba9183201422748bf8e4a1ada44cc3810a5518de20d85a287c30f8444c46118052184431b48bd85ae0a9245dc40f117312fc24248b78d5a1c6436748b5868e0e4a459c2ed0bb522c62c085e08ccb1c2433248af8fae1722456c859106d22ae2b285c68faf1f5c33b48a98fae1aba453c4fb0a55229626485e49147138c2c985f0914313d42f0889f909a1b3244ec20f0061185630a86d08fff1ffc391489b8cea1a5230cc6190e1a16aa44cc3e30bc119d638c8674912f216c2f046db8e321b6a327c6d50c9d225633e87250d25224e30a87068ca71c4432948918e0e1c2434b488f8bca0fac2f1488d846a0b02317c029016e18bc32ac7130ca92226444867291170ee4250484f8b56213c2f248898c3a1c8c2f2488786da008a442c4070869199e16885c88c2f185c333488389b222061db84a290ff0d9c221487d8af6008a43dc61d0e46178243cc5ad0b9221de38288758e321c5a439c6130e2e1722438c46f0b7d21be23785bc90db15042df486b883211a2434c26110cf1fac339486589861792431c4bd08cd218626e846c90bf0ee4251467b8c3619ea42ec6130e0a16aa42dc84f0b551ace30c86b290b310d436fc6df0dea1ac242bc6b30daa19e242ac7190d59214e14885be90a316bc2f1884f8e06213639287229097136c23648498c1a02da334c6030cd206ca344c61d0d11211e30e87030b5921162a085b8908715bc2eb48418d761c24394481b8b5a19b640d86748c1b1964306866d036520fe11382d7048520f6112826f02fe091c297867310771c94370483987a6008a41bc3630a1920d627d850a90430f2c4104833883211bc2334831844a1c8c394861d0c2a19cc3498681048a0cd404a8262905f147428d83d506dd20b61fa882490571654414c3f50061209e0e18562904b084c0184823879a1282410c3cd0ba9207e2d082b30939207636d881b8e321c1240cc08501061f7a341c6830dcf1bd4373481780aa10ca40ac04b0b45204e18f84e50bed2046064849c901f185c36f480d8102098a405c363086120260bf8260900f020402e8451086620163ff86b690070f5c2ad480180b210ca3ffc61d0d551ff628f85190a8e05c23f6c00302b21fb23fdc4ab00451fe617887e88fef15742b181e7079a008a3fac5f90be9188e31786078036181c31147f38c02000a3f8c3b90ac11fbe00187ed8036180438886208fd71c9433e47e98aee15d401147e7876e137c24d47e5862a178a3f1c2e10b8d1f861d983528fbf06040c187dd800600a430287130c5d1f6e31780288fb317143ebc6150e351f562cf85a90dee1c9438147d38692156a3e8c06f088d1f3e0af825a8f9b01d422347cb84f216aa3e4c0e10045) (q (ReplayFast.packedGroup 6 0x1b4c21889bf089d2a2e2038a8b0ede2a1c2f24a8b95161794531875a9517101c543c7290d5e202a287c5f514a6143c4ddc7810eee1dcc543885513752a1e3b8877508121ae43678727089e114427984f50bca17841ef80f903fe189c32c8a7d090a1b1c35789ba94fb03e401e80d50169143e529850f0ede1d7c3b28763081229f253cc23114dd143e5298a790f221e1c444874a86c30f941d283610782143a53cca5314f21ed43ca87a1081e29dc42a8431150e2a2634e872d146d2a1e227839909e61b3453fc84d146d191e323863094f3294c53c840914fe29f43ad4a85946e2a0e362872694ff294c5314a73844e091c53989b094c729fc36784f304de055c2048a8309fa13fc40586ab0d6a1a6c33d8485090626c405780b3077a298a541c409044e2a062cf867b0df529fe33a86fa94fb29dc53dc855101529e652987ab0e9e1e4c137840702ae29d453bc727146d29d611388550cea1b1412389b109fa13fc539c05f00b20b4c301862114e30d942184a6f874a1a9e30486a694db13ec3624a6b8ec612fc3b04a698f0a12fc3c14a6789f612fc532c5890f2d298e16987ee91130c2444486fa94c319543ed4a5f8bca0c6418b85a70e0a1c3442a86c30d8a1b4c2198485090613f427f84f3006e0f743ee4a5d881e114252dca3714b31ca44498a578b5609f613e82730e911bee16586fa94a7294c52ac4c309921e4a529c79f097e1eaa528c22b04c1293e0da855e949b138c525c4e5006129260e189d4948f020422a427f84fe09f43984a4586da147a521c20d0422052a520c18b0a7d28fe01783ef147b158c37781c494770fcc1f78352947304540654a298e1228a251bc3150bc928d618a82a29467139c1fb84ed005604642cb853308d128c61fb859709d700ac27744e789d600b42734a2f846e168a516c25904be08dc0b94a2b84ea09dc3984a2988360dac1dc84490ab61bbc25085710f91289e040873a944b00240a483bb0ac5288e51084b90885288622380ef0885265e11c841f0b451c26252870891ef0d241b387248e03001411c87008faf1f5c2e347258ab61bbc2be46d782821b5a38cc26b05261d04389c12911ed1c460ab883e8e13123c25486ef00451c0603786ff84b609640f181728dfb106c1dc83b1091e0dc422146fb844e0a040ab82428df3106c1b586f787720d4a377c55b03ba158a36bc1d902e11b56115830304ea05fc13086cb912a0cca364c7d306da0eec2ad46918846265a100c2011441006e348801a80531b2c01440038d96000a320c6cb0c81189e37786268c1f1bbc307460b8dde182a354c6ef0d5119c637786708c131c04304465d8e021972323c7010c8d18f6380863c8c3f1c0430f46a58e261a9231dc7130c75197e388865e8c871c4432146338e1218ca362c7190df11b0e38c86c48d171c64345462b8e4a18aa34dc7250d851a3e34d868e8ca31a6c32843458daa0d1235fc6d50d911a7636a86be8b3f1bfc2cf46358dfa167a319c6fb0b3d18ae37b859e8a0b1b5c28243458d3a0d12014c6350051189e3198028803718ac00d46258c4a006a307c6270035000e30780028c17182c00146098c12000a418c27110610146027805080b70a0c02d49ef83b227ba300c4fb0a02140c001815d0c021c4432d4a2183ae087a50fc12905060cd250ec0f10976286e01082fe94330edc24d47078e0e1c2439488a4942f0edc2b04a15876e162c2ad4a13876e0fe2508c42108c9283e138880c8b9b17342d54a0d8aae128233bc7090ced282e0b5851a941315c42ad83c90a31281e07282c0940b04541604a038fd2175a500c1bb057d18b6316802893af0e044eb42e785ce17224ffc1ff03fa098218dc31b13fb133c2f2462980361b2c31449fb89a2103c22749f9844a02041388265127211524fbc5470b7d1816302800283e307c40f7826093eb015412249f38b3a24aa4f8c0470b4527be0a0817493db051c0a282be93d7234c2e347178e321c5c2e349e98b1217da4f3c1810a0614b24f2c1bb0585278e0e182be93c308d415f49df89b617da4ebc9d70a5527762a385ba93b70ed41a949d9881e1e124ebc59908a5275616382bf01c61fda028c0510b45274e2c4878893a308ac18a82a4939f106c25385d91206273624d81e701c626764108022864b045c08d883286470c940158322925b0e042d3892d08a91b964ce86e4939712c425780229393007c01082f6938f096c12b80ed00f5271613a89c38456270618182608df31be42cf49bf873213ca4dec20f031926ee3b887751373102440549b7883211bc22249b581c61282316c7110c5924de2cf8937089d26ce2ff85f09363089c12146df88621b7c28649af908e113a4d6c5f90be126ae26489a98252252c27a49a78aca17124d2c4930b451abe38486ae93370af42d146dd8e121b72326c7090c991cae4cd872a907b055c41e49a38842168a4cfc225119209b44cf49a18b3a10ca350c7090d41267e38d868104c51a1e34d8686933b1c2439485e293371b9c2954999809e032a4cbc007071a023423649958b1217c24c9c5a70e0e1c2439488de908f1b9c35e46e1908e1b824c8c4c31275213e13c884e90bb2174333498f8a8214e24c6c8ef0ccd262e11a85a291c7169c4718430931308e42d14951898625424c3c41908c9229e1c088a6930b230c2f0442b800a) (ReplayFast.packedGroup 6 0x7c43d382890cda1e8426186a88adb15b400d86ec8f4f1e9c3d087b1098611bc51b85bd0e521cbc13586770d02186c18482cb066626c40ca8a508f4f222411384bd09861e9c23785bd106609ac03f8309124a1bea0f8c2270f820cfc21680030ea21d3c26183090596179439487270e5e19dc34088930d16186c15282a3143e02bc059873108e207c452b875683e30b2c11385bd04d60ccc4d88245039a07c40a886688e0f11bc2dc433f867e1c1c261817b0f5129fe20a86c4867f0cfc383c17b0f8d0cfe19f817b0eda1d6438387c294ef10042794a638a3a14640f2817086830b4c0a98242867f000c23785b90a820cfc3d4876d0eb21f1c3dc84c3068105ee2b7817b11ff272c2ea433f867e11bc2dc8419088614442ea433f939605ee2bd85d703c6076c28f855d0ac20dac1f888fe8007294c0bd8003067e1e3c3ce87c7146e0f962038a8e867f294c19f83e50f8a1d6c3cf879114c61dba1f2c33f14a60f943cd874d0e0e1d821f2ca53067e0f943d385a70e0621342f0857f14e50f9651b840f0e521cb435786bb11261b4c22785a707ca1e32539c56f0ab629ae2ea85d7104229aa19fc7c10f32294c19f8a7294eb0d540a6851c94e715bc2ea85d70a320f4c535c0f109691926305864894d3002409f882e867f0cfc3d24a679082178219fc40f067e2a24482433f8a821eda001c17b067e000a52dc83111490d0651b831504de05fc52d433f8f82294c19f876306821d8252dc94114a10d062078309114a1ca439686bb0da6113c1a085b908ea24bc39943418a820e043b3433f844e294c1a0833f0e990d06113842d06821d3c18482810596229439487270e5e19dc345861b137709141528a1f066a035401b80f7123702dc031863d0cad1b3618a82628683089c216840f06120b2c45287290e4e1cbc33b86bb0c661a2c30d844f05460a9450f8341027a02bc05986030c72018c13682448d4f18e4031450787ea0e42282c5410a6d000e0bd80030ede1dac35387608007141c52982270d9a1f143ad879f0f560a2420785ab0e0a1c0c33a86c5117e113c228834105962434122814f006a000c1c085048d9b294c3668a5b0ead1b365298a370e52224c48d86cd0f4d246e397861b14ee1a2c33a8227085a0c2414082cb143e091415282a313620ccc05780b3026a054c10b866980c619a431c4753883a0dac1a9470785121aa62d58a7f0e0505ee529817b0ea21d943da850f844e0cfe51b87290e5e19dc340861b06120a04165891b136105ee273829f02f60cfc529850f0d521da218bc319062e188a366c2890b551aa652986a90f8a1d6c336c6fb0cda23d2354c8890eae1a9e13e85ab06121c1a19fca53067e143e3cf874d11121d8219fc33f0f561d3c444876287bf018c305863e867f0cfc3b443618e5208ac319433f881e089c19f875b150a089c21684fd09fe0c2416588a50e521c9c39786770d16186c1528a1f015e02cc398860308ea18e42de806304d6091219fc227081e055c181833f0f8e229439483610c650cfe207833f0962272c37d87e90ce6175c34d81db09060e8c2b0436189fe13f420787290e4e1b7435d86c3089e121424180b30d4e0d8219fc7c102ae229439486770bb20b2413789b082f7143c18089bb02f61dc43bb875d0eea1dfc204833f13a61df219fc9ad067e1dc43ba840907be089436243df935a0cfc3ba8773097e1dc420486b90d9e113c22884f309ea08941ef87710eea102431586350d561afc218848509060d941ae8a7d074b196435483a4867f13ec2c4877882f70cfc5348a6502f629ac3668793080e1d4a366c409097e1e6c366874c94cb1e5425f87a082f729ac113817b0f3a1e4c4d6840914ce0ef631586ab101505ee1138301080e12fc3a787a902ae05ea19fc33f077a1e1c3d887510eca1e54531c289080e16ac38287030e1a215445f8a8c87cb0e6427943bd877a1d2c3c287830ebe1e342078227051216ac38286c50b3e17c21dec3bd0f361d343c987610512055c20483e4877b101c1de876b13a7169c53d8704877b101c1de87538e9e1e9c366c15705120f962d58a750e090ef6113840714c61d5c1de862b0e0623d21deca630ea617c219fc33f0f0e1ecc3b287950f4226b41138407077a215436186c5086610c4241834300b20efc1f2844f117e1b3427983dd13a50f9621883bf086601641a183e513a50ef620382270d721b3c22784f3077a18ac3558398877b13cc1ef834107321aac34d8485090602cc1de89d393a6140c53749d38b121eb21ccc39908610cfe19f874b0f0a1e0c3af878f081e089c4d68a810b3f13ec4e9433f867e1e743c98761135a1024113880b0d5618ac27d8a64867f0c04203833f0e9e1d8c3d48157044e05ee4d68a910c56167c355867308620d741378a7302f61a1c1304a9189f616243d1433f880e2a443b689ad15260cfc53cc22b0d890cfe20386b90d9e113c27983df10161aac359869b090a120c059833f077a29e431a4a9389f616243b34a91880e089c5318759135a1d4c31a86b3150d1d4e27d85890ea52a1e203880a93772a1c4dd4a8b844e1b124ddca5313752a1e5298a870f221e1c3a588890ebd2a1e5298a8b0f2a1e7c3c985e508122a1a545c40715161eac3d0874f0ec617940ab872704de29d2545c40715161ed42f28a8f8e521cb435786bb151b))) (q (ReplayFast.packedGroup 6 0xdc03186390ca6098c07f80b6873f01540a6879114e623e40078401073e0d541d0439f873e0e0435487ba94e7111c1aa8a7283ef0ffc1be839e836707dc0d9481b9036091254dc13d08fe000c18a8aa90e962adc1358ab90bca1ca444985a70eae2a6c55dc4750b792ae613584c90e9a09f44378756956f2acc542822705ae133c26689730e361c5433b8689109a091415282a30bc600dc3174aa984de2a1455440258c520092542c22705ae2a12554c47f044e0b5c55b8972804b2aa43378024956f1c6c38a86770d1221344d88341048a0a9415185e30bca053c01b81f9099e2122012c0250365218e137822705ae218c542c2e70e361c5433b86891509218e4318ab38bca2acc393486388fe089c2648973156e1e0c43a88630e6d2ade26684cf044e0b5c4b9871b0e2a19dc344884d048a0a9415185e300af015c3174ab58b561c14559c87512e52ac636984f4955f11bc23a8738955b053c3f74aab86d6110a554c227068209143078037154b196405b413d8f82000c18a8aa4802f089c38d87150cee18cc34482a5054604f40d9801702a602dc02c8248954f194c3104aa592e61c5442685e5099a133c2f182d7044e1a2415181f9054a1c6c33b86af08fe200431387db0cb202dc02f8249086604d45444aa380be0922306caa3029e1832551c227151e091402c80b6900310344004aa189ae230c45843e1899a0f82001c0030ed12a7e2ec85d70af61fea54ec03504c52a6627f84fd0c092a5e2648a348007000c3df4a898816103430249cd8a0a0e34417435b8c5a18c4304835b0c4126d60a281c4921719cc33a884d114a1e74431c42108e6009e33f872704c6179403f8862800726d400180270f81236e1658a98901715bc28d42d3880e1e7a013c02705a6202c13e875690170a04169468d8b561c1442a862d0c6218841ad8609081a01642d6435b88160d6c218467991261a32169c47f004e0b4c40584cf099a132418486790bc6089c1658a99044e236c33987eb0d12098c323803d0549236e1138a8f048a016432388db0cfd191e13189ff0c8e021a46dc68b054a18bc151480b88fe19e451b43e187c213ca33cc7290cee0d0454782270e5e186c393868b06120b2c3388333054a0a8c4d88245042e2a22169c22708fe1d5c18482cb05a616ac2f185e50e0a133c26686750d162a3c12282a5054601643174027804e09bc0138a9f139a089c54e84bd0992177c550890b11b61a3434b8a970bb20b244d882a50cf202b4359849d080a202a54bc57f053e12b41658a970ff52a8614f85d70baa0b2425689b105ee19d434a857f152d2a7601389cd12161ca451b47238e4619ca4e6ca9d02ae28dc25e84c91542236e2b787950842236c4e64aa1853e175c2ea84ad05ee175c2ea84ad0592177c26484bd0afe0a7c55086750d2a2a5e50f8a969543175c2ea84ad059215fc113829f048a017454bc741152e1e6254eca9d06322a8254ec47f1539242e33b890a953f1f9454f84cd099e1ca433b8a8f08fe298254fc5e10e5e186c54f83190ce12a86397861b0ce12a7e23f80270bc22a7639487270d161cbc30d8677151e089c18482cb066626c412282a50546085c10c814f00b22122013ca9109921d34013826b0b7a11cc54dc2830e61009e54884bd09921d3421089cd0ff612b4113829f004e15fc2ef82cb152e1cc454cc05d143e226e44d8244952f1084239846708ca022c04480cb09460d3454ac00b0fd22a4e0dc855c804f11fc54884cf097a13243a68421139a1fec0e38309004e178a548c3090bca09b4169c72f0c361c9c34587290cee0b2c184847f136219c41698026946b101c22846718596048c19a42d385a6089c0e58a348437020439840278e5219dc547872f0c361c9c345822706120b2c5308333054a09140138037016e1964338821a951f089c16a8a8d80be0912544c059026a2122530c72f0c361c9c34587290cee089c18482cb054a0a8c1228333006e02dc0f68a60950b091406b82a4950315cc28f4a738802297e00783a081ab089c18482cb01a9273e0ab881b136126d600189b50f7d26ee397861b0e4e1a2c3948677044e0c2416589ba936b26d43c5463d81ae18be0fc862e81ab09141528333143e0cd401b80d5042e018c31e8630939b17642ea89cd0939246e01b891a936b0a7c320c4a70baa15bc25385d90baa079c20d89cf0c8203b401188210942010c51c464183ce106c253844907aa0dc401183491369000e001876883e3102439487270e5a1abc31986c30da610c427e84ff090a120c279836501660f74537400380061f02058c56f0a3d000e0f880030c8202c21a0c227068110be1238599085e1432320c64114b31e9c51b486790ce1bea492c157050e017412386790d660d8c21b46418c821e9e26187a48c8319043d246a98a821472336c40b081a180a320c72f0c361c9c361868b0e5219dc113830905960a0450f82a5136209141518333015e02cc0a78153042e06cc337866b0c82018c20484830c660d0c30440b1844e1d643a5874f098602c43ab8a590bc215fc3368a730ea119b6261840914bd02c63a7874b0812130c113844d06120b2c2f287290e4e1cbc34086330d161b0c30d82a50546120c50f80b3016204f41a187310c0a11cc32285bd010e09ac13141f183e21da219fc4170c1107c63e0833f0006) (q (ReplayFast.packedGroup 6 0x91433b8b078e3623224fcc17f070227e2582c18d0a7d2c0e01b80b49603129c57fc41b08911a1e343826493fb10244fe4afd810a114257dc39308d92966280881893fb017452c4671860e19c218cc31913f92be619b80dd0665036e57c833501b6207257cc0df10392a260a88a8895ef048c27a4af585ae1732579c8ef0b8d2bc60ac82dd04852bbe0e0855c95db0c3c1304aeb82360454161493582520cd434b88931269056e336865b02b52ba605580a7011604aa485c15706c620dc123859912152b9e2398ae5852a16f2571c3d1005a0e4a570c59908692b7e17082448faf1f5c1224add8e36171a491c40700ba248c4954adb89a2231a56cc5890be52b5e1c8853e95ab18ac38a4ad387de1282568c1130641043e087812a908f15cc2b880228d8305fc28082650106182230bc07504b10cbe423852e833305fc0408381001e245435e86c10c2e1944343819901320cbc13347dd870a0e1c3ee4acd85e60bd401148398bae175417982f510712b162eb85d50a3603c44704ac38c82129c2ec85d505de0bc455fc3d500452abe2048906955303042504aa38d8a19fa54ac3030f012a4616081db058d2a160b6851a845313fc11486328fdb05443f642e585ca15a42e34a6189fe08a4362480f8a121c76407871d0b89296616b8857848a215c21949cf89c6164c2fb49cd822202324ddc26303f60992144c289139d26c623483f31169267e1fa88b48d6710242424619880e186422846298132194436041378c5204da347c68f0e4118d6359863492b70d1c1b8491b869a0fb41c8490b90ae10d233cc2a30cf216a243ec57910f9009618480250bc9236e1c088b18a561664227488f85b61722444c5c30bf519be337876890c70a2c09483368e9705fc528472b88861bae1a486a987920dc233dc3090d5119be00187c08c3f187c312460d86f6143a16ac12709e907e601a808680af11c422240178836129c2224003844e015c2e182d7002e000c4b9871b0e2a1abc344884d062a19ec15282a30bca229444785e3020207e425e874d0fb619543a78421015a1d2c24e84a3079612ec0698801016d000e00b805700060c5433d82d50bca229425e874d106601fc4cf42d5885a0b5200bc05705ae000c113860d062a19ec37589730e2a1a2442682a50bca223c2f18101044e1c5434482a303f20a9438d86770052189c3ed866f0cb2005c2068a89016e053c55146eb8cf6218c3c2462f86de147a306c05705ae089c216860d0986133c18a862f04de2a144b9871b0e2a19dc344824512360a92317c62f12e519a620c841b14a518be14387210c361c42306c42d062a19ec55f85e486ff16041bf872b1161143e208844e83eb25cc0e5c95b09e504de375856a80af000c11380570eb20c2416581370e96072c25e84c3099a13243a7874d084207c4398847308ce01fc136802704c619d43458687151e18bc39785e283e30a0c46d41cb85960c2411385e50e4e1a2c36182a303622a443a7840909060e8c2b0856f03e21d4209bc00300ae1d6414f8137097a130c264874f0e9a106c253846f10661274222811100922ad403980ca826f10b402b83090bca1ca4393872f0cee186c561850f0e9e089c16583090d160a9405980af054609b44a289b1048a07d409b81cb0cd1143e216847f05ab09b44dd40578006089c02b82d50f1e0c24165828111b61d1428784c3099e133426487a90f3a242c2108473151e29843f280270d1618ba1a0c407089d0b5616a82270f161e9452c84c308120c24165872711121a2c36187af0546120c0d883a30ade158216ac47f05aa273439487270e5e1a2c30d8677044e1e2c18482cb050219c419989b1054a0a8c1a082170c19273623f82270f161d0418482cb0502179445285e3111e1e642108473004e19d43458a8f0c5d0b5614382d4922315044e642d592221e2a02bc057085a0b5452c87290e4e1cbc33b861b0d16089c18482cb05020cd4199824513620a941518341024e085c01b8ac48d27130c46342d594b20356397861b1585015e001842d08fe0c5454a8abf083610b411385e5114a223c25e84cf0f3a11bc419807f00ae1d141378263004e242c3f5868b0d26035202bc5e5099e223c2f1847f044e0a1c1658ac315521a5c34a86770d160b54122805705452a5618a847f085a2a5455f85e2952b000c23f842d0afe2b3455f841b094e179445284bd155e126c481844508860f241a48ab500e601a454a87c8959f28e42504acd894e11fc2168abf1552179405684bd12052ade55b849a9597147c564c6d70ac12b1e07c8262958b053c33440038bfa000a561c30915830b2c50f4abf850226ea55ec0af09092ae6361848a91cf05e44734ab7822a128255ac0e1008601e2559c0e108912aa611382cb143e0a94345869495370b2c152462f844e091415282a300b204043174a738ade176a488c31511b50b5611382d51221236e11388da804b0094393400380061da2366c22b0d9923e613a87488e230b44354c1290669009643a866680071f040128003062a19ec3d246a18832111a33dc4c3156504f646985e4804b2a6c3ad826f027a2a6c3c8841b0eb611fc0018303004a0e8633d872112e50e7e07f803d016d009655a87c5150a089c16b89b106820914388814f0f6a25cc38d87150d021a8434482a505460e841cf80248743) (ReplayFast.packedGroup 6 0x2a4c3c46f130d28061778a0098b7175c2ea84af15990b664b685e2854f0aac153823104660b6c16c87ee98b315c42a085050a72302c0a2856298af057c12b45078a72141c29d4c5582ce147a0dfc1bf0061314e3f485da98a313a42fb4c4f84e61d82626c5a102c60bcc12e4c4b8b2a17ca522cc4b05e60bd45224c4b8b420974623843b10fa176a624c2c502260332623c5a100ee0972622c2f118870bbc0114c418bb21754178887c948b008c43e8a44987f209c2ae87f903ce0f342be4c3d88321e624aac1c30015074612b895504b9073e0ea81ce839b07440e649d18d16274261dc0cd0046044c17781b7057d30e615d8c10967f0b1415f8113167d1f5620387d482b3056441a81d50485129625484a5004530de03a80e901d6185c2d08444986b079412e4c3389be13840184c3182da2a1428e83d50de530be18787c0985b078c07882fc9857079c0f2825e98531fa42ae4c2785e20bbc15780230ff60ec424f4c2587e2308e21084a31096126c610c0e517d1307e60e84670832109403d4c1d80820232502c11b1409306e29d8537183308440c64c17894a12820e2c5610ab608340e24c158606304e13c89808c7718ec3224c1184160712607c4ab095a30365668a0296b32d642ea4c0b87da0d341dd4c098a8a14e2603c23d180b08ec0054c038b2a17da600c40913a52fa60888be88cbf046c32f4bff86c60e6a581c0c10589197e089849c8cb7197c32d44898912120c0808b0297fb06c40f44b1f963e1c6a5fdc11700a52fe618a822b04d1234e2e288d3118d2fde1dc839097eb08ac3ae4bf384da245a5f8cad50b892fbe08b832097db128c24d80e501952fae00e84ba97d301240654b718bea2dc42f84be78e661d745d4c27717512f9627d850897c70bec251849b01ca0f4c25d491f82521ab4483428380ba0a0c48f4be181da0bfa5efc4e30b1e17c25eec1f10e892f6e2b2855a96e3045c4164923842200c21ccc5990731000e1208002901b09dc40644b7844a248a259c4b3003e12da5a7c59b169d066613a81988007177400143a987522dc24fec22713f9248e138892296170a0c5854a3f87ee28fa4dac20913692e661f68b98968305045a049cd809227325ecc5890ab922be457895897af00140b389c697ab0b844acc26d12b12f4e1a5841906dd2f4611d85a2979f10642d14bcd86a20eea3ebc2d70fad252613889489787151c5e14bcb80ea2f26147825a978f12fc241496b85c225aa5e2c2d70b8d2f0e23a8bc1852a16fa5dfc23d0b452ef61878b4c9777051c0c64bb9831a2ede0a385a28d0f1a1c374480f89f6203a5dac2e10fad2ece0a081729763015412f4baf838615725d6c07504b9212e210884a97570b84579491d860624725d4c3030e212e9e2a685ba974b08941324ba3859221e25d0c44b088a10741b84a0f844a283a5cfc00700f10f161e284f88a5b13ec2964b3385062cca5cec4c30bc12e6e09f81728dcb0c3c27d817f0dca14b25ccc34d07252e5e21285a296371aec58d48f786d623da081c10308a1184e30986b8972b0d7c2184b938fbe14ba5c8c5190a3e067c2a74b8f864e05141634b8d884e168a408c42910212e2e0b3825c971322a45914b8785a2171a406c30f10192e161dc849a970707142b14b818696168a5bfc1d30ad9073e0e7833296fb032416248f191e22c8a5bdc12910ed2de606484a0901f0d8c4074a83881e2a0c598481593da0632026c04d10292dde1c8853691d70d5447585c496eb02a4055804101212dce03a844496e315c41b4855b07ea0d4a5b7c5430af9278617689e08d531f4c3544b6d83861582379c25b04ae03b43794b6b846a095c5b4c2e905d6008a5b3c23704b6095c28d851d01da0f54379c1e70045184630886f296cb070415f82130ab922c62a28852907720ec45f88b08d7f1afc3964b6188322d825b1c42909ba031424e4b6188de110a5afc3d701e2008a19fc415067d2d7611a861696b70bbc2eb4b598fd20bd42ec4b57831214e206eca7709e613d41ff80dd0c452d5608c808c96a708dc5a8c23900152d3e594822d0c112b4e20d8ad3120522de02f82d5116e20725a6c22504da09825a5c0ed00f12d263a5826104c605fc040873e8e971e5c3a587728a1f16dc0d2433b8676143a5a3c0f101ca0b0a5a2c3d506e12d0e2588a02926b0f241dd428d851a24d25a0c1d903892cfe07280cc967b162429f4851861e214242cc25904ba0a440b947ed86ca0d743f643e788a60f9c22840978102025a41fc05d10b10e861d0883e92171634577485986c621644854b3b87022ce620784bf089d065e26e846682ab08640aa8196966b103c59a490b82ae242c2cd8836966f0c042fb4b3589a21142599cb0b0b3a241a598c4d10bc92cbe20784bf08a12cb624d8b2b87ee156a0fdc58f09be17da07ec0fb01fa17920f7c1fb03de0cca594c22f081a1b12593c13304c12b861b18ae10fe52c96176825c90e721cc34a4b23881210ca590c729163f1abc4934b1d8d022c6e39488ca8d430b7412181cd839a0cca30fc4710d41004630f80109633084c1934b1783820c741634b15832a2c4e1708332955b0894136830d010a098a0a9c15315592a3616f8a8c912316ac448833489af135c1be844e921f09b4181890e9623042c0484b0f8a8a16fa586c8ef11912c2e170805d1613)))) (q (q (ReplayFast.packedGroup 6 0x21344724cf78056165c67b4d1f8056165a68ec77b12e61da21bac591036a1572062c0c500150bee50a82fb0dd60dc4156855b182e163408a803085f7285447d837505f600842b08ab7037e071268dc595031214fa68cc16904ad345e37a8a369a2b0b5c1544d13837e157267cc1b90ac133de05d80c515272a4c011412182fe0482588c49b16221282549ca9300152fd61128bf49623045465f470181561c0458880a68d530c243bb42ad8dd60dc41e9849a84430c243bf41a3834633dc11081a30d520f4c67c85150a82151c317841b094a0ab46874a119422261a110c1a319ee0882688c4a301ca12ea67bc349084e158466387d30576128c08d8cf69a070c74509c4df00610c8e0dd85608443068c3548d03094a0c8c1108cf90a86343a508c4d9006108863548d03094a106c0d18cf90a2a153c4858220872b301c2d143238d52340c253832303460f4c18e831f19f234442a184030bfe28441ca8a130061284626d8a11105a17c2688cd0319f214540d1831d0d52129420d82209427137c2c78a12855b0c74110c2210559284626d8a1099eb08d467a4d0f998e06ec2ae8561076e165a686c7fb05de17f454f42ad855a168a685c5fd1071336e3fd82ef153d0ab615b82ad03d13276247855b07ee165a191c43d11f9068e0d18322993724843b941a3993a331c28a86a907a6326c50c81a30a8e18bc20d84a7094a168c1118c8d06020be411081e903621da43bd8cdb0f7d326e24785ef0ab5285e12b825f047201ea0d1c6a91432285c6638d03088210f42538d0b1a1a0c041908bef1936043405181a3014934366638301002a326c14c8bef014d342e3548a191a06342620d8c8c9433109c50c4b51945e2d4250bccc70d5210842d18a1911fa10f42528467022e012c50b800a9433001c1dc8a189a0f1e443b7891f0e8d334e357889319a5341607780f104b9340e47e86a89a03339433787711962238a67fc14b001533be3b8879100061d7a64ec6a9193a123c677811b064133f63bf879d11ca1f1a50bc1b9142e00c266dc2d712e61a3c1514c9b99361dfc3e1876d0e8a0b2c1464c9b99361cd43be875d05c20a3264dc2d10b92336c43a8c9b0ed533ee3338776993b327420d86a919f2001c1a48a1899f31aa41e9837099b7169c38288750b920a343a24cd38b4e1e34493879a993b1aa451fc3d306ed286625180e50226032a354cc9d0d5228646638a3f06d6334c66d8ced0015336e20d8cdb120528fe51f811b198e339c67c4a3f8d52339c51f4cf596d2097250cccf50d52106c3758a19094133d63548c9d05f633145bc8a3f19ea33e62ad8cf787ee00c267ac2130fa6002a51fc49f14330aec2b046a999ea334c3548cc7193a0dac51f8cc71432002a67accc7193a33d408d8a3f947e00c267acc9d020a33c250cc429143200c2679c00b08521272678cce719e20dba354cc9d19e6334c19082130d5233ba679c2fb198a33bc0188c5d147e126a678c021038933be109855a99db00c41f78b7988522de24abc23912ad33ae236846508e62732674c40307f1339e1e4834906dd33963be87c500061daa3a5c74b0e992f765ee876c9537089c54d4ce384e61dba670c77b0fae1da266fc347072133761478258960b15145824cdb8572168a66cc4df18ba126a65fc043197d335e37a8cc8993f007c01082fc993b327464f8cd3198e00c24fcc7b70eaa1d044fc879899ab116c1c84cd38236044c4814cc38bf616f264fcc9d0012330c64f851519a200c4063811b093e0ec41b74cd18476083c667c1bd0295333618e8ccb863e00c2661cc9d1985332665485e4998f084c105855c998700241b9836f0a2a007c1e48cc3198b046c089849e99870014018889d0196082c25085a102953306337877a997f03840654cbd8cde1dfa45ec22711792ede5db853e993b327465dc02f005a0c8203ec0a70152039c03e4cb98ef21d9c560873e996f1dec3b481f10e8132d63c58cb3880e1e62658c773080e1dc2657c7c511c61e4262bc29118ad32b6148825699571f1c264879c99531f042648798994f0e043db4ca589921e6a651c02f005a0c9a650c5fd0ba9327e0048372993b08ec31b800906de0f245b64c9b8cfe1c142d38743141e1e6a5c2c41b06e50bc6178802296072da458146e1895226da090c6e10a5904162138b848133048427a810501312c9611a8b2499332d4c12e4c978892015440d4c95894e324e2b785d49923249c21884090f25323e119862a991b2d4c2d14c8b8a8632260b0882e990f11c46408075088a0f4c4e58acd190b05a412f4c83987a11c45b94c8180ea187a63fc5430a7131f634782a498f7111c510807898f300c41c48c6498ef0e340054c7585c20cd2639c38d0a7d31c62128423001531be2c6858b006131b61dc81c498d70e3c01848738bfe17d2388c2d110e61c42634cc3d0889077e0d681ab03be087a633c58f0bed3196526842308d921de0a3814303510cc611b800a865b101c49b432b80e20962194c4c9065a172419485ab0e061c3442686d306562292194c4c906520cc443b88a4865b132438d87150e3e224c42686d30659318e20485ac957f26dc5b080ed157d196e32d849c98c3106c481865b893603041d88022832b0b840f7833304861a840ca81850cb6057216cc30f0a4e0b6262fc5630dde26d262ec4270852) (q (ReplayFast.packedGroup 6 0x342c6118cfe9a1714540e880070cf234042568349084e12346934d018a2a07441a484270212123433c83d31a2133fe3de878b196a238a28ac5150212123433c83d30c5e339c21384a301ca0c8c011429b853633fa595cca919411a3e1dc800a85f719e41e98ce7091a0dbc2138d108213123433c81a3083610f42548441094a129c6858d450bea17dc2d9857f1a022cac17d80070692128c2d1854d015a2fa40658223021202943f880130362076c0eb81d904be06940bc87bf0d1e1edc29689c50dc51a3e3b2877719f61a3c68a499b9336128a6a3c16904b5351624686790952106c5958051000e0d24693c4a3019600b41b94b2b8cf2068c2528b2b03761fc2685cd010a912cae59584a49a0319e425281a3170b0dac0288b2b864612545954a118a820dda31bc1db0ac112362468b8509b2136c31b8679091e0f4c1bb854106e5123633c8637170a123c1e9848d12b634945084b858cf2340427084df091e2e12246c679094a068c248848d0b460dac0288d471a4d340633c83d31a02129c68583769a0319e41e98d0b06ee19e42528d01097a1fc40dd8d338f821efc012877a9a0319e424881a31a01342e31b8679091e1504518855a9a030144595cd471a4e2a42106c20d041214fa31bcd450cf2123c1aa87d3165634942bf8d43006234cc31b4cd39a16340231bc4e1097a18dc2f08cd30e5134ce6a28679091e3494595803109c21f4c2bf87f1097a110425284a70376076c0ec8d3304be21ac13588970f7934ce6a487c30eda34cc3e34d499a3a1c6c38a8893109a169c2f087c49a8f08ec0db82c69a8b19e40288c07091a168a6a0cd410ed919e633c83491659350e26c84dd0061284626e8a109a831e3c3ac87b3124a1d1225bc78b0f3212dc3a04acf803e2b3a69fc3030eed310e2ed83671885346e68d85509a7b101c4824d3b831a13aa596c427156e2cb45c248078ed21e643c588070e8133c62cb85410dd533b615e85609337266c2b0467999e201440d1867919da068c02886791a7234dc0d180510cf234e424c8d27058134e65b6849919ad278e11d89e299db34ec1e48d3b0932335c69382c70376070401180ed001634e46764d3b89420ad615a856099af08ec66b4d398232014a33cccf100a2068c24d849d0cb60edc0dd8d390376031c408881f03c619e269ccc07057d34de5bc800a9a6709cc44b4d2b8b46349e11e800a9a13204400544eb87e60fdc29f418b847613ac0c5803099ff1eec3ad879f03321d1a678c4290016106c6738b6d00a1335e0e182c6999f31742d144eb999e00c21b9c55b1a4a165a198c02f09d5014619881d100a10cc61b981d183a20bec1988d090a8e33023a4c76713261d224b4cd25165a25a251cc99711f728bc005433183a2150417d88fd19e10bee0e888fb06621504375837106e6007c1e9841b05f6168a47dc1d10bf219042ea85d707a623ec3fd81e30c5d0cc666b833100a3106c3758371055a007c60b8051147132be6578754994327e43b4433183a2335c20d85a30a8e0cc43bd87bf0f6e1d546508d1c99fb16440184331932e0cc266bc37306aa074447e8ce70a2a18bc00f82fb0b4610a466b840519fa10c43c54cfd8d5e326e38d8c9a99af007c64f899984ba095c149807a85f716842508ab7133107460e882fb094e23f2657c66719431c6c3408992938b21d468e42fb85f61ef2480c9010ccd0bee0e882fb0a2a23f422089c4993734743df49c58b4e1c1443a87bf1266326468e499382fe27124bec2d105c21d72154c6670ef507461548ca103a125ee1f9839290d71f143c0898d0f8d21863bd80030ed10126024800a8e2710844304637853632ba169cca50f890a6e169879084fb1f9464d41d185f61454154897d0536150c50a863703a232f4672827d0cde25ec3ae41d196a6074231bc35519ce34ac2ad857f156e101465789930f790a6e154897d05f614542a78cf108360db459687130726335c277863716a60a6c022804b0062349c435812c8537106c11f80310292051c689820703d20a6c011847119ef01cc2224cd787261c4c20d8903197e111466b8471139a11b266bc7bd19ae33f2389c02d0e2633dc48184bd0f7a33f613c8cfc965b0edc5964b2b876e2caa66bccab19fe335c18484c90ee5349e692849901e6008c0da821d03d133c6673836f19e2156c2b08d25003e0014693802d0b2d33f62d78703109a33f44638cff931a1e024bec2f9193e34241b74713884200b467b84dd093919e62ae892319fd0aa61548d330bb60b242ea87130bd2168c2ae822303621dec3de830304f219e2389c2a91a66176c24e849b015a0f2456687bd04f216bc382868b0ef61da41818a9a8537004c14d81a485530aa438948f38f2e24ac39f47138836068c0fd8d2a85530bec69984210836168420285db059214540d1835509c227a41b7854f13921ef42d387030e1e22fc30d82a91792015447942a984f20aa43b987130e7124563a08ca712290aa6471878912fa1cda0d9c2a903660a92479c8f30f1534d601880bf06ea008a699c1a30bfe34be2fa8d2f0be51d2e3b983030e9534c63c489050f0534be2c88c329a5b26343b84d2b99ce2e16692803085f72e1417d4d298062290400546ff853a1bfa693c0cb037e0fdc24f4d258ab608342b04d23946e1dea527c591149d0bee17d85489a43) (ReplayFast.packedGroup 6 0x32c37582ad00a2126c1b3857d088230aa065c54b0db20a4420d886b019623ec699823900de351c25240cb8dee032c1cb40958f7e02542a585678a8e32bc3bd4435846e2f5a1b2c51f1336059c62e898900150b6e3bd8799196a09a618a88c4812b1efc6c78101012a1eba080c4210a9630842d885f50be235d45ef8824812b152c2a6829103261dec6c7847f184211cc27d82410f821e2c3a08363101e0c54115856702020d942b485e505920b6c394872d086a188435786810da619b421b84f5030202541344d8f8f7e1ebc58fc7990f160d8c58f82a897631ebc2ee87990f1632a4402470180ea0a4c23a87008db311bc610443586c622b4111862b0db21aac41b8bb1086922b61b1825904ae01540a688ac9b1b04fc00548c587022312610c4211842119a6b5c007011930862328b991841142e2bc850a9843126c61084a28a97152c3de44938ff6124c2bb8cf8818b0414062849c99e70c0c0f847ed80be1fb263ec22b05a22e1c1818c7c85071dc43ae82830e69295e3db89a793261d52424c87d0bb6147c0f182f68767129c6b540cb805a001c1d980cb09451d26539849d03c6038c011454b934e21242a5856f19fe147c0a68d2714ae1dec38187eb0e0a19d448687489093269c2a48cff0ade360c28f87fb18da05b40b08a7305ee038c67941ed806e03de199833503da03dc4244d639ac635126c5c76509f61d9a6c4c7fb09261bba5fec7770ef21dc43b984fb0fa903e6113890d059603e40a682a3042a2ff26c3c2cb0ed130961fa8c249b0b04140d18d14934f15243df8cff0a9e169c3828875134e147c0b68d1c9a2b0ee40828d1518d9360e0b58a809a6b344c69a800a9b0312a42528847150207642ae4d7f876e1bba6bec847111d30561158c1496eb2dd46bdc10d022e02a26bcc70510ea0aa253cccb514f1200e1d888028d07264c341867c997f0c7c0058a0188522802647c16f094a1232593c90315fe044c65f488f998e15745a0851e88170edc647436589f6172438d86dd06ca1c5434486af06c620dc4078431086e15a42ce840b054a0a8c06b8135111d056e593815a9aef1eb43c38d3d0f2935d626d8d73822e044c28a84a29ae30c746b7ca49001535b63f1875c9ad7106c24e8cbf08912cb61dc8b2c977f10a45df49a58aba156c0a489a490d700744354d69849a25c26b3c4db0be11bde21386f69acb1e7433387729ac70ec42ad4d618112002a61cc5ed1872128a3f6c0590fd9357e253841b0bb217541768acd07aa0f346aecb1115fd2a362ce8a8c9ab71fa42568d598ff217626abc1bb16f935562558c450bad354e10481450321142e25585d4843b13ec28542018aee080410e8c290ac20fc42cb4a0d818228345814a1782d2285a6a8c0710fd1303e6078b58991f1bbc4a74a8998561292523c1c30295236e07380e904b100ee01d8062911f18843368c8f0c05123e0b981411a99115611d82c4885f082c16043e98db619d421786c4862f1fec247832285571b6c3628a890a1903e61658285066503761c084a5038e28dc39487270e5a1aec49f88750da6236c22a85c909ea160c07c80dc854f0e04523427d87d20f8c5ff40fd81fa13d2080c36309f6159c4078569054e09f438d87150dba1abc49f868902010a9e1b184fb0e521c9c36e86af127e1a2c080c8370862056c2058133026a14b42ef83eb054e0404155427d899a133c44783170c4209f42f14aa58836110a155c59d081a056c09981350a5a177c2c182ab0546189c06c8aa4976305345d84c6d801231b26a7c3b90ddd2f260338bc897f70ec45b647f5847a1fd45fd80309a9b2c0c1d88560960708d458180229a9708943194d498842032411e87f50de20b1c26e8c61838200c2524c23b1491280611e87f48e3b16041c3852a8acf159c38e8364929f129463042f1929e28041784d45959a176a18bc88f062d253e16082bf0182253a1e2c70d0da61c1436d8129078a13e41e18be4929f06ec011465b8ff6196a084c355129e04225d9c1d917650d961b285670a1134ce0378afe9a4f349c0b787fb14e5349e0f1856f02ce2b341d881c49a2b128c07288469a23144c2b886f29a1b140429547cd88361f32435c41b00ee21aa685c0bf0939340616b822705451b0628186c099ff14440844cdb861e1f12669c4a512052fae66d85d496fb08f45be4b85916605bc3fd499b884e0dce1dc83530ab60fd41b9489396da070c0a583b70aba08442cb486b894a11221d6c427093a126c06083ad00451fd6064881115220b0425184a501e20f2c25d467980a2147a28acb9908d91236221844900ea11ea13ec5830c59068e0108bea80a3042424681a313d20424028867907a628442a0848d04fa256c4c384a7195234ca13ec10900a219e41e98a1108361504375848d13350146028848d034627a408441d1884e00c406384a280a319e40e884a707a60ddc33c81d1094e042413e8051068e12b4213848d0692128c5f4800701961c4c1aa854319a509f633c81d1094e0f4c1bb86791a1a0746246867907a614544ad81d100a2001c2138349094603945f480cb0e261f4c2bf886b04fa1ca444982fb8b4e1ef20e8c5150dd60bec0e886788a2b19e40d182fb170a12920e8c3230949042608481d1147e19e20e8c48d0346074468087f51a15074628a81d1068e0d24084848d06aa))) (q (ReplayFast.packedGroup 6 0xe0449b40dd81ba1dba0aec15d0f790cc64208d3c85b30b6457642499a961ca20aecc17049205743db41f59272283a0aec77b02ba0cc427d84bd048228c433781f5066e1e543ce8547073315bc4058b410ab907d60ae82410cde13ec0fa87af04d3151c4e841f58b3209a425e83030b3207d446287c684d31dc43c182690f21057627084df02ba17e40188867036715bc2c88cc70be505763c584bd0ef6140c28084fb0b3611fc1cc8d6505961c6c38a87210cee1a04344861b12b22afc487830304da0734093815d03650e663df81f58b32090468e81f50e361abc35d8399089d09263db877b182e1e2c25e82490f32101c36587c08cd70b944e84249982e1e2c12484bd0cd61e6440287bf0bf219743aa8ca70d05201640287ae8cd7305c25e82cb096d197614a89dc87bf09b44ac824502a20f7a124c77b0f1609243cc4337804a1e7a124c407066d057632e815d0c1106ce32b866b073e06ca0aec059048a0924140815c9847017c2194c17809e1ef2607c5dd19912ec60028bb097e715dc1914b33851e2cca49ac345126905ee64a817a97af16246b38ad9114617c427280310416158c66383cd113a302c29f4a0d941a008a5e0c41b191d1fd606487f4812b09b404a4bb19876033a550c38715412dd61f88cf096cf070c61f4b5f8012322a599c419190d2bee0048c1a95ab136c61147d7844e1f5a55fc22517e52a962c88d709433286408249938236340a4b9c23718ad24d60f38abe9123113464145e78836305a2b4c4a7154914561f98cd4874f0d2449a434583ce2d7a19bc22715aa25ca183c30702462242188c12309e215a216dc4cb15ed07de34e8345089e131c1d341f19a5a1e3a0adc3110b06179a07bc4c91a2d013e027800d05b603dc5608afb184211cc120877b0f161ebc3a0836306121edc27d88250ff608ac13b833703ee071c36e8681106e264c0ad40f785b63084239851501ee0b6c61084730f2207c43c042db95f60b6c3db49d18ade14644e8851a8a2b14543bd4afb81ee1f02560c56f1a4e146a44ac427105d1f9665a87990e8232a4495456782de146a28ac30906c903de02785f9181e013c00685f90b7203dc2dd89ad0bea084c19081130ace12ac25687e9158a11e414a85148e332b0444a8a0e81ef17c42fa8bdf0b221f92027c0f70e3200342108d850b4620bc02781430015152e2a58790809f1084027804b0de22bea2a5c76f0f8e1e042a58746963f2c2c3a04a8f8726212a34ac9c50d292a2e0b38b66950306643ac4a7999ce2b224d3c26d04ee1cca07bc7bf0f6e1dec07b878b0e3200343cc86670e361abc340892706aa14740b689a681ef1dec3c58719001a11fc1688d1d0e361c5439086af0cee1a04344861b14f21d8413683031002256454781cd14a22a6c680818101ed29e668e871b0d5e249c1aa851d029a347438d86770ed20b444ac4a1782ce20ba4e8cce7134b34945a08560929b32ec2fb491981e604340964903912a23ee1158277123120fe143883e8e331c643df48178efe1db4679878e8e33205c47d877b05521c8430d82d10e3123ee3d7800d0b7e23ec2398b1e91f71dec15487210c362ea43a0486b96161cd240bc817184211cc3c5886b0e363472435c6af0ed22ccc3a048178f6e205c433c4fb0f5d205e3c58bf51a3a1c6c65986328fcb10846b980308dd3089c13887d6877b0ef43b746cb946e2a2c393436186c228da33dc04301c201ea27cc47317810cde09483150d2e1b44394867b066e0f8427c83190fca0b3416781f30802188a34fc2230b3a205c12c45698fba113a2a5c227161503763b080dd0ed90ef6585874683e32a543a381f10edd0cb627d83bc82031e3c3c8878301bb1324012400d8a96003406e841b0c82129c2d884451206110c07087e900a10376006854b01ba040419685f919250cb62a5810101ba00342fc8a9f19fe0cb2080c00d0a9603744d6857f02021edc3cc878b0f5e0d8c453894d124d159e2fc89ad0baa154c24f45158eaa1dec3db87af0ed2219c4d34365996e1e2a1acc5f9181d0376006854b05ca0372196c7fb03c62a02172c547198233fc2b7836481bb03742a582e5184211cc173c78b185e32da172c0dd17ea1edc3c587af09f61e646548ca7065907de31a843081bb1dec3db87af0a9a13ec06e854b052200344128c21095612b43fd8473159a285a06ec78b14f21e6435c8ca91a79032e39486dd106900363db87bf0a96159c00640958d962d32006c54b01961b643df80dd012a1ebc3b4879904da1dec18182d7044e13ec23f800d0afe229c37186e910ea19d434586c50c360b9c172895915363404209815101ed00363b4854b0f3209b43bd8303044e17c42fb85b30b62271433f86950d3e283c4878741023e2dd4006835903ee260206ec7bf012a1dec06587c10ed232a406e82d7146e240c39380ad13a103763cc87c119520372065c0cb0202363a065c0cb0a2a152c2b488258842127424d8b9919d5203e0168d1e8a2b152c0d18569184216dc6108473002619b463684210b46203c00581c500961452407c149028626940a3856107e2069410385968cdb0f5c2be456997621f02065ccc1012b152c04a841b019633fc3368569012a12940658cff02de2a02336c0cb012a33fc4358cff108e0d922b4c443164e16c42fa40cb8a9a02542a582910836) (q (ReplayFast.packedGroup 6 0x108446387290dba1abc3d782e7145e0a442de85bb08b61edc1b184fb106e04240a686f7001608e412d8055086d152e284854b0f7e231c4e28726855717ec239865d11b20aaa456c2770e6d14262a3829103550dfe0ad837f009e12f43e0877b0e822dec51b437f82b6013c25e801108e60a544fb85c30f821edc3c5877b0f5e28dc27d83630e521cb436e86d3106e142453b82d516fd0aae3e0878b0f6e2fd43bd87af0606361c3b48a3709f609b41b1837f0e521c9c39782ab0d02186c5a6867103de1f6a449c26d11f12096136891286e705ac29043598a32176c1b48c44840f12b43fd887d1415056e008842113161e2c0ad8359002210841b98473040d0dce0ad83590b8600441b988ad112615943258824918307940bb48258f822304412437382b60d642e183730aca192c08287c1118312f446943bd92ca231a103c3bd17a223020d6c207035923062108d2a877b170c21083b906e615943258105094212f46a180c10382158c10982ff057e088c46983bc85ff079c17f48ad8842002c6a480c90de20e4c23284dd006207046638b7d1047079c4114893838610845b6855d076e2e642cb82131a7211921bbc3d506ed0d663df892b0022268c18bc421047608f400583b9062e1fa42e78aa8862f2cb418b897882b71e2c449815b0bf6004421085a30446230445684210b4608f411d8473002a16e40058cff07720d4c4cd8359108e03ac06080ef0946118c05148c19126056c2fd80110842168c111865d115b2c7c3b4489382b61efa1acc96906b21282119c233064518d64a185e28b4b18d4483448f89f622b21acc0c1108d0046008879883e7101c460401183e6169406e8011091e0d644754835900a00c22e5c2ed0b96355c00545cb8ff622cc2ba8a0c891f07cc2d280dd002208d449c81c312aa123c449814b0b96063c107821113a9172e3c585650b4a037411a8cad05220b2412d80550b961efa247c5a501ba00440f9893912aa070c0a6815f02c6123c58185650cda0f34413857f1462127c0638b1913c60b243df85c70e361c5436e884d12421eec41a87b492ab070c002823505da27844b982c501821fa44cc8d0f091d24e62d280dd0c220042401c8030045208e2be866d10450dce21383b912d20dcc6928c9d17c5184611a8cce83e7169406e80110c2214940f948b7846a059c52346118022169406e82350c22333a38ec2930e391f8e2a3829118611c7611a8b6916d609640b780710045184611a81670386224c2b98571160514962b78b85092b147c028851a802300443cc415b8ade056c5f585d30ff606ec1918d0f04671254161415b8ade29cc596815b1889004600887b683e71b2c04a831f0062137c2c78d7f076e22dc2f840958d9607ec3f180308023169406e80110e3a24e43c582330bba1efc3b482e1012a149426384cb0b0d02560f981ff03fa0252292c225080e184435d844f0a4a18ca308c5dd0da20b6c27983e30b0f18442c3423392aa1f04119876892ab169406e80110e3a1efc49cc57f0ade156c2ae8ce70376070c3fe48b7904e158c62e8c38910b23243e3471d8ed2004438e87290e36169406e888503a6226646487be910b24843e047e5870a343238ec78b127e1aec1c08d3d1132275c29884c714b10b66112826d05b20cda286c6bb0fc9142e270831f0be9074e2fc8a9f0a163112008c7690f5e00443cc415b87622fec69b40118f16056c00887550f821edc0e98729073b30bc60741d382ae13ec36e8681127e143438e835d127100460ad878b195222dc3db84fb0f82101c0c989550da2329c227836314ee1ae435e86db10aa1a8c2848837110a0e740e9801092ab101c34086bb089e0e1c1c28939844a0c3c136898082b7056c2d280dd126f17e4495cd5b1aaa17520adc7691256056c3df4933863e1f8a495c5a501ba23ae34188c5999a1f8c40ec0310d971b2c11e80c9162d201601584e103a232fa3f6c59115dd1f8e01584e1018e280466b800b03a30ee40e846cb8b22070455286a98772158a341c4df03f60edc2c7882718ba336425181a30cda19ae15d855e82b71f043c587af0f6e056c3cc464b834619b2188c23d140a2a445f08052845317942f083010afe29220adc4c9080e232438d87150e3e1abc35d8229109a1b4c400815b09e60c4427a43618fda090a19bc8c91a961c6a09ec13d0fc50b9601580c7093a128c1e58a1d09760b1407787f507722552132c7830f1e1e44119c96d1195080e42a887511d6249a0d9c67f04c906ae0b68a8b020105763fd849c820306bc0d582030321025e094827711f6192c04b40dd8f7a1edc3bd823309f616640ae81b301ba040417287950f6a1aa44624101809e12f40808361066d037606e866b1b1506ce02784bd09be13840d98359009e12f43cc878b06c31efc16885c90e361aec69e41b38ec21d7c6c5803103d60d843b685f903650d86281859905a2172438d871f0d5e1aec369881d146a113c16d80350fb90cde19b879c8467013c25e815d0d061e243cb8779080e08cc1b087ba84671e243bc804f097a1e5c3b3823306b21ee2341c6830ef50b961728ac08d071a0c3c5469f925624e447d4683809e12f4341433b90aa21d436289330d3d08ce20386670e361c7c35786bb0c661b4c493881d067608cc11882d509ea180c094863900c11a0e3cc84070456) (ReplayFast.packedGroup 6 0x106c2f7832102ea082c10285a30e1215742b18687108e126402280f28a1f1dfc3a2876d0e321e720bac5ef09c20c8446d80951976227410582050026143c37c88c100261be404a85b702ea06922dbc0130df202542db81a902eb05d40f283749183190420d85bd0dfa09ac2af85651116111c02a88770efe1d1404b879c90ef23045fa871b0e4219dc30d8adf17cd143e20d85a30e12222c43b81430a1e110a495ccfd0be502564b9892b012a25cc4c985f1130b163c66649739a5e1be44c2800d0bde25ca4c2c5b90b7611d414b4973883625cc23a85b90a9a33fc6c0844292e719043b487bf17ea106c14b85bb0a9a33fc6c08449111e01542b28a2b17691be646d86f91a5d236e26d86d88df332ec20d839711b61be464648db8836236c50c8c8c91b7106c51784e10bde0c84105870911161bdc699800a91832e1c6b6488b8dd6158a440c47515c920b6561856890470b8412146878a8e142443b823e8cfb106c2538d5f0bb22b0c5a5844884f70e040bf827b01021a1c33e481d8b1a2d5a40ac3910a491f864178a6302e200841b742f180220bc402847b5884e0ee45f644eb8b1a158a249ca510ef506de00881bd036e138418f89e8856b002401883910b2a29020dbc1bd036e137c40e41b7837a004425d84eb09260ad40db80308e4b236c09542b5802215042758011037a12ec01881bd0022164c62e800b056a26b45f144eb802206f425d84290192220401844bb863a300a249c493006206dc0084493837a00440058493092f207c60180308927164c1c58536875b1a04412431190422de2172cbbd0ed909961f983f70a6d06f60bb801105ca0994004823b0b46268c24b81bc84cb2efc3f08265177e0b940bb8311018e046c005823311150c5e3cc8cb5089d0c462d1817712560c5c27742f187aa2842132c2e502ee004413285a1084e108424b82f1037b06f408d8cd6837b00c40de82c704260e4452042f198ba09965e8801113160b940bb82650a820bc401880c70622002c1dc8ab70c96156c02885330ded0bc6485858d0382158c24c83b9104625ca132c2e502ee00442fd82650b4608f417884dd13350bc62778c770a4909961728177002209942778525103e352463b4265931605dc063831100160ee455b864b0ab615fc26e84bd04ca0eb41bc8799080e113c1788a7b0d710c4608c811b06210eb61dc86f7147e2ada172c177002200bc27583f307ee14dc2a28bb9005e00b42d08c5d092e2e3a157c00b07721c92103c01f143506de1db858b104d05de1038ca302ed062e0db82c482ef00441d685410a8a12ec11d8009000a124c10381c3031610843da80c7058a2d9c29a814b03c605dc1578d4c831708ec008898b05ca00c40c588c112150eb610384bb0476124c008881f05ca004440f80c704760c040e182c5075a33141a28560875b17ec00885bb04d6108400483b116d20eb45b3857f072214ec0bc87c10bc61ca434082610feb08943b443ad801200141d642e593160b9225dc81518ba00442a08493040e12ec06482bb0016041432587f0897700442a08493040e128c24e83cb0772192c25d8cc701de1fd400548158926081c008881f018e074c00584291029207e292889d105a14e240ac98b093a128c50e83cb077212ec00580ef047a1a0e21787f48927081c341823b0b4608ec61384930386176c16280c10fd11a0e5df86830fc3109c0054683977e168c15c849d095a205400542b587161f82103c011040e0ad440f89850c96285400882b5130a081c40f864b0d05261600882b50466207e2108811093a168c11d8c7719d50ad615a82070022207c50a82330c95207e15a881f002125e6112876491a3113c42088c6903f20442c581051add0ad610382b5103e192c468426584ca1d7a468c0110d071a0c4858030903f0ad450080110d0604143dac3911a52163401842b5856a08ce2558c450ff612b43f481bb04650bc63ca87b50992261215ac81f0b420bc42ba83b10bb60ad424f481f8b46196c40f85770bb520563f489788a4b14ec4918536840f0044103842117a2168c11e800b18ee0ee446842078022150410385fb138a00bc1ac8895002215042dd884508f21494149865d143a20524e2c2070bf628044cdc0110a8216ec4228479052619741d6800914c60da44cd43ad87220eb4417489587e20fb429b45259022126c2138d8d11290d6629c83f50a75081e0088541040e14941ac499b86de337c57d43ad9b1a14ea1acc56f101629e428c4207802215045af82071022002c1d6857b06b125ce2178b7d18090abe5b482af068a0f3424f496d93d617924b2c1e502e925560048a62928706ec4238560927315342dc493780420f343fe49258a3a079428c4921844a09b458448358f3a1ee454087448d07074c0638a0119ae002a0e9c02b005a0742027c29513ed00460e9801102b6136c02789370d0600440ad84db009e24dc46241d38022056c26d804f0842074c5e886cb106a07ee21085a303f60ae43784805805a2012489c01f003a15f247cc76d044a1db44a4874491d72504463442f885e0b1241fc22512491ece3c787451a821db43d987590b3a20fa468c42119d6128a155c2251615056e3e082ab02b6013c25e8d230e5220de340854b94ae1dea1bfc29311a10aae3e0837f0022056c02784bd0556004c2a5878b0bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x1194044847c86bb1ddc015802f1a2615943f94333807e1dc4166c22b04f21f2c38187eb04c601fc547401980321e62116c02b0f6a002a05bc0850b221b2c60185f10602083c1058a190a7e30a405b800b095a08b42108a2f093a169c05687050d161dec54d8768845b00bc1c84133873e04ca101c20311d907ae2d3870510ea33ec2d3870510aa2a1a0e4c4cb15f90576015802f0b2215bc5048d1306ea31b469a8c5d02b900663068413089a00fc36580dd080e07ac23f85a70e061fac45f87b70ef609e411589c1000207242274001898e0c0c60a8001003107de42a8407089a1ddc27d8a7104f22ff4594822d169e1f741ae81f6856b02142fb42a184f216bc38587030dce1fac3f28c1483930e141c382b51032114205bc4290975006626384cb080e09e42d587050e061c3c42a868b0fd6186c06d86270c5a196405b877b0456294409988fb00321882099c2cd0666072415040198c4e18fc2d587050cea215400c85ad06b60184099890c89b70b3430344bb8aba30a42e78d0a882711340428c03041e16540178413000e2b5a209cc03089a083c2ca802f0a7e104c213839088271654601820f0a7e12ec015802f17da0d341c840859866136c3cc84df097a1b2c042860d0ef600fc00886410b221d541818667045609d4209871a89bf021401f801109be2b642fc87be8c83151440e44df807e00442c884df09b6083c1058b3d17ee158a042c60d0c82021218bc56f0cf2202a042c317007e12f426d81eb0d9603742d38703117e02143f587990f6e0c0c1c3838504f208ac4c04317807e12f426d86cb01ba169c38188bf062d021665887790ee6113c2288279010602143ee8503045a1f52320c7bd0b4e00fc26d86cb097a1c0c3f588bf0ef60c5c1bc8b3d02f20c0c13c84928c1b00fc3c5449791de3592209c6810d7609844738340856b104c2ce8279056a26021e1c9bf062d0ece015802f092d0e6e18f85f6855b09b413c876a812f025c3a141d1808a002a0b8cd45159a30d2062c3c309e502564e485da807f00fc04a87bc807f0ecc0e8839b007e05c4006841b145e1efc20d84a7018a0ab2270c105093a0e4c088884a876707442d3870510ea34740e887bf02e200fc006841b094e127424d82ad076202ec06280230fd2176c0b282c90dd6168c1118279192e1da2156c41b094e0ecc08282ad06da1d24405440b8b3a0a9201fc0950f7a00fc20587bf073735e42d34215842a1de201fc41b094e00fc64a85d50bb21fa407180ed09421bac580403f8816129c26d84bd02e202541cd83b1007e11ec2b480170dfa29cc2f780ed055d00fe0b884bd09b617a4205839b07620ee43db84e106aa00fa270cb0100d201cc3f48a928737129c20d8b1116020d543db803f8f32169c38188bf0e161b9c3518381125a1834482839b107600fc042859907c62e4a205c6cb186506a60b481a8856b0c343ef416582ca146a157c87d0046176c0f1851a842b26343dc417182e20abc26d82b5042a27a420d87e7093a2c9c08985ef103d0ad60b884db13d20abc50c841b05690abe2c484db0976102c409803082e30abc0b8821503a205c44f48a190b12106c3f38b27072217bc29b41718836168c2c484df09c21c240b88a29072234a42f7804515fd0abe0e8841b055e27a450c82b5855a27a459382158b1217c404a8214855f137c27082b50b121c2461981d1012a106c34383910c82001c1dc8acf055d1a1e68d85248c830e441a386410ad117be288805082e3137c27082b502e20dac2f74641883614541a3834d16222c0210ac4a70bfd07b61b5839482e3138426f8095124a14742928bc102e230cc415818918fd04ae43b8d1d0e2a1c8424c86890c362f9c1708a1f03da1cd204ac0950836085426d846f1066261c1c7838d16e217e40e885890b4627a41118b530096002c192889d103e344c095808d181216cc2b28015015601543df889319c1085604a841b0b12074432084df09c208540188cdf041a141444546418b1227a410c8a1907222cf429b8bb7041e2c1210ac1d1012a106c2d1858909be138438482b508922c44022868e83a3106c2d18bd10d9608f410a800b186607422f7c4df09c220522dbc1270669164e1a685368433164c4a6420585c2248204ac41b012a17e41028bd1100a1b2c018821589be163c205412b8256039c0758444840b1dec2db8205001a11d42df8295012a17e410a87690f7e09ac5fa847f05c21edc18187550a961b5433f8681043219d43458697048607b412245b7840a1b642db41ed85c231d468088bd024e04d40f645b7812a17e40bac1750f7d143e0038009047e25c20d6c031124606b2102c0950bf2137c27085e9040a1efc10a84750836143c2d18709088a01a4039823f108e344a287c77b08ea1bf45ed86fd083631f405687090941142e0348446842b11d420d8b7300ea0a4c544847505261f3402885be840b02542fc84bd09b6081426d8174840b1dfc3a2879d025223ec558868483d3004c28441758e821e643bd89031751025604a86cb0a16284c2f8858f0061025604a88810836190446d86f902ea17d42f8800d060216442dd832104d6044c2518cd30a1e154c2ac82f9040a08540f4814d1a3a12665fa871b0e4219dc30d882317cd081634a8b1317cd05d626f84e11256025444084e1025a190437c82f90026) (q (ReplayFast.packedGroup 6 0xd842a3854504022ccc20c836f13962d844db807300d2008c1ea836700162f4404a436f8bf211bc20c837508d21194044808b003a1fa41b780510ad10dbe00e87e909da0fbc5f9836e86eb00845cc895b02fa2d842e7832306e9062e11d818a86eb00844ad8b610b9e2e641b7c50f19f2002a100c54506c217e4237841906de2d842b485cf040220cc2348a331732156a100c36f16c2272c2a2846f00820d842d985d31a3205a420c8013145e28842fc83d10056064410081a486df15142a3835386a60d76237841906b90d8623784190e0e16f444085470a8a0a44020835306bb26c4419435388de106410b8333805a046445a8986842f30740468445000e12bc1b840418832111c63d8041000e20cc4bd846882fb11d420f850a82ab072404186090c620c2c0be821702aa2be431243218b42108c6c68256860b1d943d08409123d0b361a28c5a856b15142dd42a18b420d4a131c4e9000213ba119c5d707ae12d2116c433043310242038792842b085c18288628417107420f800a8407103c35b41f18f56103c0f840ab80ee0a4c23a8c37015507ee14a8b0e83ef08d412c8b6b00ee079401141f1889a294c35b4029830a19843318605005210442638383089d07ae2b789d103d60fd42998597173234920f5c55b0aba0d345cc8ce70a86147c0a086d718ee109464641c78b422aaa0d3c2e1061e232458387210cee1a0430d8243162a2bb20d1c681160d051e0a385a106b214e42c68553156e00c20cac5e90bd60472095c0010ac6052451e8c11005e00ac62840fb88ca11a427184e50096002c0188591144903e62c7858907250216423851f02de059c0e283cb004500fe07d8ac68033150c542400d91ba0982000c03f010a00640008011036e00344f4858906022864095854114122fbc07c842112223234233836f029a11cc28c856517ea06540d181a7170e269c24c41a790d61d720d1c771115a0e843af41958f1e2f743bf40f9800204ac01f80110b1214140db808513d2286407c839082570004042803f002216242f889e9001a06dc00c8ad117de04ac210849d08ce06542d88538832b068c32589b50ab904ae006803f0002021400885890be206dc4f48a190602006423f80f917de0c841c8810d167a14dc2a285b10b662c145dd8015015200140a2813f18be15744e383b10aca2fd46a0857d038e28ac0954133832a2d3207cc03f036e086400840db8a8a219204bcd051331003601f8001002202142c489ac80031ef40068001010a07ec6128cbb13bd00360068001010a006401888731266286407c8085054200360428019000200c404b80db001a286407cc117151d0036042803f0002006404b8031001a2b5438983b900fe022c07c82790f962fd4381870d0fd6193c48b828281f3108464640dd860632e2006c0db0b4e00fc00080850e061fac2fa8019012e0034210803118422e641c984e108fa001c00487fb0b9e06442b089a31682075c11f854b051e069a06dc0850032000404b8421006227a45eb83011432197c3fd85d30b9e323413c85ab0e0a1c3c33a868b0c361dec07c8768818f08dc4d140978842196c2bb81bb05de2df43f88ccb13c6002a000c085018e07dc0638085007e000406e85890be200642ff89e90062044c0868a190b121df43cd803f0f1a08cc1d881eb012e036c3b54097991a2b346c48d630fd203cc02a8071012d036e115879b080e09b406d813283d708b43d840db859619d406d8244826708ac33f820a81b7215433a836108610006099803f0002031c042847f092e07c415a800d042a080c06d877e826700fc00080c708fe0ad424b821503e207ac06dc279080e16ac38287030e1e215434587eb117e186c05b81c904560c0c4e080db04c6060c0c087db01061954099835a83d707ac3bf42b580020214150c589136508be0a2818c80030214063800103ef163c4a640018f320214063803f056a162400689d1056a162401f80c7054215fc23f85a703ee101c38188bf039200020fbc4070b4e1c0c45f81c90fd61c2c373870d0e0a1de43bb80b70fca14b40fb87df045e304a150c03f0b4e1c2c37385890afe1dc43c487870b3e14ac1c382a0856b031c00c8085056a1834166800d073211fc01f80c700320c8407a877b000300043db42cd810a0ad400c80c706422b4411983b114320c0413c85ab0e061fac166822b04150b3613c85ab0e061fac1c88b3d02f22d3413082670eba088c0408acd0e6a32342148d891b1a176c6a8825c846733146c484a2845b15bc44785ef0731082e4e0817915ad000613c85a70e0622fc05b87050fd61c340fb8a510542060c2948001068107de181830b0fb618c435281f6818f021401f80c7118a163c1db882718ba336425181a30182200a063c019010a082c2c78ccd0062074c0638cd7001608cc408420b810a00641cd85f70be200c41db882718ba336425185cf0cd5057631286210c12057404189ba816f0e1c05b415d8c5a180c04183e6816f131c1a04019810a00fc05b8011036e300c2ca820b135a17c400c84210766331c2b185410b62192c1e6857d08ce127400e8be8816f1ef4042859113660574042802f0d96164405b801913be0c0450c82cc82bb021401786cb0b2202dc006815d0032277c1808a190666108401f87790eee169c27d87050db60d7411683931096) (ReplayFast.packedGroup 6 0x8940db84b30cd617e410c8a530d860b6c3cf826d00f21b143598483128a00f407f8087068604ec32442db853e06dc33584b30bf2086452988551846200449386c3044a1b143598483067a0efc16d86d10d021aec556844f016a0df41d242db85b613cc05a83dd07491a5e48f873887cb0f94349469588f216e2182c695060a1cf234ac76906c61d0402e81290d5a10da335c78b0cd606dc34a869715ce0864573829513ba1ebc1b18c910d5622fc3cc89050f6d1a5e3c5866b036e12cc02387410ed21a9448f46958a8a0ad42dc829508f206dc25982b5052a1e2c33580470d2a1a5c18786a50bca1ca43578769120e1d02365c763123e1cea352c4090f491a5e3d584091a0d1a564518ccd0d1f228c2fa8c4b14951a1e5ef8ccc8cd712f433585f10cf326142fa466b8f82198e0db87a68cbf08944a44105820a342232dc6bb0d5e08641168d308c970dac28e4427884e217a22ac1c308a918de2808a7e835b077c01581ac8c53042c079462786e21f44005446388d2118c23246218a3614640b788868c1b34ec01845ef8b1210bc59e45cb805e162c5c1459f8a6e066c29f433f881e0cfa2cac44b0892106423d457981761282294c6f1076e1364210849b01ca162c50a86ef0fd219b2293c77911f61cfa25ac7a50f321da43a087bf097e257a090c7b702421d520d9c07f036510ee598884116690cfe26888c316610bf603882fc830308ac3f58bf90a4e060419f862a885f26d42b1429b894a35720ffc5e103fe17920f2c56f0baa14641e98ac483bb32ec2f983f70be9032e4e5843b189901ee1ea8442808f0bb411a81dd00f6001400380470196107c037825910b216d401081d986e2111a065c04700f608d44f880ca808f01ec0ee823505da0764539856f0b46001c02382590b6623f428c40cb819601ec002823505da2164010801d096a05c20ecc07b03ba08d4176841f00de255c12c816f0b6a272c22240cb80f6001c00281dd0bf206f420d85ca80f707742fc852d046a0bb403d88b30aca07642bc81e504ae096433d82c5085e22342aa81c3001605340db8327140a045c14d85b10b46108c1a7853701950a6e0a6859f0536032e29485950f261e7c3ca80cb0d25165652982190b2a1adc3a345958f16131c3a045298e7e16543dd429b8846119a0f2c1dd0af207640db807b116617e4296823505da0a442d981e504ba19ec162842f0aaa070c0c685a30a72002c2118529053516563cb84c70f1114a652988c70a1b143439441e5846a0bb40f28bb302e6278416283530a520024089801f064e158c01783ba8af301ec2b788b283b301ec45981dd05da076443e857900ee07dc59285b50a2e112a0ecc07b1166076445987e90aea01dc5d0453180ee1fa20ecc1dd05da16d42ba81f6812f110c22283d50f9101ee0ee85f90a5a08d417685cf0b762cfc03d89cb03b2097421d85a280f7025c0a081d9001601ec077853104b216cc5c0851880f701ec011825910b20f4c2d9851883bb0bb42ec859503ba00042ddc4a70379165617685d909d208d40028a030a630074077885883bb0bb42eb85d907ae13a411a8b3f03ba272c011809701de050442c452d846a0bb41498b5d04ae09640db807100ce14a40ec80230a5a175c1eb85d88a5b08d4176829304b2019c12b8b5d036e01c429481410016076401185f90a62165452987e9075e156c2bf85e1046a0bb4149825900e22d740db80670a52095c0a08595043214b22cfcb0f10da2eca2cac235052609640338593801608d421185a28ad731c42d14529846a0bb429445318bf21f02296c7290d5e08d4176829304b20154219878a8a5331244f0450b9766095a274c2ed10851386283834f0a750316062843089bf15bc56544db83c2087a265c9af0a61132659a84d114cd080e25f8202898f020458d8a96897710244418692893300740dd8c28892f111c1e989b687070e0c3ce446388c60464292447d88de0a4c055807515d1104e2828c190a7510461e9825d1a0a110425a43e7868a03c41f34407868a03c428f83e787a60d2431b8022878f10741b58449068a147a00dc87510aa10242e485c50862075406f83c700361bb442a840908620f1c1b1856a876310644db844706da12e20e3c419132e28bc2d1898b00160dac04281c6875b007425c439f828a08d419389ed058e0bac06642cf859e136a1cdc7c709861ea21c1c3830e890e663cf894b040107c60f88746870f164c44a8b7687071f1c6558382870b1d143ac87a90f3a04a444f800f010218a21c1c30f0bca1ca434086bb13e620321b9c84d0d250d0626488a510820d021a9c2c5057e044c58c421986a608643c14361861e2a521a9c21913b10806497873882d7134420788d0812b08941a94079918e0c3c1d68728808b11bc1b085f9012a13e4429820102d601e425784a708de10642d1837304ca13b408c8469071a0dc4223804518f50dce2378419130e20cc1c6804b06e231ea03cc16b012a13e4237885308322d844db8217068e0dc400f893100f10dbe394868115d9085e20c846908ca046410b416b812a0d841b7836d06d60dcc4db880b02d60584011806d0015080604a84f906c208041b7835d06e626dc1bac33318390dce4e585cf14150dbe04a836116c2272c2e7837286a70b2c44d890e8403025427c846f10a611bc1a98040812b))) (q (ReplayFast.packedGroup 6 0x21b42de87af00fa022c2308c6f0a7e04fc0a282ab0642096c07687f6855710643c584210f4a1da41d289b90bf21abc087cb070f7d01f620c878b08e621b43d783630d4a00542df84210f4a109403e80a7015201c4087846b071e14cc1b48d7b0bee12ec3e0419785561e2c0cb87a5081211cc02787af06fa1aac35287b709f618720cbc473009e00440cb85290c8200c2155c78b0e8209043e082e7055606dc3df87a504d20c122bdc0450af504f6187813c8af717ec383451388ea07ea0cbc42108e6022c0cb44e58a8a17ec43244e3846e1d2226fc7c100f21da222ec467021e028a22cc2910f9d115e1c68536862300042dd81b7105a176423a8c45062219f215ac29505690f6662089cb0af62d6a107c20f031d0e962fd83d90a820e921ecc78b0f821e941be87ff0d250e6e2d0814b0a2613620d6c5b90c5e15320d3c2250502069a046c769011a106421087c1035a1e2c18287a4835b10142108419011a02140d683d90f2106b63c583bf098606b41cd430589860c1221acb8911910f663a388851152241a0d6c2ab0e75067e0018734811b10640468405033e06b43438419033e0c041b241ad8bf206b43db85f906020f62208c433086201741aa84111afa1cf21ecc9a70ed20a0e34086770d5e0894412880905060b844ac8245119200d431987210c02186c0e642838e8a241c3c7419f833e138c63341ad8e3622643b4419f811a10642108425084631c42d08393033e17d42fb85f9035a11ac03f89cd19ae092c68e871b0c9a1a043b48abf0505092e40b8744835b17e400985b50b62164412581ad1b1a05140d784db043e158401083ba8497063c3df876907b205340a5882f0386092a1ecc2e1115d067e63885a108ae139401883d90be616e42de8a43033e0a5a1ecc4e50bd20da663881bf08a507ae2c78cfc811b023434789cf13d21094211845d09ca17a4694408d98e22f5c2f5808d030e3022046cbd70bd607ac21084190bf217b4212829710da1ecc1258ccd063e0e3c046846a84971c2468e871b0d5e19dc3b489a70eb21e2c4fe871883d716c422c8536810b09a42b7824b0a82021400881eb0c5e17e42d883d906d231c42118425086a339c05886d709b215741dd8597003e0f2c0158213019a335c4244435884631c42b784df16da2f4c47e89c914e50f662b78b9909be267c2ad436988ca11a408c8a3309da0fbc2ad41eb810a092c02384e90bf216cc2d881eb086a31c42d1846508d208e45aa4085849615042b7846f083205ec2d185f906d22d840208a21008e02121b4c54106d60d74025800b029202342b0855d00562dd2125c56f04d2202c1b483a508de10642df85a30496050c0e88c07002e19ea1d2c56f0a32202c4e88ce7008e2b221b4c56f0a32202c1b583690692274402386ca84d301142a384f904d20e9400985090ade202c28c836906921b2a1d2c547074a1d7a0f4c54709f207a21d2c0450a8e0e94644800a879f1cfc483876684d3011413483a5079e2d7c00543cf84d2011c022854705b60024356856f06d20f3c49b83d88ebf01144e84269808a09a23acc7750ee21cd4557875c8e9308e463b8c1a8e732b644ca811b03ba098a38cc73d0e621bec399432f87020cbc482464986061922389c73708121cea10bc46508d2085c08c8c1d088d09ee2ce8599081e1d3c39d827b0f45055653b81548e131e843a787630e7620fc3c2405380a6002a34bc5f3023617c209cc5030d8a04e4297441186c61cda18bc56f01620c5c208423384661762317c6970c5d1bf65248c708df3002450b46f18a8e219236ac37906fe1e641498a8b194e21b4282853b0ace084410f8413003205b40d785d10da9104620885da89d313a42b78b59108620e407880848acf15ec2b346ed94c6104c3f0838b19bd1b661fb82628dab027c12f432b98e2262a035c32b00d602f448c888c86570a4c19541ab8a8e004c0d5469f897e1a7a317c56f10861754078802303c6101c31746cb8ac2269436b8c4505b629ca356c54113a2202c2b78047188a14642ed8ce705b62b22352c54509f11a5e2ba85d510420f4c26f45078012141a33dc5190a36269436b83a707e2157211ecbd10b46298c11e836b001519ae1ac853b0a0e337c4aa418589f613fc0c2464984562a8c52844d98aba0fc42b042c5858a08d401781c1057e084c2d18453884610841e6c55d0ac60f341dd42c5846a136412b825917660afc162811308a600c226cc23509b2070c2b544d9857e0b141938113139a00c4271858f17be16d423583ed0ac5114e02180e10cf6033423784d9183d092612488c6889f113c22984bf144d167e03980f10889131e23a829300ea029a132c38f04ca261a247c96907920abc37543dd86c610c4357871b052217241648257091e1edc58785a30b1211642cf43a5847a2e5a16dc1b70966011c3b4878b036e12cc33585f905b61f043d383a508120efe48f8740874b26a439d42db8f160b6c0db84b30cd617e414a847313ee0e943d387c0874b06dc3e087a5118e1ca4357837d93721eba16dc1b7096619ac2fc804714a6086416d8d0706fa0e943c186b70e6d0e9652986cb0d2e2b6c39486af12121d021bec75f0e66131c3b042db836e12cc02382db0ed10c9e16282bf02260c9a16dc78b036e1e940db866b096617e404982db0e4e0cf634987c085b7) (q (ReplayFast.packedGroup 6 0x2ac1128475009e1edc0aa8b3b0f3213e4383875502fa05fc3df8157160d055635c86bb10ea1ca434987c10b7217e444c408981221da423a804f0f6e05543e080890a8e2b942fc87bf05c2172438d822d034d02260aa87c108fe02ac048876908ea013c3db87550a9a0db41b5851104721a1434e8b3b0f321064044800b179e03ec0a480f90ab908e63db817f08fe09b41128b4d174a0c34185807f06ba1e641c0840f097e0cbc26586c10afe18c41ed86c882af1edc34086bb174a2cec03f835d0f3105560558091009e0c3c2ee876904da08943db81570f32103c2688b3102aa1c9c3aa854714da1eba0abc5dd06ba01fc26184de821701cc2548444815711d408587bf0ad21e94048876901561d541378225009e055c2de817d8bf21f04261815482af042c3df80ab01221da423a804f02fa19fc33a815682fb1d543db817f0a962d3461785f907b224e20abc10b0f7e02443b480ab0eaa09bc112847502fa28842238055048a091c6c3814d02ae1dec3d783d910fa16cc290417d88ea042c3df856901221da4055875504de05f4112841d001608e4225805500e609141648c528473107425789cb0aee33e40dc84d90775042e0488769009e1edc08580010f4a081446480550e36187c0d3c6bb03432cec3cc410b81561d540488769034e1f02055c47515ca02443b4847501562f0c3d7804f0f6e13ec2238055044a06843df80450ad21e6408587a4839300043d241a181220722055c29501221da4112804f0f6e11d42028419083616f44fb87990f4a1ebc27d810b01561efa085c5f90f8230bc54140ab81221da43d7804f0f6e13ec19b409188ea01d4048810b0156111c2d0841d08b2002a055c091021601d414984750472168411b8b7310a6002c1e980ab07ce097a055c169034202ac011423980ea0a4c23a8bcb0c2e11640b4800b06960d9c2cf8022821711d400280070472107c0be8bc916e605b41e98626812301d41498475002a02ac4b384c702160a0423e80910e0208e41b6861711c2096a140c4c7052611d44b3810b02fa3204048422d88321efc23a822d190207ee0fd8446845b013c3d7835d011606f42bf81eb08ea013c3db87c10bf61b945728754837b1bac0de408981120d740be41bd91ee2d142ad40c7818e1ae20d1c1a3169905563e087b7185e231c0a7c941101104ce03e82ef0ff223fa03ecb430bb1013e0278281085a08b40a787ae809f01f40278ca902661aac42687c1146e1dec0de86930f4904ce0aa8133009e0b8c2d882e70f5e17ec140878b0ed204cc02787c100fa1e64296877b06121b541a042e780fa0554140878b150e1e62171c07d02aa0a043c5876905261e644368a870f5d0aae17a8a2c85031da4131c29300fa11d4289886d002a1c020aac04f00fa05543d7822d04c61f043cc87a509a20f943c542638a8204cc02781bd13a217ea116c241009e1f0403e84750a260894436826b0f3208b40bc8b1d15d908b62a0866a82ab05540a7c07d009e1e2c0a787bf1952144c3aa828102ae1f043cc8093044a30bc11682c905be098c3d28693150601e439484fd09fe020c33b86030d4e091a131c475094e005c0398c52845b055c391895882ab0d8c03e89270f31053e099804f111104ce027807d01461ebc099826b052a0a4c3e08c2f0ed208943aa815705ce1efc3cc8ca910c20c443d2840f15062cc426f84fd09fe1ca4396872f0cca1aec369861b09ae0552099c07d01461ebc55d878b06c6013c3e087991642232a027c07d009e0ad42c48ad9132a1ce434b831d0c1a098c1f788268147211432e854108ea235c3768a690cd5013e00085f9009e053c14f87a50f7e04cc116871b0e3e1aec369807d0f3212fc597807f014508b646485c90ed20b241498b5c8147144c27a811f002a028c26381fb80aa07261028768826701f43d287bf0f3212fc2078132829f013c14f80010f4a17e43df807d0f3212fc207847502671e2c06386b90d9e2cbc1e181c905aa29dc04189270d561abc34d871b090a172405a82e3154d031e3c587a50f7e215400d822c809f00043d285f90f7e01f43cc84bf0ef6013c23a878b0cce1c6c38f86af0d761b4c1e18926809f17e43df877b05a200043d28523018e089c464871b0e4219dc340861b03f61ebc436804f04d61d541d08303029e04ca0fdc0010f4a17e43df877b05a2031c464871b0cee1bec0fd8754818f1efc03e8799097e1da44588293002a21b42e4871b0e3e1c0435786bb0da60f0c493878a80fb01f406380010f4a0aac2a085450f5e1d5400a83a50f7e09d41d8877b05521c6c357867706fa1bec3c5847d0ed10ec62d1898b04461da40ab82e6874b031c2fc8bd68557031c23982ab060b17e42dc42ab89f20dfc3b482250f7e01f4063800104da0b844ba814d124201542398755002a055c3d782ab0a36147441783d504ca26dc1d880eb0146168c2c48a251ac1031e3e0807d08e60c141bf88b10a8200543d7847d0f160d8c25d87a5018e268c178898916a631dc37b430588e61f0403e86a510c20e541c6846508d212f403f84de855700241c6841280fb11cc210841908461a9403e826b05261da411282ab108a0e9442285410ed217e441787bf029a0b9e4b588c885571ebc17382ab17ad0b9e20c878b0f820d8c20c878b084212ec3d2407d8d4a31c421285a108e6) (ReplayFast.packedGroup 6 0x7745e6856f0aca029405485f30be2158c08d81be8123006c2d184050fc6000c423856f0aca024413580a902ce1be4623841905921efc0538adc8153168c2028c71070a171438d80a78d021aec3a585270702113a052c5a30ade16442aa818f014a31c40ba40a582ce052a051c78f0ee21c4439b40918036168c2df8a8b18e211e4036c99712e2002a027c06d0ae22da4048832b0e3a000c423856f0aca028c05283010706294c02781f1073102961c18a5309ce08d42b2888d057e02f405c81c10aae15540058031069e0fe42e283fb0395028e4c5806c812308d40e1816713c63344193406d8ade15942fd86f10f7e171441b871a809f235460740038ae600040278003014a01b4048815a80db15cc0278003014a02442a0806d000215bc2fd80a30d29029605285650fb20bea048c41b014e28e2036c42100da0ee468a838d1a860834275406d96a2268a001c0010ade013c001806d01221f0c65e80c10ed901b600180a9083615cc02780a7094a000442385410b46043c0a3823f017e01b466984450dc2042427740918ade02a420d804f0002211c2b280ab021611c405d8091018e338c07b8c4e81231f146528090818f16ac57a87030ede34843b040bb8efa2eac3ae40ab8002013c2b280ab19ca09fc4b040ab8ae602a4252841b000615c42b78b6f0156051c2d140ab8ae6013c05480a7094a106c001884701d2002c05f806d19a6111423d851516c61492054c56f009e159405580c701521f0c3be876b0f1a04e43a140a98aca15bc000804f018e000c2a080bb197a02a43c087910e8e1d6c3b7828700ba1f5a054c66f19de02a43ae85c500ba1c6c3578677086e29d432f40bb8aca15bc02780010006031c2b98541021e211c32080310176050423c8b5f0842268c26e82231a2a128c24e882f0016154c075814d0096302408e81790602053c3c7876d0e8a23e41388868829f171438d8681134e09820a0c5fb108904e602e86e8818f031c0558001009e006c672410f876e162c2178358818f02ac06380028213211c05d8579093a154c28a850481d30edc2e540c78f7a15bc00085fb056902ae2b78565015625fc3b640ab800215bc001804f015632f4060c77f0f8e088413985ab0e0621343f585e314a215fc0bc8c7e815715945d540038ade013c00187bf0aca25f45794003800215bc02785650f7e1f043de877b0ed2056c5e280030e2a151c2bd884d1952348a054c19f0e65029e20d83b906d60a6a048c7c30ed61f143be831505ae25b2027c04f012206da027c04f097a159405280a70b8a1c5442680010f8a336c2f240a792de0292048c847018215cc04840a58ade1efa048c41b094a014625083b90729013e0288847018200042b9856f0aca334c2138177180e013c66b845503860c0416480f101da03a424e8421014e1e3c3ce87c3195609e430c807f0122029c1c184770149029e05387c519c61732053c96d15e60b4a048c26b053205840a58179012216ac3e181a30ed5024638287030fd61c5c17287c6809f211c0608427180e15cc2b78105009e002c1a280ef08521a0a028c847018215c45b484550c21013e0828c5d076e128c07280c900460ea4005402f889a12fc0e48ca8804b1bbc2f7401b80a2006c239804f00221edc3c587990f4a0e0459c86b910aa249c1af8357097e1aec36886bd0dce07cc27983ff0d8610243598483027200dc537401b804a1f0400d804f00a200443d2878b0f6e30bc048869309761e643948363005e1a043d7876903d214b42a540258036014402785f915ca23640d6401b809e014400887a50f6e029c35c81a1004a0dfc3b484f9044a006a053c855009e014400887a50f161efc033c40900cd009602880250f32013c3db80110f4a031c59d402580a21e2c012804f0f6e00443d287bf0812029c2a387af065a088c11283dd0ed1029e01280510f16013c3db80110f4a1efc2048755002a05fc13a80890ed20a4c00d82230b3608ac19d877b0cfe1b8c4a3857f10261c94054898b00fe117c59b82668037013c3db80510f1600443d287bf0eaa02243b4829304ea05fc00a801b16461aac35787eb0e36152c40485c90602262c16489e318e1006e027805100221e943c58055003606cc053408984ea10241708225119210d44ba871b00be01643578633172a14040a94067803610ca017c2250f821e940cb84c30eaa1794137814e804b1f04027805100221e943c587bf0f6e02243b48293185e02443cc802f118e0ef4012872705921dec36182350d660964056806708aa164a017c04f00a21e2c00887a50f7e30bc3db87c101221e640448769097a134c26a802f08ce01fc4c5877b120202ac2c186308157199c48081810e2900be2d0842318e200bc1c9846b011600c41b48a4302be059c2a6402f98e20a4c01785a1015606e40a081c304b60bf412b40ab8b420e6c0a5815f0a9900be017802d084a31c421185a1002236340a2839f0642327c37984d8812313441988b3081131f04027805100221e943c587bf08121edc464871b0d020b62028c04f0f6e11d40488769015602243d2841b021605540288cff0f5e13ec08487e90dba043a0aac475009e1edc048876901121e940008c2f02aa1efc2fd81a30b8205fc14a875482ab11d404487a50836042c00080ab009e129c3f4848e81130224048876904da)))) (q (q (ReplayFast.packedGroup 6 0x17c3f742e398160e4c1fa855a85c30e244ed418b895e272c2538c451762062a0dcc4af1396129c0dc81ac856b2d8415a89b685b30f2c2ad42d7883211bc5b08a21097105862a3810d014e146c28c816106d60b4e60380c8859b0a8460342c1897a127c52942b586ea0d72153c33306b90a6e1e9829992b6046214ac20b0891032e065820a80af106402b428780420eb207bc00301ed0a0e1478c848503002c222427f808a0a5c438427b8b9e33dc3f44273805e1e62116c5a1045905de03a828f02da05da101c7410f32080c3d2427186de1a4a137c9a50a3d074e137841b03a60ee455b84a503760c8c0f38aea84df106c1ca426b8a16157212fc8090c01095e16f85b684971d842078762848f219c3db41f583ea1e5a11fcb65064d02063cb87a30e7e0204264423984721e6200bc4a71a8a14c400b423993561d020cec729127e1aec15388a70e79066e5b683cb035904e6050869f0f3104865a9853f08ae2eec0ce819b04bd042e2b183ef079903d637e898a817b04843d740b796a6095a024c04908d102ae18f82bf03760b0405c802313c602f419c8139140a27a400080f50fd2156c2eb857f0bf208e411f89cb07a61edc4f185a318e2169c38286c3080a0b0405680ab0f0a22e43c140ab93c6168c63885a70e0622fc3828855080a0afc0dd82c1015a10c4219805501562c9412c80b7053a05b41b1810a816f015412c8cdd172205ca055c5a70e0a215438188bf0fd61c2c37386c30156091c3cc40ab8ec61e4c4f38801044a02dc30480ab1825091e25f86b2847f02e46294239863e0b0405c87e90bae17e43de4139838606ec05e80b9075e008a08bc9ef12ca1572086c001021a1e92087c30113d1043605085450b1214e43208187021a080c3cc410d8b1214dc000810f08ae31c45268c6b13d2045c409830115a2043419284730ef6083c64684b3134e092c11181d105a21da464d82f901e62c2405186af0822102409c423182de11241b6836b159a3262116cbcb02be082a110c80b0ace15bc28c89a50792339c4e58d44819f0e3429f8465019e11a2107c5a318e20d3c1c883ed0dde172a0a0c14115f5083627e86c483eb13ec3ca409580aa02520f9c971001507c600087c083bb131457b41d989fe08c431541cb8ade210c05885d5080e23f20dfcd590ba906ce0348446835b00240cf41ab8e8223ec3cc41a7883a111422180730fd2310a0d1c09b06b9054637c856a82331064237898708d204640a841a182260012036c23500da070c3fb8454833f15742b083f10775045e29b838f08ce17dc08b881e821f0c142fc89ad019a1a5c451845b021d066613b80a481ab035434c419781421e943cc876903ea227a0cac3ef0ac506062a0851882ff268c5a984e307720e3417882a082ef096c12f83c716a505be4e582f30962272c43e816f02ee09745a9817d86d6147a0bbc9cb02de12c443e84410a3d056e26083fd09e5055e2f885f3063a29320aac7a501422abc3b44151983a35ac0ec414f81da0b0a0a5c4e90c5d051e48a879882830d1c53141398e7601743c2412b82fe192208dcd6108b9044629781fd0a55043e44e853c821729946bb404980920444002404980920444047410989aa0c4c2f240fd945e002a07dc475173d03e603e82cd16b103de4d2849481a305440688a6081d329140b3820a81bb133c07e406790aa019a068c5990b3a0fa2067c11918dd03362fc85f28193082c2d140c7800203ea061c0dd0ef101ae226806a812b09b404a409d88460272012c5890049030620d810a817f08dc22c406f8b12156a005c06f001502f6061800a80cb0194005406980d2002a05dc0c90015010e021800a806700cc0054007800e033a047c0070199023600380d0809f001c0474005800a0332025c56f0006013c04f856f0f7e012c2a384f90aca15bc001804f014e1edc04685a304461e2c3b480bb16161cea05dc9a7081217145f8871b077e140c28086af0506131426088010c1202ae1858630814f012c2a3804f000615c405380ab09f211bc020836b06ba15ec5e78ae301f502ae0258bc3009e000c2b784b4814f012c02780030ade10645e184b48143006c3a04089879e1e22025c56f0096013c61787bf0f6e1da43aa817f0345012e2b780030096013c3df87b70f161da43aa80890f49027e00d84b4813b2934232404b8006211c2b8809d179e10642378a2106ba0dac025800b01f6052460580f90ac502760278003003602743cc404d809a023a04ecca104f612fc3a787a303321cea035c90511e5013e0358235009e15cc42380a7052214240b681ab13ee1bc42a381e90142027404f825f178614740718ce7025602a62c8858f032a00c2053c01b0ade01ac11a8a2b014b1efc3bd874101230c0c388406b8122013c2b88b69014a006c2d184050fc6000c2b9856f0aca01ac44689e30bee1f2463884bd04b209ac1c280a70e7e1adc3cb40a78f32184c482406b814e15c4027809108062da405285a30fc6000c423856f041e0c7c18e85ed116e00c403684b300d6002c1a7835107f1029e02780910ade15c45b480a50036168c20287e30006211c2b285f30be2083c18f831d097a22dc096803118e201b41f784b30ac620d415d80f300aa196c46640a58b22163c2aa8031063e0afa048c01b0fc6013c0488d110b6609ac2b880030b46) (q (ReplayFast.packedGroup 6 0x13408e410d829e301c013834700da070408b8031057a08d40288a49021606ec10581610892110c23a8397009a2e7c0ff811d003e139c2f9810d028215f20b0c14f180e009c1a3806d0382045c01882bd046a0144524810b0376082c1eb8161004611d40758397009a047427385f3021a19b40a0c5b10281009e0368557029e301c3a982a1037a053c603806d0aae1d4c0dd82a106ce008c0e0811700620af411a80511492042c10580cd02660a54273813d009a004c08e80e7088a16d42d8802715f62caa09ec475034d045e08b8565029e301c03681bb00a22924105813d068e0fcc22485f713961f043df827311a504f60368557029e301c0288a4902161d4c1508367027a170c0de413d8f7e03342738ce8822f01b42ab814f057a301c11a80511492042c3d281c10376082c02a813d019a04cc14a856f0fd215d410f82c109ce1f0408b807319d20de41a3838b0026110c6a988c70b6a1ca40d286bb13f6063209ec06d0aca053c603823500a22924085820b0f7e23dc51d85f70f82295409e8768831b1d843cb87950e9a07d441e41618886288c1eb82d8829f014452480c8821707040dd81d3129e129401883ef15a634dc15e8b8c80db0144524806d01761aa460340bb92e202ec163406d80a22924036810b022725c402182c68217042c03680511492082c11a8c070ac60d242218475173e2ad40a7410b80a22d1c089855d0fd212e2036c10b00da044e1eb83cb0abd01b6028810b168e01b2085c0511492082c22481ed111501b60288a4904160e5461488f709721122028c05100da0ae4064406d80a20aec5e8841b057225c40d0801f033e044c17183cd0216328c175816080a30c04028806d05a62f4420c819682c3244c025816103190bd60e1834503350b4e02882d312e20adc17a832505c6158c1a683b5130e333427642f580da0144178c301032d0bae2fc813285cf11bc24b406d80a21e94023830113161014105841908aa0b24175806d0afe0b8c18f87c10bc61c9c43a86c305ca2db41d1827309050b9645587be85c707ac58c40518836074c0008b1900a2106c2528d4f072904de17f813683ef2da40fb4233940e08ca0aac1550f150b7e22180fb089101a60348c68850b0a1457842cf85be0912118c44904620db428b8d4484cf2d340fcc1791679037e0fc86390072018406f85b6807300e454e41f98c8618b40fc81fd04cd0b162d689a1081a191a157c07519b90aa62ed82c9192d0a5609985cf05290a962ed82958aba06ec4e5428198e2070c26c418b8962062a135c7e90ba2311a129c9e319ae04540718004843b0fdc40784ec84232da41b6851f02ce095414a4069834e01a2101c20b10fe080a103c23b148d080e105828083d3074c5968c0701760b1c5698c60839b21c420c846f0082111c129851c835b1114221807306da0aba0ccc655006d060e0c1830b04c1063e20084f1059e0cd20c0c5911499037638686d30e06213406e4145839e073410e40c78e4e231a053c36d06d6106400080a70b460b8c06341378386278c10381ac804f045c2ad84db035d000e00d87410b86066409b8145004e000c0f4804b0301000e00d81370f6e0514013800300021e9420487af06fa0cb427d83630d5e088c11586df0e361dec0a685c9059232b416241818656070c45b855d0422063a0a9c3a316d90516001803f8002006c10140278ed2006c01f8027000600043d28409044a232438d86af0cee18cc0a28aaf0862308c4008bd50a02151c1af81530e61051609b867705ca2f5201fc137044a2c2c00d873e804f04dc3db800300021e9409b8145089a1da401384fb044a000c00087a508121694050402788121eb44bc802704da0814585871b0e2a1c8402c86810c661a6c30d85010a06181430486450cae0604242826b007e0c3463a426b810e2afc01b41818c8a130426287db010e26ea0a2c01b085a09cc4034137803604dc0018001040504de09b810d000504de135800300021e942c481450b66150409b88a906f905160018589085a051422b85370a2a06044f4426b97ae000a0a2c26b071a0e3c001801b000216fc14b84e30b120f342d18539028a31c2135c0030b1214da0c0c001076614dc29c89bd1776168c2158145071e114a09bc5c90b8a0aa401382c90aca08d413540d7925e0282013c8c90ed1000e216802705ce1e940018010806f00dc06b80b4804f1f042e1842d026e0b9c3d28011036e06043bd83610e4221d4452861b054a1e541158ba908421cf4239802704ea09b43a884e50ec90a963e082e70f4a060438f86d30e2a1a2438d86af085a06dc1b0877b026e0d8c1f088df063210c421b859d081a0b44152863d05450b9e19e81378e4e21d40c081370f49060621681b7055104de3e0872710ea17242e281d50d861ca435784090986120c24283c101b226e409b40f7828a0f32001c1b7000603dc673818080bb09dc18187110f7e08ac204813904d21ebc1b184bb0f8217e419687b701b61da46c3805c85af1cdc39e87130659017602e885683ff039c0974109821207fc3ed422f99460f3202dc7db00fe016c3034209841208ba153c2d7037a0a9c0f542d780020b5c5b08021079619b42ad8d250b1e2934018808b106508de11b8b8a831b15042c483b30a0a263c5048c0b0ab631640c642e5829a012c28d405f80b2) (ReplayFast.packedGroup 6 0x35a407e402d844a0f7a013c46f08320b9c14c8446801318ec0434005801200143df80030f1500260168005001200f43e08047004d00f62fc803782ae26140c085f4805b12f4016804d0f8100b60028662805307bc0144027918e06dc0134009801200140db802d006e17e43db8a6b00dd00de0218051000a06dc10c87a5053e1f04112826d118e01e412489450e521c9c09d86770d861214241803d01fe0d0c3048657006e0b3c05a4043808e1da2016c051000a06dc00480470ed2089402185f90bae0b240164051800a06dc25e8a53009b26b42fc86788087148c3d287c100a218dc063402d84e6006c25b4009800a01ac0df804700121fe40db802d0466168c63881b705e100b63f4806b037e03942b787f90b4201342aa82c3042626140368073005a0fdc1fa804280e7154c603800500e6165a036c005036e1e9402687e900d606fc07287f90aaa0b0c4c287c10602154c603856f00da1e641bc833e809b301c19c822300d6001402381b700f6013402885f3135a0adc0ca8ccc809b01ec60380090ff2001403581bf05b61fa40728081008e06dc29f834d0ac6070415b80cd009901ee60380090ff2001403581bf05b61fa4072808118e601ea040c209137a0b0a03dc00500d606fc16d856f008e2e9c2a685b908e60a5a039c38d00db0ddc150406b800a17e402381b70f4a1f042618027118d013619c87c10f4a01343fa8050809b01341bc816b0f31014652982190f82006c46389a70e521abc34086bb01121e64576845115422062026cb050a6d010e232846d08e60f42004c005036e00240e180430ff21fa44f1845501ca02e40df85f905c608ba021c005036e070c3d2819b0baa17e43e084c3000a06dc0e1819b0baa17e43e080470452009e39486af02a9001602880270afe0134202841b0f4a082c4f18cd701c602b400282eb0fd21f043348b6d11be0e8c55c8726800b0144026820b083601b40218273009a106c3d280510416335c4f180ad0592094c20280270afe00142fa87c10bc21c9c43a86c305ca054c245400580a2013410589e300861efc139841b0f4a335c05682c9080a00142b285c70e2a1a6c242400580a2013410589e305d2010c139841b0f4a335c0718005005a02b417a841d0b4210145b682110746122c36386c30d761b3c0398475087216d42d88391017e096c5cd853b00d60802039c051009a082c66b80ad08361e94202804304e62db41d1848b0d8e1aec4f180e3000a00b41d382f5004e112c128807504aa16fc1038535028d01b666b89e301c604da026c395009a01444b882bd00da15841a48073168e2aca039c04d12e20af4036856106920ebc1d18bd1013608d405682df0f4a010c013857f09720bac3e08a53090e1afc2f0406d80a201344b882bd00da2d1c3f483d70aca010c013857f0f7e09cc25c896303e101b64b88235009a01b4224844301c203ea036c565009a25c411a8bd106ce0dac1a3896500da1fa401181e100e6111402a807b046a013405680430f7e09cc2fd80010f4a171438a869b090a0814125407b92e208d45cf8043004e15fc02885b915ca15342c5858d0062074c139807a80e725c411a804d17a2010c013857f00a211d4139807300f6074c36c810480f71efc04781150b8a17d438a887b0f8101ce00985b50b6206bc3b48afb13f101b60138553009a08d40218aa9017207ac3e0830f032d01360138051072a25c411a804d0aaa0b0c0f383450ff201b41b3836b0af901b6224844301da03ea026c051072a25c45e8806d013e01cc223844900f611d4026407b810204ca039c36700f6008a026c09b008609cc0268971046a009c2bf8051087a12e414387fd075e349416683f5072e16243e0808b00e5027e1ca806d12e208d400d8b9e8137042c3f840818ba627944e5406d80a20e544b8823517a2010c03680ed01de07a42ed809e80e709cc2bf87c109ce0474018858b0bc202040ce879880db0144013839500da0d242ac8b47089101b61ca8971046a2f440218561021601b423a807305d612d2039c04300a2009c1ca806d08ea01345e88561021625c41588d250afe1f042738a5300e603cc045c11f114101ce21e80eb059a0474414406d97a20e542b0810b003a25c411a8043088a272c04f4043804e10640368043072a10642378a21003e0dac1a483470232349423484650182027404583f709d9010e20c839508322f44036807300460b9c021802712e20d9c1d78235059a0b8469285e7173e0e34018808b1066060410e4043808625c41d78cec80e701b420c8bd108de01440dd8073088626dc089807b980e0d24191407380a21064237806d00920bbc0dd802100e62a4460387f1097101ce028841908de01b402482ef037600845e882b3017612e2024c1bb057e0b0c60383230fe20d34024406d883211bc013805100f6155449a898b072a0b0c03680230fd21efc03981fb08de10641a3846509220a1a039c46f0832110c4db8347156a11a4232809b0302330a036c01d168e025a013c0511492082c03681bb029e301c013846f01ce01ec0118a2106d60d1c08c807300ae272c0de407b87ae01ea073c55b0fa60ebc5108022804f01b40a782b1046a0144524810b004e0a9404f402780da053c15e8c0700a2292408581c10416045c0188027068e043406682950fd2139c224813d01ce))) (q (q (ReplayFast.packedGroup 6 0x1e021806d0042272c257816f0aee035c0038075017a02fc00885af0e061fac0098235014a152a009c04b0041002e05581eb0931001e005806d0042010c0b780d70b5e1c0c3f584b1025e004c4e58577037203e4065808900d6014c5a98007002e00fc00a804d0056064402781a90a95013e0eb855d015201fc38187eb123a1dea026c3d103d631e40da8c28807f2d4c2c4838d185206d40904017807e013c22380a90fa5002e036802102de004c4e58577037210fc005804d179e005c04d824d069a0e342ad80150afe0404039404d808601b401085af0e061fac02680ce80a709740b1805280d705bc25789cb00d601da029c05304b901de11a8cf500a705a4029404d846a012e06585a28043035c02580d7039229cc2ed80f9008601b444885af0e0622fc010804d041630f4135822d027e00442708025994e2ce2010ca730bb61594021806d01ae22442d787050db61c0c45f81c906aa00840128be50f6d00963ca8b3b0f59008653985db168a0d1c37580210049012e0e48c5300ee176c53980c70096030402e8347179e025c632802b025a023407940d7808a03e2067c1ab0ef5030601f80c0819b130c49e40c78bb6314c5a2807700b9030602e844506962d1205fcc8108e21bac1b88347149e0272052c06f0b120e1a04bc9cd0c520f42025c2ed046a22cc0558c530aee15d40fb812d00ee012c0798cf502be082c04b8bcf007d00864488075046a02941578021173600442838172817b0bcc14140bb820e040a04cc4c3112d018e01c8062800b32041b58b53083211c46408b7307a6026468280e502ce001205cc25904ba05b402540b79882175c0438c44810b02142d140b5805e000449440a7824e048c31140a585da08d45d640a38d861a2c55e80af081502860948740813f31c41408ccd13c5011e13c8275008d003e2cc800e8137106410b4021804205c200ec01d1285026623f84b8800f11fc003408d88fe023204ac47f0775024624e87a4811f12a43d2408b895a1e92044c4a70f49021e25587a4810b10843d2408188361e92007c59b001d01ee2cd825e80e702f4021400598e20012038c20b036501b613c804280d708ec0c5406589361e92002cd610009000600082ac80bb00042ca405380021bfa028c00119b50136000848c8097000414e404780021d5a022c0010bf9010e00087bc808300042ff403f800211ea01ec0010f3500be000876a804f00043a1401b8002153a00ac0010a91004600085508007000c448400f89fa13fc0ae400580ca014a001cc8107a60abc5e58b3316d230b2000c00100061f02000c0010f32009c002877b0596003c0504003807e000600d8001000600143bd830306c9000e22680110a46010400180450bf6010a001c0050ef6004422685230082000a008c7b7004e004420c846f000221142a0826508c60e3401787bf008a09fc46781ad002a11044e584b10b9e059408d402f800a1dec136809101410046008802780021da2008c0050ef6006c050802702520252007c30914b5000e3378001800a1dec1158001001e004400d8003009609dc01740038036004c00780010022000c0428509029617e45298046805f000400d800f002200143bd87a50456012c01e802e80970b5c39f403d800a1dec204805d0f6e091c0958754805f003c3c540038f7e00bc00188ac801f006c000800f007a011420c8085145e153401388711ad2002a01ec00f01f217e4025400f807a003a025c01b04721f0201ec03d003621bc148806a807b00f42fd40478f8200141b08a2b11d6012a01ec01b0002001401e8174802f093c0f9400f8f7e09cc002877b05a2257409480a0800300140368001002e15fc0238545001e1504149895304c617e40bf83610f821e9426188c70e4e1a2c0268c29003a01c4155404d800a1dec11581b104122ecc1518c73059202da007c06d0002005c0238545010a013400740478afe001409284570a720e3c5a989a301ee083a00bc00100da005c134854109c601440a84017800201b40398045008e005a026c41908de28bc0138217071a002a00bc46f0832005c3d2804d01f205e42d185f9044609c43e04017894e005c517820280e701b400d8013014200143bd800f0522036c2a285f906c21f0411582770c6a05e432081de801f1ebc000878b06c6011c3aa817f0f4a0df4050800f000a1dec35886b510aa1a8c328861b0d9e297c04c821501ae0ffc3ed8303031d0006000879880db00043cc801b00da1514035406d8f7e000c002877b06fe01b414888710e6e0c0c456871080db0dfc035ca2b000a0292017c7bf000600143bd830301450006226806b000208643d2800502721dea000c01b00d600043e0802f089a00143bd850d146d01ae0028263089a1dec03580f90bf21f0447287290d0206aa035c00504c611340ba40518a8203a40b785a304622d4c127864a809b106423780cf1919012e002877b04562d24366821b0e95011e050828b0ea901063cc803d8002001420c846f007a011402382b5050e012c013866d01de110425c8041079628bc0e2404b88de151c05381cc808f01145e182a6808711bc437870715ce0a44021854705360102021c46f083211145b081a3056900f6002841908de00f402580a7179e2884223851f0286071c28781d0807b11bc20c854d060a21c41538027052e) (ReplayFast.packedGroup 6 0x3c00085ab0e0a19d4008885503920054204843106aa001c058814d04860b74164890d0ade318c02c870d0da6077400687030fd61c2c37385dd0f6e1dec0c187ed0026279c1ad83db02b600c402f80ab0672301a009c013018a13d427983e3014d003e00587f4800f00440058009000e15bc2c4806f19ce260c0074011803a010a005c043001200740e480070ade004400a84090016006411088e306aa02c40b6801a801700240e480150812001c00e856f0022002c2d387050e061b0c3f588e306aa09bc05883a302da011c5e3874a801700240e48015081200742b78241053e0bb411a87ed001602ac13c831703d600c42d581670b5a156c1da83ab0e0a00cc02a83a300461b0c05c80d30126018431c865309110066176809f131500462c4806f003215741048b3d069a339c008891a803b1ebc00a80091802072200ac0070f15004e1f585868013010c0228009002615fc00384e9000215bc2ea884301e21f0404c801505ee078c0e540138ade175442180f10aba156c0ed899c801b2a3461140098f820034004800110a1002600687c100121da4003878b000216a4382870f0c361c0c42680450f5e1edc6008013146e1dec0df808b010e311450140138b06160426785df01a2095c0a2868c801b01143e080070f16169c381870d109a1b4c1f0800c801301143e08007001213a40f285430cde003c2bf8951002a1dea007c56f0aba156c36b8ce7016100362d387050d86003418d8699098623c43598199021100365ac808b010e3032004c6f50f82004c00b80070f161f2c387861b0e1a1b4c38187eb0e161a8c382857f0f5e148c3e085c3185e01b4006817903fa14fc1bc8bff04fa00242008585039e133c16a856c801b01b461787c109262ef40078768801315fc3d780090019005e1ce87c0801b215436d8ae10fe600e42cc859b153219840064015988202dc045887c802730bc2f1400f846a0bb44c5800f18e2070c1a9401196a631542b5400f931603d46388ca30386114a006c2610d8a00340c28193002100263d789ff0b3a274a003c043001215bc0078015000e1da40e48001085a1dec11382cb0b561c14381870f0cea1a2c3f5861b048a090c0a680b102fa0db400e87b70026005a00ec1c90b1201bc2ae809503620fbc08782a2802b00241ec8007001e1da40e480010ade00542c485eb003a10141058c3d0386158466b88f5097e0e8c0568ab90e0900562b78baf0932082c4e58014803b1da400a801d003608f200ac56f002900762b781c9139612bc0dd801d1b0613641b58094802b176c622836d044a0aa2007c009008a05ea004c043001e001c0048769039210b4000801f002a1ddc3d68227059616a440d87050e061c3c3f5861b0eee19d448682271a7e005e00b86a1007201ea00bc2cb044e19d434586370d8a24341228a9b0546105c24080af026a1854305863f00750056007800717ea007c00080090ed2072421685a90e0a1c3c33a868b0c3600543628417082a005a00ac4fb09fa1de406183030596024c12b8014803f1ebc003800f0012007c0e48415082e00043b4842d002e16a200fc007001e002428780010ed210b40108419003e00cc2d4870517ea083400b4021800e003c00480010ed2148c01081c8803f168c2c481c902922edc6148563003e0fb404a40218b561c3c30d8703117e1fac139877b0f3229741658307051207644e180830051005e38286750e1e186c3bd80131b0e095c50f802c801f010c007820b0012001c0008c3d0b521c0c45f81c916720de46538b3d0b12061c0088536801f010c3d7800f0012005c238844d02662f4413d8069139612c42e981bb0092008466682e100e1005e0048007000200940078769039217742d4870d0da6193c38187eb0e161b9c38286750db602843a087b7044a060c00b83c509f6056427a84c500b6014a012c00f0012168c2c48c0710260e3422b8c7300220624526809d08e21a42007c0430f5e001c0048001001e1e642d48703117e00940e4400f8012001c00087690f32009c2d4870d0da61c0c45f87eb0e0a19d40e4840f165e02ec530802b0b460e541118339050a1b14041830b001e18140ad87da8057049c47440278b521c0c45f87eb0f32072459c837904cd005654d80b3005900263e08007000200540048419007a001c017820b026219a40408051114a10ec19f822501061ca4396872f06f619dc369861b0c121a8453b82570c490056004804b010100263e0802b007e001c00a8027000210b4003844d09861dec184802f0596231c02680d50e521c9c39780790d02028c30d803500c619c4004402780960056003803f0112005425e802b00022fd41b0804f005e1dec1658a3710621ca4013867713ea015a029c4bd098a11b41bc852b0222161a027c03f000e022400a84bd1275005600a809100ca11c455a86eb00b9013605a83730ce5012e0038001019900fe00387c1008a00fc04489cb096201f40ed80430002216c5ce857f185100fe015804500fa17543f480ed01c6112437582c100861f041b0884e8057011409940218dd6158200ac0810e560192003c00705da004c0038acd095e0054448879900da001c02180d70b5e0bb438188bf0fd6072459c8379092607e4653401787fe130427b4015800e0bb402182c900260a343a0401386061dea005c2350015)) (q (ReplayFast.packedGroup 4 0x2c0018005002200645e781c90002169c38188bf00250016002800a8003002c0008003800e000a002c7c11322000e0088019010a07243e083290f310006000801d0022006443c82c9004a0322000c2790b521c1443a85c50022000400a80190aca242c43c82c900522ecc5ec83268003000413c85ab0e06000c38686d3117e1c14361887500220a7c3cc85c5117600342e484bf081e036432c81d509060f043074003909a072400b4001801e004400080370f81000613c8001089a16a438287030e1e215442687eb0c36231c3c5831b099a0012000c003004e0074000805704f2006c04789610aca008a001c003000e000c22681c90f821e2c2d380dd0e0a1c0c386870f10aa21343f586d30c360f84002c09304f20c3c2f180090589000e00780110032007400180570c3e25fc1e98565003e008401b8bb3047d0006000800480532eb400240098012037a013c1770009009611b800480471884002402199ea001200fcb690009007603a8004803308d40024015800a0a3c00882351746185a008c2790021000e0018004802709cc3cc89770e81001e003878a8023002c42e877a80130904002c009008500060008004801f0004020400d965e23a453e88ba801700043df40098ed2000458687be800f169c03387048003010c004800b0ed2) (ReplayFast.packedGroup 0 0x86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h46 h48 h52 h53 h56 h58 h59 h61 h64 h91 h96 h100 h112 h113 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have u117 := (R (R (R Z4158 u53 53) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1139 71),(R u48 (R u36 Z2022 36) 48),Z3317⟩,⟨(R u27 Z484 27),(R u32 Z1386 32),Z2289,Z3575⟩,⟨(R u7 Z701 7),Z1534,(R u57 Z2502 57),Z3854⟩,⟨(R u27 Z913 27),(R u36 Z1754 36),Z2823,Z4089⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R Z1214 u72 72) u96 96) u120 120),(R u121 Z2102 121),Z3372⟩,⟨Z571,Z1449,(R Z2327 u125 125),Z3654⟩,⟨(R u48 Z746 48),(R (R Z1581 u91 91) u96 96),(R Z2593 u122 122),Z3879⟩,⟨Z993,(R (R (R u36 Z1825 36) u44 44) u52 52),(R u121 Z2944 121),Z4133⟩⟩,⟨⟨(R u65 Z396 65),Z1269,Z2161,Z3418⟩,⟨Z616,(R Z1477 u125 125),(R u48 Z2384 48),Z3724⟩,⟨(R u65 Z824 65),(R u1 Z1656 1),Z2675,(R (R Z4028 u56 56) u120 120)⟩,⟨(R u117 Z1045 117),(R u6 Z1915 6),(R Z3104 u122 122),(R (R Z4164 u56 56) u120 120)⟩⟩,⟨⟨(R Z442 u2 2),(R (R u27 Z1344 27) u59 59),Z2211,Z3500⟩,⟨(R u70 Z664 70),(R u32 Z1494 32),Z2424,Z3784⟩,⟨Z875,(R u36 Z1705 36),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4053⟩,⟨(R u70 Z1099 70),(R u7 Z1967 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1148 71),(R u57 Z2070 57),Z3321⟩,⟨Z504,Z1390,(R (R Z2301 u46 46) u61 61),Z3589⟩,⟨(R u71 Z714 71),(R u32 Z1538 32),(R (R Z2562 u52 52) u58 58),Z3861⟩,⟨Z931,Z1783,(R u117 Z2843 117),Z4117⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z1225 57),(R u121 Z2109 121),Z3378⟩,⟨Z578,(R Z1453 u61 61),Z2362,Z3666⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1588 32),Z2613,Z3883⟩,⟨Z1000,Z1879,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4138⟩⟩,⟨⟨(R u65 Z405 65),(R Z1294 u58 58),(R Z2168 u122 122),Z3427⟩,⟨Z625,Z1481,(R u48 Z2388 48),Z3739⟩,⟨(R u65 Z835 65),(R u65 Z1673 65),(R (R Z2694 u100 100) u120 120),Z4032⟩,⟨(R u6 Z1060 6),(R u70 Z1938 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u6 Z1060 6)⟩⟩,⟨⟨Z451,(R (R u27 Z1348 27) u59 59),(R Z2220 u123 123),Z3517⟩,⟨(R u70 Z673 70),Z1512,(R Z2430 u112 112),Z3792⟩,⟨Z882,Z1725,Z2771,(R (R Z4059 u56 56) u120 120)⟩,⟨Z1105,(R u7 Z1977 7),Z3245,Z1105⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u71 Z1155 71),(R u57 Z2078 57),Z3328⟩,⟨(R (R Z526 u67 67) u91 91),Z1416,Z2306,Z3613⟩,⟨(R u71 Z723 71),(R u32 Z1543 32),Z2579,Z3866⟩,⟨(R (R Z950 u67 67) u91 91),(R (R Z1794 u67 67) u100 100),(R u117 Z2847 117),Z4122⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z1234 57),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3385⟩,⟨Z596,Z1459,Z2374,Z3712⟩,⟨Z792,(R u32 Z1599 32),(R (R Z2619 u52 52) u59 59),Z4015⟩,⟨Z1004,(R u117 Z1886 117),Z3095,Z4150⟩⟩,⟨⟨(R u65 Z412 65),Z1307,(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨(R Z632 u69 69),(R u32 Z1485 32),Z2394,Z3760⟩,⟨Z854,(R u65 Z1684 65),(R (R Z2699 u100 100) u120 120),Z4041⟩,⟨(R u6 Z1074 6),(R u70 Z1947 70),Z3199,(R u6 Z1074 6)⟩⟩,⟨⟨Z459,(R u27 Z1378 27),Z2253,Z3548⟩,⟨(R u70 Z679 70),Z1517,(R u48 Z2444 48),Z3824⟩,⟨(R Z892 u66 66),(R (R Z1742 u66 66) u100 100),(R u117 Z2785 117),Z4079⟩,⟨(R u7 Z1118 7),(R u71 Z2000 71),(R (R Z3258 u123 123) u125 125),(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u32 Z1174 32),(R u121 Z2093 121),Z3337⟩,⟨(R Z552 u44 44),(R (R Z1423 u91 91) u96 96),Z2317,Z3619⟩,⟨(R u71 Z730 71),Z1550,(R (R Z2588 u113 113) u122 122),Z3875⟩,⟨(R Z976 u52 52),(R u36 Z1800 36),(R u57 Z2926 57),(R (R Z4128 u56 56) u120 120)⟩⟩,⟨⟨(R u1 Z376 1),(R u121 Z1252 121),Z2147,Z3412⟩,⟨Z609,Z1466,(R Z2379 u112 112),Z3718⟩,⟨(R u1 Z806 1),Z1640,(R (R Z2642 u113 113) u123 123),Z4022⟩,⟨(R u117 Z1037 117),(R u117 Z1895 117),(R (R Z3099 u122 122) u123 123),Z4156⟩⟩,⟨⟨Z431,(R Z1318 u122 122),Z2198,Z3446⟩,⟨(R u6 Z641 6),Z1490,Z2419,Z3775⟩,⟨Z863,(R u36 Z1696 36),(R u117 Z2742 117),Z4046⟩,⟨(R u70 Z1089 70),Z1952,(R (R Z3207 u122 122) u125 125),(R u70 Z1089 70)⟩⟩,⟨⟨(R Z468 u66 66),(R u32 (R u27 Z1382 27) 32),(R (R Z2271 u100 100) u112 112),Z3569⟩,⟨(R u7 Z691 7),(R Z1529 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3835⟩,⟨Z898,Z1746,Z2796,Z4084⟩,⟨(R u7 Z1126 7),Z2005,Z3291,(R u7 Z1126 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u71 Z1142 71),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z3318⟩,⟨(R u27 Z490 27),(R u32 Z1387 32),(R (R Z2297 u46 46) u61 61),Z3577⟩,⟨(R u7 Z703 7),(R u32 (R u27 Z1535 27) 32),(R u57 Z2503 57),Z3858⟩,⟨(R u27 Z916 27),Z1757,Z2824,Z4113⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1216,(R u121 Z2104 121),Z3373⟩,⟨Z575,(R Z1450 u61 61),(R Z2328 u125 125),Z3656⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1582 u91 91) u96 96),Z2594,Z3880⟩,⟨Z997,Z1852,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z4134⟩⟩,⟨⟨(R u65 Z399 65),(R Z1291 u58 58),(R Z2164 u122 122),Z3422⟩,⟨Z618,(R Z1478 u125 125),(R u48 Z2385 48),Z3733⟩,⟨(R u65 Z826 65),(R u1 Z1659 1),Z2677,Z4029⟩,⟨(R u117 Z1048 117),(R u6 Z1918 6),Z3158,Z4165⟩⟩,⟨⟨(R Z443 u2 2),(R (R u27 Z1345 27) u59 59),Z2214,Z3505⟩,⟨(R u70 Z667 70),(R u32 Z1496 32),Z2425,Z3786⟩,⟨Z876,(R u36 Z1707 36),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4054⟩,⟨(R u70 Z1100 70),(R u7 Z1968 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u71 Z1150 71),(R u57 Z2072 57),Z3323⟩,⟨Z507,(R u32 Z1392 32),(R Z2302 u61 61),Z3591⟩,⟨(R u71 Z717 71),(R u32 (R u27 Z1539 27) 32),(R (R Z2563 u52 52) u58 58),Z3862⟩,⟨Z937,Z1784,(R u117 Z2844 117),(R (R Z4119 u56 56) u120 120)⟩⟩,⟨⟨(R u71 Z311 71),(R u57 (R u27 Z1229 27) 57),Z2112,Z3380⟩,⟨Z579,(R Z1454 u61 61),Z2363,Z3707⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1590 32),(R (R Z2615 u52 52) u59 59),Z3884⟩,⟨Z1001,(R u117 Z1881 117),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4139⟩⟩,⟨⟨(R u65 Z408 65),Z1297,(R Z2169 u122 122),Z3432⟩,⟨(R Z627 u69 69),(R u32 Z1482 32),(R u48 Z2389 48),Z3756⟩,⟨(R Z840 u113 113),(R u65 Z1675 65),(R Z2695 u120 120),Z4037⟩,⟨(R u6 Z1063 6),(R u70 Z1940 70),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u6 Z1063 6)⟩⟩,⟨⟨Z453,Z1375,(R Z2221 u123 123),Z3521⟩,⟨(R u70 Z674 70),Z1513,(R Z2431 u112 112),Z3816⟩,⟨Z884,Z1727,(R (R Z2776 u53 53) u56 56),Z4060⟩,⟨Z1110,(R u7 Z1978 7),Z3246,Z1110⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u71 Z1156 71),(R u57 Z2080 57),Z3331⟩,⟨Z527,Z1417,Z2307,Z3614⟩,⟨(R u71 Z726 71),(R u32 Z1544 32),Z2580,Z3868⟩,⟨Z951,(R (R Z1795 u67 67) u100 100),Z2849,Z4123⟩⟩,⟨⟨Z368,(R u57 Z1235 57),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3386⟩,⟨Z599,Z1460,(R Z2376 u112 112),Z3713⟩,⟨(R u1 Z795 1),(R (R u32 Z1609 32) u64 64),Z2626,Z4016⟩,⟨(R (R Z1027 u5 5) u53 53),Z1889,Z3096,Z4151⟩⟩,⟨⟨Z417,Z1309,(R (R Z2194 u44 44) u59 59),Z3441⟩,⟨Z633,Z1486,Z2396,Z3762⟩,⟨Z856,(R Z1687 u113 113),(R u117 Z2729 117),Z4042⟩,⟨(R u6 Z1076 6),(R u70 Z1949 70),Z3200,(R u6 Z1076 6)⟩⟩,⟨⟨Z460,(R u27 Z1379 27),Z2259,Z3563⟩,⟨Z682,Z1525,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3825⟩,⟨(R Z894 u66 66),(R (R Z1743 u66 66) u100 100),(R u117 Z2786 117),Z4080⟩,⟨(R u7 Z1120 7),(R u71 Z2002 71),(R (R Z3259 u123 123) u125 125),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1186 u8 8) u56 56),(R u121 Z2096 121),Z3339⟩,⟨Z556,(R (R Z1424 u91 91) u96 96),(R Z2323 u125 125),Z3620⟩,⟨(R u71 Z732 71),(R u27 Z1553 27),(R (R Z2589 u113 113) u122 122),Z3876⟩,⟨Z981,(R (R (R u36 Z1820 36) u44 44) u52 52),(R u57 Z2927 57),Z4129⟩⟩,⟨⟨(R u1 Z377 1),(R u121 Z1260 121),Z2150,Z3413⟩,⟨Z610,Z1468,(R Z2381 u112 112),Z3719⟩,⟨(R u1 Z808 1),(R u1 Z1644 1),(R (R Z2644 u113 113) u123 123),Z4023⟩,⟨(R u117 Z1039 117),(R Z1900 u69 69),(R (R Z3100 u122 122) u123 123),Z4157⟩⟩,⟨⟨Z433,(R Z1319 u122 122),Z2201,Z3488⟩,⟨(R u6 Z644 6),Z1491,Z2420,Z3776⟩,⟨(R Z866 u2 2),Z1698,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z4047⟩,⟨(R u70 Z1091 70),Z1958,(R (R Z3209 u122 122) u125 125),(R u70 Z1091 70)⟩⟩,⟨⟨(R Z469 u66 66),(R u27 Z1383 27),(R (R Z2274 u100 100) u112 112),Z3570⟩,⟨(R u7 Z694 7),(R Z1530 u96 96),(R u57 Z2490 57),Z3837⟩,⟨(R u27 Z900 27),(R u36 Z1748 36),Z2797,(R (R Z4086 u56 56) u120 120)⟩,⟨(R u7 Z1127 7),Z2011,(R (R (R Z3314 u96 96) u112 112) u120 120),(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1144 71),Z2064,Z3319⟩,⟨(R u27 Z493 27),(R u32 Z1388 32),(R (R Z2299 u46 46) u61 61),Z3578⟩,⟨(R u7 Z704 7),(R u32 Z1536 32),(R Z2511 u53 53),Z3859⟩,⟨(R Z921 u3 3),Z1760,(R (R Z2829 u53 53) u56 56),Z4114⟩⟩,⟨⟨(R u7 Z295 7),(R u57 (R u27 Z1220 27) 57),(R u121 Z2106 121),Z3375⟩,⟨Z576,(R Z1451 u61 61),Z2360,Z3663⟩,⟨(R u32 Z751 32),(R (R Z1583 u91 91) u96 96),Z2606,Z3881⟩,⟨Z998,(R (R Z1875 u5 5) u53 53),Z3052,(R (R Z4136 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1292 u58 58),(R Z2166 u122 122),Z3424⟩,⟨Z619,(R Z1479 u125 125),(R u48 Z2386 48),Z3735⟩,⟨(R u65 Z830 65),Z1661,Z2682,Z4030⟩,⟨(R Z1051 u69 69),(R u6 Z1921 6),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4166⟩⟩,⟨⟨Z448,(R (R u27 Z1346 27) u59 59),(R Z2217 u123 123),Z3510⟩,⟨(R u70 Z668 70),Z1499,Z2427,Z3787⟩,⟨Z878,Z1710,Z2753,Z4056⟩,⟨(R u70 Z1102 70),(R u7 Z1971 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1152 71),(R u57 Z2074 57),Z3324⟩,⟨(R (R Z521 u67 67) u91 91),(R u32 Z1394 32),Z2303,Z3593⟩,⟨(R u71 Z720 71),(R u32 (R u27 Z1540 27) 32),(R (R Z2565 u52 52) u58 58),Z3863⟩,⟨(R (R Z945 u67 67) u91 91),Z1786,(R u117 Z2845 117),Z4120⟩⟩,⟨⟨(R u71 Z312 71),(R u57 (R u27 Z1231 27) 57),Z2117,Z3382⟩,⟨Z580,Z1455,Z2365,Z3708⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u32 Z1593 32),(R (R Z2616 u52 52) u59 59),Z3885⟩,⟨Z1002,Z1883,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4147⟩⟩,⟨⟨(R u65 Z409 65),Z1298,Z2170,Z3434⟩,⟨(R Z628 u69 69),(R u32 Z1483 32),(R u48 Z2390 48),Z3758⟩,⟨Z845,(R u65 Z1679 65),(R (R Z2696 u100 100) u120 120),Z4038⟩,⟨(R u6 Z1069 6),(R u70 Z1941 70),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u6 Z1069 6)⟩⟩,⟨⟨Z454,(R u32 (R u27 Z1376 27) 32),(R Z2222 u123 123),Z3522⟩,⟨(R u70 Z676 70),Z1514,(R Z2432 u112 112),Z3817⟩,⟨Z886,Z1736,(R (R Z2777 u53 53) u56 56),Z4061⟩,⟨(R u7 Z1113 7),(R u71 Z1997 71),Z3247,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1163,(R u57 Z2081 57),Z3333⟩,⟨Z528,Z1421,Z2311,Z3615⟩,⟨(R u71 Z727 71),(R u27 Z1547 27),Z2583,Z3873⟩,⟨Z952,(R (R Z1796 u67 67) u100 100),Z2850,Z4125⟩⟩,⟨⟨(R u1 Z370 1),(R u121 Z1249 121),(R (R Z2141 u44 44) u58 58),Z3388⟩,⟨(R Z601 u5 5),Z1462,(R Z2377 u112 112),Z3715⟩,⟨(R u1 Z798 1),(R (R u32 Z1610 32) u64 64),Z2627,Z4018⟩,⟨(R u117 Z1034 117),(R u117 Z1890 117),Z3097,Z4152⟩⟩,⟨⟨Z421,Z1312,(R (R Z2195 u44 44) u59 59),Z3443⟩,⟨(R u6 Z635 6),Z1487,Z2398,Z3763⟩,⟨Z858,Z1693,(R u117 Z2730 117),(R (R Z4044 u56 56) u120 120)⟩,⟨(R u6 Z1077 6),(R u70 Z1950 70),(R (R Z3205 u122 122) u125 125),(R u6 Z1077 6)⟩⟩,⟨⟨Z463,(R u32 (R u27 Z1380 27) 32),Z2265,Z3564⟩,⟨Z686,Z1526,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3830⟩,⟨(R Z896 u66 66),(R Z1744 u66 66),(R u117 Z2787 117),Z4081⟩,⟨(R u7 Z1122 7),(R u71 Z2003 71),(R (R Z3260 u123 123) u125 125),(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1190,(R u121 Z2098 121),Z3341⟩,⟨Z562,(R (R Z1426 u91 91) u96 96),(R Z2325 u125 125),Z3629⟩,⟨Z735,Z1575,(R (R Z2591 u113 113) u122 122),Z3877⟩,⟨Z986,(R (R (R u36 Z1823 36) u44 44) u52 52),(R u57 Z2928 57),Z4130⟩⟩,⟨⟨(R u1 Z379 1),(R u121 Z1261 121),Z2154,Z3415⟩,⟨Z612,Z1471,Z2382,Z3721⟩,⟨(R u1 Z811 1),(R u1 Z1650 1),(R Z2645 u123 123),Z4025⟩,⟨Z1041,(R u6 Z1909 6),(R (R Z3101 u122 122) u123 123),(R (R Z4162 u56 56) u120 120)⟩⟩,⟨⟨Z437,(R Z1320 u122 122),Z2207,Z3491⟩,⟨(R u6 Z647 6),(R u32 Z1492 32),Z2421,Z3778⟩,⟨(R Z868 u2 2),Z1701,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z4049⟩,⟨(R u70 Z1093 70),(R u7 Z1962 7),Z3211,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z472 u66 66),(R u27 Z1384 27),(R (R Z2275 u100 100) u112 112),Z3572⟩,⟨(R u7 Z695 7),(R Z1531 u96 96),(R u57 Z2496 57),Z3840⟩,⟨(R u27 Z903 27),(R u36 Z1751 36),(R Z2805 u120 120),Z4087⟩,⟨(R u7 Z1129 7),(R u48 Z2013 48),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u71 Z1146 71),(R u57 Z2067 57),Z3320⟩,⟨(R Z496 u3 3),Z1389,(R (R Z2300 u46 46) u61 61),Z3579⟩,⟨(R u7 Z706 7),(R u32 Z1537 32),Z2541,Z3860⟩,⟨Z928,Z1763,(R (R Z2830 u53 53) u56 56),Z4116⟩⟩,⟨⟨(R u7 Z297 7),(R u57 Z1223 57),(R u121 Z2107 121),Z3376⟩,⟨Z577,(R Z1452 u61 61),Z2361,Z3665⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1585 u91 91) u96 96),Z2607,Z3882⟩,⟨Z999,(R (R Z1876 u5 5) u53 53),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4137⟩⟩,⟨⟨(R u65 Z403 65),(R Z1293 u58 58),(R Z2167 u122 122),Z3425⟩,⟨Z622,(R Z1480 u125 125),(R u48 Z2387 48),Z3737⟩,⟨(R u65 Z832 65),(R u65 Z1670 65),Z2688,Z4031⟩,⟨Z1057,(R u6 Z1924 6),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4167⟩⟩,⟨⟨Z450,(R (R u27 Z1347 27) u59 59),(R Z2219 u123 123),Z3512⟩,⟨(R u70 Z670 70),Z1500,(R Z2429 u112 112),Z3789⟩,⟨Z880,Z1724,Z2770,Z4057⟩,⟨(R u70 Z1103 70),(R u7 Z1976 7),(R (R Z3236 u59 59) u64 64),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u71 Z1153 71),(R u57 Z2076 57),Z3325⟩,⟨(R (R Z524 u67 67) u91 91),Z1415,Z2304,Z3596⟩,⟨(R u71 Z721 71),(R u32 (R u27 Z1541 27) 32),(R (R Z2567 u52 52) u58 58),Z3864⟩,⟨(R (R Z949 u67 67) u91 91),Z1789,(R u117 Z2846 117),Z4121⟩⟩,⟨⟨(R u71 Z313 71),(R u57 (R u27 Z1232 27) 57),Z2126,Z3384⟩,⟨Z590,Z1457,Z2372,Z3710⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u32 Z1595 32),(R (R Z2618 u52 52) u59 59),Z3886⟩,⟨Z1003,(R u117 Z1884 117),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z4149 u56 56) u120 120)⟩⟩,⟨⟨(R u65 Z411 65),Z1303,(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨(R Z631 u69 69),(R u32 Z1484 32),(R u48 Z2392 48),Z3759⟩,⟨Z847,(R u65 Z1681 65),(R (R Z2698 u100 100) u120 120),Z4039⟩,⟨(R u6 Z1073 6),(R u70 Z1944 70),Z3198,(R u6 Z1073 6)⟩⟩,⟨⟨Z457,(R u27 Z1377 27),Z2252,Z3524⟩,⟨(R u70 Z677 70),Z1516,(R Z2433 u112 112),Z3823⟩,⟨Z889,(R (R Z1741 u66 66) u100 100),(R u117 Z2784 117),Z4062⟩,⟨(R u7 Z1116 7),(R u71 Z1999 71),Z3257,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u32 Z1168 32),(R u57 Z2083 57),Z3335⟩,⟨(R Z550 u44 44),(R (R Z1422 u91 91) u96 96),Z2315,Z3616⟩,⟨(R u71 Z729 71),Z1549,Z2586,Z3874⟩,⟨(R Z973 u52 52),(R (R Z1797 u67 67) u100 100),(R Z2857 u120 120),Z4126⟩⟩,⟨⟨(R u1 Z373 1),(R u121 Z1251 121),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3390⟩,⟨(R Z602 u5 5),Z1465,(R Z2378 u112 112),Z3716⟩,⟨(R u1 Z804 1),(R (R u32 Z1612 32) u64 64),(R (R Z2641 u113 113) u123 123),Z4021⟩,⟨Z1035,(R u117 Z1892 117),Z3098,(R (R Z4154 u56 56) u120 120)⟩⟩,⟨⟨Z424,(R Z1317 u122 122),Z2197,Z3445⟩,⟨(R u6 Z638 6),Z1488,Z2399,Z3773⟩,⟨Z860,(R u36 Z1695 36),(R u117 Z2736 117),Z4045⟩,⟨(R u70 Z1086 70),(R u70 Z1951 70),(R (R Z3206 u122 122) u125 125),(R u70 Z1086 70)⟩⟩,⟨⟨Z466,(R u32 (R u27 Z1381 27) 32),(R (R Z2270 u100 100) u112 112),Z3566⟩,⟨(R u7 Z688 7),(R Z1528 u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3833⟩,⟨(R Z897 u66 66),(R (R Z1745 u66 66) u100 100),(R u117 Z2788 117),Z4083⟩,⟨(R u7 Z1124 7),(R u71 Z2004 71),(R (R Z3263 u123 123) u125 125),(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z1213 u72 72) u96 96) u120 120),(R u121 Z2100 121),Z3353⟩,⟨Z568,Z1428,(R Z2326 u125 125),Z3653⟩,⟨Z739,Z1576,(R (R Z2592 u113 113) u122 122),Z3878⟩,⟨Z992,(R (R (R u36 Z1824 36) u44 44) u52 52),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4131⟩⟩,⟨⟨(R u1 Z383 1),(R Z1263 u91 91),Z2156,Z3417⟩,⟨Z613,(R Z1476 u125 125),(R u48 Z2383 48),Z3722⟩,⟨(R u65 Z821 65),(R u1 Z1653 1),(R (R Z2646 u113 113) u123 123),Z4026⟩,⟨(R u117 Z1043 117),(R u6 Z1912 6),(R (R Z3102 u122 122) u123 123),(R (R Z4163 u56 56) u120 120)⟩⟩,⟨⟨Z440,(R Z1321 u122 122),Z2209,Z3498⟩,⟨(R u6 Z650 6),(R u32 Z1493 32),Z2422,Z3780⟩,⟨Z873,(R u36 Z1704 36),(R (R u117 Z2750 117) u125 125),Z4052⟩,⟨(R u70 Z1095 70),(R u7 Z1965 7),Z3231,(R u70 Z1095 70)⟩⟩,⟨⟨Z474,(R u27 Z1385 27),Z2276,Z3574⟩,⟨(R u7 Z697 7),(R Z1533 u96 96),(R u57 Z2497 57),Z3841⟩,⟨(R u27 Z907 27),(R u36 Z1752 36),Z2806,Z4088⟩,⟨(R u7 Z1130 7),(R u48 (R u36 Z2016 36) 48),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u7 Z1130 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
