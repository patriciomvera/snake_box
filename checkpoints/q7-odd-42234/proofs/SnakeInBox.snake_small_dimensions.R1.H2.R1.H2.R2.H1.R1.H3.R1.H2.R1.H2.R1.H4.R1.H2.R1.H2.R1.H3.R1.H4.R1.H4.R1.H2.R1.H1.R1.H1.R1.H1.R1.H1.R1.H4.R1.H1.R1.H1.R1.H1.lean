import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (lf 15906250925) (lf 128107132035269) (lf 62129454243941)) (node (node (lf 2214797333) (lf 3318163) (lf 2214797333) (lf 2214797333)) (lf 1482805) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 10671579287) (lf 98967321215016) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 122610245001371) (lf 132506789224625)) (node (node (lf 56627600613411) (lf 125358956118106) (lf 56627600613411) (lf 56627600613411)) (lf 106115557171377) (lf 6510338129) (lf 141304358904033))) (node (node (node (lf 147339658756124) (lf 3260721) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 120410416439491) (lf 66528037642313)) (node (node (lf 50031738740763) (lf 3309933) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 680003) (lf 139104396091597)) (node (node (lf 106113677893785) (lf 109963242962996) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 68725718605901) (lf 15168323762)) (node (node (lf 31339370061863) (lf 139653278580836) (lf 31339370061863) (lf 31339370061863)) (lf 6644392003) (lf 6913040483) (lf 9482770504547611443392))) (node (node (node (lf 3422773267) (lf 3211583) (lf 3422773267) (lf 3422773267)) (lf 35737416605737) (lf 14027432139) (lf 132506789388457)) (node (node (lf 2214830107) (lf 3473785) (lf 2214830107) (lf 2214830107)) (lf 11511308769138242289688) (lf 1531274456344330260) (lf 16175194319)) (node (node (lf 12013838499) (lf 1966192) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697948) (lf 1008927827197264028) (lf 2072701)) (node (lf 8560081976655523119240) (lf 112713432342723) (lf 59930162520101) (lf 3383707))) (node (node (node (lf 10182836931263069331474) (lf 3342667) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1080961229026328744) (lf 5302214727) (lf 15906660523)) (node (node (lf 14832378013) (lf 3506559) (lf 14832378013) (lf 14832378013)) (lf 94905178124558541550665770) (lf 8120770585) (lf 62129856946225)) (node (node (lf 10773348923201055662114) (lf 123158187999296) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200686117023) (lf 15101321423) (lf 69826438225983)) (node (lf 837765199746654370) (lf 15503794375) (lf 1892455) (lf 3490067)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 936859236700815496) (lf 66528037642343)) (node (node (lf 88520954929289) (lf 3162467) (lf 88520954929289) (lf 88520954929289)) (lf 29140480991253) (lf 12396644407632502292552) (lf 16175177957)) (node (node (lf 14966579351) (lf 109962437656616) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 999920078253867162) (lf 9445818464107209818288)) (node (node (lf 1324114368627269666) (lf 138553095848026) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 7121298999747529801888) (lf 141302345490641) (lf 141304224751841))) (node (node (node (lf 13691617436) (lf 3375413) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 981897982156300482) (lf 132506789404901)) (node (node (lf 102815008792731) (lf 3408241) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 1794259) (lf 9298240007367613317292)) (node (node (lf 864779649745649816) (lf 126455917625396) (lf 864779649745649816) (lf 864779649745649816)) (lf 139100906021045) (lf 6510321693) (lf 17181909224)) (node (node (lf 89464347826477860678582308) (lf 139653412798566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161584323) (lf 6913024035) (lf 3195139))) (node (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (lf 11215908654132681343016) (lf 14027432133) (lf 136905372803273)) (node (node (lf 4093911069) (lf 3375485) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 14899888278) (lf 140203907735759)) (node (node (lf 12013887651) (lf 105565599039546) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 1826911) (lf 14020088513050138345532)) (node (lf 1400875) (lf 112163609419970) (lf 13134550210374361710628) (lf 3178765))) (node (node (node (lf 99516339658901) (lf 3342673) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 14027448523) (lf 130857723248842)) (node (node (lf 8117414157133615939732) (lf 1245208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 52233044189211) (lf 13577312605488510992432)) (node (node (lf 99517413499043) (lf 136352327729216) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689390) (lf 140202833862815) (lf 140203773386943)) (node (lf 3288703013) (lf 15503843527) (lf 13208337187768711561254) (lf 3277077)))) (node (node (node (node (lf 145140366901257) (lf 3457321) (lf 145140366901257) (lf 145140366901257)) (lf 4228259887) (lf 1663051) (lf 66527500754985)) (node (node (lf 101715631349909) (lf 3457381) (lf 101715631349909) (lf 101715631349909)) (lf 11363464594523139899412) (lf 132506252353743) (lf 16980484325)) (node (node (lf 53330676293663) (lf 126455112319016) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 1810525) (lf 1007667)) (node (node (lf 127005338427555) (lf 131956428636256) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933327044768) (lf 123709890896033) (lf 141303956250849))) (node (node (node (lf 148439304618014) (lf 3506485) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 7315497035) (lf 136905372803303)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023605) (lf 14698569875) (lf 62129856897071)) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 123709890977997) (lf 140754200363192)) (node (node (lf 97318121808009) (lf 138555109113976) (lf 97318121808009) (lf 97318121808009)) (lf 14161633475) (lf 15369789635) (lf 3285391))) (node (node (node (lf 12013723795) (lf 3178821) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 15906480325) (lf 9150666052579048063176)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 794697) (lf 16040911023)) (node (node (lf 55528088969251) (lf 125356808634426) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956063) (lf 69825364451407) (lf 141304224653501)) (node (lf 11745468587) (lf 125358017413317) (lf 130307766132901) (lf 3293453))) (node (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 13893198023) (lf 130857051963562)) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 104576584825608357357961242) (lf 132507192107217)) (node (node (lf 125905692598437) (lf 123158724870216) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 140202699612367) (lf 140203706269886)) (node (lf 7315234853) (lf 5436416071) (lf 131407277777063) (lf 3244315)))) (node (node (node (node (lf 13423149193) (lf 3244331) (lf 13423149193) (lf 13423149193)) (lf 7449468971) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 828750302635278472) (lf 3408231) (lf 828750302635278472) (lf 828750302635278472)) (lf 103915996995733) (lf 1008921229322191048) (lf 16980484269)) (node (node (lf 10625756950164884652056) (lf 139649252048936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570810925) (lf 53332555816989) (lf 1666398938913718322)) (node (node (lf 126455515504802) (lf 126459138850916) (lf 126455515504802) (lf 126455515504802)) (lf 5033730115) (lf 9445746397716005126304) (lf 9482770506747171700960))) (node (node (node (lf 13825851550) (lf 3359035) (lf 13825851550) (lf 13825851550)) (lf 62125695688749) (lf 6241755205) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 35737953443865) (lf 5570600981) (lf 69826438291503)) (node (node (lf 3422904355) (lf 1785946) (lf 3422904355) (lf 3422904355)) (lf 139100905971885) (lf 139103053766813) (lf 8389615675)) (node (lf 128104447385737) (lf 55530505183301) (lf 15504007331) (lf 3449251))) (node (node (node (lf 3556941843) (lf 3342663) (lf 3556941843) (lf 3556941843)) (lf 132503030833321) (lf 5436465227) (lf 9150666052579047833768)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 1116998273120665752) (lf 598041) (lf 140203773452463)) (node (node (lf 55528357437477) (lf 138550948364346) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405487) (lf 15101321435) (lf 140754468700348)) (node (lf 102816082649251) (lf 13490512067) (lf 1062977070778040484) (lf 3244303))) (node (node (node (lf 10671562903) (lf 3440987) (lf 10671562903) (lf 10671562903)) (lf 12148170899) (lf 16040714439) (lf 62129722662957)) (node (node (lf 10805829787) (lf 131951596797976) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 122610379350171) (lf 141303419347177)) (node (node (lf 1026915284316102818) (lf 136352864600136) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 11806208975238511067168) (lf 9371954918371161129118) (lf 141304359002305)) (node (lf 12684992683) (lf 110514274869385) (lf 8781695141208057757862) (lf 3211553))))) (node (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (lf 12684992677) (lf 128106595131529) (lf 66527500755045)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579237) (lf 62127843418185) (lf 13429734148748914294828)) (node (node (lf 12819095707) (lf 1376296) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 120410684874907) (lf 9445818464107210014928)) (node (node (lf 56628003282983) (lf 126458467762266) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171361) (lf 6510338081) (lf 141304358904001))) (node (node (node (lf 1417373) (lf 3309873) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 13893198019) (lf 66528037642281)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 679955) (lf 139104396091565)) (node (node (lf 123705863938201) (lf 119858847760436) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187741) (lf 68725718605853) (lf 2039929)) (node (node (lf 31339370061861) (lf 131956831289446) (lf 31339370061861) (lf 31339370061861)) (lf 97322144410151951708749891) (lf 6778806339) (lf 9482761497348356702400))) (node (node (node (lf 5570256915) (lf 3277119) (lf 5570256915) (lf 5570256915)) (lf 62125695672361) (lf 13758980293) (lf 136904835899593)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 14967005335) (lf 16175194287)) (node (node (lf 15235063971) (lf 2031736) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401632412) (lf 1135030266232520860) (lf 1711436586065690716)) (node (lf 8560118005452542083208) (lf 125907571876035) (lf 55531981545509) (lf 3178761))) (node (node (node (lf 86321931657363) (lf 3391821) (lf 86321931657363) (lf 86321931657363)) (lf 1080969475564880044) (lf 7449731147) (lf 15906463915)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 94905178124558541550665754) (lf 1549304248956157976) (lf 62129856913489)) (node (node (lf 95119098552483) (lf 125357211287616) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 17114603743) (lf 1720444884832075870)) (node (lf 1417261) (lf 13893165251) (lf 61029942616163) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 1044945627757707400) (lf 62129454243913)) (node (node (lf 101715631349911) (lf 3375461) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608782372) (lf 12396716465226540220488) (lf 16980517101)) (node (node (lf 14966841503) (lf 119858042454056) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 96218610196643) (lf 139652607492186) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933595545776) (lf 123710025113761) (lf 141304224751809))) (node (node (node (lf 385055) (lf 3391797) (lf 385055) (lf 385055)) (lf 12819226795) (lf 1679437) (lf 136904835916005)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 1728707) (lf 1957999)) (node (node (lf 1008911880453079196) (lf 131953475846196) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100906021037) (lf 68725987057693) (lf 140754200363192)) (node (node (lf 89464347790445215167578120) (lf 136355548954736) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15235326147) (lf 13060754226330580041762) (lf 3219847))) (node (node (node (lf 12013707411) (lf 3440961) (lf 12013707411) (lf 12013707411)) (lf 11216124826914795126824) (lf 14832771277) (lf 136905372803241)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 14094483606) (lf 140203907735727)) (node (node (lf 8338730055520019054755) (lf 109963645616186) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244511) (lf 69825498701915) (lf 14020088513050138345532)) (node (lf 32438613270563) (lf 1026932878649893058) (lf 13134568226422339960868) (lf 3195149))) (node (node (node (lf 85772108734610) (lf 3391829) (lf 85772108734610) (lf 85772108734610)) (lf 3557187619) (lf 14027448519) (lf 130857723248810)) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 51133398278171) (lf 13577312605488510795824)) (node (node (lf 125905692565667) (lf 138551351017536) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287689374) (lf 14967070927) (lf 140754603065566)) (node (lf 4094042157) (lf 1035941177416278210) (lf 13208364209916567142438) (lf 3227927)))) (node (node (node (node (lf 110512261243017) (lf 3522857) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 43435877294147) (lf 57731273269289)) (node (node (lf 720660063086346376) (lf 3506533) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464596172608667668) (lf 123709085556937) (lf 15906676941)) (node (node (lf 53330676293661) (lf 131952670539816) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 6510321755) (lf 811091)) (node (node (lf 95668787273890) (lf 136354475212896) (lf 95668787273890) (lf 95668787273890)) (lf 9445602263833815416992) (lf 1153045214564942032) (lf 141303956250817))) (node (node (node (lf 1433759) (lf 3522869) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 5436448837) (lf 132506789404873)) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (lf 31339638497305) (lf 679957) (lf 69826572574799)) (node (node (lf 6644080675) (lf 1523770) (lf 6644080675) (lf 6644080675)) (lf 139101174472885) (lf 139103322218715) (lf 140754200363192)) (node (node (lf 128104984289445) (lf 139654620758136) (lf 128104984289445) (lf 128104984289445)) (lf 8338874188302428700867) (lf 15369789603) (lf 3293443))) (node (node (node (lf 12013756563) (lf 3195205) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 15906611405) (lf 9150666052579048063144)) (node (node (lf 85837127663781805736280084) (lf 3506557) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184537) (lf 991329) (lf 17114718415)) (node (node (lf 55528357404707) (lf 126456320278586) (lf 55528357404707) (lf 55528357404707)) (lf 69823216705583) (lf 69825364451359) (lf 141304224522429)) (node (lf 102815948431523) (lf 1630279) (lf 128108474179749) (lf 3326221))) (node (node (node (lf 1252017190694215698) (lf 3178841) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11289668610479358230546) (lf 14966972619) (lf 1941613)) (node (node (lf 4228112411) (lf 123155503644696) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 104576584816600607743361050) (lf 141303419363561)) (node (node (lf 125906229469349) (lf 125357748158536) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779568176) (lf 140202699612319) (lf 141304359002361)) (node (lf 7315365933) (lf 5436416069) (lf 131407143297191) (lf 3277083)))) (node (node (node (node (lf 368669) (lf 3260715) (lf 368669) (lf 368669)) (lf 4228243495) (lf 13893214411) (lf 66527500738633)) (node (node (lf 828750302635262088) (lf 3424615) (lf 828750302635262088) (lf 828750302635262088)) (lf 99517816152213) (lf 1080978823360118984) (lf 139104396091621)) (node (node (lf 106113677910169) (lf 1474612) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 6241869901) (lf 1859795)) (node (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 1153045214564843680) (lf 9482770506747171700928))) (node (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 7315497029) (lf 128108608430249)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023593) (lf 761925) (lf 13503521126143398363182)) (node (node (lf 6644129827) (lf 1835104) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 139103322218701) (lf 8523833435)) (node (lf 101716705222793) (lf 6778593349) (lf 1859779) (lf 3482023))) (node (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 5436465223) (lf 9150666052578913616040)) (node (node (lf 14832345243) (lf 3408255) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 991257) (lf 9372026984762097385646)) (node (node (lf 55528894308389) (lf 139650460008506) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 123710025195727) (lf 139104060407996)) (node (lf 11745452195) (lf 127007083520195) (lf 1044961022799544484) (lf 3260687))) (node (node (node (lf 10671546515) (lf 3490139) (lf 10671546515) (lf 10671546515)) (lf 12550824099) (lf 16040845519) (lf 68727060930637)) (node (node (lf 10805829783) (lf 136349643374616) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 121510733439179) (lf 132507057856721)) (node (node (lf 1026919682362613922) (lf 138551887888456) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 11806208974138999439392) (lf 1843297) (lf 141304358969585)) (node (lf 15906218155) (lf 128107132035271) (lf 1044962122311188646) (lf 3277089))))) (node (node (node (node (node (lf 548899) (lf 3309861) (lf 548899) (lf 548899)) (lf 15906218149) (lf 128107132035209) (lf 57731273498697)) (node (node (lf 84122774184073) (lf 3490145) (lf 84122774184073) (lf 84122774184073)) (lf 33538661834789) (lf 62128917192781) (lf 13429788193594314162220)) (node (node (lf 14966579355) (lf 102265856147496) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 999920078253867210) (lf 9445818464107210014896)) (node (node (lf 56628003266595) (lf 131956025983066) (lf 56628003266595) (lf 56628003266595)) (lf 141300197728441) (lf 6510321697) (lf 141304358772929))) (node (node (node (lf 1679517) (lf 3162419) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 14698537163) (lf 62129453998121)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 6107586627) (lf 139104127590605)) (node (node (lf 123708011454621) (lf 123157382692916) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665325) (lf 6510321741) (lf 206716307046456)) (node (node (lf 57727649128485) (lf 136354877866086) (lf 57727649128485) (lf 57727649128485)) (lf 13356277955) (lf 6778806307) (lf 3162371))) (node (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446957) (lf 14832738507) (lf 136904835899561)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 106115288703129) (lf 14966907031) (lf 132507192058063)) (node (node (lf 11476983971) (lf 2064508) (lf 11476983971) (lf 11476983971)) (lf 9298010295745849426076) (lf 1135028616763637916) (lf 1711436586065690684)) (node (lf 8560118009301034123400) (lf 125907840311491) (lf 13134568226422340206660) (lf 3211529))) (node (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (lf 1080969475564863656) (lf 6375989319) (lf 16040878283)) (node (node (lf 14832345237) (lf 92369177608216) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550600218) (lf 1794139) (lf 62129856716849)) (node (node (lf 99517145063587) (lf 126456722931776) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 15101321375) (lf 1720444884832075838)) (node (lf 3020251173) (lf 127007486173379) (lf 13208364209916567371846) (lf 3195157)))) (node (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (lf 3288719403) (lf 1044949476249747592) (lf 62129454243881)) (node (node (lf 101715094462601) (lf 3391845) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608782356) (lf 114912858317001) (lf 16175177933)) (node (node (lf 8191210140627843104918) (lf 123156577386536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 990912328639266970) (lf 9445818463007429755056)) (node (node (lf 127004935774371) (lf 125359358771296) (lf 127004935774371) (lf 127004935774371)) (lf 9445602264933595545760) (lf 141302345490593) (lf 141304224686305))) (node (node (node (lf 647199) (lf 3424565) (lf 647199) (lf 647199)) (lf 16040452267) (lf 5436448843) (lf 128108608659657)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542185) (lf 1728659) (lf 69826572574823)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 8389369933) (lf 17181909176)) (node (node (lf 89464347826477860678565896) (lf 138554572243056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624729795) (lf 15504023779) (lf 3227907))) (node (node (node (lf 14161191059) (lf 3522881) (lf 14161191059) (lf 14161191059)) (lf 11216124835161333678124) (lf 15906513101) (lf 132506789159081)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 14899789974) (lf 17114718439)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 69825498701903) (lf 1711436585126035516)) (node (lf 1342097980676988962) (lf 125357748953282) (lf 128108474425541) (lf 3244301))) (node (node (node (lf 98966516703378) (lf 3424597) (lf 98966516703378) (lf 98966516703378)) (lf 3557187603) (lf 14966989007) (lf 130857723052202)) (node (node (lf 2214846491) (lf 105563317338136) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 52232909905947) (lf 13577312605488242360368)) (node (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287591070) (lf 17114587355) (lf 140754603065534)) (node (lf 7315267629) (lf 1646665) (lf 128108608643271) (lf 3162395)))) (node (node (node (node (lf 11275534473) (lf 3162411) (lf 11275534473) (lf 11275534473)) (lf 3154468903) (lf 50032947060803) (lf 66528037642341)) (node (node (lf 828750302635278484) (lf 3539301) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973740197) (lf 132506252353741) (lf 15906676909)) (node (node (lf 53330676293657) (lf 136350717116456) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 53332555817037) (lf 811059)) (node (node (lf 126455112851618) (lf 138553498501216) (lf 126455112851618) (lf 126455112851618)) (lf 1597507) (lf 1013431976714698912) (lf 141303956119745))) (node (node (node (lf 1695903) (lf 3178809) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 6241787981) (lf 132506789404841)) (node (node (lf 120407194820755) (lf 3424627) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119913) (lf 6241804357) (lf 69826572574767)) (node (node (lf 2886000675) (lf 1572928) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 123709890977949) (lf 8523849851)) (node (node (lf 101716168319113) (lf 139654889193596) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 1892579) (lf 3326211))) (node (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 8707854109071898132676) (lf 8855486620552901755048)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 794649) (lf 17114718383)) (node (node (lf 55528894275619) (lf 131953878499386) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 12913153249393756454942) (lf 140754468831452)) (node (lf 11611234467) (lf 1468216364308684866) (lf 130307497435301) (lf 3162383))) (node (node (node (lf 87421443301523) (lf 3359067) (lf 87421443301523) (lf 87421443301523)) (lf 12550840499) (lf 16040714443) (lf 68727060930661)) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 122610379350227) (lf 132507192074449)) (node (node (lf 125906229502117) (lf 126457259802696) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779568160) (lf 17114587343) (lf 141304359002353)) (node (lf 11879686315) (lf 114912455614661) (lf 1071984270166999238) (lf 3490077)))) (node (node (node (node (lf 630813) (lf 3309867) (lf 630813) (lf 630813)) (lf 7449468967) (lf 13758980291) (lf 66527500738601)) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 1080987069898670284) (lf 132507057823949)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 95507501207548606221221916) (lf 8389369947) (lf 1859763)) (node (node (lf 26940786663461) (lf 136354743648356) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 1153045214430625952) (lf 9482770506747171569856))) (node (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (lf 62125695688745) (lf 7315628109) (lf 136905372803301)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023577) (lf 761877) (lf 16175194343)) (node (node (lf 11208532131) (lf 1867876) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 139103322218653) (lf 8523833403)) (node (lf 6789194545579406164104) (lf 6778626117) (lf 1859747) (lf 3514795))) (node (node (node (lf 3556974613) (lf 3195211) (lf 3556974613) (lf 3556974613)) (lf 132504104607913) (lf 6376005711) (lf 16040960203)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 6510157849) (lf 1974385)) (node (node (lf 55528894341157) (lf 109964048269376) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117051) (lf 140202833862875) (lf 1153060608667254972)) (node (lf 12550791339) (lf 13893181639) (lf 1062975421309026468) (lf 3293455))) (node (node (node (lf 86871620378770) (lf 3211615) (lf 86871620378770) (lf 86871620378770)) (lf 12550824083) (lf 8781650092566125297862) (lf 68727060930605)) (node (node (lf 12819112095) (lf 138548666662936) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 121510733373595) (lf 141303419347153)) (node (node (lf 1026919682631073957) (lf 139651399532616) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 141300197744829) (lf 6510338141) (lf 141304358969569)) (node (lf 11879686309) (lf 114912455614601) (lf 1071983720075411622) (lf 3293473))))) (node (node (node (node (node (lf 141841429446674) (lf 3211559) (lf 141841429446674) (lf 141841429446674)) (lf 15906349229) (lf 1044949476249747652) (lf 57731273498665)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 62128917192777) (lf 13429788191944442740780)) (node (node (lf 12819095703) (lf 105564391079976) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 8191345281055680184474) (lf 8892402629997261095088)) (node (node (lf 1324083581899038754) (lf 136354072559706) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115288670369) (lf 12986944728738600452128) (lf 141304224751857))) (node (node (node (lf 1679533) (lf 3277107) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 14698504387) (lf 66527500509225)) (node (node (lf 10404368998033204142098) (lf 3375473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 6107586579) (lf 139104127590573)) (node (node (lf 123708011454617) (lf 125356405981236) (lf 123708011454617) (lf 123708011454617)) (lf 103916399665309) (lf 8389402717) (lf 141303956185273)) (node (node (lf 57728185999397) (lf 138553901154406) (lf 57728185999397) (lf 57728185999397)) (lf 13624713411) (lf 6913024067) (lf 3187075))) (node (node (node (lf 10134659219) (lf 3375425) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 15906480331) (lf 128108474212521)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 14899888326) (lf 132507192058031)) (node (node (lf 12013854883) (lf 2080894) (lf 12013854883) (lf 12013854883)) (lf 9298023808193998979228) (lf 1135030266232406172) (lf 1711436586065559612)) (node (lf 8560118009301034107016) (lf 125907840344261) (lf 13134568226422340206628) (lf 3227913))) (node (node (node (lf 99516339626131) (lf 3211601) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 7449862223) (lf 15235375275)) (node (node (lf 14832607389) (lf 98966247473176) (lf 14832607389) (lf 14832607389)) (lf 94905178115550791936065562) (lf 52233044189259) (lf 13577312605488510992464)) (node (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (lf 864796144299262110) (lf 140202833862863) (lf 1720444884831944766)) (node (lf 7315234859) (lf 15503777987) (lf 13208364209916567371814) (lf 3227925)))) (node (node (node (node (lf 13020446866) (lf 3424553) (lf 13020446866) (lf 13020446866)) (lf 3288719399) (lf 1044949476249731208) (lf 66527500755017)) (node (node (lf 88520954912905) (lf 3424613) (lf 88520954912905) (lf 88520954912905)) (lf 11363446580124630417428) (lf 123709085573321) (lf 16175177901)) (node (node (lf 1318945) (lf 125355600674856) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 999919527894007962) (lf 1007699)) (node (node (lf 127005338443943) (lf 126458870415456) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595480224) (lf 141302345474257) (lf 141304224555201))) (node (node (node (lf 647215) (lf 3473717) (lf 647215) (lf 647215)) (lf 12819226791) (lf 5167996997) (lf 128108608659625)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 14698569923) (lf 62129856897103)) (node (node (lf 2617548835) (lf 138550545711156) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 8389369885) (lf 16712007864)) (node (node (lf 101716168335525) (lf 139654083887216) (lf 101716168335525) (lf 101716168335525)) (lf 15235342531) (lf 1876195) (lf 3260675))) (node (node (node (lf 10403111059) (lf 3391811) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 14832738501) (lf 136904835670185)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 122059885166742) (lf 16040911055)) (node (node (lf 29139809902627) (lf 123157785346106) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 69825498701855) (lf 141304224653533)) (node (lf 102816082665643) (lf 125358017388738) (lf 130307766132933) (lf 3260685))) (node (node (node (lf 98966516727957) (lf 3473749) (lf 98966516727957) (lf 98966516727957)) (lf 3959840803) (lf 16040730831) (lf 129757540335786)) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 104576584825608357357961290) (lf 13577312604388730732592)) (node (node (lf 99517413531813) (lf 119860189937736) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 14967070879) (lf 140754602934462)) (node (lf 4094009381) (lf 44535120453701) (lf 131407277777095) (lf 3195163)))) (node (node (node (node (lf 13423018121) (lf 3195179) (lf 13423018121) (lf 13423018121)) (lf 4228243499) (lf 1486230763086635074) (lf 62129454227529)) (node (node (lf 828746454143238280) (lf 3359079) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915996995749) (lf 132506252353737) (lf 16980484301)) (node (node (lf 10625612834976808796184) (lf 138549740404776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723839311901) (lf 68725987057755) (lf 679987)) (node (node (lf 126455515512999) (lf 139653010145376) (lf 126455515512999) (lf 126455515512999)) (lf 4765294659) (lf 1153045214564941984) (lf 141303419248833))) (node (node (node (lf 1695919) (lf 3277113) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 7315529805) (lf 136904835915977)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119897) (lf 6241804309) (lf 69826438291535)) (node (node (lf 3422871587) (lf 1638472) (lf 3422871587) (lf 3422871587)) (lf 139101174472861) (lf 139103053766861) (lf 8389615707)) (node (lf 128105521160357) (lf 6778560579) (lf 15504007363) (lf 3350935))) (node (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 1695823) (lf 9150634525732254580904)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 864792845361676440) (lf 991305) (lf 140203773452495)) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (lf 11732417495893935505438) (lf 12913288357932668928030) (lf 140754468831420)) (node (lf 12550774955) (lf 1468229558850879559) (lf 1062977070778040516) (lf 3211535))) (node (node (node (lf 10268893331) (lf 3391835) (lf 10268893331) (lf 10268893331)) (lf 12148170915) (lf 14966972615) (lf 62129722662989)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 122610379350219) (lf 141303419363537)) (node (node (lf 810742502202319010) (lf 131954818023496) (lf 810742502202319010) (lf 810742502202319010)) (lf 11806208975238779502624) (lf 17114587295) (lf 141304359002337)) (node (lf 11611234469) (lf 128106595147973) (lf 1071984270166999206) (lf 3178785)))) (node (node (node (node (lf 630829) (lf 3211569) (lf 630829) (lf 630829)) (lf 7449600047) (lf 14698520779) (lf 57731139051561)) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 745555) (lf 132507057823917)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187765) (lf 6241869853) (lf 1728691)) (node (node (lf 31338833174565) (lf 138553766936676) (lf 31338833174565) (lf 31338833174565)) (lf 5570617411) (lf 1859683) (lf 9482770506746634698944))) (node (node (node (lf 1812111379) (lf 3277117) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 100344827939109294114947140) (lf 132506789388489)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 565269) (lf 17114734831)) (node (node (lf 11476967587) (lf 1884262) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401697964) (lf 1135030266232520908) (lf 8255135803)) (node (lf 8560118009301034123428) (lf 11953940561512800755778) (lf 1876069) (lf 3547567))) (node (node (node (lf 3557007381) (lf 3244363) (lf 3557007381) (lf 3557007381)) (lf 864788446912544936) (lf 7449747535) (lf 16040960171)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 8120967193) (lf 62129856946281)) (node (node (lf 10773132750418941878306) (lf 119859653066816) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 140200686117039) (lf 123710025195679) (lf 2089087)) (node (lf 12550758563) (lf 127007486189767) (lf 1062977070777794724) (lf 3326223))) (node (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (lf 837768498751226002) (lf 1712209) (lf 68726792429645)) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 122610245066955) (lf 132507057660081)) (node (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (lf 141300197744825) (lf 53332690051153) (lf 141304358969537)) (node (lf 12685025453) (lf 128106595147913) (lf 1908841) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc3b54b798e6a1d0a5bbc2470ddd2dd630085c490db22fc43642f385e61c82447c8bf111d2dce3c98aa696e3199c2874a378e6a19d455e8a370e852dbe33382fc96db014c05d4b6b8d5619aa52cca590ec52d7e5af876696d3180455e8b310ecd2d9e0c685f696cb1ab42f24b63902229ec3924b618c5617da5afca590e4922be46f86ed115b22bc4564b5d84ea1c825adc2790e412d662d681730c5e176a5abc34d0ec92d5631f870c8fb31f640184b538c52175a3e4c0210f92216e462885b082d2d463558708910b221c4424b4f8e3e109c4f482f30a1d2d360ef82fc96971ce4184874690231ce440847a7937e19d43d34a37946e23225a4c7150bcd2d1e46a8a650515235e46b8b4591b2229a5a1c6db0cd12d065728746967f1d0c5728762967b1e9c3924a298b7a28a259dc2ff0ce61d5a59cc3490dd21aac3b64b3782b628c259ac19d0dd12cce33985c49663237444dc8bf11352cbe2da8668965b16b43904b2b8d161c22594c2470dd12c9e25880ba9437286c2e34a718a661d62426c34d14e11efe3df884c939327244474b25890e1bba505c6ab0bcd1ea646387a88f571eac1db8a0a93d727ac01849cb856209a4180828a917b1f2401047a7939622f23d2c7a70f492c8e1898746950f017414648a589522a1a35dc0310d761f7444088a49643231442d4341874e110c1e7433f8682008c19f4ac1892a2b0258fc05100f9224619b8890963b113422485d6963706442fd4b198d8e06442fb4b15962a14ec3528754962b2a0458a4b17824a14f42cb4b158eaa1d5c29e8890962728842144b118ed61dbc1b08a2695e70fa45794b0f889e0f22586c00d07ce17d42fd86c703252c2e22783ce960f2c0c35286a7160d2c262d685da960f27fc0148b05866e1d62581c7550eae0cd44ff461f960625d430f891096071814303890893ff14e44ff4b01859e049c04c4aff86660a8a57ec3df0be92b5635e85f4906720cc56a872495f70f0c2ed4af98316070a57bc56115eb0f742664af38d8a17d2578c20300512bbe29c89dc95db0b343964aeb8b6a17d2574c2ab0e592b9e3a18ae594ae2322530c6ad14c12b8e35f8a2495c328dc445484380620d5c3ed88a310852b7e345875495bb16bc3904adb82e6190456cc5af0d121762554c45d15512b5e1f0840c95ab1efc4614ad384ea0c7c15047df858609741c447b780621edc3ef4ad186120b8a552c4a915492b3e1d283ea959b0ca43ad4acb81720bf2564c69d00512b1e199875890271efc4094ac58d6e1d8a407c8bf101d2b0e55f874695831a743864aa38d422a8a55fc9c910592af63568abb8b42179255cc5a10d5a18042f34ab78aea1b5c3b54ab587c217d2559c459082d2ac61178038955f18c43944aad87a61792555c82b10912aa622f8762954f0b1c396482b919a20aa54eca9d0ec52a962ac84c8911b23344464aa38d4600a252dc9c10d5a296a550c6490e512a7e1f084cc8f731ee445e4a9d94b227023f6c8c50fd92a6e45e88bf10952a663278a5e952f1d9c2338764952b09d417b47d78062029c3eb87ef918e1fba549c6750c0228c23e0c8290f82235c3b34a9184ba0e42547c32905ed2a362b38a8b8da61daa408c3030e8d1eee3dd881095131c6441488d911612a1e2b58a85884a143a541c5590a112a06353802894ff0b443954a7d8e8e29ee45d88cb919a232a53cc7950e5129de2b284c894eb0b1c3954a738ef61ca2538c54b0ecd29be2b184c894db15bc2674a6b86020b82534c6bf0ed5299e213850e94cb1efc4194a6387c216d42fd4a618f82235c3b24891866a00a2438c8bb119a20ac14747bd8f7a21c2437c891115e21ba435c8cd10d5297e165872e94bb28444174a5b8eca296645c8a5791b2235a52aca371171294e45e88bf115529462b684ce949f1ec40534809916e2022526c6bd0bed292e17088398f8220e2524c62b0e51291e3488756948b15942cd4a4387c217ea520c0310fae1eac40b81cc94331e142b1859a9037286441547b18fe61ec440d81cc947f1e443944a3d8fe628ee451881a947309a4184828a946f236444b4a35889e00a2519c3bb0b9128c62d085c6945f1df43964a21888a2882516c5db0bb2114434f80289457176c2ec84510791289e23c8a269453077c3384a27846600e2512c77b0ed5288e223850c9443111c3aa4a1f8e3e0bac2844a1d86ca0d8c01c47758d921dd43b54a1b911a286646688ba942f23cc02e8924913b22bc44e4a1586ca15dc3b84a1381721422508c7bb1121283e2298668941b16d43904a0b8f52001a504c64f0e51281e2ee85d70c8a05da502c5ff0e512786003815d13c1280e2588a01895e003a4ffc537005127f619689dc93f70cb4195802893f309ec4fbc27d001d27d63358671040e111c01449f387b2132a4f8c0b113b927be20f802893db1b54369803893d71f5c3e5c0210f561f2a3d2c7a5000d27a62dd84270cdd279e2dd89e58b7a003a4f1c00713c300843d288c50f91277e30a85c693bb1a6434b802893b710942b8850493b319d44ebc3130e8927561f084c693a70eec4b849d188420eca4e7c00700621ea446387d6939b1f5c01849cb8e8627263dc88ce938f0eac1d38668938b12ac256800e938706342fd49c18c121c924dfc6150e4926f61588934937724d44dcc2bb120526de49a82b11235) (q (ReplayFast.packedGroup 6 0x127c289854b0e32135427884ef0b3e027c05180a10822001c4ce8c670d221d5c3aa866f01ce07e4116854103c2113c09f85dc800f0e843e085a50f52001c3fc8861022e161c2168ab28a2b237c45685150a96153c2a68c6513021ca42ff862b0c7a190c4c1898512de1ab424386e70dda1a440f68247047a1d5c4af87d51122227c215868698cb237441688891905145628a8c851302319432184d112dd321e25084a30f4932163e08c8392be135462588f08a2b145426a8c818e5a24d440cc2d311d1145647187bf11b620943fa88dd105a09a41a68301055a0b8c5be82e106e6027c051814f02ae08ec0e6881d10321f4428a849f09de1c641d087ac98ff258c315896498fb13444ae4c7b80ba2392253c4a70f592d7e1a682bb16bd31e6313897298ef12944134c75830606044e74a5994b21c92639c5db0bae08140bb4c71922a317c4d54c6f848e0dca636c30518d7055c1454c69894e129405089ce98cf16bc34886690eaa1d5c5108c6298cb16bc34887550eae175c2278c6381ce1502630c7bf11c5317e12382ad06e53176169873298b71f9c3f84c598d561c0a62bc5ad0c5617d2592c247164931562d685d698a70d541a989ea98a32574627c6370e51216e4ee88910ead21461df885b10a13136134882698970b4c3964c498e7a1cfc4c54c478eaa1d6419b89dc90bf105c3d6885e9887168c62147c1869a1f044444c458fde2732621c5a5139d310641d8416987f30fc15d82b1120130fe48382b5123d30f648182b5123530ee61d8c1e91130c044444c3b8e7a1cec4a64c3983a219b261bc9930a2e261a61ac5750aee00e2619c46d08ee1032618c9070c32259a617c1df13e930b6242848113d50afe48182bf11d130ae1168231029530a60c885fc984f077c5ec866a984b2f643344c23806e11cc338887b03c1308647c8b7711c9307e4998c1d972a1d9a60dc1050175306649d84dd91d2137449b4c17929e252c26e88ea982b16f4609c2770e41304637986f90cd1303e39c873512b530362db85f498171864311899c9813240c15c88e8980f24544ab892d119a267258ac93d116a246a0a4c00d02922c362148670957b1cdc39c894c94bb098410088d983ea19aa466c3090e7219d445a8abf0e89231e334887b0d51231633588bf8bba21de09f8876916f188c39248b582b628e2459c601122122c615282a3040605e2451c6370e5d222613482ad110f056c1454881884e0eca43dc66903f619c243bc1f702ed21d60ac8a3090c7181c52e485d8f1e2c52427c5b7161921163008abc804321140104007908a001a018c88100611ece44087b28ffb22043fe47cf91461f3a3dac8a30f691ebe45187ae9043228c41047ad916e1eb2401c8b710051fae45b87ea8fcf22dc3f347c7916e1f1a41dc8c710b9205e46388169003231c40047e5918e1f922d5c8c50b551f4e46287d2902b231440a4719917e1c62413c8cd116510fe466843e874723341d14825919a21da3fac8cd10751f6e46c87da8fc3236443a40d3910e034a022c88700891f76443887a8e3322d438c47db91621c622d5c8890b5510fe431843e8747213c1d14273904e09ca3e9c82504e5034e3fa80d2808b1f8402240318fba00c23e7c7db006100863e980208f9b1f3401047b58f9e0082003c7b5000d1ece3d980068f5f1ebc00347ad8f5a001a51bc601146d2b862d08ae0972316845c84bdf8b5e2f7a5d3c2d5174d29fe3228a7e951f09d45474b378c0e2cda58cc5b916312c6e2dc8b1a962f1e3c58b4c058e6a275a601c7350ec93006321872e97ff0454157837497fb039c2a38bfb804e0d1a5fcc4250a092fde246840897eb15ac2824bab8f262eaa5f9c3e90bf92fc6093859c97df1c14237870c87df0fbc3734bed884a16d4367866897d718e4397447d884a11f25f4c4a9098d2f9e009809a97cb198c286482d917e20b25f1c2d1174d2f861f0840697bf1a4c33484430bad2f762ff872e97b7041417b4bd98d1a1a3c0144bd793ba1d5a3eac7d500612f5622785dc97a7158c3b74bd18a562f3e18d8746979b153c3b3405b80b60c6c1464bcb819e0a323e8c02111021f425d0cba10dcd2f26322872e978f1cd43a24aeb87c218ec57547a98f52001a42ac8b710a92f160ee82f490a7231c4294bc38d9a1db25e0c04901ae01b25dfc01301312ef639b85170e852eee36687709773077c17a4bb784ea0bd25dac4a909912ece1e185d697630f642634baf8ada1dc25d6c4a90e412eae325872a975319143954b458cea2e8a44bcb45112d2e9e3278730974b193c397470b8f2e125c3854ba38dd22e863a28b9f919622a25cec3c70bad27d617e82f501b227d25cdc6730cd52b2634f8ac8973318645944b978eca2e561a6893486d7141410380d9144200a21b4c36b00660da20dbc53b0a7a00a20dac1b7036a103a5c9c025004e0cf25c8c6030e4a29542f44b8f854a0a84071806a916722cc38c4b2b82ce17623bac7750ef61afc3b68a1d16552e3636583630ed91dd62ba8774971312a42844b2b8ef61ca43bd876d0ed615d42bb8b870ac619245c48367044a2caa5c5c26912652e2637d849908961d525c3c35f00712e162bb876e94bb056c52e8b369707041c26747d5918a1f5252eca5d05152b862f28ae10b892e063b8876b06ba1e8a5bfc2450ddd2df6134828a96f7) (ReplayFast.packedGroup 6 0x27c3db87cf10c21fec20b8117085a161a654cca91205330e24f80590e3213bc0998cc29993134c4864ca99276090416d81e3181e09a41848ca9198a149c5a588c91072295c17087650ece2a5c10c854f1495331628b854b16962b943b34ca999523312663c1170fef1f543fb4cc586a60d5413483090a4e2d2c26988cf1192261c41687e114ae152c24f8b7d051a1d8c2778719029e0164661c4630742273a660c0f319552f4610b81cc80b72f4455f805a997f04c40f281cc997b055c1484cbb829e073265cc35306aa09a4184854d196f324c4e64cb5829e278a655c26918ce0a343da803f0fe6029a120c94703c60b6c6078cab048224ea659c269119e2324416871910720b8c170813b039a006c0ab80a7195f01641484cad84d20c245258a9711ba236c41688cb0fea32546338b4b05c614b465687ed1179292e13483090f9e1f543f98caf16961d14296852f117a319c0f38a4b105132be13488cf119220b441c8cad05c51cc636380388483139413483090a4e2d2c46788c9105a20e452b82e305c21d943b382190a92153c2a6824109a2135465789090f9e12a43f984c7195a0f8415589110e621ab43248912995f233c2728309195e0ab46404caf843220b46574cb180be0a42657cb7d18ce1ec6656814f0f6132b61348c95051a01640534cab83c6329c49d8903172a32a41598c4b11d132a62938b4b119e20b41348309051a01744748c4b1729329e120893a994b07341734ca3856a250a0f1c1e31235328649586ad1251327e26a88e68d4f1d643ab86a713fd32762698924993718cc55a47ab99121f6c2e4826f0f5532262d285a30f51078e0f1893a986316bc61848838f6e220c2aa41e383c62512628c4d511f9128625084a30f5114560a281e083c714540f1873d128d078e0f189468a4b0c042924c318d2217625ffc3e109952c1604e85088fe30724335421d842608740d4443f813a0b8a1b5c7b91079078e0f1824189a6250a0f1c1e304820ab442d89348483216c0f1836b04821fc42a48761193a10fa2c1c58306e910fe16d86ab0eae1d5417f8b930a722df419e882b03fe07e44248b050d5610fc4b386ad12ca16d4335443f97fe0dcc123843e960b1c143848649093211a433647f183c6090458287f111ba1d9c1a689dd0a7230c4348896298631d6417f8b7d105e28440f187f111ba1d9c1a6867304d2218c4b286730d1630c42e583bb18a11fc64168b7d05fe1fc2582c2db0eae0bfc5be88291477295c60f424190b6090460e85490a9e32740ad814d0d560b6c3ab87550a720cf40ff8b0512c628ec64485d912ce16b464cc6ad12c92c163ab81ff0eaa14e417f87610a92056c35582db193220ac4248bff06e62c141238c89087d32663ab81ff0eaa14e417f8157029e056c355826909ca0b6c64a828d00b201745828c89087e091c35a837310921fd41718a4f05c110fe21f88f8991318f43824b05887e23d2581c4d511d928ee4b18c7f0c7a1ab44b3424190b609041aa8c9a8483139447187bf11b61fd446e824112690dae1b58a3b10b62e5a577c6430e5128ee46e882d19111fc6577875886d7078c0ad836b0fe22e5a209c5af0bb90dae0f1815702b632642a6854f0a92237446f882d115a32541b58b030826281629c8b0488272814209436b91ba20b464a88db0fea055c0a7826909ca28ec1a989cd09520dac577875705fe324c1464a3b9476327657784a906d528ee46e882d192a236c3fa8157029e09a4272875705fe0a3417182e100b2029c3f98a3b126a238c3df83730476073264cc1e30ec623744168c99193a32265be82ff191132761aa876302b61fc464dc8e30f7e044449a41a58dce06943754c9989ca078c3b188dd11b61fd447187bf048220b41348c8905fe0a3402e8c80992f1a443aa4c898eb2208657787568fe32c1c49e44138ce62a8c583899b0dd21b9c11e8c2c848320b464a8269069a0c041b98b7d051a0b8c170823b0482053c02c8a4e83c72ba4209854909520dac4ff853904d20b6c0f186ab0ec2216c4838301087e2394292c05d17fe2aac146443f89521324263807900ee02ec28783ad001e2774106c5bd03aa19aa0f1c4e50826153c2a484a906d627fc0f1820d120e14dc4488c88841b0d3410687648827216c483834d0ece2ba447187bf11b61fd446e882d06020d342728b7d0222104c1064111860204441ba4413860a09a40ae81e5121e0b84583834d120d083646e882d192a238c3df88db0fea09a41a68301041a0dcc17182e116fa0a34017803f0262029c3f887f310061eb441087b502c20edc1258525082619dc242843e992b09a41838c4580be0a32106c8e30f7e236c3fa88dd105a09a41a6830105c60b841468373007e029c1068c4499271fbc40b81cd05ce00fc0534c918b5e1a542ee4c8f8b5a18a42ec4c8d8cee12143734c8b822e161a644c6990ead20ce0ad861d10662df2642c15b0b951f5e10c87d686d71d643aa836b0a11216e62385370a72216a28ac5151235320e1f0863315a9145649d8515128d31b626a88fe8a2b240c26985148a5314a429287ca98cf09a46364c65851e312638984b90b911a1e09e81928a2b2514624851515661a1a1cdc39b077d30ee3568b969567152c49c468792860b6c39684d511d20b4c61d451591c2221446d882511ba09a416d8515130e))) (q (q (ReplayFast.packedGroup 6 0x2f5440789ad12d61fe41a68a9b115d16162c28abf128a0e842a48b17195f311c5eb8335036d011624f826900b2028c0224abf8b0a25044a283a1157e250a645c5330ab2165a638c489004221a259ac3bd0cee321255fc73d04d20ad431188b7117622e4446882b14ae1d9c3b186b310ba24f40ad828f1892016439e87ab18852176523833710b928ee2d68ccc8b0b1cf413483a1166a16145ea805b9476016c6388969069a2afa638c8b711861efc5ca88af18c3135c4ae4b5f81ea290202dcbd50e7a09a44d5896712ee0d3418086270e4a22ec45c882b0fea295c633805b139528ee5ea873d05b62d7c6208969116e28ec45c4c418e7a0d344578c610ecd2d7e39e89ab12ce25dc3138b5e966b0e842c2879b101f25045ca8bd5166a299441588c31092203a5eac2b5055a25a259ac941172a1cf45ea86ab0d5a2cd446187bf115e24d25eac76511ba238c3dc87bf101f22dc4074b35916e25a44d288890a9a267255fc80f060226064258849108e20b43fa8a5718ce2df402dc2e300b60b82457c30118dd214e4af881991122602407c969060231c23fcc9b1135a0ad445b45858f1e251215cc58506e908f635a823d05711fde18586eb8cfa1d12371cab90cea2cd451843a18742246a15cc8af0ec9045615c811506f1153e2d481810bcd15362da86910c5a334c335448b874e110c1e5445f89a6265a1d0c007128d01ce2d78bd50b5e17742ec86f30c7e271c1e4403d807a01ca1cdc7f702310b7e09d81cc848720b41464007800e24ea11dc15b195e322210cc7d1103a0c241348cba83c70c2439e882914ca295c46a876316961d14359852d0a5e19f4629405b952e1d940a780f504322902003c903000e329c0f1805b0e7a3314184823b0a9e15342938b4b1192295c3b28269119220e4170821905c6233c41680310f9e273440e87f31966128c25080a7029e32c211dc73d0ece236c4658cc0839717642ee86430791069e55f8b4a80b7016c5ca411785662a1a02dc793022e016c40c8527128209a41848b4b119e20b4464883911a222b43b081cb034e08ec33e82430b021baa11dc2691696232441c873d06120d5402f854d18861fbc2a58059014e0b9c4678cb9027612cc38c41a78522069c0d1815b0b0213443768ce0839709a4184854b0e7a28e41468c67192a322a0d5cabf0519016e39e82690566016c2a583090a4e2d2c46788c9105a20e451c828d18ce322a08bccdf1032330408b85170e7a232452b876304d2233c46988850fc20d341a98355093e134428c82df0e3213bc11d8ce30742007c6208c42822f330446988850e7a232452b87631072233c416880f069a0d4c1aa830904d2045c00d801f02ae32f4293805909a20e6c62187b70fb2331c3f788690f8e20242c380a70022122c17386ad04861b8c0e5818903550e6e3598940822f330446988850e7a232452b876304d20c24467882d0a4e045c00e805f0522053c0ad84d10736338c621439b90da214c25087190736130208bc73d0ec609a4184882d069a0d4c1aa84d10476056c148805909661c6464487f91886045c22f85868477338c11d8ce099c71acc670c99b180225da66fc30904d20acc66088cf105a2a1a660c527169532ee51c8cc119753376000803f197a073265bc2430cfa1ba2645c14f1971293e35a81cd0fa22072426c7d102b61fee45086828f6318ac3974007800e240a292c2af0a49001e65381e3000e2512294c2d311450446268897a800f1cf4134878b0f0e04442948007069a0c04156824706e6212c4248847105a1fd452b828d16fa319c17187670eca2a5c061814f01ea152c35a8cb6800f1cf4134895f0a96127c28987b111ba236c4708719104a221426a859f0a3213bc27884d10822028c050895d000e258c348864319a619ba3d8c54b183914a639e8269130a259c426854b093e144c1a6830111b61f0441387f5104a266c2cf82e109de072420886910cdd04462728a4f11ba236c47187f50f7e044466e8934847727343e785290ff6322a088c82d0e7a09a44b3834d06020ab4088837316fa0b8c1708c6704761ec2527c4e50e7a09a44a08c1d0a92153c66f834d06020ab4123876506e61ad44258849105a1fd4633828d16fa0b8c170803f0186053c5274cdf8e7a2e5c3568cdf18f9307639e8c1c99bf259425489d499bb0d3462fc30118bd213639e8985109a259a66dc34d0ecd306e60d850c997b09a41828cbc99a333442824cd98d12175a66bc5dd19ab21dc3374cd390ee176228cc519013e13c2668c1050a19322e6168c8a999f16f4390430784d20c1a65dccbb05cd33363168ab48faf09a414682e305c2016407a87d697971a443ad4307860e2f2a665c43d0f95149613485248fe31fc41734ca986161d140f382e098870d541a989cc986f1a0443a4861869a10520f1c1e3123520d626f88e685bf233c46487e109e213bc05182df08c6310c38c442d8882126220ac303022a0dd20f1c1e3128d090620a84ee83c7090416d81e3181e32a4216890d1216145c6628b4b06aa0d4c1a688c90fc2295c2a58763093e1354277846309a61f5441a82c0885b09040f1842d12760b6c6078cc5127110b649d8ca905560ab415a82b303c6090416d8c0f0e5a0d4c1aa8269130e30dc24f854b1696233c46488d30e321f8452b888509de13c43b184630742) (ReplayFast.packedGroup 6 0xe8409d8797092e0c2439e8b4b0e8a1444339859d024e00541b54117829e0c241a6813b0e7a09a41d0807f09b6045c4b48a65002a23545a587450a2219cc1b584e989b225e2271c2b51065120e308872486d71e5c24b863f081a1674386870308f2047c182c2550071090631f8ad8829f04ec1d0814f128a2e543c887f8829f0d3409d83a1029e26c44b4878d0ff1053e0a78945056a0bfc26d8833069a09043c6896311ea0cd44488127036e093624a859c84831e3413482b5069a1cf416d869b048214ec29980e71122257c19e849f03f2080c64789650c221c9445d88270b3e3244337866b08ea0e9c58942418d361e343aa414f856a053c4198945048224f20a7c14f128906263cb81891591053e39e86dd06a60d34182814f049906260928188829f0ad4134815b0c3a1c9445d88c11172223441587bb051e016462487ab104e201c40f85a50b42053a126c78d069a09043fc896284831e34523423d893e13c211dc8bb0e49086612d870883130e3c37f859c829f062412681a8827700b4481413390360a3208cc615121d020626d88e480b704cc0b0402d80b60e8408c813b1282020401682ad056608ec49a402d86121cf4134802d029e08f44148218847b2d2c28e8a4a843329845a5402d8e7a00b401785511959053e46788c9105a20e452b8a3918ce0b841718cb1029e2d7a040c13b12820204159823b1729069602c87ac81031d841a9872306121cf4134857b119a020446788d1119220b4456883914ae045c64a8a3918ce08f40d2867b18a6154410c423d86a60d5439e8aa90faa314c439848309c502062a48b4b0a2214745ca879501021e542cb811f127224f455284a90b5e2c7c390423b91d2068e3ca8c4a82770c2439e82690af625040d1876711ba236c416889b11961fd45a587450fee0b84171867b0cea031c3da87d10f9622f43f9881d10ce147411d813b039a321c01586b5042a1c6405380030b5618342f5823d07e2122209dc82d029e04ec14884b70e3108ee016802f19ba029a0d1c94103461cf44648a570ec61acc1348309119e20b4447835306aa2734120815b0c3219d411d85c68483068c39e88c914ae1d8c356824106d613a20d1c24105560d4c1b583090e7a09a45a587450fee19ec33a81a30a461fc43e888bd0d6620743b18bdd09d2237446d889b0fea153c0e682e7014613ac3d281e38b4e1c620d1c73d06121d1433a867b0fee2d2c120835306aa14bc42981e30f6a1f443f9881d0e7a1acc3b188df115a236c3fa88dd11360aac1b5826917ba13a42a781cd05ce029c02c8291033e068c2f5845b0dd913a615982ab19021cbc3ca8c7e84830d4c1aa83090e7a09a427488cf119220b441c87e114ae28e41468c670ec6053c35989cd102e073417380c3007e1f2c64987a90a4231a412044e98e7a0c243a2867b16961fdc1a984e918a61acc3b188dd11b620b43fa898089d30d4c1aa873d04d20c1c063882f10521eec41c8a5705ce1d8c35986e10dbe29040a781350351046602d84e90231292e184873d04d220e452b82e319622a5c07a8a4a89d325042748942949f19d437344e986121cf413482b5116e22ec45c88cb10561fd452b8b4b0e8a1fdc1458cb1060e19ec0a784e905c2293c3b244e9860e09a4184873d117a086440a84e9194929861348309115f12f414647fb8fa21fea08cc05b06121cf4134894102321d9c46e88db105a232c3fa8b4b0e8a1fdc17082e30cf6328c45749878a3a261a457c0c7061228e40a788bd102a0734015851d19550466651835306121cf408c8c67115e236c46587f516961d14183867b1303147410c48af82321cf43b189430d66319c184873d116e22ec4658b4b0e8a0c1c33d8c5290a714bc2968c528fe314842918c528a9b23243f084ee82330c2439e826905b620a4532883914ae235446187670ec62d2c3a287f7116e1aac35986730cf6301c2d78c53018e1fc202dc05b12050206093859680e30abc543405b80b61cf413483a10232020403889ad12d60d3418082ad130101c64a087890a921cf413482db0a9a2ba4429882f105220c44158a110fc2295c4248cb1115e257c53085510aa6258c4e6815b0c3220ec24f8b350f561f6c00180450146168420b807112ca13cc2668c4f07d214442c987550d2e126a457c34d115d29863c48a4905b615242a68ae910a620a452b873d18762592429c78910a6154c2a88c670e7a09a449a834d060222bc5be8849108e053c3fa8a5705c232c452048538e7a257c429834d115e29244238a611305153629985970eaa1d6406f820706790f2e1fb83a5079508f639e89cd188608f208cc1190a9a25023fec5970b3a11b424d454d926a0dae1568c408233016c1d08081928a1e543fc405b8e7a09a41d0857b00b6245c48a8913188e241c61f834d060202043b38cb10eca2a5c35586ad122216d408c890f0d2215343358909039218840f2c2e106d61c9208cc30104d226fc45d882b0fea272c17082e302aa05745af4081860209a446e88db11c620b43dc87f50f7e272c14689bf05c20b8c1ba813103ca030c076808102c204643fe8804988f016c48b83a117ab1e3c3fccc470a7a32ba2c2c5650ac200e202dc7f90b0a2f5439e826900b526064c088ae99631cf41a98abf8d6a1d92540c6a515012a6e26b8972901f135c4bb47f98b0a)) (q (ReplayFast.packedGroup 6 0xc2461d4d85859a1cba6c1c6451af5360616482a49aff0c243a24d7d82e60b0c1504d7b85aa1cba6bcc13f02f12ab655684089aef077c3354a5189522942125c00900d908461ba837b0422092a6bac779158d35ce1dd85270f5d04be2d2812f0b8d35c635c8c030436359a6b7cc4b00f935b63c98aa09ad72d043b24d698a4e2de20f5c1eb0495359e2d085e69acb04f40bc4d638576053a6b0c6791179357e1d683ea9abb032c1ba4d5b8a4614843e54d59862e355e29787469a0b08fc6824d558c561caa6a9c4af0e41354602e8292942712c45094d4f82da0a9a6a6c73906061d1222ec45d08ce1b9a6a5c4270a092ce659c83729a930ea43904d4789622a0a6a2c2a5008e2e3a6a1c3af07d535060f683729a7f02e417d47af8cea1ebc2e24d3d998a0dd269dc3ab079d34e605c850c8dc7121c1dd86e70dc617123d7ca1111a21d0a139c7af04e534de2e48715051d34d634983c50cd211e41d94d33860624ca684c62f1a112ede1948bb69a63238c697c7bf06e534b60ef866e9a4f0a9415080e31a4d34ae13a82a1064f0c9419380289a5309dc2d982a5054217642ed80e308a2349e1038028957f084455f4d258e861d1c33d830d1179238616582cd00291a0e2e086828fbb1f744704d238b661772690c6d10daa24fc68fc021128d129e22980e70051129625284a69a3b347429e81b715460cac3ab4d1d8eb21d541968aa28677277419d87589a37223c41684bb0b91346624b85929a2f18d468ac18f0bed344e1b0876e9a231b641af876c8b07160c2be87468b0723543df85829a1f09dc686c279001d342e3b28a9701de084c4e64d098c6a1aa2683c4970f2e1672682c24513d5340e07380db05f13406221842899ff036405d4cfd83f219ba67dc1f703c133e606d80bc86d711741b54cf785460a9c165817899eb16d42fe4cf38eee1d521f7c3130e9905661de83b707dd05462d0815902a208746794151946221d40a84cf398ea27340d481ed0f9508760c1821d0bcd05660ac815182a2278a678c56315c5069e0d38a3899df16d43688b1099db040405e4ceb861e05741494ce98ade1322673c3eb099d218e180826910c533962a9876699c708dc3834ce186a227aa66fc50519bb11ec33440f18da615c43b840ef81de03c43b34263844a098a669c7710de61dba666c24706262e8a662c8cb1091330e39c8744997b09b44134cbb8a222de265ac21b196932e609b812f051532d6107837294d3158c5344cb38a3a1cdc3a34aaf8f222aba2fcc5b50bf132be12384870dd931ae1878c6a995b0c3c14581e906e532ae2938ae8994b11942f24ca39092232c5914c93832608a43354c8f83ba19c2640c23306d931a60ee836305f9319e189837298b3055c65a4c4586223112624c767152e220a623c64b05ad310e39687290c8a0b5a620c7930c921cca61dc1ab0e89301e25089cc97bb064c2fe4bcd8cfe321421c87428dd700fc052431986321baa5afc5af0bb520fe2968742863b1ed441f831c96af1cf41aa8bcc81930de4064837296271ddc3b54b1183ba19aa578c73d16ad2ba639a8b2295c3049c1c84a1b8c3a056c50d872495b3168c2d287a495af0b543964ad5963e132a3d5c71f0ac61eaa569c7350d5a2e8a554c10f0b292a1e2fa8a658bf61b440c94a6182b61864123857f10960dca529c09b012e03ec0954a4b80be29061de83b713c528de3ed88c8946b040c1b349e18daa1db24c0c6950d2600a2457c649081d226619c833b0051225e3ab875506720cec51a48738eae1d542ec80e715e1219e058850c90a70bdc0fc82fc90671b9c5298724903f05cc2ec4817848e188c37647f986260ab40ad857e8dc72234454457f911e20b42e384bb8e2a0a2a1f9c6950d260a8415283f181c600a21f7c15513c10ee62da8ad4872f0c64340874484931694135882680431cd433a85a10c021ab41248763072e17945708a371132226c21c888d119622ac51887450dce03440f78021155215fc43483f309110e5e39a86010b4219d41cb88ab1152223c46585c509761d0a1cbc7350d5a09243b1846507721d943fc80f70c02168433a86e70faa1edc4328859072e171450888d10e8610d42bf8488872f11941cb83d484931ab430085a10e6a19d446e88db11be223c44d88cb115a28c42e28ab90dc61d0c3a286e903de04bc21c820f01a21f2c3e8881f100a0924602815e87731ab430085a10e6a19d41dc876311ba237c44788ad07de17121dcc6ad0c0219d41dc83f10dcd0ee635686010b421cd433a88ab1152229c44788cb14ae28c42e287430e8a1d940f783b901a21fe4403c7cb09c51fe635686010cea086c1088ab9112e1ba23d5cb11098d1bfe1628ad28dc31dfc62546df8f0a2f4a34fc10100f9138e232836b81ee27320c4c6470026102a0a7c61d0e49045e0a7830909c624f44a18117029e062425982b502760e8416d8741067e1e5c39e84970c7e0dac46788c90f72295c39286110dbe049c2ce859b01ce15241a287630d3e316236fc01515ae23da2f5c127013516ae2a88ac48313053c1848189127a138e27189428313250c0c484b389ae24da0c4cb95056a053c184835306aa0d2409d873d04d20e841b588cf119220b43f08a5714720a3445784b30e32167c0a687970c7e125c2ec81891592038429a859b0a921d8c661893886d7) (ReplayFast.packedGroup 6 0x3aa62838ea907ee378401c810b1d73378401c810709993ade607873d12b13ad64ab8eb389b623aa758c02d12593abe61e87249d5b1e5c3844ea9801a0f341e485b30ba600942218ea91d57042c081850a9d53002401c8ab1017608ac286871f02953a9e75383a112b13a9e1d0895b12a2254c01089549d4b05a40144e9f81ae02ea66ec47319b92b461348ad08a0f10942834e97812e026406e806c8a0f3a5c74f85b319ba141a751c8910eb5141e01a800d001212a428380bb004a0f24750c3f7098d3a7e74b80350682002400683cf004a02ec013850b08f637c274ec5710a153a6e2dc87209d33065c0a54e97884a34b274ac2a1054e0b240354e93868234b2748c7430a4e2582747c44907913a363398742984b00a420f8c249bb30c9c6ec4983934e14744c14e8b804a009c1a24e8981362f2400c4e878f2e1baa52ac6031ace29543924e8589a615644cb4d4b895e352a741c17305860aa2740c71b0b5a132c26484771a8509363cb824c9cff1124227859c8d470ce4351875683eb1c24381822103ea190412f4e398052319c71c4dc382ca370a73ec4970b3539ee3208e0e9cf309c43ed4e779a1e1c8273ac71d0549396e2d6818d1cb539ce3668a3a9ce316b43178e6f82ce28aa736c16f055139ae03c80389cd316b431785f698df0aec6374e67845e064a732c90d0c462642731ca270999398612881bc9cbf0f9c0074e5d89b6135c4774e5b8c5e17ea72cc49b0b39395e11287089cab39442fe4e538956003a728c6d10d9e00e2398c6c50e61393e40187cc9c9b109c6fa4d2f848e34bc46a4e4b87d200e2724c5751c81391e31189109c8b03940354e43802a1032720c6d30ee138fe2dc85b7001d38f60fe82609c77006404b4deb8abe37aa129c6c304a61c1a71cc0690545332e28e84f298cf0cc4197802893df142428280b113dd07b618987351096233c46e8c6706ea301459181ed1a16032c6654e378e3619c443d851495570dcc555828a9c6b1ddc5e942bd91d20af449a4a738c9229ca719c623106538c64658810822b091c08a4d5b82ca0a82544c7590eaa1a8444c48899112168454447f18e7e22ec45c88cb14ae32c46ad87f10d6615443b147f186aa1fdc39f87f10faa34926adc8b914ae32c445d88cb0fee1cfc3b38a970aa61f544e68d5b1a4938be0ed8038970f1dac3b6810b0ace2e1a0f2c34d03c938b617d810301790c861918321005138ae4fd875a9a3b1e3468e4e2983be052a35dc765152e1aea6a0c1f31a81389e4ee875a9c4b1b0436180389c471c6c4ea4e219c42243c30889989c43180c30e8910863b07cc18e4cf985f60bd40818cf89c3f0a2c14785c9019a10ec3e64e1d8c06057451881f30515386e2d086030b8938661528e1782ca003a70ac2b11381384e06c80bc9c2308141534e0f82e6207c2ed8d2788a2349a706c5970b36112c24d4e0b8ac62f4c3b5823306ce36e407e84cd07f6166a704c4ad00f9381e3c88aa08687039c1a14e05840e08141544e0393ba19aa174c32d06560ba401489ff083e142a5cfcb9f0dcd380623a8a518952143c52885051bff036c6d74dfd808e01f26fdc36305ea08b43b84bdb82162f6a6fcc71d0bf6303411881929bef37dc4da8737131537de39a873b131137d63378669045a07826f9c4d511d537c6334866d0b7a08ac0f04def8a6e14e444c8bd686770cec3aa485b8f16216a5d5c2d1175537b623883ad085137ae20f80290a6a02ac2844a438c76290a6f4c27b001d379e36c87709b5f04046d74de58a1e378e178866e9bc308cc115866a9bbf18a42fb4ddd8a3a2de26edc62d0bed376605882fa9baf180c4944d958c9a3652375c1270b3503d627984ef01ea1baa6eac6c90ed5374e326870c9ba3096c1c94dcf80f6003a6e6c10700a906ee0dd8014885b11a42164dcb8936164a59fc735167d37261d0891c9b8f0084495458b8b1604945ec87089b8b2bc45728d4c9b8706340e141cd88ee2ac209cc139039937065728cda9b7f28dc3a14dbd92a2056c4824b15962a240a6ddc2ad120536e608383669b6f143c28280db017536d601185469b67255433a89509b6301746c34daf809e02ea6ccc76f1b321daa302c6050c0225da6d6c05d11d52dd62d08b749b57263c26a88f69b53149c28e897e9b4f3694287850501b6112c2a34da588d2110424e4da38682143c28280db089e151a6d0c0790991367e07183469b3b15d45454d9b8816103422483ce9b33041c5134d978026071a6cac0130389364e11880389b2313544744d738a4e1d0a08bc281022d00b60cd802c82771d7c09d40078502001a20cc5bb0831150e06b80288a7f14fc0128542822f066c08b46e38c2e1b8a530c2ad14c100b63af802c8f831cf43e04d358c2e35ca09dc281027532a639c8ca880e71a2403940078ebe001a20cc4191a69286e15a8a1a82931c740a44b978e7a2e5a66dc73d19b5218e156886298d70ab46354b358c322cd23fbc7390fed146639f851890eb181c43a4c2388f6308a6bfc7391afd30de3038c369a2f1b1c68b45ab8e7616aa614c5b9185134b62de8d2c85bf1b3467a41e783ce0b7a28ac2290a29357e2388d5e99f704fc67d469f809e1a7a57ecafd0071363e0bb85dc9b1b0b346004b8f801205b45c74d8b84f61c82553c77f154d0ec61d884289b1321dc3354d878e72)))) (q (q (q (ReplayFast.packedGroup 6 0x3ba448e8b2312912fd67748f4f12390cde2548f42816b3cfc5f6820d0c5e18a47a380b50eaa1d6c78c85cd1dbe1e847518333066a0cdc1c284431bea3d2c1d0800917ea01b471d8eb4920330fc77c872511861efc499813b123e24041a68c6e9dbf2fb476d83c91dbe3d2c012844900123cb279fc20d1e8e02d43aa875b1e3217347ac86411e7d3d7639e8cdb19321d8a7acc7550eb63c642e686591db6304278cc3f7078e18fc4488ec70f413be64aa813b1255013e027800e94db12a45364ed992b2149c4a74cdf92a60d344b24bf58212040428544018abe10042854a5d9e7a1d8a05ac20d016a18fc2e68edb1dbe19a433786c11ec638ba05ac20d0b9a3d9405a45998276246a200c0f90b3102d67a3820d0b9a3cfc10685cd095202d4127c42519bd02d6283820d0b9a3d1c7ae864708023d643cc83c7016a12a41fb85ff1df2152439084cb163e01dc00782771e3a3bdc7588c3d0d563cda07fc1d1049e082205ac035006602d436d8a5d071e03fc5c44401895210042128bf488033d1c10683c70bfe191c2008f5f1eba174c2e68ef90a923d9c77b83a11db23c627b3cd0f05420a9c16c806900ca00a401c81d11ea510067a3879b0801326664c89669ebb08342e68f5d1ecb18b45f68edb1e963d8e2548cd09ec307fc1a24f5d9e8e08342e68f5d1e7f3b6c1e48edf0cd219bc79c802500123cfc01a86da9ebb3d847a3820d07ee3d74763c5591d8d3d8619f820d0b9a343c5d64ec78952142476384cc9ebf12a401a80b50ade1422200c55908013d7632383c718ce0e847648eb09eb73d542af80b50a113d661fb8f578ab22fa27aac4250ab614127a9c66b1b263baa7a8c2e101e6029a5e8c2e717a20b8a78bc7391e2d3c8e39c8f229e9f0c4c4a44f4789523d1a7a6c0af001d3d2e76d8f499e7200e27a3c56d0a0a3a8476d4f459c9e057a614c0391852003a099c1330e493d0e2ac8504841b12a41064f2d8abe3cb27a0c527131d3cfe05d8e2f08f6142a79cc669045a19ba797c2b711d108361068f2f1e72194279ec93f1e771ab44a04f3987ee3c6a79bceb714b13cd60c5814a816b00cc36d80b49e6700cc36d474d8e9a1d1c39c8db29e6319d46bf4f2f8b6a2fb458583cf0682009c3378cd11c5e37d2796c50b0b2a03e405d4f2b927a3ca601089409e4f00844b34f259afe249278dcb0b1e350836254820c9e470c241734f2189963c7e023800e9e3b16f4717866a841b2c2c106448b8b7a0754337420d891619341e640b5815602d410680288917122c1fb8f1b879e0d04012850d1b5e132a78cc3a112ae25644ad8c3f181e2962598cb3115e1041628281050a19122e24586570d7a2cba106c20d001d3a7e74f82a69e2f0b9c77489449e2b2e2c48d4f1382b6240a082c1051d3d3c464c984d511f526f64de891a880310042c94f0f92a20d344b14f0d92b20d344b54ee382b624ba3b4c2c7054505ee13a817a8a0f1da477185069e1708ac11282089dc70eac1d384af0cde37844e382f10a1e042c7714f0983ae19ba783c9f90e413c162e6872082f709ec0bd4ee78ae21b4c23e4de58ada2fa2611c2751dcd141e283876916162c3c2e683f70c5a18fc6118de49e0737840eb866b0cde109436d4de59bca12c427d8eb99a5a003a6f2cde11dfa3ae42128de49df7041c01c4edd93fe0cac3534c238a0e2fe62b68efa8ed3141c76e85cd1bc21da40068bf918463c0608580388ed3141c3b48edd0b9a3784587862d0c7e3bec77ec4f70cd211ec36d47699dba17342838efd09ee1da43344eff85420aa413c806a950b2a1401c4bf9895e2fe277ec50709523bec5fcc00b084e2fe277dcb0f1df30fdc5f44ef78742256a77acc6d132d3bce29a80289de315642a38d0f1dd93bbe35585fc9ddb039407382a69d9b00d47664eeb8296003a375c7850dd53ba61848303123d3b964a8881112c53b863dc872512853b762838ee1021613dc2b58edd00713b862548507089e0f2c2634e578466395a766c03706dd2fe65fc850e9bc71e2c6254bf981b6040c05d45079bc617346f08bf90a0e3b340858ee107863b92770cecd02162fe46f185cd1bc23b6c7704ee7864e0a9a772c473001d3b365fc85071d57352c509800e9bc72fe428383411d5634e46f18ecd1dc33b84771c47b00713b86334866d0e360bc42864ecd8466271c0074de38a0a142c38d8de297f33b842e68de117f2042c7664bf99dc217346f085071a963b8c00784b117f200e2771c103001e12c42844edf9db63b7c1e44ee18a0e3b82761c99d136626c476189a49dc30d047558edd0072280c2828c2308f634ec0138df09dbf009c6fa4edd846630e46f84473807211cc69cc4b11a713ac64ab89b31d62245276dc443074e0f2276cc9530d5a255276bc959136a245c016892e9dab319c1534ed392ae24b413482e29da309a418082e29d9f00dc1b34ecd8ad600e2530c31314c12f7631c8bdc937b26f44a14ecb8ae2280c2824ec989a6253a763c0d91b5d3a7e0248e9e9d8b013c34f8e9f01353b0e01089aa9d83134c4ca4ebf880211241e84e9387ee0e941e64c1b82d20822283c507001a306c74985b30ba6287475e8039016e042c285841f03be0f24335862d0c7e1b6a75ec27b045e3aee0ec814a9d273a4c60d4ea9857a1c9260dc00d00123aa438d85cd079e0d040128c1b0a09) (ReplayFast.packedGroup 6 0x2c4620985d10d26260458880b104ea0c9c77682fb0cc63ae2588c41313021a543498b1119ba191c4a186730bfe3abc45c8a571ed63d944a34f6b8a22271c4a38eaf1176232c5bc8ec099bb33744a14edd86b200e266ec0b10bfe33741908bc51d72198c21382fb1bd3287c6f44e8593de142c38f866305f5337633989bd19ba3dac7428edc9ed719cc4de8cdd0e4a22e452b8f659e7e152476e4f3f94ba3c0639a89449dbb12a44f74eb98952143269fc6ad127d337639288bb119614444e38cdd136a25b41f7893099bb1c9445d88cb16f2269c4bd89ad132a1ab4243883296231a24209447388e6284a4fbc5711ba9108617784210a1d104e05a84130b5e177445f8b110de613fc4fb89ff17960cb4014841f1e7d27de2d782031e0627dc5e546f38b5e19043798d8896233b743aa4a1f84fa34fa45fcacd02ea27fa27fc4af1e91104e2d788bf0826337427f8de11e0113fe66e8f1b084e13fc27b841f143e3d92209c5af117e104c25784b11d7210942818a0303be2d343358de10db5104e05a88bf082616bc7a48b111d723dac20f842503be05ac33589ef00521b6c6f08d02962309f405c8ebf1426143c7818de1083e10940148b1100713dae05a800f1e93109c1d9866908f23c6a573cae70ec93bce1ec83b29d7f02e4509885305ee143c4e380e7088a151a6dac9c70b2d22fe45f856f0b5e2c3c2e6803898230b1471c48bf917e250a588c107162122fe2d7863f016a22fc2ee8175095227bc5e2c9c712e12c460728054917f16bc31f8641016a22fc25485cd13d20fac2634b0f8d862c42536cde11789271e2988ef28b9b1094360866885d70d641754507804e36d21a3c203068d13d6254850f0172074c0e7800f07c602ea1e5c5b10b66003a176c2c7116102ee2578039016e143a05ac2ed0796141c05a83a50a7212bc27a83a70a1e36bc00580ba8a0f0bb41e589ff089e141c58743cb89ea0bb422785cd079629b405a800b095e0e9c28780db138d29b62e682ed089e3e0a2e6c0730c5a173427a82ed089e3b6c1e4800b095e0e9428780db1e92271e6d780bb94da02ea039c07305da113c1e58de500e60d04176844f079e12bc27a8c110a1e14e40058d3b138e02ec01a8f1b00e60d04176844f079e30444ff8d3b13d207e47b549c780e60d04176844f1822271c4ff4c1180e60bb422783cb1bca0bb42278073079e12bc27a8da30a6a0d04287800b1d7e34ec7c280bb006a03e42cd8c111e353e16176844f00e63e0e1e784af09ea368c29a8029161f0d044e3cd3b1e11174e07d8e0c80e7141c58783a5074e13d45288507161e002c17689c70a720e9c25784f50a1e02ec01a85cd1e360bb44e38507161e174c4ff807313d207e43ab4f7d972a251a4e3c507161e0e941d384f514a2141c58783a7095e13d4287800b05da036c05d80350b9a3c6c2838b0f074e12bc27a850f00160bb406d80bb01f2113c2a385d300e6271c37a859a8a0f13d4176844f0a0e3df401480b101ce0bdc38f827b04fa3e062878f7f884e003a7bec5cd05da141c7be83c313ed3df62e68edb1e113d2678480289e0b308c13a81f71e9127de78484fd1e0a27dc4294f7b9abe131a7bcc32105f13dde1c7872707113dd611682290bf93cde26b89748ff31fe446744f589ea0eac79b82ec9ed730443ab4f0584f6074c17e44f585da141c05a8f6b13ee13d47828b0a9ee715ac2b780389ee3156c7b7c55f00713db662889949ed3149c49d4f5385ea08841c542eb84aa0e3a0bdc2eb02f6082274fc97309b223d267fccff1d3d0bb617683ab074e093a7a4c32705e925c626984d712e12e362938b3e849f12bc668824f1e912dbe3bd8b8c93cb27dc56e42f385e619ba176c4a9016a141c4f28f6b1ea62dbc1764f538a0e02d44f28f6b1ed2141c05a89e51ea63dae696850116992dbe7b4871d0a022dba7b4cd39001d2ee613d8bb89ecf02e400742ed85da110c50fc2ed0a022d344fb82fd03ae077401480e3001e287c2394f659e3614044fc82f69ea714044fb82f685db0bb42864b4d84f62d3250fc10900a9279625480b50a0e141428489ef084a075c4f289f905e927960eb80b71426287c10189e51ea53d8e61f87249eb300e405b82fc9e97003c7a3c27d0e413d0e23b847b0bf93aee13d85b91d76064401c4f4183a6052a771cee3122d3aee75d80389e7f34e475c4f1b8cd23ce436d42ed85da19ba5fcc02112a1218e48c893110c625b21e6c599126502d605a8b0f079a18dc3248e9316162fe479f871b1e353cfe1a084a91685317e4a0890318be24d276fc3eb09952d0e79c824f16852fe65878e931bc9218e33a8862961f02d432185cd161e3b6c2e981cb004a08345d64b6d935a149c4c843f79e82269a19cc2a705420b34035420d8e3e14346688b6c816b08342e685d3016a3b7c58783f70c8e18fc5fc89430a660ce476ac3a11d910ce6299853913fe113c44b83390f42343c76a82a1058a01ac02384cd1e6f15ac2b784f71e913b7e05a820d1dbe18b45874f2d8f7e317a76fc0b5041a3b7c31f8b0e9b8337044084ed59a1e3b5276fcedf12853c664088ae515e13b7e5fc80b5041a2c3c2e985ff07ee191c76f8be90a9215641d08ef7120a254c4aa891d0d5a0ad479b4ef1981e1d1c774895b123a2ba44a44edf8952113c7788ea097f32fe405a4e3b8e8e)) (q (ReplayFast.packedGroup 6 0xd3c43a40038006250a34dcdaf09911a161ac835b00710b966968f6682730b9409c82e28caf075460d45e98b76109c7794003927e300c001421988b617920d2c3a1129d060e44c875a8007104c49e800312050546269896080071f4c209865700060aec2ac84970d0a069449a40038ab2104c32b800302a23c042ff8725092e1a1452c86ab043225ac45c8a570ece0d2456285ff092e1a141f68cbd183e247c193827505ee0bd405885e882a30dc42ff85a10e4a22ec44684970d0a1b740c18c3702a21a6a0c1c5ff0e4a125c34286dd1e020dc4460889d0306168445d88b914ae2b143b38cbb02a31bcc0a8892e9977232c21c88748007000c601cc030fa5000e001893e9103134c4c746858d1a02d434240039206000c3e9c4d312751d862dd88808d830fec5f44003997615242098657092e000c6b189350f2e06942988592834b125c3cb82190b361b04361811f0071000e20986571976168445d888d00e6069414080031289060e0c186b91acd1bce1a48f0d04ea0c9c17a8bb905ee075c0bc8543054d1a6e46187bf1176223434d400589b623f2001c4970d0a22ec21c88b914ae17fc460889d1ae21cd42bd854909ca1d843b28a970d56220c077821900060aec49a40038a9203ac45d88c1113a230c3df80030009086624b87970de61a3c10c46f3805204946da45e983ae00a2002c5490de624d2001c88d186e17fc2d088cb07da35641bc83750f9622f41818857000a321c41387d30076000c1ea85e9033a171c3398be907ba0f6478e800e8d0b1a3420f853108a919fe46187bf1176232c18b8d5d0e8d10e6465888d0cfe386c21c8b78834b17fc2d085490dba1a1449781a502a21aac379896a8d0b17fc39a88b914ae13942bd87610eca1aac2a486f3187e1a1265ec5a1117622342718c3711822274465815b063617243e588bd0f9a0edc42b8005190e32f43d646859172295c460889d1ae21cd445d87b90b421a1449a81ed12352c1e26d88e68ec3168445c8a57118222746b8876101ee2c1c2f24cbb882624f2635c9ff13dd300e299878d15bd2dae20f845486370c6c6ab4b3389a62632379c797092e1bcc2c9868f138d2c1e232888280e717fc1da8b3300e5227e0fb8d788d0b156434248759ab2338234dcd4110e91a163cb849711961a6c3398cbb0b250016002818107aa17a2271c3bd0cfe1712250c797043b049c73e41a582b60ad439288bb111a17241db88c1113a1eec10e882b1436153c25087111c3a06920a8c15b056a1c9445d888d0b920edc50d843b118222743dd821d11861efc45c8a571056138c35b815106a2350458386850e22228462287d082a30ad43ea889f0d0a006c70e826d02a12c1e6a08685113e22843ea87d101de0c441ba44e382b60ad439288bb111a17241db88c1113a1eec10e882b1436153c250871118d6069670f81a5051d128615a8725118222742a785e50bce22e452b88bb14b21d9423280f709c631d42508cbc90370354094469b89ca1bcc355869a8de71e5c24b85590432271c2c9469b8e4a22e452b88c1113a29642f28c0308ca03dc757443587b2003a209c6f3086a173c34d8b070f1e16bc34884130bba240477b817102ce27fc6fa841f1d451a6e37989b3135210d42e7896d0d3626bc2d78691082617744ad814d120224c470a881b1395240671c8f648de710d42e7869b0de616bc34884ff0bba24044d289ab0d5a351c4ab891516d62f547b583a096d7255c4d5869112d22dac578834d1c72238c796892c9203173c21a86910b5e177434d84ff0de624046a3c16702e237d44ff841f17961d5475187a1083e00a406c89ff1a8e003a480c5cf086a1a442d785dd0d361bcc2ff89011dc23dae1998f6582ea27fc5e54ee197aa3b52480c69116d60bfc4808e3984061a442d7816d1132107c6fa4b6b8eb61a9c29987a0962325044818c6f12691bce21a869108251a6e21a85cf0d36104c37985af0bba05d40b689ff1bea2f2c20f88988de710d42e7869b0b5e177437987550d4e080c4ff4435886a251a462c52f0a5a22f2270c50f01b6260221ac94316d62c4475b84e10b9e17fc25986470b5e24cc21a872505560afc77088db1196251448182bb194e24d42ac84a9118a343c71c83f38ba20fca71cc5af0bba38e40ba816d084a37d2770c5ff0e4a0afc1558f3d0b9e13943b28763172e0d4c1aa8eaf08ae38e42e886931302319c75cc069055138e62d784ff0bba3c6c6878175083e38e221aceb7128a3cf445c8a571182227445688bb11961d943b18903128224fc1a98cb70a9e3ae45e38b790dce1174186843518a53ae649f89410b5e19cc33d84ff0bba05d40b68df5001e107c01d8029017e1f3440387ad0b4e1792757c4d311053a3626b897a978b135c4a54b6b962213842598647079923166a58f490a223a32270c9471286173c46286890b5e17740ba8b1102da18fc32085ff09c2135c48444e19bea109c20f84e105560afc15d800f126a09e471c44e19bea107c213893309c212a46fa841f0052109c75b8ee111ba1d9c2a48f4d178a1422270c029172a319c49b800f04f2019c15182c509c223a2462c8c5128520f641e88dd05c21d940e48b6a918b2c4434486410b9e17fc4624cdd861209a417048c59d6e3abc45c8a57126616bc46287651206045c48d48c58d5623122e7c5cf00e5) (ReplayFast.packedGroup 6 0x13223d9c56d0f6520d61b188219806003a40dcee919851ece08384c8849f16ec213824e8f4328e448d47618e3602e45b88a1e8ea315b43b546c18e7224ca26fc4af0ec107960f287d2886701dc007441380ca003a15bc56d041f003c03b84c883cb000c3c086bf0aba1daa09ac89d115a1ac46b3820f0dd1000e4a38413000624f2037c9dd0a7227f43ac400383ca01bc47d800309aa264a001c06f134a000c4d58ad51e52104c329819b056e277434c892d095215646358b1712ae25a41808134856f3ca4299806f134a000c4d58ad50826194c0cd8651016a3e3c3ad8bd505fe27ec09a896880df01bc0f28f8880df07940dc8003082619447948ad503ca01bc33989dd017e2c1c1f685ff0af63e1c21987251c2a0adc4768559162d10ce35688bb11822234456889d1462386c373884502ba10cc22d8c708373136c26988f280df07947c4806f016a079479484130006194425481b91d46107c5b5850d07f61a7c26541b98826000c3288f2900de07940dc87a10ea906e605a84a90bd23e3c2ac8f5b0a12206c360859480df3ca429b87b31122104c001865313fe095c0b18651016a12a42f48ad503ca14e4037853309be15ac27c84f70ade127478d871d001e015401c84c501fe06e420444df9e5214dc20980030ca212a429981e515aa17fc26f88210ea20ffc26348218e4a3cbc41a89248faf075c50f47b38bfe000c56a8f290a661e8410a8f850d5a07943d98549137a296439e8eb48f67000c20986510f660ffc5f447b38826000c329865103ca17fc79485330f423e1435687b3197a27fc29b882103fe06f415587510e491ece0bf82bd14a9085629b89fb0ead079679481e5042a329a3a8c4a911762304446889d108a2ab41e9849d08da131a1cfc73d189908563c78127191507960f28942826b1ab42d0892d12ae1cf41a6826915e2237446d889b0e321fd455c8845073e3b4c1708043026a08543d9880b030d10fe29b875483cb2b5479485ff09ca10fc17f87510fae000c41e87a103ca1d54794483d8ea210fc17f8ad51e5217fc272883d0faf19cc4fe8e850fad20f620980030ca21d4421f82ff03ca2b5479485ff09ca02d47c789fb107a1f5e4b2892919be254c158873d04d21c9409988bb1172017c41587f514ae2bc43eb8766907b3e0c460889d108a0f4c7634751887e079456a8f290826000c32885ff1346259c49585a105621c9445d88b90f7222343fa8a5700e63e1441e875113ba27f409189550b2e15247ae483d92ce0bfc7c789fb12aa1cf441e834d04d23d74171871b0a922c1221fc1e51e52000c21f87a10eb110fe0f28ad51e52000c2ff8cbb1c4e048c3ad8673180e3a144b2892919be254c158830104d21cf439281331176015c3fa843f01d13a1620980030ca2194c0098ad50bfe3e0c35685ff1176230444688ad113a1b9c23f8aad8bfe16843568073155932ee2ff84e512ce24ac1588725117622e441587f514ae389c05f875b180e255439e834d06022bc47ae87d7952e1f5a603c0230162156474241e595aa3ca420980030ca2194c2ff89ff0a7214cc65e8f9305fe0cac0ff8c0705561c9445c8a5703ca3e32603cf85002606f40bf8c0711ba226c3dc8ab90e4a25941588928980f079465d896515e2254a0f2cf8519321ab435a86b319423bfc158898f12a6167c392873d04d207945ab88bb18ca209c0988c069f27000c79485330f4220827c6cb971d913bfe3558c990d5a328470189530562072439e830104d2079241ec73d069a0c04134883c997b000c79485330f4227fc29c820317ad2b567948f8d0826000c32986511f263bfc16184a915aa0ccc15082a904ee32f256ac4a91dfe0b0c0b28cbd15fe343c7b283d90ade2b5265ec3330eb61a5c4ee869917ca019c082cf7f02092f960588be519793bfe161833313fe14e40b78efe9f270b0c19980131f261d6c4ee80690242026a7c9cdef066627fc3a7816f04ae393407f816303313e46164806902462f9a7c7c49316d53e367948413000619443298f8d0f4237be6f7833a9f1b14cc19b8341095215647b285330a120cdc2f4841f1132060c34c89dd0a8602bc70b82a69e533ca44a344df9322137c47c4f8b80422642794c413127a3ca449f4f8989b623da794cf29128939860c58e609e53000c7944f8789b623e27c2c4d313213e0e4de87249ed7037406f82a29ecb2ec46874f4191d623b440888fc9e5b136c47f4e79990e39e43d24f0184f63d02001c003128d3bce26b897c9dc3077450f4ebf84f60bea757c22b05ed162e12a86c30b152c9e2828b270a153ab60e782f498732f643618c389cfb0c841ac838e98cb22344158c65104d3936161816f037938e64ff84f709f20cac0eb8f090e3a0bea70fc30105620dca108c94f04d22492065c0cb0421000e00189428437359c10d876485cb0b942874bc78d020c2c5e34e1d801a16ec72641d589ae24820b1c16303aa08222c8c11f0b2238947564dd9859e049c1c94dcd8b76109c43d4db592a620444b24bc5978a135c408895c9ac7107c6964d5d81ca00a26abc27d1d7e373401c4d478b76109c2e68b0f01753386058850e997b09d46ec80288007000c32684b2997705fc4de8a54986f077c0074c2f895202e413e8ebf114a0bf460dc56f03ba00e2601c5bd04f630ba43ac27d1d7d1bce39a88cf03da))) (q (q (ReplayFast.packedGroup 6 0x250446786750c021c6461d84b90f5d1e861558953134626644948dab119a0b5448846fd95c609961328415127e25141a184a317f211f443182d512823be40108c6c88fb0aac166847c894726544c6898f1f16265a1a1c2c705a23a9a132c93f1276251420a82650686128c29387a11235128e25482cd0a121a7c264447d928e149c581881111aa1efc43088e884870abc02e824303d910560f0872e84cb099420a82b785a20b4c15b893a882b1e4c0f0873284cb1e4c13240d78092035c035434388021e4c20a8343127510560f084151dd635ec6d544158a221cbc15582cd08290d0e49981e10e5e0aac20087930a2213941a183a10f420b54498847d09450d0e0f0872f0952131c28384010f260d0c16588e116263d941ec8b0b115e1bf437b844b0a8e03947768cf71af2050c33547b399f619ba3d0c2ab09ca1e844ad895912923adc71d8313119e20b426a88eb05aa3c546de828a8f430aac1d082d51df216842518946882b254c4d389a9131e259466f88f71b6a331420a44a39d6e2e5425188fd12d6149449744a3972a3c547788ee9119e2324416871914ae20e42518b570eca0b84171891b0f421ae465f8c950f652816229844b0e1910060f08728856f0e846f9426583c229d211ac613121d07860f08265046a1dcc15b8b7a85db1e242998c96846b07845c781e104ca08d417687890a6629c43aa820708020cf406f8596880329c42998a05112228842268401164d0bb60f082ed046a3bfe1d089329df3258c4a889271342263447a834d0a493bae1d089529c0b249c09d89a09bff25f4371899680970814702804b054137ae3c386a313fe2a2211acdeb0469012e025806a99e7191409d4265927e07845c7826519e607846ff84a91626193c26484c71b321df43bf89451da724f448d89331da619d440d88cf111e2cdc4814ee786ce3b9607e8e0c9da725544898b6d1256259c0ad82ad034d3b3e2d0802112fa34d44cb4eb589523dec28248639d8e3b5c5fc8eb510c62682763cef9135d3ad60108ea38276249a6ffcdeb1bfd3a8611781989d3b26b435689b49d33266c35689a09d0b00d47994e1d92b226d44ca88fd12d624bc78685249c03114c3544dff99e609944a38ef9128a008449e4c138b66304a6f5c2ed03c108d667982349bcb110424d426583c209945c7c64316252d6e13b8b8e8ccb0b3403481231d11198e2d785dd09fe05b45018b5b001d09960f082ed19e608d40f0826505db193c58942658952078467986550992131c7b283d91b321c8439385bd1e3e22c211ac6550952078426383d907ba3d942648ea1182a1c845568663032a3c7c332866705da0da411a826503fb07f40ff82a699bb0094013841f0a6233745934b9f973e1d0a5fccbf912b5359e3bf876f0ed61b4c6264bf997f22552689c97b09a2265267fc13d001d33ce0f08649162712a458984c898df13444a54b71801601f25b5c4a9154a2c4e2638d5f155910fe352843e960b2a94556c5051bfe143a27dc9ff09f61a6424541e183c2250a51ec955120a2ca44a449f7806a3b3a0f0c1e100061f4c3bb85330b2e2c4c36986d5160a142c32e8cf28cc71324331807b00711ece51e80a68cc717a400746539b2224ea23ec9270b4224a20f2c7851a25078600186630daa11f40f085af03ca194c32c8b6b16e1198e23e81e10ca6198c3d989448cc716bc2e7803313ee17444c086950a6a02ac66e8d4b0a161c7c25886631d32003a3d9c00308fa07842d781e50ca619645b585cf0bfe1dac3b8878506922ab43d98ab10ce6174429a8d4b18de359c38f84b119fe142c3318eea9acf352c390850900a630540074c6f9ec622ec46188cb0f7e206c4aa8905123a25241898c6e96d71b4c212883d138e2daa66ec9c71bd61412329c00308fa07842e786530c8e271c6a58cdd07d6379266ec4a91ea9324623c8e0088fb07844b8847d00061b543698b718b9e2dc2645cd4b0a0e13825b8c5af095217a426487210072040403d800f0a1e050432e85dc89c3109c6a584e11c3911f60f2897109522dc41ee8da708f927de2d789f696e3000c254876b0f462dc45d7483d884a21ea3d9c9811559194e0b88c908ca316843ed42b7856e1dba0f0c1e1107a000a15bc23309521ecc5138e01007107864a2893f0006322c3c281e10bfe0adc36a86510952132401c80791d51194635588c1113a17fc6f283d3157624f215bc00319161e140f0877103ca194432980030bfe12a475085e90f6613246f28ab100720ffc1fd822519a6144466e87251d520aac4de82b702ca06f266ec8bb11961b063608cc399863b92669c5090b2a36bc091869e99871d0c3a38db30cea0c0c4b34c8b83c2000c64586d5197b06e42548cbb9cd61322645c1e503c2322a507c41f141d322e3d180030ee231361af83610071301e12b838896e30d7c3d9803896d7123c01a8e9d164e1a6e06a859483c300d40f280030da610940f0869b118e1aa438d89db16d61e142834b6b8006079432887a3091e0f74773469b804a114c59341e1884a000c36980370cd219b438d85bd03c2143c011869a962f0d940078875896221d2583c5af0b992c1607c803895ab1ce466e4aad8b5e37844fbc66b19f617724d2cbd90b9907960f2894292af0ad445a492d8ada12a43a884c913ee334c3658efa907b3794254856d1b32) (ReplayFast.packedGroup 6 0x15bc6b4803905fe3b8260dcba910ce1d0469c8c1b001e12a46c54d3984fa34e20bec20502f9306e5d488670e82128c77e86731bda352c4a38549183534e62548c2f0172229471c856f1a7200e271cc0b9114a12a45098c3717fa37b453680389ad31d0439a8b411e7d34e60ee8de1143e310e1038a2298371d046b488c914ae3cfa4f3c45107a1219e4a2886700de1c744f380b91886229417d8c1b0ec1219e433806e98871d4c4fd841f1a71219e2548721049f12a413d827d001e109c12789dd0e9e219a127c24f1c722d3a5d4ce990f3e2ea462184a915ba09f413d85af15de0064394800f0b9e109c1d984ff1686260407080b101ca143c262809297533a643cf8ba918852d0e2d78b431e46143274cc2e50b5e1a444fd8eb70eb5358e74c8f08835706ac3a342e59ac60b92791c0b113010b9650182e49e1f0b4c6004d638d26358a2e6c0b90e361d84787850e88e702e41b6803908e60bdc0ff85cc9e2f0bfc5a04e4d98d2393401c4be586522f943eb800e97cb27fc566869717c93c3e20f832694471aa47008a229dfb12bc2138b431e923ce477e8da29e0b1a745ce4f038b5e09d40b68e289df3008c0ba8a2c9dd30b3469542e58b5e1a4c20f8f391e362d0c77e841905c93b4e32282cb1c1d34ae13a83271a560a8c0ba8069005122fe2d78691117e3b162ee80b50bb13ade4ff81d71e123c0c74cc4fd05f13a4631e8cd88d4f0d943b7443f8ee61a9c21f89fa9d131dcc037c06f042b08543aa4e4d86ca3a22634ce4d04fa02e46344e89816e2d3458bc0330ae602ec58b4e718c9e35ea05dc4270175393636a81dd106a16ec6fcc4270ce115c62b880f1084a1b4c5148a031d96143c2838e0105e219b26f6c5071c01367e13e8bdb10a6367c02a4ddb8ece1d8c1a486ab1805354e2dd8d5299c3109467089a4986f00cc05b85090a1e11145fe854705f6039466a8427186d36f679589449b6b1ce439e89b49b633c9c4b14da782e62c9c6cbc1c70386088c0cc4cd98b5e33626c3c2a102ea30426bcc2c70e5d35c61658bc89acf1ce46a68e909a030c4c6028d5916460c6421e8d0094eb192c53a49e186be2782620c2d31881355e15788e897530b545d44d358016003413f4d29889a1272692c46f0ed5347e1e380289a0322f43e687a5100601641468291055a0582673c34b1da1337633c815d1461317e3fb8cdc9513127c62f47518d9a1d442da8bc3156e1dac2bb8ce68d471e3435181b71511339e55885fd007208ac3388de1088e37b266ec7391a492f965f2802899ab02e46ab4cd38e823c5a08bc75f022d04d6300813499970d647a94cc582023b1265acc011d1116363018d70805b0a0401641858b5206122c5c58d0b15325e0138f04991700347384c5f8e6e332a62ec00d1bf129462b68a50987309a46c34c278e3e3d925fcc023187120d636a883483cb15a40f24bef84ae39322f4c4af0bd12e3e1348f2295a31ce45684b6b8f0a2e1a589c5ad1bb51eae3c287aa960f16f461348af8ab222ba42ec78f10b9199e3af8eb6894f0e9c68041ff840e129a0ddc2cf1b2d061635881850bcd06d63588cb50bcd058e35789cc811b1a24583405383c2014c0ff8aa3011a098c58984a909921cbc55688e11b4a0d04207408d83c2014c0ff8b1309522a8c42d84c9098e1cbc3948aad07b2369420f8b6b0682103c04682d70d3e06ec0da850913fe1d4c3a781630412003c333805117592dae2d7869103962eb4028814104fd2a8e3c48728882b1ecc2ec42638b5e1a4448085d883ff014c0f0878715be14cc55085370a7227fc551875703fe04e63868bef0931014e09c84a900a6098c2d78b6b1eca1c82131c4a900a6132409c81e1098e16bc5b5872100a209fc0a085db0bb20fd434a89c719a5014e20a8053058e0b4477f81e10efe1ca2029c4a90272014c5898f6515b9014e09c81e104c612a42d78c8b0e4228ac0298b8e84c712a409c81e10e52132426383d917f21e7c55685af0e4201440078141028e176c2ec83f90ce61a5432e87710692098c0e08945123624cc40d88d50f7e317a5fcc4a9098e0f6409c81e1095213242d786890e4217640288b8f8282003a309cb8f0c26182c4894b8f92ee18344844b57964e05cc0e381c304a20662029c4a900a601444528ce696631e543994b2782da34a258ac5af0d122c0e2eb85d91db6335253ac2d50e65090e1a68242919b16bc34485d70bb23b6c0ba816d1be9218e0b68a2a8f673b6c200cf390f6509962d885d684230b54600413983c2084409c8a79115e12a426383d3133e269c4ac81e1147e25ac4da89ad1d3a2cc442241398422078453c8211115e099425484c70992218c39c84011332266c4b1830313423a647878f191b8a2bc4288852f0a5a19cc33e88db1a963d5466e87d10fea3d7c01c8509103a082c04e8138915f12a4430c4c910c2131a431c95317f221863be8d98880324fc108826508021df468f89408f431e5462e4243860609a412146fd8efa1ca2132c2110f221002108c2651ace084225cc8cf105a2c52108c945127e24f449d85a10dfa084420a88e103c212a46d18da7081e31bc39c89411a6a24da108c6fd082a218410888f509aa2632108c7a1055612e44a789910422249447986751b61218637e84150f420b5476944b98556246c2938df31e2a168477487391696)) (q (ReplayFast.packedGroup 6 0xd0e4e389ee85e736c44b242b781de0dd214ac5db040a175a10ac9471b7a24fa106c0bb016e21d45a6800e817700cc01a80ba822b1e242998a71042a27ec2268592811301cc044877b125a1ca2082c35d0edd0226039856d00a60224744857100e615b40298e891c990226039856d00a612a421f870d18d2022458b8038811312a456e80f105de2292039c11500a6152403984a910b602246b6810509460d0c5d2872f0bfe3a9c4a28c15181e08346a987211162003c2cf8f2100ca0f4c4a38a5d11ba135444d88f716ca23e2082cc01058e0ada044c073022a02243c98bab18962dcc60b408980e6216c08284a301121372106c71d04f20834007408981120414039885b022a014c2b582950e3a08346874089820a01cc42d84a301121372172c929126224bc6e38926811301cc08a80530ade15ac42d810500723a9c12883430946152425482950e3a0b9413f800d028e05041f581bd099602240888c0f0a4e0ebc1c48de10ce60bcc3a143af981e0bfc3a682f39192295c52e893d13523b3c4d742e58016014476f42958952354c39083eb0b7a297a082c11500e604145d582950c7a2c52082c4a90b5e1c84039811509fe3b841638c1504f20b942e786631302174419882a901ca0412172c073022a13fc6bc8ee0841b109c77e8ded041a0a7601280230d51045603981151ada01cc2e68115053a0b942b785490952149400787611ee616ec2138f0f03ba3ce433884a30ce61aac4a28b8d128d0a7625484c709920f741ec85250952003c78f8c2f06b2335208ac5cd00e612a414e81150d860b94292800e85cb15bc2b58edd185d045625483af0a4a04543468d47001d0a762e682e500e612a414e85490ad615bc29283f6853b0b942e684a90a4a0a72172c5cd00e612a456e870d05e60b9413e81150ad615bc76e85cd09521c3417982e515ba09f408a856f0ad601cc190803903ba003c17c842709f22d0a08ac4a9022a3ad22e6c85b00e50fde251803906b20774617800f0b76109c4f486710ce61aac2e689a9134e0fdc59f45cd8b9a149c59f89af134216846ff45cd933e26b44bd85a10dc513fe039847385a22f2214ec4a91b4601cc75a8ded053a003c1d7cc2f01720d6c1ac88a500710a761d784fe822b151c0588f8080e70454039829d1bd611cc3248e3888fb134449d44739b0a1cbc7b6893b08fa37ca14ac4a90c7a16bc34488cd0e42176414a8c00853b0454029854900e60a742398eff09ef192c6bd44739dea3874333893b183e236c46585271de10a7608a80530ade15ac039878715be27fc27b8bf90071045603981150c9212a4397847304ea238439085af17520f741ec84a904ea1c84292800f017217342b784c50072015414e848693e70f0c639470d8b66362a243ceaf05f50f2e26484c700ee0f641e58d8b001d11ce08a80730c921cbc23982d710ce12a424385250e1a15242b5856f0d86003c4a389451276149c4f946c38b76109c7b986c3191d27ce39a8c2f00720d240ee87671e2e287a386c4a91b4613242f484328df31c34381822704bd0ebe1d78be8822b3064239811500e60b34397863d04ea12a42928d53082622c208ac9470ca601cc43382f309521494239894513e615ac2b7893b0df20aac08a46f989521494397872d00721be40ee8b0f13d2350c52fc00f144701dc265411598fa1cd4293893d126e240c48d81150c3e0eec0ad83131a36233a4f9c4a91d6a131c26485071abe01dc03c8e25001e143c2dd80b11849219e3c3806e88e711cc4cb80730c962c7a239c0730c96219c52f84a91af6149455087871276314439a84730a9215ac2b78761185e09f405c8039069208ac17d876705fe236c46585270e8d1d86007807d13e511ce511800f14262ff425484c91446003c03d8c2f04fa1d84239822b143d2c7e6bd8c6c90cf01cc3258d7b1831149613d8cce890f3a4456e83c313f10c9625484c70992357c43342f3895216bc74886891db62c3c1798f730a1d04564a28b23123501ce4a38eb7090e24ec0398015064a014c2b7856b0a9212a460e8eff11c61efc4a0811512661cf45ca893d00422da44a283d309a224dc2658c1b00fa37f458f800911621c9c6f74487928e3adc039832500a6152460e88df115a14944a084870c862f9260dc40d0816112424e4487864a014c2a48c1d1d6e24dc312807311be22b429288e30f7e04543568be50b9e121c3398662890f1b9c243893a97cb2f943944115931e259466f8911022a23da5f2c2630f3d14967638c1b034a0b5c2928c010c261ab41d08cae80e7251c75b832500a615245f28eff059a1cbc4a08c1d11ba226c447893f09523054254893d108a16840394be5864a014c71c8eb70c863634577879f0ad616bc3488c31175a3c6c0a0817709ee2f92770c93709a2069275bce391ce2194a60ecc1d12653a6632282cb1b4d01ce1e984cb00ee003c03984de9c7324ec69cc4d1126d32be4a58caf1209306e1d08948982f0e8460b452599be23dc494852512a52f961018bca8c4b184c4d189110c4a25d25d4c40b0756366a511c4a9098e13241d688678d3e143a192c4a910ce09d460a8add0e42354c5f2800f185e02e42e688a50ade00e464081dd143e0c9c192841f144619b2433cba910ce1d042518527183616ec2de800f128e34e43b08bfd142534e605c88a50a92) (ReplayFast.packedGroup 6 0x3c445289db0b5e21d4057854681e315b44bc808d19221dac5008783175e2334254842513b6141c7008df0811b23344bc856d01e21b4c0468b8081e323344bc86d3084a22940788571145202c405c82f1001e2f644f44a01992227dc5d748cd92f215b421288cd14a20f744b849798ada23e465e48c58fee231462f4193828a064a2a3ca0f0a8d2336369876b084a28a45018ecb18d61d3c0eb866c8c37029c17345f98c42188c4844119823226ac466899a8233302c08c89148b9f173c4d5899b0c3625da2e7c5f90b9e25e24e9c9d3131923e62b68ca700a602ec6f386d9045628945bd84a90b6a23e46f086710c5637b422386a9099214240118dae93ff16b46ef45f98c2a17e24f8c0131b4d27be5168171005127962da863908ed27461c583910642319c10380df0689267e2938e3a933b1bec4ba861b1331140631d8500925b1c344ba8621134501ee007807b099123e60198037177616d427d48e19c421c920e0c0130381233630e8912918f07fc70848b1933e2aec4d34875806a10946db48719e5e246a433c2cf177d216e0b68d22907b21c439248218306226470847d787b60eca3a6c6fb0c1e18442d78689103e2422386c6090c1e25da12cc25902de071a380c539125d05ae2d9816b0bb11bee301860f12e5199e54080290eb6080c2ec46638592383a30bc38d1ec20e422fcc62112e5173e30b899c8ae73c944a7453992b23b444b545378c3618744844525831e39a2280c18f0bf113fe4478a9289bf18643d744778da234521f2ca2b18e605dc01383c885d31b4433840bb80a601bc05d857306ca2eea05dc06f0ada02ea113c2cd114502ee037805307ca11dc11382e9017504ae7b5812a8177014c31585b5017611dc029806f07ca00e403780530dae280c007853716f6368a23bc05300de0f9425880b915090f961b18de6844f089c01c853900a5089e03780530b6a003c11384fb1bce00e2113c6d707ca17d205dc8af00df014c2da80bb0ade014c05d806f0c6202d4113824f963200e2113c05300de18c405d80b5044d01be05d856f00dd05f639a8b410ec501be254806f10b602ec029817d0c56140412782e98a7200e2127c053017601bc42d817d0c56140401c885b0c56140431c81931e8505f605a861f07ce3c1a037c0bb00a601bc31880b5049e2c640be8038849f014c05d806f0c6202d42b7822789f6089c01c40b588ee11ec2fa406f895202d4390824f00dd02d62548053016a09ec74d417d816e042c5a640b580a62d740be80bb05d218ac2928501007202dc27f800f084e33446f68669016a17bc26f452580a60ba4315817d01763dbc280ccef0da207743388501084e310c2e742e985d21b1227fc1090216367a174c05302fa02ec2af84fb1ede089e36881dd0ce214947bf4223844e088c2fb420d845208b42fb417d80a614e402980bb08ee11ec2fa803717b902ee02985b500a605f405d8539084a1b3c41e8a03138e141205dc17d00a62abc05d417b83ae1a3c33541158da230a205dc4a9017609ec74d8052817712a4029820d0c5605f408a817b068602ec1748a130fae00e40ff8cee85d30ba4210c6d100710ba60078427118d08360be811500a6280c0bd834305d213ec43a820d001e1a5421380390da2231a174ca03017702ec7a5417d80a616d40be427d804a2fea0bec27d05d2219c029863109fe1af40ef85390bee19ac27d818d0d120d6c0be427d85d213fc43380530c6209f45018ce084fb014c27d835b04f90ba602985b505d2014c2108539884a1b3c514442189fe0ba450186670e42108400742e980a616d427f868500a61bec31586390a720ba40bec4a904f6014c5ae866300723aec0be8cee8df713fc174805309f60d6c362c79f0e51198e5ae8c368a7313fc029853906b6198c27d45398a72198e25480530c560ba427f866301720bc40078d4b1bda27a2331c0530c560ba427f850f0a1211142138ded0a8e37840728cd5001d14e617484ff00a613ec13ec0b70176003c258827c89f7187c5588a270bed09f65ae85090a1e2ff422284270a8e003c072827d05df121c66a42e980a616d427f805305de09ec74d827b05d213ec0ef875b13e20bea177c6671402199c39082ef0a1214e4331800e8ccf12c47a344ff89fe219c43a80530c6216d433386c50bea0f94410466780a618c437d827b0d7a199a37dc86700a621d41068bd9001e02c45018a668a6f0f944e844ff80a613fc37d85371bda2fb4029853709fe1bec6f6820c8a6f014c37d85b50a6d1bee2548a131c7e1c8413d8e5f098d083610686e399de00e2361c3db18b9199e2fb8191028a3d6229bc53713f627fc29c89dd03ae358a331c9dd169d187e2fd8d930be913fe02985ad09521c34390827d1cbe2fa227ac6cf15f911e62fb84790bf502261e389fa80a7014c457808888d711ac2cd43258f2229d20bdc0270a6227ba029c0890ab2014c27f85590952132426387911c0e1ca43968eb51abe18f432589c70a1e13d4192808b0b36124437d87011a8605ec39044ff811215640298115042a12a42ac84c70e1a13fc1ec89e489ff12a42ac84c71d6a357c27f45cf9bd2121a2e6c60d1999149613e8aca89ff14d426e89c6846b187c4b98235133113e639a8d6a89bb16bc0eb89810cdd10fe56b86550e510fde39a8ae6875f23dc47c802111e9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245eb8b7b8046039467b41fb86521d5c3ac845316ca09d467c81fb00520bc4072813f19ed019613a8329059a0a8415180bb00d201945b981f700522dec3ab84530eb12dee13a8329059a0a8c03480bb00ca2dcc150813f03ee1e2c3b98b7b0066277400785bb005200d43c3841d0cd21b6c5f587b1113d2dee13a80bd090e0db454a4b7384ea0ca47168bb696d330cc60d4b658652291a5a7c5d11d710d863bf89e11b3a00e41b08b84968719d45de4b418ac6151a1a1c1d70685179e38a826b04da1eb463a87d90d72179a59dc6910b5e335a2bcc57906552ca627984310e852c7e24b864d08191c2e12e864d0e1527f659d828a8af327f42bc4b1983ae06da444c26911112c5e24f87da962b008c0eb8e02962339446fc4b0581ce15121d4c3e11b362ea41d48c0d0bf6275411885849427004c164807900ee284c0074aff80f201dc127800e95fb1314084861e94cb16b45328c568cc31c741938c230a86198417d4af597fe326c03c87309597164c2cd80e102512aee3ca8be294fb29f43924ab383fe039c2dd85dd089e0e9c67e8028955b1cdc4a38a8b811a24e2062c113018a0dea542c93f128e1ab42a5873b0ec527265bc89c91909298633a8a6094e33da44a24a5f926a34cc4a24a2785f60bd40818c80941f0d2417a8a019efa24ca4edc51d15cd262628e896a91af00dc12f486798723d3c61d431d8e6a2de43a38431018a0c723bccab312751bfe5cb89328d331e1c39446778cee35822bcc7590d3206da246c15b0c3219d42bf419d94621ba409781e9033a3d1221acda91312144c4ca432b8eae1d5419581b6837720ac4138249052609b43d283111179046e59488d7172d020e38e871f076501d603a82cf0026025c43380650236020c0dd8579086a13320ddc08300ea2bd2041c08300ea004c58081bb1866191c326863b0c9e15d45288ec2837701d4433811b00260b3c04b80650af210d400982cf00ea219c08d8579037612322bcc1651cc200e2246c013059e01d41bec413012d06ee25584ca8107020c03a8013059e025c0328a5f141e10d2041c013059e01d404b806514be283c00783331602020c014816f17de3a5438e8257037618ec0cc82310452380a041c3c108161024326848d1a52112c3ad4075859e280437f833300ea309c57f82a1010606cc1be838880eb01d4500864f0006297c37f8077141e003c1ec84ab0ef20ccc03c801313b600e42bc82510f1e37624edc03708da06642048bef078200a23bcc3330ef235d426387570ac6114c2a046ff93b60df603c807700ea2804327800314be02f4167801306fa1bfc5388251045e06f45f781650052003c1e0841d07b2289c1d94a7180720dbc1ee831f04ea0bec0eb81df0052003c1e08bf68dff01e403b82cf0956003c0b28e610dfe0dba1bec35f00720f742ba8a711b3a309c255837d1ab6003a538c575098d297e167806902422f9a513c4ab07b201e403a8a010c9e000c009871d07562ec4204846d00722ac41af8bef0af2124c60849db80f201dc1678013144e297c1ec84ab0812276c22085bb0765276e1678a7117ce04844ed4a71859e01a40418a1e94bf343c00781651cc200e41ee8409091a319c1504a2780f201dc03a82cf0026289c041812114be00e44ed83c1001e05947304a5f806e297c00683c103322fbc0144a5f9a1e3862513ca010c8e3a4c327807500f21934167801317ce01a450f83c11e3e059473080391c923b0c5138a5189a6128a513c5611449000e0468002944b124c2048b0b0b29283e0b2827706663a52500c079141e280451283dd0071289650082510376059403b8434941f01d4167801300d2020c5098f1f141e0f642054a13801a05945938af900720f746cd4a0f9e3e0f04633802904ae283a03ac2cf002618ec6e18a1300ea00e41ef8a01081a102c78f846f07862ea455a40758c760b3c0098dc300ea041c08d800f17ce0f6c034840d0816112450fcc67180e00a2509c18f04a20712507ca0f03320712507c037006609440e28ab107112806167801317ce103420581210892276e6338e6d005126de2288df492f31b3c30f48f98b5a18b42eb48d98eaa11342ce48cd88de11ec2cd48af8f121d5c3aa88998a76226243ac2d517d5218638f856310c1207e53785779b32131a2b8c313048e328c1b94147828e1c7c38e84790bee1b4432e8cd10071014626384cb0aea15dc028800f00721b540a441e18b5e26042ee817502da37d42228028811b023445781e1128515762d7881e83c302342ae81e1151615c241fc68f11b21c122b8c1e10ae11e0e0ba85d88ae302342ae8bd30a8e00e40838aa483c307842128571011a15742548b048ae31094369808d0aba28a450183430a1e37347b341e1811a1e042b88941011a1e043c287771c9a15740f084a90f062ab42138945126a24cc49f83030c1221d401c86d5175e0d245588225107e232c4088d4d0a2219cc2848f1d009d20fe42488bb162220fc4e04875895202342ae807902023aa428488bb0a2238c241fc2ab136e0af40df80771c2d1e0e552808c8ae302342ae84a913aa12ca076c62f103d030607680c1073515b633d883e8a8f2f4c119876a8a0f16b473b408d811a15b402986cd0ed61dfc5dd80bb11f236e45da42f19dda0ce2078cc5b00c102364a1856d12f2023464888cd0952) (ReplayFast.packedGroup 6 0x182e3948c470e5915d62ba8dd48c0b17fc30586130c0a28944b94b53938a38bc5334a438daa00e2519c77f095a079436f856316d635bc73147619b3a3132084c4ab001a002c1ec84c7099604243b04a258b6639ba4cfc6451af63a641658a3292c3063452147c18ee628923c3c96b181e267c4b0464b8c962f543258de30f0d1dd63ab8b9316a5192e3ba864b0d461f043c3c7870a3d1f06325878715d9136626c88f68d331364473464b8d3218c449f8935172a2e9449c87c1127a1a645d48ba50c96240c48d89470ef21cec68e888912652ea65d2849f12711f065ca893d0eea1a643258649126e2ea43e089329753347423e4ba58d3218c40294b9791d2136449b47c1926a246c48187c1128d015602a800e910f246c49e888712052e5631e878702f111ee31b83e113aa11ec07d4b8d8efa158c3b585ef09992e16706802501c2372a5c1c1270f2e0e4a5c0c63f1e092dee12a835f07212cde09d8904866b06dc19a8dd0936f09dc59b48af85923ae234bc789115e26dc103806a840b1dcc55186430409072e34b81ca96e7271456e4b4f969e26025b4c961132e2bc44a74b6596d2306c26384cd006a3822283c3e70a0d218e00685b310c51f763ee84ee96a71d546318756963b16cc0bb48978b5a2d4a19dc25f0e0d07865b286910676291c44b80e703c1019e033800e8ad32c7437c43f587ea3a3a2b3c5670ad12d066278e350ac62d045128ab71dcd2d6e16687b0967f0e945324b3b938a2d7259bc27504f237d41d3800e94430e341c9822504c1072e2d78691148e1d54073802904062acc0e546978d2e1d54510844f167515a62b48038965b129c23a866a963f077c2d785d71522129c6964b0d81b22d3257ec00d001233fc2f885d883770ab40ad86070b4222344158b370b9233ac147843b076e1c4438b81ba958f271459646af8a9a1d0a10cc6010d5e08643734049806a012217dc27505f52a8646d88cb18092a4638d8a8f8cd611d43374a8d8d9e2fca533c71b095612a4526c66b0ce2111c214451f95423062142c3131aa106a6123861903510a0e2d083b7077a226c24f873b15721ab442287190ec604dc46d8825047a13bc020846110bd06d609b86010b42146c28f819d0f9a290440485c91e8a0a140da419d8c02337433c819c836b04dc7a28283036a061a44cc33b113201aa519cba5002d0db6447886d0e3228cc144c2890981040e17d82f502060db2512cab7143a2f0a509c54b167d2836012827d19da0bda4d2c5ad1612349c2ec48fb895a20d400781971c5112be2578a66918f077c75f48338d720d4c3b246f18a2e15345de44c38b4e31da0a2c5b707ce0456263856101f7132c57e84c680fb23ec27489a50e3612ac256800f128601f4316816d16b6396c51d85d9055600543558673081a11fc3788f871066188c040407d91f613a40dc89a5095a12ac03e84cd15ee045203ec8fb09d206e44d2871b095612b40078a0d0c76005425484c3118e05142f8807d006a03ec5128b0c918f269426188fb09d2250c38d84ab095a003c50686330c7617fc254871f0bfa39443558015001e06e4274803501f6041c08082bf144a2d341e78429081211fc50988c7127a250441986750009284e15f82d90e4a35144608401115a19cc3738940941b366c2fd818d002926de0db833a918f0ccc3c78ac70eae391446381b6822b159408a8038934b23ec26584c70212269403e41b983723c424d2c279141925be2d6862d016b02d430f46518b6a1b3432882de91f70f84274ce5d09d223ea452c63905861cba44fcabd0e8906ce0d983928a2724e4289893a90e7042c5c1485d938a1322410c78f11220e3240cc8a5084a15ac254850501b61b3c2da8bed10f626944ee8e008eb316d452643ab8756003401389b68e9f004c58f466187b2284a328c5150ce1151e16480130c8e05cc3318b271b4e2c2413c83c3001d087e3b1821f0ecd1506318863902750ce61678a90865707943be89e105e32a3401c42658f1205e44a3864504ca240a153c56500f909963c481fb12661a44457802d123508160fd8e350ac6151c42e89f71dcd07ee1958a810a7a0cb43ac41f7928e24d452f8a011a621bfa0bcc5af0d221d542eb844f10e5035e4a0893d0c0224fa037c06f17aa1e2403582ff0af22e2c0a18829050213644a580d71545050e038893481af01fc26c872d05ae18e4029896f12ea127c39f865080df1e245ea8a0900fe0a0416b872c80d71d6429e8bd680cb257c40c890a809b27dc3b6847b0edd012601b836c808f050c02481fb00d61dcc3c5806504ea0ca403780d7009a011c243836d17b613220a1c27500d612b456e406f80de01ac00481fb0f1209d41948cf7004e008c2a0882080df07ec3b9806e809301ac004827506522a3c0248c9719ed01ae0fd87730f16019413a832900d60a8c06b82fb090e2a540ef800f06da2f6c08384ab099101ae0fd81f7017601ac56687730f16019413a83290596050c153833901ae009401182fb0cc2077c7298720828709d41948205113e05e45db82fb144e2dcc0068143020600941b68671006e10a20fbc06b0d222b32035c1fb0ee6019413a83290e9e01bc67c82f1027e07dc007806b01ca2dec15185b10e4e35242eb406b801e01ac01482a319ee113c393826483f72e0405d81fa97030ca43ac8b6504ea)) (q (ReplayFast.packedGroup 6 0x323a1b2cc350d4e00e213cc0a9169904fe55e8bf50e910376174832b0efa2604344804d15de158c5c240b9817203744308d71027e363400c82cd130201a4397809b01be2d3a09fc0dd04ee09e4007827501721a4c344801506c204fc1b28c190786103a1b2c64318310bc6604893481bb02e434985af1da61c8406e832705e2271419bc5af02da3c0c6018ebd032d0bc636a86d30cbe00e41b282f485d31df443a836506c60bc206ec5af1da602e406e83f30e4e0b1c34980730b5e1c8402683b105d20cdc3b6876b0ce2042c7174337938a1c82174c5af0e421b5432f8197138a05b40a540dd81721bf406e865285532af43a142258296271209fc49d08da27dc72040dd859a089205cc0dd0b5e02e4349811b864e2cec13a85af03be05b45dc8ebd0205037605c8275058e089205cc69100e637dc344867301ba280409f85ff0c8a251c4a280b91306147408d413f9ae204fc39740dd8d26319c163869513021a246bc86430c8a17445a782a901ba28843ca8c18844b0fcc397413f9bee0b1c5008947128a02e44c1851d130a242c306811b930a242c4a6895f0d5a046a05ccf3d15cd02be1c98225071901ce04680af027e02e4039420d858e1ec20dccd671db104fe09f80af128616bc5d68d0f12e206961e185e8817304fc05c8695095216bc0d2842709c20f9c7b98f7505d106962d78bad1826343209fc0af037204fc78886730d121a4404680b9015e04fc10681a5066e039e76b80e70567256c47f891912620acc02e8c3881cf135407343378d2202bc0468689041a2fac2b88a48834b253c492899511e6017461c82ab0f6104fe0dc820d011a1a4434480af01720cdc1fe813f03490ff604683fd189e14a43cf43fd811a3ac209fc337015e02e4046813e866f06e4302894285df11dc27a41b9815e02e476480af0e4606e434986950d22083404680af074234243448971002628ec1f086cf1835083604686910d1202bc05c89810d2608347c287230372220422f8ec10c121c8c3cc81470ce60cdc1fe834905de0b3c76a43fd8d5a1d9446d88cb09a615ca19bc6ad0c122fd43a28ba11192295c3b1858116d10bbe339812113a20e3411b82ff15a508360298942815f1a544e3898109520cdc2ac80af0a12109c7a641479b6a303c4ac40af815602bc34a89c7017202344c086910d1219cc25485590a1203542cb879b09521564284808d1826132434f8eb5098e165423f83fd198a0aac1678ed71d62303c763814712b624c44d483091872182425e8a7c828f166448289530d5a38ca057c6890d2a271c4c08693015e1094254855913aa142424d869a81cf184c47340af8d2a271c19b40ab8d2a271c4c080ab096202bc54140ab8d2a271c2d780ab001e352c2138f7100a618ac10682e88157039c34a89c7017226042d780ab00a618ac0a387210a060bbc3678e3708f1039e25480e685df00e471782e881cf1a544e38a82817302ec05c8559194d02e64c080b10172231c0738b888173260405884af13f21a543488eab0172003c0ff80e509620bba05cceab1406109428780db017200a420c800e90f7049c2ca44f589ea00e225ac7130e1e1d0c25a85c481c3114c1c6838b01c2080401446518b6a21ec3284225844a38f240fc0d9103d145e28b8a129393292c14940c389e213bc061839913c5264631b8bff08f6206603b8e3e8dc32b0c14545ed9c7e17b451146059b06014c251881913ca00e22b8c2d10f3d12b6474891b055e24d2251c4a900f233a223dc47b15690cf64eb83131aae2d1a14fc3e7181908be0718203053e0cf20fdc78903f507661178196827f0e8463740d9972e12a425684ab138a1c7c38d80d90bc204fc6258de305a61b843ca87930e5e128c512801907423a5c4a7807903b2077c01c819702961744548434780f215942664265807201e4266413f827e2e5c1328935126e246c4a084f7120636ec49d84a91272251428e8313147e17fc31e893d0776056c68d88cf15d233c44a342658c96250209fc0d90bc22e5c36e83471276240c2b88789027e099421f4571926a091c48d82ad095224e44a287370a3a15c41a4860510eb1df45e94605895224e44a2851d126a246c18989c509561b7430285e1128e28045698d690ce6152450643478956271456b8a25127608163c4877d042903665cb80d910ea24fa06cc991127603643258941027e1e2439682ab154624d448d8903127e091c315893d02b615e40358a011e2a0bfc555413f8f122a8c3258b41040a195206cc93b1322246c4818b97095212b425589c50e3e1c6c5178941126a24e44a2893f0a3a0ab439b848d139215c449e8349140218ac5338a2b068e04fc06c82fc94cf18ac5158cff027e289c5b04a2f955e24fa4e9c5630ed5272655786fd0ac61df45178b8d156e022c70649978092299a246c2ad13b20c4c24688ce93232e5c2548c4b1bc60b4c37087930f2a10d44ca872f1322265c492898f121a17fc31589d3131a19d44e44ba585a22faa512c64514492e5678a8dc9074236b40d543838276254a1acce8b07062c1472c41d983b20d6417e8e1305e90bce179896a93eb271438f871b0eca077c3558a67009227d2094cee50251283625484ad0956271438f871b03be34b43358a911abe10a436d8233141a13325b5c67d062a2b4a309c13b11d504a67068b850251) (ReplayFast.packedGroup 6 0xb2c3be81290e5a0b4c37e8643149209ec174887500ae16bc0268de1006904a6195812888d7131c2358e0c82530b2c37e86430efa292413d82e910ea015c2d789f71bc2159c09441638d62058a01ac567007200d477245038a3a24e2119c2331df50b2e281877d0ac61cb4165853f006a0f742478af7119a131c0458a33159514fe16585630dfa1df429f8a6f0ede28cc50e8e0a8a7f140c521810710e90b2e3be85030dfa14fc2b182cb0db21b5c5c685d300710b2e3be85030dfa14fc39685630af61954165881e8a7f158c36586c90dea00e42cd80fd17a5145e33a8d4c8a071df44e941e18a3a20420e5c1e1039513d6491837f03a9025e1ec83dd0026198404b8099082604740b28af900710ade1a882b689c334f43a343658ef62dbc2ba836489b31e5c12e84b1892e374a257c523179d127623d84ca890311ec26584c700f2206405a447b8e36270c4e2447987ce0fa457f40bd817a040400440bd809e040405e44679bba24e220ccac50d6e3292205c759107e14521fec55306a21d9a1f9c1270f2e0ce21f7c31319650ec662783e10f2a2d945d28014875319cc28b43a78b6a18dc254847a870b1e54627437f87c23d5a13dc63d147d09263fc89d682ab055413d824886f71cf449943678c563b143d985d686b3119c10987d4867f2a6400a863707c2102c1d48b6482e305c40db433d8aca01e454f42a98d720aa2159c4390b1a27aa0aec679061e057425d89de855f1ad4154c34f0ec90a9e15889bf14f62762142c549098a3bbc3b1427f84da0164147427b8e1e1c4c38b8c6484f324f430a894084c31e145f842438e6a34020cec01f033906e63a081b88433168410c42258d9a1942105c00d144907a639e883282ef0abc1424157811a251a0a4c4ab176105163a6870c827f180466e40b389560512056c6cd165d003e056800e80db02cc007406380c6003a01dc03b001d002e005806c817b002c05e4009801202f2090c8f1196623f2074c51d1215039e4c4895e81bb260454840b98ec21b7a02bc05700a219146bd865280af01443228d7b033602e403989810d221a2433985bf0dfa29e46fb872f0556251c06e871f138a04b44a2891b01ce077c02b80e9154227d2073cdf712363c545008bf501d2227c19e88cf119223544168a570f7e32b41ba837302c2200468540dd8d22251405c80510c8a35ec06e810902221bf4348868914f2251c039867301cd04464fc8adc81cf37dc48d8a0101d224cc12188e881bb014432286fd0d2229e40398df71af602e434986730b5e03742ed814d128a246c56e8267067a24d206ec3c900160e9426382a709950146339868901721a4402880dd0222048432183a118023c3c394837f01ce0e145dc89c5029104863218a788223048406e80510d2201cc05c869513021a4c3448673027e251c6fb8945024a1e540ab813b022225d44a9832114420b4c26c4157924632844ed4111928a3cec3ca8df715ce1444088413f8d2225140288691024201cc6fb8673128e10d43a188c914ae1de43b34121827e048460c815714f203720abc121027e0d2406e8051017201cc34a89810d261a44344867302ae0c8460c81251eee098411087951a0604420abc34902ee055c77081251eee098401b849b170a16742a485111bee25141598a5d15ca0aa20abc1771bee0bfc58280df02ae0e4415581e9086a2e544a241e986b21674236859682af189411b8261006e126c2ce8ef71dd63b1c569894482431a2409f862500320d2406e805101721a544c086930d2219cc4a0812105a6055c0bb89d1071a08dc17f80e30bd63bdc7758ad31dad05de3ca8ee082af0b4c190838904c2088417c8543196904fe06e8f0f027e0d2406e80510172052632186910d1219cc2d78c010e520e143ca83a101ce2ee456e89f313f104fe321834901ba014405c86910d1219cc7878a79180227141d08729070a2ee4073c0e7129d044609287fc81d332644af898915cd037634480510d2202e4039867300ef25044a2891b1bee251c49f89350d5a1734481405786922c3450740518d12250449f80510c1a240a028c11102921ca43bf868901721cbc16b894101ba1a4448d894517ea19cc0398435027e0aac49d85af1e2a2af4370814d0bb6232441c88d1115a219c02b833f0a7e260407481770d562fd43398073027e23543df84d1126e0f0c4698885119220e478a8abd10ce015c4c080bf0d2616bc01b8033041610a45a986710e4207240ed822b00a209fc3b883f900ee24cc2a4809315aa334c08780f30b0e1b941bd890702ae30b20bbcf1517ea1b840a6867310ce015c4a080bf174228f43748485090207a43e587d1103a03a41058cbf15aa334c07989cc81d3065c61a81770ee20d9c51a80fd01d105de369865f0072368438f8224829303743218e3882231a4403980dd01721a24339811106c2190c2ff84351282344c49d8c7d04f60e9a088c0dd017216bc0a4811102ee176c1e18278874f0fbc5de892284f323ec39041778d2a260434485d502ee09e436983dd1452369420342798012003441a8039143a09e2088c5af02921c8434480b90e521dfc4a0869100e619cc31280d9127224d40888bbd04f723444568903164a24da0a4c0b90b5e1c7c13d89f918e60e941e18149186a131a0a4c0730d2616bc01b86d502920f946398d35074e))) (q (q (ReplayFast.packedGroup 6 0xd40e4415780ca055a156c8cb0391089e01580a680cb20ac465830904d20a0416d822700a601941568325198226342d68d7f0ce60d0c762814d08020a4476d8f0f142d0c96156806511963cc419b879311960ab47988337044e014c2da8324866f1d045b68b4a864b089c02988cb1e620c9416d8d7f0ce61af4205866a85a318ac53c42ad80ca089c02988cb05a23cc441582ad0f2a1cac192c63112810b460328795044e014c41582ad1aaa0a0459886310c723a8a156c30904d20aac16882d314720a34156814d00ba23d431585ad16120e141924065844e014c032875f1056232c184874104d20a0416d8787066e3cc44b386310f221ccc155828d116a017448384a311d90cde02985e11056232c18482db12c631fc2d68d7f0ce60d0c2ec814d08022df476d82ab18010c96515800d167d0ab61848269051a22d463d422780e224e20e4c435169501c64658309196501963fa88cb180a0d343398ad50392089c15685bf06e220ac465830904d233040388cb300ca014c090c5b5066d019641588cb06121d04032897f064a0482156c2270dba232c57487f5069a2b440638c05087a09a465487fa844f232c57487f5069a2b440638c05087a2b541348ca910561ce41848227007e1f4445e881d0fda078425b80a70056079c4134227851a0a44156813112821f444ec8226894718e419287a1128219d440d405b8b82016a235c52314f9119e12a8797024e2e0c1c881ff1cad113601380230a89105e07a84c087e31c7c6a789c4877f0e6420b43a180e6175a178c62d00050bb61cc83be84c719742fe424384de1f6a113c80502c1087e10183f0841b0144113814780a20852055cb790d5e23243f084f10cea2de44648a57119e21b43b18767043e1acc07989cd107602ac21783b7082d02ae26f84c1007e3222033cdf70176051a028c0ab00a2019c02980bb048624ca033c0ab04c601462d78643058e2c9c10680510bb2175c0ba83c7078626dc63380670051098e08d80ab0a52190c1d842438742313a055c24301560b5c600411b8c86037602880dc81d32b946ee40dd8b5e0372055c643008e1b1432180470b5e090c178894702362804074816d0bb219cc0558941128a24d44818a5f1a5e119a074c64308d603a208dc643048600540fb85af023507de24983c7081d03a62d780510c8617642eb817502da07dc1e38029078601240748327001e2a52074c243008e03a20fbc053094e3c6a074c93300a6251c1788945126a25040fb891101d21ab478c41f7848e34fc0fb42439b1a098c02385af0c862bbc3cf824307c20cf44bc42638b5e190c028805301bb17642eb8877078e0f0c22640478c86011c06e85af18621a4443b85d7165a19ba06ec04705da0372023c643008e098c0238643006f16bc61886910802175c25383c7078600dc67d844c88eb11d45a1424982b60ab41898b2304921b84467868104da09ac41689c91a35126e3cf8c4e891b1b0c687447589fe233a033c0670ed10cfe20e83b2844f089c19f446b87c229921d0c79507411136335866f08ea10a221fc1fb07990fae3ca8a7e87cb17d41f484c90ee2041c27d41918e3627142fa81910bed0e564658cb286ef0c0455543639d3a269a1a3c4ab098e132c2b28b70868718ac62a43378d7a19aa195c3b70b910ba619982cb815e0a82133c73b0d66154452c42438c6e2ad438d8990840b009c3528d8e83472ffc03c896f098d06460c88e4a82531dac3b68363186903761d080bb1265022e246891080ef01dc57687890346250401a808b16b6199402980dd128e34fc4a286ff11b6232c52f8cb3127103765ad8d83006a09d42d78add138a05b40ef83371856037436d408b80ee068c04581291b0a00d410286d10d9e17bc1a38038840b16d40a0cb5d138a077c4cb8c02825301dc1028aec818300d410a408b80ee2bb43c48035042a00d44a380771b0a2bb40d18935006a280431c8789028e24cc2ff894100fe15ec49e89371206297c4a282470a2e19d41dd8b45119e232446a86b30d6a223c41c87bf0b8a0ddc38a80c105c501de03b808b02521e2421f814103f6246c2a0893283f71e242bc4141806a251a094c077006a022c0d181290c720852094c077128200d4094893314023b5c2cc896d134224c453089188253022c03b85ff128225140948735127a24d4481891b0cea0922094c0350af6036403b808b0caa17b44a2894112da26844988919091a37dc783855909460d0c588408b806a15ec06c807714f22a8c3978d7b0116085405985b51e0d022e155894112663b5c25c881b0cea381203bc08b1b0601dc2d680b30af603641f28a2b02821c8203bcaa314f200d402980770ce616bc581408b9b06250404587890f2a00d431589450af6036402980770252044456e839504ce246c33d803500a637dc49a890312720c4c6dd851d03561b8402f805918b1022e3158d83003215ec06c80351896022c55284c909963a042b08d5f159e0fac00681fb0486048c1658a071e1204a2165c673150201da121c0930b3a039400541fb893611340138a0681171cb42bd80d9011607ec2a4846a83f7246c01a8c4b1282360c16581fb0af6036431585ff0b7e24d4481893f128a251c3568f3f11ba236c56e8111105a226c4658267072a153c12142cb806a04a64998599128d013629187cc806b) (ReplayFast.packedGroup 6 0x79604180e7024e01d4162808d0f0a07942b186eb05ba165a0f2c785024e0cdc10e40838fa60b1409382c1024e01d413a8933060e1ce416783251a1e1c7c38e82c512820804041848d0c5a24f433a81e5128e098435585f104c60a54142823707120d24766823306de0fdc04c810b0a2210142ca4285928e250438f871d0dd2229c52b8c27050a2ffa14acc67078210743eb42639282348449e426180ea343c1ed82770e3a324c2fe41e58f0a07945c38d11119a00e2041c74101061eac10a4083927e08044a081270e72343c38e8075058a1c8c1e185dd0bae0a5c14d80af0006026c3c2893907fe251c24f851d01061ab42088c270a921f743b14201824e1d04687871f0e3a01d4162820118ce0cbc14b829903fe124c1e0844704c6026c13083b3042a0ffc2ed42018ce6250409387411a1e01d4162872305d21e144a3820104c624fc10a86ad07862d3c14a82e312710a5639c851d173e11fc1ec840684c7343c38f871d091a18b435483c1088e1f5a100c2c500ea049c17487850e82343c13b82750e3e1c74100838906923b34733826307860e9410a85fd091a08cc201809884c7251c33989410e821c8c131893f042a1ab414a82f10a060fda131c3db04c61f5a183c075058a251419984d31276049c3c786a3060d0c962ff8611091a24fa183c75705d30e4c1008a2085cf049c160c2c11a0d0b8e1e1871d05e20e82170cc671b0d0b76226849318ce2882167c07512050b0624b8e8708ce1612073c12700ea0b143c780e705d10ab657e85fa852316b42468b811df23042146c3e10c7611ec4ea41c78c760f8424041bf8c6e14a41d841578eda1dac6f08c34820b0c7c13a8105199630d2047c173058609743208b27038e06fc1468e8302ae3a8400b808f0fbd0a36161864102e609740e38b2718ce0cc434e8a2d0bbe16c473a83c70826005a113c62d0b5a0f8455a85fb080e2c2409e846f138a03ea10bc2dd0ecd07e60ef81d700da02a420e802883cf176c1d28a2a839318e42da86cd13ca17dc0c685b50d9a271461a83e4834727140b0c3e10345048612e812082af191c0b982a10e3a2bec6874121859e3652007c00f0051045e288845316a213e2079c6411581039e19a8d06819f16ec5ae40c7856a053a053c689024100de61880a70d22175c20080371db5029e45f890080e307e40db404d8b5e1e0a021c5b5190500b612b80288057015c2ec400181ce251c46587390056066c18d8000805700ac46587390612010c3a3882b050230fc0b082168003232c6bf873906121d1c21e80cf03e21fd413487b502ae1fcc000402b919601940218d7f0e720c243a3843d019e07c401687f504d225a41a68ad515a204c406387d11142013441384eb005501360f88682808700b40218227019e1fd44658739061235fc3a381f1087a01340388ad5026221344658d7f0e720c243a3843d019e07c43e6826902ae0724015882680e3033c4658d7f0e720c243a3843d03e2089c021804d0f6a20dc032807f06e220ac134811702ae0b0414684b7104d0136032802d13561fd4415873906121d04134828105b602fc29580c7060e264c17182ab0f2e049c1a4861680870dc43fa882b11961ce418482690e8e0a44021852b018e0c1c171834900e1010e4658d7f0e720c243a3843d019e07c43fa82690f6a1fcc0f380070336055c000c827009a00ac000813105c20b9c1aa80a68057033c4658d7f03e21ce41848747087a1f4440e87b50fe61fd41348bd10086029c01580f3094d079e06788cb1afe1ce41848747087a07c445e8291044e1fd413482810f2e049c0b0815703ce209c61e833906922b540988c86852300b44a0422780ca250c41588cb0e720c243a381611e5e085e18381e78e7209a406788cb06121d1c6bf843d02ae209c415832482c3033c4658d7f03e21ce41848747087a00b44158957056a0c1c3fd404d819e232c6bf81f10e720c243a3843d03920132067c82b04d20c2414888cb0e7212f43a34071850230f449d893507e63cba016c8cb00ca033c07386dd118a20543f68739063626cc03883090e8e35fc3fa882b04d200b40b08291096e0164113882703ce0b8a067c071019d05864658d7f0cea1ce41848747087a0c643fa82690f6a1f440ab87f3100a20744138161042e010c15640cf819e232c6bf86750e720c243a3843d06321fd44158269063623143e887ed102a201410b8227051a0ad40b08001055b04c47a8422791961ce418d83090e8e35fc3fa8269096e016441380a701e6089a067c8cb0e720c2407387471afe10f418c87f5105609a414880cf0f6a1f443f9881d096e01644138227128e079e1a9835503ce186a113cad515a2089c0f341c991961ce418487470a4635fc21e87f504d20ab420540e78fea20ac465873906121d04134808d039235fc3a3843d086a128c51c828d060e07c43da87d10fe620740738217007e0d2c65980a6869700ac1a584a7997e2b5210bc739061209a41718b8f042e32fa251c73906121d1c3a082b101cd10d603288cb0e720c243a3808d130d102e0ab882681731e1405c43438f0a1b345c341c983920d0c3c28d9d03ca00e21a1c1c90f0a278219bcb7b0acd0c9625b828c855b13ac2528131171d07263a0808d0559055e0f88e4f00b501960ab806511960c240e48cb3131507260ab88cb0e82)) (q (ReplayFast.packedGroup 6 0x127c29380dd098201843f187e90fca1f543da823906162e8c0a3816312e9054e49d8065011a24e424f87370de2116424289330a4e35cc46487e109e2028c28c84d502a622f45908ad9077e1eba0a9c065011a24e439b893b1ae6233c447886d01160a04095849f0a4e055c3f1806109820e640a98a31127d054e0a9885e82af2b643d785c70732054c3d24147980224f208dc06501161dec576851e8117022c0958065127636446c1811b1a71022e095893f1276019404689390256246c0a3808b0efe24f439b85270b42055c69c864f02d209b406b894108ea1ebc0a6865302b20b5400980bf1b2e092c529416980ca023449c8737093e24ec2938dbf0cea2502045c93b1a722824045891b028e24f40abc065011a24e449d89411e2611d2045c91b028e04ac032808d12721cdc49d8999134613444ba8dab06c22e9c0458964828f019448d893b0a4e023449c849f02ae051c1b28b8a82af1dec04689390e6e167c1b08ae30d7e152461a812902ae1db41158bf50ce619c43a584110a99051e032808d12721cdc24f893b0a4e1c644678b2309a20d84539895c8257019471c8637025503761cc885080e7014c2d6807280cb38e40328169028e192402981c901ba194a0e4c93b00ca05a46c881470c921d040338c411b0a24fc49e85271236240c49a8607049106fe1898934828f1d040a340659276251c0fd81c90e82019c293816900ca236c46584d5164606fc5d58934837f39c41d7406582d224ec4a38065017624e42a587411e7e13dc6c841698e82010c0df406583f624ec4a3874100ce24cc03288db02d2152c49c83a700a505a64a381691756307a0b4c933128e06fc0b441fb9ce224ec54c8c9e839324ec1088d908237023408d412b839204aa039c0bb00e60d9a037c945059601bc3c481fb113224820fdc2cf0d2e1a62037c1fb128a01bc4998035128e192c6798aa280df251416582cf1d3e0b3c03788e883f707ec4a242cf8c9601da165c9450f122a8c32782cb15da192c01a843f128d0b2e4a28bd50f121cb4551864f11320b5a0dfc1bf093501b603682f6858f2b642e4429d8d7a27fa114c37f00a5064e6b6847300a103766c680dc82972dcc015c16d005504ae04685b50d9a17dc2fa83df07b62934067c229032502160468a1504ea04ac042800d0b7a077c6018a29149a19ac0ec841b053a3a940a54085938a033c04242c18b6212ac5ae427784ee353a015c5af00550a8e02c805f13c5040615a810081ab024c06a805485371f4441141018c3a056c41e40f981f2040404c42998afe212c4558b38820b0b1c3bf8104852f0eb41f18f1a852b19cc3ba42918fb220240c3428586b222f2131c6a10eb9073608581cc84c33c2c75642338466186445942339226181c4d141398df204e446b8498843b35043fd42178866024a100c5b10b66104a0f2c327090d06e67108b3c834b30f44a141a183721d0a0bec53718f2243a0b4c73d14b9039e31d85b505dd02f65468420815718444d14095817a132a042c41308660252041caf507c2213c26585b90865000e3e980030ab2000c04687d3184e128404240039272000c61380aa80071f4c073894502d2020c001817d14fa127c39288b914ae22ec41288cb05020dc42a4856309de13c44a38217063902ae49c87d301ce25140b482c50106000c0be8a7d05fe049c03a81a1089a069474389410f4e02ac49e41a5892e163c51041a182fa1f4c09380e7128a05a400182c501061c94683859710f625043c284930f4e251c49e87f11a5624ca0bec0e7128a140c3e981270a22341c0468559184e02120b4c7351559020e03a89030bfe184430e808281cf2f543e9400380061f4a041c623127a24fc1488940800708741008797010607940018939010b049c0428c6701ce0dfc0558214810b124c29885948007000c10e82010f2e250404180e7128a07944a38735058a01d428e85510aa605f449e82150cea388c4ea83e1067a1d0c4e288d1119222b452b8085054205a46b28e54810b0874100879703ca020c07382cf042a2a7c1f08e231282251449e86750c46251c16281270af601d41f68c67063e0cbc215849312661654658844f0f6e1024434808509120a943738d651ddd05f610e82cf04021e5c4a086230106039c4a281e5128e1cd42bd83ed01560bfc633831f0e8e10ac1e38933119e23444648227113622b452b8839127e07a435687b7006227342a78cb710d220743e58489013e1bb40d08b4917a102ae09382c505420a8c0ba816d082630444e285b107820f6424983b3088a1652001c2cf04021e5c04180e7128a07944a38003015624e2001c21d04021e5c4a0808301ce25140f28947058a1c8c1bf893f042a000c3568b2702fa144443d849305c105f60be82ff0546069420940ab8156250210ec2cf04021e5c4a0808301ce25140f289470a92156449c80ab8a3a02ac49e821d05fe319c0be83c70d5a089c49f421d858a0a84151817502da30444e28413078e16c41ec833e8157147424f87350cea02aa100c2c5024e0804160894084031b74100854903ca251c162808301ce25140938075043a0bfc633831f065e124c2ce851108a611140be86ab0d5a24fc2da866d0a2a0f842fe421d85d202bc510838d1e16042c01c846d0ab611342ce42018106049c03a82c50b3608742498c670595) (ReplayFast.packedGroup 6 0xa0c41288ad0f7e091c5ba85c91572211427884ef191a1bb433c819f08b60e7406287c880bf0094003806f1276228c69c4047800e300449b8011804a01ca003c025128a0b540238773000e072c49e4007804a25140238773000e0b4c49a864b12820b54481824700de0b3448d82ab02b61864008893306020a5414c40118b7e00944a280470ee60b5432580110e521f0432a4011804a2514325894105aa240c30c82cd1236056c0238773000e24e424f806f0a260b4c49a8247055624ec03f83ed189e24fc2d0806700ee17244498895111a1ef440988a9025213040d686ab00be00443748c8d0f8a19e43e540778c32056c12383b7077a01dc4068849035a00443e187c70f4a09fc02c882f1062284409f87cd018a044c18880d280ef0ef41db888d037604fc15140678b4218640ad826b030206a4406888d105627f42e34047800e24e424f802500de144c1698935128a192c4a082d51206091c166891b0556251c3bc8077126e011c49e815b0c32022c03380bb061e0c44060828f097e00944a2864b05aa01bc16982ab059a001c4a3877900ee24dc023893d0186169449a89390a26250448182471236056c045806701760bfc30c809d0b91030e15582cd1236251c16a8903004a2514325806f05a6001c3bc8077126e011c49e815b00ce144c49c849f1282186449a8247011602ec187831101820a3c17f827f1482027459a85c90b460a8a04ec939128e1cec012806f0ef2144c4a2864b128224ec4458a570fc22a1411e809d118e27144c840c184fe09ac1438a41098221bc69b40bb9236240c01289450c96011c49e815b04fe251c39d894100de24ec443829304d602ec5428ddb0b6a18dc05ec3e1150d02ee30c815b093e237446d888f1a3615fc4128b350cf2030a033c02500de001c16a890305a60aac4a2882914ae019a045c935123624cc5008f1506ed001e01282d500de0b34003891a80ef1d04039c06f08f9001e04680bb128e001c4994067927224ec3af864b12822a1441787bb126a019c0cd84d1126e011c49e81a902fe298a033c93b0c6e34e2032c73710f2233c594401782e6383c2ed8d0f0786005c5ab88a509d101861008e7480bb238c3df82b8806b27ec5e58171186100ae1fe85ab0fa900960158025006a017202bc24516d500d601280350f222bb402b4051807212442b08e86806b009401a87951896015a01ac02500c21e44305802500c21e4448d805100561d0401a8067155e29d40298235127e24f449c85a1093e14740df8747126e233c1dd836c80c300ac012805d80ee015e0158b9680a30144015802504f601dc03283eb095a19142bd80d900ba24e428e85af00ae01842ec8933029a069c48d4051804a01945e4802b041619142bd80d90b5a02cc08a80510be602f46e78a7680cb00ac012827b00ee019416882d70f610196015802504f601dc2bd80d9006a251c1e6806184f600d42d780571e0e0a5c1a3405d805601ca028c5ad0c5639a462b81af03cd00ae012802b045224e2015c741004a00d4015819304f6019402889471ce2190c272851d021201840128035005609ec0288e710e82064c03286430a3a246c467882d10da127c49a88e900ba05dc260814d076a2d7a030cef116f20444339806080570094703802b126600943a08035128e01940608795157604ec04540c1804a00d40158933128e030409d802b0182009411489390e8200d40328bf51966233c4168215126609a40e3814311d103060128741006a019448d408b806a313c172406595320832015c0251c0e1d04012803500ca08543278abb0056313c1f081c7093a0a34059847b0d3e16242b0856513f21c845f080391a7609f42434085832a065c0ec8231180501963a080250056019431b83e1070a16d43978ab50bf60b5c367833d1b2501963a080c1004900ae01a8a991c0e0832012c11b128224ec69c808b00ca2a9c49a808b004a1524613812b0056190c0a5402b9276019404689390056022c0128a99023604ac29387370e8e23444568581127a19d41198b77120500ae04580250a92309c54c893b00ca023449c811b02561d0417f8303126637ec01580dd168619d411988d1115a13542c08a4f010a308206ec0650256022c08d80250a920c0c4998c2705fe37ec49e802b953236341608643002a2d941ee80390056373c42e40259276135401288e880c32c7c4e240258116018449d811b0256019404689390e82037401284d1028e2d0c33a88d1115a24dc73880851732240a042c2cd020a1aac0424147927a009604582cd00c209d40328105127604ac04689390e6e127c293899f1b1a3ba41608019004a294c209816d05420bfc3a388c90fc213bc02b84111a590376045806100ca041449a40619276046c045828100ca023449c87370a4e24cc26884d5154e037433a867d0cf623a403081e1198636344ae4061893e233c464886d0fc213bc278851901461ed43e687e910aa018417684c081bb24ec26a88e900ca023449c89330e6e127c49d85271ae623243f084f10142028c28c88d3110a234445688cf10da1bc426a84d101160a046c285ff028e055c06e8153149e161c3778d050426331a0abc527028e10bc24284c1173e1bbc03082130fce1f620a3c45908c62e7a06ec08b1b0a17fc1668065011a24e439b893b1ae6233c43682810256)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c11480b113f6389a185c2450eb50c1e13682450527083414942f18912205a135c21105e1034e13580d285f31cfc0508ce6818b03142ab42f7862219da0a7c95111d6053c3018905038e254a16cc4c709920f9c16c843285170a2c05b8e2485eb0a5c33842d18e221c5c27942cf8aee13220a5c2bd1376052a05ec5ad0c5a02f2166c23905de319c12d868f0b220e4a15ac2290cdd0a2e0588283160e0a2a141c22b0b7619a213cc5b916cd026e106809a84af075c784868505063de20f1c4a503c61eb20d6c0d919de27140d6418d8b6a06942fb818d04a316144e280b3041d087e79c8d2d0072084413d829281c708d41518d2d01c50716017855482d316d43678168838737743a1820d04da144426382930b2a0fa46f241bd8cd205ec1148028835b161465d41998b8a172c2d281ef1e89063e2b083e9035a131c0c689c483131b642924169846a19a20abc5ad15e5041e01480b1051d038e1778211015f08d413c8292813708a4149400b8016018e49b84d70225002e0898871001600b649d84d30225002e0b48013022605dc155812702ae018c04d800b092600b405789470f0a0b341c6825701c60c841a240af8226018c2478157001605a400981771602049c155875f020e071c03c893f00720944057410782d205dc155811302ae002c0318493005a123c0098b011cd6063c0c58215031210ca031c87102ae002c0b4801302ee2c0409382ab020e251c031819904a2063c0c58391127e10cc3c78dbd03130f640c441998b0a004c093809b10f603940e3824b0331018e03181c7127d041e4388177059e159c37540638026049c04d80af04ae041c6de864703ee10340e1840f0052059c1d28062820f1e3c0db859c815f07141c886470f1e36f2005c2ab02d2004c0bb812701362c0408381c7127e0ad40de8a19081a102400589470c8e15842c28dbd156209443c78e7f015d06f60b481770556124c2478039189a09444a38ab1015f07140de8647043e36f43c780ae8017004c43d840d08120394323800b16150ad60b48013055605dc0938b01020e071c49f83d907ba13142198039156231341288e61128e07140b383fb1b7a1e3c2cd415790e205a40bb82d109421d3c0e6812082870a0415a815680ab02340a189a7135a015454e42e1848a0b82178c28b051d090e1218e788047009c0118298820b00342db83e702090bbe11c8249005101de3cb807685db125c5aa42e9807e1302171cc67092a3a1a170c21105250b762d98b2a8187271406184c8855b16b431681a314760f8415640838c66020a119c27d046600e216cc5b91e0d0b5e2fc89130c4e25da0c2c3d510ae21643d481850f6d0b5628e820685a7175c2ee864710ed0b4643883f302d10b3e0b4878506be0944166c2ab15c221c2165c49f146e32ca15ec9b902250ae637484370dd90ac609182490b29067611a82928037006c0ce41f987ce07e2025c0230095003e06c800e8547008c26e429989ca1512004c4e500110a5e2728428852b143449c42938a0a24e2147c50912710a2e7b38938850f3d3449c428389fa24e2058c0b1127102de05b893884fb15bc49c427b8abe24e213cc55b127109b62ac8938849314d449c42458a6624e211cc531127108d62128938846715ac49c422b884e24e2114c41f127108465018938841b12a449c420b8e8202343a342078e8202343d341fb8b6e00341f38a86822f112c08b40978592025a0fcc5bb052d00ae39d802a8107071c041415d856205720fac53b11b1012e103804a83e3023429c41d9811a1c02029c9c500a5072e32089ee83931cec1fe41bf8b722bf20ddc2c3143d06ce7608142806f16bc01b40e183fe03820d7c71d136d06b62da8a8c8353110c1d541458bfe05120d2c5b508ed019e164806680b707c402d404d8d2a01320cfc5b912c1065613c811282933e1c0a440ed8b5a03b20a9ce6502a5064e1d283f482af30f40ab4189878606220c0c50b127105fe287893880ab24bc0a182b112d5014e2198054800f001c0294177800e26f20b4c00703490466003811882cb001c2e7407d800e01f20b1c00705b10566003879a82af001c48a4153800e264a0a5c00712d1052600389aa828f001c3ce4143800e26c209dc0070f4504ae00386588253001c32d411b82ca3cd2084c0070212329a089c0071285044600382bd128504263c08a6880db27e40364105938a0eca007c66b001e19a2046c08d12721cdc4a2405580c60152046c08d128a1cd44a340c9909623740648379152e0ff41cd40af836602ba04ac1d705ea0be438e89f91e1227a41d68094820327b464040f394da040a066c15b1436040414580cd0ced0376334842d03e903662de8d7680bb0d3402e857d19b5034e13687ac818b1f3c43f40c3829210ca060c9c503be2a4205dc1df158d0276339855c81171c142c4870680ef0974079400f83ba075c0fc80390836108c007402d8f1e2244410838b024a00b2039c5a108320aca037c25d1705019e0b980610a8d0196164864713e1017e2d487ac80a7250c023c4db11d100964b083e1138a133a00bc2c3002d00462908064800f0094037893b1b22001c3968047127a00944a2864b128201bc49d878b0ee624d44a3805f127e014c06b80110d5a168449c85130ef224dc24f873b150a39c446e88db11be238c481888f1136) (ReplayFast.packedGroup 6 0x1d944588763027e04bc07b846502ba3254421405f80be2a6c005808d000a017c0b287251176232c06f880f09ae2e5c33a897d024e070a02fc00b127a050400280c902421474103805f018e244a0a0c007000a0b940ea800b000e249c49780051256081c28e80c8800b044c00287d2826f031c4864005800a044a097c08d0d72086a002c109000904160588bd90515001649e80050965037e0038e8c800b037c0028603127d001648d80050242251c046810501be1c9445d88c11172232c0aa889d14ae0e5c18d80c7127e10e42c687d11016061c5c883d30e9e240a090c007128904160bb814309421d3c09081cd07e500de00385a1122e3b8c01b40059236037c005812f000a0414796412f8c063e22082c08d0e4a22ec46088b90f72232c0aa889d14ae0e5c18d80c709b623dc47285a1083210e42c687d10de6202c476818714161c2a002c0070009039e24b8d190b3a162c2c240df8226001c06f80e70016135c041810112f625cc48480c7811a18740ad80c711762234465882b02aa0e5c18d8bcd04fe22f452082c682031af431a818c81cf039c06f40fd84da083426440e789ae2484041c33d0c66020c398819081bf010c5cb40d384560412064c26d063902d619180b4811b001c04640ad815a194a05fc5d7163a177a05ac685071d001e0038112804b16d4012863b07c209f405a40b78b5e095c11a82a2800f001c3e940ad800625c204fc20d0466027a012c20d033e16d401280e70d3e373c115817e813f067414780b7007101ae106822b03f20eca02fc14909ae071c4bb400797aa044c00387d2801b130c02f8826800f001c3bb8a8b0ac638d44e98d9d059e04044e280fd03ea01ac0068597052e06dc0ff848a812b27dc733800d052d01c62d786cd015a03b433580cf05be2c4c1d68edb060d018e68784130549001e08984d3000e24ea01bc32b0bcd00d666f895312521aec3b282131c3d006e15d8482800f044c00386a3013e006c01a803712da26a449889a1093e34744ad873f1112018c48c40358d461a2c3c68d1d0b5e291c3aa8071172600d40db4037926a001c04f801b0e761a8c345878d1a3a280478a8037127a24fc2d08b16806f002c42388b911c21c9426b84db006e025470f823709621bec4ba409f800e1a2c35e85b50cd601c63c68adf00e201aa031c0070f1a135c4be84db092e193447f874f00260f6404b840f079e2c2c0314095829e252a031cb9304c500de6eb8926806b080c547866f15660a5a00dc78d048a2b7a004c0b704f60a3a003c1130012006c0318a01006a00dc0038ec7128e002c1bd891b14b60e0a003c0370012018c00d85af0d22191c16e80bf186205e42eb8b930ea608bc1e1866701be001c044c013042d00de031801b001200d450080370c8e052c4a3894106f6296c49f40358b5e1a4451d862d07c2089c3678c310166013c1e382970801002600d80630d2216bc04f831101123a140808035043e1a440048bcb177206dc29e89c5012900262d789fb065a0f1c1028009169902fe3ad81710bb100d62d786910c8e2e7401a40a189260f1c09b40898b5e1a4458a866b036e0b4c0448bca813f006c2d786910622018c31688f918620f1c1e189fb006a27e443b80f2803b1cec0e485ab055e0a4200dc113126a007415d893d05562504031818f07da15ec4a3800b02220af409781c713ba24fc0c186ad0b421cec24f80bf0dfe24cc46e88db11be238c447889b0e32209445687bf108a2ae413881b50036032404f8553014208f2064c73b0aa21184277409f84e209bc1488185047e0e740c0809f05a102fe13a8329159a05bc150401d803a24d2027c20d04da131a00ec01d128d007e1f08cf4803b0074031894106f6063c39288b914ae280460f86ff0a920dec52d818f0e4a22e452b87b9127e1aac1bd82af0af608b44ea820d1206091c26d80c8803b251c1878063031e25041f6857b009e24f439288b914ae1cec45d888d055e099c0e487d510ca1f6440488c1113a22b469f893f0b422ae424f801f003a209a027c93d00c6013c0a083e11282063c39288b914ae0c3c39d82af04ce07243ea8865139a1fbc16d88c1115a22ec412886b07da15ec05f86ab0ec6034c48d40bf8b6a17f4067866b1c0619c433980bf08220b8424f83bd0a36105a0c7c5ff01ae04641f085b5031e11ec07d41eb86f207ac1ba401f8faa057400f830a82df05bc0db412f82223e4415e401d825e00741784181857209aa0aec9cd0faa1f2c33b83bd16e9034e446882b02ba21ac30a85e10302127c13389cd0f6e1f6442c83d701a61c546448c4504fe01643e585c30a361302069c49f10d6223441380d3076e0e8c2e484e7051104de1148454825f04dc0c340cd937e22ec415888d0faa0334148812f05ee32e218ec20d13a908b61f085010b0a0a32027c3e1051a067c31d85650b0a02cc24e850113f2013c1168c8105f90c2e432830a862309d41948acd163203ca0a0c5b504ea0ca45ae8141138a077c51343079a1e216c5634183848a0c1c1148182830309b40c04287850e0a3a135cc710dd9060612285b503022c5413541818da21b3c01c80b7030208a432e8e2a861719dc170c4891a0a1bba135c24505c208a411589fb005209ac05888c685c328a4170421f8b5e1a4407182450616087c11489fa861f09b4122820d060e)) (q (ReplayFast.packedGroup 6 0x147465981ab119e008c4694045801a00b4022803d03a90116006802d1266011401e80de808b05ac01ec11f0f2e125c522400d822600f406f803d03aa00f4006851112660c240ff81231e6d00f6002800d0a2201140a58931007a256a022c02d000a18fc0068055008a05740aa80cb04d2127c05b8169034a0c0408a837506e6136c087823702b6016430880ef0e9e004c1ee83d903ee00e411380e50112062c0b381c080b3127c1348725026622ec45c8059073e080c52b85a90f520632022c02d001a144402a80451252247424f80fd17ea247c77881ff1e32233c2f18f15030101160028933007b069c0a682408047000446d81e90fb21fac1848269007a011411685a9004500360458055000a16fc36e80c7001a24c40ae8929123a248448f860f069a1c945b188bb1186070c290817f91961efc10e8d4c801b022c00689a90296256c4be80010c1e08ea006c0c7011601540bf815502d2032c0d2814304d2183c39288bb11721fd452b81d905f216ac0f48cdb09da028c00687d882ff022c499816b9e6e000445d87250247183c49b40c78116075404580df005a0014499800111761c942ff80c681fb001405bc63f018d022e0168005092e0154071808b1262057448e891f17ea14741a68dc1016e086a045c005005a038c02a80fd128e0014759826901162fd40008f8911761c9428e84db045a23b42f18f1881fb251c002802d01c60154499808b0b5e03f2045c2690c7e125c0aa8169034a0c0424f81151c3e0dd411b810f0b2a1a24712808a822b212c42387b90302295c39285e315e103f60168055000a038c499826917ea000445d88db0e4a03f42a48cdb02f225942f1822c81fb18fc24b859502462b24061816b170200a2071c4970f2e341c2c981250b0a2b2412a82ec816f15245544055805a015400285ad0c5202dc0648b96816f083408a847901f9015602a8947039600b40028689020a16bc136820d051e05fc288824905de08ac0de81d713f21aac07982fd05fe0d2427c812080ab072c01680050b5e1a2408280e30d0a01545a68e250422002411c80b705dd072e4a381130242072c0ea81210396001411f8933000222ec3928245848e3cda0e5c91b048a2fd436e82430e4a072c10b80011092236c1238965003a00d2123c6111205085e4a48953003624120e5c245000a16bc5fa802d04da15ec0e58a01127e000446d884903d224d400e82168397125c26d8b8111d60ac40e5423d8f2e09b468c823d04922b22122c245123508fe320823e848b00140168689047a037c002802d0d1208f411f85ff0e4a090e45d8001126508fe34485af082a336211ec79704da3464176825b05dd031e34480c68467117c4b8865314760ab435583a883bb00140cfc9710ca6067c0d14055820a2d343358669037a0a0c0ee82350646015204fc6f70b290236288809e801b02340064035811a00d20f1c08d0485008e04681e2800f001c011422f811a12ba116c08d0595089e0038298837302340dc4221811a2cf20d0c08d0341087e0468a5a843702342704217811a312210ac08d0831084e04682a8840b02341574203811a130a0ffc08d14f907d6003898883e3001c53841ef811a15b20d5c08d035507ae00381f083b3001c0ec41cd800e3d020e1c08d0cfd06de0468a5c836b023418d41b3811a29620d2c0071e1903d604680f4833b02346df4191811a35620c7c08d0b0506360468d0a830f023418c4185811a275a0c1c08d152d0606046871882f302343b14171811a1d920acc00702b105be04684f0828f001c0a34169800e25aa0aec007125d04ee003813a82b7001c47e4155800e269a0a7c0071329052e00389b48287001c4bd4141811a1d0a097c08d0e8903be00389168197001c4ac4031811a180c39288b914ae230444e812f117610e42d0888d119604dc46187bf006203bc1a8867f053607aa018c08d0c06168420c812f00e600c418b8823019629f209bc08d0d021d140f785c6819b023430187251172295c460889d11760334186846a819b02344658bc70c06168420c84390566314c67240c78f2e3894381870509220c12015c08d0e4a22e452b802b117a0c5c23540b5811a09a453540b3811a19ec2908b3c80f700240b486e280db19ac41f87050442097a02fc63501661af41dc81a504f2392c2c2807a80ab01b401c4037824a02d200ec08d056d0016089801d1666001402a801d006e002c003805f1516294202ac01d1666002c02a405f8a3a081c7c24055806e007464e865312e2134c0e38136806f001c0d9801d927a001402f857b0282035c00e8a8b123605dc39288bb1196048428e83ef040e259a00ec08d000e035c17281770e4a22ec46088b90f72227452b801d006e0a9c179896c806f0234465839712ce26bc4d184390b421064379401d800e023406b82e502ee1c9445d888d1172295c460889d02aa0d8c4d689b5134e031c02a8a550eca1684154841906a2220c066801d033600da0a0c00500be05040908143023205940e386150291050e046800702ee1c9426b88bb1196050c153820712ba2624064414392ce203c1f780c88283002c003892f000a24ac103851d09e9017e05c800500be04fa017c08d005e2afc0c0413f800e0852039c08d00e5031e003808d01ae1c9445d888d1172295c460889d10560d8c4d689b5134e) (ReplayFast.packedGroup 6 0x1fc44a0404b803a015c01d8015172d00ee00082c505ce12ca002c0010e4a22e452b88c1113a22b445d88cb12660074106805704da016c0db893f128207a4356821f0fee07bc462804b0f96314c2d7836b08ae085422e86ed0b4e16a433982370f4a3c6c11582290076319c13b86570a86001202dc057003a08f4259404b8a5e0c34105402180020b0c13680031a32136402582ee803b04840108a01003a26644d0896312a2087c01a899b0bfe38844ce84d3131a000426d805b11e900764a3801d127d016e04b874e803b048401089331402180c00e8934804324f44a380210047000479b84db000623da010c057004224cc4a086030e4a22ec21c80cd0046016c5cb800104da1e5c09382c5059a165a02dc00104da1e5c24b803d01ce166c01783870599015e0568000806b087c3928b631176230c0e1852d02fd0076181872516c622ec45c88c3038614b44658a570f7e2f1c66d8af1003a0a141b9402f8ce6389438440238c061c9445d888d0b42232c09b88b9025e386c18683b7117a12d40f1400b850200060008112800b0bbc1474001923604840028023000200d401780570016188416b897d0312136c477809312e1002e01780a10626002c0bb87251176251c1ca8a8a80af00bc00280231ce6251a017c035005e015c310893680af015c01a80a10626002c0bb80230e4a07fc02d88bb0a2208344658185195619cc03d402f806a008c002808d0c461f4c0178902811b002c0bb8005004628ec31685ad07c217ec1188057006a028418981ff00b6023202bc035000a008c05186230c42015c0cf802f126d01ee03d893a8147002c3af8a01014205dc39287b903d9016e0508313001605dc39281ff117622e446185231196295c3df8187003a0156102805480af000459b4025838e0092011c113024224fc02b891b01420c4c0058177151600d4304802280af044c4a380a1006a048448d893f0626002c0bb86ad0c12385402b821f036607fc45d88c1069e14b429788cb105622b444e87cd0f96201c0c2880306d6179440b805b097502860058934813f08e434980a08137083413682ef0136041a005c1130016011a017c28d07c215944b7400b805e002c00280890965024e31781c719160942045c1c70965022619e8e511475002e019800b0ca501de28e8140801725c4005802f000a18b40d18a3b07c22c6c36b8c3504c9002e0058653005e001403b8001128e022439282d702a60584119820c811300bc0028e391176232c0b0820d055a19cc6ee407783ba00ba02ac267016627aa017c121001600bc48d403783ae0bba017c93f0fa6015403b8035006e251c4e088bb119608bc0c388b914ae2304456860905b615ec1b886ad043e099c0bc85531086135c0174077927e00d43e980551516251c4e088bb1196182416d857b06e21ab410f81b300ee061c0f781b50f9501de07b884110fa07141ab405580aa246a02cc8b71382244202ac035127e090c4e04045801202bc01c40378f0a0d745e9403580022502019c4d3029d00b628e814111921f840b740018016042400280010c5200b401a856500662e5c24b83e1051a390a019c565006618a42d68083023a01e412884cd1916079c00c813d012627fc12580e5013e165a01ac0050c52055c2d687310072187c1278a3b053e345c11180050c5216b401a869d079231ca01ac005001b18a43838193112d001e07481788003044c259800d00aa00b40028001000e3e22000c121123600b4002863f092e00340008055008a0c4c02c80070a3a07fc26d8036800f18fc24b8565023a01e42ca84cd000e00d41fc8cd880b318fc24b80470aca047403c80130b2a001c01a40458aca07d426d88ed023a01e42ca84cd000e00d400983f9120e02fc3088673044100d60fb8d5d012500360008055001a26a40a5893112da0c4c01a897d0c1e008a01ac14b126225b41898055005a001428e81ff0c2200d448c40238a3a07fa006c4b3005a001402a800d1f1200d409080050046136c39280378c22239201ac63f092e16bc34482411c4a094c3348707007211c40d8840c801b24fc0908005005a01540068023048e1c92011c8bb1196377433985af048238946c4400d8c7e125c3a783dd00721a241294001801a000402a802d00460d6c5cb8565023e1e5c03c8e870b2e043424a80db044d008e00680df001a00040168005172e1e5c093805104aa0bac73e82ff158209342ff851103fd0036016800100aa001401e800c802b00f405b400d8c7e1e5c071800d006a0054173802306420e04502403581c618fc24b8797081a07dc1ee82270072095401b40238f2e128409382eb0b090036071879700ee09743858227024a233401b40018226251c022800d01d60154499800102ba05540b481a504d2008c0a1860f0e4a22ec45c882b0fea080c52b89cb016a07ac0f485ab0262028c4e7402380020574499804502d20c0413481a502aa003402a802d093e136c08a815b0aca0dcc1ba811d00f2016430880ef00260da40498bc102190006499804500aa00b400285bf0dba2fd40008929123e0d3401189210c1e1c945b188bb1186070c29088cb0f7e087440d4023869a001424b863f0a3a32cc78c88d50d561efc3448ce306e500064998045001a03ac02a8bf50dba136c011800111b6212401a89648047000446d82690b56))) (q (q (ReplayFast.packedGroup 6 0x1e0008275000d00be00082750a22001e0828007005d00c601b82fa803f0c5c039401d803a037c0008005003e0b24009864d092e3e443a78259081e00a41d2834108a234b4330837c803f00cc00ec7d3003a3bcc0cd86dd0006007c6308101153600c479b401d803a1f4a017c211052a011411481e4802f09b41494007800204140ef88c70b7a0c9c34682b4800b001401d8111000a001c01d89ba800f0004017803b000a26ec259803b0242066c0038a8b07da005c0ca8941127a19d43e9857b00ee233c46888c9111e226c45681c70ac6030c24f812d126624fc0058675152616845ba821909c60edc0f189350ffe21940af848916fd00ee01d800500060afa01dc0070172194c0008075002e001c0278970802f0424003c005002e26ec00b80050222022c0008007027e00be03384b2804f18247234017800a000c00b82be8007000400184b2802f000400b802700f900ae26b867512e5009e00080750965005e0158017172e001c002805700560aac000817300c2049c01780270d261774224844f078a06bc2ca80630b0a076c08d402f8002319c017871f1af900be000817318ce35f44578d0f130200a40dd81f901fe21cc1b740178002000c00b402b800e04fa00bc6470b5e005a010c07908f210cc3988c0c800f001c00287d3003f04444dd84b3003b00043a7864d012d001e090800100ae1e5c00282ab000e0afc4a38003024e006404c807900a209541c9839105fe319c1a481170499001e02b80050556007c00e89471cba147412e8797092e1c2c01e84d9005e1aac00383f70a920d240708d18803b000409383f300de0074085836f18ce1254233824c803f015c00282ab04da00745cb87970041007600082e300dd006e31f8bb2800b048400e801b000a00ec545801f00b622ec465802b00ed01760a385690271013e02e8b968077001400d801d003e016c45d88cb009e19cc0a0851d0075016e00085ad0e4a17fc16b8b97090205cc0f3404f803e00ec49980010036007400280ed05ae1c944a087f11de500ee00e800500ca00d6000820d0a0e013a015c673004b01c4000401f803a00143148023014e145414e401d80360094015801f02ca0072015c01f004a006c015817d006900ae00286bd0c6a09e44e2805f00c9009600d803b02ca001439288bb1196007c2da8025025200ac36685f700da01da015c03b0036059439288bb1196007c02d802b12b50096002801b0076059439288bb119622340cd802500b60d0c4b8405b80360594392801f1282016c16a89a080d71474110403b800a0194000803b00f9019600d8970804b36cc0058141025e03440b28955129625440f783bb0331007e000801b000a16d41068025003d010e4a082071279007e0008005041a007c00d85b51cee2a2c03581a907a1007e000800500361af42da820d003e00964f380d31ced007e00080050b6a0a0c73b401b800a006c00f8001151618b42d686cd009a2f7c58985f50a2a0f7c1ed82f4803f0004002801b0c5a16b403283e1147617ec35586d11ca2007c24680bd0d0e26940df81630ce60cf44a381511b8a24ca00fc00107c218b42d68b5908f60f0c73b401b804a019400d80050d9a16d454583e10ea22bac00f82250276033c2b1866b1776111c04a40258002001400d83e1004a010c392807d0bfe120408c4025800a006c03280c9004a046439288bb119607c4360406580020194002406d819e2e6a032c00300f9016608c82208087010c4d082d5135d010e45d88cb00b600ae6d98ddc804700042d68ef88037010c002c121003600ac011892d000a2a2c01ac7251176232c28e8bc480470014545801b00ca3e1c01a80230c8e147402c88cf0f7227047c44059800202740a04023800a00ac54580810046016445d88cb0a3a136c0e640238056006c0028a8b1346184428e802280cb000401a8067003600ac0028a8b1282016445d88cb1266078449a405d824e1e142b186eb1a4a383201ac01b000a2a2c06b801d0057001405c87d2804725545b18966803b1c9445d88cb0a3a1b0200dc1090009005673d8000800b04840028015003600744d4895b12da26bc304851d16c50076000801b002a0074011895313461fc401a872480470004011801b928e24fc0028015003a00ac000893515b6017400d89028057000400e8005126a2b6c015405d86060e5445d402b802a001410b89050a3a127c45d88b90f7218440ff822110d6295c18a83170b560724109802b0f9e004421d87f305d2029200ac947002a24fa01ac059125a01947c4401580020054011c005140224d400e85bf043e255401a892d0c22244c0328f86802b251c49f8001002a09b40028a01003a16bc3448adb004623743dc87250bfe18440a284db009a125c04f88e5056200a2011c26d041a15ec37f8c1d03061aac35c82830cd619a44418229046a03ac01c8e2f03a20bbc1438028802b117c002801500ba18440118cc880bb001400e81470e4a22ec45c88cb14ae068437f86730d5601742d780dd0cd50176002801d028e1c9445c8a570dfe1aac45d88cb034219cc31f80230b5e01b2011c00115b6007200ac95312ca337c4c7830300ba063c6e040058242251c0008005002a24b40018022802b0004002801d011e091400a80568047008c3048148809702ac489400592661c94002804b00b7) (ReplayFast.packedGroup 5 0xcc104400b80b600ac009808b001500ae00587d3000a19cc677802b0b0a0cf44ea80c10071004e28e80588017135c49b805b002614743e9805d0ac6030c096849f000e0504467888f11921f8446888ad113625043af87d30af6001416d893d127e168409a8e1b043206741db800b00822a240168411018a03ac4f68a288027001c02d80030a3a004c4dd8042802700ac33987d3000a01742b180128057001c015880e8027003400980c301b21b4c4f68a1d01f22d3202ec007027d016e3e9800504da083416c8007151604fa02cc003000e26ec02c40578bba3b6c1e28d2d0079001e08480068003216c000405380c20002028c0670001013e1608000809b080400040499a560002022c3f10001002e0058272807f2d74000403d8826000201dc863000100de0768000806707f400040318cc60002017cf030001008e6c080008043308c000401f864e000200ec0690001006e13a8000803305d4000401582da0002007c173000100361648000800f00040028275000e005400e800f0c52020c00c800c801f003c06f8005000e007400184970d12006a00ec033001f003c7798001001e001413a8007002a006400e85ff048a00340008007000a09d400a800f003a09142d685ff0046000c344805c801b218c00086290b5a09d400a8af303f609444e2802101f6104c363822301aa2b24006401d800200740028275000e00542df86dd000626ec008401d8002001413a8007002a000c4dd87251172295c00e801f02e21aac2d7817b0135007e0028349000209d40828853013500760078970802b0004164817300c20052007c001000e000c002806713761f4c24b800f005e007448c89a90a3a184400f8220805f000403386bd0c7e00ba00ec7d30106007200fc6730037000431f806704ea16bc0268085005e2e0400d8f031c4a00a40548052803b00040038067003e0072017c0010d1216bc587804d0675007e123893e803b0004001800700ce26ec00785bf0dba0046005872511762094465886b0f72000c03f800505b6127c28e8ddd196607cc49a81910ff6004421d8431098203d401f80f0801f1f4c002800704da08341e540078242001c779800100060074003817d13761c9445c8a571182227445d87d3000a00bc28e81ff04420bfc33981f3003e16d435e800f152a01240d6401f9536000c6308f370392007a017c00102fa000c4dd8005005e00c40ff40078fa6007400389470106000c4dd8e2111c2147445d88c1117206e444e8a57127a000c4dd81ff03e624d40e4831700e624fa003c0010fa60014082800704720bbc19381d705f500c617f81050062001a017c02f0009)) (q (ReplayFast.packedGroup 3 0x6003800d0002009c0254001801a00143e9800b000e0004095803b138a003c0278563041d000600287d30016001c00186730012003428e89bb03fe0bfc00d800f0ac637ec1e580c3032e1c6c022801500023c0400e8d1e801f001400180070fa6002c3398009001a26ec28e81ff03e6003c00187251172295c49a8947062e072402a400f800e002c2df8011135d0036002800b0ce6006c006800f00a2012402980570045002600d8a8b04da0564004823905de007c024801904c200840818087009a074c26685dd074a00f2004c20d04da006c00b828f0012165c2c980b1088211a400f8049005200e40488019039e) (ReplayFast.packedGroup 2 0x113008e04843e98007000a006c005800d0b5a00042ff803101120b5a000c7d30016003401a8001000600244dd806a801b001400580090b5e021401f802f1389002600580510965000600586730002009400087d3001619cc1568005000e000c01b801b13760b5c01a85ad0a3a07fc17f80bb01e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h58 h59 h64 h91 h106 h107 h117 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u42 := (R (R (R Z4066 u27 27) u91 91) u106 106)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1099 70),Z1837,Z2648⟩,⟨⟨(R u44 Z540 44),Z3756,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1269,Z2019,Z2771⟩,⟨⟨(R u71 Z723 71),Z4032,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2317,Z2904⟩,⟨⟨Z902,Z4133,Z902,Z902⟩,Z1624,(R u44 Z2440 44),Z3298⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3548,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),Z1889,Z2664⟩,⟨⟨Z596,Z3816,Z596,Z596⟩,(R Z1317 u122 122),(R u57 (R u42 Z2072 42) 57),Z2793⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,Z1509,Z2337,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z956,Z4152,Z956,Z956⟩,(R u1 Z1659 1),(R u57 Z2490 57),Z3315⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3608,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1174,(R u70 Z1935 70),Z2686⟩,⟨⟨(R u6 Z635 6),Z3862,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1400 u27 27),(R (R u42 Z2142 42) u58 58),(R u117 Z2835 117)⟩,⟨⟨(R u65 Z826 65),(R (R Z4073 u27 27) u91 91),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1530,(R Z2377 u106 106),Z3158⟩,⟨Z1000,Z1720,Z2548,Z3341⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3670,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1212 u72 72),(R u7 Z1971 7),(R u117 Z2733 117)⟩,⟨⟨(R u70 Z674 70),Z3885,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1450,(R u44 Z2243 44),Z2863⟩,⟨⟨(R Z868 u2 2),Z4094,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1570,(R u107 Z2413 107),Z3231⟩,⟨(R Z1051 u69 69),(R u107 Z1780 107),Z2594,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,(R Z1847 u108 108),Z2652⟩,⟨⟨Z558,Z3765,Z558,Z558⟩,Z1277,(R Z2033 u8 8),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z730 71),Z4036,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R Z2325 u125 125),Z2909⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4138,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1634,Z2469,Z3302⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3563,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2674⟩,⟨⟨Z609,Z3827,Z609,Z609⟩,(R Z1321 u122 122),(R u121 (R u107 Z2102 107) 121),Z2805⟩,⟨⟨(R Z786 u72 72),Z4057,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1514,(R u42 Z2342 42),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z973,Z4157,Z973,Z973⟩,(R u65 Z1675 65),(R u57 Z2503 57),Z3319⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3615,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1184 u8 8),(R u70 Z1944 70),Z2690⟩,⟨⟨(R u6 Z647 6),Z3873,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R (R (R u107 Z2219 107) u108 108) u123 123),Z2840⟩,⟨⟨(R u65 Z835 65),Z4077,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2382,(R Z3182 u64 64)⟩,⟨Z1004,(R (R Z1741 u66 66) u106 106),(R Z2565 u58 58),Z3372⟩⟩,⟨⟨⟨Z459,Z3696,Z459,Z459⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z682,(R (R Z4017 u27 27) u91 91),Z682,Z682⟩,Z1457,Z2280,(R Z2881 u64 64)⟩,⟨⟨Z876,Z4099,Z876,Z876⟩,(R Z1582 u91 91),Z2418,Z3257⟩,⟨(R u6 Z1069 6),(R u107 Z1789 107),(R Z2618 u59 59),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3512,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),Z1852,Z2656⟩,⟨⟨Z565,Z3780,Z565,Z565⟩,(R Z1294 u58 58),Z2045,(R u117 Z2784 117)⟩,⟨⟨Z749,Z4042,Z749,Z749⟩,Z1493,Z2329,(R u57 Z2925 57)⟩,⟨⟨Z937,Z4143,Z937,Z937⟩,Z1638,Z2476,Z3307⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3569,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2678⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,Z1388,(R u121 Z2109 121),Z2813⟩,⟨⟨(R u1 Z798 1),Z4062,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,Z2357,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z989,Z4165,Z989,Z989⟩,(R u65 Z1684 65),(R u121 Z2522 121),Z3324⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3632,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1194,(R u70 Z1950 70),Z2694⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,(R u44 (R u42 Z2234 42) 44),(R u117 Z2845 117)⟩,⟨⟨Z849,Z4083,Z849,Z849⟩,Z1544,Z2396,Z3199⟩,⟨(R u117 Z1034 117),(R (R Z1745 u66 66) u106 106),Z2580,Z3378⟩⟩,⟨⟨⟨Z474,Z3713,Z474,Z474⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4023,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2299,Z2888⟩,⟨⟨Z884,Z4105,Z884,Z884⟩,Z1587,Z2422,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u6 Z1076 6),(R u44 Z1804 44),Z2627,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3521,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z1879,Z2660⟩,⟨⟨(R Z578 u108 108),Z3786,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1301,(R Z2059 u72 72),(R u117 Z2788 117)⟩,⟨⟨(R Z761 u8 8),Z4047,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1499,Z2333,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4147,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u1 Z1647 1),Z2485,Z3311⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3589,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1167,(R u6 Z1923 6),Z2682⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,Z1392,(R u42 Z2126 42),Z2824⟩,⟨⟨(R u1 Z809 1),(R (R Z4068 u27 27) u91 91),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1525,Z2365,(R u57 Z3112 57)⟩,⟨Z993,Z1705,(R u121 Z2529 121),Z3333⟩⟩,⟨⟨⟨(R u42 Z431 42),Z3651,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1202,(R u7 Z1962 7),Z2698⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u91 91),(R u44 (R u42 Z2238 42) 44),Z2850⟩,⟨⟨Z858,Z4088,Z858,Z858⟩,Z1562,(R u107 Z2409 107),(R (R Z3207 u122 122) u125 125)⟩,⟨Z1041,(R u107 Z1774 107),(R Z2589 u122 122),Z3385⟩⟩,⟨⟨⟨(R u107 Z507 107),Z3737,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1252 121),(R u71 Z2003 71),Z2766⟩,⟨⟨(R u71 Z714 71),Z4028,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2306,Z2896⟩,⟨⟨(R Z894 u66 66),Z4110,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1612 u64 64),Z2432,Z3294⟩,⟨(R u70 Z1091 70),Z1829,Z2643,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1100 70),Z1841,Z2649⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,Z1271,Z2023,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z726 71),(R (R Z4033 u27 27) u91 91),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2320,Z2906⟩,⟨⟨Z905,Z4134,Z905,Z905⟩,Z1625,(R u44 Z2442 44),Z3299⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3550,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u117 Z1890 117),Z2665⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R Z1318 u122 122),(R u57 (R u42 Z2074 42) 57),Z2794⟩,⟨⟨Z778,Z4054,Z778,Z778⟩,Z1510,Z2339,Z3052⟩,⟨⟨Z962,Z4154,Z962,Z962⟩,Z1661,(R u57 Z2496 57),Z3316⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3610,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1176,(R u70 Z1938 70),Z2687⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R u107 Z2209 107),(R u117 Z2836 117)⟩,⟨⟨(R u65 Z828 65),(R (R Z4074 u27 27) u91 91),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1531,(R Z2378 u106 106),(R (R Z3179 u58 58) u64 64)⟩,⟨Z1001,Z1722,Z2551,Z3351⟩⟩,⟨⟨⟨Z448,Z3672,Z448,Z448⟩,(R Z1213 u72 72),(R u7 Z1974 7),(R u117 Z2736 117)⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1451,(R u44 (R Z2248 u43 43) 44),Z2865⟩,⟨⟨Z872,Z4095,Z872,Z872⟩,Z1575,(R u107 Z2414 107),(R (R Z3232 u59 59) u64 64)⟩,⟨Z1057,(R u107 Z1783 107),Z2595,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,(R Z1849 u108 108),Z2653⟩,⟨⟨Z559,Z3775,Z559,Z559⟩,(R Z1291 u58 58),(R Z2034 u8 8),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z732 71),Z4039,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R Z2326 u125 125),Z2910⟩,⟨⟨Z925,Z4139,Z925,Z925⟩,Z1635,Z2470,Z3303⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3564,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),Z1905,Z2675⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,Z1375,(R u121 (R u107 Z2104 107) 121),Z2806⟩,⟨⟨(R Z789 u72 72),Z4059,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1516,Z2345,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z974,Z4162,Z974,Z974⟩,(R u65 Z1676 65),(R Z2511 u53 53),Z3320⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3616,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1186 u8 8),(R u70 Z1946 70),Z2691⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,(R (R (R u107 Z2220 107) u108 108) u123 123),Z2841⟩,⟨⟨Z840,Z4078,Z840,Z840⟩,Z1537,Z2385,(R Z3183 u58 58)⟩,⟨Z1009,(R Z1742 u66 66),(R Z2567 u58 58),Z3373⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3708,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z686,Z4018,Z686,Z686⟩,Z1460,Z2283,(R Z2883 u64 64)⟩,⟨⟨Z878,Z4100,Z878,Z878⟩,(R Z1583 u91 91),(R u107 Z2419 107),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z1071 6),(R Z1795 u67 67),(R Z2619 u59 59),Z3425⟩⟩⟩,⟨⟨⟨⟨Z187,Z3515,Z187,Z187⟩,(R u7 Z1120 7),Z1853,Z2657⟩,⟨⟨(R Z575 u108 108),Z3782,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1295 u58 58),Z2048,(R u117 Z2785 117)⟩,⟨⟨Z755,Z4044,Z755,Z755⟩,Z1494,(R u42 Z2330 42),(R u57 Z2926 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4144,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1639,(R Z2482 u108 108),Z3308⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3570,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2679⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,Z1389,(R u44 (R u42 Z2121 42) 44),Z2814⟩,⟨⟨(R u1 Z802 1),(R (R Z4063 u27 27) u91 91),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1520,Z2358,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z990,Z4166,Z990,Z990⟩,Z1687,(R u121 Z2523 121),Z3325⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3633,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,(R u70 Z1951 70),Z2695⟩,⟨⟨Z656,Z3878,Z656,Z656⟩,Z1420,(R u44 (R u42 Z2235 42) 44),(R u117 Z2846 117)⟩,⟨⟨Z852,Z4084,Z852,Z852⟩,Z1549,Z2398,Z3200⟩,⟨Z1035,Z1746,Z2583,Z3380⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3725,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1237 u27 27),(R u71 Z1999 71),Z2753⟩,⟨⟨(R u7 Z700 7),Z4024,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,Z2301,Z2890⟩,⟨⟨Z886,Z4106,Z886,Z886⟩,(R Z1609 u64 64),Z2424,Z3291⟩,⟨(R u6 Z1077 6),(R u44 Z1810 44),Z2639,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3522,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u117 Z1881 117),Z2661⟩,⟨⟨(R Z579 u108 108),Z3787,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1303,(R Z2060 u72 72),Z2790⟩,⟨⟨Z771,(R (R Z4048 u27 27) u91 91),Z771,Z771⟩,Z1500,(R u42 Z2334 42),(R u121 Z2942 121)⟩,⟨⟨Z951,Z4149,Z951,Z951⟩,(R u1 Z1650 1),(R Z2486 u108 108),Z3312⟩⟩,⟨⟨⟨Z368,Z3591,Z368,Z368⟩,Z1168,(R u6 Z1924 6),Z2683⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1393,(R u44 (R u42 Z2128 42) 44),(R Z2829 u53 53)⟩,⟨⟨(R u1 Z811 1),(R (R Z4069 u27 27) u91 91),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,Z2369,(R u57 Z3117 57)⟩,⟨Z994,(R u42 Z1707 42),(R u121 (R u117 Z2531 117) 121),Z3335⟩⟩,⟨⟨⟨Z433,Z3661,Z433,Z433⟩,Z1204,(R u7 Z1965 7),Z2699⟩,⟨⟨(R u70 Z668 70),Z3882,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R u44 (R u42 Z2239 42) 44),Z2857⟩,⟨⟨Z860,Z4089,Z860,Z860⟩,Z1563,Z2410,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u117 Z1043 117),Z1775,(R Z2591 u122 122),Z3386⟩⟩,⟨⟨⟨(R u107 Z513 107),Z3739,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1260 121),(R u71 Z2004 71),Z2767⟩,⟨⟨(R u71 Z717 71),Z4029,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2307,Z2897⟩,⟨⟨(R Z895 u66 66),Z4111,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1613 u64 64),Z2435,Z3295⟩,⟨(R u70 Z1093 70),Z1831,(R Z2644 u123 123),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3495,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1102 70),Z1844,Z2650⟩,⟨⟨Z555,Z3762,Z555,Z555⟩,Z1274,Z2025,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z727 71),Z4034,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R Z2323 u125 125),Z2907⟩,⟨⟨Z911,Z4136,Z911,Z911⟩,Z1626,(R u44 Z2448 44),Z3300⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3553,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u117 Z1892 117),Z2666⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u57 Z2081 57),Z2796⟩,⟨⟨Z781,Z4055,Z781,Z781⟩,Z1512,(R u42 Z2340 42),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z964,Z4155,Z964,Z964⟩,(R u65 Z1670 65),(R u57 Z2497 57),Z3317⟩⟩,⟨⟨⟨Z391,Z3613,Z391,Z391⟩,Z1178,(R u70 Z1940 70),Z2688⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1413,(R u107 Z2214 107),Z2838⟩,⟨⟨(R u65 Z830 65),(R (R Z4075 u27 27) u91 91),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1532,(R Z2380 u106 106),(R (R Z3180 u58 58) u64 64)⟩,⟨Z1002,Z1725,(R Z2562 u58 58),Z3352⟩⟩,⟨⟨⟨Z450,Z3689,Z450,Z450⟩,(R Z1215 u72 72),(R u7 Z1976 7),(R u117 Z2738 117)⟩,⟨⟨(R u70 Z677 70),Z4015,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1452,Z2276,Z2869⟩,⟨⟨Z873,Z4096,Z873,Z873⟩,Z1576,(R u107 Z2415 107),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u6 Z1063 6),Z1784,(R Z2615 u59 59),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1113 7),(R Z1850 u108 108),Z2654⟩,⟨⟨Z561,Z3776,Z561,Z561⟩,(R Z1292 u58 58),Z2038,(R u117 Z2782 117)⟩,⟨⟨Z735,Z4040,Z735,Z735⟩,Z1491,(R Z2327 u125 125),Z2911⟩,⟨⟨Z928,Z4140,Z928,Z928⟩,Z1636,Z2471,Z3304⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3566,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u6 Z1909 6),Z2676⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,Z1386,(R u121 (R u107 Z2106 107) 121),Z2811⟩,⟨⟨Z792,Z4060,Z792,Z792⟩,Z1517,(R u42 Z2346 42),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z977,Z4163,Z977,Z977⟩,(R u65 Z1679 65),(R u121 Z2516 121),Z3321⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3619,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1187 u8 8),(R u70 Z1947 70),Z2692⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u117 Z2843 117)⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,Z1538,Z2390,(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z1743 u66 66) u106 106),Z2570,Z3375⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3710,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,(R u57 Z1226 57),(R u71 Z1993 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4019,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,Z2289,(R Z2884 u64 64)⟩,⟨⟨Z880,Z4101,Z880,Z880⟩,(R Z1585 u91 91),(R u107 Z2420 107),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z1073 6),Z1799,Z2623,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3517,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),Z1857,Z2658⟩,⟨⟨(R Z576 u108 108),Z3783,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1297,Z2051,(R u117 Z2786 117)⟩,⟨⟨Z758,Z4045,Z758,Z758⟩,Z1496,Z2331,(R u57 Z2927 57)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4145,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1640,(R Z2483 u108 108),Z3309⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3581,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u6 Z1920 6),Z2680⟩,⟨⟨Z619,Z3837,Z619,Z619⟩,Z1390,(R u42 Z2122 42),Z2815⟩,⟨⟨(R u1 Z804 1),(R (R Z4064 u27 27) u91 91),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1522,Z2359,(R u57 Z3106 57)⟩,⟨⟨Z991,Z4167,Z991,Z991⟩,Z1693,(R u121 (R u117 Z2525 117) 121),Z3327⟩⟩,⟨⟨⟨Z417,Z3635,Z417,Z417⟩,Z1198,Z1952,Z2696⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u44 (R u42 Z2236 42) 44),(R u117 Z2847 117)⟩,⟨⟨Z854,Z4086,Z854,Z854⟩,Z1550,(R Z2404 u43 43),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u117 Z1037 117),(R (R Z1768 u3 3) u43 43),Z2586,Z3382⟩⟩,⟨⟨⟨Z501,Z3733,Z501,Z501⟩,(R u121 Z1249 121),(R u71 Z2000 71),Z2764⟩,⟨⟨(R u7 Z701 7),Z4025,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),Z2303,Z2891⟩,⟨⟨Z889,Z4107,Z889,Z889⟩,(R Z1610 u64 64),(R u107 Z2425 107),Z3292⟩,⟨(R u70 Z1086 70),Z1826,(R Z2641 u123 123),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3524,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u117 Z1884 117),Z2662⟩,⟨⟨Z580,Z3789,Z580,Z580⟩,Z1307,(R Z2061 u72 72),Z2791⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1502,(R u42 Z2335 42),(R u121 Z2943 121)⟩,⟨⟨Z952,Z4150,Z952,Z952⟩,(R u1 Z1653 1),(R Z2487 u108 108),Z3313⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1170,(R u6 Z1925 6),Z2684⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1394,(R u44 (R u42 Z2130 42) 44),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z821 65),(R (R Z4070 u27 27) u91 91),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2371,(R u57 Z3118 57)⟩,⟨Z998,(R u42 Z1710 42),(R u121 (R u117 Z2532 117) 121),Z3337⟩⟩,⟨⟨⟨(R u42 Z437 42),Z3663,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1207,(R u7 Z1967 7),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,(R u44 Z2241 44),Z2859⟩,⟨⟨Z863,Z4090,Z863,Z863⟩,Z1564,Z2411,(R Z3210 u122 122)⟩,⟨(R u117 Z1045 117),(R u107 Z1777 107),(R Z2592 u122 122),Z3388⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z3752,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u121 Z1261 121),Z2005,Z2768⟩,⟨⟨(R u71 Z720 71),Z4030,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),Z2311,Z2899⟩,⟨⟨(R Z897 u66 66),Z4112,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1617,(R u44 Z2436 44),Z3296⟩,⟨(R u70 Z1095 70),Z1832,(R Z2646 u123 123),Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3500,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1103 70),(R Z1846 u108 108),Z2651⟩,⟨⟨Z556,Z3763,Z556,Z556⟩,Z1275,Z2028,(R Z2778 u53 53)⟩,⟨⟨(R u71 Z729 71),Z4035,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2324,Z2908⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4137,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1630,(R Z2459 u64 64),Z3301⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3559,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u117 Z1895 117),Z2667⟩,⟨⟨(R Z602 u5 5),Z3826,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u57 Z2083 57),Z2797⟩,⟨⟨Z784,Z4056,Z784,Z784⟩,Z1513,(R u42 Z2341 42),Z3096⟩,⟨⟨Z966,Z4156,Z966,Z966⟩,(R u65 Z1673 65),(R u57 Z2502 57),Z3318⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3614,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R u70 Z1941 70),Z2689⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,(R (R (R u107 Z2217 107) u108 108) u123 123),Z2839⟩,⟨⟨(R u65 Z832 65),(R (R Z4076 u27 27) u91 91),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1533,(R Z2381 u106 106),(R (R Z3181 u58 58) u64 64)⟩,⟨Z1003,Z1731,(R Z2563 u58 58),Z3353⟩⟩,⟨⟨⟨Z453,Z3690,Z453,Z453⟩,Z1216,(R u7 Z1978 7),(R u117 Z2745 117)⟩,⟨⟨(R u70 Z679 70),Z4016,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1453,Z2278,(R Z2880 u64 64)⟩,⟨⟨Z875,Z4098,Z875,Z875⟩,(R Z1581 u91 91),Z2416,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u6 Z1067 6),(R u107 Z1786 107),(R Z2616 u59 59),Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3510,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1116 7),(R Z1851 u108 108),Z2655⟩,⟨⟨Z564,Z3778,Z564,Z564⟩,(R Z1293 u58 58),Z2042,(R u117 Z2783 117)⟩,⟨⟨Z739,Z4041,Z739,Z739⟩,Z1492,(R Z2328 u125 125),(R u57 Z2924 57)⟩,⟨⟨Z931,Z4141,Z931,Z931⟩,Z1637,Z2475,Z3306⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3568,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u6 Z1912 6),Z2677⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,Z1387,(R u121 Z2107 121),Z2812⟩,⟨⟨(R u1 Z795 1),Z4061,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,(R u42 Z2348 42),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z979,Z4164,Z979,Z979⟩,(R u65 Z1682 65),(R u121 (R u117 Z2519 117) 121),Z3323⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3623,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1191,(R u70 Z1949 70),Z2693⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R (R u107 Z2222 107) u123 123),(R u117 Z2844 117)⟩,⟨⟨Z847,Z4082,Z847,Z847⟩,Z1543,Z2392,Z3198⟩,⟨Z1032,(R (R Z1744 u66 66) u106 106),Z2579,Z3376⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3712,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u57 Z1234 57),(R u71 Z1994 71),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4020,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,Z2297,(R Z2885 u64 64)⟩,⟨⟨Z882,Z4104,Z882,Z882⟩,(R Z1586 u91 91),(R u107 Z2421 107),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u6 Z1074 6),Z1800,Z2626,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3519,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R (R Z1875 u5 5) u53 53),Z2659⟩,⟨⟨(R Z577 u108 108),Z3784,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1300,Z2054,(R u117 Z2787 117)⟩,⟨⟨(R Z760 u8 8),Z4046,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1497,Z2332,(R u57 Z2928 57)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4146,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u1 Z1644 1),(R Z2484 u108 108),Z3310⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3585,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u6 Z1921 6),Z2681⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,Z1391,(R u42 Z2124 42),Z2823⟩,⟨⟨(R u1 Z806 1),(R (R Z4065 u27 27) u91 91),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1523,Z2363,(R u57 Z3111 57)⟩,⟨Z992,(R u42 Z1701 42),(R u121 Z2528 121),Z3328⟩⟩,⟨⟨⟨Z421,Z3644,Z421,Z421⟩,Z1200,Z1958,Z2697⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u91 91),(R u44 (R u42 Z2237 42) 44),Z2849⟩,⟨⟨Z856,Z4087,Z856,Z856⟩,(R Z1555 u27 27),(R Z2407 u43 43),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u117 Z1039 117),(R (R Z1771 u3 3) u43 43),(R Z2588 u122 122),Z3384⟩⟩,⟨⟨⟨(R u107 Z504 107),Z3735,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1251 121),(R u71 Z2002 71),Z2765⟩,⟨⟨(R u7 Z706 7),Z4026,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),Z2304,Z2893⟩,⟨⟨(R Z892 u66 66),Z4109,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1611 u64 64),(R u107 Z2427 107),Z3293⟩,⟨(R u70 Z1089 70),Z1828,(R Z2642 u123 123),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3546,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),(R u117 Z1886 117),Z2663⟩,⟨⟨Z590,Z3810,Z590,Z590⟩,Z1312,(R u57 (R u42 Z2070 42) 57),Z2792⟩,⟨⟨Z775,Z4050,Z775,Z775⟩,Z1508,(R u42 Z2336 42),(R u121 Z2944 121)⟩,⟨⟨Z953,Z4151,Z953,Z953⟩,(R u1 Z1655 1),Z2488,Z3314⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3602,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1172,Z1926,Z2685⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,Z1395,(R u44 (R u42 Z2132 42) 44),(R u117 Z2834 117)⟩,⟨⟨(R u65 Z824 65),(R (R Z4071 u27 27) u91 91),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1529,(R Z2376 u106 106),(R u57 Z3124 57)⟩,⟨Z999,(R Z1716 u2 2),Z2541,Z3339⟩⟩,⟨⟨⟨(R u42 Z440 42),Z3665,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1210 u72 72),(R u7 Z1968 7),(R u117 Z2730 117)⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,(R u44 Z2242 44),Z2860⟩,⟨⟨(R Z866 u2 2),Z4093,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1569,Z2412,Z3211⟩,⟨(R u117 Z1048 117),Z1778,(R Z2593 u122 122),Z3390⟩⟩,⟨⟨⟨Z527,Z3754,Z527,Z527⟩,(R Z1263 u91 91),Z2011,Z2770⟩,⟨⟨(R u71 Z721 71),Z4031,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2313,Z2901⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,Z1620,Z2437,Z3297⟩,⟨(R u70 Z1097 70),Z1835,Z2647,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
