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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227913) (lf 286725) (lf 286725)) (node (lf 783718705347707014) (lf 131952670539816) (lf 783718705347707014) (lf 783718705347707014)) (lf 7121298999747529801888) (lf 13134568226422339960868)) (node (node (lf 1302663) (lf 3473729) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 136354475212896) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 128108474212521)) (node (node (lf 6789122479188201341064) (lf 3539325) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639449) (lf 8855446076609906966672) (lf 16175194287)) (node (node (lf 35736342749209) (lf 15301927012) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187757) (lf 139103053766813) (lf 1040443))) (node (node (node (lf 303109) (lf 3227927) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 105565599039546) (lf 97318121824421) (lf 97318121824421)) (lf 14161633475) (lf 1612345848116068390)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (lf 6241755205) (lf 15906463915)) (node (node (lf 102815008776339) (lf 12080021509) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023577) (lf 14899888278) (lf 62129856946225)) (node (node (lf 8265006124671624773776) (lf 12080783412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401697964) (lf 123710025195727) (lf 1153060608667254972))) (node (node (node (lf 40134926082057) (lf 3326247) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (lf 1026932878448541828) (lf 57731273498665)) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 5436465223) (lf 68726792429645)) (node (node (lf 10805813403) (lf 15435874309) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 6241869899) (lf 141303419347177)) (node (node (lf 55528357437477) (lf 15436226662) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 1843297) (lf 141304358969569))) (node (node (node (lf 1679505) (lf 3506485) (lf 1679505) (lf 1679505)) (node (lf 7315267629) (lf 15301640276) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 66527500509225)) (node (node (lf 10671562903) (lf 3539313) (lf 10671562903) (lf 10671562903)) (lf 103915996881045) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 2080595991) (lf 11275395112) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 999920078253801626) (lf 1859763)) (node (node (lf 8412526037914533249156) (lf 123155503644696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96716463925156082222497824) (lf 1153045214564843680) (lf 9482770506747171700928)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 102266661453876) (lf 1384489) (lf 1384489)) (lf 9445602264933327044768) (lf 130307766132933)) (node (node (lf 1695903) (lf 3162439) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 131956697071716) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 828750302635278472) (lf 3473791) (lf 828750302635278472) (lf 828750302635278472)) (lf 8120705081) (lf 14698569923) (lf 140203907735759)) (node (node (lf 53330676293657) (lf 16107233392) (lf 53330676293657) (lf 53330676293657)) (lf 103916399665309) (lf 1008927827197264028) (lf 8389501021))) (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 123157785346106) (lf 101716168335497) (lf 101716168335497)) (lf 55530505150531) (lf 131407277777095)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 14027432139) (lf 15235375275)) (node (node (lf 837756402579759250) (lf 12885426181) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 6510256201) (lf 62129722499121)) (node (node (lf 11476967587) (lf 12886089792) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 17114603743) (lf 141304358756543))) (node (node (node (lf 7379382255801213173892) (lf 3457321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 139650862661696) (lf 102815948431523) (lf 102815948431523)) (lf 56630151012419) (lf 66527500755017)) (node (node (lf 99516339626131) (lf 3457383) (lf 99516339626131) (lf 99516339626131)) (lf 12148170915) (lf 7449862223) (lf 16980517101)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 122610379350227) (lf 141303419347121)) (node (node (lf 95119098552483) (lf 16644186232) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866543) (lf 6510223393) (lf 141304358772929))) (node (node (node (lf 1417373) (lf 3424567) (lf 1417373) (lf 1417373)) (node (lf 11611234469) (lf 16912449620) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 18143619768341) (lf 3424633) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 62128917192777) (lf 1957999)) (node (node (lf 10805829787) (lf 12483354682) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 53332555817045) (lf 206716307046456)) (node (node (lf 56627600613411) (lf 136349643374616) (lf 56627600613411) (lf 56627600613411)) (lf 11806208974138999439392) (lf 15369789635) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 119858847760436) (lf 31339370061863) (lf 31339370061863)) (lf 5033746499) (lf 1062977070778040516)) (node (node (lf 139273) (lf 3359055) (lf 139273) (lf 139273)) (node (lf 11745452199) (lf 131956831289446) (lf 11745452199) (lf 11745452199)) (lf 13893198019) (lf 9150634525732254580904)) (node (node (lf 50029859659795) (lf 1106053) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542185) (lf 51132995510293) (lf 16040911023)) (node (node (lf 106113677910169) (lf 16912539772) (lf 106113677910169) (lf 106113677910169)) (lf 106115557138605) (lf 1826911) (lf 141304224653501))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 128104447385737) (lf 136351925076026) (lf 128104447385737) (lf 128104447385737)) (lf 97926090784102505085681668) (lf 1071984270166999206)) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (lf 106114751783081) (lf 14027432133) (lf 130857723052202)) (node (node (lf 981886983952621714) (lf 688133) (lf 981886983952621714) (lf 981886983952621714)) (lf 136902151184553) (lf 5704851481) (lf 13577312605488242360368)) (node (node (lf 12013854883) (lf 1187924) (lf 12013854883) (lf 12013854883)) (lf 4362592303) (lf 14967070927) (lf 140754602934462))) (node (node (node (lf 630801) (lf 3309867) (lf 630801) (lf 630801)) (node (lf 11745452195) (lf 125357748158536) (lf 11745452195) (lf 11745452195)) (lf 13893181639) (lf 62129454227529)) (node (node (lf 810733705035423876) (lf 3342701) (lf 810733705035423876) (lf 810733705035423876)) (lf 837768498751226002) (lf 14966989007) (lf 15906676941)) (node (node (lf 14832345237) (lf 17046683653) (lf 14832345237) (lf 14832345237)) (lf 105015911276715) (lf 121510733439131) (lf 141303419117745)) (node (node (lf 125905692565667) (lf 17046839422) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287689374) (lf 141302345490641) (lf 141304224686305))) (node (node (node (lf 253969) (lf 3178813) (lf 253969) (lf 253969)) (node (lf 12685025453) (lf 126458467762266) (lf 12685025453) (lf 12685025453)) (lf 128106595147913) (lf 136904835915977)) (node (node (lf 2214797333) (lf 3539321) (lf 2214797333) (lf 2214797333)) (lf 170428463513638) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 10671579287) (lf 13422878792) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 68725987057749) (lf 17181909176)) (node (node (lf 56628003266595) (lf 102265856147496) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744825) (lf 15504007331) (lf 3227907)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347790445215167578120) (lf 131953475846196) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15235326147) (lf 1062977070777794724)) (node (node (lf 1187977) (lf 3342673) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 136355548954736) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 16040960203)) (node (node (lf 120407194837147) (lf 10200743941) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 14161600663) (lf 140203773452463)) (node (node (lf 123708011454621) (lf 10201735192) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 69825498701903) (lf 140754468831420))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 12885590080) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840344261) (lf 1908841)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 15906480325) (lf 68727060930661)) (node (node (lf 4093911069) (lf 15033171973) (lf 4093911069) (lf 4093911069)) (lf 1116998273120764072) (lf 8120967193) (lf 141303419363561)) (node (node (lf 55528088969251) (lf 15033573472) (lf 55528088969251) (lf 55528088969251)) (lf 8523341883) (lf 140202699612319) (lf 141304359002353))) (node (node (node (lf 630829) (lf 3375413) (lf 630829) (lf 630829)) (node (lf 3288703019) (lf 138551887888456) (lf 3288703019) (lf 3288703019)) (lf 127007486173379) (lf 57731139051561)) (node (node (lf 2080563219) (lf 3408241) (lf 2080563219) (lf 2080563219)) (lf 1387139475112755220) (lf 16040714443) (lf 139104396091621)) (node (node (lf 2214846491) (lf 1187975) (lf 2214846491) (lf 2214846491)) (lf 855787295844221098) (lf 120410684874907) (lf 9445818464107209818288)) (node (node (lf 125906229469349) (lf 105563317338136) (lf 125906229469349) (lf 125906229469349)) (lf 35738356260913) (lf 1153045214564942032) (lf 141303956250817))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 139652607492186) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 132506789388489)) (node (node (lf 88520954929289) (lf 3391869) (lf 88520954929289) (lf 88520954929289)) (lf 170428463366166) (lf 132506252353741) (lf 13503584176538181550126)) (node (node (lf 14966579351) (lf 14630838362) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 123709890977997) (lf 1040509)) (node (node (lf 96218610196643) (lf 119858042454056) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728433) (lf 59930162274341) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3178765) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 136350717116456) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595545776) (lf 130307766132963)) (node (node (lf 1433735) (lf 3522881) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 138553498501216) (lf 4228243495) (lf 4228243495)) (lf 50033081278531) (lf 136905372803273)) (node (node (lf 720660063086346376) (lf 3359103) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120639541) (lf 1794259) (lf 140203907735783)) (node (node (lf 53330676293663) (lf 15435874311) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187741) (lf 139103322218701) (lf 745531))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 109963645616186) (lf 101716168335525) (lf 101716168335525)) (lf 15235375299) (lf 13208364209916567142438)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 139654889193596) (lf 62126769446959) (lf 62126769446959)) (lf 7315497029) (lf 16040878283)) (node (node (lf 120407194820755) (lf 12080685108) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703145) (lf 14094483606) (lf 62129856913457)) (node (node (lf 2617548835) (lf 12482723857) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697948) (lf 140202833862875) (lf 2089087))) (node (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1342097980676988962) (lf 131954281152576) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1026932878649892996) (lf 66528037642343)) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855301943827497320592) (lf 6376005711) (lf 68726792429613)) (node (node (lf 10537361557) (lf 15436128358) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 6241869851) (lf 132507057856721)) (node (node (lf 55528894308389) (lf 16107044881) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 53332689952801) (lf 141304358969537))) (node (node (node (lf 1286277) (lf 3522869) (lf 1286277) (lf 1286277)) (node (lf 4094009381) (lf 15435874388) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 132506789404901)) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (lf 846777897163571364) (lf 1712209) (lf 139104127590605)) (node (node (lf 4228112407) (lf 12080021511) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 990912328639266970) (lf 1728691)) (node (node (lf 8412526040113556504708) (lf 125354526933016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238779568176) (lf 1153045214430625952) (lf 9482770506746634698944)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 105565196386356) (lf 26940786663461) (lf 26940786663461)) (lf 9445602263833815416992) (lf 130307766132901)) (node (node (lf 1695919) (lf 3211591) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (lf 13758980291) (lf 9150666052579048063176)) (node (node (lf 828750302635262088) (lf 3539327) (lf 828750302635262088) (lf 828750302635262088)) (lf 3825541145) (lf 14698569875) (lf 140203907735727)) (node (node (lf 87046200935750735069642768) (lf 16643981319) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021045) (lf 1135030266232520860) (lf 8389369917))) (node (node (node (lf 1613957) (lf 3277083) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 125356808634426) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 131407277777063)) (node (node (lf 10403094675) (lf 3408225) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 13758980293) (lf 130857723248842)) (node (node (lf 981871590655615122) (lf 12885991488) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 8120967253) (lf 13577312605488510992464)) (node (node (lf 12013838499) (lf 13422362641) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 15101321375) (lf 140203773386943))) (node (node (node (lf 7379454313395251101828) (lf 3522857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234467) (lf 13422461000) (lf 11611234467) (lf 11611234467)) (lf 12027628456416746422278) (lf 66527500754985)) (node (node (lf 99516339658901) (lf 3539303) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 100949364644900102929465414) (lf 16175177933)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 103916399648939) (lf 122610379350219) (lf 132507057660081)) (node (node (lf 99517145063587) (lf 16912449553) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 12986944728738600452128) (lf 141304224751857))) (node (node (node (lf 1679517) (lf 3473719) (lf 1679517) (lf 1679517)) (node (lf 12684992683) (lf 17046683732) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 136905372803303)) (node (node (lf 2214797335) (lf 3449251) (lf 2214797335) (lf 2214797335)) (lf 846777897163456660) (lf 101553310987325458780586000) (lf 69826572574823)) (node (node (lf 10805829783) (lf 12885426183) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 68725987057755) (lf 141303956185273)) (node (node (lf 3154452519) (lf 138548666662936) (lf 3154452519) (lf 3154452519)) (lf 106115691421881) (lf 15369789603) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 123157382692916) (lf 57727649128487) (lf 57727649128487)) (lf 13356277955) (lf 1062977070778040484)) (node (node (lf 270353) (lf 3178833) (lf 270353) (lf 270353)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 14698537163) (lf 9150666052579047833768)) (node (node (lf 10404224882845128286226) (lf 1187845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953542169) (lf 1531274456545656852) (lf 17114718415)) (node (node (lf 123705863954585) (lf 17046683655) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 53332690034767) (lf 141304224522429))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 138550948364346) (lf 101716705222793) (lf 101716705222793)) (lf 112713432342723) (lf 8781695141208057757862)) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 14832771277) (lf 129757540335786)) (node (node (lf 1286173) (lf 1089620) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 8120868889) (lf 13577312604388730732592)) (node (node (lf 12013887651) (lf 14630469649) (lf 12013887651) (lf 12013887651)) (lf 4362592287) (lf 17114587355) (lf 1153061708313116862))) (node (node (node (lf 368645) (lf 3178801) (lf 368645) (lf 368645)) (node (lf 12550791339) (lf 126457259802696) (lf 12550791339) (lf 12550791339)) (lf 127007486189767) (lf 62129454227497)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 16040730831) (lf 15906676909)) (node (node (lf 14832607389) (lf 17046741118) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 121510733373595) (lf 9445818464107210014928)) (node (node (lf 125906229436579) (lf 92369177608216) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287591070) (lf 123710025113761) (lf 141304224686273))) (node (node (node (lf 385041) (lf 3195197) (lf 385041) (lf 385041)) (node (lf 15906250925) (lf 131956025983066) (lf 15906250925) (lf 15906250925)) (lf 128107132035269) (lf 136904835915945)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 170428463513622) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 12819095707) (lf 688135) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 68725718556749) (lf 16712007864)) (node (node (lf 6912532515) (lf 105564391079976) (lf 6912532515) (lf 6912532515)) (lf 141300197744817) (lf 1859779) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3358995) (lf 1089541) (lf 1089541)) (node (lf 89464347826474012186542088) (lf 136351522422836) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13624729795) (lf 1892455)) (node (node (lf 1319057) (lf 3375445) (lf 1319057) (lf 1319057)) (node (lf 16040583343) (lf 138554572243056) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 16040960171)) (node (node (lf 102814874558611) (lf 10201636888) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 14966907031) (lf 9372026984762097385646)) (node (node (lf 123708011454617) (lf 11274616849) (lf 123708011454617) (lf 123708011454617)) (lf 139100905971885) (lf 69825498701855) (lf 140754468700348))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 119859653066816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 918844288368394372) (lf 62129454243941)) (node (node (lf 29139004465171) (lf 3424613) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607917) (lf 15906611405) (lf 62129722662989)) (node (node (lf 4093878293) (lf 15033475168) (lf 4093878293) (lf 4093878293)) (lf 1116998273120764056) (lf 8120770585) (lf 132507192074449)) (node (node (lf 55528357404707) (lf 15301640209) (lf 55528357404707) (lf 55528357404707)) (lf 8523341871) (lf 17114587343) (lf 141304359002337))) (node (node (node (lf 9887797121271134814212) (lf 3391797) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 139651399532616) (lf 3020251173) (lf 3020251173)) (lf 15503777987) (lf 66528037642313)) (node (node (lf 10256524826167014998022) (lf 3441009) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447603) (lf 14966972615) (lf 132507057823949)) (node (node (lf 2214846487) (lf 10200743943) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 999920078253867210) (lf 9445818464106941382832)) (node (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (lf 35738356260897) (lf 1013431976714698912) (lf 141303956119745))) (node (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 125359358771296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044945627757707400) (lf 132506789388457)) (node (node (lf 101715631349911) (lf 3416479) (lf 101715631349911) (lf 101715631349911)) (lf 1515577) (lf 132506252353737) (lf 16175194343)) (node (node (lf 14966841503) (lf 15033171975) (lf 14966841503) (lf 14966841503)) (lf 95509714830349899919622172) (lf 139103322218715) (lf 1024091)) (node (node (lf 127004935774371) (lf 123156577386536) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728417) (lf 1603340847951945796) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035923583082487942) (lf 138549740404776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595545760) (lf 128108474425541)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 139653010145376) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 828750302635278484) (lf 3383707) (lf 828750302635278484) (lf 828750302635278484)) (lf 4362543145) (lf 1728707) (lf 132507192058063)) (node (node (lf 35736342732825) (lf 15436144742) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 139103322218653) (lf 1702429936700833850))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 101716705222823) (lf 12482936890) (lf 101716705222823) (lf 101716705222823)) (lf 8338874188302428700867) (lf 131407277777123)) (node (node (lf 1812111379) (lf 3277149) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 7315628109) (lf 16040878251)) (node (node (lf 120409073901723) (lf 12482723845) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 14899789974) (lf 62129856716849)) (node (node (lf 2885984291) (lf 12483436602) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 123710025195679) (lf 1720444884026638398))) (node (node (node (lf 110512261243017) (lf 3408169) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 62129454243913)) (node (node (lf 86321931657363) (lf 3408231) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827363070096) (lf 7449747535) (lf 13429788193594314162220)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 105016045559987) (lf 6376087579) (lf 132507057856689)) (node (node (lf 55528894341157) (lf 16107315312) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 6510321745) (lf 141304358904033))) (node (node (node (lf 1417349) (lf 3359031) (lf 1417349) (lf 1417349)) (node (lf 7315365933) (lf 16107044948) (lf 7315365933) (lf 7315365933)) (lf 5436416069) (lf 136904835916005)) (node (node (lf 711652314142883974) (lf 3375481) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163571348) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 6375596055) (lf 12080701492) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 999919527894007962) (lf 15168323762)) (node (node (lf 8412526040113757855876) (lf 126454038577176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208975238779568160) (lf 15504023779) (lf 9482770504547611443392)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (lf 1597507) (lf 128108474179749)) (node (node (lf 927837191354318982) (lf 3227975) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (lf 14698520779) (lf 9150666052579048063144)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 6241820693) (lf 17114718439)) (node (node (lf 106113677910173) (lf 16644104312) (lf 106113677910173) (lf 106113677910173)) (lf 139100906021037) (lf 1135028616763637916) (lf 1711436585126035516))) (node (node (node (lf 1105927) (lf 3490077) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 126456320278586) (lf 101716168319113) (lf 101716168319113)) (lf 55531042054213) (lf 128108608413863)) (node (node (lf 14161191059) (lf 3440993) (lf 14161191059) (lf 14161191059)) (lf 91882494582086001678942224) (lf 14832738507) (lf 130857723248810)) (node (node (lf 981886983952629915) (lf 13422362629) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280857) (lf 6510256153) (lf 13577312605488510992432)) (node (node (lf 15235063971) (lf 13422960712) (lf 15235063971) (lf 15235063971)) (lf 4362592315) (lf 140202833862863) (lf 140754603065566))) (node (node (node (lf 237585) (lf 3162411) (lf 237585) (lf 237585)) (node (lf 12550774955) (lf 119860189937736) (lf 12550774955) (lf 12550774955)) (lf 13490512067) (lf 57731273269289)) (node (node (lf 702645114753925252) (lf 3178861) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824099) (lf 14027448523) (lf 16175177901)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 122610379350171) (lf 141303419314385)) (node (node (lf 125905424130211) (lf 16912621692) (lf 125905424130211) (lf 125905424130211)) (lf 864796144299262110) (lf 141302345490653) (lf 141304224751841))) (node (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (node (lf 15906218155) (lf 123159932829786) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 132506789404873)) (node (node (lf 1677910025) (lf 3473785) (lf 1677910025) (lf 1677910025)) (lf 4228177943) (lf 114912858317001) (lf 62129856897103)) (node (node (lf 12819112095) (lf 12886007872) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 53332555816989) (lf 17181909224)) (node (node (lf 56628003282983) (lf 139648178307096) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421873) (lf 1892579) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 125356405981236) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 1044961022799544484)) (node (node (lf 401425) (lf 3211601) (lf 401425) (lf 401425)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 14698504387) (lf 9150666052578913616040)) (node (node (lf 10404368998033204142098) (lf 1089553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023605) (lf 14967005383) (lf 17114718383)) (node (node (lf 106113677893785) (lf 17046757502) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 69825498701915) (lf 139104127525053))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 139650460008506) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 1044962122311188646)) (node (node (lf 14161240211) (lf 3539297) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 15906513101) (lf 130857051963562)) (node (node (lf 1946378261) (lf 14630469637) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 8120967241) (lf 141303419363565)) (node (node (lf 8338730055520019054755) (lf 14630920282) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523358271) (lf 14967070879) (lf 140203706269886))) (node (node (node (lf 368669) (lf 3244337) (lf 368669) (lf 368669)) (node (lf 12550758563) (lf 131954818023496) (lf 12550758563) (lf 12550758563)) (lf 15503794375) (lf 66527500738633)) (node (node (lf 1677910035) (lf 3342703) (lf 1677910035) (lf 1677910035)) (lf 1387141674337476644) (lf 13893198023) (lf 16980484301)) (node (node (lf 8117414157133615939732) (lf 1187847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 122610245066955) (lf 9445818464107210014896)) (node (node (lf 99517413531813) (lf 98966247473176) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 141302345490593) (lf 141304224555201))) (node (node (node (lf 647185) (lf 3309885) (lf 647185) (lf 647185)) (node (lf 12684992677) (lf 136354072559706) (lf 12684992677) (lf 12684992677)) (lf 1044949476249747652) (lf 128108608430249)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (lf 170428060712982) (lf 123709085556937) (lf 69826438291535)) (node (node (lf 14966579355) (lf 1106004) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 68725718556701) (lf 140754200363192)) (node (node (lf 6912598055) (lf 109962437656616) (lf 6912598055) (lf 6912598055)) (lf 141300197744801) (lf 1859747) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 3391763) (lf 73733) (lf 73733)) (node (lf 89464347826477860678582280) (lf 138550545711156) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14161600707) (lf 1612349146718330950)) (node (node (lf 1450129) (lf 3391829) (lf 1450129) (lf 1450129)) (node (lf 8781505959783715651750) (lf 139654083887216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 15906660555)) (node (node (lf 120407060603027) (lf 11274616837) (lf 120407060603027) (lf 120407060603027)) (lf 35737953443865) (lf 14899888326) (lf 1974385)) (node (node (lf 7084274890716363292816) (lf 11275477032) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971869) (lf 12913153249393756454942) (lf 1153060608667254972))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 66527500755045)) (node (node (lf 46732801122323) (lf 3457381) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 8707854109071898132676) (lf 62129722662957)) (node (node (lf 6241361941) (lf 15301640197) (lf 6241361941) (lf 6241361941)) (lf 1116994424494424216) (lf 1794139) (lf 132507192074417)) (node (node (lf 55528894275619) (lf 15302008932) (lf 55528894275619) (lf 55528894275619)) (lf 96114251527134608856825886) (lf 17114587295) (lf 141304359002305))) (node (node (node (lf 1286289) (lf 3424565) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 14630469716) (lf 3288703013) (lf 3288703013)) (lf 15503843527) (lf 66528037642281)) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995733) (lf 16040714439) (lf 132507057823917)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 8191345281055680184474) (lf 9445818463007429755056)) (node (node (lf 6641602578041397330052) (lf 10201235480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356162593) (lf 1153045214564941984) (lf 141303419248833))) (node (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 126458870415456) (lf 1433647) (lf 1433647)) (lf 1044949476249747592) (lf 136904835899593)) (node (node (lf 101715094462601) (lf 3441021) (lf 101715094462601) (lf 101715094462601)) (lf 4362543157) (lf 8265082710607389065360) (lf 17114734831)) (node (node (lf 8191210140627843104918) (lf 15033491552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714816837451367415836) (lf 123709890977949) (lf 1024059)) (node (node (lf 127005338443943) (lf 125355600674856) (lf 127005338443943) (lf 127005338443943)) (lf 141300197695665) (lf 1603340847951945764) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 139649252048936) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595480224) (lf 128108474425509)) (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 126459138850916) (lf 7449600047) (lf 7449600047)) (lf 13893214411) (lf 132506789159081)) (node (node (lf 828746454143238280) (lf 3441023) (lf 828746454143238280) (lf 828746454143238280)) (lf 4362543129) (lf 1728659) (lf 132507192058031)) (node (node (lf 53330676293661) (lf 16107044871) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 1135030266232520908) (lf 2072701))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 119859250413626) (lf 97318121824393) (lf 97318121824393)) (lf 1613893) (lf 128108608643271)) (node (node (lf 1234000593027235859) (lf 3318163) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 62126769446957) (lf 100344827939109294114947140) (lf 16040681643)) (node (node (lf 120409073868947) (lf 12483338298) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 122059885166742) (lf 62129722695729)) (node (node (lf 11208532131) (lf 12885426193) (lf 11208532131) (lf 11208532131)) (lf 9298010295745849426076) (lf 15101321423) (lf 141304358887647))) (node (node (node (lf 6198790635083801870468) (lf 3424553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745468587) (lf 138551351017536) (lf 11745468587) (lf 11745468587)) (lf 56630151028807) (lf 62129454243881)) (node (node (lf 99516071190675) (lf 3424615) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 7449731143) (lf 16175177957)) (node (node (lf 14832345243) (lf 16107217008) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 12765570287955624935450) (lf 141303419347153)) (node (node (lf 88253503491431971867082756) (lf 16643981329) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 6510321697) (lf 141304358904001))) (node (node (node (lf 1679493) (lf 3408183) (lf 1679493) (lf 1679493)) (node (lf 11879686315) (lf 16643981396) (lf 11879686315) (lf 11879686315)) (lf 5436416009) (lf 128108608659657)) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 62128917192781) (lf 9298240007367613317292)) (node (node (lf 86441664369572614550798358) (lf 12482723847) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738222026797) (lf 1810525) (lf 2039929)) (node (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (lf 11806208975238511067168) (lf 1876195) (lf 9482761497348356702400)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 12080283700) (lf 57727112241189) (lf 57727112241189)) (lf 4765294659) (lf 130307497435301)) (node (node (lf 1187857) (lf 3440973) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 139653278580836) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 8855486620552901755048)) (node (node (lf 50029725442067) (lf 1089543) (lf 50029725442067) (lf 50029725442067)) (lf 8120639513) (lf 5704818709) (lf 16040911055)) (node (node (lf 123705863954589) (lf 16912449543) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 1135030266232406172) (lf 141304224653533))) (node (node (node (lf 73735) (lf 3490079) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 131953878499386) (lf 128105521160357) (lf 128105521160357)) (lf 55531042086981) (lf 1071984270166999238)) (node (node (lf 10403111059) (lf 3473761) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 15906480331) (lf 1071986468854513834)) (node (node (lf 981886983818403986) (lf 13422862408) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288604825) (lf 8120868937) (lf 111225344864161882050265136)) (node (node (lf 11476983971) (lf 688145) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 140202833862815) (lf 140754603065534))) (node (node (node (lf 368657) (lf 3244331) (lf 368657) (lf 368657)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 66528037642341)) (node (node (lf 810733704834072708) (lf 3309933) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824083) (lf 14027448519) (lf 16980484325)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 121510733439179) (lf 141303419314353)) (node (node (lf 99517413499043) (lf 17046683665) (lf 99517413499043) (lf 99517413499043)) (lf 1144019871287689390) (lf 123710025212065) (lf 141304224751809))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (lf 128107132035271) (lf 132506789404841)) (node (node (lf 3825410071) (lf 3506553) (lf 3825410071) (lf 3825410071)) (lf 1396149973103722518) (lf 123709085573321) (lf 62129856897071)) (node (node (lf 14966595743) (lf 13422362631) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 68725718605909) (lf 140754200363192)) (node (node (lf 6912548903) (lf 98967321215016) (lf 6912548903) (lf 6912548903)) (lf 141300197744829) (lf 15504007363) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 126455917625396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161584323) (lf 1062975421309026468)) (node (node (lf 663569) (lf 3244369) (lf 663569) (lf 663569)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 16040960227)) (node (node (lf 102815008792731) (lf 1187973) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 14967005335) (lf 140203773452495)) (node (node (lf 123705863938201) (lf 10200743953) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472877) (lf 53332690034719) (lf 140754468831452))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 109964048269376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 1071983720075411622)) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 14832738501) (lf 1941613)) (node (node (lf 2214830101) (lf 14630821978) (lf 2214830101) (lf 2214830101)) (lf 864792845361676440) (lf 6510157849) (lf 132507192107217)) (node (node (lf 1351717) (lf 15033171985) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 140202699612367) (lf 141304359002361))) (node (node (node (lf 630813) (lf 3260721) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893165251) (lf 66527500738601)) (node (node (lf 2080579607) (lf 3375473) (lf 2080579607) (lf 2080579607)) (lf 1387141674337476628) (lf 14966972619) (lf 16980484269)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 122610245001371) (lf 8892402629997261095088)) (node (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 141302345474257) (lf 141303956250849))) (node (node (node (lf 647215) (lf 3277119) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 138553095848026) (lf 15906218149) (lf 15906218149)) (lf 936859236700815496) (lf 136905372803301)) (node (node (lf 101715094462613) (lf 3342715) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973103722518) (lf 132505178579145) (lf 13503584177088541343790)) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 105180088500219139439820828) (lf 140754200363192)) (node (node (lf 88859811084653856798556166) (lf 11274977320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728441) (lf 1876069) (lf 3449251)))) (node (node (node (node (lf 172037) (lf 3227925) (lf 172037) (lf 172037)) (node (lf 89464347826477860678565896) (lf 139650057355316) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15235342531) (lf 1612349146718330918)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 15906660523)) (node (node (lf 120409073885339) (lf 11275378728) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 122059885166742) (lf 62129856946257)) (node (node (lf 8264866511433774596240) (lf 12080021521) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084401006900703232156) (lf 15101321435) (lf 139104060407996))) (node (node (node (lf 1122313) (lf 3309863) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026930679425286276) (lf 57731273498697)) (node (node (lf 46732801155093) (lf 3506533) (lf 46732801155093) (lf 46732801155093)) (lf 7084346957107568115856) (lf 1695823) (lf 68727060930605)) (node (node (lf 85837127663781805736280084) (lf 15301910628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998273120665752) (lf 6376104027) (lf 141303419363505)) (node (node (lf 29140078370853) (lf 15435874321) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 9371954918371161129118) (lf 141304358969585))) (node (node (node (lf 1417361) (lf 3473717) (lf 1417361) (lf 1417361)) (node (lf 4094042157) (lf 15033172052) (lf 4094042157) (lf 4094042157)) (lf 8486430125394151096454) (lf 62129453998121)) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (lf 103916265447573) (lf 16040845519) (lf 139104396091597)) (node (node (lf 6375612447) (lf 11274616839) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 999920078253867162) (lf 1859795)) (node (node (lf 8412490009117514285188) (lf 119856968712216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 9445746397716005126304) (lf 9482770506747171700960))) (node (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (lf 1044949476249731208) (lf 136904835899561)) (node (node (lf 88520954912905) (lf 3473789) (lf 88520954912905) (lf 88520954912905)) (lf 3825639465) (lf 8855378520966094717072) (lf 16175194319)) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 139103053766861) (lf 1040475)) (node (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 141300197630113) (lf 1603338648727093284) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c2b28a6d0efe2a143bd8a830dd21a6c57086fd0e1a0f2c53f8a7d06b60b1c3cc8a130f7a1edc51e8a8105fa190c55688e50ffe230c30e8b03888a147257fcaff0f3e1a6c3da4aff86a22bce3cf869f0ec92b8e572827d04a609541268ae314da1dfc3bd8a8515062bfc5818af3160a1ea43cd4b0584fa093412a825315c629b43bd8a8315ca1dfc5428aff16061aac3648a7f0d9e29ec35b89b912fa24ec1ad87af058e0b3c3de87b71426006451e8a8105fa193c55588e70fea22e42fd8427084a136c2de808c96071a6c3d3879895ff1d8434f87990f520d6a579c6ab0f1e1ebc1a8876495c726e44be893b0ac62bec542877915062b8c2c0806e95cb09f41298255137225f449d834f15ca2a145798a830ef629b43f4856515f716e42db808c95e72b94542827d068e0d3c1a5825304aa0e141c58a3d14262bcc57f8a7f160229f457d87b70eca1a943d74b018bda1d9257fc7b915fb1bf43d74afb95020c541b186430ed2239c3fa885b05ae02e44dc897d12761d943528ad90f6a02dc0bc8af98b760232579c97d12762ac2578c6890ed92bbe30b86110cfe0772576c6390ed92b5600281c515a92b9613e834f04aa09344dc897d12761de43bf8a8314da0e3c0378ae38afe158c3f4c50b0a12006213ec9b9127609f43f4875f0ec20d7c5718ae5150a1de43bf8a8314da0e3c1c6856315d715fc0374ae595c609f43f4876106be0d843af89b912fa24ec1e583c915c202343588ae715061dec53685b70ac92b8e13e87e90ec20d7c1b089b912fa24ec40d8a8507960f24046848709262b8a3f4c27d137225f449d87e9150a2bac57086b515ca0d7c1ae82cd059e2bc400c4ae592fa26e43f48a8515d62b8435a86ad04fa24ec5738ae515061dec5368493011a0f2456f836095d71fa4542827d137225f449d83cb06ba0d843b182cd059e006457286b315ce2a0c3bd8a6d0b721592573c38f15952b964dc893b092a122c571ca6d0ef62a0c1c7838d00dd1fa613e89b912fa24ec3bc877f150629b43f4849510360d7c56fc2cd059e006240dc77915060e3c57247e98d662b2c1c7858106be1d8c2b1427d937225f449d87e9028a09f4092812715b220145708a850ef22b945418acb15c5201635686b504f212bc037427d8fd205144dc893b14da09f43bd8ade8fd326e44be893b0fd2049c05782cf016a046c0908a6d06b21dfc3bd8a8515060f24565808d15c6135426b85268fd326e44be893b15b21fa4092811f100a0064166835915d61ab435a8acb09262a0c046877915dd1fa65768a81127625f456c8a6d0efe1dec5428a830fd20064166835907562bac1e186ad147a1adc36486cf061229fc53d864f1556239447387ff0fea219445c82f115ce17f23f4caf30256051c0998a6d0ef62a0c5768a81127625f456c810d0fd20d645758af10d691fa620689b712f624e43b182c70f3e284c35b86c90d9e0c0c53f8a7b0c9e2aac47288e70ffe1fd440d88b90bfa17ec0de81c514be10bc216805b149e200c3f587e9000a02f405380d315ef11342914af394da1dec541877f150a24ec4be89b9022e0f2c0ba817115960d645718763059a006420d852695db24ec4be8ad915ee0b341a98019100a29b4579877f0ef605d45428aed150520164dc897d1276049408f8adb092a2b2c35a8a830ef2201257bc93b12fa2b644dc835902e62bac35686b5095e2bc400c8af3023e124c037808d04ee2bd614b81b495e729b4095877f0ef6051c5428a830f6e1e6a578c9b912fa12542488a6d011a1dfc577c3c915092bae0b989b912fa24ec14d808d0e2613645428ae30ef21dfc5418a6d023e2b2a13eca6d0ef62a0c3bf8a8515c626e44be893b06c60d240a2834d070a0e341c58a3d00de284c24584ad090e09f40908175003217d435686e90dfa1c3453f8a7d15d62a04576c7b70f612bae18a864315d31da447288e70ffe1fd4461885b0c3e0b54573c1e7036e06d213eca6d0ef62a0c3bf8a85137225f404687150d5a179c2f6879714f61ee43db8a7f154a2a0418a8aab11ca239c47487ff0fea1fdc43288c310b621fc16a82d70386071413e89fa95cb26e449d87790efe2a0c536838d091a01ba571c9b912fa24ec35986b10be617d400c8127024229b43bf880595c22a1213ec93b137229b43bd8a8315961dfc542897d04fa20143588ae18e2a1c4c0464805893226e44be89b71272121c0468715053a0a7c1f183e914be0ecc09b80bf00b6062c40288f5106509f624c89b912fa26dc4bd893903ce2b84243808d04fa07f453e861f05e21bb41d98a5f00f20304408c8110fdf016c3f7880495c31acc35885ed0dd2187c53e4adf95962a0a56ec7e900092b6e2f984950d652b662f985f500312b5e0028ad580b61fa4479880295a70bc4568c8e5159f24144324acd8c9e17f2565c6d70daa01ba564c4930b6e156a563c2c706fe0d6a562c4550a392b0e2478424958307cc0fa8abf800a01e43f688f510212af6408807895771fdc47e4ab99502297c4dc897d0a5e14cc52789e101be148c29084510b6616f4536808d04a62ade3c18a28956b106420a86aa956711f423d84b10a012ac6282850700312abe0fd8634955b190c3b44aab8c9e1da2554ca630c862992553c3030612282a552caa515162a4c31d8a98954b2a94543864315112a9631e864f1521) (ReplayFast.packedGroup 6 0xb6442d88bd10bd2f164a482ed01de24640698bc51262303449648bd8fea1fe442288bd181617fc4a2893d0cca19fc4a08bcb123930366068529129a24e43bc87c112a10bb64a482ed0ee52e2e2f6862e85db25245aa892901de2464010801f003a0cb419a8921123a0b6442d87f5108a21f417689510ef20ed44a68b8b0f96079c0f7894512820aa42f68635043e197c22a892c98330bec3b84c1785f61dca5f3cbe71259305637e8b22982713ec37d87529777008400e863917752f8647d884485db008400e87bf128a0aa410a82ed0f6e2f841f14c11920a22da5ddcbbb04352f2e010801d0c8e0aa410f4bc5978a2f2a607cb35116d303619687710f9a24e45f3c52912612f2e31c867d17962f9a605c6390cee302a5e5cbcb1279302e600893c90ef2054469887690e723d44394c098d921e5a603c5e70ec92f861ba894c979f0c8c5c04bcd8ffa23c25e4c25515621d9240cc2c706fe0b8a3f9c0790fe620625e0c7610d592ece0938564971f140c5f04b538826117a077c0ef17812d361c5879e81df03bc0698b5312522d545a6885b179e1fd44228bb296a7034c5c78941179a24b407780e7004200741eb8bc90eda2d4c31c86890cfa247449e82ed04362f2e5fb8c0096a71dc43b6868916a60cda5e4cbcb17922542602c12706c12f263bc8bc912991b6e36d806e98070e543cd484b8ffa212a423c8eb108d2f5e2cc87a4971f2f344968bd708aa2544291877f0a0624d25a9cbc3123a008400e81ef05e221943ff884304362f9c3238b8f0eda25144a887cb16a5300601180210bfd2ffe36f875c97fb1b7c5ee4abb957621725fdc6eb0c392fe6375863b0c3d2fde5ef884497eb16ec38b87ac97e711543174b758f5e2dd43d84bf1852e02325f7c6770ed92fb6335876c97d7111430e4be997c621f2438c87106f52ece010801d17d224b429b893917261dc431c833117652fa63b68be78042007431c868917652f96193877097c723ec42d4be18b3e14825a6c021003e2d343b84bc1978225225efc8fb11712f76370806e97b72b3c4214bd986621dca5ebc9310a5a14c449c892d0b522f4a5eac6830ed92f4e22a852497931f345e44bd190ca241443d4bcf8eda2f144968bcd8a6224c25e2c1e7167e2f123fbc7f711d12096479882497971f045e4c9310a5a24e25e3c8e911d621fa5e2c9410d1207bc48e4bc38d122da25e0c53312612efe0bd83d2977b0b1c1ad482791ea209a5ddc639004200740f7821f12820aa4335894497731ebc3d885bd15c12ede35c863b0bf92ed61c5835a9767086c48e4bb18b5a2ebe38987ac975b23b440d861e9757217c10d8ba98ff221225d3c5b1174b124c2b24ba38b3e157a5d0c7bb12992e7e372806e973b19cc5cdc3310edd2e6638187ae972f2b843da4b9591f623e25c9c7db0ed92e46193876e971f18e43238945171b1efc3b64b8b8042007c16c8b8985e22e1e5678858970b16a42904b5996b221225c1c5b50a4d2e0615e840a96ff1ba43184b7d8dfa1eb25bdc4950ac92de63fe886296ef16ac0464b758b7a1c2c0464b73872e01ba5b8c8fb10b60b625b7c7fb113d2db63e7877096ab1f0c3e78b5496d723ec44e4b6986561dca5b3caf310bd2d964728903920a240a5b1cb3511c92d863988b5f91d223ac46d4b5d8b66149a5adc4470c392d6646f88ec96af1f043e68b5592a22d4e3bc894c96a31bec3184b4f8042007c16c4b4d864e0b644904b4b8cca1db25a4c6cf0f312d1e22a8634911b238c4464b458f9216a42f04b0f961e216a5a1c39508152d063eb876c967f115433886350ebe148a59ec36f05a92cee17f81ef05b22ce63108b3790b22cd648288c2966712dc0374b31885a17fa597c7c10ee12c662568b18965b185430984b908752c9626e8b249657095435a4b2983f619cc31a4b278df61ad2592c29b01192c8e3df87ac9643125412a8018963f12bc2b14b1d85fa18ec15481ef03862c6e30f8217118624144214b19895e1e5a1a6c763069a157a58bc3cb0792023258ac70916271ee43d64b1191722c3e47d88e6961b0bc430f8ab990d6206e46f88c884fb206c542827d15721a9c354825304aa26e44be893b15622bec04684d50922135c293801901621d9257dc3cb0b7a1ed240dcafb15062ae413e825304aa09344dc897d12761dfc40d8a6d092a124c24687e9003202340378127059e16045844b0b81720b6257dcab904fa094c12a824d137225f449d87790ef62a145368495092612343f48019011a01bc57d8127059e0f2c0a9835a96130d6c0bd855e95f72ae413e825304aa26e44be893b0ef21dec5428a6d092a2bec00c8b07824e157a582c3c106b52ae613e825512fa24ec5588ab895ff23b42fd8af38ff222f2571c1ef05e12ae613e8253049a26e44be893b15722b8c54287790efe2a0c5368125024e047c0468ad9159601bc355857f09be156a571cab904fa094c12689b912fa24ec5718a830ef629b40928127023e2bec5708ad900de156c572c4bb0d552b8e13e8ab906ae2b94579827d15720d5c57186a50ec92b8e13e89b91276051c1aa8acb04a625f43558ad90f6a048457c4ab9960a09f45728ae30aca29b43bf8a850ef62a0c57f8ab90f1e1eb255ccb0512fa09f45728ae30aca29b43bf8a850ef62a0c49d86ab0f322b643db8ab8960b25f44dc827d15ca)) (q (ReplayFast.packedGroup 6 0x1f242f04ced888a23b446f88c90c3933ae66285030ffe1482674ccc50af6339e4dc8ce58a5626c2671c0e518523386057835a99a7196c66989ac99bf2b643b24cdd8f721c0c3d64cdb88be005400b841f19b30b443b24cb99972148265dc09f013a32ea624c09d01363122645c6550c7a322c4d64cc580ba0184662858c99af1bac4e24cc5936a33143bf89d099ab2d943b44cd3813e026431c86431917322c23e4cc58ffe027c04d805d00c23312668c9c9199f14bc4d84ccd91be2372665c7cd0bc133261638764998f2b7c12b4cc58b121eec2f04cc385961d92660c6d9013e02743e586770eb92d0e04e809b064e2d0a65fc6690c21204e4098078997b1c343d64cbb8dd23172656c6fb192922c645988b08aa315440938cad0ec932e606982f2996f1d8c24a8adb06ae159265ac25506c132ce35c85fa9963018402e858e995f15943538360995b256448b8ad89953027c04e8ca899571adc37e875899531bf43ad4ca7920a235a652c71b0d55328e64189ac994317d45954c9f8d6e1e6262bc44518ad326e29b89ac992f0eac39686e90f5d31de3dc8c5e98d3070c2fe4c11982221923ffc06100ba1ffc2d485b30b111ffe63489b118ee26e43ff89c51936325a64ec6a506c1326e29589c919331a0c6424c978d92027c04e875d0f96322264ac09f013a1f2c649c66b0eb51ffe63b89b900c201742c485030ffd32462f689c08fff26c429589c90ffe3212647c6650e351ffe4e88781134a1c744d8809b013201fc03e8959122e320c4e0871b0dd614b44cc87ff0a3611340848adf06660cb419a8765135226844ce85e7163a26f23ffc09f0132018448b847708fa109c31c8c7b0cfa230c4de84410ffe2ad445b8c8d8d6e17ea645c4551381322629589c8990f320c642c5291359320e04f809908aa19c423e4c81865a31fe296899898fb02fc16c4c7b8c721a244ce8c7983de187a63bc9d10b3e1dfc4da486991d621a263ac90718e723ac4634c7183860b545b38b3088cf119c3994c6f8bda1aaa636c6c90f3131ae05c851298d3018402e858f0b3e1632633c5e50ec9319631c86650cee27044e281ef18c70aa410e4c6187160f3262fc09f013a1bf462ec6c90eb1316e154872c98b30d8c16a4c578dd2187262ac50b0251314e58885fc98a315ec3cd4c4f8f721e62626c7b90f2d220e48583e50ffb1ff44414c4b89d21cca624c3ab0772101c1c289a4988f082c1f14c45875a0bca621c6b70f3d31060f78620987f2b441794c3d86c60b8a3f6c8f50fd9204640880789877098c12e83e89873060c1d983e6986f0d941f24c35862a0d9416a4c338cea18ba401c80300b530c61e18406985f195456ec42d0bf51fae3f58adc985b02fc16b4ba78a062e9a615cb670bf90e8e20a84ab08810e861d18069074130a605880e496e70e645b94c27896a12c43084c258e0e07fc3184c219842160c371879698432e7c6104c23833216142ee4c218f2e1e642c28b72983f2c6424b4c1d8f5a1ec41e38b24979711745e54be1896e10ea5eec4b708812f3601c803d0a4d24e649486e30dca24e25d0c639005200ac497864d0cb22dde4a1893f16ab179430a4aeb92521b8436f8939923a01bc496c3990f3524a63cb8799072e24762c08aea92331c24278875a913b0cbc3fcc19b02111fd61ca82e48ba7114c31742ed97c2216a077c2ed125a174c48e82ed061a2ddc3fc892917420bb4077891901a6008c00f89310a5624e45c7819b126a1da447387f5113a144c2b38c230bb91fe63fc8c1c90931bec31747f985da174c48e831f01a6244c486801b16ee1fe44a084551262148c292852b0ebe2ac449c85a70b562d5404689450e0e07fc33686308ff30bb42e9891d004200740f7821b10921fe4476876896ef174c48e82ed01a6244c48686390cae19743258931127a25144a0852b0bca115449c862f0a4a1c1c3828b769703066c5c0492d97ba24b2431c863179a1da22e9c5d3183b24b41768bdd8a5e24c23fdc14d09762f722e9c0ef1232011417680d30ff6042449885d31252066c60e45d39226034c0778919008a1fec08481070292006c2e980cf0a0e14840b783d703422e3c2d48c211269227e14c823c8ff70bb42e989210042007c17d82d910b621843fa87fb11ce227c498852b12721da40698b8f126a307c2928c238b5230863bf8950983f18e45d082ed01a6115422889410c7a190c49e894512262434011801f171e13ec49a85130ace15bc2f185d9129a05bc36c808d0eba0a3c3a945d385da24c42e98c1d8a5624e22e9c2ed01de246406980450652041c06381090326066c49485d30c721a0449e8c0111721fd44738c1b86121da22e9cc1b08fa174c2924c1b9226243400d8451089a023400c81cb181b07e411d4c0b8b4e2f9e228852497430bb40698ba097971c143174ba1926214ac49c8b8f126a1dfc3bd8ba112a12f160f386369777079c1784b5784ea01ba5aac021003a1974154876916b2087a176c94905da0bec3b8894916ae24e45aa892905da2eec4908311123a2f143448be6978b252460b82ec977725241768b5512522eec49680ef123230344984bbb97860c1448e42ed929203bc48c82ed0042007c3b688bd12420b6442d87f50ee22114199833512522eec48e48bd865a1dc2176c94916aa24a40118021003e0bb431c8bc51242) (q (ReplayFast.packedGroup 6 0x299c181876911ce239447d890510b6219417a81e7047a08ec1ff81b71616042a429c68112ea26c442987af0f6216f42d485bb1a1a0ac414c8403081208f41c180f9033d214e5598a0f0d02034c4ba89330f861f243e38a6714ca0c0c3b488e711da239447d88df120a216c46e886505ea079c4298ce3172e354c6accb210802039414f81710e5a0d6c35b85e715be10d43084d5386c60fe46a94b9792ea26c43748afb0f6a039461485bb015e0d84129808c90a725d44d880e1008a214c5cb4ab383b22062429c5bb0a362aca357c97514c2214c53586af1ab2356e6708385080a2c840b580e49ab31abc530885314d603846708ad9808a25d44d88933070a100c20282b1056e0654046806f08a213b423b843317ba12e43ce46af94c2214c3578ad89aaf29943ee8d558a72297a6a9c2d5036e08da671c16b07f6338a56cca6b15b233863bc8a6895b30e1456c8b21859e338256cc77f14ba140c4ba80e50b6a05c4590835c8d5f186c4ba8933008a037c56c8a65057a1a1c11f823d034e0064103844d05220a6423d847d074610643a386ae964325d44d889330efe2974126891d1642156a56cca6110a629ac6988a6701be01140708ad914c13546226851c99bf037c66f4ad98dd625d44d889330efe297456c85030eca0b1c56f8a0f089a0c0c28e87690b62351404686b704a62b6a6a5c77914d5214e4ba89b1177234c4533846107ae1f1c3de8a6514d21ae46a589dd061e1da447388ed11f6237c45c88dd119217f40db8d4f0dd21cb430f829f04fe079c42982369a9f1ef45348d4d95f62b826a5c0e11a931ef45708a689a8b239c47688fb11be22e446e88c90bfa1cb430f81b71a892b864ba89b10ef629745708d478b661ed26a2c29f03ce08d26a1c97512661dec52e8ad91a83140c3b24d3f8dd21ed42d98d3d8ef6297269dc303141d34e627d81991a5534de0b48141033d1fe602287f89a6b20645074d338d0a1dba653c67f0edd230e65388c28eeb1a243ba4d318d121dca697c491084934b63ee84fb0eb534ae36d875c9a5310d423d4d2782360d6a692c4390c21348e1b08359028a201236ec6b70e651b6e36e86da911325d44d889330f1a1dec3be856714ba2894444812515c122262af85610ec6142c590836090a728e43de8a690f8e29943748a4b135e25cc31c8d2313ee19d43408a6314c21ae42fe85fb0c3a1cac396840f09820974155844b10a623cc4444d2383de1c345314d218dd6187a66fc9751266337a68fc65318b50f462ad8279028a2c6403743cf87a2021c1e74cf399e6188a68ec5830b0a01ba68dc22f045a11fa68ac06b00da0e7a688c63d0ed2343e5b1862099b70b9c171814f01992cb65968c61805618525bac4b509f90fb61f68b750102020c4b28afd18be1b246274c5f872a318257ec7bf15f931761828bcd875a0bc25bacd1518be1efc5ba8bcd051a1c2c3df8c5f0f5a16a468a8bd51a22343c62e4bcd98be345404685bd18292c5e0e6861287db346468a87bf17aa317c16983ed0b66140c3d887ad179a2c5c385808d02ee336a68cc7bf17d92fc601d8bf087db345462f87bf0d921bf462787af07da0d1c58b86b10022307a68bc70b07921eba68ac5bb1629344e281855e87db1efc1f6876c9a231d543ad86df09f90fb63df8c5f0f5e1eb42dd85bd07da16a43418d0f079a0a3462e4d0f8e8613f4259879687db0f141cb839907da02344888bfd00de1e5c259875898bf1efc62f4d0d811a2c5c685c5bd0f6134260e18d0518d1341e4c6808c99b7336c2934cd9802a005c66c4bf797ee086a407c8f3101d34165b382d49a07187460785fa9a030c241794cf98f6a1eb41e187e699e72ae41784cd78f6e1eb2663c2a90e65331631d85fa9963153c3b2435786ae1d92643c8eb1175154665889c919f2331428187ff00fa01ec48b89590a42147464387b70f621eb43b88d01079a15443b28353198e2b7a2a8c07d19f232c44e48c870f6e33143ff87b10a0614843b8807b12b21eb468083cd0ec215443518564990f27443ff8cc51962272467c857b1372140c28e84450a4226c403e807b1a060f4c66b878f0f96321a663c41b0ac9321e4e8850300fa017c48b895900fe33cc643871b198d321e64389b099af1ffc66285031962272467c89b10a4214742228d0313520ed42bd89b90ee21db4643863905f61114069807b12b2270468280e5066a26740f782f310d6237c46486231976335a682c9c10c721114069895900fe005422f8683138a0bcc55c8bfa9a0701ec4ac87cf16861dc43b689a106660cc431c89991852267405f87650bce17b44de89c103862cea680c33307d630a43cc86970ec933fe3e1877099fb0f945e882f299f71aa42b24cf98ffe32c44e489cd013e026c02e80610b1e17843e08ce98ef22742658cce9196233de4e88cf58ef22732442c303187d21b6442886c999f179c3084cc78eca1aac35684950366331a658cccf138a31dc6588ccf138a1ffc3e28b7c99e71d8448b89590f02269456c81270aca33be354836099231bac6484ced80f60174675c0b30251334e3678cb695bb1ae456e4ccf998a140c3ff8cd31382147422a8ccf1359334e67580d319d227346698cc50a061ffc28e877913a233bc3b488e519da241437488650f6a33c61d582f299df1ffc04f809b00ba0184184858f1352) (ReplayFast.packedGroup 6 0x35ce1978d718a7627726b7c08d15be35ba6b6cb8b14ce0ffc5258d6d14d21f546b44d6f9ade0d6a405c05b114e202a6b6cd6d1a9535be0908018979325d44d88933070620141a58bc89adb2e2c53383ff14961f246b44d6b949635a629a8a5e9acf15ac52e4d5b8eaa12d43ad4d5591ba237c4574d4595be00641ad80b50ec92e2e5c58d2986621dc25dcc67f0ee52e2e3e188c994d61f3c67043ff87fe0cc4533832f1ab62ee45358d291192298c22a8d451aaa2772464c3ff05f60cc4533832f13ba356c5dc8a6b17161da429c8a5f11da237c4648d290c3a11146a2c97512661dfc52e8d450b3e14725c5c3ff0662299c19789dd1ab62ee453586e91ace298c22a86751715359e37486eb14ca0af43438d2d1aa91fb63f6800495f32be42034bb992ea26c45dc4d658b22149a6b1c4450a493586129829c97832f041ac488791c6221a6afc4551715356e1ff833114ce0cbc4ee8d5b1aa9357612983589ab71f243ea8b969ab30d8c1ac4d5786c602e416b4d538d6e1ae45348d4f870a1e6269fc3851a3a1e72686c70d0f5d338e0558143019d327e0d481e2964306c40d7835895c31ba42f6863095b3011408448f9808a277245ccadf089e18ba44fc70d0f691abe37487b487ff25d449983ff14c6115433a88770d5e179455987730c6a283c53381e706061da4472890510ca0bd4444c0d30a451abe499897507fe298c22a867510ee1abc2914855880610241c1816f033d1abe35789b112ea0ffc531867510aa29ac22a8933113e0ac44448d5a913f115433a8877080610243fc837f07060e040b580e5033e004c0f1851d046e169c0fe808c8d5f24cc4ba83ff14c6115433a88770d5e148a43bc75f155e2ac2357c6af07f20ac41ff8a630cea11544ba80d310ee299c44489dd061e1da4472890510ca2c84072817106b61d8431a81e705e922264ba89b112660114070847d08f6023425884d10882141428e46af87fe298c33a8975136224cc3578a6b0ff21dcc5338ce11a7e277243bc6750ee51fe633a8455008a08fc11e847d034e07f455885230a3a0384268808c8d5f29841ff8a630cea11544ba89b112661f0c53386af13ba0c3c3b488e711f623e43fc8ae10ec21d8c31787a70a4d1fe63e38a650f7a29a435c897519c6353c20087a706c62222357c67508aa011411f823d034e07f45588ad90f4e14721ffc97513621abc3fc868115661dcc5078a6706060ffc42a8a6b0ed223b446f88dd1a52100c14f82bd14ca1bac39686b70ef21e64534485b83e6187a42ac7af0f6222e42dd80451a1a0ac444f43ff8d021dcc5338ab3141e0c0c3b488e711f6216c1ff89dd10aa21dc69f8b9690ef0fe41588975136224cc6a28ad90f4e148242ac6811566283c3b98a6706061da447388fb10b60ffc43b8975136224cc5cb83850faa21525cbcce114d521de4ee86810ee6299c5598a0f06061da4472890510ca23b446f88c911ce23ec42d83d7068225d44d78973136224cc3d187c70f92299442a8d5303ce0bd417880d70c3e0ef637686ef00f221dc1de4855972e10043b0876315be34dc21a844d06ba1844350842487ff0114083810901720ffc16c81b7047d1fe64ba89b10ff221543ba8a67117229ac64f8d4d94ca0af46a4c4031a530e146704c9f93ba0c3c375876911da237c46e877914d20e14201829f193e1cb257ccd3706b522e63d787b109be16f42d48d0d0562100c2048383033d21563fc86af1a62299c42a8af914d622e46ab89dc91732774187876911da237c46488dd11ce23ec45c8a610dd634840f38d29053e1cb435c8a691a7f1f546aa4d2994c226c44998237036e17f435c8a69070a1f546944af994ce2774187876911da237c46488dd11ce23ec45c8a6112ea26c43e387bd14ca29a435c85fd036e2be411b81e71a7e187a57cc29f05621cb43748ad995f62be43da485594ce2774187876911da237c464868714ca2b645358bfb088a21526a2c7631562350e12a83589a5310045cb8d37058e0b341ae826903c52156535897512661de4534838510aa0d6412a8ab10a452b663438a6514ce27741878a6112ea24cc3de8a6915b22154570c7bd14d21f244d88b9707f62b846a185bd024205f25cbc35b1a6e100256cc6b90ed223b446f88dd053e1cb43748d4c90ab1d8c57b8ade8ff329843578045021206443fc8ad914d21de45708a6a8ff30114084861b12ea0ffc1fd8d3114ce1fe4343823d047e079c0d38207036e0a4442a8303141e2c2e163835890ab1da468888e7088a23ec23d88b9084e17fa3fcc933008a041c084814907f634c453383ff03221fe41eb8975135e24c44d88a65161629ac3ef82ab15560c0c50782c7158e031c1ac812b103206a4134891d003201bc3cf844d086612d423b42ab8dd6118410488e711da351447d88df0d761af445c88dd119234845fd81e703ea111411a81b70bfe109c207843108ee221c27188e30e6221541554b0b821206446a448538a061482357c975136224cc06986af0d022acc507885314d61dcc5338b0b06061da4472890510ca0bd40f38d5b0d02038402280df047a08ec15881cd011a00642288d2896171a043b98a6710a629ac5598a0f01a62c2c4ee83010ed2239c47688e511f6237c482885b11ba219417a81e71aa6355c4ba89330dd6338c6ac4b0b9566283c34080450ee6)))) (q (q (ReplayFast.packedGroup 6 0x134c3ae42258446089423cca5f04420f0c53582ab14d20e143bf8c5114b908961128a671afe298c532822514ce2aa411083c314d61bac11182ab14d20e1423c8a611aa61e643cd84f111d622ec47485fd155a06dc1818d3489e326c449988db0e5a0a7c205814d159511e611083c314d625d44d883bf078211e404642ab84420f0c6a542259a52088e11083c314d60aac1118a67044208944ba89b1077e0f0404684f11ae91b6e24985ed0e1e1aaa278c6750bda1c3c5f944e18ce61dca112c22107de0f0c535897513620efc1e0808d044a298423cc9b112661de43bf8a6914ba179c36784930d661e7c126891c844b08841118a6712ea26c41df83c1011a08943ee8a5f07ff35d452f8a670d0e13c429c845113ba0ff6022847c87e7124c27042258446299c11083c314d6089452585350557297c3ea8ce0844b298c11083c314d6299437583f10446299c1f9897513620efc1e0808d075608941fe88eb120e0aaa1fec63d118e23a46908aad03ce0c3c47c823c85571e943bf859114ba1144113c5030a3908965318221078629ac375822314ce18f41f883f307560f5c4d78931044a283c181876911d2239415588eb120a11c448388650f4a0bcc2c880d30a490896531822314ce18f411083f107ea0fcc1e18a6b07ae25d44d7893112660b1c40c81cb04620aac556830f13ba2ac466f8108844708841e188c884430884525822314c608941ff8bd914ce196c57c422387fe1914324863f14ca299c53083310fb2329a110c3fd04460e044d88933070601bc36d83ff0c721cd453084550872179431a8227044211e239ac223057a299439a86db07fe193c6c342238e6a1b6c11283ff1b06299c1118b7514c1088e36d83fd070226c4499838300de0ffc31c84390ff2115421c85e50c6a088c11484798c3212d423c47f98ff20ff41c089b112660e0c03786db07fe18e427a8d768ff31cd420486db07fa0e0c1ff863912ea26c449984550ff221dc0cf885502d6149a39ac6db044a0ffc31c89b112660ff41c28383070201bc56f8b9d14c2179421c8d2b1a4e1cd43084d2b87fa0e1453487c91a95349e38687de973b299c5bac64f15f31bec5324adf87fa0fdc6a443fd8db6089437d8bd914ce0ffc532864f14c21b6c112863912ea26c449985e515be0ff4369869b0da21c3c69f835c95bf0a6414a863506b2113c56f48b9808a042a36dc3ff0c7226c44998a630db622e41c1838100de2be45338aa90c7a0af427b8d2b14c12be619886390eed22e636d8a63044a0ffc31c8975136224cc45c8a67155218f415e8a61080e34e4201832f15f21d84201832f080e34dc1ae869b07f922e61988403057a22e236dc3ff17b2299c55487c70fa62e5a1fec6110c26349c21c81d700dd0fe634d8612844b0ffc31c89b112660fe41128a4b07fa298c5ce8a670cb619545328a61057a1d542f2875b0db60e0c203819917962dd21fec3ff0c7226c449986450c9218fc5328a6714c20af43aa83310db60e0c2014225844a0e1453483f91b0908961fc83ff0c7225d44d8893307fa0af453288b9173a299c327822514c134fe046811700dd22e61ff863915522e6c53343fd87f20ffc31c8975136224cc2018331065e299c6c088b915f234b4532864f14c217946b843f987fe34fc15e82b107f229941fe8d6d1496194453085e51a8935b6499897507fe18e41fe8d3f07f226c46c443fd9a7e0af41fe83ff0c722aa43b98a669ad31a842b14d278c22184c21a81cd15be349c00c4d3f87fe2f645338d3f1496196c6b44d3f97b2299c1ff8639136224cc69f8383070201bc6b68d8b1ae52176475885c9b1713dc3ab84b91aed35ce5338d6d0c7229943278a610bca35326b6c639136224cc5318aa90c7a13dc53086db0ead34fe5ec8a671ada34fc3ee8a5f07fe18e44ba89b1126635ca6c4c5ed1ae134fe6b68bd914ce0ffc31c8a650c9e34fa6b8c63103fa35c26b7c1d70c2535b65ec8a6707fe2aa43ee8a5f1afe0ffc531863d14c21004554863912ea26c449986c70bce2f04355875704a6093426684f7011a06340374ccf8872333a112c5e51172348c12a82b7056235b41ad8d6f0c661b44112806f028210126c3cb9d14cd36163d78d4a9b070cc43ba48b98ec222e26c0c63914c62aa431e87550d8e29826bbc45508e935ce6bb88dd1ae635fe1978d7d8a7227726b9c5ed080205046b9835c9aef17b45e08d7384a635c6318862f164235b26b7c5ed178209546b686330442184a6a2c63912ea26c449986310c5e2c841108d6d149619445308d4508262d526b6c453089e35ba6a6c6d10d5612ac3084d4987fe18e43b94d3f94c217945f94bd987fe18e45ec4b8b82ea0d6a3fdc7990ff61e6a46ec6cb0d9a01ba1ffcb8b14ce0ffc5258d7311b92f26565879891bf09341ac48dd9afa35b46a68d7714be2e2c5338d7d1ada26c44998d71141e0c0c3b488ed11be23745e48d49053e0adc39686b70ef234fc5344d499afa35b46a44bc99aee297c6b689b112662f2415b8d7f14d20e1468e84050f3a06645654d7f8ef235f25e4cd7d0dd6298c2f686e91ada2f24201480f901e01e26beca6b1ada35dc6bc8a5e9af712dc30b4d798b521ec26bbcb8b14ce0ffc6bac535149535c65c58a671ada0ffc525837f080a14d452f819b1ae135a653287dd1ad10a1e143828505e1) (q (ReplayFast.packedGroup 6 0x246a6f4c6cf127d379e36787969bcb02fc43b8de397d20b5a6f0c5f504961ab21b6c36d1bbf030416b4ddd8f0229aa6edc011001a00ea6d7c6150c22069c6d74dd98bce1b4c30b4dd78bca198c3094dd58d76139c3954dd38386195c431c86305a937460e1860087a31e6c3cb83d10abd36666c7857f0b0236626e7c4550cda21226e6c52b1541372e36786169b9314b44f64d978eda1dc4332867706662a5c6cb8a9c9b8f2a5c154866b153937160d382009b8714b44ef4b87970e36226e0c67d1b7f14a45264dbd947e19945204dbb8a5228da6dcc9dd0a6e292a6dbc52913e92346362805b11a136d64df8983102136ce29a8a589b6318543088daf84ee07726d6c2a907c536ae0df82d49b2f365c5244da98bce1b3c3cb87990c2212dc6d3c1530b113696154831107c5368e19987769b430ee41794d9f8bca19943174d9d903e201a6cdc6710ed936665658b730f3126d64da8011001a003c4374d9786ca3656154895c9b270ccc3b84d918f021e0c53c4d8f8f2e1e6c1cc8aca9b1b363418f831513dd36364f983191415362e186830313dd36261b289789b0f1e043bf8a269b0b091c3584d838b7616f40084d8189a2136c23e4d7f9a72107c2914d7d875a0dac1f14d7784aa348a6bac4e709ca20426b9c30f061a274a6b8c175025535b65478657140d355614a82990369354e0ff86369a9b095446e86ac9a9723743554d498116135c6a2c6b512d2095a69fc4db09ae109269cc03d0072148a69bc08909b603942914d3582ea04a2630c02918c134ce5038c41152d34ae014802705cd34a62fa8d2785921d92690c7390e821aaa684c77d19c71de451a4cdf8be61d9264fc5ef0c5d31c6329865d151531a61648765035a0b8a632c2e505d60b240ef404b8132012a614c00700120b42612c53913c5308e00b81b31843125c35a4c1d8ef61df45134bfb858209cc133c2670d592cf60358128964b00a401382ea932b00f401d863693231aac4b486e6931b185c4b0c1a912c1262632e8768930b070c59e498185ce0b9413a81de92fb19c43b94979862225d60e182d492e30eb418283e292db125421249698d5609b435a496583120c741f4496184d207724aec3ad060a07bc178895997a20f8a4abc1c10bf9253e2e58d550e6524de3208d0892231f54610490d8c762fea00cc947003123ee49988fa91ef24ac47b48f5929e23d2479c93b11e5238e4a588e291a7254c46948b3925e22ca453c923114d228e48d88a29143250c4504891927e2242447c91f111d21e6493887890df24dc437408d922e023242bc91710ad213648a884c806f009401b402d921e00b2420c01b108124160148b24809700940254047804a011a024c02500910076048802f00390236488808c80230044046400f801e0232006c00d011900664c4801891f725d400c48f792da006247ac991003123ce4be801891c7263400c48d3932a0062459c9710031229e4b280189147257400c48a1930a0062448c9810031223e4b0801890f325a400c486f92f2006242bc959003121364ab80188107020c00c40818102006201ec03d003100ee01d8018806f00dc00c402d805a0062420c90d003102160428018807300e400c405b90f2016a41dc879108101e645380789013234c40447f191a61fc241cc8d310ad00164718004906f238c41c482191c6208240fc8e3103d20064718800905f23d441b482d91e6213240ec8f31075029e47d80a6902f23ec451481591f621ba265c9050995203648288a082cf22cc0b3413f916604fa3c2c8f70f09132e44884ca894f223c2534167905e059a09fc82d027d029e40e80a680f3205c03c4809902a01e202dc80d00b5201e403805a8fe3202402d40058fe200121dec6eb07792f8632c8c7097bb0c146324ac180662b023fdc09b0ff52b763228adc97b300f460e4aeb8fa62baa5dac5e71a992e7619a8774973719fc5cd4b75858e2ed25a9c64118d12d0e2f88c2496531f5461140db8062036a593c5ed164d0ab604a82ac8317024c0c540c3803e030a0e3c021038d07de01981f6889700d42254431804610c2275c09709d5010e2f88b28803b00740214b2b8cfa1dca592c269193d2be63e78d4e95bf0c9c40c4ab386462aca558c7cf16852aa601e8b5291f300ac5f048eb80562f72474c0391851117e01e845e887f00ac21f404b806e012a27ec09f09f9140604f850089ff027c27f40cd804e0332067c027019d0b0604e82c0857f027415f42c5813a0b120cec09b0339011e01b8046809300dc024419f8136067a464c03d1649039601c80e4840b00ec10242018076080221dc02b0875034601380d08587027416141e5805207920d0c09b0341080e01d8202840f00ec10344418056110221ec02b0879110e015844283c700a40f141df8052077a0f0c02903c1077601481dc918f026c69b48bb804e338a1d1c02b074521de0c4831307c921960a9858f10ab01b41d447f98926156a3f4c4930d651cd6276847688f316c42ad42ab8fb234ca112c45d0c6d088e0cd85e28443088c11083c314d625d44d883bf078202341558a6912ea26c4499877f14ba17b438784930d561ad45958acb06aa1fa42c085628447088c23c822506620cbc6be8a6687ff124c3554225844a08844ba89b1077e0f04046873514ce17041ff4735844a088c69944f18eaa) (ReplayFast.packedGroup 6 0x2400389750c720c4c68288b30cfa1a243388683127e223c450801903861de435c85fd12a624dc460837516f223dc16c87c31bd934164998d051dde3b92682c9330016002400387711a0a0dd447b8ed18a6237aa682c9331dda24fc216831312ea18e40058009000e3b4400c86b91dd619cc44781c31a0a3742775ceed08c225d4775868e9ddb11844ba86650cfe3bb449d8eef0ee23bc43b1800b1b2634de69b85210a3a23a4044845e9a6f1d8c00580071a6e16ac22f8ef391d2148a778c2d30ec6245c3bc89531af216a4290851d0f5a0cdc07088c89ddf1f0459c4eed8a5224ca765c5bd0b760f140464add95ba2282189c2fb0016002400387710626246c17e88f71d2a2ce2189c00b0012001c18988f70f862ce63bc895292eb305c3b08c61127e24cc015802500160024003897508f61db43b9844508aa228476580bf12360cd4199888f1256070c320837503de2ce416a4ecb801600240038ecb111e3b9e0e1864116753b2e4998763001600240038335066224ac1ba82d710ba23f476585670ade15c4437893b0b3e157c7488b8e92eb24bc4ba885f15e63b9c48f87731dd724cc0058009000e0cd4774c53111453b9e3b08c61127e24cc497842d001208240e18ba11ba2229435b86b91286251c37d86ad0c620a4410049758ec2318449f8933001600240038ee7017e246c3b98333066a24ac447837512e93b9e499800b0012001c16b837511ee2e4c772c52912753b8e6668c4a9dc319dc768893e92e30aa44b84edf8c5e3b7631a871104013b6e3ed8be49db3070c32982a91d3e21fc1f14ed78216041c0b581a09c7300ac012806708f638e423f4ed5927e1b3c7244ed38e260232768c00b0012001c3428683111e2f844974ecf885e10ac56b4ecd8552223a765c7610056002c004800700521df443c82c7114e0dd43bc878d12a61adc3df861700321ae449f4ec98d6e1ae4763c617127d3ae661482db1d713b160b983cc9d7b00240038ebc9d8716a4760c93b1d7f14b44994ebd872a0e141684ebb8e2a1eba75cc7b70ee11b0e0b781a086ef1b0c1bb878c9d6f1b4c368806e9d6b1a0c23f4eb387360e740374b338f321e5c1cd839d16652d5e3cc87970c26054c5ab4eb1823e158a757c35b04d60d82756c63b16a624dc0f788b706ea2cd4567861f05ea0bc40b183bc9d570dac6ca4ea98e562d7c3b44ea783b2184a752c2a90cba1cc2751c1c31d3d3a865ef88d89d1f0bcc74783b3101d3a7e64385fc956f09f455b4e9d8efa3a6e13e8a289d3326e4007800d11e52b560de8ad4909317b44244e97864a206274ac7c31b253a4e3e48d789d2305c40724e8f85e60a0c17a4d458ec23512746c6570ed13a2e007801100713a260cd810a9d0f14c452b4dd38632374a29dc53b14953a1615d87588f3b1f442bd86c90f393a0e58782d69d03193c4fe4e7f817a001273ec7db1b2539ee35c87329cf31ae43954c2d862630b2739c46b082610f2488c9110d9e15443cb4d8f9b1e16147394e778b56169c6ed4e71812e02543984b9f8dc62e7a737c285038626ea488c9110bce39c23ffce6f0136027c3ff85e29ceb29542978a649ce7363c5e483971a3939c6014802b1b9539be04d809f0bc139b62bd859f0bb92266275805b113139ae21786bb1ba124465a48399122138a62f28e289cd328dc2978a389ccf0c641888a449ccb14cc5324e518a6629a270fce511c1d0c7618e8e1e9cc714a45074e61863a06241f34e5f8a56283a0f4c1e90c3d397620a84ab0879385e1d78e169ca30d046848e509cb7296c5358e598a522a1272ace4d150939463c08d971546394472a8a849caf14a452d4e5594d6281c3e78a490f962a74154831106ca14a472a8a5b10fe21a41d682f305e2257406981e7167e2a5a72ac971140d394e3fe88b49ca31e04727ca85154239362958a6a9af7179c6bd85e70c2e184c39c8679156a10ea725c0a301b5392630986170cfa10ea55dcabb05ad391e29689ae9aeb025c6ba4e458cca1dca6fec3131bf9390e083810902920682720c33312f938fe3388bf29c7b14a452c488b9116112a6ddcdbb147138ee1d78da586ca369271cc4cf0a0134d669a85629c5b38b42ad481f8d8e1842061c81f018538de30b8e3592c21aca719c52b14d138c61b288769c5f0d8c6214e2d82ea158a715c5f50ec938a63338bf29c4f2974712c52b14e9388e367879e9c4323b440d86229c3f0ebc70c4e1d8a72275270dc64b03de2b4c3b44e1986d6385e0c483e49c2b26840068011001e229a6b3c5711acd384e4fd852b13ed384653186eb14c9229632085fe8aef15dc3f888a49b3b003c447425b801e238a121cd9d018506960d2825b0485365e6cb83411a11365e6cb8e0f8f02287a706c79b0f321b9448e4e0b8a56284a703c66d17e5365e6cb8e069b8f179c6e34e098fe622a42ce4e078f022a126cbcd971c0b1e045514e038a5a27aa700c5e51b3e116c5964dff835e095a6cbcddd1b221e046e48781140e27444a9852b15423664524831112a627446cc8a49075a365a6fec3651bc9371e36786129b2f0d946cb876d151e362442c8be3159e21f4178897103de371a6fdc3ad149137e622a8522850b024404a821e85030a0414282169bef0d8c3cd4df5885a18026f9c67d0ed937c649f8def8bce185a496c581125937b605f8deb9b26))) (q (ReplayFast.packedGroup 6 0x14cc297891b116635e44a983b5077223dc43c819b058e042c453832f017a223c16c81c303de24fc4a186670c292c960058009000e0b6c00c831311c61d8431c864f164903560058009000e33f44738be301aa254c3e487bb125623d41d68879058e229c1ba80bd05ad03564ba893b1dca24ac6cb83b501aa3bae77582f281ab1d8c013802501a6035448d85210baa040a775c86d11e233f2772c9751276002c00480070faa3062764c00b0012001c16d80190ec23ae601580291d9133f60058009000e0b6c00c831311c61d843b48aab19f930a618988e3004e009417d830f1d12246a16dc00b0012001c16d8c2911ea1f446e8c975127530a66148b389b2f002c004800706260c2447149758016002400389749acb094c3564c6180160024003857111f530a616d80070012002c3e2893b12eb0c4c48fc8e30e8b14ac47d42db923e254c003800900160b6c47a8d650f5e1eb40bd800b0012001c2dd808d0efa345c43c42db8e8a359448f89530f5e1eb40bd806300ce16a42d985bb011a345c61482db0b121e6a48fc91f12ea365c3a2800b0012001c18988e306721a1c6e8491f8016001c0048d650ec21d146cb892b18c223945678eb90c62228447887fd05f6009401483b505e60bc40f7891f04720a7c1f3817f1d8f034c1898027004a040c4ba833a9d7f05fc0698027004a03ac081891a9d730bec0f38e39876a0bc2630cd650e8a0bec0058009000e0c4c47187610ed218e4630893f0c7a19544a18e07116535963a282fb00160024003831311c61d846b287690c7238e4630893f1266195429588b309f624ea6b2cd971256002c00480070dfa254c374874505f623b4472881b1aca1de447a86e900160024003831311c61d8401580290df6228430e86c90c7a3b1a6b2c445159e240c3b183b505e61e940698d649c73002c00480070626238c015802508fe3746499852f125d365e0058009000e0c4c471802b004e0094499852f0a6614ac459891b127613ec23b819b0206146c2f04cfd8c722c96630893e8e8b002c004800711f63afc0058009000e0c4c4718b25114e0c0c004800700162c944538cfd1dca23b440d88e717be3ae43b080250052365c3a2867b057a1a1c337893f046a24bc45081e7085a187c2fd86e90d6e1ab414882068e8b0024003800b164a229c77288e717c61d840158029111e1d141b182d5038637423a2c009000e002c18988e31d8633f4004800700162c944538ee511ce365c447874508060eac4728acf004e009417980d3020d1d165f1800b0012001c3b0802b00521d1430b893f03860b541b187991831365e004800700162c944538cfd1dca239456788ed1752239c5f18eb90ec2318449f8e39111e070c16a82d906c602fc48d8d97053e085c0f3800b0012001c447876103de2d444a14d97801600240038e39111e1e8c59287610806102c1d5819b0322365c43c83bf011a080417881ef12861c143184e39804a00a471c4eb980160024003831311c61d8401280290c72318449f86571d713b960058009000e0c4c471802b004a3b943b4852f0a5618e4459893b1dd313ec23f4ee58016002400383130606238a67ec00b0012001c59288a7125633f41b1837518da23d276bc6570386314e62987689dab05ec0ba835c9da3009c012819302ee0402761c533114533f6004800700162c94453892b19fa3afe4a9800b0012001c18988e3122e00ac01380250a5e14cc29588b3123624ec27d810b1af216a423b819311921eb267ec00b0012001c18988e3062a14cc48d83b5004e0094085810702fe034c67e4eb9923e38e615e823e964b2c944a98975858e25d26e8c93f0d8e185a592cb7d0b7616a42de893b011a1c2c3d783c51d7e37ac48d44678e161c2404643138626248c1638927000e00240058467164a374447b83950efa23d26e8c3131246119c59282c700c601941eb83a51d7234de4a989758f02249a233c3131246002c0048007065a228c499897508ce1dac189892300160024003832d114624cc69b80191ba2250c3388ded8a6224ba6e8c31312460c9c495800b0012001c195888f0552119c3b58639058e249c1d6832d11460bec0f782f110d62ea440d821d008222cc33e893f17f2187c4a986e91d861eb269bc76300162f543358d3688cf002c00480070eda119c3e087cd12a630663bc88f488cf24cc189892300160024003832d12ea228a189c00b0012001c18988f508ce1f2c3e787cd1832246c6f5876b1c7237444974deb80c6009c0128ed69ba324cc003800900160c4c47a84670f9a3b9260cc933000e0024005831311ea119c3e689758a5a24ea233c76d000e0024005831311ea1d8403380291daa25d449789331da224cc003800900160c4c47a8c1908ce251c770836318d9119e4ba892f1266001c004800b08ce3ba4682c3350ee1119e38e892b12ea24bc49985f70c72001c004800b062623d4447868f03860aa468288c117be212c5bc88d9043e0b541b187990d6e119a682c42d05a61d8403280630016019c6e886b70f2e1e641cf834b0d5a1acc38784970af63b924bac639000e0024005831311ea19f434486710d061dc449f888f1142006417d81c312ea23045a986b70f320d8c16a8ebd10be07bc4958ba90552085a4bac2fb1266212c5bc82d9017e37ac49582a903de085a189c9330016) (q (ReplayFast.packedGroup 6 0x2b7c23383a91856254c2d48add12361c9c2868c4195be24ac06a800b0012001c1d583ad10f20d6476987b48e4f009c012819301c2040a286c0070016002461589530b522b7c495846711ea0dd456e891b05fa245c3bd886f0a062e3c28e80d301c20bcc433886910da2e545f1887f11e20b5c1f1850d0f1a1c9c3d688c91af11c9e0058009000e1f043e288e300321c9c3b44c2b800e00240058c1908cf001c005800908ce254c620859f1855310656f892b08ce254c1da80070016002417e8c410f9a1f44471801916ee1da44728acf05e6034c760cef10a41310656f892b08ce254c1da8add123624cc003800b00120bf476080d305e621ac436881b11e23bd428e84451dee228462088e30ed214bc556863911663b0c4a34c41801600240038771066a1db4447863918813bde06a8455125e14bc4a5876d0c4e1d9277ac46712a6001c00580091de3140c6154ec1971e3b02777c35b10f13b062338ec112a53bb612986b49da31ff461b4ec1801600240038c2a99970a6c1e9446795ba246c003800b001216a43dd87ad0f6237a414d8ccb11c6119c76880fb01c23b042f04ed1922e009c01281030a4a064c464446785362b7448d80070016002456f892b05fa009c01281071da2034c046846705e61c5c00c886d114223c45564ccb801600240038b2f066a332c4474de995be24ac06a80630016002400383ab075a1ec43d788790b5a16bc2d18de89dd70354031800b0012001c2d685af0b4635c4046886f1dd31e0c43c8ee184a60f241b04ccb8f821db431c80670f5a1ec4374829b1852250c5f687171b36023427f81931995377e1b98dde986f0bf41d68c369da70a547694add801600240038add1d7e238a760c4d301192b7656e8ec09bdb2b7c49580d500c6002c004800707560eb41da887912a61edc3d787b10b6616ec2de8de99ae2023414a8360995f1dc43b6867f066d2b764998adf1256001c004800b195e23d41ba80e705fa02fc16b885f15e63bbc56e4d378d721e3256ecadf12560dd417e82d30016002400387710eda0cdc770867f0d1219cc00c893f15ba24ba657c0e715be0b4c3e689330ee21db419b86891bd92b7e0058009000e32bc4a98d371bd2252c77488f5070a1f3c56f8c5118571dfc4374adf9a6e001c004800b1dd223d41c28de912961f3c3cd8af900522b7c4538d9311460c0435b80d500c6002c0048067000e24cc2c480bf0a061dc43b68765066218e4301888f127e070c61582d89dd332bc59c4ee58fb21a0c3bb4de99a6e035401380291bd2248c1bf82e89d13080431b4de9995e254c69b800b0012001c7448de91831374601580290c72192c6e84de980160024003888f1dca24fc6f4802b005237ba772c34100160024003877911ea0e140e1865706061da44738be305b20b5476b813b000e002400588f507ae245400d86b704ca0dec43a880b0d76251c765c7d30f313186630893a9d8700ac0128ee89d13002c00480071d123b0a636c7d318d93afe29989329d130cbc7448ebe974300ac01286391dd22e82763c2f301a6040a761cec3126514360058009000e143447d4e89804e00947444d37995e34da67ec539114532be67e8ecb000e00240058caf1d8e238c77287c91d7d3b9665787ae9d9321b417a4ec78f861eba67eccaf0f5a33f43da4ebf92763af60058009000e1d1267ec00b0012001c3de88f507861df44934caf801600240038cfd078e16f43d887bd11ea32bc3bd886e995f03540058009000e140c3be8879024a32ba5bbc639005600a4327864316ed37465aa894299fb1c547694bad83de0c345d68988985307bc58680d505f60bfc695892297b30dfc1ac4bd7851e0b02592c7bd17b125d63788bd686273afc1f2413987ce04e41f142db8f761eb206ac0d512ea33f44728acf05b60bcc06987630a410b6e06a8c2907560b6c4a98ec90f610b6e0058009000e0c4c4718c29076a23dc75e877f10de0b6c3cd89330faa2afe295893a85b73bc461440d5801600240038c2901aa0b6c47b87d51ba10b6e06a8eeb12a6002c0048007062625d467e88e5159e0b6c013802507ae0ed43f282f30baa3b1c0858ee481ab002c00480070b220b6c00c897519fa23944818eeb12a623c43fe8acf11da33344738bdf185203545928915121e006c77686b70d9e24fc77a879b12660d8c75e892b076a365c17982f10f4a0f942fe85fb0de2056c0d1842b157d3bd60058009000e30a477589530efe21bc778c57b1ba13bb62c8897519fa23944818eeb12a630a43b087990f2e3af4776892b0d560ed437487a49ddb002c03384d70a96125a775c5a91ba13b263dd8dd09b2f0a8c143872c985337440058009000e0c4c47188f50efa21e416388a7060633f44738be3172a2f7c7648b250ec61d84015802912661de43bd895310de168c614892b06ea0b5c3c685110ace17ec2af855b127e0d4c30b86990f6930a61e187c90b461ec24bac9751276002400580071b2e30a447b4ee59146002c00480070626238c29988fa81ab002c00480070626238c013802501aa0bec184830f11ee246c4ba810b033624ea06ac0d501a6002c00480070ec637442908b8f0b5221bc3bf895281ab25d449d89331dca03547754ee599fa002c00480070626238c4ba893b12661d840158027004a00a447388e517c62b3c17982f50756) (ReplayFast.packedGroup 6 0x139415182a71006035c747432185f60c8417280cb1145251e00388d310ae2b2c1ce879b12ae020404183d30f0221e43bf894716e9255e3de895692a7001c5bb8ad711c61b2400c86cf1122215c56586b712a60c2455588e717be0e743cd864f0f7623cc2fe81b705d2032c67e4953800e1b2400c86e9007600f44a988d296ef001c56b88e310ae2b2c1ce86c900321b3c44886d50d6e0b1c43c8b770f362e843c088d297df1ba4375899511412e8600382c710f2193c0408083010a1eec3de88f311ee0f341d68309155623b44728ccd159e365c17980d70dd235143da85b3092d035e0038309155623b4666864f026600e401b802d10823aa43968d1f054e223c6ba80d711460ca4065810696ef001c59cc8570dae2cc668e874495bf14ac4794ad7800e215c565839d0d9e1b5c56b87b70f3624740a8886f15ba0b1c3c1887895bb0b94174832b03bd2b5e003885715960e7436486d50dae1b3c35b80810106234c4ab83d311ee0ed456a8ad705ca050c5ba878110f12b5e003839d0032224401e8037010a0cb419588a3111e077c154865305d20544220879b0f9a23cc28084771cc222cc771888095ab1d8c4b2c0071a71255e003839d0102020c4ab88e3064e1f3c3cd814d02a2101417282c707a9255e42b893b0e8b1d1447949538dd622844a5c5ed0c6d24ee003893a928f047c43749438f761e5a49fc3750f1924ce217842b15a90a062fe8957126507b60f682810c3d24ee3ea8d8e926706e456b492f837a0b62495c6c90ea5248e2f687111ac9246e1548d1f198e259448bc4c509d524563dc87ae921f194c751431388be149a152c2a50382085a161c365126d0a0e2bd8796830b1f5462841818f9e1dba06ac55b011b137c355402b8e2616dc3da4029851a0b0a013c7b50e721ec2012c28304fe0f8a00dc5e71b95002e0928d1280130e2c1744007804a248c56f892b01aa00ac013800b0012001c014818107560eb41da887912a6006c1748363071623d463081850f1a023435b8df0830b006c0128923000e002c00480d5004e00a4499893b05ce061447e87f71236252c19682a18a5a228a046c36301aa002c00480070f1a34dc3bd86b7128e21bc37e87b50b7216dc0468ee104a6155c358401b95be24ac0c083b512a6001c005800906261eec3e288f50032006c35c8eb90bce24fa00dc00b0012001c15088e3030a246c4738b9511da206c012892301aa009c01482e906c62ddc6668adf12560ed44a983b307620eac48a890f00361e3477587b50dd21c344998ea90e5a22842ba8573054e18743f784c115790c4e0c08adf12560ed44a983ab1af10a8656f892b076a254c3e08de8830306040c2c0251246035417d8d2a830300944918adf12560354013800b0012001c014831310ce21ac434886d17be2dac40d887f11e2246c4a582e705d20cac1968363111e228c1f283e305420aa41528181031206144a3893b122e1f5c5d08bed11422fbc49f88fb122a243c00d86210c3e131c55e87ef085e17ec25280f10a250c4e0058009000e0c4c43f87f7125e238c48dc02512460354013800b0012001c01482e71d7e246c194888f0ed2195c6e8893e925f0bc40f382f301a6009449180d5004e002c004800700520b9c195832d111e228c0f78943167e24bc2988932924f1f2c5f6431385e600944918adf12560354013802905d20d8c1894917804a248c56f892b01aa009c0058009000e00a417382e906560d8c44783e303de0aa44a189470e4f1f5c5f646338bda18ca233c2a909d21cc2033c3711b5501961b882d500c709741f1402595be2b7448d846700ce038449582fd05a6035403280630056009c012800b0012001c014810302fe1b0c0b681690a4214943af8445122e254c3d887b50dd2249c61b8b3110f20d841ad87270d360ea447686fd0e1a185c6f6881b11422a9430e492780ce2b7448d80e1004a009c081816d00c62b7c23386c3122e254c3d887b5126624ec003800b001205a449582fd05a621fc3fb8727124e1df447a87b7123d1c9e06a806500c6002c004800706b60ea437e870d0f6e006439388a096632b7c49582fd01aa002c004800707ca30dc1b18eee922f2b7c56e891b08ce019c0708007001600240318025004e040c3618ec080cf002c004800711f62b7c495806712a60ed4233806303422b7448d82fd01aa009c012800b0012001c48b88f50efe21bc2818b390eca301c6f581030bda24fc19a80d31142223c17986410386219c6148bdf0dd62cc44a388b30f962f5259cc4671276002c0048007123d2afe3378630923f14ac47149179672019e003800b0012019c2d9886f0b7602340318d7101aa3ba2393caad11c5143628d847680cf14342338063122e019c3938363123e252c3db8cd70f621e6c46482270b11247e4998467157d1c9e2868adf08ce018c0d0893b0016002400387271bda3af4471472788ce2b7448d8adf12560bf401380251d8e24ec495800b0012001c434887f07c6247c495800b0012001c1f68deb00320cd4766450d95be119c03181a105a601940058009000e23d41d48c4115be119c49d8add1236009c012800b0012001c6f5810301a6247c56f892b06ea2b7448d82fd001600240038335111e0bcc4348c1510fe36b400c42ef85fa23f4480885d10d21ff416a8c4705dd119e032806305a6))))) (q (q (q (ReplayFast.packedGroup 6 0x26c4676c2810a5a26e2674c673040e08d2672c37505ad32ae38d86ac85030a044e68cab19d1334604d809900ba042c08480a9019d2cce1518b328d7f1afc153872c9957027c04d85510b52176a649c09f013a1c0c6494c9b8a121d92583c50b160d325e0e982e89153016c4544c91816633b416688568fff033417444c98986132439542818ffe1eec1404c7b892a156a62fc2a91887325c1f14ba3882e1d92441c83103150a0614089d08d2f142c5d143eb8716310a140c551013e026c03e807b00fe176c2cf877f136903b62f389bd00c230f41f589cd0aa203b414089b90ffe16a43e889d1138a220c34b4c0f85ce02a45f740ed81da27244d88551013e026c6074c318a5626e2607c52b1d7d268620f845e84c309841f1491b8d6e1c843cf836307c50fae2a883ea89cf049c1af43eb89ce026c04f85db07d5225e35c89c48d2f26b40768cd089cf33a42d483eb93720a0607681b999ca2722076c9b101da027c04c80610bce30f40dc89c50fae3ad464289b8837303b40dc89ad0a5226e43e687c119ed06e634b80610bce30f44de80ed0aa21d8404f809900be118423f84770c721dac3448627083e26744e0888313a21f0c3db87c1135227344dc8571181e21f446c8cc709ce17d442b81df03722bcc47f878d127e0faa0dcc0a1133a26f43b08955011e244c2fe85fb16a606e421589a1000a0a044c0889706f2031c48d8998981f1d845ef8b950bfa2d4c3c681b707d5220e6078c31103624244414c3d88321102618c09f013211fc23b8627088a24344e0488399221e0444189a4981f1d7c04f809b00fa01ec03f85910bb626e428e85210b2a107c4da855f0bea02bc42b46978bce26f407685510ebe01f403d807f0d6e1ae44e687cf0f9a1edc3cf85ed0bea17cc4d489b913a20d8c4e0885719221a5c486881b12121e044d288830b22165458389b4910717d42f988570ec21d7c03e807b00fe1e943bf83ab136a049c67785628d2f1d7c222851d0a46164406f8999076a0c1c0c488830f49180e093856287d730f44d040ed8bce26c44de807f00fa01ec3b6877107d627142a88603139a1e5c35b80ed13a2324403085ed0d2e38544e085f30ffe26e431c809f0132110431289ad0d1211dc4ce844516a6303c486462589d210b43958ea10bf5180e0768ce887d71ffc4dc83eb0ed903b63ff89b90eda03b44e283eb8d0626b41d3c52913610bde04f809d195503b62f38603139a1ffc4dc877105f61db431c89bd0d720e9c4d0832706560cb44d4899d13320aa464d867113821a5c0f786e90f5e0eac730887f10f62b3c42382f701da08721d3c9bd074e180c4e687ff13721dc417d876d0c720fac4ce8335133214b44d843eb8d721df40e189a50bfa23045bc83eb13520dd416a43eb813a026c61843a78c0627343b8876d12aa023c03e807b00be017403f83eb0f5e1ba431285e7138226f435c86971c2a0ea41d3833106822ce44ce4697937a270438e8327065626a44ce868f1a3e230c63d43eb86c627343ff89b90ee2017c02e83ab07d626a41d4832b065a26744cc82a9136239842b8887d172a34dc2f389bc8c07154403e807b0f361e5c34b87af18be15443cd87710f2e1db430186970f5e0fac4d483ab137a1adc1b187ff13720bec03e807b00fe385476c899d066a26646f289b09d8f10241e183a69d87027404c81e703de2674198868504793b06590820087770eec37987a49d7f176c4dc4ebd8da210dc35584dd08493ae61cc8aca9d6f0e2c5854eb384aa1aca73bc2e705c6053c73b4ead858e0b8c747c387071201ba745c2c90bd60b9c17186130c2a053c25c8e7784f201ba706c7f311a92bd62fa869904ee2bd45fe4df1879237b638a87b49bd70cac19680469bd312ec0a9806e9bb737442c28c2917420e343cc4dd18f361e5c1c78ba09b972b2c1ce879a9b5719bc0fe86309b330f1c3d84d8f85920b2c56a4d7f948e2f345194d7789f61f742f146018046008430048a39332003c008800d114535c617e82f09a9b27bc50b8a19141636545044d4b85ce02b45f74b33854e2042003c007166535160038eb29a73001c73b4d2b800e3a2a5cfc007173d348e0038eb69793001c5e44b57800e2d5a1e8c00707a134760038e0c99fb001c6cc4929800e24a266dc0071bb531860038d4c988f001c6bb4083800e020a620c0071a95020600380808073001c01c4085800e021201dc007007500f6003803c932b001c4ca4c2b800e35fa3fdc0070ff530a60038d1c97fb001c69148dd800e23725f7c00719b52e860038bfc9273001c49c4b73800e2dca575c00715d52476003891c95df001c577406f800e01ba402c00710092b2e0038aca95cf001c5734b7782a6051c1ae4b3985fe3ab2598c4ab092d2b5e0a2812892af09ac359495384d2095a4a3c00717dd218e43187cf11c61f543a24863872a035c3cc419f829a067a420c14702550c86181886281af001c42b86cf0dae2b2c1ce8ad711c62ddc06b89471a3a054447982e505d214e40ef83291145035e0038b770d9e224456b88e310ae2b2c1ce86c9003221043cd895711ee0c8406b8aaa9083001c56b8b3911c5035e0038ad711c6215c36b8b31000e239456788ed199a1b3c44886c900322b5c471864f10ae2b2c1ce81330d6e00b442688410f36255c3dd88f711e6254c754872d1baa) (q (ReplayFast.packedGroup 6 0x31f244bc07f00fa01ec3b187790ef627444da84950b66156a04ec05f137a027404c81cd036208e22a8c67f068b0cd43b942f7876a35c20f5c1e716fd023e3118ec91195017e7508cf713320a044dc89b1112e0cb43b9805f133a1a24642405f99ee26647508897065a023c4e885510f6e273414089b9136215c43e189a90bee017c03087bf0dce271417b834501da01f403d807f03d62bcc5ef88ff11b234dc68f877b06c61ba43b289b505c61ab40d48ecc83d73a8444b808f13a215443db89cd0f7e271467b8999065a1dcc31c8281137226c42b882f7068a243c46c8b9503d634da487cea1011e27442a887c313521efc4e282a919ee266419687730c72026c04c810905ee0d1414089b901da027c62589ad0bf6109c23b85190ec9225e04789d11d4215443db89cd050226e44d885710f7e27143e189a905ee33dc4cc807d00f601fc70a8cd1127e0cd447e890f13391546750855119261a0c4d683a785020e9c4dc45518aa227344e28ea100fe01f403d88971c2a0bdc67b8999050226e44d88cd10ae20ccc19a89a9133a24fc0e186531d3e23f22a8c08f13a231dc03f807d00f6271444b8e151d42023c4e885510f360d8c17b8cf713322ba44ce81c30ca62cdc17d83331d3e26a443f88db18bd2cde3b88ea095d33a8467b8d051331225e7508cf7117a266217bc5510d6e225c17b8ae8912f3a8404789d10f6e1efc44b89cc868b0d1416389a5011e27447508cf7133222f43db877d13990d1604789d11d4233dc4cc8b370f6e0d146c989a8868b2cdc7508551011e27443db879b06c61e5c35b807f00fa01ec70a85f700be01741eb82fd073e0b341a281e319d2267449b8d0d13812cde750808f13a2273465d87bf0f8627144d486b9166d32ee4e68ea119ee266404789d105ee2cdc4d4833319752cde03f807d00f63854750808f13a217dc02f82fd06ea1df44d282cd03c633a44ce81c3126e0b544e0885f166e2bcc4e286530bf933a67508cf71332027404c807d066a33a411f4de58352077a67acbeb08ed339e12a86ac96bb140c5ae4cbb813a026c02f805d1d8e102a656ccd1133132a600980ce85ef023c4e886b905ee271259cc6b91671328e37e8c998f8e0f0c3d74c93811e32a44e84c9186561dc2645c7bd18053126283850510ad30c600b8440966f1efc64941a3834617f2586ce0d0df12ba63cb89cc811f26c40478c3095630bd45ed821a92ab364c072408f811e26c2493c7d917a9023e04789c119460a0429489b892270ccc63f408f811e26a403e807b00fe244c3bc89cd156238544aa89c50c762ba417d8331066626744cc81ef0386249a574c08f13521de44e687cf013a026c20583850f0226924aac07d00f6023c4d48779139a1f3c62489130f46027404d89550812102c1c283d492ab0bec198899d1d861904586492798fa2cdc30f4913811e26a414089b9013e027437486eb138a1f6464c875a8b330a0467341eb8bfa0d8c0db82e283830c7c746408f850226e44aa808f12260ed4645899d060a324443989c10382272432b8e8d11da23944788ccd12062b3c3fe8ae90f4a38e44e285990b3607ac1548d1f1baa203c09c88d78d7a200a439c3050c820df60f7861f119621b471c41c199ea322c4ce81c10ca6249c4e241c199ea32b44e28c911916267414089b9055207044408ccd0e6213a465141c1991626741548c9119ea15443c38305076a0a044dc8955011e04e41f383e303060d8c3cf86b70e5a236c46b8781190e21a448185fd1c7225d40e081c303d60df44398abc992b1bac4e287cb1975324664889c100f601f403f877f136a33d437487a307ae0f4c0768de5192a1e044d28eb7058e09547694c9599ea32544e285511916267418283b500fa1e8c03d83d707a603b403f8e150f02070c4d28df71c5e1ab43cf825506963b4a717c99d192a271432982a9050226e4076807d0d6e1e442fe8ec117be18c446c8671189626b26fbc7970f361adc1b18ed89bcb0a0467a85511916267418283b507ae1e8c4e486570ed223c43fe8de5138a1f941548df707c53796645899d060a195c67a855100fa01ec03f8de51c2a070c76b8e2f064137963c089a507161b243cf4c9199ea1ba4645899d060a0ed437581ef138a32ec3e589c915a632426abcacf05e1322e04f809d1bca271464586e91aae2724342875b0f9633d2769c7651d9b142c28488569aaf01ec03e807f1bca271464586e906123244472877f136a2b3c4738be30a0633d403d807d00fe1dfc4da83b50f460f5c1e980ed0d921aac35684951d9a1e0417989a501a609545ba88571c2a0b3c05b8d5706b53b3603d805d1d9a004c12a81289d9b01f402f8857024e095a75fc41b08bd3ad62838764992303b43b4863d0caa270470389ac991737944e2809f01323ad44e4830915d2241c3fb87690c72322a574c309076a01f43d1807b07ae0f4c076807f0ef21e943c0877f139a16444d289b50aa21b24281855b0abe12540938c9110ae095475b86ad06b2385437d8363138218f45744eb59bca27142a88779139a1f2c6044b698d0a2da26f2cde51d4326c4618c9c9050230c26f2c71d050226e41eb87a301da027404d809900fa017c03f8551136233dc4cc83350216334445e8b6917861f8c31c8673135a270438d86eb0c4a1adc356879f05c20e2c6ff823499ef) (ReplayFast.packedGroup 6 0x15826cec05d0022367277cc4d91def140c2b28b5d0ab63bd60a38c7e97170f241ac82950f6921c60bd8b8a90970bfc0f78641038617fc45b88c1166a2b3c4258b790c3e188417882f503da085c16a82d9098e058c12f83d90276203c4384ef18ec218d464f82990401355e1548e6113d60cb432983e306c6272c4c7894d03de3bc451982c705c606dc10b8d5710853bc661c83e302720bc41b3886b199a206c310861f098e1bbc6ba8abd0e661aec3f74c758f4a31d430f4eef876a1e92775ced30a161424774c8f51dc71de44694ed39d7a2a8c3bd8a789d7b1de43bf8a76984b2a6c437c7791539035e02e8dcb1d7e3b4c35b86cf0d921e5456586d7028e05442c2886f058e3af45de835f04fa0ba417d829304aa06dc0ef8add0652035c6128ec318a63b6654e8ed78efe29ca761ca750efe2a82629c64f18a5035e1e589d101ad30966128a8a81af0174006801101ad21be02e8dcb1da62b2c2c2886f1d853b4e02e886f1b961e641cd838b18523b0e5128ec314513b2635986ab052a095a761c52b0a5a28c445e89d69d8314b44eb4e2580ba003c006801110f121be02e8dcb1d7e1e0c761839b18522974536886f1c4932463558ec90d6121be02e8dcb1d7e0d046c887831d860e6c0a98795072a35142568ecd1d8221bc3d887af09be1c542de89b490df28ec1b1802910de1aac3868a711b2a32444fc486f80ba0d8c1a0875f0ec217d42f985ed10de29c476386b105361c4c006817702e6081c05b8d9505c20b7c06389f90ede08d434480489d9b017437e8c410d621ebc764c5f51d8f0a4c12b4ec380ba1e0c6e58ebf179216145368a5d0a5629d43b88783065a370a760ca2f0f0629ca75fc05d0afe16046a28bc89b9701746e587969d7b01741c58bc90f3605441724eb380ba1f3c67e4ea180ba1b646928b569d2307bc326862085570cc41554e6b89aa106c24b4e2f80ba1234037857d0232157a5a3c675168d386616782cd114d383638c87b498ff05c463f4e018aca37fe1aa86b29bef0a6c14986ac9b6b047c1af4dab88a214726bdc533141d26f634389bc9aa713943954d4d83de07cc0e34d499006365c4074d2b83361782681c5ad19ef1c243d64cf38576102a676c0e3010133a60bb80b684670174119804699b70ee417c4cd189fe1762660c1fb047532ee2168cba95eb017424a848d023e049c0378af5010532ee31f8d02995b0bf46224c95945e28ac4f88a2d1346259c59c4c939456070c4f84c89941628241b58d4c990b05dc1e64c838aca156c0a38128990301a42c74c7f815e04a24e2c05d0f6227143d64c77860e0eb470c4c5f80ba00346954c499ace297c2b78a6c9857037c067810a984713342b2855b028e12cc2c744cd899a12a42804bf1874615942ad8147096e163a5eec0e10a412eb60a783a893a316ec5d749cd80ba003c008800d11e9272623d847d096211024e2c17711912706022823e937b011411e49b98532017e02e805e890b17cc242458b80ba050c03745878b0e01ac2c546258ca21892499c3111db1008601089329363192c5d649ad8d8e35ea242c4851d7926a618c8ed6933b1d846114941928236d2161c3110585019e18880669333194c735495389be3522489c75f18551c1e3838daa90af17c46a945d38bea3aca2ccc70d12950e9e1488dfe8503135475f41b98352254a076c0af1d21027e02e800f001a0044450409d80ba003c006801111ed02662e9807f80ba0034008800f132901f602e8bf080bf003c66d405d850226e402f89bd074e26b402e867d037101ee0ee861680bb0a044dc81b9050226e42cc805f137a01744e68cc1138a0e9c4d689b100fe01f403d8bdd1c2a0bf404f80990a5a11f44cc844508aa2cac4e08df3066a1edc4ce89d10c8e07bc1da8c9519e501762cc807f00fa01ec5ee8e1500be26f414089b901da01741ba86b70c2618444d881b7084e15c467682fd15d221644308acf16de14ac4e48513017202722ccc599139226c44d482811372244c42b4bef870a1e6a42bc5991392017c4de83a710ad2f961dc82f097bb0e9c4d6805f137a0a044dc8599139226c4296899917570cb45954b7f8026074c5f74b3786ea2ba617e82d4934b0b343b244218f862f92106c421092d01060208bab18f9026e4b086ac80bb26c414089b91912017c4de809b00ba08340e980ed18921d9244bc677171908364d882811372083444b8c8105cd225e4d8805f137a0a044dc82df0a52215e59589ac841b26c414089b919020b8a04dc09b05f601fc03e807b1c2a0c04656409b8b32272403f807d00f638544d88281137215c4296899919a2026c19988fd127e26a204dc86910ba211c2cc89c900fe01f403d8e1500be26f404d80991332334419a8333133a26a41ba82d505ae06dc05c810301a60bd43bc81ef041a27444e08bdd19061c34700409d93320a044dc809b013214a4081810b135a034c19a8c8305ea26740f789c080bb26c414089b919120174167809c85df02fc18082d680bb0174163809d8efa2692030c32d0ee5017614089b9136231fc02e80cf00c201fc03e807b1c2a26744d88281137215c404d809919a20ccc4d48375127e040c02f89bd050226e404f809901a60bbc1d689a5059a215c29489ad086a113423b40618502018402e87870b1e017c4de867f013a225c42b490f8602))) (q (ReplayFast.packedGroup 6 0x2a7a59ec3a31f9a403459e8fed0ab6254c26f8c3d00da324259ec3a3167a00442b184410ebe403e0368ec8a01b0a6c6c28c90a017021447185350b3e3a62804c00d09ae180e2858602a00f2a847fd8768a00b28c43c08aa0a00712ac20a843aa00338145194fff87220ba27fec08b0799324e6498a089ff70c0c50f4ff98b62004400689649fef0dd44994ff586520b92744c6731d113fce00680189fe32a9c17e8a449fdf16dc2ad8fed8a12142c0424feb8a5628a259ec011001a2cf42204fe9828a31fa7e1c0ab1f853da629180af1ed13f9e284850b01053f96534852b15053f8e2958a84888711cc25884429f4f01ac03683a49a6b11ac209843e8abb157400b8d351f4e17ac3068fdd1fc2003c092817b0ac2123412a843b0d5a199c33c871a9fc30b3414b8fdf849e06d27eec3c90796003a7d3cfa71a693f6e79e87689f97281c0e08a489a6b005c0098fcb0ebe181422083a300d634d42ad4fcb8aba3f2c2358df7001e05ec6fb800f02ee14927eccd091faf1e045194fd5946228947e9c53313ad3f466c587689f9f281c5508a1f0632281c54b8e1b15413e567ca8a6a9f97005c21f843b0bd6183403584ab1f963f360bd81730ac13f2e009800f00fa04a414985630ec606d27e3cfc71f93387c5194fc79c3e338a7e2c1cf00dd3f0e0a18128811b135c046455d892615727e0c107021205240674fbb9bfa286a7d7ca2f1486286453f8dfd13cd3c2678489fa8abb3ebc7dd85eb011a15727dfcb730f3d157604480170026140c2ae812900d610ec7dec46b0a393eee7d780890746004c00b844100d604a4036856109be32427dcc5b70ac13ede1958f329f6b2a344c789cb152a28144258a1c9673273c4c98a07151e2a5c59c8a1e9f6717c43b24fb1840a06d27d7c4930ba53eb615b827a9f571e7c3cb83850fc93ea617182e9065203327d3c3a30ba53e961c7806e928f251c37585ed11413e8e08f814f06bd3e86037848d188136d67478db49f3f05dc0b883609f3b2a542b78a709f37070c188821a9a571f746954f998c7a187c7cbcb630ed13e56295859f150931ee2848c7a9f270b241668a1f06de28d24d0c75f0bca148c29084db13413e462d585a71edf003c7b746e187361b843cc4009858e00227a5cf4b05d13d1603783911e8933060e58cc09f1f13ec2f04f8d8ec20b9a7bbc5e503f63dda7c5c5e50c5e18dc33482009f13179433481cd16593e1e0ea82ea9f0b038462f4dad863e36b27c0c5bd1f013e0e06f80b69f0316ec02f40998bca02627bfc8c90a49245638589149e9f0ac411a4abf8022115c7a747038e062afa7bec45b00793dee299852f13b53dc67b58f709ef326e431a4f778cd218d27bac45b0c6d3dce14687589ee305ec26f829b1edf003400888d29edb05e47b24f6b89be05ec14d800e9ed33d5c31b4f678a0e14144694f658e221c3c62f4f638eb61d4c13982be906f20dc4034f61892a3b227afc45b08ba003401e4f5d8b763d627adc15101993d6638987b49eaf17c42f780389eab09bc1604f538e2e1c6462f4f5183b639dc30b4f4f9b0614142934f4d8096041a717c5a51c5d3d2e16582c911a53d2614582c0918f12ec3e78f49080e100c0a6833300de09b41ae8359118e05a4167857b02553d2625d827300de2ddc14486c905813d1e1988403080a0adc0a6806e9e8b032c1724f438e9e1d0413d439187260e440374f418abe156c08f848d00dd02d61c687630f3209b442080b506bd2fa61f18be905a9237e1c688de9e7f1eec6bc4f3d861e0c244ec4f3b8d062e3279cc4ab0d653cde1548e609e6b0d8c799c1cb05c51b7e3cd87970dbe3512128c251001d3cc63d687af02f616b41e2800e9e5f1c643d74f2d86be05cc0954f2b87060e0403740998cce0262794c79f1e4f0e3c1c6806e9e4b1e6c3cb838f173d376e3e88dda84cb09540da426184ca0982031c26300c53c8e565879e9e430d547634f1f9e3e17cc2fa888e9e3f1aac35982950dfe367275cc53d18392a1e75c89fd0c962a1a75cc63d0cae27fa02ec05d1d7137a602e8de89bd701746f54e7780ba39da756c05d1d59376e02e8dda9ba301746e84e8b80ba3a2a592c05d164924ee02e893a800f01740034d4580ba351269cc05d1a712e7e02e8b9e9a4701746914bc980ba2f225abc05d16ad0f4602e83d09a3b017468e4cfd80ba33f2494c05d1251318602e8c60988f01746234c4180ba3102007c05d001d003602e800c802301740084d8380ba360a614c05d18512ff602e8bfc91bb017446e4ba180ba2e8249cc05d12712dce02e8b7295d70174575491d80ba2472023c05d008d012602e804891930174464406f80ba01ba402c05d10092b2e02e8aca95cf0174573484186be0d640b988409e3b0b5416c85ff0276128c4034f1b8c7a07142fe826505a93c6602e805f001a0044007803d0c653c5e31e85fa9e2b1b243584f1385ce072c01c4f11862a2ab2787c14502553c3613b82e884b70174008825a9a0f01742db85b91a0d12e602e81d91d4e185425c8e769e172a741da8a429e1307bc53e4f078bba178425984fe9e0b16a46bc87ad05360f34642816d0a4a11bc2f04f0380ba16a46bc87ad0796232428e85251e03141c0724eff8fae2f52747c05d1d1d3bf6065832518c93bee02e8acb0d590d2602e838f071a0d24037891d091a) (q (ReplayFast.packedGroup 6 0x4c7d380cf1e9a3f5284acd8d21521da447887fd0f0243244f8500f8db6400c21d900f216e01ac25880132129432651083b51b5942b684190b508e61e5c3cf90c50c0a432433d90aca1931e5c3cf90c50c0a1a4c8018d20a18b11ac21c867916e63fa43f250bf946a1df4551509f815e00e26fdcdfb14692e0e2818b82a03728b41d78a409f4f05e40b8856088f3169423c856097f70034474d01b116511ce84184730cf21814801900f0d561acc37f90bf04a111ce8418605219211ca23cc1690bbd11ce85a90830c0a11cc85640d589260352239c55d2106181485a8fa70d0211cc86287df087211e4281846b0eca148c47480df00720b247e34b4f848e0abc13d44798112021c84f871b17f6101c0b78d1288e7140c239849308f111ce85a908308721a0423990cd0a063e9c30686051f8e433c17182e9067e032c063806f169e091c81950d384a240ca239d0b50fc211ca868c2510369432e50f831514913e9e84186051f4e432633386db200642dc85fc5031c593e9e85a90830c0a3e9c856d0030876403c35586b3214a01ac00990ad01121c6a7d3cfa7216a420c23590c91fd3167c7f44fa7a1063e9c85f90caa19f0b241659049219d432e7d390cb0875433e0418b4ea1970e8484186050d02350416490ca9fd3140c2af8fe90a4943362818089213e16d42af44738b3e11ca865c2cb20f5432634084390722377470f8feb2009431e86085a5213e157a862c46b2187167c11350c1892616842ad50338d5a26e4819871aa17f199c21d50bd801a047484d806ea1770dd45104b4f9c4a1df44e64921969e2482080c339020141f617d8339059241f285ac503216942e6034811d0106095a85bd003201e429400750b58b66156c7de9002906f20dc0e3485780fe215c4ca4e839d061da2859c59f0ab542c60548038a15f0eb451c50838a06420a84ac5a5212942b6094825109be1582852c6ab052a1aca84bc7811455420e8419097214a1a2a855d0a70dd642a63c08a2ea14f1e0451650a588d6422a851c9cd0ef23dba850c00d139a027c007889100321ae478b509f810e1c6c83f509d810e1c6a84dc715048e1ab284cc1230101425e2f686db11d611041d1806d0d6638b41288ec8a12b15842ed81690251424e1da8a20a11723ac84550838a06420a848c52301522592847c5f504a21ab2841c8eb210542362fa824b0d65420e8418687087d41fe08c812320fe01ba841d08308d6422e22083a300d642262b18c7f0a45421e6848a32a10b2c4445250758ab641d42b150839cba1a4437d8c6ea10300346ce8e2504b63854448836f1ba541fe6f08080a0f7228447b888f10f2238c184907a9f873f0c174507d914223dc447887911c641ee1d68e1aa0f311ac81550779f2a2a8283ac1751f8541ce54089e920e314b4533506f877228ca239c4730bb141b651983af148d41ae0e18a1ca0bb0034094502994662a7c5028a47061a0eb4814502f864e0b92647c2c720b910f633b868308791576647902f0ab941a6149828d04f540be20c84150a121acc6fb8ab506aa15940bd902ea0cf09343594cb3951e2a746598aa2a0cb19ec343843ca0c71d94830c2cf059a259282fc6050ec9417616681e0a08b16dc38983f2a05716cc1134e01858e40aa2aec55d191e23ac47c860508d6199c33c90451c01416e6fb824d0d5a1acc249871a9c033804285854f1bee174c35580850e3538066fb905720b6124c700505b9bee149482cc17718bd411e48e838d1a3941162ae90258b664112647c55d204a18146fb9047002e323c4a9817b0021411e2ae9047204a18146fb88f90cce19e482290578a961aac26f871aa0ab117c29250519c3e3892823d0250c0a15748289046a0a72f4479b4c8999122872828c54b0f561aaa827c77d1461413617182eb059603325d2cba50019323e2848c8ea0970c3470d50498eca34a41658080a08f15742819045191f005424a8c8ea08b23e42358226a08714dc4ee50419c3e28d281fca85207b3724535503b8afa01ba81cc5490b3e163c81a903785920b2c4b24ddd9bba289281ac15102a60ba2810c089204140ce0da8082a0631ef449c502f89be00423f4c24b001e17d43f4502d86ca3ce21b7c36f06d6282a814ca95153e386c50250258aba12dc812817b0a9616c4806801108814096281855d096e39cc28e4f7385363dca810c08b07a93ce65198a47152a2a6c6ca8a04991f323c2b24dff8f9e364a647c14702e604a259ece23071a0e3c1a38f3900dd15766ff86051bee2cf42ae9025204205ec8048c8f0cce19e421a80850e36407c2aa9028991f40840bd8b3d1bfe18146fb9009204a1574801901f09be00444598c8f203540ae74782e8a05340244b2502780222592812c5b32041408e59c8a9ca0432cf42ae901d98f62c1c7e6c039007a14926ffcb3d0aba0e8c7e686031bfe407480f87ab09be004421f88fb010a408412d859f0a563a62810c6830ce21c6a80fc6ab0d621d7c1aa8562a03b0a6c55a80829bff156c2b0875f1bfd406e006900a991f19dc6474b3d967a18146fb855d203605ec7fcc5031ff1406e59e86051bee157463d900f08d640643fc80390a491fe628587f9001940660b980810a16157a807d003201e10ea59ec55d1679405e008800d007a317c5ae5015952e2a7450f8e831559404e55090118ef2) (ReplayFast.packedGroup 6 0x28da2a4c54908320d3c2a590a520c942166908798a0bf0b3412483608a930d3c2ae83f70a92421482f82cf12c9417e2a4905f11d541962d885b5002140ce2d085a50021402e5348fdf9c062a0a7e1cad71f850d3e1a78419082a10fa72eca0f038627da655ce8f06b130661da8a44964314ac2978a4e96230c2418689f28e7b134426f8758887f142471680d5214a004221ec7bf1a2d0d3e1a7850307ee157439e843f160e156c2af8f4121ae0d340928275087a1ed43518764887b12ac21e849307ee3ba42fa8fdf21a510fe39e850307ee1574842843f071e0e3403784ab0fff180c4b2443f887e1cf42d9855d07ee421487287ff0aba0fdc842834f0a06135c6778e5d0ce20d2c3b247ff8aba0fdc842834f0a06181433280d50696301a21fc34f0cee1a0c21f473d8a060fdc2ae8d430f3e1cf458390e28e7b16cc2ae83f71a86402c872435786ae1aca331c2cf15a90d3e86c850307ee198c2ae84270e7a2c848428c190d1611ac65587ff19de180c2b18e2d11c6229c04188a1003202141a78303155a1ac4473871b17be1e9c3cb90a08fff42d42558f27210a323c58887fe995743645908c190d1611ac2ae83f70e7a42146558cef0f3e180c3ff4caba1b22c8460c868b08d615741fb873d210a140c06a8cab0c06431435587a70f421ffa655d0d916423064345846b0aba0fdc39e90850aae1e7c1ad82cf0ffd30662ae83f70e7a42142818cab2066419425586030ac60d3c35886fd0e72234c3cb8c18a06732ac2ae83f70e7a421459085030cc618e481950858ba6155c65a503386c640cc677860311c6229c447889103860c82677c7610aae33ba819c3a3216932ae39e83f70aba350c65590650956180c3cf88f50ef216cc4694d43859a350a655d0d916421cf41fb86630aba18e43cf842719561bf458890851c331f1c3d74cab87464392590c73d21b2140c1fb855d0c0a183406a8e190cf62c8485a84ab2065323e85a8557196a03541a58361049a094c037814f1dd2323c804434b859e0d2c0418caa9643388c59085b321ab4314805c55721c20d6a70cc60d0c0a1cf41fb855d21aa388c70c867920162c861668255164206d2805c5b321ca155c1ad835d059e094c040900b116543963018ee89c33435471185030c0a035439e90d907ee157470c50d58c0a140c1fb90d50cf2400c85a50e1859e3ba285ad0b50ac54356302873d21b2140c1fb855d0d2610e4819cf2701aa38662d990c50aae435465ac2cd1969323e0bc80b6962316e416781271dc2402239ed0d90a060fdc331855d084e2c1c2ad855f1e82435c2558493024a09348708e730e7a41946478359059a38644718083114200641818b10991f09340928b07069a09d481590330bea3ba2588d0a116222ab239ed0e10cc60fdc2818f41049a157c092855b092643642ae84270c721a3487283591782323c39e827aa1cb2c1c1a6838104ea42142fa8c471aaa003a842c8e3114e2244450888f21ba070c84250e187ee140c7a0824d160e15748708359059a438e01e80390a4d43861fb8503069a301a86fc2bf0eb143766c68768a1b30fdc2ae86db124643641668255001e436e0928360a1b317b428183f7219e2b543b250d78a060fdc7a0838d0f3d435677490cf859e1d9285dc4db09be18da859c2cd1fbf17c47ef81ff001d42b612481b4a0d7273c4c98a8f140e212c50f4fa1a0d62812771c3b51481198e1fb855d0cc623ac85688f88cc70fdc2ae90b30c062d343318d350ba61ffe01c8b5d1dd1198e1fb855d2166180c30287ff0cee199433e866321911ffe30683f70aba42cc3018b4d1dc6375c333843b00d612c43ff90bb219e199c7d050cf8c1a375c3f086050bb211e42d090ce9fbf3f7c00750cfa14a428a85dd0390b46227a771c3f70aba42cc85d86791dc6180c7d0c5d311f622cc29488f29dc70fdc2ae90b3169a42ec33c843b00d6433c258806d0c0a180c7d08d21214a174c37f84791dc62732867c6790aba198a3ffc2c706fe3a5c3ff50cd8dfa3e8285dc3f70c0a15748598603217643262e98085218b1aac852871aa1770fdc2ae90ad0cc542de2b090b5869e1aca856c60d058e10e474790aca1670b1c25583a31d1e1834856c359177a3804126858aa1172a545468a9b140a291c841c6eb10e540b68168aa28587281c50f82c31491403e7eb878119290fde1fb8ceb087e19c43418d3511d6403c841875f2115420e1d18503194941f651a8a97153a281c6ca8a48994b429406a8ca4a05b28d454b8a9d140e3aac5244c95992a28226abc3ad060a21a443f8d56a01f33ac69a902a85871ae41614ceb87ee19f430288f920061834724806b19d635027f5d02d148d3e9e17482e3065a0332675c7630ac638b467543f7a106181430683f7201e23e423586810cf23e9c7f590049fff1e045184feb8af63ffc6eecddd1c3e3faa7ffc57b0b02247425b800707361f9428190371ffe0b8c19280cd015214942d885b50a96429400650398fce34327ffd0371ffd40966c782e2a01f3e9c1fb908311f218342358681201e089c2cf8fc6a01f140c25b90391f793e9e81283f698bb07bc62e4f4d859641f2331d02b1a8e137422f436f86de42ec50444738a0642ca1fbd0ad0db6420c3348663216a11cc3cb879f218a181480787e51f7e0e541cb839907ee12ac76490b71c3e)))) (q (q (ReplayFast.packedGroup 6 0x9d448e41bf837e23a485f451f8a06167c28f4fd18aca051c6914e778c161b4473b4fcf81960baa647ca590a5e29a24e9ca230a5e2892474c1bf1fb112764e9853313ed0cf63048442837f010430586d11a4606fc08f82c71d1e40d41af86a1208d06fe0208d230da61b4464788e90d02404c08f81330d6e18e47e888e711da23945ca8be3199a240c19e90f12076439c4e7895113262a8c5038a491f9e287c54e82a906ea2ba466383b307621cb40df84c5093a2042878cf2b208e1a8424a90b506be04041d582cd0c090cf67e888e7172a159c0a98d6b0fbe40ec8778fcf07560cf45bb8289058143be3bc8fe4a07740ec3bc8b83210b0ed452348e991d2404a6f7c779154123a608f86391bde3cac84290eb208e1a842498495216a0d7c0808ed5077e0b3447450eb9e8215843b186a106bd43561818a1c9bdf1adc5538def21d63e5486a50eb8d6e2a9c6f7876911ca240c873d0e10b224352870cc250ef22a5452386eb1ddd43562818f40a08f140c2b14def8ed2239c5ca85671ad637bc81dcaa3149224fc50f4def8ef22a5452c8a9b15061bac6f75009870209b41ac4def89d23aa2647c6c700810cf62018407032a0cf260ccc19154115c62b88a8484b70f2c1e4800d04b515668048b0684b70eac1e483cb013e096c8258d9c89cf16dc67b448f86b61534013434b86a6123c2b24041825201042f38617011a139c2aa8fa306962474711838f00de123430190c88697179c13a905b0696388a2aac5e70cf61ce404d44e7a08e1e5a080c2cf09cd02365a681db1239010609480410bce37bc64785591f46234c2858101011a15546fb817b1edd3e8e28490e6991f323c04685551bee05ec86c4def8bce0b342e9825521c2123424986ad03a201bc38d811f1bee32d2647cc8f0a12142c4714c8fa1ce040447145599f46179c0208559011a15546fb817b2075155604690c5092a155c2aa854b091a32d464790d48ab3179c02081290c7237bc476881b184a1de454a86eb0c3e079c87585090a163bac86482550926156487750eb8bce439c08090c911ea123424982cd04aa43ac0da4def8bce01046f785090a164324249855921e23f326f7c0410c72179c09490e7020237bc7e681cd1fa143c612a90ef996a1ab46fb871aa1d707443568f4100de1c6c6fb8b7682030b3c093898d160e159482d8df7091a124c03781010019439e24a84250d56137486250e18ba609540da84930d5a0a6438d5079889a10925fdc55f0ab6047c244806e914f0c84453498d824e2c1c757835b0aca35ac0a984ad0b1d15766b585dc808304a433d80411f46179c6408d651ede04944c68cb50ab926361d58fce8abb185c4b0855d03b9010602085e70cf219ec094898d0c2e074c2da85e71aca32040088bfa9e8b0c947a2498d8bce3594640898d15b61acc2ab903b02f632d48708360a0771de44e640418cf219ec0948639207601047d1c2c70a06301a080c17720f101062f38c811aca436430b81250bce06dc4b08adb0d66439c24681dd00de0b3465a8fa31f3e0f040b681010081439e13a81d106be0b3c47150d9801a096a81dc5e70cf204a481d861703b6140c7a090859ad62c8283cc151016d40ee2f386790cf604a44c6850319022b6c22f851c9acb1c046b24e739bee35726b5c579207533ae0088c5f0625320624986ff0d5530f60368c8096432c846b540419526299c5018a57143627a417f81ef00812e0e54a8a05153e291c18f8e1a8c0b2284471904b111d09262818565024e0924122803d08ae0d3a2aec27506b915262f485eb00710fde1938980869f142400881250ac904a61a7855d0c0a0fdc20985810a12152420a856518fe00540944605869e157448e84b720f20d3c2ae891d0886181433390e68abb15241a784b7170639cc61e83f7002a142420a8565028e157261ecb83069e12dc8754b838886199c3028549069e12dc801843b002a14242098565028e43642aecc7f02532e0c09444438aba0d3c25b8e73205615741d1834f096e11042848549088615942c08015187a33ac0948089218a15741d1834f096e1104221891d187a2b6c135908499d715741d1834f096e110c675891ca1db262c4e38a931406212c54544438aba0d3c25b8e7320560d3c25b855d088214242a48bf10afa0e8c2b28015088630f48768129011205a42f08d21218943b61a784b70aba43ae22085090a922fc42be806f20f30e8c675cc3d20cd26b60b58f068abb15746758413082a152477b855d19d600541a790790b02105428485490aca04a40448605218a0d3c83c855d19d6183448e89ad15b609ac3cc50e5877237ea080c04b020141e62ae8ceb082610542a48ef70aba33ac20a85090a92159400a834f028e04a40448605218a157467584150a1215242b28015069e051c0948169096e163c30689ad156a1cec2f0455d8aba41e43028549069e12dc801843b0a1215940a390d88abb15241a784b70aba4394037811f02a60d6c3b182cd059e43a62b2849512c943968728605069e15748748435069543a630290e7a006419a872c34f096e19e48018549087614242b281470c0a4366833806ea1af07bc4fb505f90ba2cda655ce01058e09a4655434ba0ce09342a9849320be3abc1a5835ca1a70a0428e4db99b72297a85acf2b06b924a63e78928a143288c4fa8a5318ba) (q (ReplayFast.packedGroup 6 0x1e3600587e10082404c345868d0f1a29842818bfb17663ab419488cc8f1b010400590130d1a1a2c3f086390f1a1da428182fb17663ab45fdc1d5039635ac5fd8b071dd12ece2bc84f50bb11e364738bdf088607a6281907903d22c1c2ee855f1e8243047748169070e075485185f51fc2350a0f4c2c70afa15e46b58e8f03aa09340808fa8801707a483b878d15d6002a587ca6b0f3b14cc4f6478d83d242fc0f4800b0f1a2c1c89c8c7b1e56234c36591108f1b07a453581e900162a843c683811ad63f8a3c6c1e9154244b47f1474383be06b40d4910e801707a40208a8f0e860d8c550800b143e374c89a8a068017002c0f48b0f154215ec72a474380161e740f48e4e801707a40208a8f226e23f4898800b227515c616690ac80172a8c1b18aa114d62ecc00586b70e821d0c13c88dd0f1a444c2b8400b98f62c1c469800b22352ece1b1815311ba443489e8e8f095a174c7758bb311a544f631c8a1f21961da44738be30a5e0b5452d81c30d0e281a898d131227701040f48a8f146a2a5c5508a6b227614bc52d513b94921a1c5038fcb11ca2b3c62e513183d244c489ccb0718f6234c12a82cd1a860d7c0b9811f11ba446a898caa315421df48988a34a26f01040f48a8f15421fdc7e591358d0e44ce52d852f14d544c672a912d8afa35ac46e912d049a443437f870102023dbc4698125225f0b341af512d849a44346f0810111a5449e149835a98ab156c62a8560848b09141ac4e9980223a626c2c8dd0e023612733c32303aa08d2587c6c902523dec6e5874d119d07a60f48687224e399c5338a570a522c3c5405129923a152c2a69128a2573c9c3d05129871a0934833876106bd449e73381e90d0e2c3c59051258f022822808cf2b19c1399e73390108e731b3439c5123849a040412588e2a1e343c42b251218d0e2c8288dc5f51902446c007511f8a5228a27b0c0170be63d8288ec42d1471446e380908e84970724125827aa2330cbc0cd840aa22f17cc24a8968a22b1df45164e7f859639fa889c11f1ad643ac0a585dea22312342e94ce9891a0544037498d859e2634674800ca21f36d424686b2a21b17cc24a8c811aca0d3a882c06f1d1e054417550ed823e15926dac2c71b6a01ba733c1e90d0e1de46474739870e0ae412681d504f507a60f486c9220907a68828aeb03d21ce47ff4c198a5a27a239cc1e9220a0104348812921fe1ce450d83410f0e280c7338a8b038629145338a93183243b40f78d7110ce43de5f1850f05b11ce66a28f7b0f32247439c824d1bc22b6c87b510b8a06049c167898d174e0d84884c5b504a60032623c5f5059a311a883c2cf131944160f49010a20331fc29050f78202238a878c5d3024e238a83cc5f3092a41e210fc01d043d1bd629c89968947024c04a83e683d307a453190f3161e43c20f4c0410d2207a42518a61161e1bd287ace1f1455128e58784a31c2536760068d9c89472c3c364812921fe1e1c38e878121ea26bc4988a252202283c72e90f713520c7c0e088e717be2f8c16a8067114a0dcc25188d0a2031b246a28f7b058e035c48e8739049a440478a510389821872880c55306bd43fe364848d09ee15fc25e50fd9c3e28a287dc48d09ee12f27d2cce111be3e927bdcd450f3d07a602081e91ea31de454641e983d2425273fc0ab05d115762958a3c83d343bc186859f008218e43b488ed17521a447a881e90c721da4476881b09f639fc3bc855d148d3c7674782c719c30d6c1ac811f1e3907a60f48ce09c372b6c47d41e98c721da41eb88ed103637744738bdf180213ec73f871d0ef207a450e8f7b1c3543e68788a62a1ef2bac51c50f58a563a6e3c08e9aa1e71de454a50f18a5629f273fc6cb025239fa84ac779140925b62f9896ca07726bc29589b69f1f11bc113455d8c7215743748c789ef70eac83682c71d1e0d646a1835b049a077c2c582e8894b12942fd4f51812a024431c8e8583de08722aec4fb0fba15743668e848abb01bc0cc855c9e3b09340374e7f8d9612342bc84bc9bbb00d40198620991b24747a04b0f8af624e63e88c08919f123425e48cd8a66278a37ac52b14f5110e31c8427191a110a362c2691bc91b0621786c10bf50ede186876883db1f740cd8f8e83d3070c18c876911ce2f7c2ff89a9094623b440d8ba903da23c43fe8be303d21bd446683b704c21b144678ddf1015233618c880f119a3c6c36248e986e60f920f4c1c306321da44738bdf0bfe10ac476881b17c626a40f480671e3a39fc16c4697828206722aac44d007914ee7bd853b13b906fe0368f5080831a5c0df833d0aaa24e43ea85e70d9e010430b88a72082075c0e6891d1d9212347df45558d2e2a8454b81bf067a29242aa8a9d0bce1b3c0208617146a06dc4538a1f1e222c3c61a48a7a1e2425234bc8e91ffe0cf40df86cf0bce185c0db85551f4623a431c8ddd03b207340eb8ec9123a123471187971f7e1f94246806f028a0d8c48e8697114d377619e81bf0d9e179c30b855511d218e481d8ddd072a42560ed891d1c45377649d8ddca0771b3c81d8363212a43c613a86cf0bce074c6a2848d1d91439e0ed891d0f3d411e3c08a24a0771e7c68e857b0fc923a60df86cf008115560df833d0db201042aa85e70c2e076c0e9891d1d92388c2468d448aab06fc19e86d90bce185c2aa87971a3a) (ReplayFast.packedGroup 6 0x2d3c05f8a3506ca4052419ca9d14922a5c2bd812919663dec50f8f1111e21ff44728acf11ce2f8c5ef90cb14d61704547899312a2273c31c80e7169e28d41b2836d1e36405405e83230d761fbc4198c37195a056c0c540d18082002c34581e901a22a2c5d9857b0f0228ac5a78acb0dae2b9c7794b4f8af604a46598f2891332b2c2c0850d95ce1e6a191c5fd004217ea068c50d01a227a4191907115010c8e06881e906461b5c281859f191a3ffa191c1e90af6034400580410d1604a46598f930f3d0346068850d0461034628685390016010434581e90646143406886b7159604cc5a784610c72170467a88990ed23c4418d89d90b3e2ca244cc6eb11ce23b45ef8ccd103630042fe8f171ce21cac48681c50936226267ace6513cd2d3e6bd89d49133130444c453988de277429589e088df14e42998a5e81a31434068823193ca14cc53140d181a204a428681e90082002c345850304623efc24688cf0ac611bc076852284630104005868b03d2034428682310fca1e5a34bc5030abe14840578ad6846304a428190791966167c863855f0d2e3e3c2ed40d183d215fc83a8b730082002c346891d056e092c34581290a0641e4191850d0b0203442bd8cf50b6215342a585b50a0243143b08965016e003428d8b4f046211da67ac1e90afe0104005868b0a0615ec28683230c723d3c70e8cf508e2147270ec769060638745095077849a040283ac00b03d215ec3f2904d0a1a1e047ea504d8afe3c9c3cc4ebf923a1e3c15b84029ba70a440d782068a1b0104005868d0d1607a46e98e6d065e0114281850d0082002c34585031d7e1a340f48dd3065e0114094904d0a0641e42bf891d16e60adc8918ffe9d7f07a46e98ebf20e9143636a8acb0b020654085810902862e9c28650759cda43e2826c79f070a2dcc1cc848d0ac641d463f81069d7f0104005868b03d2374c75f838516e60e6402e857f091a04a425e846f09da43143af90889d7f0104005868d0d1607a46e98e6d065e011475f904d0daa2b2c0ca810b0212050c5d385030a1b14042b1855f07461432826cebf0f3e07a275fc1e90afe3afc020800b0d1a1a2c0f48dd31cda0114191863919ea1da469d852b0606284a67ac50311ce23b45ef881b121a33d4222850109a214727f4c12701093afe00581e91ba643bc736c7d5033639b26e9c1e90082002c3458dd31d7e3fa43f28fff15ce3c9c81bc57f0f2d3fa67f48ae71ffd3fa62bd812919663e4e7938ffe9d7f002c6e981e91d7e1f947c98acb0b021e6a7c9c79903d13afe0f4857b1d7e2b2c36b8fff032e047c87581550b42169406290d904a60d7c3b182cd0ac612540414ebf83d215ec3cf4dd383d23e4c81b8fe90016374c3f28ebf0f2e07a26e9d0371f2607a46e98fe98d6e2b9c8264dd38082002c34590371f263afc19181e90c7204a46598f27214e374c476881b121a11147f450379f263afc19181e90082002c34586391486286418a876911ce2f7c22190ef206e2b9c854503799663c9c8544f939d7e07a40058f930fca1e6a7c9cebf03d2002c81b8f230f3e1adc7c9904da14e0104005868b0d1a011419186391ba61bac31c88e711da2f7c666881b0e56138c67ac6390dd6110c67a50379e461e7c8548f9380d23bce08f859f21d53afe0f4891d0af63bcc1c68ebe9de7002c0f4857b0fca16045e44ebf8f023936514852b14490c8e0f487e10082002c346868b1c9a3afc19185031de60e5417182eb05923e4a779c5031d7e0c8c0e58f930fea40dc466844d0b6a3bca7c9c3950f3e1b5456586d71ad2032483a849510c535a608f8d691b693afe1918395123a16040ea904c9c9b0c8c1ca80451c9a1e7c56580cb032a042a726c819072a24743c781d5056e399c5a7824b040d356619480cb032e22e2659c4f5119d2fee3cf8ff501962b2a3f0c1e90082002c345868d0fc21f9440c4bb78a0211da40ccebf1b951f862bd84730746140c2cf88cd0af6157c2399079091a35147bd86d71596162c08e82e903963f323c6d07911a6049c8858ba707820efc7b745118bea095416681b503ce187c7fd86e905e20eac5fe41e98f1a07a45428e4d202507a63c6863903d2401c809878d161e002c02090130f1a07a42888aa30d1a3e542818d0917f63a5a288c639183629220f4c0410f1a2a3c54b88e717be110c551800b153a2edc31c8cb311ca2b3c5ca85c10d72404c345868d0a7a140c0f48a1f0efa071451a851120f22c3c50f832f0336011408581091ff602e406990b105e63a0c7c9825507563562288ca1f12a2273c52490cb06ea24fc74184a1027a14442bb41e98082002c3c68aa3151e2a5c54e8bdf176e06dc34681e90646206468441e98082002c345859f0f1a2a3c5ef844315461a343f0877d03d228d23c6c78d20ed43be53f8f518a5629927a7ca7f0a72279a3c6c0411ea243cc3c6800b0082404c345868d0c721de487787691e9e394672889ea9e9f167c17d8f4ea1df2a6c476881b121a11148614f4f833601140858109015203841818a1d0a061e041138a3308a2113401e8bfb18be07e60fc8f4e920b241411a50ad86060bca3c6c78d20ef43bc8094bb394f614ac530478d8b3e43cc3c680411ea218e400590131766374e5538768976723b440d8c25121a111411341498292052c172478d8f1a3f62466cd51206d))) (q (ReplayFast.packedGroup 6 0x2a5d9c29b0a0610fc29088c91df2317a563c00b0c722ecc3e48ac7148e306c563800b17661f2452388e5159e23b440d8a950c72140c8158521088a034c30e86e90f6a0eac6804ac7a22a002c5d987c9158e18e4626871517d6140c2908c5f01c23f6a5f5c6e911da206c31c8beb20550e96402826b074931360058bb30f922b1c62687b4996305b40bb8108989b0eac013868b0d1a002c31c85031f7a41e421f8521205601f40698c5f08e20a3462687691fb60bec5538785039608d2626c8e5159e3132640c55f0bb631fc0cb80ec989b1df46808a2097672b1c0058bb30e2a2f3a600c5030abe05c42904bcf8a72140c7c285209767009c5638bb295cb12345724bb38fce002c3da83c5078e317c4294b7d878a0f1c4e64b4f856e1002587c3c5087e317a56fc4ef01123ee462a81418282176a563c089004e002c3898493158e2b7c4c886e70ebe2b2458787c918792c3e00580270d161f9c277845120892b7e03584bb18a92b1e249800b0e26022c35586b10ebe17d412b856500d24402467cc5d1525034638583c50f65009e00585b301a2009c00586790dfa1b1c6f88879119d25b61e58081122b142c88348cf8a062bec67548798bce3202013c00b0b66009a3fcc16902824172013c00b004e034419e87f9001520ce86b82f08ff31bf4363874d8bce37dc273c6ad0372185a068c74d01a2002c2738d070ff21d0468b47f984a61c2c1e48d65119e1ac2273c00b004e0344005874d07920f2c86c84e7001603443a683c9079643643a08c810ebe124c88690f08e9b0344005874d10661fe448a8d0690670344005874d0f7220cc68387ab05263c542a58c089067002c3fcc7b916f91f8646e8c808e9b034439cd04f153d1a460078011112118162d985030ab2148427380270e164162247d02b0a0616cc4e28520887f16cc12d43a18792311c04140d180161bf439c80d084b705dc29042478be6125421f40d181a21a1c00586fd0ab21f1459041e98ebe049c67d810081a3002c06887c70dfa1562068c1e9001618e486e88e717c60344123891d1899091e31c800b03d21a44123825b21ba239c5f180d1025243ec0378f610dfa0e8456388788743142c08e883284b7002c37e825b0bea1ab435581b31961096e31c800b03d2091c86e88e717c6034437e825b028e05446a38f6121ba21e42858d8d0dfa0eac76386ad0ec202dc0698c3e84b707a431c90dd11ce2f8c06882471ad62c3a123c1e90c7243744738be301a21a44094800b048e1ee487f891d2255091e0f4863921ba239c5f180d10016096c3a6811f0016091c88d83cb1969091e00585b3048d096e00586fd1ad621941d084e704b61eba1d0c00b0dfa0e84035848d22224334358875f0ec21f8424743a1801601bc08f83a1004e091c1e5911a87431ea42a58ce10ec23482123c00b004e096c2498fed0ac9034600586fd1bc2181406887b909ce1eb43d785b9048e152c6264247a01a3854008809d001a389478f8d891121034600586050dfa37840f083a101a2139c3d687af0b7241a4008800d10f1034600580d1187a18141d086fd1bc207847a182470ff216dc2dc89cd002242023fccc7b004e21e480c87f88c0b002c37e8de1049a2b6c35686b10926233c1d583c90796003430248cf99de009a0f4c00b0dfa07a439cc7410ab316cc3d6427f8a1225b20f4c73900d2002c37e81e90d5a15647b0806b04fe233c563d11b0b7241fc68948cf80d2095c85c8fe7106507a62ac873900d23d840f4875f0bea14e43c2800a8e7307a439c8538906716cc2af473983d2448400586fd025209fc34890fb00de37842ac8bb30e72320435686ab213609ac1348495106621e63a288f49067142c73f800d0b72157a3a2c77d10f11ce6005875f0be61e122acc27f03d2002c37e82c70e7201ac034811f1e3a36d477083cb203e09542ac84950e891ce613f800b0e9a1ce4419474d82521bf4037848d119e407c3a687ae906709fc094800b0dfa1a4487d806f1d1e378412690771c36002c0f486fd1bc209341c3907715b62b7a13fc1e900162ecc37e827f187a1f1c563883302a605345e78b4f0d5a1aac2a587b31d8e0f1c88d4833987a20cc2c74ac787861ecc2a68ac697671ee440c427f83d209fc590474381be00e213fc1e9187a002c37e868704fe1d0c587815102a62d3c3568de5067e0baa587cc3d0016163c5878833891a3b323a1c687187a002c3a18833161e01ac19f9104961f30f400586fd219a163c3af85f5091a1ac43f08d4684ff1a1c0f4800b04fe30f47b086fd161e05440a98c65169e1ab46f28f4d05d12d3e3b085f503be40d2587cc3d1ec21bf4866858f074a1d842fa848d03be1ac41748257018e020a419c2c7206a30f437e858f09ee345c86f427f8d0e07a461e8743058e002c81a90cd0ebe17d42f9827e8fc31ea479085648f0b16cc7e680df0a4109fe1638965018e049c7c141e9801603463e286fd0b461eb202dc81b199a1bbc30f827f0e590106126907715b6234a005c0d10016393a010c0bd0041002e0688aa103d2002c7368b0e801703445248041151e2a5c0058a9d1542264c4a889cf03d21e1c34586390a7a20cc35b8acb02661f8450f90cb1e22314c47381c517be3c5c5358323085e02f402d8e8306ca1e12419ca490af604a46598a6b1ef6287c865883313da) (q (ReplayFast.packedGroup 6 0x29ac85789f713ba28e44198bd106390fde1fb8e1f1d810fde70f8a2481c72e44013c02707ee038c3db8ac719ad1d365008a2f15222a2450c8a43170e1d32496c7cd0af6379a071c0271986038a23cc6cf09cd038e01383f701c626043e6857b18a21e5c13c8479073e052c2ee447998a215ec4968b73163212d423c8c549303009c4c08ef89e1729947858fae9df3009c07183f70d3a1a0c75990f52082387c4f88a211dea28568418e6493c728fc5158a15151e298453d89e3075e37f277ace1f14593bce52d8a6b0c4a2a12766ca2b13e2420c5104de194f62a144fd9083147931d60f78c749b331f2c370891d0dbd038e6cc80e292b328b43be8a94903325646b843f7804e330c1fb8819004e3784281869d0d12148428e89c50f86322464a8ec79fd628ca64ac77d19290f361e68eab82da3c1a73fc52914fd39b628190d30ab50b0e732900119c61e041618a8e9ccb42a454e4de19b32378270ec297040d386e54d86eb154537c6044909c9bcb12ec3734de190320fdc80790be9bb31df451a4db58ef23f5a6d6c1db1bb1349e2f58d269b3326040134d8da12e2a3a071c81901c535ee4fd8eab147933c66788a249a43003c7f943f7804e0fdc661c67d0d392dfe1648b7e89cf179c30b8fa303b6074c764849309ce3f9c661808289cf1c6c27343f7804e260440c80e3004e0fdc4c0c6890d390fde281802710321a3c290851d119a11344e287650ed617d48588980858b10b452d40e38d1e140c013851d089a114446685211f7a34a43b280af01c6080c85886a30d520fdc1e7829d058a09bc13882e89a0f01ac036848d0af2348462a48c3918631e267ec7c30f621eb43898b7c8d2300343484cfb860a0aa443f88db11fa30e468f8cc71a6e0ddc37783791ae933c653289f71d5628e2626ca590a522a0a5f5cbd118b92ece0d3803a9033009c341869d8a061a7429047918a52288a3c2c3b914491ce62818b8f0d3b147414080ae8d2f1b8c81b468b85fe286a1f9cb8f015f156c77a8564804f02bc19e83f31462009c54c8a930016179c39c86cf2062185c52288a714360d943458d9514051a2e2f386cf0c2e2fac0e6891d1ec2238c764850b091a0512057c0af00162b7c39c40af8a0602ba2a7c91d0a9e1b5c84640af8e720fcc057800b0e2a1c4c86c80270d161a5c40c8d290f0a1e3c34e478598f642642af469d801604a4389871518991a5e39c83f3015e002c38a871321b2291450d80af07e628c40058bb30a42038479f89e91502299c1ffc3ad1bf90f463be8a9e8043030401040af80161ce456f8503001602bc2ad848d0e72157c5648c7b004e1a341f983d10d2e1a745658791023a238c1ff81430592072c17443ff87e6002c0578ac90e72157c5228a3105b60eb463d8a6715022a2c4e3898b14363fc41b28dfd07fe27a234ed07f19de43621ffc63907fe14843c2908f01a631fc35b82f30266219c5ef8be30bf617f401082d68d2f002c39c8c7b0bea1a743da90190d2e1e7a057c739123a1b5c1f9800b015e32cc84d83ff21b102be39c891d0dae37841f98a450016299c16d8a81004e28c42f987b5075602bc50d8dfd0f0a27a2057c00b0d1602bc3464c7d95ca264239cc3f30e7130fe37281d10c2d300651789f118b6288256bca39141631f44ec47f995221d365218c5d14011a4e1d68c3e887f02247fe43ff887e351a1f9c50307e6009c3a6868d0d9e179c19e8617114e2584359848d07fe0516711855f04ea051403743ff87e6009c3a6868d0016179c36783ff067a185c45389610d5a1c54349891d03a2038a3a6c3f300161d3419e86cf0d022fac48e894316411d361f9800b0e9a1eec2bd85dd05b61c4c38a87f90ac21a644a1474d87e6002c56f85030e9a0fcc678855f0ab61a8c34c87650f3e02cc6008ad699e3002c3a687150e26009c34583f3123a1b5c0948cf1189b34a4071c521189a038c62f4cf1954e393431c876911ca2b3c29080d3188a1572626d07921c51d361f9800b0e9a2b7e3de8cfc8e9b140c3a644a59ef6123435544a1894212923a6c00b07e6009c34580af00160fcc013868b15be23945678aa70e9915762ae8a3895bf18e43b48aa7015f20647de90790a42351c6948c8500720b2c0578d410abe159434e891d0f260754834474d8a42351c0698cf0891f1f246cc43f380161d3438a83f3091e179c0138d070d262b7c67d474d80160fcc2478d07189a1d343d687c9205131362f3833d010e139c3058d230da615f408c8d2118f615843b1850b0d423ec4040474d80160fcc24785e7004e341c3498adf067a18e43d687b50f920eac3a68c4d00fa182c2be8c7b1af636343b1850b1f86158435081b50e89363663d87650abe02cc694907a9af7437447887fd0efa28bc4f88a0914420dd46d64adf8e26124c6598d6b15bd0ffe38983fe9a4335ac717855a9a0f002c1f9848f067a2fac3408d6b18f6341c22f902a9a0f140c8604d0189ba3be21f9c48f16420fcc00587150e2633ee19e8cfa961f31ec61e8b0e99f7179c28190790a421d9462f817101c600e42b281ab0d32185a587c49518f63f447b046078ec2181c17143f3804e2c842818b0f08a2308c1f944e78bce139a677d08f217a020a587c00b0a061eb43f38d47161e1482659c49312d13136691874c97d7075c6ec4ac797661ec2247cac7091e) (ReplayFast.packedGroup 6 0x2a34551887314093ef6770800f1fba3ef26b4c2c7071635a483b88df010602041e94d69923a2d3436a8d68a02b422c5514b1f891a3a3a3aec6e71bca2c7a27bc4f70eb9403e2f382c703a60992469c60311a53ffe1968ff29ffb179c368848d214a43146529057090a159409390c89ff319fc19584b89fe70b1c7478ead05ca076c065806e811b179c367808d1fe3185c09486129fd72474126906720b63f6e2a9835c9fb30dc46ba4dd187620a8c1f340b3816637427ebc677103d3f461e587b09a3b27dc18890d71c711a5e3db8d1d0d2e3c9a7e4c7b7113322647df4fc385461cb27dfd04d0f2d3ede1e58fbc9dc33edc16781271dc13ef60928cb512db021c2dc834f12d93ee63448344869f12541a74fb78e2a094c1d085f3092a1ad22dbc5b70056124c3898ca11fda3fbc2b28c3d1bca0d543584fb1987a37927d7c4930dfe326c65080849f270b3c4388eaf175a02da64dc5f319351f8624990ed0fc13e4604381250abe159425688650b1e0d7c0a8898d092a09540404f8f88160a342024e058efa38127c4c1d91d1608ea145c6cf114e13c419e8616847f24742af423b847e08ec1458206903f179c40f4f85864e1dca7c1c32b17713dc631d88c31a3d3d3e5248c2d13d93aee1e28eba9dcb0ccc7724f4d8e161eba459c00d0022003c4594ca7866a329a7a1c5e70d8e37da168c015002e0b42798c4b50a013ca615b81d70e893c860c985dc87fb13ec1fe4bff89ee2ffa77cc6bd038a17f267dc6b919f53ae61a08eb8967b1b3c59e4ea18b6a3fe23cac79515f119e633c8ea09d7f0e4c77c45598e1a15642f68d0d17ea1eb42de8ebe8dbf1f443708c290dbd3bf638687c10f5a168c2f685ad0f5e05ec75fc07d0c6e01fc14986b51bee12bc7354d498c02352267dc65319f51e367b3878c9ad335a4037498d824e263240cc2fd103102ce2bd80b280b718ec02d48c790663afa3cac795118d2bd63508af49df301a477e4cab80da32aa77bc17b20313bc600b8f889ccf005c7784de98b663bda466c763119936160348d8487431c541d0448f8b5e123a6f3c2b71ccd346e284907899fb0b247db4cc38f923cc2630c5f518c132061a090e4987f0f5c77c4b918b3e330a068c7c701a12cc62f58c3e961f0b4c7f849e78b523e42488c7d5122127063d58f7090f31054598483384f237a20f8c7ef10062af40f887ea8e8b0cbc4e0431d812602541f441f18dde07c430f427b8dde009430f42338dda2af2058c6c710f1023e013808f063a1ce405884f10d3a140c2908773015e37ac26683a308fd02c6013808f063a1a7428187391d66148428e87730eda02bc22684cd091a1d141d1847f01fa0cdc07682331a36157c48e87930f1e092c13d8fcd0d5202c46a047458bce1b3c7248d41016206ac16847398f9a1db227ec5e70d9e184467e861289e3179c36788a70c2511b651c8a0f05fa20ca234c9ed143e37f452443b98a5a279a18ec08f004e038e3e58c090af62f54059c57f0b0224745d0879904e21d7427884fc811f038c281808f0166179c39c88cd0ec902ce281808f0a42038c013851d0bce1ce43b280b105a206ac30a861308d21b4c6b58c80811f140c01383b905f602cc1938331063a3bd43b685210a3a1f6406984451cca410470f86eb13e207bc323808e863b009c3e1876c8167140c07180b30d3a233460341b1863a297a059c3b908da02cc5348b91143902ce07180270362140c2f38b0f0eca2cb405981ab0e8911b60d880e3004e379a0d8c3b905f6140c07180270eda148428e844d1e421f8c05785e70eca02c47e681ab03621854309846d0da61a643da83ab005208e46448ec7191244543be8a21145e27c41ba81ef05522062790c5030a3a113407180270a0614842f386c70eca184c05881ab1f993c7e78f864d0c8a280278fca550c8e27d2189ce8b03b208fc11d82b1040d02ce28180b301622e9c1894e8b83a63a2a784c52d1451379e6f38f089e3707641958e8b047e08ec15982069e13179c36386110c26400c71a4ef985860c1c4ea4de78bce1b1c30886132006075c0e68ec89b47074c5964cfda0062b1e8528ac685430a844794cf18bd2184264ac3351655038e0718c951986400264ac0e30a061474290877d1929330e2818c558a42315428e4c9599c631563e089c497131f6c6d149d98f821db2161c2fd06022762071c0e3171233f45c482c307720c9c1988c9497130b0c5c48a33152a29a45418a4715360ee45c88a1d06560cb450289eb075a308e5f58f369723291c5418a3306ca0ffc4f583351e712e2688a8b8907720cac1618b91145235ec53f4b9185862e241dc832b172237ac013850317e2308c23f877d0f212e466788a6297132e243bb8b0396061df45144b8985860ee419a8c9496071df476047778efa2892161cc1501c7038c1dc8959130a0fdc6848a3314d22a8c523906d16060b0c3bb8a1c96070cac8454985864e0cc47e340e392b2038c1fbca830ef22a12071c3b901c634245198a69151a2a8c523906d07ee28747e487779bfa0cd44f543f79466140c1958a050c8231740f7886b10362c0c310431d863a28921dcc0270ee5038e071877705f60cc419983f7150629ec5148a85142627ec784898507722e223bbc7d9004e1dda071c7d901c52e1e055814301992b1e0dc86b293033f6485f431d94d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1448e854b1b0a4142059c1e909d21a0c281877301660b1c6f587650bce3fac228844d0a060b1c3b284e7007a049c58f85b50a36003405b82df0a9123d62f589a48a93449c1af446d8a42147406f844d0a9226944b240b389d207a4341877301660cdc14582fb0e3a140c23684e71212242c4b282cf024e037c29180b7088a02e447a8a97140e287c7738a8e91eb0d043bc88f4921717cc24a90650e023bb2484c50317e2148468d874291eb29a454a894d143a291c50289cb1f6a2a340f7842f1c72219c5ef8be316a6377c03388d08f0b107c11344e981661e1428182c703d20a2c19e84e7193613a42d885b511ea1de472d48f991f2110c29889e091f3110c52748f5a03223d44e686e904a6040474786cb091a1ac23c2c1e9051602cc3c28a49140e287c551837514b60c445358be1067a2a3a3c2c1e905160cf405983410ef21e12439c9650f23037c291478594d22a3452c842d1f690a2e3e58898816702cc5428a6b03d21a143c240b383d21a14059834517aa1f2c14587790f211fe64b280e515ed1e467018a68816707a434280b3150a29ac3c2c3451b9113a61638c9b0a0634a43b28b1f1f5e020c0408cea816707a434283450166110c14544e7859a38aa0f1c1e3047502ce3e580b288db3f5c603843520c1110e2218a4b0a5a276a221c52920850d5e281851d0a420a044a3433d8a06179c7eb86c7200635941ab85650ac6419447c428b8ef22a0a0f4c1e913ba110c1458de1067a28d46fd8a9714922a745038c2313d90cf64ee828b088607a404785911c2e241c48588690ffa1fe43c886eb0f0221ca145c9dd03d20cf4816828b20810cf64ee844303d2023c2c88e17120e24244348ccd08da1fe419e867d0f0911e623e847b0962140219ec1e9011e164470b890710d22774850901508862424666846d12161ff43c886eb0f0a0cf423c84e90d6e139a274cc010e5613a46bd8a828f0b1e143b6479194fa290480d89ff1e6e27923c2c4f10fc511b6732904d21fa11b419b904516563c7c3758e1f20ad110e4ee81e90a061e143c88a3520822a5c5248a9d140e41f41968bab18ba0c1432382a903de0d8c6948773151e219c4358bdf1752206c2218621042e346c22281b721223d2a3c8c78513ba07a404785911c2e241c434879113c60cb43b989fd0ff31fe451749fd9c2e242c3fe890718e621a46438503142a140c69489fc942b290480d89ff145a0c141548da107ce034c0bf852308e204224fec5030dd621cc4fe906d121927f651f8c5d13f921ce51089f110e628aa4f1d04d21ea387c77a8a1513e11e460f4808f0f0a277433e8bab1be61f8c2d885e70d9e371c6a090c5035607742a590228f0b27740f48785205a410419687730d1e0a2e2f3828a8f0b27740f4808f0b221e1434780611bc2385c48388690f2211b23c2c1e90f0a22f419687e30ee611e619e84788f0b07a44ee808f0b22385c4838869214243f4294846d94c61e1423649dd83d2023c2c8850320ba1a245e18fb91e1611a470b8907121621744348c730ffa38c456b89e3182e277256bc1e920ba2f0c7dc84690d12023c2c88b2b195e0bec56b87e293bb277483a890d088a148c069908185e636848494469946a37ec535846915092b5e70b890710ba2b5c718ca2914be28f44f08a1306ca30b256bcad71c2d27763c28a3913ba283c7188a2495af179c6e38d69036e388c1b18ad69c2f42ac8404ad7920e242c42e87fd15ae0b545048e1713a942063c090930f4941ee6da903ea0b70fdc82d90bea0f319fc1958f88a0eb4114520505d83d24172838c52914a941b6222852301be00e4221827ea0bb396c74d905ba08e1e463c08790a0af288c23389f0a09b387c5105045a036279450b8dfd1459408e13a8e22a02b3c7c54889ff0cbe294a7f5c47b08322722750c5b10b6a003c7504eb185fa0c144f74d6f85fa0bca6b4c581123a2e7c6b7494781da15920f4c50303d20b1c6948c070eca326c6b48ee92216049c58f8ba70b6a0034665825302023a3c1c3848d0eba1ac20f4c1e9208a2e5a301c27703c907a63018feb03d20d0447bc7792045180e0f486030f0e0fdc3bc8dc8914309e41d4477584f21d72301c1e90f0e1f8c68241e99fd61dd40f49014877309d473941e98772226428187611142049c3018ba706be44240f448a18bea17cc4b243b9a09a226428187651bc20ee46e48eb1059e0b3444788f7114222444a38872a09b226428190311a82326c2fa896501be049c3018521174e442408047758eea411470183f6a08b226428190450ec217cc2fa8965024e180c08081e906b6094c2da83d28c071e4c793848d0c05411628190310ec91dd619a90450fc61dd452c852907ed411619a85031a0a1dcc34490311a82326c2fa896501be049c2918ba708bd40c628182cd059e2594758c49520622b2c3c78eb0a063091c8948cb69fd73fac3f19031195e140c60382cf059a179c6f9804b0eda259419e8495084a3e8c6528d23029a047c0a885650a36040a818cfeb0fc6329c6574ca58bce329481885629fd73ff42f386cf1e4e3fac3cf4fdb9fb6419a0cfc40b0782067a81bcf470f29407e2498fed0ac53ff680f8ffca063047c6914ffd8bce1b442468ffd1fda4312814c3331655407e36891109bc329f46f08a7e963f049c3af81e9163e159280cca95148e) (ReplayFast.packedGroup 6 0x32cc7f68d6b0ab5067e0ff808f0e4e067a1a4c24d0d9a1ab2145c71110ad067e281819f059a3ecc047419f8a06023c1a4866503fe067c124862505160d4c5839077001a20cc491435386a61c448514353932a12544c8434983fe067c047854f049218941a484cf122a1e144b686d3092a004438889908693023c2a7828b867a433c04041ff811e17b40ff422780d621520ffc349044e0a2c047866b03fe1bec12a834b0c621ab426781fb0d8e0f043014349844e07fc145808f0cd60d247f687e08693023c26783c106a5089e04785ed0692023c113834b89261c3c650422783fe0d247f682270eca0d2c0424349811e17b40ff870506920f041df800e8693023c4a386650ce61c141a486038a060b340478cc910ca003c85986031245251e0ff8349011e133c1e088c78fc61db2432ccc91f211c160ff808f0e0a0f0443284ce8e0b1c14432c503011e19941a481ff10ca049c1aa90e318f63ec456d4865811e19941a481ff0aca157c25684951f62163c6fb8151131a438a382c34903fe023c1a984ce8a9f1424285896c86a7049419e80810a160d4a267c41f00fa23243184353811e33242af856510ca12b424a858f12da054416783518a9226321a4c08f0bda07fc0478351059a3ecc16683490a9e09543cf835f023e2b2a1a8c22706a214247f380811d660f4a1a8c2270eca0d4c2af858106a23acc2678efb0102332a113c50b219d07fe113828b122a023c33585ed03fe1c143178459118d07fe047866b128e0b3437d81fe928f0a2c047866b128d25b601d803d0c69251e48a834f0f0a1bec46e807f132a047c7f38b7a9253116456149278f9e2fba113c08f044e249c4948fb10db6023c4948227124e3ec448a8503069e248c49ec011001e438a494c08f124e17b427349278a062c1c49385ef0be2438a493c765059a3df428e481985522062485ca6b14b623d629889ec918f311c0424785922a0d3c4918011001e00f47bc88568c0b113c73341ff8c6207fc0d790db1e31139e2bf8f27123a1604565824d1fb50d361a687631f4a1b5424690b70f3d0d363b28c8d069a1b5c3cf44cf959632da20fc635137218ba113c08f0bca140c47a8765059e3df4113435789b2135431742ef88723c9a047c08f172202ca150c4cf0bc1092603685791e81023e059859f011e067c12487db1b260a841ab42498166167c04785030a3a067c12482c70eca107c16387651a522c7c77442498166167c047819f0a06148428e8b970b620924228844d01a6140c2738ee92162442c167812701be263416183ab0a920bcc1b1886717c60bbc4858f4e849302cc2cf808f0a0614741408565024e39b46b58249033e18145cb844509ce3ba43c28adb0d6a1adc37488c70ef22a5c52d8cbb151d231e52c8a9519762a32302c5030b3e147447a88c7089a181401e48c78a06167c28e8e6d0502231a485c77913d5242654b8a9d1492287c5038375055207bc40c41018a920404166808291ef0b3c60248c78afa35ac408c5e7049a348c35947959a0a1a3a34bc06d095e2bba312cd6b1e8118161678c06869f0cf40928915196a020219ec08701120d3a0cfc7cd0af631447df8f27096a1762059c503016616cc047819f2056148422889c50f6e0cf47708c5e833f02cc0cf87bf0c0a1db20cfc0b30b66023c0cf8fc90b6e02cc2d9808f1f920cf42818ee119d50cf60448fb6833f02cc2d9808f0a061a5c47a8ee1033e25b4675419f8a06301c0158353174d02ce0cf808f0b2202cc759833d124e261469887730c72342454a8aa3140a386c8378c748b63287c3bc8a1c867b02cc0cf8eb320b507a603580690dcd06c649e897f137620420cfc0b303d2249c05981b1033e07a415085b10b6a0d0428184e712ca1fe464d8d1b20520b1c21388f71f690a86281851d0a42114422684e70a063f34858910b077e26320f4c1b10166140c19e87d903d2242c2d884e71b260a822d8c5b50b62442c1df800c85430a8447d41e98a06189427381e88c4b140c48441e983d21b2c113910d00790cf60d8833d0166140c5cb87950b6216d427386248f2b0cf40d8850309ce231a19ec1b10166140c60388f5067a3ff416781e90b6216d43ca83bf204d1e560d8850311ea0cf47fe8c07059e07a42da85b101663cac813825301060d7424a854d194907a628181e91cd906c675980b2833f02cc198819f03620dfc5598cfd1a620aac3ca88c6836306c43cac0b3055616d42d883311a62067c110850309ce1e54312c3f721460efc129910b1dd217cc24a8adb0d6a1adc37486250ef22a747798a8e8c4b2a3454d862514b11e5605981e386622ee20d8c0b3033e0cc46988e6d187a140c27381b10f2a0124463868503c5231e2818bf1016639b47d888c71dd22426885812707820efc5d38cea918f1e147d147958a06139c059819f06622e6c6038b2b0fb20b3c7368ffd03d3163c08f90e88363140c27380b3033e0cc42748bb90a4224245f880df007239b43c28fb11f45067e19887cf12520e145f78d93123a231c15b819e81c71f3c3ca8bee816702cc0f480e31b32251c0d849db83de27ca0d8c1b10d06416a0d8c0610ee6256417d81b11a123f7a4e6ca29147a31744fd49a59466291c62e8a04928f07a45b480e3816607a4071907b1f8e13a6342834481c702cc04785b50b6207a43e580e31812)) (q (ReplayFast.packedGroup 6 0x291c3be8a2089cf009c3dd833d09ce034c2c7877d004e1eec19e84e701a6163c3bb8309145a2ab44728acf0612034c17983ab1a8e1c5471280e11fa5163e1848a9514661a4c55644e7971e009a1e8ca2f0efa2a6a1aac0270f760cf41aa877d004e168c2818ac513a50d5601385a30a062b143dd8c8e867b3b847de8fb7202d096e63582e6824735e414d87ac805718745b18c1a804f00ac2d9808f0e1a1eb43e1889f00fe009c6428852823b417c47e40b1a06a3e9a015c11d005628c41e8811d0056299c54080b1092637a422885b8816300ac08e8a81004e16cc86c8a3114ce02c45ae8de901c205dc24a89e91a8e2b7c0918a4507fe286a058ca31164a29141d690d914ce140c058852914ae2f7422689e902463eea058d0d90a06096c6a3402b823a009c2d9833d005602c44c8402b867a047401389910e26124c5d3802b0b6e328408f812706aa24a4471433d823a009c2d9833c823b16cc381893d1a02139c28188f7174e2b242f389fd023a163a47bc5b30e0624f468087ad11ee1f1c6a384e70a06124c5648c3d1bca324249ec4e70e0616cc49e80b18e2602c467c493d89ce1c0c3898493174e00ac2db8ca1023e049c1aa80851253237456d48f79a0210fc6a344e78e0616cc24984e71bd2114459047038b66009c5e746a383f61c0a091c503209234a4351812321c521964e68a7c8d4b003449e469d8dde1a722e1c1af04010d362e18730867b139c86c833d07960d34432458f95ca163a273c71312521eb21a6c125196a0d3404086a511ed0d36273834c9253124c6508fed1fde32343c7824d0d6124563a281a7040d233e19482e290cb0f2c3da469d83ea187a1b3c367153228fc544436798e23a04501423f847e2a64544865514a908fe494891514ad009e2d98027011e01fc706871905262c8c66b85030bda2aec6fb86b50cca3ec425786e70a42157c0348c7e804f16cc01380af878a37b2013c23f004e2a7c2d980af0792413a057c7b10f6a1c2c3f340278b66009c1e287bd0f61009e38a8d47004e179c3678df6804f16cc281851d0d3a16cc1b3823f15023b845228a3110ca2a94013850314ce111429080af099a0e8c23f88cf1406011460c48cf9526233c0f7886b1036188234ec23f0b662a04770869d10cb1c546a3829714ce166422a85b98a52295a11fc5b30e2a16e40688d470f5a21947a1823f15ee14ac53e8a3d15b229ea57bca631472298456cc63d183508fe7708e4d0b7208fc2d9877d11ca2b3c38a8d470756140c0688a47061232e2432c5ed15761d046fb45b98b661c54432823f8b663b841b38adf0e2a2b64013823f154a351c1d58b070a062bdc2dc85330a56148406f89e095ef16cc38a8d470756140c56f8d29154e2bdc3b44b078a0628e41848c1b15ef23945678cb88b73021c2dc808295b316cc38a8e0d0bda0a5c31b8455164124a6327892895af20bc0e343678e162c4a11fc08701161c542f386cf176a423c84d8f6119de3f9c11f425986ce0f8c12c8342843f0aa410f4ad58d9e371c09486168c6719d43194ac382ee1ed255dc0870116227c2f684ce9567011411c4a41933e39bc4cd4a3f8cae280250ac8331e1927fe30e8a9493fb02242498c8290cb21943da49e5867608da4f1cb0f154e286a4eac303061e27524eec32f15b109161e48244932b3dec6a28f0c8f670f1438a87b293233edc86c411998f6156c2af848d0232237483f4123824615920e8c5eb03a2184a4c6c63d0c9229424c2cb9f00de1e7c13a861289730ca425c4947951a28744d48a049253196c52849158ca22a2a44cca9b0c9e2a32304ca9b140a316c52341298c1204a2432c7ad078a1f9a42ac2cd15a91f865098a19189628323c2c3751d0518ce0fe86328e0b1c145094775830e0f92382c375157624fa21dcb2d1b620774036843a8b73142424a8c8288b31c4435a407f811e067c03f85b90796227a03fc19f0b6601fa0ffc32d12f901fe0cf808f0aae1c1422c885500fd05260a481a080ff023c33285ed03fe1c14047819f0aae1dd4386807e8eeb067c04787171fda02144948cd717e11c16047819f0aae142c0938ba48aaf0f24706445988b2003c1a5808e88b3067c04785ed12da11642678e0d0021116638b84590c5d07fe5c8819f811e17b40cf85b5011e067c0ff866b09b61c1428185568e0b2d0c0074557811e07fc335819f09b6107c22d84cf0fc21dd44b241ff833e16d428181ff1d66067c04787050cca155c3c288558696003a3c2c08f033e07fc75987050cca155c8518eb30cca155c339820121751c1626d841f08b6418a0ffc19f011e07fc33584db0f0a2d0c382800e8f0b023c0cf81ff0cd6136c37d88490b6a133c3c28f188eeb0d4c47b44db89b6137c31741ff8a0607fc3b2903111311226244856283ff140c04781ff059a3eca382c12502f632d20ffc08f199207fc0cf87050cca1dd42ab90a3024a215404084951c5a3ec435581290c5209fa3bac08f0e0a19940ff819f10ca155e491871104a61ad42ab84950eea0402432c5a521451c1638288c690ab05e40bd8f928fc33d7c20f4705811e07fc0cf85a5083e133c38287858e22094c35a88f7092a00f2382c5a5206600344b646038ba21db21a9c291052a18c20ffc08f0696023c0cf84db09be18bc0458e88833f023c2f6808f03fe067c1a584930e1e) (q (ReplayFast.packedGroup 6 0x18fe17d851f0022003c006803718be1f6c2ea809d02120c1c451451fa1b2003c008800d007a317c47d852b1d32147c301cfcd136a0aae3bf89e68033003c008800d007a00dc31c8913013e006486c86490c862eba00cc913013e18e40078011001a00f401b82ab00321914459847908fa180c7e642ab855622cc0078011001a00f431c803708fa13ec4898c5f171a023c2df85248557244c04f86390022003c00680370c9a18fc44786911e360aac2a88caf11461f5c29b8e989227003402f800f18be004401e8639122618d25d7c355116611f427d88fb0a563a625d6c069049a3bea5d2cc391ba23f641f44b9b876a0bcc3d280d30b22358c0154b9788aa27247f58017082e327c31a8ac5053234e255dc0450652038406f8abb00792e4628d8179083d254e291895301c216fa5b4c5e51dba367a34fc7611d1e38042c5869f06bd2d960ec860f008e11fa5b1c3950db23b2a5aec4b7206a16222ecc5d90bc205340ce49579066054c2f98617096e10544ab806e91a7091c4694b4f9366009c4e74b438d723fda030cd1900c12c962f68cc8963f212437d8e6b0d55018658f866b00c219ac424845508852c8e2968a68963f1c9c58dce9b15092c4e47c8a5e960f0d7c1ac817319952bde6fd8c8121252b7e52c842d15192b261da8a3a947f3204178444783de111c376862292f328cc4bc89fd8f0629da4bcc0271c09247e7578bad06b506860a58169034124565248a1f19ca2a8a0e6c1cd1b8d24361b28de3186d23ce5178a2b121a28b246bc7cb0ed9227613f8c57222d218e35d88d690ab1f346c98d05149225e450347458f361cd636b8c288aab2a5c0f782f489db0b3c42a425d8bfa1cb40d1825d041620da258c7630a0a2ecc1714419989229dc541856914d10f56238804a86271f3411ec7990f2e0e3461442358ce61dba115c06f173e34920fcc7610ec6109206ec0c710c500ee1978045122a08f201cc039065e011408389dd018e064401d80dd03f214942268fcc81bb00ec01c8be68077037401c8045113a00ec6c086890b76404c103cadf172d00ee01c89dd032201141978107018e07e42aa8045065e00e44ee819103f2081c01d41f9839607e4007403b808a0cbc01c8107018e227447d88f3122600ec5a3822b0d12247a115c3131391081e282852281bb037401c8045065e041c0638ac9147e113443140dd808a0cbc01c8107018e2b2451f8863072a227406e806f03aa379c7d48761056e1d1433a820705320a4477d40dd886611ec23b868709da3cc4259879e80730cbc25883d5072a00e446687f505c603cc1158235080100e606e84b10d12002c56483d501be28fc01c844d0a0a10641ca80e1008a1cd462f85bf05621f5488c47358116134410384771bce10cc0374419872a1ef4645851d0f3216a41f7c4bb0b110f564fe823581c2037c06e84b10d12002c564812b065e01141f78af707aa0ac414b82351bce072c03780390866122c226841908490f5662f83d508a20dfc163835f049a0954037803908661cd257bc0e101be0cbc2828039039607e474b83d487df0f1462f84510b762b644e888cd0a0a0fbc799803895b316ec28e4ac9865e032c0ca88b88833141422680e101ba12c4344800b008a1d8420c8d5108ee134462f807d078a379c2df84f51e8927f607080df065e01145648af7089a141423b89fd095217cc21249fd865e2b6445c819513f92b6619780cb01e62b6257bcd8f0072072c0fc8c5f08a211dc276839105c52b2607080df01ba0cbc0228ac901e6065457b8c5f13fa10cc01c81cb03f12bde0458af7002e10cc1038de700dd2bde6c78f12959312c43408d350d12038419780451172032c56c84332162072c0fc8c5f1eba2e5c8098ac915bf14ac1fb4ac98b4e23aa005c027001523ae27a847711d6176a51fc1cb05920e547d444b181c212c451f8ac908a2317a564ca3f05621d140e580df089a146428d90e2896303741978045019603cc55d90b10962113423d4abb802e072c7458c0d001e11444e444b1a16210cc1c8806f056e2aea06ec32f008a19d46608ac901ba317c2298a3f08fa11ec85884d3086a3fac5f940dd8cea0cbc0228cc101ba05dc0c880811172113c065847d08f612c456cc391169e01ba564c1fd056208f255dcabb040e08f255dc08b010e0ac411e807d080128fe1978045117211f423d8195096227f61c88f8700dd2736387841e938b1794333861093231e5c25a85e2927b134c26f85e092530c140f78b1a91ef0e543e7879891c71f343cc87970eef160c6a24703866a1382352c46909c2023a234c3310d4a0cac19a84688d4b0cd481e8a850e723b4a234ca1f149227b4535819f146a0d946168859159e32b40698b8f08d11a4e3b185a918a916e65c285b7938a14722c7c7130e1a117a1f9c5e71a46185c0ed81d31d9212b4037415d82ba056c17942c594d60b1454743d198360cf65b28eee804f009c5c883d107e60cf401387bb153e163c82745b3860e27a22d1c5e71d4d163e19e8ee113210cf601385a3067a2ebc2c742678d9a099c3aa458f867a0fca273c1db0c250fce01385a30a0635e409186a502ee2e3a19ec33d07a3124c1e880270b46140c1f943d189261c4c01385a319423fb43128565222e3fa21aac0111a410cf601387bb0f8a0cf41aa83d1004e1f243dd833d09ce) (ReplayFast.packedGroup 6 0x18ac072808902d623ac610433f8e0e145c2e8853b0a721d1c3af85050a0e02043ab866d0eb619d431c85030ec618dc7b286e9008e020429c853b011205ac0bb81711ae623ac65a8441092e11dc271833f0e9636347328ea90d72394219fcd73067e1da460788ed158e333435b872b1cc91d6e29d85d10e0e1d7c282850701021d5c29c85a911f62f4a3a3c5070a0a02043af874717a61d6c447875711f716643158ac301c9223e5bf8f771c520cfc2478f528eb7140c7614757939218d40fd80468ea330a46e5474b872a1f5460187991eb6285461447478a0e14143af85a7051716ac145800c8e0f1744291851d02f21c1c07245398a7241ca383c2cb16011b362f28667083d1b2e13b81de883f136c20f45d78ec6352a1d3c5ed0e1a0e9c2cc45d188aa14ee29d89e91d0e299a12bc25714dd063e2f684af1cd6063a0fcc1f905c5153e1e0835889f31c4400644f3878200321abc06f0b120adc88c40dd8ec217bc2f880dd0fe90ae628585090101095e3278a72831f1a643174087810e17b437d8a85154214d415c41198df601ac36587570952223a043c66f0df62a84043825702321b2c27c875682332a8404387d104ae19bc2f68707112207ec08c86cd0eb6063a15cce0714b5063e337889104ae17b438381fb023223743a386fb0c5e3d7c0c781fb0e95046637d85ed0eae175c2e884f3001a0ae42a78118857317b458f42578fba1f443a8874904ae1754159866f0df617b444881fb0d560d5c006816b1ece148212bc6fb0bda19bc31882b90df617b412b806f056607ec35584ad0e9734e42ed4257857229241848aa30cde1bec2f6806b0e96095c35686ab04aa244a12bc29f149228d412b81e711f51d2e159866f0bda24ba043c66f0bda021c159874b125f2f2c006474b8df619bc2f6874b0c611d6e6b58ed28e97021c15982b90cde07ec37d85ed0e961aac3a984a912251d2e46e874b031e34e42f042579afa2f4451f40878cde1bec55087551ab61d6c2798257001a021c47d81fb0d9a1bec2f686b51227244c42440878cde1bec3ad84f30eaa1adc46e84fb0d8e2a3c12b800d14b61b346ad85ed0c62063c32a81fb010e292460d88e717be30bc53542578bda1c1a043c087125e095a489c5ed1cd6153c489492f9e560f0420349139c5e39aa47dc66f112122ce35b86b915f22a8a2b7ca6b0ade29e2451ca21145607044f848918bda2d42447c5ed18812136537865313f12106530864f14c9090e55989e48277113455d4003837a000c49782d50276090a1d3c3a70d691d6619480450d02076425c8e8b1f122d54165843512d91d162de85bb00191c6e018803305e91a7e24787c11d761a465d8800c8247191479f85a90246244421f83cc8c8b08f45cf8585071e1e6a211c5e70d9e1e5c30884b716ad067e0cf893b0f9a00b4169853114461ce407385310ee20cdc339808f0f0629320cfc7cd12762bc407382d3066e1dc2066c79b0b0a2f22058c6b1100a1d6421184f3092d02b621f87af09be1ec2055c32716d902a604583d2810b067c055808501621edc3e78083058e0e2c0668b87015a02a42a483d310e2148231fc6450f49067e16380b10a0e301a066c0cd0162004c04287cd058e0e2c56e806d00d216244ca40cd810a1edc0cf40ab8162004c163838b16ea02ac6558adc816302143db87cf01060b1c1c580b105ca2e1c1af8549177a095404083d310e205dc282852081630214066807f01622d343db87cf01060b1c1c5832b0c7e0ba47d38b8700d601a41af869f04aa1d94326c505010119163bf86eb14e518fe163838b04ee1b140ef8eb706be2c1c31f8017035a05cc03583d30d6a022c24b40cd81621b3c5a640b1810a1edc04182c707161e3c0cf8841016206a41348081019a054432282e50bd21dac5d18610819b0204066806f05ca2b7425b876b19e10216326807f010919361c5879b0c060b1c0098bc90c8b01a40a88adc810b0e2c3cc879b0976180c163884104da01bc058815103522b72041c2c707160cb417182e500fe032c063863f04d201bc041879909761e6a041c2c707160cb417280cb00fe031c31f82e3035209a43e787b70106021c56580810be601bc04487cb09161aac38d84e11c8a1b12041c2c7025615241e98bbc810302140418081001918fe163838b1e5a3ada305cd8108f1180e1c58b48885b182c7e743558f860aae75d89d1001a0f1c685409f8b52048a04ec39b0f31017e36785e71c6d00f63dd802d805a08f201bc2bd0d0e34b2016cae70e8900661268c28801f21a443f83e6801b003c008800d11f60044006800f0a3e3f3400c8355006e1f5c77f89e716822fb445986770d0a027c29888911b3a228c21687810ee20044007800d109a00b41968e150ef2212a01bc011001a003c28f89650a063f3474c85bf0a521efc5ea88b2803318fc008800d001e147c4b285031f9a006401e803718be017c38e82ab0c063a642df85290a5a22cc4518479167e3ee433e8333065a1dac04f8d9d1122027470a81ef0552070c10b892910861ba456787af075635c2301c011001a003c4b285030c050aae008800d001e259428189b51f9a0aac008800d001e147c4b285031f9a00dc62f8e990b7e14b467f8e43114518fe008800d001e147c4b285031f9a0bec3b8863f1d3216fc2948cff1166027469883051b39)))) (q (q (ReplayFast.packedGroup 6 0x140c2828355088608bc4528955013e16a47818c85087e41524aac5030c9a08bc452895513a23f724aac50311f228fa46bc5bb19ed22963e087b720161dec74e885793be1fe62968a5c87ff2c8c541422f9eba110c1aa85030a0a193422f822f0f621edc3e0852501da32d460e8a4713d628745418a6907fe28ca117c3550c9a1d8c3af85bd001a1fe43d7876d0ee2355411783368ff316f43e5c7a70d2f19341288ab28cc71c4c27ec715001912f628385050ebe14542de87a710ad110e2ac87c1086f110c58942cf8f86141c326848f1d2616a466189551efd073602180498bce1b3c3088dc709fa400c0428e34808719fc39c8345008607342f482cf009241e43678dc70c2210dc20a8662859f141400b8015089a147429181790ff1073633f81cd059e13f2161cc3f0586282a167c0430436023c33f83450e7234c42f386cf1b8e18441168ac7087239ac23c41cd8bce19fc16781cd0101010e2f28043059e12f40408ef10b5f07ec5a344bd8086021433f87390e8e179400b850508b6327c60885e50b5e1b3c21b8c270d2e12f2021c5e50cfe1f2c6cf80430c9a304427e47cb8cfe115427e43ed9d82289210dcae714a2279410d88d70d061a1431c8c190f96298452589f714720fb445e8a6b141e229468e4ae79bfe2792528c8d70cd6086c5314a3f94ba28363c18a2493cb086c61688d70d0629741f6877f1215086e10d893b043637fc4f249f58b062dca4f9c7991a2a23aa4f7ca4d0efe296a10dc21b0dbe27bc4f2c7cb13c927be10d87cb1179118e3bf8a1e843730b460c83ed043629bc3bf8a8e816309ac13880b084371f2c60c88d70d0a19ac34183ed13ea086c54b90a711ae19ac6ed8a7d0a52298a10dc7cb1832235c342866b0d060fb44fa87870436118c4f7896b134e27cc0f782ff147e447442549ef87da086c23188d70d0a0bf41f6868318321e1c4f78a0718ba0b1483549ef876a2b8c61688d70d0a1dfc4fc44638f96306446b86850cd61a0c4fa89ef141631745048ddb1cc6284a10dc3ed185a086c50f877f1421086e3e58c1911ae18e4342866b0d060fb44fa8a0d10d6206c5d4886717be27cc0f78e9103860bfc231821a941b0fb461688d70d0a18e445289f90efe281a452c86b10362ea44338bdf03de3a440e18f9b08c7118c45249f594a228344fa8a3714a6296c0e182ff03de0ed471c8ae710ce1adc5f18c590f3130f66c88a34985b235c335808e984729344ef853114b902de05b80809843110423a4c198cee1f2c2114c118ce2115456284df02d51f866cd867108aa1f8c3d387730a4a3d4c07083368cbf0aa438e8a0d0cbe1f8203cc9a312ce01e2607c7c10b521eb43148524980b3c1c035814d19a130060cd87dd08152fc63c089f097ab30a41cb8cf287e71b3c2f3801b15aa0fca5d9c2c917652f3e023847887df1e6c1f787988ea31f343a848e386c603323a8c8e30ea209e406641238f6e1ce433e812280bf017c5d84bcb8f6e37ca5dec64d180d10b62168d2288f3182c23c851d0a4a02247804bb9802e17ac6d14b5d98ba29c2475c7971b4e1e621cdc8eb07360e745cf8602807f00fc23b48eb8f7616b2301cc2912850fce5ae879e800f180c3678dcb1692001c0a983f28b5b1e643cd86e518510326064808089cf1b9427341b38b5a06ca1e6cd9b1e7e16a404f88eb17ea0f325c3cb8705c9119e32f8466976b19346644bb3858e0b2c764841501010b06202840b051a0b025d8c5e70d9e2d243cb815300de09d44ab8e488137198c2f3807f1e4e125c71184d90e8e026a331c5e70d662b1c4b08f270e8e388a2d7c5ed0cca13f46e386cf010a3c9c308879f20061d1c71a405f8daa1e5c58c84b700bd06ce2d7800c820304042a481b30cc5021e0438a96975f21e426c86ac8e031dcc3b886830fc51bfe37f870100192dc618881c316e12e8e3268c6697231f343cb4b7f8c761bb4881872a815302240544b7b951e2a5c5ab8a0696eb19342904b5785fe2b9a5a8c7ed08521fba59fc68704852c7e23a8a5895cf2d4c6088ae295bb0b1c1af4ac38ebe2aee35684d90d650896387822495671d7c2828503142b1ab435a84af092d1936283864c93cf1eb43d78d1702f600324f2cbd511f126d61548653042d0d3e1e0834e932b1a242348d3084bb18ec77c86bd04b91dde6e58777019925b63e089658f9a3b4a167c2cf1d691d1e03f874711f72adc536474792ca01fc4b688fb00fe161c3a3896512da1edc3bf8dc892db259403f85870e8e1edc7dc807f1cae1dfc6df496580fe161c3a387b7125f29743bf8a6a92270d7c1ac817307a51d6e2568e6a8e8f1d1c3ad48fb9b8629b2475cbf51a1a223e1e583c900191d6e5788d051b711d5e38a87448e970a6c1e5871300191d1e5788d0511f11cde79587cf206d038e1c2892715f21f3c07186d51e8d1c1e1c283588c572a5c5248a0718ba28d22e8c4571a5d14ee28383a10102081413245178a122dea24ec255225d11f61e383c500190cfe3e28d02851717bc22d851d0b4e05ae2918b910a3903962e8853b0a721c1c3af85050a0e02043a380e50cce074c5bf8f771c52184c17d80470dd21adc23e84e30e6e33d4754865d093903962e8853b0a721c1c28385050ebe03942928c0b051503962e8853b0a721c1c3af85050a0e02043ab8675008e140c28b833f035e) (q (ReplayFast.packedGroup 6 0x348c09986c70d6e04741aa867d0c72106421b801d05a223ec3168dbb082623f447f890110ba21a466687fd1d62248432f871b0552331c2e48ba485a3313453441dd9426278451e80bf0e090476165820d0bce0b4408e81dd0c2a10d41d04413927e1dec50843a18a761d920eec6d31a461b1c30781dd07421c4c2288ca1099a11d21d0c013002e0e840068fdd085904762f382d10eca08343b687c30d9e12c416584190d6e104c00b8b2d013e06dc3938791142229dc51d811d127d1e463bd8e3c8e4f34f453444138876105c6d842d1841a179c3b182cd09da36c4209843505a210566c1851c85a312c436885e701161c544ce843b1b620b4420a8eec8d271d14348cfd1001906265418a47031227aa216c11719690b2e314869f0f82348c36380ad1be616a4602420d8e4e08343498f8305962eac025832d1a46032c3b9810b029610b2165c6cf0962083416482cb01020b1c39386d10d8e011c1aa87910d22234447c886f1136217a47cc43508fd226e44d8b0314662a5454189eb134a0eb4829489b913627c2468c67d11f2217a44dca051d7227e2437c8f914711a4654d8a2f1d7229ca106c7270da2179c7fc8765041a3a3c348864d0bce074c8078c471fc20812348c7150e261a6c00683cb06b118a63e0858f07960f24348420d8bce3fe439386291cee1dac19386d10962179c3b280ad041a21bc44b87af0f5a1ad40bd82508c53179c3148bb9112f19343b2486f8bce1d9438a869b040a19340e981b48fc31c540d946298e4e27643b983270bce3fe4314872709621b4436786c70f22011c5b2847f084e10643f0885f0a2602e41748363183a3ce242fca6914ba3ae451247e191362b3c4ac8c1d13491e4628084d1087e3d62314c32d0c511d367478bb5058e179c12a81d31a863f8448947278d9e19162588ed28c5b36dc4fb46299cee1dca313cf9d14c502d620580b5080917be1938e448b73366c72087e289630d4436780271301050636386d31ad6348c36884b10926140c2cf8ac50abe13fc0a044b18da635ac239435180fe0d442cf8027096237bc1a884b10ef2142e0138f9489631b3c5418e33153d0d46691811f06a212740a98d1286a3348c08f851709da1b4c367901d0962020441981510a160d4228ccba7001912c680e8fed092615940a3812700de121404043a7864a3fca176c39518061e640a88aca854b17b44b483a6835f3ddc7c540b5851a3d5200ec03f14ca007452a8519007e02d400e8d05117a110a041c09f0b7100fe54d877b184a009c539401d816a00740478a72803b00741998cff035d007600e803f004e1dec539403f90de007654d801d143222f404187b71cc9007654d801d0f6e2a7405a808f1dad00767dc8a0114860b4c05a8a9101ce1db46f9863915121d340f780671386261c1a0884b084e2a6c0e1831108c22994217801d0266377c0608bc91596217c59d8f270f2e2ea422284b3007e3e6a00ec9c3128a201c46888010bfa00745fb40678622019c17682a4873b0e7463240b5816a175425885ef0f8229fc8388a648bdf156425845d58ce237e427480df81be3d5a28cc7cd1cfd118e23186270f2112c654e90a900fe3b5a0b7c01708b62da205ac70302de0cb4199875f096202d4283c6711b362fcc4ec87b70fc112c62818ed8835f1dfc54e416f8c9a141c3b1875f12fa05bc07085191eca18dc0d381af016a12c4173814f100902d652a8a650c3614a405a416f92fa2954532870300961dc43b985071f82041c08480cb0bde05bc292845d0c521a5c0c98e7e82df140c3af85d502de1b0c85d8e950b7d17be283862d096214941fd85d50d85133e0bd84ce89d330445f944638bde17c404043f788b6327a170c14f04ea0b841cf4235866a08d21e6c2a903de191c17e81c3163a085c37488430f5e2b3c1d58ae2867f1f34322422f8a061edc4f7892f0a52027a091c297040901263328048813f08bc1fb822f0246027c2748d0514fe1f043e68c24813f048c05a861b013e086c2318a7e813f02d4091822f0a0a1c9c04f8a9b0ef22a742d487c1079a2cba04fc22f0fae140c30d8ed30a0a0cfc2d4809f08be003407085248e4f297c5278a13147a29fc54189fb05fa1de41ba8be1150a225c53d458f8f8235e2091c22f0a06048c2c78d050f9a23ea2c7c1230e3a02d430d850311f6118e3e684438eda017c34741238a0623ec38e822f0a0a048c3b884430b520f363d685a913a2163c78380fb0a49048e28187c11da502d61178503016a3414381896d14f902d6281895514961c9c10d81231db2048c3e680b5140e1e0401689f0816b118c09187cd0ee20bec39c80b5147228dc6de80cd06c62f82091c7cd0e72086c1e681230d1d02d623187cd0ee20bec39c85030f9a02d43228665214e2a5a05ac2a9142e2a3c0e180b517d200b457b40b586c60d943cd8a35016a30a250bc3b50f02238c1548be9005a324a231c7cd0436140c5088a17079a118a393ca4b045e140c57387271da52b9e2818a710ef62a52559c3ab0f6129462d487ac8e4f1c9c4ec85a90f822cbc6078bf501f63c1a525c50311f528fe1da8be8941702a455949e584aa244a4aac22f07ef364c6ff8e950fb60fda270c33109c1229628185070c9a1a5c7b58cb51e1e350a221c5031da508be117850312161dfc611419d9d563c1c602819c845f) (ReplayFast.packedGroup 6 0x37e23d85230a3a038406f841e88f71d7c557864c88f30aec0374283850605c421b4283a13e05c40954141944a05041418671144600a488f44219b3611543ed847909c2011a141c2831466338c23d89d7144a276478442838ee611ec21081410e720a0c22a8479008e08a4252c5ed168d11ee23d8a3302821db43db8a35094a17542818d86894b11ec51982838e720a0a23dc78700f1108610d807887db19c4318437d8ce2140c274436f88aa430a0a0ca250282275c0148f0882830dbc1f6867d02822e241be8a2882830fb4510847b0e3a28940148a290842050403c447b87da28bc10d8a331e7634221f6c02905070a0c51443bb8cee2d020cfc6eb0c8e067a1b7c08f028a01e41b783bb06aa28240148a29043628840a083ec877728940148a290f6e22f4760436f944a0dbc51185290a6228a44eb89d90f821e521b7ca23144a28ac1dd853113ae086c51987bf171a1dc434282fb065a27c4504836f17c10eee5128a23077614c44eb43bb8f7e364a1beca25066614a45958a228507288c2948a2484f71f34682419f86220df20a0ca2f0b8228b40598141028b361c51a41418f6e2f2c5158b9d079a27c2014c02900f328cc4c08027183900a6014893b144201e451a87bb0162035c5178a09028228c43cb8efd14a2160c51686e917622894515819f163a275c68289f0828301e451a87bb004e00a40a08c290b06051451585e71692294413582750e261acc4ab8496828b289403c8a350f7624ec0588a2f1442035c50482fd124a268c4b383bb1556239c47688f117be2f8c40d87fd1bbe033452883630dd21c3438a871306423a0c5168e25037a02f430e832304f6055c431880f08921faa0a0c079146a00a44a140799b0e15ec014893b00f21e7c0a08a091ef6123423941419b0e0b4c68a8503028901e601482831b0d00a649d8a2508f628c443786cf14561b245178aab11ca2b3c2e086b7159604cc1dd80790f7605041d582f103ce1b5c0148c5301ae324c4738bdf036e30bc5118f05048501e65178a211556239c5ef85fb11e21ff44728acf120623b46668c531346259c51a8af700f242040318a2502ca13242178d4882831b3c515847b146221bc3648a21028235e451a4141945e2aac47289030b8201e42c8814088f7288456586d718521b3c51586c9145e1adc3e680cd01ae0d8c0a58a0908f6163c51a8af71b0e24cc4f88a25011e067c11a89d688f70f3c52887ab0bb902c601386c90dfa30242c28c290b0602c406643bb8c72193c31e8655145e28b451187d10d92304a0a0c3d71b0e1e8c6da857b18f61d9c3c08a250a66274c4eb8503158a341c516800b15ee05048258a2b088227c439b804511da11fc23d881b09f61c120a2c7811b0e36d42bd8f7b14122e4451887d50fa228845178315028228ac3278aab11ca240c567814513a62b14516815b8dd62e6a0a2c59f1b0d05062bd85e715aa167c0a24079945236d46c3857b12720ed43d283d7028228245148db51b0e15ec4378a2f1c2e0eec2f6872314561b4455588e717be1af447887fd0c9e1bc41da89251346259c252883d107e01e448d80d902b623a4369472395aa388c0db836317d21c8c19044a58dd60ed43278aab11ce23944788bdf159e1ff471c891b034626a40fb4141945236d46c3857b0f4621bc49289a312ce1b7c49d8a2f14422bdc70b8eef0bda1ba437884a50d6e05045658a2b0266193c5558c5311ce23b447288f117be333456787fd0bf6420471c806303462894767842f01b23522437c3091276288242fcbc3008e19c422a847b172e11e2210ca2f141214b44eb8fb9117a0cb40ff8b2b145a023c210885f0f6e3074519442196da1084843485f9d9a28d23c8c1d718511e362d580e117a51cde2fb83d7155628bc3b488a30c7218f41fe845514591af635e81c515991c1622288f28da717f42fd81bd16a11b4655387a315ee1e048928a2f1456221455546af8f92088a352c7b70f5d07c66ee81f084bb016412e44438436110a34ec0270f191a5e17e8a3e8cbf009c4694041804e0102316c2fd121910562828414854b1c341524615804e1a92304c5051aa1172631d8ef88a77334c276428b8e6e249a098c5050515049e31d869c82371c34637408182360202090c121010103160628080818f031c04040cf824e0202050c0a10101005600a80ce82570054095412f802a04c2009c013025d10de009812a885b149429185bd0b761a5a161caad0ed2192c500420d83ba12c43698d230da21b3c36386b715362a7c54a86430586291c53483090ed214ac299852f11da239454189eb14b23334567820d0c1210b41d58b82841b291c6ac8a1d041a3b4c29d85a9086d14ee38a87130a3d10de3da83ab1ade034c60586970a4108360cb80450b5603842928103089a03140a7858b041a25e2216ce1b0dd21abc3d785a90fcd104e807864c85871b3c0ee8a9f1fca1b3c25882c307431f2476942c39da63a4c4e88b7c841b127404041dd823a19fc36783450742402c36784b10742106408e867f068a083436386b708260d5421682c303ba14b43bd89de885b1b3c2588726882719fc1a2841306622cac21b44138fc62bc421b43a1823a19fc25886cf13b23b4a168c781144d0b2e8428aa2823b1b3c322811d0d9e12c410686c706aa322460e8ec6823b1b3c25882cb041a))) (q (ReplayFast.packedGroup 6 0x9c2ce8e4f004e16745508a6b0a5e0dbc52d44479ad6075c223459d804e005433f86148b1f13b41af45558cfe002a2a8c0b3173e1862094cd6b1c9d02ce013857b150a29ac09485e501663732094c1290a3f247437281d1004e15ec7f88d6909ce09d402090408a1b049458244ff8ec6325c32644fd877e4294246901089e321c40be44e996be1cca270c64f15fe2aaa22fc5e7088f12c47f8437b9fc62a82193c50d0f2d087e405880710ea200410f837a862709d40a7806e83733b4c03f89808097011c0258313011e01fc0dc81408627011c189804b8bce19f41938e8b0bde0474309861103b610e421a8bb30722012c03743138626011c720867d084106e62238d9a808f06e4023833716550c4e33e80c9823a02ae2f380c8808f19f405588c70156260433e81b9008e0c4c2f3874c862713d421c847e83732eac0dc80ab0bce19f46f987e306261154221c78d139906e62f3867d023a023c064c6130c22258421c8435088502ae33e80ab0192065e2f38dc70d9e258430880e3975e1aca064c0ab125a065a055c67d010a13c4042867d0137179c6e386cf158e184443c8439086a022c0dc8442802b005454280c9015629ac04d8bab1b91026e503845f153a0324055867d01c6108c3e78a490552179c2708613036e184421a8439002a287c04d84e902820d9457b8be881c702ac064867d0bce13843098611086a10e455180e312c21df40a0807f0885038e06480ab08be179c33e84e10c2210d421c86131b1e076c07181ff1ffe3d1481644e1802a0324055845f14d62a1408e86cf0b723722071c015207d02ae270808f002a29ac54b8a070156287c0448aa304362a742748d912082038c5248a0705522a3c3208a1f038641ac0f78217108a143c5b840e384362a7427080ab143e2a3c07188b307562dea274c311062e29246ff89ec81131e1c04444e189c2117e10d845e89c317b454e80ab143e281c2708a49062203243388a8f0386005422a8bf30c6a3b7c387903f03ce26e44da80e1108a14945f184cf02ea362465a814089c3032433880151b3611543ec87cf0b722f3a055c0c9015607fc030885e896b18146c740ab802a0324055903f065a023c380808508c736440a040ab8156117e0448aa2819329ac52d80151cb1012e064902e802b005454e87d717da023c00a8a9d04363b4a00ac71d00960054485804b88be118c25a8a1f0eee012a26cc48b084905ce0b98436896b117c54b84b50eda1a0c26c84e101ce023c61e44e1940e29241888a9d151e2a8c35c8375126d136649d804b88be012a25ac67d0eda117c231c7cd009502260448d0888bf19c439c8aa308be1df40a0445f8ce21ce404444478fb6387a221c6ad0d66136424b443f8282020c6c8443b91da206c699878111e505be332816e87771bec35640878bee1d9c6b6863d010d0d161a285490abe158c26b800c868b0494584433f872a02d417143138ce22fcc3af85d4859f16a42ee407b80da1b8c03d42a19bf20384366851c85031eb43d783c90e8906ae0d98690833b079c2cc41979c3e01fc0a040ad93ca193200eccc90c9a09545058c46802b007403f801512da22f204fc64d19be031a044c07f1da5007600a88bd0f9a027a00ac015015a18e400e808901ce03ee3c0814081cf1f3401640898f9a1dc417d8d051cfa020c5478a5b143e281c0e18a6b011237d44608b7911c62152044c08314921adc189814106ca2f8200ec0ad1cfa00743398088813f020c4c0401d802a0074041809f02822bdc800878114922a3c50f8b43140d027e04185c1013e0054056868f08c6418c22d851d0b3e3b4a056c0150b82027c0418b930e720d144c080e7154602b484540e78106170404f80150e7200741a289810ef20d0459c80ad826217b48314015802a154405685e50262170404f843b165a06ac3b240ad8e720226041804a802b00543e680830cca012e0478ed2802b19942a8804b0b82027c0418089171e148429189a10b4e0a04554845f002e02b400a81970b9e039c30b8aef04ea1e84833898081cf2e7c76940158206178c0a88014815b13fc25a806d15dd02263b885c1013e03ec04485910541022633285510106022419f85b10106364c00e85510c721994069877101120cfc17d85c101ce02b45518a49152e264c4e78a5b140e15541ba89090552219c435886907660ec45f1881b10fe245422383e9101e04dc44140ada1c2241c43482f505e60ed44ed8ee28113020c22189808107020c3e0819d0ee20ccc4ec867d16960eec314858f03ba179c0568df70111067634f819c854314741508f06833b020c4ec867d0f822d2c1dd86290b1e07742f3843f1bee06cc0ce42338dde08ca044c1b3001a022475541cb94e229cc7b88a3a82770a6c82c408382761f042d487710106072c044845109de302c49e851d01f60b3c2ec41cb810616a44ec87c103962e145ba87b1059e3f7478241cb827613f40bb858e81071f0409d89d9039616a404187190e2e303c4d6800c81071f0409d89d903961dc42d485c10d1e0cac04141cb8b521c2c384873b001a17840b68d7882771f04528405f8f5e1eb41e481b2800f001c02f4107889a1144022813b020e042406381930396303428f443d8f7e10f446b869289931f1468b816583661eb2077c16501de22a42ce428d851a003220fc47b0a45) (q (ReplayFast.packedGroup 6 0x3dc2f6820911220d4c2e141818df6267c02489cb01ee17b403a807300e20144026804f030206c410a81e504320afc0f0421986c602540498ba90efa22044d18bfd100a0eac1c189a706220f8210ac0f70092272c4248b27083613b40f5c77d1345079607b86fb0092272c2f6877d13460d7c59386ad11ba047c0c741e183860254048821504320c4418c83170cb2269c4e389971dca26aa044c99f0bda082403a807300e20144026804f12c202240d881e103ca069c13b81eb0776270a0f5c049139603dc2f68095012e1ae432986310dd21cbc75188da83031b1c11d4089841225844cf80f703d6022440f89c28113267c104896103d606dc02489cb01ee17b40c089c71b5e18c4386808883d706dc307823b138606044e385ed041207ac01386b30096400a0f5c5ed0d5a1acc387887883030c64046c65d03d62622024c0f7030226ec2118049134e1f3c04689c6843b1da40f5cb5905090236488903a809306044dd85ed01ee1b3c3088dc707ae01242738bb3011a026c1c58b4d096e30a42c4815109fe319a04dcdc7011a1b3c3088ac70136400a046c08d114d012610480f7030226ec02484230bda1b3c3088dc7032e258429e80270db61ab43598b4f0df61c4425587810fca00344d1857b0b4a14ec59e8fa48093108c10d87b7008e01220c0c0f7043a271c60b80f7043a271c0c089a704ce270c329809501260ba40428751134626dc0f583e7063a0ebc1b1830b169d07ae07b85ed012a024443f8881108e33340f5430b810a268c04a8093012e0c2c35b873311c21ff41d683e6861702144d18093012e1e7c3cc85670f6e00542ca83af0b96394c25142e981ee08744e38181134e099c4e186530bee17b41048095012e267c52088451752211c5f1888111b6362418e87331ce2268c1b186b70dd22eb43cf862f0d5624743ad4181830224ec19989af136e14b44cb421d861a099c4e1865301ee17b404a80910ed223b46668ba903d739c40f5821c84cf03dc104821b138e195c13387d3134e0c7c07b809501221da416fc8ed1752087415fc1e71121099e2f686fb0d921ab435587550ea6099c14484a9057e09b65b98c6c81ef03dc13689c681ef0c3407b426d84da03dc1a782df133e08241858305132e269c75f8acb11ed0b7e17f80f684db272c128c77b0ef22d3a07bc04f00a201c40398075009a0d3c0d88639012a024c04b80f7138e19ac33889c31356094413689cb0d720b7c76d8083134e005439988e10ffa0ed41f3426d8ea20b7a128c20901ee271c33889ab0cd6270c027805100e201cc03a804d069e06c431c85ed1482211c46d825113960b7c1368095012e39c439986e90d6e1ab45c8826b18510b7e4db8529135d09b63e680cc84a3025404b8e7a81ef09444768ba901ed0946027805100e201cc03a804d069e3a340d840f7809e0144038807300ea01341a781b10c72082404a80911482087414281e7036e03dc3b3825105d20b9c1b1826d135619b44e182df134e0c9407242df95562f1c18e42518ec6363c2f6825081ef02540488639043a079c1a78209148217b407b87631b1e094622d86370a3a3db429140f78c720a140db8095012208740f3834f0412290407b82df0bda0894580864d04da175c0da89ab135e0944295878d136d03de31c8285036e0254048821d03ce0d3c1048a410bda0b8c11287670bda26bc072852f0a5603dc4d589b71bf21e34868864c869f19944e38667058b26ac136c52f135d021e043864f153909262f68dce848f142c2ad40418f0e3424769837b0812092412384ed09b6174c26780411ad509263c38d0906f61024769834f04da140c00a8aa111ba2a741248d43077e3dbc24990c10696328454b81070dd21382136c01515421e1c7698d0906f63bac13682499e56142c124426d8f0e3bac00a8aa11da612c45478d0906f6102446e8a9d0c9e1adc1a7826d09fa0b1c80388e717be17ec2138d1b058913f627e86252066094c1df835889fb125454e80151542445c80486e9077e27047b7855b0e1e041c54b84e19362281a136c4ed019e0d7c136875c88133b4c2be811f07061274775840880830e04020434f8b4a0d3a123c5f3092a091c8338d6a86f729ac00a837a89b7123426d8f2b00de13f428687e90081136e2f985f5019e1d84354848d1e560d7a234c3290f39111e0ee8612802b111c4ca8014888f005426d867308d2005426d8673088e06e43e6876e89b7136c3b88a6b14b6005419a88f489b7023c4b28446899f174c32f4447950a005453589951cad10262b18345092a13b21b7c7c90b521ecc1b741658f921c340b2436f8f922744247800c8483136c26740e38482038a11dc5ed0775059675d816483af0ad43ee819b180210244198f7283a301b4034858c820f009c0e88e4f004e2a5c54e80b3151e0744550863d0016264c29e8b4f1ad615ec5518a6b0d7214cc29789ed14b6041c50f8ffb200e314c27088e711da239468481b70042109c5f1881b159e144434e8914820f01140ea8329020e08ec00b89c883a3009c00a808f0ce61852059c02706de2a5c22381d1154615ec48e858101662cc42a8851f011e076c0eb87610bd22a84503904b20820eac0678eae888f009c0058555002907462f3836f03a2023c01384471c9d074601380151c9e35ac2588ff103a209d40208dd886df) (ReplayFast.packedGroup 6 0x264c30d808f0efe25da04ac80504aa0e92049c0270f6e25dc3bd898e812314a44b9408d8ef2263a040c6670bca11545f9863508ea2d540d384d30c9a05aa03ac3c50f8e3d32039c02900e330744fe40518ef61874538404f87960d6c6a181210be6225a026c255049a048408b848b00dd012636487d30f32086c38e838514622bac3c1803b94e6086c53a4037806e271c024899b012600ec4d3804d06560cd44cf899704a2272c4d780bf0c5a391c4d180e7136d013602689b7135e013c29489aa809f00dc4e380491a62266a026c04d006e271c04187cd012a273a026c0370ee2271a01dc037138e01244cd8331007633fc4e7403b812a01244cd8037138e0cc45b64037809e0144038807300ea013401b81b1007619544d5863d137e02044db84550c7201244cd80df0de9020604089cb009e0144038807300ea013401b81b10076193c4e181eb012a0206027805100e201cc03a804d006e06c401d86551356193c4e184fb0c721f44495804f00a201c40398075009a00dc0d8803b0c9e270c31e86fb137d00ee01d89c303c2013c028807100e601d4026803703621da44728acf03ca079c04089411f321ba404689a70122268c5f282f1139e0eac70c4091811a269c01d89c31946273c04880958ef2272a048c38518d90236027805100e201cc03a804d006e06c40f081e503ce02044a08f990dd2374c01d89c30ed223c43fe88e5159e2f3418e821d13460d8c1d5835917820b1c364899f01ca272a040c03b138607843b488f10ffa239456786fb0102269c0c0808d139d02060f281e703c202044d18be505e2273c1d587c717310206024899b0cde0af408c88490df617b40f281fb03fa0d24795806f07ee3d7c27680810782063467684f080770784027805100e201cc03a804d006e06c43b488f10ffa239456788ed1036333404a809704761ccc37486b70d72272c01d89bf011a273c0c089a7127640ea046c1e50092266c0fe81e703c202341d582f0811b07947c087b48077013c028807100e601d40268037036208ec37481e503ce186c5fc89cf1ba61ab42fa8e1d0f5e1eec81d403783ca078403a807300e20144026804f006e270c01d808d1282190c2f38aad11da333473886e91ba61ab2046c2c5135e0244024899b03ca07ec133403b806e270c10c865b13560794024899b007626fc0fd808d132e099e32684550541086635b80371386078404a809709d21da201dc6b7006e270c0f08095012e190c2748aac806f26bc81d8049133619ec0f2807500e601c4028804d009e14bc29989ab132e0ff422a894104320af401b8299007507960f282c4830307840c041e58092266c0f284a5137d08ee0f0864f15562d7c73841e583ca40ec10cc0491336086434389a70476272c3e88267139e0ed410e863d084626ea133c2190476272c3e880b084771de40f5c9cf03d606ae3e284c91a2e1c240d54219934e0784024899b012a025c4e18643207608644e58aad11da23c466687fd0e66039435b86b904ce267a10cc64303c2025404b821d155a0eb41da88ed1346273c66687bb0e621ba402f41e583c2025404980970432268c0f289c30c862ab447688ef199a22c439886e90dd6273c5a783c30f5e1ed43de87c90b22272c4db856b0b950796024899b03ca0af411d421984321df44e5426793761a042d142198432099c5b98399050908663e987bd138608644e742858092266c14289c30d0e0af45d084f6850b07843218aad11da333473886eb0f062d3a133c0491336025404b8781139e1ef43cc86b704ce23b466682851386190c39942858f7a1a1c15e87fb123211f4203426783c22ab43b489c30c7a1b644dd421d83c2087211dc32f137908660f08095012e086210ecc1b178e128a10cc6eb0c862d845564215810201ba0f2c08d132d07860f08309134d0786162804913360c0c187899f0072265a0e0cbd51aed03de2f98cc8812314cc4cb404981ee271c0388073009e01d402680510092250432583b701ee271c18688ed175201c4039804f00ea01340288049128203dc4e3864b012103de12889cb03c2273c3db8027169e03dc4db807100e6013c03a804d00a201244a0821b1386191c04a8093012e070437486a519ae16444d78569129e1adc3cc88eb00da2c6435883471921070612889cb00e201cc0278075009a01440248941043607044e141e180e201cc0278075009a0144024894104a2272c10d89c30dd6070632388c31ce103de12889cb0092023c073843e81cb0dd418e4091812a0244742408d8a6626ba044c0cb09ce08aa024c0f7011201247c289c72076271c16285ed01ca11542218bf2809303dc2f689a703c2271c18f8049137602344e186c71bae06dc10e8661049226aa046c095012e19740468989036e23b43098ccd0db901260f089c7134e01244e58095012e070432b88ed199a079473d89c283cb02544d381e1138e0c7c048865701ee0b7c0e041e18092272c3be877b134601fc4d94181876a128a044c0491396025403a807300e201440268097009e06044e1808903621ae43298733133e06044e1804f00a201c40398075009a02240d8865311b6211c17f8e6e81130784044804901ee17b40f286130e1a19120f2c08901ee17b430984b1031e1ad20f0c0f70bda08241a981e10b8618c20f0c08901ee17b41fc41818302))))) (q (q (q (ReplayFast.packedGroup 6 0x6fe3a283c50b7600e4192840508021f1c157850100de032c08282eb0a3611d40d88e8b086a06b20d8cc3103bd034601c83250a3a2f74304852108a21d0c0068e8b01a20f14220850108fe03e420082af030b2f5c3da410b80720c943b3810b032a064403781cd030a14740df8451006106160ca806f00720c943b385bb0e8a0abc1e284030f8e1e9c280818508aa1134235868d1b1e06c20c2c325030a148c13b81cf01f21d0c55a8476839b02740198ed2837f23340c0845508d61a340d8c607037d06160c282ea825f0a0c291410b80660c943b3812f089a114423881ad0212042c07080cb001a01bc15781cf0802102c83483c50e821f7a097c09d006600e428e8587064a1d9c76987450b7a0f14202840103621e9c1578f4900de032c0aa8f690d1a0e9c693812f035906c6202874f08010376013844d1b1e260428680dc835b031c3a18104831b03e4291418581e6148a0c0c8cd0a4a03cc17240dd858e0dfc2268451001a0efc2a48b0b049e033a04ec033004e081a019c03300720c943b3839501ba009c2818aeb013a06540c280ff01e637e4005818d119a1494171844505da06041fa86c5150e2c2c0e8418d8c16113463480c6830b140c1ca82eb0fea06046348d8f0d8a1b2c56d409d80720c9404e87f5119a06142c081b0813b00e4065818503620e5419288cd05c600e406581810d8a2bac04e891d0f1e073c56d80c6830b0e541928ea103622b2c0c2891d0a960abc806840081bb0e5401c818d0072073408c81ad072a00e419287670fea0b8c07f80f303ae022c2288be71b8a360426884df08ee183434680dd0c6d075e0d683250fea03cc1ca82e30322065401c81cd006616fc29283ef088a115422683f5018e074c0d48a871d6e074621d8768835b06b41928039013a1e3c0d841ad807207341ca83250ece1e7c08c87f505c6032c2c4806d096612dc25681d103ae43140d680c70bd2077a0ebc039064a037404086c50d65074604584511b8a11d423b80f517ce137c0e881df0d1a06b431b41d183a6181c3268d3f018d04663b08763058e0b246c788cd089a254a04ec3950582046404e41cd872a0c943de818d07de1e640ca81188383031c17241b1872a3c8c7118ebe831b1f4c5b18ebf07dd024e3ea8092830b0efc58582890801024e1ca8039064a066c0494181973e439a019c30d0065039627a85790bb5025e2f4844d09b1024e36f8180806700e40198e131b1e0b1c3b18039064a066c049839107260e5416e8a05020a31fc3bd89f90af21222049c0390126066c1928097011a03943ea81818f3204662058273058102360cd808d1aed039601c819b064a039450386af0f92045e0e882c081cb0b1c5f840978072061450280270ef2281a049c19b00720b1c4f8832509ea13bc1c880930f02281a049c7c9091e102c1468404806700e44fb852b13f6066c01980970126281a06fc19b064a17740c682230b4e13d400683911f1d025e3e482ce806700e44fb852b13f600cc0cd8325011a025c5038027168a1f240e884f507220b0204bc03913ee14ac4fd809380664252046c4fb1a56075c01ac5a70b560032019c19b00720c943ea81c1067d00c6068800c805f00bc4c58973006625cc017898b011a00d44c18031011e257a018c02f131600c432e89870cc225bc01a8249130500ce299895a806300bc4c5830d005e262c3b4803311ca2b3c01882f48123115433a847b1589023e33a845501bd0236297896e805f00d44c1808f1b3625bc04980351306023c6cd896f011a25fc019802f006222f44b1823512be0bfc32c81c31561023e046897f006a260c019802f0062023c10d87cf130e25ac04889770bda0df44b78651012e1c0c4af830518c62f6c17a4097806a260c04889770bda0df44b7809712f614dc4ad409181ca023e4c7808f130e1efc0c0408f8e3a00d44c1808f12d6045c4b78097012225ea08bc6711c821082047c98f0e3a025c1eb87e3004e023a04bc0830f9a0462049c09712e5023601a89831696024c4c7808d12ee03963db877f1325024e046808f8ef625da046c035130619942f2802706fa264c0e6808c806b00d40478aed012502c63d787ad1bee1d12049cddd0126232a04bc53112b5024e4368035011e1dc417d871a806b262c049898b006a025c4c9808f0356259c3be80b1131d02fe37e80e4806b261c3218117006a256c1878768806b261c3218117006a257c18682c2806b261c05f896f0c8600cc01a8d0f0ed2306c181896b0072258a05fc9870c8602fc08b8aac817f261c32180971326023c0198035061225ac05f86230dd203964e8847d0f5d02fe04b8993011e00cc01888cb10da0be41d585351af225ea04bc0bf130e025c1818309061a0c3c4b1896b12be256c01c81b0817f02fc049808f01ca18e431e897f08460232072c08f006600c4072886b11da336c4b3876905f60c0c184830d12c625ac4af837f170106c64b7852f12e506362d58f20817f256c2998972811f023c4c58093017e1f543e481198302263a05fc08f131602fc4c781190c86261c3e88092823325ac047898b0612046205fc96b011e262c1848973023202fc0c0c77913250466047898b0ed2045e47680e59036377205fc08f1316190c4c387c50a5625ea049c09312f5025e01980350c861bac7108aac812714ac4b9408f8126) (q (ReplayFast.packedGroup 6 0x184539800714de1ae405680ab13f2321c75185fd142206dc163832d1d5a0b9c171806b013e02562fa809480c302ac4fc8061142202fc51d8311000e29bc0e1821b14ee00ec3df86fd182a1df40a08d1713ce13447b18b370cd621645388acf046902fe1aa803a80c300ec03087bf017d018651d80fb02820184538821b14ee00ec3df808314da02ac4fc80e7117a277a07dc43d0075039e5f58c76815b001c055884d14e600ec4fc8a6f0cb229343df86411b3629c2025c1410f02005201dc03b14da005476980e71b0d00ee52e80150ece012c01d8007015629bc2e089f91b0e021407d8a111476070c15490830a5a1a5c53889df06c617b42948a4d1c7e17543888763015903ee3b387cf029902ae52e80fb14da02ac4ef8fb91b7d03ee05589df04f6020c02540ab8a6214b45268a6d0d12020c39c804b802a010e3bc8a76800f010c51d81e3000e010c51d87db14da1f643e1804b04b9011e20d82008087010c00a808314da011c50880fb149a2eac42b4047808600540418a6d14ba370c0238c951b7d011e0038043002a0f5c2f382d30f7e011c07d8a4d0156141c08e40fb8086005452e80830a5229b2023c043002a020c5368dc114b9010e3d18ed30086021407d40438ece00ec3d183d71422010c4fc804702de067c53840478086086c023416f8bca010c0cb89f91422001c3e68a6d0ece00ec526822f08ce1d9447087fd1c7605040b784ec832f1d9c01d86eb14e219940cb400784ce075c0038ed283af1d9c12740b1860e3cdc0eb887a800f09bc0ee8a71010629b41338a3b000e29dc2f380b11be6274438a86fd149a1a4c539814106d614dc134426f8bce1994120c241197909a66ca89df194e27e2120c2411a19099e6f98d9318450976526852914b9080622b90c4829b29d44938af909760a2c1df83c1001a0eac35b808514220e1410d800717921b5c5378747028e05344fc82c1093a2d5c199820114e2308c2f6870f07d9093e53a824f010600b4231424f94ea035c5088a3b05fa00ec49a8a6d000e093c537832714ba1d1c4fc884d03860aa412e836306e20dcc3cc86b70bfa22dc4608bdf159e1ff446c8c391b2e03d4663425d8552070c17e8be10d2e293400a8d9b079a29c2127ca751476035c0a083ad049e1adc4f9424f94ea035c5088365000e29bc01d8a6d126627e452e8dfd1a0a277a04cced3006228ec38e800d049e1c4c3b383090fce09743b48aad0cb629c404c8a4c84bb0c244728acf05e6034c605872704a314bc526424f8e260a02124c2c717b109163de879b0f322f2412283c316ee1a6c3d742459462009c3c18a7484772dcc7d6423583de2b8c71c83ab15fa0052119c6e90dd61a9400a42298e86040a10fc5f50d6508765088eb7144d08662f485eb018d081e082810304520ce20fecaa1151e3e6454b41f98dde3f0a0f8c2db0e963cfa0f5c2b90ffd07966c5868b140507861b98774800f36a433f800683af2b3c571407981ca01e20e8c0d100f100de01b821e81df00dc077402f805e00dc11941cd806e00bc36941c1806e09720dfc03710c5000e01b8002836300dc0178b0c835300bc01b8ece831b00dc41b4185806e07c20c0c02f006e2cca096c02f19f5008601b802f0041046601b802f0645045e01b802f1c11042e01b802f109503fe01b802f1a9103e601b857681eb00bc6ba40f3805e1fb2002c02f0009039601787ea81bf00bc01b8abc81bb00bc01b881281a300dc017880e816b00bc01b87f2815f00bc01b8808813b00dc3f84097806e202a049c037100d023601b87ee80f300dc4014075805e00dc1de4073806e2b02038cacf10c900ce11284f88027004c049819b0066167c28180e50722037428e4033864a004c046809300660dfc1d08093033600e4192811701bd00ce009809300e5004e019809d00260dfc018c07100f1004e1928031002611348124013864a00c4175801301a2148c07a9025086611dc25481f88063004c068806d00720c9401881df0872025c6c781c08063004c1928c6880270344035809d006600e4192875f0ec6193428282e305ca074c0d48075002606440c0843708a20d7c00680af1301004e0d381a900da01ac05a8031078e03842a7801302f900c63b380f300621a3407c847d030a100207cc45117ce03d44e440318f8e235c01840f388aa18dc7a98524816b06a403580b5086e0d7c4c040b58a9e260203ac64d03521d7c3b380f900ea03cc0bd840508021f7c3a4873f0d5901d62dd87450b7a01d43e580b481f31454282875f0ece064407f89c901e616ec3a28075078a1a3425e8f2e81e716fc26b84df0d69034619280d10ec6193417181cf1e89034604e810b01a203cc07c8119032216fc0c68d80823303cc29180f901e6027408580d10066161c01c832501c216fc6c084d101ea11d4175811900de06c40aa8e8b086a427a08cc32505d60274034826f04d20a0c200811906be408207cc51d01e7027408580d100660c943b3844d08a203e4096819500de14840798743039e0baa096c767064a260429080e1001a0efc2028401056a1f7a07cc3250b7e146c0c8817b020a101420080cb08f21f7a068c32501a216ec3a285bd078a06fc0ca806f055e100c3e3850101f2113428d8d8f048a04b40e680ff018e11fc7458440839b363c17581cf016d03e629180f90c15) (ReplayFast.packedGroup 6 0x7dc17883ab01c71ed45fe8d0d04a606cc3f340db800e29d43278c1b11da333435c8d1f198e1314052c00714ea1de405240af83460bc2052c64f183623c43fe88e5159e23b466688e717be0c2435c8d970df206c446a815d076620ec1f382f10552068c0fb40a38c86056a04ec36f14f1025e508818b14b901960cb8a6c804b0eb40038a7501b6239c5f18c35036e1df453b831506ca0b5c47887fd11ca2b3c476881b102a2f7c012806507ca0f8c6d289f90546025c53785e71b8e1b3c00d86390cd21a045388a4d013a038c1a1409d826e056405281151056209c057802f16b5025e09b8365000e29d449a81bd0c9e025c0d2834302b2029408a882910562094002809d037e10a42fd4097800e29d43278315126a2144427882d012e06fc2fd8429000a028c62240db804a001c53a83151e221da44c48a710cb627e45268a5d0a66023c4ef40259b2200940cb85a914d900965398365000e29d418a811d075a053447388e511e2044c5f18acf0ffa30d416b8bcd188a01941f180250416028c07480da829b05fc0038a75062a1da40cb8a6d0f8a178427d8a4d0c921984538814d13f104760038a75062a06d43b4863906820b4c1eb8c370c5a047443f80b901a62174434877d186a2f3453b81b703ce083c3dc8cdd13f229c431e864914de293436c86190cf22cfc21a875f0ec217ac3d882b31d8a02da0daced111e106b60c48a5c832f001c71340db81b60ab441c8822806f00dc60e418b800e29d4327853313be14bc52680131476306c4768ccd11ce2f7c49a877d144e0b1c1bc852b04c61ae4360808d112a062c68f8917198d062e1b181b7119e27e20c4c53313bd06160038c1b14e905be5378027151d05a6166826482bf1934293414d8cde1f142f6824082931cf458a414587960f2400687090d922c5426b86b1068e1e6209cc8d71a2e1a4a09ac9f9004e281a096c1f507620bc2091c789000e29d4556864311da33340fc88f10ffa206c52e85750ae624d46b3811300a2023435f82a70dda0fa406888310a66062a028c61b005e037c39584c100a1044e47887fd11ca2b3c1d9815d07c900de3c38ed30f8a1bf401b40fb800e29d42998a5c81df14bc52e40e78f0e106437686f10c4e15bc2d4889e819308647c640c38612239c5f182d711e21ff44728acf00ca42b443b80930146030a05fcf271c461e446e340b1840608140918299188d02ae7ba8a148153029409a811281071dfc00a406781522852007c1b901ce003c7dc80ee801f019c07380fb0162009c0078bab0191003e03380e71be61f0c52387bf1536281415480fb152a07bc04180b10ee60bec0c48337001e019c16380fb01622ef40e980aa80cf039c79d8a8d01f62a5454d863b0162039c04180bf13d63ee43b687730f860cb4033411d986e2f4462241178c76231446c861d10b62dfc079888a81f7039c07780b11f72009c2f6870d0c6218bc229844f142a03de14885c2816302c40738689140a1a0c54d8355148e0aa43388a950cfa2a3431c80831506009c077806701f60b1c07b841914d21ba463c8f71125223142fc81b716d6096a07dca47060a07bc0a08d571afd03de0138afb058e052407b80170bea09546238ca1142a1ab4091848703d23f140da40f78c9a03dc0d64067940a291c1828a9b05522a540f78a8d1506253450e8fa11d8e24a44da834100ce1bb4422884317523ed45ef8be3166a2b3c4408b5315d20b6431082f518721aec1b9840f01460612077c0832015003e52381411afe0eb400740b181ce1a245028355148e0c143418a9b055219c454a81ef0cfa2a3431c808315061dac07788bd13d6062407d871501621d1455940fb948e1ebc14083ab001e35fa077ca051536291c1548a95143a3e84763811d1251039e52c8083150614a453440bf81060ffa056c4b70956156a055c5e7088d01e605e80c100f1027e6c88144810b05a40b8810880c329e41da800714ea0c7c2e08ed30fa229cc154898911da23944788ccd159e1ff41f3815f00c21bcc378811680c30c7c15483b50272197462d8ea505e6098424f84c301dd00ee0668a6c806f017c769400780c229cc05589f9017e28ec154803b010629b404f8a770f6e001c07387990f360fbc36b8151006e28440428c6502820cb41d689df1cc221fc434855916b900de04f8a7700761edc073808307de04cc3cc86b714ba018453980ab13f202fc51d82a9015a001c537893503860c4407d836506e204b4643884710ba26646fa890f006d04b604f8a7700761edc07380bf1476001c53780ad00c229cc05589f905521e6435b81c3062203ec1b2814111b6316c08ec6e90501039e0308a73015627e405f8a3b055200ec04f8a770f6e02b40038a6f06c6039c35b86d51a8a28440e1831101f73a7c43f88db1885039e1b1806114e602ac4fc80bf14760aa401d8083013e29dc3db88eb1632046c53880e7142202144ae814081cf001c537803b013e29dc3db808311d62c6408d8a7106c6018453980bf147602b405589f903860c44154892917d20eac119409f80760d5404f89df0076020c3fc8a6c813f018453980ab13f2001c53786b90076020c5368a5d0a52293404f86e90e1a072a04fc03b01061e1c20c809f14760184539800714de1ae401d808314da02ac4fc893511fa24fc50881ff025a29c204fc7870062))) (q (ReplayFast.packedGroup 6 0x17946338667011213fa02dc5f10d45014637e87b9028a1eba021c7450f6900ee2f682531246418c22c81e9025612bc85a40378f7a0aaa016c6090e85009603982f48027193412a8ac2800f01940038a75002628ec01b803b14220094513802d00b60c543b488e717c6010c07d89df03e229dc0288ce5166e29bc05c81b70bce017c3da866301c2064c290820702d2193202fc03b1422004c51d800714ea00dc0218025144e00b40f88a7700a229bc1d583c907960262016ca79002600dc01689f9012e017c538402d8086001c53a8013147600ec508831514f20ed402d80370ed2239456782f301a6067c5388bd30bda0bdc0f3822504120094513877914ee240c38e802d00c20f443748ae11eea02ac34a84ed04aa2e8a01dc00714ea004c51d8037013a27e418f898911ca2b3c01d806714e2027c53c8ac915c5027e01d8067013a004c51d803701620b1c0528a7700a229bc2098c068077001c53a8013147602744fc831f006e262447887fd0b82289c04f877d12e229dc1b1803a814b17041c5803b8f7600ea033c09d13f2016c0038a750086004c51d85ed014a29dc1c581f1005a2c9453c80610c9a14141e882551a861ba403340a5858e00dc0218013147601445378ba304aa02945e98e291f3e3d92052c00714ea094452e409d806e025c538809d014a0e6c53c801300bd029653780a5144e02743c08a7901931eec06b40a5813a016c0038a75002628ec01b8a5d058e0e2c0c288e717be028c17183290311028e0db81d5159a30a41f5409d802628ec01b8a77013a0144537409d800e29d452e804301c6293434088cd0bce12e40c44097800e29d452e80430122094202dc0370086001c0748a748013050c004403794e6016c50886df006d016e0098a3b14e60094513805b1bb629da02dc013147600945138a730ef2016a02fc00714ea28ec1848aad11ca2b3c48180a2808716a453c8ebd0086004c51d805f142200946ed8a2680bf1b7c021c5a914f20b441a080131476001c53a85a914f200d404e8309076a010c0f38291043a35c443688f100bd010e2d48a79002628ec1da85a7006a010c2c88097014a23944818253015502760218591002628ec0038a75075600d40458297052602742d48a79012e0c2466a80ab8c7e29c42f680aa813b16a40098a79079e376c75e404380861f8453c40439b0e004c51d800714ea0274374859115920c243d289070fee029431c877914ee108c021805e814b001c53a8013183628ea04ec0131476001c53a83090f4e3b4c3e88a79013e1ba42c8801314760cf402fca73000e29d43b489890c72196c12b89f9017e29343678cce808729bc31e80a48027017c009804314f2039c04e87d51d79027604e80430026017c01a828f080e027c1c28ed2813b010c00985cf013e2fbc769409794e6001c53a865d0cb6190c12b89f9149a29c42f28b468087004c3f0805e8027027402187d5002608f41684013800e29d40098a110ef229dc3ea80c9012e0c6418d89f913be066c06d85dc81931de453b80c901dd025e3bc8a77012e001c53a876904ae2ca45cf40ef8d6e1de453b87d5012e29cc0038a7500be1ba44768ccd0e6a177c271872b1222095a074c65d0cb6190c4fc8a4d012229c2073c29b02f6137c0064097806e001c53a80e3149a13ec3ee8097044606b204bc00714ea038c52687dd00be30a452e8397057614cc4ef819b03da025c20340e3800e03bc53a4097853600d201bc03714ed017e04b878700be3b4a026c253049a013400684870922085202fc7c90efa017c51340db8faa16146148583072e0d5a064c199159502be1df84f2814b1bec5384097927629da009ca5d000e29d42978533149a004c4ef407783b203243ac405b835629e2028c00714ea0c2449a864f0d72016c03b805115562bcc666881b03e6239c4728f170bfa216c5ca8acf03760bc41d9802f012e048c69b409786f20f64046849b0e65016e0038a750c9e23b460d4051800e29d432786b91836239c5ef80770bfa23b46668b95126a02bc6638733054e01442508d37127e025a028c64f0d72306c4738bdf0bfa23b402d881b199a2e5418480db0f16044c02880a515ad036e35c8d37127e0de40c640af800e29d432786b91836239c5ef80770bfa23b4666881b16fe3c5c02d88e5159e2e541848935093602bc69b8377127e0de40c6808d15c60ecc06f40af800e29d403b83090f16048a052c64f183623b466686b910362dfc4728acf11ce2f7c18486bd0f0a04f407f4077800e29d43278c1b11da33344738b9517be24d418486b900ee1afc3968e79054617f42fd80a5093628441ba8785127e044c010813d01ea03e2052c71d000e29d432786b90efa289c5388c1b11da333403b872d014a0a8c35f80db11ca2b3c4738bdf06120f5c3c385fd1da61c3407440a5800e29d460d88e5159e239c5ef830907ae1e1c0d180af0bfa38e41d581bd14f2284416385ed0e1a038a03bc00714ea193c60d88e5159e23b466688e7172a2f7c18486b9014a13143998077015e0eac1ec80e71a6d01de0038a750c9e306c4768ccd0d7202942628733054e24d43be86f114f201dc37480db14e2239456788e7172a2f7c513830907ae1e1c38e85fd0bf603a450883750f0a24fc010813d094203e406185c1075640e2074c5ed05a60b1c0e38835103a) (q (ReplayFast.packedGroup 6 0x1dec54f80311da6011c0d585ed04fa14d407f40478016001c3bd8a8d152a011c007800b000e1dec54f871d00623b4c75e8c99148e0c241d883b300b634447cc84c70dee02d446a405b801600c476983ab03ce016a023c00f0016001c3bd8a9f152a18f446e86b7002200c476980471932291c1848c1b0082239c47288f103e62f7c56787fd0bfa17ec179806301a601fc1e483cb0266253455f80a1035229a203fc00b00623b4c02dc1390f6a1d246b08744808f003c00580070ef62a7c0188ed303ce328c523804186122b4c60d4011801e002c003877b153e00c476982550bea32840308c470d6e12bc1d583c3148e0c24008849d06c620147478a1d00822a340f4894700b62a5431e8c1b064223940db8acf1776027a020c00b002e00c412a85f5142a32847698c470786004424e80070ef601842578e8f143a0d8c52384d507920eac363820d007e06bc2cc8a0503ce2062008c00f0016001c3bd80311da62a7c62383c3148e0c24650801704aa17d450a84d507920eac03080110d8e083401f81af0b3228140f38ad313110046007800b1da600c41e18173000e1dec54f8a4706120eac35b8a8d03d200443a0818f152a18f460d88e711ca2f7c56785fd05e206dc0f3809e8023002c46b8ed28017009c4c0800b024a011c27680cf04aa17d400886b517fa018457a8493015e0f4a008c0271302002c02380cf04aa00442a98041043d0046013898100160494008804709da033c3bc850300fa047c03f8699048d004600580cb004e26040928047019e13b408f850300fe1a64008855a80ff17d488880d500de00341dc8d5480fb003c8094041804e26040058125008e033c06588330ef2350c02080aa808f01f40234011801e009c0084047804e26040058125008e445c37f85f3092a419c35b80830a12156c0658779002a2a3c020808714d614bc52d8ac5020e2a5c0748fca808f142424a85f3004e26040058125023e01bc03e855b015a12ec57284250dfe116c023407d801e009c00584950a9a0046809850b0ef201fa005c0270016145c00887790a160052005c027130213b4005810106b60d7c24e824d05720d1428c82b902f605dc2b28ce9016d002e00780e7004e26040718779020a03ac013898101ce038c3bc8105002a0d8c50f800b012a01840a984b101e22a3c0db80870641002e013898101ce038c3bc8105044e03e4052800f203e407415c80270ef2287c524801506c613b429e800b00de053c05b80d302f200341298361075635bc433886d17c623c416a9007036e021c22f816e8017003c80f82b9004e1de450f8a49002a13b429e824d1d5e09c413a82790d5a0eac77b807d0bda179c0058a97151e412c04381350f0a08dc11c80b9067603f405b40a58572009c0718779143e260408280f9002a0d8c27680a5016603ec7578a8f01720eac04380b70ed2034c4424105804e010207cc02701c61de400a80f90082432a07cc00f004e038c3bc80e713020dfc075c3871d1e0e242468095025207aa071c00f153e03e45238309004e03e4073898101d60e1c7478389091a025407140f981ce009c4c083811e56123465080e381c607aa075c00f148e089c50e8a9f06c6039c013898109da0b2c07c80eb0bea0254030806902a612c43738a8d01e206dc190863d0caa2a5407fce0714b103c60138981196a17d47f08bbf1a2503ae0758027130213b415c80b701a635bc434887f07ca03c43a189ea81d7003c54f8027130213b474182d710b22f8c567887d05e242b41f183e503ce034c109817f01d628144f58105020608b404f82b9016d03e60078227143a2a7c1b180b9029e0c4c48f8e8300de228404a83470c7209c435685ed0bce38745c18a9504862632073c027130213b407c84930d4e0d8409d80e710a503ee01380150166287c54780871d0503e6013898101f215942b082b904aa087c419849c81f3009c4c084ed01ce0d841298ea08023009c4c084950a12145c2b180e30022445a071c00f153e35ac7f2401189be17cc126906704f20d7476a829b0021032e0138981023e154c06580cf0be6020c0718c4118f9038e00780271302032c0678083151a17cc2a98125153e1bfc44c80e300221c4414d90a5152a1adc25d86e701d23c74077d0d50ed103a647388ed17be206c2fd84271139038e00780271302032c0678083153e049437f889915361ba454685f30aa6047c38784dd152a002c13f8427096e01bc833827304ee1adc2fd88b715e62f7c59a88ed11b2187c3b4872d03ce0bec10882371409032e0078553004e2604092811f15462a7c16682550bea328410f86e90dfe1adc25d883309622a6c0378ce1151a226413b85711192079c03e834b09a62a540058bf9118a31cc5ef88db0bf61cac2138465163d020e092811f0a1212542f98351102242940378485001901fe534800f004e2a8c54f852b08e63a6a025c027000d003e025800f0282009c3c1800680cf01a4065839c8097012c007c07f000e019c3bd800e80cf01fc00380830f6e0a043a5806681b713b464e9062816309341ac835d0ec213b48338adb083604ba055c663199502960a983a8813f17d40b4409d83020bf41f48dd106e2074204cc1411461005600a8aa0812f39cc489408987aa040a039cacd187606a2033c7570f61019632186ed1aa501862fa8ce680bf) (ReplayFast.packedGroup 6 0x56409d8f2682a31dfc0a68145026e04840b4813b023e3c9c7914149828a1e7a090c14d028a04dc0b7410582720522080c05b08e903e60938ab90259001e09d800700d701ac09286fe81870b1c02786631759022e2db8520810b05dc58880b280ff165c06f4079862a23c43fe81e1018501ae08f806b18c2033a035c13d0be61aaa02ec00b00ba003c0358b730f3e01ac007810500fe01e4080407f96e603aa03cc00f00d603e403f805d02aa056c17d815101f201ac0b2806f001e0bec03f8155008a0adc090808f035a021407c816500de0174007807903921e8c5b9810501b6022c0be8abb001906560be8abb02c505f63b085f3019e0d7a045c16500de022c1df81630ec2237a0a8c175032a0542090c00f00d62dcc07c807f02aa0bec090806f032a388c0a8c151117101ae0d5800f02fa01fc07c815500ba0bec035819907f61e7a0d6cdd31209066602281988357003c0be87bd02021dfc0af417d80d6003c0be8037020a02643c0810082fb003c1c28bc882b71f540be89f5044613d45b94155820a002c0aa815b016d058e1269067015e058c85a41a98bca32fa0d2c0b7034714a404a419f84a61c543564155820a05520acd0a50ba6003409c815902dd050e0a080690ba6050a0a7c5ed0e1e053a0bec7d522321e8415b8c2882ab05f404a405d80ba01fe4ea807f010501f62d3845d024614740fd864c80bb003c02e8037001501760078105020201f43c0877f01322b2c02e80c5832a059406241058606014c2d88303001e041449d8e0a818b047c24e81550272031409e800683370114340847e829f05043554143828604e40a0814f02dd064609d816e82fb14a4082415b9276003a042c0e1032232c4042815b02f9066661589dc832f047c003418f828a063a0a4c0cf02d1050e0a1814900dd01fe180807e8327105c66c418f827205ba0c6cf250f32057c793418b8bd62c5a0c4c165031100b6326802d0a4106260af806e82f3034c07082f51ea62f12029c1790096014c3c18a0880a700f40298a1c830b1934009888f1a8505ee30886170d0225820bcca131cbe020a0bbc309060a032a02ac14102dd000e02a800280d301a440841758a7a16220b9c53d086d05c629e8496800f158c003416f8ab6001a0b4c55f000d033e067800682cb160400341638aa6001a08fc11f000d0496092800682bf15fc003415b8b6a001a0acc5a5000d053e2d08006829b167c00341498afa001a0a2c57b000d050e2bc80068283124c003413d892a001a09dc48d000d04e615c8006826f140c00340538f0e002a001c053038100060008002826b18040e6412f8b06264203cc06d0475007e00f80788047008c0d4412b8b7636aa094c5f30ba1026e2f3809a806717b401941238bda0892090c6811e5101de1948076809b0954026411d8be216ba08ac841010d041e7268098820b34ec04341019ff6005206bc0d7001503fe2b2800681f71e0404c400f801e278a07cc00f03c903c6007836681df003c0fe40eb801e0912074c00f047d039e0078b0e81c7003c7ea40db801e401206ac00f1f55032e0078a02816f003c54040b5801e2522059c00f148902b600787e4814b003c54c4095801e295a043c00f14cd020e0078a1a80ff003c4f44075801e2a4a031c00f1515016e007868c80a3003c5524047801e14e2021cb2108a21824610403f804e002a01dc7450f523572013c6fd00a21ee43648c09189e009c1cb803b16e5009e3dc8c09007e1b2402886fd004e054c1cf827104d6052477d85f3183e3c5201fc6c90f72014437e86e10f32372c6a2803b8f5e12b464840318a5628e2008c00f1e7a16cc522400b80163b4c00880310cc60f2c01d875f0bea17cc09080da807700ec007800b000e1dec76980110e1a2a5454f86fd007e190c01886e9088a27fc40d88ed00c6016c023800f0016001c3bd8ed300221c3454a8a9f0dfa00fc32186e9088a010a031c00f0016001c3bd8ed300221c3454a8a9f0dfa00fc3218031058e03ba02dc00b1da600c400886630796350c438835b024205c420e8520808f0c241818a4706fe287201dc03b008e002c76980110cc6016c0ba852480b7011c00580311da6004433183cb196a1d5c0af4047801600c42768ed30022198c7cf825519d900ee00b803b112d010e7cb89fe8077002c3b18ed300221d5c28e4011801e004400580070ef62a7c76985a91fc90046007800b000e1dec769803100221ed41d58a9f0786291c1848043151a17b454a863d1836239456782f301a61d7c290401180163b4c3da800b00761aac01886ad04a63b4c1e5800d09aa0044326851c808700ec008800b00623b4c2f386ad0d56094c3268afb001a135456c403b801e002c76980070ef600ec10680310086059413e8a9f1c5236ca021c00f00163b4c003877b00760834363801100620a0457d87e70b52155c7af8f8a8077011c35b8043001e016c01f800b000e1dec5468011153e1e0c0188ed30502193457d87b5001a16a412987e704920f5c01d8a1d128e2a5418182b1155a0a7447281e7159e3e6417a82f102c601d2021c6b7008e002c02d8ed30116010a02dc00f0016001c3bd8a9f11322a340188ed307560f241e583c3001a291c1848c1b11ce23945ef8acf0bf60bcc069800f000e1dec0188ed305021f9c6058adf0e4d011e007800b000e)))) (q (q (ReplayFast.packedGroup 6 0xa9421680f7099a0e8c77d847701fa019a021c59300fd006600180c9008e2c842ae804300ee006436785e70012041c04d83ad0c72013460d852b00e22392021c00301921574184803f1642011c02a8051183623944788acf0ffa010c08383ad188a034c02c88650a56013202cc329008a390c08485bd02fe00b44668f3507c9010e02a800301922c84023803f07160b1c0278663050200ec5c5802d001a17d424e8ca1090e030c2c584cd1fea016c0214055800600fc064855d16421c34003803300b2041c0f38c1b15a20412026ca63209627da00cc0770102199c21c84b51a8a017a004c38b030a3322003c38b058e013c331828100762e2c0068b01000e2b2c0c24007858e0e2c58081230c9a069c004849c8007001c00180118efe0052001c0031caa1dfc003c00701b6001c00180110f023952008c003020d001e00886c9000e0044364806b1e4e127409c8019009a2efc129817d1bed0136793835d049a01343cf40198d9201ac793801901fe093409e858e800f057c09d80070ba604e200cc01902d201360b2806e80631e04083401180060dec3bf801100060dec07d8003015a00c200cc15f0321004600180ad00320dec3bf87810022041a00ec6cf0f2e2d240a985e70d5a1aac1358b1900dd0066001855d0032014400180ad06f6007474d805500e614ac007876911ca240c0268a6080e73d4474d405580060dec00c8e9b0a563842018c32702ca057c7938bc8803b000c05680d68033000c05680190846199c590401b8d9e1ab435589612006006a00cc0190062006400e89070fee14ac08a8c1a803b0064295801c8053372c0b2815f1a8a2f2200ec0290032000c056837b14c2045400e804d92620ed418483d1183625d42cd88ed11e2035c66687fd141e37540f0809d03020d3200ec11514c200a400186e90612306c4768ba9164217b4001837b08aa00cc3c08c3303ce289400e80ce80533d4400cc00316350046792818d02ca2e7a001c003002200646ed87831469008e359817104ea255a00cc0030efe00463e881451811000e00880150052000a008c0110006013457b80190046056c54b904b140d008e0118011009a000c00c85e70d9e1a040c580731b8e108c30883631a2a1e4c17081b7086a26140a5803501c633d411886430642383a01ac0450451008e02680030022006404d86390d0202143b488e5159e056c31540198bce1b3c714866708aa02043878dc70262008c21c8171158d0046001804d0d9e179c0088019006a37c4055805502861b3c03d8e231a8630a42c2864d016101ee2f38f27071e10e403d8173196901ce3cf87910c2501562f386cf0d02349405f40358bce1b3c5d686ad185205ec1778e228023000c2f386cf0032013433389c51b8e10e421a8f27017e13b44b080968007000c00a815b0006054400a4003809a000c01a8a49001e00445888d5915961dfc08f40358612000e0018a490f0205445104023826e053428e40038006008c51a804d00fa1da44728acf11da206c6228bcd01a6079c02a8035152e187422285250f06053201acbd300661c4401a4055809a01f43b488e5159e000c0118a35179a079c6228af7151e29ac4a888f10ffa23b466688e7102a2f8c5ef811d08c21704374828700662a5c0f986ed0f06051409b814d02d2043448d82591e2e17f402a815d022603641b4807280ab037c02a882f06da3532019c4551295008e0ad800382a22a3c0198a9714d62544026807d0ed2239456788ed103633344738be317be047423085c1024e008c077861d18f2079c0018445140e024450f8ddf014601540ab83b305e6034c6058525114a148a051c76911da206c30e844510b623945678ccd11ce2f8c2608b7f08921cc435d801f05b20b5c0db83d9013e0bcc3268888812329ac5ef82c707160242011c151151e013403e876911da206c08e8033152e049c535895111e21ff44728acf199a239c5f18bdf08c2170437486ed014601541d9815d0226010417983e704be07cc06c872100463c5a051ca6b0266377c5658a1f00c22d341c580d70c9a30a42e68521049a00b40768adc8123028c23482e2806705445478a6b009a01f43b488ed1752047422a85ed003a024450f8a07038626d40f3863700661e343ce411d82de2a7203ec63900a203c422a85ed00fa11ec0b540598c72357c028405581a203a402c805481d3037c068808d037e10bc66240cf93ee39744da409188aa024408e86750b5600d4098841f0c6613b484f829519960d8202ac89302b10066163838b169a006404b404d809a00543bf8781013205240a28137024203a40a6816900aa04f41c6824d024a003406784ed06b20a6c84741498dae1dfc074401d8bda0b1c1c58cc9003a193412a8b06809b0134899411f828a048409d8f7a820b0c245e6404d809a39a2074cc29029a04dc09081690276047c037404d876a0134014c7810efe050c014404d820a03a447289030f021e943bf80290b22051409b812102d204ec09e804d023e033c79384ed15962c1c03041059cea04140a4416f82a2056e3c0802881d303a460d4159837e13ac0c08732820b041429787811445041637586e90a5e294c2f681048293411c3758a630bda1ba4082cbad0efe05340a28149027604f4793806f020a055608f849c829332840c741438bce1b3c0a181450292) (q (ReplayFast.packedGroup 5 0xecc61c85cb05e61c94394816101b2187408b8119082222dc4068546803f15a407480f501be034406e88bf190e02340df882116de10bc2538513090202f47258024801f02dc02380b300ea014c5ef85c917c62dac0438529012a012c2b480b500ba03e40078ddf0f06032c04c8045005622b445788b510d231cc66687fd004203a43768b7f0c3a216c6ea8449003e144c2fc82d880432f8c6ef88170ad2165c1d9802118720bcc17881bf0e42058406c81f301ca187420885468057012c029878317c6377c07c8bdf0b92205c2b4802b01d203d425f85930dda172c447803305ae02f408c86bb037e2094017403382fe014c1b183df07b6350c398802d11b61d1443482531ade0d7406988bb020500be57482d7037a02a400f84830a8d00ae5f18ddf009615a40ab85970306198c2e580210d6e1c7c394806118721934016887f0e8a31cc0cf861d0be61114439402197be17f466281190042036408880a680330294294809500c602cc073808f08aa032c07881c30552003c422819d042d003e0e18bdf17c60b6428785fe800b17245b380188003001c0048003009600042958ab68003157401f811518362394567800f00a6011c590803b14c604b44738be314ca29845ef86bd11de22c452f893108de012c5068005005600bc02b8133030e0dcc000832105ae06dc72e80bb0066164c27285ca806702e406f80dd01e620842068e4b05ea079c04f802d0d8600d2015cc1b11e21ff447788b111ca2b3c02581570b2e060c1d98c390cc6172c6b7872501a600ac222842c805f306c4728acf025a239c5328bdf0d7a23b440d8ccd14be24c4230803309321aec6ea8c5316fe3c5c01781b71cba03742138429026a0114446844b0c42079c04f80a10c9a11340948bb6806703d447788b111da33340468043005e172c0198730800b306c4738be317be1af447887fd11da206c66688ef11ca118402584a10a86150429f85c70b8a15b40468093000200140ab83b31872059c3318041053e034c0f3842d08a2223c6b0800c800b221c04e802f00ca132c30f86b7088a11240f38431000a17fc0db809f014217cc0cf841480771c342f6845502f210b2019c3dd07be01e200cc1c506e22ba2004c0030f76012c2d48f3f14a2274404580ab0c9a05b409780cd002e17740b88c2910664232003c0030096006400386cf0bce002401940078032000c025800700671e0c04c4007800e00640438003019202dc2948095008e00fc025838b058e013c331828100762e2c016800d093a32842288173028e13341d18bfb0201001e00c80870006032405b8529012a011c01f80070e1a17b422a808f0066) (ReplayFast.packedGroup 4 0x24003c001070a001c791815502710026000838502ca057c565806f049a0adc1258194800f00041c2879f1e46065c09e81410d4213b40578706800b298c70887811362289411089f6800724ec000c003007e0004001800700a6012c00780b3010e029400480b70a520254006809906ca1b3c2f3800500ea365406586811b8e062c3088ac70c9a064c21c812b02e1003604380b70a5202540018047000e000436785e7033e1d14236802d00260614447800d071a0e3c65a80e1045632a40d085250d020222007c0030096005c0078783020d003e00b8001000e000c02587bb001d005e00380010006012c00c804716421b3c2f3819f0e8a00b4236801700c2174c00981850cc613344478171071a0e3c0708cb5095608ac65485250342066c0444019807a000a007c5ad1a2a1b3c2f3801d1286180c389826b0045001600085e5000e000c367870d023638a480181a90035000600180070012000401f80b7010e14a4296804700c602cc02980a50032014400788ab10fa01d40258569016a014c02e8005030e03041b98ddf07d221845b7813f0a261514087842b0b961ca43928116800b001407c88d9118a22ac433804b0ad202d401080f5003e164c37685cb0c3a1cc41ee844505e6034c21687570a49008646288ab10fa219c2b485970306))) (q (ReplayFast.packedGroup 3 0xe40234017800a021c00181a48027000c000803700130024002801501b61dfc00b4009800a020c00480cb00c6070c00a80a50f0e017470f8087002601d40f7810b17f243dc4624013800a005406d877f0025002600280150efe002407d4005800a00dc0004005800a000c72a40178d9e0004003818902be179c0b1814100d1004e0038165002d003636280c703be17cc03686b302ea04f2002c0030062001400190ee800b000c0068e9b00021dfc00980170a56001200bcacb000217b406a814f02be058c037401380020e14062400f80020e141638029000e05940af806f049a237c56e83f1170d003600180468013) (q (ReplayFast.packedGroup 2 0xe002800100120e54075801501f600240018001058e00440148007001e1e3c0c48165064a3a5c0e7800d0fe90046004800500020e5407580108013000401b8005000201240044005800a009c00087d30d92353c0188e548007000c009800100922c8400082bd0d0e1f4c5ff826c802700040098003002e) (ReplayFast.packedGroup 1 0x58001127600040048395000a02dc04380031c4600440c48dad03b60fcc6c784350345)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h44 h58 h59 h61 h64 h91 h106 h107 h117 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z945 u91 91),Z4044,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1634,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z308 71),Z3617,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1120 7),Z4144,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,Z2689⟩,⟨⟨Z574,Z3879,Z574,Z574⟩,(R u27 Z1378 27),Z2061,(R u117 Z2836 117)⟩,⟨⟨Z745,Z3966,Z745,Z745⟩,Z1509,Z2365,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3425,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z978,Z4077,Z978,Z978⟩,(R u65 Z1684 65),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,⟨Z1168,Z4166,Z1168,Z1168⟩,(R u6 Z1923 6),(R u117 Z2736 117)⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,Z1394,(R (R (R u107 Z2219 107) u108 108) u123 123),Z2863⟩,⟨⟨Z789,Z3984,Z789,Z789⟩,Z1529,Z2410,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z161,Z3506,Z161,Z161⟩,⟨Z1004,Z4096,Z1004,Z1004⟩,(R Z1744 u106 106),Z2651⟩,⟨⟨Z440,Z3783,Z440,Z440⟩,Z1212,(R u7 Z1965 7),Z2770⟩,⟨⟨(R u70 Z661 70),Z3927,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R u61 Z2284 61),Z2896⟩,⟨⟨Z858,Z4004,Z858,Z858⟩,Z1563,Z2435,Z3296⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3569,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1073 6),(R Z4116 u106 106),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,Z2667⟩,⟨⟨(R u107 Z507 107),Z3832,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1312,Z2005,Z2794⟩,⟨⟨(R u7 Z697 7),Z3946,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),(R Z2326 u125 125),(R u121 Z2943 121)⟩,⟨⟨Z895,Z4024,Z895,Z895⟩,Z1608,(R Z2486 u108 108),Z3312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z951,Z4049,Z951,Z951⟩,Z1638,Z2579⟩,⟨⟨(R u71 Z312 71),Z3642,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1139 71),Z4149,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,Z2693⟩,⟨⟨(R Z578 u108 108),Z3884,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u27 Z1382 27),(R u121 Z2107 121),Z2840⟩,⟨⟨Z758,Z3972,Z758,Z758⟩,Z1513,(R Z2377 u106 106),(R u61 Z3166 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z985,Z4082,Z985,Z985⟩,Z1699,Z2626⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R u70 Z1935 70),(R u117 Z2745 117)⟩,⟨⟨(R Z627 u69 69),Z3913,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,(R u44 Z2234 44),Z2875⟩,⟨⟨(R u65 Z824 65),Z3990,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,(R u107 Z2414 107),Z3247⟩⟩,⟨⟨⟨Z189,Z3512,Z189,Z189⟩,⟨Z1035,Z4101,Z1035,Z1035⟩,Z1758,Z2655⟩,⟨⟨Z453,Z3789,Z453,Z453⟩,(R u121 Z1251 121),(R u7 Z1978 7),(R u117 Z2781 117)⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2303,Z2900⟩,⟨⟨Z872,Z4010,Z872,Z872⟩,Z1575,(R u44 Z2453 44),Z3300⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3575,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1089 70),(R Z4121 u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2677⟩,⟨⟨Z528,Z3860,Z528,Z528⟩,(R Z1320 u122 122),Z2028,Z2806⟩,⟨⟨(R u71 Z714 71),Z3952,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1484,Z2330,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z4029,Z902,Z902⟩,(R Z1613 u64 64),(R u121 Z2522 121),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z4054,Z956,Z956⟩,(R u1 Z1653 1),(R Z2588 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3680,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1148 71),Z4154,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u117 Z1890 117),Z2697⟩,⟨⟨Z593,Z3898,Z593,Z593⟩,Z1386,Z2135,(R u117 Z2845 117)⟩,⟨⟨Z771,Z3976,Z771,Z771⟩,Z1518,Z2382,Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z993,Z4087,Z993,Z993⟩,Z1715,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3762,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1194,(R u70 Z1944 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z632 u69 69),(R Z3917 u106 106),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1419,(R u44 Z2238 44),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z832 65),(R Z3994 u106 106),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1539 27),(R u107 Z2419 107),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3524,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u117 Z1043 117),Z4106,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u107 Z1777 107),Z2659⟩,⟨⟨(R Z473 u106 106),Z3817,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1263 u91 91),(R u71 Z1993 71),(R u117 Z2785 117)⟩,⟨⟨(R u70 Z677 70),Z3937,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1465,Z2309,Z2905⟩,⟨⟨Z878,Z4014,Z878,Z878⟩,(R Z1583 u91 91),Z2469,Z3304⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3598,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1097 70),Z4134,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1835,Z2681⟩,⟨⟨(R u44 Z540 44),Z3864,(R u44 Z540 44),(R u44 Z540 44)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2043,Z2814⟩,⟨⟨(R u71 Z723 71),Z3956,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2341,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z911,Z4034,Z911,Z911⟩,Z1620,(R u121 Z2529 121),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z974,Z4059,Z974,Z974⟩,(R u65 Z1676 65),(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3696,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1155 71),Z4162,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R u117 Z2729 117)⟩,⟨⟨Z610,Z3903,Z610,Z610⟩,Z1390,(R u107 Z2211 107),Z2850⟩,⟨⟨Z781,Z3980,Z781,Z781⟩,Z1523,Z2390,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,(R Z4091 u106 106),Z1000,Z1000⟩,Z1731,Z2647⟩,⟨⟨Z421,Z3776,Z421,Z421⟩,Z1202,(R u70 Z1950 70),Z2764⟩,⟨⟨(R u6 Z647 6),Z3923,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1423 u91 91),(R u44 Z2242 44),Z2890⟩,⟨⟨Z849,Z4000,Z849,Z849⟩,(R u27 Z1547 27),Z2424,Z3292⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3563,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1060 6),Z4111,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1784,Z2663⟩,⟨⟨(R u27 Z486 27),Z3827,(R u27 Z486 27),(R u27 Z486 27)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2000 71),Z2790⟩,⟨⟨(R u7 Z688 7),Z3942,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1476 u125 125),Z2320,Z2909⟩,⟨⟨Z886,Z4019,Z886,Z886⟩,Z1589,(R Z2482 u108 108),Z3308⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),Z4139,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,Z2685⟩,⟨⟨Z558,Z3874,Z558,Z558⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2051,(R Z2832 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3962,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,Z2357,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z925,Z4039,Z925,Z925⟩,Z1628,Z2560,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3372,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z948 u91 91),Z4045,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1635,Z2568⟩,⟨⟨(R u71 Z309 71),Z3619,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1127 7),Z4145,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1863,Z2690⟩,⟨⟨(R Z575 u108 108),Z3880,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1379 27),(R u121 (R u107 Z2102 107) 121),Z2837⟩,⟨⟨Z749,Z3967,Z749,Z749⟩,Z1510,Z2369,(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3427,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z979,Z4078,Z979,Z979⟩,(R u65 Z1685 65),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1172,Z4167,Z1172,Z1172⟩,(R u6 Z1924 6),(R u117 Z2738 117)⟩,⟨⟨Z619,Z3908,Z619,Z619⟩,Z1412,(R (R (R u107 Z2220 107) u108 108) u123 123),Z2866⟩,⟨⟨(R u1 Z795 1),Z3987,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1530,Z2411,Z3211⟩⟩,⟨⟨⟨Z163,Z3508,Z163,Z163⟩,⟨(R (R Z1027 u5 5) u53 53),Z4098,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1745 u106 106),Z2652⟩,⟨⟨Z443,Z3784,Z443,Z443⟩,Z1213,(R u7 Z1967 7),Z2771⟩,⟨⟨(R u70 Z664 70),Z3928,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1449 u25 25),(R u61 Z2286 61),Z2897⟩,⟨⟨Z860,Z4007,Z860,Z860⟩,Z1564,Z2444,Z3297⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3570,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1074 6),(R Z4117 u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2674⟩,⟨⟨(R u107 Z513 107),Z3854,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1317 u122 122),Z2011,Z2796⟩,⟨⟨(R u7 Z703 7),Z3947,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,(R Z2327 u125 125),(R u121 Z2944 121)⟩,⟨⟨Z896,Z4025,Z896,Z896⟩,(R Z1609 u64 64),(R Z2487 u108 108),Z3314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z952,Z4050,Z952,Z952⟩,Z1639,Z2580⟩,⟨⟨(R u71 Z313 71),Z3644,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),Z4150,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u117 Z1884 117),Z2694⟩,⟨⟨(R Z579 u108 108),Z3886,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u27 Z1383 27),(R u121 Z2109 121),Z2841⟩,⟨⟨Z761,Z3973,Z761,Z761⟩,Z1514,(R Z2378 u106 106),(R u61 Z3168 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3446,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4083,Z990,Z990⟩,Z1701,Z2627⟩,⟨⟨(R u65 Z399 65),Z3759,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1184,(R u70 Z1938 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3914,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,(R u44 Z2235 44),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z826 65),Z3991,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R u107 Z2415 107),Z3257⟩⟩,⟨⟨⟨Z190,Z3515,Z190,Z190⟩,⟨(R u117 Z1037 117),(R Z4102 u106 106),(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1768 u43 43),Z2656⟩,⟨⟨Z459,Z3792,Z459,Z459⟩,(R u121 Z1252 121),Z1979,(R u117 Z2782 117)⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1459,Z2304,Z2901⟩,⟨⟨Z873,Z4011,Z873,Z873⟩,Z1576,(R Z2459 u64 64),Z3301⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3577,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1091 70),(R Z4122 u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,Z2678⟩,⟨⟨(R u44 Z534 44),Z3861,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1321 u122 122),Z2033,Z2811⟩,⟨⟨(R u71 Z717 71),Z3953,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,Z2332,Z3096⟩,⟨⟨(R u27 Z903 27),Z4030,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1614,(R u121 Z2523 121),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z4055,Z958,Z958⟩,(R u65 Z1670 65),(R Z2589 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3689,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1150 71),Z4155,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u117 Z1892 117),Z2698⟩,⟨⟨(R Z601 u5 5),Z3900,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1387,(R (R Z2142 u41 41) u58 58),(R u117 Z2846 117)⟩,⟨⟨Z772,Z3977,Z772,Z772⟩,Z1519,Z2384,Z3200⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z4088,Z994,Z994⟩,Z1720,Z2643⟩,⟨⟨(R u65 Z411 65),Z3763,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,(R u70 Z1946 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z633,(R Z3918 u106 106),Z633,Z633⟩,Z1420,(R u44 Z2239 44),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z835 65),Z3997,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1540 27),(R u107 Z2420 107),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3545,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u117 Z1045 117),Z4107,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1778,Z2660⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,Z1269,(R u71 Z1994 71),(R u117 Z2786 117)⟩,⟨⟨(R u70 Z679 70),Z3938,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,Z2311,Z2906⟩,⟨⟨Z880,Z4015,Z880,Z880⟩,(R Z1585 u91 91),Z2470,Z3305⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3599,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1099 70),Z4136,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1837,Z2682⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2045,Z2815⟩,⟨⟨(R u71 Z726 71),(R Z3957 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,Z2346,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u27 Z913 27),Z4035,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1622,(R u121 (R u117 Z2531 117) 121),Z3328⟩⟩⟩,⟨⟨⟨⟨Z35,Z3401,Z35,Z35⟩,⟨Z975,Z4060,Z975,Z975⟩,(R u65 Z1679 65),Z2594⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3707,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1156 71),Z4163,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),(R u117 Z2730 117)⟩,⟨⟨Z612,Z3904,Z612,Z612⟩,Z1391,(R u107 Z2214 107),Z2857⟩,⟨⟨Z784,Z3981,Z784,Z784⟩,Z1525,Z2392,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z4093,Z1001,Z1001⟩,(R Z1741 u106 106),Z2648⟩,⟨⟨Z427,Z3778,Z427,Z427⟩,Z1204,(R u70 Z1951 70),Z2765⟩,⟨⟨(R u6 Z650 6),Z3924,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1424 u91 91),(R u44 Z2243 44),Z2891⟩,⟨⟨Z852,Z4001,Z852,Z852⟩,(R u27 Z1552 27),(R u107 Z2425 107),Z3293⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3564,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z4112,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u107 Z1786 107),Z2664⟩,⟨⟨(R Z496 u43 43),Z3828,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1296,(R u71 Z2002 71),Z2791⟩,⟨⟨(R u7 Z691 7),Z3943,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),(R Z2323 u125 125),Z2910⟩,⟨⟨Z889,Z4020,Z889,Z889⟩,Z1590,(R Z2483 u108 108),Z3309⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3614,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,Z4140,Z1105,Z1105⟩,(R Z1849 u108 108),Z2686⟩,⟨⟨Z559,Z3875,Z559,Z559⟩,Z1375,Z2054,(R u117 Z2833 117)⟩,⟨⟨(R u71 Z732 71),Z3963,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1505,Z2358,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z928,Z4040,Z928,Z928⟩,Z1629,(R (R Z2562 u49 49) u58 58),Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z949 u91 91),Z4046,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1636,Z2570⟩,⟨⟨(R u71 Z310 71),Z3620,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1129 7),Z4146,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,Z2691⟩,⟨⟨(R Z576 u108 108),Z3881,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u27 Z1380 27),(R u121 (R u107 Z2104 107) 121),Z2838⟩,⟨⟨Z751,Z3968,Z751,Z751⟩,Z1511,Z2371,(R u61 (R Z3129 u53 53) 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z982,(R Z4079 u106 106),Z982,Z982⟩,Z1687,Z2621⟩,⟨⟨(R u1 Z373 1),Z3746,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1174,(R u6 Z1925 6),(R u117 Z2739 117)⟩,⟨⟨Z622,Z3911,Z622,Z622⟩,Z1413,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2869⟩,⟨⟨(R u1 Z798 1),Z3988,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,Z2412,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z187,Z3509,Z187,Z187⟩,⟨Z1032,Z4099,Z1032,Z1032⟩,Z1746,Z2653⟩,⟨⟨Z448,Z3786,Z448,Z448⟩,Z1215,(R u7 Z1968 7),(R Z2777 u53 53)⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1455,(R u61 Z2292 61),Z2898⟩,⟨⟨Z863,Z4008,Z863,Z863⟩,Z1569,(R u44 Z2446 44),Z3298⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3572,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1077 6),(R Z4119 u106 106),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1810 44),Z2675⟩,⟨⟨(R Z521 u91 91),Z3858,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1318 u122 122),Z2019,Z2797⟩,⟨⟨(R u7 Z704 7),Z3948,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,(R Z2328 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z897,Z4026,Z897,Z897⟩,(R Z1610 u64 64),(R u121 Z2516 121),Z3315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z4051,Z954,Z954⟩,Z1640,Z2583⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3645,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1144 71),Z4151,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u117 Z1886 117),Z2695⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,(R u27 Z1384 27),(R u44 Z2130 44),(R u117 Z2843 117)⟩,⟨⟨Z768,Z3974,Z768,Z768⟩,Z1516,(R Z2380 u106 106),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3456,Z88,Z88⟩,⟨Z991,Z4084,Z991,Z991⟩,Z1707,Z2630⟩,⟨⟨(R u65 Z403 65),Z3760,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1186,(R u70 Z1940 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z630 u69 69),Z3915,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1417,(R u44 Z2236 44),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z828 65),Z3992,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1535 27),Z2416,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3517,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u117 Z1039 117),Z4104,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u107 Z1774 107),Z2657⟩,⟨⟨(R Z469 u106 106),Z3810,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u121 Z1260 121),(R u71 Z1988 71),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,Z2306,Z2902⟩,⟨⟨Z875,Z4012,Z875,Z875⟩,(R Z1581 u91 91),Z2464,Z3302⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3579,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1093 70),Z4132,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,Z2679⟩,⟨⟨(R u44 Z536 44),Z3862,(R u44 Z536 44),(R u44 Z536 44)⟩,(R u27 Z1339 27),Z2038,Z2812⟩,⟨⟨(R u71 Z720 71),Z3954,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2333,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z905,Z4031,Z905,Z905⟩,Z1615,(R u121 (R u117 Z2525 117) 121),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z4056,Z972,Z972⟩,(R u65 Z1673 65),(R Z2591 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3690,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1152 71),Z4156,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u117 Z1895 117),Z2699⟩,⟨⟨(R Z602 u5 5),Z3901,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1388,(R u107 Z2207 107),(R u117 Z2847 117)⟩,⟨⟨Z777,Z3978,Z777,Z777⟩,Z1520,Z2385,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z4089,Z998,Z998⟩,Z1722,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3764,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1198,(R u70 Z1947 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3921,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R u44 Z2240 44),Z2887⟩,⟨⟨Z840,Z3998,Z840,Z840⟩,(R u27 Z1541 27),(R u107 Z2421 107),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3547,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1048 117),Z4109,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u107 Z1780 107),Z2661⟩,⟨⟨(R u27 Z477 27),Z3825,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1997 71),(R u117 Z2787 117)⟩,⟨⟨Z682,Z3940,Z682,Z682⟩,Z1468,Z2313,Z2907⟩,⟨⟨Z882,Z4016,Z882,Z882⟩,(R Z1586 u91 91),Z2471,Z3306⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3603,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1100 70),Z4137,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1846 u108 108),Z2683⟩,⟨⟨Z555,Z3868,Z555,Z555⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2048,Z2823⟩,⟨⟨(R u71 Z727 71),(R Z3958 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,Z2348,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u27 Z916 27),Z4036,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1623,(R u121 (R u117 Z2532 117) 121),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3403,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z976,Z4061,Z976,Z976⟩,(R u65 Z1681 65),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3708,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1158,Z4164,Z1158,Z1158⟩,(R u6 Z1920 6),(R u117 Z2732 117)⟩,⟨⟨Z613,Z3905,Z613,Z613⟩,Z1392,(R (R (R u107 Z2217 107) u108 108) u123 123),Z2859⟩,⟨⟨Z786,Z3982,Z786,Z786⟩,Z1526,(R Z2404 u43 43),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z4094,Z1002,Z1002⟩,Z1742,Z2649⟩,⟨⟨Z431,Z3780,Z431,Z431⟩,Z1207,Z1952,Z2766⟩,⟨⟨(R u6 Z651 6),Z3925,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1425 u91 91),Z2276,Z2892⟩,⟨⟨Z854,Z4002,Z854,Z854⟩,Z1558,(R u107 Z2427 107),Z3294⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3566,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),(R Z4114 u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1789 107),Z2665⟩,⟨⟨Z501,Z3829,Z501,Z501⟩,Z1301,(R u71 Z2003 71),Z2792⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),Z2324,Z2911⟩,⟨⟨Z892,(R Z4021 u106 106),Z892,Z892⟩,Z1595,(R Z2484 u108 108),Z3310⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,Z4141,Z1110,Z1110⟩,(R Z1850 u108 108),Z2687⟩,⟨⟨Z561,Z3876,Z561,Z561⟩,(R u27 Z1376 27),Z2059,(R u117 Z2834 117)⟩,⟨⟨Z735,Z3964,Z735,Z735⟩,Z1506,Z2359,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z931,Z4041,Z931,Z931⟩,Z1631,(R (R Z2563 u49 49) u58 58),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z950 u91 91),Z4047,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1637,Z2571⟩,⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1130 7),Z4147,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u117 Z1881 117),Z2692⟩,⟨⟨(R Z577 u108 108),Z3883,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u27 Z1381 27),(R u121 (R u107 Z2106 107) 121),Z2839⟩,⟨⟨Z755,Z3971,Z755,Z755⟩,Z1512,(R Z2376 u106 106),Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z983,Z4081,Z983,Z983⟩,Z1693,Z2623⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3756,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1178,Z1926,(R u117 Z2742 117)⟩,⟨⟨Z625,Z3912,Z625,Z625⟩,Z1414,(R (R u107 Z2222 107) u123 123),Z2872⟩,⟨⟨(R u65 Z821 65),Z3989,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1532,(R u107 Z2413 107),Z3245⟩⟩,⟨⟨⟨Z188,Z3510,Z188,Z188⟩,⟨(R u117 Z1034 117),Z4100,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1752,Z2654⟩,⟨⟨Z450,Z3787,Z450,Z450⟩,(R u121 Z1249 121),(R u7 Z1977 7),(R u117 Z2780 117)⟩,⟨⟨(R u70 Z668 70),Z3932,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,(R Z2298 u41 41),Z2899⟩,⟨⟨Z866,Z4009,Z866,Z866⟩,Z1570,(R u44 Z2448 44),Z3299⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3574,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1086 70),(R Z4120 u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1817 44),Z2676⟩,⟨⟨Z527,Z3859,Z527,Z527⟩,(R Z1319 u122 122),Z2025,Z2805⟩,⟨⟨Z709,Z3951,Z709,Z709⟩,Z1483,Z2329,Z3052⟩,⟨⟨Z898,Z4028,Z898,Z898⟩,(R Z1612 u64 64),(R u121 (R u117 Z2519 117) 121),Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z955,(R Z4052 u106 106),Z955,Z955⟩,(R u1 Z1644 1),Z2586⟩,⟨⟨Z315,Z3674,Z315,Z315⟩,⟨(R u71 Z1146 71),Z4152,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,Z2696⟩,⟨⟨Z587,Z3897,Z587,Z587⟩,(R u27 Z1385 27),(R u44 Z2132 44),(R u117 Z2844 117)⟩,⟨⟨Z769,Z3975,Z769,Z769⟩,Z1517,(R Z2381 u106 106),Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3465,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z4086,Z992,Z992⟩,Z1710,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3761,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1191,(R u70 Z1941 70),(R u117 Z2749 117)⟩,⟨⟨(R Z631 u69 69),Z3916,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1418,(R u44 Z2237 44),Z2882⟩,⟨⟨(R u65 Z830 65),(R Z3993 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,Z2418,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3521,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1041,Z4105,Z1041,Z1041⟩,Z1775,Z2658⟩,⟨⟨(R Z472 u106 106),Z3816,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u121 Z1261 121),(R u71 Z1991 71),(R u117 Z2784 117)⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,Z2307,Z2903⟩,⟨⟨Z876,Z4013,Z876,Z876⟩,(R Z1582 u91 91),Z2465,Z3303⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1095 70),Z4133,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1831,Z2680⟩,⟨⟨(R u44 Z537 44),Z3863,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u27 (R Z1343 u25 25) 27),Z2042,Z2813⟩,⟨⟨(R u71 Z721 71),Z3955,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2335,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u27 Z907 27),Z4032,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1617,(R u121 Z2528 121),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z4057,Z973,Z973⟩,(R u65 Z1675 65),(R Z2592 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3691,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),(R u117 Z2727 117)⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,Z1389,(R u107 Z2209 107),Z2849⟩,⟨⟨Z778,Z3979,Z778,Z778⟩,Z1522,Z2386,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z4090,Z999,Z999⟩,Z1725,(R Z2646 u123 123)⟩,⟨⟨Z417,Z3775,Z417,Z417⟩,Z1200,(R u70 Z1949 70),Z2753⟩,⟨⟨(R u6 Z644 6),Z3922,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1422 u91 91),(R u44 Z2241 44),Z2888⟩,⟨⟨Z845,Z3999,Z845,Z845⟩,Z1544,Z2422,Z3291⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3548,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u107 Z1783 107),Z2662⟩,⟨⟨(R u27 Z480 27),Z3826,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1999 71),(R u117 Z2788 117)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,Z1471,Z2317,Z2908⟩,⟨⟨Z884,Z4018,Z884,Z884⟩,Z1587,Z2475,Z3307⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3610,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4138,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1847 u108 108),Z2684⟩,⟨⟨Z556,Z3872,Z556,Z556⟩,(R (R u27 Z1347 27) u59 59),Z2049,(R Z2830 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3961,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,Z2351,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z921,(R Z4037 u106 106),Z921,Z921⟩,Z1626,Z2541,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3415,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z977,Z4062,Z977,Z977⟩,(R u65 Z1682 65),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4165,Z1163,Z1163⟩,(R u6 Z1921 6),(R u117 Z2733 117)⟩,⟨⟨Z616,Z3906,Z616,Z616⟩,Z1393,(R (R u107 Z2218 107) u108 108),Z2862⟩,⟨⟨Z787,Z3983,Z787,Z787⟩,Z1528,(R u107 Z2409 107),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3505,Z141,Z141⟩,⟨Z1003,Z4095,Z1003,Z1003⟩,(R Z1743 u106 106),Z2650⟩,⟨⟨Z437,Z3782,Z437,Z437⟩,Z1210,Z1958,Z2768⟩,⟨⟨Z656,Z3926,Z656,Z656⟩,(R Z1426 u91 91),(R u61 Z2279 61),Z2894⟩,⟨⟨Z856,Z4003,Z856,Z856⟩,Z1562,Z2432,Z3295⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3568,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1071 6),(R Z4115 u106 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1795,Z2666⟩,⟨⟨(R u107 Z504 107),Z3830,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1307,(R u71 Z2004 71),Z2793⟩,⟨⟨(R u7 Z695 7),Z3945,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),(R Z2325 u125 125),(R u121 Z2942 121)⟩,⟨⟨Z894,Z4023,Z894,Z894⟩,Z1601,Z2485,Z3311⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4143,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1851 u108 108),Z2688⟩,⟨⟨Z564,Z3877,Z564,Z564⟩,(R u27 Z1377 27),Z2060,(R u117 Z2835 117)⟩,⟨⟨Z739,Z3965,Z739,Z739⟩,Z1508,Z2363,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z937,Z4042,Z937,Z937⟩,Z1633,(R (R Z2565 u49 49) u58 58),Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
