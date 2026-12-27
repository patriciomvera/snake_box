import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2462265 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227927) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 16643981402) (lf 100617059377319) (lf 100617059377319)) (lf 12819308721) (lf 811075)) (node (node (lf 647199) (lf 3342687) (lf 647199) (lf 647199)) (lf 1433647) (lf 7969930299079227113608) (lf 68727060930667)) (node (node (lf 88520954929301) (lf 1106004) (lf 88520954929301) (lf 88520954929301)) (lf 103366241058964) (lf 62128917192781) (lf 1144046262788374702)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 68725987057741) (lf 8523726942))) (node (node (node (lf 565253) (lf 3309863) (lf 565253) (lf 565253)) (node (lf 128104984289447) (lf 138554169589866) (lf 128104984289447) (lf 128104984289447)) (lf 1153025970829459632) (lf 130307497435301)) (node (node (lf 401425) (lf 1089553) (lf 401425) (lf 401425)) (lf 12819226795) (lf 6241755211) (lf 110016824881924623630434348)) (node (node (lf 10404368998033204142098) (lf 17046757502) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 8855378520966094717072) (lf 132507192074449)) (node (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (lf 12685107357) (lf 69825498701855) (lf 17249067261))) (node (node (node (lf 79790579942186610048679940) (lf 3162431) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361732267) (lf 55531042021443) (lf 136905372803301)) (node (node (lf 46731190509587) (lf 1089626) (lf 46731190509587) (lf 46731190509587)) (lf 16174686381) (lf 15906480325) (lf 139104127590605)) (node (node (lf 10805813403) (lf 1187930) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 122060287819926) (lf 9445818464107209818288)) (node (node (lf 55528088969251) (lf 139650191573046) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148527) (lf 53332555735073) (lf 9482770506747171700960))) (node (node (node (lf 1417361) (lf 3162443) (lf 1417361) (lf 1417361)) (lf 4094042157) (lf 12027628456416746422278) (lf 61030211084363)) (node (node (lf 10256632915856606773254) (lf 1187847) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538661834789) (lf 14966989007) (lf 8523735147)) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (lf 16711622809) (lf 423388948615217178) (lf 68726792364093)) (node (node (lf 6641602578041397330052) (lf 131954818023496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819292319) (lf 141302345474265) (lf 3244301)))) (node (node (node (node (lf 548871) (lf 3244315) (lf 548871) (lf 548871)) (node (lf 819750800968704134) (lf 128657893703776) (lf 819750800968704134) (lf 819750800968704134)) (lf 17248542897) (lf 1876069)) (node (node (lf 1433745) (lf 3342701) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 8560262142083443753096) (lf 59930565189709)) (node (node (lf 88520954912905) (lf 15033491552) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 101553901350691461298487312) (lf 1144045712696787118)) (node (node (lf 53328528777241) (lf 125355600674856) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 105180088500219139439820828) (lf 69826371108926))) (node (node (node (lf 1613957) (lf 3309867) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 139654083887216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1153024871049330848) (lf 127558718357668)) (node (node (lf 1450129) (lf 11274616837) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 7315529805) (lf 132507057873101)) (node (node (lf 12483526811) (lf 11275477032) (lf 12483526811) (lf 12483526811)) (lf 66524279136309) (lf 6174711828) (lf 132507191877809)) (node (node (lf 2886000675) (lf 138550545711156) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 12913288357382577569822) (lf 17249067249))) (node (node (node (lf 6198790635083801870468) (lf 3309887) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361715875) (lf 55531042086981) (lf 136904835899561)) (node (node (lf 46732801155093) (lf 15301910628) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 5436465227) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 15302008932) (lf 10805813397) (lf 10805813397)) (lf 16711622839) (lf 16711885001) (lf 802866)) (node (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 436900847076114464) (lf 3219847))) (node (node (node (lf 1679493) (lf 3293515) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 44535120453701) (lf 61030076801099)) (node (node (lf 12282224791) (lf 10201653272) (lf 12282224791) (lf 12282224791)) (lf 31339638464533) (lf 16040714443) (lf 69826438324271)) (node (node (lf 6375858207) (lf 10201235480) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 53332555817045) (lf 68726725247036)) (node (node (lf 1368103) (lf 737364) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 123709622460577) (lf 3162383)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 139653010145376) (lf 22542605918217) (lf 22542605918217)) (lf 17248526521) (lf 59930162274341)) (node (node (lf 1695879) (lf 3187075) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 58829979607107) (lf 68727060930661)) (node (node (lf 7969822186296669536392) (lf 15704580202) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945622) (lf 123709085573321) (lf 62129789829168)) (node (node (lf 10805829785) (lf 138549740404776) (lf 10805829785) (lf 10805829785)) (lf 68723570860077) (lf 123160135041180) (lf 140754603065566))) (node (node (node (lf 319495) (lf 3309873) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 5033746499) (lf 6644359207)) (node (node (lf 3422724115) (lf 12214255621) (lf 3422724115) (lf 3422724115)) (lf 62125695672361) (lf 14027432139) (lf 130307900350637)) (node (node (lf 4093878299) (lf 12215001142) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 1827033) (lf 141303419347121)) (node (node (lf 6644129827) (lf 12214501430) (lf 6644129827) (lf 6644129827)) (lf 12685058205) (lf 140202833862863) (lf 17249050873))) (node (node (node (lf 368657) (lf 3227973) (lf 368657) (lf 368657)) (lf 1053937981860438178) (lf 125907840344261) (lf 132506789159081)) (node (node (lf 83418980840616371454885892) (lf 16107217008) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691405347) (lf 6375989323) (lf 69826572574827)) (node (node (lf 14832345237) (lf 16107315312) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 123709622395033) (lf 136904835801273)) (node (node (lf 99517145063587) (lf 136351925076026) (lf 99517145063587) (lf 99517145063587)) (lf 11732696719070832541726) (lf 123710025212113) (lf 3318163))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 40136872591368) (lf 495454789460115498)) (node (node (lf 13745439023113) (lf 12080701492) (lf 13745439023113) (lf 13745439023113)) (lf 252230719546621972) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 12819112095) (lf 128653061865496) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 51133398294605) (lf 140754468831452)) (node (node (lf 3154452519) (lf 16107044948) (lf 3154452519) (lf 3154452519)) (lf 140200551866527) (lf 9445746397716005126304) (lf 3293455)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 252227970163589128) (lf 138553766936676) (lf 252227970163589128) (lf 252227970163589128)) (lf 12416589985) (lf 486444291670442020)) (node (node (lf 927837191354318982) (lf 1089543) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 13826097355) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 16644104312) (lf 50031738724379) (lf 50031738724379)) (lf 104465954168998) (lf 132505178579145) (lf 141303419363565)) (node (node (lf 15100813469) (lf 109963242962996) (lf 15100813469) (lf 15100813469)) (lf 11658617006051033448476) (lf 53332690034767) (lf 140203706269886))) (node (node (node (lf 1368199) (lf 3178813) (lf 1368199) (lf 1368199)) (lf 58827831894059) (lf 46734143692867) (lf 60479716769830)) (node (node (lf 225194276496244755) (lf 13422862408) (lf 225194276496244755) (lf 225194276496244755)) (lf 11879702697) (lf 14027432133) (lf 132507057823949)) (node (node (lf 6241394717) (lf 13422960712) (lf 6241394717) (lf 6241394717)) (lf 11511025036863824265240) (lf 14564253847) (lf 132506789224625)) (node (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 1144037465621381278) (lf 141303956250849))) (node (node (node (lf 630813) (lf 3211591) (lf 630813) (lf 630813)) (lf 3020251173) (lf 1026932878649892996) (lf 1080992018976014504)) (node (node (lf 1237015) (lf 16912523388) (lf 1237015) (lf 1237015)) (lf 92484965266054652776169490) (lf 7449862223) (lf 7584211023)) (node (node (lf 2214846487) (lf 16912621692) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 52233044189259) (lf 136904768684216)) (node (node (lf 99517413531813) (lf 13422510152) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 123710025179297) (lf 3211529))) (node (node (node (lf 253959) (lf 3162463) (lf 253959) (lf 253959)) (lf 12684992677) (lf 128107132035271) (lf 129758144315562)) (node (node (lf 252219172996694036) (lf 12483354682) (lf 252219172996694036) (lf 252219172996694036)) (lf 846777897163456660) (lf 62127843434569) (lf 140203907735727)) (node (node (lf 14966579355) (lf 139648178307096) (lf 14966579355) (lf 14966579355)) (lf 270248416591036442) (lf 68725718605853) (lf 139104060407996)) (node (node (lf 3691372583) (lf 15033172058) (lf 3691372583) (lf 3691372583)) (lf 12819341497) (lf 7181475939) (lf 3227925))))) (node (node (node (node (node (lf 548869) (lf 3277079) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 16912449626) (lf 100617059360931) (lf 100617059360931)) (lf 12819308705) (lf 811043)) (node (node (lf 647215) (lf 3178861) (lf 647215) (lf 647215)) (lf 3288719403) (lf 8560226109437932765320) (lf 62129722712141)) (node (node (lf 84122774184073) (lf 737287) (lf 84122774184073) (lf 84122774184073)) (lf 846777897163456660) (lf 62128917192777) (lf 1080995317913600174)) (node (node (lf 1318945) (lf 11274977320) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 68725987057693) (lf 8523726910))) (node (node (node (lf 1122437) (lf 3162411) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 139653681234026) (lf 101716705222821) (lf 101716705222821)) (lf 1153025970829459616) (lf 129757943210180)) (node (node (lf 663569) (lf 1187973) (lf 663569) (lf 663569)) (lf 16040452267) (lf 7315497035) (lf 110016824868412175078228012)) (node (node (lf 10404369013426501156891) (lf 10200743953) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1515577) (lf 8855446076609906966672) (lf 132507192074417)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (lf 16980091067) (lf 69825364451407) (lf 141304358969585))) (node (node (node (lf 79791760533807327459983364) (lf 3211583) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 46734412161093) (lf 132506789388489)) (node (node (lf 46732801122323) (lf 15033171973) (lf 46732801122323) (lf 46732801122323)) (lf 16174686377) (lf 15906611405) (lf 139104127590573)) (node (node (lf 10537361557) (lf 15033171985) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 15101272265) (lf 9445818464106941382832)) (node (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 53332622934096) (lf 3162371))) (node (node (node (lf 1679505) (lf 3195211) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 13893181639) (lf 61030211084331)) (node (node (lf 100615985504407) (lf 1105937) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 16040730831) (lf 7449960527)) (node (node (lf 6375596059) (lf 100065759117336) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 50583642390554) (lf 8389492828)) (node (node (lf 8412490009117514285188) (lf 136352864600136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325175) (lf 123709890961569) (lf 3260685)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 131956428636256) (lf 819750800901554310) (lf 819750800901554310)) (lf 17248542881) (lf 59930162520133)) (node (node (lf 1695889) (lf 3244399) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 1663051) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 15301640199) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 114912858317001) (lf 1974385)) (node (node (lf 10625473221738958618640) (lf 128654135607336) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 139103322218701) (lf 69826371108926))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 138555109113976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 129757741613220)) (node (node (lf 1712273) (lf 11275378728) (lf 1712273) (lf 1712273)) (lf 8781505959783715651750) (lf 6241755205) (lf 132507057873069)) (node (node (lf 1286173) (lf 12080021521) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 5704810516) (lf 141303419347177)) (node (node (lf 3422871587) (lf 139650057355316) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 15101321423) (lf 17249067233))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167055019) (lf 97926090784102505085681668) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 15704342533) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 5436465223) (lf 9298240007367613317292)) (node (node (lf 12684894365) (lf 15704342545) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 14564270233) (lf 2039929)) (node (node (lf 55528894341157) (lf 125356808634426) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 53332622835744) (lf 3227907))) (node (node (node (lf 1417373) (lf 3342667) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 44535120453641) (lf 61030076801067)) (node (node (lf 819742003801809030) (lf 11274616839) (lf 819742003801809030) (lf 819742003801809030)) (lf 33538661720085) (lf 14966972615) (lf 8523735119)) (node (node (lf 3468267126628559306774) (lf 10201284632) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 34638710399003) (lf 53332555817037) (lf 68726725247036)) (node (node (lf 30239321546787) (lf 15033172052) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 9445746397716005191888) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (node (lf 2066251531580122365960) (lf 128658162139236) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12685025441) (lf 59380406698052)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 12175256455500821782594) (lf 62129722662989)) (node (node (lf 7969822190145161576584) (lf 16107044871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252231819058266134) (lf 132505178595529) (lf 62129789599792)) (node (node (lf 123705863954585) (lf 139649252048936) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 138553499295900) (lf 140754603065534))) (node (node (node (lf 581639) (lf 3277107) (lf 581639) (lf 581639)) (lf 8560118009301034107016) (lf 6644359235) (lf 7449665575)) (node (node (lf 1812127763) (lf 12214902838) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 13758980293) (lf 139104127639757)) (node (node (lf 6241361947) (lf 12482723857) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 1777863) (lf 132507057660081)) (node (node (lf 3615787041520735256611) (lf 12214550582) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 16980091061) (lf 140202833862815) (lf 141304224686305))) (node (node (node (lf 630801) (lf 3293509) (lf 630801) (lf 630801)) (lf 1053944579064430763) (lf 112163609419908) (lf 136904835670185)) (node (node (lf 99516339658901) (lf 16643981317) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 7449731147) (lf 62129856929871)) (node (node (lf 14832607389) (lf 16643981329) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 136904298930329) (lf 140754200363224)) (node (node (lf 125905424130211) (lf 138550948364346) (lf 125905424130211) (lf 125905424130211)) (lf 11732696719070832476190) (lf 141302345490653) (lf 3326211))) (node (node (node (lf 253969) (lf 3195229) (lf 253969) (lf 253969)) (lf 11879686309) (lf 43985364631560) (lf 130857723322570)) (node (node (lf 18143619768329) (lf 12214255623) (lf 18143619768329) (lf 18143619768329)) (lf 270245118056103956) (lf 1712209) (lf 132507192090831)) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 68725718605909) (lf 140754468831420)) (node (node (lf 3691323431) (lf 16643981396) (lf 3691323431) (lf 3691323431)) (lf 140200551833775) (lf 9445746397715736690848) (lf 3326223)))) (node (node (node (node (lf 73733) (lf 3309861) (lf 73733) (lf 73733)) (node (lf 252227970163572744) (lf 139653278580836) (lf 252227970163572744) (lf 252227970163572744)) (lf 17248493745) (lf 59380406452260)) (node (node (lf 1187857) (lf 1106053) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 15705145547) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 16912449543) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168982) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 15100813465) (lf 12080283700) (lf 15100813465) (lf 15100813465)) (lf 11658900734477227884572) (lf 69825498701915) (lf 141304359002361))) (node (node (node (lf 1630343) (lf 3195197) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 55530236715075) (lf 6577242150)) (node (node (lf 1220629) (lf 688133) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 14832771277) (lf 132507057823917)) (node (node (lf 4093878293) (lf 688145) (lf 4093878293) (lf 4093878293)) (lf 11511308765289750265880) (lf 1827015) (lf 9445818464107210014928)) (node (node (lf 93469629776035) (lf 131953610063926) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971869) (lf 1843297) (lf 17249018097))) (node (node (node (lf 630829) (lf 3227975) (lf 630829) (lf 630829)) (lf 4094009387) (lf 1630279) (lf 1117020815994978472)) (node (node (lf 30238247673875) (lf 17046683653) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 4058707078566841499718) (lf 7584210991)) (node (node (lf 4228128799) (lf 17046683665) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 52233044189211) (lf 1153058409375531192)) (node (node (lf 125905692598437) (lf 123158724870216) (lf 125905692598437) (lf 125905692598437)) (lf 12819325087) (lf 141302345490641) (lf 3227913))) (node (node (node (lf 385031) (lf 3211615) (lf 385031) (lf 385031)) (lf 15906218149) (lf 128107132035269) (lf 130857655943338)) (node (node (lf 252215324504653832) (lf 13422362631) (lf 252215324504653832) (lf 252215324504653832)) (lf 103366442524836) (lf 62128917192783) (lf 140203773485263)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 279255615845777434) (lf 53332555767885) (lf 1153060608667254972)) (node (node (lf 88858040197222780681601030) (lf 15301640282) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819341489) (lf 6778806339) (lf 3277077))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 783718705347707014) (lf 17046683738) (lf 783718705347707014) (lf 783718705347707014)) (lf 17248542905) (lf 7181459523)) (node (node (lf 9961593105864873607174) (lf 3244397) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 8560262138234951729288) (lf 62129722712109)) (node (node (lf 88520954929289) (lf 1106010) (lf 88520954929289) (lf 88520954929289)) (lf 1499191) (lf 101553310987325458780586000) (lf 9372026984762365821102)) (node (node (lf 53328528793629) (lf 11275026472) (lf 53328528793629) (lf 53328528793629)) (lf 103366643761306) (lf 68725718556749) (lf 8523595838))) (node (node (node (lf 1220741) (lf 3195179) (lf 1220741) (lf 1220741)) (node (lf 128104984289445) (lf 136355548954736) (lf 128104984289445) (lf 128104984289445)) (lf 1153025970829394080) (lf 129757943210148)) (node (node (lf 1187977) (lf 10200743941) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 5436448837) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 10201735192) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 51132995510293) (lf 141303419363537)) (node (node (lf 3422855203) (lf 131953475846196) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 69825364451359) (lf 17249067257))) (node (node (node (lf 79791760605864921497911300) (lf 3244351) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167038635) (lf 55530505183301) (lf 132506789388457)) (node (node (lf 29139004497941) (lf 15033475168) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 8707854109071898132676) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 15033573472) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 16711950553) (lf 9445818463007429755056)) (node (node (lf 29140078370853) (lf 12482936890) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 436900847076114464) (lf 3187075))) (node (node (node (lf 1286277) (lf 3244363) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 113263121064070) (lf 59930565173323)) (node (node (lf 10671562903) (lf 1187975) (lf 10671562903) (lf 10671562903)) (lf 29140480991253) (lf 13893198023) (lf 7449960495)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 9150418326558640242840) (lf 51683154018330) (lf 8389492796)) (node (node (lf 8412526040113556504708) (lf 138551887888456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325167) (lf 141302345474257) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3178785) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (lf 12685090993) (lf 59930162520101)) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 15301927012) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307581975) (lf 123709085573325) (lf 62129856946257)) (node (node (lf 10625756950164884652048) (lf 131952670539816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504349) (lf 139103322218653) (lf 141304358887647))) (node (node (node (lf 73735) (lf 3211569) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 139654620758136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 1062977070777794724)) (node (node (lf 1543675923) (lf 12080021509) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 7315497029) (lf 139104127639781)) (node (node (lf 2214830107) (lf 12080783412) (lf 2214830107) (lf 2214830107)) (lf 66524279136297) (lf 50583239688212) (lf 132507057856689)) (node (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 17114603743) (lf 141304224751857))) (node (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167022243) (lf 97926681079912863791333380) (lf 136905372803273)) (node (node (lf 83417800140907063963435012) (lf 15704563818) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 6376005711) (lf 1957999)) (node (node (lf 14832378013) (lf 15704662122) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 16711884953) (lf 141303956185305)) (node (node (lf 88253503491431971867082756) (lf 128655343566906) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 53332488618016) (lf 3260675))) (node (node (node (lf 1679517) (lf 3178833) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 44535120437257) (lf 495455339820105802)) (node (node (lf 1253401) (lf 11275395112) (lf 1253401) (lf 1253401)) (lf 270246767524986916) (lf 16040714439) (lf 8523735087)) (node (node (lf 10805829787) (lf 123155503644696) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 2751782947) (lf 15301640276) (lf 2751782947) (lf 2751782947)) (lf 140200551866551) (lf 8302034753247350751392) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 252227970163589156) (lf 131956697071716) (lf 252227970163589156) (lf 252227970163589156)) (lf 17248526513) (lf 59380406698020)) (node (node (lf 1695903) (lf 57349) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 12175328513094859710530) (lf 62129722662957)) (node (node (lf 7969822190145161560200) (lf 16107233392) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913847318) (lf 132506252353743) (lf 62129655382064)) (node (node (lf 15100813471) (lf 100067638165556) (lf 15100813471) (lf 15100813471)) (lf 68723570810925) (lf 138553297830044) (lf 140754602934462))) (node (node (node (lf 1122439) (lf 3178809) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 6644392003) (lf 7382777926)) (node (node (lf 3422740499) (lf 12482723845) (lf 3422740499) (lf 3422740499)) (lf 11216124826914795126800) (lf 14832738507) (lf 139104127639725)) (node (node (lf 2214830101) (lf 12483436602) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 1777815) (lf 141303419314385)) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (lf 16980091053) (lf 17114587343) (lf 17249050865))) (node (node (node (lf 368645) (lf 3342661) (lf 368645) (lf 368645)) (lf 1417261) (lf 125357748953220) (lf 1117024664621449416)) (node (node (lf 85772108734596) (lf 16644087928) (lf 85772108734596) (lf 85772108734596)) (lf 3959840803) (lf 6375989319) (lf 62129856929839)) (node (node (lf 8117414157133615939732) (lf 16644186232) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622837) (lf 136903761928345) (lf 140754200363192)) (node (node (lf 99517413499043) (lf 139650460008506) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070564040734) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 385041) (lf 3277149) (lf 385041) (lf 385041)) (lf 12685025453) (lf 43985364615176) (lf 130857723322538)) (node (node (lf 18143619751945) (lf 12214919222) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524872212) (lf 53331750412365) (lf 132507192090799)) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (lf 279256166205636650) (lf 51133398294557) (lf 140754468700348)) (node (node (lf 3154436131) (lf 16912449620) (lf 3154436131) (lf 3154436131)) (lf 140200551833759) (lf 9445746396616225063072) (lf 3178773)))) (node (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 131957099724906) (lf 97318121824421) (lf 97318121824421)) (lf 17248428193) (lf 130307766132901)) (node (node (lf 139273) (lf 139269) (lf 139273) (lf 139273)) (lf 16040468655) (lf 1679437) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 16912539772) (lf 50031738707987) (lf 50031738707987)) (lf 101167352037526) (lf 132506252353737) (lf 132507192107185)) (node (node (lf 8264866511433774596240) (lf 12080332852) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107381) (lf 53332690034719) (lf 141304359002353))) (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 46734412128323) (lf 7382548518)) (node (node (lf 29138736029715) (lf 1089620) (lf 29138736029715) (lf 29138736029715)) (lf 16174686383) (lf 15906513101) (lf 139104396091597)) (node (node (lf 6241361941) (lf 1187924) (lf 6241361941) (lf 6241361941)) (lf 12416639157) (lf 1826967) (lf 9445818464107210014896)) (node (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 53332690051153) (lf 17249018081))) (node (node (node (lf 9887797121271134814212) (lf 3260743) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234859) (lf 4899528771) (lf 1117024664621220008)) (node (node (lf 30238650343447) (lf 17046741118) (lf 30238650343447) (lf 30238650343447)) (lf 31339638579237) (lf 14027448523) (lf 69826572574799)) (node (node (lf 6375612447) (lf 17046839422) (lf 6375612447) (lf 6375612447)) (lf 12416524441) (lf 51683221266506) (lf 1153058409375531192)) (node (node (lf 125906229469349) (lf 125357748158536) (lf 125906229469349) (lf 125906229469349)) (lf 17114325179) (lf 123710025113761) (lf 3178765))) (node (node (node (lf 647175) (lf 3277151) (lf 647175) (lf 647175)) (lf 15906349229) (lf 128107668906181) (lf 1941613)) (node (node (lf 252219172996694024) (lf 13422878792) (lf 252219172996694024) (lf 252219172996694024)) (lf 103366442524820) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 68725987057749) (lf 2089087)) (node (node (lf 96218610196643) (lf 15704342618) (lf 96218610196643) (lf 96218610196643)) (lf 12819341473) (lf 6778806307) (lf 3162391))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 819747502366670982) (lf 125359358771296) (lf 819747502366670982) (lf 819747502366670982)) (lf 12819243169) (lf 7181459491)) (node (node (lf 1302673) (lf 3309933) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 8560262142083443769480) (lf 68726792478821)) (node (node (lf 119307817394327) (lf 15033171975) (lf 119307817394327) (lf 119307817394327)) (lf 34638441930791) (lf 101553901283135817486237712) (lf 1144046262788145326)) (node (node (lf 53328528793625) (lf 123156577386536) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 68725718556701) (lf 69826371108926))) (node (node (node (lf 1351813) (lf 3244331) (lf 1351813) (lf 1351813)) (node (lf 128105521160357) (lf 138554572243056) (lf 128105521160357) (lf 128105521160357)) (lf 1153025970560958624) (lf 1062977070777794724)) (node (node (lf 1319057) (lf 10201636888) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 6241787981) (lf 139104396091627)) (node (node (lf 10604478619) (lf 11274616849) (lf 10604478619) (lf 10604478619)) (lf 31339772813337) (lf 6174711876) (lf 141303419363505)) (node (node (lf 6644080675) (lf 136351522422836) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 12913153249393756454942) (lf 141304358904033))) (node (node (node (lf 110512261243017) (lf 3277119) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 55531042054213) (lf 136904835899593)) (node (node (lf 46731190542357) (lf 15301640197) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 14832345243) (lf 15301640209) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 15101272217) (lf 811059)) (node (node (lf 55528357437477) (lf 12482986042) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 53332622934048) (lf 3195139))) (node (node (node (lf 1417349) (lf 3260747) (lf 1417349) (lf 1417349)) (lf 7315234853) (lf 1646665) (lf 59930565173291)) (node (node (lf 12282175639) (lf 10200743943) (lf 12282175639) (lf 12282175639)) (lf 33538930286629) (lf 14966972619) (lf 69826438324303)) (node (node (lf 6375596055) (lf 109961363914776) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1810525) (lf 8389361724)) (node (node (lf 8412526040113757855876) (lf 139651399532616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325151) (lf 123709890896033) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3211553) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 138553498501216) (lf 26940786663461) (lf 26940786663461)) (lf 12685090977) (lf 55531981545509)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 58829979639883) (lf 68726792478765)) (node (node (lf 7969822190145161576596) (lf 15704342535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913945638) (lf 132505178595533) (lf 62129789829200)) (node (node (lf 10805829789) (lf 136350717116456) (lf 10805829789) (lf 10805829789)) (lf 68723570860085) (lf 138553499295948) (lf 141304358887615))) (node (node (node (lf 188423) (lf 3244337) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 139654889193596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 7449894951)) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (lf 62125695688745) (lf 7315628109) (lf 130307900350669)) (node (node (lf 1946378261) (lf 12214255633) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 50583239688212) (lf 141303419347153)) (node (node (lf 3422904355) (lf 109963377180726) (lf 3422904355) (lf 3422904355)) (lf 12685058221) (lf 15101321375) (lf 141304224751841))) (node (node (node (lf 237585) (lf 3195205) (lf 237585) (lf 237585)) (lf 837765199746654370) (lf 97926681115943859833552900) (lf 136905372803241)) (node (node (lf 83418980732527781374738436) (lf 16107044869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959873587) (lf 7449747535) (lf 7584211051)) (node (node (lf 12684861589) (lf 16107044881) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 136904298930377) (lf 141303956185273)) (node (node (lf 88255274378863047984037892) (lf 131953878499386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732412989545260630046) (lf 123710025212121) (lf 3293443))) (node (node (node (lf 1679533) (lf 3211601) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 43985364631620) (lf 495455339820105770)) (node (node (lf 18143619768341) (lf 12080021511) (lf 18143619768341) (lf 18143619768341)) (lf 270246767524986900) (lf 16040845519) (lf 110621361578709332567638062)) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 53332555816989) (lf 139104127525053)) (node (node (lf 30239724216359) (lf 15704342612) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 9445746397716005191840) (lf 3260687)))) (node (node (node (node (lf 10872733828) (lf 3195173) (lf 10872733828) (lf 10872733828)) (node (lf 252224121671548936) (lf 136354743648356) (lf 252224121671548936) (lf 252224121671548936)) (lf 17248526497) (lf 55531914428452)) (node (node (lf 1695919) (lf 1105925) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 1269787) (lf 16643981319) (lf 1269787) (lf 1269787)) (lf 279253416822489110) (lf 123709085556937) (lf 132507192107241)) (node (node (lf 10805813401) (lf 102266661453876) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 1826911) (lf 1153061708313116862))) (node (node (node (lf 1237127) (lf 3227961) (lf 1237127) (lf 1237127)) (lf 58827831877675) (lf 1613893) (lf 7382777894)) (node (node (lf 3422773267) (lf 12483338298) (lf 3422773267) (lf 3422773267)) (lf 11216124826914660876304) (lf 15906480331) (lf 139104396091621)) (node (node (lf 4093911069) (lf 13422362641) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 14967054487) (lf 141303419314353)) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (lf 16980091037) (lf 17114587295) (lf 17249050849))) (node (node (node (lf 368669) (lf 3162439) (lf 368669) (lf 368669)) (lf 3288703019) (lf 125358017388676) (lf 1117024664621449384)) (node (node (lf 98966516703364) (lf 16912449541) (lf 98966516703364) (lf 98966516703364)) (lf 3959840787) (lf 7449731143) (lf 8523751535)) (node (node (lf 1302559) (lf 16912449553) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 1117015867454455960) (lf 140754200232120)) (node (node (lf 125906229436579) (lf 13422461000) (lf 125906229436579) (lf 125906229436579)) (lf 12819325111) (lf 123710025179345) (lf 3178761))) (node (node (node (lf 647185) (lf 3342685) (lf 647185) (lf 647185)) (lf 15906250925) (lf 128106595147973) (lf 1071986469458493610)) (node (node (lf 2066179465188917542920) (lf 12482723847) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 103915996881045) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 12819095707) (lf 138548666662936) (lf 12819095707) (lf 12819095707)) (lf 279256166205636634) (lf 68725718605901) (lf 1153060608667254972)) (node (node (lf 3691307043) (lf 17046683732) (lf 3691307043) (lf 3691307043)) (lf 9371806279240076607646) (lf 827491) (lf 3195157)))) (node (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 136355146301546) (lf 128104447402149) (lf 128104447402149)) (lf 855787295642878112) (lf 128108474179749)) (node (node (lf 270353) (lf 1187845) (lf 270353) (lf 270353)) (lf 11745452199) (lf 5167996997) (lf 110016382146554406048989228)) (node (node (lf 10404224882845128286226) (lf 17046683655) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 8265082710607389065360) (lf 141303419363561)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 12685107373) (lf 69825498701903) (lf 141304359002337))) (node (node (node (lf 40134926082057) (lf 3309885) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609451) (lf 55530505150531) (lf 60479716769830)) (node (node (lf 46730922074131) (lf 737285) (lf 46730922074131) (lf 46730922074131)) (lf 11879686313) (lf 14832738501) (lf 139104396091565)) (node (node (lf 6241624093) (lf 737297) (lf 6241624093) (lf 6241624093)) (lf 101717107974313) (lf 14966907031) (lf 8892402629997261095088)) (node (node (lf 29139809902627) (lf 138550679928886) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 53332689952801) (lf 17248952545))) (node (node (node (lf 1286289) (lf 3342663) (lf 1286289) (lf 1286289)) (lf 3288703013) (lf 5302198343) (lf 1925227)) (node (node (lf 10256524826167014998022) (lf 139271) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 31339638579221) (lf 14027448519) (lf 69826572574767)) (node (node (lf 2080595991) (lf 92369177608216) (lf 2080595991) (lf 2080595991)) (lf 16711622825) (lf 51683221266458) (lf 2072701)) (node (node (lf 125906229502117) (lf 128656283091016) (lf 125906229502117) (lf 125906229502117)) (lf 12819292335) (lf 141302345490593) (lf 3195149))) (node (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 8560262142083443769540) (lf 62129722712165)) (node (node (lf 252219172996677640) (lf 688135) (lf 252219172996677640) (lf 252219172996677640)) (lf 101167217803412) (lf 62127843418185) (lf 1144046262788374734)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 53332555767837) (lf 69826438225983)) (node (node (lf 100616656707747) (lf 16107044954) (lf 100616656707747) (lf 100616656707747)) (lf 17248542909) (lf 876643) (lf 3211543))))))
set_option maxRecDepth 524288 in
private def p2462265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc2060c0c1125207244968bb106a625342fc893d178a25643438b8f1272150c4a28bc98afa1d8a5e2c05f114603545e24bc78ace1de25e2c0c11252072449681bd17812f0e33e877897830ecc1804bbf83e618ea5d8c0c11252072449681bd129a17e45d889590d0e24f417d8b8f071224e43b485430afa25125dec0bb0a552ec60608929039224b40de8b2c94b717e434484490c25294e343876490a7238444f809b017e031c523481583e60c4a3e8c2cf0e911f262fc87c78cfe184a3e2c8930f8d1f0e3e4844114b518e65298084818325342fc863912a219fc367820d037a238444f80a9014a026c30986370c6a1c3c38881e9034210ac25284690996097c11480c1064624b40e68357067e205440b881b124a24c43e287c90fa22ec43e187d910a60044022844b017e03ea5dac5491769030610688e1113e02a4052809b0c6e18d4387871103d210ac252846904520c8c5de87c90f8e1f7c427801100ba112c16680c105de04fc2944bbd850a026c41682b2976f0b1c1884639837a25342fc8639176e24b40e187a912ba1b84470889f0152029404d86370c6a07a411686511272117422f87810f060a440b480850fd61f243e3801117770b343a446718ce219bc2518492976f25341a885f90152029411481e90c6e1b843d4895c8c73253431c867d0d0e18444ac8bb70ee12e6605480a706522e625dcc0c505dd2ede2b38527127918e60de894d0bf2184c21b8639176b24e4223893c97670f8c3c94bb191c2227c04d80db01ba28e231cc0ab015202943288743045a120c36681e908b618e25d7c67d14fd2eb64a089450ad2149a5d5c7dd00b92ea605480a706460ca420f83d712612e9e1c48766974b0f742124ba3971e24e251aca350fbd2e863c18b9f877e0dfa524c7c514912e761df838908492e6e343876297332e544984b97819214a25cac3e3084d2e4e06482ee97231a043b14b8f888e184a430c89110c12e362598456964f146c5934ac5876e2b125c5c34506312e165c28b898b161b043b84b8595ca2e125c3c1990b1a17ba5c2c7710ee616345624b8394d612625c0c4c300e216343644b7f897e114a5bec545140d2dee25f845696f30edc3ba4b7786622dd601f80fe96e705bc0bd842496e31bdc289874296df0f8c3ca4b6d86ba066c0894b6b8aa217ca5b4c3b305f92d9e2d585ea960705342618b0296cb0b0c2104b4786522d1a5b1c2a704612d863a2829d0e752d7e0fe822e96bb06d417d4b5b83fe0c725acc5ab16af118c2a04b5591961a1c4634b5384f201c25a8c35b0ead2d3e1ad8754969b02141e788478fde22344234b4b83d218f25a4c4f30be120ee449883a968f007c00e8b3a961313345844b4586a22baa566c351159921e6448887896870ae420f4ae1804200745704b41873a0bea3f9c3510586107a3eac0850faa1fca59fc38f06ed2cf628185ca96770b1c1784b3986861d6259bc6b900e12cd61d987749667165c5774b318dd61e02597c59f0f112cb61d982fa965719f43b24b298d7a1d12593c6b90e892c9635e8b0296470f8c5684b218dae2c7e2fb8634963b17dc31d4b1b8bee1b5c31b4b1987ae0c6a58bc3ed07012c56376878296272b6c45d4ac78f262b1c3ca4b11854a0262587c5a30dce1e2a586c3430ead2c2e2cf85cb1613133c3c04b0786aa1d5a582c5970f012c0e35f807096030d7c3ac4aff8c9a1d4a31fc6e10c7d2016448880495fb165c3c24afb8ca62aea57cc5b501312bde04281210fd6201e449880695eb1a4453f4af388220e02578c3a307012bbe36b878095db0ecc19e842295d70b0c2134ae987520e02573c5ff0c6d2b96361807095c70d7c3aa4ae18afa14ba56fc5450f7a1d4a56ec2c905e12b6e010801d0a552b661aa875495af15243a94ad587ba28fa569c59b0f092b4619e831a959f0f8c18d4acd858610a2565c7eb0dda0212564c35f058608c2563c5b70df20262562c3b500e12b0e19f831c95832aa44634abf8f621d5a55ec50308e92aee1ac875895731bac3c14ab78f661adc3b94ab586a207741154ab38dae1e0a558c351155f0e745564aa98bee2aa2556c1dd05f52aae34888c69553008400f8616954f15b43b34aa588be18d2551c5f70c2d207e447881e95431ec454fc3490ea92a763d0877095370b2454cc01f003a0bc254bc3490ead2a56356877295270d543dd875490b7223c42d4a918bfe1d22547c7ab0a8616b42f94a8d876610a2545c34306392a261d98772950f0b241c782ec950b0b1c19282f0950712fc0384a81888e185a53fc5f70c2929f634b869900b929ae25a8a6a94f70a0c11d4a7990c222444264a778c52189426086bb00e129d631486250982114a537c4ed14dd29ce126867a94e317e433f866e94df0aa404c4a6d8bf219c2535c4b70ee129a61f883ef0131299e37b879d0f2129964b680c9133d298e05d852894c30fc42db879894bf02ec1784a5d83e60c3a52dc7c70021291600881cb148929661d68a4094af19d433d827d096e01c252ac6fd0df60262529c7eb14a30174527c7c90fbd2936367863694971f140618a498f860042523c011148b01743e188910fb9290e3f4889110d9290635a86b300e128fe1ce8380947b0f143c14a3b888e276a51cc1f703f228de00880850f8e224c3f54a358f9228ce3f580849463121c24284b90a45) (q (ReplayFast.packedGroup 6 0x49c1178cbb032e0452673c9f70dae011c3488ce299cb240449e8ce10f261e542d685b513d629a44f4829d0df210844f883a319b627d2671c5f70c2a1c4431b81bd055a07a41144ce18f4227d43d489f10f56337e4f58cdd93d2336e2b68c3699b305b40a0819c99af11440384cd5808e066c2a8811299a727c4668c64f0ea9333e3248754999b0e243b24ccb8ca6304a664c6530eb5331e1a28319120222f40ff8016998b17fc4f74cc38f7e14743a14cc1927a22f4213841f0f6a0e241d0839f13ea1d94038867d0a321cfa65fc4510c4532f61c3837f028a295a59bc39d083d1aee35d8b36997705443bc87750e5632ca65cc2b3010a324c41548579122215a65bc6150c3617ec2254cb5859e0f141bb4cb380da01ac3624c818b0632043b34cb185460942657c58b0b1a01c2656c41107fe0c62655c5030d9e1a043874ca985fe0bec0a780d4994b0f84071831a94eb29d4014862897bf009c563c1d3002d1c5e2fb8b8e8c331e8c30c8717158e226c4788c9507661dd45ef86bf164a054435b889b002a078c1804c958c9e2fa2563cca50c321e8c56383e50c3232941f3809898af074c3124717992a1e8c648871718ae15343ba8bdf0ace1adc4f68b9712dd2c4601c8b10994f1be41f78792994b16d45334c9b85761be43a14c958f4618642fb8ca31936299c64a4ca38df20f943c94c9b8b6a17dc64acc950e911c5e3d18c9118ae2f7c35b87750ace18643a987170f221e4c2da85b707ca026447e890d17ea2402648c54915fd315e1da8c910ede159c64d8c570df21bdc16d8619194616dc04c8015113623f40f08ac5097e24046528bf512193296320862c99471e8c30c86f70df232541c48795189a0fe41f387550132190447a88ed121a0c942e94c918f46186462b86f70df232545ee86b70e2e1d4c2a68c9099371e8c3278ae2992b0b241638c9a99231d2c3af8c910de232545488a1298af18643d187910f2616d42db8c5699430b2416389ac993f12ec3b84c5787ca0ed41db83fb0132226c59280710ee22ed625d87408c331e8c05480ab0bc2315c5fb8bdd129219f430c87430c9e24a45468c211259186633e894d0bf21e8c38b8753176a030430c4c9d87461dd264dcc9b14d200dc01c8c8d11e929a604c8a69192d326e47c89ad013232661fa8c978b6e1e5264ac79d17ba1c5c3aa83230cfa17dc5c783891726259a648cc9113da17dc37c86f7120222f404c8bdd0b6e2c943ca83ad07ea27143e889b0992722443f44c918f3a1e8c5154c8f85920bb2646c3ed0641322e0de8a7e99131a5430a4c878f361e42623c5f7188d30ae3708c2a950b07245424c858f4a1d5a641c7bb160d312e1df8c4a990304dc2e34c7f8bfe1b846034c7d8f6a1d025cecb9d0f0531ee3d0879498f303242974c778bee1a445c74c75883e31ce1df878298e31b3c4a645e18b9e02ac053805f00c617842c8859517d71edc2f94bd18152029c1df8bd117d6109a5e8c0a9014e2f42637c5f70e9131b636b863498d700fc10b4c69974e0bea633c3ff05f53196366878298bf1b5c5e24c5b8116018c0db84990cf1315e35b80ab01521eb43208744978b166c3c045e180be018c2b38c570bc2150c2a3893d0b2a24e44928bf51292317c6328c5b0d6e2f145ef4c5b8ace24f42a1893917ea2524044808b18b6151c492893d18ce2e5c4964c67927a149c21b8c6098cb022404587070d6e1dcc5e2cb971789317e2e78791124a159c2938437172e317c4964c63877e2aca62fc95d0152029c0458c5f129a31843b786b712a21b443c183bf0849318645188e50c56075c00b4c5f8d5a2e0c3394c5d8cfe2f6a546c0a9014e0d545464c5b8d5a1c0a62cc6430e891fb63f6808498af017c031859098ab1adc5ef4c53810a1fbc4468813031531463668740989f0f143c24c4d8f422dba625c0d9062131261c48c44988f1a443094c458ace1d9a621c7a50152029c1f18c418692109a61fc38f0ecd30f64a686f10e8130ee33e876298731d8c366867d0e812efe2fb8bbe986f1a443b14c358712107a619c3d7126930c605380a501ce30be1a78112972b02a405387a1172930b63678c2b8bfe18d2614c70d0b85309e16382ec984b19f43b94c238d9a1e4a610c1c914fd307e16487488b9f018c02f85cf0b5a16422e7c06300be173c2c84c1d982e1d0260dc54d16a130662238c150e81305e3668780982b19f43094c138a921d62608c1bd181f03241784c0d8bee301e0f986369807140c2e145d383920bb22e7c95d128224f42e985cf1806165c2b38c07125a303449882c70aba1d2424585f70bfe25244a686ad0ee619cc1d186cd126a0f143c54c0d8ace302c5cb89249817029c0528c0981ce0d1c0894c078ba6300c4ae85970152029c3c283bf07661092602c05f1146039c06a4c0380c6017c2ca4c01858e1d225ffc3bf0f092ff61ce83f697f7072417a4bf983922a8a5fbc0ab01521bc4353874097eb111c2934bf38d9a1cfa5f8c38905d92fbe2b385f097db2f8c4a84beb869224c25f4c3590ea92f9e367870e97cb061c2e54be38da21e025f0c6e10f012f7e3ce877297bb1e743b84bdb8bf218525ecc2cf14b92af62238abc97af0d0c17d4bd58a061c3a5e9c5030e292f461df83c5084a0e8c49a4bcf8dc218da5e6c33d08512f2e2228612978b0ecc4964bb18f66) (ReplayFast.packedGroup 6 0x295467189f69a3f18c43a44d17960a349a67accc7136204141a8899b083629544fb82c719df1b3437086d713de27c416186510e7a1a94675cc6f13d91f163e2801094c333ac2124a55858e240449e87930f2a16dc52a8a43952227ba20dc10506be0d744b48cc713620d444cd841b08220c8c68b89ed0c96347c1068a6113ee290c4f887bf19c5290e4fb846719de27dc4f98ce7058e24ec45d88ff13ea33d43c1828714861a64679ccf30566224c4164a4393ea1c2c3878a430ec5349e1898d238c7a347606c845b0a8129863d487a10f5627c44fa89eb058e240449d88bb11fe24f46738d2303d207e45308d1d0d321a044f78a5502ae33cc44987eb105a021415984fb0e2533ce34c8cf29a3b24ec45d8d1c94c3240449e8a610556092c4f489ef1a4b15b45c84d23920222f431b8d218bfe32ea68fcc2913ee1b5c4f886cd120224f445e86e113de1a9433a82450e7e092c28c851300e20264092838098531b343d487a10f561e644f889f513d6165c4f4856d18521d8a68ec7110e1e1d942808397072a346e1598a4f80ba293c4164851911e2142521c4a7148534661438285061d345e0828cc713620d4468ac99b1a270b1c6374cdf8dae337a688c38901760bba563c421158e08ca687c893109d34364fa8d0b87461dca684c3a3195e1dda683c67f13dd34060db81e499ff011c0854cd787461f025b1c1b906fd297e2b6876294631b343cc4105998e26c41068901127622ec47f893d117a041451886090c962abc609899b13e60b1c1948a5f16c627dc660842108460ab416182bf13e21b5c38887130cfa13cc66b896919ea1dcc4fa4cf586521b5c67382c70f060f341e58cf499cf07dc301863699af192c2a58047032e335c2444cc1927a22f41c483a307420e7c1768cff13e92d8e3c9879519ca16d40238a6905722d8a52fc64b1826331c4d8846714be0ab416189f1198227dc36b87110e2612a46778a4393ee24ec47f87c10b761e043c18b090a0a05a41e58a4299830b0c4f88415120224f445e87a1198227d43408cbb99ba27ba52fc64b155e266c66389b1058e304c4f98329197624f445e8d0119ce27c43df8a5f07120e841cf82ed0d7601c40de862788a2189a673cc13127a339c4fb86d70e1624f445e89f50f82150c3c085971a0a0e241d08417073e1d9c03885670a2e17b2682c41f032a0664681c127070134063258c1313e6331c4d88aaf13360ca4163893d117a1e843d589f514be0e241d0839f05da33fe03881bd08a21d9433e8626908f1b6436d8085108e0f4a65dc54b008e044408980bb083a0bc40de82329463240449e88bd13da28c465d8ce513ee33e44f882c30ca2108467ec38907460e841cf89f500e214643b2867d0e8933e636b8ced13ea0e8c21082ad184a1c42675ccd9070133963c9879509de16dc2d68a690572108421383a103391d6e32985490eb532ee5188cbb19ca27dc67589f1058633e267dc59b17c133e64f887bf13d61ed44fa893d14be0e243b38cf78ada27a2678c5071487290c0424ceb93da17dc36b8b1b03d233ac15687110d2227d4677c7b719c533ae4f6893d045606f430a869113ea339e1d187b714bd339667089ec99830ab415c87110d9a29865308af90f3132ee4f685f70ca227c465d89f70dae330458d4ce393d6337e5e289e899bb005c66ac24d06fd33064fb8cc719d626c265dc65113e227b43d087ab19be27d252fc38119b2107a518c9ed020a22f42a5804719aa044c4f58191146233044fa8cdd19c928c62a58047022610745188651046208cc0f481bd0bee18ec22d8ce69463152c0238113083a33544f58cc7136224ec45d89f1146227dc36b85f708ce083467186930d2a2c6c59081e903f2116c11481bd0c2e10dc215844b09022144279888f0e2620bc1594a318f4233744fa4105998e26c41068901127622ec47f88bd01b232ec304864b155e266c163810513ee304c4f98a3106520c4418983cd079607a40fb8a5f12d233bc4fa8cf1055a33d416189f099eb1b5c38887130d322c2404287eb112633ce3ef881714fa073c06282f099e310841158ac7871206f41764a5f8c96011c563822e9463192c66389b1155e266c16380d9146225a4193831303d233c44808cf294632abc4cd864b0a96011c3ac89f306520b1c18981e9046208bc20e81bd14be0452082c64b120224f451887930f2a16dc2d685b514d20ae41538421084e08c41d08105033928c666389b1155e266c163864b01b224043d287ab0f521e844f989f506520c4c0f48a3119e233ce0758175070133c61c4841519e128c64f88901127a03942a58047146208c43cc82ad0d9a2954388868113dd28c62da853f146133be1d18cef084533b634887110eca0ab41c4842099cb27c41618651084208cc118839d073e06d40f24cc1808e152c480893d117a0e8c210842305720afc0cb809900e2118c285848116f613043bb4cbb998e26c44f68ccb13e633944fb85f7120232ec4b4832f19da27c467786510586331c4d88cc1083e1b341c4839d0c6e1e0c4cd81e9061233c617681bd045533be0b780ea99db27dc66389b10bee1b5c58d8ceb8f0633a618487489977240445e8047197627c41618651046608c40da801699cf121421b8616997727b46728ce713ea0e8c023854b01ca240445e837f0702005c12681b9036e))) (q (ReplayFast.packedGroup 6 0xe841cf819b133627d4038804b058e0ca428d876505da2b1c33e81bd0c8a1d0411489ed0d9a07a430686368fcb28d44f58a5513e629a42e08cc7136204144eb893b117623fc49e88bd155e266c69887e5055a0afc389871109f219f46148329058e1e0c1e583cd010a1fac44987df19ba29f23f2cd31198e26c452a89f3155e266c19482c70b82083449d88bb08420e241d189f519da1d9467387e4955f29a42e08aaf19f227b251aca5513e629a42e08cc7136204144eb893b117623fc49e88bd146a27c41618421084e0e241ce83a307420e7c0c1899b13ea01c41638329089e0bb43b2849d04ce337c69b878316163382649cc93010928d666389b114aa27cc08289d714d2170449d88bb11fe140c686899b058e0ca4698870f0e260ab468c8421084e0e8c0c189f50b96167c51a4d318dae29a251accdf1a6e28d2686ca690b820e7421082ad19cb1b5c3894af984e20942534c9f70b82339408289d713ee2be41ae83511336331c4d883230b82308c480893d041a34244f88795194e16d45344d09858e25a449d88bb0a061c3c389867d04c63464159882d11261f7c6868cf314f92be62e08af919cb2f1c4f54c299a1227d25e3c5ad0f292be62e08901127a2f1c4f882c3084e33940c88795194e2be25e3c10513ae17045e383a313ea16ec6984bc78842108c15682c3030627c428187130b961b342cb87968b83331c4d88a5513e604144eb8bc713e20b0c3d487b50f7e27dc4fa89eb0b820c8c1ae835112d2266c3eec7dd0c6734dc1638cdf041a24ec45d88ff0c661e0c3c083cb0b3e02143f588930fbe205c69e8d3f0ece0e5402e84a9095a173423a80f301ea0c4c17881a1039d18ce1638cdf13e2113c319859f099e135c2e184730ec203d41774633858e3414366867d1a6e27c449d88bb11fe02143f588930fbe34f469f89ed0ece19141ca873f00ba13cc25685c308de1dfc319830e8fbb337c49d88bb11fe349c3ee88910fd230a43c187810796167c0424c29917624ec69387dd11221fa41638cdf11fe341437580848b83331c4d88a5513e62f1c4f887a913ee1efc4f587b513ea337c161893b117623fc2e087830f020f2c2cf80850fd6224c3ef8c2913360b1c1948d371a4e34fc3b3839500ba0e24254841f1a83060c2e64d3f8b021d8402e884f84ce0bb22e0ccc7136229544f98bc713e21ea44fb87bf13d61ed44fa810513ae337c161893b117623fc614899b058e0ca46828d37089e060c20f83890eca1d9c17782ed0b021704133805d0fba1f8c448888d0fd2204c042818b09ae03d4239444f9a6e0b1c1948d050d9a337c106893b117623fc58580850fd61fa444988910fbe213c3eb8d270cfa34f44f686450e7e13cc2e585cd0efe16043b0844f06220bbc0788040889f11cc23a842b089d34f634d869d00b934de2c18d2d872e1d9a693c7650ec60e5c1ca858100b9341614a8293061d337e1e68cbb8b421e12614c901117a0e7455789ed18521a1c65d4c2993d633dc3b14a35946a29f25e3cc29020a275c5e3835d12d2331c4d8835113360b1c191820d127622ec47f8cdf0f6e27d436b8a4f8f060f2c1e68a4f0d3233cc53e87dd0fbe224444987e9105a021415984f90e2533ce062839705dd337e66f89ea99c30f2c31c4c2993ee04144eb87ab13d6140c5e3835d14aa155c3d089f512d2331c4d8835113360b1c191820d127622ec6708c291a5a1c4c38782631a4e339c0fc8cf299bb0e5c3b38bdf827a0bba5e3cd3713ee04144eb8bc714aa27cc66389b1041a240445e8bdf0d021a444f789ed155e266c163832919ba1a44480893b117622f41c487e5033e005a5efcd3713ee1c2c52a875f0f821b5c5ef82ad0e212f7e6668d04978f27d41d187b713d6140c36b870f0e2619f4156841f03062f1c2e647e58d321d9c17682ef039e04f440d87e514f9293e3b2870f17be0e5c1ca84ff149d34ee02e87e590fe1f9269cc1510bd9340e0ca8d029a6f1e843d58d3113e934d633e862a9a671a043b24d31998e26c452a89f3020a275c4f58503041a24ec45d8d2d0f321b3438786810d221a6434b89ef13da2abc4cd8ce7058e0ca4698838905da0bbc0e7881b10fe1f9402e8583026a1732698c901117a3372696c59719ee300a695c5e90e89334e39e84bd0e852f7e3888765072a0aca52ac35f17be334c49e88bd020a275c52a8bdf06be34ac4fa8ccf13da34b44f58d2f8a8a1d5a696c50314c134ae1d187730eea10842118277098605340384d2986be345e2a6875697bf29541af81050f761ec43de89f113ea2f7c4f54cf581b20c4a5efc9d70a06240449e88bd19ea15343a6804b0e261c3c156869104662f7c4f64cfd8b021d8a67aca6113da3306324875894c31a443874a5586be24f445e86cd14aa29844f8864f05861cf4210874307420e7c25e807094c31b343c986d713ed29563d287bb13ee106e36b89f0820b33d466389b1020a0c8c1ae83511336106c66089f10586194452a89f7058e33f453085431a2d298649e8a6099fb24f445e8cfc9a2f147468b87449a3f06642124d178cfa345c68f838907461d944fa4d1f927a22f42128d1f033218d435d8d218bee27b2660ccf5198e26c4082832306a2266c20d8a5513ee0b1c48088bd198234a42a18d171a3e348431a4cc187120e8c4fa87650d2227b43258cc09a53) (q (ReplayFast.packedGroup 6 0x35244be833712c53526197832d12bd351e4dc8687136d35160bc81269a870cdc01f821a9a7f28442b68a049a7b05cc0ce4d3185460a9c0dd4d27849a1aac33a4d0d8d5619ca684cc4f12c52f3e2ff8bce9a0328242b689fc99f3288c3438a1a99df313c4dd8be313713386367866c95e32bc450e86871429336650d8993177e2702614c027004a0bfa5c2c6cf14112c0e052804c95e31a043488a12922324443b18765071e267c2b6899c924321a42b688e8923b26f447281b9063124160db890492330724543491585fe0bf413c81e2922324043b1490d8c8e1d62484c67304e219ea482c26d03c124064e4856d138d23f60e38a7e91f31ed458148f58f6e2e1200bc8d1002d23c645e88f491db22cc47848d991b223b2474c8c511d1239646a88e491c723744714897919a225a449c8b9112522464578890911f229c447488d9192223243fc8ab10fd21ce45b887290d3230443448a387ae2bc204cc8a30131219e451886690c722844314035804600d2015c8990055212e00c884a9137009c614404d80460132024c0230091012e011804a808702740214041813a0102022c09d0089010e0168042808300b40204045805a011204cc89b0131005600a8098802f245400b48f59202005a478c8f5002d23b648e801691d3242400b48e59232005a471c921002d225e4888016912723f400b489191e2005a447c8e9002d2236486801690ff23b400b487391f2005a434c905002d219e472801690c7238c00b408f811e005a046c08d002d00ee01d8016807300e400b4035806a005a015c02b002d212e44b80168123024400b4037806e005a02ec84b00b900464258010810b21fc04247cf90fe1f3a42ec87f10d11f8e44687e28fa722343e947cd911a1f32420c88d10cd20de446885c8f97223c3e54833911e20da40cc88f1031200644788008ff3223c3fc47db911e1f6a412c89310e5208e4498862902f224c41247fd9126205a3fbc8930fed1fc644888408fdf224441147e791221ff216cc83305b102163f880848fc71fbc042405d8fce01723f0c7e100b91f4e3f1805c80231f4c00847cf8f9e00423e6c7cd00211f2e3e58010998f17e43a448478dae211a51cc031147118ce05386328c7f17fc31f4ae38c922b8a618c34719492e1e3db8b8697330c8c5cc40df805e037a15ac0a105690ade05082b68317027c0c5418d813e0632067c01d019d034600e80d08567028415941cd803e07320e7c01f039d038601780e083f700c40fd446180661182226c0210899112e010844a8a0b028c28240438036010a020c01b0081142605185088a0f028c283404580360112066c01d0199304e3238c12985309b46804bf78f62342a5c6c35516812a363d88a8c96ff15346184b7b8f3a2fda53dc02916fd29be0148b7a88cb00ec232445580521152026c0350099147e055851e8a4702ac29145218156148206ac02501a9035e01280d6858b02a41624049806a0122025c0350095095e12b8a7a833b029c0ce4a35807629ba075c03701d5082601c820888a700a422941e7804e079a103c039040d082e01c820a840b00e410244578052115a22cc02908b1079601381e483c7009c0f141e1804e07823f5c0a719b11fa60148b8c820b04141ee89f7146a0d444cd83d713620d744b4840506461fa4480893d07b20f6c04c84c7077e1fac4f58515198d28d608283dd13ee1fa451a8c2919c133b6023811299c31fac4f54cc78f060b1c161893b117623fc3668cef0e861d044eb86450cfa27b42fb86130f0a0c3c188843b02ce036c51c4c29920224f408283d907b6026428a82c307ba27dc1df8c290f0624f445e86cd0dc21d0435589ee98530e840cc8428984b1a9c3b94b03874618cc2144ac7832e10a23f5c3bf0fd529a627784e10e85295639e84e30e8928d608283dd13ee0efc3f487bf13d61fae3c2859b13d11fa608283dd13ee318c4f847e5808e04523efc1db04651f760a084228eef34dc37380850fd6224c3ef8d270d1e1a3402e45c18dc227ba227c179070104162e0893d117a1ddc4f882c3146a113c3bb89f1058629544f9810513ae1f941ae896906a2266c66389b1064629a42e0893d117a1e042cb87dd13d61fa41c483a1081e0e7c3b380710ace2abe28d85f08fd3331c4d8810513ae29544f98a690fca0c8c1ae896906a2266c3bb89f105861f744f582c70b8210940cc8195155e24f445e87e914852abe1638901127a290c37a86f30131113e3bb89f10586170449e88bd089e28d64fa83a3084a18ce3b98b030ee9113e366877713e20b0c52a89f3020a275c3f2835d12d20d444cd8cc713620c8c53485c1127a22f4227838907420e7c3b280710cfa18cc3a0851b13d5113e366877713e20b0c3f28351133629a42e08a5513e604144eb8cc7136224f445e84250306113c4f581990dc227bc3f4c6ab0e820dfc28d824500e11aae35486ab00e11dde08289d70fca0d744b483511336331c4d8832314d21704106893b117623fc49e88bd1a6228d44fa83a31a1227ac3f489ef14fa06642c684250eee0ab433e87108fd324ec47f8be30f0605a461282c70e221c3c68c84f9010a1fa4448882b0566098412f82ec94fb29043b94a4f848a0dfa51ac2c7149d1f962e08cc7136229544f98105120224f445e8a3513d61f944f882c30842109c1c4839d0746) (ReplayFast.packedGroup 6 0xa3c1bd4e1b992628cc5d58d91089214ba70ccdfb0f021e0c2d0859f078e385e64987ed14662eac6c8843d0f9638560618528887b10f42934d6f862234146b780de9c27149c708c4370c55383e406880f19263644706cb090b85382e0e48bae9c1324c45bf89249c0f111c30d4e05942a1b445094e039bb2229a700c7110e1e0abc6a54dff8c821d526fec4470a5d37ee164838d01960bba0b9c173084937e601f82189bef03d410c4df5855a1c526f9c03f08e937c634985010e1d37be2fc86890cdd37360e485f718421bb46e64bed8d5a1adc5f6894c9bd707246474daf8392186a6aac6d7144d2bde1478af6825b04b44d5899b133e22b4477892b135226746aa89a11336267c4ce85690b36157c2ae87850f020dcc36687491b5e19a44d14d558ad2166c2af878502360f1c1b98d549b67111c4cc4dad97ea2662096c12d141e36b46d98a0c9bd31b345824db3930e357c503833314220b246d98de905de0e2454a8dc89bd327e42d285a313d6357c50389431186241c16480c30e9237845048daf0d9a1e0c1e38de78c02180c51b4de18b4a168c6e386070f8a379c5194db3930e357c5038333059236cc4f589f9130e37846c489431186241c50880cb1b0b149c2af855d0f0a1e0408d849f09a636126f0c9871b12250c46189071422159c2b8857514a237842d185a51bd228cc5048de7878e1ba43c14de19286241c50887850f0237a41e483c714121b9c5194dad825a27ac4fc8987141e28446f08dad1bce281c6ec896d019237ac2944ded8da228f26f5c2c905de0e342d285a30ae2156c4a188c3120e0b2417882ef038a0e245288a95146628241e3823906f5379e6f389869bd325144628d729bcf07246f082c905e203246ec896c9bc30c8c19887570a9a25b26d6cd5f140e36b43c086411b8b1b5c5054db385de0e2454a8d9e825b0b2409688db123e256c4c98a2f13ee28142b48dc5145a0ccc3a48b970a52149c6c480cb018610bc6f085990b3a359450d8de7191e0e2454a8a230c0e1f3452488131b662eaa6f3c43712b6247c46d81bd037e18ac52487cb0cfa1ab435b8bab0fda288c51484a50daa1c3a6b2c1c91ac93786217855d0b86127c2648bab10c2292430384949b8b27dc2b48d089af72e5c4bc4d57855a1c4a684cb971bb225e2096cd571a1204b42cd85a10b3e27a445f8903127e280c6bd89fb1bc228cc649880d1b1236445cb85270a52032c5288db3894a37126c8c57f0af629426c4c3330b830b246d9412d8b821e040968d7b13f6280c3668daf1b2135ee3a58d7a825b1e141e383c91afa1e0416485691b4e04b43a4855d0a4e14a42e3800900fa19a424f80cb108117066ab89e913ea1e143c085c11b1227b22e0c6cd1b5e17026c4c8ff127622ec45e893d066607246478d8906d627bc6b98de38ace157a684cd0913ea280c515859b189e369c4df89771bb70d2468b4d099a12166c2d0859f13d222fc481893f1402376c4fd8de1192637644b58de3172d379636b8a3c9bc70324198857f0af62eac1c581c505e937861e387830d9a1ba46d789fc9bb7166c1648de11bb534261648c4f0f021b3468489e9140226cc1a48be10eae27f42a68daf12d627ec6f0c3311bbf03246aec1c905e134263c283c7079234244f9891712a6356e6d3812c9a131e141e383c91ab6369c684854d1ab9356e3c086cd189e24f445e89b106921d5c2a6896906621b844f78d730ace356c6d789ec9ab71e141df81c91ab537762bd8dbc9bb725ac6ecc54d1aed34263ab8a9706c234226ebcc0312e5365e2b48bf49aaf0b244c88983130a166c3c086cd1aae26246d78d969aaf166c6ab4dd581ce043a6e9c6e10f0537461e28bd89b9f134c31c4dcd8c2e28cc2568a509b971a8402e88889b6336c43ab4d89839217e419986151b12323a6e4cdc31411371e30287489b8b062c2e64dc385922a426e0c1f103da28da6dfc56b1b7b13f42e14dbb837a18926dcc6290c4609ec0f04db78d6e1cea6dac0e7063536ce1c581c505d936c66278349137d36be35686730ee21dcc5358da89b5b313c54f89b49b571ab43b887730c4612fc6d4c1530b21369e0648da58ad214a26d1c2cf1521368632086249b3f2a445044d9d878a29726cdc3610eb936661e283109b2f2a444c54d9589e61b3439d4d938da22f126c8c6e113f9363e2ff8a129b1b0abc3894d8b8dc2284a6c4c7850f021b9c344868b071a361e1e48d85878e18e26c1c67d0c2936061a787569aff04745234d7d8146027c2e54941928200544344d7b917e240c49f8985140207241998d649af3113400888549ae310cc2948527018611a42528d709aef0d843ab4d599ab2047a6bac68b11f935ce3b88775076e29026b8c44d109a180c5244d6f90021fb26b6c67d0ee135ae0c58d698fa6204a420c18b092a21044094d678ace1dc26b2c2c90e920bc464785fb0bfa032c061838b14922eac6b1c57b1ac311242934d5f859231ba6aec8e7124625b44b5812d8ad2170c2e38b090fc6204c0c5812d0abd356e2e3818308460e246474d59900e28ca6abc8eb1152249c3c283c9078e35562b487490a52157c2ae85fb0bfa170c05784c9146d354e2e38b0b0af618e26a8cd51065a0ccc4ca4d5192f60ca44be4d4f859e0c3a120c2410ced353627084eb090d32f61268cbc9a97140427d86389a93)))) (q (q (ReplayFast.packedGroup 6 0x15544864e739a7620a41c782c91ce53aee41882b30e2539f673e8eba9db31894315864708a53b5e1988b929d8f24ec2be8e189ce72a1c7398ec69dab0ac434c87109da7007400f82f29da31a5c3874ecf81421c4a766cc0313b13b2e2b68c029d93028c6a54ec786f206fc11e4ebb80f604b43d88eba9d8b15343ac4ec39bca26fa760caef144d3afe42c8460985f039c2a68c2e9d7b140c3894ebb94061eec62f8a269c9b0cc45658e4c9d73137c29149118f6226fa03dc07b122227cc71f8a0c9d6f1a94311491180f63adc4c3833312213ade73e807a9d6b18ac759c9050cf13ac648286249d5715bc7554eaf943e17e450b4d698b8e170c0ac818b0a0235a2341c4ff0d061c3a756c03f16ee03f405e80e09d5704642af4ea98abe12842b24ea78dc22882746c03f1d193a962b0848b0ce53a8e10183189d43140c74fc70f0e26098c1594e998dae27fa725c1f3043138763da89ba97bf0b245ef44fd9ba226fa03dc12d00f6283c5068e1d09fa1e0270ec9eb130e250c4618907059227e42d185a51abe281c72a8d891c9615c42ad8a511d1e28cc70e87829d2f0efc1e28e7f1369392e4c383331286230c48382c91c2a1d242938de1086e2824356862b037a241464786790cea122c366856306d61e0a57bc2c905de0ddc1ba80c302c62bda6adce8f1d2e129c52844fd8f6a3712109c7e310fa169a03dc12d00f61e141e483c70426249c47589851ab6260a109c785078e0f243c08213066213f44fa88bb127623fc4f989e90f6a36244f886dd15963a3c5288d4b0ad6170a27ecda71d322802109c21313ea1ed457789f084271e1427e85690afe15ec45f8903127e28041998e4a80f7166c2d0859f117e240c49f8985140627a4500807b1b12395410983c71d1e1f8c6c888130f6a062c4ff8d4b0b993a76577898c9d371ab43bc4e998f0a0f1c1e48d7d1662388a5efc38d17bd0a3e1bd837704b60a3c6c88a329d2f1dfc747870f095e2942272c4e508c901ee2cf85a11c460f1c03d4e95862e23ca109c3331536084a71bc1bf05e12ee6356862a95970b241c68bb880f70324198859f0b420b24711807b15960bc2711c0c906620b246c48a9b05e206fc71b802f005a03ea27ecd7d0f0213f451587b51c4513f63c283c707920ccc6c48e55153613f42e385c31236062c3da880f122614045284e198146027c2e64213866638641094e55866637ea096c12d1caa3a4e4d5899f133a166c2b6892b11de22b43b383931d153a461c8876504ba0dd26c6c6df1b193a3e1e483c714653a3658484d708e536661678d989d171e141e383c90ece1d8c2e18e0d072212a431c4e898962147a743c92d002a2242742c1c70d3a29fa6fbc57d1466324c71b8a511056002c0078697095212b415a85cd0a5e37046fb4e55825a3954741cd3f187d21062768706886b046c21a85c70b86062c264880d1082181c5244e55825a3a0c72a833106660c9474289b5141a376c4b64e859cfa04b2420c5270b8e170c252884099ef15f467b4e55825a3954741c9871cf6261272ac12d1caa244648889f91d030e3c1648c3f1ce30ddc2ad87849ccb15cc61f4911871e323c0df82c905de17046f589f9078e0f244a188c3120e0d9c4888c3f095e15e45288d3b146620a444385a31ce2394c6e3869f0dba1e0272ac12d1caa39ec45f893f1cc9395673d8e549cff0d1c6da4e55927e240c45f8e5480231254435805d11be004273ece3f13d239ee2b68c3e9cf3057c05981209cef0a4414382189ceb05940ad80fc9ce705847274e71815e0de43a4828d1cb539be164838f187e1d9425785c110ea04cc1bb4e6d85920e3c61f8765095e170467988758b121f4c43a4877895e162443b8d8900b939ae00a887e9cd300544724e679246036407e4b47968e22c2732c2c9071e30fc69b83770f0a16042d08e4e9b7b16046de4e5d94a239745194e638c822a7a730c6e1143d397e27b85ca9cbb167c7068b090b0235ac2e54e5b8cce08f272cc0e70221395e23a89369cab30fc2c08d37078e0f24164838f191e170472781bf14a234ec1bc8a331052167c11e87770f01392e1e383c91c95394e64785c11ca306fc5234e4b8b822944519859f1c95393e16485c105de1f4c057880b024139362e08a509c97203c5198b090316172a724cc93187e16142c385c1175519ae335823c9c8f1a7434d8a469c8b2a5c4b14e4386660b241c78c3f0eca36246478dfb05de12bc0df80c317561f843e58749100a1fbc30281211c8308f41bc4e3f8afa30fa706c59f1c1910f6649843d146538f64d186d1134938ee36887829c731b5c4d24e37992628cc6c88529018e02fc21ecbab087a1f123e1ce350e92185c16a87c29c6b17f42fd87c49c671b845044e31895614aa717ca0b0da22822716cd91172d38ae5598a269c53060c5bb89e495bb032456e4e278372093a70cc5c11bf606fc5658e1907920f1c3bf84fc9c1f17dc5404d538b7a11ba27ece0f0316354a109c2c905e2032406185c11bf62a643c187850b42167c70f8e17192628cc3eb880d10562eac4038d91031604842e6837b09fa14040d48043056a084a712c09d0142086a711c6d71449387e144829304292b2e3c2859f0b421e0c6fd81bf003e0b2470f81c5003e36445654e1f9c2a387c2938e21885e1d2270fc7cd0f96202c3f681211c3b) (q (ReplayFast.packedGroup 6 0x25cc1648f2305e13c3e2cb8f149b6316343ba4bd189fa04b45e887bd0a8a36c25e8cbd11e1d3c460e48c5c9e1f1ef477d8cee97a31ef43c28c4f17a213fc4598efb8a8a2a5a77cc80f03193a763de8de19e561ab46adc5e10ee135563de86838a9e191c3a944fd89fa26344c788eb1152249c4c882c9025a1a0c58189811d3a260c79d8d551312111c4c285a30b4a28cc3a4852b018638d26aac7b711d622ac4548929124e0b24787898b130a1b442d18783147a1d244be8de11e16030c70a895f0aea356c19a838b05dd1a0e27e8991025a1edc455892905923a742cb8543170e1a0c4c48f29198e262a525c86d0a091a0e2a18b87115624a447a44ff9ae6163479444fd9df62c0c6aa812d1e2e1a0c51589e51d820ccc27f89771e1613f2341cb03025a2bbc34189e313e628042d285a31e5e254c48b88d30b763cec2e08f3c8d072c0c19986831e223cdc79d8a4b0dae1e0c51e83c91e623be42d189e89e63362419982c9153216ec6fd8f0716121354780846f007e111c4b78f0b136d3c46016803112163ab60e4821694970b2454c88fb13ba275c0e48f1114961d22341c5971e7e0ccc79d8d891e621b443c18a3d07923b3c7a086831d5a3d0a767c0a31d9d3ab62d183331e7636241648a990b763d146fd8f0714a223cc3ff880f1e16063475688e69e8b23fc4d88a331e1639344b44f439b120ccc1648a990b7624fc48189b313d23c2c6fd896b1e0e00fc7804f4185922a6447d893713b2275c4d785a31bf63c2c6ad8b9712cd3cfe05380ab0bc217c2798c2c9153216ec7958f3113be243c4a589ef0b46169479ecdfb1e0d3cee1e38ef695cb1b045724f39888e1f2279bce250392251a79ac9691e67066c1a384229e633cac4fe4f2f86620c944ba8f0b13793cb60ac818c9df327b44d88ef91e1625a2795cf0f1e4b1ab401380290c553c8679280a70156173c2fa4f17944a289c4f08f171e422852791c0c913e13c8619981c9129e233c48989ff13e22fd45408571149717ec2fe8a4a9e2f23444a88f0f1b862872785c19b0a8e302277dcd55059204b478585971e2e3bec46a89551456150c5c38f21142e3ca46638a1e9e43150c5c3895511aa23d277dcefb066636241648a9908ce04b47908dfb1e463cac0e48f111c4a0bc452880c90fb21d2402185fb0bfa085c0188a4a9e570b242cb88c91292150c5c387491b1e3ca66b98a7d076a32ba791c12d0592165c3a485431e4a3c8c01380290c561ab42ff88cc9e4704b42cb85431e453c9e16480c3023a02e2792c0a7015617ca791cb8711e93c8619985971e4207246f58389127a22f42a18b8714fa31744f74f2193da3c7e49e88bd1e1e3c766e189ee9e3712946c34f178b2e28945138333119e244c23382c91b1227c478b8a1503920bc406480c30f861f6441680431e33086c10b828505693c5e2a18f15970e23444a888f49e1735540968aef1e153c4e02e887094970b242e08dfb05e2292c5d54f1188921a4c6d74f0f952a3c361db88f49df30cc456582c9153217040e48e2505e2032447f8e8f1df2361a785ca25144e1e144688951077e0f144dd8f0b12e6066c2a8834708460ed45628caf0a2e17d2785c78106662b2c2e0894f119e244c3758d8713e2032471885289e1306542124f078fc628cc43e85a714a23c162218f038ae2149a27fc3330b82235c4ab891b007e2b2c78084ff15653c0658484d508e513fe3bf8d8709fe1c3c2568df29aab04b46aa87b71456289c77dcefb15653bfe064852a9df70efc1e289bf1df639fc4bb4efb9b120ccc46b895712362b2c77d8d5b1dfb2e5c4fa4efb8b46280a6aac7810f6e355277cc1c90d260bc430a80bd1c693bde36f87829deb324c779ceed1de22eac2c086970ec53bc62c18eef87261d9a776c3911d271a643b2412d825a10d47494eeb87221d92774c68f0ec90a3e16783111ade02b4059828f0a5104b621a899f135604b44d487b5134a2bbc2cd899c9d63180c0f686369d073ac433a4cb79a1e29440e38cb6886b01ec74184349dcf1a443b24e538306172221ac07b025a28bc3d884349acb1f6c3f0443580f6264c4ad891f11b62844516833313ee10d46b28a1a8da7170c0ae85cc886b01ec517812d0f6a01ec51784351422264c51689f71caa3624164812d0da6159c3b68a29152218244ad88db14461d24293842f086e18ac48286750d9a354c3f08d3b10a2221c22686a317a9354e28084ad0e1d1b4e51789931caa362416486d31aa6388e5488a229aa70ccc4ae895b123e236c46e82c91d360e2456282ed05de12740de80c31ca618ac3a48433086e11442938d5313cd1b4e514895b123e236c164867d0d5a288c36980c90186388c3a486070c0a1f143e5880f0fc214042e6815d0315388e7118ee58c0e1d22369ca23145214a42de8be6886b01ec0968a11132628b44fb86d31caa247c46d82c9140a15a42af855d1c2a10d43a44e238af61f8436ac7490c0a1f2a369c6091caa36244ad88db0592032476b83890a561ed45148b970ace15ec74d87e1144621443bc87490cfa1814226850316ee1c3c0c386d30daa388a74bc0ad01bd39f630087489cb72144225407b825a01ec3dd8e7d14163a5c55941b18362396a771cc3f1dc30b242ad83769d2f04b403d8e7d0f62283c4c389eb1dbe3a5c4b64edf871e3b761648ed69db7) (ReplayFast.packedGroup 6 0xda42dd8ab7183b362445d8d84956f13f409687bf1e4203b4024838f09fa04b461f87650ace19f455b4a8786d213f40968a87183a3b7c1e283bf1cae0f1c1e48e439c86154472a4e43987e15cc164838f1da6239c4918e42983b2a1c1b4838f078a0efc27e812d1dc63b7c60e8e491cad30763df8c1c9dc72a1c1e283bf09fa04b47718f0d1caf1efc72b4f0d86d239ce7868e5586660e3c1e383c90592362472a8c3f0eca3b4c17785730b0a14943a48bb11c9e39cc33383789e1b0da477dc12d09fa1efc790851d071e30fc3b285670cfa17d40cd8049156d3b8e5438edf06d13a364ba896f1c930ccc6f54a8789fa04b43df8369071e0f141df8a871cda30747248dea9cdb0da4718c38f066237ac4f64a8789fa04b43df83c5077e2a1c7184e57937a3ccc4ba4e4986460ccc211819b12e938c679a89b096cf14545b34ab78f7e3c8428e8643090e17d43a2873b0c4a13b40ca82bd058200540f04a87825a13f41988369071e0b242dd8a871da617040de8ab71b0b0cc44f9893b11fe275c43b8781187e39b47468dd4956f190c595862486d313f40968369156e1ee41e28efb137d2e1e2fb88c8956f15143dc8f21078a0b2454b88b309fe230654889b886d313f4164812d06d22adc1c488c114560ccc4fa8b930a8e25da460c38905923c8c1c482c9066637ac1778b87019223042a3896e91832e1c35b833305920e2417780c31caa0bb40df8a991b121ecc1e383c9076a1dc42b385e1195e226445088c11b0a168c21e4bb18146027472b4b8787120ccc6f589ed170e2ec2714c6b70ee137be2d18780970f162c2f088bd15892ade1e283bf05922adc48d895711ae28ac79583331b122b2c4fa80c905e22e5c6f788d712ae246c59886eb09aa18f42a1821113ca11cc2388b091e352ade55b83c5077e39242f185e10ace1ecc21282c1195e22cc7998b97114d2ade3d983bf1c92178c2f088bd084a0b046574369878a0efc27e82c9025a0da45c388d512aa28ac3d98ab707122b142c5851b0bea066c7714ab7937a1ecc799897501920cc455b8d5d142d2e1e1e283bf05920d9c1998b8707122e4c7148959137e25dc3df804d83360d1c2138275077a054c0a785f5022a14740264e2985920ccc1c48b931bd60f1471887b31e4223244b783b51c52066c6578ea98a3617d2718c7b31e420b24199838917260f145d8858b1c532b1401180251166229c0cd834702292ec635b8bb0970f0ccc1e283bf05922e1c6f58b931e561ecc55b8c1d936e3ccc4b74b87878a0efc1c6838b170e246c4ab88d71e561efc0648b970ace37bc60e8b309bdf38c46c34c1d8b2e17ac2f7851d1c512e1e6af87b31e420dac1c5838d183a165c55b88c7121623244a38f17170e2c944fd877b0b46159c6c3848d0ac530763d9836b077e1dd42b3855f13f61adc4608c1c86d327cc27e812d06663aa44fa83691bd63c344f6436993ea0e341c583691e1a27b43d988bd127a22ec47f893b0efe13fc4f489ef0b4637bc6c34f0d8f663c7a754c93b06660efc27e812d1d5237ac4fa893d117a27b435b8f0d183b1ecc3bd8caf058210942f38c1c9e5726fc4bb87bf1e653aa616488ff1d520ccc54c4ea986d60e2c1c689e916623aa46c34e498f661dd227ec4fd0ab63922787c1a304b208f2770c5451c8139be6da895e9c93260c61f8573130939160d381ce8ab713f4096855b1e563b8478785451c920c947224e499e7a39bc54d8c3f0b0e3bb42c28d3b10520e3c3b28681059239241ba8f3b000e08f2737ca9b1cde3cf636b8ece9cdf16ec7374f0f8a8a3c3a78ac0c901f53c3e78783c5187e15cc78a4e4586623914798c7bd1bb13c5672089b29e1f0f147874e458f7a3912787ce4113613b86467894f1e2a3c3c2a9897313e20cc47704f0f929e233c4f88f0f1dc30e3c61f87650b0a161c2e08d3b110e3b8448c869e9dc30b243314e6f871e30fc7708e6e9e2b151478a4f2b8a8a3caa797c4690a553cae5778f150f093c3e1928f0e9e2b0f14787c9bb1c831ef454b455b89fa04b47878f151c82156c794c38f05923c8e4f985471dc73b5c4ba4e419e2a156c4aa85971c820c8c198832512ea26f47978db501ce01341f083df0a82239423180149c833904791838f1dc53c8e78a855b12a6245c46985bb1cde39261c782c906ee3cec55c81631c91390678a855b077e0f144de8e4106460cc46da89749c833c542ad85c112a6245c469838f187e1d945ef86971b0e168c500455b871e0b241998c3f0eca3bb41768f3b0d2e1a040df8ab317be0b241c78ed30efe3b3c5d58e730fde156c7204f15871e0b242dd8a251226233c4a783331bd6362461f876517be12bc69d88870d3e21dc331c3750cc61e0a43bcc3f071e1d94257833317be0f241e38d870b46390c43b4f0f89fa2bbc1c78a251226233c4a783331bd6362461f87650f0a1e045ef84af1b0e34ec37388870d3d3b0e0cd8bd09bab15dc2bc8d8697a30d1c6ea44fd825a13f45e88991131a15143d788ab125213fc54b898b1bda25f25e8c4fd025a2f447878a270f7a151454b8ec29e1f3c3c2a287bd152e3c546f28f228f87036c3e14f239e4222cc4db84ff1e2226e278bc8c909fe284a78ace9d0b2e2e1c3de8a971e423c543688a3d116623d278acde513713c3e2a287bd152e26ec1928f0f142a07243de875706c2))) (q (q (ReplayFast.packedGroup 6 0xe8c4598329058e1d2c03380250046009c701810b02223f7420382b9083a0dfc1288a951fbe08bc2a586549fbf004c1054fdd80260a2c1d188b30046009c11481e9061e0efc1bf829f04153ede14583a30046004c01382c31eca08a41ec820a9ecb1ed45b24e0385160e8c4598329058e019406c8311077e0e04147c175024d0a2e459815f116e0a2c7018f65114e237400988e511b22f0444883291a8a0a3c462819b00262f044488329078a0b3c0128023062203642a3810c851f0f144508899003232ec3c18ab9051d3d9600988f111ba004c46c88e5065e2f0444883c5059e00a401380c9061e3f747db88c90d6e18b43228f649fbb004c46e83c51fa72acc00b4fb785e207a40118027039222ac161822d0ca222e474ec4470a55380e009828b11b222cc5e088911d3a23147db8e031f9b369c4784e0380260a2c46c87b11c053ede00988689d3b22dc1678b878e92004c2ff88971d3a2e1a72bc3611c9d351600988f0851722dc0af88b3051635144578e571f92235272bc8b302be351445788dd1f9a395a7b4c5850ec5395e1e282cf004a004c013830f1f6e0bfa6a2c5bb11ba35141c783c5059e228444c80190eca30fc7488783189e2ae47388bdf095e2bdc43a4e4f804a008c72b4d45804a008c19183270652229c7b388d4851722dc00988c50516393c448428b82be237445b88b3078a0b3c4508899004a006401382ff06020c8c1c487671de23a441ba8cdf15720c3c2c08bab0516324a0afc15f1ed235127e2c2ff07f20c027b5c42d092535160098f6b11b2057c0328fc50f563f4c4488fdd10e635144908ba707013f167e287929fb71e943c94f6b9f8a057c3d08f6a82bf3f14459879100263f6c44887a511ca3f340af87989fbb23140098e4f9c7e23c20afc0130f4223643d588c5058e22840118019004e0efc1ee840508120c3c18888b703d20e3c61f8ef104520ddc2c0856d10fe057c7274fdb804a009c17f83011fa60fe43cb4fd9859e0c4a7ebc57d186d3f563e9883d07313f4e012802705fe10441804fc580263f141f38029004e398c2db87950f421ea446c801712423f0e61b8fc30ec53f2e0648e8c9f9300940138fca9f8b22cc7e282a30dfa23347e48a909fa30f747e7c3a306fd2f06012802717813f361918329185222ba7e5c35505fd3f2600982cf1f920f744394fc581321bec466801300ce09447e288b315223f2600982cf058e21cc4578fc7873a0dfa7e2c0990df6233445983dd1b4622da7e1cd3511913f0614e82c49f7f1b5c00b4cbb879232ea7dec33517253eee2b38528965f1b745974fb99a321c4a7dbc3511ec93ed63cf87909f671b742cf87809f63151c2f64faf85720aaa7d6c2ad09e61c527d5ca9111993ea63db87749f4f0e3c3b24fa580463c2a7d1c8b90a0617327d0c20107be0c7a7cfce59114d3d7601480271eb93e765198f9b879634143c14f99849619d264bc3e7192d3e5e2da80989f2b3e343b14f938e923e46307852a9f1f36bc0e485258a4a0bc27c6c7490c16149a7c5c2f10c2214ba7c4c1c917b53e1e0cd84269f03008c0138f809f0b072430a4a678b62299a7c1c17b02153e0616182329eff1a943154bd986562f627bec5451ef71ef45834f798bf617f45244f778eea0e241774c15982a1dc27bac3630ead3dce0f982149ee3072457a4f6f986e005a7b6c6d70e213dae3c98f698b6e16d41f280989cb300940118e589ecf154c72b4eb98052008c03484851d7212227b2c1f310fd3d8e14a86389ec33b8c00b4f5f889211045234f5d8cfa1a4431588c89eb715f43b34f59804a008c0c880e302153d5e0e58bda9eab1ac435780709ea719342444f5187720eec0384a838ee61dc41dc83bb15052d4e3b987710c4a054c5a94f4f8a3a121a7a6c14707093d2e0e489929e930e0413783869e8f0a2c0d4823a9e8b0e041c282a115f13d0e0ee8624996f141465b886e9e83185479ac74705d93cce1f6837e8897127c2254f2b83ba1ac435782fb05fe053c0384f29928a00544744a4583862912791c3951e3f1a743b24f1b8bfa0b2c3a44ee38bee1b5c77186349e1b0d0c18c4efb80663c32771c6d70f02135477d80330f063b8c0b485f70d223b3c3ea885f0c26135478bc42b08c13c365288e549df71b5c2fb86910e1e11a43094ee385222c6a769c74906220c3c30080db01ba28e2746c38f05dd39ce1a98b409cdb1e946ec4e638f562f1a72ac4d51c8705a45194e3186220a441894c1d817a0b341774a4d8f76398a43bc64b008e1212262c5ff14990da630e861f098901361b4838f09fa04b40268877183a151c7464c1d871e0b2476b8e3090ef1efc43b8f28956f005401b4a879dae27ca43bc3c7079221dc721854712d121de1c787650cfa0b247698d89066616ec5c98c1d0a3a190c39d893b11fe1b3443b8780809b13f4096836706d21d7c54387bf071e0f141df8f21156e3954724804d1379395655b84fd025a0d9c1b4875f150e1efc790838f078a0efc4db804d9caa01347464e55956e0da476f8e6c956f13f4096836706d21d7c54387bf1e420f141df8ab71caa26f402689749cab0da47398ab709fa04b41b383690ebe2a1c3df83c5077e3bec5818e549caf066c08a4e55936225a41a3819b084e045413a814f07792ade1b4838f05923b5c55b89f29b0b168c5984ab7825a) (ReplayFast.packedGroup 6 0x57a17cc323004a004c0138335115e2f0417c88d920270e247ad4fa58646009400980271f4a223c19a900f85fe22ba7d2cfa502bd393e2a88e4ea01b180430187caa013056c0ae87849f9303247fb4d03868e155e0738b18820f155c46a8d03020e3f247efc7b10ea93f262ab88d50692057a083c55711aa057c1a480130aae235408386491e5e191c45c8d0302be0c743d88fc90eae153406c801310fe22444478331007e3c5445e4d2f8f5e34ba797c2a50409041e681815f0aae2354032801306921ec418c831b199e1d5c10280930532109c08385450339340e009855711aa3f24448815f00ce00a403480271a062374797900f0c9221fc2ad887306920f5c18c8205012e0a9c14f862b0d8e126433d4f2f8aae2354526815e9a07340c009855711aa3cbc0af83491f3f1e947bfc3190f263d7615382049e5f057c1a68f258f4a333a681c3e302bd23361a3819b083d1cae10283208aaf004c2ab887f201a22443958eb11a06234401480270c5618a47bf867d0d6e190c46688d9117217fc3b187650c6a19b41ca839708ba1284804472b9a0623440af8029004e1b3431586291efe1cac46686e11766237269ac7a91765340e0098029004e340c3679013112e3c9431588d90cfa3cba681cd031f3e34d427980130aae4034448815f07c61c2c3a58029004e18ac314867d0cba3e9c46c8f25119a17fc80b4d039f3e34d427980130aae057c1f1870b0e960194014802710e63d7438882ad0c52197480b85ff112e3c9446c87630eca3f7c1c487ab1a06109280bc15f0052008c31a863708b607a4240853506413d76009867d1eba236480ac7a11a1534d601480271a6940461c483a3191e22da7cfc0130aae21fc80688910e1600a401388dd0dae156c8088f9f1a6b34d438750118026155c43f8029004e0abc69a8710a01b057c0128027067a0bfa7cfc15f060a228444c878316121e040b48b4c9e5f3f7c3b1455782be004c1a29015002e155c073831b077e0f8c55988dc8aaf1d2c009900d1122405400b900f0c9622f479788b9111e155c06490109e5f057c1a28f2f1f3d3eb60ca85ec9e5f057c0098345201a224480a80171f5a22e480780c90052009c315867d1e5e1b3436b88dd07c61e6429e831aa02b057c1a286451f0140468098f2f0cfa3d7446c87b71f761dc2797c15f068a008c0139011045207a43878f2f0c79404e0af86cd0dae23743d58bb2a023057c15682210e222e2c36b83e311b9403e01480270c513eb60148023004e192c3168233091219f47d6500d82be0094013900b867e0bfa804c8a1113200643f08bbb0f95401e1698748a00b17dc309500389961422800c5cd099a141a7ffc439148d3dfe01480271efd3ff61d483009ff711042934ff98ae61d9a7fbc5730a51394616383bf14b9205616388149c8f1f84701c819039d351626a8634982b0a7c33a4b87838a3942459c7851572084a41fc2a3070d1cbe07c81830bdd0a2e2fb84471829057e4598013004e0a2c41f88d5171a2244163815f11b22e1c145801302be23641d1883f11aa1ec43ba806500d216420afc01311e2004c013828b107e23545c6889102be23743af88b31a8a2324701888f064e032439788c50f7a391c45c8ff70b2e2b7c324887f007e03ec06c854500ca01a42a0859508ca137c2f54ff795be004c3208eb995de005a723c029004e191c314472f8026009c41f88d51a8a232401480230b763fdc72388930c8e152431684890ea61cbc75c4ff782be23740098fa38b3621a2723c57d08ce009c60188d10c8229d2701cd45119220fc46a8e57118a15f42a6883f11aa395c46283610026009401181151bb2060c3dd801718263e8a6a2c013004e0a2c41f88d5171a22440af88dd1166380c45383611fee22e472388ab1a8a005c61b857d118a395e2a98e569c8f111c16388a11132006419281c9150235746d785fd0bf6032c0618e469fef0d8400985551ec23eae3dd864d0eb9380e4598013004e0a2c41f88d5171a22440af88dd1dc6234454288ab06be35163278f80950b0324542483f85160094013883f115e0e74180483f9166057c46e828b0026380c43f883f119235147d588d89feb1b9c6494fab86520b1c45080290026006401381f3061e2f3c1e588970c5619f435287630eca005c1cb83950dae1c3c3c0863d094e3bea6a2c2c7002621fc41f88c90052009c31586ad1f5520fe1b380131a8a23641d1883f1072072419482c705e20bb409d839b04d2308241fc01303920ca4163889900320bc4176883f1f0a17f42fd8a49018623c241fc13b0026236445080190cfa09a41cd883f1a761a4c4688ff38f6a1dca7f8c1c905e2004c06488f09fdf0f3418881670f093f0e34d8daf1f1f12ac3b14d459f1e35127c6c0af023d351616387631f1a35127c7c32903920b1c17680130ec23e3c4784e039c063f0c00988bd1fdb15cc4344feb8a8e229a7f4c0c91d393a4e1ca8e929fcf0f347f2c0dd06213f7e00989209f87380c4598fdf0052004c0138fc3002d3f7e68988c9187600a401386450c59380e459828b00262364701888f00260d9c7ef88f09fc7166c3c2855f077e045c1c04fdf86520b1c0648b9305e209947ef4fe18b9a03fc28180449fbf03244508019172e14ac09f84ab1fbb0e6c3e9883c9f6f159c5cb88bc9c07004c1ae8fb70516)) (q (ReplayFast.packedGroup 6 0x219c0778a7d112e309c19e88ed0ee62b941b9888d11c60f7443981eb859e331a077c013184e0efc1d988670056218c425806b185210a4191835106a60cf443f888f11da2cd43b98567195e0dcc29188e911e2238c44b83dd0a5221cc05f82cf1a9e0c446e381ef03d6037407787cb0b8e173426687ec98530ecc6144c27876610842128353184e30a60a68774984f004c5c983b3011a023c048886714fa06743b98ae5111a23744718b350baa1c0c3cb4b9387661ed45c98c158d7e1dca5c9c7b507661dd40098b9306a2219c3da83b30ee62c9435b815103c60c025e0c14d03392e860a381269727219c3da83b30ee6004c59282fd02a21dd2522c329184d23f62668e4291bb005c44b86d10cfa00ac431884b0bf22f8c3c181690e1e2c2430a86130cda29c438881a3085a0a340428a3310521f1412b866985ae1d221b9c0130ede148c44b886706e62b94592888d002e17e43688a710f06234443983710e910dce3b785670a46225c2c6814711d221a47a2859b10e6157c2ae87850f0219a41b987488a47004c356888d10ce29041dd86b30d6a1a9c01d8035012223742b38caf02a223c422b852305fa0c040f182270a4e120c223889291bb004c4338a41077619f435686b50d4e005c3ba87a111b9239617e830106b2078a46ec8e3002600e401b88dd11da0cf418e48dd91ba379443948dd877623741a881e3060205440a18775080a2ba246ec88d19162d0227fc01309fd2346009808f15f22e82464c79f0ee123162248441148922f62fb88af114e22dc45e48a794fe23f445348bd9b8228cc10a826314a122de0f88e1f0c6d13fe3db84fe915f071c453c1c1148d22860098039006e0b1c16488ed191a21ca44cc1c305960bc2395c3e305f30d1418f415f9e5e0c6a083c0c920310266327875c80d31e743c94067807e37cc801847080cb1c6c2f840258a9e1d4a011c03f1f4900662bc87668027041c46485f700460be40af806500260d2419e8347068a2244447887f1f0a0094434801910e60f5c033812711460e0446c83890ece15cc478406782be004c04980e90e55006646e8d85002621fc448804d003200a62d28784804f03a4190402582be0f8c08388c90026009446c86910d0e234444b87a90de21e4a012c7a1004900663be801311ca041c464887f1122228444c8019009a2b2c6c48dcd0f05009608388c90392308433e90110ee5008e0af8025004e23741f1831900ce02647ae81e9020e23240148023002601a43d487ab040a2c7404b845b0a46120a04cc02711ba019c04c8107114e1ea432b48a782be009c46e83e30026019c7bf40998026057c1f18f9e80cf041c464815f004e23741f185f7063207a418d86370d9a057c1008f96804f041c4648067004a004c04c80270ca23d8204cc067020e23240098f61002621fc033802505f2041c464815f0e1617dc614889112323e14439867d07ae0c640f4820501320a9c14c88c50f7e14743a0472f982a0812110c195084d026608388c9114200640e48fc31e4634dc10a8d3b10620ad414482870f05019e17c81071192004c46c8bc1112222bc46e8067114e223c04c88b70592009c7f8887e804f041c46480230026009c1178f8103d2088204cc013020e232445788dd114e057c1eb8b1911460e8c18c817503d202643f584230f6a088658d801680cf22bc46e80131782009417c815f114e1cbc45e8067077e0f5c45b812d0ca23f4a033c065033a22bc009888f178222440af831900ce22dc5c988f080cf019c1d1837f0846107c14f87b504420b125c9c2c9025a2e4c1108c34917b057c1f088b981d20c6a457c15f07c63134457817d06351cbe3db82f9114e041c4648013178222440af809907c2065418c8423084e0e241d18221116e37ac43f4099804a150c3db8013111e2f04448802505f2057c45c80990636036445e80c91f761cba04cc7b700262f04448815f07be02642888fb70bd522e62cb8bff02be00a4011831b063214fc2d584810132177414c8426914f009472788a6915f057c1f18c4d0f420c643c982a7115d229e0af88a71b69009645c88bd0026057c01280271fd63964807888ea03f0f8c7314feb917222f4009815f1fd60c6c073888f004a009c807d01f201d30561538c14a03f041c7f488c89fd7041c46488b9117a111c009815f077e0f8c46e8785203e23645e0889110d2166c29588c501923faa80fc01310d240762b98526a03307246ae874715013fb621d85fb0c2d3e9622e84709f2f1e640be8f969eb319f438b4e5787da1e4a46ac5f70c6d22ae3ce879485f3004c17c88f0914f406446242f980260c8c17c88d5185222440af88a711ba0f8c3d2831b1eb2223c19888ab1cae05f43ca4f5982be0c8c1f183190f4a3d6472b8f5d8f26004c7ae4e5782be0c8c1f183190f4a08043ca8793115f13bc04c48a79f4a004c19182f911aa30a4448815f07ae22dc45388d91fda30fa453c77d00260c8c61488910f621d54457887f0662229c72b84349f4b004c1918c291122057c18d901d1f4a21fa80ec2f911aa0c8c08388c9002622bc80e80171dc63f7c46c501d86463e0280dc7a50ea93e9619880e7114d22be08388c9002617dc19186531172111c5408c2911220ba429542f99f4a231417c88a7064622bc80cc15f00260efc1f188dd202f3e8c3c248af9b6a) (ReplayFast.packedGroup 6 0x227c0de81e30c2a06dc3a3837f19be24d451e83c51e761b7418887c31465322e1d985e120f219f459a840519160bea83cc3b320eb17843bc502f837a18525e1c3b30bc20d4c17d81bd178629fa810c5e11785377e54b8dd901d52e8e5d1893c9adb1eec6484ba38112021c045907512b22a347438ba306460d241af83611bbd2e8e81089510efa2fb44a2808b0112021c83a8959151a3a1c3d88ba30bc202a40538429074624d43aa84fd0ca624e46b68bd4a043022c044808720ea25645468e870f622e8c3be80a9014e40bc213842918660e241d183f7060a408449485d320ef0cc4704502f869224c481788d4a0eb2e8c044808701163b8c4a887bb20e60c8c1aa834906be0d847438ddf926224a449282c71bbd41ce05480a718e6109a5d1c5f7015602a436686d712a21eec3a087430cfa19345d15071895e12a42e64e5f8b3e397a837c1b503c541b634a8baaa0d708cc11881b503c940b635387709ec71b7c3894f3f8af215dc5284f2191c2026c5a64bed927a3d8c2a38bec9b9f0f5c59b4beda0d63cfc4ae8f6317da256405580a7014a0224043808b1e421efc4a885e11e1617b44988597128215cc29480bb022a238404d8089010e227c045832306a63a1c1638fef0ece3a4c2ae8781205a0e5c6e7506b97da25642c2876317da25647b1869712a21efc2a38f20a0d3161c3b350678b0a110c2935065814e029402f906381ae0452830c6230c56089c32e505f8aba1d8c245867d0ce541767ca844ca0b706e41c350598dbe0f2c3c1505581920bd2826c6990eca0984388503383ae0c027b1cf6312aa1ef48194f63924a3d8c4a48f3f209a257279fc7ab1e7d41362f08bed12b202ac05480a720aa24e4826867d0d2225443df85f11bd21d0282acbed12b217840538089010e022c2a18e5912a22504829c691207541362238b8f1d3a1d943b1861b0bf617f42c2826510a53d8e49285e117da256447080ab014e026c0448087113e022c82685430bda165c2d6895d128215cc29480c70a4e3fe43b1855f0aba1e043c2849f1ec541364929055209a414c49c9059010e02240458940a0b32fb44ac85730a52032449685271ff21d8c21b8443087209a43158853037a0774494803f042e06b40d587489ec709a40b084d31ec541561c48bed12b20224043808b20a9415e0ee8b80a0ab3fe44a050538cfa2fb44ac90518112021c045903b1281413e06a8300a09b24941918335066e24b455689289ab7133426c870e97db1edc2f08f2117da25242a38543124a24f449c8e9d01922cd44964bed9e7e25746ad80ab014e17842f8859717d9412e2ff866ea093061c2e350478f6a2cd2822cb9512b9410e3d48c3ca0831fe40664e8d85923a3281fc69b0ec540f634386149e273c4c283503b8ae61d8a81cc67d179140de2be8b90987b02ac054867d0d0e30f281ac0bb01fd2e9605480a7174940ce2a28f209e7f16b479f5031884e0f741de502f815202940f481f312520d7c327823098670b1c1648c33126138de1658e36a05b0f2c36f878885b31f3416c502b8c2e1d1c1784b378152029c59b502987ae409c0a18a3ea04f0cf417e502585861cf2811c3b714814086327834d0ea940661d4837ea02319fc336500f935a275463f89cc82bf057c18e4ff1849a19e27dbc2ff05f6053c7db4feb85f60e961d283a700e13f4e17f82fb0c4a18a40a784c11f6f09f403845618ada166c2b04fa584960dfc15486749def0a1c77b4f9f8ec61d9c34b839317553e5e261815300e13e060a0812699e3166c5e285270892111c2af87851c1a170c0b0829519e13dfe7ae858d17262b141d587729ab315942ae8161026635627aec7750ee20eb45624f5594820eec3ba4bcb8d362f2a6decdbd0b86171c27b81370c713d461f387949e8b24c400a88ec9e571ed416187449cb314743df85f49c9f008400f861a9c87401c16887ca9bd70174444869e9ae7183479a4a83924a0054447447d88fa29ea009c0131505349e0098f50956f004c55b4ae580262b92686c0131ea929f60098a7c997b004c7954b5380262d4a657c0131ae532a60098d26986b004c65e408f8026023a613c0131a190236009808c806f004c01b40918026024201cc013007100ee009803a8c67004c31948f9802623e235dc0130d752e4e0098cae8d57004c3554b81802632a2592c01317012b160098b2491eb004c47a4a7780262b1252cc01314ed01c6009807094af004c52b4a418026290246ec01314b123460a981470705148e33e900483df12cc24c40ef802600e401b81ef063a004c07787a111c62e4c00b808d011e23b4468887307ee148c46e8af9184e37b444b4c2791c619d43668a3c95f309b412748dd876607bc17d452383de0ecc17d801303de03bc3d088e317260ecc04788670a4609ec17e88dd111a077457282c50292107a468c1ef01de1e844718b93002e0ecc17e8013011a23443bc815118c6049c57448d18a462344368889683df004c07787a111c62e4c00b83b3011e0cf420288ed1bca21cc0f7837f0ef2148c57c41ef80262ba40468ba081df004c5c983b3011e03bc0f78351058a09dc3b941ef802603bc5c983b3011e219c59a87730a4609dc26182c500e21b140a881dd060503be1d9877500260ecc0f7886701de29f45c9877315ca130c362837384f60bea0f7c0130766))))) (q (q (q (ReplayFast.packedGroup 6 0xfb418c4435886a254454680c112922cdc630892c96ff039c1a0831c966f10d44a88a8d0182252432282db127a2fb44a280c1129202240438061011618ac0f0894118b615a44a68b970bfe24946458748951b03044a4867d0d6e424221ac0c112920224043808b211e25543248929127a2a347439077086a022c04480871d0e0b1c5f689450a0603044a48b370cfa30f44ac86ad17ce253259bc08b0112021c743893d0182252431581bd181e4202546c929018225240448a8d12620d0c5bf8b8103ae08140af8c0505fa0d0c6218cad12ba1b5c8394a8d818225240f98b37124a0cac01f8a8d12b230f433e90938c5638260de8216966f0d6c736895d0dae1e0c51e83bf166e24d221ac929011602240438e8720ee2fb44988e09019200fc07d80d918860d2458c8435126941de1929076a12330f44ac508fa12219f4233870b01822524315874b0cba074c4334bc38e161784044808b153a2f0c383908e9787178454e895d17da25140448087011625345e18be2a1232fb44a285030bc230f438789590d9a31c4847c0c11292022403086ad0cea3a6c31581b70746093a846c54b0911422e3d083a3174942263208a92a10342044925087871e1da2842c0c9064e0bba840c3612101420e1de841ea1031534832507f83ba410e1a882fa8ac30994130821485171e943a940c18ac2257414587a50516410c83f80c1124a0d84832507f8516030460d8924a0f7155432c505187c60c62821c0c1124a15341455031836e078a5eec3a90ef10a2e2b0895d05161e845ee5021999a107a5eecbdd12b21a4461e4fe187ba2cda7bbc0e716452f76145856112ba1ea44a84b99849a19d2145c9550182249405480a7051625645ee8b9906a637366668428987b2fb44a2907b0ec52e662b0895d011602240438e871732256406089251b9a0d7461e89289b9b02a4053806100be40c42144c3d97ba15844ae891920421d92145c955051624e40458089010e37347438f77125217843b887750cfa0e2461e4f77818224941ae856112ba022c04480871b9a3a1c5cc85e120863f847bb504583fe0c627bbc0bb011602240438e8712620b1c7bb50438182249405380a50a9604527f0c561208937362b0895d0bc2373a61ec56112ba2e640e48f40851724f42f0828a97bb15844ae8691187a25425bdc3dd0f2503062f08dcd12a215844ae90430bee2dec05580a520a224e45ee8a7f0c26030421b84890ca224a46108fe097bb15845ee895ca0a324f46e689510ac2257482185f7171e2f7633e8bdca087256449e8dcd12a215844ae904320a137366e68959186e37344ac907d97da251483dc57d1279408649a8389174937362b0895d0bc237347f0c92d1b9f0ecc3d087749b9b2fb44a2893d01920224043808b1b4a25026b9c1b5170134461638312974717f40d086148fe70f8c5c545618116022404385611d0e2fb43be8ba3086a24d44948c210cfa1fcc4ac85e119730e8c3bc47f38116022404385611d0e2e8c4948c2103922a8c25685f70fe624945f6894511c2026c44f8d371e463b8c78d8749175601741668a4910e210ac7f686350dd6373428381870b42172a5d1c08b0112021c2b08e871abe2fb44a28935174630ce2cf8b3097472e8c4aa808b0112021c2b08e8717da25143f98925066a32e44ac8f231a6e0834470809b113e30cc6e7869b00ba34ec5288871104234444988b0b071235cc7ce8a33030e16842e587850a0e39d4236846b0c2e18ec0e181fa9f3b1bb43c1829111a9344619a88e1013634426e7cbed128a34dc19a88e10136227c3b28763071216045858a51126234461638fe71f3930ce5d189550116022404385611d0e2fb44a2833512b23c8c69b877d11c202a4053809b113e1c2c3488c370f821d942c0838914a22c2c212893118663f9c82c8a32997308340458089010e15847438ba312aa1fcc49283350152029c1d18b0b126234446e784250f6a254465c80c9127932e60458089010e158474382c7174625543f98925066a3f9c5f6894511c2026c44f82f105de072c8108f1f19721c4438a8d051a961fb409b813f0fb63f8265cc8e10136346465c4f1f89f61b743874dcf8bc210143ba4d11811602240438e8707462c2c49882c70152029c052841f077e0c3c0f48229037a303c49e4b0b8152029c1a283d7083d1fce0458089010e15847438c8b127a03b45d1895517da2514470809b113e373c498832919be1fcc1ae892903920bc406580c30e9238d43ff880f01be062c7188b0b14651fce5d189550116022404385611d0e0ca464580a9014e02943f981bd039224a411481e9061e0c4c1df80d9083e34440854dcf8ac2029c052805f068e039c06b810a991730cc1638e7f12611fce16380a9014e029452282f1071202ec20f8c4b021515862b0893c8f870e4478f456197da25143e189590afa30dc4a880a719160e746e7893120f61fcc4948763173619f44a68a3f0ac219cc3668c0c8ac3045c5f689450112021c045848b0ac2250283dcbed128a0224043808b20f30efc5e187849b9f0cf46e74c8b97da1f0c4ac89450afa24d45f6894511c2026c0448087113e022c7788e8b1787166c4a047c38bc20ecc3bc83b31786017c827867d17da251449e80a7076602a4645841f064610943da8951067a24c41a88bc3124a1824470809b00c2) (q (ReplayFast.packedGroup 6 0x1df427e407b85b601ea345c68b1ead1bfe02f814300e1164e37f80970e01163e2c7806d0b2523f60518cb691c335f46b448c58e8e390a026c20d0099156e3be855a915f007c457489f803e231227ec2db09f901ee3be807a90cf00c46e045e185923f2a2e7c09f18a514ce2fc90108897028c47e41b180663952086c3451f410306216844a815309740d840a7853e389a04dc1b715f1022e24284df0911022602f8b10810f005401c4063869e3b6a02fc05f12aa37dc0458089010e14cc74380c11292018c49c805f12aa24f4323809b06920d844988925058e029c4ac8c3d0cfa304431240a780be2554060894900c624e4052c6470f622b5a04dc05f175a2552030c35f1825017e49e80631272022c04480870a663a1c02f8323066a302c492405f97da251402f89290116022404380610ad22502030c0c11292018c49c864b00c2256404d89510116022404385331d0e02a405280a712620d145ca8233046225740de81e90dae2f3c31b894d1e6a30141c49074814f03044a480631272192c0458089010e14cc74380a9014a029c0de82330c520d7421b8c791249029e0458089010e14cc74382c700c624e405480a70b9e0bc4176892501760e241ae8cff1896107a030cbed128a03044a480631272192c0458089010e14cc74380a9014e029461e857d0cfa01840868931058e1784492835d046608c40de81e905e202ec67a8cfe8bc3022c04480870a663a1c06089490192303c29781bd086e18b2086c08b0112021c2998e87187e24d45d38b0a80c32fb44a2857d0116022404385331d0e30fc49a8ba71751017e02f8061021a25622e7c08b0112021c2998b971d0d04365f68945187a19f449e857d0182252431180ab886e149a030c05f0136254403089350116022404385331d0e0ccc10685cf0f420b2449e85e10eea0e241778ed7017624942998063127202ac05380a50a964194243810d07f214fc3ca45cf8a662fb4096409b815602a454687b50e89018684583670e16257402f820d0a6603044a4808901161c1c030894d180a3a0a030c6d717da25142ff8be30f062f3c6038fb30b4207c4790405f81160224299820d00c624e4060894917da2514470809b113e190c4a8805f12ba1c1c09686d7126a01844ac83a30bc23a6c3bc893d129a19f463885ff17c62f3c3878f1f0cda0abc2d085cf0562352a2e7c08b0112021c2998e8717da2514470809b113e032c2bf852b1c2a10b46e04061987a32b433e894d10ce19d202fc05f00c624e40458089010e14cc7438333041a1d2c05480a7014a173c498836503e60b1c189830f01b20efc03089590f4210941c482ef0176152c08640618182252403189390c8625440458089010e14cc743833317da251402f85cf12620b1c0f98313061e05943be88e10136227c61e869900c21a5c4238c070c7a180469b805d14a2217c421846101060f4a2e7c0c11292018c49c864312a2022c04480870a663a1c5f689450136227c1f18347124a173c4ac8c3d195a1a6469b80610d2e253449a87e1166e10441bf8867849a219a59bc08b0112021c2998e870666238444f8ba50f260e243668c1d1d621f2c300863508563bfc49e45cf87c603044a480631272190c044808b189a1e842e787710f26301438140618116022404385331d0e41f461f405f841a14cc05480a70112018402f8bc3040a335c7168931172a2cda716ccd70182252403189390c8625440458089010e14cc743833311c202a405380a50136018402f889f03e60b1c189830f01b20efc0b2841f084e0e243d082ef05da25641de80bb015a07140df8c3d06ce042c34b8847124a301c6798601148d335e060894900c624e432189510a662fb4106874b12ba04b436b893518e62fb405480a7083e335c2134bc3833e3f8449e8bed128a2494060894900c624e432189510116022404385331d0e0ccc04d889f019214ac5e1842b211e016c6a98e2d0db23afa847c08b0112021c2998e870192018c0608bed128a238404d889f089a213442a8a49172e0b342bf82f1038a01725e1c08b0112021c2998e870182252403189390c8625445f68945019214ac21b8c2d129a30145e18959210715f45cb4fe18a66018c49c8c0b8a964192299c533181624a2299c5330646018c49c80c1129202a405281dd0c9608ca605cfe112aa14cc0318939065a0cdc49889250a96302a7f0c5331bef0c8c5d6c0c11292018c609893890a70d546094533818225240318939014e0294299864b0c8624a44a88bad0bc224f46e78959210624c40f98853124a152c1a981131fc203647ec893490a730f434c869717da25142be8df71d62301c30088530a5137de61e869917da25142be88e10136227c36c86db0e1a170c2e6815d031237da841cbed128a02a4053833d07c62e5420f901312b1414619e9050975b03044a480631272190c043808901162fb44a2895112ba1b5c62145338a6610dc49e8bed175914ce0318939015602942995081878a353a83bc0bb05f914ce2448533090531c633e8c0518e21c42839c1d717013d8e05d852e995b1a0461e4c8b87663fca630c59b0ada170a62dc0bd05e110d677b8f6280c710d4233806308a5310e5e28940886b2fb44a280c1129210d43118a8d12a2140c602894d0cfa2f9c4a84c058182252433e86ad21212cde1f19083125b) (ReplayFast.packedGroup 6 0x26945c889a2a2bb05440a98300a29f02548a7515b921236c28acc403080a17ca8abc9c513ee13f44cd515586820bea65bc7ab196d3dbe7b7888ca2a7447c1fb515192120bf2864c2a92191453e04b83f6a29b1ec454b514b8f6237628a4c2c118f9451e6c787c7228b448c3b15143874a0c02882d1051451450601b854088ef285c5168477145544fe51089bf18fe264289eca23145e279c5148cab1421403e807897e9c7b38f44d5513b8966114a89cca0b141226d48888986a26f274c51784fd135144d64e68681139d44ce5118681145144c64d28999133e32ac4d1512f825a275254dca9b116944b6370878a92bb25744cb512b93820ca44d54f898d0e3e227b0c35705f9238e46c8f6111c51f1e50c8a210f8e289a23dcaf10ec911de7718a2488b311ec25c845888ab11dc22a4e2b9c5628ba894c6e11479448e57891231431449e1529125848e06ea891ca210cfe289a890c9d1138a3ef44b2511f85520a8433a511d8f7e1d0288cd119025a446e4ea89cb1dc6273a88cc12d13a52cfe1648b3ea22f1a0438851158222044c0a480d6a227289c5108991137e4446367910f8bfe301a886ce83130d442e5e789eea2132424883c33d05f5440688089ec97f328644c88bf9135144164c98a1b1ee226aa881ca29179e28726c7c5f71b1d44062be8a06a1ff0bec180835701a943f62fc8616a1f73c444c14ed386460ca418e8f449bcf3b4c3a483cb1bcd43e634d82690c713d867b0888ca1ef05ec0ba8386a1eb01b403783bca1e704546608b02a1e31efc65b43c387820f0c5194db183ba0d4418148f58f6e36c447a50ef83e21b9431b50ed8b5e16ac875c01511c53aa63df8ea8a1d312e425f85f4a1cf0ae460ac3df084d0ee61dc8c14a1cb01c4484909ca1c7024c04a870296d714745b550e183a629d286fc0e512a91f663ec804087ab021442483d49aff04646bf50dd8b6e16d4043444f82f20e1c227826f04a12a7654e8775076e2b9286dc0e721b30d1c18f40698df201a286bc201063d3ed62d88fb4a1ab0ae411450d381c60c7a013c3f5004d434607483e10641433e0c185caa19b0f5c1c050cb8a4217d2864c29b0e81431e0a4819ca18b0f84044833d07be255418e50c390321f82860c3b1033942fe0a8827b098601c2801c471200611d285ec6fb0f3142ee19f894ca17301b40a485210bd942de5c080d500d6078a85ac337007e03ea635c33718d509ce13982c4a167075c17f50b19606044a857c3ed0f3142b614c82c4a153130c3d890a9084a053403890ab84e20dfa854c4c304ee01c4853c147070142961af842108460afc0a680709feb1ba47fa50a3868e2c62850c3e70f25427e65387930dee255284dc76f2135427606982fca1370bf40698ac4986315445bf80e71b6a30c45ac8088a0f715cc2b1490987620ebc03840a78cf624240534b4f969e41ec5a850998756293a84bc79f178d42560e882fa9e7f1dd43b886bd1a4d375679d8f3f1baa37be36e8dee9bab0f247768dd519263e7a79fcf3b1dda1e1455c85a5192628cc79f8f9ea12315e431c508f84920052845c7910f2605fc2d883e500291cd639a85eea0fb0e1483ac177024d41962cb8be0a07b0e841cf8070a0470b1c5484f7f8f663dfa808c3d70631017e02f90229f2f017c7cb4fb780be3eda7f5c05f1fd53dfe02f8f7e9ebb017c7ae4fd380be3f4a27fc05f09fd004e02f80129a4f017c6934ae580be2b92686c05f1a1929f602f8a7c997b017c65e4b5380be2d4a657c05f195d32a602f8ca8986b017c61a4c2780be309a00ac05f002923e602f88f88d77017c35d4b9380be2e4a355c05f0d552c9602f8b24958b017c56248f580be23d253bc05f14ed296602f8a588093017c024404b80be012a51ac05f146901c602f807094af017c52b4a4180be290246ec05f11b93f861348fd497430e141bf817717413f2e0e58a7f04d20bb27d7c2ff03a200da7d0c5f920793e3613c81e49eaf0e1c7aac145024d3d4e1a58db49cd3017c7344f218b2e1e5278fc793124a0c8275fc05f03ba3d0c31484c11f6d3a263a383129d0707cc4da4e6b8bde17cc25d85209cab03ac2a04e438f7232421d2c05f074938b6069835305f9019638c80649c4f017c735444f82fe113a6fbc45f09ee11ca127c6790ce60a8c1274dc180be005443947f78fee1ffa6b4c05f1eaa1dc26a5c05f0d6e32fc5a9409986be1eec04c4cf1978a15a436b8cf099ff1a044d14cf7877e2bf267accf5134924a6328892899eb268477189a899af0cbc4ca4cb7833617ca0b1c5630aba058c7c64cad8b6231c637b879098a719443a24c4b83d2235261ec3e707ca3a1a608c2c10851302e02f873d0e760b0428d8b9314ee1dea602c4dd1d112fb61e282cf062d2f0e29085ea975b04b44cb4ba980be17740cc86ab0e812e961008b8a972b13ac0444b37836a3ebc0f34b1193562c2e37089a295f3017c28e854f1f5617ac1b0835f009229bc7a94ab7932e0b3c4ca4a8d939e272c7b8897e92bb272c0e4897e92b3273c34889ca92ab017c55b495199ee27ac2b989f8929b080418c494982fa24924a2c3f3127124f62da86fb0f2124e637e8792926b0aa4381448580be005446c4457890a121c25c84569263011c1194929808e08c2492c2a7010f017c043470199ee1d8a026c2db0099156e106855a89fb))) (q (q (ReplayFast.packedGroup 6 0x2922982c55326070d8c3ae53018b9a1b6c2e752ff83ae29d297ed13b25f7466404d8678a5f30d6c76d52f786c63b6a6cdc7bd0aa6366a97ac5450ea54bce19881069a570b0c1188233036a3e340f2842904f634aa978cc21130d24664f6899b1232260a8c2ca0f140e461450852ef8e8a0a7438452ed82860352975c3630eb14ba653182fca403480450852e7898612ec3a252e5934219fc4d152e3864a0cc44b152e1a37228a296fc54f1c814b76152820aa5b7289c36b8a2ea5b3285436b8a1a8d97130c3655195a32a286a96bd1710d9e288a96ac015002d4b4e0f484c4a5a3111c4f352cf931a31fc4dd52cd825601c2965c7a516dd0bfe0de80bb05fd4b2617d81bd15012f661e28bd8a2fb45f44e252c793be1b844f352c59b16286a961c9ef0dc227da960c325134d09fe0ed827ea527032c94952bf87ca0f9c734500b83ba402a95ec3f30f314aee4d88995172e258a920c4ab24814ae62fb89a0a56f07648d852b58f562dba7a8c7ab1ea14ace1a88cbc99c317fc67052b187c61e6294ec79505524a72948d29105654abe217842b0c694ab61a881d1060545461a89150a5570f941f38484a5530afc20f52a78df20f943cb52a5938a47d46a789b09b833a1c1c78dc0a5470ccc48c52a1802a2232185c63b06161d2294fc3f30f254a761fa8484a53706642f8529986ba109a94bc04706ba152c88a52958db6235414287108da71b6c38686d314654a4e061889ea5232174418528f8bee29fc44f8612a51b265c19a8964a5170a7c0dc820a95ef1e1455c8af6a51329043bc502f8cfa40ba7b0c7791ec2034c52052878eca4a161708748a50713cc38950d583fa43525dbc329176d4a0612681baa4ff05240a582fca4fb1ed43bd8429032e2b120f6c1ed1d622c7426b8460a4f719a452452798a8617ca0b9c17f02e50a86150838097530af437a8ba8a4ef1afc1da877a84831aac37a8240a4eb40f41ec8424a4e70d440ec8228a4e3205c4118f470ce149be1a2926da08a0be2935c9c90592267a934c69d0c2a09943b2526785ca14aa932c2c306a21efc4848420a4c7268c1c789cca4c3151c39a525f9e462eaa92ec7bf1599496e1ae819b08512f9638b89f48a0f017452888711466141c5f2525983d2495e19e8318a4ab028c04f85cd1285132e2658634a4a721b42834eef8b0e3bba928c6f5057a0f645d48424816b02d407c4e1f9c3e1e0c14382910429493e62485f0a49b141c2e6524b8ece492609b85cca48f0cf42319245a18a45fa921c1f10dda2352920c4af0c253e3e34d8f8f200948fe01980310c7541a61cb9068a07f160481f503184da40c291ec4490d36184a91dc4d11ed548e63df8b6b83362daa91bc3a30ef548d628e85430bd548ce4c48c07136d48c6862831aa45f1b844e6522d939e28f44dd522b9316301c4dc52298b0e16145d54cbd83ba32f431552278c3a1abc7db522581a60c0a911c6010c6948864cc8329135d487e4cd8329136146ce046808f067a46ca90cc167243148761c782c906e9486e199833712c148660ae80fca42f25fc19689aca42b45c43c150ab873e42aa909c9d70afa276a908c2bd0555483e37b8740a41b143c3a0520ba2e231ca872c35321c9482619088ec9f331bd47cc52078a8e43c286cc3d721b1479e1ec91e69dd30e547745205872a1d9a901cc9310560ad20d9c1bf059607b40d95201930e282463f89b4a3ff0e041c282a104a147f619291fb858e303a8fcc9eb0a06275a8fbc5e7084947d64c181f313610d96212842103360d928f9c5ff0c75450601d9140a217260c4d881f32215440e4c689bb03e6440a8f8c4250e9e107a8f7c7bb0ead47b67e087928e0b13bc38251eb936a15f44d851e986fe0a5c21051e7857a10928f2c94b10e91cd639a85eca3c70cb44d851e1933607244c151df9b161e028eec4e109de1d028edc7a3194d47665f0898aa3af1b844c551738df21ea48b951d59e2225f28e9d023138147466c78636a38b47144f851cf9f3a18e2892d1250029473633991990e0d472e36b863ca39325ec6038994a38f154c7bd4a8d951a265a8e2ca270afa282a8e1c30105f60d6c06a51c181b215028dfc59717c546f66da8b80a367021c4aa831e99df33bc8d989cca37702ec18051b9939e13f44d251b7939a13f44d14cff99fe26928dac12d1391240648089d2a327464c3c051b397c6273a6cec2cf065a367217cc03700720be28d8c33f05f546be13a83bca35b0dd40b0812084c71c4c131870ea3570de41bb828d047946a637887968fbb05143ee51a795ce28828d2cd7d128544868908996a347430c0e651a18a5604f4293519f859e26f28ced1710f01466e1a882fea30f27b48c389f4a33319cc1518678a32f0ca419a8962a32b272c51e89b6a3271b5c4dd9191989e273a8c7c1fd037546365138a2f22f22aca8c5c9cf187e26928bdd17b139946264db8ee31375461e77189f0a30b3b8c5055183884a10841a98bc0a3030e3c1bc4ca1a11e19d255bcca1156d45fe18d8319006e080c4aa517d878a26c28bdc3c5137145e64e983c5137d45de37c91758f521e4a8b9c2bd0e8145c636b86e1143945be1aa82fca2db26dc19489a0a2d705ec4aa516993721a044dd51678f4a2c1a8b2c9d1187e269a8b1c32d14b945864eb89eb180627c289ad161226a1d8a8b0cc3f22bf) (ReplayFast.packedGroup 6 0x49cc038425396be192c3f4845508b210dc07286510a960d7402387e50176034c9f8806f006e074486a895504a64fae295932e84a716d485e84f11ce60bec89182530d9a0e240dd81e927d54fce0e883b321fd2d7e072854b06ba011c01b81d11fa62d7c00a846308ad4fc648492a900e14fbe3d48acca7db25443b353eb8eca235450c53d9a0164f629f4c09701260ae41188089083d4f9e2a587e498b70cd41668c5aa50b3e842fc928514a54f963b884bd0be94f8e27184ef0be5291e058813b148d4f861d987b10ee5349e2c58d26a7bf271c7d3899c8f1f1e343c78180a7bb343431581df03ae093c25a8070a7b71b4429953d98c964c329ebc15b02b20c42968c9f725a2286a9dad3b513e54f5613b827d08494ebe4aa8087275d4af637e92bca7a71a3434787e0a7a30fb43ca4897802a225a7b4c6971ed12f1e5e382a90f214a660c89298a79f1be494f4919923227128e1d15d23854f364fa89f1186e27b29e5c8230ce14f2621b852ea78f273c4e589d3120230da9e2c12103460de2914ceed24523e7a9dcc6db277146a63d491a8a7870b3c63753c1867a41da105c931036a082a9dfc9bb065226929dec12106f14eee05d919a84db09b412853b983f22352342c68505621c429d9d3b313994ede2218638a76b278c2238a16947727ac51d8a06a767270c79c89ca83b7076c03853b1859e4c4a9d7ce871586389a445c7cb11154eb62108427207a242413e814b07794eae7cb8424a7532824503899f1e22261a8fcd1f913e14d4e9a989eaa74f2f04212420387e6080c19053a592563cdc49353a3963e28623f9c2010fe5335e8cb8cd712c105de87181770f3133b61ae8ceca74309ac20f539f935229144df539d830e3b229cdc27d0d894e6625584a50b85120e32b804909054e5e1f286fd0f2d1f7e15f87de97e713cc5f951af884646bc213539593120cb44db53938cfe1c3a6dcca1f142e1a1c515445394ea36e40f0806f08a542de3d78752922b42dc48a4f499e920e1a9c4d38913e138167028a1aa723090c1c2538f8f6232729c6c9a1058e26da9c5c9f713ce26ac4c9897925e6286a9c4c6d113dd38be7178a10a60b1ee43279304a70f28a463b8a1aa70b4bb41c25383852e0dfa9c0d37512ed4dfe8258a1ca6fb347c35d4d2b8f72193c695930500954dee13d81e4a6f3272c4ea89cf1dc6274a9bbc1490851474e51191d3135542161639084a6eb25cc771896ea6e746244e0436386c633029b8c3dd0f2933d667a89aaa6df03241795349857a0f7c9a4536d9196243c4a58638a6d7231c48589470c714da626186c6912306f4551488f91e221fc44688ed111e2a144485367935226fc16389a9137e25dc9b2c327181d33461af87bb19a14d8e3d8876f19390aee15d82010461383e7078a18a6c3193c9ab42a185420e129afc9f512ee26a450c899125e627929aec68713454d6e0748954a6b3017442a844ca6af0d8c76253558c920d649865353940e282c4ed8f3914114d461a68cce929b0fa44a652e5a5ca26929a7c9b7137219fc4dd53219436284451489e72642288a5adc0e716b54d362a48cc8a69700dc01c831ca693109c2109347829606729a2d023137d4d0e8888992a68314643a2533f80da01ac363528183ae4a027f5c35b074b0e947f582fd03be034c0384c8d810e25546468f449e933d24128533d8fae2eac02181c504354cee61d8622a673190475b43f187e21e5299bc57f0312171a975c5550ca64baa99ac45b08fd4cce3c28781077e1b3461a533188520a6c2115189a31226fa997d18713ed4cb616789b4a6574c9c4bb532387e64c8a86bc34b21ad33261af8cc8a653286c3568a22a607193c9814d2b86be34ac04c4b618f72193428e8b6092730f9449c532786c215547d5532587ca4c8e3d186f90f254c86367931091270054449531f8d9e27ba98ece15251d4b5e2718790a54f0afc0ed8930832715440c985eea48b11440384b298a322ca2901c0cb0afe14a26b1cd63205229446c891e9819614a2814c695039629fa3bbc6e90eed3e7e7768f9e9da725547694b37966e0792716c5bb00f5113e0bf844e8edf1dbc5fb4d4b8c86352a5c4c3b11c591ece38592d6874f0e9c81443b98f660ee45c98f3e91eb1edc47a8b8914ed3a2e6be8e8a8a0f35f42834dbd9afa36f2453ce4f114d23f672788fc9c033b3c7004d2b8f7e34aa6b8c0331ae146c619e91b09da7021c7694b3791362cda026c77d009943ce19e9244a173028490150a987b247a2227c093089d3b6e0a890b897533b6c879476f8ede42a257cc7bb15f1156e16d855a83eb180c0fa45df8bbe2ea28d9c091236543be2ff90ee98630d046184c0b8f7e302a120c06b04813d462d98f50a4e70afc93941b38c0606ca8a4c6bf229146061649180a1171eac84550e7868a439a761c5471d8538de1998e369853102c61452778f6a49da91dc7a9254d127e24f923aa1db0cf45b44f818b5a43b27b5c49f1ed537863db8de082db05b47c04f9784fa3e5a498c35d12614c6e6a9844ca6331ab431241f58db607d431b53178db228ca372c6e503f22b9a98ac0af23554bf6356862325fa1892989cd8f0e914c4633f8bd4a61f1d1452a851ea36307748d8841504654c367e981dd046608bc15c820aa6172e9c974530983ba46c27e9c1d71fa54c1e3008603017e)) (q (ReplayFast.packedGroup 6 0x1cac4a0803b1e520054541819d00da05248a8943b11e100d62ec8893128200ec7948015006a2ff454188f10ad2369c743852901de0d4405d848527b23fe4129838927dd2ff64aa88e38a9633b2395c5d91126255422c92968bb3250401d8f29002a00d44aa85d915060d7447885690a52149c05d8437088e042c950819702da250401d8f290ad221fc73480150e563a1c4508ed311c60bb40de862b0cfa2b943b5848491c700541c494331b8223643d08ae50ee51cae0ee919a8bb3250401d8f29002a23c42b48da70a52149c74380bb088e43e48cd4187830e36f201dc955002a021c47192d50f7e00ec8758f810e564dc47a288730f220b3c3788a91112d00ee2ec8015228223c42a38a830076224c47192d505863c84322888d0bee111c5408eff0a5606f49dd8e8696431d9c2b38ea88bb3238c96a82c3002a176495086451e4223c22ecc9410efa238c96a87bf0076224c10680151642151c2ec8a8311e2111c77f8e87275e49745fe8b44964317dc01d8893002a00d44aa8b6d150623c42238eff1d0e03bc1a892c9284a1212471c70b002a218c425802b12aa021c47190eb1f021cac3d5914112823d149b888f10a8e1e444398a830e060b3c27f84850ae61d2429493071f3d238e01d889310fe39a436b877d0e16083400a886310962bbc3c18597077e450417c85471e8a2a0c478832f19ce28f44398b21090a238c7718f6915623a1c1638cf3181e3a4c7234b21802a21fc73483cb065e218c42580ef1d0e23d41638c0f01923ef444681cb1bfa17dc590813f24823bea01dc015007600d44aa85430a82165c7c08eb91e9f1474328848699870b0c3288cc29e43005401a8087046208b41918351068a0d740de8e871e8a47ec541488f91ba4fca43fd439111e151479480150a92224c47889410ad23c8443f864917ea2232790d4390a92224c2a28f29002a23c44a085691e9e005c60194390a8a00547a780171e524d2c7a2894118be43ac2a68a83065607cc447874d0b2e3c849b883bf1a9e21ca447c88f2872151479480151e9e005c4a0901b18be43aa447d4390ea24d2c2a68549002a0d7c1aa8453111d50fe1a4943d87c60c7a9a5c01506924d2aa1cc015128223c401d89550a8250e42d68f290f4a37645838a832877369c7435439802a00ec4aa85410b2e3d3c00b8aef21d550de3a488a11d0d3d3e00a87bb1e9e2504a1b8a931d0e186447884850ae637645cb8a82a86f3d3c00a8641111a193444989410c32121447894358ae62fd27a7c087002a00d456487bb1e9e3a1c1aa94350c82306c48a5435810e005401a8ac91e9e2a4c7434ac98c9e2b227a7cf4f112600544788e2705b600d44aa9435111a4bcc54183610a9a4452a1ac0150c82114a7a7c015007600d47a785b90a9245027a7c54f0c9a3d3aa19c3dd070150c68888896a85f147424050f983ba4a82612c7b5184924862dd801510c6212c01588f112421e1466f83cb19022f243b38e0d21f150b60a98594a85712e425f85f0a853373c9f08cb308a9509e0638528a84b0e247fc542394063dbc61b542187661adc7f9541f89da121aa0ec0bb0a5227da371c48f0dc619b282ec7bd0a9e332269ac7bb1bb119964d989ff13fa1bc469a46059ff21d8c2938269027612b45d587d300ba1fec42a88890cca417406682e3283a18143a4505d801a02c482e46658a4e12b422384390d3e507406680b1015e1d24332907aa83b149c2568e1516be2922a0dc00d015e41ec2af941989a21252a0bcc5f1381505653b8772a82728bc2cd8a02a82315742af8e8b27f534fe69f8a2ea81f47ac4df540d93d628ec2934d479a8e26fa67cccf9145d502e4fd8a030d0e27f2a04cff70a56501e4f284471431501606a81510ef529d66488a74a8071ee497a4abb8c9e2aeaa00c5ad0bd54ffe51792db0f014ff60f9845f0db218f29fdc7630ece128c0988fe0a7f326d42cd89b2a7ef166c60153f5939e2c844e5506d8d2641b29f9c7750d6a2e4a9f5c0e722294916617840b1b69205640a89c0a28f077c03850ff88ba117c51b4aff8f762bfa84ac70f0c6a13ec2818f16974729fc3888ba304be083c8d14faf93da27ec2b48a069edf25445018a0f0ad227d265fc7af07571dcc3b883ab172518167bc86050d3d2d7e78d82cb1dca1a7a17fc2ff0a552d5e70291948a174a9c92244eb80e22b9465f44598a9600e2129c8d9111a005c4908c3684170d74023820b046100e6129835d008e33b40c8803908b2142c8a044598072094c5ab403988b2094c023835d022202ec01c8d4d09d613843258651090210dc2da93ea91d327ec3e3cee313fd00e61298ced0322011c1ae850b0076011c1ae825319da064401c850b83a2435400a403988b2011c1ae825316da23c4474803911b22dfc2be850b0c9619447b7450ba61a115a22cd3f527e603ba129c54b27ea094c9f9803688ab130c2c8425384a61154072835d008e116407280e706ba00dc0e890d51ce60fda22cc3e512aa24f41ff9095006d11562a593f516be192c072865106ba011c6c780370a16074421b845908aa1fa486a89550f8e16d465b90ff07123eba3e3cd8f0b2613c42d5914712a21f1a9fac35d01a6065c3f2425381ca152c1ae804704a6142a7d7d3ed0f8d142e01b81d121aa255423184810a16242417d425386ba094c0808faea7e3) (ReplayFast.packedGroup 6 0x1e9c6564fad8b5e3eb27f2c4bd0d893f769168a289f9b1d8c5174fbf8b3627aa7d1c9db0b36279a7a7ca1b140e166c4fd4e4f9c9e231a7a2c3db06fd3ca61ed80149e4308942144f1f80e2164415f925a9da725e419789c09d7326cc2b489b49d6b26ec19789729d0f1ec456c40918da22892047c9fb13fa31744ff408d811a024404780149cd340f41ed84249c8f0d842a6875c9b83182450285691b81389e3dd8dd912f227dc50887bb140a15a46d389ab192242246e0c9e71ab32fd450d4d3d93ee341e2b98a04992f27cc2b98a00991b26545df897a98871edc53b8422981b1e045164bfd8f4a2a7a5e3c26b05892e864dd8c0d13192e0e1a08db489f30b3c387871109f234641e18fe514652d4e14a8dbc969f15440238f4e95ef16dc2da8014852b1e0414a878495d70d745754a8387ba4d8a4aac6ef15b10eae1d58ae50b1a0eb43ba494186aa24863de875c91e31ab4476c7710c4612fc5a943f587ea0052472c7750b1a29f246cd31f13e122de1aa8abe9143111c4b3489387520e148ff806b00de09c42c88bdc911b0d0c17e488b85fa40c49c248738f620ea43b987750986218c5d0827100e2470c0a881b711c921a61d4907d2031218e1d487730eea2a5457286c3028e45740eb91fe909726e479c89b68ddf1e6c1aa93e10766459c6e7884b0dde23d42a7865890970ecc9f083550f362d3c422cae50c3a4892377c6ef08461e540a68d3c8ddf0f9c1f28bc1085209dc16244318f4a24e449e830b992e21fa17cc5ad178d03be68389ec810f1a343b1402b85e20bb409d82691fb9005e9cc8526802b1bbc00a82f911b210c443983a3002e43ac0158ab3184a4b52015c6ef002a0be446c80ef1d0e255404383bf10960c2c79488450dde005417c88d9086221cc1d1801721d6218c01586d725aa1ed454a894111e233c4446484b858e4822422c017188643aa377c015086221cc01a8e27002e43ac44b8c7f111510c643f80351c4e005417c88d901de3a1c00b90eb1c5a0b24794830b112e013400b8dd321d50c2e6f08c6f11190be600b90eb006a389c43f8e69002a23c417c88731126367487988ec85f31bbc00a88f110fe39a401a8e27002e43ac431884b00560be43c1878515721bb4445832d03e6458c18a8747118a0c2c0b3842b0faa149c440857311410be600a8955010e0be443f8e69006a389c422801503e60cb41b386ef116e00d4713801721d6005480381f30c761e043768b3110c6212c0158749118a10c46ac8868916f23c4425802b0e8e180c30083130f9602b47fb8868908b1bbc00a88f110fe39a401a8e27002e43ac431884b00561dfc0b48eb1108a222c19681f3180e12143a386010faa0c4c3e58881015a3fdc29488a18afa169a445c01512aa021c17c484590fe39a401a8e27002e43ac75883bf0dde214400a88f1109600ac4aa8087248607c41e5863711da18048d990d90f963a1c541921b0186385473b852b0b0a00fc22646ef802a23c443f8e69006a389c00b90eb10c6212c0158955010e1bbc743833320d2224c1b3888b11421e040b4884503e20f2c14388ed042a43640e28a830fc216145cb4845908a1fb41e781f30909228600b90eb002a23c437788931116218c0158955010e1bac37687ed079a0be617c88ec912721fc7348e8720d200d47138333002a218c01588731b8201347408af70f051bbe00b90eb002a218c01586ef002e43ac01a8e27002a218c01583bf23663d140f983cb079a12143f6488b802e43ac00a886300561bbe3c1878515721bb43f685a510d1121659886eb09aa18f217cc3d70641005e00a887f1cd2005c44685f705f212143a488a11d0e1df401a8e27109600ac4aa88931f422a8c57a86ef164623b2377c5f7065a07cc60382d305a222dc58e84d70856222c3774893802a005c44685f712820be42428749006a389c7428863109600ac0e088f10ae63fdc91e852708821844523876885f3005400b888d0bee50dc00a80ee802f005417c88d901de00544788941006a005c79485690a4e10dc17c88d91d0e228454888970d5a223c315849900de0782447c6ad1d69005e4478c8d002a0be446c80351c4e1e7c7bf803b2862005a447c01505f22364478888f11da25044aa8015010e03bc47a943d1d0e3ca41a38da71505223e00a887305f2236416787490f4217fc5c188970d5a2a541da824e85f321fc73480351c4e0054478894110c6212c0158955010e15cc7fb8ff90ec6149c09d8269095a29444498873111e0be47a281f31a9e0dac1e1907b09a2157a449c01511e2250401a8e271ff23fdc09d85730ec609a442588630a4e12b469d88871756218440287e110a218240158367191a058c21688c5089a2a4434f93fd0929223e00a887312aa30fc5918e868bb30f8c78f42f986460cb4a1e88ec8077223c1d5403597fa00542ec889310e62ac4446803b1e5200d487580ef090a0be44908f4497fb005401d8f29006a3e8c875489380763ca401a90eb002a0be47a283c5202d176643f8e69002a3a1c2ec832905f223b22ecce87002a176443442f980763ca401a90eb002a41e417c45d980763ca401a90eb002a00ac2cd8ad30f020efc14a82f91e8a0b1c7f78c4f10e61764541835d112623641d18f651f7d224e2cd856d1a6e1cae70685cf0b8d176600a8fcc84a715b49024035806a)))) (q (q (ReplayFast.packedGroup 6 0x1ec4359474f953e004c3a78bb5a0e6023254fd43b0d5a188c98c92fd227621cc75948ed8c924d5c9aa835923f51eb64b889fd0edf369c4d14705938e27144b28da7132d186686e870485ef0bdc3b789c50c3223b44f68d5f13351dbe54f87ad07ae1dbc7ae4a9f953e21cc17b88ed13da26c49e189c4953f0bdc54f8d1513612a7e17b88ed13d91e2e27f8ab726251cb6962923285ef452c396861905ee2a7c326864f28c61e2c55b82c717ee3d644cc478b98de1cb630c82f728d1186654f87ad26ed178e2f18c1085ef0d2454f87ad0e5a1dcc3b882f70a73162c53b42f78f5a2a7c1a4872d0ee22a5c6ed93491b5229ac25d82f7063614dc0748539002a2f042788723084d0bde4768a9f0c9a1eb46ed86190c9e0d2417b938b0e5a1dc42b383bf176a1b343c58f4f0a4e28ec22388a113b2369c4cc472d8d7a1cb453b8633085151ce15e8c7c976b1eb43b987711b520fec5da4ca5994a005284fc17d213d4dde1aa83b326ee1dca7dfcfbf13d10bde876937705ee2e028bed17d13ed51a647689a1271a26dca348619143551a64768a9f0c9e262419281f3061e0efc1e293631395518e4ca897d1362258c97989aea5cf2de44d94bd9940a26144b589c717b226ca5bcc9fb130a26744b58a8513d1041e4cb89c5139625fc08389c2953f1eb49738ac5153e2de2533c09501261c22034ca6700d24f3c1fa48ab92fe0b244bd406980d216cc4554a9fa5ce2a7c47686a70ace19f43d687550ea62a4c2a6834919a210049b18ab728c651a44cd5463a8c65196a3289a0a8c7363c5cb946312dd51c64fe946f98fe261254fccd10c322a7aa35c3e7084951a64f68c2113052a7e97386a711da2a4c3d687550d7e2b140a68b251f2e19f454f946906c24e2ca358f4f2696166c4ce946d98422612a35c425077e4c4c9c6878b258e2c441638717136151a63d68ad6953f1eb454f54638c2a518c8f0546793aa0b244d54d7b9af626aaa31d46328cb331c4d15463972e331c4b85461878a44b2973c7ad0ee21dcc53b87ad0eaa2dee20692e691db1adc32087ad11d921a63d28b7a90bb0ea47fe8385028621a2268c9991e72266a24fc4d1047620a442e80850b4a127a5e1ce6b00da05345e1545f83361efc214534981264d22364c4c304f61aac35d86c895db0c6c576816f21d5516e1f1831928b651766b98204a8b716b491d5459a79e5142a2bc2771725515615e83e5084d42c65c48ac481c7038c4bd833512be3544858897f025a4e0e1f18e7ea16325ec19a895f1aa20c8c2ab50ad8ece157c1c48117070542ae4c586871311042e2618f972155038e4bd833512be354419180e30f7e042c6da426b883e39bc135837e9cdf4e0c16240e392be066c4bd80e30216109c2118275215a0c64085c3e307ae264c27e897e81c7257c0cd80e3021630466088b928217257c0cd80e30ace25ec4c8810b08460f5c61f897e8217257c0cd8c150216005428a80e31f2e39bc1df83e307f6264c632911c821732944af40e383363054a2a801507c2038c21190b10aa22c0c085814f01ad42c60cd8e59216151560cd85150a8e17d2608c3b51821514e3bd83fb23b9305615e8c14a8a316cc5b7544f87c631347a887930b620a7400a544d83361ed41a983b308522e241608ac51726511aa25c19b0aa217d2a24c6030e9206ac31d48a1914225a29cec5c7273a170aa23c3b3288b1edc3bd54378eea11543b950a587764292a02c7b1076632bca1b8a7c9db324f44a28c9999320052359c6b31db10bde17b9404a88719245f4537787662b14396937705f936a63b88da90ee54f7606993dca8832e4c46453dd86820bf2009c8630d5a35a454a801302a64f722d9c5b10b6550f651a8540a8771ec45714da18d4a3682a1cc42308520a6c162543782a245ba76cc6ad152a1dc40a9807104f23b62359c6b30ee250c65359423897e223a2d9c5b30029434e1a590d2a7e71ef409653d99a7e1d8a9ddc24d0c464e140f78ff081a303f407f80ad01a14ebe37986f50029226606486950a56032419a88990c22316c17a813f1ebd132e36c84cb0e1d4e1633a84e90cf112de33a867b096e12629b2cb8d073a0d54445534b8f7637644b68cd1130e35b44ed899f25e627aa98fc17f00294c1e1a28b18a5ab0d8476252a186c22afa94dc56914094a5e1af8cca974740a434a8ba29a4f35a469388e4a45b0d7c665922d156226744d293f7133148b66e0938f244b4814904d2091806470a904c77d0b363d3ca1189fea40b27844f28ee313b947fe4ff942313f547ee665804aa38727848d9cbf51429429665987729b83163c1af83a317ee1ec433e84c3214a16441ee814d08520b0c6e08a0513f227fc36b8ccb17aa27626e0c58f020a2fdc33e8dc10b1e1ec41af8ccb13b62afc667871716f937062c781050f622fdc26183a3214a0f741af91b30b36332c6e08ccf1e9d46ce082858f0f622fdc26183a3214a0efc1ee835f0f0a332c6e08ccf14351e1e2cd8786a1570e04855814700e1466e16393649deb168477a515193ee27ac4f491f918c145061a18fd303ba057c29a8b38a1f315343a890730a6a057a879d0ad084d43ae93f819c9fff3fdc2939067018e02fc7ff50919f1e1d943b38f9d0d3a424286cc24d07091bb637683c70f0541f64da8c4f139141e63df929aa02f0f9c1f28014995b) (q (ReplayFast.packedGroup 6 0x6f497393550f6e511c85f867d137647f49a55355a44a26945b480bb141627c4294856913fd4d2e30a8a14a623166c8ce52e793e248944d28b690ace298a912c2c9058e273c4dd88a3022e48243db87a1141628a4912856713fe4b8e2cd855ea44b0b244e782c7137648243d08a2907ae3f3c1d18779244a48ce66a808ca44b19f411a917126fd48261eb83a3193a45643b951fd87661b0457281dd0332310c21483df04e546de1d98b350ee60544572827b1482130c5928590a17f0b3c16389cf134a0e8c5b48b350ee642fc17d519186320a64a2851598986108c210814d04ee01c288acdcf09861dca3c4c3cb1a0a1e22847c0d321d9377e14d82728073153495092d5211e00e41b08ddf1bb244543248b03248944564ff89f1144e15cc8e14ddf937628a44ff89f1144e15cc6ef89cf078a462c7be8ad31415377e8ac89bb134a0d8401c8f311416377c4c68b0303e60c9488a80d91a21456651489ff13e2289c2b9803913c23df47398a0b241244d60eb808c80c7166c5ff403993fe0d8401c8c13142900e601c80632233344c4dd4b5d83e60c94756403986c215546428a29134a00e403189bb121a2afc7bd8a271416166c627911b17122d74818839d070a440e7a28126a1c306d41034b5d9ce64642031c3610aaa423c03189a51b024bac0738b7f1b6a057c1ff8b5ca11f0d84642406380c6423c16d855521c118e608d8638a1c30d8455f80e71632390488c508fa0ba377c5054f1d87ba108a719c3b1083d377e6ef92eb13e227fc2b4854d06c6470a6efc9f112e6369c4ff484d9b4e27c212bc84d10aa1fbc649805d04ae16747554b739c6628420f2d37b03ca01bc98743ad87da4f443c984ef21c61c0c1518f33070e0eb409343ab8f5e0eaa3a7ca911345079e1528208837703ac8a58e6d09be16ec7b7808d0376079c997874f14eb28a45178c3714351d3e2dd8f6f244906ee0758e6d020e0d84762914b09be16ec7b7854d011a2c0c32c911501ca14c49198209002a06ec89e9103233a166ca0989d9195627f20ddc24d037514c62dd812d225e4b844e193f7138d137e08380eb0a9a02346ec914b06c239b43de87bb1d8a46144cf81e7160604b4845911513920394919824d002a08240ddc1bb0c3a4e12083c0eb011a0d3c0838b5b160509062d68790820f15341a793ea81d703ac08389eb133e25b4064808d09be079c12044df81d6041c29889eb133e25b4064812d1392137c7b7852889bf25b44ed89eb130e4bcc50393630e9e0f5c845424193d628ec29541078a6229d44fb810709be090253dc2af276e37ca53ac531020e09040758a751f7e45842b38f6f271e1ec44e28caf1e3929d62988107048203ac53a89ff12d627645cb85671ede1ec465787750ee227f453b86d10d82423a53ac531020e09042cd85690e6a369c6eb47359b4e259a120c9a5133a266c4cc8a9f1355079e32490e0820f03ac298808d19a2041c4ce899f1356166c5d68be12666268a083c53101d6041c52687bb0c8229d40de84ed19a20bdc7b7808d03ce1cd41208b9712d625942cd8be1266625c239ac9c523ea2f3c4f786a5277513b650884e593ee137e5028da712f109064b6898723fa26d20f3ccd10259041e120853519a203ac298810706922c645d6812d02db27144b289c312fe4bcc4e5410781d60bdc7b784df19a24b9c07582f726be3dbc0b6810725c625fc73d898682db334497380eb0a6202340f3816d2715090666887bb01d60bdc7b78531011a2a5c3a987570c820c8c9c592e709ca041c120816d8b364e2c999816d0f0113967b784df933626645fa89a0820f4d7c3b3838f020e2592120c7bb0ea619040f3d34b140d05b69c592c50dc24b0ca31898b150a25c2075c08d0a8a2b7c3de8e410eae0d7c0b682f70c8203ac23284df0b5e00549198ab709ca079c037849904824c4a272cab7002a023469884b72625137e17b87bd15be15142a08ddf02de1cd42f9851b0e7250b45b940eb812a16ac28a80eb0a8217cc2f584ed083206642ca84c30e8105b62a287bd0eae0d7c56f816d11ea19620b6c5450f7a137c3ab835f15be3904298816c89bf02540ca85af1cd505b632c80eb236e1504272846509be45642f985eb081e06640b6856714f616541c084c30c564bec89a9136a36f196404685970b56005491991b7096e34c40de91fb226e455c2b9861d0aba122c97d529b92e626942f089cea36f2adc8e98a91236d432e87a840f285a432a919c24707b23d561c38f5506fd43769c08978a11f4c444fd4c718b6a31c277ecefd12ed1eb63d68a08a11726d48118a089eb325cc6558970896f023484784b69d671bec37e80148edf281c504867f141514c67ae8eb30f4a02347ac908b0a6216dc2da8c85002a0d7c49c83e5264a1e4c69881bd23f643744f7876f12e147ee4b589e9133a26cc8fe8984a1bb43744d28999152232ac55b8a831351437686e89b1058e290a86ec56920464aea845c7a51d661e541f383e5002a24f49b88f5d1eb22adc84544d1934a13444d047ad8f5a27ba845ca430e9217fc3d64f5d8f4a02347a88e630a8a16b48458ddf28793d6675987a5133e26d41638f5915ee24e46cf4f598f4a1e549b89017139224f46e44eb38f4a2a5c29892ca9bb74a6c4fb4da99412267c81189b497832a444b84a9f8ad24fda3a7d43b0e9e) (ReplayFast.packedGroup 6 0x2e5c4cb4cc9860a27242b4859b116a24cc47b919305ee274c6408b9728212a36762878ba39e1e2c4e985490f4a2c1c6648aff15191e2e8e7878b0862272417b94290e0a15562aa92a0a39f272c4e191cf23de273a3c5c4ff0f1547be4e287170cfe10c44e651cf9396271c4e282f713a615cc8c6cbf513853b161b0854d157e274c8f7911a9cab0d8472a86411d8939564e78e551cda275272acc5f138d18c63a3863106251e2e3cf82f90f1528d60cd8347084d1e2e47a878b139e1e7ca2885b3231a425c3c889cb012a273451a84e31caa150c4e18f391389395665b8e548f171e7c3c5518d8f3e16cc80b87970f161c0a8bfd2411ac1430634a81c71c0d425616187a907c62c8c82a8b4502de430282ac3e3068a108235fc2c30a3a194466187450d4e1adc35f8ac5164a41e40cc84ef02e6109415480348f1723d403483b90f1541262c394269eb33e3c8e74f5799b6273a793c5a12012171a783c5a1209118163028ff69dfb0b3406182f09d1b1b3c8254e338f56512a234c4690a4d38063cd87929a1f283c2818a269747016c5d14ced8b7648b2265c5f70995291e00e8a468ddf0bdc3774c098e9601323b5c57d0ed505de0bc81768dc717fc3714acf9eb225b2518c96912d63fe44bb491d930a15cc4c142af855e2b3a466c4630a9615021eacd0d27090abe04680e9055e0fb449681b91eae2d8a157c2af011a039c839860907aa25944cb89c5019214a44e289c70ae615a44e988f513910f5607480e70a7a0364046819f07c61e6418c904522fe1b3437d81e907aa2b9c4d143d5919a0f52486ca91143923361648a91121e27f44f7898b119639f479380c9172e3bfc85a85711af10f564b08dc312e10abe29a808d01ce41cc157853d01d225d44f989a707aa27440648c4d07c628ac8228e8d0662263a1eac30507da24747aa42af921a041a0aac51108c611fa0a5c6a50d5a3db45138a0312ae246c686812b0d5e19f430489f5119a283c7b7852722821df40a583bf02aa1b6c36c8a310b2e300c2e3939902b6211c1ea8a33059e343c73e844c82ab149c4ab891b11ae1824387871109f60a1c0aa85c702b6173c7648f07056226420aac711050e1c3c27d8bd50b3a112c3f68d0f10b64c6c300909482971ab43528a2713ea283c7b7858f1406246c46b8d0d02561abc33e81550306052c0cb85c712ee3bf42cb859d1e0e26a44c88ced0e220ac470041558d5a280c5158a0f0a5202ec3528a271236235c686812b0d5e19f46048b971e0e26a44c8890902aa045c719871105620abc700859d273938ce35789090d5a280c67685970abd33b63668a310f2210149744c098a5202ec513891b025619f44bb8c0913ca300c2818bd509b216749804c098a962f444df8c0913522edc16380d922c633b44c84c0992120d4c97448cd8d5a1a947b68a2b1a1a46343d58e2b0d4a1ab496d8a2f1a1a06644fa8a271406255c48d88d7025619f41df88cd12ee2bbc2d285a30e1e1c441568ef71466302452882b104be09844c88e3313520cd482a4e3386a238ca783cb970a5226a405d915a981315c42528526919b0efc35286ad25b628bc68681990b7627d45138a0312ae246c46b812b0cfa151c60489e515de165c2d285a30e1e1c4427982ad1dee17b47838f9704be0984466841f06a64e7a604c6ad145e0efc68681990d4a1abc6049179214740f49194c098a8e30240738c312146011c89b518d8332289c8c68a2f25b638ac1df867d15de165c387871109e60ab49d585f0a31b398c49e92aaa19716cc95a4fb78f5625164a294509edb114c3248fb70d5a4d5c7b690cb23191d4e3a98978a31b26a450189f5141e369c4bb5141a8264ffa865c67d0d5a489c7b6c4531cdf192456f4e41a6ce27d2660c35f19812ea64ce84fd138d05060a5814121b1114e1c184531751375e01c8972978725ac2a98e4097530e0c7db81068ea7259c4b68751a282375a358c0bb1fed14c635684310cfa27dc502903b145d114e1a48c1287070e0c21886ad0d4a19f47158453140a40ec4fb44539c561e0c36b89f1207627fa1c1c4310d5a3edc35786a5077e1d4c1c186b10a6240f466a84528dff4f6451746b195be0e0e1c18753077e10c47db86b11a1a1abc35686a50cfa1bfc81e8e6f23e205041c046ff877e1bfc5d48531033250e48f88751058a025c5e18597231a464c9af4ba98dfe0e24a16814b1752109c3a88f6d1ede1d9c8c64f6da19617d427085ee97530ab416280970a422ea42a285f4975344bc7b692e087071a943a98b03077e10c47db86b11a1a1abc356867d0072065c1b092d507061bfc9d68423055a053c7b38f6d225d1bfe3de85319ede04b429889c887070d8481e841f28720b1414b874d07061bfc5d447538c8e0efc2188fb70d5a1a9433e8adf0a92304c046812d0ea6104466a9355139121fe57b83f110fd4e063d289390f221e5437d83e710fd4dfe3238bfca24f1e9454b4fb788623eda7f5c1d7250230d489382089f6f3edc3578feb26ef0d545da52279ede1d8a8a0c96d0b3625aa7dbc6ad0d5e1a9433e8355244e3edc3aa87bd1ede45043b1918c9bbf10a46ef8422a6ab4d5489b535f93aa27dc4bc89931dbe26aa9aacbc922ad4d2e1568f6ca5cf2bbc2cf8f3b1de93f4e7e9808ca44b0d4c1d251fd833615442f650bf8e8e48944d283b305f6))) (q (q (ReplayFast.packedGroup 6 0x33e43c283bf0f021b340628af10f7e19f488e851b0bba4994212842726ba0c8c1a28e811a8d068657887bf0cfa1d7c12a923b281606849928015256a0e247fc939e834306843af936726024e2c57882550f7e0ab416190ab151600fc10c81f328b2351a0d0c75f04aa502c9b3930115e21efc6c78b5526aa19f428e866921562a2c61782ad273e3fe42b981a1172e1d249ae821d1a8e07cc1678219013a3f82617d23b0f7e4c9400a8195249e4ad2334c7bf058630ba12ac2550ebe363c67c8b3121564d9c980939f034219a462984d32815314e2d2940a929b1a3c5f08dd31df630aa334cd8f247e2d549aa91dd276e43bc50941a1a73e1d7c0638ff7281503163af8a8b1b1e33e4598923f21564d9c9808af10f7e1d2c5aa93550cfa119c01f865b018a0ab416082bd1a8608640d081f303e2253439d86cd0f021e0c31a816923ba013c87f86691699253613384f30a3614546f98071002a1844095815726d503169b393011b1e1d7c67c8b3115e21efc9aa867d0e8a1cf4723851b0d9a0a0415487810f06301c0b48d4723ba03149ae833d25c1095657887bf0cfa0b0c9ec819503320954617894d271530be28e8c52929b0efc57882c30ebe33e49b38d8f16aa19f4233804b247e1e0c3c28dd30d9a362c4a5911d0a361454a058071002a02242d283d924e6498c9164255a7b206640ca8af105861d7c67c87bf0b76363c5aa9355185e146c28a807124ca005412a935d050248fc59893eb1296284c4a68389072e10849db834523de351a4a6cd8f0ebe33e4598923f16aa502c84880290ebe33e45aa9091079a0f246a39361068a25329f5c68717c2374c615894702d23bec1098d2d8af234b2617caf105861d7c67c87bf26aa19f488e87450d9a19443c0940b2716168c2d28783185e17ac2b38767071210841a283511a8e4d741e5839723b94f6657882c30f7e1d7c9ec8425084e2d141c48323068a4d746a38e8123cb31142f84e81a6ce4c041c482c71f7a1d7c67c85bb16aa4d54578851b207a4d841e28e810ece2914177866304ce04f48f253d9877e2bc4161875f19f21efc6c78b550cfa1e143c186cd1b1644743438515121e252ca05935f0b4a351c9168c0107122b349ae5367a73e4f642cb80ed15e219f43af940b019a14742a892ab19f2134e2b993550f021e1414a855f0aba0584269936723b94f660768af10f7e2dac066d38b0ebe363c5aa940b1ff215cc7fb87490a4e04ec05882e3088e033450989470ff24f4a992c515241d3d9e223932706c24c145818f631ecd0c2e9928c7106154eae3d38ca70b661e42394c1950f7e1ca428d8e68a6cf15e43b381310abd4d864e68687139503161cb80c50ece04e45bb53558d361a345094c2f8ebe502c5e2920d0a8e4e7c98085730a4e111c617520f8f52483a723c73d14aa1c221a7c7bb1c8d087e63f8a1282934e7c3af940b0ae605241a79300843b0f8c19e92e106322e04a2d851b043a087c3a24c2fa73e363c3af940b14261a343478947118e242c3a48fff1fee06ac16a80c70c6e1f4c330880b02c50d3e7be8b9726b905263a58af10a9a052404c8c2e82930d3c5789327029130be3af8db906c24d520a4c54d15e2039c9b08b03185e04440a48c8301ad18162b98604a6ab1d7c6dc8af126aa33e43d18d16a6ab1d7c6a38d8f2156362c6034f8386a624240698f8308453b961688ee4a41b4f6450351dda3ba284c34e936ca3bb1a3c343936a98cf24241fd920c95174d9c9aa90ab275636e41968d4715160c8c891867d17062dfc79781b518ce2dfc5c18f2f036a431407391dd07f60bea8eeca5523ba233432d53d98d0e28229ddc5511cb14ede343869d12963d629d5ca8b1a6a448a9b3d3551516448c855936726b94e7e4f7868713d94e2e4ef868713b94d56545912313224d544d49367866634d46dc535593222a2c89193551a8e0cb48378db8a6bf0f7c1f08014a18b43145c15355951628845c183bf07c6374c67c506f8f76306a545d06f21564c0419b8db922460cc49aa8d4706462a2c9aed35d134141be9aa8d470646448c4c8897706620cdc4d48db915171eec586935f170241bc29a8a8aa6bf01bc88481d512294d569aa8991065625da9aad0ab06564c064b8868712dd4b863df8909084610840cc82c100e14b562d98796a56b0654a3552aba1e24a868b985b29a8b2eac83681cb0c352cc659886eb1a8948b66c29090909f0e544278764a3e340240c651ef86520b1c7f74aa58dd62a9288dc2c706523372762c34728bd39560cd87bf15d5332680b8af70f292486182816d13a20ca41979217132e11644b245258c1e14923c5c34912411c1652e8747180d05b60b6878b0c8e2b7c66489c91caa0d543824e5582da304c3c54cc982da1e2c3238d9b1caa27223c5c16d0f16273c3208adf02da1e2c4e789c7138a0bdc4e98573139239544b290891d891e2e4e1878b13922a367be84de8f171c2c4e289c702da2a7c4ea87a5086227342ff8cab13a61e2c57189550692265c60089ac8f17271465589d3138e2a7c4ea87a502da39543858f2512aa1c120b6c9c70f1605b44e489c50ad233244d689cb069246342a48abf1f564de20b6ccc9135a2a343c5834925be15147be8abf132e274c0b68d2b223533264e3878b13aa2a344e589c512ca33247be83050bee473e55b87489d8b) (ReplayFast.packedGroup 6 0x4b444a08bb51355250616d80ea911b1a0c69f8a2f13ee25e429780bb019226ac44687668d071a0c2dd8a8c8f17065473446838d063df44d546838d06193455084ff1a011a0e2a789411b361e2c4d589791382264c57c8b611a021ee434189f7150a286a680ca2f05b635548824b6185ee00ec5504af995f228bc17b84ff15412be60b6899305b64fcc3418a1b18423dc433e8a2916c23e0457c43eb8cea19e4274849887d30dfc1f583e9002933fe4d48cff14bd2a8655089f69853336c5024ad98f620d541d98421085205c4614819c9543288c6808d071fb61ec456c8aa123a53f6e5088a29206e28ba683ca231a02341c50d8a290cfe28443808a2f1ffe3f6c4e091d31b4621cc0b64fff9a0e194c9904fdb943617e4514867f171e279c68489ab06861ec42aa8aec9a13264c6108a1a9a0f2844323913d1bb6341c4d587b11a11341e323913d144621cc0b68da31382192487c88b69a033df477091d29197288c51486811a0e1d8a3d9cfdb0d9a1ecc4658fff16f9232e7ed86cf1fb61ecc7ae8d0111961b3443490a124c61d9a680c6cf1a0142ae405811f0ac542861aa901a97a70ac434c8bd2a12327fc36889fc85ff0bfc30b48cba2e2232a377c79b1eba1bbca2194289197232c3668a791fff380464383e515ed2e162b491c295db2bb47da83e121d5232e7ff8fdb16fa424436686cf0db61b643d9890f1196252c4fe8f5d10d22e14680816d18063e7c2ce8c92a1231b3c4ef4fdba2e23f6c4dd86cd22e228a4434816d1b4628727ffc6470ca645c48918fff142a28a44c68c211e0e26927edca290d9a0f8c7ed4fff96fa45c43678a231eba2e143238a1319b627f2783c54922cd2df651386cf144129e63d98a288ea7336451e93f480771ebc01d4751871e42123a6c9b5142238bc51e44c98ea62df47f585450a9a1524264874d0ea225e23a6c5490a8a3fac5be84c90e9a28a43b3876304d229e23a6c5490a8a3fac5be84c916a610dc2818c5f25a217343b3876303060d241c4867d0c56188c3a68dde899327844f38b531722336c2644b538a4e454253ccf070b36300c48988cf16a51d4e7f5854d0a8a15243a98b7d130a27fc4ec85031be615142a4875f23fe10dc0838feb21f24cea264c59b0aba31846019399085a13242268a7909292df62a481070a8a282c7ff869116fa15341a18bb49fff1d8c7f5c54512a122361c4888c84eb0f8c1a3819b146a108c13a82c51f824a7a7dac3b31ecf377c17d4f13819e002c98a44f58b3215ac27a85c287e316cc1f880149a6327fc6eb8da713490f5604681d7049a3fac69883d50e0d35de2a28d769dbf1b6c98b4e81936615cc4d84e53876a51026dec2a922d50fbe3c9879107de16ca6a3cfb521424a7c00a46b380261aca5aac99913ae17844b34af193de25c44d18edf131521fe2b98ffe8e1325ac06489e88617507c384429388c6121a12ac63b052618d210ec7a323b631c443f41498ebe02046dc8149273e0d54a0581a18ae64c2a0a4c75f010236e40a48cf9019a2bc20a4d39f0ebe02046dc940b0ae6061c578877d029248340d0864d27162fd48ef41a18ebe02046dc940b030e2bc43dd867d0f021b3439d84f318c105269ae875f010236e45789367029241746954149a1561d7c0408db902924e7c57887bb0cfa4c0402492f32716193428e8b610a9e2be439d8d4d0e11061e578875f010236e42cb818719f24e7ca05859b0ae648340a48af91efa4e2c9ae8d2b1ece42ac9799300830f1d7c57880811b7203363dd830a8103020410e80cd273d031639d87410586196a040cd8f043a1d7c062920d271648fc5aa80810d0e061c0d08cf904aa32049db8d011e0d09563af80c5241a068467c859b28150686062821d271648343af80810d0e061c34e935515e21ea4a0581a10b2e16749b893611de209549b686f70f2e0efc1f18d4718a70cbc27bc1f91a9d0686062920d043a34043b3838915e21ea43a5867d0b8e170c0c184f303424dc4931825527de1bdc32d873a830f48346c7845f09ee18d426c8d010b8502066c7821d0ebe0314906938b247e2d54509868f281615b43b38c53030e02042cc8dbc98a7284c10e875f018a48349c58c5319f2502c2b6876707122bc43d490ef0dca42ac6a382c320a9061e509821d0ebe0314906938b281615b43b3868f1b1e48fc5aa8e53030e171a729c75f018a483410e938b18a633e49aa940b15e21ea42cb859d26e24774778936098a7284c34789471b1e2d549aa8aa51b162f3c6158be11ba62f14148845d1df606c47789270985f0d14269cb5b0119087610e875f19f203149068d8f16aa4d5491f8c3309a6284c4a3868f17c22f3c6e98c2b0b420a4477d8ef119d22d32269c0c5241a1d7c10e8cf91866119c5aa935515e21c2c343869d1296134c8048f590b0604dc3b344d39f3a30cc26985a11eb2324c2c1886d2499134e6408f130b95087633e8af10f52134c10e937126c20314906875f281615b461f935d04aa1bdc9078797273e1004985425595e21ea412a44d395e208743d4851304ab405c3ca421d818a48343af940b0ada2bc43d48597034213cc270901715ee0af43b383891ca610920d0caf10cfa45cc57b40c595e219f40d080c50a3a4a843af81a10b2e33e4a0584d3273d03160d08af1271616b406282c30342165c9c5875f0b5a)) (q (ReplayFast.packedGroup 6 0x12bc7498d331ab20b2483492291a7620143f7881b0daa2b7c1778333039e002c0d191ac95bf41a47d382c901861d24090816115bd2cfe1c782210ece3e9c2578e931a6635641648c8f05e60cd400e813d0fa634ec3f0880b0ff620a478980c30e922b7c054891f201902a61e383c901524ef256fd21d167e2b7c0544c97871e1d44110870b0ece3e9c2578e931a6635641648ff90af2325c4fb88bb0fa634ec3fd88290ab63d4464782f3066a3c4a7a8c38f0ece15e47d38f0f895e3564164847c96bf27fc7fc89f08dab0e3c164837723020a34787447d8c1a1d2217cc5ad0f564e5c23e42219c8a0be4110847d8f5624f47a8801484430e3c11083eb0ecd0be672287ab05f10886110838f1a6627fc48988cf071e3e9c7ed8766844339146ac838f05921c2c7d387670cfa12bc23e865f0d1e05247c0822115320bbc5ef93d300ba22245af86d512063fe447f46d585923f6c4f480c30da92d7e34784af16bd08863d382db06460ccc07182c30c8a4c9439e86f9002a0f9c1104fdb895e35641c782c90c0e1d227c0c38f0ece1d4464b4f63a8aa16ca73dc7a728b128de5488dea8c0f181c3478e7a912f108487a93ac8e43245c4698a3688fb0b2423e93131c8a1e9c378824088fb39143d38751071e0b6c23e81bd191e3d8c3d38a1f0e420cd40cd89708e430b6c50f833306520cd407189b912e20f8c575447d9c8a1e9c39083e707ca00542d993250a2a1bdc203873b0be217cc23e862a8e4339143d3875f1f0248ec8d487970dee225c31586250f4e0654a1587230e424ad4a1685f09f0316b47224f638de219d44828f2f8c8a409231cc75111a6245c6ac921d167e08e408c86389cf7371c3338d7f06f1183613390c30c191d463a8838f1cf628147fc89f69cf70e3c7ae93ec95bf01fc0904751871e0b246af8adf13d227ec72287bd1e6225ac3a88ed713664d444c24e458ebe366e7b78c3e95bf357c1c782db06ce39944f68d9b0c8239ec56f89ea9b371df43af876722ae39bc7b74d599ab224ea6bdc6910e29356661f8573127d18363068e449a0f12b425587689a030af43df819b28be109c7cb90c897a301bc03585949777294425184ad02c614b2470cb7f1e5e36d227dce150a4e480c7af4483886e3d8a21fc0ab13260ccc51642e393820cb44c942d385c614a2144c4fb0b32170a107d033011906162fb8a29044e284430a8613037a10dc107818509e6140c4f3828905a626ac11383b3087e182447082fb06a2120a470c45b05f60d4419e8cd8887f0d4c17d42d392b6247c4fb92930a5106165148185051315bc50241858e1e1c5414480570c2a06f44ad891f0b9a170c0c481851ab625e4042883105663e144d583b306a65074181420f945228b430a81bd0c2628444ad88db123e238402d849d095610fc2528df12732173438a8d5b02ba0a242e787ed010a20c41598f8503820cdc10789ab0f9644244e082d3151b036c18948e18c2618544ad891f11c227dc5dd889e91c3089c4d583b30c2a06f447081c72086264a470c61313ee11044d583b30c2a06f44ad88db0fc21d2446d891f118a0bec19e89c0844f28a451782270d221bfa113c227145e1bfc51486990d2e28444ad88db123e27dc69f88e1140a2a347fb859d0a4e04ec3f08a5110a23b7c68048e1942228a451686ff13ee34fc51782270d321a5c4ad88db0b86171c386818311c226ac5e88979266e1f8442885271a03119c957931a97a31bfc1138d3f143619f43e0845906a629ec21b862b1bbe0e245464a7b8a4e27da470ca1113ee236c4ad8b9712f241a429480bb0b8e23840c18d6b0a962f440ad8bb71381089e50889e71452140c3e086ff145e089c21b84750d321a5c4ad88db151a1d8460185cd02ba04dc3e98813031603d429789f6844f28bc34c86970cfa34fc5088a2d13ce140c50d8a2f12b6236c60185cd030605743b38389026e1f4c409818b13ee256c46d891f0c4618ac0de8227132600fc6a1847309aa29ea113c2271e4133fe2fe8c2985aa1d225b0c4370a452be63e987e110161f2c2168162951b34fc3b38a2e929b04dc09d80fe92831a344a6427984f2053c038488d9dc6280a429cf7d06aa02942aa932f230a3dbc98591408aab0ecc3d894050a634294a1b40a590a60294298888d18260d242aa488d814a04443de8f6f0a6202ac6098349111a267467f899e911b45c43c086832116166c5c889fc8d0727fc2cd8a0a8aab26a49a28a208a63214c0f7c6471eda07ba1f5c9fd0ae627ba1c1c51708a212220f7c6250c46241422883ea8223191c56b409ba6321ab497d862303de114404b809b07d502ae08883830c8e155455080ab0f6223c2055c68302220e0c4fb86470a62188c69f80aa8a630e0c2aa8531154115566b681108707286c1c189ab13ee1a0c088888d145e28446ed85551af522365088a0519b628a499384ec870704442a488b7145e35b45148a1b0d0630a4508411193ee1a0c1c1888d12822c0c5468d3f06c2153457c941d006e04425a9c861092a41ea57cd41d21650f566ec87bb244a01b41ea4a8d8706376453ac7bb0375250650d8683111a34fc5fa89e6911b452c1c1c9e70d0628444fb838305ee1ec45508ddb0d6635621c1c6831c4e22343418d3f145e279c4bc8b5314ea10dc550899313820cac01f838303e6424a446c349111a) (ReplayFast.packedGroup 6 0x255c17b894f0fea256c36b88968feb11f44ab87b1127624fc3fa893700e601d40288077009e014c106809f01463d745418943126615a45fa89470d664db46d1892f16de165c2e247f588fa255c419895b127e1fd44a1809f0146225c3668c870b2e24ec2b485c8912f11f44ab82f710cf3b3c4a7483388fa255c17b88279e7a253a3fac47d12ae153c3fa88b712551fd62a7847d12ae1ebc6aa875706463cda3a8c21903e624ba23ec47d129e028405187130f661b5c218895a88fb1eec04f847d125635b449b8dd9124624ec390c0c916ed199e050809d064a392a23ec7bb160e3df423e466397ae3c340da8205012e0a7c1f446398142028c34087148c0f027404f833701fd156e1918b2c89db03fc49144db8142028c6bd44af9d8e250a251c56d127d11f64a18feb1c3110fe3ee828e86f33bdc15943778eca29fc1c9839119fe468a0f2d0010b8d04ce1a9945e815702ac0f2905d0265079609987bd03ca02ac32492f50265079650d81330bee15140f28a29154227dc4f38133171e13fc3488a2e86770afc0384133867604cc58080aa8677389c5148133142202ac3248a1b140a336c1af8abf145d079604c80aa826715242a689e713ee284405581332876286c6ed8bf48267012c055835f1a7e07943248133199e26ac179d1b12619079651780ab1436079461b8a2883cb0d7c3dd82c30c9e2b2464a8233036a0792099c64926ae13b2054c221009a04cc21f80a91bf627da054c38f0592088402681330ea228b44c992a30152362436a891f003e3564179833b0e920ddc3b4857313ed0dde3038dea8677341c2bb8a7a85e708840268a04826704cc10683788267088436a804d14521d44516838f05920b6c3b38ef102662f7c5088377066a44ac1df8adf12f1097628a90f0819f16bc00a404d8daa048406780a9003e35641c78fa70ece099c257825d009a48741bc81c91bd6199c60f404d8152007c7d3838f0ece12bc6ac80cf024209743a882c9009a11f212ec7510daa28941c7875f05920b6c1b3812b0b0604cc5ef8a0d06ee0c8c3df819b077e46ba090c0cf071e0b2416d876702420bcc2c1906902662f7c12e837701c60efc16187cf0ff627aa179c25d06f1048636a855b094627fa067c0a9003e1b543a88d59071e0b240678a2512e6156c7d3876709460cd47de8cf3183a099c25787d30fc2048443a40cf819e3912090c1211016206452981cf19764f12090cfa7071e1d9c25780a904ce007c36a8d5905920cd467987d31a7621d46f5880b1052070c8d58cbb0241033e3a8838f0592136c0678a8712e9033e3a884db12ea0cec179875f05b60d9c4c780cf137a0c9c31c40cf8f7e0d140674639871e0b243a884db12ea0bbc06489f289b70cec179838f0ebe0d9c3b3825d09b62f7c1bc44db8f7e0b6c1919197019e038a1bcc2c91ab202a400f838f0ece3e9c257847c84bb02a47d38267071e1d9c257801f0daa3564951833317be09746f5433b8b7602a400f86d51ab20e3c164833b1f4e1d9c257826706f24a8c604833317be198c6f5437986f225ac251c0a9003e3d421bcc0a91f4e099c1c78767095e007c6ac82c9066a3ef46798f5110e90cee3a882c912ea0cec4c7864518de285a19dc751015228046ac838f059207241988a1719e63074321833b13c615dc3b484a909460de422f85a30dd6136a1bcc75101520b241c781c9142e28046ac833119e6307419d85770ed21a340e2801f122e06fc73e87cb104e46ac08d87c50c86278c01f8e8f10ce1c8490e828304310cee48b801f1cfa2e1a179c7bf0a2a0bcc3a88917098e0254054801f0daa35641c78fa70ece19f42578267140215e46c38639143e37ac9d781c90e820b0c4c742f3898e02a47d38267071e1d9c257801f1ab21d7c1648a31066a3ef467988ff13d2361c738413d83360194a2f40cf85864d7c2138897032a19a400a804b0575019628a8a550e8629a47cb806481530b246ac86d5071e1d9c7d384af05e600740548609027a033c51b425d9f4e1d441648749009a199c90e40cf85920e3c1798767027a3e9c64782210ea20974748837902c202bc067857326de048440488330fea28b41e2833a8feb0b241c787671d22033c9b7857d077e2cfc647875f05b60ccc07187cf14620efc56f89508f9f0b6c19980e306523c3a067c2c9071e0bcc7d3825d06f202bc7488161077e1d9c09e8b3f191e1d7c16d87cf06660ca419a80e3019e1fd44028121154e325c787c9b51caa465a64bc9691ede2b7e16187fb8f7e28d23e7c75113e50cee026833a81530b241c782f30ece04f47d384af003a323c3a88d590e9202a419a80bd122e285c7bc925e81530b243a48fa70292197c1c782f30ece04f4257801d0daa08846ac8adf1216286c6f5825d1d220de405786030c021f343e7880b0ff620a40548ff9019d2b7e1c78767027a3e9c257801d1ab20b247918f1b0fa634ec40587fb10523c4c8d5857315bd2cfe36a838f191e1d44512833512e60ca44dd82c905e61d7c3b380bb1d86471236acd590ea21b5446982210e1627cc91487ef100a41a45168c97071e3e9c164855b1e1e0bcc0618adf0e9202a41bb46d5992e08843858fa70d223a4c1c78d330ece2cfc7c089f70ab63c3c09991810daa068c70188269e1f007c7d3838f1e1e1d9a7c0cb3f003e3e9c348838f0ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20481286cd0de228f44ad455b81ee249c05080a3015224ac38a867d0d22251c3258f42824304842ad8a77076e03dc4938a6b0c5e253c32882c3158a4d02317c0a101461c54767867d0d9a1b3c339894a8ab703dc49380a10146156c4ad87a10ee619f43178715129d18be3d08651058618cc5b890170849156e070892f078a0b3c01a8a3d1a9e18bc3a444ed8cd21afc251c6bd14ed0cfe1ae892882431ed43d08a37129d042e085877281c303dc493834501c224ac01a809d013e04844ab8d5912662c642ab8e66824304842518942824303dc4938345067e255c09080f7124e00d404e809f06363d4c733412181c224ac1eb83e3126604844ad433f91ea0144029807300ea01dc027936b0ab6256c2768943067e038449583d71abe24ca19fc0e1125600d441380f7124e027404f8adf067e248a2adc4ed128603dc49380e112561eac3f985b326e2313449980a912ad13b6763855a89b700d404e809f067f18e407f41cd94d224ea070c0f7124e0cfc27680351246027c04e80f7124e038426d894681c3248c16d8305006a0274039809f009e073449b8a6901fe03f406880ad0fee03820e6c923006a027404f846701fe03f4056807300a201dc07b892701b20b6c18288df113a038456187ff100607a43fe8e35106e2c74230800f0856073430b4a87970229ee0e8808c94d302740518751888e11d226dd035201500d601a894f09b6255c3a887a1146f3cf44ad4a3183ba199a26dc4db095d1d4626d89430ea20ecc4958329094624ba3a8c035129e0284051877303b319f438a403589b6250c01a892b065224bc0ec855b92ae128e6be8597189a256c23ec59b127d076601a892b065224bc19a892309b6250c191893b0aae15f461f8932806b136c4a180f7124e00d449f81d90ea2255a0ecc7a9076618cc9f7403581ee249c19184db006a248c197892f03b2255c4a184a309b649520ecc2c321da0ecc3da8f6508520f84863403592b6136c4a180f7124e0b0c1918035125e3b1c4ab86670766423c3da8f6503b22b149af90e50a1e156a01ac4db128611f407b892708b20c8c1828a31121200d428fcec712ad00d616187b51eca10a48a781970322147c01a8ac5219128c626d894308fa0c1407b892705860c8c763895707661ed435e8421085249f48a781910976432401a447d81ee249c22c893700ee01d40398053009e0144558936b08fa24ea2adc7410d9a2f1449f44db864603dc493855b125e0ca4197892b1246066c26d82c30f7e395409983bf1212146c3fa895b10ba219e57e85f090bb130c62887828feb146c3df945507ce16cc00a85f10986483a26dc94f104e256c05080a309b6251c47a89570e2a1a042e2c2f91295136e05080a309b61c544ab867f09fe252a2adc3230ab6248c19a892b0b8a219c2e280f7124e1efca2c885d12b6255c3fa81878f7e0b0c3c18781077e2d149708421032a0e249d78765030e225e3228b268feb1efc07b892728b2256c42e8957058617143c183bf25c2108428d838916561d022e2c0f7124e1fd44a786cd198624dc2e2895b00ee01d40398053009e01445d884370dc2252c65e936b088e24ea42ec7bf0586199c1d981d9179a2e4c0cc8ac5288d1fd607b89270d9a171436b895a8b8b1eac1f187f325a9156e19184ed81ee134c493447d888e2ec2138cc111cb109762cb923881ef11f44a980f7066e248c196892f066624ac1918271041a2dfc5c190c511c20efc0da855b12ae1e143c185970dae12bc4a7854704b903de13887f50dc2252c36680a1013a17142768957043207cc49780f7067a24ac054893307ae20ce61a808c81ef20cc49180a1013a17142768957043207cc49781e91c4a06f404f9011126602a44958319063a036407b80bb1f8920ce050809d0b8a13b44ab821903e624bc0f4834716fe155c49580a912651fd61388783077e028404e821903e624bc0f490db1246028404e821903e624bc0f4809f01fa036419045c5904e09c2276c5c512560ecc050809d043207cc4978e25037a027c17d8301068202ec27646678766441a2e2c20d05b638949d28667037a24bc3da82710b8a181e4a1893f0b3646922e2c47d12a6171449186070c73032449d45c58d6e09c43be854701ce17147088bb08b8b1adc28e864316b236dc98c92ee84e3256c138894f0c72255c3ce847d12a617141918333066e24ac4918b350766426c3b945c58c72255c4ad893b127e1fd44a185690142027404f80a3043217140f98597189a24ba3fac63912ae09c44a7895b0f3a01cc03a805100ee013c029847d12a6083404e83b900d223d4495892f1aa24dac0f98eac8f3f0cf4a2d8b6f0b66066c60a463992b611f44a9863912561e7c1968337125e3ddc491479f8c7224ac4ad80a1013a08640f481f320a224ba31cc271129e256c23e89530142027419980a90cce0864499892f03d20fb419087a9213e4dc2138c27112ae24fc4ad863912861d462b68e188c731c2c23e8953041a1eac31c832d066e24bc13a89228c73028404e863912963edc3a8427180a2014c039807500ee013c4ad88330fea1e7c6e783b309fe2e4c2c5877326da09ec138910910ba24bc6d18932906724ac23e895306661fd471281c911ea251a3fac95b0142028c4a187a10fea24ac38986670d9a2ecc49747f59b9e159c70c447d88fa) (q (ReplayFast.packedGroup 6 0x3fdc29489871322159ca234317930636944c24223806607361a980f7a26a0bea019c459076626441c4891d0ecd00c60cd93ba805f48ec00a40078f561e7c13a4005800e00140188033247e17fc2fb890f12163db431e86cd01ee247c36b89130c82368439e87550446422401740f78f261e4488f8af6805f044431186252276241433b402d98360d0c5c04007922e0014003891f005a00ba053cb6f00fb4f3c57b402d805a243c2ff923e805b1bc4016402f800e247c4898005006200bc0198c2d0c7618f448787470d9a3b643c988f3077e0c5a016c93d202e1e4a004c39d26e242a457b4007800e03dc4894007801223cc0188033005a0ca419688ef000e23aa016c07d005a23aa03ec03300622c74485800911e600bc688804d11dd002600480e700fa02340e688eb160600b4191831b077e3c2c4838ad3120501f600480e7011a0734475802d00fa0c8c18e88cd011a00c45e784e709de243c53980a6839b0d2c5ad407d801200b4191935f1b6901e62d781928013239c00488eb066e00b60028031005a00cc10c80f70c7e2c7431e82ad1226243c48586cd0d4a1cf43a0864311f613cc239400991ce00244778335005a00bc07d80c911fd0026018803301ee244c003c04d09b5001600380050f560732002c035000e0014018802f112a00cc48380f7247e18f4616891f0e8e1b3448787a11206246c2b68a5f0ece19f434b86730916158c2ae81310b2e3f84958836b1d29001e018803309b6244c00288ef006200b402688eb00fa001c0de8fd30646085a003c07911f600144778009000d01f601a860912261ed448d87a9123e1efc4838031112a190c47d89030b3615b45e78c810ec61d9c6df82691bd5001e00288ef00f223ec314845122120bec4798323000d01e63d4891f006200b401984710c7e10dc75b890e809b0d4455680118c8a07741d88a588013242435c8626800f00c40178e89247d001601a804d123e240c3d0891b0f56241c2b687a9122601f4004800700f2001444a822114be094c6928d370d2e00443e990aa809b00c401980f712261efc3da89071236013447b863f121e0234999859b1205136e58e890a839b247c07bc0310066472a070c0350b46169481d8ff904d215cc51980f720d2038207bc035100e2eea070c03504d2149c29484ad027629447ea80e10b4a168c51940e18abe028e1b587848143151c65b409f87ca45da040c9c513a63fe44e3407780ee1a9c3da8a8905ee285c3b88a9511e229dc32284b5284501de35387b50ee60bdc1d189d10f6a1a9c5448d5f134d01d6328902480e727fc17b8a0080a71a4450340518b0a3582027c03500363594022403580e601d40288077009e014c01a895301ee249c1af808112b63c943d2936b0eb60732040c03512a601cc03a805100ee013c02980f7124e02044ab86070a8a39bc04c936b1dc6253a040c0f7124e00d44a9835f05ee2afc665894f127624fc2a28937153e250a01ac08103d20144029807300ea01dc027803526da2f3c050894f006a028c4ad805100a601cc03a8077009e027c9b5808103d21ea41ee8c2311a9028e028805300e601d403b804f013e4dac9b685f901c224bc3e88932806b02844a7803500a2014c039807500ee013c04f936b010207a4070892f11aa1b3405189332102353c4ad83bf22e9028e028805300e601d403b804f013e4dac01a808103d2235436680e1251602844a7892f01ee249c05183bf25ba0c3c65482c7074224ac1c28143255912be1d18c2481470144029807300ea01dc027809f26d602040f488d50d9a038494580a30742295a051c08101c24a2c1bf40a180a2014c039807500ee013c04f936b0142028c38a867d0cfe252c76786cd0102038426d447d8f421e4a04fc08101c2027c4a7847d095e252c76786cd09b74a2c33a44af813e253c969808088fb19f404f894f0142028c38a409f813e24ea0eccb9d0ec903fe153820a813f027c07b89270c8a1efc1618b27127e23d44ab8ff71ff202ec1c4915b24b624ac0648922813f250c04f87b50a3d027e4a1851f01ee249c32286b71e56327ca0a409d8a2a0052040c1d9095e250c26d894f013a256c0408cad202d027626d894f095e250c07b892700ee01d40398053009e01443df8081077e374c4a587830d9a4094352847d26d502060408035013a12bc4a180f7124e027c72a82c31246012c07f823106a218e449541d9810224dc0ec8bb089b712bc4a18ecf1e7a1b3c2e2895a83b310dc07b89270142028c046893b088e251c32281d3129e076431544af8146027c2e6893b0ad224fa23ec081039b073449b43f18ca2147464d85b3198619a416186f7002a065495a8f970be104863d393ab194e1bdc1f840818142027c0518081126604844a787130d9a1b5c4ad893f07ba1e4c3cc87a10f56165c4ab89430ada1722090c081126600d407b8927013a027c051833f124604844ab83a30f6a1afc49d894301fe17340648567166a24aa090c121125603dc493833f09b6248a19fc2c3067d048607b892705861944040893300ee01d40398053009e0144558835126d608ac0de8a7f0cfa19a4257408181ee249c04f80a30242255c2ad894f0ca202043df87a91286256c23e85ca810303dc49382c301c224bc03b807500e6014c0278051015224ac1a88ab504564dac0de8a7f0cfa) (ReplayFast.packedGroup 6 0xea47a694368213467c4e841018eaa1d5c2a4865881c3194423f40a3830a286a040c3b30f4214c203cc9b1138a3efc62740338f0200cc9fc8a3d139100ce3c08bc527f228f44e3402f86a600bc13882230336152c22c874b00660e7403c87ab0102159c5e881cd0cae1714365853b1f4a0b1420f83bf07b61e0c00a86cd02aa1fa4339408f82921d8a040c02f04460d4c1388033073a01e43d5819b0a96116404785171f5a17b42cb85ab002a0f64040841f140a28bc69e82972159023e017822306a609c4019839d00f21eac1b3819b08b20e942e2932f010247f4279808f01461e0c96d8ab3000a233c4c689ff142a490c07040a38ab61dfc5d08a14811f0e741a98785077e13849d0837e8103165c2d785ab233a1e1400a824b173d00ce01782230a96028c019845901da04044848081011e073403c87ab0b8a4de42608d1d1b3101e6111819b0a9611641a9834b00f1023e2a585d10bb601e2040c0a3005e088c0cd8a8f011e0404484845906a60204084859723fa2f442704081811e1d9c5af80811bca34f2080c02f0446066c2a580a308b2145c547808f020217b42cb81090ece464c69e4109a326264c50289d51a7a157c167836b22c5040601980a3005e088c0cd8517151e023c3a5854b08b203b42b384bf0ece0e240e68657266a1302047ca2713a63794517402f814600cc22c8467011e00bc1c48909073a12740848609000a3dbc3b38a0311ae27d450789d31b4a0b3c73e87490a4e040430180ad1af104261c48f6f0ece0204081d3c3143104063b3831303e6264204fc19101ca043a017c63f00da023c051803308b20d4c076808d05f60bf40eb81b7013e00bc0c88101024e116c2318385002a13041f28799083a1bf49d8402f836e01bc0368109005e0f9c0728f4502520602017c74b005e195c08190170c3e107a081c54b08c623340818456805f1ea4638802e821306dc0cf806d0212049c1c2874b0a9603b426c84c108b6150408184570cae147c35491528213152c07680e51e8a181c2a0409f811a06dc0cf80ed0e96042404f84b702fe3d14211841f0f821cc4393867509b112de0cf8127070a16e204fcf6f0b6a2bdc2db809f1bbe1e3425b853ba28a444a084c53b011a067c2a580ed0e960644084812708ae0e142dc8af7013e195a2dcc5b909ce13bc33d84d88c7f0d4c04682fb03aa439230fcfc10f31181e22d84c08a3f108c39b841e89c3427403844d9a01e0aac67c86fe898300d40028cd9083a0b3c51e8c4f078a0aac7f784d9001635ba20ec9cb177e25fa155c035000a0b3c51e8c4f078a36647cd8fef09b235bc04280b310521d2465a837b04b619aa080c54b0a82040417e408f8766181c04783b30a9611641a9874b16d20bec08481010556118c4668d4d09c2120430f86568557023c1a98b6902020ecc17d8191032e116428f854b014616e400a8541286e116c205841d21c202340eb81b720320aac3668752811f023c22c83531f6a1db4313867d0a3e0ecc5b482fb01a609ec57290e5098212f40de874b1b1e18fc22d861519b23d3c8ce408f88b2147c1d980a306a61d2c3bc8b6905f6034c2c884bb097e12d433b91cd011e261c5048e2f221d023e0de84590e96473431f845b011a075c66c919d0b36023a31fc54b0c7d19de2a584630c7f11fc89a86568a3f0ecc1a9851e8c5f1ea41a98ad507ba18bc3ee863b8322049a14bc297178d18e601a87671ed23f52317c39d1e3918a61ce82fc8c4f0ecc5c492888c0f1ed45c494368bcb001414a8c810e5517262948fe313d117165028a2f13ee28a48298a1a86eb0dd41bd81311cf1156e1df877f1aae107a051c9b30bca00d42e485c5137e181c3b388b105b6165c2ad855d0abe270405193fa8bcb001401a89b30b9215442e289bf06a6181c3b3838913621d8c0cd88b108b20b6c3138bd10bca43c465b89bb13821a5c6ea8fe102763fda2f2c51d0bca50e2313c005006a181c2e48551033617144df8353116239642f791fd13761eac28b8c37138226dc6ea83a51359181e2e28e81137d17262e2940f0b8a26fc3b3838906a617144df85c9136117161a989b316d202ec4d88da5136a088e2a882228a3f1e84a1b8773032e42c4238403386a600cc19685c5137e2da405d851f136a26c46d289b28b8b00cc19685c513620d4c2e4c9b320ee3fda2e2c033065a0ecc4df851f0712503c3b3451f80660cb44d98033065a26c42e287bf0aa2088c4df851f0ae64dcc019832d0aa2088c4df8ba703991716019832d0aa2088c4df851f13820d4c0cd85c50b2e17244dd8e5918922ffc21145c9806617142cb832d0a3e2bbc4e045c58aa2066c22c83530be62dac28b89091ecd147e019832d0aa2088c4df819b08b20d4c3d5851f0ab632dc2f7851712120d2a2adc7ab06a6066c2d983e508460e244848517188a38ca28fc7ab03363d8c5b544db806a15f42938f951de21d8c3b384ad04d24d62238c42904ee50e2138c551033609c472c434b97a250e203cc19b06a617bc03c944b0b56145c00a890926610c5e3d585ad0bdd09c628e90f11a02033e2d580ce8447066c22c83530f6e09c47da403388b20d4c019808d044626445b482fb171202ec0ea807108b20d2c18b84bd0986261c3db944a8447088c22c898901da00d400289831152261448e8c370c090d2e4c28983062e))) (q (ReplayFast.packedGroup 6 0xbdc2dd81bb0aa90676055855306b20bdc2dd8ba90e961ec40ce45538156280c0dd89fb0f8e154c4d9835903761eec6ec8b7926ca2f622a9c5531406193c4b581bb13f60d644c283490cc635b44ec844725e626744488b808cc7280c05581bb11d1193e05581bb13f615346c08ee30f35154e2a9914b068616ec1128fde8aa726742a989d90a9245322a9c359130a06ec4fd92f3229625aa1acc5530e9601cc4f483590ace06ec4fd835f0f623f7c657865313fa3ce44ec455386b23dbc2a9905d13b1154e1ac8f6f1eba02ac50181bb13f63b8c4ff87b90c9e2fa42338d2a87ab1f6c26c435993d206ec1ac896b0cc60f542a991ff0a9a4c0a331c6630f371eec4ff46638aa6280c1ac896b037627ec348871725d627622a9c7b106b234a44b543d586b225ac2a983d50f5e3dd21eac35912d64c144ff8f5d015606ec44689fa86b30f544ce83590cc6280c3cd8d2f13f11e6e1ea899d0cc6280c3a5807306b2332c4ec879b01561b5c4578bd48f370f544ce8a570b2e198c50182f70f362fa49c086ee94af198c501874b00e60f544ce835919963b32457c67d27c1198e1ea899d06b2198c4ec8653203602ac0dd89fb1dc622ba331c663115f33444ff4663837631dc4fd43d5837627ec06492971bfa27620ddc1bb06be332c45781bb156229d452b41bb94ae1e943dd80a503760d541b080ea837722bc52b87b114061ef44fc87bb13fe1e9405289d9195627f433181bb07aa2ed2331ca570f4a1eec05288af07ae06ec1ce8662915f295c52c88af05e70d54609864926ae012c17948af94ae1ef44fc87a5015629a42cf8a5906aa304c4ec87bb13fe140c0b687b1140622fc4c28d8d115d29a652b87bd13f229641aa8c1313b21ec47b787bb180627fa52cca570f62280c0b687bd1ede30fc4ce4a5782221d2c5008dd926ee03ac50046c587c6313454b8e0115ee14dc153943e833b28040398a8301564d8c1df819d098738ec4fe419da71e2fdc33e8873133a247c4fd8dc128d905ce3d087730eea295c0ce817284ef1dcc6599436833b0f741f181091522287a0b9d0970f4205cc4d387930f2a438c57b829d230505ce3d09159143e130c0b98a1715ca1b0c0a68425033a0d148f6419da04626f20b9c67d0c1232cc362827727aa05cc0ce835d1842263a0b9d0e302e61e5a52bc7a10eea159c3b9867d152a29f450b8147029a295c4d394330bee27cc52c83e3125d29662118c21172e263c1ae897494af1e843ba8a7d028e054454a8a17204e2b542fb892e877705441dd82fc94a3136440f81fa86570cac52e4a4b94ee5112524c35f1e49089617b83430cce1ec456c822515d9291e04a84649473017442a495b82fe2e52443c95b09291a8e1d288870d4528de14287fc94670ecc7d4495b904613824abd14722110fd61f983f48c5b1974316495383d241424a7d2fb0c5515662608a4a8943267480c89c68007000c36b8d5b0f01000e5f1894f156605a425b886b09c21b5c670904b0eca1d8c09f825b094215641a580030925253e36b8711050a2f3a4a5c6d7128f3bdc38840918f6602424a1c097068a4d7c5a141c5838a0e54522494184ca24fe09f861e9277287c4d18329137102460488a1e926f465c17649338f520f8c3cb492f82121d22495cd51131e4b044de492983ae39ca493c53109b1248e2ad880a923f36ac32486b2923b085c10c825f0fa921d62af855d189e21d248dc51f05b1245e50a82f71431244e2238a810c26099c42348c589820b621bbc2ad207a1082002c005118900d601a83768c1b00d4306490f806a37aa27dc005006a13ea485c0351ad5241e002803515f1181600280350c09240e01a894091ff00d46a248b3800a00d445948fb800a00d476f4257800a00d412b48f7800a00d497348f3800a00d45a648ef806a00147ac449f800a00d424f48eb806a2e8a44cc005006a2262473c03520d9237e0028035263922f6002939c915f001401a8ef4914f00d40028b86913f001401a90fe89f300d400284f890ff001401a887e913b001401a8a46912b001401a8f5e90eb00d49fd402b806a00aa423c035234520de01a9228905300d46b14827800a35e23fec0351a351fde01a8dca8fdb00d499e47e9800a49ea3f1c035000a4a4a369c005006a1b4a3f0c035000a4a3a3eec0351fa91f5600290b88a0f00142834213806a001410943c3806a00141e147d3800a00d46bf47cd800a3de23e5c005006a3fd23e2c005006a379a3cfc035000a37523c6c0351fc11dde01a800519e11d6e01a8f9e8eab001401a88ae8ea7001401a889e8e6f00d400288bc88970014225472b806a001445341b1806a06c2393c0351de51bfe01a8efa8d9700d46c846bf806a393233dc0051c6919de00280351c2d19ae01a80051c35195e00280351d1d18fe01a80051b0d187e01a88748c0f001401a8e5c8b9f00142e7443d800a00d421e45db800a3b222e2c0051d1516e600280351add156e00287cc8a7700143e24531800a1f2a28fc0051491138600280351465136600280350fd9130601a8005192512de00280350fa9115e00280350fc5021600280350109107601a87d2874b00d469d405d806a01721b5c0350fc10d2e01a8a5085b300d45d542c5800a00d44234223806a00143bb41cd806a28e20c2c9891dc626320aac12d02d904a600282d8821f) (q (ReplayFast.packedGroup 6 0x5521a6c1010ebe01cc1a680a519ea369c86e434d80e604040558c5f06c627820f7c19d02020d3466581ef00e60d8c39a899886c7040405580730b3615f46018d3083df02ac080857d00721534771836313ba3d3c601419d8202067408080ab0b3607bc2be8ff70a4e02ec21b8629267242243d7836117c21eb2314c0ab0f021b348ce91931eda188c31586750c9224141aa8628823f02bc097811e83df07bc03980ab0202166c3c086cd0afa417c9638bf51b151d6640384e08c73032430241ef82024a5c6b680ab00e6166c3af80a510a633d40f78aef007107be3af857d172e4372080c7591292282c08081ef014a4bdc31c41ef8202292456187590202191c0f78bfd1b512b0e080875925f2252431c8a0a82032b243ac8ac312921d7c8c2865302012b263ac8ac3140e2524329898714161a44610899e958725245058a070d221d643af918521421e944cf8c21269a261a4a4cd6d0eb11ebe3dd8dfe8eb31ebc69a87af0a9a0d843ac8c8514211d66039875914151ebe0398ac3141625244cf8759142200240b6843114124d4c3d78da313692b0e4a4899f21122544a064aad8fd221b24a4c2db155921a643487a506924f448088b1909de25223acc4df0ae61d8c3488a070c720d542b987630d22281c2a689db0eb225442948649130e1c2c6e28eb11daa01cc4a888c320ce149c3b38b91087204ec1b582d90a622184a0d46398c7228443ab8aac95771e940884ab5871241fa31cc63900e51ebe4fc863914221ebc55647578f4a1d5a556c95114ca14a23d7c343055d18e64b6870b1b8a15cc461903b1b0a1e0c34c85291ed215cc06480c70c7e18e23abcdd926ed15162cd8c4e8757259c4b4896f1b2e25b21a7c107069e1ebc2a283ab09a30e8c21f43ab997e19f401d83ab10e60bdc5568757058e13444d14aad937226dc4d789b1152f17e45c74757875600ec9894545820e1ebc2a2875706be0c8c0b68f7d1dc22adc27f88c11eba02ac1e28a9114ba262a3ded11113e108de3a4866d0cde0b54248848d046e246a1a7c1070a9e4534145c54f216e194c3238f5d01560bdc45b84ff05160efc9b1816d078a4d3c4ca89b7184225f217fd2cf14390a2e17b8f5d09fe1ecc3c180aa820f041c1458e4305fe3dbc4fa828b020e2e5c99542ff820e15241458c8313510a2e14582ff2282283a17fc10720ba0a2c083834f1432214c4d482ff06b7344c4df42ffa5be041e14589e505fe041c1ad91c70f790d6e083906f05fd041e083835a85ff27d41a7940712ee0bfc77f89a885ff0d6c1a189f5069e501c50c85f705fd0d6e1ad8545069e28644f28a7593ea3dbc5fa47bd952e289a1adc9bf13ca0d6c4c88a7513522aec3de8a2694eb0b1c53a435b93ea0d3c5569407041a2fe41a7835b16a21d643dd8658955b26fc4bb89e5155a289c3de8ab494eb0d3c6378a188f7b0d7c3ab87bd14e92ad64f2834f14322ab451389f513222a144d48f7b14e92ab64fa834f143202646418991150a26a2549cb0915252a863e68616952713049294a698a0a295e02e8870869f295c320834f14ae1904a018977152626a44fa8f6f172d295e52b89e5144e29a453aca0f051629d254bca0f14eb3dbca098c0294d315147bd8a5714b33cc40754a5785161524457caff19820292012c7bd00490a2e4578549051622bc32684310ca626445138a57137e444451041018f4a0d540804a57915e193432986470f4a0d2408048e9836a0812457c0cd13ca39b44578a190862448c5f248af949222bc4d490a10012459c0b6843121f228846d189be915f25dc7ae8a0f00e622466d389f4911b2b8c09647c7902e13823cdc145051d1d7606180cb12351aa63ca87910dee405a341c3e72531198e36b86828c9f0ccc6ae42578cfe3a32060c6cf19c2412c6f8871104ae03022a9c6d70e0906ee0cd835300e628044f481bb005e27645818359888e151c5de8114837709c40a6cb031e1501ce039843106b226140dd89fb00e6154c3318a03029a267432789fe829b3d740a680808cc7154c4ff81bb13f61a440398f5d0ba71c044fc400986aa1e940044553819a01ce2a989f900e62232192c5f7259101ce331816d0e961aa40398a03071e0b241ac8985037627ec2a989f9064a26cc2e9833117851aa6331835901561c2c5d485531efa27e2331c663071206ec4fd879b14061aa477389fe8d53198c1d0903d0aa627e43de8389112226743e38359130a06ec4fd88af0d5210343ae8ca9064a0af4102901113650c960e482c7064a0bb23aec7bd0e4615143ae46a98d52146c3de8359130a06ec4fd899d039244749d781951882109c1b091fa915f40f435483db07b20fec9d7878a8cc722444ce8359130a06ec4fd8e0b0f8e198c47483d904960dfa331c55313f2198c3dc87c7275e0f6c0ca88af084923a6331855313f21ee43c588af855a22444ce8359130a22bc4d98325037627ec0e48f728f17447428a851b0f160052457c55313f2198c3dc843f86922c641eb843f2199198e3cd8662912306ec2a989f906b2222e1aa839d171a471c44547c78aa627e43e3888d9efa26723e3c9fd037627ec3cd8a0306b23e244c2479b8aa627e41ac8985037627ec3a5807310e600ec4ce864f9e2227f22aac6dd09c1154e4f4819d8aa615540ce414d85ee1ec41aa83b31f6a35a40a694368aab) (ReplayFast.packedGroup 6 0x31fc24284e1102e28e411f8e15036610f2307c4410c1e00143a44acf80e6280456789d9005e0e240de9154959f1a440de88bf20ce1d942238e9d171e0e2413291a101760bac2fe85fb133a211c3aa8303017e0d4c4b54ac9938e2b1e1ee8e62958723d45014a97883a243c41e87630735084618681ad0f0a2ae433b8212834f0b1c064919b0a5203ec10881a694b300b4083495587be1092488c3511d7d224e7938e0d11e5179679385e48dc717fc4dc42378e920b5c11b465984c60d2a2e2d41713650d8637189b1005a26fc17b865906c202942e243618dc626c401689bf0f620bdc1b08963069e3ae44aa8b971329196632c89b1005a26fc1a78eb906c2152445b92ba8cb326dc4d8802d137e0bdc37183610cb23a1ca3146e3936200b44df82f706be50ec7ef89b70ca61b8c4d7871708624d3a371c6530b8b17144d7436186c2345c4d8802d122117164e089b1005a26fc17b89bb069e26d475c93f91805030637180c0831332042e187630ece1714254878c80bf29dc02f84970ce5043e1d49437021e45740a381b711250006006800103112936256890e947328e42bb857311760d2a51cc8bf13d216141a54949977a402a306cb490e1d14964f485870b0a22fc3a4860d0ec9069e2c385850a560bc41778525034e0e54217ce0306d50fae0398a0113d2032429583350a52161c2c288bf085e303c8cd82f512921d1c7408761085610b43af8f6f0c6a338436b83eb1f6e34f2217c073140227a40648529117e14ac3af8f6f147210ac710842f05c20b1c6998e8107d63edc6368a049473032429485870b0a0cd4749836b10a220641a5880f05b223b41778c1d034a147a476c0c9066a14a42c38585210614ac17087490a4a069c22688ed039d252619a80c9181e316c17a82cb0a3e0e5416c48ed96ee3cb485a41718a2a146c3df926512122b340b8819901124fc2457c2c312d60cd438489e90a3a276428a851b0f7e29dc4578a4b0ace179c212935f13660b1c4ec89e91bfa303c4fd81bd0c8a1892457c67d0d4e1adc4fe8a9713f5006e00d801f04350c5e2a3819b062d214e34c85610ec91f4e19b8df88f77066c1a0839d07ae108c3df826a8f5f1b543cf899c8f4725ac4e3832f078a0b3c7f388b28ed31e9c15e871d25a91d5e1f283e7002a0fec7cb920e8e6b0b1c7184731810a20c2324c48d0ae21572314c35d158d153e19e851b0a2a4d7c9704209a2e2153c31482091fe518a610491710d9a1df41d98a7707462c2c25d858b245e31f45b982c31c59153e8b887b50d9a1df4370854f0ef629dc32482c30e8213cc28d89fd16e618a42cd90ce8a9f1b848b882f71cc21ed43be8ac5032e0edc314852d289a4b0c8eb8b0b0666153a324d1710f6a1df435e877b07660e8c585922f1c5a2dcc0cd85471d5118a68b8877d16e61ed431491d715d60efc56989fc8c5345c43be87b5041a18a435e877b07660e8c585807b245d18a693b87b514ee01c43bd867d0d6e4b146c78f851712268a2a7d1710d9a1df40cd85470a9e4b1c3148ea9149619f435b92c51b1e2e3a314c19b22e21ed4370858b1726304453b82c106a60d1c2128b0b1ca226e22a7c51d1cb215368a48b928a5b0b0c92d44c9883e1cc42114209a2e21df435b8ac5258a16345b986e113de1ddc4fe42078f7e1914161937d2049021e2c0808683cf268c064897080733db4296402d80723df40164111802a14542d59206821b243c080c4ad0a4d00e601c8a59005900e6016854f1eba22bc0168e43007205b4016854f0ebe3d74055810120ba13f47ae8cf482032bec4294039805a390c016905d00710336103820903ce0a9c61a403980e615cc047802d1dc21d7c01680cd1eba33d49b98039005a3d7405580730ae61b5c3c183bf0ece0e249194039807225cc50a8a85131903362a78f5d15f6390c429402d805a03347838111021a13244dd80cd005a0404476898d03e610c43d98ae714390406264811102022e1403944c9805a10c4264452d811a09349408675054e0822264c1010afa132461b8a13019a1d5c01644c9a06e04021b1c021003a14b21a1c49502c505566d189de822300b421881010afa023c84480cd805a03341a1802d157604440168431226104461a1802d00e604043d28e6d086204441b18da702a90d8e1a1802d149239b4218821d02da370c578434386860d8c086802d09924e3454884311425132603981010afa336c01c843f972e25ca1b1c343005a04042be821d02da0e3c3b4843102910d0e0168073020215f44d08cdb134a1e8c6488dac831328e422641298fa604a2086c02d224e00b43d2802d021a4c8c6388c98821b0624016854917fa4b2c32c8af70a6e04320c4c02d1cda00b49bf802d086200b45248101149a00b40aa8bfd10d2449c87c816d15e20624655913113020cc45aa4189934a4a6c198898c82ab2b3c4b3402d82aa0674668802d025a0622016c101015605540ce80730b3633443dd83490afa171c0c18c15005a23a45ff8f0c805b05540ce87bb005906260b680730f76509421f4155833a0404055875f0afa055416d834300e6166c1a68ced199605b41b1920518661e141e383c91806171c6ee84c1119e375c50a818905b21a7438b436385e64d421a6c34310a613245818b39161a19649228bb483df2664064896682ab07bc0ce834d1a06)))) (q (q (ReplayFast.packedGroup 6 0x19e1b9812313660f1c2dd87a313b227a40b7896b130a22fc22390670a56468403380bf10da21bc3e6834b171e099c30b413385860d44210412382461b3451e89c7073a0dcc1e389ff0f060efc3df8187130a05c4099819512d60d4c211418786a2061a099c3c713fe048c366878307961e042cb83150f7e16ec09989d90a3a05c40ca927882e34ebc58c4133807e3c041094123862a0f1c4ff87bf06e600440398a0105b616ec45f849715e204cc4b5848306ce048c279851d13b2012c0b88985007e37cc239845b095619f43c591e7030617a42ee91c101f912ae3b18765095604fc3ee82651619048e1b98011078e27fc2dd8af10266120c1b3896b223a19f43b18765024627ec55886a528e12c6663f89fc824704fc16d88bf14fe06f413287dd0732490441c87470bfa17ec402851f0246036c8dd80b8961b09846a14af1871224243b2851b0cfa447224bcb0d078e27fc1618497160627644c282bd05820ab40398a010f7e145428d801500e206547c18af0961b0f1c4ff82bd019e125c4ec82c3130a0ab40398a01240e2bc64b581f30fa5125e1e389ff0586261415e82c10f7e147406785430be606640ca8c7f00e200544fe849708c613c218ac373078e27fc1e6878502ce1e0c36681570022366418a89c703d22bd4578801507b2092c9084af59ba627f24a0cb8f12812bc61b983c713fe0f343c2809702ce00446cc89c7073a0c543c186cd0f7e07cc4c282c324ba1e2c0cc86aa9293356c109449387ae0c7a1e3c373092628142dd8ee3156627ec4a489b3067a2bc41e389c695e30e7455890270f7628ce97690cc9293124c502837315661b5c3c081691dc627ec2dd90591bca271c558898503e61214109449395920be44fe85ff09260dcc17c89fd0d021eac19e83e323222386666842089270be44fe8373117e26cc3408be70d9e1d8c60384a70eca3bb438886e5027e1ff21b9ca0309fe0ecc3db89fd11c2199c4a48493140a373c5448b9313660dcc1a884a5a2222612249ca0309fe27f447a89fb129219fc2fc86d127261f249ed866f1c762f8c58484a5085a124c14688230895252650183b913fd238650188f50c171edc27f8a89146609ec59243c7878e182a3d1c073140228e41d346eb809a2612305cab30dae0efc1e487810632084c0f484848907271c0398a010f460b3c7cd43a7811a0cf45c090731ae606f40db89fb06323e849af89fd175e4e1218fcad1074e0a3c51f416f93d20c7c0dd816f16061d7c7858f6e863f27a40b78b0320263c2c4fc416f82de2e9c4f4816f03774f04294416f8ebe30c47b74035867a4d7c20f90eb02de024c474831e802327a42418afb064601cc50081bb13660cbc196896b130a066c30589ff1caa0b0c92e8011121227ec28d87f50069182e3058073140206ec4d9832f12d63da44e38eed065a26142418323117e379450282f913fa2bc437286810d9e161c269c7fd0e2106ee57d832300e628040dd89fb09a60cdc4c281dd05f601341c489ff1a6625244fe84372565134e241832312d61bac269814c8dd72bec61884828377182c4e3848315f601cc50081bb066e1bac4ff87bf0a9e516401aca05130a0b0c24187bf0c16271c57d82db064622fc0c38cc30e82276433e90670069061e36681868dd70b6c45f8691186e161401a41bb89062bec4b588e1037627fc34887650dd6381c61889d891c325ac19184d28c17120c57d860b11c22ac44fd48e195f6120c305836705b60c8c0398a01117e23844b5832f13660e741eb8af513fe1efc5b24af58bee48f43488c3715ea1d942c382650fb9238657d84830c1611640cd839d13b249742238c4713fd182e0398a01130a0cdc196896b0f7626ca241c32300e628042418985066e0cb44b589b30aae2c344fd8afb090601cc5008985066e0cb44d989e906461d7c7b789f90a4e1d8c30584410d361a744b588bf138e3bc416c87e9033e2382586c9f9161a0e247ad89e8961b2bec0398a010906261419689b3066e25ac19182fb03ae2382241cafb0ebe27a47b78b0d13f607743b38763071219f46d884830c552c363af8f6f0ec61a444ff869b0d3a27e403989e914021d7c7b78afb117e1d9c293860b088e276422c896b065e26cc84a8a051f3a2cc47938a93249223ba580ccbb0bee2cc44774aff93f606f457a4afb95f62672173c61505ce1d9257ec5970b6628143c08785077e395474c4afb80e6280419a896b065226cc191855715f302a44e34af197221d9c4ff838915db0b0ca2f4aeb82422812567c2db03c20b0c3df91e71cd2295400a4a39986200ba476c8bf0dae1d8c38784a7127d213e09d87dc8dd72b3c4f442f58c2a17dc94342eb8f360dfa170c0a9138e41a417585290b0a28e440782e11a0625aa170c8bf00e62804834836b10a20e9440d82eb05c214ac71088ec836726cc05489c703661d84681823f8e1214a2108c6030a6106ce4d9876712a20bd405d8ec30e11069e163884f00e6280450282c71f3647bc83488bf047e07dc0d384e11472385421e41a7847e22fc0398a01140a06cc4c282c71f3647bc83486eb166230cc5848ab9042227e41df81a712d639544ff8f6915b31ff4389423f917e01cc5008a05058e3e6c8f790691a22121426084e108ae0b6451c88030ec638542568c7901bd06ce1638f9b23de41a405481c503e6) (q (ReplayFast.packedGroup 6 0x4b548b985dd23cd0f1e87785ff166231fc6e98be102d223ca0b8c2211406048c0ff89ff0f7e0a6c06286bb033210943b48a050e6619f43b1856720ca17c2062c221140616ec4fd83c713b203144fe85f902e10316033899d0442280c09181ff13fe27ec1e380a9138e0a6c00887bf07de0dfc062824b048a145428d878b002a01c415682c3024a261486681c9042a07cc4d940c580e603121f7c067133a048c0ff89ff0442280c1e389d905363c8c3df85bb117e19f435587650ec6066421282c3130a07247e18e07127d0f1e14d81ff13fe0884501812300ce2674661898501523e244e3923313f90a6e1108a0303fe27fc033899d0536146c81e8af885370e2414d867d04421d94501429b871207fc4ff822114061efc3a08413057a1d9c2b380cf0be1088611088f513f5088609181ff13fe08843df83c707de0a6c2ee873308490fbe1e381ff13fe1efc0918067133a15343bd867d0d4e2b144fe81990bf210941618f8513090f1e0ff89ff0f7e01cc5008067133a0e241d18a77138e146c35e8741058639244c242218f7e088453b858b0a361af42f884130e8108863df822105362b143998d1e8537146c3df8c0b14961ce48fb42218f7e15343bd9079158907fe033899d0e16088450187b707de27f40ff836711ea09044fd8a050bf219fc84886150f921e040e181cb156614cc538828d093d07fe1e3822114061edc0ff8067133a01cc500832906660cd44d9898512d6066c18a90e705350f1e1f789fd0442280c033899d078e261447a8f1113f50f1e1108a0302460f1c84b8a04878f0f1c1a289b307de10021e3c067133a271c16483ef13fa088450187b70e16048c45f833b093a120c848849913f6125c9c9878107120e2c1c684cd0c7e0f1a24cc2211585125e4fe89fb0bf219fc3e482ef0c2a1f8c4f444838442280c09187b70f262812200c401138d0fbe11084ff1405088611083ef1409088617c822087df08840918067117e1ebc41989c686e722fc34b82d910f21fc41a585bb0ace1d8430f83730106169c14a437380ce267427084c7157200541e78fad210a151c4b54365917e1e043c18373128e0d921b9c58511d90d961a5844b0e1d08864fe86810246019c69993df07120dfc11a8e8c80071a0400141ff83fe280c1108a0509e61b5c387867d0d0227f433984dd09621262110c1ff1406019c4ce87ab04420fbc4e341ff8e16048c3db81ff11ea1e5c27f85d10bae17744648fa927ca4e6a0ffc067133a07fc4d9807314020ca409185bb140a0d941b984970746120a24bc7b709e61c2c24b84250332179c038877b0d6a1b0c4fe9091272627ea1b9c70b09e60dca1b2c70b09e607fc1b289b30f6e048c0cd835d0676108c25e84b10746271c33984019bda27f21b2c06700e61edc0918ba907460dcc1b241ff8f6e13cc385812300ce26740ff89851a8e28145d483a311ea125c4fd83731e2210944fe8199213201c20ffc1ff0f6e048c03383450676145c02584a325aa100450244a3868a0cec03782b9040223d459b822886771edc53b8c430842066419d44018f6e13cc38581230a1a12f42588015032a19cc21390911aad07fe3db870b0246019c4ce8347033628d42118c43289e0e8c2868a05138e13f415c801521a604be0ff808c824701cc5008067133a048c1918afb06520ccc19a8a03136626144b587b707be4d7c0cd812f13fe0c5414d84f30a1a29dc52584290cfa37d218ac7b70b1a2e4c2c583b51e3d0a6e0cd8afd0be104be3db82c30a2a4474251852c8247019c4ce812f1406048c18a89ff0a2a0fc457c4123853628141df8123156627fa091c29b140a04bc5018123077e019c4ce85bb223a19f49ef878307ae26cc1638fef1a0a22ca097c29b140a048c1df812f062a27fc88e854d0d4e2b144fe90790b2e44b218ac29b06290f1e036858b0ef62904261412f853628141df80731402019c4ce83c726be26cc16383f1138e10041c48a770a3627fc1778cb51fde3cec55c8bb7025e1d6473c4401956610044ff44978b1612f43bd440180ce267416387b700e6280452e89850a5a22ba1f8c3d91e510f1e3db85150a1a27fc53b83c685371eac120412380ce2674204829b07f6048c20083dd07ce271c00a851513fe0fc436a8a028803281409184f30536019c4ce83730a2a1ce4399801518160f6c57c8a0286e70ab467289fe82470fec20482ad00e62804033899d117e048c4ff837313f60fc4501869127be1c4438a83d707ba133c4d98a05186e3a4c8f782c722363e6c25388c487e31dd4a2b8772878f38ec47289fc86e72b0c09189ff00ce26741b983dd0daa271a1b9c12313fe0c561df8ab31409048e091829b0b6633dc5024123880e10042048067133a17cc2f885e3140627a409180a9138e0f5c0c3c1a71365048e1ee8af880cf0f1c4ff87bf06e600440338a0528b226cc091898503e6061c2d6879723521b3457389fc830f0efc1ee8d4f138d048e1e389ff0f7e019c50283f113b20b0c1b985bb009a27ec2fb81710de2048c5788515202e04ca0b8c9fb179622fc4fe8149011e294c4a08fa082470dcc1e389ff00ce281402689fb0bee0d4416186f1223a2bc481782fa80cf0f1c4ff87bf06e6048c4d9854f00ce0b0c0c3911d15e204cc92e83bf0332374c35589fc80cf0dcc09189b3067a05bc0338bb513f5) (ReplayFast.packedGroup 6 0xe7408789fd07e248ca0b7c013140601cc50080331366019c4fc88bf1de236741b284aa806b14bc22381e48067004c5018305021e27f403389f9117e00cc502866507c62c8c5c1831f01d225ac4e38eb31de23bb4958859715ee0a047b788bc806700d401989fe806b0c141d3833d0026280c01a83bf07ae0f7c4e383e913f601340b7945c806b004c501806713f230cc18283a7067a22fc5c1831f138e3bc465d836513f601345c088e913d2025c14c9013006900ce0098a0300ce27e445f88f71566271c1df831e8027043c4fe84a313fe004c3338499036a0232009c9b30026281408789fd094627fc1d98073140222fc36b8033130a0cb40f988d513f61c1474d8c0719ce18f41e58567086618c44f48aef0a5206c4056853a8067043c4fe84a313fe004c50286d700ce12844fd8ab10065128625080bb06a2043c4fe84a313fe004c50286d700ce27e41d985f700662d040de86150cfa2f742b385c889430d445b4401380ce0ecc08789fd1b9e1e844f494370ace004c544812b02a227ec33e90ed0a4e26cc224844114fe17dc0de900706061cac1a8898487f31a3c775410f894207fc50282db0962043c50183f909420134a3743f980ce27e466f80870cbe22fc4fd808f14a63e842c1826505b21f743e58a3c83ff1ea41fc8ca315ed043e25880670cbe128408789c7059e1d24a1081fe821f1ed40878c9c894327fc258865f05b61294250806713fe12941d984b10cbe2814888898520fe0202252c06714061a0491344a1a12238ec6f683bf138e128411a8a7113f62ac425244c3867a2e0c568841f01d243aa258c9b3074e07a426289ff067a019c2588bcf15ce281436687a912664d2457b44b181ce2e0c59183bf1ba62812255c6eb13f50e9e4d99051140a495c1df8af513662dfc24c89ff09460e9c50144a38766309224cd051140a019c92b83bf0e16125e3c186630f09120e046824d2709100679990af04962bda1fcc7a90d510fae3d08a9c87d3019c4fc88bf0f0a16842cf8ef106c90dce34885d286cb1f0c47742f5889240120ffc5f913f5061e9768ffc82470fa4062c79b070d019e0918a05018a37a403341238b5a019e09189ff030e281406286cd00ce26740ff89fb0bee0a7417c89fc853b40a4788867f0f9219b438884cb252a4a447b541ff830e2814033899d11ea280c0548ac8830f048c4ff806706ca280c0ff86990d2e0fe41f58187024627fc06286cd00ce267445f8ab30f021d9c0b4839706960b644168d0313660f2c22584c10e2612140f98378830f0bd41b28a0303fe0fac0cd8067018a048c4ff86cd07f2318c1b386990efa27a42c387830f0205a40c38401207a107c14e837309c61c1a0c3c36514060fac008877d00ce26741a381868803048c4ff86970d3222fc4f4858705b21d8406286cd0f061e040b4840113d2019c4ce801105de030c17688bf0e9214940df86010a3d100606286cd0f0622fc09189ff0d321a5c1a5884300ce1a044fe83f906ce1df44ce82c7079e0a041b984e3096247321f5c067133a048c4ff83eb12d50fe64ff88bf0f5e271a1b2c2f50f6e1dc43db82f517260ed43b942f58cfa07fc501812313fe03143668067133a0bd40cc8a4115ca27f44fd8f1117c638ec34587111ab605a4143873106f10bd633e81ff14061edc09189ff018a1b3430687b7024627fc2c68b9314824f544fe83bf1c7507fe09189ff018a1b34033899d0b761d8c7498765072e0d92091c0c500ce2674091867d0e360c5450181ff0ace0fe483c86ab0d7627ec6c782f487f303142cb83f9140a1be42d943f9982e031218ac71b0e3a1efc35e8ac514ee16340cc84250be20aa40bf823f89de00520ffcc3b024707fc2b38067133a08fc09189d90a3a031436692390aa24aac2cb8781140908fe11f89e883ff07fc5018067133a02a44e3812313b214743df80c50d9a150c5758b050bd507fe033899d0246276433489850a3a1efc0ff877b28960e241d1896b138e3b744f441ff8246276433489850a3a1efc2b38b9313d20ed416087450c8627ec2fb8067133a03143668b97180e25ac76289b28247019c4ce812313f617dc0ff898503922a044f441ff824607fc501848313f61efc033899d062a1dec1c483a3138e0fe41648e550e120bba1fcc12303fe280c3df89fb062a1dec1d18a4b05860314154849708020fbc1fc87f502fe0fda18ac067133a159c18a89e912d6111c63c4401824607fc50189fb0f7e0ff4200877a892f048c0ff8a0313f61efc062935f09de10043bd83fd07dd120e3df8067133a01cc500832906660cd44d9898512d62b7c0cd831526be514c1f744018ace2fd44f443ef8f7e2abc52541ff93f6031436685bb03fe28143c0878302d217dc7ce8b31042507fe06286f103fd048e0918ac285370b0c44b42219b323f9c06d81cc8247048c0ffc1ff13f9081e1638f9a83ff17fc06286cd00ce26742dd80a9138e2b9c31a845f15d61e043c181690522084a091c6090f7e1c2c06286cd00ce267445f865f1bc21bc49d78a03140a06543c085970152271c1ed87290be2159c3b38389072e0e5454b842519aa127439182c1159e1892062c067133a048c1108a03053603144fe80a92466271a0b8c51d0c861cea062c171024607fc4ff829b018a081c4c2822114061efc033899d0152271c1e38a050f2e))) (q (q (ReplayFast.packedGroup 6 0x26400480eb020e3a1c112807881d702943be802508ce4542052cf7d01330094233874b0022029404c859b094a39b40754099813202944cd800902da055411d802505ee1ec44f881e1195e159c60141e1802227bc0f08cfb0155078617b89f101de1ecc4f785bb229625a43d889ed1a4222ec362827706c20e2453b849d064e0094004816d0c6a11747a0868b183a2b2c0e1891a82ab026405285bb1336078410e810705ee1ec4a1d8155063e1b14145431f813200248ab428b93061ecc6038360843b266c00480a902d907862dd800902da33140aa8d9b020d05563d8891e814b02644f58099001205b41a780a913350266012802d069e041c04c8009133e1ec40b68dd914ca3a745038ae30d66372204cc0a5013200940088569005a0d3c2338527088e14a44d08e6d01920eaa052c02d020e026452487b10d66004400486c5156e1d3c2b48e6d172e2f0204cc0110ad200b408387b1069e00240b680ab0b36026444680608133365c0124061805a00946018916804b00944eb802d020e0d3c17b89e100c202ac0088fa315dd01862188025001205b40aa802513ae00b408383610f621b12012c02500c20d842a4912680c3009473680250a9232140128061014a193421887a50a922c1c329800902da0b3c7ae8323013209dc1c481e10e9e421410e41e193da260c4cd89f11e2227ba04cc0090132041a052c7a515ad0266016891880c32aec012c00902da0264323802500c20294844812c813300240b6854903c202646418e430259078618f8549001205b413681e1116e0a2c096431f8a920d248a68fab04db041c016932e847702a4083421d98de25ba0f0c35f157d06760db826c80773c846ef40398f8e08ea004c0390076002417b8107005a0c7c10e81e11b1e06741b04009807600e4004875f07461ec41a782768013078401d8107005a27c4997898313da00247b8899a83c304140168107069e37049c7403b80760414a1d8a58807700e418f81e1007607840088039063e1ecc26d802d020e21cc54193631b5202ac1df878689b700e418f836109a327bc3de898283c300e418f83611eba0d3c0168cc5033b260c9618c0680770bdc10e810701560674885403980760c7c268803909a2078401d8f5d0b76136c05284de89b71904a0144d183c213441a7403b83c20d3c01681050075114e1f88f08807707841a7802d00763d7405591870f7227b44c1831f06c2222c721899b1aee275c4b4803f16b9078618f836109b6041c01681e113da137468a41e189b6041c016810508a610c405584fd0d9a1b5c33a8b9913e2091484481e11b4113f626d8107005a338a26ec4db020e00b4082839d171a45bc818838506fe050c83a44db811a2fdc46e8a4121b2051c9c744cfa07a0dfa062c1b9018a2d8a18fc869099e0f5c68184db063e03aa26dc349020e00b46098d6d265d13460168104899f1ec426844cb87d61294258c59b002112ae0b689d0894b02ac51644a18922123448d431d83923e1432782ed0276239a0afc31d1ae6057a24cd04106d506a65e781fb0352003c33843f5a0e233f2005cab9059e0aac00585b881372e0c1fa80e70b6a2332039c2cd0a61019e11187808027176c48585ca802301cc5008013133a019c4fc88bf0022280c04d83a313d212641df83dd07ae0fc450289b3098e0b1c1948dd3176e0c3c4fe81f703f22ffc2d084d92406200433b8fcb13f63a6c2b38e15172e037a24cc0111406019c4fc809b06ce004c4ce849913fe12844fe85ff0d9e2b9c2528a0517c6485461985a10522300447944a587461e843c9937115ee0a8c3ba88d1286d12860088a0301360e8c91944998022280c04d80670f6a0e8ca1b90a71939117e31b863d0c02118222bc6cb0a4d10ce22385f70a062a0480281c90396149c23a88990d961f621d3c7a102bb24f449c8cc88137026c4fd85f70026267460f89c681370044501809b0f420fac2b383a713b205744fe86ad152a29dc53584bf129d057603389f90efa07fc4ff85030d9e30b42628c031d7a173422f828502ba16a422b887c874f026c4e3801114060fa41d389fc87d31e843568a9514ee29ac228894e874f004c6e1899c813700445018013133a271c1648067025a0e9c4ec864b01362a444fe43a78026019c4e3812d041a28140088a0313f2119c1d389fd25fa19143768cbb186627fc04286d70a0620c474f43a780ce27e42ff8a05025a2a943708bcf1856374c3768cbb041a195c51e8a51035211749e54011802227a2170c29111e507962e785cc83670a5444941a7879a1e12008c06713f2004c4ce80110afa07944ff87630ece0e540ff81a703660b844d941b38022004c4ce81a703650dce1ca86990ed507960338013133a27a43af8f6f03ca22fc7b48e930e9214a430186010eb90bf636c86d283cb0b4c3b3416f8a023b42087c7470c62016606d87c4806b0f2c58a403384d220e443688830732016409d8137006a1a7a009c013140601cc01989b300ce27e445f810f13fe05bc4e382cf03ca27ec1b9867d0e9227a47b786012026136c294852708ce02ec21b906105f90dce03385d283cb019c1b9416f873a004c501806713d23dbc29480bb0602083c57f410f83fe28140098a03006626cc03389f919be30cc0b789c7021e27f40f28483207227a20f1c39d06020bf41a881e283cb) (ReplayFast.packedGroup 6 0x417a012c1ff134a00944d48179133e004452f869701d61d9c13480b1132a22b414482390b3a039c141834b1216216427085cd0e1a140c0fc845e8507269401289a902f2267c00880eb0ece0e248af8ef1132e08fe1ee923281cf269401289a902f2055400880eb0ece02c44ca832f01ce05e44cf8011047216744d2802501d60a244d48a5f0d2e1d9c13480b1132a22b43c6834b078613dc2704239802205e44d2802501d6267c0aa82891352297c34b876704d219f48af80b1132a22b464085c70f1a0d2c16c83c304721304629890a847300440ab811b1d663a92058c179016207fc4d2423799ae395417941afa7c61e420bcc1ff134a0be44d18011004a26a45c88573133505ae17987ab07ca0ae41c340b1802200944d480eb0ece02c4073c13b1fee266a058c0251352267c385801101d6457c3b38a5f04d222b405880e701d2258475992b10b2e2bdc14088bc816322b401289a9133e004452f869701d61d9c13482d910ae0d2c05883e305120bf422f81e9064102c64cf83e30e1622b40088503004a26a407585cd14be3b2c3b3915f0512060c13486970b2e167409b92bd0f3242f416c878d002a1b3426080e91d7a0a141438181050618dc08b874706f5009600880250c1223d41f583e7133e159c4cd8c4d0b2e149c9cc85291806017c4d18a910aba157c0588491022e137445182d5132d017e3d08ed8804b18343d0802500be2adc7e783a307021e4c3ca82a302f208fa012c7a1004a3b644d14025989a1e841f1879309de1b342cb83050e8e268445680110cfe19bc2998615046a06bc12c848f092200947e8855f132e0b5c11b8371047214c409c84d902d6055c06c85d88c1b4ae43a443e780be1e841f585671336149c21b810b1522268c54a86ad177229dc1d18a6b25f5042e55b83a30215017e1ee8c3d156e18343a783e70f422a54759805e8c1b1e8449e9464870f0c8c7c38cd686f30b6c19a8387015225da15bc71109521c4a152cb7f054a2e0a02bc379056d015602b80548bd30cf48c8426b87ae09aa246c7a10919178e00e89068bbb12ec42e405580aa23aa00dc01b0fd907b600781ec8baf1d7c8a242078652081a135c34704d5174e2b9941a827b1efc09e45cb87fe319a2e4c347194916e60a990a68b530cdc5ba455b803a1d7213ac7ab04e9152673d90948a4b007c453450b8f6e304227ec64b0a1513b6010889489bf007c42344dd8042209a26dc3df1749029e3d480a689270cf4918448d8766445223bcf9722b1113e153861888631edc27644118c964a9a1f6cb4703c101a63ce806887572b143644387a51a12aa1bed22102e90d868b6812286bf487c0b64355a42e12aa1a7d12b0949038e0718204869b140c0c5880f10221f6c0208df708ea173c9cc86db0cb10d26328864b19e90c9607390d6863f26fc8f5876285ef0c6419e834502590026004893a85e700244954173801205ca175c0090c590a7e004892e844f0024113410980120422051c00901450a3e0048eae85170024606427780124ed2136c0091b71091e00492be8477002423b42258012448210ec00922c90816004898e8407002450641e18012234a0dcc009143d06de00489bc833f0024512417d80121f020bbc009145505d600489e282db00244f941558012269a0a2c00912e9050e004865c8253002432a41238012285a083c0090cb5040e0e8918e81d726a42b6899e818b12542b140b78ab6200a055c103137d02965cc808c8133026405282030119029604c809707da048c123808c8133026457b93d081330fb405580a5018a24b457983ed015602940628099016e08d40db8175051e44940368143228603ac29e90ae81d701e436686f72246363c337898b14263e144d140a59e92029417540aba60e0fb419081e900f208140dc8f55070e05e485786cd23a101e61f68079064202ac5b18f33053e081403c930681570fb403c8321015606e414f837d1e9102ae0ff83ed070e05dc7aa407980f200da052cf4904a201ac147407987da02641238078813343dc7aa4079a1960fb4062892d033e01e457b90af27a203a407380150dee124c2088b17022e0a3c095895100222c4c3d6915f0ece0e5454880ab0ac501e61f680a5013242bc03c8f55048e2bda03cc3ed006e0c8418d80991cae01e414f841106fd01e61f6803700f102661f680eb0132041c41f8f48820f0a3c035814519623cca075c0a507da3d540dc8321014a0a8c00a84ef27a2004407389770f56124c5078891135102de1f680c5068a24b2055c2cd094102961f68095012602940be8123215e4a740ce90e30e321c7c31240a587da0c8404c90af089e05e482d409987da0c840f48a210d9a2b9a03cc321260e0812030c7a70be100b62938529018e2252012c0b7092212340944009813200948378025229600940048e6d04d9002601280a5013200240308107005a03ac3d280ab05e60d3403c40eb9bb20092030c09906aa3a1c1d9884527c1009604c835501d600b40838e870766009417d861d27c10096052809901d600b408382f7004a10c40404025814a03ac0128faf140e3d3c0304025813203ac0168107004a0ecc1aa832481d7029404c82db117627ac07582f7020e25440aa80ab1f7e06220aac1ff01d702944f580990e9627c407584a50022428421889ef1a4a1bbc08340eb814a)) (q (ReplayFast.packedGroup 6 0xe1c21182bf029e40f41de417b836e08bc28882e900760bcc023855116da066c191831b01ca005415c817a86370bcc0db822f0a22011c2a88b6d06d2437a117ccd705d200ec17980470aa22db4191831b069e08bc199836983fa00da199c0cf0aa2011c0cd811523fa054406b431b99ae05ac2d98cb6845f1544023819b02f60afc13c91890c9608bc0e9808c84f31edc5c985f482f708c4213864b0f6e462201dc55106460bcc023819b022a2db40bd831b04f22a3c243848106660d3c32585ab019e462404482b90f6e43a401d427985e60c8c28b8511002a405c15c834f011200ee11882290c9609e48c487b700750cce2a8804723fa121c240864b14dd0c6e17980470aa20c8c0cd8b6d02f6118c29f8037002a022480b82b921aa0d3c11881d308f22fac8c442e999ae0bcc11b9239169e256c19f42a78bee335c2a582f3008e119c4588995064640a418d82a70b9a1334280852901960ba446f805d0c2e1c3442f844108c22c7a153ccd706460a9a18dc5c7054f060c5318114854306d496e8f64850f1ed41618f2b0d7a2b1453b862884db0b6c19980e282e3287436a89cc81df03dc077412198521fa207bc16d05420a1c3df81210cfa0a9c07b877b02ee05c42f8854f0a2a05549af842306460d1c0a2865b0bc212aa0b8c2a70cfa0a1c3df80f70ef609b409081990336196c255817107c60f7c9af84070806391c28a911d09d20c2c0aa82fb06d2255a0b8c7bf02e20554099840e82e31efc3bd830a81ef0a1c2b380f702e2066c0a28b97077205520b8c28701ee2e4c1608121054e1efc0dc8425179a0f5c0aa8dc3095503de13682a7050e1efc090867d02e239ec07b831b0e8a391c2f38954863703dc1618b0300223c2c0a2831b02aa0ebe97f808c81ef19145818f0b028a004407b831b9f9205da185c0a902ed03de0aa833d01ed05c613682a1050e048433e86430f7e14743a282bd0cd248e402481711cf6150c18542a785420a1c3df81210cfa0a9c29c826d0636147432185430e8a104c2f9431b8a7205dc18d839f075e0c8630c84aa8637054c29c856700220c6c5818f0b028a05dc190833d1f920552190c0710a360c6c5818f0b0f7e0c841eb83fd077a17cc29a815e86432c0c7858145172e103a18dcc2f068a1914334829b00961f7c03842a78a6e0a1c3df81210cfa39ec18d82a7185e0d14161866900960aec723431b87be0fec72342a78a6e048414387bf0cfa0a9c39d873d0a2a0af420688b900290a9e33e82870242103c1028e7b0712299c18d82bd054e1fec19081451dba12aa18dc2a102420a1c18d80148a6f15341c482a1050e048433e86450c8608145818f0b028a196c255831b26be3b74207c7bf02aa0cf42a791bd24ae14dc474431b8f7e14542f885eb07fa103c29a831a8a9b0a8414387bf0cfa09b409183b314ee0fbc0aa851b033617ac0a2854301923a740ba42a1850e1efc090867d054209b432e87bf0ef62e4c2ea85d10a9a0b04277935f0849197653b858b0ee10a8614388f5050e05dc332812107be0af43fd87bf0cfa0a843318536854304840bb8665050e0f7c15e87fb028a495c0aa82a10cb9199606782868cc7153c2e8865d82aa18b432dc65b00210a6e3df829a8cb719f4151812104da0a1c151865b02aa05dc0a28fc902d914de15e82a70e810c8681e851b07ae1efc8088321081e3aa429b85f08cb70f5c3df833d073a2d0421081df03ae0af41288fc688fb05543df81b705e60c9c32282c3028a29541f88e54824319540908177050e19f41d187b70ee5076e1e584c0824304840ed81b7037211f410246598a3a3162116c6450f7e0b0c0ca8b271cd1076e07381490c8a048432a82870cfa1efc1618669164e391c81e91e7045a06640ed412181ce195409082868cab06e40848a908ca7242428d920686570cac0a2464d864e0512077c0ef050e039c47a8176845b1efc296864505863cbc0258e47054e08b2323c1b918fe0812320d03d0c5b02a4255444f8f4231341f18bb3089e436a312c1f717d90a1e0dc82871521187667d80108c3302a40aa460d846a3f1a01cc28d007113de51e81b687cf4bb40ce434186820aba143c28702460f9c27b84ab021218340bb80e70022080c1648155014e2e0c03184a48c1b042425582c902aa163e89a866689ef0f9c143812309ee06dc16381550a6724a404644f79a060f9a26ecd03036d11f663f84a487cf0f9c0db82c702aa042433e847d17ba0a1c09182c702aa0e74107816d040605dc2be8a62891f166c0c4447d87ce06dc143812302120b1c0aa8ab1040a19f423e81771916067c88881b888fb1d7c2c743e7850e048c1f3833d17690fce2be816c87cf0f9c0aa8177028a080c841816c87cf19f41f384ab0592055419e83b30ef2159c974816c87cf080c1d187730f421ed42528091070b2f1400842a18ace2e5c0b6419d870a0a840ce42878c1209b414380ef0cfa12ac1c0c7b51a150dee63f81b685471ed491b42878c1209b40dc85f90cfa03bc6458c1f02a908e62bf942682f307fc012817907e608e41539256850702fc276423984720fcc23e423987e642ec04980970cfa448c37e8ca10e5e41420bcc1ff004a05e48918af725622c8c0748eb282f32bdc62640ef8372067c33f812281d703bc4f840e783721a040cf407d8f3a01f462640b18ae6) (ReplayFast.packedGroup 6 0xafc0588782827b080c032819f00da01ac47a86c700020d3c36b8783077e0f1485184aa82730edc31440658cfa000417983230586191435b86bb0d721a94032813902d605541018327027a05120b5c2f3058600041918cd7065204f44cf4139869e002409582f30586000409c8329065e26a44568b0b010e1d9482586e519be096c3034139864605541938145032e374c058c3bf078a107c81e84aa80cb19f400880250f521bdc194874302ee1454030ca5f0405000603289bb05d204e42dd800101620bcc030806513761914161816b0d9a1cfc60286e10ce600220b5c385027102c609c80b10cfa16ec18f4139836e02c44df82f300c201944dd82c3132a335c19189b528be0a6c81e817a81631df4179806100ca26ec32282c3036e265466b83231c3a1adc39e80110d9a2f144da87cf03360c6ca2f4065816201944da8139069e056e5698010827306dc000837d132a01944da8503066a22c40088139137e15b47658d371d26297c2e6859d0d2e242a09cc011036e00041be899500ca26d42818061066a22c41f587a10ace0d7c60185cd1e0a165c2ce92030f22242c366826280cb06dc66b819b00c226541918139138205ac47a89bf0b661eac05489ad07ba108c21392d5055a0194366928282732acc058c061016223d4058800106fa06dc4ca833511620bcc10689b50a060a1c6018b3d0272056c1a64287936a0efc2cb82a118f62702058c00106fa265445882f3041a26fc05889b50a0602a469b8e93050e05a415083d10022210c52f869706950a1e76589b2816306dc4df83bf19ae0c8c0cd8287070e108c3d5834f17c61e0400486cd002202c44d84387870e26fa0e9c1d30c550a1e0b481b719ae066c4df83bf132a22c419180a91d2626b414389c107a200443d588431a5a108c1a5849d20790a1e4df89951d2602a40b482f3041a0a1c77b8057079e1fc441542878efe26fc2cb81b719ae066c1df870b06461c443899169050e107c1c3c38906d30d7c199cff900210a1e27989bf132a02a44d681b719ae066c9198065871210548f24061836e335c191806100ca0a1c199819b06d20efc21187b726e50da60db8cd70666066c03293bf050e0d3c03082f306d21edc92d82ad057e2e4c3bd867d0e2a13cc433436980ca0a1c9b94333836e01949df8287069e0184000837d06c2265419a88b105e6083419189b506d20efc1994369836e00041be8065277e26544da8503050e0d3c1b0833505e6083459787850b420d7c22384750f06010436f83d48667140c1508c03167a060c09c815b083e0ab438a87130d2a1a4c36f8012854316842cf877f0e26098c77b873100ad0a1e000837d06c2004414389b51b2e26c2143c2a1137e1e840db8065277e01841b08cd705e6496c15f8b93050d0a8600881b700ca4efc030836119ae2654191875f19b626d40cd87ab08460f74150838f1359019603282e983fe2702032c1b7132a0cd466b832300c20bcc161945f136a019493e89bf054f00442cd856d0bc901961b081b700020df466b832300c20bcc161945f136a26544588567054e060c72f85c70b9a168427982e91eca01944df42e9836e335c0cb856705e60b0c1df840b05d22b146328c7c85d326fc61c8782854f0d840db8cd70646018417982c328be26d44ca88b1083e10a41df87b5137e2ae479380659e4634dc4774061836e0d844ca8cd70712019415389bb05d226d43e7819b00c20d3c18d89bf188a066c5ff859724c10c6e3df8a77076e0e8c56285390a36453c864931f07dd018666b819b02d616cc80b85150eae0182174c00106fa00446cb835e854f0194000870b025101961c481b706c201949df82a100020df44588995036e0a1c29c89b508660d7a143c00106fa06dc4588995050e26d421989b0850f1edc0db8cd70336151c18b85ef16660d3a032c36100020df40db8cd705e60c8c1618065050e0ed4279906b007a1d441af406585e60b0c0db899519ae26fc15389b50f9e066c3df806507e205ea153c9bf071216ec8f5876685433b9c4df422f869e022e36b838480771ddc008400f99ae152c17980470646192c27e88770116116c00a82b9169608c2000c001036e335c01d89b5001e17149df41c386460bcc66b80470c964fa4105400f836e335c179804706460b0c328833f046606d4007822f0d76065c0e192dd0991070e0db8cd705e6003c191822f0d76065c0e1422f882203fc328833f008e0b0c11981b50e7e146403892dd032e107c0e1c14f27cd003e17981b719ae0c8c328833f008e0b0c11981b5132a3e3444d800e81ff0cfc32882c301fd003e007833f008e0b0c3288233036a4b744df837f02f702a44d640898ca20b0c04b820a801f0cfc02382c30ca20a841194001836e335c1798047064600041618651067e1ea43418b71046624946698089036a40949d686b726f500060db8cd7007626d400881c3137e15b40bd8197277e0bcc23388b1132a30dc1b0841100e20d7c24e856d186e0dcc834852700ba000442a80a9089a14a400785e2838706dc66b817b277e00ec4da82f3045e0d8415389b08183317480281c303964a5406042a7802206dc2b482a6845f065c208864b09d505ee01d89b5002205ec05d8da506bd05ee179832327cd00ee1798047036e0c8c0cd855105d208bc08a803b0a2e0cec0bd89c10f56))))) (q (q (q (ReplayFast.packedGroup 6 0x2140308177033e04941b0869102720be4117413980c205dc0cf812506c21a4409c8154824b021415983dd00c205dc0ba819f001e02c41798125001232ac7318202824b0afc12283dd15ee4dc43cc8eb3032203943c7812500e207e40e9808c83f312cc0fc42bf84961bf433a41f99fe2023208dcce702361804298411b99ce18dc31a81f9113d046608d8119023a0d2c1b588fb19ce14c4300845d0c690ace030827f864205da042c061033e0d3c36b808500c205dc0cf81551d260d3c030817703c200041799059056609fc13c834b0b0e0d7a13fc2b303c2083413f8ad8856716140b6427f8af2004213cd0590f02112c3c1408580c205d4042834f00020d7c13c84690c790216030800102ee0d3c0cf82f3041a004482c87810b4a168c04240b38166158a122c2bf073e091413f40858ec61a640428eba80ff20b443d82b300fe020c2d34333a0b21382193c6df0aa90c7e82c8cdf0aaa1e02183d05919be1e0436e85ce84fb1edc92d877b057e2e4a0adc385133d01860008329004a26ac0ad8e3900c209f4004406180020ca401289ab02b64efc71c8061071237943c18997077e48ca0adc001065200944d5815b00122c4413ec27915cd056e1798001065200944d5806107120c8c05882c328be267c38580ed0cbe09f40ad89a91866337c01a835f05d312dc44484c10afa2f2413480330d3e3bc4143c5cf20e109f632f82f300020ca401289ab00c20e2419180b10586517c4cf870b115a0d7c0ad89a91f1e15f45e48f9d1866337c34e84c105b209ee1c9803284f30c1c3c1425b8eca1d9c66f869d0b0623ba123c0ff00e90186000832906d226a401289ab00c202c41918247133e066c3db8e390f0628f41df89970746108a123c001277e0bcc1948025135641641068fb319be1364042885b106238e43c18ea1060e117a11bc573002108ce12d809e80c30d7c1798001065202c419182c300c2517c4cf815b1eb626a20adc2c328be267c01289ab11f2056a030c001065200944d58061133e08cc4d483a302b7265c1e2815a84670d7c000832900c23d6c4cf416b8f022fcc2e1406186be00041948025016208dc0cd831b066626a2007c0b100020bcc191867d00c20b0c08a800f065226a40b5899f199a517a0b5c00f05e6000419480b100c204544d4867d17920d7a0a7c6130c3617f413284de827b0f2c1e68606801f003c1b0852306460bcc058800f00c20b0c06b827682730a3c173411585862b143da813881af011c328906b04f608ca058c00119ae19340aa4091a0460022030c001001e0d8403080659a260552030c00f00020ca40128cf5277e01840048001065200944d5800f06c238ec1838b1a80c30004194800f06c20d7c27f899f002200943bb89aa801f00040308329004a26ac00780650d4a38e2032c00f0002018419480251621003e1af800100c20ca445682f3004a26ac33e820d001e1a9468686ad277e04ac0b589a8801f0244179806506fa192c007406580c20004194802513560c8c66b83bf078a265c03286bb032e0e842644065800201841948025001226ac66b867d277e2f544cf819b0a8e04f4387878109e6165c13c93690bd9003e03082f319ae0194191809f0322065c0074091800201841948090813f152c02381c3022a005406b814f27d10246012878313550186032800105e60c8c0aa832700c21adc35d8177028a02c40cb82c30cfa4082030c09100c2080c0bb867d0e01024e1df815a80c302440bb800102aa0c9c0a280650cfa0bcc191819b00c2005415c80a90eca12ac1c483d9083d018604881770cfa3334179800100ca0554193814500c20d3c0cf809102ee02c40cd83232552024c686807100124da425e8be30b2e3ec2049c32300020554193814503360bcc03280930a8e033c0e18edb013d02c61f8862c81231ab403080b1077e0d3c0488782816301841a786ad00020554193814515ca065c04883b70d820bcc191833b0846080c3b680b08387039447140b189961e02030c0610d6e070a030c065048e0bcc191806105861ae43d493ac80c305dc0328247002200040aa8327028a19f41798323016201820c9c0470c964232058c19b0f56109c23b82b9002a16cc0c985f1097a1482032c67d00020bcc03280b1002200941948327028a070c0bb82870b62066c3d5827d06be15cc174879707ba421c25542e98b621bec27193690be109f615f827d24b50a1e0008025065208be0bb80610021070e57283b702e505ee0a893e6816305ec032819f045e02c20bdc065016219f4000832319ae0ca49df817b032e070c1be82870d5a38f45ea42878a0616ec4d4817d0e2a0ab46e641c380020ca4058867d06be070c3568bc91351070e66b817b032e01949df834f0cfa4cfc1db934b038505ee03293bf00020ca41a78ae51a1a26a4001800881630bcc00080b10652267c47a89a9069e01949df88ad0cfa08341af817b001234340958e3902d5096e023864b0a2215443f28d4d1a7105ae3b28f6902d61c420bdc35f000202c419482f3133e23d44d48cd703360d3c03293bf115a083432f86d1267e04f4038849d1722161c699911702d7416413087fc827b0d3c36882f306460afc13e8c7481630d3c032800105e60c8c0cf815504060c9c0a2819b027a2b946868009012246fc058807126d214347d840b180de) (q (ReplayFast.packedGroup 6 0x1354215853b0cae38ea126c1a5049a10442098d8f158245c412c89a3183e23544e681e907ae340c5c581e712e2262c146c5291132308212cc6d118ba1f249ed8e3b17c629c466381a3051a09641b8849e8823199c19e81bd18ba27bc6c7843e849b06944f88a1d0bf210448768667017606f430a8fbb0cfa511a0d2c1a5144627041269023135509364e0809f03d7368c4ea41a59b1e07ac0d289b71426374c67484c4834b09346c791cf1b1e07ac1268367034a08cc60089b8849b07ac2dd8011013e105c8c992150b4a10cc1e28f3b049907ae6c78a15137607ac60089a483d7027c0f589ce88d31d7c0618efd05de09941cd444993de266c08290fa84bf1d2427084c109b219ec47f860f1df906964d18e3d25ca3174388825f034910fe1d992e905f6159c0de8d83288d09364dc934f10961b441264433939a26b4368867f1e724164126441793de45f471d409f8f6e027c64e44159452307c78889d513260d14904441193e2269450e84110ace331c85f8347087d08ce33f8232882727bc075899b0bf2307c11944118f6e17e466390bf05920d144e7898d074607246c1877a881f19f43088bf10ef5103679d8fef078a22ca205c747058e184c6d9899a813f163404f4407877a385449144038c060ff629d83ee87f70fbc1f9c59d27ae171a1f7c7ff09c2037c39a43eda04606da1d4c31b05c903064f889ed117627bc07580c0842339f4108874883a3156c7c882f0830f1d249c682c7059a4d3c3f0411f875243640e881868113166404440c58e2e05d2002c527088214a456d81f90e920b3c002880910ca047c06243699e7e0ea41b48ac522ba051c0ce43df84720a0a0f5ca1d03d626ea1eac569002f166c79380170a4e157414a8d85085a221a0f6c1ed03822a02002cffb0009005e2bd801687a327ac9618bc485cb1a2c2fc8f1b0e920b34276852b05ca43f21dec529023e157a137c5c31e4e2a4a0a9c6ad0ee22a540a986750ce609bc535807086132c6c2fb85a10b3e1e0c3a4830905220b2447943b788362f12183cda7060e171a00fc021003a007c81588ac876b0fb445643878f923dac9ed437d9346364c4cf4243848628221b4c3a90ee50d86221843902410d7e16684ed24ce185a1a7c67d158a184c09584ec869b07242fc8cc705960b343458617063613b2190c6e10e923c6c345831b06420b345e784a10fde3d1c5364321863607e434582d8863715d48f442f58cfa2b1430a861302561d4a173c0c714ad0afe0679234856705a4170428b939e1f444dd412182420b62114c2b7045109f627084c10696239c17a41ab835607ea126c70f0f922c242248558848b17ec2ad42439e3600e2119cf1b0d1600e20d2cc5d198e069401c409f87522e4c04f808c84571d249338a80845329a438941f988923c0a0e1c747058e0b4492089128323168c31f8575284d00e65f18e3b0da2356c0b48038828326bc4dd89b91e7226c207cc9cd12fe44444d640bd817a036c07c4073859601ca092c13b05d900e601c8a708163069426f409f8486440c9c84091a00a281a034c069144502262ce84e080db079c2954065896a126a030c515195229cc12681410742139c7a685f0801f36945074009845208ac328804a800301940ff808905e60194161806102aa003c0588323001201dc0bb800115da01b488e851b0c8101b62a38e55275e1bcc6de85af148e1502000c06105e602c400780650112002403b8177069e05540f0800104060244036864506c230cc81f8d37006a337c2708f23069501b6161806d0e7d024610186cd0022166c145406d80ee05dc1618155180a0244036850f0c5a0b0c1f88c27275e1c9494c4091980a4c3c3928672801301840aa8091095602a40328061001e02c417981770012066c13e831b1ca9002603084ab00c2080c004834f000200442cd94608123018403282f305860c8c04888f902ed0246030806501ee00240aa800f0122048c04f847d0405027e1f98762812317fc173408985e60194161806102aa003c05883230ca203fc19f8075041624c439f928b03fa4b743da80890a3205dc0488f8d06fe18b2048c651082201c40cb809e80cb01840aa800f01620bcc191812500ca05dc04884a500220d7c2b98139040605ec71f8763095603bc75980a482f706440e141398aa2066c3f2831702a207e2048c06100ca1df411d8091024a018405882f3064604e425882028273192c2088047033615441c1823300e102460308aef033d0196048836100c201940004091812229dc17980b1001e0494191841100e2065c0bd8778812304e404880b105e60494007832300da07e420b877883f3152c023906282730184179800f024a00040aa82c7097e31bc091864b0c450246008806d012207e41d3806109560bcc058800f024a04e410180010a8a0d3a0fcc3a314f9024603080010122055209cc7b704fa14e4a25851714ed0496092834f010a01840ba819f001e04e43db820303f212ac65c85030dae0bcc106856718060a843c1422f8afe15ec1cd841d107907e66f2800083a715ec6a9852e82730184092834f010a000409c83a3095637940cf4139801e1dcc0424125810a003c80a801100c20214007835f024a080c2b481750f4200040aa82c717ea048c1f5817314ee29ac25f894f15220022092c00f01620bcc729827c810b) (ReplayFast.packedGroup 6 0x69402a80ed0036000455b801f034608cc4d68995136237ec79d8cbb1f663c6c33b838b0396323a119c1a50036000402a80ed156e068c00f8fb320b23fbc26084e1107237944cb82611389068e4da89c91fde00e61e2800b1479006e00d8a1500aa00e4017835313c227c45b48447177900e600d8a151376344c4d2401b874601540d2801b0072381450381a3005e0d4c4ee850317aa1c4c33e8783055a2f741df841f0ace35020d1c01b00724e3498940918a060a8201cc01b00aa069401c8091005e0d4c7398b69037a02ec62e89df1d3a27ba048c36700024ea4215809103460a72048c37d02520ea44dc4039803601541ae8039005e39cc5b481bd020a02ec62e8e9d13bd00e600d8367000200e44dc8233132900e60d283670072024408281a3803e3ecc82c8cdf098212dc270883910d609841c389a281234c4401cca091c5e1dbc4cf868b14e22f6c0d180388037006c00881a518be281a00dc0550122006c17f80008037024402a81a504be0bfc00d89950dae0c2457742ff971239cc52090311f8e4e141f8401b834a0154048825f06ce03b400d424d881a25ea00dc01f1f66416466f801b09821384126883904c30b1c901874908d219ea00dc01f1306006c4cd425f86ce03b43af89b51186261c12f899f058e072400d86dd16121c3c349802a84bf00bc31389db0ace2fd44f5401ba0b21d7c16391ef0392193c2608a45027620e41cd826111ce016c10d87151b5e11b400d4091874601540d280110122000401781051ec2127c2b38bf513b502460d280110122505c4da409180220d9c04881050253166c17f4091874601540d28091005e276c0828f610ace2fd2048c1a5133e069408288c31b8a1e0400891ef058e41642d181f90636097a02ac129012201544dd898d1b3a273a02ac12900aa26dc18ecde5139501560d28129063a26b44da89b11f66258c45886d715662c6c6f88055047218fa18ec1a502520cec8c985a10b3e12cc6f2840885ff15a466f831f100e0ef2094c09102520bfc18e812908f226dc24b89b888f304a40488479142644444c44479863a04a4048849708f1127e2b48fe2892f38ec36883bf0c1a29c223cd1711b1e48aa14ec9b923aa2652094c1a502520c74008859b1416318c1d18cd505390c76048847901222c4c18e89b7136226544b1897d051b0324146443391323e1218ec1a501220c746a48b1306ce1d7c24b8433271a25bc4d089891dae303c13283e6886710cc24b849f150a093224fc0911a2625ea24bc0911306106c6908c06825304a40084479942a26ec4c689f1134a2a144b9440d9c72301a1f3c22f172d0c7650389b513d625b44cf8a85130d04a604881a50cbe4ccc3c283bf053a0f9c09489f0853b28fc84c92ed03c504a66a48def052a1e1458983e7025227b44d8899b130625a48f0831f079a0b1c62d84c10cf60c72048c091053a0a2e50a85f705150a760d28091053a083419d85a10b3e12842048f3b09b2207c6f289b70dae17dc46a81ab0e91102656089cb135a259436b93b911aa015411c827c867726d46f289c8853b464c048c09106a206945b492ed147e09be1df849684b31e142cd8ab3141502460d2840901220cec5ab825904de33bc2cd91711b1e0a7423c409188120244137ca15137628744d282438bf23002048c1a508120d9c0828243081a167c048846704de127c71e89a1134626549c98387104609e224fc1a508120d9c0828243081a45c46c7847904664e343a444798612284a206c3b50002103450a89bb143a26944b982c70f1203247de8fe7181e4cdc3c082650dce19aa206c3b500021d7c5f189b912e2268c16387891f7a303c99b8265045e22f2121ca07141628243b7899f0d16090a137c3e70252166c2b48be3052a19241374409834a102455b8479093e10346378a14881b06940008ab7081a093436b8309232912ce4f884a1936237944e2449f8812464a23cc1290b36464a094c12913d5102632f81a5020a00441f3c3d50253000450389b512da267c53282c71f26303a048c1a501224d4c23c8351025212c4677412987662d041f38b6881230244008411f939627145c789c28123047c23c83b30cbe069409485670ef2464c33e859b14760242094d40d15a6005c8be411f88f20d440258b41023e2da497691b7147e102409492dd0461126e24d89b0881b282c4da840d139111e60d284790021126e4db899512c63fa44d7447988f211f64f5810522fa2b4a23cc47d08f225cc4b68a9f12cd11f64cf89a5153e266223ccda714763bfa21fccef0b360cee3a689c880cb11e41a287b70b2610fc2f5858b06764d7c231806509e111e626d80ce887f0d142888517087d11263db83b3256e136c5c980cf288e3f942f540e3a436038a21fd35f067510ce4b789611a26258a215c44913d9069647a81a4882b28744e78dc31349096612c89a488270ecc83f441182b21afc77c40b9859e047406d80bf01710dc626c84e10a620d2c2b88e1484b3268c4ca8ded132d069627f81a4849b265495c8e390c6e33a455941a58f6e06941268a291436288c2fc8259082a26aa12cc67f0cce06f45ed424d834a0c141268a151c0a284c12c89a11b1e18d457784d5098a38ec1488169183e23ca12cc24d1426285470289ed118e069404f90ed139602ec6c7852b0e9218d457782d505ae))) (q (q (ReplayFast.packedGroup 6 0xcb4514801b1422236c6cb85691b4a07e44f38527051200bc2208979047202fc05193b90e6e1a542ce88bc80ab004400d8351002e0ecc0d28a1113ee15a4974401b8022018c02a8017034a44bc14e890513560e8c00d8a1113ee15a46d3852712f210dc135862b032e2b92031c011002e069450889ab00aa27dc2b48b97185e25e202ac01100c603b400b8055144626ac4e08001034a28a41638a1111b627dc6d285690186371c772853b05120fea031c01700aa288c4e08a292686069400b8a11135625e402a89c10036182451488db041a27dc84280c92336099453c8ce703a6073c40d92030749015600d8017034a1ab402a912f1972159c4fb8527086e2ee44478905096a4e142c883f111a1015602a80ed00361ab400b89ab138200040d28a1113ee00441638a2911b60c6c6d285690a4e030c14483f3086e188c32589e70a0610e42e683fd03ea173a02ac01b002e27044d58979018e27da00dc017034a015400d80631a0644ba031c01b185e01560d28017142213944d5401b802e286c00d8011002e28a44d581a513820b1c0008a1113ee36942b480c307e60a2407688db10520fba00dc1a5002e25e45148a1b13562704163800111b627dc05180c911323e2a00bc01b00c6163c00d805500c6069400b80110a6610fa00bc05500c600bc1a983b30036069432f8e9b0ace00440c8859b002e45820c8d2e913d5018e0088055034a018c50589f1032228740ea8347217e2a420eac5690b36269446789bb189e0b1c7938ee51b8e101a0c8c1a500c6282c4f885690cbe005a031c0630322317c0d2812d00aa340c4e4419198be0642031c055034a0754031931106ba2824548855724d5018e0ea931100c607560ea8c2f00a9075600d86ad03aa192c62b808c83ab06442cd801b0d5a1e04366867322762ee40de81d51c7106460d2899f136a0b1c4f588c3000237bc82c8fef09c2136441d833b06360b1c1b3846904210156008819100aa077c87680bb034a282c6d289f083bf00440d28191141625cc42689a48323004402a825f21da4bb4451801b0cce077c0eb80bb067a28c40d2824f03222f146d293888323230c504896d1c5e27ac4c389c90a521e042b88685032238ea127c3b30d5a3a6c12783bb096a164214cc3351e29097e008805504be069414c42e1868a0e8c1eb88a3053a1fac4a192a9208a094214cd171060a2f14504899f17c638ec2ff8d8515ce169460f82e084bf004400d86ad034a0a640968c5f04bd0a6600d8055034a0bfc2b3829885ff317c17bc96d133e2e5c4f54299868a32bc74d83ff24d901560d280551376282c4b989f105320bdc4d280110766127c21f42f7834a282c4f888cf210a466c17b917114790bde132875f07cd0a6602a81a5137625cc4f88a0b0036197c06389a507663a6c2b381b5802e0042063c0c9210a466c1c4829880ab069402a80c700224c4489c40c78022317c00d81b507663a6c2b381a500aa352458989b512da261c4f590591bde149c2948437017e031c5dc81bd136a3a0c6e282151566339c15883cd087906d60da801084e713444d841b5836a09cc00842999d3606f42b393c9177109ce00d86ad00aa0694096825f0b361e04a0b81290835097e0d2896d133e27ac4e480c91f7632e20dac1a506fa4c4484540558036104c02a825f00aa018e0d28da880ab015403181b5037a0752031c995133638e451e806283ab00040ea82c70b89075600d82ed05e20e2409d8e9b0ace00445e2859b282e0c1c20d41b580361ab45dc93190c9644ec33986cd0709018e094801080ab06944cf81a5136a0b1c461801b0d5a41648f7833b1b8a004465c8ce71bde39f42b384d913d63854298401b8036015450a806304e6199c0ea81bd143a27c42fc8a81036a2782139c0550036018c1398d03237109ce00d8c2f00c7015400d8273053206940318a0a8533006c17f8273834a01544b98a0b134a213400841b588b20a9202ac31f0036015419e86670766069418481b5142638ec1df84c306320a6413941b5834a006c02a8667037a0c7c1849031053a482c1c3808d036a0bda1c3cc5d13990c7e00d8055034a075418f8a070612018a0eac01b0cce0ecc9ee8a4125120e1c818808d03aa19e425a90e4854b0a944748b7e870f0bfc00d431f80360154184831f00c70cf448a8d730022018c92b431f834a371455988d5063b0efc92c43098036015417fca7b0ccd0a761eb8fce80ab069402a808b140d01560458055003606946e28b1b0f0607a41df90da80ab069402a8a0712de26844f6828d819209866d2801084bf4c44008423385ca25c202ac1a500aa038c096801f04be08cc1d18011093e0eda119c0e312ba455c4bf8965132e08cc607425f81c6007c4b6899f13d60a344c342338e8e10cc5cb41a392d20cd44cd4055834a006c045820d060a267c78d8dc50bee2acc46a8aef16620a440b48a508037006c1458055136e006c18e4055803601540d1802f0466050420b8de5276508ce02a81a3005e006c07682331f660a74119801b034601540178fb304c203b4196825e84c308cc02a81a3005e006c0768fb304c20a7645889ad136226bc79d8cbb088e140c27084c108ea1f5c02090c108ad098601780ed19be189c2b38039231a271212fccdf20b213043eb8de50082271455e89c28467006c0d2833a8347) (ReplayFast.packedGroup 6 0x1ed435b8d0b0022006c0a841538f6a006c54a902d286229da0a8c1511446519c54841519c5a48bc5e240f58216049c3da81511a96054c81680f50de6159c2e482f682a3042c093812b94121ed435b8d0b24d62a42093c10b0f6a006c03e812b02a20e8c1eb88a3053a340c00887eb23ce1094160825116c6434409385b9054619f40d289ab035a267a0d2c1a51a1206b624f83d0834b4bc45034151821601f400d8bad002204ac085807d0036054450d8a23032f264c1a689f682a30044095830502a2281c504926b198d060e1d2803f10623c620a8c01b1c5a166c4e5897f139a17e43c08f850dd21b9c3308ad311e605842b2412b821612bc085807d0256006c0088bad02a2286c508899313aa27dc2b48f1b0a4e0c6c70a8d8909d9054632f91b51c5a0f544e2412b82aa048c085807701ee006c61082048217042c2c7810b002e006c0aa808b0f420fac0b9816d0ace29dc53584bf111e113c08acb970289042e00b801b040a048c045806502aa07241d380ef051e1852075cf11037101d64dc8c4f139901b6305866680cb005c1d98172803701943da82c303fe01b400d86b70c8a23c479580eb021604ac03a410b8f6a1adc98784bb1c5103ae3da864511e21adc0a88f2e80db1ed41d986331599006e036806503fe1ed407581150256006c5088a1b13ce27dc6cb8010803701b4075810b0412006c6818011178a060a00dc20900222f1400d412b985e091a085c06d00ca07fc08580110256284450d818793ce365c4fb412b80ca01b407580110cbe0d740ff812b13d604142cd8785077e49b48be412b8256340c1ea8183940e49ac637412b87aa006e503801b133d03ae036806503fe1d7c075810b1b1e01d433e8ac50256061c5118a11094a236c4d58a1b13ee25e419a80c911be060c34582ef183e08ba0c3c187002101d616186510f6a2ca453b80751c8e1dec53382a9274d061e03280eb02160b0c32887b5165229dc03681ff07a2363c0368065030e0d141708f65077e2b4c9358748830f363c3a4938d156e0e040c18777133d060e16682f482170b0c32887b5165229dc61240eb80ca07fc08580eb002103d635386f523323014a3940eb80ca01b40ff80f5068a03ac4f5859b0f0a0efc93640eb81d6267c3bb89a081d703ac3bb89db14ca3a7207ac47d03061d249c680f5133e365c4cc4183a57217dc075406d80ca01b40cd811506ba151c2858ea9149501b6032843103fe042c008818300ca13fc036899b020a27141648cea80db0d146c78ac100da284c4d08bcf183e07a480889ca80db10c4161806d030e064660f832080db01b44ef418793322a045e781bd03d200220c1c065086213fc6c780111582061c0c187490cfa4e34205849a830f00043be810513de45f44d88969138a2adc6e3830f161e08820c1c749271a2adc15185671f76149c22381ee82a30b0c3da83151c8e3cac154851b14ee47dc525410b935627dc9688eff12f103ee0ca83e1084d013e0648b970af615fc295919b03961d4c02780db01f503d660089b51b4e258a062c3f1084902065cb85750ae2466c8428265085d01b6223806c80cb005c03283b302e6031404040f1894a037e25580cb8dae13da062c8f500ca005c3db8d27051e048c077809f0182150c224829e818303140b64065818223d406084ff002e030406581b90246067c0b680df1e7205d42a1806481bf005c0dc83ed02a9032e0aa84ff203e0fb40dc40c1802e022c3d0815d037217fc0aa80c1180206da063cc4f0955028e14681448117005c040c4a50406022c0cf40639bca12aa00bc06300be0ecc00b8dcf11ea182c2c687a11a4e398c2d68241126a138c050904e80c7017c00b87a11b9e12342c8815107660574107808080bf005c02f83eb0f4205740318a1d082a2a441d680de80c7005c3d08063189a16d42db853d0bb1018e00b87a102ba0094031826d00be0fac2b388f5002203c46cf82731b4a007406580c90186028c2cb80c71181028e008828902ba1e541df80a2818f0a2406340f18f422adc06fc3dd0215031e2e383f30b9e062c718880d0fce037a031c01700be23d406080250f42057403189bb20462872031c0170f42057402f88f5018200041f58567004a004403187950f224dc41df8935156e2a6c263908b01471d245218da70a4e385471086e307e60c3c0d683fc80c7005c3d0805f11ea03041f58af707ca042c15c82810b2e05742b38025002200046cf82890b8e060c213842506ba0e241d192bb044a0fcc7558a43172e173a02fc01700c6407c02f80170f42018c1d680c7004a004422784152752028c2b48b97063608cc075405f802e017c03140eb940e27b46d3896e818f005c031901f018331343d083e30f2613bc02f90e30e060c9415c90e7268e4152031c017004a018c88c8a1480c7005c03184ff1b1e398c1ee91ce80c7005c03183a71b1e009400880a32406061a051c0eb018223645ea4063802e009402aca070037344c4da4017834a005c508801b13ee015487680bb04c10156008801700aa264c4e0832d034a28a44fb80630c12006c50885691b4a149c21b81f32222288c9948bb90c4606f40a18217042a00bc1588979047203c405f80f506263f642e682d10a02178a031c01b034a005c508806321da02ec13089f680c700440d2801713ee286c4e080551326)) (q (ReplayFast.packedGroup 6 0x3140b08de2805707fc015803d002e2864463870b0116005c50c896f01923fdc008402b807a00ac04e801713ca501c018c5f7045500ae01e809f016a00ac2fb8f1b1e4641a43a482c7059a27042768c2f1e96185a015c0311e362b047919069005617dc7c78f9d16620e94477882123de07ec3a48b1d08b62d3c4558d0312f902d62fb8749002e0b2416389d31a0626fa02acf1b00a900c6191826d15da00c47cb8668813f00f404f809d002e0d6a04fc017013e027400b870b016a25da062c5430a3a48d42fa85df019d02d62fb830508ce2cc4057865f0163005c19a8f1b0bee032446b874922fe14ac166844100e614ec442881d10b23c5c58e825503563e145fd82690d4102be00b8a210752004204fca2f013b3c6c2fb80559e4641a41af8748807b005c38589a9115a26ac01e8055011703b4032c6050021015600b8999257226a44d08447200a19f45408065115a258402a8995011608345fa87492092070a045c96113324ae44bd91c9020e1efc6ca8df280ab266422390050cfa099c0de805500fb1efc161834501f600249d78201013a447202ac01712c226a44cc88ad12f6070443f8010807b005c4d589a9007a265402a80110ae6005c45689a904ba21d202ac0171352019402a80778f7e19a41618cc30cfa1aac36693af031e076202ac5430a3a4ae44d08049191a47243df845b0d9a120421b90050cfa1d0415e8a6f057d00f603a80171356258403283050a86147495c89a1135201541068349007a0c8c3df82c3198603ec9d7403d8e922cc47ce8f8f209201b421b848908fe00f422d8b1d2892294490c8e750f0901b630b900504ce02c2032c017134226a47ce8f8f257222b40a48b0b011e29fc3b287830f0218d42c382650dfd015600b8961257226a43a48b3113423e3c45680e312f6412474282d911de215c80481ed00aa0a0c05a84ec80ab08dc293402b83923c6c79190691f863bf416c84ed1541007e1da860480370e84062401780aa23d400b80550f6e006c69381b9013e12ac00f8da3036d007e02a806d0035005e00d80550772005a00dc05509fe007c00b812302aa005c0cf801b01d6081200fc05509fe022c008801b003e019401581ff1325019600f81ff143500ae00f802b00ca0b1c989406983fe27da032c05500ee019403489b880ef27dc73d89b080cb0d34015c0251355007e00d801f005626244c5824312f500ae00f802b043d017e1f88015032a108a015c0551efe007c1828001156e31fc4f789a3139a072478d8c1f03f2362412282f0803f015400d801f033600ac02f897c8057015400f819b003600ac02f89b6805701547bf8055003e066c00d802b00be26e2015c055003e066c00d8065064600ac000406580ca015203ac34704e101962fc819b0f6e01940e4834d0c2e18544d889c5068e0b24285840e80cb066c00d899500bf0d1c015c50b0062053200fc01b003e26244c588a912f6260c2fc8190803f006c07180551efe007c50989ef134627344b881c915b9007e00f896912c20d344b7401f80aa3dfc00f89a113960b24989401f8036038c38580550b7600ac02a84670bf21edc6ba801f00be266c4cb8cc719fe0b5c1a78d670059017e6ba85f903920d3430b8615138a1a241648acb1b8e396c1b5402b8036038c6ba801f0056266c4cc8a5b088e00fc80182e70a5500ae6ba85f903920d34015861713ae2b2c2228182805735d42fc875f069a072430b89d70c2a31ac6a1844508760a1415a802b00e620ba02ac01100aa017c0328075094a080c03e81b70b36031c03a820300aa017c03284a500ee0ecc74d85671fc501961d98c5500c901de03a807d0caa01d402f816d04060154431812b094a01dc08b80110ad24b8a03bc3b315d206742028b4080bf01d403e805500be02bc25583b300ee05cc25280cb033d02be008805500ea017c03b83b302e612940b6849f0405017e02a805f03fe019202fc075051e06e4077812300fa06dc02a84a500be02bc89484aa815f0ecc30a81bd1ce60bec18092ed15d2101485280d480bf01d403e805500be0a7a03ac01703fe005c02a807d00be128c03a89c103d6288a03ac07d00aa005c02f84a3002203d40a8859b189e01d445a80ae82a3005c251819681eb005c2518011136a33ec4dc405f89461ed41b4405580aa006c07a805f0f4204ac0a881b900ee23c41f4814282a301540aa807d07d904ae1d181ff02e503d602f87a102ba0154045c12302aa006c10280ef1841017e02a805f00ee022a02fc055094a01f40db801b0c8d015602f87b500aa1adc685801b01ea017c0ff812b00be054402a40af815e2712095c05f00aa054c09541978036480202ac0550021049e90182e48217363c39640af8b361e04373829515a615a46d288930abe15747938ee5015e1244493405580fa000402f81ff00aa042c32f801b0e161d7c5608127143627044d5899313ee0b1c18d81f918423f2c3fb4127803601f40008ac100be07fc02a810b0cbe1d7c2cd83d5025a266c4f689b11a42478430a8617058e4e64015410b8036042c50d8a23032e26aa085c01b0b362f140d283d123b24b145888209069a079a02ac99f00aa01f6085807d067a049a0d2cbc51b4a4b0a093d04719160eec22a40f5804a2eb203ec10b0f6a049c35b8d0b003601f45d680f50216049c03e815182a6) (ReplayFast.packedGroup 6 0x4de2055c0170155026600b809880f3005c03c4209802e29d2100c017044d07f600b8a8a83f7005c5be41ef802e34fa0f6c01721b907ae00b8e2a83bf005c68741d5802e39020e9c0171f99074600b92048397005ca0441c9802e501a0e1c017234d06d600b93cc8363005c9e341ad802e383a0d5c01726e506a600b92da834b005c997419d802e46120cbc0171d4d064600b823a831f005c89f4183802e24020bec017224505de00b917882e7005c89b4161802e235a0aec0171441054e00b817c82a3005c4df414d802e05da09bc017135104be00b89768257005c4fa4127802e289a092c017141d045e00b8a2e822b005c4f240ff802e286207ac017132103ae00b89d281af005c13f404386d63bdc148885b008502f63df80bc810b166c04240d1802e2cc426c881f096e21ac5108ea719f606a205ed11d0f16146c12584ce816b02c400cc393003102c63e185f716623e3c477863f005102be28e866916c20382028c7bf275e1cec39e851500a1028e16381251675027634b85770ec5021652f856d0cfa05aa02dc7bf24a2033a00dc1990035015609b878c808304fc34880550e8e17e42fe8fef0082201c40b883b104a162402d823d07320f141ba8d98806300fc018407f986e1a443b2813f1bde1e7c66d85770fba0994158861b0e2a086c23688fc80ab04fc30a924104ca187a028c2bd002900c61a5836b101e1fe48f880d0805700ac0188123033e005c0bb816d20a60042020c4e1064e2c245304031802e00ac018804113d627d4008856d2799010600b802b006201044638a192202281c4d08a1506e641a470a87671ed20b4c108836a80873af422f4041805600c4020804300a2035c000405180a20102021c017005600c40208043000209b419a80b48087005c5078a2711ae004478d85691b4a0c6c1d481f90512385429384fb0fc611046448f350a620e2c40488650685010600b89a9133e3f5c4d24031802e00ac018899b13da27d44f886911a423e140758982806300c40208017143200442b9876305f20522020c031004a01042fb80550049010617c80ae8063005c2dd802b006201fc02188c71432277450a8a1b25b22bbc83480a91d263da43c1836b00ba0e9420e834b02d21f6c4408849102647c403d83cf0362112c9b5811b08e64ff40208329017901ee3c1816901063bdc14887130c6e18f46b885730b4d010e00b807f006200ac021807b010901fe00b802b006216ec233809d0086231c50c8a15143602a48348e931ed24b64559834b0f0205a4421809f079e06c4225936b0c7a1c4c6c281f300fd027e0418ef70451027600b802b0062000403dc26d066a30bc86e404380a2005c56092db144e28bc46a878327461e042fb90291f3a05a426a827d19d237ec4794031802e33d4015c0430002029c018802b094a010c000820302da055403d804f985e013a03dc0a302a901a600b830a8087005c0158031040605b4021817502ee15f45fa8122808700c40b6802b0085013e681807b0955010e00b846702ee080c2be81550246010c1028651058602740db804f028a03fc0348047067e0d7410589310e7e41ac0fe92dd1f1a13cc6a092a8809f048c0278202813b055400b81770246080c02182050afa30bc08a40438bee15f4742874905960b3483484ed0a4d00c600b8031133627d405489c5013a00c44f6802b13d6010c4eb870b03fe27dc00b89f513363c8c69b88bb207e0d2c416836b01522714082898323c23c6470f8fed007e181c0398f2705da1d846104031802e00c4000809f1432268419a896f0152340c4e5409f805600c40008043013e035c018802b0086027c00b85f713ca383c16e87488063005c015803114324404503808f0cbe07fc0da8a1a806300ac021809f0162111c018409f802e00944d488ad133e26ac4cc857d1792111c793869d0ece14bc706813b11dd010e00b8043013e266c4fa826d01d7041406ac0a91389027e0218001013e26841368335185e25ba04fc02b0086000404f826d066a0354021802b0002027c06bc26d066a035c637857d05be14a206bcc2f12d9035600b80b5985e25da021c0b5005627ac4f684670e1607fc4fb801713ea266c69b903f11763c8c1a5882d06d61f6c05489c5020a260c8f08e1f1e32010c61988ef0b42141a05ac01700561c2c04f80b5118e28648808a0720d21d9c0478763072a197c0ff890f0952286c065cc61002102d6015809f08ce02c638581ff0162014679180b500a20152063c90b0b9902d63a38054816331bc00b8a2f141e30cc16482c7016a274c4df865f1a0602c44bb40518bfa17ec02881d0816b005c3a38055141e049c510409f802e26a44cf8bc9002e26a42be8025135638343b389a10d3a1a1c79388ad0e163e7447784c104f5022e7858c2f160501d616482c709ba12aa01ec2c3068a04bc004402b8056048c0b68155007a05d413b803080d30b0c1ae80d6807b00ac0b6812318de005c0aa812302ee3c8c0918155002e0b1c0db82cd059605dc03a8145019214ac83484ec805700ac4f68d21007a022c034409d820a09b2045c0170e1616ec45d899b13ea275c5988f231f1e02743a48f1b059a022a04ecd2d0021022e02e82d910e2147c284843b08ba11ba01ec02b13da34844cd80691662004400b89f511764a144f78f231a5a23bc2d287850f7e)))) (q (q (ReplayFast.packedGroup 6 0x21600d802b0302038c32282c30022051c4d58137010a267a0a3c01b0302051a0c6c46326be49ba0c0c01b0002340c0c08c2f1759060600d8001185e09b20accbc50dc20f520a3c0e3000208dc10b40d59de22c0205ec56d13d502560c189c5172e259200dc1ff0035019e7d38a5f139100764d680a91329006e033801b02aa053404a8011005605b400e80759f920512039cff70299007603a8a9103721a947cc811107b6007200dc01b1356045c04a801100ce01cc1ed801d012f27dc7e4897880e7006c0158067002202540c489e71356045c3df89f70ae62e5c4bc8d0303360864088831b20ce385429389c11326479c21c82c707121494176401b812a004400d8137115a0d9c033802b0312266404b83db003a01ca04bc1370056019c0c48999115a0d9c11d8073933625847fc903b1e0a41243c6401b8456025400880670b7600ac304801b02ae08b41ed85af003a025c0978161022a03d409580c9172e3bfc2ba84391c6e01cc3904097805608b40ca87bf06ce18243858d2d1626062c0f3865f0d4a02f404b8bee817b275c4c189690ece1d8c1ca890f095a12a46f940978e52029200ec5af032a1efc2a380e5240e17bc0c0851b028e086a00dc22b012a004403385bb0056182400e8161022a04ac18d801b009604bc0648eff0872025c07a8721007e38dc14c815900e7063411980731021025e32282c301e605745488bcf058e07a40a883450461006e68182190222063c04b801a803b02540088067047600ac00e80d5275e1a94052401ba75e1efc00a83f1057a006c35d80bc81ab0d9c06a81b31fed08ee3df85470336044415e91e724ea0e24590401d8e1604142b98529003a18e20c4c0f7031108ae033802b012a062407b80668313190c3df822b031208ec024827103b62dec81e423b8456150c321851d0f7e121c1c184630436005415e801a83b71efc91c819b23ce033a0c4c22b0a861efc14d82c31986086c0cc93e3003503561b3810503cd02560ed80d50022019c01586090e1602544568137132e266c2b980f713323c143b1822f0ece0e441c9890e812b03540338157012a00442dd802b0c12062416480a902c204ac07b81150e92180c2d7831b046604bc2a380e508ca1502119c0c91dfe303c177844304ca0d2c1d2880f1036063439081ce81ef06543df851d01ed0626385823301d503de2d7927881ab035c03380f70312045c09b80eb0592159c06a8749172e14a4301812f01760aac76181508313062407b8567002200ac304870b047622b44d5899713321d8c3b3822f07220e4c4878f05133508ee07b80110ace30fc3858232831300440c481171356275473289f68313019c0158189026e03ac164864301e608e6548815c8313019c07b8567031200ac4cb88ad0c86159c07989a3045f1d8c3b383930dda240a0c4c02b0c8603cc0c48c3b0cd103de11780110056182438580f7115a26ac09b899713321bb44cd8f0520763fe41c883931206243a07bc0f7045e004403385bb005608e40b080eb022a0b2409587490bfe057418d80f30c8a2c0c07a8d9d02a23c2c09780c91dfe00fc2d4844308220a6211cc0110e1602a4119c8b50316271207bc0f7022d08be033802b0457150c28e87bf1cb217ac0cc80cf0d760af432c42198f7e0a6c81e852c83cf260c1e389ee83b7045c07b89aa83a71efc32282c301f603ca0c4c0a912fe0f1c4e640f781522752079c6a500a1019e0158067094a05b4101814d01ee1a94101814d0afa00442cd87810d9a19cc245855c80cf00ac30481d300ce04b438580f30312267c09288c30022062e2b98b970c090626033812d01e6062407a8c330466076a0c4c067025a03cc01586090e1615f45e48ae10316079c258818883cf15f43b3826915c218243858d37045e18241158d370afa1d9c1348e0d15c20c140f3852f1a0606ca0f3c609095a089448741b38192079c1e3895e831715f43b38bc904d22b84096897f132e0f1c69b810c81e71c2c4cd812b117627ac4c18d37186606cc4d891f5006a47bc0e28d1109820b643ea880d0b0208643b1907101e6062a0d9c30502d706cc008406780ce12940b68203029a00ac0b580f781ee2f220b5c2c30406053432286a50022166c2be816a80cf00ac304806703a727dc08b8a1111b6376c4d5906903a61d9c13482d31c4608be385865f0219035606a812a80cf019c082822f118604944cf870b046e26d416391ef002215cc00f8d851c2a1f1211bc3d724dd08be0158645045e08cc30e815c8467197c114422f85860214008422b979215f43b382691c1a3c9c83482d315222b842be890f137212b483880350a5e03242e7406780ce267c09280d181522722033c22b00ce22b44cd8137132e268c2be8bc903120fe4346859f1de218fc6e94067841a019c054815d032e17fc65d86ed147a0342033c18301d622d44e68f27010e019c2cf8224845700ac304870b0cbe08ac456899b026e265c2be8bc91de21d9c1c8810c8457197c11580a9045204aa115c65f138a08a61ea8010810f34dc04341db82ba31fc11240879dd2021c0ed82d883672b4c2cd856d0365089e1fc8087069508966e98be105662f3a111c0970de61e2a10fc3d706fd076e66f82230f021e0c2cf81da802f005c5e8400f802e003a10dc0170b29085e00b8378841f005c760420b802e) (q (ReplayFast.packedGroup 6 0xa2402e841d06d60d2c435880b05fa02cc4d882c719ce39f41f980730a61009e467804f00210076009801f19ae00ac304801b041a00740088025004e230c50589b512da02741638e7d19ba3a4c1d2836b0696206c0218045839e316c298404383ee339c18980dd11f5009e00f83b5004e0074008856d004a02743b187670d321a041cb838f05120b644028861016604140138013003e335c00e80110ada1d8c0128767072e1a6404e83b506960bf41b58289071e2adc03389ad1cfa0fcc67384e10a62036c7184027803a00440518024803b0834009801f19ae006c100801d1c72267c4ca8961134a1e0455983cd0796167c26084d90fae216c04882a1008a117c2df830d01f9007600d8201041a004c00f8cd7003a230c6e28a0b136a1e0455982c702d20f2c66e8e93010e1a5c04e8948803b006c100820d003e00741b383b51a6e009c74986d71566011c0b783cb010d009e00d8013003e34dc1da89bb006a30cc1638cdf09c2009c1a585810ec612a40654027872a1d941338936803b006c100820d076a007405489cf0dae00d469b8e9302de021a00fc013003e004401283e30086009c4f5857305ed009e008856d0ec61d9c33e8389012a026466a84010e5e009c7594095802215b43b3838f0129029e00880a38036233c027c18b13e1010e027801f8036080400f8e3902b5007e00f80a3025a004c00d8201060a010c4618dc5130e25b43c08ab302d23a4c0088def1a5a23cc77b82910fa6027a021c01f014604b400d8201060a1b5c55987810b42167c7498d3702de2c4c02188f2814704b400d8201060a05ac50540479f661b5c577816f0b4202441a588f310b20a4422f401f8036080402583050036282c054816a8027029c09b804702a20b1c00d801f04da038473e80f5024e44440ae81f30626458c0b2812502c203b40098367047e0b141c48ce705de02b405b8e96802700440b2813702a20b1c01586090036049c0b080ed01d61704009856f01460e3414481bf05de02b41fe4013878205842ed80130ad613d40f2401387820584351834b0026356c1e140e1826e09b401580f50036049c888815d02960b1c0f9831301b2458c0b2812502c208040d48c3320b21e046738c070c7a13842cb860108b614ec2a080ad0a962cec0a18dba814f007c076801b008e0bcc053877d0022009407088c3141626d44c3910d013a071416391630152337473e83a500ba0c4c424885f02ca0b141e9863d0106346473b8461027b11ac38940e1803e011c17980ed014e0094008856d01c21d9c1c783970ec61a64340809d076a0a2402e841d069621ac40582fd016626c41638ce71cfa0fcc1fe8073892a01cc27040e18036233c00880ed01a318144f840a785e6006c10080a7133e230c6e28a0b136a261c886878115660b1c0e281690796337431e84850dfe027410940a78036029c4568e39132a26944bd8781156607cc2d0859f07961364270885b1daa05bc22f834b0a06160c92540a7814e1b5c55987810b42167c69b8e9302de0ed40218606814f0bcc00d88cf1376263416381f322c6071466e83cd079612142e784e107ea0d2a023d3831a06006c100801f23722acc1df8e7e803f30bc0008047004a007c0a8801b024a049c00882c71cfa0584076812b0ad238543a4828907e6100a00fc047004a004461780010036029c00f88c3141626d404e82c719ba3a4c1b58105019315cc70a8210803f029c1b38047004a0044617856d003e0ed46968a5f04a61d9c69282890d2e017420e886b10160414059cda505a6149c0b18e210929007e00880a7185e03b400f8104814f011c0128c2f01da006c03389c90daa282a033cab7004a0044000801b0ada0ed403380a91a5a094c8c58d25135a0fcc14486971cfa01741a5886b09c20fbc24a8073816638c2023cc2f041a03b400d820100e6011c0b081a9026e0494093815115660b1c1e683cb0f02167c27082a119ce04142de8e150e92180429d404781da30bc039836700360804015820d008e22b471c899f134a1e04559816f0542024427985bd1332064c3b18767086e1e3409d852f1335011e0768c2f00e6006c0a9820100020d7410680471186371450589b515660b1c1e583bf19ba3a4c043849d06ee0ada043c34b0ffa09e4389404781da30bc039801b04020ed410680ed008e029c0438104814f34dc74986d715662bbc0b78091027a26ba023cd37076a00ac076864b008e152c0bd81050afa1d9c7938395010e3da4303890b0502173400a84f30525021e2be8767072a38347938bc91a6e0ed40158609003626ec0438035050e243a039c01b0402029c03981771566049a053c01b132a26946f2899680e7034455b801b0402000400e80a9076a273c36b8ab319ba05bc749813c80cb272c7ab89c8809f0f8c937404b956600f61df926e803700f400d80a7000100f6027803d02aa006c0008323010a05140b680c900e6004201ec04f0036000419187bf010a038c1618065135604dc015864503a60a6c01e8b1100960aec3ef8e4700e219f40cc81d880cb006c191804f000202143858335025e229403281a2807b14742a18669031a00f431080e0810b09c4045404f803602140aa804f028a0cc41028011030204140648072830302140a3c203028e0042027c08502aa006c000804f0949051e0a6856d0439) (ReplayFast.packedGroup 6 0x1bb40b080850012150c07b8011248e00740fc80af09c20124a1784370c2e40148d0826706950026097870b01fe17dc59881610b7604540e481ad171e06f433e800901ea37cc01181c109522ab4284400980020cf4161807d0012065c6254045808a286c4e589ed0dda013c0088ff91b0a00742b983930722149c256936a809f40ec008402d8ae63fdc67f80bf00590116000833d007616ec2fb8ac124d201144fb89d5009e1a445148011010a15cc4bc8cff0e920b5c01640578002153c3df833d01f6012a027c5f7247a1d8c2b9804e809719f40a493af0e810116560803b0096011400085f7067a082c4e2808502be2e0402480e9037a2a0455189c3086e150c923942e80972b0401d80450095013e2fb92690ec61d948028393009e24fa025c0010bee2cc419e83050416271411287bf0a9e0b0c4e680fb00ee4ebc60c89c28077012c08b80ff024a00ec095404f88820482025cac1009627dc1008a1113aa286c0f7870b0bee49a40088da50c0a33fc1ef8526809700040218ac10096281c4f691010dda2f247788cbb18661d9c270838907220d2c25693c10a5d012e02180479582011605a80108087006c10589c51392060c4e5870b1f3a2f246198767173600cc79384c08017007405a8d85136e465416783c52102002c73e82208057135c1e140298036286c503801f8ada123a00dc2db0003007c000801a804b0e7c5274001800200940aa401b800200440a682030ada00a40a6801b005500a6000814d02da00a400f8011284a08fa01ec67d14bd00ae0738762805300040a3402580d22b1c255401f800205b400d819f02aa007c008802502da05340db8d0300e900960a684a503c200942d185a520b2013c270402595de129200fc00101ad00761e48028802734147dc400d94be1d8c2b989ea8003004c0128ac7001a007c07a801b026e000409781610352045c3c0878302d200ac00e815080570cd416381f3090a0164688401d801a045c00d8127026e0004097833503521e0c3c08169004a0d9c00f80f50056182400985bb060a00446c288f31dee252c1488215056e099c095831b00390096006801f003604dc07581730592010a00fc025041a006c00681370002004c2dd8ac70352045c01e8151040e339c0a88783026e04bc3c081690056182400d812702c204ac0ea90850102099410981cf16122064417801e807b2b1c01e8116804b003409b80eb05920094021c00d00260be411c4025801a006c0d481170f0600f40bb40018026009456380250036003409b800104da03d400981a9022e1e042cb85471a0605440f98d231a21009600d800d024e000407a801302e609d40a8911105f20572000c013004a2b1c0068117003606a40768127026e0584617800102a22acc3c082c702d20f2c673812b002239f46f7831b07fa0dc40618efd04ca0bba012c00d01d6004c0cd801b001a049c2a38c2f02a2379408b87ab004a16b40d78e6a804b0d7409c400d801a009400083d71a0649bc0714025808600944cb40278eb6157c08e851e804b010c0138025135622b4025403d807a1e0a021c00d008609b400682370001010e006800104da30bc10b401f84c6015c389400d804e004c2dd801b0086007c4568025135638e40018ab30f0205a4008809d1bde011c4ca803509c2208c826800d0696301c2bc86010ece12540988562801b00d4260886d1056138441184d9013a000c02280570af21c4c3b385050262046c2b1800d0929011e6f7809d15660d9c1828d0311e625844cd81f5129615cc7fb86992092149c05f85e2803f004c0218ac70022007c1b380270b7602747498d2d00ba011c4c9881511b627040f9834b058e0c3c421885902ca0f4c16280831a3239dc31e813d08bd011e6968e93013a1b5c6f787810b4a011c163803515322312023c8b112fa0d2c421804680bb34b4749809d158e00ac02e88db13820dac16380c913ed01761068d2d1d2602741b386090b761b5c5598def0f02169402e88b111e60d2c43d807b0209017674982c71532011200fc0431a06004c015801f060a0d9c30480270b763a4c11b80111a5a027404b801d8dae2acc6c287810b4a23cc0fa82910c6e1d1c3008a9905b21fc4023801d12bd013e7498f6920d20d2a021c043004e00944d588ad132e012e3cf80108087009c009804301523a4c54d897f002234b404e834b00962adc4d680f903e6458c17c8d1113aa05946c283328097027416c87ef0696210c2dd801b060a011c4ea87ab1f6e0f8c2d6879702e21b3434084c51e8e412a023c6d715661e042d283cf086a07c404f8e7708d618f2021c027002608340088043156e006c04e8cdd01523a4c54d89ad008a275417c81710dca1a0436784d2808b1b5c82c8086808700440138013041a006c04e80a91d2634b454d804b13aa1eac7db83e30b5a1e5c0b886cd222e28dc26240278036009c4d2401f9f6e01e200ec3a506d6206c0224013803a04dc009812f024a00446d3812a803b004c00d801f19ae0074021899f1186282c4da8987221a25b416380a9038a458c66e831301ba036c1628c0719ce1804298836b0d2e1d8c253870e80870074009801f19ae006c02188ad004a26544b089a5135625ec577824d03e616842cf8747151a1f12021c013003e00442b680a719ae02743b187670d321a041cb838f076a))) (q (q (ReplayFast.packedGroup 6 0x25e44b7896d067225a441a857d1e4e3e74260401d8002006c3858009116a27544e4803706aa26b40268921139617dc619803504b6007466f89c50306047c32f84c1006500de182816b1391009e0138adb006d020e00d8767109e14ba00ec1491c9e023c3b2813f139a272c2fc92410039009e45d802680eb270c4e29435139501ce5558e4e80cb15cc05e402793ee009c4e240378402007c4e4879f1415009e3cf89f08027071c3ee4009806e009c07580130012000417c81fb02ba2a44167815112a6070a01bc01300120be40398009004e00dc03a80650022020c04e8eed011215cc1b18eef17220dac4b889b9059e02e41084089800226c44f784d1156a34ca041c011138a27342b98b9080e700240138013006e019403940758012004c013807500f7066c3d585ad0a8e028496b8e6a80f315cc34c876280e7273c4dd82cf05f2243201bc01300120be40418009004e004c01b807900e601ec7768ac1002202740be8d8f08f6023c01c8613072615cc0a088a10696275c46c84f88107004c00482f9062e159c047407d942a27c4a1a89e080f7009c0098009006e01e43d580110a860be40be808f0ace15cca0089ef09e62f9a03cc027051501d6000802f08b2001a039c0270022027456089cb12b217dc61b87650af2007201bc0010f560cf41f189450bd210841c4847a8027009c0048013006e03ac0978127024a0584008812b0ad2003c2938289017e01d40328151059e39f410883f300e60f0426c4075800204ac0b080ff0156082467f844120a214ec0f4885908c22c7201bc013004e004403a8b13006e282c4e4896d13b627ac77685732092149c1b0860310fd00de000802700ea00dc03c8143075d01e60008011154e2ad401b4075800200dc0098027001200440068b1300ea282c4e4896d13d63bb441b86970d0241247fc8ff710c20dac1c480bb0ba6409c996821080eb00042338609002215b4553838904d241fc0418ef100ca01d4393869710ae0d2c1b5885105120bf422f91f50a4e3c5c911844c80eb27c44dd8527059e2a44526406580020cf41574037804e00440328ac1001a052432f80530ada3bc455381b504d23fdc29384ad05b20dac43085d304220b5444e836f085a41ea009c001006e009c093812501d603b40048011025615a40078527051201d40338151005e0b3c08a83f303be173400981350b9d01d60e48075015500de03c8037004e01ec0a1807c810f17342ce890a810b233c0684083916a273c4e280819ed2016203ec00106a63f4a03dc00100f20024033802e80f3006c076802700120044032807700f200340bc807a80ef000403a802e806f0004008803703ba003433e862b086e004403b901d13d501de0008011156a2a9a01bc02700ee03b40048011006e0194006807900f701ec029c053141501ee5608027002215b45538ef1036a0e4430290671b2e149c1b08c030a060d2c4db87470026022203cc9dd13c2336c4ed403780020d5c1f18b23208a00da03bc459000101d604d800080e70b3c6a7831101ba0732037c1830a4e2712033c3410001011630289688073272c3e889b6804f07fc004401d8036272c93487dc80130004004801d022e004401381a9024e2acc5e2817700de0492013c001003a045c0758009009a03d4013801d0022002402e802b8256045c0ac8124804f37440a8401d803a236c4ea8011005628a404e8eed0072197c4fb8573106e3fe4777886107120dac02289c1059e39f43a482110c060474013941920f500e68998a2314f21d9482585ff06da1d22015c001002200744ea80090c121c2c026899313ee15cc01c89c10056264c4e081f3059e27dc03389e716062a4451185271fb21a9421b862b01b206f40218c6b12f1019e4e082cf00d2388a01cc01d0012017401c40478002242483f40438002066c1a98547022500ae4fb81f3059e236c50881ef22c61d9c3b183930722043411391f300562b9a01cc00113ee07bc3b38389037500760238011003a010c03391930b4601cc1678f9b1b3200e426c8b1301b60842039c8b10f3e26ea033c0010012011c008804300ce01be19e8bb500d70004618808a80cf054c12c83bf00ce0f148c9859b1369019e000833d00ce255c03792571cfe2b440748b8121d6077487940438002004402380090c121c2c026804300ba01ac77785731ff240ec1c883630a4e12b4117890e80d745f495240698c8603dc079405d80020cf40428bb480870004026804316260172021c00100d20f447fc8389008501a6000833d001a19f40268bb500020cf45c190c5054a1bcc2e582fa80cf000419e806b076249fc984943880bb007c4da910d2101007e00d801e808f22d44e280110ae63fe481d826902020162022c00100871ac4813403b827614a2005c6d7209900260058009015603aa005c009008616ec0228a1b1396231c4db800b078a0b3c01d8c4e808b0024023804480773e6c55c803a808f3e3c02385f724d22b044e2801100b3006c7fc884f1fed010e00d80090086286c50389cb118e26dc8ca89ed22021bb466f88f718660b3c6cc86e10ece016417440438012010c022c9d527862702021c0090bee2aa47ce92691662010c05a80d5136a41f4167803b9fde084a004c045025603ac01d800101fe045c00481a911aa0c743c1400980020cf407f85f71662) (ReplayFast.packedGroup 6 0x22ec4fb89ed005227c44d88c370d221d9400d9059008100b600080070032000c0a9801d005e00b401980370036000c1b388c7140e440450a8bc90a061d9c7b480550b9900de0ce8ac10afa0022019c9e113ba484c61b402d8036000c1b388bb130627b44eb89eb036a27c45e98691207e160c3ee8764803b00041a9839d07ae108414b821e80330004001810508b2006408a8353073a00440e580bb006e0c0a00cc001000e1164001810501da0044042800f8ae6000c1b38c370a4e231c4ee844300f20162004c7670ec609a400183670d36111c04140078002000c1a9839d001203fc00c800f000d006600080031a0600ba004c001000618bc1a9839d01da0024007c19b0f7e479c21183db0221002638580111626181404989f6800f082408a400380120c8c001800f000e352415780010006003c00480071a920f8c01e832300321eac7db85e903fa238200cc009001e001c00e8003007a0044016856d03fe30dc0474007801e000c00480070032019c04f40198002001c00780030022002419180a1005e00a42b980190f56066c01985270ece10dc1c484711bbe0baa019c009001e028401480ed007100660008009001e0284014802f012200442b9835501da00cc01c80190a4e3b2c281800d0ece3c14010859d0d320e4c0634039802215cc385852700421812003c001001e000c00480071eee027a003c001001e000c00880090072001c01485730156006461b93948073000c07680ab00ee014a007c0010022002419180a3001e026c0d08096801f0004001801108b202ac01c806f022a01ec000812b024e0774092800f0ad202ec8ad8e130cfa1abc0fd8bd480df00040558459000601ec000801100ca1164055803903ba03b400680850cfa1a5c34c862b086e01bc3b38389072636c405d8ff7117627ac8fc808722c100e600080ab08b2000c008803901fe04ac08a807b1b2e0492029c01103620194042800d036a30dc34b869900a6231c4ee85031d963bbc04340398002116405580a3000601ec008807d00ea0194053800d036a30dc32f86970d32014c4db88c713ba00e408c87270c020a245a940ab83fe000a051c00100120c8c05090570002000c050854920a207a41f187f315ee022485e80a301fe07ec46a40a38036000400187f307c6022457b90bd02f202842a48011014e1eac2f480a2814f01942eb40a3999a4152050c0011eee000a013c983066e25a2001c00100120c8c0138003176902464c0832d135d00a68f18982803326ec196898c800700040018019005200bc00480270646050c023cfd3000100a60358028804f000c00c8009008e009c048408f92e60cdc4c640478002028c2dd80030032002410581a500d628e4171809f0356074419680aa805300641008009064609bc6da4027807a4dd419b81848007083400c8009011e009c0018ed3012e464c0148eef0dda3ad46f286d700163da4458878306961ff42258712805300a4004402780320282001c019004e023c05380470006232c4fb4003803245c490a8fdd000645ea023c0010a8e07740cd80470d5e18ac25c84bf0bda023406782490205029e000808f004e16ec10680190012082c0d580a7034a116405680ab0143028408b40ab95824e1c00d80ab147a313c1e28eef0dda4b6445985f71f1e059c3128912815b07444f3408f811e009a055c5730f3e46ca054c0010c962442053c1ab065e07b2013c00101460774013800906462e02051c0190402067456080110b36007c1074027803230bc10080a1004e0042050c17703d5027e07a832d02a1026e0a8832f025d024e3028057803e27aa01ec0f5066e04ba01bc1bd0359006600c8009006e04bc19b80f5064600f201bc001003203ac004803702a20cb407a804d278603fa01bc06b0002006408b812501262e0a00ec989066e25ba00cc001003a1efc0048323003200dc6a482e3005e151c0cd8b030226039408882bd0852109c48483bf0bba3aa201bc001003200743df80090646153c03580910022017404a8107006e19f40fe80570e760af43798088812b000403580490a8603dc923942f14de150c3df923516ce033c9af8ea3011902464c9833712f10066000801d0e160024191804d0122004404a8ed3012e15cc04d80750a4e0084022832f003202c44db409b8f7e330c33486cd0f021e0c2cb83bf08ee48d204bc9b1065e25a204ac0010a8e066c72a8aed012a05fc1fb89090a36340475440958002194c5764091803a023e0048323011701ac01eca87000100de5608763207615e44e280b113d900a64b2832f135900760048029003a352407682e3054e00ce4c3832d136900760008029003a1c2c004804d007a03b4017801115820064302803722fa00ca01eced3007a26d4197896c807b3bc465d808b065e22c401e89b6811732ec77888a512de00f66198364806f006c5608a1b03de270496889f70bee49a4803852f247a1262014c001001200a40088065006e00b43b38389204e02ec6d288bb003e27da01bc00100120c8c1528c6880672b4c4f5402d930e0cdc4b6402980020074004804d005a2b040088029003200cc00f8186806702c4508402d8002136c04484c7009a0b0c10683050ca230bc0088065006600dc4f58a0711861f0c0164037811e00f401b408980024d6c24940378a261bcc39f40338036)) (q (ReplayFast.packedGroup 6 0x48c0008005002a000c00882f919b6080a000c001002a000c0c880070032006c0a181b7040a07cc25286d7002e004c0048c7300510026023800302ea0c8c004814525da00fc704801c8037005400181b7094a00cc0314017800603c400a40078022001c005c0010006002c002400780060014008816d2076001400a80030002001c2a181910152004400c81b7094a19f434c8697002e01dc00d8049003e114428b80a51082120200fc01516261b5c82c8d850f0601b41df84e1004a4b341a5401b80f20232005c0e7001500660008003000e0644016806b005d005e00180df002b0004001819e801740ec0b6400183fe000c00284a5002200540778a5f040606e4000804d040a002c1bd802d00f600ba00ac00100161a940268021019a014c046400b800600140088001001606e407785ff14be080c02e829e8017000c000804d040a12ac252800700ba01a40db81091606000c0f983c50656010c06c8bec8003000c0088123000e006c00084a50016000c002816d0ae6008c091400b8006081400981db0092002c0dc837b005a0252005c54301ee147400987bf00ee016c06280150be6005c231819900e212fca1740018006004c3df8019007a14b400080ef03320fc400580030181002e2d5800b0f7e19a491a83ab006d006e001801b0022001c09185f7053e000c002812302da15cc01680950045006e003801b003d008e001816d17ea05d200fc003024617dc14f401b8016022a003c00300222c4c00284a5003e080a002c14d0007001c001801b000a004c03392ed00e6023200dc007003604bc08b8161000a000c01381510136008c0d481eb079a00cc07a81f3180e1214087863c8047001c00d812f004e054408b80050006004c01980f5031e07cc0a58077002200ac3df8189022a1f4c156878b0446114c9d7401b8036001400380030066009c6a4401b8036008c5148003000a009c008809d1382236c1b38033132607cc4fb885300b1008e0088027003600140018367006600c42b98ff920760d8c1348081004500c64f888bb1362106c6f78ab320b20f3426c89831362001c4b491f5180e339c31e86010a62036c318402f80760232013c0030026001c51980748037006c385801100472c4c00183670ae63fe430287630a4e4124256803880370014001803300622c4c00d89f7000a000c01989830d4a1c2c008801f1b0a27ac0c489d7007e00844d891f5006a01b448e402180ee120c044401b800e25a2002c0210036049c00280ff0006004c1ee837f046a095c003800300ce4bb41ee80130082057200dc1ff000b008400d800502ba045c0cb802101fe17dc08b800306ce2cc446a8dd319d2089200dc02101fe17dc08b800306ce049c10781a903d618d40b484d516363e7467488f2800b008408b8005004d00663df80770026002c017400580421efc00c81510256004407f85f70e920b44003812f03f2401c32f81611b0a00d403684e1000a14ec2b385750882031400d802302290066001801300320f5c00040278cbe008408b812b0452049200cc0070006433410f802d25da40c400c4021804e008400180070026019c1ee92ed0083009466a807c804f052402780070006008404c8d490eca2b0400887630af215dc1b38027008226244db81f30ac100c6001836703ce27da010c0030042013c02f810b004f2b046c7814900060d9c3b1876524d2490409f80408043009c00880210349009e56080030026013c008805700b61efc0188077000e1d8c3b3867d04d2009c07b851d0a864ebc00a804b0be6018420c8054804f013c02b870b000e041c010804500a2009c4fb89ed1306275c0ab8d85007e25344774057804222ec02b89f68063004400385670ae601942b685770af222ec4b4802713ee27b44c187bf018a275c742803080bf004c10f903100dd00862b980210ec500be01782c300be06643558222809f000c082807f009d01de1ec824b00ed01fe0018105002200862b9800306ce1d9c2938269004212b402c406d8b4a069a00dc01b00d900c600d8030800304cc000407d83c6000203dc7bb000101e6494800080ef3f1c0004075a04e0002039d03300010136026800080df441c000406795aa000202ac9150001014e94080008083006c3ee403da4ba000201dd073000100e600d878c806f2e04000403395620002017cacd000100b619e8000805328fc000401d8602000200cc3030001004e1ce8000801f075c000400b86a20002004c3530001001e00080030a6600040018353000e0064005800901fe04ac007819b0f7600bc58183590229003e0088003000e00640058009022e04ac0938367024a054c094801d02a1002e0008353073a2b541ee8fc720620a5c181841f01a618ea004c001000e006400180ed005a1eec0178009010a003c00d88bb130627dc4f6802900fd002600d80010032000c01687bb0b76001c1b380330026002450a8f6900161d9c3b1803b0f19002e00d80010006001c00c802d0b761eec0198587001226dc0178a1b142a41647b48989065a27740098367006e1d9400587dc806f1a642a993fd079a4daa004c001000e0064001802d0f7600bc2dd803300260024056401380e6233a004c0090b0e006c833844700060d9c01b86910eca381c009814e806f419c4c689bb088e07cc2fb8aa3163a401c22e87548067) (ReplayFast.packedGroup 1 0x100160042000c00700020be40028003002205b4101800d000a00442b6867d011a003c70940078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462265 : (runProg 6 (evenMask 217) (s2462265,get4 s2462265 0) p2462265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h107 h115 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462265 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,(R Z4137 u109 109),Z929,Z929⟩,(R u96 Z1618 96),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 Z296 7),Z3757,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,Z1847,Z2755⟩,⟨⟨Z554,(R Z3958 u106 106),Z554,Z554⟩,(R (R Z1320 u89 89) u122 122),Z2025,(R Z2854 u115 115)⟩,⟨⟨Z735,Z4036,Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),Z2343,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3505,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z984,Z4160,Z984,Z984⟩,(R u96 Z1635 96),Z2586⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3901,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),(R u6 Z1914 6),Z2777⟩,⟨⟨(R Z602 u5 5),Z3978,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1374 u89 89) u123 123),Z2060,Z2891⟩,⟨⟨(R u1 Z795 1),Z4056,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1510 96),Z2392,(R u96 Z3294 96)⟩⟩,⟨⟨⟨Z162,Z3606,Z162,Z162⟩,Z1034,Z1701,Z2684⟩,⟨⟨Z428,(R Z3922 u109 109),Z428,Z428⟩,(R u96 Z1204 96),(R u70 Z1950 70),Z2796⟩,⟨⟨(R u70 Z661 70),(R Z3998 u109 109),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,(R (R u107 Z2221 107) u123 123),Z2909⟩,⟨⟨Z849,Z4076,Z849,Z849⟩,Z1545,Z2450,Z3311⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3661,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1071 6),(R Z1768 u43 43),Z2703⟩,⟨⟨(R Z500 u43 43),Z3940,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1274,(R u71 Z1993 71),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z700 7),Z4016,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1420 96),(R (R Z2300 u61 61) u173 173),Z3178⟩,⟨⟨Z892,Z4109,Z892,Z892⟩,(R u96 Z1566 96),Z2473,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z949 u115 115),Z4142,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1622 96),Z2541⟩,⟨⟨(R u71 Z302 71),Z3817,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),Z1851,Z2759⟩,⟨⟨Z564,Z3964,Z564,Z564⟩,Z1333,Z2035,(R Z2858 u115 115)⟩,⟨⟨Z752,Z4041,Z752,Z752⟩,Z1481,Z2351,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3524,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4164,Z998,Z998⟩,(R u96 Z1639 96),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3905,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u6 Z1921 6),Z2782⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3982,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1379,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2895⟩,⟨⟨(R u1 Z804 1),Z4061,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R Z2408 u43 43),(R u96 Z3299 96)⟩⟩,⟨⟨⟨Z188,Z3611,Z188,Z188⟩,Z1043,Z1710,Z2688⟩,⟨⟨Z437,Z3926,Z437,Z437⟩,(R u57 Z1223 57),(R u7 Z1962 7),Z2804⟩,⟨⟨(R u70 Z670 70),Z4002,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1408 96),(R u107 Z2257 107),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z860,Z4082,Z860,Z860⟩,Z1550,(R (R Z2459 u64 64) u176 176),Z3320⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3668,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),Z1800,Z2712⟩,⟨⟨(R u107 Z519 107),Z3944,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1283,(R u71 Z2000 71),Z2821⟩,⟨⟨(R u7 Z706 7),(R Z4021 u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,Z2330,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨⟨Z898,(R (R Z4114 u106 106) u109 109),Z898,Z898⟩,Z1571,Z2479,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3471,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z4146,Z954,Z954⟩,(R u96 Z1626 96),Z2560⟩,⟨⟨(R u71 Z310 71),Z3866,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),Z1869,Z2764⟩,⟨⟨Z577,Z3970,Z577,Z577⟩,(R (R Z1345 u59 59) u155 155),Z2042,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u96 Z771 96),Z4046,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1490,(R (R Z2377 u106 106) u109 109),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3550,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1002,(R u1 Z1653 1),(R u51 Z2610 51)⟩,⟨⟨(R u1 Z376 1),Z3909,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1176,(R u70 Z1935 70),Z2786⟩,⟨⟨(R u6 Z641 6),Z3986,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u107 (R u105 Z2197 105) 107),Z2900⟩,⟨⟨(R u1 Z811 1),(R Z4066 u106 106),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1519 96),Z2416,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3635,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1053 u69 69),Z1731,Z2692⟩,⟨⟨Z446,Z3932,Z446,Z446⟩,(R u57 Z1231 57),(R u7 Z1973 7),Z2808⟩,⟨⟨(R u70 Z677 70),Z4008,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1412 96),Z2267,Z3098⟩,⟨⟨Z873,Z4087,Z873,Z873⟩,(R Z1557 u32 32),Z2463,Z3326⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z529,Z3948,Z529,Z529⟩,(R (R Z1293 u58 58) u154 154),Z2005,Z2834⟩,⟨⟨(R u71 Z720 71),Z4027,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,Z2334,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u51 Z905 51),(R Z4119 u106 106),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1576,Z2485,Z3388⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨(R (R Z976 u52 52) u148 148),Z4151,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1630 96),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3897,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2768⟩,⟨⟨Z590,Z3974,Z590,Z590⟩,(R (R Z1370 u89 89) u123 123),Z2049,Z2887⟩,⟨⟨(R u96 Z781 96),Z4051,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1502 u32 32),Z2384,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3598,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,Z1695,(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3916,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u96 Z1194 96),(R u70 Z1944 70),Z2791⟩,⟨⟨(R u6 Z648 6),Z3992,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1396 u32 32),(R u107 Z2205 107),Z2904⟩,⟨⟨(R u65 Z830 65),Z4072,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,(R Z2432 u109 109),Z3307⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3644,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),(R Z1745 u106 106),(R Z2696 u115 115)⟩,⟨⟨Z474,Z3936,Z474,Z474⟩,Z1237,(R u7 Z1978 7),(R u51 Z2812 51)⟩,⟨⟨(R u7 Z691 7),Z4012,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,Z2278,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z882,(R Z4104 u109 109),Z882,Z882⟩,(R u96 Z1562 96),Z2468,Z3352⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3750,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1100 70),Z1831,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3952,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1316 u89 89),Z2017,Z2841⟩,⟨⟨(R u71 Z727 71),Z4031,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1453 u61 61) u157 157),Z2339,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u51 Z916 51),(R Z4132 u109 109),(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1614 96),(R u57 Z2493 57),Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3427,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,(R Z4138 u109 109),Z935,Z935⟩,(R u96 Z1619 96),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 Z297 7),Z3810,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),Z1848,Z2756⟩,⟨⟨Z555,(R Z3961 u109 109),Z555,Z555⟩,(R Z1321 u122 122),Z2028,(R Z2855 u115 115)⟩,⟨⟨Z739,(R Z4037 u106 106),Z739,Z739⟩,(R Z1478 u125 125),Z2345,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3517,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,Z4161,Z988,Z988⟩,(R u96 Z1636 96),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3902,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R u6 Z1915 6),Z2778⟩,⟨⟨(R Z604 u5 5),Z3979,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1375,Z2061,Z2892⟩,⟨⟨(R u1 Z798 1),Z4058,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1511 96),Z2396,Z3295⟩⟩,⟨⟨⟨Z163,Z3608,Z163,Z163⟩,Z1035,Z1704,Z2685⟩,⟨⟨Z431,Z3923,Z431,Z431⟩,(R u96 Z1207 96),(R u70 Z1951 70),Z2797⟩,⟨⟨(R u70 Z664 70),Z3999,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,(R u107 Z2254 107),Z2910⟩,⟨⟨Z854,Z4078,Z854,Z854⟩,Z1546,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3317⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3663,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),(R u107 Z1777 107),Z2704⟩,⟨⟨Z506,Z3941,Z506,Z506⟩,Z1275,(R u71 Z1994 71),(R u51 Z2818 51)⟩,⟨⟨(R u7 Z701 7),Z4017,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R (R (R Z2301 u41 41) u61 61) u173 173),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z894,Z4110,Z894,Z894⟩,(R u96 Z1567 96),Z2474,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u115 115),Z4143,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1623 96),Z2547⟩,⟨⟨(R u71 Z303 71),Z3821,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),Z1852,Z2760⟩,⟨⟨Z574,Z3965,Z574,Z574⟩,Z1336,Z2038,Z2859⟩,⟨⟨(R Z760 u32 32),Z4043,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1486,Z2369,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨Z999,Z4165,Z999,Z999⟩,(R u1 Z1644 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3906,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1158,(R u6 Z1923 6),Z2783⟩,⟨⟨Z633,Z3983,Z633,Z633⟩,Z1383,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2896⟩,⟨⟨(R u1 Z806 1),Z4062,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R u107 Z2413 107),(R u96 Z3300 96)⟩⟩,⟨⟨⟨Z189,Z3613,Z189,Z189⟩,Z1045,Z1715,Z2689⟩,⟨⟨Z440,Z3929,Z440,Z440⟩,(R u57 Z1225 57),(R u7 Z1965 7),Z2805⟩,⟨⟨(R u70 Z673 70),Z4005,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,(R u107 Z2258 107),Z3052⟩,⟨⟨Z863,Z4083,Z863,Z863⟩,Z1552,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3670,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1806,Z2713⟩,⟨⟨(R Z521 u73 73),Z3945,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1286,(R u71 Z2002 71),(R u51 Z2823 51)⟩,⟨⟨(R Z709 u143 143),(R Z4023 u109 109),(R Z709 u143 143),(R Z709 u143 143)⟩,Z1431,Z2331,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z900,(R Z4115 u106 106),Z900,Z900⟩,Z1572,Z2482,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z972 u148 148),Z4148,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1627 96),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z311 71),Z3868,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R Z1874 u5 5),Z2765⟩,⟨⟨Z578,Z3971,Z578,Z578⟩,(R (R Z1346 u59 59) u155 155),Z2043,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z772,Z4047,Z772,Z772⟩,Z1491,(R (R Z2378 u106 106) u109 109),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3559,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,(R u1 Z1656 1),(R u51 Z2613 51)⟩,⟨⟨(R u1 Z379 1),Z3910,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1184 u32 32),(R u70 Z1938 70),Z2787⟩,⟨⟨(R u6 Z642 6),Z3987,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u107 (R u105 Z2198 105) 107),Z2901⟩,⟨⟨(R Z814 u145 145),(R Z4068 u109 109),(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1520 96),Z2418,Z3304⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3639,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1054 u69 69),(R (R Z1741 u97 97) u106 106),Z2693⟩,⟨⟨Z459,Z3933,Z459,Z459⟩,(R u57 Z1232 57),(R u7 Z1974 7),Z2809⟩,⟨⟨(R u70 Z679 70),Z4009,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1413 96),Z2268,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z875,Z4088,Z875,Z875⟩,(R Z1558 u32 32),Z2464,Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3743,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1095 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z532,Z3949,Z532,Z532⟩,(R (R Z1294 u58 58) u154 154),Z2011,Z2835⟩,⟨⟨(R u71 Z721 71),Z4028,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,Z2335,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u51 Z907 51),(R Z4120 u106 106),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1578,Z2486,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3495,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z4152,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1631 96),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z315,Z3898,Z315,Z315⟩,(R u71 Z1144 71),(R (R (R Z1903 u69 69) u97 97) u109 109),Z2770⟩,⟨⟨Z596,Z3975,Z596,Z596⟩,(R (R Z1371 u89 89) u123 123),Z2051,Z2888⟩,⟨⟨(R u96 Z784 96),(R Z4052 u106 106),(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1505 u32 32),Z2385,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3599,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),Z1696,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z421,(R Z3917 u106 106),Z421,Z421⟩,Z1196,(R u70 Z1946 70),Z2792⟩,⟨⟨(R u6 Z650 6),(R Z3993 u106 106),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1400 u32 32),(R u107 (R u105 Z2207 105) 107),Z2906⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4073,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1526,Z2435,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3645,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1065 6),Z1746,(R Z2697 u115 115)⟩,⟨⟨Z477,Z3937,Z477,Z477⟩,Z1269,(R Z1979 u167 167),(R u51 Z2813 51)⟩,⟨⟨(R u7 Z694 7),Z4013,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2280,(R Z3103 u123 123)⟩,⟨⟨Z884,Z4105,Z884,Z884⟩,(R u96 Z1563 96),Z2469,Z3353⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3752,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u70 Z1102 70),Z1837,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3955,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1317 u89 89) u122 122),Z2019,Z2846⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1454 u61 61) u157 157),Z2340,(R Z3210 u122 122)⟩,⟨⟨Z919,(R Z4133 u109 109),Z919,Z919⟩,(R u96 Z1615 96),(R u57 Z2496 57),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z947 u115 115),(R Z4139 u109 109),(R Z947 u115 115),(R Z947 u115 115)⟩,(R u96 Z1620 96),(R u57 Z2505 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3813,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),Z1849,Z2757⟩,⟨⟨Z558,(R Z3962 u109 109),Z558,Z558⟩,Z1322,Z2033,Z2856⟩,⟨⟨Z743,(R Z4039 u109 109),Z743,Z743⟩,(R (R Z1479 u89 89) u125 125),Z2346,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3519,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z990,Z4162,Z990,Z990⟩,(R u96 Z1637 96),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3903,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2780⟩,⟨⟨Z609,Z3980,Z609,Z609⟩,Z1377,Z2135,Z2893⟩,⟨⟨(R u1 Z800 1),Z4059,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2398,(R u96 Z3297 96)⟩⟩,⟨⟨⟨Z164,Z3609,Z164,Z164⟩,Z1039,Z1705,Z2686⟩,⟨⟨Z433,Z3924,Z433,Z433⟩,Z1212,Z1952,Z2802⟩,⟨⟨(R u70 Z667 70),Z4000,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1406 96),(R u107 Z2255 107),Z2911⟩,⟨⟨Z856,(R Z4079 u106 106),Z856,Z856⟩,Z1547,(R (R Z2457 u44 44) u176 176),Z3318⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3665,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),(R (R Z1795 u97 97) u115 115),Z2706⟩,⟨⟨(R u107 Z507 107),Z3942,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1277,(R u71 Z1997 71),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1425,(R (R (R Z2302 u41 41) u61 61) u173 173),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z896,Z4111,Z896,Z896⟩,(R u96 Z1569 96),Z2475,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z4144,Z951,Z951⟩,(R u96 Z1624 96),Z2548⟩,⟨⟨(R u71 Z308 71),Z3823,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),Z1860,Z2761⟩,⟨⟨Z575,Z3966,Z575,Z575⟩,Z1339,Z2039,Z2862⟩,⟨⟨(R Z763 u32 32),Z4044,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1487,Z2371,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3546,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4166,Z1000,Z1000⟩,(R u1 Z1647 1),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3907,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u6 Z1924 6),Z2784⟩,⟨⟨(R u6 Z635 6),Z3984,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1384,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2898⟩,⟨⟨(R u1 Z808 1),Z4063,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,(R u107 Z2414 107),Z3301⟩⟩,⟨⟨⟨Z190,Z3632,Z190,Z190⟩,Z1048,Z1716,Z2690⟩,⟨⟨Z442,Z3930,Z442,Z442⟩,(R u57 Z1226 57),(R u7 Z1967 7),Z2806⟩,⟨⟨(R u70 Z674 70),Z4006,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,(R u107 Z2259 107),Z3095⟩,⟨⟨Z866,Z4085,Z866,Z866⟩,Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3323⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3689,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1812,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z527,Z3946,Z527,Z527⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z2003 71),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z714 71),Z4024,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,Z2332,Z3198⟩,⟨⟨(R u51 Z902 51),(R Z4116 u106 106),(R u51 Z902 51),(R u51 Z902 51)⟩,Z1573,Z2483,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z973 u52 52) u148 148),Z4149,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1628 96),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z312 71),Z3895,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R Z1875 u5 5),Z2766⟩,⟨⟨Z579,Z3972,Z579,Z579⟩,(R (R Z1347 u59 59) u155 155),Z2045,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u96 Z775 96),Z4048,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1499,(R (R Z2380 u106 106) u109 109),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3581,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,(R u1 Z1659 1),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z382 1),Z3911,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1187 u32 32),(R u70 Z1940 70),Z2788⟩,⟨⟨(R u6 Z644 6),Z3988,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u107 (R u105 Z2200 105) 107),Z2902⟩,⟨⟨(R u65 Z821 65),Z4069,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1522 96),(R u107 Z2425 107),(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3641,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1057,(R (R Z1743 u97 97) u106 106),(R Z2694 u115 115)⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3934,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R u57 Z1234 57),(R u7 Z1976 7),Z2810⟩,⟨⟨Z682,Z4010,Z682,Z682⟩,(R u96 Z1414 96),Z2269,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z876,Z4089,Z876,Z876⟩,(R Z1559 u32 32),Z2465,Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3746,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1097 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z538,Z3950,Z538,Z538⟩,(R (R Z1295 u58 58) u154 154),Z2013,Z2836⟩,⟨⟨(R u71 Z723 71),Z4029,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1450 u61 61) u157 157),Z2336,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u51 Z911 51),(R Z4121 u106 106),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1579,Z2487,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3500,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,Z4158,Z978,Z978⟩,(R u96 Z1633 96),Z2580⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3899,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1146 71),Z1905,Z2771⟩,⟨⟨Z599,Z3976,Z599,Z599⟩,(R (R Z1372 u89 89) u123 123),Z2054,Z2889⟩,⟨⟨Z787,(R Z4054 u109 109),Z787,Z787⟩,(R u96 Z1508 96),Z2386,Z3292⟩⟩,⟨⟨⟨Z141,Z3602,Z141,Z141⟩,(R Z1027 u5 5),Z1698,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z424,(R Z3918 u106 106),Z424,Z424⟩,(R u96 Z1198 96),(R u70 Z1947 70),Z2793⟩,⟨⟨(R u6 Z651 6),(R Z3994 u106 106),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1402 96),(R u107 (R u105 Z2209 105) 107),Z2907⟩,⟨⟨Z845,Z4074,Z845,Z845⟩,Z1532,Z2437,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3647,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1067 6),(R u51 Z1749 51),(R Z2698 u115 115)⟩,⟨⟨Z480,Z3938,Z480,Z480⟩,Z1271,(R u71 Z1988 71),Z2814⟩,⟨⟨(R u7 Z695 7),Z4014,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1418 96),(R (R (R Z2297 u41 41) u61 61) u173 173),(R Z3104 u122 122)⟩,⟨⟨Z886,Z4106,Z886,Z886⟩,(R u96 Z1564 96),Z2470,Z3372⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3754,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1103 70),Z1839,Z2753⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3956,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1318 u89 89) u122 122),Z2022,Z2847⟩,⟨⟨(R u71 Z730 71),Z4033,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2341,Z3211⟩,⟨⟨Z925,(R Z4135 u109 109),Z925,Z925⟩,(R u96 Z1616 96),(R u57 Z2497 57),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z948 u115 115),Z4140,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u96 Z1621 96),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z301 71),Z3816,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),Z1850,Z2758⟩,⟨⟨Z560,Z3963,Z560,Z560⟩,Z1327,Z2034,(R Z2857 u115 115)⟩,⟨⟨Z746,Z4040,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),Z2348,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3521,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z992,Z4163,Z992,Z992⟩,(R u96 Z1638 96),(R Z2590 u113 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3904,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R u6 Z1920 6),Z2781⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3981,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1378,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2894⟩,⟨⟨(R u1 Z802 1),Z4060,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,(R Z2404 u43 43),Z3298⟩⟩,⟨⟨⟨Z187,Z3610,Z187,Z187⟩,Z1041,Z1707,Z2687⟩,⟨⟨Z434,Z3925,Z434,Z434⟩,(R u57 Z1220 57),Z1958,Z2803⟩,⟨⟨(R u70 Z668 70),Z4001,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1407 96),(R u107 Z2256 107),(R u57 Z2927 57)⟩,⟨⟨Z858,(R Z4081 u109 109),Z858,Z858⟩,Z1549,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3319⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3666,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1076 6),Z1799,Z2707⟩,⟨⟨(R u107 Z510 107),Z3943,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1280,(R u71 Z1999 71),Z2820⟩,⟨⟨(R u7 Z704 7),Z4020,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2329,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z897,Z4112,Z897,Z897⟩,(R u96 Z1570 96),Z2476,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z4145,Z952,Z952⟩,(R u96 Z1625 96),Z2551⟩,⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1126 7),Z1866,Z2762⟩,⟨⟨Z576,Z3969,Z576,Z576⟩,(R (R Z1344 u59 59) u155 155),Z2040,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u96 Z768 96),Z4045,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1488,(R (R Z2376 u106 106) u109 109),Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3547,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z4167,Z1001,Z1001⟩,(R u1 Z1650 1),(R u51 Z2607 51)⟩,⟨⟨(R u1 Z373 1),Z3908,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1170,(R u6 Z1925 6),Z2785⟩,⟨⟨(R u6 Z638 6),Z3985,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2899⟩,⟨⟨(R u1 Z809 1),Z4065,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 Z1518 96),(R u107 Z2415 107),Z3302⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3633,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1051 u69 69),Z1718,Z2691⟩,⟨⟨Z443,Z3931,Z443,Z443⟩,(R u57 Z1229 57),(R u7 Z1968 7),(R u51 Z2807 51)⟩,⟨⟨(R u70 Z676 70),Z4007,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,Z2266,Z3096⟩,⟨⟨Z868,Z4086,Z868,Z868⟩,(R Z1555 u32 32),Z2462,Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3690,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z528,Z3947,Z528,Z528⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z2004 71),Z2830⟩,⟨⟨(R u71 Z717 71),Z4025,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,Z2333,Z3204⟩,⟨⟨Z903,(R Z4118 u106 106),Z903,Z903⟩,Z1575,Z2484,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3489,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨(R (R Z975 u52 52) u148 148),Z4150,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1629 96),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z313 71),Z3896,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),Z1881,Z2767⟩,⟨⟨Z580,Z3973,Z580,Z580⟩,(R (R Z1348 u59 59) u155 155),Z2048,Z2886⟩,⟨⟨(R u96 Z777 96),Z4049,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1500,Z2382,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3583,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1013,Z1693,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z385 1),Z3912,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1189 u32 32),(R u70 Z1941 70),Z2790⟩,⟨⟨(R u6 Z647 6),Z3991,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u107 Z2203 107),Z2903⟩,⟨⟨(R u65 Z824 65),Z4070,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1523 96),(R u107 Z2427 107),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3642,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1060 6),(R (R Z1744 u97 97) u106 106),(R Z2695 u115 115)⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3935,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R u57 Z1235 57),(R u7 Z1977 7),(R u51 Z2811 51)⟩,⟨⟨Z686,Z4011,Z686,Z686⟩,Z1415,(R Z2275 u106 106),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z880,(R Z4102 u106 106),Z880,Z880⟩,(R u96 Z1561 96),Z2466,Z3351⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3749,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1099 70),Z1828,(R Z2750 u125 125)⟩,⟨⟨(R Z548 u140 140),Z3951,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1312,Z2016,Z2840⟩,⟨⟨(R u71 Z726 71),Z4030,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1451 u61 61) u157 157),Z2337,(R Z3208 u125 125)⟩,⟨⟨(R u51 Z913 51),(R Z4122 u106 106),(R u51 Z913 51),(R u51 Z913 51)⟩,Z1586,(R u57 (R u51 Z2490 51) 57),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3501,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,Z4159,Z981,Z981⟩,(R u96 Z1634 96),Z2583⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3900,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1912 6),Z2776⟩,⟨⟨(R Z601 u5 5),Z3977,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),Z2059,Z2890⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,(R u96 Z1509 96),Z2390,Z3293⟩⟩,⟨⟨⟨Z161,Z3603,Z161,Z161⟩,(R Z1028 u5 5),Z1699,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z425,(R Z3921 u109 109),Z425,Z425⟩,(R u96 Z1200 96),(R u70 Z1949 70),Z2794⟩,⟨⟨(R u6 Z653 6),(R Z3997 u109 109),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1403,(R u107 Z2214 107),Z2908⟩,⟨⟨Z847,Z4075,Z847,Z847⟩,Z1534,Z2444,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3651,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1069 6),(R u51 Z1752 51),Z2700⟩,⟨⟨(R Z496 u43 43),Z3939,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1272,(R u71 Z1991 71),Z2815⟩,⟨⟨(R u7 Z697 7),Z4015,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1419 96),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3158⟩,⟨⟨Z889,Z4108,Z889,Z889⟩,(R u96 Z1565 96),Z2471,Z3373⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3756,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,Z1846,Z2754⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z3957 u106 106),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1319 u89 89) u122 122),Z2023,(R Z2853 u115 115)⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),Z2342,Z3231⟩,⟨⟨Z926,(R Z4136 u109 109),Z926,Z926⟩,(R u96 Z1617 96),(R u57 (R u51 Z2499 51) 57),Z3424⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462265 ok2462265)
