import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 16107217008) (lf 29140078370853) (lf 29140078370853)) (lf 516155) (lf 68725718556701)) (node (node (lf 385041) (lf 3309863) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 16107315312) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412634141899923931268) (lf 6778806307)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187603) (lf 138550948364346) (lf 3557187603) (lf 3557187603)) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 52232641470535) (lf 132507057856689))) (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 12214919222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015575691422) (lf 8265136760400524181660)) (node (node (lf 1695903) (lf 3195187) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 131951596797976) (lf 7315365933) (lf 7315365933)) (lf 1646665) (lf 130307766132901)) (node (node (lf 100615985488019) (lf 3473749) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782372) (lf 136353669906516) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740248) (lf 16711868617) (lf 25233924152))) (node (node (node (lf 581639) (lf 3195157) (lf 581639) (lf 581639)) (node (lf 819750800968704134) (lf 15704580202) (lf 819750800968704134) (lf 819750800968704134)) (lf 5033730115) (lf 52232909938719)) (node (node (lf 5570207763) (lf 3359035) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 100067638165556) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 196819963920422)) (node (node (lf 10330428900450345598984) (lf 3244381) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 34638441930791) (lf 128657893703776) (lf 34638441930791) (lf 34638441930791)) (lf 123709085556937) (lf 9298240007368015970476)) (node (node (lf 14966841503) (lf 1105925) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 1117010369560772760) (lf 68726792364093))) (node (node (node (lf 630789) (lf 3244315) (lf 630789) (lf 630789)) (node (lf 97318121824393) (lf 12483436602) (lf 97318121824393) (lf 97318121824393)) (lf 55531042021443) (lf 53332690051105)) (node (node (lf 29139004497941) (lf 3391811) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 1117024664621220008)) (node (node (lf 10404368998033204142098) (lf 3506533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 1744981) (lf 909359)) (node (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 999920078253801626) (lf 770110)))) (node (node (node (node (lf 548871) (lf 3293443) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 516143) (lf 105181121517887267174711324)) (node (node (lf 647175) (lf 3457321) (lf 647175) (lf 647175)) (node (lf 1053944578930204834) (lf 16912621692) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 7181459523)) (node (node (lf 47830433718291) (lf 3260747) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 123158724870216) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 68726792478821)) (node (node (lf 10805813403) (lf 3457393) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 1540278906820018198) (lf 9445818464107210014896))) (node (node (node (lf 73733) (lf 3260685) (lf 73733) (lf 73733)) (node (lf 2751782947) (lf 13422878792) (lf 2751782947) (lf 2751782947)) (lf 4228325425) (lf 1826911)) (node (node (lf 139273) (lf 3375413) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 129757943210148)) (node (node (lf 7895918115861830975622) (lf 3408215) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11363464596172608667668) (lf 125358687682646) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412361) (lf 132507057873125)) (node (node (lf 6375596059) (lf 3539321) (lf 6375596059) (lf 6375596059)) (lf 34638710399027) (lf 16711950549) (lf 141303956185273))) (node (node (node (lf 1630343) (lf 3211543) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 16644104312) (lf 22542605918217) (lf 22542605918217)) (lf 5570617411) (lf 6376054815)) (node (node (lf 3422773267) (lf 3522875) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 132506789388457)) (node (node (lf 12416393367) (lf 3318163) (lf 12416393367) (lf 12416393367)) (node (lf 11437260579666835947558) (lf 128658162139236) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8855378520966094717072) (lf 7584211051)) (node (node (lf 53328528793625) (lf 1187845) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 52233044189267) (lf 1711436585126035516))) (node (node (node (lf 9887797121271134814212) (lf 3178785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 14228267092) (lf 128104984289445) (lf 128104984289445)) (lf 55531042086981) (lf 1585320401457348640)) (node (node (lf 83417800140907063963435012) (lf 3195205) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 59930565173323)) (node (node (lf 120407060603027) (lf 3424615) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 51132995510293) (lf 131957436268718)) (node (node (lf 3422871587) (lf 14228168788) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 53332555816989) (lf 141304224751857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 4228341791) (lf 139103322218715)) (node (node (lf 9961593105864873607174) (lf 3244331) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 5302198343) (lf 59930162520101)) (node (node (lf 47832446984211) (lf 3178833) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538930286643) (lf 136352864600136) (lf 33538930286643) (lf 33538930286643)) (lf 7449731147) (lf 68726792478765)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 122060220711062) (lf 9445818463007429755056))) (node (node (node (lf 1122437) (lf 3211535) (lf 1122437) (lf 1122437)) (node (lf 3154436131) (lf 14362402902) (lf 3154436131) (lf 3154436131)) (lf 11806195463340117327904) (lf 53332690034719)) (node (node (lf 1187977) (lf 3506485) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 1477220814650114056) (lf 7449894983)) (node (node (lf 31337759301653) (lf 3539287) (lf 31337759301653) (lf 31337759301653)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051498) (lf 16711852185) (lf 2072811))) (node (node (node (lf 79791760605864921497911300) (lf 3375385) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 10201735192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 10403094675) (lf 3375425) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 6789122479188201341064) (lf 3440993) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579116744491030) (lf 131957099724906) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5704933395) (lf 7584211023)) (node (node (lf 6509830173) (lf 10201636888) (lf 6509830173) (lf 6509830173)) (lf 68723570860061) (lf 52232909905995) (lf 16980484317))) (node (node (node (lf 1286277) (lf 3326241) (lf 1286277) (lf 1286277)) (node (lf 8560118005452542083208) (lf 14630920282) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111478853827) (lf 15101305041)) (node (node (lf 117108257235091) (lf 3162439) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 100344827939109294114947140) (lf 61030076801067)) (node (node (lf 1286173) (lf 3359083) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 12544200348022960848916) (lf 62129856946225)) (node (node (lf 87650737709102135901454371) (lf 14630821978) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 851282596235411612) (lf 68725718605901) (lf 141304157634800)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 121510733455517)) (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 98530627489893313900199942) (lf 1603340847750594596)) (node (node (lf 84023517546408279781031942) (lf 3227987) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661834773) (lf 123159530176596) (lf 33538661834773) (lf 33538661834773)) (lf 14027448523) (lf 68727060930637)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 14430150809) (lf 203416228479026))) (node (node (node (lf 1105927) (lf 3326223) (lf 1105927) (lf 1105927)) (node (lf 100616656707747) (lf 15033491552) (lf 100616656707747) (lf 100616656707747)) (lf 1441185969377509408) (lf 6510338127)) (node (node (lf 1204243) (lf 3424567) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 128654135607336) (lf 3288719403) (lf 3288719403)) (lf 128107132035269) (lf 196819964149830)) (node (node (lf 31338296188949) (lf 3490139) (lf 31338296188949) (lf 31338296188949)) (node (lf 101167217803412) (lf 131956025983066) (lf 101167217803412) (lf 101167217803412)) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 16711753881) (lf 1925307))) (node (node (node (lf 237585) (lf 3490073) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 12080783412) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 3506497) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (lf 1053962173398221003) (lf 1117024664621449416)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465954168982) (lf 138554572243056) (lf 104465954168982) (lf 104465954168982)) (lf 5839151123) (lf 7449960495)) (node (node (lf 725166411895472272) (lf 12080685108) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107757) (lf 12765570287955624935450) (lf 1153060608667254972))) (node (node (node (lf 1679517) (lf 3227941) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 15302008932) (lf 58827831877675) (lf 58827831877675)) (lf 125907840344261) (lf 9445746397716005126304)) (node (node (lf 99516339658901) (lf 3375433) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 125356808634426) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832771277) (lf 13355938164155175485482)) (node (node (lf 6241361947) (lf 3178861) (lf 6241361947) (lf 6241361947)) (lf 3825639449) (lf 14295802005) (lf 1657386792662171696)) (node (node (lf 1351717) (lf 15301910628) (lf 1351717) (lf 1351717)) (lf 1135011022027194524) (lf 53332555767837) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 4228309039) (lf 105180088500219139439820828)) (node (node (lf 647185) (lf 3375401) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 16643981329) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 876643)) (node (node (lf 7822230220957683957892) (lf 3539273) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 116561655005256) (lf 3959873587) (lf 3959873587)) (lf 1695823) (lf 68727060930667)) (node (node (lf 6241361941) (lf 3375473) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 52232641372183) (lf 141303419314353))) (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 12482723847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228358201) (lf 9298167940976811278492)) (node (node (lf 1695919) (lf 3227955) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 3490133) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782356) (lf 138552693194836) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 110016824881924623630434348)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 1116994424628641944) (lf 14430052505) (lf 25233924152))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 16107044871) (lf 819750800901554310) (lf 819750800901554310)) (lf 5570601027) (lf 6376087631)) (node (node (lf 1812127763) (lf 3391803) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 102266661453876) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 1612349146315407398)) (node (node (lf 10330428900450345582600) (lf 3277149) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 34638307680295) (lf 131956428636256) (lf 34638307680295) (lf 34638307680295)) (lf 132506252353741) (lf 9298226494919463764140)) (node (node (lf 8191210140627843104918) (lf 1089543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124077) (lf 1117015867253129368) (lf 208915598770268))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 13422362641) (lf 128104984289447) (lf 128104984289447)) (lf 46734412161093) (lf 53332689952801)) (node (node (lf 46731190542357) (lf 3457347) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719401) (lf 123157516910646) (lf 3288719401) (lf 3288719401)) (lf 7315497035) (lf 1925227)) (node (node (lf 10404369013426366930962) (lf 3539301) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3825655861) (lf 51132995625029) (lf 132507192090831)) (node (node (lf 3422855203) (lf 13422362629) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 1810525) (lf 7382745150)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 139271) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516127) (lf 105181121531399715324264476)) (node (node (lf 385055) (lf 3522857) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47833655337027) (lf 7181459491)) (node (node (lf 30238650343447) (lf 3293515) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 125357748158536) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 59930565189709)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (lf 101717107974313) (lf 1540282755446259734) (lf 8892402629997261095088))) (node (node (node (lf 172037) (lf 3293453) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 14227767303) (lf 30239724216359) (lf 30239724216359)) (lf 4228325409) (lf 53332690034775)) (node (node (lf 270353) (lf 3391797) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 1477224663142154308) (lf 127558718357668)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 128657222615126) (lf 103916265447589) (lf 103916265447589)) (lf 62127843434569) (lf 139104396091627)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 15101239449) (lf 17249018041))) (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 16912449543) (lf 31339370061863) (lf 31339370061863)) (lf 6644359235) (lf 105784551419033653416149022)) (node (node (lf 5570256915) (lf 3178813) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 10268876937) (lf 3342687) (lf 10268876937) (lf 10268876937)) (node (lf 11437260579666835947542) (lf 131956697071716) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5839167571) (lf 925807)) (node (node (lf 6509830175) (lf 1089553) (lf 6509830175) (lf 6509830175)) (lf 33539064504349) (lf 52233044189259) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3211553) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 14362001425) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 12986944728738600452128)) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703085) (lf 136351656640566) (lf 7583703085) (lf 7583703085)) (lf 6241755205) (lf 59930565173291)) (node (node (lf 120407194820755) (lf 3457383) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 1531274456545771588) (lf 131407344681134)) (node (node (lf 6644097059) (lf 14362001413) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 51133398294605) (lf 141304224751841)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 4228309039) (lf 123709890977949)) (node (node (lf 1302673) (lf 3260715) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 109961363914776) (lf 4094009387) (lf 4094009387)) (lf 5839069255) (lf 55531981545509)) (node (node (lf 47832447049751) (lf 3211601) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638579237) (lf 138551887888456) (lf 31339638579237) (lf 31339638579237)) (lf 6375989319) (lf 68727060930661)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 15101255893) (lf 811091))) (node (node (node (lf 1220741) (lf 3244303) (lf 1220741) (lf 1220741)) (node (lf 3691307043) (lf 14630469639) (lf 3691307043) (lf 3691307043)) (lf 1441185969646010416) (lf 53332690001999)) (node (node (lf 1319057) (lf 3522869) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 1477224663142154248) (lf 7449894951)) (node (node (lf 18143619768329) (lf 3359067) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192781) (lf 139104396091621)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 16711950537) (lf 2072795))) (node (node (node (lf 6198790635083801870468) (lf 3408153) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920724719606218145828) (lf 11274616849) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 10403111059) (lf 3408193) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 136905372803241)) (node (node (lf 1269787) (lf 3473761) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 136355146301546) (lf 105015777091735) (lf 105015777091735)) (lf 50033618214979) (lf 7584210991)) (node (node (lf 6509830169) (lf 11274616837) (lf 6509830169) (lf 6509830169)) (lf 4094074925) (lf 52232909905947) (lf 16980484285))) (node (node (node (lf 1417349) (lf 3457315) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123400) (lf 15033171985) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907571876035) (lf 17248821469)) (node (node (lf 99516339626131) (lf 3211591) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 117660227125306) (lf 132503030849705) (lf 132503030849705)) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 3391851) (lf 2214830107) (lf 2214830107)) (lf 66524279136297) (lf 1531274456545656852) (lf 62129856716849)) (node (node (lf 11208532131) (lf 15033171973) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913260) (lf 68725718605853) (lf 141304157634784)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 105015844192430) (lf 139103322218709)) (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 1603336999258325028)) (node (node (lf 100615582834835) (lf 3375445) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140480991253) (lf 125358553464916) (lf 29140480991253) (lf 29140480991253)) (lf 14966989007) (lf 68727060930605)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 15101255881) (lf 2039929))) (node (node (node (lf 73735) (lf 3490067) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 15301640199) (lf 100617059377319) (lf 100617059377319)) (lf 1441184869865881632) (lf 6510338079)) (node (node (lf 1543675923) (lf 3473719) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 131952670539816) (lf 3288719399) (lf 3288719399)) (lf 15638012101) (lf 196819964149798)) (node (node (lf 84626873552489231146975240) (lf 3539291) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103366241058964) (lf 136354072559706) (lf 103366241058964) (lf 103366241058964)) (lf 101553901350691461298487312) (lf 139104396091565)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 12819341499) (lf 1117015867253227720) (lf 1794235))) (node (node (node (lf 368657) (lf 3522841) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 12214255633) (lf 97318121824421) (lf 97318121824421)) (lf 55530236715075) (lf 1004422578034032798)) (node (node (lf 46730922074131) (lf 3522881) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 1117024664621449384)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (node (lf 101167352037526) (lf 138555109113976) (lf 101167352037526) (lf 101167352037526)) (lf 6107586627) (lf 7449960527)) (node (node (lf 1008894837821505680) (lf 12214255621) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107741) (lf 12765561280206010400794) (lf 7449862207))) (node (node (node (lf 1679533) (lf 3309861) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 15704342545) (lf 58827831894059) (lf 58827831894059)) (lf 125908377215173) (lf 827491)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (lf 15906513101) (lf 15906726091)) (node (node (lf 2214830101) (lf 3195245) (lf 2214830101) (lf 2214830101)) (lf 8120639541) (lf 121510330671253) (lf 1657386792661942320)) (node (node (lf 29139809902627) (lf 15704342533) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 68725987057741) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 4228309023) (lf 105181121531399715726983196)) (node (node (lf 253959) (lf 3408169) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 16644186232) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 811075)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 117661166649416) (lf 3691405347) (lf 3691405347)) (lf 5436465227) (lf 62129722712141)) (node (node (lf 6241624093) (lf 3408241) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 1540282755446358086) (lf 132506789224625))) (node (node (node (lf 873787397950718084) (lf 3195149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (lf 4228358193) (lf 9298154428528259072156)) (node (node (lf 927837191354318982) (lf 3277107) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 118209782210711) (lf 3539285) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363446580124630417428) (lf 119861129461846) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 110016824868412175078228012)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (lf 1116994424494424216) (lf 16711868569) (lf 25233924152))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 16107233392) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 6376087583)) (node (node (lf 3422740499) (lf 3440955) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 109963242962996) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 136905372803301)) (node (node (lf 10268893333) (lf 3342685) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 136354475212896) (lf 30239992635415) (lf 30239992635415)) (lf 132506252353737) (lf 1957999)) (node (node (lf 1318945) (lf 1106053) (lf 1318945) (lf 1318945)) (lf 4094124061) (lf 1117015867118911640) (lf 208915598770236))) (node (node (node (lf 630813) (lf 3522845) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 13422960712) (lf 128105521160359) (lf 128105521160359)) (lf 55530505183301) (lf 53332555735073)) (node (node (lf 46732801155093) (lf 3490115) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 125356540198966) (lf 7583703087) (lf 7583703087)) (lf 5436448837) (lf 61030211084363)) (node (node (lf 120407194837147) (lf 3359079) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 51132995624981) (lf 132507192090799)) (node (node (lf 6644080675) (lf 13422862408) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 53332555817045) (lf 7382745150)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 1187847) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228341815) (lf 123709890978005)) (node (node (lf 647199) (lf 3162411) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 4899528771) (lf 1876069)) (node (node (lf 47830836387863) (lf 3342667) (lf 47830836387863) (lf 47830836387863)) (node (lf 92484965266054652776169490) (lf 128656283091016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5302214727) (lf 59930565189677)) (node (node (lf 12684861595) (lf 3506545) (lf 12684861595) (lf 12684861595)) (lf 101717107974297) (lf 12617996332616565440534) (lf 9445818464107209818288))) (node (node (node (lf 303109) (lf 3326221) (lf 303109) (lf 303109)) (node (lf 3154452519) (lf 14228185172) (lf 3154452519) (lf 3154452519)) (lf 4228259873) (lf 53332690034767)) (node (node (lf 401425) (lf 3424565) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 129757741613220)) (node (node (lf 18143619768341) (lf 3473751) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192783) (lf 139104127639781)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 16711852233) (lf 16712016057))) (node (node (node (lf 79790579942186610048679940) (lf 3277079) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 16912539772) (lf 26940786663433) (lf 26940786663433)) (lf 97322144410151951708749891) (lf 123710025195735)) (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 136904835899561)) (node (node (lf 12416393365) (lf 3375457) (lf 12416393365) (lf 12416393365)) (node (lf 11437233557518980268054) (lf 136354743648356) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6107603027) (lf 7584211023)) (node (node (lf 2214830105) (lf 1187973) (lf 2214830105) (lf 2214830105)) (lf 68723570860085) (lf 52233044189211) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3277089) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 14362484822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 1585320401457250336)) (node (node (lf 83418980840616371454885892) (lf 3293509) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583703081) (lf 138550679928886) (lf 7583703081) (lf 7583703081)) (lf 7315497029) (lf 59930564976683)) (node (node (lf 837756402579759250) (lf 3506535) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655833) (lf 1531274456545771540) (lf 1974385)) (node (node (lf 3422904355) (lf 14362386518) (lf 3422904355) (lf 3422904355)) (lf 139100905971885) (lf 68725718605909) (lf 141304224686305)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 4228309023) (lf 121510733455565)) (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 5839052867) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 3260753) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638579221) (lf 117661971955796) (lf 31339638579221) (lf 31339638579221)) (lf 7449731143) (lf 62129722662989)) (node (node (lf 12684861589) (lf 3473779) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 14430150857) (lf 811059))) (node (node (node (lf 1351813) (lf 3260687) (lf 1351813) (lf 1351813)) (node (lf 3691372583) (lf 14630838362) (lf 3691372583) (lf 3691372583)) (lf 1441185969646010400) (lf 6510338135)) (node (node (lf 1450129) (lf 3359031) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142137864) (lf 6644359207)) (node (node (lf 31338296188951) (lf 3391835) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366442524836) (lf 125358956118106) (lf 103366442524836) (lf 103366442524836)) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 15101141145) (lf 2072763))) (node (node (node (lf 7379382255801213173892) (lf 3424537) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 11275477032) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1613893) (lf 123710025162911)) (node (node (lf 84672462880915) (lf 3440961) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 132506789159081)) (node (node (lf 32437539397651) (lf 3490145) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642742935) (lf 138554169589866) (lf 105015642742935) (lf 105015642742935)) (lf 6107619411) (lf 909419)) (node (node (lf 87046200935750735069642768) (lf 11275378728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094074909) (lf 12765570287955625001034) (lf 16980353213))) (node (node (node (lf 1679493) (lf 3178789) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034107016) (lf 15033573472) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840311491) (lf 15101206689)) (node (node (lf 117108525670547) (lf 3227975) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 15906480331) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3441003) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 14832804037) (lf 62129722499121)) (node (node (lf 11476967587) (lf 15033475168) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913244) (lf 53332555767885) (lf 141304157569248)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 105015844192414) (lf 139103322218701)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 927851487757353094) (lf 1603340847750348836)) (node (node (lf 100615985504407) (lf 3391829) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638464533) (lf 128657088397396) (lf 31339638464533) (lf 31339638464533)) (lf 16040730831) (lf 68726792429645)) (node (node (lf 2214846491) (lf 3375481) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 16711950551) (lf 3080313))) (node (node (node (lf 188423) (lf 3522835) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 15301927012) (lf 100617059360931) (lf 100617059360931)) (lf 1597507) (lf 52232909938767)) (node (node (lf 1812111379) (lf 3506487) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 136350717116456) (lf 4228259887) (lf 4228259887)) (lf 15638077641) (lf 1612349146315407398)) (node (node (lf 10330428900450345598996) (lf 3178845) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 132505178595529) (lf 139104127590605)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 1008923978503880856) (lf 138554170359994))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 12215001142) (lf 128104447402149) (lf 128104447402149)) (lf 46734412128323) (lf 1843297)) (node (node (lf 46731190509587) (lf 3547567) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (lf 5436448843) (lf 1080992018976014504)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 6107586579) (lf 7449960495)) (node (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 12765570287405265141786) (lf 901214))) (node (node (node (lf 918828892453732484) (lf 3211559) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 15704662122) (lf 58827831861283) (lf 58827831861283)) (lf 125908377247941) (lf 7181475939)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 31339638497305) (lf 120960574849172) (lf 1657386792527724592)) (node (node (lf 55528088969251) (lf 15704563818) (lf 55528088969251) (lf 55528088969251)) (lf 4228341815) (lf 68725987057693) (lf 3195139))))) (node (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 516151) (lf 105181121531399715726917660)) (node (node (lf 385031) (lf 3424553) (lf 385031) (lf 385031)) (node (lf 1053944579064430763) (lf 16912449553) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412670172896167501956) (lf 811043)) (node (node (lf 30238247673875) (lf 3195211) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 119860189937736) (lf 3691405331) (lf 3691405331)) (lf 5436465223) (lf 62129722712109)) (node (node (lf 85837127663781805736280084) (lf 3441009) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639513) (lf 1540282755446358038) (lf 9445818464107210014928))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 13422362631) (lf 30239321546787) (lf 30239321546787)) (lf 4228358177) (lf 9298167940976408625308)) (node (node (lf 1187857) (lf 3309875) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 44535120453641) (lf 129757943210180)) (node (node (lf 6715326495144419672198) (lf 3359063) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464594523139899412) (lf 123159664394326) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 110016824881924623227781164)) (node (node (lf 4228112411) (lf 3506553) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 15101239497) (lf 17249018089))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 16643981319) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 6376054863)) (node (node (lf 5570224147) (lf 3506491) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 132506789388489)) (node (node (lf 10805780631) (lf 3277151) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 138553498501216) (lf 34638307581975) (lf 34638307581975)) (lf 8265082710607389065360) (lf 7584211051)) (node (node (lf 2214846489) (lf 139269) (lf 2214846489) (lf 2214846489)) (lf 8389107771) (lf 1794139) (lf 208915598639164))) (node (node (node (lf 630829) (lf 3522847) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 14227767313) (lf 101716705222821) (lf 101716705222821)) (lf 55531042054213) (lf 1585320401457348688)) (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703017) (lf 128655075131446) (lf 3288703017) (lf 3288703017)) (lf 6241787981) (lf 61030211084331)) (node (node (lf 102814874558611) (lf 3408231) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 46734814781461) (lf 131957436268750)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 68725987057755) (lf 7382745150)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 4228341807) (lf 123709890977997)) (node (node (lf 647215) (lf 3195179) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 100065759117336) (lf 3288703019) (lf 3288703019)) (lf 47834058006599) (lf 59930162520133)) (node (node (lf 47832447000599) (lf 3457357) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 68726792478797)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (lf 136901614297269) (lf 14430036119) (lf 9445818464106941382832))) (node (node (node (lf 565253) (lf 3162383) (lf 565253) (lf 565253)) (node (lf 3691323431) (lf 14362001415) (lf 3691323431) (lf 3691323431)) (lf 4094042145) (lf 6510338139)) (node (node (lf 663569) (lf 3473717) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 13745439023113) (lf 3490135) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 136353804124246) (lf 101716973625493) (lf 101716973625493)) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 14295834777) (lf 140754200363192))) (node (node (node (lf 79791760533807327459983364) (lf 3326231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 10200743953) (lf 26940786647049) (lf 26940786647049)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (lf 12175328519692063694914) (lf 128108474212521)) (node (node (lf 12416458905) (lf 3408225) (lf 12416458905) (lf 12416458905)) (node (lf 11437260579666835849238) (lf 138553766936676) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5704933443) (lf 7584210991)) (node (node (lf 53328528777241) (lf 10200743941) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 51133398278171) (lf 17249050861))) (node (node (node (lf 1679505) (lf 3293473) (lf 1679505) (lf 1679505)) (node (lf 8560081976655523119240) (lf 14630469649) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681115943859833552900) (lf 1585320401323032608)) (node (node (lf 99516071190675) (lf 3342661) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 109963645616186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7315628109) (lf 61030076801099)) (node (node (lf 981871590655615122) (lf 3539303) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639543) (lf 1531270608053633044) (lf 62129856946257)) (node (node (lf 6644129827) (lf 14630469637) (lf 6644129827) (lf 6644129827)) (lf 139100905971869) (lf 51133398294557) (lf 141303956250849)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 139103053766869)) (node (node (lf 1695889) (lf 3326251) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 5839118407) (lf 1603340847750594628)) (node (node (lf 84023517438318590189256710) (lf 3342673) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834789) (lf 119860995244116) (lf 33538661834789) (lf 33538661834789)) (lf 7449862223) (lf 62129722662957)) (node (node (lf 14832345237) (lf 3506547) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 16711868629) (lf 679987))) (node (node (node (lf 1613957) (lf 3293455) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 15033171975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969645944864) (lf 53332690001951)) (node (node (lf 1712273) (lf 3408183) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 14027399365) (lf 7449665575)) (node (node (lf 18143619751945) (lf 3440987) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366442524820) (lf 128657491050586) (lf 103366442524820) (lf 103366442524820)) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 16711950489) (lf 1925339))) (node (node (node (lf 7379454313395251101828) (lf 3473689) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 12080021521) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 42336097181763) (lf 122610245099727)) (node (node (lf 1220629) (lf 3473729) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 138550545711156) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 136904835670185)) (node (node (lf 50029725442067) (lf 3514795) (lf 50029725442067) (lf 50029725442067)) (node (lf 104465954168998) (lf 136355548954736) (lf 104465954168998) (lf 104465954168998)) (lf 5839151171) (lf 7449960527)) (node (node (lf 123705863954589) (lf 12080021509) (lf 123705863954589) (lf 123705863954589)) (lf 8389107765) (lf 12765570287955625000986) (lf 141304224653533))) (node (node (node (lf 1417373) (lf 3195173) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15301640209) (lf 1400875) (lf 1400875)) (lf 125908377182403) (lf 17248821409)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 797232803100295312) (lf 123157785346106) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027432133) (lf 13355938164705535279146)) (node (node (lf 4093878299) (lf 3457387) (lf 4093878299) (lf 4093878299)) (lf 3825639465) (lf 14832803989) (lf 1657386792662171728)) (node (node (lf 93469629776035) (lf 15301640197) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429847708) (lf 68725987057749) (lf 141303889133792)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 12214255623) (lf 125906229502117) (lf 125906229502117)) (lf 105015844126878) (lf 139103322218653)) (node (node (lf 1433759) (lf 3162419) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 128653061865496) (lf 7315234853) (lf 7315234853)) (lf 963883583311200390) (lf 130307766132933)) (node (node (lf 118209782161559) (lf 3424597) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538661720085) (lf 131955623329876) (lf 33538661720085) (lf 33538661720085)) (lf 16040714443) (lf 68726792429613)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (lf 1116994424628740264) (lf 15101255833) (lf 25233924152))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 15704342535) (lf 783718705347707014) (lf 783718705347707014)) (lf 4765294659) (lf 6376087639)) (node (node (lf 3422724115) (lf 3522871) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 138549740404776) (lf 7449485359) (lf 7449485359)) (lf 8560226109437932765320) (lf 196819158614054)) (node (node (lf 10330428896601853558792) (lf 3195229) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1499191) (lf 125359358771296) (lf 1499191) (lf 1499191)) (lf 132506252353743) (lf 139104127590573)) (node (node (lf 14966579351) (lf 57349) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 1117015867253227672) (lf 2072701))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 101716705222823) (lf 12482723857) (lf 101716705222823) (lf 101716705222823)) (lf 55530505150531) (lf 53332690051153)) (node (node (lf 46732801122323) (lf 3359043) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 1117020815994978472)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 102157552558725185994768402) (lf 909391)) (node (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 14967087323) (lf 901182))) (node (node (node (lf 253969) (lf 3227943) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 16107044881) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7822338331541218279556) (lf 6778806339)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 15906480325) (lf 1941613)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 1761367) (lf 141303419347177)) (node (node (lf 55528894275619) (lf 16107044869) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 68725718556749) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x276c128888903a62f9c4f94be986520f5c60c4889805600a40a18857102a222447f8be913ae32ec67c8c1987823352128c9db19ee27cc3f587ef140e27fc663825113ae31b41fd8c1884a300b4015802907ae0ca463988ab07f610b4408888506b20d7c1c9822504a1331e01580290286214c408891d198d33e61eb8cba99ef276c3d58ca399120d62629c3fb06b112b666f89f6826b27ac08284ad026a314c2d089e30b3a27cc1b0802f00520e0c4e987af0da61b344ff89f70a6a337c65184b498a70db41bc8c5313b6275c1fd8c6c98a716744f9859713ce1e9c1b0836d06f20e0c4ed89d713a6314c5ed4cb7996e15ca62ac91d1366253a629c02f005630544ff87e9140e17dc2b9891d123e2044409894f136a1f7c33787c70f861d1429383bf0dfe1e2c12d8334895b27ac082859d0b2e27cc4f384ad07f600bc016802b0052074c203814313b6214c636881113ae305e455891d064a198e3cb856e895b16744f9859713ce16844f1802f005600a462a8c530ae6247440888fb0fc218a43318c1709593156017802b0052315267ac665096931560a188531022247462a4cf387f6101c1ac89da99e318a42c84cef8a6a12d2676c44f093933ae39a807c911720644454ce98c52320a443c9a3110d339e3af87dc99cb0ca4671ccd70f8d33866188bd299bf00bc0168c0299bb11ec3534cdb8fbe1f843aa863f13f61edc4f74cd9844a095266bcb65115933564ef87b5140d332e1b0802f00520de41c189d713a62f6c3d786d713c6332c2498bef97de25b2659c5f7196631d2669cb65123d33462498ccf8e96333633d86b89997089436b86cd13c627dc2498cc98cf61afa663c5a9198b31d44f34c7d8cf61d2c35d4be9805e00a45ed838f044a1ebc63e8be89987321c4f94cc19942221265fc7610fbd32f63178c82997700b4015802902860ca4654885299730b6c0524cb7923e19bc65ac81312a132ce49187c7102e26e2658cca911a532be42c8cad902e269c3d04cab8c7219b4285c50b0fb931f601680290dae31f2654c9b31155329e31487dc994b14d44ff4ca391f632864d9895a993f1e840a18c9d934e326e4ab885899331d5436148d1916a26f44684c979026268242ec9ab10b932564d089a311a9324e46a8c91902626843cf4c8f8c5e323604881611062322e4d6885e99130fec643c6350fc1321631a8c838e961f72640c7510fb9094612889d298ff0e4c1ac4c7d84aa274a63dcc1913e531e631f87e098e700b401583d7065222ac63988ac98ef2224219881511ad31d6017802b18dd31ce408881311a626d43ef84330ee21f125f3c02f005600a42d485b313ce278c2a5856f123a204447d8be698e326945d786ba98df152c2b74c6d871e0d62635c3c70f8d31a640a888898cf1e6445489bd131d312e1c58c4a8e7f1cfc03e4c658bee15ca631c75f18c318e43ee4c5f8f461f1c62ec99f18b726cc4d84c598ec21f9a5f0c02f00562f8262bc02d00560bec1928349170622a262ac57318a717942fb89ef0f66281a628c81112cd313e31787e0989b074c2c989f29897274c016802917e209525ffcbff1111312632c8590987f271c4df87e10fbe145c61f4c47805e00ac4cf8811123a15bc2c989e6988b18a43f04c438fbe31064188c3f8ec20242459c819116530f648e88111877267c3d04c398f46267c4d988ab064930de1c5835a986b205c4914c338d3630c62b78c2f92be262c4904c2d924630ae4ab88b0985323ec613c9b3123930961928c238d3630865d388ae98331fbc60c4c1f8ebe1f7a60ec68318371d5435c4c19982a27fa60bc4890b2130563a587de981b19ec6064c13843a0cd2608c6b9181f2f544ce4c0d805e00b434d8bb90f45302e4d08c099346261a603c5e70f8d301624886b8980719ec34d4c0191fe2ffe4c589a497fb266c43f4bfb8762230640d88c097f3206c5fbc99d0f452fd617e8bf3805a00ac1924bf1911220544d287a297df12c4480c81712012fb624b85850a2e1ae247ac99b11e92fae341879897d3278c5f3c49309612f962aa863d17c7125c2c24be18a9a15ba5efc7a3176f2edc4554bdd8a9a279a5edc38f06b5224e4c0889297b30bf41e6832097af22a45eac9bd12c92f4e233869a97a319ec34c4bcf8e321c6c0344bcd8a9a1e6215cc2b904fd2f2e35586a909fe1cdc03e4bc98d561aa427f847e978f19f438086f4978b24744ad856f0d36035c0fc833a978719f438486f2978319f43848b730de62efe4d78bbd937a25c25ddc67d0df1220e4b289bd11052ee64ad8bb79366267a5dac11302222db25d9ca9b01ca2b325d8c8bb175f262c4b54bad81ae15b25d5c1f90d592ea634b8ba7902a257a5d2c10f06952e8e117834897432e6c4934b9f902222ac1914b9d902224742b64b9b9036246a5bcc81b16f12e66008820717112e5e4188b9580d21ffc4124b938e8e1aea5c8c7fb01be2e3e3fc8010971b039c5c5c011171301a43fc89ab10452e1e3d18349170b26745c1c9bd11692dee5bd882e970316145bfc92716fb206c4ce879c96f726ac4884b7992ca1ae25bbc40d0fbd2dd63898b7387ae1f125b8c79f16892dbe2338b0896db08cc11a8b6b802202443fe89ad10612da6418809096cf1f0c5b2c81313692d8e3cc879f131e26f44ce4b6186de1e825afc38515512d761b7837b1581) (q (ReplayFast.packedGroup 6 0x206c409881712ca261c42c86bb0d721ddc3bc822503be10fc27284a30a0e0a5c13688ab06c229641048397071621d443b887b14a229743fd87ff101635e43fc881f11da0044028846b01b604fa5bcc4551aea29942338a690b2e16a45368a75092614d43bb8b79130535d605b80b50162025c04a8a110b421b5c1378275097e0e4c6ba48ab848a24744558a0d139202d405880a70f3a26744d0881b102622d44b289870d761ae43bb8779044a10fc27284a30a0e09b41b08d810ffe1ff441288e9002201a4235830101ba154419181850ad9360615d8a0d014e20c443e88f3012208dc24c8405022621fe17d834a8d7b07e453e867d0d7a36043d58a850f3a267440d89651b0a29640ff82070eaa09144c88973141a272405a80b1014e1aec35c822504de1b54532848d09221f743ef82c7035e024441888330ffe200c3fe888f120e21fc0088237060210343cc827f0aba361e37c86f509c613226c2ca7d1b020e2c52e8d838eaa31ca6c0c67d016a02c41368275044a1e9c542879d133a206c4b28d7c9af70e6413a46bd816e02d404b80950d7a1bfc6b74d7781c20c8a637c0e518dd1af64ad81f914fa19f405a80b10d2e11546bb8a6508ce29a435e8a851af60d8413682251afe1aec5becb7d12c935fe3aa8a7c9afb1d5435d4d7b94fa19f40fc84551aee29942338a690d7a2a143d189a7102e21644d0881312a2267440d89650eaa1ae424484930946129453685930b3229d452881d30cda050431481050b2135e650689c9014e041c0858b6c8d7b02dc05a80b10b2e16c43698a6d14a21e3c137827509261d14112836107260e6435e8a5d14b225ac17d810f102a22ec1a64d77816e02d40588097012a284436a878f04de12fc13a8745044a12241b086bd12ca206c4ce87a3150a0e4c2d08d758486008c24f4d7386f60bf41e083209ae329943808d5a9adf1dac3c64d6d904601a26b5c3610f4535a61eb837b18bd359e1df8d659a761f1a6b1cc5d0f412d9e5b389a09ac31e745424d5f8a963576072856c9ab7119c34b4d5987021e825c7c7fb171d355e4ce8d559036249c6a9c4930b09354638487c29a97352c4d34d4f8f222a026a6c9b91a9730d42b64d4987ae1f1a6a3c0e50645351633e87091a87119c6a0c6971a7f2d9c4ae4d3d8f8634ee68c89b09a73119c34b8c2f0ad534de13c827d0bae17540ac815d098e130c5c54d3598421a623f1c4010fc524164d5890487eb1144279848487e70fd403b83f29a6713ec27b86a69a6313f423f4d2f967e16745944d2d9a5a2c242ce8b049a5b16842d98b269a5713f42424d2980da01bc05b87430f21349e1be8d258096050a4b8c7cb135e206c4b8898f0de617443cc4d2386f61e82690cbb90f3933be1b48cee9a37346c4f34d1f9022253c3344d1b9a3631d268ec56f1a37247468cc8111a2f267c3ce4d15992e1e72689c98b11fd344647f88151a1f26943ce4d0d8dfe1a9a67ec62b0cd133e64fd870913ed33de3d08c7519e7309c4cf4c73880e1f7a62bc39b0f5d305e5018c1718ae31ca5f7cbef0d7132963a587e698e700044e78ca518e5330e112835a994b00bc01485b10b7216dc2d289e713c627cc4f58ca518e932ce40d89270b0931ce1b087ae98af305c5018c570002273c67b89eb0b6216e42db8c7313ce278c4f9891d1022253c6598a070fd227fc29a8cc30c6a10ac3364cb387ae32ca662ccdb0d7d315e5018cfd13ad305e5018c170002273c67e89d719ee27ac62b802f00521ebc2dc85b718e6278c4f98ca5923a2484408881511f6257c65284b498e716c46624c17940633f44eb810519f2343460b89f30fd61fbc50389ff19e631ca672c9b50f85305e67e89d70002273c016802b0b6216e44f389e318ea305c67289231022281c40b894f0fd222c44ff83290a6a330c31a84270cd9343667e89d70002273c62bc395073a276c4e98407045e315a685c6351a1133e667c8a02982f00bc016802b182d33961eb85f719c9329609a8ca499cb00b40158ce49a13101c3f04cff805a00a467f4d07934624aa682c6bf11060952681cba10b0934064de892699fb33e400089cf020a33f4661c5b7198533fe117825499fb0fec2038c6d13b533ee176825899f327ac67bc0010b4a273a66dcbd512b104d636284ac800304d450183870001312e10e86c90d511ce61f783ed0e71311e3418be989261ae2000c135140600b401587a1133e20444558be9000204d450189d7021e276c0828c4b07f6336a000c135140627ac0008381005a00ac01487a1133e269c40888171156216419281430f2e074c62389f299df00b401582fb1871313610b823e987f08743648be78e521aa2000c13514060e1c4eb8be713b604140158029000226fc3d089a7102e21640a1819f0232212c4018833187d142e284850a987f30fc1fd8c4b86be0d641128c4a97cf04d4501810b17cd1ce639c807c97cf00a401583750f42269c40b88590286074c4f9899f102224744ce881b116a27ac6238c4d0f2e279c5f08be699ab00bc0148cee98cb00bc0158c6499970efc19a4cc7880e30525f3c9c7137e101c3ef87e10692145c32582c91073252c128c091101e20e209ac105026a043c4ed825117ce332a63dc3cd07652f9e5f38c6d07f6322463d4c198f2a1afa5f3c37913ad22264b289bd11f109460828135021e) (ReplayFast.packedGroup 6 0x364c6d28a749b2702dc059809701261fb433c8d898f66196a6b7c0fb067135ae1028a5903f213ac19c80d701f62e245284ccb8ab2332a5e2cd8f14f92e261c481fd040628344e480a71b4229d42d38a650096116c0a18011039a2e223e4c80b150a03b435e8a55040a29640fe8203136226444ad891d03f229f403589cd14d2152c6d187c914ea2f146cc8339066a119c06b83bf14ca15b42da8a5102020e2405c87a31342269c409881711aa21646c94bc594fa24744c889b10d7a295410181fd040a296440580ed12b629a46d187c90cfa152c0fc8a0d1392029c03589cd1ad62a241968a511b1235bc19d8bc50202118405c80110ff21fec41180690bde36b26c4cda31b1215b42308c089adf29f40fc891d12b626c435e8a55040607f41028a5910162a14076867d132229a42a58da30f920d846b58a8907ce29843cc830b077e0cb452887a3134e205c42c89a11026235453a80b7016a025c04a8d931b021a5c54086ff0fda35ba6c9c1fd040628344e480a708c215a400887f90ff6208c03481cd1b3935ae53a8a691b46152c33e8a0d1392029c03589cd0e121a5c6ad846114ca16d45288c090ada180403488230ff61fe400880b902020cec1df8d8c8f9319f4534854b0afe07e432e85bf1ad615ac2b6869501ae0ce419d832d077e1f245444d6b8cfa152c50689c9014e17dc2fc8a8900d2208c3fd87f9065a366419a846107ce00445308ccb86161e62196c14d071a0cec6c98a5c81db1af452a880b150a081452c81fd0406256c48e8a7d0cfa29b4665836101da16642cf838d1b5229a453a8a5d0e121c2c34a8d6b1512268440988d51b5e28344e480a70ae615ac060854f00221fe43fd882300d207440c08407086903b65368ccb10161af452a82051362256c0fc8a7d0cfa03b4534832d15121c246ad8a650b3636c653a8dab8bee1f0a196c1f912b61af452a8205040607f44058a6d199603b45348a5114b2247453e867d00d627346d580d7065a040405c8db114ea166c5328d5b08ce1bfc3808d891502178c6d9c7ed0fb136c66d18a0d1392029c6d8846100221fe43fd882300d217e42b6854d1b5936c66c48daf8bca36b63d98a709b57256c40586bd14aa07e41028a6d199603b45348dad1b5629d26d6ca7d0cfa1a342cd8a651ab61c0454087ed0dbe353a6d5ca7d12b6202c54286bd14aa07e4102820314da332c0768a691b4629441b08a59141a27240538d6b1342269c409881711aa216419d83bf1b420f9c1d180db01c629840e9833f00d210d421d882307fe093c3fd8141108e0462076ca5114da295454285610b2a164c5328a751ad626844d38813102e23544a8885901da0e8a401c5e308aa15f2076c04b06c2296450689c9014e0cfc0e981430282035c05d833b077e10d421d81ab05c60464423884b0ff6200c41f883301da02440c185290cdd35c611786be99971af452a820514b226c40fc8a7d1ae22a243848cca9b53168c2cc8a651ab629a26b8c6bd14aa081452c81fd0406256c48e81f914fa28344e480a71ae229442d185990b3e29945348a7508ce368c19c80d70ae615bc2fc8da78a9e15445c54d718d7a29544058a85040a29644ad891d03f229f46b8859314ea0cd46d2cd971b430efc6cf4d71840a29640fc867d14d20cd41df8d971b3e368453a8a810b3635c26d1c67d0e1611a434b4da1816e02cc6cf8a750fda166c53284670ae615bc2f1854d0cf219345384d9f8712074c3d289a1134e204c40b88d510b2367621d8d9b849e050a6c4c67d0d2e15cc2b5870b1b35202e4ad8a7d0cfa202c6c44d9b8a9e30226c4c6970dfe1c243808a891b122a026ccc54b0ade365e06b83389a9f02dc05a86ff0e02353a6cac4930b11363e5448d8d8e121f12405c6bd14aa081452c81fd0406264448e81f914fa19f450689c9014e01ac4e68d8514da202c53285ad0b6616e45348a7514a211a4230854b181215b42fc806910461fec3fc80110172040419c838f14ba0c1c3cc48ab8b5a29a42a580b701621eb445584be981328344e480a701b6038c5c5480b9b0a29b434a86bd14aa081452c81fd136225cc0fc8a7d0cfa28344e480b7016a119c232845b14d216a42d88a7514a2012c6048a811b1a0d843d587ad071e1e3c52e8745021e074c0a08851103622d44938d8f0f2e0c1c37985870022143c315880b1019363e117834c9b1b1a34037806d1b1a1d0c3e983349b1b0cd41df8d8d1b1302dc05a8097012a1fa46b74c098d7a29542338a690b62294402585a914ea116c2328d8514da1a541028a5903fa080c4d8899103f229f433e85351b12363c52e8c0919960cd45448d9387ce29846c8c3030f3130260e98c089997332c3e24d8f8b62024c508838f06720cd407b83bf025231b46c58d8d8f8a2a226c5c09501260f9c20f4d898b6229442d48a7514da07e450689c9014e15642aa801114e21fe43fd882300d2073c6048335077e1f143d98a8898130d841c78a5d021e0bb40a0877d181221526c2c5a10b2e29942338a689b0319f438086969af31624252813e9aeb0734070813c8ffb26b43fe4b9783a610ea5bcc1d111db2e5c04848ab8912162244bc10f0b11203e44b880b8992203c48647ff853a0a5c21d46bd94fa19f435e8a810e021d1c122895b03f228344e480b50162029c34b8b79150a1e744ce89a1134e))) (q (ReplayFast.packedGroup 6 0x317a70ec1050b15386e37f86a89c330f343e34811933e20444d88d489c2f34044a64e15902226c43e14e138d8e19ec53c4e11816e02d43cf899f102226c43ee87c30e8a1bfc3c64e0f97aa26ba4c1c9bd13052d9e5b3879e9c1b19a43e38e0b98b6253a4adc95b17a138263a386830d71381e17d83209c0b0e8c19c4e03884e19a21cfc39f01f60e8a700c20517a137fe2d28a508faf02dc05a878f0fae1e2a6fec7450fb937ee37f86969bf315ac5ea891a996b32d43ce4df781ca0c926fac67b1be708bc35d4df18a6a199a6f7c22f0f321aec628cc51132137b66418a809173268c45c4969934625a26f5c205064230845e94d4b9a961e8a6f4c7b514c1379e3da8a611bcb10043f04de381ae15c26f0c3c10765377e540881b892614d42c28927103625343334ddd925e255c45e4ddb9b220d244c889b3116d263e40d898f0f31376649489b31321347e68f891c9baf152c24984670b0a2e842b54485816e02c404b8a1100de27342424dd5870e074c3d08669196b32d44d04dd3877e1f1a6e8c54b0d9629946e7c4931a07340c6c54dcd840a0ca26e5c2051805372617682569b8f043c6e2c1d30b0e370e493881b129a19a26e0c1d30cd136fe1c487a29b7b34044ce4dbb8f462a126dccc3d1b1536de06b80e5066e29626dac10f0b0d32b6656892e9b3f367c1914daf85da1de26d6c4670ad536a61fd8c6d14b936962a5856a9b4314d431586669b3f34044544d219a422f4a6cec6351735363e1cc87ae9b17152c2b6482380d2132448288229b0b348434c4d6f8f4a2ee434c4d6b8a962d8a2bbc06f00d615da6a7ca811a531d2468cc4010fbd332e3178b9a98372a045e2c7490fb915de2bb862097371d543ee4b898cfa1a6247fca7511b71ed43d98a6114e222d62008c4e90330e1c3d148179ab6119c618449f9032236a242c485093e12fa405c49318351eae3a483ad8c6a1f72076ca7d0cfa1a3405b80b500de01b40fc80ed1022214c4698967075a2a143d5880b14aa081452c881706720cd406b83bf07ce22d4544874314da1c245cd8a51070623fc082810f14ba0d641fd8b8903a61f7c53a87450e922a043f7878c973716c42db85b914d229d4532854b08ce17dc2b78cd30f95205e33e81f9101629541028a5900da01ac530881701ae22d45368b9b14a216c42dc814514d229942a584670ade246c40d898f1b22297419a83591b160fda5cdca55102e035c45a8a6d03f20254508806b139a04ac1c188ff020a043c19a8a5d077e2f6c1ac83fb1712074c53a85a90202007c11f4b898706050c1278430916b16742d085a514ea299452881d300960e0c0a1481783f20ce23d5c3ad150a03b440888b706c2205c52c8399071e295452e87ab14c222ae1fe885986062e8a3d5c3ad150a29f40768811116e205c52c839b14a20e3c52e839914aa1eb43d58d4f06c22614494885303f21a3405a885914da043c47f80d706760f9c45a8d2908aa2a0445582ed14ca1f242338a7516cb16a453448ff827e04f402581d314ca16cc53a48b594fa353c33e83bf07ce2a2434b889f8ff6363242cc0ed102222dc1d68a85102e29641cd8a51073229543d687ab06c223ec42981f90d1a02d42ce85a11b0a29d453281d3009612d40a1853501ae2a0419d83e71a51205e3d6836103f202d4058820514aa0e4c1378a5d044a0bec40ac4070691204e2a68bcd0ade2e6c4c7480b816a02c41368275044a1b4c5c98a808ff72d944ae47f9871e0cd23e4c5350ef91af605a80b1072609d21d6cd1901d90cb62f1857c81db29f44c889b10d7a29544058a8501da1f245c483ad065a29441028a59077e0d843d189a5102a23fc4d0881311aa07f4101895b0cfa363454483e714c2332c3fd867d141a272405381d3039a29d42d38a6500961fe23fdc40108690cb61df83610f46268440988d5133a206c45a820514b219f46c7838d14ba0efc1b081f9065a0f9c3cb8a6107fa0d241238432875b1af452a87c9040a29640fc83ad14a203ec19d43ad8d7a29541028a5903f20cec4058a8501da1af452a8b8906c21e8c4d3881710b2269440a88ff0f9207f4101895b14fa19f450689c9014e035c5e28109075a050c0e981cd14ea169c53287f98c1200443fc87fb104601a4385880788ca1a5a304c45b091612c21d6c6bd14aa08145c480ed14fa202c54287c906c21e8c4d3881710b2035c5e2810f02122684409895111aa07f410189b11322256c49a867d141a2724053804b049e04cc53285a714ea367c21c889f075a2a246b587991046154e2ab8b8e875b158453e8a0d1392029c3df86350cd219b40c284e700d2208c41487fb100e1fe4466894300220f843048553075a131c2ee489f94fa272405383a914c20c3444f87fb104635ac3da8a889ad719f438483db0d2e1f0c2758068978b0d8409f813d009629942d381d314e92e2635e8a55040a29640fc83350f9203b44058a850d7a29544d8899114fa0efc5e28b8915121c243e54b8983f2081452c8d6f14a20e243d189a7102e21644d2881511fe19f41f38a61199635ac53a85a714ca0ce406b8493009612c425984e5171136660878d9387fa0d2a6b5c1f91b492f161df81f90d7a29541028a5901da15fc3e48d6f14a2202c54289b11322256c53e867d0bc62f141f38a61070a1e8c4d3881710b2332c6b58d811502) (q (ReplayFast.packedGroup 6 0x262c4bb4ed59daa1e82763c321115b268c45649738c7e2c5a418c9b312e52096765875b012220c44d688251d8e1c44387806888f311e43574ed59362267a769c55516293b460c187c6905f20bc0484e9589263a52767cc4716393b3625984b5087e11ba765c5fd1d930f7c3e34ec78f8a1f0c1ef83dd0bf601a2762c2cb05920d22761c4151d8318ec3f04ebf81c20f7c1914ebd83060c8a415c069129220aa75dc63f0aaa161275cc6ff0d593ade38187c49d6b179c58b4ddd85f6043c1b3834d1bba162a759cc5b12513a3674687769d6334343bb4eaf8bf61f0a756c74b163d3aae22486b89d5319ec58d47fd8ffa0042678c48919e21f72475c99b11d53a9e15e82bb06913a9648988e9935a23a2751c6d70f5d260e38989829d43179c3e149b1936626c43e24e9f84661a1c35d4e9d89ea1d025bdcb7b01213a5674a86b89d371b343d74983877e1f124b2c98312c93a663418b1c9d2f155458b4e958f261622749c7551d231ee458e4e8f8ef23a363e28e8b98b62612744c4790d4d33ae39b8cea91e326ac4784e878f622c7220ec303081a0eca20dc41d013e106a742c4931d071e746de858a9c8726d44a885fd1c861f1a740c6490fc139fe20084329cfb04fc09e81d3156a012c5844e7b8c3a187c03e4e7980f201ec1f84e778382107a73ac5350e8e1c0c3bb4e738f3e303c35f4e7186720cd40ca81009cdf0f1c57d4bc9979239b601b86aa89f713ec2a34d398cf634e2735c36b1cd30c0c1fe83489ccf1b4c6c74e6593221e62731c2110d512fbe0258bee9973011c65c4dad8a9a36b2730c2051cbf119c4af4e5d8d8a1aba5e6c2fd05f62b625d4c46717522f3272dc2051cb638026ecc1bd0b2136466c88dd91b693306660825498a3124c3cc8c510d7120be4d5882e97532ea44ca4e5b98420c8272cc45109ad395e59d8e558b5a2c1a725c6b919b61a5a71bc7991bb2161239cc9f90e722b3a6d4c033006e15f2626c091022a20d44c0884c92b726cc4ad496b85fa0c824afc56b185e1a6a037c3af0f6601ba495cc290ad524760968d8a80df0ebc037860d14ea38dc2f185b10b5a29445328493151218d40e9866912a2253c4d189b3125626c42c58d49190e34240828da914b11df6176877c80df2a2471b83af00d601bc2f18a690c4e152c33985b70b662944532849312be29e472a8a81123a25ac72586b892d71d1c71d491d8a960254508896712d626cc4c5891d125a15b42c480d701ca04140878a5914ba2f6c1c787af06721b346264e558a96124c4af8a79016e02d436287910f1e1bfc394874514fa1a0c72a89b312ce1ae272ac91d136225cc4c8856b0ada1f2c37a879908c611640f682931811257e05b80b50cf6119c2b5891b123a24844de89b31316259447d895f0d7212c471e874500962a0452a86d30f1d394e38984671c8f1f0c669856a923f268c48f495d9346257271bce371c8d21564d188549c9f1d545bb4e4794da391c542859d1c9d39463dd83f69c9f29b47238a8500d601bc2cb86269c9b1eec20f4e4b8d0638ea724c9b511fb268c47e4e479c6e1e7454485e3133e26cc4d883af18d638fa722c7b70ed5390e0be86689c831a0c3aa8df29c7f1eec53048bf91ba22fa71ec67b0e26356a71dc7b714f938e61fd87de9c6f1ecc1d74e118a6a074c3374de9975e24b25fccbf912c9379e05b80b50e8a1e343958d7e9bbf12246674dd18e2634f26e7c63f190537163a586b89aaf358c6354cf387f60d5a66ec401182930ae3f78dec9313262c4c44c118f3a33cc2b547d18d8e33722bbc62f0fb90ebe035806f0aee19cc1d78a6d0b26189460887d09247248c61583229a9f11542b54c11812a025c4a6c7b10ed51f4605b80b50f6a1ec43e88a6114fa1e346a743af8aee29c42f183af150a16a42d98a6914ca253453c863f1bad2f3e2498ccc976b043c1b68db5080e37741a5494d875e2a14037806b0aee16a431285b314ca16dc5288a6914e2155433985e30c7e253452c8bb514ba043c1b68db5080e24bc4ab88bd06960c0c6f44bb594a2178c1c787af1ba21f546db494d81ca373a1d7ca710c7e0eba1a3c3470d81249e1a58bb5069120ce419809090bf043c6ca46ef98221e721d7c57714e215543398a0d014e27242f1894d0f42267c4ce89b3137a24744d889351322249c2ea85d70fba1f842c28587059614540d584470186024441889ad10be209448383af14d2186c5448e110f861f1c5408177179d0ebe6c5856b02ea137c0af84cb075e1bbc3cc494d9bce15dc035806f0c4a1f5e2d58623870e2942310c10502a115de53880b3016201ac0378a750c42188c2bb894d0fae05442cc85af0b620d845368a65150a202e2aa862b1aae1e8a3ebca750bc6371454285ad0b2e299453685550c56377c3f480b7016a124c2c2892d131625ac6fe87d70f1a1b143958a7914fa19ec4054ddf8c5615546ef4e3592a238ce4d1892b1aa538c62498e2f8b0a24b44c5896b0d7137162f18a7514a226864d089a312a218bc6e0494d820a371431785e30b3216c45368a850aaa161c49389bd129a2674716c669190e38a621587a49b8b18bc08285e314a238a453685551b8938ae3a2878c9c53165c5428a510bc637524d0c9a10f39389e20687e092ab255c4aa4e258e061f0a5dfcbbf0de9388e62e87cc9c430dbc62f4e1f8bc6) (ReplayFast.packedGroup 6 0x2acc5658b3d167616543d88b3706fe2c1c3d0899f134a269c5d78c9b19520bf45378a3313de1d543418a410d7223841168229091a20cc40080c701820c942cc8249027e2a620f8c79f133e07c44d24f478d123d162ad88e083e32ebc17e868311c215742ad8f430d761d64419880104fa07ec0f84f43845a08a45b54f4183f235ca79fcf23168d3cf6297866685631aac35382b104413cee39987869a6734cc2a34f39823e0d6279bc3c91e6b08041904f338b2e3caa798cb3d168e32f45ac49ab85da26aa797ccdd16853cb6176877a9e573b746f24cb39966267269bc8c5126e34dc1d84f2999062ce2793c0e50bca15b2792c6831c613c8e3d88f2197362d0278fc84310c13c763d88b9b15713c6e2008c869e331b143544f17959a2b2c3d88ccb15a13c563aa8b2a9e27238468b4f118d062d22787c75516913c36208840f11d93c2e1bf879e9e132e6c5954f07935a3be677c88a89e0b05745c548498ffa212408a4f039086209a780c4ef1ad93bfe29a84b29dfb02bc055866c9df72cfc594862b166929c6538801d0032006c49749a385da268a008c46d002223ba225c44b0ada15ac06f84a309ca3bc277cc67b131d3bde17e88e09dcb3b940af4ef5872a1eba779c70d13353bc623688e70d0e2e3a777c84b10653bb63d88b369dd717d4774c4690ad53b9e33d88e09dcb322c5b44ee3870a0dec5534ee18f3e3b7e76f837306fe2b0276fcaa706d22aa24d6c3c113593b7676d8b330c7e2c9a76dc62f0c6a2c92736c303069139965a285e7167535f6299852d11d92936087858a94932b9c3848ae4948b0e24025825894831a0c6be4a319bca28c251ecae9178a2b9a51cc7470de528d633d87090d2d28c66848ad8945b19f434b4a15942a2d443848b4a945300d47364a258a6a012c2594a21806a00cc19c4a1d8e8e2d02021c0b10085286650c8aa906da2a2a50cc38306d62a3a50ac7030e262d22508c12306b1283e49785e7131526f600f89bc9413335c3e249f180f205b24e2c20517b127065728395153926f607b89b386720cdc1578222935b0bf41bb8205064126ae0e983830875268e18183fd06d608bc1a488d10865266e1018bd0804b2804012499993da26624cbc9e9132d26564ee8994932728244c9498b93ea262a4c0ca05130125ee4fe897a92af27944ab494993b2252249fc9d1127d24e64fc8938926b275449a493393c224ca497c9f1125d02964e680a49233273448c49159396245201cc9c30071233e01388ce808700c402140538062014a02ac03100a9013e054804e809b02a4026405181520142027c03b009d013601d804c80a300ec02840a5938a029200ec01d0149006e00d80a4803300640524025948a00924ccca310049265e5168024932b28840124993949a00924c5ca3900492606524802492f729040124957945200924a4ca1d004924fe50a8024927328f4012493594320092499ca25004924be51a8024923328440124915941e009204dc09b0049026604c8024809301240124047808e009201cc0390049233e4e08024813b02740124045808a0092034c8cf00d10046467801090e3233c438484f919e213a048c949012120264a4880892172524485486f929221ba414c981105120364c0880c900b2604402490f93022452484c9811211157e4cd855e906f266c41b48019336200243cc99b10f1212e4cd884a9087266c42148219336208241dc9ad1075241e4d6897a91cb26b449f48e3935a241a447c9ad111d21de4d68876908326b4420488d93562232423c9ab108d22864d188a091c326cc73248679366219a46fc9b31269230e4d988c2907b26f441e48dd937a24ca0d8c8dd0361061e46e8186819b237406648c991ba232242dc8dd10b521964ab8864905b255c41648a792ae24e2452c957125d13c64c584f0889b262c22641f1931607c23ccc9990f31228e4cb87989143264c3cc4873932a1e622afc9190abd13c648784f0889b238c226486791c21132432c8e5089920f646f844c861b2294186483b91420c3241bc8a3061920d6453830c83e321cc0f841b190ce06c20c3c865030d033641e80cc905b20ec0664091906e0242414c835012101a64168068904f209c034480d905201a2008c80d002120264048010900b20140084801900200425d4c67d1751392e33d8e4a96db00fc5b64e738cf639ca39cc7330e7135d61bc8d749a631d1c6234c998d06326208bc03d022d0bbe05682ee83ab02ac0ea40eb805603aa106c02d041908260168208841700b41054119807a046208ac03d022908de01f82368933010424c446d805e11b2235c02f08d511be017846e8a6f02bc29b404f8052013a026c029009914ee057853a8a7302bc29c405180520142074c02b01d113ee05b84fa99db01246764d2b806e34c224ec0371a55120e024849c80af00dc24140438086015a2a3c0b70a8d152605b854881ff00cc07f410180660402081c03302050bde05a82f683b302cc0ec40538086014a02ac04300a90ae614782b8824f01140934129808a04a2120c047048111fe01b847e85f302d417c41db8166076a121c047048508fe023823e890300dc2404487806e121a111c0350445088601a82209cb313cc72c43f5806e0fd276cc1d306f210d25f5c63f0fcd26464d9899117d514763c4851d0f213b5e1b38ba492ef)))) (q (q (ReplayFast.packedGroup 6 0x3947f285a51fcd3b7e31c863b0bee38644da8c97115a247c2e382fd079a3f2c5298a17157a20bc5b487a110ea322c7f88edf02c23ee403180e70d1a0c9c0f0820a9f97171c7e54ff385fa3dfc19180df02c13f2e2fb8e19136a22b448f82fd079a31947e5837f148e2a0c5b48c8b1fe2058407383270ada07ec7e34ff18aa2037c2b64fcb8bee38644da891f18ca26e44aa8c97115a0bf41e687a112d63dfc79b8323148e2a0c0fd80df1f953fbe5d788729fdb191c2c34be38c8e2f8a7f5c5150b093fa63238ce69fcf28bc5358fca9fcb293c5098fca9fc70dfc17e83cd133e267462d8ca9118638643e28f6512d63dfc19184ef03f6037c2b28d6d104e20044c7885d111a1a240b08fe185020eda7e7c591044a12243604fcb98823e7631c8f9c988320bc7e58b6883e307c46208fce9fbf11a44764fdd8cfa2b427edcad10e922b4a7ecc0e302853f5e3a58ad29fab074c5464fd3905e2da47b38fc71a9615ac23484611ada03743fe4fd188ce12c27e7c7b315ad3f3607180db1f9735b422e87fc9f931a0433f87fc9f8318d47c24c4183e231043d98b469d571d545a0494b86ee0f0420082fd115222c465488c1186a234c1d983b10fbe1f8421a843303520b1428b817305ce20bc5b4825110d235b4645894b03aa058432580e50ab2362c275856e98830bf40f88eab1f822afc6208aa506fa10047de4fc78a9e15443fe4cf59162326c61a88af1a262e9c072804b08ce3ec467a8d269f8b11543554fc3982a2d62620cabf06ee2afc2e38c4116b6100464385a5166131065438a4b0f42267c6548401188235ca7e0c7b303e13efe07380df1ada209c5c788210452013c12a4fbd87823e1a7ddc9231b153ee655b8381151618a431a8ab1023e164424485a3155a119c3ce899f134a32846138d130956197c2b585730f260c745e94fb78cf62f4a7dac4670add3ece05480ad04b13ec6233856b0f262f4a7d7c2bf0592094a7d5c2c511d93e963d0899f184e3e92620c7a10fc218e431d87df133e32a47bf88c3184e07ec01682fd1f5608040168f6718813eae7d18fab0a9e15ac7d6c44511c13eae402880110c620cc0b082c507713ea63d0899f184e352c2b98f5b08d235b27d3c82f16d235b47b384690ae53e96417883316d235b47b3845d10023e8e2a880df1a9511762a7845d0ad53e8664b88c49ddf0d2c7628eef022d3e7e43188930eaa0a027cec50b0ccd3e6e7c482809f3329447cbc5a514d93e5617e8e5a9f27119c34e4f91915e2e9c7004f8f8cfa2caa7c6c4670ae53e2e1128a409f13153c34488a09f0f039476c8cb106453e162a585869f03152c4504f7f85fa0f2c79fc0e706453aae0f88f3f0f663aaa7bec01d0032011a755cf810c6a18e431d8f7d1d553dee191817507653aae5988abf16b62c8c1bf879f133e32a47b289a5175e230c2e38a07150e292c17e87df081e2da42cc8aa51ef60c8419181fb01b203847bf87fd0d123aac4704f7b950e292c3ef840f16d22afc5ad8ca91eca281c1e583ab172a3dec41886831f071bd427186f89f033df43ee4f7f9916223c14083b7017a05827bec7551ef71edc5aa4f79809612d27bbc7150a661dda7bac67d0e161bd260dc72d0e66306c53e4f71840a2f7c4b54f6d840a1a7279fc1f10f662c8c6f286351e67165c5984f2399ba2d6278bc74b16b10f261628c8c83e307c478b8ad683e30f245a38f33168a2ad4599837f14e627cc51b8f230c8619143d881f09e673ccc1e48b191666153455a8b4705fa3cac7b68f3f0b4a2a6c0728f711152263c3d8868316813dc62a682fd0f622d047b8856d12363dce341898e9ee30bf419183cb0c8a190c2f58a7313e628dc17e832504022e543d88b691682103c7b7c75d0fbd3c1e17e8f069edb0df47b5c5a515353da63a58b429ebf11542b74f1d89ca19ba77cc44f0b210f2617e8f331e563c741e4837f1bca18bc31d8639162e27bc5198a6f167a1e844cf8c2719523d7c5b488331df223847b28f670ad615b422280df100207946b94f678bf217d45ca4f6586fe3cde17e8f369df32c5c51989ef0a9e154440081fb1ae5309619285678f26159c34d43c9879222d459e43c985fa3794317863b0c722c5c4f78a3314de2cec6128f5f16d220cc41788e91096169454c837d01ca3be41e48d5d124a22cc7b1c3c106453d863a58b76879303941be82fd0cc217e42fa8d6d0792080419488a91162263c61a8c9b0ade349c222846c9df318ec31782fd0a9e154477c8a3313de1ff40fd8c8b14de0bf42bf837d01ca0c9445488b10b42230461a8c9b160e15cc693804b08c6073c09f8b9502c204641e4841c9ebf103c3ef875d1dd93be65378a3313de19842b285f90bea3be47af837d064a16844588b071936349a77cc1fb0402369a612cc250c5e3d7c10282fd06fa039477c8324984b18bc17e8c251ebe08141be80e5064a22c461a857308ce16845834c258f2615942b18c251ebf169454c4f5d98420c92612c20506fa3092743c7551d0d3d6e2a78551171d3d662fa8f3c9eaf1ec451f4f559be22a8278ecabf156618bc78e4f539e9e3d463d88b409e9f10047a6c7550fbd15762ae88009e971c8c034897e9e933b8c3cf4f339e6637947a48a37168e27cc5398ab516662d1456687b106fe190c32281f183e22d027a4cde51e663cac317863b0c72) (q (ReplayFast.packedGroup 6 0x120a76fc37f1dbd07c63d089a5175e1b02002c00503e240b2814c3cf0f8a0a541d8455f8822103c5b441f1800a07c4814855f158e2b346f286350b2e2b22819c3031b2540ae2009032a053001456a81f114ae286c4eb8acd154e40dc1c487a1133e269c64b8c5b12aa40a43f08e430822103c81e85fb19ce40aa81ec7e1081e10443e387c30cce3e741e7903989d223b2814caa707121e844cf88c318b6171c52b8a1b13ae18ec31c90290bf617f481c87df0ec22da46458b95079e1f1414a903b87620ed41858160a073295c50d89d7081e40ae81c8b68a05318e431d8aa707121e844cf8c5b14ae286c4eb87c70f860f3c1e8902920561f7a814c6390c76295c50d89d7081e40a281bca8d0abe2b1c56690371bc940e65ca83cf0f8a1c4480f50378c6a16645645035881a2e1e1178b868abf157c816cacb116a2b322afcaa70abe0e0c566902d151a2b542008c870b4a2b22816c55f070a2a9a2afcacd0abe2b54200902d1376127c6438ac90b4a2a34819c3c72063074c21a502d880240b43f0502f94b2006400e801b129140b656685f70f8e0f441e787c308021f7c56686390c76295c50d89d720571d84814cb69172a1c3c80fc7b715a1310e5ca8c429ed7080c38f8bd08abf2b342fb8d56800b00147b583770abd3ad62fb8eb48abf00142af8f6b956a22d4559455f800a07c42af8401203e3dac58c87e10b2e3b727b5cb3305fa0f342f68e19136a22b419187e101ca3dac76e501f96662d146b183cd05fa38643cf899f11860ecc2e687e08abf00140f88401189e27bc537901f0f3e2cec6278a6f146627bc2af902b20522a62815cc4f190e16945925027834a030c0b050259ac63862811c4930965406e16382bd04ad3fd6294848f096532360d7863316d12dc60d38ff4800b2dc42e381f1000a2ad4200837714e627cc51b82fd079a40144da89af115a230419183b30fbe1f8460f8175017a1d840d48c8ca01f322c0b0500585fa0f3470c87c509de2fec7d5817903060ecc1918fff915a23127d5c603101a250a7bdc18317bf2f7c1914cbb89de180c4a28edf00d100165b885c703e210040028aaf19763dec3f04f9f803624d27bdc63515623dec1c0901b151532ee3f0855f142e294c17e83cd0c7618e465d89b5135e22b4460832307660ec43ef80bd079132ee31a8ab10c7218ec2af8a1713a6294c1e68e190f8a17ec65d87a11ef7165c55e4cbb85fa267c65488c312d60ec43ef829f1f550016802800506fe0df400487e0912702f407546f180362602004c635201a403c5514005a00a171c17e83cd0abe002400289b5135e22b4460896b1e6e0c8c1d983b10fbe1f840fd80bd058a18ec7cf8160800b1f8470c86610c6a0f3465d80050b2e29aa002ce190cc218d431d83cd0f8a2fec2fd855f05fa408c4068005007a00ec51788630b32058450983b302822154462455f85fa0f347bd40098b8e0bf41e6902b1ffe26d44d788ad192e23045f9896b1e6e0c8c1d983b1190e1f7c3f081fb017a0b1431d816110c2218c421889301d60a0437888a10abe00248128d5915053ffe2e38e190bc63ffc3f09027140633be67789daa057171c17e83cd067e40ac4da89af10aa22b44608bf312d63cdc19183b30762321c3ef87e103f602f4162863b02c2218443188431096224c075811905021bc4450855f0012409405580a9028140ae2e38e190bc63ffc3f08e19079a18d43309027197732ec4f58599139d409e80f902320431e845235005a0420ddc8024f7b9d9626d44d788ad11823dea802ca2b14ce279c2e382fd200a409c814d0250fc1409e7658cd71d7d409631c863b05fa0f3481189b5135e22b4460832307660ec43ef80d90791408e31c863b079a38643e285fb17f62e544158b6912fa1f7c17e83cd0eba0b143a983b10e42231445689c497f70bf45fd5005990e4012781cf0301d5408653389e70b8e2c841bf879f203f0bf41e6899f18b632a44618e191d960ecc3f085fb0c763fd279ec5fb1e7940762c58585018e045280dc6350b322ac280cc7fb0f89405e05d85590b0d40563aa8b52a02714a433650118a522da2807c6350b322cba806c5970b622a5a805c683114140263758280a00f00ac0148001027d401654a90038b4a2c52800c79f15053ffe17e83cd1506299c7b88a77015202bc3d0899f134a32a4689832301ae15f422a847b1ffb12d45314ffb9162326c09f4ff992d63cdc7fbc1fb17153fd617e8f370646203405e886302c13b7e5ef8f6496e307c42008edf156a2dc47fa83770fc20bf41e681a90c920ecc59388c5115a0c8c0728f6a9feb32fc55a8a7313e628dc2e383771fcd3fce17e89b5135e22b445088c107660ec40f786f10502018c100816101be0c9a7f3cc1f1f730bf41e68829105e218c7dc8e190f8a17fc3008d6d17f73cdc14a8bfb11513ee617e89b5135e22b44608ff307652dc655a82fd079a2d141bf8b71133e316c46187c507621f7c37387b716813b7e17e83cd0bee38644d788c107660ec43ef87e1058a3ee476f4fe58de20a027dcc5f71c3226bc3f086390c761f7c1e682fd11820ec416283b3137225544da88ad123e171c6328ff11f72294c50b882916d2218c0b080e7064e15b40f08fc69f730ddc7dc4fcb81ce0c9a7dcc91f1fe21f8431d87df058a321c45682fd12d63dfc79b832303f6) (ReplayFast.packedGroup 6 0x1de48808cdf174e26dc3ef84250f894416020874b0cf61c4c4c3898512ba316c5e8869719be1f0c3e287df053a11940c290ff22072e5487c510180821d2c33d87130eee1de429884a30d2e2e9c4db87df0f861f1487f90f9030a0a645ca50ff8e961c4c16382bd18fa43f64b28778a1f70c8c616856ca1f3144c87bc1af16d143d61a582c7069943ce2ab848b0b1143c606c8301064543a61eb8379115a2574194832101c203643ca82ff0d321a6c38e871f08b62e2a5c9c6831725435600d801d008942063218ce6a0db1554836507186fe3dc2836c63f1aa53ff605780a91ff9412632187dca00b11548404ffb8c7e2ca27f3c54d1fc7264461d4fe18a9a175a6fecdfd0f193f2e06b8bde9f73115c8244f9b97f60ec279bc63f15612ede0728d59176e0c8a5fdc1e105220a0232ad0d5136d07960f2820a88af1954002845719ba2fea76fc1791f5539268388b2497f7379452189ff14fe10042db85a915422c7c1be83cd05fa2fec4da89af115a23045ec83231e6e0ec41d987df183e07ec06f81a9058a20cc0488801112a3e6a5fdc3cd05fa38643e285ff0c022fec4158b9512fa392439089c5115223041d883b30fbe307c0d482c516d1392617e8cbb115a3e2419180df1ff132ee4628fe2982f00ac0148c1717e63fec4e74b718282216c49844578caa0f340028e4919762dc45018a471506100476f845706fa2a8c2cf85ab165e2c8432486471f723f2c3ef4fb99c3242a430085ff1fc13b7e5b88a83148e280c1e682fd0c7e3f9c59789b50b3e164c4568aa320ee2c8222bcb7108022a0c5238a03079a0bf47dc89b5135e22b44608edf17b20c8c1d9873f183e2c840fd81a908ae2da27dccb7108022a0c5238a03079a0bf432e90051dbe22a483b8fb9154619242cf8b2e9fcf19143218e19215217c42f98fe1972a43a27dcc73f1fcd3b7e1e682fd11820ecc39f8c1f03523ee25b8c3cd05fa0dfc3cf899f134a316c65488c3131238643e290a906421cfc38c870303f6305475e82fd079a41b43ed90691ada2dc444685cd1fc132ee1e682fd0cba2d5c52189ff14fe0dfc7b88f0b1dbe267c62d8ca9118638643e28ebd09de20ac4be872119763f8e1d886e70fbd32ee4cf8c5b1c320f343e284ef19520dfc75e8411081e3c343218fe31975392632a8c8321e1115e4198a83148e280c1e685a70b562c4455180d920b6200438c853108ae1f147248f78a1e30f345ab8a4313fe29fc1bf8f711e163b7c4cf8c5b195238643e287e10fba3af42778f0d10561d6c4be8720a1df18042ff8f0ca1cf26bc46e85d499671e7c2a58cb2a1b723244dd50b98f6e2cea32ac0052172439c55f90db0b3a195455850ed8ade43ae61a88a2a1b7436c55d4d4786f2351a873d0b9000a437c66e90e6a1d31cfc5b450e785fa197452189ff14fe0f042db85a90b3a2a8458f8b2d20ee18fc4a54fb581ca3ed2872c8390c95437e64190dea1c730b42b750e1812e024c05980b700de19e42ce8d88a1bf2d643d890dd97362d4285cd0b92093337455d46558c7e4122329c6550ca63df286dc7b1178a2ae286cc3ab0fbd435e5d38872a1ab26243bb50d3807600fc51d820504a941a605790688e7f103c859473d8e7a1cfa868c4671b01433e7d9820514ed433623184aaa1971cb401a80370d59432633e898ea18f010401e8588a18b1d243ef50c38f6629ba860c81d009d42fe034891697232e446b650b9a172379285ec82916d2251c325854d172a118c85dc5eb0ad542e666e837705fa2d5c52189ff14fe10041e0879f133e32a44618f371ae60c8c1d983b1183e1f7c0fd81a9017a05d4162809110522da43fe889510c60a047a38160a03f2b2c200901f0fbd42de35c87930b09407e3aa901ea16b0e0c81550b38ea61f7a858c5fb0e321f0a857c5fd215b0f443e350ab92a2390c79e8d6ca1530f3c853c71b0f892476683891f123a3e12852ce0b0f85428e14f87c4a1431c443e2509f86160eca84ec38303a610e284dc68704521aea84cc45109e6120284bc7b3159542567eb87dca06310048185093972a072c1718b68a123124c255508f9042209a846c54b1aa5422e0e980eaa113199c0d1866ea10f15342b55085891641ca841c1d1030619a2840c0d70af941fe05d8116a0fb41340ea500983de40227f9c8ad06452dc64158895079a0bf45b84fcb85fa26bc46083b1058a0ecc4da88ad20da02444148b69112a218c7f985511f8e05840fd8fcaa0f71aa435686cb08fd41e666b8e18a0ef0df46a3507599ae0c8a833c5f71d592dc65ec8b7120cd41ce2ab8584a0e31edc595506f85d21c6c3bc506d805600b4193506b8e321dda834c0ad0ef535f60578d7ca0cf0edc0fd8280a0cb1c7c5ca503786f240da831c22518f941862a58584a08b14d4822505f8a6a1dea82ec4931661416e1be8d771e6e2e5282cc7290d4d40962fb9024a0af2d4c33e8b4ca0ab1004829c3c11db11c1629887050eed41463aa8b54a09f012c258504d905221b2825c66d09ce19a211ec23d06ad41263d98ab29dff010401d8eff144d3af617e8ebca08f166454c50458e961dda821c6810cfe13bc5c543c985fa0c8c1d983b101be06a41e44ebd87963af2820c4ef172940fe3cf899d1706216281ec1fb06493d8e1c08d5901ca267c6548f629aef0bf41e58d76a06f0bf47de502d8b46))) (q (q (ReplayFast.packedGroup 6 0xd8c64689810742178c8e49170a3b7272c4e1919f8fc2307c872517185f6005c00a8013176e45c281cc7fd21f10e8600b8015002632344c089dd06c60e844f480e5207224bc2a68d4aa073004c00a801713ba0d8c17d8c8d13020e844f484030f66264a201c3d7176d0e861d089f5002e005400980370066100c497860d0af9100e2018d799a122772201c3a113ea005c00a80130c7e164c4cc43a1802e00540098c8d13022774187812b07420bec1b18031006a074c6ac899d13522e0c24f8403069210e411282e1233d100e0098015002e100c4c991dd13b9100e00b8015002632344c089dd1ab226a424f89a712aa267c6548c5b03a6197417d836307ae3afc1908ed90ffe100c20291af03a6272c4e180271baa1f343378509207132364ee82fb06c6005c00a80131af227d48ed89931f0e32344cb4f8787ae03942fb91ce991b27747c384050806004c00a801723b6264c1eb8d7913ea0d8c2cb85ad13da279464689b5235e35228efc6332025323608782fb1396270c01388ad1172341c8788321069a43cc0ef87fd191a2da42478a4c9f0f004c00a801723b6264c1eb8d7913ea074c4ee82fb06c63e1c21a899711aa165c45c8ba513d9476e0098017002a476c4cc91df1af227d42cb89e923c340dc8e351df93ba005c00a801323bb0ff48e351db9af227d44ee82fb002e005400991db132e185c49785550c562ed28edc9dd021e074c17d83631396009c072854b027a214c4288c2719522e0c6808d5f06460d2c87a8f850b1217d42fc83d3220535e64ee82fb06c6005c00a80130b3a27b4087919723aa35e48ecc5b312ad35e6072854b22520c8c45488b11a02326c6bc51d7880e0d2a8eac017002a004c1eb91d38782471c4c951d18a9a450a8e7c323115a47364da8d48a3971c4c3e651c98782471e3da893299eb039467a5123845e448a6eec4931bb947163ad882ea387239c40e804f01ca11aa8e0c415069646fe0d687e0a37b1c747b691bb89d61f0a8dcc0bd02bd46de3dc897aa36b1f6c35c50a787ba429a085c41502160d2a8d9c7a1236336f42c451afa2e627d28d6c037006a1b2435751ab8f6a264a254c143095214e230bc0370066185a466c80d119946a6613854d0ade1a4c47051a78c7e450a8d2c61b1b51468e60a8024a343165c4cb519f84da455a8cec7b112f5466e00b8015002616742db85b313da24fc4f2919988ce44a28cbc017002a004c2d48996a32b17fc3e1519387923eaa8c8c4410991463e45f834ca31b265c8c5c5e31b5137462fb8dd0a3130efc76a4c71845e0dcc638879ea30f28844ec4def8e8e1a0c6f74ec188223b028c2c381176d460e21c817d0865460627284e71b4945fe8be843502fe05ec6c5517d830a06046c5442d934e25544d289890ef610b43374c618ea23182640c647190145ee69d87c4a29f00dc01a914ea2f3081c1e98320a2ef0a7c476517588263b143ef5173802e005400985e30bee45c66d489968c2f185c2be516f98b61f0c61388e10d1e15aa8b6c37f040a19f46b7516b8f8a264a8b4c2051add459e0829165838a054246cc90111b138ae33d822f1cda22dc45d8ca118d2344c5d7869704ae12d435d86ff05c2149c71551638cfe1a045c74cf5840a33d4192516180e600c401a827104ea0b3c17c50e3840a119c5e983250f26438a6e5c017002a004c3698dcb1269248e4918572a2bf0bb4129515d8e963a3a8adc7a70cf1282650483229b3f152c0728d9f1b691dd63ba82589037152c40d4ee79aa63b9c494515983a6347c6af5157845e24d28aac6bf22a704347a14c2d985a15aa8a8c46908c22e2a8a7c6ff0e261ab44fc514d931e26ba8a5c54b174336d45d08d5ca2931a0c7175147823a05428a2c017002a004c087834b117a22946da855522871ecc497485f821e0d2c45e88a510bd450631a8a30a27f1c7c1ec87cc9713081c5c4513d8e621cbc03e513b845e1a141a68111100144e607d8336a26f01e403b8742a26b0efc19d51338b1244c66f486be9113124c02586bf111212ca897c22f021e124c0258897125a24c4634885b117e095c0a0842d069d44b624a849716d50fbe1f683ef00f93c9e2a68f26a25726d43e251298a960394491856ea24f238445b51258e8a1e22891c9670d752e7e5cf88b6a2431ddc88fcc0b0f3d447616081e704fd446e10e86a8a2330f5c1bb82052225445e6508984a22b0f6c0e6843aa227257445691118d32443e3ca8320a21b0e3c5ed8357019e106409450d7a1ae1a5a885c21d0e621cbc19a8339032a01f24c5ca75003600644c5510987ae0de419490f1173307fc5cc4cf38fbe0894679510587ba440638f87c4a1ff1a0417f88e086871c4c33d874b0fbe0d0c35c896712d2316c4c387c5084a1de21a1c74b0fbe43fc1fd87dd0cf61c4c02091010a2644144c3898512ba25a464b8c5b17a21a5c66f8c7d0f861f1421f822509d6061414e9103221223cc24c858106854426275822503be325c1fd88e90ffa11ac2a883438f3a22845418343062e296c52b9107871e0d5a881c041220544163a587dd0a26440402087df21fe06bc33d871320d21ddc4178251122223dc8828697174e26dc3e184e70cbe14da882c513087e139424c86350a6d44063a587dd09261d2c880906914d6261c4ae8c971c7a299c3ce8597150544063a58713220a) (ReplayFast.packedGroup 6 0xa5c4f48e051882152c4d28c690742270c01388211086013c074856f0d2a118412a8227100131062a591f113ba47bc4e589c3004e043c0e38db5069e16242898227105e3c046205189802e005400985a30b3624fc0e989f4a2af47c44ee8017002a004c8f783070696041c08889d10b462662702c017002a004c647898123de1e844d4849f133e309c8f881d122fe27d42cd8998991b0c1c2a888e08ccb005c00980150266255c8f791f113ba323c4c087a11352127c8a7843305c204b45008507044a09bc8ab4297991e0e844ec8033006a16bc702426f806200d436a826e826747bc00b80150026323c4c087a1133e328409982970cca1194435c67b0d2d0a5e00b80150026323c4c0914f026647bc8f887a11352127c219899f19420a5c5e84665a3de47c400b80150026323c4c087a11352127c8a784330266141c15d8435134a344c4cf8ca1025a272c013918902fe2e5444d886b05de27a41238f928a0f277400b80150026323c4c091ef0f4226745c191f10742276473689331daa3232099c017002a004c647898123de47c44ee87a11352127c8a78435086626745c189a51a26267c65083a11396270c013829b026605fc27788271ada21e4332834f0692067c3ca8307060a200422d869b0412093c17184b50962141c4174665939604cc277802723de47c400b80150026323c4c087a11352127c8a78433053610d40bf8b951226226c4d28d13025a0aec43582ef13d2093423384b5096219948fcc5070a7504ce8f791f113ba005c00a8013191e26043d089a9093e453c219829b086a26745c189a51a260e844ec8033006a47448c4846509d21c7425a8993049a47dc4ea833913c20e5c181893f02660d2a8c4c017002a004c6478981229e47448f791f10f4226a424f843508662694689918910d6265a8e8c9dd002e00540098c8f130247bc3d0899d1706267c62d91f10742276473689330f8e32368fb899290d7272c0138c8d172a226c01980350742276419c812d191e0aec1778245074616ac43581cb13e932360e881cd191a27d2435c033006a0e844ec8339025a323c4e589c3004e35b45ca882f10d6226c1778245049a0e8c095859903aa3fd44f65189802e00540098c8f130247bc8f889dd0f4226a424f914f086a26745c1899f184e32844e589c3004e119c2b9856b02f61e5c2a8854f0ace209c1a481df1001453e1d0913593b200cc01a9134825b005c00a8013191e2604096899323de0e844ec8033006a0cec8a79188a28b462419d412da3de005c00a8013191e26043d2899f184e45144fa89dd074227648fb89e1060647c44ce8b83069600cc01a833906760efc4d4849f08660bb44ea8397127e043c4cc859313d210d4096859b13ca041c0e682eb1cda08cc8e88017002a004c647898123de272c4e180271a9615bc27591e788b22e2a8d3c4671ab61e4c2b75145802e00540098c8f130247c44ee91ef074227640198031006a2d844ce89a91706127c8fc83bf086610d417082ed038a074c4ea89d1072e05441368105044a0d3a6bcc4930a71323e00b8013002a0e844ec8033006a0ce41cd893f067647bc4ee84071af2264c1f389e10606323c4f691a72289323e1d089d9006600d419d8013002a005c6bc899307ce27844ee8303080e0ce41cd893f073224d41df91ef1396270c2cb859d0b4227a44fa89e503a6012c81888d511a6215445c88c30282050c73691c10766307c3f0810701c608ac6474d7993ba101c00b8013002a0e844ec8033006a0ce41cd893f06760efc8f78d79133216748f389f49af335e44ee8017002600541d089d9006600d419c839b127e0e6449a91ef0c6a47ea8fec10f1f09479e0e991e7086947ee4fa85a90b6627a44f2854b225d47e61d089d9006600d419d51f7806600d41f3833aa3eb24fc087834ea3e711842b551f1880e27728f7c3a113b20d8451051ed9396270c01386bf0d7614545b48b9508d2300c34b81fd09de3f1c2b551eb806e00d436286aaa3d317b43e351e791a6316c8d787c69d4f15342f6856c87430e844f68ea713ea342c4ee51e585da417a79ac3d31e69478e1e9832123a70a5c2194fa38bee38621d0c9dd002e005400983a113a216944c0859913d20d8c3d089dd080e3a9c4fa857f07420d8c76187df183e474c7d151dd8bee35228e9c9dd06c626745c182fb1d8a267c65484071d4e27d41d089cb1386009c7778b6901be3d9c1e983229f4715fc4e882fb1396270c00b8015002616944c087a11f4626745c18ec30fbe307c777508fa11e01328c6c879041545de28986b8902317dc4084ea7874227440098017002a3a9c2cf89989d4f0e844e885b71d4d45c61eb84329fef08047fb4f3f87aa3cfa826c7a1192a10d2753c3a113a216d44f2917113d2005c00a80131302152c4ee865d05f60d8c4e589c3080e1e844cf899d1352309c5c18d01093e0d2c8bf8113091e45dc21a843303aa3a9c826517793ba0d8c3d0899d0026005400b899f18b632a45c18c27080e26a424f917f05f60d2c089917723a5123e323848f0b0945de4ee840705f60d8c4e589c3004e0f5c3ef8b731a920c8460f8ec50bfe45da821c9cb1386009c6d2869d20861a6a8b8c3a1191b16ac4e843a193ba0e840098017002a0d8c17d8c8d130245c44c98403231947262308800a2e3004c00b801513ba)) (q (ReplayFast.packedGroup 6 0x454c1ac83fb0026005c00a91e0a2a7074c0728c8f002e00540098105027a215446a9055238d450e0098015002e38cc4c9807513f2283c4f485a50b7227b44f286351bae17948a14e33802a004c00b8a211292283c4f48c8f0bee35244da89b9123e341c4aa8e331332169449f8f879f0e1e5c6ae4e33806600c431a8d5f1f8219a48b389d0941f005c00a80131442252450785970b6227b449f8e3322d627d40e9863522a61fa44c991af231319a47058d48a2d715848cb5153802e00540098025141e38cc2d8893f0b2e27b432e81d30c6a1fd430b892f22a619b429a85ad12ad454e2aa812d12a2341c2c38c7918a704146294e33802e004c00a85b1127e165c4f68a21129201d44fc87af0b5216b44fa89e503a618d48a980250a6a19b44a8894f1c66316c2aa8b75125e185c4c951538b2e27b44fa863503a6323c03a89f91396270c00b8015004e004c3698935040a012c8c5866912a2215444388fd1c66050412a86091fea031c8a94a0f802e004c00a8a0f1326005c00a80131302323c3d0899f18b645aa8c3c67b0d7545ae00a8013002e28844a4918b1a9138f620588ec941f469400b8013002a283c4c0432d865a3752507c013002e00545108e3d13ea24fc0e9879d134e255450789930c2e36a449785e3229f18bc3344a0f933e316c00a8013002e25248a78a0f1a91453e1eb807513f2005c00a8013133e316c6c687b712f5432e2aa862b0b0d076e0968071028e076c0db83589c7b01d44fc879d133a34044d28baf133e32a433d80150026005c5108949191e272c4e180330062009c2d585af0b3227d44f289ed092639cc35c8225059238f40a8810521e63a142c4862b0c6e18cc2ac892f1066185c400899307ae09ba71ec12d00e2051c0ed81b706b9323e00b801500260d8464789971c7a2604510837b129138f61b08017002a004c51089490b6238f2647cc8f136a341c64b879d140a432c00a8013002e0d845108e3d1291323e1b08017002a004c5108949191e38f61bc893e991f38f44948c8f140a432e86580150026005c1b08a21129204b4038803300620ddc4ea914f22d5432e1b0812d06b2041408f90cb13d945ae0398031006a09b413886d31399459603a89f90cf604b41ac8357020a047c11289ed0a96124c89951578bee36928a7c35502a206dc2db81da9e031edc4974e3d802a004c00b83611442252471e8377126938f66478a0506c238f48b083611e01432e2a58017002a004c7e0858913ea124c8ec4f01802e00540098a210f5e25243f787e913ea47744c94e3d80ea27e400b8013002a19ec65086d30dae00944f28e3d08ce264c34b87012339323e1b08033006a323a75cc12d006600c41fd835522ca10da702c54b0b11323e1bd8c4186722762514c6850d0e20024eec1a103461f824e6c2d105f11d066f485888ccb0b6c11f413383a6039409e4075802a004c00b8133140a19944a48037006a1d0451486cd126a115c49980750d591d0609991eb14091ce617683d71d1d19960968033006a0e3c19c46218f8a174662d88d280eb01cc03a87b90f6a1d021d0c22506bd04ce01b80351d72005c00a8013026624d42e8879f134a26244cf8c5b0c42009417683a10ef21d1c4bd90cb22d50e8600b8015002604cc49a8621004a0bb42e88033006a0efc19d894907ae1e7c4c989a5219626241d04621802e00540098133126a174401b8033006a1ab437f873313261e7c4cf8c5b0f8a2dcc1df833b13b117461b0837f230d14363bc8d15130d141e3108588874327f43a38778826700540098017074225241bd8132874304b40198035052f0e2c19c4133802e004c00a8033006a1e844cf89a5133a20c45d78133077e0cec4a483d707a60f541e08993219627f434183a1004a1d1c14b86ba87431ccc8d64297802e004c00a89fd0d06272c01386b905760a5c00781e903ce1bd47c186f9131e1bfc6b6850d235a241401284c90ba2320a14bc245025a0cfc14b887d046d0aee16387de852f272c013888f172a44747c14133806e00d475c8132833f0b1c0cf426f83d2077c190419f857610ca099c7a1134a2ebc4c4899f106232a400b8013002a0914096833f139600c401380350266009476a8993219627f43a3868322421de437986f50d760b8417282eb03ce089411b826d17fa13741c8838b1122209c49f89491aee4472099c017002a004c8d6873304dd04b64e68033002e00540098035074227648f78c8f130204b4500813313f20cec1df819f13aa46b437f873904df3b544c9419f802e004c00a83a113b200cc01a833b077e47c44ee8c8f130247bc4e589c3004e1e944d2899d13522ebc5c1849f086610d417382e3045e0d243ca834f0d7e1aec0cf91d10a0e14540bf84ef11d904ce00b80150026323c4c0812d140247c44ee91ef0742276401880350f4226744d48b83093e453c219843505c204cc4ab918913da0a5c36a826f04ea08941cb91f4852f47bc8f88017002a004c64789810f4226a424f914f086a04cc4ab918913da26745c191570866199414d89a712aa34044cf8c271396270c0138935052e0b8c4f48e05188227442da89f503963c0441988270c6613a427786669e03005c00a8013191e26044ee91ef0f42267c613899d170634048f889a9093e453c21a866508660a6c099895722ae46244f6893505c6) (ReplayFast.packedGroup 6 0x171c096857f002e00540098935014a323c4f0845d13b20e3c1c68981127e1e744d4849f023a100468c9031086a1d840e391da88bb2784647807513f226b4654899f0f4a281400b8013002a04742cb89e9025a02941ca893f11a6171c4e589c3004e40c44a5407193fa2784038811d878244d2038c017002a004c49a892f13fa278408e807513f219ec0528c8f025a3dc44ec838f00e2260414d879d1352127c73f4071802e00540098935125e27f422e89e1023a01d44fc80a5025a272c4e18027071e0e344c0893f0f3a267c4d28ca1184e344c60181fd00e227a42a6856f1822038c06d84ef0bca35b44fa8b8f00e6166c4ab40738096418a038c07300e200dc01980350fa911764f0811d00ea27e433d80a5191e04b400b801500261a547b889d9071e3e444c0830904521e744cf89a511c231a42a6845d14413dc603a89f9002e005400989ad05fa3dc4454898f140a15348d04f9193c204b403a89f90cf602940398071006e00cc00b8015002600d41c7838d130224fc3ce899d13523e444cb87d58afa0cec3ea83f69f2301d44fc89cb1386009c2a6846908c2263c1858801104e17bc0ac8cd1839a038c0c3411d80ea27e400b8015002602940968c8f1f2227641c789811396270c6f286430c8a34643aa876112f62da4668811c9f230f047ca4eb981ca47541944ddf87b636f62f987c699a301d44fc879d133e316c650867b191e272c0138ed513361a5c3e183db09d62e524fec013002e00540528c8f025a00cc01a8cd113fa27641c791f7130245144c949fd802e0054009893500ea27e47c889fc99a3004c00b8015125e0294647812d19a225244fe88b1195230d44cf87a5140a0e542cb893f13d2039475391aa99a3004c00b801500ea27e48fb89930e1246da4fec017002a004c49a80a5191e01d44fc812d061e08144fe83950b2e24fc4f480e506520f5c8d54c4180ea27e44e5802709da11840998d6c93fb323c4fe4b918c8a1f824fec07513f2005c00a8013130219ec4a4893522d22e444c987b50f6227847a789fc972301d44fc8017002a004c4e28709236e24ca510c9970b2a255a507c10d021244b24eac3df01c20ca24e8c555221114f610290e30f2a2f4a24dc3fb1e99117673984a504a90fe6170878a8667116c33f869a8267270c013830105fe2e3a052c033006a02944f28b91188104763d88992814b005c00a801319a2260422e80a5004a458449a8c8f00ea27e43d289a513122ebc6ef8037006212fc293874b1e59029605289e1002a004c00b8a2112920f0417e8cd1130201d44fc8a0f13d2323c0968b9112ae04cc199879d06b20d5c4cf8ca9135a0c8c4ea80e5047604744e8433393c200540098017144225241e0845d19a2260403a89f9191e00c401a83fb0f4241c44d489d5093e09d40edc2e1086504ce22e8017002a004c6688981141e27a46478037006214f425f8489093627b42a587a11b7a45aa052c45d006e00cc0188017002a004c01a83f9066625240ed89991722255c2cd89f50266029429e849b097d04ce00b8015002633444c08a0f13d2323c096879d06b2269c64d8132814b04b420c841701492e4622e8017002a004c6688981141e27a4647807513f200c401a84670f4a267c4d48ca1184e32a424f8b9113aa09c413a82e10cf6356c5e981ff040e3efc072831f13a23ae48b241db802a004c00b8cd11302283c4f48c8f0a961e844ce8d0103b62794249916a83b7283c4f48017002a004c6688981191e1e844ce8d010a9611740ed848922d5076e2bf89e9006e00cc01884bf0a8a16fc0ed89f5233705448cbc1051f8145ae647807513f204b42c48e73198704146615167844a09c28a9c07513f2149c2a289e508ce42421fcc7b507f1442631f8586826704b400b80150026041408f8133127d3db60e9813c87f300cc01a807300e20ce41fc49cd8a1614ea22ec033006a1174620411d823a029222ecc8f002e00540098cd113021e944d28d1318d2267c6548c27194201d44fc8a0f13d2270c01389cd14023db44ea86d513ca119c33d869717a60a7c0ff8fbf01be0394073910909d213bc22e84b5171e450e40e804ca213272c4e18027172a35b440f8b8f009a418e24684b09f7f32a461389cb1386009c2b785730f2e3d6c2778f3f1ad93db603a89f91396270c013820517223804601846908c2372c18082ff171e2004719832907a60f544134e3380ea27e42308469040a272c4e1802701ca470c7df829b04b1372e03a89f9040a272c4e18027064a3cd40728fbe972301d44fc82051396270c013846717a63ec47b687930f2a1a0433f84ef0ade3cfc79a8b90939b334403a876d0db6323c00b8015002633444c087a5134a2ebc09689cd06ae01d483189f8939b1db44d28baf00ea27e40398031006a2734831826c99a301d44fc8a0f13d2005c00a80131442252471989f52212264c3f587af0b6e16cc2ce893f13ca27b407284670a9615bc48d892117aa2e9c6e58cd10049442671989f5002e005400991d9191e283c4f48e3313ea00540098017144225241eb807513f2272c4e1802708ce466c2db859d0f2e24fc4f680e50ade246c4908925123e340468988b3136a123c6a48b75220a17fc30080692212245c245853b09553e1e2fb8f869c6700540098017144225240968a0f13d238cc4c99143127e))))) (q (q (q (ReplayFast.packedGroup 6 0xc631f8de4804f012c7bc91f90961005e31f8bc4802b119c618853c80270294647807513f204b400b8015002600c4122839307220e2c4c0893f12921e744cf89a7184e32a464d803513d2039408e812f064a004c00b8015025a0294018838b12920e4c4c08391127e00d44f4807513f2323c122879d133e309c4d38c9b1952039408e812f1e7e100c650867b1396270c01381ff1f5204cc7df8696826701d44fc89cb004e11a42338b95101a207c4a180510286074c8d48606825f039403a89f91396009c3cb856f08d2119c2308133103a35b402881cd028504761e98207065101c624980378aaa18ac2c240358026005c00a8037125e02940968031072224fc01a89f5072626048c589a0806f00d44fa8017002a004c09680a500620e4c4c0879d133e316c1c589490c2e264c8b98d48806b01d44fc8017002a004c09680a500620e4c4c0879d133a34044d28baf133e32a41c58949072224fc122867b191e0cfc4e589c3004e164c4f685a713ca124c73986b9059241b4497861713260f5c878826f046e21f444087fd0aae43cc5f68d53035a0242019c10506bd00c60388017002a004c49a803500661584097803113021e744cf8ca113fa16fa018c07113da00cc2a5803513ea005c00a8013126a0294647812d071e0e544a4893f01ca074c22e88531252253c69389570c6a029401b80310b0a19b424485270f5a12fa019c03513ea01c44f6807513f2005c00a8013126a029409680370066265c08e838f072a252449f857d040a074c2f185ad13ca124c19689930c2e24bc2aa862b1b861612196c0170026005409680a5072a24fc1c7894900ea27e44e589c3004e43a48e6411d8026005c00a8997006a27d403889ed126a0294647807513f204b44e5802713021e744cf899d1942316c6548d01023a24bc30b8993065a04ac1c68949040a38041eb871d0e3e0ca41908ecb06023c0a196c017002a004c4c0893f22e618d46ea411d802e0054009898113ea00dc01985550c56354c4ab85af065a24fa01ac0a5002e00540098865125e04744cb85a913021e744cf8c5b006a16ac1d24035802e00540098037006600d419d857d077e178c30d87c71325047603a89f9002e00540098935014a323c096812f023a258c5d388b3134a1e94502838f072a252449f82051d7104be0528c8f025a005c00a8013110a31a44d287a5140a0e3c1ca8949127e039422e411d80ea27e403889ed0aaa005c00a8013126a19ec0528c8f025a272c4e1802713fa24fc0978205040607f44ec838f13021e744cf89a5133a269c4d48c2711862ebc6808c9b093e2fb45008a211ce61aec24a8c411b163a9c2f785eb13262e546b691f716d22e3c4f082cb058a047418583b09883272c4e1802701b644b417182cb04ae04dc21c4a2180ea27e40fe82031396270c013822d04922da44178e7f01c63f342f58b94825f005c009801500ea27e433d8bd312ae04bc2d98a04825f01d44fc8017002a004c49a8c0308c211a433d89fd127e01c44f68555191e272c4e180270f3a267c4d2899d184e2ebc6808bed1402288435d8fdf025e3ebc6c58b690bde2e52510c07113da01d44fc879d133a34045008555002e005400989350cf626945d78bed1396270c0138f4302122742500c10d1401283e0ad83ff036104be06d80e304aa094c0978f91140319047c249fd80ea27e400b8015002624d433d80a5191e04b41ca838d130225243ce9169040a267c6018bd319522882432c07513f2005c00a8013126a19ec0528c8f025a31044f48865072a0e344c089490f3a45a4102899f134a3284654845d18d2300c5e989fc90cb01c44f6854b00ea27e42e3865d002e005400989350cf60294647812d127e38cc1c789810f3a267c4d2899d1942309c6348d13175e34045f688651ee21aec3a28f95021a04243b08a0f03fa2f4412a82530dfe04bc17082ed1f22362c500860122a61e343f689929f2b01d44fc8c8f002e00540098935014a04b4719838f13021e744d28c690cba171c49f8f711fbe01c44f6867b175e1aec432854b133a34045f689a9093e269c64d899f184e32847c286491f2a07343b091ec9fbf0b9c10182529f2b01c44f6807513f2005c00a8013126a323c4e589c3004e04f40a080e301b63e4421c8253059607f48964f9180ea27e44e589c3004e0b9c171824f1fbe410a7b8c86500e227b42a5807513f2005c00a8013126a19ec3ce89a5175e26746808bed1352127c4d38c9b18d2267c6138ca1191e08b41148a0f1f0a3dc40e381af0282093421c4f71845a08a4507854b00ea27e44e589c3004e2da489688e501b6362c2b78e7f027a11a412481cd0c0e41945e84a0f9396270c0138a0e90cb01c44f6854b00ea27e400b8015002624d433d879d134a2ebc4ce8d0117da267c65089a7191e272c4e180270b1239cc35c810d021208b47a18b6908c22194471869709c61b942664e7f80ea27e42a5856f08c219ec4e589c3004e04fc0a1810d021207347a1825504ae080c17191ec9c67005c0098015127e01c44f68935014a323c03a89f912920e94072845d11f647646e5c4931b53119c8274c418c1a36a2510c45d13fb13b42308e330266372a4a5cca117a51f5608f902d0b210e861d086ba88bb01d44fc8205194232a47008c0306520c9415083d5188101c603887bb00e2) (q (ReplayFast.packedGroup 6 0x188c2bf85c11c2603b45448a510f4226945d7899f184e04c42ff86010a96283405b80b5014e272476a91af0f161d143ef8981081220cc5b48b950e3e29e488d86a714aa115484d86850ade036c40041319856188c2a58a5101da2a2405389c902622a043f78a85070e20646a5899f1352036c0718c2718b615ac3e387c318d613b4150880d172a218c0b181b119f728340538fe916d21dd62048cbe8363043432489dd081606c2098c1310eea29943ce85b315091dd60988093012a025c6158a710c46152c52880ed15121e747298a8514f21e9c8db87c3136a247c443856b1abe115452c86ab043a07e452a844580960e0c67d41318c46152c52880ed1512029c4e4899f134a26746138c5b18d2344c5d78d010ada15ac6af87c70f86038c22a84ed14b20a8437f871300d229e447786ad03f2087452a84450926012c2c484b302621dd2222c46d088a10fc6e24c2b8c4618fc0768a890a9629446158a791b122a142d987ef14ca394c5404d89941a029c4e48819070e3622615c0ed15122944311857f0c7e152c2b08c2b150a17043f888190d8e267c8b08c2714fa15ac39491ad88aa1a9a311ca6d0c4616745424f858ad639463e18d0d88aa343271dcd491813334c753462394a2188c53c8387181136266a5899f184e15ac3ee84611dc9302653680ed1512025404980970b36299423387a5133e32846138c5b1812362453885ed210d36260768a890e1238ea604c4671ab6469c3e287c30d3a19fc34085ff053a3022311ca6d0b36299452886231f0a024c04a8097235a394453880ed15121e844d38c9b133e316c613865d141a029c4e487bb0f6e298453e8c6b078e100468c875d0eb6180476a87e10e22362485e4e5181da2a242a685ed0f42352c4cf89a5133a03946138c5b18d229642b591e90f861154231845905421ab460481f9043a2954025825503d607a44c74623877e03b45448095012601b403580970c461e844cf8c5b23d2394453851b78e0638ea8d6d1ad077e188c8d7c6ff01da3b5454451ad9f0a1bfc0768a892357025404980971daa1e841e3899f14c2316c3e185ed23531eec5385153a2a6267a8d2c7b714e143861e387c49f0b29441b08381071229646098a549bdb0f642194d89835a068c09e814101ae03940258a5914aa087419d4c1b8a12145c3bb40ed81da1fb454087b10f6a29f46948a60875f101c5d240ed875e02dc05986790c5237b48708a8501da0d841c38a510b3e16d42d58a6d14ca29a43ce86ff016602c44cf899d1942309c6808f85020a054406b91a7183629e2076d0e1150a37b437f91a514f2362453685930b3629a453284670f46267c650869d0f6203b28d2cded016e02cc1d786790c52306a6c4c0b701660ebc33c8097012615fc6c44dfd8cf6356a6f6c3af016e02cc33c8629016a37f405b80b3075e19e43148deca3431a04104519d8d061bd28c5c86903a90ebe30883ae976f0ce406789fc8cc70e045db80e50cc507260e48668a2e70a6c219426586be09941ac4bb98f3a2ee434d516b8e121a628b2c71d0f853b466548c5b07be3b4419451618a9a17b44cf8c5b11be1f0c2ea86e50fb945562aa8e30a17f42fc29c4d418e263502723c5f70e06391a8a9cc5b228b17b43e1513d8a9638c289ac5d10869445e73a85f72217261462d8e24a21314d42338777222e1a5a87bc5f71a8543ce1818feea07b0bfc81e50e3835620ca86ac69b0f2a0c9285bc3c715b134d61028d35135942ce369907987261eba839c7010de5419656c8e4115f5418e24f8432814b02941ad5043832e34ac81cc02102010ace19c8335032a0aca816c33507c70f8c1f2807c9f9b0ce419a86a90d56065427f82b3856601f27dfc2bd21653ebe3e187c70e320f446b64fa997aa34047ca85850b161d7c3c985570ab245527cacbd51a0242da2aec55b0ab906262f087bb036606240b64ee591be17547f087e10a22069c05e8175059620a44198b6910c620047e4815f061223822eec5dd0baa069c0bc8ee49e7b2574456910f0d35201e38e88068a533cf433386690a5205f44764f9194ba006c00c801d13293df66b187c71ee319848264f038fbe307c4ee82bf16d13ae6017802d0d3939fe4e78a4f105539ee6468305100139c6034897f0e4138ce348910e9b031e7c5dc8d809213132c4848862927f294400d801d003224fa693c2fb06c60d22675c1d10bf219a2647c1bd0251216642c8af2988312ec6954c3185d623b21f7c43f20e5004e00983ee8ca7004c3294bed8026435239ec0130e792f2e009913c9733004c8854a2180263df204dc013013502660098098808b004c022409d80260272023c013008d01260098048940b004c6754a01802639ea4fec0131ce127e60098bca80fb004c03e49f596fa34c24f6c99f194221aa26ac4f309a927a615582f8854b06340b64285854a0a124f2c63f0fb92786111833a93b318bc71349cb999625ea4e1c50921ed2606324840b0fc9252631a86668f9b0f5c3e6493588d211845cc46178f2a02fc3ee87df0d721aec21f81e9058e40e22dfc67b065a04cc2df861682672f444cd813290cb043432485868c2f3d0c5b4825305362e522dfc22d1f5e1aea29ec7610d7511760d1813c865b080c099c1fd171504be0ff82ff064904b6087813c814b19941ac407581ca005201ad07917b1) (ReplayFast.packedGroup 6 0x1cae0d880ed14ea18d48ec8de7151216c453485f71bae16e453241b181da29d4542879d134e25544ce8d01134a31a48ec87450eaa29f43a58a810e561d843af8d7f067e283405381b114da18d43ff8b7b0cda35e409585c3094214e44888d9b105d35e60768a75036229b431a8a850f3a269c4aa8d7f067e47643af87610e962a043a2875514fa1cac4d28c69133a34043ff8b7b0cda35e46cdc40b190d35e650680a71066094442589171af240725bdc0ed14ea283405389c903a2074c0e58833105e212c6b6901d0d6e124c53286d514aa0e147ef47ff8f3a269c4aa899d1a0203b453a8a0d014e412c0e981cb14a220cc425901d092629942d78a690a9617d4254c469182106c60768a75150a1e744d38955133e328433d81b114a2074c8f88697095213ac78e44a981da29d4542879d1352127c0d88a51070e074c4cf8ca123e22f443ff89a7193647643b0875f0e96283405389c9095218ec3ed8091105e10e421a889d1ada0bbc0c08d9a895303b453a8a850f3a26a424f81b114a20e1c0e9899f194247c45e887ff23b21d843af8a0d014e272425491ef1ad912a633d80ed14ea2a143ce899f194247c434b81b114a20e1c4d38955193647643b0875f0e96283405391eb16f6074c3369083095147c60768a75150a1e744d38955036229440e983871352127c8ec874b15021d843af87550e8a283405b80b5014e1bfc7ac878d0fe61efc8d3872312f247be8f5882ea34f0a6c150843a9eb313bc274866e836335fc08f80ed14ea2a143ce89a712aa267c65091d90ec21d7c33d80a71392168c2cc8a6514d234846ad91a7053e1f6c0d88ceb1eb22e528f6c29905dd469e23380ed14ea1e744cf8c271942283405389c923da469c2b9856f0bf21e4c3f08c1f17a618ec14f8fa6a3db119c0768a750f3a267c6508d7f141a02cc05880a7012a024c4e4809701ae05441c68391205e295410280df17720ccc34087e1183e200431d8832a02718e480951eb81da29d48f0c63b23b7102c3f051d98fbe10048ec8a609f0f0de47c351d981da29d404a8093012e1eec2bb8a70a3ab1c2433e8d8d0d3247461df81f90669470e0f98222a35f0e143cf51a58e2e35b26f3c74b15021fa46f34d7f94ba101c6bf8f4d14f938fe71f87c49aff29740768a750126025404b8b6523492eae05a80b104ea07cc1394b658c5e3422395c0ed016e02d43c7878b0e561fca3ebc3fb06bd04c637f8baa81db2d9454287d701da2a246bf8a61078e04c4534865d014e272420091c3235e29b28e1c1310b2629a28dbc17f08692d960988b64a35f16ac8268ed50f4229440e6899f1352316c24f8c6b18f210cc277829b1f551f5e09887d714d135fe0988a691afe164c5364d7f9afe025404980970fba18fc8d44e159a4a0bba6bfc7b91afd33ee3f081ab0b0d33a670a8928826303b454481310b3e16d45368a650a9633ec4cf8c5b22c2309c7098ce8a2c30f6c877c6010f8d33a667d81310b3e29b42a58ce922c243ba67dccfb1ac1458650680a7133a2f8c3ba882ea1df04c42da8a650b3e29b467d8a8519d203b4544812b0cba029c4e4881d10d224446b681d507b243bc1c2804d09261e744cf89a518b6344c3e284b30e362732877c3d90f423b544d4829b093e10ea709c5ff08c615aa674c40b19d21f8267dc5b7026133a609886490b3e29b2618c36f069d0b961728c308c471c6c17587788c2f152c6084163a2de11b2098c1310c46152c528857f01da2a242b08a0d016e02d405980a71392058c54086170cf218a43f087dd0e8a0b2c3c6878f0dfe33a454285c11ac2384c36a86c7133e267452a8a791942316c4708d0117c636147b58e010f8621946da858703fa43bc0488109106933a63118a51141a029c4e485b30d8a1b4c5328a7914aa2f5e6e58b9f89263ea447c46178ac204c4311857f00de17040b18a810a9603b45448d610bc6283405b80b5014e27244cf89a5184e316c5d7856d0ad61f0c37f87910f1a384c3a2861711c1058e0768a890c4604c42a58a51016e02cc05389c902c62a143ce899f133a316c6808865070e371464186290cf2178c3e187c70e320f6c5ca8cfa82c704c405b80b300de33a433c413182c62a143f78a810262331c52e4a5986da03941eb82fb173e0eba098c0ed151229440b18a850fde2a0452c8093012a025c09885ed14e21d2c1a18a7917ae295417691611d1e38fe1e38e3ea2c346dc5444bd78c4629440768a89016a02c404a8093012e0e4c366827504e616cc0fc821d044a2994817849301ca0f5c3608bd70651296605a80b106c20e0c1bc8a5514b20d0c53c821d0d9a09d20b1ca51070e188c3d0899d0a962f8c0b14dc587b21c6c76a41638c4629443d0899d1a02152c4328cfb0ac21e6c311857f0b821284528854b01da2a243d0899d1a0221943f881631352127c09885ff0c02283405b80b5014e27244748b9507b23b548d7829b0e3e10cc53c84090d8e20cc3c587451b893fae07283289b8b1e544d28baf133e309c2a58a0d13921ae435d849503d211b440080bf0add362638d87c505321de20b1c6230f4226742a58be302c530ae28b8fea97c734045f141638c4629440768a89080629642a587a1133e23843cd81310bfe180405389c90fe2058c1ec8b9503621f843248cfa83632834053840908162da20b1c5610f36))) (q (q (ReplayFast.packedGroup 6 0x840944f978cf2166c2a44ce5837233927b6c19103b13d0e5698acf06862b5a79ac3c723d13ad62988465095539ee2ed85d5035246e2722c6ff0a4e1e1a71fc5d118d50d46206830306a1381e2338e4a9bff10343f34dbb83da0a026dbc6490fc206ac2c64db18926367e3aa8e4a9b271d545684d7b8926392a6b0cac306062b026a1c3631b2535062a58d1fa29a1f0a67acaf9040a2aaa672c0d302d9330e6a48ad2997301ac00c8bec99473ad458c85ed16652eae33d84671a812e260e98d1f1ab92de611d8356951303941bc8f6c950b319c4d64a8180d6006c00e801913250b2e03582ca88971e4c2254457848a115a53ec37d19e929e61878004875f0db41d7436785f60d9a3b4c70d17111d9e3b380a30ed129d63ca8e7a94db19ec6a1432d805a0cb249ac02d126929a61b5912e94cb01048964a61861e3ee252ec03f1e85100e1c3840294ab0dfc8b4436786ce367a528c67d20e528861bb8f34938702bc4e148ff808243e2142c295201107d60fa828481e303c406a48db80d632e2165c01b144106c62fb8c5e81db2c8c7e08b30816f048c05240b5877e035c19b4097803e085c4fe409590aa221c0a08cc304a9024e1eb806d86c6381a035c093150a01ac03680b5016e06c453c86c50f161d148ec409381da29d446d879b00d601b405b80b5012a024c04b87f305961e3246dc0ed11fd01ae0768a7500d6236c544406b95021d2c0768a75012a024c04b806b14fa1edc3dc8a7114c218bc3f14a0d83962de2035c70300d527268578f0c929318bc2f386668fff309c6d247cb86420ca418080ea8a0f036419242cb8e8a15dc7228a708167012c1c182588163047c1c6835a814f0fec622406d836229e437f873300d901be4fe8bb7003e0292036ca8900d702c416589b5192e36ec16589b51a0e215448f80b101da29d4053806f14d217dc3df806d00d602cc52e838f0a0e29b42a5856d01ae0cdc1fb80ed14ea0eec8cb8c6c8a0f29741c78d7b14aa03b453a806d00d615fc2d08f9914ca074c0258143028236dc08283f7077631b2059c0ed14ea02c416589bb093e02540498097016629b45b28a710f7629841e390311bfd02ce0768d0b14e902c60768a75014e01bc53485f70f8626d464b8d61136a341c48f836101da29d405980b11af629541c18a511f32362c06b919a814f01bc53480ed14ea17dc05980b1012a024c04b902f014e0d843e587cd06f226d45288f99123e341c2dc854b1b16299406b84930a0d1f2e04b8095012640bc1bd8a84814f029c48f89b50595029e0378a6901da29d42fb80a719c90b2e0378a6901da36c2053c0a714c2025c04a8093205e341c3e5806f14d203b453a85f714da36942a581b1141a27243dd8edb0f861ffc1f789af13720b2c4c78955089625223e5c0a714c2025c04a8093205e01bc53487cb01ca3a9c8d447cb8afe2eac7cc8a84814f2eac5428097012a024c817806f14d203b453a85f7079a0bf43e589b5123e22b419180e514a2029c2a58f96814f0bf41e6832301be2f640fc8f7f01da29d42fb81b114f2283405389c90ad6115435586cb0d9a299452a8e1308b23fe25d5c06f235629a25bdc5f716cd24661e68a0881ff03941b3832280df03b453a81b114f238fc54285ad14ca2dec04b8095012635ec81786cd00de03fc2cb8a6d092615f423b8635214a2eac48c8ca3020a162c7ef892881ff38fc54285b116f638fc5428d7b00d603fc0678ca3214b0e4c52e90a51a11328e00f80ed14ea02545bd8e3f150a06c453c86cd016a02c413985970486328c5364d7b836229e436680b5016235ea880c0fb21ef0e5c19c4e3f81da29d43ce899f18b6025404980970f86179c71f8a709af708746bd50e3879a1f12852c0ed14ea18d42cb8a6c84a70a7414c825296f72dec5428a550f3a03b453a80a7012a024c4e48097133e269462d8baf0f8a1f0c2fd85fd0bce29c43dd87b714c229f452083cf0d061d5411686b90fba440c3ef4b7b94aa165c5bd8a6ca00b463c4b74b7b8b5a29942d88a5100de03b453a838303a6124c0258a0d014e272431a8b7a9fbf316c5b94f1d8cf643da466c8cd07c13b5e1df917a9bcf0f5c88c912a9b3732846549110857b10d421d82bd05dd35fe00f81f313f935e617d834c99d3119c2fb8d40998b0f643e24bd78d02077c34c49ed8ec21f7c1639186859703b453a86351a02283405389c90f2e0c0417f8c870fba2f8c2c388010596438a4adc3cf22011cae3ce895b133d1af64f6879c890b0bec76b41b1836212145368597090a29b40d88a690d7a168453246bd81da29d40d891d91bce2a242fb874b150219ec3a280b7016a350c37f878d0f4e1e2a242c72b14a2121453286bd14aa33a453480ed14ea18d450680a713922f5a35ec48514ca06c48ec87451afe02dc05a80b107261d2c33d849315021b4c35e878b04e607e437f8225198a1a62674c1b1090a29940768a750e5629440e9863500de283405389c914aa0e0c025849316f73ea442888f9028640142584485836216b40768a750e5629440e986351afe47640d880950126025c5348b7b090a0e3c81791590bee379c5444b7b8e8a03b453a80b7016a1b5c3a58de715022a243c585f70dfe429433444858e5615fc6bf91d903621a34049874b15021b442428021004604a405247ff8c6a152c2fb8ce90b09) (ReplayFast.packedGroup 6 0x107c16b82df0d1a0fec3b686c9232d4aae3418d6aa553106c34683fb0b220d4c08f805504da3d8c36292a78b3a4a9693c92a514c22bc457d8aef15fa445c57b52a595a62b145668ad1222e2b1a7b1c6e10eda4a945808b2316b62a9456b82fd1ec54a9692991978f3a3b8c4cf89a5192e32a46898baf1ffa1f7c6c9919720822fd65fa89dea32f010460e919687eb1eec3d983f499eb33d4561528d92ba25a434b925c8f572bec5798af70f562bf26d8cb4d16a62d6c5888b2f13c31c246d843f593c2107c05383f493c3028494643f587ea0fec0518e590bc212ec4f092a50b521b62952d29b2547165c94552578b2e16c43d6835b22db034c0945009800a2bec57c8b0115fe2aac561870922d927861fa809f05a20b6c16f80a324c60fec22a841b0f4e16a42c985ab13c2495c01081292011495e04d80d320130d6c929836124ae1e724f0c09f0b56164c2d484bb13c200840948c370dbd278604f9281013640240b4807b252627823d3d2610f1a1e9c3f952a1872e0cda930c4b909ee151a1fac7bb07e931161bd836315d50fd662283f50376107a1fac3f524c14a060689280a53f0c0c2a58dee9c8f2c845ad8b2f0a96391a91bd23706864902622c4bb18894a7650a87c4988b027c1fa83fb18894a6e25d86d8a5330d0c5ab4c45988a27c602b8487004227c294bc4b909ee121a4f0c16d19ca034461b89e0a52b12ec243529380f201ec1fb52638f76498a936c3d7159d498e936928d00360b5c46d92630d4607da0aac10f02a94a360e081bb251a1782931c7b7097649b472c809f0046007c9318480a52328545a78b550e022d62947d1ff0f3d4a363db8e58a5171f843ef874b24814a2622b8ad4a48f320c9235287838206ec2f05285a4f20014941caf906862bf2940c18b02d949fe36286cd24fb00145798af7190a2bf293dcac9159a32145695279800a2c0293bc00524eb3d3457d527385fa31ea938c6830d7549be58f854b1659446688c8ab4a4db1eec935c0a10146107a932caf30a962bc28ecc02308fe476493252698046007c2f0816d00f2499e25d847ea4cb07dc03d8286a46348c458d526380f205b4930c3fb188b31142f0525f92ba25a492e8f1124b149765a48b291616496e2498c1ca4b31a6c51a8ad1040a2ae292bc99f192e328492792559e9a2d52927c7df249e3c3c0168a3514f628fc8208ad0a4a73d345a952519e1e1f7a927cf110fbe3c3c5dc9014a49b0bdc3f9878ca47f48fc5ac524b9906367a924c3990669367e50a8b5116962cb491d8d9ea48f2d443aa87e4a48b2cc431a8b46a4870d0c919d233165149065968635168548fe5988c85168d48f6596914996a248ec3aa9148a477124c5874f118cf63c4291ccb9b16a9391e7238b56a46f2d645988b550f562d1a723cb531642391c5a25235965e18d45a252338c6a2cfa918c5f7167d258e24f8962a45f2b6c5748ae71cea2b8a916c2fb170d48ae25b84f708fd139e2738faaa453124c2a584ab1202228a913c20506ee0952912cbf9230d488e11687598eb21aea7e5cfcb0af90a8e3c68787059a0a8c36482f6a44336942b5854d1649487e1bd8d6316e94876364911aa43734ec63552198616263a108c211179134364c48d130eee3434255508f83a2074c8474f0582b23c12512cabf154a2d645128b46a1b70f3487190db0765485e1e68eb6a42b227415e521387ae10d2908c2d10f19483e15982e704b13f660e68fd8a41b048c2c8520b99720d6a904c0db06590ab63c78787055a0bda903c879104d48161df8c06a0c7418c4dd4e8f85da3a3a901c19303b1266600e8019003626628fcc0bb0231471625891f909690be6139827105520be264ec38b16f119de4fe810100ee088a2ddc38900961e9464e813e82a3087c03586ac8087010c0a886770b7546c63ae91c4a19b46048664f258eaa3c92716c54b23621e72701c6350bee38b43e392030f42269c4aa8e03190d480e2118c869c5b17dc31a89b51372325c4aa8e2c8f0717b42ed477f8f061dfc15a504187ae23544da9171086a2dcc6a4829b1e0605fc8205201871601aa8ffc38706de2a3a8fdc387153d47de1538286a3eb0bb484e485995be216455851f1878e100463590e1086a10cc2f885f322e62e5478151ef8ea241228f5c7950761476611c86e087d721b40ea43e987d60fa403e51d3898623b21cfc335073e0cea8dcc67d1b1a1c245df51ab870a2ac28d4c63f1c6145ce150917285670a748e9422786d60c14113881480d701ac159502d80d640b27e6c06b1f99004e03580128ca701ac3294bed80d62fb239ec06b0e792f2e0358bca973301ac5cc401b80d6006a00cc06b00310076035801c940b01ac5024a0180d628024fcc06b13f1014e035805280ab01ac02a407d80d601f28cdc20717a20a841905197947e290c51d87290df9186603586190c2a01f28b5c67d22d5463e1c88f38a2d30de487846f180d600743784a218ffa2e5417f8a20a23701ac10e911b0d5613fc159512f97aa2e0c6b8912d8f2a0d3288cc22f15c50f8e03583e2a1f30abc0cc83f6a14b2ff441950838cce420c85f50738bee35427cfc06b003a3e7a660ccc1180540262be85a709013f7e00f8bdb071e033c4d94de980d6006c00c801d126505562498d3101bb37a42c540cd972a1ff406e815501993ee6091835e9f33)) (q (ReplayFast.packedGroup 6 0x2fb65f6823b06ae0d7c1c8916c893b127494d52e38fbe4b8c57d52f78fe219e40d981d88f574a2c20087aaa5eb0d0c58f50dd99064372023c26507160d5c12e8239008e033c14b42a7967e0d0c5a14213842607dc153833aa5e74a4c19d449d8f6e1272978c40715b14bbe1e683b6a5db4a0419d52eb9662354c5894d61979a3582974c9a5175e2904973cb2b16824024643449d8f661272972c40d15b91f9629087e497db00645f682cb06bd127696f849ca5c7103457352e18f3a34744cf854b19422ca45988a3516554b7e31492dd8fc21f7496dc755201142661b78c4515811486580840d15d913ce279840d0a422be2279c4f315c9148651a8afa89e72b9c5248a2c893b029c279849d0a4212ec24e84552132015c2f081530b2646d43ce899f134a328462d88c3175e497495b92d996023d3c5aa45218976148296ac40115f14b465d78a408a43426424085e100f24b42279c4bb09e6148422a9099090213f42f08153249e1e744cf89a51942316c4618baf24ba4adc5a3914116614ade788869714924b2c51a87c1083a2bea279c0a725aa4adc03c84f309fa4b5e2f08ce504c94b5625d86dea5a7100458052539f160d5a8dacaff0802494a804c40115f5148622a87f3014e12ec84c848100ae01e427b84fd2526178467285910af2122496985992012120c290878d04d209ac19a924f0f3a46d44d48b01168e2a9456b849f20a9493e57f8aeb081a494a8dacf110f3a47fc4cf89a5192e32845d78a31236a493a804d00907460cda969c4bb090201e484c84fd0bc24b4667282650dbd4b3e1028ad6893b183424e503f96022d6c55f8aed06e60ff481f4fa195f22d345678de11f421e72965d2b90f8e354473752c595ae414c55240a78f76029a960c74b0eaa2d4295bc6c90daa1202958cb2b0c6a2d027c7cf8f16514abe23d86e0a45b2ae49168ae6a4ef1d54573527595ce1c0c57452678e061d1c39c40a78f6e029a6eecaf715b22aac5618aef15e62a4411786351bb931062ba8c40970f0eb457945df95fe386456a435386e62e1a053c0a70bbe0d4a92bc61300f9106e3ce926686ab2c8c2a58b3086a74ac435180a70bc60fec22a92c500421144227847308ee1ecc93b83530d9a106c95388d9257e0fd46d2891f136a0d5493a441b8bc60fec95e841b071e4b3419c83bf01ae1d9e95b89b5123e15cc292cf4d16390d4e3d986a309fa178c1fd8455255e1b842928353083514969298d3b25824b2c1aace1915a6389456843538ece1ecc2f183fb0b2206f48fa835306aa047c338805524ae149413682d10de14ace8fa8590a55f178c95e862708364b34957859f0b220d4c4fe52afa55e374c4da891f192e4aca966c33b066a0e340805277a58a029c3d992b108ee113c35184fd08aa1b2436283fb24ee178c3388673259a48442c881bd083d4b361fd92531a764b0463592cb9646185c59852778c4e49dc95ec19725794b16053857525893a2e5a98b5b168a2c445ab92171d1639d2964caf3021e2a42963cb5516262cc46988b58a58b310405352c3800a4b06578926518214afe5788a61158d495e7e1879d133e1f7c62d8fdb1c32495a95ec199067530f661e8da4a5770e3419c503f96022bb45ad903f157d4ae66358af8a4230b7c90852b1814e15d495852b79e9a1f1c5aa52b59636185c5a652b38f3a2c846d28b2ea563029c94ac4fd25294abe5918b310c2e2d6a053c7b7014d4ab61f1833aa5332d3494c8b5a814f1eec05350fd85da1d1c38190fca4ff16a493f521795fe2d4c5ad8b57242e2b52955c7df1e9a1d2c5a84bef96a62c4455e8b2f15461a0c3aa849317dd05b65868ab9165605b454f42d7a4de152c16b529f96aa2bb47208abe9bdf37bc94f8ac89bdf2f345308afb24ca2b645558def15f94a7e5698ac315822b44563929f154d034e5908b5301a62d6a792c54b1e4931ee9298ee1133e26944618baf0fbe364c5e6928918f64952944d0651555499e57f92891579498e279845108fd436e57f8b5316ae2b5417e870321b5495e3a58afca3eb047c2e24ced99da164246ccb0114c22b5a1facaf314c22b2216bc7031655034e5888b45222e2d5a053c0a701a505b6249904e82d32edc1ad40d3a4ce107c0518e5924c60b4416b82db05be106c1fa86a307f611542e385e10f6605b42b0847708f611f492b809b01a605a41ad807d06c20a3415a83bf07e630dc1c688d90b8619749299255077e1e9476a899f134a269c4d48c5b1a26326c24f8dd31ffa13bc51291b71f55289680389ce91b311542c985910f4e122446c87a5134a344c8fa8a25162547d676a92ab15f61c0c57e48d996222d1455e8b571546012c8fa88d909614aae3d28ed51352127c3ef84331bca3df43b88b42a55349945798ad915de2aac5348a9082ab2c7458a8add16062a540aa8b1ea50f49945798db51521499e0508e59250d05b620d83f524c60fec20f80a305b639642f08153250205b401080d306b61eb41b086a3232e0cec9499266a32f494c3cf899f192e230c3ef8d931bc2277c5118a5f20822c026f0c2fd1bc105b620f80a31cb2178494082d105ae0b6c16f86a308aa026c0c4816d089e11cc23a818d06764aa48cb86c524fe15248ad5197883e028c1fd9253255a1b248cb8ee316022d545918b3115ae0bf495552ad8fe2152433c928aa32f) (ReplayFast.packedGroup 6 0x4bce41886f4a5d30f5c75b40438f76010a5cfca7b147e2c344fd8a9f15722e7c0b6525195ca101c928414d8676053419a4ddd96b62cc45aa8b130f3a1a0c6ee52e18e8e36ba96bc5f716394a7662d929c913f227c51a52cd96a646bc55c52a793da23b293fcb2b1b062b7a934cb1d1b062b72930cb4d25c22c6a926d2d524a1015e0dc81288087493402180570b2e3a2a925c00515ee2b646858af29d171edc7455243a47e367c921924aa49f2984567524d808616a402bc0790976015a03cc7b300f148be3a586c0a0f74b040ee8d2b98e62b620eed2c11a3101e60ee80790086165c93f49a395562bf4561926715f515e657389a31571077602186a300f215e43d6833880f3010c36586a3014e41ec695926300f21edc0ee86cb0d9a1b1491792a71bdd48be36286cd0f5a0d6467285e10c522e6c0b541dd8d96498c69586a300f24a4c8ec833b066a03441c781dd0bc1308e33d8205184626b2906d309166147de5ac85f71685476619d833507360402620cd1915fd010e6208042a2db3c8c5804e6b845e39aa785c7c7093b0f1c1eb8ac2808f1f1c3e18e6f0e0631ac57e40438f6612743db80470d92010c785924ea06b00149664f0b850e1d543ce89a5175e329e68c92888f4f1e744d28baf25120a1c3aa8a4116ee1f7499191188743043c819428795f62ae481a8ae684272bfc5a98abd16422bac59783031c821a0c2a58fee8087127402386c90d8e010c3db86a3014e11541d08ca70b26084c0028aff15f62bbc5558b0115ee2b0c3aa8f0b0fba267c4d28c5b1a2616645488f790cbe3522109c7b7236a1edc24e80470d8e1b241d080a70d46010c65385930b321e7436489a513522ebc24f90990d461d5460e8a410fba122411286290b2248342bc8045042607dc14382d901460b343d350b59e9e2bda84ccafb16aa2d0455c90b5153d329e65386290c9a426400290a597362bea84cd099071a171284ccf3900dd329e23f807924c649a42f08ce50b220d7c24180a3047d0e8624e80470f6e0e846538e8ba5ce39663aa9320994f46d432e86c90d8e11542e385ab194d37763aa8c0f17d1329e3ce89a51a262ebc7fe816d183a29043aa8f4d00820b1c32884910fba06bc4148493128e192a328c40115dd14660bf843a8743127402386c708fe498c36480430f6e1a8c05384550a3211fc03c9263236a3b8c3cf89a5175e4b7c2f0815319ca465c80487550d060e8228cd2f3250217843149293236a0cd43ce838d134a1f74689875502d9011e02187b7093a011c25d8519194e19425f7cbef0f3930066008f78994f4b042c98bef194e2bfc5bb8aea994f16649474befa5822fba328c5190976194423f4c7b96b2148460a4bed8e061de2328c4f700f2498c35192930ca24b040698bed21321e7c5f7c9a513124b643ef8407245d2fb6518862925da1782328c64d0bc2167c97b451989764c520eec6291461011e3db80a70a3212ec32886e1048a0cfc22a8265024601140ee80472582164c745879d0fba26946898baf1ffa1f7c80481af1482307401f82c7046e144c8524651a4c611fc03c86510dc1146602187b7014e12ec98d851917dd193e5208afa8a334b0422a87f1236a09945f693210c9e14642f085ab22d9146696084c10a3219e42d581d90f3a05c44cf89a51062344c5d78ffd258e1f743ef90090d06290460e86f3058e23fc38787030e2227fc5ca4bed9cb22fb463d4befa4c62fbc23f4c7b994e17825f7c0790ca34b043ee862925ad090657e8a6115a505ae57d8a6115a103c631485e08087027c24e91d90d921edc0508e5903721b1c2418c490d46010c5f782410ed605ac2f0865124c249343f9878d05460aac0fb839f013200140788ddc82d7027c120815302d602640fb91f7073e31ec9278401259b3b8c3cf8c0f251149de57d8af71b3a2bca5f7c0a11cb206e4053835f06b20d84112845517de46d497487a497df1b2436385ab17de1e944d28d13175e29040b64043814239640dc84831892027c23f807b09ee0a1c021824103ee02640b585e10c52493c3ce89a5175e4a2471392770fb9040e5808af70bee2bc2021c09f00f60a1c03c80a10ed606e4949924d0ca24c7c2f0815302d6026496681f702061704112804306c2465c8048a41175e26943ce92af88022bfa8ecc7b7014239640dc849d014e476423d92af09064c661328c49262b493c0dfd2c1262a1e744d28baf16ee2bec577931915f906e60df81b8a55f1edc053849d255e4762991c63515bd47660508e5923b24c6c367848308fe13dc3f8931f264619642c881b983721782991ca3124824b9c3a49320a63f194498f85e0a3b3027c351931b0d9e476404c812104c94c6e25d86e09c8f4c6c72353219a322e1e5c38af6a63f06cc33c503586060dcc81a531d87160cd21d1c5ab07454c6e945840116022bdc5788e0315e54c666988af2a62f0ec40d3816085030edc1d982c305014c5656d8ae915ce27d456f531397e6275a988cbaf1ae121665798adf07fa2162987cd5315b538de1818e36a61b039468e530b9dfa29ca984cb270bee2c52983d20704114c1668e818318214c0e1818aeaa6030c0c47052ff86062ed2943d28715b14bf60678044947b1f8451e840d15f62f1457e52fb96364bd697a8b22a5f32be45bb8ae4a5372cc45918ad718de2a927d0d2d51f41)))) (q (q (ReplayFast.packedGroup 6 0x68c0a04f83896212cc272853a9c9f073447643cf879e0f441d58f831e190a1e3ce899f134a2ebc9448e4f050e39043aa8c1d14823d344ed8a5b15b6311c248848d08222b7c52e830b1322154406080c708e216ec2cc8a8e8d3f1a7c0214e4f9572393c5544ee19dc22b0c7cbcd931a313b863ce8ee10b8e267c62d8ca911863e5c0028e1921c619742778fa11e9e2ae27d0c3cd05fa10047b2837f1e9a1f7c3f08c1f17e63af453d8a3f23253e5e4d28baf133e277c52f8aef15562bec32787551e9a30743ee8c470912144c2468629035e2bcc52e83010b222644082811f018216ec5484ee19dc226945d792891e9e0a1a7b1c37d027d3b663f087dd0e964c526f7cdef0bc1391e4c48e749c1f20c437944158d061d1c71287dd1a3e26d44db854f0aa225a44c48a4118361f7c20a8b6c9bdf16d497b4ddd994e2c4a6d8ceb31a91329e58185f71611312682e8b1293e33b8c5cd932513e12fbe3f08a3d9e9a4ac24f8d22d15a120e630c857c8f0b122470447678bc6359225ec4bd0cf11bc600c86f08d47152c6ca46278c1e495a0dcc3dd214106662be80fb0b85065e3aa8e2e82cb20443ce40a79dc63d2464b80a6829b1f8460f87df1e9a1d8453d8a3f13f62d545868b2b157245842498649070a43344178d6d07b245cc76a414986ae0d7c0a483a4814f1f7c6c98f4d008f29ec51f89fb20822d52021c04703724a540214079a64e015e1eb8ad4808f1ecc0a686cd008613f40dc81650f7601e4239802300421a8c0538455032e1edc0238613257a1e12023c5e3033201f402b91d9077e441c1c782250672035c3b392c125a6402402385759c1e49c202bc3f31bde015c3d6835680af015c11f4199a5b2011c96089b512d2329a0cbc59d0c4e1eb40cb8199067a1edc3c2414d8f6605322a4cafb1b062b620a6c7b703721eec03c86a3008600842a4814d25b115264da8c97267105362f18f0b1ba64af419d814d020112e65588b2b15be08bc9384487963214d45814471955e08bc56e444f9a922b42111cb530c2e2c720dcc5750085059636286d1090d0376623849301b9034e5778aad1cd62b6a02bc2d52665010e05380430042008c228844f01a61edc3d9933b0bc21eec0b2822300ae11c425d89f10372312436e8265147a48dc9194471889e114401086a308e61e147b181b9189248fc86e81dd24822bec577818995ee445c57840578f7617840c4915b0b3a12e427b8549252e028405186a30d9a3d8c11f8def06be0d5c1ca80568447059422a847708e2165c2d4924282cb114401187bb0bc2008422786c50da21b4c41c89f1090e4a5c04f8165037201ec11f8c4904460d7c5f7929323b2492a5f7c7ef263d20e63dd85970b523a2a152d291054a2d623c2c6cd25491dfe788928c8b832b8c2fb8adc854b2d545898b23169e4cdc5a34289a5ae2d02109cb0d15722cac5688b1d153e152c03a41bf9562390456f41278fba1d5499640d38086029c99d812709761b640df87b30f6e1eec227845508ee391c2c891f517de034a0dfc4bb0db211443db87bb0042113c22a86a308ee11d43d985e10312171c37081bf03724c620dfc65d02a63d8c0df857f0fe23e5c281821315fe436c5ad4213a5821e744d28d13175e3ff486e87df201206bc520864b007e0b1c41c41bf8dc24b048da81bf0b821e743ef8391134a40241ab8baf1f15049e021933b014e0a2425d84510f6e1eec010844f042611543d985e102a61b7c09381b918921dfa093c45502a60a9494089f10f0a16442cc81271bba46d46d8879c9bbb0e2c19b4db19352127c4cf8ca11f421e9c51a9197216a4b1458047a796aa2d0454f8ad11cde402476c47859b6237743ce899f134a32845d7925d146a4b9a109c4510f66008c3db87bb0bc2113c01086a308ee1b243c28f63013e06e411f8c4906be1e9c1094f63854a4bb23c2c44f08aa001457f8103206a4acc961428989764cec021802108a20a243db87bb089e029c3c281b918923d8a8cbd2d5146a4b4a7b1c1b90bc2054c3d984550efd1e162f081530f661eec22a89f10b2616ac02b877f8dbe46d46ee82650f3a267c4d28ca118b6230c5d792b724b90a26021845126761ecc01187b70f761784010844f014e115434686a308e611dc364877f0b2206e4672859f054a4a0403b812706760a241d28357044a08fc16e8f63201229045d789a51e924aba3bfc0a700860084011845126761edc3dd86a308e611dc23a86c90f6617840a98189232e027c0b281b9051608fc03e835f25b2084c3bf83bf0f3a267c4d28c5b11862ebc3e2928908020ed468c841d0dce2b9a3bfc2b50efe1e128cbc153054a4a0419d91b51e923b8c4d29197175e194480492db188e100457947858f0a19e299fcb210a962cba99ec4ef0f894cee3dd92df8f6e4b7a99cc79d2369436e20090daa66f19f43a49108a66b2b1c1028aaea6670b3c15a5331880e2baa997cd0915c92d7e1b78b5e8a37146c291878ca65b3424573514b95a62cb458f930915d2452c550532b96522d2c6428b3ea6374c6c595436795ce2cac1b38a9ea6531d5455c532796a62d6c44f8b4ca64b101c573531b96a232145a04bbf8e062efc75b52cfa59e2afa411c99f134a316c4188989104533de67b89e6a62b101c57448239d6e389438181850ef21bd437b82990d12208a984d1f7163d) (q (ReplayFast.packedGroup 6 0x33120bec17d0cdd464631c863b16d22e548b2c5fd07b61f1a877c22d0ec2461a86dc4ef0d2d40d64d4849f133e316c1ed91b70f8d3f4e62d8ca10e3a46ec4354f75808200fc35f480f8cf6267c650883b134a2ebc4f68cdf18b6309c3ed81af230e1ae401f8513101e4392053c7b7014d37b61738dec9e93316c6138b1b147629dc4fb880f0bfe4ad467ac4ed0f8506c61ef90ee814f03c436f876d03622d2455c80a719ea4b343d98b550fba1d8467389fb147e29ec250899f134e325c6508c5b12aa3dac2d38b411c8637ec71ec5fb22c937ee0348b95122e2da429c89dd0cd9010e22a8dfb008533d655c8b491e221ecc3ce8b1d16aa1f843ee876119ce27ec51f8a7b133e328462d8f6b107605268b08e3c814f06c40788b49014e3c4436f87b30f3a267c5aa8ab90292169c5a086350b2a2caa0a4c9a5175e27b46508f6b18b6309c4fd8a3f14f60c3c58e883b02920d841b9838915ce2a7c67a8c1f101e168c5954cf593f628fc53d83fb0fb63ce435c8b2b0a26203a0a4c4a10291203e3248b69172a088e300917d0f8d05266508b1d107626945d789ed1352127c4d38c9b133a2e0c7b58c5b184e27ec51f8a7b0b8e45841118069172a307c47b8b6902921924595880f001e08a424c86be907711a438e8696901f307c62d916113f628fc53d880d172a35b45b48f5b13ba18ec0d688e1086a2d041e3859f061a2a7c05f813c829308bc11386bf069e160c0d6814884472c744fd8a3f14f61f6c35c880f220611a42ff82228df3074433743a98a1e46420d8c0a701e21b7c3aa81b107521f743d98a5313a62afc3ce8449933e26946508c5b175e45ac51a8d511b1a30744f68f4d053a13ac0c2910287533c4425083a90f660d845cd84490df22a1a224cd17061e3c4425085c70f3a26945d78a410892307237ccd170b03328462d91d487531ecc1d444499e9a06bc2898831045208bc116803f0eaa23fc419888f11ea3464224858111c10ea63cf8f4d134a2ebc60e899f0eaa4894114822f045a1f7418785c7107606bc289883118b600fc47f8833111e23d422488e10752160637c806704fe3dd2224c5130b02112424c483b9a321eec52f43a9874e0ea46c692d28df3238c44786f883631ecc0788ab70eaa029c36f85c703621f742ca85a7246506c618784a1070a2c6c5a78a3b14ee27dc3aa8f110f3e1f744cf89a5184e2ebc60e92231c82426c7a6851311fe06bc4748fc71066238447a8cf5107629941d481b121c933d658d8b4f001a02fc24c857f1b1649842ff846c814f1ecc05346f99076003426486f30df21c3488e49f1a23a1be2407c79f134a2ebc4cf8c270fba1ae484d87df0a2606bc0a4cfd321c9029e0788f110b8e029c7a4899f134a32844188baf02922a1c5a78b5525a62afc5cd905115ae290460e92cf074e10243b48a550a2623fc34d870b111e238c21f911d09922eea0a4c0f11e9226945d7899f1952316c65080a71dc61b7c4f8814914f628fc4fd8b4915a22ae422789ed081644148de83d7040a0ca40c18b950b2a2da47f48b2a8293171c078880f1e9226945d780a707f62904112814893e303c47a4899f1952316c6508ee313e21d5468c80f11e92267c62d8ee3194232a44f880a70f764b5467a916a93e33c445a48ad115722c74227925907ae08142b48328901f3d244d28baf133e20c462d8ca1014e3c4492889f108024c9494f925913da45ac3ed8709148230746a88d8d087e13ac14e81df17861bd4289880f04fd3b86082814090471d5439bc9b512d233cc93840f181e2106e3db87bb23690a1e5208b5082a301ec0a840f18f661eec3db869f083603c4143821d0d5a41ec2e2d20125264c72197c385070e2a2a143c7b30f761edc2e3879d258205344cf89a518b620c45d78c832556346496990db1555053668c8afc81e3106c3dd87b70d3e1b24363828701e21ab439b8a0510720532078c21f042e1eec3db814d0c3220e42be807d065e029467292fd09a203c496e414d8b8a1ecc3dd87b70f3a193c96d899f134a26a46138c5b1a26127c29292dd183e1d543b0814d14f628fc4fd8b551cde2ae4586857f21c231ac8b0838522e617dc21a89dd2179193e3aa8afa8b8b34643dd87b715f62aac57783850f3e1f744d28c691a262ebc3278c470fbe089457980b1206a171220dc7b30f761edc20d86c90d9e0774411441b8f661eec3db841b014e1b1c77092d2a45b03dc2be51f59a322bc28eccd191585465e57e8b7715d1345668a8974a32718042ff8d6ca2b7316c41883cf1d6d3a3e1e38e8e973308745cc86ac8237046c022513b94d628bc87250db8e96297c3278afb045a1a0c3818c1d1c4a1bcc47f8c0b088e138447184c88d431a84397806a9ceb1a1435c4c0b9836144c4c38969183904c66548c5b21c604c45ec434789260d1c74a4823a582171c4ef8a2314be2c045778afd15f62b0c4fa8af310460e04548859f15ee1e746058e7490471c0c3cf87dd22421f7c29a85310a5606bc41182c321c9106e96086e1048223640b590db000a169c2cd92bf11b20fd420d854b133e1f7c4c88c5b07523ada86dc16b04822aac561837f0f3e267c62d92e8907303f441c4f8384a2245c7c14fa1835a3e82866c3cd05fa0ec282ec687227540d60d78a5f144615fc2e3865d0b3e2a44025901b21ca142c24884b29f43) (ReplayFast.packedGroup 6 0x29fc569814906f6484a0c9c67b2532178c313828d03664abc2a5879d0c2e267c4d2802f08d211846138baf1b163dd462d867b032623845438ad705fe2e320d9d29903661e720ecc37b151906ce2bf867b0cba171c4cf89a518b62ebc7ba819316b22a1c3a58ccf18fa1f7c95e87dc83270d0c6614191808603c43dd81911696337457c419180864bd433d87bb0cba1fc407892990db21b6c2e391b7255e1e744cf8c7b184e4ac425e819103264a4c2a083351bde07e426992911b09064e0c892f5256216d40d9807c832306440c98336836701dc10c81d913fa02840d980210bc21edc26b52b18bc6189c6c582191b2d46de02180f10b361b6263dc24506c20e2c5188c7b0cf626945d78f75133e328466f834314fe46da7a4cb1b0a961e744cf89a5133a26245f186230fba1f7c2048f48a55f2cb41a18b30a5030304075522d8aa203a290ccd6d242b3d6c90c8b8ea3071224664513785fa263a839c8bf069d408e2a58adc931700744c54c25994232a461288e09bfb007c08040438f66010a6fdc88f11c644746c34da786363472672c3c106f610ca621caf705fa2b324f8cb050c6a2c224e4c0af015619ba021c0430f6e1eec96e483982fe0af2407cb9b16191e0638f8d850e870a743e2461987f60d72268c0af0152408c535445d83fe0a02224c8070f26384a20dc09102fe48521e7c31b0add08264ad89c88087010c20d41bb8ae615ac0738da6814f18e431d90af1392310a021c0f1014e1b5412285c70f6e3c440218a7714763c3c5858b49169e1e744cf89a510622ebc5208c1d1e9a0b1c28988ff091a06bc419888f11c62ff46c381e7046e10341a0911d0e220a4c76a40438f6e03c478880a70daa09142e3804314962a1c5aa8b1320a21e744cf89a5194220c45d78a41183a3d34163851311fe12340d78833111e238c5fe8d8703ce08dc206911d0e1a0a4434c404384121edc07880a70f3a3c4431486d5133e328462d8043079e1bfc3c091370f86178c224874309ea17843dd8ce50afa4a040dd82651bf511264cf8c5b0dfe1f143b6845d09a21eec22444d18f762b441e68afa88bb1eec83943cf933e328402185c70f76203c1e7845d0893267c65087091d72316c6c688310eaa11247a686f50756297a22ec99f18b61b5457d895b08b90f3e30c899f18b6328441c807d079e1c248b58d8d03f237f21e7c57d01f626a424f899f18b62bec4ad83cf05c240248fd8e6f08650f3e2be80fb01ae48b431486d5048a1db44f8820f04ba25ec26885e119ca30dc8fd83ce901f1b544cf8ca100861eec4188c5b0eda171c14682f520e61174384916b1b1a07e41df82b504ee1bd43ed8f4c88bb26945d7899f18b629ec51f89fb161a2b447e989ed101e1172839c28d133e316c10c89f10e1236346fec3bf263a37ee870854893e326945d7899f18b629ec51f89fb15f63f4c4f689f125ae18e431d90af11d927c658689a5175e09142d5860d00aa15f406b85931656124c664822504da0d841c583ce901f27ec51f8a7b133e316c2b0865d255d117696b86390c7637ea1e7c9a9093e269c64d899f14f628fc4fd9325153e3f4c60f9183035a1172104c7b701e23c4405386d50b8e08244fb8a7714763c3c5858b49169e2c6c3ce899f134a316c4188baf148230746238f4d058e144c24681af11fe439444788e30bee36ac3e387110e1e0f3c26489f0841303c43db8f11014e1b542e387bb0f3a267c4d2820919422ebc5038a4b150e2d545898b23160237f45208c1d1e9a34842338da30e1a4b0a104cf11048a1db44cf89a5101e32846138c5b1a264ad4788899f1942203c41d89a5175e316c613820925624b5c31c863b215e41cc6d58c6514f628fc38f92a684130c3c4cf8c5b1942203c78882450cba4adc8b58d8d1aa20a7410452b78cba267c650880f1e222c346908d5b053e4b1295ad2b5259a17dc5868ad11ab6441495b52d7968227cc5398448a59b1c2475c8d5b14c61122961c2c703be144c88192c30abd4b161878f11048a267c9628209101f2c7453389e7089108264cf8ca104123ae46ad8a6308922c32104c601133e328441d89a5175e230c38487c114f627ec5868afb1ada209c40789ed17a6223443c8bfb04120c241d852c598b64b2a961cfc726094af61638513035e439295bc7090e3a1f0453d89fb161a2c7423386010cc62e5440fc81f122601348e252b59942309c62d8d510f8e2c3458e8ad117a6119c18f8572a56744146b652b195ee277c5118a5f24ad37f65898dfd16454abe33d8b7306f6352438e879f1f56269481a8baf0fb606bc20486b917d2144c87240a7814e106a5c6c30117194a964da9041252f10240a45295915a4102946c75f092e1ae2944c22506ad106620c84170de11fee38e883b0ff636aa930cf6b0ff646d26ddcca111863dac4158b95112a2da40d483b51b760eca6fdcecb11d937563ce8dd5133e269c3ee85fd0bf6316c4aa875f0ec246d46fd5257933e269462d8fd3175e46d44f69190a49702ac0568438a487001457c4f9f80323e7a91bc2ab05ed48064888538a15b180485651bd98b63f4c0a451838fbe1d845b4882f172a22641779182a377269c4aa899f1942074c7ac866f09ca21aa8dbc79f134a2ebc4f689a9093e267c7e98c5b22c246d4407882b172a307c44e8b6905de068c21c51b58e3e))) (q (q (ReplayFast.packedGroup 6 0x10c2d086dc8e6f0e3c39b505b84124a0c82d8cdd1695416e10492830f6e0d0c7a78b509c570d0c97a8b0f1e3a2d0a6cfcd9f1af708245ac87b716aa4b4c86241918a96119c5e78d7b12ce1c5c38a81909b3f08243db92831b3e3c3c68c4deba2b61f7a6cfc7b70412010c6f586d706864bd458784671b3d37ae10492830f6e3c447158043041237aa7facc6d020a4a2232ac6550f8538ae1a18e2a9cb32ad450e8e8e9c972c7455787471d1d337e55d8ae919be448a493c019124d38ae55d8ae919be22dc7354d9783f2365a6f5c38f0686336c5a842098f6e0822670c897021e0dc48398930946b2ac4564837705fa37aa481c9e714ce28ac5578ac7135a0ddc200929489bb119c24984010cf633846e58a3511f623e448189db1942309c5ea8d01093e2864930880722fe36dc26e4ce199862a3a5cfc205131e25645e949f188ce28d23f2c467066e0cd406b81f919c11dfe7f48401078e19ec4b3896d1942316c452880722c21f7c6a987611b7513ce55a8b2716322b8c249854b24ad137633d8f7521de1374249849114d623b226ecf751ae21ae452d875f11d9082626e84f300861b1436986d104122c045aa8a0714962a1c5898b4f157e2d1c8288597248a2cc43f284930b623e5406e8aa5115223e4082804b0fce12c47fa83fb0abe1194636905b15ad082602186d10d8a1b4c27984dd0efe165c4f88e2b15f62cac5a0863519ce16c4595863509262ae453d8a3f13f62a7c5cf8fa908ca26bc1048c869c57010c27984dd0b2e396266dc58112ce29047a6822507f6441a3bfcb490b2e48cc5cd44dd89e6137496c47378b4a01ba26ec0430d8a1b449618f110da61db43bf8541136a25744b481351eea493466d84dd15f629ec7378b4120122e32053c7371b561c3c6d58711014e2e6a51ac04b081a0dc471544dd88ce1c243aa8a351c0e25644b08ba7008212442468bd5177a24044db8a4117861bd46d585a503ce2ad44f98af709ba2a6a3bfc94b0efe27c695e89e193e21f723bfcf110efe2ca4787923322791dfe233877f16562d0436d86351bad1dfe38487550efe35ec4da920d0f85252e58c8b15256e0eb2279c0430b52010c36286d30da2171c279859d02db197478892c302da2cc45aa8a07150e2c4c5a7854b092641442338e4b0d721c2c38689670323309c0c88da482db336c92692c31e22119c4f089fb147e29ec55c8b2b1cde402493087df1fd24b2c38e925f071e16dc037816d03f2252c47d525fa4be364c1bb92a4a5971dfc89549e193c24b165798f151a31278623389e0a5872bc495b8d1889e7010c36286d30da216742794cdb95de4af468c44f389e62c145988b2b162a2ca478a84670972336c51a44dd9ef2485426e89110a754a26944913289e73c4496592c321e614845f48967175e328427992cd0a96119c9628872a59b4b945784191832215ba965cf1125861f7a879caad161a2c0c5778adb0a9643cc72052c595ca0c0c57c52c3a56e4af432787550a96124c55c925715cd4af63aa8b0ca56f1d5458e52b5917225a495a4ccf96022c4c55f8ccf15d94ad65f480d2a5632c0c56e8ccf155d06460c18190a4af0c0c7f78d70a43323141d94d418bee35027c0cf81165d46f657e8daf155546de5748e6b1575436e5738e6b157142265a081d3153d3d2610e829694a31d1c528418d855e063403e4def95ba2b046ae8a8e9bbb13ac86d4dd58cf62b3a2bcce6f0af1362e57e8aef15e627d457d4d3da61237749068d310db528e63418a389a574a4469e4cdfa4de4c045744ccf8926330e7358bb11ae131ee57884711cda2b725c6c67b0bee1f1c4da895d107626bc460891f08ce2f4c78e856b0ae61c7c3cb854f07660ec40ba81e1243127f67358aea938b0dfc4e2493589a2298a493c01b003a24e23c0c6d916151d3e35f8345131d1b6e1448b548db32c6c8468b288c4f2c0c5828ac50a9644da311caf315de49946a94541a596040c91882890e12438226bcfa100960bba269cc6b15ed12f63a7876f21122da2021c7b3008510163cb8f3e879319ec5e889350d2d0a0e1b78405124d086615782ab04d9071660f83c8836734646954193a4661f720c8c069128a181a078c28303ed010e02180f125321b640c8819303662d2c3a587dd0e962cfc5a78a3b14ee27dc3ce899f134a316c4c486230fbe10248589190836707141a18b430f3a0d0c52189ff14fe128492b8dd50b5e2a820c9c191008603c494c86db0366064c5a78b3f16360594567419381e2010c94c819125ea064c0e2c7bb22d906ce0d989f714ee28ec5a58b4f167e48c43a5879d133e269462d89890f86188c3ef87dd0e3210248c841b3a5ea064c5ac879d134a2ebc63e822516b21d2c3ef83fb080e2bb41c5835683270d0c53f89ff14862d0c3ce899f24ae339c0c94191808603c436c85a7008603c494c81910c5219340d98b4b169e2ca43a58f48836719ec97a92af0f3a267c4d28baf1eea4a340c9cca119be316c33d87dd0fc21d2c3b08a7f16b21e048de4191808603c494c86d903222d2c5a7874b1e92166c59441918322010c3f880f125321b6497a8193097a07148db92af0cf61e744d28baf251a3dd44cf8ca119be26a424f854b11c206cc5ac8a8715ae1d2c66790ff06021f7c3ee84950ffa102447f41b38cf63dd46508cdf18b60d0c7e989ed0f02) (ReplayFast.packedGroup 6 0x293c54f900b208105b64f38a6714562b1c56e92e5152a043c0b6433d83f20cf2424c4930a9622b468388a1064e42342c486850d0e037c0d688489a7b087487b4ce99172228434190da999f085c5e44c17873a1eba4e0d0b51681240e62183c713e628dc5398d7b15991dfe78d8a96831b07e47e24101831a16740808b2316020634053916d16622d3c3f785b316261b7418182fd15da189c56b46dd8a9619ec60b4101820216740c6416d86060d8c667410182024a0c0b681010f6e1b72313c38f0f5d15061e382fd194d1376181836d1b3105b62d9818c820306342ce818d1a7a240c080838f07260e540b68af924ca2b0c5558a911bd633a20b6cd3d02020e3c1e3833f031a240c0b689f7147629dc4e08acf05fa4b54653416d8cf634f4080838f078e0e4c0c689030cba05b451a8d2c82db34f40808393031a16cc1c783c7072a240c1b087ef0f36029c2e3854b0c4e05b44eb8a1b14ae2a345628aa70dc6124c2008fe91b961dfc2a088fb11f243bc30085ff1b763ea2080c18d1a7a240c0808af924ca2b642db8af315221374674c5b315dd1376233849314d2225c55589290732309c6378ac28203063469e890302022b941fe830309b9217e45c904089bb0d84594854b0b6616dc585885f153904060c68d3d12061fbc32e80a70b6616dc6a1810113d629ac5178adf078e0c0c1fe8d9f194e0e6456441018fde16cc2db8d4306c2152c20081011ac20c0c1cc8adb09ba2aa2080c54b0cf6238445b8967174a040456d490395e22c6c32e85b30b3a16dc674838f0726240a674c5c719d137ae1be80748d2b1a541934d9f9a5a2b7c4f88ab09a872a3c1818d429af710046534d438cf62a4c54b854b182f3fbc080462785fa0f1c60b867b05fa350c0728323115e22a44568baf0c4e04045358a2f080241026a1c2fd1426293c5498a970802350a6a2c96921d233240fc91669a7b06340538d3c9a8741044b481009a7b1fbc3d74ce993ce299c58d8a9525ca2b745818b150cf60f1c181836d174a22dc6508c5b1186201c63590291dbe0eca66fc303224e39aa153c2a7168d227e67487931ca506360c6889f1d15333e82088b91a85329e1bc80e5171b3fcc820489f8afe2d1c57b83c716322cfc3db8d2d1682119c44f48738606238445b83ae8a83152c33d8c6b1a3237944da875f0ec2192448f88a1106615ac184830b2391063674585a10f6e4b642a089b5123e493496185f718ca06345778d4515f506361e384011a323d345c640d181a20cdc19c9293031904062a5867b10e62e9c2338bcf24521a5c3a28e4481a303440c581008a5f074c20088d512a240c421c8f9d0cde3b0468c83c3078a0afc29788ec971b4af451f8a7b17192eb63cb8bad066d2e1e3db92c2950b334c7c349a3a2b22a92152c67b05491eae5a08d8315c50a96233816a814f1ecc0534209880240da0b5d0eb0ad5029e02182a50d9a029c10488d9014e010c15286cd04121edc4d18241258205ac53087031d1e2a9a152c043054a165c02182a5014e08243d586d70b4e4a123d5c043054a08243d58b59166232144f0c5a9168d1eae02182a5014e082494187b7252216a4995931b24f6438c4da896906862cb458792c1188d105617e8a84854b0a9432e80430f561b5c10485c70f6e167420a92830dbb4a4496086dd16922d2c5858ff516511b76957834325ea2c3c91d8e06854b082402187ab0dae1edc36e9309054a0d0c91847ab8412029c12088d925060d0c92746dda5220a943e18e2b136e2d2c5858b3f1c8e2d2234fc74b169513ce5a38aa515ae4b4c81b4415940e2a1c5ac8b4f16462c4c598874b032106264b492b50971029e0218209014e16a43db85970f55033611f9106814f35ec06687b700861b743658209014e167496091970312278c5318b0315de2c346538adb0e060c0c20a4189a582465c9718189258213cc88b8b7715c513ce5bb8adc814f010c066859d04121edc96080430dba0e3c36580a709e62c34653857990463892279c20900861b7436687b7071e4b04053849b0e06208c3e181031cb2445c725449b9a322bea053cafd16a227fc5218a7f163e029c5a140cd8f6e010c36e86cd0d9608240668b2316622c4c5aa92c70a96124c341896d114a1624082849b199d03363db80430dba1b34365869f0412171c06684f30af22c14586868321e515e696089e10af22bec55590650e0625a44c391bc8af34b044f0865d170e416c7fa8578970f1c0c2bc49e195fa2d443418cde89e7367c960931b0d061c0c4f08b8709e63fd488b8b14819b4b0474a80cd13c6289c5318aef160a2c3434187df1fd20fec8ad910712ce3e2a066cd3d1d2a4b041c780cd0cba37ac579905b96561f743ef873f1816104489d4deb871e124c68c8afb24ca37aa7fac6831a62259c62d88311d6e436437a40cda5821bfc38d87030e321ab457d89fb147e29ec55c8b1d1656085c16b8493190202940828589125a24c45d7909b17d21f7c3ca8685019a157a74ad2c1071e2cb45a8926f247637ae3418e391fe934f69608d9f2636126c08289e1258234f45c3449b893631b269ec703258234f47128655136a14d468389691d2a2c9a69ec6832582483469e83ad01ba259c4f98a3714e6191c6f54d9f965a49bc92091488dbb08240218d9f20b61b7436b87b70b3a0a9236ec2091b3e)) (q (ReplayFast.packedGroup 6 0x41d290dc377151545261eb9148a0eb41d43e64e8d8e8e3a3290bc67b241b40143cb8a68a00b124c1178371021e40146b842b197920ac4110807b08fd19de33b89b2a417101c5764045803a006c02244178726105a8e4d197154946f68ad8aec8427084c5a44f25880e292276fcedf003a006400d899912ae3c944bd51b795f22bf41a18b00a047408c56f40ff85f603fa8cbcaa106862a728bfc54b18a1459e4ee8434a2b74b04639514985f60d8c8e751418596482a6f4cedf1bd2255c7c88f9f127e27c4493513b93f628fc53d88ec809327dc51d8a7711d9011602480450b210bce179823b04e523464688af69f6f3edc5a740478f76011a89bc7910f0e0b4c17b512fa57a31cc56d4a858bee2a12892c70915a11b6e3e387c50db61c249184a85950a3522891c0e50285445e8db8afca2132bdc58c8a9b159a0f046a34f8b8d9a0e647c54b87970e2bba46dcbdb11b631b2770c3931d352de67708590882f105c5bc50f38e0236ba43fc36310fd43ae8758d5ca1b319ec3f250b58d3e0eb2847c63521b9420e48f8d5ea0f3087492450738926340e2a58d029d131cd4744506580ee087c4fc40f987c640b419b821f01f201f282dc6350bee152c6a49159136a26e448f8d0712aa3fc48638fc11a12350c77e8c4ca08714d4172877a9ceb125473a503d903a35b4027820104b140ae22a84b0a0171b1482c4ff59b822a32705c5330bf6199c70587cc839f073c33446f98df22e527f9c041007a00fc8994fef892a11aa7e6d2af16513f161b588149f7b0e64366911a808f4b7c0234faf8bee309c62d8e5122ad3e5e367911a9f1708740a8824384ea09c416782429ee7247c2b64f239a122b8a751c3991d453c0e4948553984e316c2a988e09dcb20fc074478f9a8e2a7227dc78f09f61e2276fc019003a3b7a3d3c7470f4d255e00c801d0036255a2e8c5d11d390e761ce8e9a9dbf006c4cb46d78dae41e251acb05078228d274ec3c105fa351c4d68a8a982f1fa43698c169d2b1edc90b43ff87fe3782747c0e70bf215b2745c0e70ad9391e2a68e469c8b00ac7224ca787ae329a412c75d104939ae8548fae816f007c05b4e2f815638ba72cc65d14f11e0e2a687829c971db49604e4780563b92722cefd210514a677e852882673ae40994e3f815a3c0a225c041089538be014908e9c5708bc8974457861e115a16bc56105ad381e341922292330bf448c4dd3874e45022bdc2fd25dd137e1bf903c8753137c1d444d58af6410a228c45109a9372e17e85f7229a38626cfc0ab015a10ea6a1c63719c3072c3344c598bee486a5d8c40918b12eb605e8280808f1ecc0234b878ca22c2456290371525240e78888e08f4f1c0488447378f2214742a345d1a26e22a22a4d1371152351a053cadd15822b8c7de8a8e808f011c2ce80a689e72ec4720410198d6174481540a7814e04042798737071e1edc2a4839b0f4d1cde3db92d90f6e1cdc4e048d195c639ac55a4737814e040402385a50b4213cc3db92c311a2277c52f8a2315222bec57781d30a92446c39b8aab03f20e0c0258095104625446d590131e9a1c3c388929691a3029c08080470b4a13cc3db92c30bee446c7a78e3f21311e9e6748f4f21b6234484c44f3808e16945c387b70f4e13cc58047a78f4e2bdc4818a9a8f4f17dc78589b51376247c24f87a70eaa476468c8f871521178613e8d8686a32bc458a8a9515ba4b345818aaf08e2043c249835119c222ec3c993108aa7374c5d64189843a4c720b6c5590aa5054610b8fcc82932a6c6ce8a9e81a32c7c9668c14808f04040538e8b01a22c045918b310a96011c7918b310fde16cc31385b716262bb45528ce914d22afa023c0d122da03445808ad707820bf45918b310a963a2c3f78047216616dc55f8aa520ee1edc4548f7316a9011e74580d115ae2cc459187b715da0d8c58083c10a96011c2db8aa481a33a2c08080a7029205b40c4838f0c4e16dc06885b30ce6178493187b702a23a74353418982023a2c0a4816d03122b642038c1515f906260808e8b0292350c0b6c0a70fde16cc31387b70b6e33a4954862719d228646cf88b910b205b42a5818899d308741cc8fcc831328646cf88b919d2436c3ca87550311367e20083c711aa26d421990e10fbe0b8437f912482db399c6cf41499d160404053816d0b6e372c7038a9113be297c5788a2315862bf41bc83d7031a26d48208d49214e3fa420485ff02910636072891f115a31bc0c6832894130f5c1918a09115222b438c871b17c64a92703c16d1a871edc0ee416d9d16197408080a70eda1fbc2d9816d1dea42cc3d783610f6e350c6e5cb1515e627ac5358a2f1592150454b4dbb8eaa31426a1cd4314be288c9328aef15f62a44555864f0926012c3418fe9183a38bc4b686490fbe24042048f829a870f1c6dd854b078e350c7cb804785fa351c45488ad131e1a0c80480469a872a3417e84011a8536ee4f38a6714562c0c5638a95155e10048208493009622b447e84b1031a25aa0b6c0a702da358458a8af313d629ac5178adf15920f1c1fe8ca70b6e2a5a6cfce992561150620085409af70d8c1b68a8c82db1fbc3d783610b6e1edc6b0816d15e22b0c56c8a59152105b61e3816d1b3e276c52d8a1f158235ec5474d9f87fa152c6a184dd116e32a44c88d4715a1350e54689cf1426) (ReplayFast.packedGroup 6 0x7400c80151f220ab43f7898b16ca13ea156c2ad09fe399c81744ff808e29c400e801b00320ac449c899708ce19ec00a8f910a9a0bec0b586dd0bca26642ce898a855b007400d8019055a13ee023892e855b007400d8019056224e47cf899708ce128400a8f910a9a0ab44c584fb0bca1d142b5891b17aa37d2156c01b003a006415884a1002a0ab44c987b50b6e37a2156c01b003a00644cb854d056224e423385ed0ad62484689891b17aa007400d8019056224e47cf899708ce00547c885b7127e08bc8c38f790e8a149c15642b18036007400c8997094200547c886c5008e29c42a682b1205e33a47cf8927150217b427f900b12f61a0c4e58bc90b6e24fc906859d13312f263418f9f0942007400d8019122a233c01c84fb0e8a37cc4b38c2718b63234470856b22c21f0c182845910023fb24e5c01d003600643f789cb131513fe00e804714e20ac481786c5002a33a47c8847f09ee13fc03d91370fde2d944c549278d8a1fa439986a708fe13dc03d91368563006c00e8019008e29c43628997061e0ac42f185ed13261fa439987b50fb239e423f86a68563006c00e8019132e011c538854d002a3e4436282b113261ccc9a382fb235a05aa158c01b003a00644cb804714e2153400a8f910d8a0f5c1588683179225ec0fc900b00da115461642b1802a3e4417d898f135e352200ac0150b52262c00a8597133232e41658c8906bd005600d801d0032265c8a0839319720b2c5ed902f266e24fc07283791dbe266402385a10036007400c899714e215347cf8cb905962f6c8178957002a249c36282b09dbf4cdc49f8cb905962f6c817857f0036007400c8997008e29c431f8edf0a960394681849312ae16cc5c4898a9dbf011c538801b003a00644cb85ed0bca264c4c587b10b663b7a9a3c683268b1ec44bd5337872a45025c6c40706c60bec5c652ed808e4cdc5a345478f722d5227dc4fb0a8e0ab2669ccd31a914b962a685e50c5e2e22723ce470fb9227e58b8b33167a4bd444f4e239c461e723c1c4c50eae1bca0b1cc5b184e15348f487c30ad60a840c084ed1ada2034034884511de25fc3c1816301d20c6497292ed11c1058e00680bf02c51e0e613854d0ad613b446f846708b21c8497280e9017e02f447086e90f054b96613856b09da3fc49728b8ea687003405e87831fc2143c265515585da14d402581d30cde25444a9888711fa26246e484b30d6e417a895c7550d064552889d11322554d065478ac115ba0394753804715c1151e2a3807b05ed4aa61e292a8a67718bc59e5011a0222bb273ecab515360e0c73e5339a6722c9a067c9b3019e19da2e0c5c115d94ce659885e70f762c92808d2451a1139b684c87bb166d14be56e8b65162d137626e8af684574bc499c8a3313de2b8459a8a6f15ea2acc58383030a5e119c48f88b911fa15ac736822702163de47e3822b20214ce62a681d30c5e19a44a8891f0ad62d94997846715b54cde5768b6516792dbe58c8b6f0ad5371e5798af115b22bd42f28dc6a6672c9c2a58b18a16f42dc5764e979d2e4ad458a52f188024bc2524ca4915d94cb659a8b3d0e122cda995cea70ade4c9e5898467169d4c7e2a19136a637101c5704e97a56a3a5a98cca971b822c9a988cae30c5e2b8297bc62f1be146963d887b520f51c5638a91a48bd312342488b6a839f17a40e752f599462cf45a385e516454bbe5678b35167e15342f28b88a5db458c3448720a5cb43fc17f87210d1623825c6c3d717194b8e6cb856e9c9f10cc21a82e31c9d33f65918b31167a179467e52df9dba19a2607c79d181e3322367c6cf249d4abe95a92af0ad94ad62a6854b16494abe65185e516794a76107823904e1141e1c083010a0d45ae650916b03fe1da462d867d1aa236346ee831707be2384413855d1f5512de05f818117150b4e69986a701460b4c25b87869a671a9c28e8791096f12dc6994e2f9242309c689894f096a38bc33751b38ac2011a1d7c379080e217c1d7519595fe246456a5193a55e2c82893c36d154541f610f86a8850732e4165929c833b0dbc6e2828282e706740b9907ca1eb2a4407f8ac285072d844ce8d01170626945d7899f18b60dbc53a82829fdb1c3c388882692f7007400c801b12f529d638c91948507316c8b0854b104e0a0c53a8795092a46ca141c54b1ad61a143438fed011a0a0a26ecb2715c62d0454d8b3f0606137433e91269e3f3c7c074404580320112735d0a9232639aa1b4c36925693fb64138d6d10023fb408890f4a5af05841db52cb843a0e5c19a470785d61c1c3bc52c7a0d231d43bc877723020b9295ac2fb1ad53816020803d1c0a28ba7f6c82f171e04447f652b188ce3472957cb1108ce2d325b7cb1916de2cfa8d9d1b3068a1afa954c3c317294a768178c371f3d4a5601e8c4ca513438457852858bee3c2a51aca351591121e2438b1ea4c72c5458f8d311605497e58c8b09211a2c9a03cc07916b5433e52b90cf14a52e5e3b88af7172e2a42622cccd169d2d766228b5d15a9495e27584e50ccd0b365aa867d169d07d616681f4979f2c9c5e78b3e96f305b447044a78912129c5bc523ba4762b5a10ac2150d51493e1cb911aa49b4a744cf5249969e2b5c52a8abea4773784580522996a62d343848b5a97bf0f5c5ef507595c641d4566522383a210d283ac2fb07ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34cc16982f69bb31fb450091370fb2150c0094da1955e2b742388fc49b2316746c5cdcf162935e60238d43962e332c58c4c7787060bb41e3840118ee1112463c7291e311d960fc80948dfb229c4634451905e226415e41f58f0e1e2429f845103ea1bf23b1c7630eca005269bd0e70f85347e2d987f4994b18fc684445f8ffa117c5ca49158606376a3a0c3d71fd506466418de515f9055636986cd194a1ec42bf85a9008e3a5c2db815516962c2c54e8b4915ca124c698810f0e81055678885a9008e16dc32e8d1f0f7e06442bf8d3702a906463df891513de29bc59c8e4b0321245678892c11229347e2bf8e97160e347c56d4ca58b52011c2db83991af22edc12e8d43194935e636685a9008e197436987bf18da0fec3d892c10fce34de31f92c113de29bc58b8b391a6e2c1a6a1c0470cba1b4c36687bf220e0fec3d892470c7e4b044f78a6f162e2ce469bc1911669329636987b5161e2c1c31f86511949347e54987b515de18fc6c840b592a2253c48f8c5b265602d48f4489f9672227c59a4cb99be22b142dc8ff49213350c333815f0a0a24225d0d2ef1539208e5668b2717422a6a3e7cacb16662e2454c47bd96062c5c58c8b151d2e38d46d046fb95a62a345668e111589163e562908d159103d607a809889eb1ee486e448796322c5c243894889b31a9c37f838f02a2087406680a50c4e04a404c859d0b2e163c02384530f9e1bec27a84d901461ef411f835707c60fec19b80d719720e3c4114c0998124512411d2550a4a36ac4da89bb1046247c24f8ea71cd932e658c8b33168e2d044119144819b0e3c052809f037a03320a2c151067202940a292fd176e11dc3554ca78a9a3a9c2b58e1301c6036c8f34c898ec2103c3ef4c678bce439c7504c2d8d0a3d125e6cd8b15fd2f2635486a7043e11f403e4ba58c5e2c62540c62f1611070659f862f1669027659789e51675026e0e08dd88133026404e809b002929c659085ed1675194e3298590939718fc59e499996d23f4c5ca41efa35e2aaa008c4eb076207bc6a980108faf0d9c33d83631d2e4bc45e688a10f32238446288b3117e24a43f38f3f17e624bc8eb92871d8a0f041d9896b1a8e06941038a99149e1f5c54f8d37236217ac6b647d7979a22cc1e08d470cba1b8c3eb43679d2e4bc45e68a1f14b6276c5728add151e2b64653837901ca0f0457683230f6222a48648366932f3b74518499596722cb45698aa116862d6431581d30bce46224c9caf306062b7a4c5c38d1e7114a65d8852892f71bfc3e849578f72049a49fc733189524f62f38d649273153468f49338d92493a497c03d007e35e450f49278a6a179c32a48cf8aaa3142195c32b0f662b9457087b10cf62b9c2ce85b30b522b7c811819709262b6a195c7eb119e1b1439990650d521ebc500832b0fb1245631f913c919f2ba43a587b51a322b620cbc63f032d22ae4f28ade90df0f5c18785a915ba011c9a08ae1123e26d48f4482d95720e4c57347d7919237840ad83b112d63dfc24f8bfb112a21bc0ea84348de30c3c1e083210de23a7499a46f18f1e2c6a36ecc6706450b2e2338a9280730e3c19b401d87f63ce200dc0c50b7500662ff870f0f85005600e801b003232e41658015132a1f5c01c4173a4ae15aa022c04b1f0500e600e801900363d344bd8039133231e478040398fc218a40224015802a1bc40b98f9f070a1e944d4849f133a2e0c4d28baf133e309c00d801d003224544678039045e101c113834f102a1e543cb83071a1216fc3ef86bf0b0606b43b0899916d220a43fe884d091a10fc08b89570b2a166c4cb898b0ad642741738f668bbb0dcc45545bf99ce1d7c28986c08a7b1e5417f83011002297429e8832868f1e5c3c98df30fb60d4a088c99d170608bc1b989a5175e1aec3ca834d069206ac34286c1213634046348347021e04445328b8f2182406a27fc5db09c61f0a0b9c01d0036006465c82cb0dba05ca210c93d09de35b4301829f1fd50a0e2aa863f0bba161422384ca82e7007400d80190072233c48a80150de213fc64b85bf150213ec12281730506108227dc37b208105ce00a86f10b7e2a043ef876109fe267460f87e11352127c5c1899f1186316c27d801d0036006448a88cf0072249c7c8836f105a24cc18183c723e2470421a83b321ca24bc0b9482d905a1ee44bd492f9a022e0c5d2810f0f2e0c1c1828a650b11249e2df8a8109fe325c00e801b00322454467803919720b2c1ae836107164104817482d9e9a007400d801919720b2c36ec3fb080e0d7c4ca45bf803a006c00c85bf0802471a2dfcf4d268913ee27d801d0036006465c82cb1a121f843eb899489ff00543ce86f089f718a431a8045133100965bf906c802b006c00c801d002a009465c82cb09f626543a58e3906bd13ee203801b0032007400a91a2855b0bf42aa815d02120364878882d11610056156801513310ab615685a112ad005615689570b66262c00a8d0b1f210ebe906879314d10ab6156859713320ab400a8f911a1616a44c542b185f60eba156c01b003a00644cb82ad008e29c42a682b1127219ec00a8f910da63e7c27d89930f6a337c49944fb8a9a0dac33d8467003a006c00c8915119e00e42f68c731a7215ac152875f0e3a246c490891f060e2f545d38c69136a34246b891610c8a12342df42ad8036) (q (ReplayFast.packedGroup 6 0x1ce1c1804b08ce30d464d89010ade3f64039920891770e0c025895912c22f5461a8c9b0fce43bc7ec86430c8a42f2378c04b13ae286c33d84670eda300c660895f12b2258411485eb0bca24043da91c500e62b0c90a8910849337ac78387b51521052605387b300221b4c1108149166a2c945598acb08ce37ac1028a99180616dc4ac8edd1aa905263da8011014e1b4c11081490c7e1bc42db824924851bc62b08d53125232a41248acf15f22a742adc2fd06f21bc2124cd53125a2ebc68989291942124c233867b1dce33242588bd3049240ba053c7b3014e3a5c2d288bb0a9a156c00886d10f66029c36982210fd21ed40e048bb8ab600443d980a70da62b743eb87970f26368445d8baf1d0e37ca2adc0110f66029c11086d31d2e16942ad8415071e1ed403780b70b3a19dc0f991070f620fec4f88a35962e2bc445a8b1893e315344eccf4d166d156e3d980a71d2e16943cc80110da2265c11088bd0da61f5c3cb879306fa08142ad8bd3184237da2adc0110da61ecc05387d71d2e16943cc837d044222f43cb879313ce299c5158b170ab61ed457886f1080234d43d888af11522c7495b8ba7175e2304779870b21363c146f049ad974a2c5a4cbcb070a9a2c0a45ecb350a9a2c6a3ebcab30a9a2aba3ccca950a9a2a6236ec10d14b917467a68ae68a5f1e5c3c98555160e2acc54c900515c10e6e56f855515c10d9e5568d5315610ab63d88f1084571ec46c9414996522bcc5648f071561004600880a78b52165c3d887b50f663b7496e40118fd21ebc3da87b3002216dc1cd8395182e00141568ad880231fa43d783610f621ed43d98221029200442ce80a7071e399c9348209838208245478ae30bca08aa104c20916ca2bda104c54d1e224bc448a8303223217943cc41c1966a2c1c5598a9915ea2c5c4f88ae0814f1fa4008859d02921ec43da87b30442029c0e08797082a082459a8b33160e2acc54c8a7d162d08262a68367163507060e08ba106ce08245998b0715662b2c54c8dd914f90d9e5638b19155e2bc454a89ad19624152104c209156a2c2454d8deb159908261048b870c5e1794233856b12be309c102894f1f8a2a32053c7af06c242cc6b081c1014e2a5454c8a9f15360b2c2a6867d0bca05aa053d2f1014e0d9c20a852f0a9a2ccc81b8af48a5f14bc58c441595961534563436783820d9c5658acd13b22b0a1b3cd61055a0d9c33e8d3286cf22844c788d51152415488442ad95ee084e5b28af48023265c3d98e9702921fa42de87af06c21ec43da8221002242cc6b08feb04260ab458a8af31f1e03941e086dc855b3a5c156863f176a0d9a156cb3715c20ab457a42138f6a1ecc54a8a9d152e2a6431f87d68023265c3d98e9702921fa43d783610f621ed4110821300222a3454a8a9d15162a4c6ec867d173d0ab66cc810f116e22f447088a50cfa274459a401184421ed43f487af06c205243d98e97132e01d43d8821300222c2c5628b030cfa1742008c2210f6a1fa43d7836102921ecc74b899700ea10544fb8a3b159e2c6c59492d5166a22c417e80e507821bc47dd9129055a22a422c88c11a0200444c7441584421ed43f487af06c205243d98e97132e01d420a8aa7205e0f047fd44158fd21ebc1b0899704421ec40a482130cfa1ed43d98e9700ea28d420a8ac6946b08843da87e90f5e0d840a487b31d2e265c03a87b1042619f46f58a351c72364c89e407595862bc457c8aab00ea2bba4cbc7b31d2e05243f485bd0f5e0d843d887b504420e3c733832b1e22137442c8af315f22aac90b8aee90b30c0c43988e1116e216226eca91152e2a7c54983031b7505263f487af0f621ed43d982210b4216cc74b8edd132e0e3c26e8dc7029249fa6e3ce971b8e374c93f49978fd216cc2d087b50f66418c2d985a12166265a831c0051dba2b0c5788af315ee2bd454885e522b10286050809f0ed52e1e5c38b0297432e8433e8a7915f540be55582fd154d3fee5458aaf156246645534fdd88022bd26facab9155a496c55840d581aa0262053cd61014e2b625d0cfdd159d07060e08ba11635376617e8af11bd62a42104caa715562a2c1048aae8f333c4497888a30f3230d445f8b6f146218bc6fa93109a672b9c5a08b65166d25361cc833691633fec59a4221844222c436287330d521fa4133c7af04ce0b4a110c8b10d8a1ccc35482a90d4e1fa42d48dd90f5e099c1109137004648aa458c7330d8a1fa43d887910f121d144a6809f05be0b743d986a70d5211540fc87b51bb21ebc1b08d330b3a16a42db86711d2e48ac3ec8021077e04a41af92f11ac23fac19088a9116223044c78c351d3215ac2b787e701ca2a6454885cd1bc13fae5468acb15862b24560863f25fd253639987e90d8a14744a6878885a734cc16986a89f8b37045664f9f94be288c048490b8a1e09fc44a890b012219141d44f91878e418a744c6c71d11054e62d88df0f8e175c1df815307793d1655c8709156d3c664c7895912362f4c18e856e9e031a1c47081e90d7d0b2e1658a94991f441c6478bda9dbf2aec5558d2915713a765878b0d0ca243126d9c61b1b651bf61dc86fd0bb539b631a8ac89c7318fc84b481b8c56206a71ac7af0b3a1fd26facba31565333e0118cce9bd322e442c4ddb8d9a363a169c2d305520bda6ecc93f0e661fa436290651bb2) (ReplayFast.packedGroup 6 0x4aea37dc67b045e0dac3e389b5137625744b4849f1ed637cc6648435086614540e890928de3217c69346d98f724b0233bc5d70baa05d42208b8a8c471ee45a843bb87760cd230ccb1f16722d645a185e714fe290c4ff8c2702c64aba2adcce30641137682083d71d8d0bce02385970b5a3c54090d2bd0f663c3c8288f11008e1d543af87610242364c31185b1153d048695e84930ec21d7c3aa87b31e1e414426e86d31e22011c12283990b62015454f855b1a1646d457382f30c321afc1128c8f17b6441c0908e4c8c3318d44b48e430c31188e24982450ab63b2c882861993f629ec51f8635190e1864855840b105d18664ae8d07100e162c0d5913a8ab718d44da8d0712d2162c52686bf190e0414573882d044a1862279cb41075a2caa26ec7b3008e13041538597211e3f32260c5a9008d12966bd8a8f06f22b02248d32315c50fc60ca82af06620fc2238c66d1c2e36d2229c59d164908463668210882b328c71d43fd923e3a9a11ecaa5164608f458943719fb217bc5ce885286571c6c1ec915c855b0ab490d8a8c855b0de41c18aa685232a345308a90847b2b5c55f8deb169d08865528d5d164501b61eb8d49136a247c456806d1bdd034e2d087b10b2e167412480110b2e1b342ce85a5008e08f47de843d01a608843cb87990a9a10544cb8b3913de28cc5378b3301ca14d43a381d306f20a442fa85f9055a215c4578953151237dc336810503f218a477c86aa855b1d1c2a6868313122ebc4bb8d0d0e0e2e4c2488d6d120a3d6c0f38d868523074c29a8e11196e25444a988551a1a12940a142218d9a16942cb859d0022011c7de80d305220ab41b8832b04422a621b8cad31fb62b2c56285e50a6a1bec2b5895308aa2624758432b83a63c9c072837916722c1c2b787470a6a115435386ff0eee261c42a89690286129470442ad852200442cb86cd0b3a1694023823d1f7a034c3418b431536287456680e506f215bc22a86ab0d4e07e437f832b115e2ebc4bb86f309821e1422942918022165c366859d0b4a011c7de80d30d060914346891b124a2ef445982ad16862a6c4f98a73166628745668379065607e435486ff0e7a4674379829103c2082c43c81710986209a195cacd1bee1ed462142ad984e253c492885b1242262436685a50b2e167400880471f7a034c1568b3913de28cc5378a99160e2b2c3a38a8903a614d4708905f0cda1c1468685f90a2606b417242ad984e253c2d280110bca0ab455092f715250ab600885a51f7a309c4a7859d0bca4b9437d423d847a0ab2139c0d71e9108f61c9823d0472026450883fb0f620044955423d8d9a0ab42d280110726168402a827305f20b4411e8fb901310ab63da87b1002241ea124cd79163908860088f27197a2a82069cb41153e2cdc9728ad0814f2bd45788a911e4e2b0a039c4c523a5004603987b300221ed42cb859d146901d64d68de480231ed4069801100e62bc41108af90cf62bcc05387b30b521ec476e864f1c6100460698073014e1ecc110801116362c5c33d8b151d0e46a2008c0110da6034c03a85a9000901d603a85b1014e1ecc00886d304420e3c4de85a90f62323c76e8f11044a3c24115c4932262354a069c0730f6600443688b030b521ec476e880e80eb034c03a807300221b44369822116362c0c5578add0cf6400c2498cc30f6a2bc2069c5b100eb1ed43d892f10ba200443d887b50da21b4c03a80d3155a13cc58640758f6a004411087b1014e1ecc36886d304563c44124822f1e2213741b882ad092601d457942ad9e2235c44b3896d1206229444b899284932acc5588aab092618fc71b422b8b2e1ed403980a700221b4c1108b1b155e2b7454a8af108e219ec1b892cd1229080e7da8a8a816f051c1ae407587fa2452039c7b300221b440398b0700ea004436880730f662c1c32e87b50ca21ec495e8beb1a5901d654087b51bca2bba039c5610f6601cc3da8075016e3f7410185a50b6e08265928c871665080e3d987b515ea00443698ab308ce158405386d104421fa454c838303820e3c124806f21b216740fc83bf1666300c4b19030816f1584039807508ce1ed405380110da608843f4822b040608241c7806f016e16740fc867703e62f6c8838125083e1ec478887e512be1a6c3e985e512c2484454d8ab51202149c7bc4209840616743da87b30ac208ac3f480110da21b4c1108a190f620822101c22b0ac201cc03a87b5014e1ecc00886d10442092410182ad00221b4c50c87b5014e1b4419587b109ba21645558a6915e509262b080a700221b4c110838f00de1ec478887e507da470c7ef8c8e8457158403a87b5014e1ecc00886d10b4a16dc101cedd04062c9c33d8493032e3d42101c5610bca36b448d8d01116a188a03ac2210f6a2be43d98b3500221b4403a88b10db224b43d88149975e497203ac57f116a34ba039c561014e004436886d3044205242d28073159e2adc54e83770f6a01d417e855b11520ab44c740738292169405387b300221b4c0398ab3159637ac54c40738022029c36981490b4a119c33d8073154e2a2c072856f1236263c3da902e80e7029c0a485a504922a34039865d0bca18bc6d68c551f8901ce05383830de2080c0fe89d71436295c33d857f0f6a2b0c20087b104562b4445d8da300e625b445190ef0d721f9c18586450bd1))) (q (q (ReplayFast.packedGroup 6 0x2bbc2338af920164292046c65d0a9a004458084a115ee179c3b689df14be023448d8c27123e23744a789b51c86175433387c70f86138c28282a1217d02360088b010a9a2bdc2f3856b0da212843b6808d06a226bc4dc88dd12aa17543339257088214142368ea50a710d4657c8b010a9a2bdc2f38f84811b0044580854d15ee179c2b58ea70ac212843b689df14be3bac23083511aa2458489f8d6d10ba241404688df129e4204722408d8a9a175c2ea934302be0234265435195e217b42a6876d136a26bc4dc891f11ba2554753856b08ce11a457787c90bae175405e81750b662bdc1a8866702be141429c890f10c51f262d0863f15e51ef63d0899f18b617fc67a8c3c8f4f458400c8d6d252e46c43ef441b88361e667e992a68e2f1c5c1e9820722211e0e2058e808e831d4c397c4090fbd1cb631d8ce0839318ec0e44163984e058c75346f18602037c19246ab8f261e5c61246a180222bf222fcfc90d321a5c0ff845e8cef1c0c3a489268947128c2b54637805619da319c3831c9d07167bf81c48c630d8c378462d8f7e203a1b8c0e306e1163e2b092ae896f00ac25b452d8bee388a108c67d0f4d05be011821082cf0de43a040f78d061e0a04cc0f7013104a60b380988247048c04c40ef81de026205cc0b901310086010816e803f007c094444b955a0e0c8af43ef870645521b3ca95153247a45524345956617b4557406d8e5a01ac5ad806d0f6e2cf4591872916b21bfc3ce89a513120d140498f170eed0d16396872900d62d6c3ce89a513121edc5e581710dfe0d121a8c5e519c10d165ac8b3d150e292c5038f171f8642044c98778821f15342f58463182101b6396872900da1edc2c98f30812715342f584e5182101b6396872916b21edc1a8406b8f6e2f2c0b8872d0e521bfc371806b021e2454243806d06ce16dc049418d8fbe101c455931a81271b340498b1f1b222c5a049c093031a258c6e78a98831b024c1a28acb07ae2dcc1bc818d13690d1631f8c0901ca42520d2c74b18e62b7a049cb25152e30240728ac880db163c97a806d16462c5c58c8b150f8618ac4dc87bd12aa16e46e08a9480db163c97a8e970d9a01b408a87c3136a26dc4dc8c5b123e22b44c48955034a04ac2dc856d0ad600ac22a86ab03f2112c1f78b33146e2b345398b0901260f5c1a2884887df272431b862b0c6628cc1f78b0688972c945358a2f164e2c14318862d07df384c17287c8834b3a5c2b68bb31cda357454b8e6d1aba18ac54c4115967a2d1c3158b3080db163c97a806d0f862b5c3978b47166216e44d1406d8b1e4bd474b89b5123e01b456b872f0b720882036c9b51a0e247c2c792f51d2e01b42b68115159a497c07285b91535045674b89b5123e15b4015856b067e26e44aa89af11ba341c346866724ae37c429681150b722c145628b070b0a405c1f7844b0d42175c6e58908822b26d448f856b1372255492b86690ada26bc46e8d070f9e4c6469b85d72196405c1f7891d0996069408a884f1219163e30c899480db26d468392f51d2e163c03686192295163e92f8ae30b72208a036c9b912aa26d497a868d1be2163c2dc806d1971163e683891f25ea2b6c582858f158a278c5138e0b05f635047f883ef1de112966e78a96890f245403587b70e5a1ca437f85a50b3a4bd479885a10f8626d44db89b9123e26244aa848680db129442c86cd0f9a26d448f8f870f3201b40fc8d4f0d55121e243891911763a9c0728fd70aee2b32457c8af120524562cb85a90b5a1edc39687290dfe0d9c48a8b39161e2cb45a1906d1d663a824f8cdcf164d26f659c88d9990a2c92087c10f0b5223624cbcacb14c22bd246cc729021e01ac3dc859724f9043e396806b0e52043c3dc88d8821f1edc03587290dfe043c5698acb1fae2a9c5639145136e26246d7499388160b924a9c7b915e9043e39486ff021e2c7c4a98aae821f1ca437f810f14c2258c4a987b91555258e30c8aa092a71d2c39c410f8dfe1edc03580e518122acc1be87b9021d22ee59c88bb166524665498a9b01a23d5248acedd1905240e7eb87de9177411458348af880e2b0242fc74b036521665668a9b01ca41d23e6c7cd1d422b2a2c7d2f50f7a1cbc910891b123e34044da87cd0b1d1cbe59e8b471662206c58946a5968e074c55246a198ce13666a98b06821f2b2c48c8af481e74c3c2c38d53021e2a4a035c7b900d61cb439480f3071e1a842d487f50f5d03ce97885a92545034654d862f153101ae39687b717961cbc39486ff1f7a0344350806b0d4a3ef40688e3501e60d9e5ac83519662373c59e40f39f7a03443d787f50b6616dc71a8e9703f205441a884d9014a03cc0828337077e1f144da8d07105a216479b836690b3274459682ed22b920b659c8ab315322bd463b8b0686a34bc41a88859105903461c792f122da20b406888598bda2ce466e8af4905b1f0c3ef89b511721d2c88b480fa1c2040a3f4c6ff22f51f962a58be28f0b18bc86e45638f261f0c2b1869682270dcc4d2899d02222ebc5c18d011c5635c408987930f2a41746158ec51065186609585b9161e16c458f8047167215342d285b7165a2d0c24980370c5624a43c28618868b1e54249854d1252259c8468be50b122fa435f8641018a0d141648c4c8fa718fc76c41978926155434181968f0b1ec491e473d81f6) (ReplayFast.packedGroup 6 0x2e543cc82bb1136102c0e387e109ae10e205ac7bf016a2924179932d024224c42ce833289e744d43e3433396ca268a05ac7bf05e64cb409089310942165c2d2859d123a24544d18ca30a9a074c1f78927071e02d48a742f3824224c4115c597008d04863df8121149208ac99680471a1616a44d1422b82423c9463c412189263c443df8121124e0e3c11589a305e64cb42aa80370bce18ac49481d30aa624542d8891c85e708ac4d18635092633e402385b1122a2e6c51f8a7b16921c7c1d68ce70ec20bcc4768f4511fa1b74025860884570484493838f092615fc7888a4d142a1efc3f785b7216624547a2884f0b52012c48e80471d2e01bc99681f906e208ac31e8641143a08b4682422b8bda3c447f98cf91bae42341158b4914ee24a411487110f01048619984930afe12843df86370e1222244d184f3141a04842c2932c91130ccc50a87ef216518de1998a15117642ca199ca150eda1efc7a2884f111200fc11682290c6e24541998b4914ee2e4c2498c1d1e9a25b420589011fd201125c9cf0f075922ee50a87ef1e1e0eb44d1433380960f5c2498f1119f2293450a86ff0e121c7c1028a7b21d20ccc44288fb12ce09642598be905c2149c3a2878d0fde22ec4d146378afe18dc2d88f451e221efc48e80471d2e39842f6932c91130c3c2498f110d7e259c6508b93111224542d88637123a119c92c48898f7e213c7a284931e221afc4b7888b21a60c3c867896d1202326c4b38c5b149a28543b6804b1112489c7d082570a122d241718a111d9601125c9c7bf109e3d142498f110d7e25bc44590d3061e433c4b688a512ce32a462d83d719f2293411590850f2e156419083231fee060c6a44b8b96921c4453b879d134a2ebc4cf883118b63c4467c8a4d100e3c3c5208c1d17363d342bb82c7091a440c47f90af1bf52e1e3888b9b1e9a440c60e49959e223dd467c8a4d143a26547038b48951317cc7644a7d85de10e2534cafb0e122be2526c71d0e1e2d222c2c5550bce36c42c2451d8f1214743b548a38cba00123c0cc27194d1b0e2f681628c6f3c445a4870f0e2229dc51d87bf0b6e16942d885b9134648c4498891d008e22f431a854b09264cb43c088a31a0624a449680bf184e237c5d791570baa18dc37281e90d8528d637285d49347268c59f4a1d94222d2438f913a94231c443848048941b15fc31a923313471c245a049958e121c7c53d87989327192467d493196561c2459448a39d2e05ac4518467114a1e0248ecb1d0e122c6a45ecb0d0e122c2a3c0cefb0f01213e48e884f169e2afc1c292290b722c4c2d88047164604562d285b71662045497a8dd6909f24741b08f45109e0e141bb9229124e16e47888b0b0b62011c58d932d117a17b42d285b716523bec7818d52909f3d1448e8709070a48a42dc8b0d109e16c458e484f8e121584023932d0bda16942db8b2b109e2d0248ec91d1e8a0e0c48a4927a24a2b3a48ecabf07062a9248aca9f0e122a72487c9b5192e1e843f08b3b0c5e2d12333c6670cd213a450646f98e9a1dbc37c84bc9157339c3af9176883726945d789ed1352127c20d899e90b3119c3c98bb91ab6081410381ff1eb620746b684ef09d215cc25a80e50099203e3ce8c5d0361201e3af8c048f9b101c27d47c98c8a476a15dc76105764892350c3d723d106ae0d587e087df039420a4351871e0d5c5ed81bd1f31084e0de801e811b02343b68807008e2bd410987cd15ed029e5d187951be5023657e8807008e2bd457880a70f92084c0468af6842716cc053c807008e2bd4578835115fa029c2f2885915ed029e1a88afd04262bbc403804715ea2bc435088ab15ee203c57985a515e22bd42a68a911c220fbc4a88aab123e029c484c2730ad922ae1a88afd100e011c57a88599b9e22aa424c1f908890d461098807008e2bd457886a100221b1458085ed06a22bdc3f7859d0b6e189c5798a911586206e6698d5e86a3201c0238af515e2004458085ed0c5e0d44613891f129e26d43f08669084e47a2407c5e510350b4e37f82d28427203c57b880715b2011c109480f8b6e167456c8a9106da2bbc4038af100aa011c57a854d0d422bcc9648493075e1624555892912623e2c654885b117e2b0c87a848501ca109c09648078b5a16c454885a915ee165c579863515de2e6c57d87b116021edc57a81d30c57179c038c62b1b8601c2199c67b1942201c1998ca119523dac4ea90f117151a86350880f10b22bcc31a884914611b7668389690b0a162c66480c70db9212642c8af31092004458086a115f2277c52f8a230b5216c42d68af715222bbc02a863509260eb467387611206341c4b485850b16421466480c7020a04341128a5d17b62aac56186d307263512481c9b5236a23b631a90ab0f0620ba45dc635136a3b2c7f48783176223b242cc5970d4121269418b0110921ecc57a484990922bdc2d486a195e2011c57a885915221a8457b85e50c5e074c3348951123e0d440c846a1808e2bd45788af90b662bbc35088ab8b3a2bca1fec0e507f921662d2804715e22bd457c8af30d4216e4577484f8c56375a350c63f0cf6375c89e85ed0e961a845804849997a2bf2411c5b1008d203e2d48af68f9b18bc0c846ab83fe1aac87f44a99bba12a2282c517057e20ba046c561008e023457a43518a9a17942b58455011a)) (q (ReplayFast.packedGroup 6 0x316c871808100fe016446188a310c222440b082850af5228e17e88e11416271c51441e58d220792258c37d079a0bf483b90f11aee09141878ff91456228c3d18a370082269468984b10b4e289a221c4431f5929a62f98c5e94c339ec2b84a4d8162199479c4a498d022876184898e942b21ec1054a0f901a209c4318801088239ea506c70f170d26564588a9d15ca47f459444f59bca13d40464965844a4432467c71d1a7e20ea279c1cd07b613ca368c34316790fd66e78ade868b1684368896507ea4b0402388cf068a2b4c5648acb002e2b42467cb3d16b22cc400b8b54868b233c1a289e51671233e1a28b2c87eb011c36887b9011a0fd4530803115951b46023899525821b2c4b289a30da228348de88cf16711b468de86d1163d28368de85ed0c7a4c543ef497392e62c524d1cd1f0c4d26563dc8047011a16cc2d08f2a92cb1ed43d892c11263346404649278d8a28145e4491d98523de2444d1e911123a9a48cc0d7007124560e98383028123b63dc808c919f011c36848bd821a04245b5489f8f6a0232424c8e908d91ffe83087ff1251200e1c1804b03a614d464d890112aa050c7bc8e1101ae200a36dc40b038e484a33bcb7113a114a66508c2725c61a6a148c10d141d04e61c78cda81a30344148813912a2233a148c0d113722554467413981a22ce42d08b07156622f429a85a51532012c47e84b508aa221c2ce87bf0b2e227c45d87c30dfe212435640d1917a22ec2cb859d0b4a1684476813901a22a8454a8df112a2253c33b891f18b62a7c75387c701ae0efc01c87b9052104e62cb85a10b4a167445d88bd11da245455d8b1f0c5e012c294891f110e3a9c36d80d7071e00e419c83bf03f247a44dc89550fc219a41fd813919b2441a294c951136a14a248accbd117923b65408b03152637044a8894f123e316c7938ea70f8e2b14444c0d7111114a63e387c3054207243178df1148627fc29448cf917a22ec2d2859d0b42246459c8e11160d22f62ce8b43117a1c0c5a087b91e5e023245ec59d16861d2c2ce88bb0f8626dc4c48b431b5e2ad245dc5970b3a011c6514889877e00e2427c4610d3520f61ee90a3221d20862048f6e8faf1f2441791b120911e06075800b17591c2623b86ac8dbb101c1a746db9672258c7938ad2868b0f5c1a286db1d6d0d163b683d7163a2cdc55c834506ee317c5a98e4b0fba18fc3178b2b0b3a2d0236dc9b712ee26bc381868324ce28e44e98a53142e2acc3eb84c5098e1d044c787c906020bfc5b54345868a17b459c9267166d1b46960863d068a0bb436885ed18e62b72368cae1166e2fb44b28e408c7b456c5548ae724ea442c97046378be6209a315d0fd1a61182638990e08b930bf446744d7a4c62c72228c5ed194d0fe654c80e5162d064e787819287df16a457140b58f7e048491483ef122a02d42dc88bc87df02d445e87bf024248a41f785ad12390fbe05a88bd0f7e048491485a10f7e04849148561008e4cb42a685ed1e222854498863f07f21fbc4d183ef03a6342c49386691492253c1c7855287f324c43df812124521584023932d016a22f450a86d10b66268c1f78d0b124e189c52441218f3602d445e8f11142a1efc3ce899f134a316c5d7812100861b54455932d1e8a1f246ef8994824302d445e8a1509ae268c2a2879d1352127c4d28baf133e3c4437f87bf02423d1442784511156265420589dd0fbe10e43a283f888a31efc3ce899f18b60f6c3e385f3265a172420087bb14d1048626b89a308a20e1c09089148b93135c4d1879d1e9a40d409091fa89af1e743ba899f18b6293463191e122ca2872228c2450f3a1dd44d4849f134a2ebc7888a4d142a1db47ba88ab0b92102c26b8a1d122a018c02c83db039a11422e4c79d0eea26a424f8cf9149a28543b6924b206a45cc5ca8a1d1136277453e44d78f3a26945d78f1111561dd405a88bd149a102c2da8a1d13460cce1ed85fd18bd048605a85b5117902d619987bf016a48a43ce84d708161f8431d89a30242167c48a41218f7e02d491484d708161f7c787871f1e9a0e1c81a812089af1dd478889a5175e201c4cf8c5b0666293450e83db22c21f1c48e85fd0b26268a199c7bf0666128405a92291e2233e452689310f3a124c7f9899f134a26747898fe91a262ebc68084d11e02106c92e8c1d0f06365475d8b69018a238c3fe84cd08b620f220dc6bf05921ae2199cf110f7e02d4914841b0f3a26945d78f75133e316c67c8a4d100e1dd419987c705420f6c50e807f08162e1c3f08121232224542cf89a286671efc05a922908361e744cf8c5b0f820ccc32e8b8b0bfa1b6c384871f0b32048448a43338f7e02d49148f1108361e744d28baf100e135c3e087751eea26a424f857f1346167c48a83870666367c87285858816459a20dc7bf016a48a47888cf9142a1db4498879d0926155c2ac899f134a325c62d8d13175e13447ba8be90d7e0b2478788070f061c7c4818a5d0f3220cc7c183db10421f1c02683870835135e52685f30b922ec43f0840b14390cce3df80b524521f043cf89a9093e367c78889a5175e3dd44d38c9b19f228543b688070fba1d5478787e10e3e102c090841b05e707340c18d2485770e3489c41218f7e02d49148f11070e1e944d28baf100e3dd44d4849f134e326c4cf8cf9149a28543b68a7b1692) (ReplayFast.packedGroup 6 0x82c6c682810196058404581a716e9090675e82fd026202740168c5b079a1f1c87184ef06ce238414f882b112a19744618ca9064615947d582410b9e001c51584b10501030604e8c5b21c60a7c1e687c709de00b422b8131118632a417e89c508020dfc93983231d7a39c414285650181090604e8c5b21c60a7c1e687c709de00b4098878f0c6d03062e78faa813b0bf4060813108ae316c1e687c721c613bc6548327005602743468183048229f2142cc5b21c6230c17e88e108021bac866424198b60bf446184012051030665482fd079a0c9c62d87c70306438c4b5816d0262230c2b280c104821c4414a9029076e069c2e7816110c2210c075838121722d4a120c0c10aca060c277802b101a21141bc80ea813b32a417e83cd064e316c3e3818321c613bc015896b02da04c446180b504821594060828501d60e045238b4d164244142af83b31e1a1d7c3a985c71cca164c04e475398c63eaa2afc5cf21710a1662d83cd0f8e438c277813111860bf441f884510ba203414a9029076e10442e78160848332a417e83cd064e316c3e3818321c613bc015896b02da04c44708241070203645238b4d22c64aca120c2fd11c2316c87180b50dc632a41e683270f8e060c277802b08ae04c44618241147639c414a9029076e02f43438685100a20244318845112a0a148f480ea8483316c1e687c70306438c277802b0262230c17e910521fe20344158863108a22543c082810bda090222bc16d0262230c6548c5b079a0bf487187c71d6e429c2778a710ac222442e385f308ae25ac193802b172a20344158845112a1e041c08a471cca1d4c5978c810abe31e222bc8911186316c1e6876d1d6e429c3e390e309de04c42f9802d105622545b885cf10f60bf4470845703c92246538856118b60f343e390e309de429c0988ca9061e2dac5bc802d112209141bf80051d7a19747d5489196d62de462d90e30e260f343e390a71d6e230c4484b6b874e0c3c3df8c5b02da1db474a8b3a94e3316c098816d1716280c3b68b211cd6223442e81b114e20f343e390e3118632a417e8457170e2dac1934b8b94e2316c3b690e30e26429c1e68eb70f8e230c5bc845711232e1c0bc857b16e207848c68890970f00b462d90e30e260f343e384ef214e3adc09888c305fa2034415836710c621ec44a88e104162dc406581e1262d090662d81b1079a1f1c87188c305fa159406f88e102c2069c1204b7998b60f343e390e309de429c75b8131118632a417e896b064e0e040158183101a20ac4318845112a1e045b5c56501be23841208285881e104414292d6848343349398241050929c662d83cd02da1db43e390e309de429c75b8131118632a417e85c723d217cc53889e7145620344158827108a225422b878f12d60c9c1c087808f1f316c1e687c70be6438c277813111860bf43c78b6a96eb2fec8664b71879a0bf41d9857b05862fea5b5c36711c11d4e2c98a708963316c87185610e220f346c687c70bc613bc32e813119520bf45f98bd91d7a3f2c7d58fed08aa3d1c43c85ab0ea6001c01d8a130962082a3a9c4ef0262230c1e682fd0ea61e3c4704a7d932239c23a9c68b0e221d4a50aca4714062daa3a9c8c31e8e1bac3a9478f8b9e15740f0857a8ea73c141db4367853e481c0f24241811605820b6c8c318b60bf42008d4924e605b41208367008e19ec5b88b1686cf316c5b9816d0d1a02d43db85970b523caa120cca918b60f3417e85611f46351c8f4804718b60f343df8b330b6e0d9a0b6c2410eda316c6a488c3080249cc0bc8b7309de0bf48148131195205b45f9882b12fa3d34390436398b63524461840124e605e45b984ef05fa29e4470865d0b9e180a0b6cc5b1a922dcc120836306f21db4461840124e605e427790cd05fa40a409883cd0f7e05b42db85b1114505b673f8a13152a273c4be8d6d201a1c8413e8cbb0dd605b4450436386f20d8c6548c5b079a1efc17e85611f461d4c50a8a8f0f1e2a6c3f78ee0942b16dc451c04725e91d4e1bb830f055a16dc55a424198b63524461840124e605e45b984ef219a0bf4814813119520f34451802b017a20ac4138d6d10f62254421885d142a1d4c5ba824112d60de40758f350aca0584045828511c109060f0824104151d4e58f8d4712c509066a48179061e0e9c122824125d22fec045875302c217343f14a1598b62dcc6a484ef11861004939817905fa40a409883cd19524334451802b104e210c415887b1ada02f42b0859701d60de45ec81e108ae082c0f2871314862de459648a386460c9c1bb8379005a07844b1882b16ea2852098c8a314ce04c454184010b2e29ac64385a914e504c665483cd05fa29f406b805d00b20204041805b00fe04c4024832703fe282c4e388c318b6438c3e38d8d02421a4447087b714de173c2ae889105012dc62e788e094fb228c5338c5b079a1f1c2f1857d08aa2dc43d08a7d134a29cc68985a71ff92dc61c08a4f0b5e1664540ca631a22134253ec7a1134a269c68989551ffa3bf42ca8a298c6a29aa098c37b1146299c098845508f61e7c4d28d131ff9228e62d8e190ac217b453788a3008e2a0a451c5f714e60f3417e9185149e228c2a5859f14d5228e17e83cd0bda316c87186ff0f3629bc6548c2711c2228c06f832703f21a4453b80431ebe1aba451c2fd11c2)))) (q (q (ReplayFast.packedGroup 6 0x2e6c51f87b91bca288a03fc6cd00fe33a450d407f808628bc2cb8a2b01a6292c2d28a13150a167451b406b8fde01ac80588c70f7207d2021c08314661554021803f007600f44df804100fe291c0548a4b0c7e1634494892d18b6237c6898baf19921afc3608a3b0d061d1451f806b0d4e11543a58a43015628dc3f787870a4e15142578a26815700cc2f38ea10f8e17542eb82a109c605dc73840a9810628cc2aa803f007a01043d88a3f0d0644ca03fc07f010700f40208083148e02a451b86351d0502a60418a47007a01040548a270b4e38b451540a9807e00f4020879d134a26745d78d010d7e1e4c6ca4083808e16a401f8041010624b45d78c990f6e28fa041ca370c6a00f4020858a808700fc01e80410086291c0548a3b199225b44528083145616a451b86350b1502a60218a47007e010436286cb148602a451b8eff11f22f5468086bf0f26431a054c043148e1b14521803f00821d2c360896d114a020c2d48a2a810715fc70240438f36010c03fca330aaa2dfc86340719672004459d405d93962cc202dc047031901662ff8ee880670164541803314de011c2d48059150600cc537804700b629ac53986352616254447e85ad126900ce03f805d150e016c5358059150602ac05785c70aaa00cc539863508e2179c3358a5b12a2253c038891f18b6298c2d68a670f8e3c9c2c783bf1232295a019c07f02560174543805b14d60164541803314a618fc2d485b314ce298c02a85ed0926373c6eb8d0314fe29dc07287ef1dc23e2c52b407f80b22a0c527807f0b6e29ca03fc05b14d601645418a4f00fe011c5378a6700ba2a1c2f680ab00e216e4531407f80b216c4541405da1860164541801114fe016c6e78a6a80b70164541859700ba29cc02c8a830066294c533804714de179403f8a6300b6272453b8951129e034c48f8c5b150e3a9c8f48d4901ae0efc4a68a5680ff01642d08a8280bb01642ce8a8280b7119c02d805d006602bc2f28e2f1b59016603f8a5b080e0164649924a80ff02a452b80590f4226a424f8d9f00fe0f040418a86815b022c61d40a9815204ec5398059034e02b405580af134e26a44aa849f0cda10e41fd898b1451069e02c87a08153293c0198a530716016405480ab0f46269c64d814301ae0cdc02c81a683170e2c7cb4059831629cc05580af03c2016453541e186de296c1c38a4f06f6295c058822513160fec0c58a731a1e2ebc5208a7b189e0a020c5c13b070e293a0a2c7031d1904ee2cf85b51501016631a8cb50cd900ce02c8a83070a0164541813b150e1e7c4d4849f00661d5453d8d9f078e1ee452f4033815a02a402c8a8302762a1c3cf89a518d2095c1178a5b044a26a424f87df0066293c1fd807f14ae0e341ab403380b6017402c8a83028a04ec543879f134a2ebc0198e750fba02b40548c6904ae08a44d38c9b03c21db450580ab138e0a540a080bb0b062e3c35c8c1d10ea25e433d8721041a0c7c76a403380b22a0c09d8a870f3e1f7c1fd80ad015226946348257045e296c11289a9093e29ac0c58033149d062e058807f14ad00ce05680a900b22a0c3cf89a518d2095c1178a5b044a269c64d80ab006605020a2c059150629fc3a5911f20d104ee02c8a8317e20164541813b14ae069c05680a900b22a0c12b822f14b63ecc0fc80ab066a0cec1c680d7193e293a09dc0ad015204ec4cf89a5133a269c6348d011936255412b814514e61ecc537862f2615051602c8a830f661ed45378a5f028a29ac2cf8a4f050a03942c98a66828b155475d86b51ded04ee800805980b22a1c0088a7f0e963464041c7b514bd01660418a6b00b229fc09d8c8514e504ee3a589e5098229ba041c59d00b229fc0578a730e9641a44c68955129208ac537407f87ae367a02cc0ad0156016452b807f07060dac5278a5b0b72298c2d88a67008e29bc04191e9136a26ec47e849f086e0fec4c584d081070dac52d8383149e0d8412283bf08461fe463c8a6b149a07cc058407f80b2295c122807f1b3e492c1df83c707f6297c010840714b500863fc8039220e31b40f9823f019a4bf416a83bd0f76062c010407f80b201fc46a4081871e051203fc8fd110e215452b80ad015202ac7d9825703f208941178a5b071e2f6c19c810501ae04ec52785b9016224d202cc245061e0ddc1eb8d9f11aa221c867805914f60f5c1bb8d9f11aa221c46381f91f6501661eb83771b3e234c62d88d511fa221c3df807f0102020c02c805d064e1bfc5088d4906c63ecc0fc82411cb90d8e2d985ad11450c9e1eb83770c42367a14ac389195e0a1605480ab0712050a140c7b714dd090622a8ffc83c31e7c5ff8fb2834f0efc3cf8c951b3d05e63238643164905b68288c448263426c1148cc90a2a1262060c7eb0f5d02766008dbe8117022c0b68c5b079a1f1c654830f1cb23b8c53c80c10481022e0b68c5b079a1f1c654824501160dec75e408b98b6438c1e687c709de0274016813105fa0d9c470840118b60f343e3809d1186433493981e10b9e022a0b6cc5b02da438c1e687c709de027414f802d08ae04c446182fd148e1004866927303c205e4415880d1ada25f44a181a711c2173c7ad808b048a0d8a0d3c29f0d221bac39040cb8b56167c99f408b813a316c871829f079a1f1c2778131005a20ac44a882710f2203443188c305fa) (q (ReplayFast.packedGroup 6 0xcc00385048f3300cc00389028f1f00cc00387988c63001c019863089bb00cc00384dc8df700cc00386fa8227001c019811282c7001c01981628f03001c01987a68ea7001c019890a8e2b00cc95446dd80661c5235ac033000e3fda2f4c007006617a2348c00700662662228c00700661142088c0070066044225bc007006612da335c0070066391a29ec033000e14f227dc033000e13ea141c033000e0a0a31bc00700664542319c00700662e32210c033084118b600380330c651886019800722d50116003803300890ac601980070561173e01993068b1b001c963458b806639aa0cec033000e06722b2c0332529157e0038033208515760198f4a8a8300cc81e4527800e00cc50442e5800e00cc1724517800e00cc2a04515800e485225ec007006612f21e4c033000e0f22268c00700664a92260c033000e4392259c00700664a5a258c033000e4642257c033000e3e0a0ddc033000e06ea243c00700663c1223cc033000e4102238c007006646c222bc033119910de01980071441108e003855c883b00cc0038fa8877b001c71f432d800e00cc19643b7800e270a099c033000e04ca1b2c03311fd0d8e01990aa869b00cc53243278066440a18fc0071f8d0b560038f5a852b00cc7b341c58066001c0e24285800e00cc7d242818066001c7d342738066001c786426780663eaa129c0071af9094600380331ddd090600387fc8457001c4004213800e2e3a106c00700662da20fac007006620ca0f8c033000e20ba0f0c007006609420d3c007006620a2048c007006602420c6c033101905de019882a80d300cc034413b8066209a069c0331729031e0198d6c818700cc52e40af8066001c41240ab80662db2054c033000e3fa431f85ed0fc22e6c5d887c904a224340548d0320c21ffc49484611c8d02a601980070cf618fc2f68495119e132c69b85d50e3e229c4dc9296811318b43e14087967a2d3c591854d264e257a042cbdb220e16dc1094043a6062bfa020c033000e230c1818b771c4e103481991752382145c7778091018e030c44a88e1083a0ee41498fe4807f2ce42f68b1e807b2cc46dc8b2280770ec41dc8177204d001e0218a2f010a001c01f804100761a0c33d8a3f1476121c01e86c10e8a1d2c52186c5118e1674133878880773dd401e8a3b12da24040218a2f010a00ec02085a1144e165c7e88a2a807b25bc45f888b008628bc0428007007e00ec01e80871436376c50b808904aa07e405486dd143d02a62d2838f0b2e01ba044c007008628bc04285a51426376c1c18a16810f25bc45f896d1936021400380871456022450f892f06c20d9474d8a16811302140038043145e00ec01e85a51dc2284c50b80e51ec5021e04280430b2e28ba042ca47010e287c1b7803f010e021450f4087810e022450b40878152289c003803f007601040438a370f3a26946898baf09663bfc64c8cc90d82149c5218a3f14761d1439486c90f0d021e0218a2f0b3e021a054c043145e168c0434089870a0222043ca13010e285c1c48089800e00fc01d80410f4626946348d13175e095c0698c9919921b041708a43147e28ec3a287290f121e343638a270a4e12ca043ca13010e286c1c0803f007600f40208e731ab228ec4d289a71a262ebc64d80d3193204fc5218a3f01ca1b243948a2b0fa2289c8159058810f1e744d38c9b070e00fc01d803d008239cc09f8273147501fe39a8478800f01fc5238043145e02ac50d80071496021c51d8089007e01040544089948e0e1c1c28a13142e167c49f87f6810f01fc523803f0082303a003c07f148e00fc0208c0f0f7e01fc5238043145e069c01980ab143628ec0038a2b00fe291c3df803f007626fc02087f102761e7c4cf89a5184e316c6348baf22c23dd464c8793147e1ca43db8c4b1466285c2f691e9228a095412983bf1ce207e419d84ed1bc5021601e879f134a26745d78b83225a3dd2003c07f0f7e010c517803f007a01040f080af134a26745d78b83000e287c60c834c800f01fc5238041007e39cc51d80af134e326c4d28baf18d2063446280ab14360224043803b000e02140f88a1704ae09547ba82e70f2a1a0c1068a3f10ea21ec3dc888d1f3e2fec20083c7076107c601d803d043a3d2488080d7027e284a0f0ca47034f0e1c509859f0fe5063601f804112d2325c0c68cc9147506360558a1b00fe291c0578387070a0dbc5098a17143e087439e40d3807e010491740ab80fe291c01f804106f602ac51b813b14861fb40698a3f17f2326209dc07f148e00fc020874b03e1034e03f8a4706f6292c057899f01161ee451140af80fe4082055c07f0cba010401f8a4706f61fcc054c7a1134a2ebc64c8f5680ff01fc51d803f008202a452187ef146e02ac3aa8a3f199200445258043145e259c62d87b9144622ec63540ab9a321f74055808c815301fc51d83430e96292c3da8d191445020e4b48cc880ff020c03f80a9015d02ae31780aa815f010c517803f00821674002808d015e32643dc8a3e815f010c517859d146e286c525896718b635242f380ab8f7628ca054c083143601fc50b803f007601040088a430e960ddc36088831b91020e03f8a17008628bc01f803b0082020c51b87ef14861d2c360896f111637243ef838306d60fec509898b143d020e0218a2f010608ac51940838c5e) (ReplayFast.packedGroup 6 0x5be07f8acb02de2c1c2d085b31dba158474b8b330732025459a867b0aa6253c6e0416f81fe2b2c04a8b3513de05bc59c8e670fde2ccc33d8a6d0ff61c7c0bc8951129e25a462d88ab108a12cc8f087df0ec207c20bcca6d0e3e19ec3fd81d308ce07246e0901302f215cc07180c704871dd40f84179923e26d425884b3197d05be04a8bab166904b6072837907ae473448f88ad0ada1e5c19140ff81ca025459a879b01fe2c1c7c68921174e334c59e807121a23bb207fc179167a0c3c095856102de246c4928b8310b622cc2d08b251d2e03fc57086d70fd63b743e740ff86f203940968485084e03fa0bcccd302df357c2d08b24829705bc10e824300aa052c87b4095812a16940bc839d167a02541388b390d8a1fbc59983af07f64c6c1ca85b10b4a2c5c1ac8b25020a3f047d7892884e31d2c0bc839d0eda1fd404a827112d205042dc8395160e1674592849319e61b02138c39d04e22acc1768b3d130e2fb459b8d1911d902561388ab3073a2cf40bc89ef15320e0c04a87ef16720bb43a587410fbe1f7413a8c69110e235c4c391151b5e1dec837871901a60eda13aca9904e22acc0bc809504ea2c1c02587ef16721d2c1ce87df07f60e0c0a08b3d088a37240fc8225220e0d5c56587a91c361ce213ac7ef0689050698d8c14812b025454c8b33028209c4002808d0f722cdc3aa83ad113d05060bc839d0fea1b1459981d304e22acc1c1814115c220bc44f414195661e6c4f7838f0b2e05440528e57164a3b74082804b0926050420e8850812b0e7454c8b3304e22acc1c18b3d25ea040404680950b423b74481409584e22acc54c8383166605e41ce87f503a62c5c97a8b3d150a2b2c13a81f90202023436289ef160e333c02582f9071e029404a8105136a05043dc91611b56215c59b8baf1c0e1fc217cc39d167a09c455983830202023498d891884eb1b141388081118e4c6c4ec427185f23ef45654243843a1b341cc827104ea0b3c4f487f904850be64978b17073a2cf417c85a50b6e2c9474b8b3325ea3b746a489af17c62ec482d42f9925e2c5c3188b070d9a0e7459e817913de2a6402a83f906f22a143198b3315c21fbc1c98b391c6a2c9474b85270a2e1e54046841705f208943a584932266314c3ef492f8b2e16a45928b331dba321c4818fdc913f165c59246318c622b2c2dc8a99073a2cf42d685b3162e2a1459946318b722a641ce8b3d073216b42d985a118262ccc97a8edd077e074c70643af990e2c921cec7b5011a34643cd874b00e105e60bc8855073a2a640bc8b3d0c622ce436287af113e2b2c1cc8ab3125e2c9441783af126316cc583492f82f20e7459e8a9906da101c2ce88bb1666040404689199e9a23fa44fca9913de0ac43198b250b2e0fe2318ccc702f10e761ce8ab302f2101c4f7822f10aa2cf43188acb18ae1b146638b3890ab1e6c0388f61113d20b67ee86b59e9a3bb2315c7b5126105e60bc8b3d00221ec4960893102f20b4e3da8b3c82f32b84770817901a22b847708ab302f22ce41a28b07164a0b4c1c789bd0c562ccc59b85b70b5201bc0fc87b910590b4e5708ee102f20d145838ab316722b2c4cb82d325d223fa169cb250f0626d44b488ad110e2b2c1eb837713de320416985b11532012c8788dc901861d2c73a42d3964a1e0c3a08c8103e226ec24f89b5110e247c1bb82ed13de2c5c74b905b1c262ccc2db8a99088a445410080c682f33b8455989ef0d8a1ebc77a862706c22a6456583d705a62ccc2d985a90b3a2c1c58b8e97164a012c3c18517011a05e44da891f10aa22b46378e131fb243c40b384590d6905e658b8acb13de2dcc8b088ff1042217448a817903e1245642e84710fb90b4e36287af06c22acc3cd89ef0cba2a1458b8e570b2e2c9476e891505a62dca48ac3d703a638342fe85fb136a26e44568d0712aa43c48428bb123c2477c21b820c868b16b41a2490b9dba3ca2481cb9b11ff1ee459b48f983ea2ff411b48cd8a0a031a45fc1d3070624548fc814280e709ec13c8072836b3db40db81b506b122f647a81f49147048c05240cd813203347cc44cb9146132a453c905018d22960bb897d0e490cc6198857c906720cc57248a391c6083244bc0fb1a791abe23e86ae91231b241c5911a843308e410c445788720a6422b43419662164c5a340038006092e3a58c0b0fb9000e5e28d1510b230540d781f517fa0784486820d0e9628e48ce8003136a26dc4b48c97131229043cf87790682079c125823680071f143e18185052613842e580d30006132242cc6830e9643147df82c310b22fb203fc21d071601fc81646af8e6a1aba446c75513f5222e2758883830a099a43dc0b50f852186021898e90bb1c4438780c690b34bcc4c24845a36a458406348339a162cfa417cd0b166520ae8058b54905308ac0fa40a797aa2e0c05348278426031a412c40714b231e4565480d93ce2a541588ac69013259c62d91610f9220160f880c69003331c30c452f8cf614bc2498d7112da229444b8ca5153100ce0198a1486cf00cc1b347ff806639c2003c0070066283a3fec007006621623e6c00700661f32273c03309cd1b0e00380330d851fde003803311791fc60198a0c8df300cc00386f88faf001c019919e8ccf001c01986668f4f001c01987d680e700cc003807288bf00cc003845e8a0b))) (q (q (ReplayFast.packedGroup 6 0x4bd401c854d00ba2d3c33d830f04722afc967895f08c20884684816915da03b4643839518a508865918a07154a088407290eb1236340c5ea8d01092e219429e4239882e2c8c0ed8b31008e2d1c99d92f50072153402e8b4f02d203b4643810524160fec63f41db8b42021a0b4c929184e36942b684610cd504563e48bb10419021e04384851626105c591805d022a2d3a043c4171646121401c854d08a601749938b13169e281c5528055010e2b5c11e8deb01ca15bc48d8921124a2f545d3849f083a3edc33d82ff060207e41038317062605a41128c7d19921aec2468761048217a444d81c708160bbc218416987260d5c13683fb03b503c611c80f0810f114c1c78b13082e2c8c24280390a9a01749938b4f0cf643642948929129e259c8368b310a5e021c14b8169176e06546fe82250476332424486530b222d1c97a86290d4a19a2043c48500722c4c20b8b2308a601745a7838f264e153433d8529125241b40438b308a5f121401c8b13082e2c8c229805d169e0e3c993854d0cf614a4494906d166201bc043c1f9010e167497a452796464bd46d64485882e011a229caed082e011c242859d08a62cc2242c41725d904a609481d488a7329401c441d882e2c8c02e8b4f008e19ec4098038882f27847998d9d190e2d543dc92d287f3142c0f892008253069c43640ff8a6e01a448b405d825216a402e92d301fe2cc41f9c04702f331e401c405d81fe1eec02e8b9b0a8d04a607f8b31168e04a43dc8d9d16a904a607f924502f1035609480d481ff1694552859d0d4a105c07f87b70f764b6207fc59707f21b142ce8b472676030407f8abf07060fcc589804b16464bd42a68dc11712254456b8081071e1d9207fc59d168e169455284170b2e2c8c02380ff25ea4cec2a68dc11712254456b891f1211105e2ce859725d90fe65ac85970b3a2d1c023933b19050fce2d085b307f216e45528b310d962d1c92286a50b5a011c5918e9719fa0fcc5c4895115ae247c4d18da51b3a115441543f98b6640421f9c5ad25e90fc63dc8b00847f07cc11f43af96b62d4c5ab86830e8e2efa1cecb5f0f3d0e66447820c868b0d1476e435181be039c41343458f76023420087b714790be63dc8b2a85631ee45a042af82221e8a13ac36f15d109c65e78b0883830dfc0e0421182ee22720e4c84b03e907061028c3882df22f424c41398c5e3b6c8238b168203006447f40958a0a10e2041c3d9234e3b52038c0390f3a2cea01cc139011a00e45598095166a1e6c4f7808300e22cf47ee81011596081417e837709b904060608b33020216a458b410181062ce40608b330fde16dc01c85b3160e040409c8095166a15840e0838f0b3a3a5c86c410182de030459985b70b3a04020b7c3bf02de04e47ee80c1166600e45598095166a1e6c03880110b6e0bb454c83830866235c4c487b1166e4b04879416f827203045998039012a0fcc1c7816f07e20abc4d991c30b3a02120b7c0c1166600e40aac38f0b5216dc0374101964a2b840608b3300722acc04a8b350b6614bc58340c181fe2c5c0608095166a1e6c0418071167a04e40468039156627bc6f292610eea0e0c08086390c7605062fd85fd100904e63cd808300e22cf404a8b3500722acc09c8acb0f724cb46f341398f36020c0388b3d11fe025459a8755027231cc5704083812a2cd404186d0825b0cfc0a040ff825a03fc42a8ae0825b2cf42b0865d25ea03fc5708095166a00e455989ef263619ec63987fb0eaa1bec59b83c711d903fe32e856101fe0e7459e85a515324bd401c8ab3025a0e0c0808acb011a0e3c04a8b3519b623fa07fcb251b3a321c59b87b91fb900e63cd803900e2020e3a5862a807300e459e808311762c92041c08300724bd44988083162e152c01c92f5167a025459a8343167216dc54c87ef0da6363c56580e50cf617fc4f78467102e31bc7f4871f123e0de42684083810603062d88a98810705540e480c11596395401c85e3012a2cd433d8597164a124c041829703f215f422a869b12b225845ea8d011202332425582250cbe38745ed408383920304565812b0b5a01541cc8e5502aa165c59280ff167a124c04a8b350cba27bc0b786d3253a3b7404c83ad19ce0d443b0808282df05bc0e440ff8f36084403840c18b2e2c9406080fe842332140e440c18b2e2c9404a8b35039219744f78011167a3b741588ae1190e0e4c1fd84091caa0d5c2498ce70107089404187988073030458b8039039316a4599403981822c5c01c816f9672165c46c403981822c5c01c90b302ab165c5708b250b5220ba01cc0391596030458b815500221fbc59e8b331a9226e44aa85b11532074c2cb92de82ab030458b8b3902aa2cf43f5859711b22cca0aacb39012a0d0c59a403981822c5c2cb80c1162e16b45838095166a2c940aa80110b522cf42d88b331dba2a640e98d0b092637943348e0d15c202344a883bf12d200e44b28cc882ab055404a8b351672242c3f586d082ab030458b85971cce2c9407fc5a91666321459c40c181fe030454c8095166a055458385a5164a3b746eb4155818216e454c40ff818216dc54c40c181fe2b2c1cc816f167a072459987eb01823a8c0aa8452839305bc59e879b00e2025459a81c9164a168458382111dd907260e4865d0afe3b720e4c16f167a1ed40bccde50119) (ReplayFast.packedGroup 6 0x1be2b0801f008e00e4037863f09e901be003842703b601bc00f86190b3a15840238039029601ac3a58d19011a2ac4176898517da0be2037c1db071e158404b8427003e052c003865d008e01bc052803903f204140428abb15422c3c4ff8383009601ac429888511f604fc059825521021f2406d82e304520e52042c561008e00e403581db0ac2109c00f814b110a259c3a587df1a320fec0469107044a021452087b9153d02160ed8561071e01bc0fc84270896158402380390bda076c1c7806f03f211142bc87b9157101ae0ed8c2718b6222202dc427003e076c2b0814b008e00e450c85ed0a9a1a3402d8abb15422c3c4ff8ae9045e012c1b88317116e259c88b87b9050d016e2b08047007217b40ed8427003e052c31e87b919ba023200fc1db0ac2001c3f780470072007c362859d0c4e016c3a2806b024e18fc78a401f803e001c0ed87ef0b6e399c2b0859d026605541c7823f17b602140674133800e076c2ce8561008e00e42f6854d0fde16dc7338427143208843dc808d18d637944da863f1bd102a603d931e803f076c00387ef1cce158402380390bda027c00f87450ec60b7416f887b220e26d44b489e50b3a12e200fc0070b3a027c051800703b61fbc2db8e670ac20b84054838f11b6007c06740a9884e001c0ed87ef0b6e158402380391cce04cc00381db084e158402380390b6e1eb409a89b523d20efc05488b1265d02a62a690d90a9a278c0548b04826b00e42f6854d084e15844ae891f1a0e04d42b6856b132a0b2c34784670e3e036c07188a115b60c1431b42e18ac2076c0038047007217b42a687ef0b6e399c21387af0c4e0d8411081330dfe1e2417087b9011a4bc47c88c6a826717b42a68561228a30244da895d123e341c2b5899505961184234846701b6038c0998aac844302d48978d3924a1076e21387bf044210748d980390a9a17b422981db153a0394669932a83b7114c8d980390bda153421e836d000e1fbc859841d0442109c21889b512ba247c45681db040a120c0b38a92890708147d84431807217b4218887a88a746cc01c85ed0a9a10f41b680070fde42cc3b6841d0442109c32e89d7159e2b145468aa708ce012c2b58921123e344c4da8f7910f645148f484e90e3e471448980d307a223b221ec427083a08842b087bf008e00e48cb8f430a9a17b40728c09265602d448f89b508633864476441d8b6e001a1b6c0070b6e15841b6841d01010886003859d044246cc01c80070b6e1072110d1b300720884362836d08622b246e78ad28863001c110836d0d8a46cc01c843112c616dc2524431867e04ac21e436d8b3a001a110c0070b3a001c2db833f236600e42138453086217b40038ee10fde08841b64453a36600e42f6854d084e0ab421e8ac5154e2b24546804b0c7e1e0c1b88de508a6036c241891b135e39446d244838c7e23745f181150bae322c0af44538c7e41ca21ec039084e10c62f6854d0d4226d448f8d070f9235742f6854d152e2a4c63c848f13a23fc42048564884f16cc003441d8b8e10745648a8d104a2b0220ec41d152e3294547441d8bda03943509149136a420c56f436d965a2b4c30c881b154108e6017802b0ae100862c880230905001e11c8007236600e43178de5011a0db4010830f0c5e17dc3f08bb10f9210c44a786691f3a109c0fa91e910861072218c5f7044d008618785f70c5e379404687e117621f241fd8021077e47a44dc841d12aa20fc7ce81f0804341e4010441d8a9a26d44d789b9123e23744aa856d0bae370467580bd01d10db600385f7236600e43178de50a9a15841b6862f1bca023420bc7dd082b1ee46c9436d9a9226bc3ee88dd17621f242ea85d70a220834645841504f302f40ba815e82c30584645820c84af2d9456d424381ca1b0a11cc0070ac2011c01c862f146218bc4ab422798b6058e3dc887a800f001c2d080d184723aac1a28de511d902060238038800f15840038acd01022ecc0238561082a00e2040c12b0b4a001c13c8acd0ac22c9c1a29333008e27cc2b08039082a31e436187dd01be102c2038409125230ac2b289d0800f090c2b08047007203445a186c50a9a328c58489f302c62a6c113838f0102309c62d88df0aa6384c753856b0f8645843e38c6b0d0e036c150800681030e3c2b08047007216f454d8ccf1612214c44290810f923ef455a80a5020a39f402580db07060e3c4f982450102228c0fc843d01860952113c16300aa158454d804700721534651868d161227cc5718f8b22320db455a804b06e20c5c44288b711f6259c12b8815044e16fc3e482e3060e0e562f48044862f101c2a68c2718b6384c3e187c7054208f67a687fe82c715840238ca3007227cc09585a5047a058c49442438ac2011c01c8ca3167e19ec467854d0ac227cc5b7891f136a42043e48243108909e62b0804701a200e211ec34524bd03463b685ed0a9a2c247298b3f1ed227c43ef80d1080e2b8a11cc3450fb903463df876d01a22ad436683931c6903462b08047048a1db406842219b9e2b22101c16900ba023400887b103b9076e1018aac82d31ed402e4087977a263c37986f50612131c2618279104d017604385b3082e2c8c02380390a9a01745a78b4725ea4cec0ed8b3104422b5c0b480ed190e04141fd8c6d2415088620b8b2303b62cc40238b472676)) (q (ReplayFast.packedGroup 6 0x269468989ef192e13ec5658483091e1f0c1ec83bf175e048437f8b39067e00e44f7868d074603f403e8c4b09b62acc72087fe87470cec19b821d0745123e1ec8b1708a62c1c32e89ef1106139c275859321222c92241c0391676101c1b7865d13de120c242c99f1352123c62d849f22e61f12231c0391676101c1b7865d13de2bd42318303078e1e7c4cf848f18b6230c814439f890a0f1c1cf8af4890b121414680391676101c1b7865d13de1e7c247c99f206a316c99e8266873f00e419f839f162d121601c833f162e118c241839f877e0f5c565839f02431ee4090439f80ee281410f8c4b073d120e01c8e211675118e01c8b3b06de355c57a44538b4e2c5a090c15500722cec59a865d0f3e267c6508c5b236a00e459d8b3513de2cdc090887b1b1a222c516444b84de23e21aecb0700722cec84289ef09b23a142498ce70f26156408286bf044a030c1ae838b156511162ac88e0887b22ac260410ba066042c08380aa886306bc16384c0884f1514363878688471bd437b868909c2143c45384c8883b05541a540458096124c022876120361f7a19cc71d01a505e65fb8af5170600e459d8179060645d20aac15506722c5c1bac03916760e1c1a3c5ab15310cf639f81f10b150ce62b0815506ea0d8401c8b3b067a0d1c59a821d0672035c1b7838715c22a642cf818b164a3a5c583911b0d92347459c845513ea2e6459b434780722cec211812b02aa0cf412285610cba00e459d89ef0b3e2c9474b83470b6a2c1c233879d0c2e4c144cf89a50bfe316c68991b501a6207a19ec039067a2cea0aac0391676055419ec3851565055601c8b3b02aa109a0becd67066905561ba817d166a087401c8b3b083a1efc97a815482fb00e420e8b3b0f3a267c62d87bf25ea1f0c389871d0e3e2ccc01c841d162e2cec3ce899f18b6269c4aa89a5175e309c65087bf25ea0dd41b089ef0f8e0efc19e868f08ce27b445580eb07f205f43c7433d8ad615cc06b833d0acd107601c8b3b083a109e1b78ae0883b00e459d841d16721e744cf8c5b08460dd41b088972272260c59a441d86c20dd401c8b3b11222cd43ce899f0b022cdc20e895288470e1c54c441d80722ccc59d89ef0f3a267c4d28c5b175e42bc4ad83f59d820fbe33d88ab0f1d0dd61ba8aca872b0b1c47c437580720dec59d42c587820bf41d3803916760dec7ee8d191bca307c0b084350866277428282bf107e069c4a38395133e0dd465488c30c960c8c0e28de103a2074c449416187820bf446a88d3115a230c19183b11bc20b140d480bd02ea05821cac0391a462cea1bac39506e90e6e44c82ee872b00e459d837b15ea0bf41e0899f19520c8c4d4849f11863f743248433086a37840bd83bd017a403a1bacde515e90db6343822a869700e43cf8b3a820300e459d8d3b0bfe31ac0808af4868f00e459d8713164a1e744cf8c5b184e0d1c95a805913de0d2c063803916761e744ce87410f061f940f8434b80722cec3ce899f18b633121a3c60122fa472a195c7a1133a2f8c3de8804862f2c8c6b48b2085f319ec664841b11f10b862f882e081e70be41f783470cba124407980111db103ce1a38adf01e62bb42f38039190e1eec97840f385f2165c18b8a8f03a60cac32e82f9092203cc56f432b8cba0be4195859706890cae1958adf068f165c17c432b862e2a3c0e9832b15da15fc1cd8e0d0f7642da195c2f90b2e0cac3d9839a86570c5c54782f90b2e2b7c32e849103a603ce33489511a0e16b407943178b620be656e800704050b8e6a48cd705c5025e6f287dd0eb6025a171c3d70ab600d4194879705fe175c2ea87dd02ea144404b42e1926e26d427f42df97ba108a165c2cb0be217b44f380d2859727bc58b85ff01a50a1e21981a1087509664ce8407183e34244d28baf0eea08bc1a9834703ea1e54183884b0e9e160c08b422f870a08bc3cf8b85186108861ed851883b72b1c4c58b14805300a4016825882f32a6457a837507421034181810b0fad057e10e81559ace4c7209fc36f080e3dc46844135807e080a099c4c30bd61752075c9a712aa1cb2067cc270f263a642b5856d0886118c3438350818345cc159872a81031f843ee92db007e3aac06085e7010103063ee803f1d56379406780c10071033e01f88230fba1d543ee8eab07ae422470640c18fba0f5c003888d18c602cc05dc1d11c1902ce08a88411a9226e44aa89b5115a0f5c04b800b05fe0c8c6e080ea812f35244d788dd0fc2102c5d883d7022a07d464584230bae09e48e7830102bd02063dd80c080b70f5c4da8d490f8a01ac2f9885c807f16a4023805b007e001c5578b170cba16dc54a80810b3a16cc58a897316061e0c7f4906d0926012c4968d13176212ba040c007155e0c3c3b692671d224afa01fc007162e02046c8803e81030c3c00387ef0b6e42cc2ce886f101a2c52037c0c700d71f2484081f080b735244da8d07000e011c58b85b3160616748368b14803f0bac1954007800e167402d801f03b6109c2b0806f071e01ac5968b29160a46cc389846700723a5c8a285ed136a257448f8f931b2e15c2035c1db00de0e3c2b0809707f60d64082808113a201ac4944097a36605e2037c05b0ac2011c00f87bf00de3f32042c0bb069501be01c801f0fa5016e0378561003e001c023803900b618642ce880107e9) (ReplayFast.packedGroup 6 0x127c655808303e2096414cce432096031a09cc045166647840808a9908261f843ef8c1f053204e459e4299808a2ccc0e9803916760e1c4f787a11efa243c4d389a907b2255424f8439057e0966258813f9eb23aba09cc0451666074c01c8b3b070e0c3c3df87a1134e26a464d8955093e10e421a82bf0a0a0a6444c88cb12220f840328181030a19bc3b98e150a7104062098af5061e00e459d8045166604ac09c8ae1263604043df83e7027e0dd455991af23c2096209fc03916760dbc2098045166627bc58b8b61133a26a45c1849f23c2342468587df183e05541288d4b0bf219842fa8457027d0946104883f010a03a40c09222810b02fc0424209908e07c483f82c9069d05563cb855104a1040601c8b3b02722b841b7931b061e011459989ef167a055458b92f516c22dec487810101d640d41cf87c707b2342460f833482ab04e498d8599041104e62098af500722cec1c6813915660e140aa80f902f22cf41ae82bb01f611f41df8e1f0af90d7601c8b3b02f22cf41c6841315ea055407c84db0d1a04e45598385008a2ccc4f78b1725ea380c5bd87a101d62c944cf89a71352262c62d8955093e0fec8b08f9d1bda1f8419ac78109621d043ff415588262bd43da8139156600e459d8b35235e267c62d8ca1071a104c57a8b3d23aa23fa09cc12b061e00e459d804516660cd410e8b3502f22cf40aa87a1133e26944ce8c5b175e34048f0839f0ac216bc09c87e107f6262c1ae8b24873f2cf4022839e866b0e342098af5066a26d464b841d167a0f9c98e4335a20210bc19a439fa5ea0e7c3e3442f88262bd402283bf07ce2cf497a87c6877b047c0588591044a460a147c401077a10bc64580d3051e40ea209c40108261ad459e4041983e0c0c020800b04a1114e2008f711bc9104e2008039167601145998155078e3df43f043c3909208321d1c7930d2634721cfc12b00722cec0228b1713de055465187a107b20f6c4cf8c2718b61f0c38e813b10860e7c2b5922d0ae50e7e095815500722cec0228b330f42267c62d87c307b227bc1ed871d0276210c0638c270f7e119c2308b07073e002c07485a30b1d0e7e62d87c30e3a0b548b784b71a950dd607d92a086970a7c4cf8ca9133a3cfc06388a50cf607fc16a898e868f0c041154331866218e41064331933e316c05787dc85e71aec360868509310b4e1ee871b0a590b2e3a684bc858b14cc83542b3882632fa123c5fb0e1e2d9a104c0450411068e4ad878e825b07d4185822a80e326945d781a2808b091c0aa80390cba2cec0968b37008a15fc3cf89a5175e1a0c3ba8f4d173622ac20584c0808b04b459b8247008a27bc5928071133e267462d87e50f061e041ec90a0825b091c0aa80391676358c01c8b3b048e05543cf87b91352127c123804522c205542b08af51fba0f1c096424782f22cf2096c4350f8a10cc3e3917305960ef2022cb1706ea0112090c3e308fa0cc4356404582421d2c1a589a50fba2ebc3ef81210e9604b42298b070816102458b80450cba26246898f2d0a5614c41db84c111d2124c73a846f209e0d1a096c039167604843cf89a5175e3054205874108a62c1c0968b170566068e3a58c8109262fa4360868711f1048659c8b17008a2cd40968ae102422acc4488acb058a2bd43da8b3d08a62c1c32e89ef03462a642cc8b2500e21e0c4d28c971a2611e4204820b9fd2080624981f1228612ba0d1cb39008a2cd40968ae102422acc4488acb00722cec1628af50f6a2cf41eb8453160e19744f787a11ad23b544cf89a5135212142778ca91a26127c204840b03461084133860303e2469c14f89410a160ca44758137826e3b320d1c3d700c607344ea8ebf057a0bfc44d88770415048601c8b3b08a62c1c58b85ab15321e944cf89a718b6326c0bc8b3d02420f6c17987c682f31ed4416412180722cec2298b070f3e2694689899f18b604b457081211596011458b865d13de05e43e387c3077e0f6415d8a990096068c09d806911d6245c4e68ecc834713a4276809c82f300e459d8453160e1e7c4cf8c5b025a2b8458b865d13de05e43e283bf07b2220c15d84e709d6027454c41798f3e26a424f89a518d21f04277848504ce180c20591a705ce0a7c0bc412180722cec2298b070cba27bc162879f15ea267c4d289a9192e1ed462d8c69093e2cf46a48b7308f213bc204840b0242099c3018201234e0b9c0bcc945148a21c40ea412187ae00e459d879f1352127c4d28baf133e32a44f7822103062f7c19484df0f2a0c0412385e90d7d01160bc804515ea1a340904179808a0b4c57a404588a62c1c01c8b3b162e19744f782c506ea1e7c4cf89a5135232844c4849f02f201141df83c707862cf41cf81a310ea031c23283a316721b7429886970d3a1df48d043a39b661ec437f8a2d166d0e7e3c182b38b262c920d1cd1908e23bb2022c4010f3e307c6f28d191352127c4cf88c3194210d421981a3077a0afc0f887d711c62394434889903aa01141cf80c7056645cc14791eb0d310e7e15f879f134a344c4cf8c5b00ce11941778d810c121dcc3b88eb50c0a13c424584ce808b1e7c60f89a51a2631a4176804482f32c5c1ba8401078a10d40e68346825b04b401c8b3b06de2c5c32e839f167a1ed42d58178873f00e459d8b1706de2ce41cf84630696267c62d8407206a))))) (q (q (q (ReplayFast.packedGroup 6 0x184401c45358c1e00e2149c60d0071051632b803882831c0c3a385350eee261441888590fba18ec631898711fa33548ce81450526050432a442187ce1082014c0290a8104c600781308acf2f543a743738f7e34aa157c373055d0dc62a6837088bf3ae422f45538bda4d0a0edc1db07c1149e2e3852685231904148403d807a0e4a2a3c3790db514e61bd87168a6349241c9415182a21072099c54d02650e261c48d2486a300ac1a8407f8d8e01fa297c38d1499000600087f68a5b00bc31b4519805a173a288c79d07250d9e01683668a1f33bc20e427584ea0e7a0f2c29f03c913fe398907c89eb346c20e44f199ee1072275d1fb082d1386606841c836f06dc90144df86f60e1c26f8a8c83931e74249899d1a023e5480e875f0ec2072226fc4df15861384200803918f222d4564859f1599137e3dc84de89c31edc26fcad1070e2a342618d9309be2b2427085b5158a2df462344e19592367456644df823e1e744d28baf19e230721c8cad706f60e4a1adc11f07220d6a26ccb9b082d0b461cf843720be0e3a09cc2d106bd001e0038138899f001c80a4317800e0c5a261c00716b912f600392348973001c43043af800e0eba021c007008500ce00380328197001c06544b7800e415a252c0071881125e0038bcc891f001c8ca448b800e464a242c0072451106600384188907001c4fe4481800e3e02237c0072661015e00380568333001c0cc4465800e4a62231c007207d115e00385de874b001c1d24445800e2af221bc007168910760038a02882f001c5a943f3800e2baa1cfc00716ad0e6600387f28727001c5ad438f800e2c421bec0070b850d160038b2e866f001c59042e3800e2b52156c0071545092600386e08407001c5a641fb800e1b7a0edce7315f106860038b45034218bc0ab41cfa3c22ec40f841cb8a9617dc3e38e0d136a26bc0e981cb123e341c5f1856d0b0e405c6848bb10ac906866f287b907c1054601789e70c2e27aa05dc3db017504562be85af090103ce0ac80c681a3001c8ff912715d501e60038078811b3c443cf899f10621bd455c8b4914aa2b4203ac00716b62d4c8dc8b4c80bb001c5ad8b31248a2e02023c56b0ada038c31b403f800e280c57f8b5302ba05641cf401195862c046b483e0800f0454003859701a1001e08a80f3007e0234008859700ba011c0038074822b0544079803f068a4b72068c0d1008e045401c4169980e055e3db803882a300fc04680d102971edc45a8038822b18bc27a40738dea01cc37940d181e603442cb8b19000e045402e40d181e6034209ac7b30071045601f8f53011904360ad83b481e716742d48203000e2c5401f808d08020fca059c5e7012d020631f8096807f02cc04085a9068a00fc68480f2820b0e6413f40cd8f721ed494840b38f7202cc008805d000e00fc93440b38f7200fc8ad80f2812f1eec01c40818b3a1ed402e8597000e1ee41244045958a4794553403f8f7605a40408045007e0e9c3dc85b10b2e0d1405a80390ac21f743f08eab07f6179c3e18097136a26e408280b2812f0d1405a8c6d06b20e4c06e89b5135e26e445689550fba025c75540818f72011401f808100721e145a18dcf0b2e2c9a040c045007200fc2d6808116822c242cb834522562c9a040c0390c5e179c022803f019a22442cb841707ae38345f7842b0101033601f8597007e1b142d8810d071e054405280cd066e0f94493410d807218bc01f85b1055a020420b40b39a0e25544e89318812f237415685e71fea179c1eb83e705c6025c55b8b291692155405940978bce08140ff8ab91516073c04b40dd9d421f141eb8acc808b16a401fc7b90f6a011c01f859d026900fe023803f0f6a04d402e8007162a25cc06e8045158d03760238039007e1ed402e8e97000e25cc09a80dd162a2c7402380390f6a01742f9803f000e2abc4f385b30b6e2c0c54a804b06fa043433b8c7913a206844948c5b122a2dca086c047007201742f985f1007e001c55789e70212043448a8b73136a26bc4568d0717c6421421b811481bb001c58a8b1d155e279c2d985b716062a541c18045158e20846a489b5135e341c46e8be3210a161c17181fb0fed01162db85b316062c741c78045256e041406e413580ba001c6a18b1c816735241bb89af0fba23743ad80b30bae1754171811502ae131c0fd8240807f1ed402e8007029604d458c804725ea00fc58d89e700720e4c1d389ad083a076c71e87c7227e0f6c069842fa10204520edc9b51372341c4aa87e10cd20fec0e98359152a04144e881da883b0f5c3ee8e0d0ebe0744059842b0fc104d63f78e67026a2b1a0a5c05d000e4bec01fc05d000e00fc02389ad083900fe770805d000e16cc3f7803f02962b1a20ec05d000e3a4c3ee441385fa056c450921887cf00ac016832887c3023457f439f898e130c41341c186f645e20bcc2f5056904061028a5503820c840c086dc808b0d6c6bf80a4807300e41cf8b36807304045658179167a00e459d8045166627bc198c3d706f635a43d08ed50bfa17ec64b871108f2034c8f0840906610e7e209895286bb0d341808444869f13b42ae433594820b2611b81e7001e361a09cc245074a494a08cc3d51aea45a408c4101808a2ccc0808a9903a600e459d838713de478409c840902f22cf43d0899f134e26a464b8c5b12aa) (q (ReplayFast.packedGroup 6 0x1fb43ec85bd00f600543b5810d00260fb42a1878d0f0e0bdc1358263186e06f41ab410d8dfe178424287ed00ee1f6403d876b029e0e3c26784170d060b8c08687b50b260f8409a85c90689053e2a2878d0f0e0aac36a82f6821b16f42f0848500f6005426786ff00ee1fb420b82030e1a1c2c3ec838f0916053c086816b0f6a39e20b5c2ab077e0fa403e816b02f2075c0ca82ad04be09848a3410d8dfe178424280770fda1f64101838f05c601ec3b584cf082e0efc386870b0d061e342a183e907c205ac17e82ad0b3e0d140658c5080f716f42f08485099e1bfc03b87ed0fb2080c20b810d00f6122c0a7829104761fb4009838b0a8648441ab429184761bfc03d838f0fda1f641df870d0e161ed40bcc2e3066e1a0c1f082fd02d60ab41ad917f068905ae17183e105fa100419b841d1a8e22b43068134829f1fb4101844503f602a41f4801307c2308c171407b813e1fb43ec85452422053c3c682dd00f5053e3f685452422027c3ec82cf00f701ec09a859b0b1504362f085930bc2121409a84cf082e1a0c1a285550c7e169c24340b785c60bf420b841d040612dc385870d1142183203dc6792406053c05b40778bc204342a0861b066e1534500841700ee140c267868300f618fc32283450b360e3c3da83e1080205ac1df83ed05c60bf477b88a112ce231435c8de1076212340ae858282d71bfc2f085bd00ee043420b86830a82178c500861b066e133c03d863f068a1fb42cd87b507c20e3c322854d051a1efc3b6841d02d6080c0bc84450b3e0ab41c1804b06e216e427484ed125612d20b5c38f066e140c20e84671cbe15ac0b581f912360bf41858bd505c61ae435d931d091a030c22241c38c5201ea086c5e1082e16f403b84cf0219066e31f908c81f30e3407c410d894a04340c7c34502e3279404b410d821a12942cd838f012e140c20e83930e221c3c19b81530f923d341fd840903e2217448f841d02663a9c15680e713160b8a0a9c9b50b9d04ce2a68683123e25a4450845103d22902086c2930b26147a03bc0770c521362079ca1d0a2901de29a807701e604341a283370bc6105c1c986050a96107431f813307b621745d887a6826718fc4f287c70b6e26ba086c68d066e0d142a585e30eda178420b841d0f7e1504500861f0f6a0a341f0863f0802043417183c105fa0ee40a981330dd624ec46483b0821b0cdc1a2854b082e087c4fc84cf0c2503ce29a833700ee0d142a585e30bc2105c20e8485040612dc2a0870b0e1a18fc0a987b507c2100417e830b06121f9c373875d0eb616a449b893b123e23240b883b5021a03ca0b8c54b078a1c5409d852d041a210c2b8829101d1054e45089370baa1b9403dc5ad0fcd01de29a85bd0bc21bfc03b8485099e28043f684b700f60284338859b0f0e1e3417a81fa80f70cdc2a0854d0406178c00a859b071e0a9472f81f903c601ec2458df880f7080c1c78a0105e20adc30e85410fda0cfc8c388070ce248443c6879105b207ec15a8245193a0efc1f488f905c60f84205841280ef14d42de85e10dfe01dc03d8015024a28043f6876b084e05c41548ced0d5901ee2f087ed0f6a0f842008a01051a0cdc2a0854d0f7e1a342f1876d0dfe0adc17884cf0ce2166c2cf8791071e0ab43f386c90c86191422281e112fe1c9c27484ed123a15aa03bc5bd0a6a0cdc2f185e1082e1bfc1c980770a0201ec00a82b7099e129420c819b023e0ab40c7835702a60b6433986710545054e1b0870f0e2210740a9859b071e070c171838b088a012c1b887f083870ff402d41538a9a259c404864302a5066e1af818f85ba0b3c33981718ce21e3203dc5e10dfe16f429a80770a020e4c2f18417013e049403d858709fa0e4c20b84cf094a10641af8359044a05c42ba87c682e3015c1c5823f0d5901ee0cd841d02e2075c0c7885d038610641f084711a3101de03d80770b0e181229ac5e10526164c267851f93ca0d12280c5350af201f225dc4bb0a3e1402291c53f0a461e1a309c6c70d06121e718838e877315342dc85ef02b2121c462893707721bb42ed44878a9a3e24450868b0dd61ba424386fc8c1b231430646119e9a105a307c68319bd18361d983b102b60564373827b018e1f9c32181f08b7b16f420b46098b26065c1a245e18c121812207c40f03c200cc48685e084631a0c5208e9f251a08c4164410585860412304c4371996105a302c4171e9a10042fcc09707c117ae5cd85df8c5e025a2ecc5f7096237022e7c4b31e99171e3da84a48b5b10042d645c388de1f7a2dec46f1e9916e6034897f0e4d16de46e8a348b670834471867d1776361c2238c1c8b0709ec13e8032828b160c0a280148b63367420b45ad8f6a0f822d4c75b0eba1b942ec815b02b22012086c6e7021a11c22d2caa103a62d0a145c4170e060e7a10dcb31072632cc591419f8d06067c3ac42158d061d5c60241798d920bd410a87890516086c0bc428b85b20a2a2d0c3d901a516768a9879c8b2f15348a691e886d72d7c1f9836b0889024e3ce899f184e14248c08093098116463bc84e90ef50b6e05882db131506ae32481ab1d09002e35f841b11f2002c2b240bb8bfa02ea089c4930225163e2a6932a8523071c14840038e06000a2c5c5c70cb5161e2e386248073185401c45838cb200e22c0c64d007115e630980388a83) (ReplayFast.packedGroup 6 0x32842a68f130eaa29043ba8f4d1a3207a43d392d50ca22a4447c8911095201ca0dec54d0bde3a2a039c467004d010e3d881eb07e60a4c19b841d002e005420b81bd0e661ed40ee83e1008604d42a684cf0d06183c10f84b91142111432288a912ea312c0398f7f05c506f60f5841705260cdc25b87b5008606f41a281350a9a075a0dec04307c20fcc2a58873037a16d415641eb8f6207aa119cb830366307c3e4877523ae0d240fa82330d6e1acc16f856683d71ed497885d1002e0dac0ee873304c204d43da857f052609f40f5879e884f1d1421392bc83d7267c0f58ca90d9206cc354864f1e82364a13ec01706d6077413081350f6a15fc149893f0f3e07ae978899f133a09f45c187950f9206cc60f91d7069245d4327888d008207ac0fa90db020e1a24115436b8f6a4bc42e8836f1e221ed414981350f3e09f6978899f0a4a06cc2a693010c9d09863d8826083bb130c49f836a802f09f42cd8016829b1e7c3ee899f134a190c3228991175e0bfc520877511f1005e13e814d234a1ed400b87b103ba10e41bd92c123b110e60c583851dbd005e00b839f0f6a0cee66e83e0838b267c3f08d191952230c0e240178f621ed400b87b5067610e466e8af288731ed414984290676152c3d0899f134a26744188989175e1f943c18741041a223c47192c12556346480486831fc639d435d87071b0e07a413f4429963e3374578441983ea0bc47f1441386f2167c15643fd8f9242043a088f88773167c0ec435986b21c8a1d4c1d5234d0d2e21c91ed086903fe2c880fe858319ec4c089e50a961d0464081f103ea0b044b389851cea0bc44c7891b11523cfc1dc42c1841a238c0fa867b0a96328487f88e106ba0bc423088670d2e138c266426f8f4226945d78e75133a26044c4899f1952309c2a587e50e8208340fa82f11e263cfc343858d04821bc47f884ef069508de0f4823682031e7c4cf8ca9194207c408088f917ae0b04137414d8f6209f42cd87b504fa4b0425292c1029a0ea41fe8b4887534b0424d92c1029a128432e870107524aac21480b687ff118441443fda5aa43121d4c7490f3e1f746c09121133e14242728537106224445288017120a0ea2154c6ab055109f63d8827c87db328461388e1079e2f4a1f4c2f11ad50b9617286dd0ef10ee636e858c81ff03fc3bd43b5870e0ec62cf8a9c86e319743eb435b8bde05ec6a543598a9a11a485d42b78b3e2a5213ec7b504fa4024955427d84fa1ed419d8749094a3a7414982b6868f085426042b78e9247d43ee87410f3a43140d789a5175e1d24639857f0cba1a0c40382b7098109f63da833b04fa431219dc28d25550ade3ce899f184e2f845e286430a9a43140d78749134a26243828baf0e0e1d043d380c724e238244c885ef03d223e42518f2c85532f148628749183606bc15442938f6a04d415b829285e30bfc1a342dda0da2c9a0adc15b07fd0b660ff8bb885830f5436e425784ae2c2215bc5930f6a1ec409a82b5a5ba18fc96241d9870e0762154c105178d0a8e2008af6852f078c28c42938f62098a148c99f134e26a44618c9b093e289421984350fc21f7c60f89dd057e13040e981d1051e2a42146c40115f909f6200849684f727943ee862f164d09ae3da8263026909a64198b2884cb1e5c2ed4263a5ba18bc4e04017802e2cac5968d2915e5005e31f8c791bca402400b8afc84c31ed49788135036631e478a41dd83ba0f8212fc59304bb31e41a2425b870e2a4a11dc385156a2ac478d8aaa83f71e1c3c6826903f508d697887e1097a0dbc248421f87e637fc1f041d78b3606f201fc5410eaa00fc3da83e10fc618fc0e1c59b068900fe3aa86830a82186c19b854d14020a3437180150386228446289750de6467426387b507c210043f1827d0c8a00fa0e1ca010e761ed41c787550a82186c19b854d1402178c371801507c21f8c17e863f05c60d141f6859f1a72080c10f86ad09aa0cea0dec38f04061d5437180150d06314486b83450b26122a0dbc18d128500fe1f08417002a1bd413d86f3083a01cc262803f078a427c019416f802a105c2678b9b0d0649c460e88ab0de6467431d82c1088e05ba0dac5ed1271063e0ab84ce82f3055c20b416b8aee025a0a7ce9f029e1a14115414f9d3e1aec35c82350bd1051e3dc8ac282671a5c34e8681053a1462092c5ed012d04368828ecb0f1d02de3a5850c81470d141c08a9681433cb411b409f8802184200ac01505160e4c96085c6802b178404f8593002a0cda03bc4b30fbd005620b85bd00ee005437f85e10026027c26780a1014502a62898c1c814734642fc40a187261c3c388841d014242040a940a18b3e0ab420e859b02660e3a04fc4cf1a32063c1f0407b989615143639065226d004e3da83e1099e04d4200807b0fda04d420b86830fb21ed426781c301460cdc2a683e1077e167c156809f0cf2150c00982e305fa152204fc7ed0cea480c0db809f0142049479d878d04ca48da051c7b507c210042c9807b97d60d1200ac6ff0bc216f403b8485002a01ec3f687d9077e1ed409a83e1080202dc2a68555066e164c1a2407b8a7e028c3f687d90f6a004c1f6926b00f602a417b81fb09761e3203dc53f01460e2c1ab8359021a147428d825d00f504361c5853f04c6096c291807b852e19e40a381b4802b1bfc03b84850bc2))) (q (q (ReplayFast.packedGroup 6 0x80c1c9832506d31c7c1a8c3dd040e444a192c007040619ec1c982e30f2e006c4b388ab06020bfc20e832508c211a4296835109a218047b94325800e0b8c17e83e10f7201e217cc1b10c02353216cc3df0c02039c87d4213983a29047a682c70699006e6508c2718b61aac47091050362006a0ecc069018e245c109853b08b61234255404d8f3a26945d789ed1156267c62d91051a26124c04e85570ab233243cb81ab0f1e07c425780c3037620741c0804c8003000458d8ac7000e2c8c4f3865d0f3a267c04586211d222bc2084c5570ab204220ddc3df1ef6317a084c069018e23bc109846b05b102763ce89a5175e26744f688ab133e316c8828d0119523c4c87f899305f60c041a6878f0b120be42b2820506fe2752013c5ed02a20db2000c027013a06ec00083b1000e2d3c3ce899f01162be461380e50b1e025a000c007169e2c2c3ce899d1a0226945d7899f1952316c6138c9713ee2ca42a584931fd2264c7098f01000204241bd883d09a1042620d832480031e744cf8c270a96384c4ce8d010d46124c4d28baf1952316c4078381261a042422c82130002031c41e841a8377027401381d91652168c0038b4f0f3a267c0458af9184e06ec54e41d9800e12845a789f70a961e74407899f184e316c65481d90d0a1a1c1bd87bd107a01a41a888ef08da15ba0ecc54b0f3a267468089931fd227dc0ec8775064b152c789830105fe0da43ce899f06ba159471641d9800e2d3c3ce899f01162be461381bb81ca3a9c04b409d804e02740dd879d0cf60c944cf89a51942344c25681d918b606c46138ca10d5643fc1c087fd0b3e2a4a0ddc0070cba1db45038b13264e19ec3ce8d21133e269410281ff040e328461383ed1a261e5c3fe82d500ca207448881bb238a06148c2804c864b0c9433d879d101e267c4d28ca1184e344c25681d921fe152c3fe8b04864b001c1aa8b13264e19ec1f6899f0a2107f6882867b1fa622ac26840a38f46267c35581d8813b16d404e4073800e19ec5038abf259e01ca04ec0270b360274407879d133e26944ce8ca118b62ebc68084ad220a07f4051854b1fd2264c3c741fd8f3a267c355867b03b31e744cf8c5b220a3284407883b018e0b5478983010a5a369c5dc409d800e281c552835516620e0433d87a316c6267c4d2899d184e2ebc680929b251a219423082f10eea07d2013c0070eda2b5c4eb8acf079e0fe43ce83f3133e009c09586c302ad009e5628dd50f3a26945d78807159e34840ec800715ae2b143ce89a5175e27b44d4849f133e316c23386bd0e3a0a7c4eb876d004e0914259916101a61e3c44d89dd0695009e0038a8d15ae2b143ce89a719362694689899f184e119c4eb865d154e0c940fe809d004e1144488858103e2277425343f9959e166c1e7436d86da1e7214bcbb910d60a7c14b43f3800e2b3c56b879d134a2ebc4f6899f1fa6316c6ea89d7016a364c43d872b0f8a1f7c3ee86ef0c020a7419343cf800e2b5c4eb8ac905be1e747f4899f134a26746138c5b175e340411189930f1e1c7c3a1872a87471e844ce8d0113260caa1b6c6c3133d0dae140879c847f0b6c11f80b08027267c65087010ed2004a196caf915e2356c5774325951a2a9c6d48ac485bf2b1c2a58ac8856b153476942a983ea30b41b688e085270d441d18324850b34e41c742818bca18bc2a6899f134e03ac61388df12aa05cc2b585d51762420422084ca822f213408b426b819e19ec3d089a5175e267c65088ab0d5609ac0fa828505e2081c427427d83e220fc3d0899f184e3284270867b0502031c25491bb245909e60e883c5086909ae33d87a1133e318c3558f13063e0832003c7b1000d098609881fd1a41087e8e087d682e717d40b94007800e09aa0e7c5e50c5e313c21787c91916073c4a7899f1c5219a20e7c54d184e073a0f5cb1916ca2b720a2c3bd05b605120eec5510a9e26945d7899f1942031c19688f105aa2f4c09841cf91be15b413c8fe0829b478447083f9018a19b40e98564826b0fe433640cf880a3a3a043c5f50a6610b203dc751039d00ae017802b005a43544eb40438a1e275a01fcc7513d5005e6508ca90a72309c3a091e118c21aac1068285063e3a3a009c9a51312267c41882a8800f1ec40038417002e00fc00a8293066e107402187b507c2133c09a87e30c7e0d142cd838f00f6080c399801280f715343418ba908ce34e434b830b0bde021c4ac4073909e14f2003c7b1000d011e17e83c11f3635ca00dc3010a5a0f3c34d4007802e1fb40238733026a010c3da829300e6006c15a854d0f3a267c4d289a9184e32a44618baf093e2f8496e8007080234646c9842706f60bf477b8de123c617340674007867e2bec561864f1e9a29041bd83fb044a05341af811f000d006e0398017008e1ed439987ed127e04d403d854d0f3a267c4d289a9184e31a45d7849f17c24b743e482b50c86167c197801b080234642139329021e1d543ba8a9f041a012c38a920f0c59075e90780d280371f2457d864f15562bbc5488991183a1dd484d85e9017e006a039c7b505264b0a023c7b5026a010c00b829325860ad43b6854d1e220cfc3ce8f13133e26a46508c27093e12b496e87c90c86167c0398b4920122bec54f84eb09520304184830b0eea011c2f7913a80e719742cd879d0f9226945d78d13133e) (ReplayFast.packedGroup 6 0x325c1f7840b09f506de38e85fb16cd05ee00388ab03ea2ff40f0890d16aa414402ecccb0669013633d88e121fe0c040038a07166201744c9834c802f001c000804d002e3d0c00385610cba1e7c4cf8ca1095a188404591b70686188a00bc04d002e1e7c4cf8ca1095a1db4122812f8f3e26945d789ed133e3f4c33d8ca118b604244d4849f025e2774205903504220d2a097c67b115627b41f7809107b6227441c8c5e82131c7c3e2829d0d31039e3cf89a5175e267c04e83d114d1027662d895b0cf622ac7e9878f04e62e42026c0070cf62b5c00b82450cba00043cf89a5175e27b4026879f134a2ebc4cf8157000e1b8c33d88ab13da230c6548ad70f92024444a87b9008d0236003867b140e0bfc0ff812f03820c845e8869b03020d3a026c0070f3e26945d7899f140e41445aa816d0fba1f7c0d7836511c60d0445581f517fa20c44f2823106b9005e0038017011a039c3cf899f009a022c3dc91b6809b1e7c4cf8ca1095a26a424f89a5175e00042c98fd30cf622ac4f6876d18b6441432e856102f608142d58ed107de01342a38a96809b19ec0268109013905ee62d910515621e0c6a4878f03e20e6c11040e7811a039c0a3416180d6031c07fc3db14d1039e00b8dd50f3e26945d788ab13da2a9c4cf8ca11ed626a424f89d7074e12742008585206a1a42065c7970616264c1a681e1041a3aec4868241099a1132046c0170cba00042b0808d016a3c443cf8a55133e274c3108ab8811b02d45688aa71b261e7c91287dd011a267c11682291942316c418886b13361f145e187df07561d4a00bc0070cf64b3c55f8ad7140e197400085610f3e14c44cf89a5194232a45d78c0313da22ac00b80cb16b23c5c6668c1518fa31c43ee843f035e14f408040cb800e1b8c55f92cf180613b456b876d07e2001c50380cb1eca157200bc0071942300c276867b115627b4503905102da2d543ee87df21363bcc38081af06ba005c26040cb879641c2023c00716024b4c02340a38e3217c45b340438f42010c64b84fa811f2b8c203847880cf001c5038b0125a60bf41e08d191bca307c0b08ce50b0a10d415f850511320bbc031806723c63ffc14740498f92012200bc0070f3e1f244d4849f133e237c6548ca1140e005c04783d51c663734190869b017e05d40bd879705fe099421a85d7088210243218828811f001c3e48a070aba031c024c4710e5e1e9a00bc007140e005c015c183030a0ca200bc1b70c15004e0c286991bba0a741334001800e0004232800700024bec00380010026005c5a79231167e2b3c5a5879d05a6203c4cf8c5b14ea001c5a589a712aa2d3c4cf8c5b0f8627dc06982cb11e626945d78989216a03ac60a8c6100920b1c7df905f05e5005e0008013002e137c015808e802f001c0008013011e14444cf84df000e2d1c5ac8a07002d0286121899e811f001c56b8acd1ba22b4a009c0070002004c5638b1b1646487c58f4013800e000400989f7169e2b3c5a5926d06f6317c3cf85ff0c02267c4d28c9718b626245d784790f9a1a7c3ba801f00e712cc06988ab0a1616fc43e86870141004e000865d000e3d0c1bd879f133e269464b8ca1175e12b40098c5b03f9004e0038f4306f61e7c4cf8ca1095a26945d786ab1e2e2d6468c87dd244a1f7c009867b0eea22ac203840b0582130408083fd048a01ca00dc08f1f7e03fa000c0070036000421b839305c60cdc2fb8d49136a247c7c382ad0342105c00a82031e3a36741c785a3068901660038437072612f40e5834480571e844cf8c271952316c8828059194200ac05140598f2a016200dc4df000e006c591800116322c6c56389e70f42267c64b8c5b220a38f476580d323c213ec20484b119ce083200dc0070002032c00d8b4f24622cfc81287a115f2089c4cf401b80021e844cf8ca918b6309c065801b000e1e844cf8ca9184e281c5a3877523c209aa00dd10500364c4c02c80a280371e844cf87950f2e006a02cc7930d0219fc02c82928197001c56b89d7159a2b3c5bd85f70f4203ac38f899f134a269c62d8baf12aa1f1c7ce83db0f1d000600082030cf60cdc17181c3071e122c07380cb1e32152c20983448197001c33d8393083a19743b681d90aa2153c06582d903fe08ac17c820705aa17fc09d42f987be180449142d99eba2f4a065c0070eda197420e839303b2039406582ac83b319ec1f682a505b2263c86b90ed11f6259c2ff89590e3e037c4038bd303fe0762073c67b066e039c3cb8313062a30ca073c0070cf60cdc3cb83ed12ce201c47d8393083a1db407388170ade1c7c38e891f09a1039e003830105fe1e5c33d83370726107432e80e706360c6472f8f3d0bfe26d488281d88387000419b82e304060c9417c83110a96070a18ec37905590c460038393066e19ec4c788a9135e2564171831121da015c34a87c48623001c33d8393063a1a6c2b48d4885f3001c188831506260c0417f87970cf60cdc1c98c3305f214b438f901907910be60038797062a0be41c9432580020cdc101832506d10b562a882d50a5a031c2b98c2f10750da600382e307260da400383930cf60ec4171837f083a015c1c085510a9e04ec11586ab03fe259c19088ab115a13421d8c5ff119d0e0633d88e1131e22844b38959135e11e4455883b09650dfe1ef860101ce473a192c00705c6)) (q (ReplayFast.packedGroup 6 0x3d41d3814d839e025a076cc63184e0434160831301da342c830908d0fba05cc358814c82d31e844d38955133e316c61380630d1a1db42fb8b7b18ca03ac3e38f9d054220448b087750f0207c43ff883f09da3d642b5857303a648b207ac7a11352127c4cf8ca918b62b1c0e089e7062e2dcc7658c6307ae0cc43ba91e10bf607c43ff883f01060a7c0e987ca815f02bc12281690f42267c62d807d04c603d406a4169848a1b8c3d0899f18b601f406a828101eb4a1403340d58382022c57840b3984e17b46af86c2815f2b340a780ad15ed00de01b800985c610dc004808f87c205ac21b405d8f7216c201bc037000a01740478acd029e27cc55a91af192e1dd404b805b0561023e01b800500ba1e7c3dc808f0bd60842047c097133e316c31785e70fba113c6c9888d01d602ba02ec065093a277c57b8aab235e317c4cf89a50bfa179c4d88baf0eea1fc40ab8afa808f1ee406a4037808e1e844cf8c5b006e2b34564807d082a0eb201bc0470f42267468082450eda0174047814f0672043406a80370f72019a047c05d008e1e844d4849f134a2ebc4cf8ca918b6325c04580f50166143c04787b917de0cc499240b3848a0cfc3dc819f0166352207ac49d15ee05a493b405d808e1e844cf80630d9211ec82c805d01ab0b04172405d98b625ec5b94047808e2b343ce899f134a316c4188baf18c61dd48f0809103c22204486807d01aa318c122833f0f722b446c9868300b901f656681cb158612742298f0a808f01f40a7879d133e269465488c310622ebc631877523c2024444a804701aa091419f87b904221a0c0bd407d80fa010e02180d513e6324404740d58f72177c0934043a5e2010a03ec06303fa16543d089a9093e26945d7899f1952316c056833f048a01e43dc819f040a11f423b81ff0d92398c39b812305ea01f407a80d4833f3aac7908b4116121f7c93881af042a0f5c0cf844a840b1b243d0899f18b61a9c0ffc6ff043501e64ef8af7066235a457d85e702ad01d67a681570421018e00b8283002e080c17181d1083a015c3b6820507c21ee400b81d100ae018c32e82e3040610740008561002a105c267807906a2444c3108bc100ea07fc4698967033e0d52102c2fd0116100446987e122e21f7c26e85850a0a0afc1028207073500260e8808b08023794469905300110d563a98b9a82d71ee4267816a84373a8404b4063802e080c0318000800f001c10d434f800e0e421a6c007236d01e6003807880eb001c03a4011800e00421a5c007247d0d260038526862f001c18b4343800e0eba1a0c00706810ce60038c4882db001c0b6403d800e00f219ac00721f10cce00391c8864b001c7e14321800e1a9218dc00724150c66003858e862b001c9934313800e0d52188c007216d0be60038fcc85e7001c99c42ef800e1702166c00705990b96003923885b3001c91d42d5800e3c5a169c00725f50a9e00382a68597001c2e242c1800e491215ec00726110a7600392788527001c8284283800e1192139c00725d509ae003929e8207001c0814265800e118a120c0070a4108c600391f6845b001c84c422b800e4b4a114c007252503b600380ec844f001c5034211800e2d520fec007073107660038aec83a3001c1c941cb800e2b5a0e1c007154907060038b2282eb001c5ac414f800e2d1a08ec007162504360038b308203001c1fb40e1800e2d3a06cc007157d01960038b0080c7001c21b82e30726018c00a8417099e15dc2fc867b05fa022c1e68b771cb6259c88988ab148227b476081ff11f1018e21b85610dc61ee4003867b05c60e4c20e83e105fa022c1e68967115627b476081f501220834421889500c601943e2848f222626d44d78bfb114223042bd8175250101961e682fd0e3e019476585fd135e473c2ad88c102ea1172031c00707260b8c1f083cd083a018c03287c5091e444c4da80d9040e257422f40658e3e0ce2031c3cd05fa17f407091ce8057316c6a48b7309de022c46f8ca9133a26a464b8d01093e13ec7f487830eea08340f888e311ca241c434872100c6469c14f860303aa141c1414017800e00ac00b8b4f00ca3c3c7888b49016a02ae3cf87dd16ce267c2e58e0e80cb001c00b8b4f159e1e7c032899e811b02ac0a787db0691019604587b915f100ae0038017169e1e7c567899f0116025c57c4017800e00ac00b879f133e328425689a9093e26945d789891e860a9c000867b115627b48f081f103ea2ff40328f1716b21f747bb87df0d760b94922840702020f542cc823713564722032cc5b021900ae00b80010f3e267c65084ad000e1e7c4d28baf133e316c650867b00562b5c566810923c2013619983ee8057001c3cf899d134a2ebc4f6867b115634044cf8ca919421db40158b4723c20834032811d166201346ce85570ab2023412040658f3e26945d789ed0cf622ac8f081f11132083448381f51352127c4cf8ca91942018c03283d503a20af41028e0118060c8439182f1087e307208ec79f134a2ebc4f6867b1156478410688411352127c4cf8ca9194215840e083d3040e466c08e8d9b0602422c8d341c18f3e26945d789ed0cf622ac8f0820d133e32840698ddd2376001c2cc8aa4808f001c9698f4d008d00ae3b681c10f3e267c65483df18be04bc102802a83831e7c4cf8c5b0cf6328408489a5175e) (ReplayFast.packedGroup 6 0x2ebc4cf8c5b039e1f7c3ee83fb0c523f3c1af41cf800e073a0b2cab502ca2aba0fcc12b067e001c12281f900e212842d7834b0037001c93d800703fe006c6b490670759006e26f801b163108561d68e031d59081e0038b4323ba2c7a0ffc00703fe2cb2038c007026e49ec09481ff040a137c3d081ab0e8201c2102cc85161107fe26f87a1133e316c8538b2713d63b2c3a091e102b904a60039241161e04a459641f989be001c3cf899f18b616648c783fb0fbe0b547b48fd7039f477475641c98f720a2a0e2c3ad068900a601482e901a506c62088b9083373a843e185ed163105ae8538ecb02bb318410690b101a505368f780a31009044e3dc82108167373c04b405da14e29d40d880d2803b192420887e08037001c3d0899f184e00fc62d81b1134a26247b48b2716864ccc853801b0745001e003811305c60c7400e8113068a0b8c0e8805d000e130c19f83770b6a0e3c24985ab066e152c7f480b3082e00543418b73136a341c4b484811b6e326417f83951e9902ce19b838f016624a40cd8156816710740e8876d011602cc2fc405d803a044c25e8345086e379402e83e0826f0b04086811d025306ac0e4401d800e0074094841305c504a600e83b9000d046604e83d11b790076003811305c60c74089800709860d840d084cf003a1f7a01acb9b0069044e26f800681ef15dc3aa836a811b316c85783f480cf055c05a40638bce2c62008c9fb16562b9c5868ab902261e8a003c0670022001c0e882e300ae1ee402dc41d03a2105c00a84cf0d062dcc4db8977233a03dc37987c917363d3416184c70b9607d41788970806b1ee420b40258d06267c62d88310f861bcc2e58b9a800f019c01a865d00c61a343b6808d000e05cc02d8d690bda009202dcac502d62b22012c3d70f4235a476a899f134a269c4d48c97004a17c42f98ca91a26326c24f900721021dd4035805b11ce2444063802b0a760a7c8d38137160900961eb899f1352316c654849f151235245b983e70f921dd403585f110d20ea40634007811a019c01a80630d1a12842d3800703962b1c56485ed0c7e1ef463c8c3d196610242058024800f169c08c8227021a070431f8c791fd2001c3ee84090816125435883e903e904660ae85a70cba1a343b68b1513ce1e844f28755005502863dc8ad0811b019c0a6808d13ae072c562879f133e316c3ba80a1158e47a408783d902c1041e3ba8160811b05342bf8067006a04a4113811d0f3e267c4d2899d134e32a45d78b83193642043ba87c900d607d4425859f0386023419f8593023207042a6810f261a031c22c83d305e24612046c7c92102089c18d81d910fe1f8417d8107185a0232094c65d00c61a343b6859f0b261e844cf89a5134e26a462d8ca91a26326c24f9081144a04a454a8b03062e151c1eb8b730eea17c40f8816111ce2444041829f0a7604de09b83288373317c5b3899f07b20f6c61388df0eea42043e4818f82c2083427684e3191629820aec5ed1ad104a661382431d4d00de3dc826a8023019c01a865d00220b8c1f081290802097c19b40259fd212541e1401180ce004401b815d158a0094564415d82ba05ce086811d02d732b4836415d815a056e579802515dd00de03380630d1a1db401b89d703962b0c200879f1aae267c4d490350be203d662d849f01ea438201bc067006e089c032822b05fa1e7c4cf88c305b2056c8408c891bca174c0ae82a8806f019c3b680a1015a277c01b8af08023053401a85a700ce19740088169821a08ac63c414d8b3600d2033c09700cd03561eb899f134a316c6548baf16e635240dc878309de099c0c1832305fe0c04109402b8056267a033c067006a197406a82e3066e0f84094c1d10116234c1e682fd083a0dfc28b84011a32161421a8c1f0ec204a2008c7a11352127c4cf8c5b184e127476a801113ae2b1c5618ac905be088c3ba840102d10046045801081ab03540338035029a072c0e0806504561e841e081c4829b12740a689d7158e2b0c56482df08021e8481a8ed51352127c6448169a2e60e8a0a6c65d015a004624e89df15e62bc43de87a100223fa476a899f1352325c30084d1053e0a6c654849f0106059c1438775025103d68b9823c81ab00d403380d50396070403282fd0782461406fc59f0385035606a901f1585035624e806702ae1e7c4cf89a518b632a406a808b13622ebc0d88bf515f61dd43f8406780ce025c057c3e1031e3462033c09700cd023e5208b2a80cf00d403185a70ac21974346876d01421e7c4cf89a918b6230c24f806713ae072c5618ac9093a3c2c3e28783080241342779035051e10ca033c9a9093e2694689899f1952019c04786e3015d019e08e810d00ca08ac033833919121e0c6728fe91ae6093c25740af933e32a45fa808b00562bca050c5930069023e4cf89a501162ebc5778af30c9e311c57d405980b20cda01bc5ed0a9a1e840508d4a806b00d4002808f006a001401b80630d1a1db405780df159a053c57b83d7024a317a06fc76d00c61a3401b8035015e00140b4814d053902be07a8b18806b00dc0578337086e05ac21b81d10bee0b8c03186c907c2115c17e83cd006a26d44db91cf03f225dc06f8ec118c62f9c20b84cf0d06332c7a68f89081d02be01b876d015e05cc0a78b19159a04946b441738eda018c01b80af0d1a)))) (q (q (ReplayFast.packedGroup 6 0x2fec5dc401b848a00241e3801b078e005c978857f0f3e355c4cf8c5b0b3243842778290802f005c113806501c2053c33d879f133e26944d48ca1175e127c45589ed1d820834014802b038640c438a8ddd237500a6032879f1d8226945d7899f10620cfc122814b02f5005e014879f133e26944d38c97175e25540158043078e006c014879f133e325c4d28baf134e25540158017008732842568c5b15ee2be454889ed1fa646d463191e103a612c40f882988057000411f873c805309143cf899f18b6002487083c7016a055c00dc79f18be267c4d285e70be62ebc4f9809d167d005e62d806721c100261a689df15f21db40974007861e0002002c741029900060008007073e1d2c0e8805705c634641f087b900b6025a000c0090002014401480050cba0f5c261874b1a46007c60a80170fba317c4cf89a5080e10242ff860118b632a44c48baf13b604ec069832716e621e41db86b91e5a0794887401787ae130c691801f182a317c4cf89a51352101c62d8baf093e276c015871916e5002600084c300a200a400389ff1922006a000c005000e0024000868d002e089c1a781cb02ea0b540e08d23182a1f744d281af08122ebc0218313021a3fa41378e750831010e32e857f01be072c00381751a4626945d78989133e32a4613834f182a10240d780e500b2017402182eb07a602dc14f832880bb06bc049859122421094276866280b33cfc0de87950879010e0d7822700d2034c193897f041a38243928c1a802f00240028007002e0ee41bd8ac913ae2b4c7eb8ac70f3a007c7f4899f18b629d403b401780120cfc02c80170f3e016403880050cba267c62d90a71352127c4d28baf131232a464b874b182a1f741eb8d4916e61dd41f384ef0056458402e84d1076e010a038c0050cba001c4ff8b1f165a0f5c7f487a10f7a35a476a899f1352325c3008ca9093e13443c1877501060a7c0f881672315016600389d715a63f5c563879f003e3054204899f134a316c4c48baf14ea45840394017800a005c3cf899f18b6429c4d4849f134a2ebc4c48ca9067e19743a58c1507ae35245b983e709de00ac25991610a16010e4558f2d06ce443a00bc79f000e0f5c0048b1f13fe000434680050cba267c4d289a918b632a40458baf093e45843508d4916e62bf43ba85850b3e17fc55086d902ce10843ee829f03e202a43ff4009800a001c004817505aa30543ee822b0b2602040864009800e0024569800315a2305420081468013158419f80050cba0dec00483d7002e1e7c4cf89a51352316c6548baf093e429c6a48b7307ce13bc015c3d70b0a1d043a581610086099c1768220802f0dec00b868d000e27fc596879f00561d543ee863f01a9010e0b0826703761e5417f86bb115623e2004c593000b001c002839f0e96170c0038005073e1d2c21b81d100ae0b8c004833700b22a142fb82ad1a921f7c4db83fb1312463c2d182d105da1112002c4df000a00a40218051800e011618d83248053001c457401b800e4c5423c4005800a006c003927a8037001c002928b00e207fc00d82a301662d0a00dc1ff000e0eb431a92c10f720642002c01b09be001c00287a1133e26944d389a9184e32a44c48c9b093e289401480450396053c190817505aa07048f087411e5a36bc06791a704a5011612284df000e1e844cf89a7193628944aa8c5b008a2b345698ac71faa04fc631801f09663052022c3a509be1e844d38c9b144a26945d7899f18b6081c5b990a70e963054641871907f60d5c11286bb0d821e540dd8741064d00a626f80070f42269c64d8a25134a26244cf8ca9184e00a40e5814f064205d416a81c1038647843a08c63064a448c06781f1010e20742af80508053137c00387a1133e269c64d8a2512aa26944c48c5b00522b345698fd7158e2a346c482c50e821762014c4df0f42269c64d8a25134a2ebc4cf8c5b192e081c5b990a70e3200a458c8a9b080613443ca88aa8053305464181af0f42267c62d807a800b001c002814f02ea0b5460a8577012e08aa002c4df0036001c02280050b2a1e844d38029158a2b345698aa710062a32014c00709be1e844cf8c5b005201e43ee80970f7218bc06e8b410e062d0a022c4df000e16543d0899f18b601145628acd15a601f40a080a0808b137c00d85950f4226a424f89a5175e267c6548245067e02b401487df0fba011415187b9033d01160d784df0f42269c64d8a25133e316c022807b8e8205aa022c4df000e1e844d38c9b144a26a424f8955133e316c2d2877501060962014c9a9093e267c62d84df000e4b043dc83d716e62e5c57e401b867e001c095802900e2011400d84a1025249ec00384df0f42267c62d8c9703fe2dcc8538215190213c438c84d1163101c6003834a808b001c93d856109be001c3d089a9093e267468089a51a2626244cf8c5b192e04ac0ff85af025201c410290a7008a27cc7b482dd05da3cb46b4822109cd01161d6863519aa01ec1b1402983f204ac26f80070b32011411381cb029e05d416a81c101b21e8460a87dd133e26940438409081618e46138ca9131231a410681f1019e47940144045823e137c00385a30f3e26944c48165159a2b4c7eb804482cb137c003879f133e26944c48c5b192e05945b982070e321c6c0e789f31ed22c2458c8f2d0a5613420e7c79f134a) (q (ReplayFast.packedGroup 6 0x1534113805101b246bc02e89a9093e42047a681b11912346410881f1041a1d140368057023a043c38a843508660b9c1ad80c680af0004363854520b213fc354878b08e6085c17b82cf024604e2018c0410032019401888b5068101460008c3f05263462020c019045601d200dc1d904ca30fc1498c728033006c00c80090d1a01042008c1513fe01ea020c9df15fa3054051801f0812058200dc01b25e2006400480590082015c00083c70eda1a343718c3f00a246bc5548aaf060647a411989ae80830004004801b00b22b640208c3f00c1016600d92f10032002402f805700021a3461f879f00b226944ed89d318d233fa02fc01b15b2017c030c64f18e5017e000801b15b2277c978801900121ca461f87d103de2aac577899d06a608bc05387950f2e0c1418385670ec21f242f4401b8002006c00c80091122017c02bc79f0802267c4d4805718b6127c8708c6b21023d340d88c8922e613bc89d405f8032277c3278afb03de2aac4d28025175e1c443878e0702c1006e000876d0032002434686e3187e006c020879f00a310041e3899f1352015c62d849f23d2438463589e700a1010600c89df15e207bc2f6854d0371006e00486e30eda0064346879f133e269c62d8c9b21021f243ba81e112fe006c03d90e100be0184390401b8002069c42687290fa230fc19f815b15562bbc2bf85991522012c45f859315ed006600c80090d1a055c00d8c1515fa27fc02c401ba012000c146401980fa006c3cf899f184e00fc0ab80188043069c1f5808280331e7c4d28baf133e20c462d8c270042197400d80090d1a01c402092dd1fd21d543418a411e9a19248fa8e75058e078400c8223121a1fc426486f280fb008432e857f02ae01c6004868d0f3e26945d792dd00821a0c5208f4d115610c2020d00915f627ec02c40218012006c038802125e21e7c4cf899d18b62e0c0448f4d0dfe010403ccc4b0001010646880410bee35940ab8e6e80d7062c0004021800200240ab801b0d1a1e7c4cf8c5b01124b7437f862900d6262c05885a3023e312c93580210cc901ae3cf899f18b602244d38c9b134a2ebc512807b15f62bc43ba91610fe1006e000806b0b5600242d385930eda01e44488c3f25e206cc7a68f150c9e2b9c00d8a9e80f3002434687a1134e326c51289a51a2601e403dc40100b101e632e8aab15222bbc57987830eea012c24980739fd212ba035c06b25e2002434687df02ae193c446805880d70004004889100d601c6990875502ae4b9a035c59902ae1e7c2ca899f134a269c4d48c5b10622ebc64d849f25ba289411687550d0630745208f4d11560a8c32881af058e091c24681e1012207c448688951b0e13240f386f30e222174857827e80bb070407b814e807f00fc4f3405b8fbe313c7b44041a59a31ea00bc74b1b11002600b800900ca34640b480408013002457c89f725aa016660a879f1aae267c4d4805718b6127c8708f4d00a345cc27787fe8013005c33d879f133e26944d48ca118b62ebc24f84ad021227b4004805115e649945789161074500263cf867b134a2ebc4f6899f1942316c08484ad1352127c00b800900a3039c0468051003a0fbc02bc4012069014659383c7080216141b840098ac21e7c33d89a5175e22ac4f6899f1942316c08484ad1352127c4d38c9b1fa6005c57980090f0607d41f788eb07b6317c2fe8183044205fc57b85ab1522050c1c4824f049a1a6c7f781da809b32844708d010077292433d8baf251a0c2c4c984a91912084c1ff80ca80371e945c283a0802f00ec00b805725e2006c57c89f700a1006e01d805700b64bc400b857f0f3e267c4d2899d1942316c5d78b83095a256c4f6801b011a013402c405ba5e2277c56c80090f3e4984117899f134a40d45d791bf07dd016656e92cd0606087a01dc03b00af038433d801703820194113879f133e26944ce8ca1175e3224455822b1a320a4c02b886b08c2055c2a681b1149204b4470405781c21e7c68c82931e9a305464489a9093e267c61381c122e6055c035897906b100ee00b803b15f227dc96a8051963630543cf8d57133e26a481a85ff01e901361e3879f1aae267c4d490350bfe316c24f895b1bca34642c288cd086500ee01d865d0f3e267c6508fd3095a0134003867b0f3e26945d788ab13da267c6508c5b021212b44d38c9b1fa600ec32e833f002e15fc578800902c212cc8b0859f0fc21f5c09d817703ba2a440e381ad11ea238409e8261017e20d2026c0e700ce1e7c4cf8ca10cf6316c084899d16ce1f1443583d111061184063856301e500ee00380170076089c03280e1029e07043ce89a9093e32247608c63041a08ac13c80c1052a09f2020c157052500ee00b879f133e328462d84ad0052000433d899f18b6022438e871f134e25544d28baf0afe27b4455802b011a039c1518145078e0a42015c08915ee040c2588666805348c495c401b8362039c8408ae525f20c0c2068e69008230b408540178b2615fc00b8029003600ac3cf899f194212b44ce8b83134a2ebc01d8ab70bba2b9201dcc5b12b6023455a85dd15c500ae3cf899f194212b44d28baf15b22aac57b8af91ed63b0c0264029844e0194070814f03b2090433d830305661e7c4cf899d11862e0c62787df183e3d347608e69206602440d380410216225443184430076) (ReplayFast.packedGroup 6 0x6dc02683ee804f008c013802900761e744ce8d010b5607042a6859f021a18fc139403b8b6a00a60008027004604ac0a78029189e0fec18d8407131604da014c071004f008c01380290b561db4095859f013900a62da8027804e008c014808300c61db4095803a810700041cb859922720efc0048d650bce0bcc31f8f228053009c0fe80230eda04ac014805580c600ee00b805480530004004873d057616641df83e322f600a43ce8d650dfe26942f381fb175e1d1413840178a9a005a013c0230b5e1284122876d0256168c013803a80ef04ac19f8145026d01c60a785af03821db42d182c10f3a1f844cf899d134e1024680895501d901b605a917a80cf000410780f080ab1e744cf8ca1095a26945d78c5b16362c0c58c8ea9236a38f440391e113da1e3c026c4b1017500ee4f38b1b16322c543ce8635025e267c4d387e11fa62554215840b081204d2017c7b90011008e04b8008803b057c0004017982200bc1b6400b800245ec8e88d848013002400e80230036002c01d80410e9601348d5879d190613d44cf89a50c8e316c4c48a75002e01da026c009003a01b45af403b870a2aea011c009003a008c5af401d800200241b0801d01a2013401d821d1e9206241148195020240e4155806700aa11fc136879d173208944d292d109d5019e0008009003a03440c5803a809b0004004801d01a20d8401d821d1e92062c0c482cb0e1203f402a80990432040201dc009003a002c015c38706650076004801d0016217c13a401d8002002c015801d043a3d2416580d70d5a1154026859f0f3a267c613803f085234742a6926524de152c189803b1c910136005879d133e309c214857302063374118401d8056002c1a682d3009a167c00e82f8809b002c1a6879d080226943f08baf0c520134945402b80020cfc0958599112e16ac2d781370056019a01dc99f18b642a43818eb700e2389200ec4f50f3a267468089a5175e267c650854b0076316c856801c809b0004005800906c23ce41fd87df077a1a7a01dc0e10cf600ea00ecca1095a316c3f2801d067a021c5a54029800213e427b8198801700241b0800b16be00a4041808b006200241b7879d15b2276c56f8ae520462b744cf89a5133a19ec026408b8b560342041c235001100a600480d10b3e002404580290105022e1b781d8810700241b7831105de3592014c0090b320342005c0090052002c197859f23560024197812b0eda1e744d28d131fd20e143ba80a10b6a2ab200dc385155d002e014833f00120d84122801b070e070c2d585b50b3e00c40e0811d021a0ce4070879d1fd206ac716867b134a2ebc005401b8106006c045800906c21e744cf89a5175e00c40048387184e00fc62d8a91152e2a7454a895b0119022e00d8083048a00a43b6800906c204ac2da8031013a1e744cf899d134a2ebc689877501162c6c5948b0b0fca0282045c0070eea230c62d8ca100120d8433d8fd31156022c20083c71bca026c0508b1506e2458423381a9052e0eca050c65d0f06080204dcc5b236a309c01f8b03160a0236111878307dd022e0008af124ca2bbc2338528803700241b08031001200a42cf80830eda022c3ce899f194212b41c3801a8117001c004859f0afe091432e879d133e26946508c2718b6230c5d7859b04b60e1c1da877515220adc33d84670892379420083c722c2201c14b84c103520eca044c3871539020e01480090b2616ac12285a704b61e744d28d130cba1db400483870eea2a4454b801d041501061c280d8805300a4036804080eb2ad47018aae808308ec004402380120cbc020800100120cbc15d873d066a08a407d83611366008c08a406d80020024197852f05b6262c011926b1cee1f52021c06302f900a6014822b00860b043f04043800200a4004838703860d8416d80b11316089420f879d013626942448baf199200c407040298052020c0008075112200ae000879d133e26944d38c971942316c5d78955095a010c0459205057500a603a800906c2022401880630f3a267c4d289a71942316c5d78955095a01b401484d30e3e1c7484089ed011a00aa044c075001216641c38a91116a2a6a03ac0a100ea020e000879d133e316c99080830eaa00a461f92e681071e744cf8c5b0112309c01f89a712aa267468089a5175e328433d871f0e3a27b4455802b011a2c9c58c9333007700ec78940758142002403a838715222a6c62c8a94808700241c3804301062a6a03ac0a100120d842d1803102ae01d468b40a18002002444880a100ce0e1c548877f1535019e00082bb077e1e744cf8c5b00cd028600481570b3213ac1c38f4f152102763ce899f133a309c680803f06da2c548368b0281271f84013863f1629022e62d8b3f02322bda043c95b07dd019e03387c481073b0462d90af139e2a7463181a2810308fc0be407d844601ea036c06d0f8501ee2a583a280e306144cf883100e101d605a8ca118b61f1473783c715f219f419640638bda018a038c749178a43141d5842280db17b4944406582b217bc1e28cd080c3309c01f86c3163d017e926879e80b327fc1b68b1e80a33f9c0e0404180020e3439e82bb01f6085c19a80a50afa11dc08d4031a43a000200dc36d152900663d1899f18b6066a004c01904560c940008041003208ac03280090062006c0e08c79021a))) (q (q (ReplayFast.packedGroup 6 0x136c00b80210e061c6c01080190082373c8d54041808617b400c82b50f3e317c4cf8c2711be00fc0204043804200646c54021802204ac02c40178072006400b85b5004100f62d580168073007437f80190022002404a8029013201ec35680d708aa1e744cf89a50f72309c5d784d705ae15ba00ec011019a0022002c7c9000900662cf8017802204ac02d8017003a008c03182b500722d7c1ce8019133e269c6138c5b11be01844aa803f0f8e1c64381871b0076010401e8b18808304ac6a5818100d204ec48688430aa6010201ecb1515ba1be4157403b955e2aa40ce8ab0807300e400b809a803b005c02d8011025600e400e803b0f3a269c4aa8043007a008c02c827b0ede2522021c05b0022005c01c801d0f3a4a2c4cf8c27007e26944c48c5b00762d0c7b48b19164e0e142048d8900f900f6008879d133e269462d89891b562c7c7568dae803b005c0088009000202040508029003a0efc15e917b0dfe1c0c356828908ea019c04540398022005c02d82d3054e380c17c40178012016c0238093077e005c01c80430012024c01e83bf002216bc12487e90109010e008893d054d00e6004809300ea010c01c857d08fa01b200bc009011a004401480cd002d016e051801b16be166401180110f420294203805a80370044004801b1e720fec3dc92aa814b267c62d801113b62b8c5748add05de03ac6e2874122c20572051c5990146026e008800901360efc8bd8d65057a1c0c3dc828881471664008800905a60a9c2fb87b906e5001e00381328003062400040a181f2000204ecc3f0001026e965800081331b3c0004095912e000203fc07f0001024e15d8000811b1cf4000408b81de0002043c98b000102165e480008107001c28c40819e92000203dd0f7000101de956800080eb0f8c0004071a05a000202ec007106d0156003830c809f03f4000404381f60002020c00701d100f61f28000806f085c0004029843a0002013c38b0001006e1c68000802f000476b83748023008c008801b007a010401381730b3e005a013c009003600f400880d9004e46bc4d28baf006d005e008801b007a0104011814f00ba16bc2cc811d10160432008c0230052002400d803d002e010c5af879f134a2ebc2cf87b90022049c31f81be8087000400b80230052002400d803d0eda04ac1c685ab013a08fc1dd8f38802f008c014800900361db402180170b32011a00bc12b00c6005a021c001001200f43b6812b01f21cd4021809d05760efc3b38120808700041c68599047e010a010c5ab0f3a267c613803f1352127c62d865d025600243dc80210fbe14949949161070a37b43b0807b1e2900863ce89a5175e37d41c2840b08121e744cf8c27007e26a424f89a5175e316c4ce804d22c200845828f1516560d1c3ee404d96062c5495b8ece808f1ee40938bef080e124201ec933000100a6000802300361b3c004802716be16bc346876d007a00a456e8ca5162900f6000801b0d9e00240138b5f0f3e26745c180230b5e1a343b6812b0afe00a45578add0f92101c1598ba3210201c41174029800e1e7c4cf88df18b6309c64b812b00120e9c2a685ed047245148f482a10f9245840148c1f0f021ffc17084ed09c615c473d80bd1e3d00a63cf899f18b645843e4914523d20a842a685ed184e08e446f8009074e1024840818e80431f94010807a802f005c0f5402780023a2407c401b800e04ac013801b01c201043cf899f134a26744d48c27175e2e0c24f8047038200a418a803d009a0c6c0ec8c1f0fbe008c3e4854d063231e4982808504123b92026c1c11a0204ac19f80230f920c642cf810d0fca31e431f89d10812405c2b2403d800e070408e8b830256053c1a491e1007a0c6c0ec8c87183e1f7c1288155256100f603b80008053006c02381c101c2009c02080d90f3e267c0958029007a0c6c0ec8c1f0fc201343e4863f0eea19ec11781a7191a045a026c04101b21e7c01e89a5175e013201ec4a103821e7c4ce8d01134a31a44cf8c27194204ac00483a7067e166c189810d0eea19ec5f1899303e207d425488e1103a013c01e805513a203142b2403d800e04340e08227007a369405f8461018620dc0f1825480ab1e7c3ba820d11ca223c32e89a9093e26945d7899f106200241d386070f7206140bf8211052610ec84d82b90b65011e2d5801b0b5e009c020879f134a2ebc0a780470636313c026c15704d5011e00080fb02560cfc1c6873d136607cc05881368053000400480970036053c62783fb0636262c023401b80aa009c00d8b5f0f3e26a424f89a5175e267c62d80290cba1db4011807518be2d9c150812b01023284256804c8103005c58d4075825617b42f985f113ce2c6c56e91b50f92063406384071a1221b43ef81d5012901562d58028803700a4013876d0046006c00085ab071a020402a401b8b56006a038c1a7060e045a026c7c900990156095801b02a20db43ce8d6501262c6c4cf89a507b2102c1ed8baf07dd006e2f685f113ce2abc58d801b24c2041a014c76d025600a401180550052008c036879d133a34044cf8c5b0012095c0b185e70b320b72036c00100120aec1df87b900d900a60138029004501361ed83ee80531db42d780630256005c014403b80ea2ac2014c79d133e328425689a5175e316c5578b1b00362c648f0877524c2) (ReplayFast.packedGroup 6 0x1d2c00940158f72004600680030675003e002800d0006003c1c7801107c21ee420b8141086e182404b401199ba0032007c003001a00243a5800f066e00440358445002736bc4c28c5b000a001c00680030e961f7c53a9145003e12cc12581788023002c0018005001a1d2c14587b90949003e2d384a1001e003400280030e9610dc19b84a5002215dc6d589b5136e25a44bb83ad02ae05ba008c00b00060724002400f801a1d2c00184370b2a0712006c00b00060e7a005c0030016003400783450c7e00d2007c003000a002c0088337001a0e9c0078417002a133c34187dd228a1f7c0da86450c8626d44db83fb08de101c204891f12ee021c0d386f5055a07b402a80db1d4d0046001800b001e133c28f80030016003c26785770b2610da007c7b9001b000c0028007001600241f08011066e15342f684a50802003c6358de50e8a1d7c3b08729013a06844da89bb0c8a18fc1068445123e221c45c849f068a120c2cf8057055a0e3c1c1804b00ca384c0eb400b812e004a004c00300120d1400c863f006a005a004c003000a001c00b83a7040619ec2bf801b055a0064005844524c21dd41c18009066e17b41d8801d080e003200ec007000a19ec2a685ed21020ec41c1877524c20074006c00d00dd0076003800524c219ec20584b3041a07d44da89bb01a623d448f896911420f6c0e680e3030e3e34064813100b900262c98008801700640048593048a166c005400d89e60012005c003000a0cdc2f6854d040619ec1c7848b001a002c8438e5f0e3e1c7448f81e3136a4584041401b8b3e00260018017086e006431787b90011006604b80178006080c00880af000a000c19b83e1078e19ec2cb85ed0a9a47a41858309094a37944da875f0ec2191448f91f30065004600183e10802004c12e85930021004e00180ae8023000c1f08437116a055c007c003013d00360018285066d002e0018337054a0e3a004c00309b1001e001841c800b0744001c003000a07640048d83022500160018005038200440e188190eea26945d7899f067e00241d3802f04220a4c3418a41183a3d34455840b012207840fa888111ee008c2a689e5132207a402e8237001a036c06285bb093100160118003005e084400285a7023a065c2c9810c800b000c665814e800700140088007005e000a003c00706c20044018832e800713ac0018387154100160058005005e003c00492c102e1003e00e8b2c800b002c00c802f2582001400189ff001d00163cf899f18b6458401789a5131200245a889fb1b12001404b400f8f3e20844cf8c5b22c226945d786831e9a22ac20580128017002c007401383e2083442e8b671daa17fc2d0400b8eda002404b879f133e316c61380070d1a17b42a691e9228a08e41509161210e13b400587fe801f1e7c4d28baf133e20c40038011001200bc00c800f13ce2c5495b8e99163a49a40268775148230747f4894b0f06279473a86c700fe0894244854503c2014c55784bf121a030c2398d87017209dc01b81f6801f0024003801b003200bc3b6879f134e326c4d28baf0022008c007865d0b4e008451280ff134a2ebc3ba8df5004a1d5400b400f802209ec00780131d5500964d28d13161a2cac0258493035601ca010ca9f152e496c549401b80521b2403c86af140a013c03b4019805e1e7c004801913ce4adc58e809701fe005a00cc009012e164c008879f134e326c512879f002203fc007801316823aac00bc9a5175e1dd43f880248027179c4d0400f953e332c54d4007800e003c0e08011038620640178211104203844cf8ca11b460b344d28baf10620e1c1138009074e05b41498a4111562e6c7a68365035e223c0098ef321360c9c88e831f01c616cc5dd85cb1a95004e003800f0022070c40c802f059a26945d788ab042220845cd8f4d035e0244440816d06ca238c6c18a410526267c4188387046e0144164400f805e008c00382930fba15dc31f8340801701240634007804600bc78880b5000e004419780210f462d9c76a8d85133e26942f983d9005a2ebc3e483ee800f001c1228011005e02d4788800b0eda0064015803b0f3e017c5b38d6f07b60f644cf899d0bfe020c6508c5b03c6158c4c7400b805e001c12280090f3a267c6508c5b095a21ec0928011152a006c58d40078072005c122802f00163c442b0801101a24a3c5b3899f134a26746508c5b175e12b43e2818524a2377408486990106077c0f1898f000e19740098555011d001e008928f133e32842568c5b01a22d9c78887ab0bf609a45b387c5030a15840088109000e1a6409d808306fa23ac00784a108d5002e0178f110072005c013803d0b4e1e740058149134900f6788800b032500ee5a58003169100e600b8011005e3c440118021007203445b385e70b261eaa01cc02700150086788801116923c3c04480aa80370e1c0974017805e02d2008c011002e011400b80110046006c086863f21bd005e01e80230086008c00b859c803b000c595401980062c7200bc019007a00e400b839d133e309c01f8b5f003a1c6c01d8019133e309c01f8c5b00223b6401081a5044619242a58741065500864cf8c27007e2b7458a8ead0221007600c8011073a267c613803f1352127c62d8b5f163e2aec5748407165a49bc8b087830eea37b41954017807a00e400e80090142)) (q (ReplayFast.packedGroup 1 0x7c00883a7002a0a2c20b824b002611140138029000201c41df84db0686054c4b48a410fbe079c2058104802700140058003001a0054145800f066e) (ReplayFast.packedGroup 0 0x1800d000211bc60a4001801a002c0018005000e00243a5800f066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h63 h64 h96 h108 h115 h122 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3932,Z856,Z856⟩,(R u63 (R u32 Z1538 32) 63),Z2348⟩,⟨⟨(R u7 Z286 7),Z3505,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z4008,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1742,(R u57 Z2497 57)⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,⟨(R u57 Z1226 57),Z4088,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1952,Z2754⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2181,Z2898⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3950,Z892,Z892⟩,(R (R Z1585 u96 96) u127 127),Z2377⟩,⟨⟨(R u71 Z312 71),Z3555,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4028,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1799,Z2580⟩,⟨⟨Z512,Z3712,Z512,Z512⟩,⟨(R Z1291 u58 58),Z4120,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),Z2776⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1424 u96 96),(R u108 Z2257 108),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u115 115),Z3970,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u1 Z1647 1),Z2395⟩,⟨⟨(R u1 Z377 1),Z3589,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4048,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z552 u44 44),Z3745,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1327,Z4142,Z1327,Z1327⟩,Z2048,Z2803⟩,⟨⟨(R u71 Z732 71),Z3896,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),(R u108 Z2273 108),Z3178⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3445,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z983,Z3988,Z983,Z983⟩,Z1701,Z2439⟩,⟨⟨Z433,Z3623,Z433,Z433⟩,⟨Z1163,Z4068,Z1163,Z1163⟩,(R u6 Z1914 6),(R Z2698 u115 115)⟩,⟨⟨(R Z602 u5 5),Z3782,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,Z2117,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,(R Z2324 u105 105),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3936,Z866,Z866⟩,(R u63 (R u32 Z1543 32) 63),Z2354⟩,⟨⟨(R u7 Z294 7),Z3512,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1055 u69 69),Z4012,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,(R u57 Z2505 57)⟩,⟨⟨Z478,Z3666,Z478,Z478⟩,⟨(R u57 Z1234 57),Z4105,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),Z2758⟩,⟨⟨(R u70 Z661 70),Z3829,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R (R Z2194 u44 44) u59 59),Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3376,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z902 51),Z3956,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u32 Z1592 32),Z2382⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3563,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z522,Z3718,Z522,Z522⟩,⟨(R Z1295 u58 58),Z4125,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2016,Z2780⟩,⟨⟨(R u7 Z701 7),Z3864,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1429,(R u108 Z2261 108),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3424,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z3974,Z954,Z954⟩,(R u1 Z1655 1),(R u63 Z2401 63)⟩,⟨⟨(R u1 Z385 1),Z3596,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4053,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2686⟩,⟨⟨(R u108 Z563 108),Z3756,(R u108 Z563 108),(R u108 Z563 108)⟩,⟨(R Z1344 u59 59),Z4148,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2060,(R u63 Z2808 63)⟩,⟨⟨Z746,Z3900,Z746,Z746⟩,Z1486,Z2277,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3469,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z3994,Z990,Z990⟩,Z1710,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z442,Z3633,Z442,Z442⟩,⟨Z1176,Z4073,Z1176,Z1176⟩,(R u6 Z1921 6),Z2706⟩,⟨⟨Z613,Z3787,Z613,Z613⟩,Z1379,Z2135,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u1 Z806 1),Z3918,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2333,Z3301⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3942,Z875,Z875⟩,(R u63 Z1550 63),Z2358⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3521,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u51 Z1752 51),Z2548⟩,⟨⟨Z490,Z3689,Z490,Z490⟩,⟨Z1270,Z4110,Z1270,Z1270⟩,(R u7 Z1974 7),Z2762⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R (R Z2222 u105 105) u123 123),Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3384,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z911 51),Z3960,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u32 Z1608 32),Z2386⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3569,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1823 u44 44) u52 52),(R u51 Z2606 51)⟩,⟨⟨Z530,Z3724,Z530,Z530⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,Z2023,Z2786⟩,⟨⟨Z709,Z3874,Z709,Z709⟩,(R Z1450 u61 61),(R u108 Z2265 108),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨Z164,Z3432,Z164,Z164⟩,⟨Z972,Z3980,Z972,Z972⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R u65 Z399 65),Z3614,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,Z2690⟩,⟨⟨Z574,Z3760,Z574,Z574⟩,⟨(R Z1348 u59 59),Z4158,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2074 57),(R u63 Z2814 63)⟩,⟨⟨(R u32 Z755 32),Z3904,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1491,Z2287,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3475,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1001,Z3998,Z1001,Z1001⟩,Z1721,(R u108 Z2472 108)⟩,⟨⟨Z451,Z3642,Z451,Z451⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,Z1926,Z2713⟩,⟨⟨Z633,Z3801,Z633,Z633⟩,Z1383,(R Z2142 u58 58),Z2863⟩,⟨⟨Z814,Z3922,Z814,Z814⟩,(R Z1528 u96 96),Z2337,(R (R Z3312 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3946,Z882,Z882⟩,Z1572,Z2362⟩,⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1768,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z500,Z3701,Z500,Z500⟩,⟨Z1275,Z4115,Z1275,Z1275⟩,(R u71 Z1988 71),Z2767⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R u108 Z2253 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z88,Z3390,Z88,Z88⟩,⟨Z926,Z3964,Z926,Z926⟩,(R (R u32 Z1612 32) u64 64),(R u63 Z2390 63)⟩,⟨⟨Z368,Z3575,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4043,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1837,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z539,Z3739,Z539,Z539⟩,⟨(R (R Z1319 u89 89) u122 122),Z4136,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2034,Z2793⟩,⟨⟨(R u71 Z723 71),Z3878,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),(R u108 Z2269 108),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3437,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z3984,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1695,Z2421⟩,⟨⟨Z424,Z3618,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4063,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1902 u69 69),(R Z2694 u115 115)⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,⟨(R (R Z1371 u89 89) u123 123),Z4163,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u57 Z2080 57),(R u51 Z2819 51)⟩,⟨⟨(R Z786 u96 96),Z3908,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1496 32),(R Z2300 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3491,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4002,Z1013,Z1013⟩,Z1731,Z2485⟩,⟨⟨Z459,Z3652,Z459,Z459⟩,⟨(R Z1213 u96 96),Z4083,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1946 70),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3810,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1387 32),(R u108 Z2158 108),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z845,Z3926,Z845,Z845⟩,(R Z1533 u96 96),Z2342,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3933,Z858,Z858⟩,(R u32 Z1539 32),Z2351⟩,⟨⟨(R u7 Z287 7),Z3508,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4009,Z1048,Z1048⟩,Z1743,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z472,Z3660,Z472,Z472⟩,⟨(R u57 Z1229 57),Z4102,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1958,Z2755⟩,⟨⟨(R u6 Z651 6),Z3826,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1392 32),Z2188,Z2903⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3951,Z894,Z894⟩,(R u32 Z1588 32),Z2379⟩,⟨⟨(R u71 Z313 71),Z3557,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1800,Z2583⟩,⟨⟨Z516,Z3713,Z516,Z516⟩,⟨(R Z1292 u58 58),Z4121,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),Z2777⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u96 96),(R u108 Z2258 108),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z950 u115 115),Z3971,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u1 Z1649 1),(R u63 Z2396 63)⟩,⟨⟨(R u1 Z379 1),Z3591,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4049,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z553 u44 44),Z3746,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1333,Z4143,Z1333,Z1333⟩,Z2051,Z2804⟩,⟨⟨Z735,Z3897,Z735,Z735⟩,(R u32 Z1483 32),(R u108 Z2274 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z3991,Z984,Z984⟩,Z1704,Z2444⟩,⟨⟨Z434,Z3627,Z434,Z434⟩,⟨(R u32 Z1168 32),Z4069,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1915 6),Z2700⟩,⟨⟨(R Z605 u5 5),Z3783,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u32 Z1376 32),Z2122,Z2835⟩,⟨⟨(R u1 Z800 1),Z3915,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2329,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3939,Z868,Z868⟩,(R u63 (R u32 Z1544 32) 63),Z2355⟩,⟨⟨(R u7 Z295 7),Z3515,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1748,(R u57 Z2506 57)⟩,⟨⟨Z480,Z3668,Z480,Z480⟩,⟨(R u57 Z1235 57),Z4106,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2759⟩,⟨⟨(R u70 Z664 70),Z3830,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1403,(R (R Z2195 u44 44) u59 59),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3378,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3957,Z903,Z903⟩,(R u32 Z1593 32),Z2383⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3564,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,⟨Z1306,Z4127,Z1306,Z1306⟩,Z2017,Z2781⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,(R u108 Z2262 108),(R u108 Z3097 108)⟩⟩,⟨⟨⟨Z161,Z3425,Z161,Z161⟩,⟨Z956,Z3975,Z956,Z956⟩,(R u1 Z1656 1),Z2404⟩,⟨⟨(R u1 Z386 1),Z3598,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),Z2687⟩,⟨⟨(R u108 Z568 108),Z3757,(R u108 Z568 108),(R u108 Z568 108)⟩,⟨(R Z1345 u59 59),Z4149,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2067 57),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u32 Z749 32),Z3901,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1487,Z2278,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3470,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z3995,Z995,Z995⟩,Z1715,(R Z2459 u64 64)⟩,⟨⟨Z443,Z3635,Z443,Z443⟩,⟨(R u32 Z1178 32),Z4074,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1923 6),Z2707⟩,⟨⟨Z619,Z3789,Z619,Z619⟩,(R u32 Z1380 32),(R (R Z2138 u44 44) u58 58),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u1 Z808 1),Z3919,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2334,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3943,Z876,Z876⟩,(R u63 Z1552 63),Z2359⟩,⟨⟨(R u71 Z301 71),Z3522,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4020,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u51 Z1754 51),Z2551⟩,⟨⟨Z493,Z3690,Z493,Z493⟩,⟨Z1271,Z4111,Z1271,Z1271⟩,(R u7 Z1976 7),Z2764⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,(R u108 Z2250 108),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3385,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z913 51),Z3961,(R u51 Z913 51),(R u51 Z913 51)⟩,(R (R u32 Z1609 32) u64 64),Z2387⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3570,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1824 u44 44) u52 52),(R u51 Z2607 51)⟩,⟨⟨Z532,Z3733,Z532,Z532⟩,⟨(R Z1316 u89 89),Z4132,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2025,Z2790⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R u108 Z2266 108),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨Z188,Z3433,Z188,Z188⟩,⟨(R Z973 u52 52),Z3981,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨(R u65 Z405 65),Z3615,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2691⟩,⟨⟨Z580,Z3761,Z580,Z580⟩,⟨Z1354,Z4159,Z1354,Z1354⟩,Z2075,(R u63 Z2815 63)⟩,⟨⟨(R u32 Z758 32),Z3905,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1492 32),Z2289,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3483,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1002,Z3999,Z1002,Z1002⟩,Z1722,(R u108 Z2473 108)⟩,⟨⟨Z453,Z3644,Z453,Z453⟩,⟨Z1196,Z4080,Z1196,Z1196⟩,(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3803,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1384,(R (R Z2143 u44 44) u58 58),Z2869⟩,⟨⟨(R u65 Z821 65),Z3923,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u96 96),Z2339,(R (R Z3313 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3947,Z884,Z884⟩,(R (R Z1582 u96 96) u127 127),Z2367⟩,⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z503,Z3707,Z503,Z503⟩,⟨Z1277,Z4116,Z1277,Z1277⟩,(R u71 Z1993 71),Z2768⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,Z1417,(R u108 Z2254 108),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3408,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z3965,Z929,Z929⟩,(R (R u32 Z1613 32) u64 64),(R u63 Z2392 63)⟩,⟨⟨(R u1 Z370 1),Z3577,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4044,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u108 Z1839 108),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z548,Z3741,Z548,Z548⟩,⟨(R (R Z1320 u89 89) u122 122),Z4137,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2035,Z2794⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u125 Z1458 125),(R u108 Z2270 108),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3439,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3985,Z978,Z978⟩,Z1696,(R Z2434 u127 127)⟩,⟨⟨Z425,Z3619,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4065,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,(R Z2695 u115 115)⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,⟨(R (R Z1372 u89 89) u123 123),Z4165,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2081 57),(R u63 Z2820 63)⟩,⟨⟨(R Z789 u96 96),Z3909,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1497 32),(R Z2301 u61 61),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3495,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z4005,Z1019,Z1019⟩,Z1733,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨(R u57 Z1220 57),Z4085,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1947 70),(R u125 Z2734 125)⟩,⟨⟨(R u6 Z644 6),Z3811,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1388 32),Z2161,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z847,Z3929,Z847,Z847⟩,Z1534,Z2343,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3934,Z860,Z860⟩,(R u32 Z1540 32),Z2352⟩,⟨⟨(R u7 Z292 7),Z3509,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),Z4010,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,⟨(R u57 Z1231 57),Z4103,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1962 7),Z2756⟩,⟨⟨(R u6 Z653 6),Z3827,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1393 32),(R (R Z2191 u44 44) u59 59),Z2904⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3373,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3952,Z898,Z898⟩,(R u32 Z1589 32),Z2380⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3559,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1803,Z2586⟩,⟨⟨Z519,Z3715,Z519,Z519⟩,⟨(R Z1293 u58 58),Z4123,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,Z2778⟩,⟨⟨(R u7 Z697 7),Z3862,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1427 u96 96),(R u108 Z2259 108),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z951,Z3972,Z951,Z951⟩,(R u1 Z1650 1),(R u63 Z2398 63)⟩,⟨⟨(R u1 Z382 1),Z3593,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1126 7),Z4051,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2684⟩,⟨⟨(R u108 Z557 108),Z3749,(R u108 Z557 108),(R u108 Z557 108)⟩,⟨Z1336,Z4144,Z1336,Z1336⟩,Z2054,Z2806⟩,⟨⟨Z739,Z3898,Z739,Z739⟩,(R u32 Z1484 32),(R u108 Z2275 108),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3458,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3992,Z986,Z986⟩,Z1705,Z2450⟩,⟨⟨Z437,Z3629,Z437,Z437⟩,⟨(R u32 Z1172 32),Z4070,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1918 6),Z2703⟩,⟨⟨Z610,Z3784,Z610,Z610⟩,Z1377,Z2124,Z2836⟩,⟨⟨(R u1 Z802 1),Z3916,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2330,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z870,Z3940,Z870,Z870⟩,(R u63 Z1547 63),Z2356⟩,⟨⟨(R u7 Z296 7),Z3517,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,(R u51 Z1749 51),Z2541⟩,⟨⟨Z481,Z3670,Z481,Z481⟩,⟨Z1237,Z4108,Z1237,Z1237⟩,(R u7 Z1971 7),Z2760⟩,⟨⟨(R u70 Z667 70),Z3831,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1404,(R Z2196 u59 59),Z2909⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3380,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z905 51),Z3958,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u32 Z1595 32),Z2384⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3566,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1821 u44 44),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z528,Z3721,Z528,Z528⟩,⟨Z1307,Z4128,Z1307,Z1307⟩,Z2019,Z2784⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R u108 Z2263 108),(R u108 Z3098 108)⟩⟩,⟨⟨⟨Z162,Z3427,Z162,Z162⟩,⟨Z957,Z3976,Z957,Z957⟩,Z1661,Z2409⟩,⟨⟨Z391,Z3602,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4055,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2688⟩,⟨⟨(R u108 Z569 108),Z3758,(R u108 Z569 108),(R u108 Z569 108)⟩,⟨(R Z1346 u59 59),Z4150,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2070 57),(R u51 Z2812 51)⟩,⟨⟨(R u32 Z751 32),Z3902,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1488,Z2280,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3472,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z3996,Z998,Z998⟩,Z1716,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z446,Z3639,Z446,Z446⟩,⟨(R u32 Z1181 32),Z4075,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u6 Z1924 6),Z2710⟩,⟨⟨(R Z627 u69 69),Z3791,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1381 32),(R (R Z2140 u44 44) u58 58),Z2859⟩,⟨⟨(R u1 Z809 1),Z3920,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1525,Z2335,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3944,Z878,Z878⟩,(R u63 Z1553 63),Z2360⟩,⟨⟨(R u71 Z302 71),Z3524,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u51 Z1760 51),Z2560⟩,⟨⟨Z495,Z3692,Z495,Z495⟩,⟨Z1272,Z4113,Z1272,Z1272⟩,(R u7 Z1977 7),Z2765⟩,⟨⟨(R u70 Z676 70),Z3839,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R u108 Z2251 108),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3386,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z916 51),Z3962,(R u51 Z916 51),(R u51 Z916 51)⟩,(R (R u32 Z1610 32) u64 64),(R u63 Z2388 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3572,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,(R (R Z1825 u44 44) u52 52),(R u51 Z2610 51)⟩,⟨⟨Z533,Z3735,Z533,Z533⟩,⟨(R (R Z1317 u89 89) u122 122),Z4133,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2028,Z2791⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),(R u108 Z2267 108),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨Z189,Z3434,Z189,Z189⟩,⟨(R Z975 u52 52),Z3982,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1693,Z2415⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3616,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),Z2692⟩,⟨⟨Z586,Z3762,Z586,Z586⟩,⟨Z1365,Z4160,Z1365,Z1365⟩,(R u57 Z2076 57),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z761,Z3906,Z761,Z761⟩,(R u32 Z1493 32),(R Z2297 u61 61),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3488,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1003,Z4000,Z1003,Z1003⟩,Z1725,(R u108 Z2479 108)⟩,⟨⟨Z454,Z3645,Z454,Z454⟩,⟨Z1202,Z4081,Z1202,Z1202⟩,(R u70 Z1941 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3805,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R u108 Z2154 108),Z2875⟩,⟨⟨(R u65 Z824 65),Z3924,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u96 96),Z2340,(R (R Z3314 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3948,Z886,Z886⟩,(R (R Z1583 u96 96) u127 127),Z2369⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1795 u115 115),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z506,Z3708,Z506,Z506⟩,⟨Z1283,Z4118,Z1283,Z1283⟩,(R u71 Z1994 71),Z2770⟩,⟨⟨(R u7 Z688 7),Z3858,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,(R u108 Z2255 108),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3410,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z3966,Z935,Z935⟩,Z1640,Z2393⟩,⟨⟨(R u1 Z373 1),Z3578,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4045,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u108 Z1842 108),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R Z550 u44 44),Z3742,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1321 u122 122),Z4138,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2043,Z2796⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1475 u89 89),(R u108 Z2271 108),(R (R u125 Z3155 125) u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3986,Z981,Z981⟩,Z1698,Z2435⟩,⟨⟨Z428,Z3620,Z428,Z428⟩,⟨(R u71 Z1155 71),Z4066,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1909 6),(R Z2696 u115 115)⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,(R Z1373 u123 123),(R u57 Z2083 57),(R u63 Z2821 63)⟩,⟨⟨Z792,Z3910,Z792,Z792⟩,Z1499,(R Z2302 u61 61),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3500,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z4006,Z1022,Z1022⟩,Z1736,(R u57 Z2493 57)⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨(R u57 Z1223 57),Z4086,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1949 70),(R Z2749 u113 113)⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1389,(R (R Z2168 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z849,Z3930,Z849,Z849⟩,(R u32 Z1535 32),Z2345,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3324,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3935,Z863,Z863⟩,(R u63 (R u32 Z1541 32) 63),Z2353⟩,⟨⟨(R u7 Z293 7),Z3510,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1054 u69 69),Z4011,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1745,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z477,Z3663,Z477,Z477⟩,⟨(R u57 Z1232 57),Z4104,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1965 7),Z2757⟩,⟨⟨Z656,Z3828,Z656,Z656⟩,(R u32 Z1394 32),(R (R Z2193 u44 44) u59 59),Z2906⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z900,Z3955,Z900,Z900⟩,(R u32 Z1590 32),Z2381⟩,⟨⟨Z315,Z3560,Z315,Z315⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1806,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z521,Z3716,Z521,Z521⟩,⟨(R Z1294 u58 58),Z4124,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,Z2779⟩,⟨⟨(R u7 Z700 7),Z3863,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R u108 Z2260 108),(R u108 Z3095 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z952,Z3973,Z952,Z952⟩,(R u1 Z1653 1),(R u63 Z2399 63)⟩,⟨⟨(R u1 Z383 1),Z3595,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),Z4052,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,Z2685⟩,⟨⟨(R u108 Z560 108),Z3754,(R u108 Z560 108),(R u108 Z560 108)⟩,⟨Z1339,Z4145,Z1339,Z1339⟩,Z2059,(R u51 Z2807 51)⟩,⟨⟨(R u32 Z745 32),Z3899,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1485 32),Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3467,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3993,Z988,Z988⟩,Z1707,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z440,Z3632,Z440,Z440⟩,⟨(R u32 Z1174 32),Z4072,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1920 6),Z2704⟩,⟨⟨Z612,Z3786,Z612,Z612⟩,Z1378,Z2126,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2332,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3941,Z873,Z873⟩,(R u63 Z1549 63),Z2357⟩,⟨⟨(R u7 Z297 7),Z3519,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4017,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1751,Z2547⟩,⟨⟨Z484,Z3675,Z484,Z484⟩,⟨Z1269,Z4109,Z1269,Z1269⟩,(R u7 Z1973 7),Z2761⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1405,(R u108 Z2205 108),Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3382,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z907 51),Z3959,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u32 Z1601 32),(R u63 Z2385 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3568,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1822 u52 52),(R Z2593 u122 122)⟩,⟨⟨Z529,Z3722,Z529,Z529⟩,⟨Z1309,Z4129,Z1309,Z1309⟩,Z2022,Z2785⟩,⟨⟨(R u7 Z706 7),Z3873,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R u108 Z2264 108),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3430,Z163,Z163⟩,⟨Z963,Z3979,Z963,Z963⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),Z4056,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1878 u5 5),Z2689⟩,⟨⟨(R u108 Z572 108),Z3759,(R u108 Z572 108),(R u108 Z572 108)⟩,⟨(R Z1347 u59 59),Z4151,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2072 57),(R u51 Z2813 51)⟩,⟨⟨Z752,Z3903,Z752,Z752⟩,Z1490,Z2283,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3473,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1000,Z3997,Z1000,Z1000⟩,Z1718,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z450,Z3641,Z450,Z450⟩,⟨Z1186,Z4078,Z1186,Z1186⟩,(R u6 Z1925 6),Z2712⟩,⟨⟨(R Z628 u69 69),Z3792,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1382 32),(R (R Z2141 u44 44) u58 58),Z2862⟩,⟨⟨(R u1 Z811 1),Z3921,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1526,Z2336,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3945,Z880,Z880⟩,Z1571,Z2361⟩,⟨⟨(R u71 Z303 71),Z3525,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u51 Z1763 51),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z496,Z3696,Z496,Z496⟩,⟨Z1274,Z4114,Z1274,Z1274⟩,(R u7 Z1978 7),Z2766⟩,⟨⟨(R u70 Z677 70),Z3840,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,(R u108 Z2252 108),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3388,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3963,Z919,Z919⟩,(R (R u32 Z1611 32) u64 64),Z2389⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3574,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,(R u108 Z1836 108),(R u51 Z2613 51)⟩,⟨⟨Z538,Z3737,Z538,Z538⟩,⟨(R (R Z1318 u89 89) u122 122),Z4135,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2033,Z2792⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R u108 Z2268 108),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨Z190,Z3436,Z190,Z190⟩,⟨(R Z976 u52 52),Z3983,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1694,Z2419⟩,⟨⟨Z421,Z3617,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4061,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2693⟩,⟨⟨Z587,Z3763,Z587,Z587⟩,⟨(R (R Z1370 u89 89) u123 123),Z4162,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2078 57),(R u51 Z2818 51)⟩,⟨⟨Z769,Z3907,Z769,Z769⟩,(R u32 Z1494 32),(R Z2299 u61 61),Z3198⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3489,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4001,Z1004,Z1004⟩,Z1727,(R u108 Z2480 108)⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨(R Z1210 u96 96),Z4082,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1944 70),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3806,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1386 32),(R u108 Z2156 108),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3925,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1531 u96 96),Z2341,(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3949,Z889,Z889⟩,(R (R Z1584 u96 96) u127 127),Z2371⟩,⟨⟨(R u71 Z311 71),Z3553,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4027,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1798 u115 115),Z2579⟩,⟨⟨Z510,Z3710,Z510,Z510⟩,⟨Z1286,Z4119,Z1286,Z1286⟩,(R u71 Z2000 71),Z2771⟩,⟨⟨(R u7 Z691 7),Z3859,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1423 u96 96),(R u108 Z2256 108),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z947 u115 115),Z3969,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1644 1),(R u63 Z2394 63)⟩,⟨⟨(R u1 Z376 1),Z3579,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4046,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1848,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3743,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1322,Z4140,Z1322,Z1322⟩,Z2045,Z2797⟩,⟨⟨(R u71 Z730 71),Z3895,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R u108 Z2272 108),Z3158⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z982,Z3987,Z982,Z982⟩,Z1699,Z2437⟩,⟨⟨Z431,Z3621,Z431,Z431⟩,⟨(R u71 Z1156 71),Z4067,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),(R Z2697 u115 115)⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1374 u89 89) u123 123),Z2086,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R u125 Z2305 125),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3501,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z4007,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1741,(R u57 Z2496 57)⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1950 70),Z2753⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,Z2170,Z2896⟩,⟨⟨Z854,Z3931,Z854,Z854⟩,(R u32 Z1537 32),Z2346,Z3320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
