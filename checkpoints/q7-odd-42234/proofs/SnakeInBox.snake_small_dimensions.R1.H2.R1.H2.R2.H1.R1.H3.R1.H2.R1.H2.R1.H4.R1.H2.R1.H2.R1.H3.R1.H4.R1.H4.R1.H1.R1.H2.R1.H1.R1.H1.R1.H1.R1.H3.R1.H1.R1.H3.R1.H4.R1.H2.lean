import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s2454614 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 128654940913716) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969646010416) (lf 193520355377184)) (node (node (lf 647199) (lf 3539287) (lf 647199) (lf 647199)) (lf 3020251173) (lf 8486466157489704943750) (lf 1621361843396739112)) (node (node (lf 10256777031044682629126) (lf 3539327) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824083) (lf 7449862223) (lf 17114718439)) (node (node (lf 2214846491) (lf 16912449543) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 136903762026649) (lf 17249067257))) (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 119860189937736) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 15772475619)) (node (node (lf 401425) (lf 3408231) (lf 401425) (lf 401425)) (lf 15906250925) (lf 972888033719779464) (lf 130307900334251)) (node (node (lf 10330428900450345598984) (lf 12483338298) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 114912858317001) (lf 16040730801)) (node (node (lf 12819095703) (lf 14362001425) (lf 12819095703) (lf 12819095703)) (lf 4094124077) (lf 122610245001371) (lf 3514795))) (node (node (node (lf 1122439) (lf 3391811) (lf 1122439) (lf 1122439)) (node (lf 92919941079177) (lf 125358687682646) (lf 92919941079177) (lf 92919941079177)) (lf 125907840311491) (lf 130307497435301)) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 129206509461699) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 16644087928) (lf 50031738740763) (lf 50031738740763)) (lf 104465954128022) (lf 5704933397) (lf 2039929)) (node (node (lf 2885984291) (lf 92369177608216) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 8389304349) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 139653278580836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 130857387704518)) (node (node (lf 117108257235091) (lf 3539321) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 14027432139) (lf 16980484269)) (node (node (lf 981886983952629915) (lf 13422362631) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416622761) (lf 122610110881991) (lf 69826438225983)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 69825364418591) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 109963645616186) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441184869865881632) (lf 6778806339)) (node (node (lf 1433745) (lf 3318163) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 5436416009) (lf 61030211084363)) (node (node (lf 10671562903) (lf 1106053) (lf 10671562903) (lf 10671562903)) (lf 33538661834789) (lf 14966989007) (lf 17114718383)) (node (node (lf 4228112411) (lf 10200743953) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 1117012018962530456) (lf 3187075))) (node (node (node (lf 172037) (lf 3473723) (lf 172037) (lf 172037)) (node (lf 15503515811) (lf 136352864600136) (lf 15503515811) (lf 15503515811)) (lf 1613893) (lf 15772442787)) (node (node (lf 1450129) (lf 3211625) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 58829979623499) (lf 129207851638955)) (node (node (lf 119307817394327) (lf 14228168788) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 5839167571) (lf 140753462198480)) (node (node (lf 1318945) (lf 15301640209) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 122060489179290) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173604) (lf 138552827412566) (lf 828759099802173604) (lf 828759099802173604)) (lf 125908377215173) (lf 1062975421309026468)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1053955576194228418) (lf 15906726117)) (node (node (lf 87421711769747) (lf 17046741118) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 14497259716) (lf 17181909176)) (node (node (lf 6644129827) (lf 116558433779736) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 8523604059) (lf 3195157))) (node (node (node (lf 1286277) (lf 3342673) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 139653412798566) (lf 129204227498147) (lf 129204227498147)) (lf 127007083520195) (lf 130857387475110)) (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 15906513101) (lf 1957999)) (node (node (lf 237595) (lf 14362001415) (lf 237595) (lf 237595)) (lf 16711622825) (lf 122060287959238) (lf 1720444884026638398)) (node (node (lf 29140078370853) (lf 126455112319016) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 140202699612367) (lf 3359011)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 6913024035)) (node (node (lf 1695879) (lf 3490145) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 110514274869385) (lf 61030076801067)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 11363464596172608782372) (lf 16040714443) (lf 140203773485231)) (node (node (lf 6375858207) (lf 12080021521) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 6376087627) (lf 3252619))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 3288670247) (lf 119860995244116) (lf 3288670247) (lf 3288670247)) (lf 55531042054213) (lf 7315693637)) (node (node (lf 1812111379) (lf 3391851) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 12175256455500821782594) (lf 1062978719843958954)) (node (node (lf 6789122479188201341064) (lf 14630821978) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416606359) (lf 6107619411) (lf 140753461969072)) (node (node (lf 2214830105) (lf 15704342545) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 745501) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 828759099802157192) (lf 128657491050586) (lf 828759099802157192) (lf 828759099802157192)) (lf 8412670172895966150788) (lf 6913024071)) (node (node (lf 29139004497941) (lf 3539315) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 1679437) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 10200743943) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 118761551593620) (lf 8389500989)) (node (node (lf 12013838499) (lf 126454038577176) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913244) (lf 8523604047) (lf 3211543))) (node (node (node (lf 1679533) (lf 3424597) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 118211393151171) (lf 6913040425)) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482931) (lf 5436465227) (lf 69826438324271)) (node (node (lf 499741) (lf 15301640199) (lf 499741) (lf 499741)) (lf 136901614280857) (lf 119311441764553) (lf 141304358756543)) (node (node (lf 88253503491431971867082756) (lf 139649252048936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 1144036915530088654) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 138550948364346) (lf 96218610196643) (lf 96218610196643)) (lf 97322144410151951708749891) (lf 15504023779)) (node (node (lf 927837191354318982) (lf 3391845) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 119311039013061) (lf 13355929156955920744490)) (node (node (lf 1253401) (lf 11275378728) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 17248936173)) (node (node (lf 14966595743) (lf 13422362641) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 6107521051) (lf 3350935))) (node (node (node (lf 73735) (lf 3473729) (lf 73735) (lf 73735)) (node (lf 3288670217) (lf 136353669906516) (lf 3288670217) (lf 3288670217)) (lf 97926681115943859833552900) (lf 13134568224772871192612)) (node (node (lf 5570224147) (lf 3178861) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 120410282221763) (lf 59930565189709)) (node (node (lf 7969822190145161576584) (lf 15436128358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819259559) (lf 6107586579) (lf 679987)) (node (node (lf 88521290514576) (lf 16912449553) (lf 88521290514576) (lf 88521290514576)) (lf 68723570810925) (lf 1024085) (lf 3326221))) (node (node (node (lf 630801) (lf 3539273) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 131407143526599)) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11215841098488869093392) (lf 663629) (lf 16980484325)) (node (node (lf 120409073901723) (lf 12080021511) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 1540282755446358038) (lf 140754468831420)) (node (node (lf 15235080355) (lf 139648178307096) (lf 15235080355) (lf 15235080355)) (lf 4228341807) (lf 52232909938719) (lf 3408153))) (node (node (node (lf 647185) (lf 3408215) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 7896134315035445444742) (lf 8121000009)) (node (node (lf 47830433718291) (lf 3408255) (lf 47830433718291) (lf 47830433718291)) (lf 1532083) (lf 5302214727) (lf 16040943847)) (node (node (lf 12684894365) (lf 15704342535) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 119311441666201) (lf 140754602934462)) (node (node (lf 125905424130211) (lf 117659824472116) (lf 125905424130211) (lf 125905424130211)) (lf 4228358193) (lf 1144036915261587614) (lf 3506473))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 136351522422836) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010400) (lf 1859683)) (node (node (lf 647215) (lf 3391835) (lf 647215) (lf 647215)) (lf 4094009387) (lf 1646665) (lf 1621361843262521384)) (node (node (lf 87421443301523) (lf 57349) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 100949364644900102929465414) (lf 16040911055)) (node (node (lf 4228128799) (lf 16912539772) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 136903761928345) (lf 17249050873))) (node (node (node (lf 873787397950718084) (lf 3359035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503532199) (lf 125357748158536) (lf 15503532199) (lf 15503532199)) (lf 15235342531) (lf 15504007363)) (node (node (lf 663569) (lf 3424615) (lf 663569) (lf 663569)) (lf 12684992677) (lf 972891882211819656) (lf 130307900137643)) (node (node (lf 10330428900450345582600) (lf 13422362629) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846777897163571364) (lf 14027448521) (lf 17248919761)) (node (node (lf 14966579351) (lf 14362484822) (lf 14966579351) (lf 14966579351)) (lf 4094124061) (lf 14899962058) (lf 3547567))) (node (node (node (lf 1237127) (lf 3424579) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 126458199326806) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 129757741859012)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 129207314800843) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 16912449541) (lf 50031738707987) (lf 50031738707987)) (lf 101167016493206) (lf 5704818709) (lf 25233924152)) (node (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 12839492371139302883356) (lf 3293455))) (node (node (node (lf 1286289) (lf 3408207) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 130857387704486)) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 13758980293) (lf 139104127590605)) (node (node (lf 1286173) (lf 13422878792) (lf 1286173) (lf 1286173)) (lf 12416622745) (lf 122610110881943) (lf 210015244632158)) (node (node (lf 29139809902627) (lf 117659019165736) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 122610245099727) (lf 3195163)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 116560715481146) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1597507) (lf 6778806307)) (node (node (lf 1695889) (lf 3375457) (lf 1695889) (lf 1695889)) (lf 7315267629) (lf 12101424440460528091144) (lf 61030211084331)) (node (node (lf 118208171548823) (lf 139269) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834773) (lf 16040730831) (lf 140203773485287)) (node (node (lf 6375596059) (lf 10201735192) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 1117012018962432152) (lf 3195139))) (node (node (node (lf 303109) (lf 3522875) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 138551887888456) (lf 15503581351) (lf 15503581351)) (lf 55530236715075) (lf 8634112179769926238370)) (node (node (lf 1712273) (lf 3309929) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 58829174300739) (lf 1071986469458690250)) (node (node (lf 119309428007063) (lf 14362001413) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 6107603027) (lf 140753462198448)) (node (node (lf 2214846489) (lf 15302008932) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 745557) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792726454291169416) (lf 139652339056726) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377247941) (lf 129757741613220)) (node (node (lf 29138736029715) (lf 3424627) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 1053962173398221003) (lf 16980484331)) (node (node (lf 102815008792731) (lf 1187847) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 14497259668) (lf 140754200232120)) (node (node (lf 87650737709102135901454371) (lf 117657945423896) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 6376054863) (lf 3227925))) (node (node (node (lf 1417349) (lf 3227987) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 136355146301546) (lf 129205167038635) (lf 129205167038635)) (lf 118211393167559) (lf 1071983720075411622)) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 15906480325) (lf 69826438324327)) (node (node (lf 2214830101) (lf 14362402902) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 122060287959190) (lf 1720444884026638398)) (node (node (lf 55528357437477) (lf 128654135607336) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 140202699612319) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 126456320278586) (lf 56628003266595) (lf 56628003266595)) (lf 6644342851) (lf 7181459523)) (node (node (lf 1433759) (lf 3514795) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651620) (lf 119311039013063) (lf 13355938164705535475786)) (node (node (lf 14429642899) (lf 10200743941) (lf 14429642899) (lf 14429642899)) (lf 11363464596172608782356) (lf 14966972615) (lf 140203773452495)) (node (node (lf 10805829787) (lf 12080783412) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 6376087579) (lf 3260675))) (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (lf 55531042086981) (lf 7315693605)) (node (node (lf 5570207763) (lf 3441003) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 12175328513094859710530) (lf 1071985919098699946)) (node (node (lf 7969714099905612644488) (lf 15301640197) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819308711) (lf 5839151171) (lf 140753327751344)) (node (node (lf 270365) (lf 15704662122) (lf 270365) (lf 270365)) (lf 8389107765) (lf 8389353557) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 7449927751)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 5167996997) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 1761367) (lf 208915598770236)) (node (node (lf 15235063971) (lf 128653061865496) (lf 15235063971) (lf 15235063971)) (lf 1135011022429847708) (lf 8523603999) (lf 3227927))) (node (node (node (lf 918828892453732484) (lf 3473749) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 139654620758136) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 8121016393)) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 5436465223) (lf 69826438291535)) (node (node (lf 10537361557) (lf 15301927012) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 136903762043093) (lf 140203773386943)) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 1004422578034032798) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 11342766243) (lf 139650460008506) (lf 11342766243) (lf 11342766243)) (lf 13356277955) (lf 15772459235)) (node (node (lf 1187857) (lf 3424613) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 119310502109321) (lf 13355938164155175485482)) (node (node (lf 31338296188951) (lf 12080021509) (lf 31338296188951) (lf 31338296188951)) (lf 103915996995733) (lf 1712209) (lf 16040960177)) (node (node (lf 10671579287) (lf 13422960712) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 52232909905947) (lf 3416479))) (node (node (node (lf 188423) (lf 3506497) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 138552693194836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 130307497681093)) (node (node (lf 5570256915) (lf 3309933) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 129206375243971) (lf 59930565189677)) (node (node (lf 7969822190145161560200) (lf 15704342533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819259543) (lf 102157552558725185994768402) (lf 203416228479026)) (node (node (lf 88521290481808) (lf 16912621692) (lf 88521290481808) (lf 88521290481808)) (lf 68723570810909) (lf 696349) (lf 3162383))) (node (node (node (lf 368669) (lf 3162443) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 128658162139236) (lf 58827026554915) (lf 58827026554915)) (lf 56630687899719) (lf 131407143526567)) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702701) (lf 7315529805) (lf 15906676941)) (node (node (lf 120409073868947) (lf 12080701492) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 1540278906820018198) (lf 17181941948)) (node (node (lf 12013887651) (lf 98967321215016) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 69825364451407) (lf 3424537))) (node (node (node (lf 385031) (lf 3424599) (lf 385031) (lf 385031)) (lf 1053944578930204834) (lf 8486430125394151096454) (lf 8120999977)) (node (node (lf 47830836387863) (lf 3441023) (lf 47830836387863) (lf 47830836387863)) (lf 1466531) (lf 6375989323) (lf 17114718443)) (node (node (lf 12684861589) (lf 15704580202) (lf 12684861589) (lf 12684861589)) (lf 33539064422427) (lf 136903762043033) (lf 140203706269886)) (node (node (lf 125905692565667) (lf 119858847760436) (lf 125905692565667) (lf 125905692565667)) (lf 4228358177) (lf 778321) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969645944864) (lf 6913040483)) (node (node (lf 9961593105864873607174) (lf 3178845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 44535120453701) (lf 1925227)) (node (node (lf 10268893331) (lf 1105925) (lf 10268893331) (lf 10268893331)) (lf 31339638579237) (lf 14027448523) (lf 16040911023)) (node (node (lf 6375612447) (lf 17046683655) (lf 6375612447) (lf 6375612447)) (lf 11584834534455803985946) (lf 1117012018962530504) (lf 141304291885304))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 11745419427) (lf 126457259802696) (lf 11745419427) (lf 11745419427)) (lf 15235375299) (lf 15504007331)) (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 972891882211803272) (lf 131407411962059)) (node (node (lf 101715094462613) (lf 13422862408) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 14027432137) (lf 17248919729)) (node (node (lf 14966841503) (lf 14630469649) (lf 14966841503) (lf 14966841503)) (lf 8389107771) (lf 14899962010) (lf 3383707))) (node (node (node (lf 1368199) (lf 3490115) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 128657222615126) (lf 97318121808009) (lf 97318121808009)) (lf 117111747322053) (lf 129757741858980)) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 129207314768067) (lf 13429720636300764741676)) (node (node (lf 10404224882845128286226) (lf 16912523388) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954029718) (lf 1531270608053633044) (lf 141303956054201)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 1826911) (lf 3326223))) (node (node (node (lf 1417361) (lf 3178833) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 98531217785703672605851654) (lf 1071983720075411622)) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 15906480331) (lf 139104127590573)) (node (node (lf 2214830107) (lf 14227767303) (lf 2214830107) (lf 2214830107)) (lf 16711622837) (lf 119311441649815) (lf 210015244632126)) (node (node (lf 55528088969251) (lf 119858042454056) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 140202699612375) (lf 3244315)))) (node (node (node (node (lf 548899) (lf 3260721) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4765294659) (lf 7181492323)) (node (node (lf 1302663) (lf 3408225) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 114912455614661) (lf 59930565173291)) (node (node (lf 14429659287) (lf 1187845) (lf 14429659287) (lf 14429659287)) (lf 29140480991253) (lf 13893198023) (lf 131407411994831)) (node (node (lf 4228112407) (lf 11274616849) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 1117012018828214424) (lf 3219847))) (node (node (node (lf 565253) (lf 3178813) (lf 565253) (lf 565253)) (node (lf 8486285992611741450374) (lf 139651399532616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042021443) (lf 1876069)) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 58829979639883) (lf 1071986469458690218)) (node (node (lf 119307280490633) (lf 14362386518) (lf 119307280490633) (lf 119307280490633)) (lf 12819308723) (lf 5704933443) (lf 130857723101360)) (node (node (lf 2214846489) (lf 15435874321) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 745549) (lf 3326217))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 828755251310133384) (lf 125358956118106) (lf 828755251310133384) (lf 828755251310133384)) (lf 7822338331541218279556) (lf 1892455)) (node (node (lf 29139004465171) (lf 3473779) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 1053962173263995074) (lf 15906726093)) (node (node (lf 120407194837147) (lf 1105937) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 118761551593620) (lf 16711876792)) (node (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 8523604055) (lf 3277077))) (node (node (node (lf 1417373) (lf 3375445) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 127007486189767) (lf 8121016421)) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 1062963875027697860) (lf 61030076833871)) (node (node (lf 270365) (lf 14630469639) (lf 270365) (lf 270365)) (lf 101716973658265) (lf 118761685827734) (lf 141304358887647)) (node (node (lf 55528894308389) (lf 136350717116456) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 140202699579599) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 10846892702916925472774) (lf 128655343566906) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 5033746499) (lf 7181459491)) (node (node (lf 1695903) (lf 3309923) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 114912455614601) (lf 13355938164705535475754)) (node (node (lf 14429708439) (lf 10201636888) (lf 14429708439) (lf 14429708439)) (lf 11363446580124630417428) (lf 16040714439) (lf 140203773452463)) (node (node (lf 10805829783) (lf 12482723857) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 6107586635) (lf 3293443))) (node (node (node (lf 1613957) (lf 3408193) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 126458065109076) (lf 3288670245) (lf 3288670245)) (lf 97926090784102505085681668) (lf 6778560549)) (node (node (lf 1812127763) (lf 3457387) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 120410416455883) (lf 1941613)) (node (node (lf 7969822190145161576596) (lf 15301910628) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819308695) (lf 5839151123) (lf 811091)) (node (node (lf 270361) (lf 16643981329) (lf 270361) (lf 270361)) (lf 8389107757) (lf 8389353549) (lf 3260685))) (node (node (node (lf 237585) (lf 3424585) (lf 237585) (lf 237585)) (node (lf 25841543503907) (lf 138553095848026) (lf 25841543503907) (lf 25841543503907)) (lf 43435608825923) (lf 61029808365639)) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 630859) (lf 139104127639757)) (node (node (lf 102815008776339) (lf 11274616839) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 1540282755446358086) (lf 141304224653501)) (node (node (lf 11476983971) (lf 136349643374616) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 52232909938767) (lf 3277079))) (node (node (node (lf 253969) (lf 3490133) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 139654889193596) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 8121016361)) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 6376005711) (lf 69826438291503)) (node (node (lf 12684861595) (lf 15435874311) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 119311441764505) (lf 140754603065566)) (node (node (lf 95119098552483) (lf 109963242962996) (lf 95119098552483) (lf 95119098552483)) (lf 17114325151) (lf 1144036915530088606) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 116561655005256) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 15369789635)) (node (node (lf 139273) (lf 3457381) (lf 139273) (lf 139273)) (lf 11879686309) (lf 972891882211819716) (lf 131407546245323)) (node (node (lf 10330428900450345598996) (lf 12080685108) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103916265447589) (lf 5436465225) (lf 17248936145)) (node (node (lf 12819095707) (lf 14227767313) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 50033349713947) (lf 3449251))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 139652204838996) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 130307497681061)) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 129207314784459) (lf 68726792478797)) (node (node (lf 1269787) (lf 15704563818) (lf 1269787) (lf 1269787)) (lf 12819161239) (lf 1744981) (lf 1859763)) (node (node (lf 88521156264080) (lf 17046683665) (lf 88521156264080) (lf 88521156264080)) (lf 95509714816837451367415836) (lf 1024077) (lf 3211535))) (node (node (node (lf 630813) (lf 3195211) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 136354743648356) (lf 58827831894059) (lf 58827831894059)) (lf 47834057990211) (lf 127008828350631)) (node (node (lf 86321931657363) (lf 3473785) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 630853) (lf 15906676909)) (node (node (lf 837756402579759250) (lf 12482723847) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 1540282755446259734) (lf 16980476092)) (node (node (lf 15235113123) (lf 102265856147496) (lf 15235113123) (lf 15235113123)) (lf 8523341883) (lf 69825364451359) (lf 3490073))) (node (node (node (lf 647175) (lf 3473751) (lf 647175) (lf 647175)) (lf 1417261) (lf 8486466154191170060422) (lf 6778593321)) (node (node (lf 10256524826167014998022) (lf 3473791) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1466515) (lf 7449731147) (lf 16040943823)) (node (node (lf 846764701413228692) (lf 16643981319) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638576115739) (lf 136903762026697) (lf 141304359002361)) (node (node (lf 125906229436579) (lf 125356405981236) (lf 125906229436579) (lf 125906229436579)) (lf 4094042145) (lf 778273) (lf 3195179))))) (node (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969377509408) (lf 7181475939)) (node (node (lf 1302673) (lf 3277149) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 5436416069) (lf 61030211084387)) (node (node (lf 118207768879251) (lf 1089543) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 14027448519) (lf 17114718415)) (node (node (lf 2080595991) (lf 17046757502) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 977398781112287384) (lf 3162371))) (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 128656283091016) (lf 127005338427555) (lf 127005338427555)) (lf 1017924579749298371) (lf 15772442819)) (node (node (lf 1319057) (lf 3178857) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 1663051) (lf 131407411962027)) (node (node (lf 119307280507029) (lf 14227767301) (lf 119307280507029) (lf 119307280507029)) (lf 828761849185206420) (lf 941365585509941392) (lf 17248690353)) (node (node (lf 8191210140627843104918) (lf 14630920282) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 14698496154) (lf 3178761))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 136353804124246) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 125909249589412)) (node (node (lf 801725406134829203) (lf 3359091) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 981897982156300482) (lf 13429788191944442740780)) (node (node (lf 10404368998033204142098) (lf 17046683653) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465551376534) (lf 119311307415701) (lf 17181909208)) (node (node (lf 3422904355) (lf 109961363914776) (lf 3422904355) (lf 3422904355)) (lf 139100906021021) (lf 6376087639) (lf 3178773))) (node (node (node (lf 1679505) (lf 3211601) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 118210990497987) (lf 127008761233574)) (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 1946378261) (lf 14228185172) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 122609976533143) (lf 210015244501054)) (node (node (lf 55528894275619) (lf 125355600674856) (lf 55528894275619) (lf 55528894275619)) (lf 11732696719070832476190) (lf 122610245099679) (lf 3277083)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 119859250413626) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5033730115) (lf 6913024067)) (node (node (lf 1433735) (lf 3440993) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 119310502125765) (lf 59930564976683)) (node (node (lf 10671546515) (lf 1089553) (lf 10671546515) (lf 10671546515)) (lf 33538661720085) (lf 14966972619) (lf 131407411994799)) (node (node (lf 6375596055) (lf 11275477032) (lf 6375596055) (lf 6375596055)) (lf 103916399648923) (lf 1794139) (lf 3227907))) (node (node (node (lf 1122437) (lf 3277119) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 117661971955796) (lf 1384489) (lf 1384489)) (lf 55530505183301) (lf 59930162520101)) (node (node (lf 1543675923) (lf 3359083) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 58829979607107) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 14630469637) (lf 119309428007061) (lf 119309428007061)) (lf 12416606375) (lf 5704933395) (lf 1153052362329948336)) (node (node (lf 270367) (lf 15436226662) (lf 270367) (lf 270367)) (lf 4094074925) (lf 1024091) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 3342661) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 828759099802173576) (lf 126458467762266) (lf 828759099802173576) (lf 828759099802173576)) (lf 8412634141899923931268) (lf 7449927779)) (node (node (lf 46732801122323) (lf 3506547) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 1053962173398212802) (lf 15906726061)) (node (node (lf 102814874558611) (lf 1187975) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 14295793812) (lf 2072701)) (node (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 6376054815) (lf 3162391))) (node (node (node (lf 1679517) (lf 3391829) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 127008023060679) (lf 6913040457)) (node (node (lf 6641530511650192507012) (lf 3473789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11289668610479358230546) (lf 1695823) (lf 69826438324303)) (node (node (lf 237589) (lf 14630838362) (lf 237589) (lf 237589)) (lf 136901614280873) (lf 122060220711062) (lf 141304358887615)) (node (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 140202699579551) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 136351925076026) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6644359235) (lf 106993846205060452603936802)) (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 119310502125705) (lf 13355938164705535279146)) (node (node (lf 7895918115861830975622) (lf 11274616837) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464594523139899412) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 12819112095) (lf 12483436602) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 6107586587) (lf 3326211))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 128657088397396) (lf 2751766537) (lf 2751766537)) (lf 97926681079912863791333380) (lf 59930162274341)) (node (node (lf 3422740499) (lf 3539307) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 129206509478091) (lf 68726792478821)) (node (node (lf 7969822186296669536392) (lf 15435874309) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416508055) (lf 6107586627) (lf 811059)) (node (node (lf 88521357631641) (lf 16644186232) (lf 88521357631641) (lf 88521357631641)) (lf 8389107741) (lf 696397) (lf 3293453))) (node (node (node (lf 368657) (lf 3457353) (lf 368657) (lf 368657)) (node (lf 32438747504683) (lf 139652607492186) (lf 32438747504683) (lf 32438747504683)) (lf 47833655337027) (lf 13208364209366475784230)) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 7315497035) (lf 139104127639725)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 12617996332616565440534) (lf 17181941996)) (node (node (lf 12013854883) (lf 138548666662936) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 69825364451415) (lf 3375385))) (node (node (node (lf 385041) (lf 3359063) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 127008023109831) (lf 6912811049)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 7449747535) (lf 13503516619794991923246)) (node (node (lf 10805813397) (lf 15436144742) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 136903762043081) (lf 140754603065534)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196232862) (lf 1144036915530023070) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 117661166649416) (lf 11745435815) (lf 11745435815)) (lf 15235326147) (lf 15369789603)) (node (node (lf 270353) (lf 3539301) (lf 270353) (lf 270353)) (lf 12685025453) (lf 936859236700815496) (lf 130307900334283)) (node (node (lf 10330428896601853558792) (lf 12482723845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447573) (lf 12396576851988690042896) (lf 17248936113)) (node (node (lf 14966579355) (lf 14228267092) (lf 14966579355) (lf 14966579355)) (lf 4094124085) (lf 12765570287405265141786) (lf 3482023))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 119861129461846) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289283) (lf 125909316706469)) (node (node (lf 10403094675) (lf 3211631) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 120410416439491) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 16643981317) (lf 50031738724379) (lf 50031738724379)) (lf 104465954128038) (lf 5704933445) (lf 1851570)) (node (node (lf 1335331) (lf 17046839422) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 1024029) (lf 3244303))) (node (node (node (lf 630829) (lf 3244363) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 138553766936676) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 131407143297191)) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 893005) (lf 16980484301)) (node (node (lf 981871590655615122) (lf 12483354682) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289616048152) (lf 12617996332616565440534) (lf 2089087)) (node (node (lf 8338730055520019054755) (lf 109962437656616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341871) (lf 69825364418639) (lf 3522841))) (node (node (node (lf 385055) (lf 3490135) (lf 385055) (lf 385055)) (lf 3288703019) (lf 8486466157489772093574) (lf 8120770601)) (node (node (lf 10256777027746147745798) (lf 3506559) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12550824099) (lf 7449731143) (lf 16040943791)) (node (node (lf 1302559) (lf 16644104312) (lf 1302559) (lf 1302559)) (lf 32439015923739) (lf 119311307448473) (lf 17249067261)) (node (node (lf 99517413531813) (lf 126455917625396) (lf 99517413531813) (lf 99517413531813)) (lf 11806195463340117327904) (lf 663585) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p2454614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244a5ebc67b12662f56224854c97a70dc43a44bd1969e24aa5e7c21106852f363d288770aa92f2e58c88e6976f24fc5db84f712262f261b58748978b1bec56b4bb7927e13dc4898bc50b022eda5e2cbc50e992f1e3d288f5171d2ef6016802b00522ef2587c02b00520c5458582e3123e2c3c1a04bc589ee0dac4894bc38b9a2e3c5e0caff0aa92efe46d887a977723dc43b4bb18af61d325d4c1a902712e8e31c8932905f1f04460882e9727080c3224003800608ea5c3c61b0e7d2c1e1018b018c361fce36486448f8b19d433f87c489ef1fcc5c3893e89eb13d427b47c5960e24da3ccc0850f321f123f9c7f301ee2e4c08d8b0116f12e661d5838296032ec45d18b4b15ea08441a4811906ae245c111893717320f5c178890d120a00945d4891f074a16e4493857d00a2248c5dd87a511ea2e3c5804bbb90661014169866f04a2080c4994ba987ae0fb44a38b8f11ea23ec3d2879d10da228c5a789270afa248c22d873f0c0619bc5b68ba912652ec61a6891a97470d243a64b9381ee1fcc5d181b5172a246c5bf8b9307662dfa5d1cba30e8a06d4013802902461f6c3ce88370fae1e9447a8bb116960d0448d82f916fe0e7c48f4bb187ae100c5c789470efa0fb44a183a5123d2e8e0da8bb512362e8c5bf47f3925603dc3f98b79176215cc5db4bb1921a24141a683571236245c5a58af5043e15b42b58513034a02623f9c92b01ee1fcc5dd8573124e2ec41eb802d005600a401381b502461f645a5879b12362ef640b886f062a1ce42a24bb18ae62ec25ddc7f30e8d2ec64938029004e06d409187db0f3a20dc20185b917270e745c94ba5883611ea3f9c92b01ee2ec43f985730e8a249c1eb85b912861df44a383dd16a2247a3f9c92b01ee1fcc4a3877d12862e9457685b9124d2e962f285af125d1fce5d8818d07ae24ac07b890b0002240c1ee83df123e040417c8b4b06821f4c1a3891b06d21e4410889170f7e1fcc04287a5174a23d45dc89370ada197439f4bb98de61d8a5d8cb0117622ede49385b917312ed61b2874c976717143b34bb1925603dc014802715da17143b388f50f4a1f5c5d7c1b502452eb60ad839a97571b6c0394ba98c3624ea5d3c6c90e592e962e2856a8fe700ac01480270fe6205411d83f906312e8e1d98b9897430da43a64b9f96ee0c625cec4490c852a6636f8a9895132a2440c4b9b85f20e5a5ccc78312852e5e1118662972b0d943a44b938eb6250a5c8c2f907da0e5a5c7c5cd0ecd2be62358af8971b17b45c5c7130ee92e1e0da8b86971311bc3304b8786b600a40138b8582462e0e3ee87a111be1d0a5c0cb1911152dfe0158029004e048c18c8b7d96e61f62594c77716521de25bdc2cb01312de61a4874896ef2dcc41a4b758ba2180427bc4f70ec52dce475881696e323ac44c4b6f91261f725b6c6eb0cad2dae222854896d31e7446c47e191c61f825b3c39d08052d9646c88db106d2d8e3b385010ec92d862018b5f873a1d6a5aec2f3072d2d6e04281470f7a1f8e47287e296b31d0c58d876696af155427f876296ab1e9447a876696a70f0c1cb4b5185f20d025a7c02d00522d36294854496970bc41b2834096931e7c3fb4b47902a23dc4634b458bc6130c2d44b43887e1522372c6e500e52d063808776967f11d42b74b3d91d623a259dcb1910292ce62b9874c966f15cc3a54afb805a00a457d4b358aee1d1a599c5c90ecd2cc62f3856e965f2c9440b4b2d898a16a240fc7a3103d2cae3808774965317bc3848098964f21bc592c79b1647235c3a14b2185e20d841a148758f4221d258fc8eb10dd2c761b7874c956f2adc40d4b1b91aa2c6647b88f4962f17942b74b1591ea1e94589c8d50e85085e17e82fb0045000e48580031206021410b87bf0fe3234c3f84b118702208e3d28822961f243448283eb07d20262586c7010cd12c2e1728b09805600a418a4b0792462c162378af8960711242524b018f02251a57fc87b11b623ea57ec46f0ccd214646988508bab14c42ea84610aa92bee295854495f315c42b64af78e021cc2561cac3102d2bd6178836506852bce3f3880191822002578c2e507560c42577c52b0e752bb62b9856a95d70ab41304ae990b6238c4234ae78c8e191427586dd00e52b96323864509d6113256cc51515b12b8e13986b295c31be43594adf8c0e1adc3494add8c0e1adc548869315b7239c47b88ae95b30b3c04c4ad78f021dd256ac62500452b4e303869a95a313943ab4acf871e1692566c3f107de0262565c77f0ef12b2630f873e958f1dfc562c7070ee92b0e47588d6914b23144524a8d951a003a560c31103c2192255fc77f0eed2af61cb81a50b492aee0ad85a49573114c28c4ab78f3e227255ac6cb0d552ace2f585e901312ac6310873e9537003c0f78a9a955f0f1c36b4aad8d5a1acc15384e500e52aae3bf875895531b2c3ae4aa78df61ab2552c77f0ead2a8e3de878d80c21e343d84aa18f0e003a54fc627098a1ac254ec00f153701843c388e30f5d2a6637080728daf1b5c36a8072952f130c54ac5e90b452a4e39e8a7e95230ecc3a94a8f88de15a2546c0850f1623943de4a8b8f7a0212544c79d11d92a1e20f841d0d552a161b38138950704342b64a8188de29fe111866694fb19741a34a7b81d6153253cc15d002201ca53bc031017e05cc0ae808700e5) (q (ReplayFast.packedGroup 6 0x266c2be80f5063e1d22624c39d01920d2418f8319132530e631680ab015219bc4d78c390e6131064d9862d015602a4033806513761b9c2dc899f0afa266c31a88e70f4a23d433789af0e5a30e65ff86e9137e0ffe2e6876283cb07943cd87d9106a30e44db8c4107fd31162dc899e87ff078461e898f03da264c1ff898b0b0630921ffc98f188a03240f08357186a0bc407b8323073a0d041eb81b506ae048c11983fe988f06d40248357024531160f087f6988330e44db8c4118870d944c94c4183da30fe1b4898e987b02a40528250980b02a40528c04987307943cd88d703c230e261dc66d135d30e605480a50cf6263c12883490e8530de2998aa0877b05c41de4c35836a0472619c67b131d30c62d389a6985f16e44dd4c2b8852153a31ac6b70ea5079631a898f03ca19ec4db494b8a5a14bc54e486f85ea0bdc01141e58c6a263c0f68993119221bc0f081e506ca252c4d185771849252e4d9894b133e15f4612c67d1335252e3038529184a151406483268f1302ac0548bec885f2ffc4d741e58c6a263c0f6899303ca07ac46481e11366181c4a5890d0136018c4888c23134610bc4cd857d0b06267c219842d0a5216ec03087af0f121e1c00780ad01e23094614c365064d10be6118637085218d44c781ed132607940f588e911920784218842f0856267c1b289a30c5a022c043806700ca018c61485311856269c37387830eb6153c1e1831b01ca05742d384c9084a1cfa614c62d1366181c033806518521b9c616c7830e9130ae4a5890d013614d400787870f121ebc03085bf184e26ea614cc2506460e7461387531375309e3c18756984b0b8c39d4c238aee15cc4cd8431133d18d631a89af03c202a40528223049530863748660983f06c4068811c983b0f5c1a3478b91ca1e2a60dc0ab014a3066237849e982f06d42044aa3954602125ffc0ab0152019c032870117fe3056373872c851b0a3414384088c6b21bc31a4c138d361a5426b84b098231adc5484c0f86de0942606c0d1062518d60f080a9014a19b4337863504a226dc4cd836f0afa15dc2c18993133e268c4c58b4d81a62d32605c1b50c0130261cf8402980f06d40904c0586d20942601c34f18030b941cf831097ff02ac054877f15ed2ff6111834697f71ebc0304bf58b8a17245fa4bf986aa1d0a5fbc7170e592fd62d189a697e70f5c1ca4bf18aaa15142298429093d2a863c48aa097df116c2aa4bed8d6a1cca5ecc0a917b12fae47688d98f3a23643a14be981a60c4a5f3c49f1335216e471885a87a310742718450879f0f4403683ce97cb18143038a650df229aa5f1c223049d2f8627484e70c852f7e38282270cc5063e23b818e97bb11d4330856f0e0a1c0c08a809897b71c143984bd980ca019c05586e70e652f5e516867d14c12ef60198035124a19dc33e8939126a2e8e30c864696cf0d440248122964f292c2b98a3c964b2c3c512867d13d12c3e337867113bd29ee2b584930add205e38385230e61000e23686608003000c48b8bb7000219fc49140ff8aea15b2000c003122e2edc00080ff12360d64016802b00521d0c46b879b102e226418c8315073a0ecc39b89430eb21ad436c8ba281ff000c48b8bb706b203fc4958b27124e2edc27b89130afe03ac5eb490b8afe29ea07fc4f7122603dc2bc80ff126e0fe6237856c81ff000c48b8675176d000e5db80ff07f2000a07fc4f712260d9c5db83f9123603fc49180f7005600a43a1867311ae24dc3cd8223102e0d0c171831481ff2edc27b891307f2246c485892b01fe15fc4938b4f10de1e6c46b8877869e1d0a07fc4f71226013407b83f9123621dc09c813702ee2edc1a7890d0372025407f490b89ee244c026887709ee244c07b8579027215ac0cc813702ee24340dc487789ee0d9c48943f989ee244c1b6887680032edc00083f9176e0004485800295f7086c1a1490b80020d2443bcbb709ee244c07b890d120a00941788b2110ee088c49b866d1266080c19380df01ce008c30e8ae690ef086c5904857918a215a3fbc2f1064d1f162ba879181d6152a1fcc359122d000e1a7891a80032edc000891b0006249c5928bbc831f1c0c330400380062edc000891b01ee00ac014818f12561d0c46a88d70f4a1e6c47a8817062a2c2c171891f06820f5c1f68b8f128d063e5db8001123613dc48980f70aea15b42b5851301ff2cbc07b8b0e80072edc000891b09ee244c0158029004e0d9c48b80ff12561d0c46a88d711ba1e943cd879f10ee23d440b87f7062a0c6439c83b312861dfc4a385cd171e1d8c2aa818d07be0fe433a84ff000503fe5db80f70f89000657d8bd9176e13dc48980010e86235c3cd886f169e249c2bf89230ce624dc5db80f705e20d0c111867f122d000627b891301ee0004481892b0aea249c07f82f106821f4c1eb87910f7e2edc48589030e86235446c87a50f3a23d441b85b912861dfc4a387650ece14040c785fd010a0acc2034b278e862d3c58f88d695f72f645db84f7122603dc178834107ae2bec495874311ae23643cd879d10de20dc5a7892701d604d419281a916cd2bee07b82f106860d041658bb717b6249c593890d120a2bec497856d0ad6179c289809897b713dc48980f701d62f6c09b8241064d2f6e27b891301ee2434482802501d604dc2a6856d0922014a5ecc4f706c6) (ReplayFast.packedGroup 6 0x15cc2be866f143d33c64bf8a470132152c678854e99eb25fc04c4cf1811a15c42f78ba50ef233be0d0856e99d71c243838a2f12ce1c6e04c85ef07ea1de22eac7010df6338467687090e0e1ba438d8a3712ce24a44ce8965124e28d404c8aa502fe1ad454c8163078e05d450582e5156628c429885d48e371c0437d8ced0e0e1c6c6758aa499db18143038a6299d7338c36f854f006a339c54c88cd82ea169a38dcaa519c61c6c2a745d58e76233446488c511d622d443c86930d2a1754254825919e11c6e37487010df61c1c5528ceb0e361ad466f8709085200d454c8163078e33b43378cef0e8e25fc4da897d127e29ac5298a1701320b940bf873b119a231444e88b50c721a4c34a81ef095a12a4678c25d15451eee47187ba99df10a467788cd118a227431c867103c233c45148b2519e70da43a44cf18afa126c21d89ed04a2092c10d832f188133be678857d19de285a678ca0919df0b9439d4ced94ca1d1c3a4857d06d22c92675cce30dbe14c42a780351532339c2a581750b4e3394674c66f149d339e20e84c899cb294c2be8a2099c700c40bd8a9899c3337c38486fb0e0229744b9893514b2296c519860d154a2a643a383c702ea15cc2be8a111482288c172845b19c231942988a4d15672acc2d24c658e7631942aa4ce18b8a171c2d28a4c99bf1dfc3c08a7099bb00c401a854e99b732cc4df4cd985ca0c4266bc3ed068d33563be877499a71e043a34cd185f20d1a437c911129e21ba667c6f90cc12e9e05580a90df22e9a666c57d160521c646d887099971c2c3ba4cc985f21cfa44dc8db1135331e43f889311fe1d8a662cc49136d330e47d87db91b61f6a42ac8db10a933062b88a8e997f085c39f4cbd8cda19cc4d5899b0ae2329265dc77b0672198a354c6a9073532e60438063196d085e488894f042d32de17e815c996b0bc439f4cb38efe2caa658c0ab014a253c04584a3094a10ec2404caf96361d8a397c0ab01521ba4375872f0d9626ca43dc8db10f61552656c0ab01521ad435b872d0df226ca655c21d0cc532963398ca499531ba43b24ca78c321982652cb0313352e6e1eb83dd17352c0e05580a51605328e09d898a99430bdc39f4c498db202ac0548c48993f186464ec2030c8d326e1ee8764993323ac12988250701325e1a68c95873e0b9418947bf8f7e0212649c0850f8223043ea80fc98b302ac0548c5898630d74618898e9123224c4484c8b991626ba648c6fb0ef5323e56d8694991b110c3214c8b8c3226aa644c3ed0eed321e05580a50cf6129422489aa987f02ac0528679187d32161b5813899070f5c3bb4c81819231ea63fc0e5065131f608680fe98f710a42a64c7998ce1cfa353c6a707352e6e5cd899698ef02ac05487830e6131d65f1898e98e702ac052846f0aee128a638c5770e9931be06983149147236c4514c6d8c421aaa635c10d027131a636c864498cf007400f862a98cb21e447588c898c702ac052808b129e019c488848108a2127a630c77d0ce21d244c7890d06e60dbc3ce898b01a6264a62fc3ed07352b564a789110c462b5262ec2f118b7186439f4c598e621ccc38086d918ab26bc629c66d135530fe252899a97e32eec46a490d815602a437d86cb0e5d23d6374872c8f3b1e74316878117fe1d244d78671187d1e76439857d133e26fc2e6879d015602a42dc89bb0f061cc43d2c6e90ec51e7629480ab014a23d447d87a50f3a21b443d8bf09133114c24f4873933619bc33e89af131e1e7e1b4879e8f430f5c3b3479f815202945f1478986d20d0a04dc1e51366181c064809b131622644dd87a1133e24342bd85831346266c29484310a8a21cc3cf889d0c721e0c3c4490d936e026c4c5812f0152029433d866d131e2f8c4d748af873a1d7244cc5b9133e1e862c0857f136e164633c899a8137079431680ab0152019c0328c530f4226ec373809b136e164439947af86de1d222c8c79b134602ac054872d0f021ba44df81b50b211e6e2b98c448b2326cc0f286070b9a1d8c47a87a51116225c30086390b72121c4cf857d133510be0d68600813726ec03380650c5a1b9c4d9842f137e181c48680ab0152026c33d866d131e26bc39686e918621d0c46a88d70f4a1e6c45788f5113223a456f86950ec618e431a840f09a60a0c2c884fb02e20184258885b0f5d30c605480a506922f8a217c62d0cda10ba3d0c7a10efe30c43ad4bfd845219aa5f3c2290ccd1f7605580a50cfa2f9a3d0cc310eb626fc06489b318aa269c2e48783136e0d6c0da874311aa237c3d287a111ea1f743b38763023a0f5c1ee86eb0cf603dc4cb89af05f22ff44c74c5598aa1e0c4db4c5598aa22643cd88d718af0d6c3a14c5598a607944d9860701560294045808700ce18e43368679085226bc4cd8c1b093e17e423484c90b45314e61889b30d6a1adc3ae89ba98a313242d44c4f87ba2cca626c3dd187306d42014c31986226dc1ce80c903ca30e44c9835518972cbc18c4c3986420c7c05480a50cf609444c74c31823203240f289b30c0e022c0338063122230e44d185731846267c078801f017e13246258639113a1e7c43985450a5630c2625c9b3015602a435a86b7137631263c18732988318ac39f483d9202100c3d1c7a3107930e61ce8c4102321e0c0f28c3911ea1e9440a8c490e9130e603189111872))) (q (ReplayFast.packedGroup 6 0x25fc01148c7930e008a462c97b004523064b18022912b256c011489392a6008a444c9770045220e4b9802290ff255c011486b92be008a431c96f004521764a78022908b2534011408f811e008a046c08d0045011e0238022808b011401140418082008a01bc037004520c648280228123024401140438086008a030c83100c1003e418800e8f5b20c43d64085911202123cac8890f291ed646087b48f2f23043cb479391821e4a406c8c1101914ee469853a8f73234c3dc478f91a61e3a3f6c8d30fd91f4e46987d28f97234c3e547ab91a61eaa421c8e510b91ff647287fc8f9323943e447fb91c61fea3e7c8e30f9d201646d88048f87236c3e1484191d6232220cc8eb083120fe4758882904b23ac41247e991ee1fa20e5c8f7039520ae41f882a8fbf20fc3ef47c191261f02409c89310fd0a4e46282928e77234439d4811919e1cea402c8cb0e751fa6463873a8c2f225430b453b90d614ea281c8630a05106642084188f87210c20c47c1908a1062177c81305dd1ee640882ee8527201414941cb8fd2072a042c7c301091ed63e0808480c31ee403047b38f6601823cbc7b500c1003e3cb800e8f2b1e5400747938f26003a3c7c78f001d2b8e3148ae29abf188c6464d5d8c46190a5eec01b17b9340e0238d0298f3031463c478780561e1a369c61b0da5356e2be8cb0983f0d3460f4b6d8c1a2db2680c0471a01342617d8d089a470dcc6914b5385e62d4a62cc77f18b12f7e3128bde95c3188457042d981420b6206cc02901b1036e01480da83e300ac0f841f3805607ca080c03b020103f601d80fc842b00f410a4463807e118a232c03f08c910de0168436886b00b421a4439805a10e228fc0a30a3d012e013804a81af00a406b4d27852e349a274c0ab09d12e960238ba48903011c2404479808e11e223ec04708f911fe023847e88f7011c23d40538082014a293c0ab0a4d03be01880ee81e300c407840f3806203ca170c0a905c106ee05381ba809f010402741bd814e06f2028c04100a12bae13f8aea95b3011c56c41178086045a226c035089903d601880f4841f00cc10741b9814e06e2116c0450459114601a8450889f00d4227420d80660832104c0330411082e019820a840f00cc1034d29806234a2673c4e319cd0f4601a83d08f0f18143078611001e07cc3c388e30fd5356617c8d0a9aaf06d41a684029aab01c41ea4d538986168a6a8c4770cd5353e28b85090e61142e395850b0e652c6e58d8bf89a9b2e0430048b5918a22d2474c8e90e85352e5f586349a93013409d48b1962a0ffa40cc3110f7b236c40c47b191d622c21ddc5bf0dde02143de88e50f620eec35f86bd00c1351e223864a8da71b4c35584e30c8523a647488d69a8b067c1cb4d438d9a1b3c0394d4184d60e523ddc7bb010934fe14d827687771d4c1dd83b90b7a018269ec5d30ecd34ee06883bb062534e60b783128f6f018444487b69a6f175c69ac5310aa934ce16982509a631814519482f905e02123c5c78b001d2136444884c9097234c4254d2f81920c4a696c867109323944244d2b88a61572694c0bf02e603ca693c1cf04193496026813083af075c0ea83949a4701342c1813891d323ac47487529a430b141cd4d1f8dd61d8a68ec2730729346e108824e9a3307841244d178bca1dea68ac1a90c01344e129839a9a2314c45184d0f8a46127a686c4470c852ab61cd839502ea2ab25d5c6dd1755342e111833e9a1308a41a34d078eb634162d285a3054e05d4568807297cf18945f34d0388f2141c28a872c9a030fac56c4cff859209da67ec5cb0c0213cc2aa4cfb80de01c41e64cf9834a0fda5a3c327064605ec0784b29874a2852572cae5113b00d432344e989d2149a2eac5d5113a010c0228af512b52bbe171873e913b2d1c44e878116520fcc57748c991921cea577c89d168e2bba67bc1f90c892bbe1fa80988bab33dc3c08aef0baa25cc566c6d90ead17565a3889d0f022ca45a3889d159a175267bcb47113a1e043808cb30e8e1ddc2f785610cd22dee0228b7a99e315cc3a34aef968e1e0459a889d0baa2bbc670c70919bf0fbc3bb4aef95de337a5a3c5ed158d2bbe4bb866f12c52ace3848a7987e61dda2eac781166a17543ad471b806200d42a645d58f02227438d87070e122acc55282a70db21b7c3a48747069215ec2ea85e50ef216940ce817514f12ace17182e519c117563a0874f0baa1bec380839d1566296452689cf14b6034c3068aef168e0c4a559c701156633ae2d58a4e98470a7c1e6471b873a22743c087750eee17b42f787490e8e15cc2bd857706d20d241f9871b01320b944b1895712ce254c02481b501a6048c486cb7d0625227e2b9854a913b1e04624890d154a1d6c4d5839d113e265c35a89b30c0e1e043a487470692308c0f28639113a231440d8cd91885227e3c0875b073a2a9435a8c49135624344d986070786264c67887490e8e0d242b9857b0aee308c0f2899f1316266c31c80d319d6227c40f831299e31e046444ceb85ca0b8c38087070e12338462489af0cde26aa670c71b19be010c0228cd699bf02645668cde8e37257c38d4cdf8bde1de2559c66f154a1c244928963153205d455985ab1441175666f87090e0e1c042ea8ceb154a338c67887470ae6290c38087070e12337c2ea8ce119d62a946718cf10e8e) (q (ReplayFast.packedGroup 6 0x23e448087bd104a1e8c6f1c3130706355c2018165016206046f0c14701b21f2c3f24dc585ca14c46e2891712aa0f741cf8b8f11f623e44808bbf100a20943d185550ab20e041c18d57082e07240a081431b59377e30686eb108223e43b14dc58a620b9429e83dd06960e7c5c788fb11f224043de8bbf100a20943d18cd9062615542ac83831aae00ac0f180af007e105c39dc13f0e7536c628a8478978f0a4c6c68bc7140a29c44f78d9114e92f1e6d88a0714062f1c4fc4db185ca36c453989f11496295c1a985310e86235c5b988410c06300c0f08c689b6336346d88a471b22278a6d8cd8d1b6227b46b088fb16d221da6d8cd8d1b8a358447d8b691b62373c5294db191f62da46e789010f4636c44128b7305ca14f449f897d07ba0d2c1cf8d5706260e0c1c08cd9080204fc0a181c103d20b5406c87c71bbb1fec550861304c5376e22184269b8b0b946e289e50a623194420845311f21d8c32986e9194e27a26e2c2e51b6221042988d9114a536ee30c864299ab141c29342939b1a17c41bb8cd5052627f45308dbb14ba358448087a307ba0e7c6ab89cf0b0225143a54dbb93ce36466c88dce852717c41bb8cd5052636346dd8dc513b6376633d8a029baf0f941f18aa29ba31cf41a04dcf86a61d0a6e2cd8d1b8a29cc4f88dc992122b0c43b4dc59b3a27b45e3cd930e860f745e388d4852736341498dbb9496278c6ce89f885270a4c6dd8a568e7703643c987cc85271cec1498a051b8a27ba149c3d70a62372450389db171e374447d88fd177e20142aa82eb05da246c4ac82930f1e26442d885ad0f6607ac6e7429388ae370c4fa41eb83d60e8416b8259052537261eb853105ca37243f48841102a23e43b3890913e137266eb8dc913e1375e303860b0c120b941eb8d9d128e2614484834b073e20545b98823106a0e0c1c0840102860b5416b878f0ffe098a6eac5811b811cee298873b140e276c48d8959132228146e883dd171e23ec47f8901177e201444887a30ab20b8c07b83410692253c07d81b50c0233f4201840707420b543dd84d902e22fea6e9c0f7068137463038dcf9b4628026e6c14315391cee29882e50e7627c46e48dcb908236c26e4c955122e0b9429e86090c160f741cf8b8f11f623e448087bd104a1e8c1c18d57027e050c4e08aa10b021f1c3a580d906920c4a6d6c78b0fa203f239dc2e50a6236b439d4dc78f961eca6d6cdad1b8b367453a48c391861bda6e1c57d0e8d36d6051809f0c0136b63038d9d14de368e365875699ab36b466a8da29b2f29042e38a4c934f269c00d80170032218a66accd51b6a365c4f08a31145e27dc51c853105ca0d4c3a188d7108237143ba4d979b2e291c4f1892b134225a451f89f906a607b42958dc29b2f365c29485ab125e25b44d289e514a607b41a98dc38e8636ac46b4cd599aa36d66da8a32909f10dc007884e99ab370c4f08a31145e27dc51d853105ca335439d8dc58c0a181c51a870b146d370e6de85290b5627944fd8a5505ca335439d86050c0e293c3858a509b830dac3a54dbf85ca21026dec5ab147d36ee4f28d9d13f536b66d68da29b73366c0a24db78f1e1f92149c6bb052536b66cc8d8d1b5a28f45198d9d13c136b66d68db58b5629326d9c81311fe35826d6c5ab1b5936c647c8d609b5f210447c473b8e76207c48444f9807e13e4232800f10a536b66c68a571b3a27926d5c2e516e6210418a8cd90c12182c06a80cf074e2a846d4c5b717f5369e4fd85c713f136966c987429b47282c2d58a0e9b4328f46cfc5ab14ad36761ee890916772cec3b34d9b8fc62a2a6ccc9f71b2f16ac4fd4d958a6215626c9c359069e276a6c8c8d516323582484c39f121136366c68d8f8b92173451f4d8d9496171c52b4d8b84ce1aba6c4c5af14a5361e2f685ef0035361628485130945360e6b484230ad936061d28400955b09cc5564d7f89321cb26bec5af14ad35ee04580870bed35e6530867b13e135de22586489aeb0b2416681de844f089c3354d7384e6350c3564d719a861aaa6b7c0970a1e35b635988e504e935ae289850f084d35a602380430ad9359e28984809acb16bc5284d6393d6274c0da8357080535861ee87669a4f29bc35b8a6097bb067c0ae4987813626aa4c1ca6f14c20e9431a489d806622724bfc0930bf125ee0198031064d25de31485f585ea1cfa2f8c5f5012a17c24b9c091011a17e24b7c6270e7d25ae0d1811692cf188c330496385ea1cfc0e9832280a70294029495f8b5e29324adc1130681255e14a86ac9263007417b893092a7011c022866a91b7073c46d494f86d6270a4a6c1ed15e125161b589ce92630394488c327064a0a8c104490985ca0d2c0f68310920b186c22188f7898a109a475c57d0e992396355829b0d65238e0da83570811236e14b820691a7188c5ee4023925a008a467c929119d232e4a288ca9193250446448c79292231a462c93d1189230649288c0912b247444a4893922a224a444c9391111220e49a888290ff246443f486b924221aa431c93110c50266488809890bb244442e4845921e2112020c02f008100de48380369063009441848d18066349a029c02f00a5013e017804e80a300bc028404b813a00e402540999212026200dc01b0131006600c8098802f005c04c402392d6008a467c9670045232e4c180229193) (ReplayFast.packedGroup 6 0x209447d87bd05ca0f741cf838307020c4c20080b1028e0ab46cd464f8526193c53b8bdd14e9378e00d80170089135e34a84d70d352f764f78a710b1e2f726f0c7e30ffa098c1c38da18162051a3f9c6190fe5341e30c864497bb0d4c51d83dd119a2e3c3b38a490b8a19d433f8a67198228aa53bc37714ee25244df89f1147a29cc3ad87571a0a0a9c33d8a610da22f741e64a7794ee28e44f0835312ca26746d085d30ba21d0c0b2c8d711c22dcc41287a305ca0f741cf816494ef37841a58de10eb61d5c1538cdd06ee378c6b085c51a0e16942d18067011626dc53b867b0a9e26ac3688ce69bc7163c4664de193da37ec66e898f1a0a17146b0464f8526163c3278a3b14ea37842e68cf1149137864f7834b1ac2233648087a311f2209447d87bd05ca0f741cf8de28c9f0ddc46689bf0c9e28f2466c8cd133e24a44f08da11b8317146824b5b856e2d6a0b2c313070610046ab84030162059416a80d90f961efa682c75b1a0a1d5a6d0c2e50b1e0f741cf834b1bca1d9a6ccc0b11bc123361bb88cd0c9f1d6c3ab82a719ba341c32786d10dc601cc5eec17502f6169c2a78ad18a1e339a466c75b0eae0a9c1bb80630799193e3ad8757054e3374683864f02f601cc56885a7017e2f72327c2a719ba152c2a7857d09d6113c039841d11990a4e32782931b31253e4a787489813219428f484990562402149c64f1b42193c1498c8710920d4c60485c90ba61744518892f12da269452a867b149a1d0c46b88d516e62c646e08a8b1b3a36ce2dd85b70f1936761a98d9185ca36ca604cd91190d21265db8d9d1ac217242e985d1146224bc4b689a514a630245268dc115161efc3dd88490fa62d844e68de701a60d4417285fd0b7616dc5fd83a703d20c6440a881d0fd221d45b7854516ce104c21b4de78ba61724296852f12da24bc3c581e305ca154c1a880d3062a1d1c40e857716de28840248101023d37061f187650de2379a4a5c1e303d2252a6d5ca8b016a1e2a604ce0b03da17244d2896d125e17f46e089cd0af61d2c1a48dab07ba20d46044dc183da26944b6892f06a2034c6d587d91b81382e2e482e50bfa15047058b611399382e0f68351062a20745b78dc196ce2cd45104d9d9b3a28e42d58a529b3b23ec6ce85c914621f6c3a3857b0aee273451080d30bfa2d9a6cecdc1146236745268e0b1bcf379c5284e0b934a25b449788fb0f7a21c417287470af627341a880d3062a0c4c0f081e303d20ea42db8bfb1bb2377c2a28a4f08522e8a6ecc52d0a5e2a826e0c9010f460f741cf8d570e8e15ec2d589c8990f27842d589e496c315ec6e0464f8c9e0a4c7058c8713b627f450289fb0b920f743b389010f4637642b9874b16c2253e0da894e96c315cc3a5834916c137c629c878e928b0f741cf8d571289321e3278293190e279c4c78cf113da19e433689df13d215c46608b051be2068c31186250bee384443f4c879c16193c1498c871c2617246788a529c27321c6ce8e129c2b26b44ba8aa29c2733c452e4e0f8cf62932643ce0f0ae219ec33a8c8714b233045828df10346188c31285f7110638466c28107009d383e33d8e0d8cfe288a705c64f052635e46788a729c0f19c45344e038aea3086086856a8c9f30842e2864f0526380c2e489e514a6381c6608e098cea293a703c67f1441380e61085c50c9e0a4c53989f11c063304702c67514d1380e4f88e018cfe28b26ffc6130a6e2102610cc21159a29d26fec5750a9130863278c209bef19d45334c219bee30826fdc8fb1bf32da46d24df79ac237d647d89010f7a2da43d18da513da0f741cf834b1be7100411a8cd89be333045828b890a2e068c2fb4def8c8e190c152820697c32f842934dbd821a0d026d9c3a71ac707a4188464f99e20a4a30ac5390a6e05045464293852618543278bb7947616ac52a464f9b42193c6c68bb7148e278c6c889f8976f193c6c68bb71843276c5018d6111f62da41ac8742976f36343278de7176e0b9451889e514a6294429483531bbe1d0c52788d50c322eec58c85550ec6114c6104bb79ac223ec5b48bb70e860d4c2d589e0979b2f3446a4bb78b5628e2327cda10c9e36f4517464f9b32379c6c6864f05ca28c452885291bbe293c3a4834906d627340698d6111f621c43de8545062a10a40f08ba28c9f0b946f38d8d0a622edc6ef864f144e1d1c2c183dd073e2e3c6e28d628c9f14c4172845b0aaa319440988ff0c9e1d8a5dbcd8d1b662f1c3a483490a620b943a085550ab200fc2298bb7194e1ba43b188fb12021ef440287a3082e0f741cf840319b20c4c6ab81af038602bc6d64ded8f261f525e3c5ab146918561498bc70c2a28145248a750e8e16041ee839f13ae37a65c78d571b8b1e8c48046159b1a37144f88a4b14ae281c29882e506960e7c4de8985128e1d1c2c0857d13b228b40da80491bce29bc6f487db0f7a20140908b6719b2184c30a80f901a207a45508deb8b5a2fea6f4c1b5073e20dc4478d5711c618041ec83db05ae16c42d6851d1545379e36887569b8b36346e289db13f627e429883dd171e23ec4808bbf0f4615542ac899112b2246c3a387490b0215f41a489c313ea06d407d8459080e100c2d885ad05120b545514dc59b1a37146b089010f460f741cf8d571baa272a6e2c2e50a7a37144f283dd06960e7c5c78de591f6)))) (q (q (ReplayFast.packedGroup 6 0x16f42df82e51cae1e5c002803b007225a43f38e03028e25441c181210fb6209a72ece2f10ce1f2c72f4e398b1e0b941d58e3911da239c3ed87bd10462c645848cd91b220c4c1c18381171e1d943b381e301620adc2e981470fca1f9c3e587d31002036408082630d22201429d80071cb6027c04e81209c73163c17283ab0ea616f45888e391cba1d9c47d88f911fe1f6c3de882511222c2418983830f1a1e5c0588e2f10ce1f3472fc081030e060406c86010242012428f4e5d875617142e685fd1cba2dfe5bf892b1c06244a72ece511cae394e3a1897c9b8f394c1a58965133a249c2c78dc70b7e395472dc5d10ba60b941d58e5711da239c3de882316320c4c1c183810eca39660658b5a9caf17442e982e507561d4c2de8b110f1a1edc54588bb1cae1d9447d88f90f7a209471783829caf0b941d586f1056e0e0436288270f7a2532588c2e51621371e4ce892705ca0eac72b85cd171e23ec3de8bbf1b220c4c2df8e4d0b7a371c06c4e578b1e38fc2e28e55919a1d9a729c99d124e163c51c83530e86394617283ab11ae23545b98825163216fc1c187670b7a174c7174e4f8b8a173470189e29c9b02bc29a85589c971bac5324e498a3a1802723c5c50b9a380c5234e458ae616044e54e438d1a098a720c029004e13dc08f4e3f939237cc5174e3d8892192a71dc10d026d38e617283ab136a267433d89a90e86235c5b983130192153c224867f133138de22485489c6b33646c881e3153938ce29a80b50ab138c622185489c5f0b946c883130f2e02c43f381469c5b2cbc6ce4de58b720a4a588cd91050a2c4440a4bc181aa0c5a5abc5df16ad253e27f8554874f177c5e08bb885270a4c1d38a07140a276c6f28a0307ba2b344fe894f06ae2f244e14b5f8c0e28024a7c67d13ea2cd44fc8b8f12021e8c5af894f0805379650289db07ba19ec6f24e2b836a270a710c579184137964c98d930e86235458c87670b8a3882327c5cd1c2d0e9e17282930c9e0e9c4f78a751bca275c1a883dd1c3d38a6296852f0f15389e30d86449c4b075413a4de593de0d2c6f24e198f1e061c3f281469bcb27bc2c78de514e20f745b08a49171e23ec47c8901104a1e8c5bc8e189be715ec6104de5937226043a188d716e60f74187c30f18050e9e3278293074e27c41a582e51bca37cc4ec8e1f873e384270ec90914c137b62948a4a9bcb27c46f28a73137a26144a382e51bda292c2948df313b2034c1cf83d907b606d41898815103a2dcc5dd8891106a33f447185bb0b6e1eec702c2d717f537ce4f88de5179229ca6f6c2e5073e2d844ec80d3036a0c4c40e8b6f16ce2cd45164de5937a251c172858f06a61d0c46b88e116e620943d18d9b1b220e7c18980cf1bca37b45bc8147070537b61a9874311ae2dcc17289bd130a251c1cf831301a6033c60181e31b2223545dd83d907b637cc6008a4b0b9614a42ac855501fa11746f64df386a61d0c46b8b7305ca0e7c18980d313b2380408683f91c0929de17d82fd118d0e9e1d38a771be6364c4f64e0b821a0fe26f9c34b14ed31464a582290ade178c6f143f98af20fe24a5c22908ee378a30bc383027a1692209c2b715450c3e3a188d516321d9c2e885d30eca235c5b98d9b104a2c7c0f481e303da00ac17285b71b66252c3db8a8b10821bc437a82b70c2e104c1c0830f0a8930066d98a8a94ef0e9c53b8c010b9a171417283dd073e38443ab8df30cf6242433889d5148e2054532810d104615bc1c1847508ee04f436586df18a137ce1bb8df29bf72da44134df39c3e3872600cd6111f61ef448087a307ba0e7c6f94a7785ca163c4c6895513da0f741cf8dfb0e861d943b388d70ba617445b988251b360c4c1c18381019e2d6a1d3c3a706960e9c53b8e0b1c4a1d8460088370eb60e742fe84029c4b0e9c7058c0111f63582705ce0b03da0ddc6b085c51c3e388670e87569c3f018c03283cd0eb5387670e8d0495e7051c57982629c17387c1f28e0a9c3f163c70f4a7794ee388464d4e238c0e2912710c8fb18031ef46004a7799360e9c71085d10ba60f7447d87bd1b3607b42c7875712021e8c1cf8403013e29dc36c89709c431d8c48087a31c420f945bc4ddd8b6e15045fd8ddd100938862c783a70ec6387e47d88f9104a24043d18e189c3b1b6449a4e1b8aee129270cc7bd1b360b9458483dd073e355c2008cd906260e0c1c082d505ae078c06781470fca1f9c40082631c261e3c5e489509c2714b430988049b830d344e043a7931e24646e083a69c23034c6ab8b77062536ae31482690d590e9e4aa8917131a0b941d383dd073e1d9c47d88f912022efc41287a307060e046ab82b7138237ec1a48e190e9615ec4f18529100a15542ac81c909fe105c6d54dfb92021e8c47c882511f61ef41cf83dd12aa26342c78cd916f238446fd43a7874e0f943b188f9104a23ec5df8e131c330d24172839f069a0e0c4e081870e9615ec4f18e178a521562709c3a707ca1d8c705c9010f462de61cf81af08050e9e3b188f9104a0b945bc83a70eae382c12c86cb13d538461d382e50502382e1ee838096f31d8c5bc8955131a163c6fdc8fb0f7a366c48087a311f2209417283dd073e29dc20083830626020c406c0b1028e1f9c40682d89bcf14a44024de58fce16dc3cb4d9b85ca0ea45eec0d5062529de48087a311f2) (q (ReplayFast.packedGroup 6 0x355a735c34b119939a617d8e678c521cfa732c2fb159105960b28d609cc703f42af4e61833e169a26cc4d90c01397e115866a9bf305cc05f80ee850737e43a14165850617142e4816514a6169409e83dd0a763976172839f1aae0e0c5adc825106905965ad83550e86235c41285c90b8a0b940b289e50b4a04f41ee8e2c82cb2d6c1aa874311ae17442e985c9050614f41ee8e5d12da26940b24e5d904a171417285a5027a38b271cccdd0a92152c2d285a3019205cc05f815d083a138c1898095010e0e7426486d70eb92d6e14185cd0b8a2c445ad89891c06268248bc2e5122d2d6e2e685c516b62544701896896b70d4c6e785d10ba614f40b2430f85ca0c4c1c18381019e062c5ad428385060c3c6b04df991be22446da430f8b9225b44d289e51462294c1ee830e85070a0c6b04d398da21d7248bc3a91a710a0e17285c51c7227b44f085a5027a255448b898d0ba2174c1ee8765050637e4413428387120e0c14182b71801395e26f878c9c7317f42e282e50b4a04f41ee839f0706208c419834b080538b61cf8382861f0d4c6e788d716e60c3a70fc1e30629303617283a9181937061728e1e86bb0d4c3a18ac31b350a4e1a98e2c800f0a4c003835d0b5e27ea1aec0070526281c2dc835d1c7237044804e51875a1d4c14283809b831e8c4fb8dd5138637043a44e39800e0a4c50385b913ee0d746b085cd19e227e26e0c3490f830f745bf435d800e0a4c2dc89f713b6280c3e088fb16d237044e1835d0e85370650189db0cf619fc71c47c1800e280c1498a070b7227dc6e087c11ac1391e071817c8f83276c1ae874311ae209459e858f1322256448d85c50ba617442e689f90b7a16fc3e087651c8e2a2c3f1878d075a1d4c1428e4f87020e1417681469c8f1bd44ff867f198227d23e0c99112b2246c1f18a8b0f1a0eb43a986b50f8138e64fe8e0193ea37962bf8e369b83270c2dc89f71ac217142e68e0313f11f0633d86750cfe27f44ff87c113e93686270852696ff0e9461c46319326005c00d80191129001e14980071afa001c1498b7f0696001c149863116ff16bc4f2487b91f6116c43d47c18c322e72318c00705260f742d7892f134a39443a18a530b5e26944b6892f0b7e17ec29e8631139a396c3b388f9167a0012318c5af0c62239c58c8b8f16c228fa318c5af0a7a0012208c78d0f66212c20845fb8b5e10e62dc8a30800f379400389f1147a10e41a983510f8229ca21ccde5000e28f44f889bd128e163c1728293075610e42df863114e617ec40a881d103e208c5b788f307060e043a982850b7a1e5c3f388d91baa27643a3857d145a0124090811f035a368246cc187016a051a2fdca3d0c6229cc1d585fb11e61e8c6ab8a3d0f8337544ec45fb87560b9418980c90b7e26f44c289470ea616f444f854b0a9e292c2c0857d0852276451680cb009238d429984570bf636443db880319b2078c1728383070238bc03f818b1c863192318cb2f07560b9418980c91b2228f433d8a610b7e26f44a385bd11b2153c3d9882708921f2c1c18743145a38bc05888df030e060406c8b6f0092048221ccde5000e28f44f8858f05260eac59b8a73087223b447388231baa16f42df82e50f7a0c4c4ec80cb13e233640f18d91137a26144a38b7f0f6e38d41c38803056a098c30988050a6633c45254439947a27c459b8a730b1e0eac2df87530b7a1ad43e0881b102a207442b8bbb16de10e413e86bf0d8629bc530861b0c8a081c0e8873e887328f44de8985128e1e343d9884b1baa27643a38b270afa28b40248dc107b2104642a8a8b08b2122c2aa8631082210e26e0c18d03060482245c51d08b2122a42ac1910b962a2a3e0c9bd130a251c1728cd91b220c4c0f187b70192200c44f854b0a9e292c2c0857d0852276451680cb009238d429984570f822dfc1c385fb904e21545df848b0bf615525bfc1891c5d1f0615a82631c861a3c3e08810966f2cbc1d58a3d0cf6298417283130192153c2248e008e971ef44134413965e0c4a003cde50b1e0b9414983ab07ba001c4f0898d122e104c1a48b370ece23ec47c87bd167a20942df875307060e042de82850f661f2c3f68b7f13da37042c0874a96ff0d545bf4dc7803221fa5bfc2851b8e036418b81c116fd371e00480b1062e2dfe31981f2966f0d242e689e316fe2cdc4f64b7f86aa2c4672789c08827245c4c682e5075616fc209876711f623e43de8b3d104a3364189838307020a040e080b10b7a1ecc3db87970fda200c3f381f3028e18d403f8262882716fc4aa898d05ca0eac2e985d1082623b447387bd10462c64189838307021d940588b5a882717344f185d10ba616fc4aa8917131a0eac3a985bd08261d0c67889ec88270b9446b88d516e6209458c8cd907021d941478412800f0d2c003480181620362348c019119114ee72389d4800f371c2c782e5075616fc71c800511da239c3de882316322c2466c8d9106260e0c1c08b8f0eca1d9c0f180b1056e174c0a387e50fce1f2c40080d904c61a44402853b000e396c67889a0800b16fc17283ab0ea616f458880050ece23ec47c88ff0fb61ef4412889116120c4c1c180b11b6a1e3472e87b2921b20941c140058bfa17342e282e507562dfc002809d1342380c44f8aed1312032407b890d024100162fe85cd0ba617141d587531622) (ReplayFast.packedGroup 6 0x1be43314e5d8ada144c5d24e5b8896190a2edc5db0ec538e605e80ee9c5f1b645264ac381a62fe456183129c4f070414082629c3b070c0f94de18a5215646e7cbf10e853676069811e97d3209c47d8be89b231f7c4404be987021a2c3b24bc1905623ca4c9c143027e0362372c34d17d10cbe29489e083f71b8c37241db807e00ec2ad40cd85ca0ea45e04007819a281c00381db03f617142e485cd13f627e42dc89f70ae6227c5768e7f024a1d320fdc3dd074a276c3b388f912022cf43d187530b721ad44fb832f13ea2cdc4e185810a92152c07080e91326247433e867713fa27fc30c86450886112c44a81fb00e52cde1ab87c0865f23e459e85b913ee0e9474189fd0c6a280459b86f9065d2cde33889fe865f0cbc47549838c362e724a6c6bf0ea5001e0668007140a1e0c0ed485786ae06d420341db819a276c501867f019a280c6c980cd13ea280c503874311aa2c640ed89c307ba1d9c5c785c51c4227e20edc0cd1406076c4fb874311c21e8c46a8b19140e26444ac891b13b60f740da8c4d0ece2d8c20383a10ba60b5460044198a92104620e84e3089d076e0668a0313b6076c33d89fc83b703345018d93019a280c50389db03b619fc4fa435d9bf2153a0edca03162a11246ee89f907ba2e3a066c00513e203341a589f106ba29cc1d5841114c2253440e881f16e62dbc44888f3106a16fc3a989830d6a076c20c89d883b716e451e89490b02152c2a480e10ce229a437c86210e7e2a1c35681db12a510662dc8a3d128e16f44de86c30f1a26140da8b7f11c60f641ed8a8b08322c9c2be85cb1c9228b220cc5b9147a152c0648239024510464f8835d14e60eac20c881b102a207440f8b7310ae2eec5b788f3106a16fc3a985b9147a1ad44df8949082227642c0854b0a92038407484430896231c03985cf8c3e07ec32244118b7228f47418a2d0b7a0eac4f889bd130a251c02485cf164e2dfc47183d907b60b5c20845cf8b7228f47418a2d0a9603240da8b668833106422bc5b91479106620c89f106ba29cc1d582e50a7a26f44c2894708ae160459389d90b8e173c2e58d3b0b7a3a247178a8b07b2397222bc3ab1d2110664f8835d14e60eac172831301921064516853d1b2218b44de8985128e3a3c2c08b2713b234ec06585bd0f6e38d445d853308ae155463288790c262cf43628752883315f45ea435d86a616e459b40cd800a001c53a878301990a4e0da80d8819b00144f88a731b9e235c5b98e1d000a29d4066800513e229cc6e788d716e6235451e894705ca0d4c1cf8313019e0d744de8293130a300c0f181e10db2389c53785b70a821ecc3f486130f1d033600289f114e60d4c53a867b14c21d0c46b88df11c22dcc5b787a31cb6171474689d91c0627642e2839f05ca0d4c5b983130192300c0f181e11b3a209436c853d137a26144a383771b1a292c2c78e390b4616942a7875d0afe129c09e8175085228b46348a6f070637841ec80cd10aa1e2c22b85330c261062634c61b18d1378609e85cf06ee0e0c1ec88550f92378406c8685015a339c04a815c9d1b0e7c17289f114e60d4c18980c91806078c4c2894706ee04640da8d5711c6032c1ba83d707b608cc09080f71d1a154c08083410fa229dc205878a9d1b17146c68e390a9e11242c54e5b800a27c45398e5b1d193a4617283131d1f03242a54e8d93b20d4c1cf82e51d1a15d42a580c906262b0c6e74e8d873e0d4c17289d90a7a26144a38a4b10ee235c46a8b731776300c18981e3019239342a5857f145a05bc06c87c715423a2e22b8e809cb70e7c5fc88d711c22dcc3d18c03046a238a721c4491bbb15c42a44b118aea152a0b2c1c91c8500166ee800502ca23362dc89e082cb00146ee816507ba16bc4f288cd0ece2e3c2e289e31622046473f48cd8a7a23341a4834d138239562c0874c800b37740b2800507ba16e472a85af069623343b38e3f971e171471f4e558b720d442d78e5506a236642df85af124e259472d4e6b86a22fa2544ca89062536662dc899c800b37741d5816505ca14f473585c90ba60f74745834b0b7e001447688e70f7a208c1898d9907053a2e2e4853d06a200141a888f30f462dfa735c53d07ba16bc73587669d0314cc2aa4dc1869a370272cc137027205dc0dc4dad977e0b9429485551c66385c4028417030e07246d64ddd9bba001c0b2878313dd37760b280071cb21e0c51d83dd069637044eb8e8106960f741cf894313722604172876711f623e448087bd104a1e8c6c88d9b19b20c4c1c183810802078c05882d51bb93a1e29485549d0b160c3a64c85821a15ec6424a8f8aee2a3a72cc2e50a7a39647428981128629542e483dd073e0d2c3b388fb11f224043de88250f4633641898d9107020e0c737840103c604fc0a182d51d0d3a261a88c0d1b221e32743c0d90f8e1fec5508dff04c50cbe3108663065e1cfa72cc53d0b1e0f747428e6b0ece2e3c2e28a491cb2380c4eb4e598ece174c5b18765137226042c782e506a20e7c7378e5d106e20d43de8825181a0c4c72c83809d0b05943c180069d0317142e68e809d0715f471b4e819be6292273fc89f1bf21692730ce610b4539f63a787849beb1b2432141659bea059273dc8db0d6139e646c83829cef0bf439f4e758c3231a2739ca6b0c0e2972738c9010f4639be1ee8e6d873e))) (q (ReplayFast.packedGroup 6 0x2c7c5b9809917ba06c458f822300d624d401a802f002a004c00880330a8a14a433c8023118211bc125849f0e4219a2496c011002a004c018892d06d225220d8c43308621e343d4804b175d0266069806b126a243c01287390a8a10cc218842d01321e9c5fd804b0362048a75bc3af03de0c6266ec45b17e714c42e38554977b04542f3856a905f11ec2b743e7905e0f9a4bdc66d119124b600a8013002224b443f49499d762322496c06b0ce224d2494c8d516322cca492c42d01322fea490c115068d241e2988eb68b271bac3b2455b8a360b4c3964099920e009417482e7154100c601880130022005449688c917e624840098011002a25ec44a839f125a23240358935128200bc01983d70e8619ec47089190f460944034c2d3080100c601a802f002a004c0088031004601a4460855b0132148c235849e8ab700540098011125a2fcc464409987d60fa404c4069802a004c008892d119201ac33c89348063004c0088015125a23240358935006219e4492403199ba24a400a8013002224b446489410e8623545dd85290b2600c4229855b1d7603dc49c8341068608ac23683eb013100c62a98929006a00c4017849f0942148c2c48069026203dc0848bbd0c9e02642e289491d7b1c241f4877a9d7701ac75d4bcf81ee2f3a75bc5d70ab124b63a48011002600543c1892c9853175c3b34bf380d624d42c9866d0cf624e46858918825314c42e3855880d3164c03481290372065c1a04941802a004c00883491282233c5f988c912f60d3c44a4bf386920054009801112f6225475b8069006200bc2c08ebc92832fcc4a0834918513b3e3c0874892f7164c4bd4c29802a004c00887490f063b825f9c3490b2600c4019834f064e247249ec5290ab506162d185170d55060e0c181850ecd1c6e5f58a9080d700d4019806b0db2192a15cc2cb045901ae38d89490022004c00a88cb0572250461488950b2601ac03480350066192c1ea86b50d92191c5d18a91127a180c44488ef11ce1bac45a8b1919361a543b28bf310d51c6e15c894100d600d401987810e922e8c1b48ecf07e60fd417080990e36353c56b4c298b2600c40198c289ddb1d4c764cb3d10690ae600a801300220ae4764887e9dd70ba44204ecf8b26004c3bb87790e361c240d1822d068d0ae60098011002a3b3c44a834f05713b3e2c9803100660d8419342b9802a00440098593006200cc15c839d065222541d988cb0db23b3a15cceeb0d6a3b3a157c2b9055e1002775c0150026004476786d911d2232a774c3c306513b9e4658ee58f061d1a6b1c3af1ac50a1e1d78311050e1002771c7010ef53b862dc88ca9dbf09c41cd4edd84e20fbc1cd4edb876610025eec3b117b92d963a18b6508053b662e58e489daf0b241cd4a8995121d4a76ac705058a198a769c6ef0f753b2601a80330cea3b225f9c25317e53b463a18bf10ab53b3e01a80330c953b3620784b09d9715bc2b8847a9d932e8c49c4ec78fd223525bcc3db16f12ef607b810d17793b161f28d3c9d8705b42014ebf8af215aa305c1ef075e0c422c9c0110026005475f80110026005466e89290c1625241788895073e164a760c3dd1d7d3ace13886ac913b00540098011113938ee66e88ce8c17182c0088013002a1dfc496c8cb113b00d401885b91c75182e49680150026004430588c90e7a227449a866d0cf624e45cb8918925b24b41a48eb3002a004c0088ec112921ba446a8b1919363afa760c0150022004c38088890c16232439e889d1d7719b449a4eb58df22e22759c015002600443058743119124b601a803100220054009892d1c77153c4674dad8e06198a496c0150026004417888951d82004c008801505e2225430588c9069e0b8c4968ac3112524b60098011002a0bc444a85931292182c464834f00d200c4017892d1b5a008c71d81311d663ad40dc4e3b8ac6042c38d87749b5b005400980110c1623240348031005e1d0c46a88e117761e8c6d6813101ee385c2e2833b0ef136b60d4840307ae3acc3bc492d802a004c008860b119200c4017813701ee38ec4968743067623543bc8bbb0b8a385a2c9c2f912420f7400a80130022182c464834f05c6243c483874311ae23545b988251632366c1c187650ece2d8c2c9830e977b385c49647eb836a100c41b8b6918ad1c6e3848eba83e337643f581f08c17005400980110e36232c3c18bbc8c1318243058aa0977b36b43a387490aee2ef41b489189d830e7c75f4e3b806200bc71d4eb7869a224a38dcdad0e363ada75fc2f910d53af609d8137032a06e219cc3390cd53aee38380989b5b0054009801119ba36b44658eb78b7224a254ec433085a2a726d6c92d1d6e25242e68cdd12520b8c48380150026009400882f105f22254490839f07ba2e3c6e088fb11f220941c08dad07053ae628785a69d6f01ac034877d0eb60bc417c83cc8e3715cc38d4eb5832e1de2759c19903713ac607583249d5f01bc03686e69d5b117c2308a8c9d570f241e580729d53156c42088789d4f106c2404ea5872e0a641cd4ea396ba0e641638d3e9d431cdc1884e9f87da0e5221ac4d308693a7630582e710092a6e0f38a9a999f18846674e9b87721b0c3a94e998c160b9c4204e9786ca0cfa74ac22306d20932749c0cb05d20c4a6b6c73d1ad93a462228ddc9d1b006400d80429d13) (q (ReplayFast.packedGroup 6 0x196624089b70cb2266c339867919151966352863d015602a4044808b0cb226ac30c8bff17ed1966352874f00ca019c31686e7090226dc05580a9014a19b439684a30cb226ba352c63d0c4e18a442e80ab015235ec622854b017e169c34f86a50e5918f631e874f17a626bc5cd899b17fe30562408c53136d2ffe05580a50c3a18ec24f84a50ac2359a5e9c06500ce188430c86e69737120433989b69367188430c8bfe8fbb219c28f479b8b5e269a31ec0ab01521cb43b68732890302ac052808b13661f744d586190c36187431e899b0aee120424f863b182918f63ee89ab189226ec4d9863d0f36268a31ec7dd1356186430d8c150c7a26bc4d980ab015202945cd87310e8a094433b898e97371f744d58619135e116c2a9861b182a18ec31e86b5189226ec241861f0c3a21744d986030112021c04586e90e322f4c3188a9111da228c32b867704222e6a5e9cbd30b0e318e072854e982b02ac054808901161cb439987810e2d1f7631689b300ce30542be899b1e0a19bc3ee89ae982b18b44d980ab014a019c78787dd135e19bc4cd857718c51f7631689b3015202943108625182a196c32c87dd131e3c0c3a2824e982b02ac054806500ce31dc60a4c6398c6108c24f4b9b9a86263a4d9cf0d133e15243a380ab015202240458781136626ac30c861b0c762fda4d9c7470f0226fc3c189bb1e1a267c2a5874d069226cc56a8cad173526ce0338f0d133e152420f862d089e1d341a487470f0226fc3c189bb0a9602ac054808900ca022c6ad89b31736217431486e717ed2e6e4dd8089010e0194031808b017e0384072898b0c620f540da83b315222e6c7648402936702ac054808701161ad435b872d13661a94314885d017e02f42d385f70ad53c3e20f84509e1b1d1c785c783185d3c260ad85a69e0b107c2274c619e0a26bc2ea89a3189231844d54f07883e24d2782c70118ed3c0e03287af041a350a780c5311b5e30a277fc6b50e35387e05480a504460d9c1274b0385ce387a177c79305dd23d62e688f50ec504ee09d899b1dfe26bc2e68b03195e1ba433c867f1356263c63ac619172d2c0e09d899b1dfe26bc05480a50e8619fc1a48c74842f0bcc39f413b9dfe2c0c2e689ab135e02ac052806709461294229841b08a204ec3a188d516322eec2ae80f70ece0f5c10b83471867088c6194ca38d6a1cb209dc0a9014e0294044808701160d24618898b027204ec05e80eb10ba08a4318824f06a6263a581ceff135e02ac05380a51606128c252899f08a610a42948f0110f2204c58f88df0a8a1d0c06483491862328a780c5290b9a155277fc5530c9a02ac052808b0ce63a9c4cd4efd8a3e1802753c4a31d4e129277dc3c305e60e5277cc34305720d0277bc01f01e13bd65ad83809de709cc3584ee1864e0c8c0bd8ee09de30bcc1918eef877e0f040394ee785ea187c19383230c8a191c0bd84eb1dc30a9c0394ec18b9a1d8c2aa84ff08c93aee2b985489be314dc6f84db98b3e06240b48db89d731d6c3ab83c712813ace11086629d5717f45b24e8d8eca2d8c0c182b315153a0648989890f6d38ee331866108d208a40234de380c222f43624d838c5e3a826b9c0e501da057a6b8ceb90b49224e4c580190036005c4494d6982f603ba6a1c0a9014a092a682c40d1d0100460088eaa98a3004474641fb802207ea5d7c0111a09252e008894a975700446f14b4780223142573c0111ae52ab60088aac811f00440474973802225ca567c0111ae10236008808c80870044021409180220242022c01100892abe0088d68808f004402349538022254a54dc0111b052a660088baa92f700446a1494980222d1a4a0c011153124e60088ae680e7004403946d780221b5a496c011155d1ea606981b51d6e048c6d987a90095218e008873d008a011c496888310c6199c44489390afa25ea49cc011125a0114023873d0cce2224441866f118124d6275844e90c70044431885d15320044431854909d624b4227854b008e01040bd875b09461c8c431492d8db2218a492c5d70ec524762bf80ee923315fc099491589c6131a431c011011a010c02380910eae1d745528783073a231c4648ec110c624542fc80ff11261fae1ad87ea922b1694567890f82ea0572431c8c71d82218c2e4876711f62da443b82f111292276374866a90ff0a5c13a46658c4219aa219c32506520dbc104406b86c2082201ac433085a2a6a018c011008a011c33688890c421be433240258022011402182e305ca335c435401583ce0b9c18a4013822a0d02008c06b126a005400980110062009448a836b06ce00d446447218c421c3c75941b18e161dda012c031004a247400a801300220d94464806b126a0d8401ac67b10fd00ce36183b50ea500be0cd8116804b004400a80131c76034c0358935128200540098011004a0ebc75b8b73106a235c019887f05ae238a012c94101a601ac49a802f03da009441a87d900620c0c08c822f06ea00540098011006a1d1444e81b51196048c3ad839d013308e42044035805e00c41818119045e0dd400a8011002616e4773402580d624d44878025163e2dcc18a83190e720ec42a28433124900be49689390062250400a8013002224641b488c90066235c46f8b6f005d00ce00a8013002200c41b488c912821d0a017c91901a601ac49a890f004a) (ReplayFast.packedGroup 6 0x2940f28089010e022c33f8645131e07845c98631069e1d0c46b8b7318061cba607c2ff0e7d2fae0f280a50c892a26188831905d203624cbc6bd1545252603289ab03ca0294321489985f20fb419f486f8aba196657f8b8e81df0bc40868363068502a600e80ee814b01944d586b50db20292053c2f112922fdc00e8ef8814b018c4dd409b803e0572033c3ab1511018e62280651356018c618854e80c7029c4db8067137e019c05389b7014a018c04d80ee814b01944d580a9014a303a053c0a71316022c04480870cb2226242ec5d11771029e03289ab132e019c43781f910ba03840538bea90df21bc1a48beb97d6022c04480870cb23182437cc3d00cd1e7e075836d064d196603289ab10de1e7c32c49af86c20c8a437c99710de01944d58067040626bc2a3832706520d241ce88e8935f01944d5806704060794323499780ca26ac221806703ca327403289ab0886153c2a4801f0f3e26bc03180ef0afe19cc4cd479f80ce0224043808b19a2310c3188c19132e2e9c3cf8e1f11da26dc4c58b6917f1310e03289ab10de110c64f4c0f8406303a5d3c3ab0ea52e6e1d288e8937f16044d1c3730e9922663188bf911ae02ae59e8a9080cf01944d581e50112021c0458067131e32f44d780ab136e19fc4cd8b9b174e11a426485af134e169c44c873e8157263c65e89af015626fc4d18c430e99268e4c781e50b0215cc4c58357036a350c1148cbf131e01944d58ccd1336262c02489a303ca021c00f8443022e37bc2a78b4b01920f5c0918cc3171d350e2b9858100ca26ac66681e5010e022c3338479003e0084221811715ea37ba65ec065135619d433b89b7199a266a621cb511886262c0da834900ca26ac666899b131e012454888ed0fb63a3c0914b518b022d42658c3730e9132b60e7820899170f0c3ae4c778afe152a639c0eb0a9d31865488630987709cc3564c3384360cfa617c36d0afe03ac6a44bff83ca32d2540c40308120ac416c4065950230bc4d780650cde266a032c9af00ca15f45ff406580ca26fc4d78cd3196232f44db4a81933e2a0461789af17fe01944df8c6119a530be61d89b7186630ba61dc065137e02ae3c080aa985f079403289bf184b1c043314873803e03ba04dc1e51ced019603288731345019661280651336026c3cf866f135d309661280658aa6026c3af80651ab61e7c0f288eb06ca001c397ccc9132d0196032809b0ebe07944cf872f19161cfa397c79f135e1cbc617409b936e026c61d4c5587c22e3a602c28b0522102204dc9b700ca1ba404d479d85120b62240c363064504ee2e88e488137079433d848080cb079443989a300ca26dc33d866d0cf204ec4c789af1336387c5cb82230b121be4333809b091e153a032c873134617340448087011601943cf898f0cfa266c62a86310f3a267c2be87631dca23e44dd8b3d195a2a423cec873134601943cf898f0cfa266c0458089010e31543188c0506d6262c06985b9137631dc77286f90f3931561b28c058e9223ac3c18a81985e267a032c8730c5a01944d786710cde263c4cd8369180a356c62a899f041a3c2c3d748738c5a01944398a81136e31cc4d78671131e0da46028c55041931ce54089b70f3e31cc612cc25131d2a060f2867b0cda19e44c789af1502266a439c0a9014a21cc4db867b0cda263c4d7836117c521ce1b2874d0aee21ca66dc5c90ec533460f2873e99730bc474b4ca5839a0822645c2f905e2001c4cb4c5991f62efc70b472f8f061cba62ac0a9014a09440e6824e98a7108423d4c3f87ae3342618c1e5088632fa60dcb150ec530660f28cc8982b00740ae4bf58ece2d5e0c6855896a30dac3a64af787da2d42055c0ab01522bda56ac1d50735253e280894e93672eec58c8b56930f0f7c37a87649133031465c82ff10b918f61d287528b2313142d14481972e263a0f2c1e5136626ac24089b700ce3c3c61f8067011630544d786210c46132431e89bb0b2217145fa8cda8b2330644c589b3182a26bc310898718362b544d58481136e22641fc8590913312044db89b3182a26bc31089871832262c60d874311aa2eec03381e51e1e267c05580a51346161429488990aa92b5660a89af15aa07944cf8481136e03dc0838de11345306e60a89af014e2b5260ccc15135e019c4d981e51e1e120405580a50232162460c858c982b26cc60a4bff8cda26da5fbc327017a25225ecc42308f52f4e35a8aa491eb0a2c20041e591ea268c4d989ab090226dc0338bd91e0a079405580a5094611bc61d48f583ca12044db863d137604ec5fb41e580ce26cc5ec8f05085212044db89ab0c7a26ec30185710afe268c4c58bd303ca19b44d78c310e86235c46a8b71163218e435a88f517ef31644df48f5815602a447a4bd3890226dc4d98bd313552f664d9854f1356152404d8481136e2f4e3108c3a973702ac0528449093d26ce30c861b0c7a26ec05580a90112022c36c872d0e661dfc38b4659994a26ba053c0a7014a0d2408281308c7b021c044808b0c7a019c32c861b0c3a13242d1879a8cb31d3c32c46a5822615ba32cc9ab090226dc33689af0c4226cc3c28bd88c7b12044db80870116019c31e86590d4a26ac5cd8679133617e42b88f0f18352e6e24089b70c7a3154352c481136e02ac05480890116186430d89af0e2e19cc4cd8bff0e59))))) (q (q (q (ReplayFast.packedGroup 6 0x19aa7c1c22b068e3ee42b382269aa30bf400b822b1e192cae23885ed0bde1c043bb83f31e6d11c66a884711655354600e86a51aa20fcc1fa8f9c9aa31a9417e877b0cbe3c32238c4710ef63e0c6848fbd0add1dbe022834688e30fcc1fa876f1aa23e7479b80910c4611c419e866a97830eac5d38bc107053f4e17d808c9fa30e6c1628346957f1c2455f4e9f8ae23a7a7e7c21f068d3f361f983f500353f2e2a781270a913f262348a929f8f0d9c7e04fc587da2b2a7ddc6a50bde3eea490c2fb04362482238c01b08e2361a7e1c3f5021e0d1a79dc7131e753f061fa8fbf82120d127dec475008d3e0e08a8f829f771a942f680169f7324841a38f0d1f063e347d8804292430fd44904fb78766100a7d5c4771a020fa41f58f369f4f3e9c7d54fb598a6199a53fc61914fd3ece46f88910c013ec623a866a9f5f2c147d6c1131f193eae0d28517059e3ea600b801b118d3e9e28b81a5059e00627d2c7030e0a350a150c7310e520a841704fa38fda1eca7d0c4c51e2d3e7e17883611a153e7623a8477002e011a6a8c2290c4a00643898d508047006c00b801900453e6e17883611ee53e66115894b0add3e5e3838c529f2b1c243838c509f27013c2514f9185e20d846624f8f889615227c6c6250c46010a7c5c663045607927c4c3f31de53e1e28384789f0b08ac1f9833e9f071c4c38a8d429b0f361c2b74f8187da1dea7bfc6ff1efb0b743964f7b85ee0bd44634f798a52319213ac6af0d56077413a4ed38de23b4a7bbcce10eee1c1c6a14f758786322c19280e712813dce11183429caf16942d18153097a01ca0b6c3b3106e23b447d8edb08062a441458e8d02da395a7b8c4011edf2ddc1884f6d86d60da40274f6b8ae615a26a0c3c51a813da62be8ba09ecf0d8417880629ecb15f46694f6383ee0c8a7b0c75b0eae1b7c0084f5f8cc636c43334f5d83460694684426f84de00627adc7150eed3d661f480189eaf1d747aac3c71ea70f140394f518eb61d5c1e381fa9e9f12a45514d7783f635da7a6c5af147d3d2e3bf8eb89e930fb444c877b068e0d9c4b54c8f8c0e18d435b8c8e9e8f0d644f14f4588b63192617c9ff146a27a44e88c2f144923d614888f49e87038463b4f419e82279c33a8a589e8319b433d89e89e7f297c770c67b13dd018e0318ee09de3018c7784eb980c63ae2773c0631dcd0046031801098a3018c62841fb80c607ea5d7c063175d252e031894a968f018c5a34ae780c62b9a556c06315592b3e0318ace8033018c00c401780c6005a00dc0630035361e0318d869533018c54c4d0180c634024bdc06312f5338e0318ce291a7018c469494180c6250249cc0631271013e031804e80a3018c0284ad980c62b62039c06300e51b5e03186d6925b018c4964ec78a523b1c3a14f3d8e063cee23686689e7329546148a749e6f018c043801700360064023866898d70d9c6354f358d961aba799c3671b793cc61a68e929e5f187430f88c89e5b0a94194469180c6006c3484cf580c617a42f58cf49e571e2c3c682e717553ca63bb8c53068d3c9e275854e9e4b018c1018b930c8e13ac7704f23962a30a2777c0631ddd3c8615382a506551f063e08ec90c793c7e1eb877a9e3b018c36b86ac9b8f018c00d8dc69e37018c00886d91a19318603183430cce31843314f198a22168a6a2c1a51a893c5e35886ab059209d278ac0630032005c00d886a9e231aac78886ae9e27018c37d8acf0d5e1ddc788c629058e09d2787c50d0842131a260c021098209da786c113068d35d60fc8d749e17024c04b8f0788f23c0e00f81169de71c543bd4d5b8336356a772c1a51d6706742d24ead82a60e6274fc46b0ad13a5e3758a009cb70fd41f98630822304440464da18a0a3682081c1030119392600389f29c4b326c5e5863c9c3f08741264e158456198a6edc84111f21daa6bdc2a3072935be31e8bcb1ac1358e50881ed13b9356e061815c9a93018c3bc8c610ee9350e031801718a133462dc8a34999b0f442d14cc5843e0cfa61ac0d3069a30d2661c1b9037605dc0268136997f05ec1ea4cbd86d20e6c0ea822c993f0fcc3888776993b018c00c801b002e232a228c4a10946139c2284c6183422b62629c2cd010d312608a856a810f018c0434c4580c617bc6c38019002e0114021834695870d545614005860600124adc2fd12b5310e031817300e500d60158034986300fc75640058ebe00125ffc9371c292eae1a58d6296f71b6c72d44f9882a13e24ddc5171add26de3828eb2844f189411346658c523bca21ac70b0cc9103e207843493570be474f4165850a05924cdc61d1bb5262e1628e249293143462948898c763c1a43fc1cf10fd1cbe0318019002e006c44441e580060292017c0c3005d02960318017003600644a9408b93da088c532408980c62dea043c0191755019651d8a750c9e2922031c08b0112021c5ff863100c60d3c1a689b70e5e262a031c063137601944d58cc5014a0b8c66840a59292018c4dd80651356079405286430e86235c5b9808b0112021c5ff863100ca26ac0f08641131d018e03186b518623112397c72f133630f61b58e8498631cbc4cd8065135607945ce4beb96e633624cfc3d70ec925260328beb13551cbe03289ab12921cbc4dd85b91862267a60cc3650649263e45783108e5f01944d58c49136e) (q (ReplayFast.packedGroup 6 0x4576292844509d9456e0038a109b8f005c6e351598a4a13b28abc0110eb923de31388f6a27317442e99138876f23843d183b71d8532b614b8caca2ab250464551538b72297a8a8c3b1080544a63d8912915bd30464ff8c1114b1453e0898467008d3d9e7b39023135d45361ac835b1381452e69c82a30da2186c0fe8011097a3c5a8a4cc9b1415451e45a88fca28b25242d15143820a010a8a0c35d0b4944fe30d8cb4a27b03b42a7513b87560b941c05139951616fc3c646a38d460e6289bd133145544d62648f08a26716e450e5051a0a22aea25fc4bf152944c62f48ac4a0df28ac22d8a489eb30fac7ac4b5596322d547fc859320dd44be17f839b05a2056400c512d85f20e62895c5a50b46054c25c8072a253129c2d1491d8a9e24742a44691802e1a426bdcd7b040d25364a4856e905f006c6a1882e87730ee44a651278a92153c075858aa24b1bd43dd51218d4a448225fc4bf0121448e25f801aa243446c2b7511f96ba0e641638276a23b26cc5ff511b8c3a187c02151198766280a883d1070459441682a82f3052e4412543c6fb150d441e1629106a22f16043c8506d8ae641b288aca2b13de19f452f5113800e2862888c5e921fa006a887c3750681443658c8bbb218e28b45258a691bda2fba881c2dd2205431e8638762a21727dc0f689e09ea71d7421f8f52a2131fc410a5107857e0aa2882ceef0729440e10f82d0a20314a45f750ff9cc20614851801aa1fb1e0467043938d620e4c39f46a98e7a168435450fb8e7a0d1a68ec2ff1a3943e617c8b86a1db0bfc87650f793d21bac4f550f58a52377a879c15307a943c62d185a509c6054c0394c0f8c4a303a83ad07513dd43be0da89d0a1db09cc1cd50eb88964152874d00714bd439e3278a4292ff025c4bf50e5a122152a871c22b067d43868528ef8a1bf42447f28ce721bb025480850db94b227a448489fea1b30bc41b287f70e7e074c48850d7a14e292286ac5b914cd434e2d38e61196d43461d283b313e5433e0848d42988b311439f50cd942a29b44f58b3713a5049619f8125068d432e1ee8a08a18f1d9c8639076a193021c6a18344a18f1bac83e50c58a2611ea861c0c30085430650c90bf8b72282a7f9cff314e537b66f68a3ca0cb326c83241858986061285ec3dd2177173450650b9869e281a85bcf151ac23ea24d7c2f1135d42d60ba8cb6a1670e1c1c08189028d098e1c38383056a098a858c4df1c6942be2dc89f6a15b005c0a8909f00e542ae51a8a2f17de2872854c5b91471429e2dc8a2e92a702941138952a14b02f402150a38d560b243584b4d949228ec5028b4d13ad42860fa81dea13f1c4413386aca06f055c0464fd385fa3f4a628cc51043e0cfc1a38367206d42763bd909ba12e168a84cc1ff0645425e2888ce6a12b0eac1c3426f8c5209bc3564dab829a055c6d580729f730d1c19f8fb90085424e2b6873f022618a402150918b46421c2d34dab9b560232847cbef142542365248a6717de28aa845ca4520ee2e3a844cdc51899421e0cf90108f4b2c643d2508584560d1a628c01718a2021c1a350838b7e375a840ca5d145219f44f6507f87ba284283ec3dd142541ee20885a2a0f30f7450c507787ba285283ac1ed140941ce00b815ca0e316e451b506d9ed641b42b6506f8b9a2912836c5e31a8541ae39f830105fe2aba711ce23148141a62c98ff8a0ab0bcc82a50678342350a832c3ff1419418e0038a1aa0c328ec2948a48a0bf0d843fb505d86c61fda82dc1a1033a023417e80c6a0b331e40ae505785f60bf404850559dde0ca2829c017003640b2788cd53002d362e1678d8b1e21414600b850f1e11413e55d90430b4531fe17b8c7ea09b138c20e844ca097285c50182e5070541266e089d69c8339044895047a05a232a716c2e51c5936be3068daf0b252c2e585891ea08b15cc557504399ce1074048504187062d6c626503f9ac627ca74bce9713fd40f62f1801b002e2aba80ed01d1ac140ee67385a2a073106c23c50378186045a81aca6d0dd6299a819caaf12e540c60218ef8a05f005c64e902d8b72233a7bcc45b1ef140ae51c90298b7229c2808c0bf2021409e3b88784a04b16e453a502380de01c41e95021876627f280fc56108f140766e28b36a0370fbc1f88018a03319ec4f15017859e0b1c356501587ea0fcc00c5013812a025c1fb501182e60572807c2e5173103ce09b813902ee03ca806ca1313fe39b44e8500b946e183451a5009941a14a450550078b7228ca725ce4b14d5401652d86eb14b1400e22b8a74a00333445334fff86de0c8a7feca750b9a29227fdc5cd14813fe62e68a429fef189439f4ced99da296c3068a589feb187c6644ff38b9a291a7f8c4e708993fbe4678ac311253fb603984bd159d3ab617986ad0d9a25ec7778eac9fd706840cd839a9fd318642b6856b1fcf144c5ec4fa980323ea2774c2f31dd13f966b88ce70b4d104e2a780c908253f8e6b885a719ce153a70fc1f71c3d3f860ac85a49fbf1c2c3bd4fdd8e7a0c9a7edc5690ad611dc0858d429b9b1864331413f827e37327ecc46f0cd13f562f78fd49faf1dfc7b04fd58bda021a7dcc10506e9311617e82fb10c52cae0cf82f90736351414c827688e311c43b6c5ef0bda2cac3b8876d1f06311439e80a49f0717bc2f68d5104563e0c39e82fb1f7a) (ReplayFast.packedGroup 6 0x28da773c203135d30de29a8c369cf707f47734e19a46e186c36486430c8a413473d4b998dba190a05acb99221a299c5248a75147614a483c8bc3145648b45cc8a3b149214a45338981128628642c78a0505ca443453a8ffd20f2358447d88f9177e201441285bb00ca183c3088e2d016a3862886cb9915ae1e0438391c89733400491d92351732253491e910d141a286c2e691f915fe472a886c94d173248ec91e92350b1e0d943a685b9010728bc51e8a1d074a0f742e691f91786443447c873911ce20942df85bd1ca2020a91ec61b0d92190c322904d040a07f478b523ba46a43042c7800724520dcc3a685b924730e945178a3d13ee0f742e685bf0b7a020c5c78d6f050a23e4412913aa46f186c36486430c8a413410081f91e2d48d65cc8cd30f022f242c352338f022e52572c1fd15c9428e851887f0d6148b61b282f1187a48ba5cccb99245a2e641b2923185e248be8f185a4a45b160c1b8874c973343045cc8007245248ae2c189a2a45316e4913ca2f147a27dc4e483dd1cde47b66e28b8e82fb05f40cb81baa1071cfc0e8864497331e043bc8ad70e0e1c248f6494d97321e048988ad723922e643c0874906ca2e643c0877915ae1ba45e29083238920be2bb882f033a06844a685a8a1570fd4011508387ae16e4473882311de22d450589f7178238b4253813d0b512f065198adf146d2e668008bc11732286451d8a7520f20d9450291131cf337041b989d697332f041b285b9173228f25e0d0011cf242ac5e08a19147629d483c8a051b822ec44eb4bc188ae42ac2dc8b999416249c4ce8965146627dc17283dd0b4a04f45cc8bc1104a1b0436188f92106358273cd001215639e450c8a3b14be29d45248ffd140a1814912c529244735846df88f8a3af282c5198a2f074a17342df85bd1ade1b0c04150aba002475c85551e381e20c94193902323c5475e3a6857b23ad42ae2c78e791432250c4c089b91476297c53a8a491ffa41e430285291ac223ec47c8bbf100a20942db80650aaa0bac17685bb01ee117c2308b4b15ea1e4c3c782cb0fce1ecc1fb88d9074205fc1c282570f7d39e62c790c121ae401c2dc85bf0b7a28f42e683a51ade1b0c3a68083924e267403088690f6e203c5fd87e1147a435c2e68d6112021e8c47f889111f2209447d8bbf07ba39e424185832406272411781b50c02101428f808305b139e686b91372156116c39c8e790ab9475e17885a50e7e03c47ee832521b207fc8eb40f1817e05cc07852218af6268a824ca7520f24122901ca3b147a278451792031391487e33b89e6a43b3ff4846521b82263be290cca2d0cfa27c290bca1113fa298451989cf242b0f746e052138f062eba908c7831ec12bce0f38af2a41f286451d8a75241b275c502920ba0f237022fac61f0be948260218af4a40f42944885205886228b2441c0171105480e2e6901ca40319f44f151ff839a01125e1c45b17850cbe19789e2a3fb001c86051fb86ca25dc17890d90e7e3be431390a4a3f3422c3759064a28b45142b451f794961bac52251f59d2e281a8f9ca270dd628b28f8d00514c147be51b86eb14792b6e5098a5914c6299c35b8adf15b618f28f6c3f5202a3f3400b902c9bcf379c52351cd93d227ac30689e113c647344ed51eb941627cc61a89c4a3d307ec3ae864905460f3282bccb720ae01bc26451e7836a274a8f2c20320bd478e151817500e547863188c031e292bce2008403055a060457951df97b215ba54fc297153d42b630786110f1630c442a855484df09bc856808ea39347243bc51dda3a21dda8edc77f230546ce30d81849e271bec3648f1323661ca28ecc6d91549475e0ba83d2a3ab16942a7819d202146c63bf91b0a3a71c243bb51d187ea0fcc89886909eef318c0474f2985f20fb47bb8f289107006400d8882a39f0fcc55f51cd8a5246128e5ca13141a28248048beea3931c241fa8c9ca38f012416c51c5a182401c31e86b720e1470e1cf834f05ca104a8e0c019205946fe1f78aad011d46f646b8b3d0c7a235c59e8a9113e546de8db85a4a377038c2a751b987e632428dbd0110a9d46d61f68c90a36746c42f485269e2701bc0388f12a3631bec3ba50ff8c4e131487f51af8c7a43028d6c5e50ee93c4e7898072a35717ac2d251a986c624428d3c3f12036006c00b88ce820f041c0214f13897a3c4a8d2c0e918ed468e848854ea34320f42c9492d925a1d6a8cfc57f0a91467625e8f54a3370d3c4ff51998c52077a8cbc17702f20c928cac0b301b1464e2bf87908ccb1b34332519182b20fac1cd518f80120bac0e090b2a31b0e1c1ed8146a31725ec8b4518985fe0e628c3c2c7072d461617287e8a3071d6c6d187571282338c0ba8fe2a303319c180873ea2ff0e7c1a78400a2fb283417289f8a2f7173450f5179827a38b2619c2fb186545de35a8a90a2eb45a455751739ac227ca8b2c21f010d0c361868544a24b1b3c8b250838ba2174c2df908317f644943b243bf877e07fc1798322875b1b0c1d68752a2e307fc4d7516f812213228b6c4110a9d45ae74d8bfaa2d318a40c2916900313e8601086271f4145a637f826ea2cf356c4a648e58c4e13144724665897a19928b2c3bf05be09ac0ff82a8955b18a417f8aac885f01843c688691516147c217516387d60fa43485161a27a01ca8afc6cd097a))) (q (ReplayFast.packedGroup 6 0x117c3c7885f0f6612c435d86929b6f47bc51b83b307fe2f2e5e586349a6741c42d186eb094e2b7212bcc9d0b72320a0e4c78121fa1de480d83f120a5020e04181c91406285c5328a391a66095c302860d0b722974535914b14e1095e5238a731fe6299451c852907ba358447c88fb177e155432785bb12021e8c2c7825691b31b6478d875c84af117c4128a390a5225f44da893f0b6e210417682eb15421e3c5fd87e5074223641c2827f04ae10140d78c309a67020c0e48a031a663f5c5384d33810642a209ac61b1be9020e0e4808313fe28d490890d48107072404189f324224302041c1c9026a020a651d13f23f519663e380d6826b02d409a8659242239aa32cc97f19f2171491b8b4b01ee068c6a185090a2e328c5248a7520f219640324ca3969632e41788365214e328c89b866f0e9a43a42c38e7b024e08b4101905c994714a407b874d0b0615645fb8879039a2cf4116863d047a328a09ac0b50bd617a409a849ba3a6350c0438af4826b18c472d9016810707244fb8db7242202d42c78e331466020c30d923d0d9246cc3218645172617e4223843d03fa081490181a30332023403983710b06037409a408394760d943a680831d0a480c699820309363d9c3254e33947628f42c7862d23ae2ed26dbc0b50bd617a48e98c829a473e448fd41c9839228e450b923f0b1e0c0c92285b914e233d4384877f23b92fb637289d88e6b1b944e741c9a47e17142c78bed0e6a1cdc6918975146a24dc5218a131cf20e7c91c8a6920fa35842dd88fb11f22efc412864f0aaa0e0c1c084171c6623640e48db69cf34004691c6051a46284488690c09a4739e430686050e6a0c0c691910d0f0633cc8ad4d238606489400390491a4643a470c92298b7229b2824c30324524122912ca0b145e28f4003922707ba348c5e18a1c9cf339e42f585e924724892274c73109d21caa91cc781221a368c6765225a3a6488e2dc8c9c9cf317ac2f486050c06402c5198c831cf2405a5f6d23f17da290c51a852914261714912922314d148962f585e923a61cba641c0170036320a8e9c3f3202f1e048e94d238b0601346c285f90346066469148c1802e006c00c88c0990700644674beda47e2fb46418a19221a405c50851cd8cde282280bc78319e63de633889dc9cf31b2480b4c83a47e48e45f685c5190639e47bc878317913de6524922514e939e618190491cd7001c708c78319e5320e91f923917da17a42f587811c2244343a4836b1905384691f8bed24720b942e28e1124a639ac6588b25243e288a735ca491ef228aa708c7810bd617a464182e5073e39ac01189cb157e0f5c7084e6b85ca1e041cf852924aa47344f389cf1cf239aa8e6d257102a0c0c6d186712399495e1cf82e50dca24244e052558f0233ca641c2e513ae32741cf8e110e12320a91ccbed1476443491c8a3299631e0c65852538b06334a91cc78319e6319633889e097db1d3c860830317da001c91483730b721d3c181858f24721d325f6c5c50f0216e43a4834905ca28bc6328bc912ca249c4ce83a5139206d46798bed13c216fc2de8e931c693196299845f18c92fb61d2881d16e61ef4448883511da18042048a910a360b4c5f6525197f61ecc55087ed019e0c4c18b834b03e5493e3f388d8a49b0f6c716523f816a28e42dc80b5060629c42c780b5142e48fc92250ad8e6a42b21ddc6f10775486e00e921aa07b179c81e4f8387e63e0a595c1a51655415e7e99056a35b1b2c5524fc385fa3f0a786c2fd1e192e3638591ad0c4206c45c687750bde029416386b3202e13940448f0f0cd51ea61a687a8861f1404187442f9b6a10ba746c0a11d1938461a68e10874f11841d3521b85fa486a0f8c02b03e1447e179911e9f071c547c14b2b81262caa7bac2f31ee93a8e1798ea2a0af0be482b510580e244128dfc5e50b45019e1728066968f08ac5a350958e2246fa80fc2e521292ff63128bfc9aeb187c6ba4b0386a62c0a4a5c22b12952b9e3148ae69d9b144c80f44c1812e1302269c4d31d992dee30c8b7aa16b0e3c85a4fa78ee63e9a48ac41d1229492e1ed81af16c9492604f80a10811491e1ef86f50ed1491649f897d14ca28e45238a0314e63fcc29482e5073e0f746b088fb11f22efc40288250c9e183c308904b0b7623647198db6a487173468f5241958e396c565523f816a47463bf91d1159546ce36491b2a47702c413152378b72281291ac2e50b720e7c5618a70a463432c4fa8dc1138d48b64fa8e6f138d452e30d86d122961912424c3dd19362124716521999da2102909c0c304063be2906c7551a8e00428a7c5770ad6453c2b451f9a4322982886c783159902d690980b4a17f1ccc28585269cf3461440a494d8fc2051a417c82f0e8d02d68868365221a39e44a690bf1c3244341a480b50e8e15ec4179003239628649068a3aa397400c66885b91416272451b83a507ba06d48d0482f8eea1de48988709105d42fe05a85770e8e443473cc781217e286451d8a0514ea444c83c8e78a17f44341b490031c92001485f510d816a1d342bd9231221934ce5058a35139228f451b91ef074a0f7464d81b5234224041ab87a313c210141018d32a21b02d43a6857b221a3b3c81285b9241a2862886c0b5129a1d342bd8c711476282c51a89f713920e940da834d1d9e28f470c83dd2342) (q (ReplayFast.packedGroup 6 0x159681281c917820da417c8cc915c61d3463385651d5a15bc6998bf703fe07dc89580429a67384480081c906d21d346998ead86d233147564d3383922b8c8128e11214e28cc51d8d3313ed429e2dc8a5f207b19bc5154bc186d20be462c8bc0a04b40940e4503193ae28140da902d81a6048a1c9c61b026a1b2482683930b4d409617c83691992331430e861f1096256c1f590509fff31344e14ef1a4622822719caf501122d2a163c56322ca0d0c1a2873d05f60bf41fb82c7059e38cc0474ead8bc6179c2b180870f1115962bb856517b2108c3c4821b01212a6e54d81d9068d1286250841f08a137ce2f185e7003240f2662c2f907d233126a3c75d09da3d525c0c6011702347a07ac15b168a044c1f480c7072e05ec07a4b7d96fa30d2691c3e907d6021c1a14c65854e0f5262cc10d15f52f062bd8df31b7a0fa481e4b4585f237cc086836b1b7a178c7ac8ef8925b24b43ab4ae385f233241b4896f0c52212c4ad815b02260fac5a288a981120d0a425c043008a0d0a12bc4410c8508c662c8d1e839308c486b9211039108c6118884b04ae28d46328a3284af1d0404188a904ad1ee67a88b4c84af0724908825704621d0404183772002163c3dc484b84620724908825719da1d0404182f31a1a2b8c51a8927133a28cc51e91ef146e28ec1ff86b711f623e42de85bf11362cf43d8866f0ea600cc5e0839d0f663ffc42581e1081e18e2686c7810f5d2b8e0e492112002163c3a0808306ee07241188257242233cc3c087b98f7233b418185b90a52250c53a8ffd130229b481a8ddf248623ec47c8bbf0f62193c2aa8695016e117c0e382ee8f73454c67683030b7214a44a18a751ffa26e45369035074e1d8c6ef86bb0d7223ec47c8bbf0f62193c2aa85bb016e117c3d98bfb0f72216c0e38c128ccb0c841cc42578e82020c0e4825705e618a41398d471d5a1bf400c81590732199477742579a1a0724118862724221d0404182f304ae2b8c1f48d2295c741441f5810f1695095e571808f011a095a686c1c90e82020c1798d0c9a8f1bfc1388eac9a1b39dc4b78045241108c60e4923304611a0e36d8d0c8463072411886829a0b01b4102893899af3bbc0398153223d1a0e3a0808305e60d9473d874d199218743418587109a080c102863f009e3be4017911b223e2aec7778d670a4a127a426cef10db6351a341c3651cf6332430e82f3109a080c3418ef8909b213436d83651cf6417432580df12e6413a118c741010607241798230909b0dc411bc2f31dde3bc4192820501ce01ca118c61b06ca39dc4b786c91cf62e4c81841c98392213486b41c9839208c4886900084631d0404182370dd208c456b85e90bd643f45a6c0871a860be466b4231846216e43a08083039208dc8868a7521f240d2455cea504ed08de11b8741010622a61f6878122621de42f58f28846f08c411b884d11f60ffc812484da21a0722341c105223508de11881c9214e22a411885b9039208c434186770a5240b4316910d0a522efc0ed8871169e0d2c3de87db00ca3ff44eb8b4d01f2341406981b50b6e10dc0918847046e2a841738c6e8d0714a4816862d0e8244345df88710a523ff45a68bef1a0a16dc3418437109a22aa454c23103921d0404188a90b7243f43c09131193a17ac8e48ad6a05b44345df902ca14f443491b50958c063322816cc3d24393d462f58df587e21de2118c1c90e82020c1188a3491531df47a8423193ee443451d8df5147a173411888ed11f62a441ff86b523de43fc30d8e5b1cee40b2118cdf5046243e48f7423191462efc3de8df5147a17348868a3b076625944ce892707fe23e447f8901167a22443d18a910b7e16f445489e1069619dc50e8c3d139206d474988e31aae180460282d504620f8421790ad0caf13cc32b48a9a21a28ec6fa8a3d07fe23e459e85bd0b7e2a4431688a90d6a1afc51b861b21fe39dc32281f9119d22a611788a3177e17344ce89270e821e343db88a911761a0c362845b16da157410880f70f1137d687e8781226237d464185eb0ef1414e0d786009b2330d46c88e168f130be43c4504998ce39da76ec7db0f7a1ea2735ce6b0602056c76e4e6b8e2209c484a86271c6713143594df587de469a0e4c741010607246dbc7831d7107267358e33039236dc52f8a3b14923ff42dd852914ce18144dc8981128629d42778097012a1d04041858f05f216dc8288ae3206a29b43b18ddf11f623e417382e9177e1ec46fa4db7a1ae16e46db4ae389861bf44b78ae3012136de0e484571c661d040418a35146636dc26186fd05f22b8c4b78f09012138ce0e48741010638cc2fc897f033e068c0d28cbc9cf30c046a28ea5197e031a65ec2f9068232f41a34e339c6639ae91b89f69c6707247198a5f147629247fe85bb14ce29d43a0808305f22aec73588fb248629b472d896f119539ae55d8a3b0b6e0be43028a490a5226e44c0894310e21ef45df8e9d100a01942aa82e901ee117c5508bfb04fa44ac4658f5906820d241b58eb70a862d32719c5b91c65396e3b3876307ae1ba45564e338392115c3a08083145e28d45198db705f225bc71988f9167a2a4435a8abb205a45a413991909c672e3c1ff83d70dd22aec55688ce83931d0404190fd0f0244c40e485eb2222327400b91c083931e0487e877907e2072464e4df58aaa) (ReplayFast.packedGroup 6 0x2a64797864298a329943378a5c95ef17ac2f48af715a23f947848c5108863fd48c84c51824a17942f585e907da0be46288b249823304453152038e12220c336872e95ef17940e4854f0a92162c7e5812f15ed47ce16f8251054a1cb280dc2ff003209b480d8394a30f0db479250c993fe0eac5334cbb8bd617a469d80190c551c4e50c8e6d1409049609285e50e2618643808d17031e461c89546a58bca025c23b86a521911c4e38981250e02345c2f285a308224752389c1250bca1c4a092d1f3024a186439f8701197547f63bd83f304463cdc2868668824b47cc09285a30822475477151fb8c46189404651f38bd617a43808f3723e611e47f651f38c4638528f7c63d142241ce33d89dc8e2b1c54110866320e619a28eecb3d104a2a448ebce2d1431472e3118cc8a3830bfc4314125824a337c208907b0bd217ac73c90390e023cdc4b38f09011d337e30c84431fea337c39f4125824a1c4a4b9c62312e51c4e6a88f810e263f845a64cdf86024452092c1c90bd217ac3808cdf1e6e1dc42a785490b160be411581249ed729ac52e86b714e1126e33c867b13bd07267b2849b0bca2bb40e48f6aa35708843344cdf99be3cda8d3c1b5139d461e759877aa0e7188c23c4b8b8e022b5a24dc49b225e3b3c1b483651716186473b918722292e2e767849b171610448d3907b0bd217ac81c91ab00de169c87290730e8a3d6a8d5c44f1e0a34ec38a8e5ea34f104424d912f1992188c83d85e90bd63c248c8c08f16992e2e1b2836b093615243a28b8b1eb64504898c5eb222542161f990849eb70fcc7ad512f85f63fda864c5a3224644bc8b7449b8f02126a858c3f30ef53dde1a589c09e2717a42f587712192087c1a2833f05fa25aa69dc5e90bd6006a020c0170036010247bc1b902ee152a359c4110d661aba3dcc8f71eed126e679849b178a17ac8988f2909363d947898b248d67104444486b2893744c46788dd51eca460c8e98cf30f72126c3bc85eb0e5e230433b8dc689370f5c1fa8fcd202a1cbc00b8893193a008c78a849b1b8e0d5c4628831006e21145bf83a50c62183441b883505ca1ef44028b3d0c7a3cc469d85332161436e86d8a12a30f110c6f74b8b8bd22e2a8c0d14f214e16a28bac479215144d6111836918c2342a7a8c70f226a1e047a8516582b246aa89ac70f014e1e0487e913122271c0479b42278042006423c8715044d3bce38a808f08d2259a6dbd197037135461f78ef292e71c4c23986608e1f029c889870f0c461894310897302b2069476a49739b6e029c38786250c46444c4b985e3208e005c1f48d5092e725fc82889729fdb08ac3344f5d9aaa44d276ac093011a0c044554e7997be0062387d113014e453c3878bdf1eba0062387c0a72226453c6db82171daa1be466791471fda054c3878e79222a452e2628e608e1f44ac3878f369dab029c8898b2b229e44ac8a59115002e3b545d6514ba29e007c8a5514f8a26145c33045a18b42109a8a5c5f91f7a42a273cc1a3034a39e2455c8ab07351c3e38782710d662eb42628046a28f09ac36786ac9aab01bc6aa512f8a2214345fe512ba152022456c8662a23f1a4c8a38764a22736dc55d80a7208e444c3818dad0cc211cc1148090a08f188c3129046a227029c8898bdf1fc20062889cabb2226029a88ac045008e199a889c5a30b4a05648548421008d444600d80190ac93ed604b80952246168a4a9cfb512a543ce1b48d58a15b28cc5208a611ff63a1a854c66718a61982853c5110a1a19825a2d031168940ce8f98a24968b350c5a2503186d23312812c2ff225e0e541cd829f21e53db630686949d5b12e42764e678c3a187c0474e1b8c3a187c0484bad86022eb2592cb251446487c52c4e1985c20a5414f83949a930a941064b61804237ba5a2c2f906d21e240448340961f2e6432184e500e51dbe7fa82f91992187488d876e905f060c20141c98f023522053c1c9014e17943c0882e95e7034c18b4a9ba3de28d2496c93b12f226c455148a9926625c44d48aa28acb011c021856e88d738b45798380872704341b588a91b790b1e1fb90c8816b0b7410f824e814f0b1c0e480a7016a179c2f183651c66158c3a642c7814e02d42e281c908d60b1c4968565222647141c99002925b11ac05381c90f06384459a8b61164a485a163c1c9014e02d449682c7014e47f2163c5e70bc60da4163874c925b1e0c6d1446b8392029c05a85e7221a11ac8fe8565a442483c2dc91cb13920d344fb446b8c36386409a86c91cee15dc21e91748727239c58c8cd11a3e41c207ad1870731029e0e480a70aee1d342b282f919920d947b6839301ea12848c0846b08ce011c7ac8a9b0ace168c66684c909c2386a07ac2f90aee187430f8aaf01ea453a1c9c2f9039215dc571896f229e40cc07ac0f51be5029e2b281c9014e0e4a332c7330e520b0c17040a785e61cfc5a283652436029c0e9884b0c3a436465680f10cc90e4e6db90031cce0e4c6db8565199224b451a89e10cee28724cfc61d0c3e233a496c5650b720be40e48a0513de28ac81a911513ae0d2c024861d0c3e40c446587d702b6044c07a8b19133e32f21c9c565072624b488a85b9146a2c3c5194e67839215945a2492d8f0624b22b2c1c90aca34ce2bb8ba098cf1adc5004bc1822a350a2b2cdb70aca400a571c2ff1ccd)))) (q (q (ReplayFast.packedGroup 6 0x2b6c5384c77824a03147be90df18ed3df60628067213635a60338f80989315c4624491d8e86466c48e8cb78cda27f25ccc2231e752d6e88c8b5b13a924763368bf9139d242e13b89aa854f1c2485840c580ce2ba40924067824a019c2f485eb002e242c3848ad1018a11147f28f0921ca054403982db054e35fa062c5e90bd6019c00b812512163f9406180c503923d0c137490b80ce318c033891d0bd217ac00b81250e12007c00e890b0a9e038c8488a990992192c03885251efa081a137c3f304dd247603385e90bd6005c2a780bd01824214824490b803e476c0ad8f0906020fbc1cb8d550991019e2f585e9024a072448584490876019c67a80870032220c023866d161a1cba033c90b00ce049421d808f0bca464c5cc490b80ce17ac2f48125227a242c69d80870032011c0208b0d093e14940398cb7123932ee102864a923b32ec65a490b80ce153c092890b0bca25ac48e9091196a0894212808e923b0fbc1798341068e0c7c162839480cf17ac2f481250392019c224891d19ea220c33691130e5d247603381250876023c2f2891d173325ac112c3f3044a0bec1a3491d80ce049421d808f15a215fc87287090bd2476c1f7826d044a4092033c5eb0bd204940338d3b0032011c020849f0a4a13242d3891d02e6153a033c5e9024a019c7338e370c8e1a0c5cc857f0a9e37e46b485a70992008410385e90a9e37e42d384c90042407c13d870907e6440a80fcdf9172131fe1b3804d016909be797910e80cf1c242f491db024a07242a4891d04de153c2bf806d019235a40b985a7099200842128421172209ec72f8c7f1406285c5388f6b13aa0d340334c7f8e120fcc8818f40854f0a9c1528c7ea03701347534f958bd217ac00b8711024a188455880c11f2a152a60bcc1713893e5624786609e5f0fcc7e74adb95b62812796c06f097202340ae4ae9a33e4502269c40f15d2134a75eceef203536ae8ab80111e592a1e2108d66920b28648c28a0488ff29b43038a5e884f11a4213426f80de111448e4219a28e395a092c12504321bec23f8c51120a186c36491b3026a1b4c32286ad150e1694137887e98a316442d185a5097a05344bd8daa920b11fc092907b236d11fe10c91b5024b072410c85e90df6049423f8cf514ca28a433b866f13da297416e861b0d922f84396447f843211fc4828923a40619cc33a861b0d922e4c4ef490588fe08640928a250cfe19e44f48b0714b117d67358b4c88ff08642f4812523b6179423f85eb0b8a17d44828c5123224914342858f055619cc4918999143e27d45048877069e0e7c17288d711aa46f492585bf16e620945dd8c03062616f41478e4d0f6e1e5c40187e71c4e051c80f4c518b1e24dc4ba89ad144a290c4ff8a67142643243978c5110ee1ad446b88d50b7e45a45b988251776023c6018e8b0b7a02b41478bfb0fc2463c5504905a1fe241435a920318a327fc53391bd10ed17d62f585e90be92ebe15e872c8beb39ac92c44bf86c60d0210cc5f5039212fc5d78a7104323af450b83a518a132de10286dd0c9531460e48125228a15d44ea85a30b4a252409e856f0336030c8088f95121e345c1eb833506760c945adca0320962d6c6ab45f59d7a314410c81250392168c2d2912721be10442a5858b0bea410c1b1905d05e2484a628c1c9097e3af450b8a0305ca2ebc1e78a71074a049451489b5127e086429e85a30b4a04f42de85bf18a23cbc86f84e30886339c84b854b012a14142c581192246057465b807315320074056827d0e5a1ecc14e82df0f9627b488380d906963ee418983d7102a208c82551238392049425f8a29043216946288f2f0b46054473290429d7b12fc0e482190b4a056475e869121e31c1c7c04baf84321dfc5d748c987da23226c0c2df03fe0942464c2f91f023a9438487070b9f05645a644bf843204942d185a5129223242e7856f0186066c6a18f95097e3e048db8e650821225602981308b9f173c0e482190b46225486f84110a96162c6c08cb50c7e41726c0c5cf112a08642d1841119ce1414271841d212e476c2d2813d213a0f5c82b8e650e7e12fc44481510e5a01cc16982df1b261d0c46b88e1104a1e8c6fd90831b0227ca841d1dd0ea210026fdd1d7140922562e7821923aa225256dd1d71bf621da44ac1c923b604942e788950432168c253921f0ef61ba43368ada8b9f08642d285a302a6420c208904f21e22a642e750838432168c46485a502b2448c0a98abb0392449c8418a990a9e1524587864b1bf204bc39e911b23fe0d0a841c2190b4a056409290831f01480e336921ca1071c1c9014af783f601cc3ae82a30c89232610c85a3012e339c0498ebd236d08662f585e90bca04940e482190d222bdc7978fe50886112c29390831532054473288c895ef31445144219824a072457b91db0bca48fc44a90df1fca110c22585eb0bd2086492cc72f248b19cc46042198bd2149c84186b5153219040a8808f043205d417a8328843348248de87430692364c10c82dd0491420e384872d05b601cc0a88e672106023a44ad1270a9e1524848858b01d20384587861d0c3e21ac8e18894a47f0494908523d8cda220a91cca67246319b452f5211a422487a912c66d14c5487e52c921d8ce6288a908c66d0cf22892904ca67232319cc5154f2f8a9e15242c580e901c2) (q (ReplayFast.packedGroup 6 0xb4646b88d511be0b445dd88912002385c6da9229163e2d3c294860d108216e405b82e301ee0aac50c82eb07e630c41a080fb06c6275a2e7c927133a259451b900b146a282c51d85a10e860d641ad89e118fe27222d0c3a511ae235459e8825177616fc31e86bf0d7a2fec2d088410aaa0bb417585ce8b431f8439c8535186e097c85941e38062473c03385e5044e020c15487090b8a078c29482db1b4a1d0c1a48c7f1e2629e216dc8d5200248a430685b91209099e46b89ff14260b945669218844f00c47a5902b00623d2c2f290d7055217940338709044e099c2d082db1e81215633690068e2b28d42fac66d1465168613385eb0bd2399c3418d051d7a335a113c2a90bca17ac2f482271b4a1d0c1a48f2918fe3c4a113c0310b8a019c7a581e30b72019c7a580310b8a078c46a8bbb1d0e385c07b84530552299c3368a5f0bd217d41f782f9044a089c1a3808f058a10f42d0839a83c7249c4ce8965146e402c51a89f714760ecc1a7887711d2235c46a88e10d7e1af45b98bbb0f4616fc3cb87b717f61f3440781e30fd2155417482e70b9f117c55041e38e7214d461b83110626078c06c81b515010aa601885e500ce173c7eb82a901061c5409243cf91aa2eec89b8bef20010aa62e78fd7055240a401885cf1fae179486b82a90b9e0bcc1f78fd70bca019c2f485c524220f3c3a183491cf621545d683951cce023c7778be10db611047564855858a22621e7c529079d1ee6512869f8cf229621e7c8d517760f3a154c03100ce0aa22e7c5e500ce00c42e78083024a1a7c38ac5b924111a7e38485e90efe13a41608abe8b9f019c01882a91e9640a40188f4b0bca17a486b82270bca1c242e782db1b49173e0188f4b00ce0aa446a8bbb0b9d17d61138e668b9f17942e28529079f16e484642db85f2087c7a442a99472049651a86731439019e38480670c323852033c0310bca17140338fd7024a2f7c77982f704ce0aa4814822b1f0a2c341a484530e860b4646a8bbb1d0e435a154ca0b14760e940e483491f09099e38483ef02b62eb45ae82bd1dde149439684e51e1104960338fd7006217a42f28715024a099c52e829b9c1a279a133c26704f728e451b8a0b1466278451d8359074a352a092c067006217941f78abf0456049444c834906c600bc5ae839d0392454c01885e507de2afc11588990692019c0928363005e2d741ce81c90bd21c54133c49b2051072651c8a371466352c51d40678bd207245ef8ef3003e089c033822b07e60bf47dc406797be1c2416e82212356099c125849507e6440c033872c84cf1c24468820d05a20a943b8872a844f007c1f7815b06022afc7ae80f4839300c42f285eb0bd2089c38a81c904ce0fcc55f90811b4a435c46b88d50a522cf48e2847f120909be33c8a0884cf28e45058a3313ee37244f041c987de0be41158cc90c463ee2099ca39146e28cc4fb8a3b069e1adc38d412585e24212062d18511a901a6303918480cf0a6c13d40418c420792018c06700621bec6288041152e0494099919311263c4400c859103921a446a18047162e008c8ed8c9d108a00dc418835b018a06d43a188d711c22cf43d180691e2a18f42df8b7f0b7a3014105c78d07b22152099c067152e010401886fb18a218c48ed8c9d03921a442d2813d10ee235c41280691e2a3c7c807406980ce00c44648e56808300c48dc8066806317ac2f485e50b8a072409280670df600c40348cf51a763cdc6a180190082359c062889301d615fc47b8132818b00640208f370e5e0d6c0da874311be2244300851b093e112491e4069806204940e4806722be1bec4bb8069089210ec04780e519423e542a58499018a05442d3869f1efe3d0452e8a650ce227b2062c97b00e60b6c6bf406992ee39ac2f281250a9e318c3dc90911de62a1a018c069024a031421d8449039217ac2f4806719ea005c00c8031110501a60338069193d06ee39282bd0d5901a62f5812500ce031421d82670376476c03483cf041609bc56d85ce84df072409280670bd6031421d826722be1bec4bd807322d235fc84f808f0a961cf405e826e84cf3d0c8d2918b011d082e8af872505b645a4039808f234a06ec56d40c580d207242f585e90416031464f8066818b01a40e485eb0bd20314105ccf50c62470c78a40c58ee2476c03483cf0bd60494033915f0df603142fa897b00e645a4133909f0552186c881820a95b7054472345f580ce01a42a7909101c613142e7ce69011d031639282db22d243fc03991bb011d01a62f585e90bea019e0348067024a168c2d280c50892339c04a85cf21be2b6c63c9043121e0bc465a81d306512b6e86f85a5024a464c2d18ce71d3e00bc286909708922ff47cd8f3b213a0bc419989108b9f019c2d180c5212e3e02062c069024a464c03385a50b46318c89e8ddd005e031438087090e0e173c8ea8adb161e187c30e8f2d22dd2b6e1788cb5068e10940ec862a818b019c6b491d50ef501a60628067213601a248cc04d123101a60628f7d21be476c092843b0892072403385a30b4a339c09e8095012e148c74f8c77005e415c84e83d715b62d6c034891d11ae238459e87a31822407c0368eaf02a21cb404882d305c2086c1a18349210632da80fc44920b101a62248b990a96364c6d288d711c22cf43d191ef0d6a1d440348d7e95b7) (ReplayFast.packedGroup 6 0x2b6e30c8ca122292b3604b82e085a3329c38182d08373186432187050e062e4c682843d0882006c0298073176a0d941789197159a06e44698115034a2d2a566c109159906de08481b7159b039c0984abf8a8e416a0dccd5f087a161a0c9cea5197e0e5a0bcc179032606e2491cf5512460e5a54fd09900e52a5e2b98e5d15d9128653084a1152b19e453944a18906128451e8a6110e22a5c0f681e703de27c454a8a3d137a26144a38dd90b7636a254bc871147a120c25087bd17ae27c454a87391bda14ac52b8f511742286c2bd89d918de2bcc1a483ab185a29d254ac54501a616e44ec8cb114e92a1e1028072933f07347af493d8db22e72491c301238124860f08318923b2d9c16b80d10f19243e2fd8bb6920b16ac51d485395420ec45fd4799834617ca232c79910a614a470b85551926002c23245f38be600c42fc48f78a5614a451f48d1949a04a452048c983ee086c12648c785aa0f6442b45e586ca1792462ca570dbb16bc53a45e585e244f407683270c821b747418a690bca0d940768fdd0e2318fc2a746dd8c321b743218645088607f465088c68dbb1b74320913c8dbb01bc5d184431ef60d9403145e5945a2e4c33b89f08933142c321809705861264394450b8c86142c399849989322f82282c75b0e321d7225aca9f1f41128651e920514c10cae2f28a38854f1b3c4ab872a83c7350c04381e2814b3f7c1f980a4848b0fb43bc40838036005c00c88c480cf0e7412f83808063019c04180311716029a0aec01b22e9055e21084788107020c0188a392052019c5638083054e019c3488eb31595020e041806702ae3c6468b815d048a2c5c890833b0e7d0b6e36e872c848b019c352415d8e22019c04181571e32345c2508d53096a0f5c0188095054e33343528b17237e3eec08683350a0a0b6c24f85a5009e04f4808890f02ba3abc39682450656247446b8b3d104a47146fd46a58a1a168a25ac0950d4a12d48df471182ae019c87844a182ae019c56342db806216348a2420b82163afa0abc067054e020c16d8eb31a2e1de42508719022a2c5c2b5820b0e22119c24785a51fa6192c0ab91ff068d082e0418067054e0b6c08a8b171d661284018820b1192119c2d28157008e24847a048c98e2a480c86a471197b22e9432144a18106019c15382db1d663b8a16dc0172221082e0338aca8107020c0338d5300ce0a9c0418031041632442c8901507ea40ba052cfdf0e1618841fa80a48417019c8d88082818b051c1c340838062020c062902a82671c047c040c5826616e4105808314ce1c4406287430cda315c43b835914be275c50289ef196a479406f8e1a818b019c04180310266082c52480c50e220254533852911ae0b6c58f9231094223242148545019232d431f85a320ba1434282904d0b123e4a464ccb51c3616942d18151096a2a6465d8072894312848f2471181060a9c64e83f50e22315c43b89d7097e2812388c067054e020c0188133041629240628c9d07ea1de43bd87190a520b6c81d92390c96190c0fe82030c3a232c1168fc2841704cc2dc820a8beb1894488420b8106031415380670e021dec1eb83f5193a25cc105874311ae20942fa861918ba460409e8dfa8beb0a9c03387010ef60fd464e8f3f0ef60fd48fe8a9484170d6c1a7835913ae28144f78f9b0bd2450a099c083018a00c42c78927133a25945178a3b146e282c0998a35201616f42df85f504160d6c2d0c34f06b227244fb827b93c20bc413d420b874a1d0c47485a10d7e082c755427b8406461c82e80df133d04ce0188a3b14160e9415380670e021dec1eb83f50fd6320c4e481330c32429c54a4133826609ec133cf9b172e04147c640c5854e019c7c0870722ca2d32041c06723a20a9c03380c501062b2c56390aa818b2b2c56383f5202a3f3400b88c48107020c0338ac704ce18340188067054e1c442948fc51fae490456583f51e2a031443b471195962b1c1fa8c8284cf019c0188a351e9614a43bf8fd72482099c43b4297852e09da30bc20306da0c8a25fc2f1021212fa2f5c03f007624f44b445e98c4a08746d645e5945210c452e45cf874a185a250d0110b490a9e03382a6879f24e41008072810732cc033c0310bd217ac03380832226029a168c6192151020e2f585e900ce00c4641922300ce17a42f580830e5e33d400c8d3b002e211441880370bca008c0188c830b8a2d3478a8fd70c620b9443b834f073e235c46a88e124962b0c5b98bbb0f460c4c70b8e87019e118464980fd07b21f441438db283c718c45908dc68107019c2f4913080cf019c04181e3202d0aa601d8c9283c700c405386210bd617a489540838062179415490d7006217940f182a900ce39ac04182d120020f3c3a186730cea0d3c47b892313e90f3e01885c50bca019c73581e301060aa41689001218214a41e7866d0cea16e452f88d1227e48d450242d1806217142f280671cd6020c1f98a350ce619b433a8a1d146627843648c7f1f223dfc4e489f70a362fe40da8fb2855346b40334227809e12820f1c0670e22188470a40678bd200c43848067014e405c3c082cb05821d1c33484e909262f6a033c5e50062019c8e790d680cf019c2f28031044e020c15485c50b1e473c0f185cf05a21d0c464867511ef315c2dc88d193de31fc4eb48c998ae0d644e88c7f13d1))) (q (ReplayFast.packedGroup 6 0x2d3e3a2856a969b0fa476f4b0d95263dca567c3f107de005a2f7c5ef002d038e071808c955f16443fbcabb0119049e694819280c739ec17887f700c63be409380bd214a2fdc88d84430c8d018e30c8ba30c8a13ac03148cf84e6462237ac6f507c61d920fac1f5155e428224ec46908761272465c56d178215a2460c6450c8608142258072912718644354883854a0822435d14f21511a7631084e51e1e1a72431cfbd0cd6024404448458ade15ac237858c81230694677408f8c323c92046c08d0122023c00b469d8d3a1982418c14d0b4d1e6e111873a8f0f1c1438180168e77188474447358c422b3a397c5ed0bde11bc8d580168d230d8c6de46318e022e222dac6d9172515966148aff120d078e3c58e29081a151207fc3f307ea2e6400b4087809a30840868c6b0332330a041cc75169e088c53f8ad903420d0c23a8fd2808f1d8c15d8766806f0fd400b402395e61fa440a8303073e0c440119257221500964f289091499008e39a8a32803713ac2a440198a92152c2758c42802f15947d480190036005c02380230e5e021c5864023858e1a4401186751b8d008e00c801b002e011c0438083110616d43978c110f36078c2b28fa90036006400b8025058e1a443a188e10f46235c5b98287104a0c0c01889a7045e00dc0118531169a21ac8f0839f1c5a210418980b10f0d008e0f182c70d2230443a188e10f46006400d801710c6233c3cd85651f52011c6a1802301fe224c0da8e6d1f6e21ac7a588ca8b6b186433341e3845e0b1c623869081071e6c2b28fa90062269c11782c70d22006c00c80170106327462881e311c21e8c46b8b73167a21144188037069e009414383b315220edc2da83111b061ecc0f38df11081020e2b28fa90036006400b88630efe3d843188025058e1a441a7875b073a1e6c01889a7106200dc7a58da310d6020c303874311ae23845b98825108237fc3d1831306220e0c29c8d5703ce1cea431c5651f5200c44d3852b058e1a443cd822f0036006400b80371a86021c5a6886b03c62c841a78025073e1d0c46b88e116e621043d191e106260a1c46080cf187d1e6e4318c9d0aca3ea4018879a90c715947d48b4d058e0f5c2b28fa9045e1a446a1801b0032021c00b886b068a078c1a38367004a0e7c4318fee987f1e1c39744b38a62175c6dc8555082a12ca608c22f03c52bd61a7816c92a732a43344565858e1a4462889530ac92abe14a824a92a7235458c89530ec230424a9c8d516321d7c6a18087216e30fc3b34565858e1a442b28caf18a1159600d8019002e17142e685648daf1b5c3ae48c18c06006400d8017008e021c333484b920e175c66346e589ce01c433242c7802e006400d86e5208a008c6a1808715ea18c42f982c7178a00c488980251eca020c4d3872f1182183429885c71e890b1e6318893036a005c00c801b0dca41140118d43010e2bd4318834d1f520b1c1b489531096232c4318c7692a70b1c1b48fa918c6224c0da8d43010e2bd4318834d0036006400b87830e8a327455780231097001443582f9068e0f5c5c78dc51f6d1b9600d8019002e233c372878324451b9600c801b002e233c3728d43010e011c42589530e7a411c63bc3471d720fda425c0a7134e006400d801710951b966a1808715ea18c463188930036006400b803122261e047948025134e1cbc435852b0b660e7c46586e5102a1fa43068da30105318e00d8019002e0dac16380310f02269c6ea884b8b56233a163c01b0032005c42582f9058d31463a18359188f0d3c0f14c2d8a66184c4204c118036006400b8767171e17142b2c56500452f7e1788f2495bf13a456f82a09783159c0d190a8975b453c85481a30ad90dc61b882f1190a36f40cb8db696b70bc47cd8fad22690cb6199832d104a2dcc1eb8c03073e0b940f083810626094c064905b0c4a077a5a7ca7f08ea088c30c8dad18ea3c3488a82fb1a1235d45e04b4b8886153a5a3c9a5006226f256fc52700e20b824b5c1b9006206da498cf3d1a85234683288fb11f224043ed87b10f4643344688adf139e279c59b8a1091a3275c4f78c47145501161b2815d12d62344498804523f632d24bfcf4d149101161b2815d12d623444988bb50ae6395417881171c660d0c3818229008a11cc4b348d186ca25ac72a88eb00a22ed42b98c2d1d9e0bc40ae8f9f226a088c7b980b51b02387c1eb81a10c423e3407b80c307ee09dc7d29051073219a46c6839d08a625fc6b288d10ece35f2468c8fb11f22efc59e863511a125fe5248f3915fe15724b5c365185a3b3c1788bb502ba243c4b5897f226a3dcc5a780c31f1925fe4878f5105e20d945da90d9024e0d0c5a5897f045606741fb497f921e3d44178836506862d2c1158cf90b4925ae1b28c2d121e3d4476782f1176a05748f18b4f12fe25ac2b185e7168e0d0a4bfc36505e230b44878f51245d25ae178836512fe33e465c8b4b0452481c00f896a969f3dcc2d285a70ac6143c3cc4b1785ea3fda587c5cd171e2bfc7434af39bda00c4576caf311ee28ba56dca11143218d450a41b99a4e29d20dbca4d14aa1adc528415d82ba0d9473d415d8c322b6c00f8aed176a0d9417891350372329c6e68e3b08ea106c239822b0b0e014c321815d036e2a620dccb9515b61c640dc4af391ee3442576cadb0c3234145bd844322c1) (q (ReplayFast.packedGroup 6 0x148c251470f9bf23f921b9cac506e63a145628373014e00c43878b5f16ee2b945cb83f70e7a342a5bbc0970442198c3348623244211e25afcac5014e00c438787050f0e2b9601882230ede33e475948bd917a2e22562c0a7158a2b94106c36918e244bc0288e95041a2f8a57ec36904463a545f18711041b0a741064ae580462b14018870f241e16e49138a0a958b01140534a8788ea259a53bc17b05460c841e649bb87e2005a4a2c39901ea09da43ac023121d20464088f77138520461a6835713b51e0e2f68ac48bab172468f421d843a2bf22c1c4ad1e9d06c631081b10e16332c0d285f31376144c5fe457785ca2042285c9df13c62fbc4f4410f92122ddc7374023a21a1e0c61386cb1d723d843ad839d1c221d243a38349128a142c2bb858300461d7c8ad8ae5021e27e40028a0c821f1d7c00389f32012282c6b1899512ba247c4e285cd1b22034c07c80fb0632205440e8b1917761fa44d98875008e3a1c17381e31515008e70887831ec21d2461387470a16160c2bb894506923ae437086cb221a008c0188ab305c2043c6768a87190e19c45e38a4e8047281c5308a6f1436181c011450b928a1e0c3a387491c22142c1b58587221a17548fc450b928a1e0c3a38e111ec23ae4886875f14ee15ec5af92170cfa142a5afcef1143929de3c1874906d629da572cabb0c0e001450a4a778f0625142c38746928b1e0c3a387490692384461389410eb60e747b08eb902c61b2c88691830ae615f42c08a77128a432c83f8ab7240241dc1ee83e113e626544ae891f13ba2714572883711f6249447185ad1da6381255bc3dd141d29de70887830e92309c3ad87470afa0d2467186e10d961ad48868ab714ee298255bcb5f156e27c453bcab305c229dc56f870116492ade7b08ab70cfa27d255bceb9164e07b43ad839d19b22adc5f64b5f8c0633b43038a6f15661c045af8cb297db07b4615863896bf453c56f49458ebe36344a2876695cb1ef40f68cd9164d27065c789e2928b0d2448087a315ca25144e08b2793ba19f450449c1a45a19f473789c0928b25145084ae59ffe27ca063c0c701192aee5af89fc952b1ddc0d28774951f005c2f9870915ad2a1e4fe8a1100470b940114a779a9e2b1a40bca1b05ca281a087cab30e0232cc40b8017034a1dda021c10f0085142e4ed89dd138248544f044998a16126432248bd8aee11bc54785171195214e4f586b713cd208e22186489037005475b8853063118562eb8d608bf327e46d385cd0062281a2cdc61b17bd140e010861f15c9126624c829d05c10bde170872c85eb0bd417b808c89431c1c00b40e781ce0d8c1924497917a1b1a248c48d1fe10c0659585f284f3114c53f424b8a2e17ca0fac5c91701077e543832281870c0404640bd94c21e6c1118a6f0c0e128453b8a95140e04141a4836903be0d1c07b81f51f1a044c08780c314963e943348453017a286c1728ea90a62295c2d285130bf102f611184a114ee077c1a3879b152a04141a4836906ce07d47c6810f1f4a19a42298a730226292c06180bd0c4a03dc4558ea505ba3c2c106824b092e12442a68af31da107d653b834701ee29cc333866308a61e1c08a819b0346292c76885310b35077e2508a77152a04141b48a7306ce0d245308a070f3629bc303822307ae2aec33386631b5a26dc89586e91a023e9c0ce8a1b05ca0e7c1968b270a06300c1898bed03c2032451e905b03be09e40fa8051092e12442a4450388a629bc30389bd130a251c40d8815116a208c1c1838104be096412e85030b37169452b45038c2a14dc2cd859d0a0604fc26d8692964f0e7c17283d7100a1fa441388150702300c189825303c203240ef905a865b0d241964abb87ae128453b8a95020a0da4539836713b20d245308a070f3629bc30382230c4a2aec79e8b27002e0fa450d839f0fd52c9e82d83eb033a06940648a1b0b4a0b941cf8a57062620548c285310a56292c6608a3c9577128453b8a95020a0da4539824d94c219e451641058446342c7b981a118c23e947c686250cd2044c0828abb1f0e01448f9820d04992aee11186691e7a005c16e80b5049212546a4872c952b128453b822306c23e6c7cf804507ae31845398f8d020a02f44ec8325073a1faa250c2230c4612841b082f118c23e7a250c2230c46199c2348a2d14c22a5411186230cc61e1c530866708d22aec1f58a1b140e28b43cd8e1119e60da43a68a7503721c7c31e8be311da01442c084a09577281c11186230cce11a451686630f0e1dbc4ec8a9501b63844801476f86ce3efa388c0210c4a3d7a06dc34d023238447b4836914ea28b402883b3036a036c53087110cde29a2388c79b17c629bc16986351d92102206dccf3036a384453a83b30a7a0da43a68b2702323da402880b5145a0d3406d8e9504a2093453482d30e4a0b7c10d84090c96191441b844b0886186c5df8073011a337452b81511fc9036e53a8f69145a07e42df85bd036a29d41d989bd130a251c6be80db103a2dcc3de8891106a23b476c8d5708120f5c158871114362de45d387bb180a2fea388c2f90ede2aec5c38b2b20a1036e0f08af10632286c0648711199102be0908123015e036a5b0cdad0cce3d7c81c8b6097471bf437f801688cf119c5414197947a029c6cf4195832e06541a34b9985e60e62055c0ab11f1) (ReplayFast.packedGroup 6 0x1e2c63380d9160506b62298cd71a92349c3a7832d1952214c62383011ed61d0c46a88df16322eec4488bf3036e00c40dc85cd0cf606b2180cd490e9e01146338d65084216bc0db8c0f02b60c042d24caf9a9232bc23684691aa600bc3a787990b4a35a26cbc5cd0371354e0848e79228532be6a4874f065a32a45f38d970086188c4b386670dd21c0419b80f71a4e1d3c0dc85cd195e212c3a181b71ed623ac6a94d9797ce1d3c3c3866912ce08ac86180171ae235a26a4c46f17ce365c08a8d489b2f2c146c8c5b91a350cb635a874f0446057c6c8832d1a4e04542378091068d0cb619687010e9e06e437486b51b2205fc24a83691ed60d846338367188e0d243a188d511be137c58c8b6f0eca1d8c1eb83df0bbe328469480f7183d0cb63a786b51b2212541b08c6707660da47b5834902be088c5cb86250c46010c3a1834711ae0fac59e832d15b5364624a836904463cf400b878705ba1cac7ec87850be63e2224ac2231e7a057c6858f730342005c3c382c1016a46ac24a872c9acf1d3c6b38743195236440848f9b069e319a6c8c35b188d359e46a8b191ff61d8a34fd2030d3d35963a78d691aca0c0c01880068d6f296435b8a629acb1d3c6c181b91ace349c6b281b71ac60dca6c1c74f1aeb00c46b4c5af036d359e2e685b91a361d3c2d781b7178e0ddc1b48e55188e39c48634d658b66346c6b1c5731741357e35a8045000e1e047ad870117162d0439483f50a12444a6a9c031014e01147a883731a9f001c2104d4b8b9a365c01881b8835b296c35e86bf135224cc3a785bf00c22fec43481ad0a3e13cc27a8bf312d506b64d4897114b61d3c30085af035a06dc01881b91da60ffa6a4c787150e044a65cc47508ee32e26a1c367021a34ee5868f7308ea0392696c5cd0e86137c46a8b190ec616fc69686ef0cf2296a696c74311aa2c640238c551a532fd452d86c312592fd635f86b7115117862f08bf49a4f291435b8a409a3728dc35b8a3299af289c35b8a22995332a466b89ef06b20d2c7b58a05008a445c68bc0a7121d335e65488531a2e0d641a58f6b18ce011488b80a719ae28ca68bc85319521adc1ac834b1ed6319c0228cf5222e28da67ac53d014e335e2d981b6995332a44298357188d319e63389fc995327bc1ab89d6988f274c35b89ce971b148c394492992521d0a5adcb5b033600725add0c30336007a549c0b3052525de630833e8bbb17741f08766841b2d6c10648d186d2020a0d8cb8d036121ae3108c468e4b068408b44e592ee0232210c023143216bc5078725008a335c50584210ae6227c75d83931cfe37cc115873b21bd108666b8a0b0e4a008c50c85af141e00c450d80450842008c50c85af141e335c5058725008a27cc30186190c4228445e38a150d6e40fc5488ca911da15f444d8549085218e2210c0230e7e33d40728d1700da21ac27284a7083a1084321854f0a922a4c33080c901d215f437488d09a2f434c20e8d118a9e15242c0887289cb1cfc072912f10d6107421084e5152637bc373486b9cc2468c2d1841b10d533d66238591098a453c73085f299df07341034cd78a7a008c8604ccd8ba6414a65cc113022a39e2079c57b01e51c963928cb8997703dc2af47258e4a27745098cbb0cee2822665c113152d32ee7418cba8e4b32ec5098ba106d23da467989bf0ae628240288a0d08b6495450d85cd19961cf407284430c861b2450a8d1f11f6228c3928d1b16d9332e2b98a0d143617345098a0908b632ec5e78b8714292f3e68f88fb177e228c2ae8bcf16d9330e5ef91e51cf632fe30e808c9977284c65c8a11197615f48e64c8199020c6265dcba114223de45094cb9814e283c50585b300462862658d117014d32a650c86191422188450a86b7164e32a44f98a9111da2da443b8a17178e16bc5074ca99412186450880450cf2285a593c619164e2842650c22302be0d1a280c50105661eea64fc2f5065110de21b8d2d0a3d22762e28567113a1d8a64ec367010f15e40434c9385d2033c18a4c918c461894852414980860524063430f9b360c3a079c39301e5321e3a791ae990b1d3c8e24c8381ca3ee2437c5cd10dd1c2e072909285870bd490340418e1601020ddc2c30375316617d8c5898db055476a40e785e2039a39ac6f90e692d3617c8b4c8d230bc434842fd8e1631b20afcfc901cb0bec0af408d81ca02320a7c14f011905260a4808c82ab055404641138226023206ec0dd01190386070808c81bf037c046415b82b60232060c0c1011902fe05f808c82bf0bf404640ad815a023200fc01f02bd007600e815e822f007408b4c798b5e2812124c1f904912a160268a8498ef29542e38a4898d7030c5c34c63836a275a628cca112de0232623ce771cd202324adc95b186602320a8c151011930fe262844323452f362948bcd0e85248629489b281870bfc061470d8eba192c1ce892083cb005c38681e49857136477e43718e7a0d0c0ec8ef881e704341b5805324360dc40794ad981d64172431c10d152d0e4e1b5857b18422a0c23b8ad9034a218c39e839295b3256c61548638af62a0c23b8c21034a0e4c56c82fb05fa218a615cfbd0ace3422613c1a5225530462a4854b1fca11146214bed836618025e3c04506e62dde4df8afd974215f4028857315f92d7e3c3866895cb281c0dc8a90958b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c2ed85b11bd51aa617c896f199239a4557815b169a169c6b880171dca1aa2106c5730bf6029c022857b0d4a17ec10680a692d71be4356420d91a208324b3c62d1af219b43cd8a689127224c07a89538b4a169c28780169127056455e45db8bba1eec76985da90a737e40c9470f8e1e0c9a417c0d9001248ea38ecb0508de128c19b871d0cd1191e6f786470c86073438c86628ef30bc460c470f96960bd235bc61f197d0fe636c8c8a82170fe42bc810b112615a2352c0071ea21082335c2cf20cd17b654a8a79002d11e64e680d314610fd63108cc88663188c08940918e0e26ec3bc40018e9e0cc466b84731ed6000461e8c46800304642f68d1b00020cc466b874f08e63dac2d7889f1d7606dc2be8bb50e1d00063a784731ed617b468d866b036a0cc466b8f650372024469384791ed2214c000851b170219c452d40018e9e11cc7b5833119ae17b468d8f690afa0464027800109463a9c2d783f5036d19ae3a784731ed60cc46e18cd68cbf029c2fd45ed8e9e11cc7b5800119e9176629885d901f61562239c74f12a6024432f88d51632261c239885d0bde17b232fcd910662335c3a1835b069e311c8c98c6686631d3c241800106621a7c7b545ef87c234f22f6c5bf1a5117a61f0882e893b0d8c75843318e9e35a424e8d270002029c75d849d1a4e120c00080a70ae61d3454b874f00622e845da8331066a001c2108cc9083e3c140898d5503ba0e5224ec74f1ad21d3c2f4849d18ce0d94178809108b600c40dc8bcf0cde296a2f4c5cd0b8e25aa24ec0910cde296c24e836908b6154c3a78d651b06352c21081b905f22f3a24ec48300022c9223cc74f0f02365a196c5ed0bdd024635b80018122349c3a78d830372000405c8ca9065a34b47b544738d821af452d43f58a261a92196c0b91b0601146a783f5065a000424180910172472c23c8bfd0cd2357c11584211606005a1fac0b90e9e0cb41fa8bfd12ce357c2108d6902b635c21fac04501721d3c6c184730a26143400385af084206dc2d48c0f02b502e66c180911a4e0cb400084830d6a2e5c2ef873d0c46340c23c80b9008a0da4082409187ea024423a80e5093a252c65c8346893b024423a80e507ea04541a3865d093a01146338d650a673324210449d8e9e3dac048847501ca0fd408a8347044614ca1fac0910e9e11dc32f801707ea0fac1968001090617a41118adf093a1e122f4c0910e9e11dc32f801707ea06e40ce83eb034a04541eb847501ca0d0c1a485a5036e17242f4465f812211d4072832d0d6a1d3c11583f30582197c65c872b06862d3c3c2465f81221d3c1f981b907d208ac1eb847501ca17142b38343069217a63a78b591ed6127602284211aca319a048c32d0cd21ad419685e90cbe15b42b780910e9e08ac0448fd50a121ca424e87848cbf2ff4089833d0c4619aa2f4c32d0bbe2ff400084830d6a1d3c2f48f6b008a319c54386610cd2359407281131ba22c9c115856d1c321d1439545e9865a14cc2efc2230cd114ce2ef800086731cf419c4333845643ec72f432d8e9e0ccc7b58787065a349c08a80010a66319c7cd85df8cfe214a299c74f06663dac38081b90f0e0cb469381150dd20d3c2d78743036e23545988b1908ea197c3b280e5183912762dc85731a350cb61968333808a319c3a787050f0e359421082f907d616bc0db8159181e22aa196c74f0e0206e42a987870dd200047b586791acd02e63a78f6b01721c0c04b81b90e86235458c8c55065a2e5c6d6866110a608a423985df01ca0cca196c74f1ed602e43a188e10f4623545dd8b1905a6025c39e86250c460cb442983330bbd0cb631186250e7a1c0c3a782230cd2144c19680f72186241c299432d84463e6c1a38c6707ae3b6a05cc7030e9e32a41ad834f0bd22e5c6238c670c46450c7cd40018d6a335c0008703171a02e4196433385c20a7c14a8e1907320f5c0ad8c29036d0cb63a789530e9e1d7c3c240b98002335c291846d065a30f402785b9094615f468d400199ae32bc6a48d27065a1d3c000862308d2259c85486e90e0206e405c80450b9a001c1ff842111fe0be41f5889106820dac62385b9036a346c300857d0a36127205cc74f08d2259c38081b91ed6352469386e9065a32a4458400199ae000405c87871fda005a05cc0b9188e1d3c1998c671a46354c7b58adb17f1354e6b284209a472f9c581c3eb18d90cce5f3874f065a32a40228f6b16061d0c46a8b19066631b456dc17f1a92349c3a7832d1952214c2ef89539aea06e22efc8d7167a137c3a888e10f46235458c874f15b635841ee85df076e100416a8d2886670f5c1fa833312a606e2581c74f008a3dac0728caf1a92349c1968ca906820f5c0d283f5033a06e479185338b4a06da05ccbe701ca0cb405c80df235102e665780b917ce03943a78c670a660d041a3836b04563dac00b874f10ee235c59e85af190a06dc0709037018d14ce6a48d27065a1d3c1eb90d106020fd40dc8b8f000e23e459e8ada86031e1c04486688173039405c8d23068102e65f380e501720d1c11581ad98da005a05cc33307d62d7a000c0e519ae114c0d68caf1a92349c3a7832d1952214c61e81190e9e3dac3a188d711aa2dcc58c8bbb17e606dc01881b90b9a2e3c5e685bf0aba15541eb803b017200040c680fd0a660d043e883630f92) (q (ReplayFast.packedGroup 6 0x32e59e83ab174e137c3f78473104a0b943e387cd0fc21e5c74d82851ca229841c383e50b2e051a062cb7305ca0eac18b8b3d02de2e9c26f802919b2036c2398841018a0d54065897d14ba18248b540c585ca210459e8ba700021a145b983ab062e05bc26f802919b21fbc06d8473104a0c0c0b28a5d12e229846f182851ca2364c3cd838714b202c4308860f0f261e543f387cd100603141f1c5b301b1059659e83ab02de2e9c26f802908e620941728e9b1d321e5c3db87e70f9a200c41782630b662cf42e08ba7104a0b942a080cf1082051c0c48892818b0f8c1f281650189224e89d900f11260592547ce2722752a364be893f1519257e30d8aa6918b11242a747ef8b5e00c406d8d89069e00c44628b3d0b7e24bc1d58ba709be11cc5b98af1051e2fec3f087b70fde078406d8d8912be1ad4412918f1a0e38240f948c58062036c5b98b3d0b5e294c5d386331805036e06d8ac1118a209459e8ba70d6a2a3c000487f851e3e8c43f4a8f8f023d945e286fb0eee0f5c0d2913b04a61abc359850f1d762a3a06dc0db0b9e35f2560c0db0bf5231646280db8062173c560874f200616044ec803101b6018a584d14f184d23162e7874f118a1e0492a874917920d24580cb7315e2078458083ab05ca0c4c5848ac108e62cf43a785af13ca25b44e68a5108f22e9c2df84df1e6215cc71a8c2d12fd2b062e78ba119a6018a489c45b179d224e03f81468b9f209459e82e515220f7435a913b201e094c489862d000216e45b085cf146a029c30288931461173e1ee8825167a2a44489862d00022b0417285cf0b8a1ad489d825316c22dcc1d5830306ee358448087a317d215f42c08bb097d31d342a583491a5d2b0659e8a910d6a20941ee913b04a6244c316800116c2403c5f4862d16e60b941818377004a2b0486d4be99ac62cf454886b5104a0f7489d8253122618b40008b610ebe0c0c1bb8d8d1ac224043d18b511ed22ec6806866f24592d86310896a92272cf454882e5104a0f7472884df08e6403c0b48b7312262c243db8af122761fbc0e081f3169f08bc002491386060d241a585b91226278472a881092272cf454886b50b720d341a4882507ba403c0b484df22760b94728847307561d3c4898bb124563954519890f169e029a489ce8112a227244898ba111762fec72286c504be2fa43468c3710092d3e53f8c751b76106c6d8447388e62b962d78b4688e716e44ce8473136a028404f8b73167a0eac1728a9107ba1ad4202883316322b944c68b4f01920c4c1a689bf13112d3e44f8b8f13412b961ee807900ee01d402c809f00aa015c1d58909069626a457881e11602341c49691a117fd2b0630288938b2e2102239cb3d08e61ad45d3447388e616bc4d2447380b2015403b807900ae01d444988a9167a2e9c23990ff00f201dc03a805900aa015c43589978cda2ffa449c5b9133a01e403b807500b2015402b8b73167a0eac17283770b5e26945d386b51126153c1a7844915e226640f086450c3219cc5ff489381920c5c0f086450c96186c86f487f8c5e3872431c03112d90ae617880ef057236f242cc43b10e61532193c1ff05e20c9c4b7808c90630da40ae8cc3014d207e06d8a068ff30d9c01747f5a09e2b442d345e59cf6187406f45118e7a0b8c56044c782f620c426280c68917438c867834087cf03842a6435181ca1cfa158c15b0b4e467444941b990fe025c48a40f38c3631a436890a30c862454223843d012e21fc2634063804603cc0318e83200503ce4f88a611c0e008c80180f3140e008c53a83b313e20d2c0318a6103da15f41588a6f03722b9430388ed11361ef4168cc810c710ac60318ccf08d218840799063032f030c39f40f3808a018c1b288eb032d018e0798a07004629d48fc815d0b5e295c1b280a70bca1d3454c8063118218fc13ec6b70a9d03ce5eb851113b228b40798a4b10c6008c53a827d00020ac213ec0230a22276451680f314960b4413e86b5056329d44f88351060601244de8985036a0ecc54888ed11e223cc3ed88910f463b647db88e30562001c1f342d190c6008c53a8a6f13e214444ec8351145a01240798a4b137a251c4c287f50ff22d2459e8b6f112220e40da83b315222d2c2df8ed91f6e238c35e86bf01f60ac4551427d90c6008c53a8a6f13e214444ec8351060628b402480f3149626f44a38985103e23cc42c867714d218646dd8b611a0e10a42218211039a07842458207047609f414e8d0305a216fc0bf8a9105aa265a40fc81f004629d44f8851113b20d445a78dbb1a0e07845788cdf08412d3e4f88b4f1459218e8fc861b060627c451686c91602236c33b896b14d115ee39f82f920c50f9e1d98b4b1aae03ec1f3451196a22f5a079c5110af603cc51e839310c615225fcc62120d503ce288853d01e514462888bd78046400a288c9f1145a276402485730a2215b407b811516961f6459e8b4f004629d41688045199e2b92288c9f1145a14445a7c67714d12d2e0da83570241144675d841b01ca15cc4f88477004632e45eb856b0c32309c1a3822b1be62312263c6ad0d6214442634b31872a0fac1f48016964f03ec07c8a8c9607025c04985f31aa12b6e07f8f9e957b02341924aaf8e7a1894311808d0be91cbe3978cc0952f39c46274a958c4618940464a7987c206ac7db49bb91f6) (ReplayFast.packedGroup 6 0x47644c241d1829625b4298803d007600fc2eb855f10fa204c45288df16da25e41a9897d0cea19b44aa89710c361b240e84353829625b4011823b8b5e26020a5c14b12fa00c44c2803f007617342ae881311be19b44b8803d10fa22945b689790d92186c33a895503a32e4c43b8958829700c44c2803d007e17340a5887d177e229447d8b6d12f235843548420829700c44c285cd007600fc2ae40a38c3e18741f3409f97b60b045a0408782a2031a03cc2f104463e7c1b08f9b18c23244192407784e609ac0aa814b097601ca03ac095166101660118a5280af0cb47ed402780aa009c01c8aa280ab021c4da823b06a626940538b470a82268403a807700ae01e402a805917fe07444c6809f0146166c5c0847313620f744ca8f6905f226645c3866f11510d4e1c385af137108ee04389b5047601144c8423b810e26d40e8898d174215044d08353070e26e43af823b08e622341eb85cf21e626522a0c38703a2263404389b5174226e404389b50ae636621c3c087070d11ce04f80a30b3635345c7435383a2263404389b5137a2b944dc877d19e5042e237810a8507153c22584430022327a090c0b3164502860a78072813b0cfc3fc8346810f11cc4c8808703a22634050809d013e1d0c14188df11c217142cd8b6f0f462684924840706a60e741cf83d71372265417c83971e6637e44c48121024603dc069899d0a9e152c3ae873f0ade123c4444283810e0a0a239c473010e150417880a1013e028c46f88e111221e8c3009249080e0e741eb849d0d2226744d085ab0b0111ce0e8898d010e027404f898908e6262404381d1131a027403c807700ea016404f805500ae150446f8b6f024203dc7cd89968b37171c2c0c5cd168d1506043874288e726a48f280c917090f965c1812081ff0d846614087869e26441ad898903a2263404389bd07ca26b41118f9f1f3603fc0778c250e22188c8a143e5869e26441ad8989069207444c6866d13520f8e5ef85e523c9021e1a7899100f201dc03a8059013e01540518057010e26842e6860111162c641f283e317fd0f960e8898d0f423e7a1f1c09f0146021c4d085cd0c02222c58c834f13220d240e8898d248619b44d8859b1351021e1a7899106b626241a481d1131a01e403b807500b2015402b80ef04462ffc33980871331083e1aa80e483a301d403b805700f2015402c81d117fe083c33a89b4841f083c23943538766492215ec031121d083e03a807700ae01e402a805903a22ffc10786711151083e3a7807500ee015c03c805500b207445ff82070cee2662103ce831a2d074603c807700ea016402a8057041e24b42e082e306a618244c881d1136a008c4dc83b307ca49241f1883703c220620e8c60913220d4c15e81d10a8216020e8c60913220d4c2e082e303c207444dc83b31ede49220e8c609045e17040e8820705460af439e8def0c822aac0038cc91329182617885c086ab10ec2a443538b820d2c4c8835506a60bc44c845c198b617044da82bd80ae016403a807700f2015415e45c1841e015c02c807500ee01e402a8c5b125a008c4dc8bf5004626e402283e5132116064dc8eff1a0d150602b807900b201dc02a80751cea0af2239c02313710f961d9834b1dda49221f1c07900ee01d402c80550d6a341c5fa4387804626d21aac04513690af633d88a8854b11142a8423b937a36d42e6820d1341083e10789b5047626a409a867f133210f4435423b857a083e022820f04761fcc4d4423b93220d544dc873b042208ec1d98b4910720d2c924423b83da028404e834b0475083e310822f11b60e1c10782a512d50eae3648b60870f08bc46d81350c822d821aac355135218843688387191631a436886432146138c8ab4387845e0d544d486210da231a446d896a86ab008c15ec67b13690a9e356872b054e0af4170426394aa34dc5244189a286031a065c6211d69018e011900300c6032c4d1806313b2207c5da80cb80c62f5c2c089d9103e01145eb858113b2018c40f802314d229d42d78a5700c620c45eb857d145a19bc53040c586a202ee38c841b1ab902ce18187ef000e031411780b3005611cc4128b3d07560b942d78ba7051e137c3cb887f0fce210406580bb001207048c640c58fde031406d8a7316e60c0c85c8916819702cc412913b201e07042cb80ba818b2cf45d384df01660a3c0158473104a0b941ee913b201e07040b487b7117603144208597169e02ea062c28f0c5e1a3436240bb81662cf45d3828f0756137c239802b0f6e200c3d987ed0f2e1f9c41282e503e618d413180bb028e01fc0c48a8e81672dcc17283ab062e00a466c8473104a2cf45d384df02de031431680b301961e5c6f187e70f9a0f941aa88410d1a0e041c3818901620f8c0a343e58fde036c539897d08e62cf41d58ba709be2dcc172831700520314316816f0196378c5fd80b30d6a33641a4882507ba0d2c89d900f1b5e27b412f80b114ca022c5508495010618642058f5e81972dcc60182e5104a2cf472887ef01b60f7453940b3818a2dcc17283ab062e2cf40b78ba719b2036c239882506ee150405980cb0d7e0a1472883870312165c0a387e50f9603641aa8a6b1472294c30d8c3f06a1032e059854102de137c01487970f9a0592062cb7305ca0eac18b816f0052336406285410166032c0b2c34d01b1))) (q (ReplayFast.packedGroup 6 0x213e4fd8efb141d1fd60ad87f4909b187430f80de89930be426480169073080c1b0884c8db71b6c325482f928e24dc375893a903f142439644c7903e452c263481f898e00840ac809305f213261f588aa898f05642d284c9018606940d184c71cc1132606180951fc2069473084c900de05641cd8c6d03aa35140ac8fe50a9e068c0d2881f063e0d1240fc1591fca15242a781a3034a02a40978344903729c431a8a5c898f05641cb8ea5097a43b4263807290333fd46358c6c84e709cc8cc41118222031a3fcc6bf0d7a052a3f0ca471fe6171c0188a528fbf167c2f585b103b51efe083856a8f7725340a547b786420c7c12847b587623b0a3d9cd3114691ea61f3814a8f3f0e1c0a5405580aa2a323cbc0551bc500e601c8055164d176e01c80550bb51e5602a80391375160e02a80390b05140602a80390a01078e01c81e28f27015401c881a8f1f015401c8af48967015401c84b28f1b015448e446580720154232478b8072015454e42a980aa0aa23bec039186d1c9601c805524a11c4601c884e8def015476e46c580aa1ea20f8c03903e110be01c842e8d1b015401c9138827f00e402a813e82db015401c816c8c5f00e402a8ed28c1f015401c8f2a8c1300e402a8db88bd700e46f845e580723a3201ac03900aa00d22e7c0551861170601c8dd88b3701546d9430f80aa00e4187455f80720154600455780aa00e46eb400f8072003a299c0390f25126e01c878a891700e43c743e780722a821f2c03900aa2a2a1ddc03900aa1efa1c3c05500721eea1a9c03900aa1ed2042c03900aa0212177c0550f2d0a6e02a87b680c3015403041db80aa1eca0e8c0550f19052e02a8bfa823f015401c83ba81b71ba43b4407d8cde274203dc03905dd015e24d829a807f0d0c392833e807b285c5068bcd141500ee3118625022100e601d8985007a25d401c807b12fa036c4a8803f06920d641a7895512b2088c1788ad916423f1c7c281f7002e25cc8a1403f807e25a401d8985006225b4298807b12fa373c0ed403f8076261403d897d00fa00f44ba80390aea380c7c18056807701ec4be803b12aa0d640a5807b12fa00fc4b4803b12aa00f44ba8e0b0cfe258201fc07b12fa00ec4aa83591b9e00fa01dc03d12ea00ec63a86e901b6254401c83671986256403d897d069e18643a188d51632326c1f3403b80f625f44b8803b0cf2258205cca910f3602e203ec3e512a100ee01e89750446057c01d846d08d201f406d895106ce122c8a1862518c1036e03d855e80fb00f44ba815f00f625f47b9834906ce052a01dc03d12ea088c03d897d0cce2f9c33486230dd200ec7cd8ca1161a25641eb83670eca2c6c4a8403b807a25d40218786807301ec4be803d12ea00e401d896500fa25540e8895106b61d0c46a88df17762dbc2f5811f01b603244ac822323ca3e6c4b8811506a625843c38fd883a3074403e895512ca00f44ba88d51776350c2f5435380f619e44be41d180fa255403d897d007a25d40e889610e860d2433c89710c320d3c5ef895883a301f44aa807b12fa1d0c01e897500f625f41a789590217088c7cd8c7f1e7a433a03ec07b12fa01f458981d100f625f433d89710cfe25844b2803d12ea2eec08585ea83a301ec4be807d02970d4c4a840db807200ec6ce407d80f60d644be403f807600fc2ae81290b9a0e1a03dc1d1029625a401c803b007e01ec4c280310f023b3c4b68dd5069214c42e389510aae22043ef8c0680f701540a58969007a25d4011898100fa01ec01d8903007e17342ae8879177e2cf447d85bd07fe036c4b880450b7e256474d878d076622fc31a86f681b7008c4c0803d12ea18640ae895901b614ca1c3c8631309052e011814b0ae60e1a0a5c14b174225520a5c14b12e200f44ba867d12c211bc45e8fad0ad9081e31281128297052c1038745007a25d430c818f0a83232c23a8350840f33c40e8414b9672074201ec14b12d2081c01e8b3512c219dc6798954840f157c4a8897d0a82052c4b48c9d040d157e4be83e586b60d4e01c803b036a0f9211dc36718b1081e3398960807b081c4be8541029625a401e895906a625c411d8981040626bc2cd8951078625741ce91e50192081c2af80390076047c3ed8837189a1dfc4c2459ba3ca0d8462c80df0b03187465a455f92fa0d241ad835912a2255462c91e501be18742da4353840e19b44be423b847625941a982071cf90d4e01885b312d908ee103874f007a25640a5896904760d4a239c57117a90d4e103897d0cda25c41a988df16de00f44ac84730a8319d44aa447385e200e401d820323ca1e7c064811f12a108ee4be835b12a21a448138e02807b00f44c2803112da1dfc11d4353840e394a01ec75f040e00fc01e897d069e19b44b887850db21d0c46b88dd16e622945b689790c360d4a1f3ccc912b90d4e32281e11992300c4ae4207840e25c40a589690cde19c44b08d3312a9081e23983e706a6008c3af80070842052c4b489810c9a08342dc820712ca3aec7188ff5199511ce3c0898487cf0d940a5896906a62554638867712c10d4e0a589691ac607464b280230b7226020a5c1d1130a0d4c3c0814a870f26042dc89648297052c4b68531007600fc1a985c70abe22043ef81d1130a00e467989550cee25849298b4b12a10d4e4be814b12da08ec336897103a2) (q (ReplayFast.packedGroup 6 0x108483c8d6112021e8c02287129063053c06347f782ba15044eb878d0b0e2ed43a3ca050fee243a2a0c5ed17922d4468b8045017620c21c9cf51121d02ee30c9135172e29fc05d80e482bb1d1c0ae839313ae281430c85410fee15cc5de887e8fef17b453a87f71475150648787470c32063c2b9854087270e4c3a3c78d1456231c3a389ee918f23441b48b391a2d1e36741878d06ca0da42f68831800e20464878f5114311e362f6878d187a275c53a88eb14760574502890f0fef3d4490584208f1b1e342be80a7176d1e3671b80a71d06243a384d1e51df117b62f6803119a615f448745eda4aa27bc51585ed0e121d1e33b8a668e131c045c5898912d517b63c085ed0e0e1c2419691c88bdb1e043c185ec8e3f024c1f888aa883b187420e86428d4b031435287811b19199e0ba8b5a8867033c06a87a8818b00c403187470842031433388c7086600c465180068ccf0314408803100c61d1c21083dd0cce029c7fc859311f202cc2fc836511d619dc8bd4667818a00c40318747084210ce02280050bf1031601880630e8e10841ee86a50866029c3cd8223178e1fdc33180c50ccd10ce1b486a50e9e00c4031874708420f741d285c5137e3da402880b50e3e39a43c6873d0c36189c83d88310bf2360489e808d07a610ca418c9bf060645023c6ce69084200c403185c50e7e0d441788b2d098a17e409e8d6d0dd2212238fc9bf1ed201440188063118e1fdc38f8ff90b2623e459e80b30c6a1e3238fc36917c61c7c5cb47f7918e00c403187f71ff218645e347f78062018c2e286eb0b2623e405991290f1b17e44188ffa8e8f1a9401880631ea21d1c3c688110b8a2d44472874506ca23c4608806d10b2263460787f6931b3fe471b86711ff523c6478881091cb3d445a8878d199223940ec803e91cb17142d282f9005e056c3118ef88f1b3d4466484c70b8a26fc5a285a5005e1e240ec8fb502b51d1e26385c51cae2e8c57186cf04d62394357815b09862d3400b46a599e620445ca86a50e8e15f43c688f18062018c8bd88f100621714003842105f21cfc7fa89598c3a1fda478c67d1ff51a965ca8cf30bf600c435248119022278a463ca45102317342e38063006201623c6c5af00b11d3622480a317391d261b391430685191e1ee8f008c1f1f4c1dd446d88da2b1209ccd850f3217cc0cc813886df17242e28d8f1462380c4e6409f876a301447440918e02027c150405981220dbc02c89e5149a19f45108f650e9110e60ba8b4c80b30dbc02c84210872001a168c5d10ba616f42df879e80b31d0402c8a55012229343078a3106de279421c89fb03da0d2c1d9864714a206dc303863511da19f444d87bd19ca0b42323c091149a0dbc4f282f90ce22ac45274439808a293c1b789e5012219c4526436f8e820164487836f137e27321b7c64713f6011432389fb06de10e40488ce91499191e08c80910606191c57e8a4e8c8f024452683690cde10e63a08ce50e99024604884390f02018a21cc74916a210e231dc61f0c32256221cc43901221d2431d861902ba191c3bac44306a118ee3a489910ebe27340da843913ca0d5c52a8a4f0eea27ec1d9800708420be487c8a5123420f5c408861f0c76223471e878c911b236c6bd463b8c3a187c54c863b01c6153a408c99108721dd43af8a4f000e108452a89e513f643e452888110d6a2a444738b19248628fc721878c9023293c21c89e5173a1e3633b8a208eeb10e452789e50e822ed433b8ce4887310e43a4ca310c1f26442dc8a54887310e4510899114aa1d7c4df89cd06d203fc59c89fb147e36341d98de907ae2adc17c8b8714a235644898a4e8873264452a8f69087102463a0898d19e62f245ca89cd13f61d1c3a4834913ca02440318741125e16e45188ce519e228fc6c6860f15221ad424c86190cee293a307c3b3036a16fc2de88ed11ce23c43de8bbf163222447498e8b008e17bc76c860f07c902460118091147e33c44874091804629543c68091074a2f244e681b50e920d246698741125e33cc91989e513f616e45808a310fb220d44468ce516ce238c5bc88c71db2034416b83870b7a052a048c42121fa02443ba478d8f1a18645848b408f1b17143c6842107da1ddc28b91d31e52068c0cf8cbc8f1b33cc4f28741125e008c669923314aa2f244fd8811074a1fbc4e685b90fb220d444681b514622de446388e309b21804672878d0a3a0f924c8c74100b1263602c8a549313025c04985f2930b44241dd49818c32267c322497d9712330458287031781160e12e82590b0525e666a82a092eb299c4e8901d13d125ce42883ba807f0bec01f497181ca044c77c496d8afa2ed24b5c78115ae2b7c28482a090b7216c0a5496992d2110c75d49699d763994665496581ca0d1a4b0c0ed12bb25043ae49598c3a450c1b84955870e30224a8c2030c9525360fb905e92730bc424e492d811a152a23bc47716bd2476312862302261cf40ce819f068e19742b749178886030a213c623084d240e36f915c919717142e485a314a51c3e075836d04061c3a45fc665217e2b3429346db88961b6a45eca1f0cee290a19bc0e5066e031a45dc06d05b60a7449c46478c32191a1f9c453194d00de1f98036912729dc324488193e2313c4ee487f831e1e1c70a801690fb45cc50345518afe1542431d1831c5d) (ReplayFast.packedGroup 6 0x269a38fc077156914362bf8354886b260c52642f78a92243a10bc9ab1f0209c419641b794a218bc3b140a1857602820d8cfd713f504ce0c58810803b05d400e40a5833e1c7a012c05914a6009409989fb14aa0ecc0528a0f05f2062c3a188d7167a316c4638a4c8267029450783ed1f3e279402c8a531c1e186410b40a580b2294c052802514aa062c3a188d7167a0ddc3f789fb0c7a04cc3b881b118ba06da099c02514aa016452980a50eda062c3a188d70fde27ec1788b3d13123e7c17b4025804a1dfc5a04025814a17141f68024814b016452980a5044627941ac8cb300b2294c5918a55014a08ac1118133141e2cf43f789fb05e20bde52a863d121e1ad455881b705f61c045bd8d07194e081466a82f6814b04cc50787011966373452a8a4d03160e9440888d7167a18d431e8a510d6a029421a850d05f920360c681911c2d2006000863c89bb3adc2a284dd085a052c24582e917b91d6630c8cc886ab0d543ac4731878601e234bc0e1011a0dd2333ca2100b2294c3398a4e8c270d8c5a980f11dd113ee17c8b3109ab199c1cd44c18a6a210215ac06f0896153c4398df901820e5a050c2b509a901de138826b00ee005c25b84c10141135634a86970c26135427d885b0961157602c8a530cfe19d433d8a21149e0bec52642b78d82074211acb431259062e02c8a5303160d644f2418b8bf6062c02c8a53046a288407f82738cf2293211ac18b00b2294c8c9835b1399062e02c8a53069e27ea0c0c6670729059e1cf82e506ee0164529834f0aba295c55b816b193635845b180b1080610040c185010f8e1dcc46b8b73104a0c4c1878e2d036606d440040b1873e0b9441b88350f7a209418983811c5a0adc0c580b102ce09ca0b5c39f05ca0d3c47d88f912021ef441287a318060c4c1c08e2d08060a1c200823502d60ab40c0880c8abb0ddc39885c50ab91dce02c887714a51cc602c8a53069e1d0c46b80b310c629522aec05914a60d3c3a18a0f11ae23540598b1914aa358452b8025941e1dfc02c8a53125e2acc431832d147e1cc45a08777149e1bec383824b14a21e640cc860d1fae27ec172834f073e21dc76388d711be23842ae8a3116e622443d1845b08c2300c1898a21019205bc3b989cd0afe24645ea80248ee706d4736828d09b20f6421747318efe1cc47b089fa8e63218c01b85090ee60f5c02c8a530efe283c1a7839f10ee23843d1840105a61cc2431cacb158e00da2aec8d716e601645298c0303c20d3c172839f062623843d18b790fde295446a8bbb104a28fc46c8e4d0aaa157457688630eee0f5c01b8d57070213bc12e82a890c701645298701149e19cc3368a21149a218c71e48d980b2294c3bf8a5510ee1fbc46b478d87da0be4383824b0f32067c3c648d1836a2732463c63514a2215e02c8a530cf619b44f2879b149d204602c874314a51fde5348031149d0bee30c82fb02be1cfa3ebc5c515d2363217dc6190892316c17882fb1bdd1efe19e8c608eb315242a5844501c601ca158c0c30561192614185470d6e1922288c9170a211d361788ab08d5f15fc3a643ef889631ca1c5c3f107de005c38386cb158e143c357838b0eb11e365958ad5068d1e0e3c18ce1002e0cb46fa474799661c045a085df0a2600da3a0c34917be4532281c84d1fb9041e3a38a650e821e343a188d516322ccc527853d1ac217147fc90d50db2041c46c85790c3e18743df41078a06168c20e8949020e15ba3a3d117146a16e43a34741a0fa1f5c533874114ca445c6684741a0fa0f5c34887d714ce0d8c11b87410b7228d43c8844b0afe449a3ebc363046e1b8c645478d8fae1e3480047d78f1a28d4675878d014e29941ac89e90b6a21348f2478d8e1e445c4f4835914c91d1e0118a668e3b0214407470d8a9e032438646f396a2029a2fac8530a9517b6174814488db080471e445d95fe34da0d5c1ab07c246821b9c48b10bd055e8538156862b189431180df0be908e6379823884e7051c3f183e482ef05dc0de415d8046009e0ae831513ae48ac2f68a75004e09cc0228a05000a204218ac02704e601143a34273804e345a131c155072d08e62ee804707c906b610d827282bb0574013890e82bb28ac013815d14be0dcc33e89ee804f009c533815d14be06b42be903c835b057452f802714ce2e8433889ee804f2d444eb815d14be17b453a87f713de013c33e8a2b0afa11b44758dc318c60d241b2871d140a41d47fe8e8f004d043e317814a804f19f4524878d021e286417c89430246047411c80f7004e1364447888b0f7a2efc58c8315002a2e3c023873907ae26cc2aa8d09068e00e4229822b0816333c0d6402794921e3408e80fb01f203dc091810f1432250c01388fb11fe24043de8bbf11221e8c18a83191d6e215c39c83b107be33f4217402785f229244a18b8f008e0f5c27a83470c0208ac44780170f7a2efc26383191d6e1e4c13183b108ba009a3c6c7d70fb62c644478c55008e1e323fbcb5102ba011457e478d8c02136427ac4f512a91c4e58b808c8a830694044415d82ba29243c68a2b0bda29d47fe88c714ce41bc2a082f9170e29b45e783690cee27ba2a0c78d02ba231c533906f0fee17b42a089d714923ff453a842120f23584437890101ee1e8c38980ff06ca0bc473d8ef8918f15042f6815d13ae3ff453a86191992)))) (q (q (ReplayFast.packedGroup 6 0x181c377866310821cf431286230a6217ac1a383bb02263b1450643bd869e182a141c4d9029605bc1d883128317153c141844b0c82455a0b3c1d10fb9033e2b8854a804b0094528816710ae293202cc6210f361c848a382e10e5500960c589fb019e295402c8a53004a24bc0b6c3b3069e1d0c47485bf0b7a23545b486bf163205b40e885ef07be1dc20b3c16721f2283a1dac6e906df1b2430d8b9d046f1aac6d08728842b18a461d41b78b9e0ba426040cf80b2294c0678a4f0cda01645298025031627ec3b988d5163217bc0678a4f130e21741dd87f107ca210c1c387a711be2dbc46e88a511ae1ec41a78167141e1d7c52681b70b8a363411b876507ae0be487c8a510c1a0dbc4e681b50cea08545b6867308a628840259121127a11e40914215842a07140068c1286df01645298f330cea279211bc025149a033c5278167141e1bac87c8a50836f033c527818b13f61dcc46a8b1902ce283c01287670ec6347c1eb86e914a20be472d86cb0c361ab455a8077072e1b4c7aa40cf82ce283c06787591499033e012875f06de363451f823707be0164529818b13f61dcc46a8b190bde235c5b98b1f069e24bc0db8de111ee248474c8387077613743e980cf01a603f20dbc02500b2294c0c589fb0ee6235458c875f06de36343b18167141e08dc17c83d70bde237c448874f1462332455886250c4629440db86ef10ca221433c8a210742134433d892313ca430c65043a18a3e2fb42e1436f846e059c50782f907ae0164529836f139a3ccc4f28c5b1c1d0dbe2a98025046e0f7c0c589fb0ee6235458c85ef11be22445b788d716e624bc0da8b7507ca0eec3e98337031627ec3b988d716e6237c5b7802511aa2c642f782370aa60f7c44881b516ea0eec3e9836f070e22141eb8167141e1d3c16885c509b2170a1b7c3b1183e3cc40804337986a166c08083af1e610b4617c8cc9156218943118c6d02263e641a34237804a062c4fd877311aa2c642f788e10f46059c5078b8f0ece1d945b18a3f0b8a0a244e682d1046e3eb466442d180b2294c497827314610a2608682f9184215bc23a8fab1b7a0d1c684812f066e05544a54273869e06d46ab8407075e0acc2af423780b2294c660856f144211d40618c5b04e5062e02c8a53031627341ad8b13031627340da805914a60d6c012892f163217bc11b83df051229543a188df11c222443d18b75013e0e1c16885bf09b2052a144c025163208dc1eb818b02ce283c5a983a10ec61ba41b7802f07ae059c5078b530606213c1e1818b05e60a241a3836103ae0b1411683b501e22a5466443b596a63ba48828cad04ee186438f436f846e0f5c0b38a0f16a60c0c42783c3004a062c179828906c20dbc7748cad18b62e1c5278d1f14a10dbe1e182f301e235cc04a8d45022a33241b7856f152a2f621d0cb19046e0f5c0b38a0f16a60c0c42783c3004a062c179875f0b8a363414483610742184c77480ed1ae60dbc6648b5b012a24748ef43a193ca01645298cad18b638221b7c0f1189235ca144c325068203c40cd8d72846f00942f7818b139a059c3b38765051208dc52a4289836a0164529835b004a24bc3a18eab11c20ed43d1840705660b4211bc1b500b2294c1ad83030e9e1d0c47087a3080e100c2808289105a0ef20c5c167141e0d8c0c5823707de0e84487418b8316279402c8e0f14a5062e1b1811902ce283c179802500b2294c1d08a5503161d0c46a8b19121e14f48c9836f0ece0f5c685866687430d8c0b38f75141d06c61e189ae82cf0164529816713f606c452a83a106920d641ad89e5139a0ff430b82f120be1ddc28191868eef01645298a4d0cda19e46718a4f092a288230bc05914a6059c4fd80e700de080c526866d0cf2293c510894109290ff602c8a5302ce27ec1788617149a19b403c8a4e81cf0bc400880e7153d09fe1ee85e507fa1f8c0e8827f1c9d077e1b182f10022039c0ef476d8452244459f80de87430164529802507ba2d6402c8a530aba0e8c1d0816713f60f743af892f0b8a36342e985d10bfa1d0c46a88df11c22c645b787a31936101c159850107ca1f1c403859b14621f144e680af0eda29343368a4f198219e4510476d9c86471c510455d87ba2c547558d60836300941ee805914a6062c099c3a51d562d62012c13313f6009452681b1121e157435b8cb48abb06c409989fb004a293448791e50aba279231fc6b70c7e43aa384c44b04f9104e30f8619109a450c1b18708871706bc4068402804b016452980250cda293a012c02514ad06c652b8133036107963ae839d082504ce0998a5514ae0e2c0f244358c3a208a1f8c98921610dce1b984b087171a140b38a0f07da1dfc56587830f1a1dda0f2c13314aa059c5078a5714a21bec3bf838b0eed04ce52b87ef03ca04cc02c867314a5079652b8025149d04ce528874f02ce283c1818a210266235c59e8a910d6a1bec21a8a4f0c42000c17e872103ca19841f884691e1e35543b644358bf62944510813311ae2cf454886b508692046174848a886b0164529866d08691fbe09983b314ae009452787ef149a17ec02c8a53069e24bc46b88e1167a1e8c54885bf0b7a1ad435f829b101e19cc33a8a2115021abc46847ef80b219b452947718ee217441f2477191ae235459e8b19023e1d8a3b6cd1d01860e5c1ca815504e2) (q (ReplayFast.packedGroup 6 0xfb417c8031025609b408b412b9fd6007208bc0a5022e3e040958115094104ae05282f900620fb43208899069204ac3a188d5177625fc07b803102520092095c0230062362208bc02305f200c41f6864111320d2407b85c5065a362401880250e8623545dd8d9512fd029601183ed05f200c40128a71014a072c7c0812b003a09b40ea832d068e2264524811701ee0d8c1b3812917e23692095c3ed05f204ac1a382391a4222aa11cc2f907da04ac1a381cb1f0202940188239058a0e540ba801f017e0be479783ed068e08ac04b898904ca11ec23982bc84cb008c17c83ed06820af463e8cc906ea18fc2a7423985f20fb409581cb1f02029400b85130a1208e41ca8175194e2a64163423983963e0405280170a12144c17c83ed025634fc65382c682570fb417c80310cce008c07b81cb1f0217140528a7107da0be4018809709f60b141328899069208e44a290c316b601bc265839314923c0c6f0812b1c6228ea1c9c031004a159c4cd8904847300c41f6809709f609940e58f8104720f5465a861d0226262211cc1cb0062025c7c0806f099600c44c481130ace266c48741cb814a0fb417c81cb04720e4c76b88aa872700c45ad806d02ea33fc4d5423987da0be47cb8346839702941f682f90062072c00ec395003a0e6a0e5c0a5059212820cdc2e9047102961f68031012a024c05281a3033613ec7c091c90992073c0ee87190c8902961f682f9068e02947c08b2b033e2b52052c02305f20fb41a38a71014a31b410d8d091bee27ba052c701012a0be401080a523920fb41a08347012608b438c8367047e072c325841b1b0d098e061826286d7008c3368a7080ef1ab403b86aa858f0d041a3822d04861cb212ac0231e7e29c2109c27107d2440a106cc631855072e0118a71045e275c1ad8a49128600c4012853118c631dc3a188d511be23842d885ad0b562eec5b788910f4617642ac8cfd17e6180407c845302ba299c5f7845f02ce147c146886510ce21a41c383e70f921eb4308821304aa072c02582e7015d057638085de81f7114c24f84471ead02ee111815f0c3225da053ccc905f20204063815b02aa005c1f48347045617dc765856a81030be40ec8f59068d01f63a183fc80c702040a3404587ba37a2013c13f0af9008e1c9807d0842011400380630046009c2dc807d0842011405389f701660f7441a88f91cde38fc6b040a7814e01145bb80bb19e5029e01185cf0726029c4df8063008a01f401390d108422e847b485730d4a057448d89ff138627d44fc887d07ba2f0c22d88f90b5e1ce429a886f167a209407d85bf1ca20e0c2de87ba82bb01f42548420814f0e4c022807d1a9d011602280231a2e445c05382c70046343458e820d004d029e16380a70b0601f4210836b00c605740118b1d004e161c07f80011add0dae68682c686cb00c401242c78046009c1b48023004e0114053836b0d4a160c03e842100c6431c1b2897505e224043d190cd058e2f3c22d89c7166e277a053c617008a25b4053461792da21d22c1c0450b06173e05388748b0725b401185cf0f5e160a2e7c365167201f421080270f02018c35285cf00a2160c07f83651b0223246b785af0d6a00947d0808d0a9e1de4811844e8b9f01146588b5110e9160e0228ca28afb16b43ef44c78d2a160c34943158e7a0c52254cd61016623e2243c2590e490e4e018861686d7008c013865f00fa10842b98cd316720d9400343698062173a14bc45b08b90576352815c839f073c14b42c7917a278a062c0c30d4e065a03ec6170d52185c1c982f9004603141b2836b00fa214c7f1861700460be41c9873f018a0dac1b2807d10a6227c0a9802f068e0764254815a80fb03141b2861706d20b1c1b5807d05f20e4c39f84c707d2005c6b881531bf2152c254854f0e8a113c44486e486d30b1c30b82f907261cfc30c896906d2187430f815b115626244ac43698c2e0e4c17c873f0c3a187c0ad84c707d2254a163c617018a0e4c1b2836b0afa304403682c70152152a163c0c506ca0dac1c9857d0c2e3044036885905f2131c0ad82c71d4903161c988eb0c2e0be439f807d018a187c30c861d06e242943fa854f0725031630b82f907261cfc26380c50c4a188c0ad8369058f0fa46b882c686d30be487188aa818b2c9403ec6f307ae0e4c7b483690c2e2ce4018806305f2131c5a28b510e3e3dcc5aa888b112e1cfc3c481d90046009c06284ef0c06163c29e8d7102a6056c1c6861d095200044d781e10ee201f43b98a4080fb121c03e477394b2244c52d44878c72121c6054771a066288c513911f09a618e238fc02f1ae11bce81883690c2e0be41c9873f098e43cc61983411156056c211906d0de600ba333c8ab16b601b40ba890a8c83075426a81d68c2f173c0ae461385f225bc57181128c17146400b45cf8b5e009222ec45d1851140e8738a3489bb053c1cc439380460e4a260c1af07c2100a254c73f083e344223cc421142d062e35b818a87fb018c5394239895e12a43d4402b8e86235458c802b03de079c0f6888107fa235458c82390fd21814534907d166508e647087a311aa2c6446b8b730a5617ac29b85391016126c29987cd0472286c1cf8a81062606d40d980d8847317245998763047241f21fec8d51632235c316879b044602f42e48b33008e1d8c1eb90770dd2) (ReplayFast.packedGroup 6 0x31d206ecd930446466c3208d930446037206bc0d723360d3c320834f01bb0d6c03d89c281af154c1a7835b138604246c9834904463dcc7e083450e7a057c85c83d7033a06944fa867913fa29fc229815708ba021e2d4802480f70d246c981272336021c06b90b9009a32742fc89f9027203cc03d812b11aa2c645dd924314021b2c06e89f701f6406c25280950dfa10ec72c8215228503ee2928f5681bb14f42d58e87004a114c2c8845080f7246c6f280dd13ee28042948d1f0462377c47d80f7016e2efc03d8e8681e732744fc85f9009a27cc43e83dd11f623fc5df88910cda27f46f289f7161e385c22980f709462a1428d8d1481af013464e813910c5021e2bf89f7010e281c018c0310b560092043c57913f215fc4fb85290bf2246c08c84831b260d240438a011a3e08c46ef83a711f623fc07b80b710e22efc5b488911d0e04ac33685bb08be01ec4f982eb09360f9c3e887c701fa035c66685450b6e10da03dc6d908be0b8c63f837700f606fc07986430d06191421e8f55079e073c26e40f38db2013430e8dd10e920fac044852301f5021e2bc89f90afe27dc2fc8d9318fe0d2404380dd025616ac46a80251776385c07b80f30c52189c15840f385f21b2c0c2801707d60d0206ec6cb0c361a0c7ab40878d961d7c2bc89f90afe27dc29485f913e621f41ee88fb161e2efc5b48e17025603dc32986510c3631a46ed868301e607e425a82e3079e037404341278a2a049c2bf90ae824f086432d80032172049c4f98137189e009210cc65b0a2a466c47d8b6902561b2435790ae824f196c00190b91b2601341a48c9d13f204e41ff8b8f0dd20f5c093862718f208640124137806204dc43e85c5184217e209bc515233623ec5b485b9025638dc4fb412781ca0d245569143026e0384093465b8cb631e4012465b940214541ad89c32336364c01890b90cb627e492185b911f627dc5b486731c0204aa32dcc9d0c8319cc4fa41058446177c6e68b9708461cf40824515940a0d3c16445078a2a314c38b82cf068d11ee2b7850714f611ea30bc10d0c230d9c1a145cf8e7a189411586230b9d17ee30e861f022517d60da835b0c02156c20445cf82260d1a2c6c0ed03a9008e0118e4a8b17008c34b458980461f822c3c02311951616011881a8b07008c42240558046015201ec023007915ce0118e728657008c19541c9804607222b6c0231ed514ee01191628a6b008c6f344fb8046446226ac023224d132e011904a8943008c641408b8046022a236c0230a7510e60118be48843008c2c2437580460dd220fc02313d90e4e011893e86d7008c2c442fd804629aa17bc0230f090b260118a70858f008c51442bf8046162a15ec023148d0a56011858c84ef008c51c426d8046280a132c02313a9098e0118a64848b008c52e423f8c422f6211cc023205506e62f78047070d060602382a882571d0c336834f13f901062a79193089d000e0dc812b03021bec11c872100060cb47c040038df6060417e80030c4208fa001c18104721c8437d821505fa18848d68031000619840208469159e3c3c061826318a2355211fc1570cc108e60c082fd0df6188435680310472262c0388f0f199d08e63108c24842f19e4515418180621b3c0c082170d3a1cec4c58ae0844b03f422f85330fa907562a5854f0ae224d20c0c97b0df606044bd81d50e7a18a431386a1029e317a0eac1d5042f06e4095d1ad025600c401285af247107663368a6683ab06e435a91ad02561bec58181d5159e3cdc3bd819f03460be45c8879b06820e741a488e91e7d075637d86610a263e020e5ca2b0cf2297a0dcc023235a07520c0cf81042e10e4196412b826a04ac37d86c90c361aac01889150a1e3e02095c61b0df61b24355812b006219140dc813482571b244af40a586ce013409c401d814a0fb417c8031003a024c0958347044a0b141158395073631040ba801e8257007404b83ed006213ec164826d1f0204ac0898cc90ac6107c17b412b803a00c404b83ed09f60b2415e401d85f200c41f6801d030204ac0ee873e830322ac0e58180803b007417c83ed068e088c0528031004a16bc52f836b14cd075e01181d580623624538401d85f20fb41a3803103ae07640ea801d0736067c7c087190489076605281d71d5e0be41f68341006234fc1ca8c65063e3bbc793890e83af0be41f683470e7e076411686230cb631b47c08f370a12073670c872c822f16bc53340a5822e0be41f68347014a075c4d582c51a7e09dc038806d052a0be41f68347047e0f3c30e8819002e1c1c40f8f80814b0be41f68117068e02940ea82c5072222aa052c2f907da0e6c0ba8117068e02940188a990472099415f823f065a008468481cd003a192c04a856f0ad6123c23d42bf814a045c11c817515320be41f68341068e025c11282cd057e0e4c396864b09ce0b1c293848d0ad90e4e18e888c858f139c6bf852684cb0be41f6834704ca08fc16682bd93123e02132c2f907da0d1c30f81cd0c8908fe1168701194e3e042898b2b1e6d08e6011817515320be41f68341068e3cbc111836106ce08fc32583d504720994236858b0be9099601885fa84730cb42b58f810ade123c3838ba4822f0fb417c8031022e13541ca4117822e0fb417c803103960b247c089890226187466441cb915609dc0368b5a822f))) (q (ReplayFast.packedGroup 6 0x5d460a809b216a31020cec3fd08f20f7417e82630b2623e4412839d0d12199c2a4819d0b4a143c18d8571067319bc163431b8b8a0ff41ee82fd04c6164c48087a31312096c38b82c70afe09940da84050ab62e020cec17b08f20e7409e90111ab60e0c265819d05c60c7c1a041a387fa11e41ee875d073a18b42c3817b0d12199c2a481a30b4a04f48088d5b033a0ce415e8b8f11f2240441287a3099603ac18d43398aea15bc6fc84750e25068e28781a30f0e17cc00b85750ac61584199822b1cbe177c19c8343152a0dd20d1c17b07fa11e41ee85a90346069415e8b8f12021e8c18d80eb025a04bc6118be3000d0c6e1ce8265008a3134136834906360d02344c5a3210e0092333cad119ce43742d2458787fa1d741ce854f0a9619442d18025033e05d46ad809b0b0d197e1ab841e8b0f009409e858708f20f743b388f91202311441287a309963e6c2fb843d0cb709941a48c4c8ca32b442718411212e16948ab8d7f02ea308a03fc75d073a18b46458f5500fe099426482c704b6185c2a7854b082210fc2d180251d9a05640ad878717f9185e66485ed8c4a188c07044c98afe2daa24ec62d0aea3a445888549082210fc2d180e10b220d745d28c7c86bb1894835407f87fa01fc1eb835c804f0bf41bd819b04c6009c68f437b85f20bf415e9243093a098a1aec2f902320d7415e837b093b3324312862302b6115645589890b490dee17e860704c6008c921866f11f20b1c3d88903088a129c2a7869b1bf2344a1aece91058e066c12dc66f04c5066e66482d10c4a173c311859102b6132203fc26d02320ff46ab883316321d9c013c5c50b0e1694271835c801318b42b6827705fa190435d86b90d6a009c1bd807f0011059617c83c3093901fe1fe85c907be1da447c87b1107e23ec23c82fd072616c464582ef03b609b43f385b10c0e01fc2ca8e9d0336201203fc07f0d36096c2f5857d0bda2012004c37b0c5a15b413b802708f219041fe85c905fa1aec35c860707261ad422a84ad0ec623ec47c87bd0f621a6c2d8875d19160bbc14d839d04da1f34401826100120b9c0e0831102ca0c5a22ac37b04ee009c23c864107fa1724316856d05fa1aec35c86b508aa098c68f89010f46165a2ccc1b3035e1e7a2cbc3930b621d74645829b03a20e74136880f07ca0f840d784c1080a0d2c16c44558c5a15b401384790c820ff417e86bb0d721ad422a442b85f210aa267c41f15020d2468544558b920e4c2d8875d191607441ce83e502fe0f840d787870ed20dfc41e442b9506043453e8cc886f70bf432083fd0de2008c37786e90c5a15b413b802708f21aec35c839306f60f84317861686f70ff42e486b50ece24043d18c8b072609b41bd837f84da0d241a58105083d0dee3da81d107ca22bc26040278c820ff4328864107fa0f74316856d05fa1ad441280270d1e16643ae839d0709009e32083fd07ba17241c982fd0d721aec22a876911f61ec441f882506ee18b42b686070d6a1a6c12e825f0b62009c2be875d03a2102c0a0837f06f60f942cb842b09de004416384cf1205115641f88250b921bbc378868b0d1216c40e883e50282167c39c838888571ae435d81db03a2181c1c083830d1e097412f8141027e17ac1f2842b08aa1f0a2cbc3fd08f20f74303826d05ca196c41283811c5a1a2c2cb8dda8cb70ff423c865191f2313a320c62d17a615b230bc5b1029517de312862305e20d8c8a18f7305850c5652482c9179a28ea16ac26d00f62c8c18a85f705aa0d940018abb108214c423889f885ab0d9463c85f704da01ec30b88e10f4623545dd864106ca1dfc7a58b410eb627cc2f8833b07ae0e7417689f913b610043f5924b02520b5415446418bee0d942778c790efe00dc5a046178e8609b22fbc26d13fe0c5465b45f18efe218c559832c892b3d2c00e4315a3b20da450241038206005a161c619062902ee17885f106860cfc79e8335034218643118c91002e0b0c19283e9092a02ec36f90228be31894114897681770d843cd80bb092a3c8403986e7079601e2110c22116bd11de1118476859703bc1658690864f0d8419345e780e236aa03bc21500ed0cee3bf8746866b0cd419d42ff8c3a0bfa2c7c58f0bed007e2c7801e899b163c26644cf8b1e133a0b0c58f02c1169e2c785f0804b169c01245a38b4600922d2c5a50049178e81b802482b7056c012415182a200920a6c14d0049054e0a9802482b3056401244b9897200922d4c5e70049130e26180248b23178c01244c5898a009225ec4bd0049150616a87948397072c16444f78042260226ec58f121d10ce1a68a7886770cec3df4029805210ca25ac0e50e910526072814885730d8c15c403989ee00e2016c02d0f15129601687108827406415e40e786c6039a17fc2f5082506b617f81ac8947188c7d8449185f22cc2228c703171910f630c8aae886f0d8446443ff86c22f7a158c36d07c508763808dcc8433120c34f418592ce0ff20abc625043904e630c8b92826f466c1314127a1720ff2084cd7907f903ee20d849081e703dc6ca40b58446013405a40dd9e66150430b407b869e364c1a4835b138603ec4fc80dd01ae03cc4fa804d00f602d60af8f73016a24c2079c0fb01e627e207dc35b1386364c1a4810d193a27d469d8673233503ce6c980d70ce627fc33c89fd0f0e) (q (ReplayFast.packedGroup 6 0x91423c83dd1ac20d8c17f81df120216ec3d182c9048a0e4c03085b50d060a2c148842100a62ea420240d580120b242c482bd0e720b8c12286b506060b9423c818110ca22e40e783fd09be1b1c06a81c511f624044388bbf0f461554279851f090a15142ff83071809071615e85ef171e1d8c02383d70dd2008c27a8c751a0e120c27b888c81ab0ba41728479039e0ff406a8589057a16ac666875d1eaa0714157cbbf11f62e3c1eb837a838b0ba41738739072615542ac80fd0fa2126c745845f058e098c2238dba81ab0af439c888f11162efc58c89b30bc203520c0c2e508f2162415e85bb05d20b2439c800905fa06041d7828b038a0ff40e7c77f10c61e3464441c5838a20cc0e783e1035e10120e7c7cf01fa18bc663864e838b2c644d981b883030e4c08ec4df00c3018424b40d58e720af42c481810ab1033615e8009048a0bf41c986b50b7e1abc3fc82c71d160f9a049c4350119018e62e858112e100a66fc854f08863fd40ad400d894e168a004c00d0e72018c23c800905fa19041fe862d0ada1aec35c860707261ad408e81c505ce0ba404988fb11f224044388bbf11461ec43d181cf06160c1c06a80d300521304200840305de0a6c0a582650c5e1f5440180fd15d6193c34d82bd095e12ac20a80cd0b32098c1578b6c839f16ec016854481270e4c2cd8092838b1ad4316856d00c6071423c40938eca1bc4049419d973203d40e740938bde2d8c1f240758126073c03a411d88f20ff417e81c507260b9c17483e107be157c37785d10ec623e43d885bb0536052c40183e704c212ac569407987863bec5a980f1064a0ca41b08cac801b18b42b6806308f2002417e864107fa1aec35c83930d6a01e4131800d0a5e14a415e819d07ae0f7c1f082f90ab609940e281b507520d3406987d911f2047442e860f0201156e7998462833b0bf432083fd00f2098c2c988fb10e21ef40ce84638ce2107a0cec009001a14a415e807904c60674105cc9d06710676004862d0ada018c23c82fd0d761ae41c986b504ca06740e2cc8b04d9003632083fd00f2098c031800905fa1aec303880511f6164c1fe82fd04c6008c6ef85d10ba61734303884111422014459810f07be0f941dd87fd10a2082c13081c5001a2db4337846284170f94421860715a6304c006841516da19c44c2410f8b9214ac6ef4079801216ac087404f88de0324705826501a609b41e18ee900f232b40278d0f0921043e00482fd0c820ff435d86b90c0e0e4c10582bd0b1214a440288fb18aa16ec0878762841718b42b6806308f21ad4645820b07130f5c0cd420b801219041fe82fd0d761ae4136820b106e23ec1c443a9963e2dcc0ce438984da0e4c3b28b63063e1ba4378859902960dfc8a8431f8bde18bc3b2420b8d761ae41c988710f7a061c132819d81a60d345ee8c6f002a052c31b85c10a89061e70582c71a8619f420f40cd8512155c1f487050b9e3852033c58301ee30d2031c62d00120bf432083fd0ada1aec35c860707261ad410580630b8a17242e985d100ce09b41ee831f0f7a061c2cd83e504ba2014303852f0a5a033403082ef10c21f9c6098147033a22da066c52d0a5e181c1d480cd0702079c414800f116a218460941878f7a181c37888051c2614bc0c3431f84da0bf41c9882711660e241c0831f0752043a1c4c2fd072609742af431f87121a6c09e84a7010d061e1c983e500aa07440f380cc80cf0ff42e885d30b92082c17e860707260f7403382630046164c47d88f9100a384c41287b10a5e061c12e825f00a9061e1c08c130746216a033c53d05e2156a031c6b505fa1ae435d862d0ada1904004820b06ee181c033806304da061c18f84759f3e3e6c1119013022a19ac73c84a302250c7e29e83fd07ba0bc41bb86b5083e11d413283570b561cfc58b86230226160c2ab822b06861d741ce831f189a031c41a813d1219155e2d48591002d0cf6115833d19f2160a23ac2f106c61a4416580ef021a33e43b6418787fa0af42948dca80c70ff435d86b90c0e0e4c34580630dde1bc423a82bd0a5220142bb8827102616ec70b81d10aae0f940c3838888eb0f7459d865e80c71a2c1fe86bb0d72181c1c983dd0b561a3c297852d08ea1dac0f388fb11f21ef441287b1019a0e2403082ef10c21f9c0318c128d1f0ff43038dda8d170ff41ee825f0d160ff435d86b90c0e11d232fcdc1121209946a1841e88eb0e4c6ed85c10b76052a033c62d0ada0bf435d864100121ad435c820b04c60ff41c98ddf1a3e14bc29688f9104a0f742dd814b0eba019c1f3420b85fa11d41fe802305ca09b417582ed0e720b8c64d88fb120221c43d183fd07ba098c1bb862d0726133c39f820b04ca16ec0a5802d0eba0f9c2a2839d08160324626862b129a197a105c69105960fdc67c866f04160b1a267c393057a2c3c2dd845f0f5111d6172826d05d60bb4171853d07fa11d447f890111221e8c2ad84cf0bee1cfa267c3fd07ba0b94136837705c60e4c13285bb036a0a6c300880f0eba146c1ce8c4d080a0d5c169841f099e3e6c809866b0e59156e2e285890e7e2c5c18dc623063511d61ee8d61193617bc5b185c50b121bc402a840b0e7e2c5c18dc5f70226160a0cec82b0711026e0cf8160801318b42b682770c821ad4004875d00fe068c0ce854f0a9619442d18025033e) (ReplayFast.packedGroup 6 0xa413b80230012137c20f875f048a0e4c00380d506c6099464d83dd12021e8c11940d584c60bc4306811d11f6347c06a8588823b0bc429a80d59592018a060c61f19ed026630e8c8c8053002417e8049005202640608263030223fc44888f9104a23ec45182650592091435a846d01aa11e417c86af058e1d747aa844b1bfa0af422d867716da107c7e582110c2103561ee82c907261ad43ae839d07060e0414280d509b605a403040d597da0472060c0290592002412286190d6a190c2218c44815f0b1c1c982bd1d1616b409f40a389a2071426b409980120124014809904da0d3426f81b5059209141c986b5060e028c030828f1ede3012051c26d069a06d408c82fd02c605a43ae80a31eaa112c5bd854f04c637e44398e39015203048d083d7073622ac1628fcf0941028e13684791cde0f7441a88250995026626f82c9048a0fe423c83dd015e02640b48171208102661c980990522018204cc3dd048a0e4c0578061189a0a1477a4029801209143af804905fa0e4c35a874f0d7e1af417b87510b5e16fc0ed814b05361f2c3f6880f01aa00a413680a304c603fc20f8677058e112413e8b9c805304640da875f0e9e0bdc17e8303069a0264064854f0892110c22582c703560c440f08d0704c646841eb83dd08f20394014830b1d4a22fa0d5c1b5103a2dcc4488835027610cc6ab83df070d02661a681b5062620745b98b6f106a048c04c8a8081ab14f417e824504ca035413681ab04c618340c088fb11f21ef440280b308f2465418b831303c20d2c17c843503e606fc070815b031106ae13286af0ebe1d3c17b861916f6341c32190bf08860a7445f8073047a03a45888f5e830311b468f40d58d5e0b1c3af874f05ee1c3c05180d1883e19dc13140af86ae03fc20f40a385f604e40c0404981a20c0c166853d014609940d8841f06ae03541fe8009048a0bf41c984df035611e41ee8233106602bc58c80490b260b1c17d826284670d5c0da8c0516fe100c1d18060815f06d441b88330fb62c64091831f02de1f1c05741ab8012091405184df01a20b3413281b1083e0d5c06a873905fa0e4c35a83f905920bdc35f87510b7e052c0d5826305f606066838b7b030106ae1fe81b5234206ac1ef83870ba20e9c5c082bd0a3a32d416386b7019d03460048245059a06c420f80d507fa028c13281b50e6e0bf41c986b504da001c17382e908f2137c119826306f603442e285c9005216921bdc39d07661d74164423383620354003847900121d6412240d186ae1bac68f91a1035623ec47c890107be1f6c3de87b10f463014204823301a2076c0a5848b0ff60e1c13084ab0d3508ce091823306310c1e1d783b100c10b3605182650362107c1ab81b5001209dc166826d01a60dec26f830686f70a3c1488b9f18090c1e2dc8393060d0b36004824518ba028c13b82650362107c1ab80d507fa06d400482fd0726098c16691a10522137c2dc8306859b03541fe82770d6a0f7423c8c8b03f316e416441b1836207e415ac5b904ed07e600482450d6a0b340fc820184062e4c31f864a83f3002412281b1059a03543a782f7045e0ff40518265036a1ce417182fd0d6a09b427d82e705d20d3418581f904020dec1ea807316f6098c8d083d705690dee35e86bf04ca06d41c981630ff20a6c1f3880f08162a04071814f106e031c5df80f702260af42c4855886170bf421a8e3d1a0e191436d82630c3e42fc8d082df05ba0f5c039814f115506c606a80a30012091435a82c90362009e013847905ca09b410189af0c923e3c008402787fa0fe4132826d069a06d417e875d073a3d542258b7b0e1a098c40a91a116320f5c2ea80268363002416480a304ca06d412283930d6a09dc0d8826d05ca0d340698479061607843ae839d1eaa0c642688b73106a16ec6028060861709dc1858f56865b056c063430b8b56192c322844109c6187c145c15b004906c6051827700120b2406a83fd04ca06d412283930d6a04e41018023036211e41ee8c9b135e24041ce80110f461014268828b060f16ec03042cd88f20b9407f826c845b075c1b240d586ca002412280d503af16ac13b40d583ae3d2c23c82e504da03360c58cb48147002412280d504ee03341b280a3045a0abe2d782c8845b0b8c15783ed0e7e186430e861f22860d041a38367045a0b341f840a385c615d463e87c51c060434289826d065a00dc172834708f20b1400e89ab19923d5422580a2819b002412280d504ee0b8c18380cd0aea04347f4873e860f035413b8009048a1ad435740cd857a046406a827707fa11b439c8009048a0bf416380cd040a098c3ac82af88f20b9413681df87de077a102c87b2485033615e811901aa09dc1fe846d0012091435a82c905ee081413682e505ce0ba406684790b5e0aba102c70f05fe12643c84181840a22fa06ac73705c6002412282fd07261ad406a818107fa16e416484df0b5616ec3ae8c5b04c6008c030830707ae0f747998479021a332473283470c3a08b4162815b07350c1e142839d0b2623e448088250f621e8c34d88f5094e0d24012813d070a11e41c68dbc838b094c7aa8394830316e406a85f10591035606a803107f9035608c85b901aa09b400482c90b121ad40c088fb1ac2322c23c41818592162415e87390d6a2efc2ac8c8b01ee137c16485890a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x224c2a7406b80d62b64075816506c624e40ef8b110546004415e803f058e091423c82f11fae1b7c1fe825b0b0e0a5c07b8f9b02e501ae13280191fae0ff4035818b073a0f0c00884791d220f7462691ed0579062e03580cd048a120c7eb83fd04ca06d417e82f107261d7437089410dbe058c0768329064a0d8420f8209195a00840df81d5057a16240fa84791d721414391818a83eb358447d88fd11fe2efc0f5889109b218040a581670efa33f20c5c49117323bec0a983d7099a169c55c845c80d70bf47eb83fd04ca06d400c806b073a0f0c00884790dbe0f7462691a11066098c58c8b7b048a313c0d1406b80d60afc3ae894101da152a035c0cd05e21d74370894101da16341948325004201aa0bfc4bd0d1101464b784e5065100667eb8018805f0d6c4e3401982fe00bc12781f51d2201441a48019229a01bc178830b0e7e062c18b86df1ec2091c4a6854f087e044c4ad80c720b60582152cba31e69091e1788321048e0c1c046842509da1c9c3db424f805e01bc8aa41f5869200640bf914d05e200bc0fa824f058203fc241806f037a0c0c29e82a485830bc46858f73152a0cd2152d14d045e0d6c4e7866d185d0a5e1ee8564849f014415f8437046907d618f82bf0a9505fe01782f106922b64075893902fe07dc2a7843f2286031c0bc8131048212d20bfc02f01d600fc00c83ef00ad046e1ac89f0807f11142a8402f80320bc41a4801112720c9419180ed00e607fc8a64019807e0bc41a4802f01ee046c56c8939054600640b9cca50685006608d80eb12722b6458882bd079600440b28119007e00bc07b82f1060608bc8c981f706be153c410843f0f9e02b406380fd02fe05841b2801882370bc41a4826506ae107c160811b002201cc076832482370d2413282f102360c9418f854b078611e40b9836505ea0afa08dc06f12ba09941ab841f007e00bc07b82f10692338c08d854715f608d208dc26506ae107c1a483c3007e00bc07b8f9b04c6046c1788cb51ba20d0c10f821b011a25bc211842505fa1a24276851b03ea0ff401b8d870a4213520b9c357083e00fc12283fd07ba05cc15e824f062d05ce1fe82c7007e00bc07b8357083e3e6c1318297003100fe0ef826506ae107c8f282031dce1adc0768d77002100be0b9802f083e0d5c13280eb127215fc1528010805f0d240b98fd707fa0b048c982f1063e03b40398e91057a00fc046802f0972240a18fc3250a9e111400841739fae05ca01fc21b007d05ce12282f1069205cc15e824f0e7e0c5c20f843d06e20d5c0868264862f0bc41a487c500a20c2c1e18011062e153c4a68411087e044c2d18343043e155a18bc2f114ee1a2412384b901190c2e178834912c20c92127c2c705e20d2417a80ed01d609940288357083e093c1e18c8b12c60c8c36b82851d4601d400f42c1879245c2127c2f501d609941ab841f05e20d2418b811506160cfc1fb82c1049d0c5e7cd825a861719bc04542478436091c619430785e2151c21f823512b6086c123c343048e068416083f685eb0bc41a48325078600441e58b110a96153c132843f06ae107c4a6895b02262afc0b080c682e70ff41a48019005f154c178884b0aca0f5c1ee8479078605945ae8efb064a0c8c0178173195a3e6c36b80228033154c1a482f501d609941ab841f01d60afc26a84110d1200941df801919150bd62a982c7048a0bc41a483250bce153c1e18011082213ac01285a3033e092c4c482750b0e096a0c8c19116ad0b3e039854b02f61d72166c09d072d0b1621d8426855f170c1778886853b130c2d1429b975a15a2148c60308721ab2142c2f51ec6023213ec73d0c52189c55e425d82a6095c573815a84af131431386aa847b189465542338d56451c25e8072845b0264060819683f305342d241f38aae168a0edc4bd0b4507163748f1c8363054c01241af8a62249402385e11d82253c4b9401d803a28620d5cf55072d065e0ad85a481f718645cb8ca71c3203ec3964139808e176a087c61910fd0356072858b21c101863ae800994ee153a002c00507fa0d94004824523b20aba02ecc7d218a380a024c005045a0ff2014c8bb0e5a08f4677400580120174002826d18ba0912002c05d0012091430c82fd009200a406a841f000a11e4087827700c214ac0cb88d30b5221fa030c2450c32107c08780610b8a234c0cb4061883e018413b410f84ee0af42c4852900c3137c08788150b760e4c2dc8bab00c1043e58c87e90d0e1d8a002c00501ab1ad400482450052017409c826d0c3209dc63a87870182190c1118a7f0836039402184b5068e09941eb8d011b8211e202ec02904ee0124004824505fa1ad4131802301aa043c02e811d03f2060630680c1028e17142ab8d1f05ba23e43d881690eba00947aa84a7083a138434d80c30e5a094c167839a82d3056c3ae861d04ae3d520a3c0c10b4a056c09fc41d0b45017623c8009048a012401480d5021e08bc17e82630c1a008c13b839319360f7447d88f91202384c40288250f4607e43a7805d073a0e7c773826c80bb14bc1c0838304ba0a1412f85c10916201c45c87e505b21b1c202805d035e051a087c2fd04c6043c13b40d584c600a413b82fd0092002412280d508f2047408782f919923fd430e85fb02b616942c885570a763f4208ec2bd0b1243d206ac2fd0092) (q (ReplayFast.packedGroup 6 0x1d9c0668022825f09c415286cb097a3d5a081c4d9055d029e008807f012a1644081854b0a9e158c20881b112823d4c053410380fe040c2ba8dfd01d225747aa843f01c20d7402e4103802202542e2807b0e86235458c876707ae155c2c88df9041200942a4856305f233240cd8fcf0102109406a40cd87ae173c6644095812a16942d185751bf245b203fc01100fe03340818a0707fa049c40b8a1b14c221dc1cf88d700562faa081c0cd00fe004408186cb025e09b415e824508f21624172839f07ba358478088f919320a42097c1030d96033403f801100f606a43a188d711aa2dcc58c8bbb19b62ccc865907f0ec204bc015898e825f0b8c39c917d05ca2ac4847410586ce0412081c07f019a00440b0807b0e86235458c8235166503360668103025b09341fe40cd80fe0044365875d073a33ec09483cd18460a6415180cd0a9e152406482bf025a04bc1288007207e11e44f9807b1895040e03f801101360afc08182c704da091423c8589073e0f746b0825b11f2068c4128941099603a409e8018820701fc04d82bf002201ec3a188d51632040c2a784110412168c0cf85c50be6092c86385130bbe015a081c01100f6026c2a380e91282040c863887d0bda2bbc0f241038bf242ec17281e480ff004403f86cb0eba3d541e3810302ef091416382f91562096a081c23f0b4e01ec3a188d51776040c5168a4b19ba0fd4534410380f61d0c46a8b19047e2ccc66d83d70dd22ab412080c302ee152c2a782bf0822139c359873504e20e4423e80c70a32040a0bbcaad01c205da120c62709761aaa0bbc2bf02ee37e44398e390a92069c20884e70d661cd4138847d0c1508fe25e8025039b09740ac8ba280ff00440e682c707fa09b415e824504b601fc2d382f91992188c31281f50a96153c15f84111e0a22248a184e70eba031c1c681550f0e09020faccc90c4a188c17c86171922038c05f826512820dec6f483d7068e08ac455407f839a09140e9894100fd0736126801100f61d0c46a8b19039a169c66d8b330dd20f5c0fa854b0a9e0afc208823f0eba3d5421f84e72422090617c8cc90c4a31b48a1834704561974305423f911233220fac23f002201ec3a188d51632073459983d719b61ba475c82bf1bf2152417c839707363d541e3875509ce02a45d788aa839b074c4a0895d1eaa07d42a5854f057e10441048f5309ce168c1c6838f02b2056c4c4824b039a0d9c61941f5802207d411fc617242107d615f8df9041215220e9c1530412153c2a480e9057d06a64fe867913e905fe4fa81738ce627fa0b0c3fd04da0af423c857305ca191a098c9f90bae21f2094c17b02ea153c208802481f31d741e38f551bf2151c71c8b4d1a8e12dc00b83eb034d03362088f050d61025620c85a280d7152c6fc806b02f60f14054835480d71b5c467806d06a9014e6fc8208807f05ec0ba80198412153a008cfd7019a004403580950f8a00fc07583c907860e7400c82f106c61d0c46a88e116322eec3d1805301f205845998403145a292c0d48cdd025229a407b879b1129014e00c806b019a00440b98095007e1f143a188d517762c641b182f10786014c098816187ae07d40b08a4b1ac228320b0cdd3025104c646a8b1916660932029c09506c62b6406680110f8a00fc075817307960f0c0bf854f0dbe194410485a302f2356c4c48cf902620d14120805281f31b5425e85a3004a26240cf8ba304e902567eb8161019a004404a8e91090605cc26883c3073a01ac00c874311ae235446f88e1047e20fc58c8bbb11221e8c0e9824f0d0a03e450d8a4b07b2492c29881f5036a33f44aa8600849f2c64748824f14c2286c5258a6f0c0e14c448181f50fd2129c1be859e849f336c37487610dbe17d20b0c0cd00220254748844502e60f0c1ce806b0032153c34484bd0972023458b874311aa058458c824714c219b43fb424787ba06fe85d90c682c323544708b190f46100c8f381bf01e741a48634095819a03cc0b08095003201ac3a188df16de390447087a311aa2c645b483c3073a091c1278a2d00d603340b9867914c1093e1eb81df20ee0f747cf8c170a82220204ac2f107960f0c734896f09ca1cfc0898095018d091e46a88e116321e8c2018b33037d058606683c30022006403581730e8613441ce8161049a08d6865867920fd058646b88d511be23844128b1916de1e8c7208401080605840dfc1b513b105860c181b5036609fc4e240f3819a004426883c3073a01ac00c82bf046a06fc0bf874301e61a1446a8bbb1632235c41f823f03a6058407cccdb07ba03e427f8d37141903ce46a8bbb163206fc11f81d301e6058650d8a2d14960f642e38bf302523a2c22c803881e70f5c66d816107ba1d8468480f3141908fe46a88e116321e8c61c81d282ff026c0bf854a83a7272c4e2861513b103e61f083df07ba0f945068843120e03e4259409b8136152a066c961019a01ac3ae85050dc20bc4194832506c2220c65281d30cc63d02104c02515a216920b0d0c7217a2cca04dc6890cce152204ac09b02c215bc04a823e83eb171c2e48a4a83bf172486341d594c2062e3368a6880d70064035818b02e607547eb8011007e099474882bd078611e41ce83fd07ba42245c7403f81d600fa0eac2c7048a1d3412d418b955201aa0b9c01107861b8c225870902cb) (ReplayFast.packedGroup 6 0x1ec58a887c819b033403f800b0ae2152c035810911f61ef45b4801100f6032403f8ddd087601ac2b8809b18ae04b464a8a11138a19ec33680e113ba055c509412d93fa19b406589fe8213155c2e28ddd087615c42a5809b0ece0f5c385820f021239a42b38fcf01a9033603f800b0ae2152c00885a5184237e2005c01100f601ac03f84830e86235c46a8b7316322eec06681311666336c585907f05761d8441f8d610bba28345f98531129e3a64005816f035d0336008807b0e86235c03588d516322094056807f11be2244066876720fe0424336907c82132ac407280f9898a0b12066c483002214f43a7809b211615fc05687630dde35840dc89c510ca22140da84d9074102b62e285f9217616941ee917880a7029c029406b80d60ff4530818b010302f4084406b80fe020474885711eaa01ac36582cf04d612443098af880d701fc0408e911eaa15c403582450022001417e857300a6172405688f90f620be46648faf04c6008c3388695083e094c64e83991bf2152a056cd1f04c63ebc66440538ae200440968052810301ac122801104da0e4c03f82bd0b12020405385a70a621b2c05688fb11f224045df8e9d0f460fd41318605025a0dec13285d91aae34dc1ef81b6815b1b2c00887671cb60f5c17c875d1a823d541e3850d01f20d52040c06b0b120af4122801104da0ddc03f800505fa15cc04088fb11f220fc3d880ad0a623a7440282e9019a0f7c1f0812f095e12b402a412f8c121bbc34940cd802209b404088fb05fa0af40568531100a0ba41718e9d12021e8c47c87b1113600141c98377090614f406680230d2a1a4c257848b07ce1ffc4238aeb081e18e418483050801033604088fb002209b415e80ad0a623a7447c883f177e16242418cc90c4a188c3268531072634dc48384f901ee167c09e81f5018d02b648087a311fe22442c4801104da0e4c29e874f025a09941a681b505f202a41eb8d570f6a04ba040c2fd0b120af4008826d07260ddc02387670ec617bc1eb86e900461bbc1f283bb05f2332431186250fa602a40568531019a21e4036cd37120e114c07b80fd0bbe0d0408c837480d7004403d8b15010201fc09c857100222ccc1eb806d025a01aa036ce911eaa15c400882f919920e540ee835500da0514315846710b105161988b0482730204008807b00fe120c2d3874311aa2c645998cdb027204b403586cb0eba3d541e380f9888a14940de80f90a9d04e615d87610e86237c44888d517762c6446b883f16e60ddc0a281771256291452091f70bba04e43778a4307ca0eec66486230c4a02b406687390bd60ef40f3828307f60c42066c83f1d320334304417785761d845dd8b19107e14c469b819113660eec428800b1d82193432a9005105e3a640db400b80161054304414585761d844fc8a0124861bbc29881af001605120b7c605036d05162578608810301fc00880a7025a02042b880539bba014c2a5408180fe004403d80810e86235458c82f90f4202a2097c3af020504b62bf84c90a963d54074895c8153029c008812d1eaa0f1c22284c90a9e37e40548454825b25740a98396810b021446140a78d961d7411f8f54812b056c4c488aa810300442e285a502a625747aa84450fad01fe096808100fe02540538245058e004409784788277350c132412f84da2a5c00382651a86096a053c0110102025403d80a714122c5462740a78022020404a807b0e86235458c8c4f0cf2284204ac08100fe004429e874f012a171409d80a704ca0e4c136824508f20d340da839f1cde20dc41d87bd1122303466c81ef0205029e008807b00fe02043a188e10f46237c44888d51632025405385c50b5204ec6b0812f138904ee5888dfd08221a22097cba30d961d741ce85f4814f004403d85570b8a026c2b185610e86235458c90c70ece1d8c1eb86e906650206040812c812f3324312812e810302040bb808100fe025c2ba92030f721be45438bf8812f004403d80810d96029c1bb807f0e86235c46a88df16e620fc58c8b6f112239040b780470ece1d8c72d83d70dd21d741ce8f5509a2090406180ad0c260d1c1a0837504861cb42d8851b09ce18042a791a7030603247158015189607bc177814b0fce0e1c0a284fd0af90206053807f012e04ec2ba8cc91c062a0c08685130846163c040853b18d904ee05380970b9215cc0028245002209b4163807f04ca0d340da8cc9034623ec47f890111361f6c44887a30b5a180409d8489024603242a78429111218e41bd81ef1aae0f7c2cb41a399920be42e482fd0baa098c3118625025e044c595858f0ece0f5c0d14097802201ec58a807f012e15d40b7876707ae33247018a8308563f9a04bc16f002201ec053807f0e86235446f8b1911221d9c3b183d7199206a404b819f0b1e13bc11a867923e211dc02b4235944e271c09c81b510ca16b477e409785f20e6c0ee8b2b1156025c2c741a980fe00440b7807b0e86235458c87630ece0f5c16890330cf240120d1c34108ee0dd20b7c5c9014d04be66482d10c460fa41f581131f3a15ba066c4af0935029e096807f002202542d48557025e17143a780a707260b1c1368245000a15cc06688fb11fe226c3ed8891034605bc13241a3962203a44ae849d1ea905be29e834d036a18042448123019205bc2a78103085207bc31c40cd8ec6))) (q (ReplayFast.packedGroup 6 0x3862c180f723d5036e03085c50012036437485c5012e036c6a18e0b000e09ba06dc583022a2a1c103887e81b3002405f40cd98ae19e44e48e0b143901862e68a451482388c030866d1ff101862e6892b001228bc52085d30ba2018403d85f90e86235c46a8b730f622c642dd80cd19361d9485d83d707be0eec1c382f90146052c068c3bd0d761ce4035842d0159033603d874311be2dbc46a8b1911ae2dcc2fc85cd12561ba43b086790cf61b144e08105139501862e68a41019a42ec0688c9b11f62da433c874300c245ec1a480ce81a3173437480d106b63d1c13389ca81a3174c31788070de20f742e6874311aa238458c87a30cf219ec8bd89c100a606d408589ca819f088c05d40cd8b9a29040678743019a235458c876507ae2d4c0a99154819f1cc47a340cd8ec21d0c46a8b190cf61cc44e040bf962e0bc418d873e815f2c5c64583c31282054c75140678512019c4e740ad96e22c7c420830d0c7102a633689ce813719b451a4083948219b4521407d8e8604ac09b4079941627dc54d83dd02d64522030c413148101768f282031dce05ec90681fb0ead014e203879d0805011658a8c9a807f0c3c64d402b801200a61eb800a804f108c315400b85e6002a008cefb1f3e01e4656848080171a4403c400980164764005802700121b444c1400980120bf4004800b004e0bec131844907fa004413686d90d5e0994721834d057a490c47d87bd0e19009e014800b004e186c3688d390eea0592014c00b21f2009e00483fd002209b400282fd004e11e417283dd0052098c0118c9b0c1a212488f88fb100a04f4253859d004900a6004802708f20ff4008826d00161864014802b007e0d241a58083083d00fe2e4861904da1b645bd8e7503c2063c29383dd073e0b941888f71102a0b4c58c80db0e5900ae01f800a805300241fe802708f20f74008826d073e0b9417e800b057a16245c7804511f623e41328bbf104a132c1c0813d04b2097c05782090a9e03a48f4402780120b1c015802700120342013c00907fa002c0158023000a0bf4131860d058e1b6402985d511f21ec434985c90052026402e80270b2a377a029c00b0012098c011802905fa00440c0875d1eaa0f1c225854f1bfa38e41ba8371199100a617e860d000a0af42c49243040a23e429887b10cee1a4c20f84a701320304145400980122a9436c800a8013002c36c8053001211240308e3c8013014c004802900fa026c008807b1626004400586d900f62c640ef8b8705c6039422181e480fb00a4008807b0e8601f404dca2d0ce629a203ec0110052014c00586d90eba01f467d875711aa2c6404d85c50b52155c2c890c71746149c30d81bb0e59026e2d285a302ea459a03ec07b0e86235c46a8825163202b46b08a130ce62822035c2e71021014e004800b0db2004403d875d073a3d54225854f0192312c0f086da8013014c00580110db200a43ae817f0892002471e40538016004436c8a07005201ec02985c902e627d45ce861b23ea306a029c00b00221b6401489ff140e01ec053875d14020e7433989f5173a1abc029873d1c5602a41eb91a08053004403d800b05f61b645bd8e7503c201ac015803f00522cbc60140298c3201ec50d85c90e86235458c87630dd2198c3308cd5005101ae005801100f6281c01589f307ba24a401fc6d9013239d45bd861905f61d7457b82a3007e05d41678b610df21694766898b0cd100ae3ac800b8022002c1b282d5005601f41c9824508f20b9403582630c0a000c43185f1000a0bf42e282bd0a622a944208805128221e441388b302c634d404d8653098d026e0a0924c812319f4163407f85ba13a203ec00b0006004400582d500fe00ac03d83650a7a17c403e407f80d6004403d802b0016000c16a8ced0e86235c5b98b0b025a0b541cf867b05ca0d9429e8b7310820ef460183130a7214dc0f385eb0a661f3403f874310160e7c47087a3150101fe0d98a9280fb1d0c46b8b73161623843d188df112223545dd8a411422296c2e385b10a620b94601839f230a30b418981c31c9a0f9c3e380d9036a0a34141406b80161dfc431833b168200dc284809080573d2c005c07f00d6002c5308011102e049c5038a1b073e01f446b8b73062603240678011102e049c5038a1b073e01f446b8b73062603241fe83bd180623843d188df1122418c1178a4b00562de41cf89470a7a1d3c2a5857f13b206d47368c0d02062a041ec85cb0e39002e035807f0022002c136824508f20f74066809b0b921d9c47d89010f7a1e8c4848e6f083e3274132409b80fe03342b88011001609b4035847907ba091404d854b01921a2426180bf0b8a1d9c47d87bd1212325c20f8265041e037205fcddd087615c42a5809b1d22169409e9011017e310c0a688490c5209a40e240cd8022002c136806b08f20e7c1ee82e5048a01fc2c482bd000e35846f488f904ca2094265813d019a0584780860504c6057c55840cd8afe026c01285a5098617cc3cc81991509002e008807f00d6002c06685c901c201ec29e810911f623e448087bd16d220943d18b0b18ae04bc17283dd073e300c716917f06260e040e08143055a264c3e387fb07ce37fc713412f942227143368e0b1425042603f806b001603342e487670ec6358483f86e9021204b63368a12821311bc7d7866081c3) (q (ReplayFast.packedGroup 6 0x23ec47c87db0f7a02b4338806680db034c42087e90fb221b440a86710a8a019e21886c4809f174c2e885c5009e0f7c006911e809f0b9c17483bb00aa1f4c2168101015a1f6461a40358012002c1fe827700920bf42b9801104c6008c016802b11f21ec434984a7006a099416581f2806b002c1fe82fd001201242b98011004609dc1228263005a00ac47c87b10d26129c7b682530b6e0e4c0da85bb0b4617142c88b8109e200d423c82590cde059a01ac3c3092100ae1fe8c9b0eca00ac23c402d87260af42c4811d0462490c1d380b711f623e45df87b10b6e3a1c7b6869308be071c1b940118016002413b80110a520af4016803508f2025c2c8853b033500d613683fd07ba001c6e0813a805b002c0048277002214a415e8245017e02141788b170e7e16442d4862301121e1c0898b21083e3f64048401180ce002c2b982fd001201241fe8035002209b401688f91ac21d9c1c48478805b091413b8b7310823a646df80ad030e16ec174847908520cac0168265009e0d3475b40118016002402482fd0ae6019c01a83fd048a09dc1c98011015e2c5c47d88f911fa23fc4808479100a1ec444887a30b6e0b8c2dd873f017e02140c386230aae0cf4132811305560d0c5908349083e31340f5867d06f210bc3778694806b19341fe8245001209dc15e806d04da00d443c88f90bc23a1c3b18d610ece011c22986e90dde11e41eb85df05f2028c20f81190cfa119201ac5bb07262dcc4208e99015a16dc174842d086200d400788ad0d020d2c2a1879280db0af41fe8245001209dc00888fb177e20143278e8705c603dc2298f9b083e19f4163873f0bee0dac1134067801616242e282450ae6002413b83fd00ce09b404b847907ba461440a865e80cf002c2c485c501b100466b0876708f20f5c008402991be2dbc46b8b730cf21b12013c2cb0aad002e0058a6103160204005c00b001200a40138009001616ac33d871513c2315c33c89c9143a350c1b38223145e02d43a180bb01ad009e0058009004e00a62d58a32804f002c0138009005216ac51b40298b56235458c85dd008e1d8c37783530faa347c3038d610ece0f5c3748bbb11ae002451a8a0b00220be40148061036a27246a18e0b00ad018646a8b19008e176c43287630dde237c448860109b219e428f402993ee28bc2988eeb00d9002e0148ced004e002438a800b18ae1d0c03e8349069e3d0410c921100c219b44998a5b0206273c68f8a4101ce23ec294823109a21b7c4388bbf100a322c74380b70b76284422f82eb094a0f9c32c854480c300244e88c9d01ce013452186df0a4a322c3ae907d218e2c3c47d8453177e127c28183d1041203dc34481791a49002e014802711aa2c640058a5b1a3e2962005c8d51632009c014800919da1c54863800b2449012e2f7884109ea02dc30081b50551002e46f889105f2235458c88d71a3e1d9c3b180470bde24dc1eb86ef06a60f943ea804b0aa6002c4ff80611e823ccc4e8404b96321d8c3778d1f0bde011c5dd8a430a0614a4025402980ce00a462b8743139e01ec2fb8cb48053009c014806714b6002446a8b191ac21d9c3b180470bde28441eb86e90dde00440cd89fd00f60d4c3ea83e511aa2c646b08a1105f22eec46b8b731266290406690ad0c9e046422982a90bbe324c4f381e90abd019e0338c570cf21d0c1a4807b05e21cfc2fb914d019e271a033c0270052235446f8b1916de3584033802700121d9c3b183d70dd2021407085570456173c251889d12c9021617880bf0e7e173c2ab4067804e23543268067148a2c643b180470bde2484042406791aa2c646b08bbb0012181c3b38763008e17bc1eb86e90dde0d4c1f287d500ce01ec06880cd05c60be47638a0c81a3181c08c80d10cf604144f140d18c9e3b1c05b80fc819b235c58f8bd111aa2eec05189f900c2272a051c64f1d0e03dc22983410bbe0dd2033cf9f002241ca030c8df16de235c5b98336809721042db80b7055219e40da84f50c0100a60138009146e28cc014804b11f62da4066404b801235843b38389141500a60048a33005219e433d8743143a27841a480cf00f500a60048a2f1466235446f8b19112235843b18c55171e282c377862f07ae219444282f90e9e19e433d83a113c213441118f550599004617c83c30021009e2e4806700c2174c2e88009004e01ec38a874311aa237c58c8b6f005247c452c89fd0eca261c1eb907f07760be43d58f41043219d4799804b139e469c81640298012019c013807b0ba2174c030871519da00a4912874311aa2c643b2866d07be0eec1eb874311ae1ec45b9893720fa27fc17c85bb014603445ff402980f6174c3b092250dd61bc431780da804f019c0308009004e03a408188d51632326c3b280291421040e62b89cf1e82327490840e980ce00242e28061004e03a41eb83dd001604b2074c7650cda23ec5b48c570cf227447108a24804f174c2e291f10ec20bc439f92250dd61bc431780db06b60d644e890f7021a08ec013856e81b7201c3a188e10f463d04908867b193a43bc029406780c2171400480db01b201ec3a188d51632019c64d80971421019e519874311c21e8c46f8b6f13fa24cc2e985d10b8a1d8413989cf00ce350c8ad40db80c2171400480db01b201ec3a188d511be2c645b78c9b01c3025c0708e0b04dd) (ReplayFast.packedGroup 6 0x23ec131827707260af429a8529161e2f0c1d382ed05d6117c00788690a3e333430081b500a9009e01a824500161d34131860507fa029c23c83dd0d96002401f876712021e8c3ae839d189a13041328049004e01563b388fb177e098c13b8393057a14d42948b0f0ab20bb4175822480a7002c3659156806b002c01a818514c100fe2e28048806b002c053803507ba41fc031812c806b002c053803500aa01ec09588d511c22c643d1803f000e358476286f516c608bc1c388070bfa014a02ac0350c9a002c05386cb00aa0d641ad866d13ce273c0738071097a01249088c7f04ea2e8c0cf802480ab029c365874311aa2c6402a803f8cda284201ac0350016029c02e807b0e86235c46a8b73104a2c6403189ff14260e7c01f8d6080c71b2c37c825710d5017600580a70d9600243a68a1300ba0d241ac835b13d227440738071097a01242e28767242223ec64e8c7f009a2efc2818cf9086e03dc6e88f1680931b2c024405d8e86235458c80559ac2013e2e2804983b6455a01ac00b014e00245198a0b013600ae36586f90c421e6c3558007097a455a008c39d01e9002e008800904ee16ac00882fd07fa002402482770726002c316802b08f20f7401a826d05ca0e7c02782630b2623ec47c87bd1c2620941c085bb0b6e097c243404f87fa013c15e800704f22c3a01ac3fd08f20f7417e82770726015462e8263004618342c988fb11f224043d887a30d2a097c12c85bb006a17042db814a806b317413183dd04ee201417683790b6e133c02e85571cca0b2c32d80628057004417e83fd0012012413b8393001600d4136875904c6008c036860d057a162408e92430a5223ec47c83a7177e1ec42aa869308be01ac42f85b7096100460088009005a00ac008800b001200f62d58a0b189e23ec5b4874318ae1682015c011001200ac016c5ab147900ae00885ab0022002c00485c900562a6c51a87630cea19cc47d89e1143a2da441c807b0e8500ae00885c905f2002c36c80090c3236ec645807b0e86235458c8b330ec60f5c3748e1501f50046005801114de00ac83b802d21161d9c0338080805b285447d816b16d228043a1805506b227aa015c00b00da00440048a3714de24ec00586d9148a1d642e68a63191601ec5008743179a235c46a88e108c2117c5b98b1917761e8c92380ad00560eec4f5806b1756157a008c00b005a180c30680850022013c65a8a69142627fc83e816b176601e2008c085005a18343018011001602445348a1320fa00f447d816b16d227fc3a181070e81024630186d91cea32d40f0807b0e86235c46a8b7316321d741ce8ea1140e17e48b94085a12a00b6008800b005a02140368a1b012201ec503881720c601e43a1839f0aae235c56182dd043e2dcc4ec8c0306ce3462048c02d00160214027806d143629a4732894700221b6400482f100ba015465a82b90b8a155c08d89f10bf627641558743036a237446f88e1114a22443d1875d0c020e74471840305ae0f5c1ed859b068e0f9410886ed0cad021601680110016292c0488a69015e028c02a8084815f00b4008809114d2002c01580a2815b22bc1c5402b8db203040158b2b02d217cc2878024814719d44f840919496002c30c8759196a021640b807b1d8d00b6005802d009e019c03d874311aa2c6403690c70103171403c407d93ba19d4509407980161b6403c813f01c901e600586d90b4a013c0368e650e7e18742fd912108f605442f185070e5a308c3ae406d9cca0be4664861d0bf6056c0cb855707d23f42033c00b009e1b6400482f1196a0bfc2fd8c8b00ba17142ab90c711f62da43a18349229a087c1a1405d996a17ec17f8e650db215bc2b5829500ba123c031864b063a1d72027cc5b021e03942d48115167d00b6008800b001200b4027807b0e86235458c803d0e86235c58f8bd111aa2eec58c8067008e347c3b185ef1486140c4ff86ef1d8e2f3405b82a907ca0b9c06981e280cf17147fc802b0b9a19d44f1404f8016004401680350db2002401e88fb16d2315c3a18359009e019c294832f13960bfc5c9406786922efc36c875d00aa453431d8f1b0a15015636c91e512a2199c344404f9ff219cc8bd805d0b9a3d1a01ec24701e500d61fc800a805b002473a8619196a078403d874311ae23545b98b190eb200b43b18d61007a1ba41f9402d8bf2300c85d402b8db2051a008c009147a002c0088a9b146a00ac03d80790e86235458c8d1f0b8a3324732861d032d00ae015876311f62da462b867504f62722015c5c50b9a28bc65a82ff0bf615ac14a805d0cea2782008c0091cea18640f08cb500f627dc3a188d716e6300c6648a0a8017002c00482770b56004200ac00903ad004600583fd0022098c12282fd001209dc01687390a5a14a4297811d005609b400a82650ce2082c20f4015872606d41a680d3006a005468f8b8111f61f6c3de86710246122436240158ba2174c00a403587be19c42c988fb0cde1bda00ac0d3069a0d4c02a87d5002a04045be402b80160ff417e8009009215cc008802304c609dc0168739023a00ac47c87b11eda23ec44d8303048a19c429f863903820a040f8402d80160ff4008802304c609142b982fd0012012413b802d0aa600d4136804f04ca019c2e285911bbe0b8c06e846280cf30842bc8338809f0e4c036804f1a3e)))) (q (q (ReplayFast.packedGroup 6 0x2cc1ee8d61106a39b423640f781ee03e62e285c900ce169207bc6c10d8621740dc85bf029503d674d85bd0b7e0742004c009047103ce00481ca81d3002426e40e78012214a072c0090b090386004906e81bb00240c940db8012418206cc0092005035e0048f6681a700247fe40d1801240d2067c00921ad0336004902280cb002403240bf8012250a05ec00914d902e600482f6816f002416440b580122812058c00913ad02be0048a3a814f002453340a1801229d2048c0091455021e0048a48810b00241e9406f80121b9a02fc00914bd017600489ee80a7002450c40498d860ada01dc00900ba297c01d80030002014a01dc00900ba297c2d7800900ba297c8108a61007629644fe893300922904095816d11d216fc45888d711c201bc2de855d0d6a1e5c14786e916e61e8c5088c050632085412b80670186469c064818880932c8c59e80490012297c059805f142101be0048a6114be296446a8b1910ba235c59e85bf0f6224cc8f88a5b00021d8c3b285bd0772174c05088a880bb002401d805d06ca19b408b405d801200ec3368a6713fe29a402e8b230012299c59e80b31522284c2d7805f00010186366823e80bf00d40338b4c80bb24dc7fc8a430e86235c46a8b3d163216fc2de8e9b008e017439c874311ae2dcc2df8b3d1d3616f40a5877d03ce0c443a8871a80bb2eec58c85e1223900ee004803b06ca0174042401d8012007202ec05d06d200ea02ec00900760b541b280290e02000c23f805d0cf228ac3978a490a621d0c00ec8d5230a007202ec0091dc100ee004803b14ea01bc048879b00b900ee03780910076021c43b403b80120244030806f0052017c17b803b00ba188437c8eff046d01fe11180a70f0e11dc03f8016807700ec3a188d711aa2dcc58c80ad00ba188437c800b00ee1ad44bd88e90362054c1ce86a280ef03e437c862108a208cc03b82150b4a038c3cc80c6815b2c2c0b6879b2115017e0048091045e0184037802900b6017c10b40a785f2056408a85a907d606540d3409b9e1622aa02fc009090600ec5248ffd10ee235446f879b05f22c644488a6d0bde2e3c3b183d70dde18bc685886506ce083202dc0091286286483c82e5073e05ac64d8d6116c602c48bf85e908060acc280880705b2016c02f82870e9609fa048c00900de0bdc038871b011f1ad400086210df20a9a01dc97d198211bc582803b0442155a03ccc6d1f390186037807900c21d0c043c8d7167a1e6c024406180f202f43a1806100f201bc46b8b3d0171018603c80290e86002446a8087149219e45158e0b019633046318a6d0b8a0182043c00917762c6429885d7124a30a437483d720f20be411185df068e114c65d40858b5e297a040c0090db901e62d7807080df002450389fd1236281433d867913b627d43cd82231e7a280455d80010e86235c59e8033100218d42de89f302e20e740a5806f04a61242037c8d711aa1ec458c86950bde18ba027c5b306c900a60048239009e28cc01486791439013e00490e9005216e4018c009042d00a603d8009005228ec51989f7124e1d0c02788d711aa2da40018b3d163228f474d85bd0b7e07442f7878f07be018c34683e5177228d2014c00921d200c401485b9007300240ec40298b720024326874311be2dbc46b8b7300de120c4a1802900e200e41178e0b0d8a275a014c00912861d0c46f889111ae235424187370e7216dc03c8e0b13ae19ec0144079801229d45dd8b191ffa292403280471242012a01cc00914ea1d0c46a8bbb1632235c7fe90611492019418a80471d32210449085e1082e00e4232407180120952037c009246d01b61a6826480d3002428a406782a625ec0e640638df21884330846910d50176000871a809f002402740558b4613140cb4053a04223a2027ca3b07660722024c00914be0004548403f8ce219f4131897d058d00f62e68bcd0e86114c46a87a50cc100d62ab8014805b13140434015853a16940ac8016801f09bc508400b818611a4330400980124764005400980160d9400a802d0012002c3af800f0be22bca007c03500121ecc007807b0e86235400582d5000617c40e79185141500d600583650b560024005803d006a28ca01ec75f08e22bca01ac009001e01ec3a188d500160b543bf80030e02322451b8069141500b6018800a80570bc41b0808e801f3f5c005c009001e075c0078009005a0024015807b0e86235458c800f00161b2c01a861b0b922ccc3b183d70dd21b4c01e82f900ee06aa01ac5ab1466026c3cd867b13c100ae007800903ae003c004802d00560d64007800b001216ac4f08b070f361c52015c00f00161b2c00487430b56235458c8c4f1916282a013c1490be5003e005800f170e029c30d86cb01ca13148518c68801f002c004803507fa09dc12280a708f20f74007826d05ca3704132802b004e0d2c20f879b04c61d9c30288fb041614d2013c0a708f20e7c17283fd07ba1a1401382630ece181447d88f912021ef440288250f4616ec14383110a5e11aa015c03507fa002c053847907ba002413b800f04da370413285c50b120434610856f0af2009c4a485a2804f029c0158478801f00d400580a708f209141fe86cb00120bc43a682630c0a009c1a4804f00a601bc26884bd001e076c012873f0aae356c6c58dd0801f0f743b388ff1122) (q (ReplayFast.packedGroup 6 0x7600382d500060d9401a87430b5e0d9404380bd014e14c4306801c806b001c16a80030016009c05383650e8602f4306801d0a5602bc46b8b730e721254029839f06260324239806a804f0da400340258f0e3e2a009c3eb002500363d8800d0d25004633a867313bd001e0038009000e0ff4136800b002200943ac8478800f001c01380e8805b16ac0574027800e0204005801105f62dec00380b90c3217243a188d516321d8c3748c751c2a25e46534007804e002c0088619000e00b42bd4007800e18646648052805b002c0088027006a186466480071c92247c0b68a14804f00b406c802d0016004430c8027015e00fc01e8086807f00440168027016a08bc02d800b0c3200fa013c74311ae002c30c8027007e42bc005879b0e8623545dd8b1911ae2cf402c403f936e155c04b402780ee16e4013402d8016004430c8b7b079e00b40508a070f360ecc47487430d6a235c6dd80b3007e286a016c00b002208bc01680b50eb2016a016c00b00222dec30c83cf05f601943a188d5163201e401681d280f31d0c46a8b1911ae2dcc056807680cb002c5bd8619079e063c4db855703f2005a02cc5b920e2033c49388b10b9a2e3c374811f194e063469540358756236c3f940118022002400880d9001618b4008803500f216e4053804b8cea017201ac0110012004406c800b00220164316874311ae235446f8b7316322eec5b7889100f216e405f80b5014e21744c385ef07ca0d4c3ea804b0aa600d405e859307ae0be47998337016100d63a188d711aa2c645dd88df1122261c02585ab00ce00d2025c85d010e034c06d80651d0e44043b185b70caa012a01ac5ab169a00d203cc74311c21e8c46a8b1911ae2dcc59e89f7015e249c51a8a910b7e21741d9816d130e17bc2de83870f2e1f1c04f828f036a2a2202cc22f0e86235c03b80270b5616e402d4027815e02cc50540118016004405b826d07fa098c02c800708f202e403f82bd00f202dc1b786fd0dfe14ec2d7806721da009a03fc095016d016613183fd016e009423c8059057a01f687c807985fa0014055924280b302e413183fd016e390c02c82fd000a008c3068a910b5e23bc47388b516321a4c68f84a70b8a168a02cc6c9026a02642258058804b02dc05988f901f500460088025014629a2012c011000e002c03e80790e86235458c802d00fe026c33a8024813724dc4ff816d14c500b605c802c80f30044003807d00161d0c05c88d5163200b404a80a7017a175403c40958b5e01e617c8cc91fea18742fd80d5065900b61b786e90ec61d942e285c907ae019c01680c4804b27ac92189e28023002c05c8011004a281c4fc88b10dd20dbc74b402580221d0c46b8b73167a002c03c80a101660ecc5488a1b0b5e1ad411680c1013214440ad80250a1e17cc3cc81a501ba031a03cc0110e8623545dd8b19045e002c03c8095014e0384043807f17e643e402d409580221d0c46a8b1911ae2cf405c800b0166026c17c90f916aa0f5c54885af0d6a08b40608099012902760718148813741941da81be80f300443a188d51632235c0058449026a01e403fc0a701a6347c05e4079889204d405981bf05f2379422487d70ece0f5c07388c48023002c721801102fd01de05a89f321a21572008c00b1c860044053806b8ce6024202cc0c30c361b2411b83cf01822e8c0a780e30221004600581210e86235c59e801114360be454885af0d6a08b406080990aae044c1f48fce8023002c05c8e430242016417c8b870022112c221806b153216bc01f406b85f2030485f811305be01cc071883080230be43a188d7167a45dc06080990c9607842d7801080b3434448f88e902da1ad450a80990c360d4201fc153041100460ad854f045a03242ab8011189500ee0aa80c6801700ec05b8369017200ec05b84fb07fa09b4122802900ee00fc47c8b3d016603943a9847905fa1ad42d780f5001500fe014803b048a0ff405c8077016e13ec13683930a7a17bc01f8589057a35843b380470ec611e41eb86e900b22a4447688ef11e6226c3de8bbf116a1e8c03c82fd0ae61bbc31783e50776211c45387fd0fa601fc20f81ed0cfa18e4188840f0e720b9c174806b0d322bac20688e31cc501fe17c864d045e2e5c11185df047a1a04311809d068e12d4241809a80f31d8c374876707ae188472d8e1501ed00fe1fe80b904da03ec23c80f9007e17142e48cc1058e19f403f841e807f01e420f867d007e3ebc16340f98c9a188439d803f011503d635a8005019603f203bc0b709f609b41c9853d04c619c403b88fb11f224043de8b3d0f463a6c2de85bf0ea603d4177863310121f34188831915020ba4149407784c619c420f80b700ee16246b087670ec611e41eb86e900462ab410980f78b5e009e17c806100ce03747528073002a009426284c3004d01de2f7826310ba19c43378605016e13ec136853d01f601dc54888ed113603dc17e80230baa164c56e8c8f07be134c1f286390ffa07bc0f3826081ef09b407d847901f209b405b8a9111e61e8c476889b01f611e41638571083e13ec3b381b907ae201c17c8c9d04ca039c0da8a8103de31ec31c407781f611e405b839301ee0012005c6210df203f4005807680b31ad402c800480f31d9c3b183d70dd22e5c2ef823d150e173c03c40fd8df2188411b40fb816e) (ReplayFast.packedGroup 6 0x3d042b8800b008a00c4009806d198a005c05c85231d3e145c394801b00dd00867a09211001601dc0228031004202e401d8049009a02044bd8073087612ec8ac403b8016011402784450d9a14943948ba300c60204021803a80c7002c02784bb09d9010604b80411532023403140898972168a031c209013500e601c809d0db62a64026806280cf002c00cc035225e022c311815b00310146005809f00a10036676800114b2298452d9005001a347a028c04500c2019c027912d195a014202ac0450062008404480490132015402680951a8a01cc21f8d6b0be5027e005800f008a01dc0308067009e01cc1cb804d02f9000e0018494800f0674003409d8402001a04dc951000d01460288006813309f400340979dce001a04ac285000d024e2fb8006811b2c1c003408b952a001a044d171000d021e41c8006810b1adc0034081811a001a03fc8c1000d01e68f2800680ef4494003406d877e001a035c9af000d018e82a8006809f3bbc003404d81da001a024c325000d0116179800680830f0400340398406001a01bc1f7000d00c61b08006801f003c00382ff006900964f086751469003e007802500ad00be2788166804b003c003800b06c63d04161802507d612fa007c00f00be002c01c800706da35647cd85f70669003e007800706da002c17992111ab2088c2fb8c608043001c0fb81ac801f001c8c9802d004d002e003800f06920084018914d005e080c8f28ee701ae05ec042829f0016010400391e51dce05ec77b80cd0406035c4a88037089901060498006805f003c018806d008219e40174041800e003c0188021229a2b6c33680408063003c0268049000e01340188c5d00890136018800f069201da024c0790042013c0354031801e00c4010836900d500c6010836501d2001c01080311272004406684d5089e106c0ae9210806300841b2804906d20086003803118ba001c031800f069200c403e806b229a0bc402680eb127224440668021045202ec22784d480fb001c178802d04463e7c7cd901318c2068418085f71e0d018e00382f10062003c1a4807b229a36f4165901319f2043459f806280f711d4003407986b2278203bc3e3000d01b61ad89ce80830d6c4e84031801e00c4020806b86b20172020c00f00620104026c35911990106007914d008a001c007914d1272033407582f10692244401080408063001c0078031014e0d6c058866d0562017a018c5af0062009c0038b07009900c6003800f01fe00c4034c35b01522742018c007232624e456c80cd03fe04a403940118f8a001a007c00700223174007805f0062003c008802d00e100ae015800680b70bbc927402998ba001a007c0070022317402d800100522e6c0074065a00e19e48994063800e1a4407782290112037c82d405b802201663a68006805b001c1118361017500a61b4800701720044014802d0e86235c46a8b3d1632321c35a8059190a18640158dbb1a0a199422b848d20ca1ba465340598c421be43cd8e150e56255c170402d805202e4008846f01961d0c46b8b3d190a321c30c8a7f0d6a126414d40298172004424182fb00521d0c46b88d511be2cf458c8b6f1122012c0168e4100a600043a98b2902e218f450d90bb142200cc83285bd008e1bbc2174053800e188437c879b0e76333c70a822908d20a840468493091a1532025d193000d00b600880290e86237c5b78e4111aa2c6446b8b3d05f627644e289cf139631541d685bd0b7e018c458814b0c5e274a014cfaf12f9004601480a7009600a40538011005a014c01b806a80a700a400e402d800e00a4008836500a61c3c0164053805200441b280f30093001c8c9802c806f001c178820301fe0ffc8f28ee706c22fdc066817b1ba201cc01b82df0e0e148c16d4045800e0d8c1788ad901d607f477c854f0886450a014c3690023004402980290142029c0258007160e034402240118b5e004406c8049002200a401f8675119a0136003820323ca0ac406b864b01e20822008c029002229a400380ff014500460088049942641f40994011800e00a407f80b900221d0c46a8b1920ca1ba4375836f211500460148e43002100fe30d8034807b0044512867f13d100d665a8006805300740ea803514b21d0c83f89331422235c46a88e100522cf458c87a30c7a164c47a84df0f2d00d63368937142641f41d2874316ca23a446a88e10052012458c87a30bca1002014c3dd076d009e42a8cd0803b029c336805e802b001c1b082f112de1cfc73484e504fa044c19380c702ea0212006c5c50019001e00380150c9a01a400e826d06fe0d2c1a686e90df21c043c3841f0116099400283fd0ede0fac7128478802b00541b280070b5e01a200ac007003a09b40368027003a162415e826307fa09b405b8015095201f423c4015804e00741318245067209140148589057a0ff413680b7000e15fc1a584fb083e31fc05284a908f2005417e8bcb248500562d78014804f001c00e826d00da007413680b7000e16bc05b82b51c0631f42898575021a0d242d4834b1cb2107c0268ba50a91007603d80068017086c1244007800e0d9400585af016d002e0038365001600743808ca708a6009c3a188d517760da45f98086804f002c003801d043a186438083650c62063c54380270b5602bc5bd8be1117601cc08782290139))) (q (q (ReplayFast.packedGroup 4 0x13c02a401380020914025825b058d00460008011083e091433882628023001c2d78001000e003402280310026331400b8557056a000413182451d3e0ce2006c00108f2003c131824500120034231400f8002001c1fe800500463892006c001000e11e41fe80b907ba0e940068265036a005415e8589171e35bc47f89010d6a22443d18601080a146c1698732801b0004003800b08f20ff42d783dd074a091402582c70b7a004415e8589171e116c5e18d6f0b7e23e443787390d86016c486400b80020e4a003c0b7000300040148001000e01c402f8679005a0242003c00b008a000462d8369000e003c2d7800d00ce0002006c007001a003e466867b200d00360038057000202e40294007800e00ac0004007800e003403240078b5e001a006c02d0001001e000800b00a20062000c0010016001c05386750ce601740438090800f003400385b9004900360068007001e16cc092400f8002021c005400d8002001c007800b00f203c402040078002002c01c803d000711242a7804d010a2a6403f4001803a009c005800300163d04018806d008a0084000803b003623a41ce8049009a01cc268874311ae2cf40b8806b006e020446a8b190106001c03a801f0112075400685c50be63154023866d09de00cc5ff403b801e01a200dc0212422) (ReplayFast.packedGroup 2 0xda40048001001a00141318039083e000c33b82c6801b000423c800f007e0016002800b8b5e001a002c0050013000400440058002098c1228463000e00041fe800d0022004c13282450b1206d42df8001000e002c15e82630c0a16f400a82fd000a008c12d9243170223e459e87b1006600bc349401580c2)) (q (ReplayFast.packedGroup 1 0x160038005000616bc02c8018800b0004003847907fa001413280030012107c05c8357011e1f02004c003006201ec03e40058006024c01a4003800e) (ReplayFast.packedGroup 0 0x1c00082b5000600a4002800b06c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454614 : (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) p2454614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z4058,Z884,Z884⟩,(R (R u32 Z1609 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u7 Z296 7),Z3724,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1063 6),Z1798,(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R Z500 u27 27),Z3886,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 Z1261 121),(R u7 Z1978 7),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z688 7),Z3975,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),Z2265,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z4104,Z931,Z931⟩,(R u65 Z1679 65),(R u121 Z2525 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3786,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1099 70),(R Z1849 u116 116),Z2733⟩,⟨⟨(R Z552 u44 44),Z3912,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,Z2038,(R u120 Z2895 120)⟩,⟨⟨(R u71 Z729 71),Z3995,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1483 32),Z2317,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3623,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,Z4125,Z980,Z980⟩,Z1725,Z2586⟩,⟨⟨(R u65 Z402 65),Z3823,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),Z1890,Z2770⟩,⟨⟨Z596,Z3934,Z596,Z596⟩,(R (R u91 Z1371 91) u123 123),(R u46 Z2124 46),Z3052⟩,⟨⟨(R u1 Z798 1),Z4015,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R u46 Z2348 46),Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4152,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z451,Z3864,Z451,Z451⟩,(R Z1210 u96 96),(R u70 Z1935 70),(R u120 Z2794 120)⟩,⟨⟨(R Z630 u69 69),Z3955,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1403 91),Z2201,Z3231⟩,⟨⟨Z845,Z4037,Z845,Z845⟩,(R u32 Z1544 32),Z2401,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z894,Z4078,Z894,Z894⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z302 71),Z3756,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),(R u52 Z1818 52),Z2703⟩,⟨⟨(R u91 Z506 91),Z3898,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1274,(R u71 Z1993 71),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z700 7),Z3979,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R Z2272 u112 112),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3594,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z939 91),Z4110,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1693,(R u121 Z2532 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3794,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,Z1860,Z2745⟩,⟨⟨Z560,Z3918,Z560,Z560⟩,(R Z1320 u122 122),(R u57 Z2067 57),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z739,Z4001,Z739,Z739⟩,Z1487,(R (R Z2328 u105 105) u125 125),Z3352⟩⟩,⟨⟨⟨Z161,Z3633,Z161,Z161⟩,⟨(R Z999 u116 116),Z4130,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1733,(R Z2592 u122 122)⟩,⟨⟨Z421,Z3835,Z421,Z421⟩,(R u71 Z1152 71),(R Z1901 u69 69),(R u120 Z2780 120)⟩,⟨⟨Z607,Z3938,Z607,Z607⟩,Z1375,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4021,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R u48 Z2385 48),Z3413⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3696,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4157,Z1037,Z1037⟩,Z1775,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z460,Z3874,Z460,Z460⟩,(R u57 Z1226 57),(R u70 Z1947 70),Z2806⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3959,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u91 Z1410 91),(R (R Z2217 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z856,Z4042,Z856,Z856⟩,(R u91 Z1571 91),Z2422,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4083,Z898,Z898⟩,(R u1 Z1649 1),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z310 71),Z3762,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),Z1829,Z2713⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,(R Z1291 u58 58),(R u71 Z2000 71),Z2847⟩,⟨⟨(R u7 Z706 7),Z3983,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R u46 Z2278 46),Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z958 52),Z4114,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1707,(R u52 Z2553 52)⟩,⟨⟨(R u1 Z373 1),Z3803,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R Z1874 u5 5),(R Z2751 u125 125)⟩,⟨⟨Z574,Z3922,Z574,Z574⟩,(R u91 Z1351 91),(R u57 Z2076 57),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u32 Z751 32),Z4005,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1493 32),(R u48 (R u46 Z2333 46) 48),Z3373⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,⟨(R Z1003 u116 116),Z4135,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1744,(R u52 Z2597 52)⟩,⟨⟨Z433,Z3841,Z433,Z433⟩,Z1158,Z1905,Z2784⟩,⟨⟨Z613,Z3943,Z613,Z613⟩,Z1389,(R (R Z2169 u110 110) u122 122),(R u46 Z3178 46)⟩,⟨⟨(R u65 Z826 65),Z4026,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1530 u96 96),(R u48 Z2390 48),Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3710,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,Z1783,(R u52 Z2651 52)⟩,⟨⟨Z469,Z3878,Z469,Z469⟩,(R u121 (R u91 Z1246 91) 121),(R u7 Z1962 7),Z2821⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3965,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1417,Z2251,Z3247⟩,⟨⟨Z866,Z4047,Z866,Z866⟩,Z1576,(R Z2429 u112 112),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4088,Z925,Z925⟩,Z1661,(R u121 Z2516 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3776,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),Z1836,(R Z2725 u61 61)⟩,⟨⟨Z527,Z3906,Z527,Z527⟩,(R Z1295 u58 58),Z2005,(R u120 Z2887 120)⟩,⟨⟨(R u71 Z721 71),Z3991,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),(R u46 Z2285 46),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3617,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z970 52),Z4120,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1718,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3810,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1883,Z2759⟩,⟨⟨Z578,Z3928,Z578,Z578⟩,(R u91 Z1359 91),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4011,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1499,(R u48 (R u46 Z2341 46) 48),Z3380⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3660,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4147,Z1013,Z1013⟩,Z1751,Z2632⟩,⟨⟨Z443,Z3860,Z443,Z443⟩,(R Z1186 u56 56),(R u46 (R u6 Z1920 6) 46),(R u120 Z2790 120)⟩,⟨⟨Z622,Z3947,Z622,Z622⟩,(R u32 Z1393 32),(R (R Z2193 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4031,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1536 32),Z2395,Z3433⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3718,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1054 u69 69),Z1794,(R u52 Z2661 52)⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1971 7),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z673 70),Z3969,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,Z2258,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z875,Z4053,Z875,Z875⟩,(R u32 Z1589 32),(R Z2433 u112 112),Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z886,Z4060,Z886,Z886⟩,(R (R u32 Z1610 32) u64 64),Z2488⟩,⟨⟨(R u7 Z297 7),Z3735,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1065 6),Z1799,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z501,Z3895,Z501,Z501⟩,Z1269,Z1979,(R u120 Z2838 120)⟩,⟨⟨(R u7 Z694 7),Z3976,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),Z2269,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3589,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z933 91),Z4106,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1682 65),(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3787,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),(R Z1850 u116 116),Z2736⟩,⟨⟨(R Z553 u44 44),Z3915,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1317 u122 122),(R u120 Z2043 120),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z730 71),Z3996,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1484 32),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3625,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z4126,Z982,Z982⟩,Z1727,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3824,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1892,Z2771⟩,⟨⟨Z599,Z3935,Z599,Z599⟩,(R (R u91 Z1372 91) u123 123),(R u46 Z2135 46),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4016,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R u46 Z2354 46),Z3388⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3682,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z454,Z3866,Z454,Z454⟩,Z1216,(R u70 Z1938 70),Z2796⟩,⟨⟨Z633,Z3956,Z633,Z633⟩,(R u91 Z1404 91),Z2203,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,Z4038,Z847,Z847⟩,Z1549,Z2419,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z4079,Z895,Z895⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z303 71),Z3758,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1073 6),(R Z1821 u44 44),Z2704⟩,⟨⟨Z507,Z3899,Z507,Z507⟩,Z1275,(R u71 Z1994 71),Z2843⟩,⟨⟨(R u7 Z701 7),Z3980,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,(R Z2274 u112 112),Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3596,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z942 91),Z4111,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1696,Z2537⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3799,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,Z1864,(R Z2747 u125 125)⟩,⟨⟨Z563,Z3919,Z563,Z563⟩,(R Z1321 u122 122),(R u57 Z2070 57),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u32 Z745 32),Z4002,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1488,(R u48 (R u46 Z2330 46) 48),Z3353⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨(R Z1000 u116 116),Z4131,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1736,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z424,Z3837,Z424,Z424⟩,(R u71 Z1153 71),(R Z1902 u69 69),(R u120 Z2781 120)⟩,⟨⟨Z609,Z3940,Z609,Z609⟩,(R u32 Z1386 32),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z814,Z4022,Z814,Z814⟩,Z1526,(R u48 Z2387 48),Z3415⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3701,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4159,Z1039,Z1039⟩,Z1777,(R Z2646 u123 123)⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2817⟩,⟨⟨(R u6 Z644 6),Z3960,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1411 91),(R (R Z2219 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z858,Z4043,Z858,Z858⟩,(R u91 Z1572 91),Z2424,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z4084,Z911,Z911⟩,(R u1 Z1650 1),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z311 71),Z3763,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1079,Z1830,(R Z2721 u61 61)⟩,⟨⟨(R u91 Z516 91),Z3903,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2849⟩,⟨⟨(R u71 Z714 71),Z3984,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,(R u46 Z2280 46),Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3614,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z963,Z4116,Z963,Z963⟩,Z1710,(R u52 Z2554 52)⟩,⟨⟨(R u1 Z377 1),Z3805,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),(R Z1875 u5 5),(R Z2752 u125 125)⟩,⟨⟨Z575,Z3925,Z575,Z575⟩,(R u91 Z1353 91),(R u57 Z2078 57),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4006,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1494 32),(R u46 Z2335 46),Z3375⟩⟩,⟨⟨⟨Z190,Z3651,Z190,Z190⟩,⟨Z1004,Z4137,Z1004,Z1004⟩,Z1746,(R u52 Z2600 52)⟩,⟨⟨Z437,Z3854,Z437,Z437⟩,Z1163,(R u6 Z1912 6),Z2785⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,Z1390,Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4027,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1531 u96 96),(R u48 Z2392 48),Z3425⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3712,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4166,Z1048,Z1048⟩,Z1784,(R u52 Z2655 52)⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2823⟩,⟨⟨(R u70 Z664 70),Z3966,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2252,Z3257⟩,⟨⟨Z868,Z4049,Z868,Z868⟩,(R u91 Z1578 91),(R Z2430 u112 112),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z926 91),Z4089,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1670 65),(R u121 Z2519 121)⟩,⟨⟨Z315,Z3778,Z315,Z315⟩,(R u70 Z1093 70),Z1840,(R Z2726 u61 61)⟩,⟨⟨Z533,Z3907,Z533,Z533⟩,Z1301,Z2011,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z723 71),Z3992,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2289,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3618,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4121,Z972,Z972⟩,Z1721,Z2573⟩,⟨⟨(R u1 Z386 1),Z3816,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1130 7),Z1884,Z2760⟩,⟨⟨Z579,Z3929,Z579,Z579⟩,(R u91 Z1360 91),Z2086,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4012,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1500,(R u48 (R u46 Z2342 46) 48),Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3661,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z4148,Z1017,Z1017⟩,Z1754,Z2633⟩,⟨⟨Z446,Z3861,Z446,Z446⟩,(R u120 Z1193 120),(R u6 Z1921 6),(R u120 Z2791 120)⟩,⟨⟨Z625,Z3948,Z625,Z625⟩,(R u32 Z1394 32),(R (R Z2194 u44 44) u59 59),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4032,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1537 32),Z2396,Z3434⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3719,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1055 u69 69),Z1795,(R u52 Z2662 52)⟩,⟨⟨Z481,Z3883,Z481,Z481⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1973 7),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z676 70),Z3970,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1436,Z2259,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z878,Z4054,Z878,Z878⟩,(R u32 Z1590 32),(R u48 (R u46 Z2437 46) 48),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z4061,Z889,Z889⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3742,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1067 6),Z1800,Z2700⟩,⟨⟨(R u91 Z503 91),Z3896,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1271,(R u71 Z1988 71),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z695 7),Z3977,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1452 u61 61),(R Z2270 u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨(R u91 Z935 91),Z4107,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1685 65),(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3789,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),(R Z1851 u116 116),Z2738⟩,⟨⟨Z556,Z3916,Z556,Z556⟩,(R Z1318 u122 122),(R u120 Z2049 120),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z732 71),Z3997,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1485 32),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3629,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,Z4127,Z989,Z989⟩,Z1730,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z411 65),Z3830,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),Z1895,(R Z2776 u56 56)⟩,⟨⟨(R Z601 u5 5),Z3936,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2141 u44 44) u58 58),Z3097⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2382,Z3390⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3689,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4155,Z1032,Z1032⟩,Z1769,(R Z2643 u116 116)⟩,⟨⟨Z457,Z3868,Z457,Z457⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2797⟩,⟨⟨(R u6 Z635 6),Z3957,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1405 91),Z2205,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z849,Z4039,Z849,Z849⟩,Z1550,Z2420,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3548,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,Z4080,Z896,Z896⟩,(R u1 Z1644 1),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z308 71),Z3759,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1826,Z2707⟩,⟨⟨(R u91 Z510 91),Z3900,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1277,(R u71 Z1997 71),Z2844⟩,⟨⟨(R u7 Z703 7),Z3981,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R Z2275 u112 112),Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3598,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z947,Z4112,Z947,Z947⟩,Z1701,Z2541⟩,⟨⟨Z368,Z3800,Z368,Z368⟩,(R u7 Z1113 7),Z1866,(R Z2748 u125 125)⟩,⟨⟨Z568,Z3920,Z568,Z568⟩,(R u91 Z1349 91),(R u57 Z2072 57),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u48 Z746 48),Z4003,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1490,(R u48 (R u46 Z2331 46) 48),Z3359⟩⟩,⟨⟨⟨Z187,Z3639,Z187,Z187⟩,⟨(R Z1001 u116 116),Z4133,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1741,Z2594⟩,⟨⟨Z427,Z3839,Z427,Z427⟩,(R u71 Z1155 71),(R Z1903 u69 69),(R u120 Z2782 120)⟩,⟨⟨Z610,Z3941,Z610,Z610⟩,(R u32 Z1387 32),(R (R Z2167 u105 105) u122 122),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),(R u48 Z2388 48),Z3417⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3707,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,Z1778,(R u52 Z2649 52)⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,(R u57 Z1235 57),(R Z1952 u110 110),Z2818⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3961,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1415,(R (R Z2220 u105 105) u123 123),Z3245⟩,⟨⟨Z860,Z4045,Z860,Z860⟩,(R u91 Z1573 91),Z2425,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z919 u27 27),Z4085,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1653 1),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z312 71),Z3773,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),Z1832,(R Z2722 u61 61)⟩,⟨⟨(R u91 Z519 91),Z3904,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2850⟩,⟨⟨(R u71 Z717 71),Z3987,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),(R u46 Z2281 46),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3615,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z964 52),Z4117,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1715,(R u52 Z2557 52)⟩,⟨⟨(R u1 Z379 1),Z3806,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),Z1880,Z2753⟩,⟨⟨Z576,Z3926,Z576,Z576⟩,(R u91 Z1354 91),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4009,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1496 32),(R u46 Z2337 46),Z3376⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3654,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1005,Z4138,Z1005,Z1005⟩,Z1747,Z2606⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,(R u32 Z1168 32),(R u46 (R u6 Z1914 6) 46),Z2787⟩,⟨⟨Z618,Z3945,Z618,Z618⟩,Z1391,(R (R Z2191 u44 44) u59 59),Z3199⟩,⟨⟨(R u65 Z830 65),Z4029,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),Z2393,Z3427⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3713,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z4167,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R u52 Z2656 52)⟩,⟨⟨Z473,Z3880,Z473,Z473⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2824⟩,⟨⟨(R u70 Z667 70),Z3967,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),Z2253,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z872,Z4051,Z872,Z872⟩,(R u91 Z1579 91),(R Z2431 u112 112),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z4102,Z928,Z928⟩,(R u65 Z1673 65),(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3780,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1095 70),(R Z1846 u116 116),Z2729⟩,⟨⟨(R Z550 u44 44),Z3908,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1306,(R u48 Z2016 48),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z726 71),Z3993,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2294,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3619,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z4122,Z978,Z978⟩,Z1722,Z2574⟩,⟨⟨(R u65 Z396 65),Z3817,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1886,Z2761⟩,⟨⟨Z580,Z3930,Z580,Z580⟩,(R u91 Z1365 91),Z2117,(R u121 Z2943 121)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4013,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1506,(R u48 (R u46 Z2343 46) 48),Z3384⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3663,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4150,Z1019,Z1019⟩,Z1757,Z2636⟩,⟨⟨Z448,Z3862,Z448,Z448⟩,(R u120 Z1196 120),(R u46 (R u6 Z1923 6) 46),(R u120 Z2792 120)⟩,⟨⟨(R Z627 u69 69),Z3951,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R (R Z2195 u44 44) u59 59),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z837 65),Z4034,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1538 32),Z2398,Z3437⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3721,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1057,Z1796,(R u52 Z2663 52)⟩,⟨⟨(R Z495 u27 27),Z3884,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1974 7),(R u120 Z2835 120)⟩,⟨⟨(R Z682 u110 110),Z3973,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1440,Z2263,Z3291⟩,⟨⟨Z880,Z4056,Z880,Z880⟩,(R u32 Z1601 32),(R u48 (R u46 Z2439 46) 48),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z892,Z4062,Z892,Z892⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z301 71),Z3746,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),(R u52 Z1811 52),Z2701⟩,⟨⟨Z504,Z3897,Z504,Z504⟩,Z1272,(R u71 Z1991 71),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z697 7),Z3978,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R Z2271 u112 112),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3593,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z4108,Z937,Z937⟩,(R Z1687 u105 105),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3793,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),Z1852,Z2739⟩,⟨⟨Z557,Z3917,Z557,Z557⟩,(R Z1319 u122 122),(R Z2059 u112 112),(R u120 Z2905 120)⟩,⟨⟨Z735,Z3998,Z735,Z735⟩,Z1486,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z4129,Z998,Z998⟩,Z1731,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z417 u105 105),Z3833,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R Z2779 u56 56)⟩,⟨⟨(R Z602 u5 5),Z3937,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1374 91) u123 123),Z2158,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z809 1),Z4020,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1517,(R u48 Z2383 48),Z3412⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3690,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4156,Z1034,Z1034⟩,Z1774,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2804⟩,⟨⟨(R u6 Z638 6),Z3958,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),Z2214,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z854,Z4041,Z854,Z854⟩,(R Z1560 u27 27),Z2421,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3550,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z897,Z4081,Z897,Z897⟩,(R u1 Z1647 1),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z309 71),Z3760,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),Z1827,Z2710⟩,⟨⟨(R u91 Z512 91),Z3901,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1286,(R u71 Z1999 71),Z2845⟩,⟨⟨(R u7 Z704 7),Z3982,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1460,Z2276,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3610,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4113,Z951,Z951⟩,Z1705,Z2548⟩,⟨⟨(R u1 Z370 1),Z3801,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),Z1869,(R Z2750 u125 125)⟩,⟨⟨Z569,Z3921,Z569,Z569⟩,(R u91 Z1350 91),(R u57 Z2074 57),(R u120 Z2909 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4004,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1492 32),(R u48 (R u46 Z2332 46) 48),Z3372⟩⟩,⟨⟨⟨Z188,Z3641,Z188,Z188⟩,⟨(R Z1002 u116 116),Z4134,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1742,(R u52 Z2595 52)⟩,⟨⟨Z431,Z3840,Z431,Z431⟩,(R u71 Z1156 71),(R Z1904 u69 69),(R u120 Z2783 120)⟩,⟨⟨Z612,Z3942,Z612,Z612⟩,(R u32 Z1388 32),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3158⟩,⟨⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),(R u48 Z2389 48),Z3422⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3708,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,Z1780,(R u52 Z2650 52)⟩,⟨⟨Z468,Z3877,Z468,Z468⟩,(R Z1237 u27 27),Z1958,Z2820⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3962,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1416,(R (R Z2222 u105 105) u123 123),Z3246⟩,⟨⟨Z863,Z4046,Z863,Z863⟩,Z1575,Z2427,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z924 u27 27),Z4087,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1656 1),Z2511⟩,⟨⟨(R u71 Z313 71),Z3775,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),Z1834,(R Z2724 u61 61)⟩,⟨⟨Z522,Z3905,Z522,Z522⟩,(R Z1294 u58 58),(R u71 Z2004 71),Z2858⟩,⟨⟨(R u71 Z720 71),Z3988,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R u46 Z2283 46),Z3327⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨(R u52 Z967 52),Z4118,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1716,Z2560⟩,⟨⟨(R u1 Z382 1),Z3809,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1881,Z2758⟩,⟨⟨Z577,Z3927,Z577,Z577⟩,(R u91 Z1356 91),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨Z766,Z4010,Z766,Z766⟩,(R u32 Z1497 32),(R u48 (R u46 Z2340 46) 48),Z3378⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3656,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1006,Z4139,Z1006,Z1006⟩,Z1748,(R Z2620 u59 59)⟩,⟨⟨Z442,Z3859,Z442,Z442⟩,(R u32 Z1174 32),(R u6 Z1915 6),Z2788⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,(R u32 Z1392 32),(R Z2192 u44 44),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4030,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,Z2394,Z3432⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3716,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1053 u69 69),Z1789,(R u52 Z2657 52)⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,(R u121 Z1252 121),(R u7 Z1968 7),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z670 70),Z3968,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2257,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z873,Z4052,Z873,Z873⟩,(R Z1584 u96 96),(R Z2432 u112 112),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z929 91),Z4103,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1676 65),(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3783,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),(R Z1848 u116 116),Z2732⟩,⟨⟨(R Z551 u44 44),Z3911,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1307,(R Z2034 u56 56),(R u120 Z2894 120)⟩,⟨⟨(R u71 Z727 71),Z3994,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1482 32),(R Z2302 u61 61),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3620,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,Z4123,Z979,Z979⟩,Z1724,Z2577⟩,⟨⟨(R u65 Z399 65),Z3820,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1889,Z2762⟩,⟨⟨Z590,Z3933,Z590,Z590⟩,(R (R u91 Z1370 91) u123 123),(R u46 Z2122 46),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z792,Z4014,Z792,Z792⟩,Z1512,(R u48 (R u46 Z2345 46) 48),Z3385⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3665,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4151,Z1022,Z1022⟩,Z1760,Z2639⟩,⟨⟨Z450,Z3863,Z450,Z450⟩,(R u120 Z1202 120),(R u46 (R u6 Z1925 6) 46),(R u120 Z2793 120)⟩,⟨⟨(R Z628 u69 69),Z3952,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1399 u27 27),(R Z2196 u59 59),Z3211⟩,⟨⟨Z840,Z4036,Z840,Z840⟩,(R u32 Z1543 32),Z2399,Z3439⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3722,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),Z1797,(R u52 Z2667 52)⟩,⟨⟨(R Z498 u27 27),Z3885,(R Z498 u27 27),(R Z498 u27 27)⟩,(R u121 Z1260 121),(R u7 Z1977 7),(R u120 Z2836 120)⟩,⟨⟨Z686,Z3974,Z686,Z686⟩,Z1445,Z2264,(R u120 Z3292 120)⟩,⟨⟨Z882,Z4057,Z882,Z882⟩,(R u32 Z1608 32),(R u48 (R u46 Z2450 46) 48),Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454614 ok2454614)
