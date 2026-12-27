import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139654889193596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1387139475112755220) (lf 121510733455565) (lf 3178813)) (node (lf 12013723795) (lf 855787295844221082) (lf 15638257893) (lf 15301910628)) (node (lf 10537361557) (lf 13624713411) (lf 69826572574827) (lf 15435874321)) (node (lf 128104447385737) (lf 14027432133) (lf 8389369917) (lf 117660227125306))) (node (node (lf 319495) (lf 105015642841239) (lf 122610245099679) (lf 3391845)) (node (lf 7822122132367603810436) (lf 139100906021037) (lf 16175145129) (lf 12080021511)) (node (lf 12819112095) (lf 15369674949) (lf 131407411994799) (lf 116558433779736)) (node (lf 11879686315) (lf 14966972615) (lf 140203773386943) (lf 131955623329876))) (node (node (lf 1417349) (lf 66524279021593) (lf 1053968771944571074) (lf 3375481)) (node (lf 1253401) (lf 17114325179) (lf 1941613) (lf 15435874311)) (node (lf 55528894341157) (lf 15637995717) (lf 1657386792661942320) (lf 14631108648)) (node (lf 16040468655) (lf 120960574849172) (lf 1157564759124410608) (lf 15705260138))) (node (node (lf 1433759) (lf 136901614280857) (lf 1062975421309026468) (lf 1089543)) (node (lf 102815008792731) (lf 17248542905) (lf 139104127639725) (lf 12080021521)) (node (lf 127005875364007) (lf 129207314784459) (lf 2039929) (lf 128654940913716)) (node (lf 132503030833321) (lf 6510256153) (lf 3522835) (lf 138553766936676)))) (node (node (node (lf 1597575) (lf 99517816152213) (lf 139103053766813) (lf 3350935)) (node (lf 46732801155093) (lf 1548349) (lf 132506789404841) (lf 15704563818)) (node (lf 12684894365) (lf 1017924579749298371) (lf 69826438324327) (lf 16107044881)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 139104127525053) (lf 126456320278586))) (node (node (lf 1368199) (lf 828762948696850582) (lf 140202699579551) (lf 3359079)) (node (lf 100615582834835) (lf 16980091061) (lf 131407546245291) (lf 12482723847)) (node (lf 14966579355) (lf 12027664488512300269574) (lf 140203773452463) (lf 125354526933016)) (node (lf 11879686309) (lf 1712209) (lf 1153061708313116862) (lf 14631485526))) (node (node (lf 1679533) (lf 136901614297269) (lf 195719848296484) (lf 3473785)) (node (lf 88520954929289) (lf 17114325167) (lf 68726792478765) (lf 16107044871)) (node (lf 125906229502117) (lf 15637979273) (lf 141303419347177) (lf 131952670539816)) (node (lf 12819226791) (lf 14899929286) (lf 3449251) (lf 17047437438))) (node (node (lf 139273) (lf 136901614182553) (lf 196819964190758) (lf 10201636888)) (node (lf 120409073885339) (lf 17248526513) (lf 139104396091597) (lf 12482723857)) (node (lf 1035927981531652230) (lf 129207314768067) (lf 140754200363192) (lf 139650057355316)) (node (lf 12282405043) (lf 122610379350171) (lf 3522857) (lf 136354877866086)))) (node (node (node (lf 303109) (lf 828761849185206420) (lf 995415378645057692) (lf 3162439)) (node (lf 99516339626131) (lf 11658900734477227884572) (lf 136905372803301) (lf 16912523388)) (node (lf 14832607389) (lf 13758931139) (lf 132507192090799) (lf 16912449553)) (node (lf 129205167038635) (lf 7449731143) (lf 1153060608667254972) (lf 138550948364346))) (node (node (lf 237585) (lf 31339772813353) (lf 6510321745) (lf 3539303)) (node (lf 118209782161559) (lf 139100905971869) (lf 131407411765419) (lf 14362001415)) (node (lf 8191210140627843104918) (lf 14430101703) (lf 9372026984762365821102) (lf 136349643374616)) (node (lf 15906349229) (lf 14027448525) (lf 17249067261) (lf 128657222615126))) (node (node (lf 647185) (lf 101717107875993) (lf 128108474425509) (lf 3219847)) (node (lf 101715094446217) (lf 140200551866551) (lf 132507057873125) (lf 16912449543)) (node (lf 1026919682631049348) (lf 127556637982856) (lf 9445818464107210014928) (lf 100067638165556)) (node (lf 1450033) (lf 122060220711062) (lf 3195149) (lf 16107044960))) (node (node (lf 1319057) (lf 103916399648939) (lf 131407143297191) (lf 12483338298)) (node (lf 120409073868947) (lf 1153025970829459632) (lf 9298240007368016167116) (lf 14362001425)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 1040509) (lf 14631223350)) (node (lf 12282388627) (lf 122060556427418) (lf 3375413) (lf 136355146301546)))) (node (node (node (lf 1351813) (lf 1396149973103861798) (lf 1826911) (lf 3408225)) (node (lf 117108525703317) (lf 16980091067) (lf 136904835899561) (lf 10200743943)) (node (lf 4228112407) (lf 125907840311491) (lf 140203907735759) (lf 92369177608216)) (node (lf 128655344107691) (lf 16040730831) (lf 1720444884026638398) (lf 14227865684))) (node (node (lf 1286289) (lf 66524279136297) (lf 15369789635) (lf 3441009)) (node (lf 6715326495144419672198) (lf 11732696719070832476190) (lf 8781713157805590528170) (lf 786439)) (node (lf 725166411895472272) (lf 127007486173379) (lf 1657386792662171728) (lf 100066832859176)) (node (lf 7449468967) (lf 121510330671253) (lf 141304224751857) (lf 139652339056726))) (node (node (lf 1695889) (lf 12416622745) (lf 130307497435301) (lf 3441021)) (node (lf 828746454143238280) (lf 140200551833759) (lf 139104127639781) (lf 10200743953)) (node (lf 56628540203047) (lf 120410416455883) (lf 9445818464106941382832) (lf 14631206964)) (node (lf 132503030849709) (lf 8120967255) (lf 3326221) (lf 126459138850916))) (node (node (lf 10134659219) (lf 105015911276699) (lf 1071984270166769830) (lf 1785861)) (node (lf 981886983952621714) (lf 1153024871049330848) (lf 9298226494919463764140) (lf 786449)) (node (lf 101716168335525) (lf 14027432139) (lf 1040443) (lf 136351656640566)) (node (lf 33538930286629) (lf 1810525) (lf 3522869) (lf 138554572243056))))) (node (node (node (node (lf 1204357) (lf 1387141674136010772) (lf 139103053766869) (lf 3277117)) (node (lf 12013756563) (lf 855787295844155546) (lf 128108608659625) (lf 15435874309)) (node (lf 12684861595) (lf 15235326147) (lf 69826572574823) (lf 15436226662)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 1711436585126035516) (lf 14631256122))) (node (node (lf 581639) (lf 105015642742935) (lf 140202699612367) (lf 3424613)) (node (lf 1237015) (lf 139100906021021) (lf 16712016041) (lf 12080701492)) (node (lf 14966595743) (lf 125908377247941) (lf 140203773485263) (lf 117657945423896)) (node (lf 11611234469) (lf 16040714439) (lf 140754603065566) (lf 136353669906516))) (node (node (lf 1679493) (lf 12416639157) (lf 1876069) (lf 3408249)) (node (lf 88520954929301) (lf 12819292335) (lf 62129722712165) (lf 15436144742)) (node (lf 99517413531813) (lf 15638077639) (lf 1657386792527724592) (lf 11275075624)) (node (lf 11745452199) (lf 120960574849172) (lf 3195139) (lf 16107913328))) (node (node (lf 1695903) (lf 12416524441) (lf 1062977070777794724) (lf 1106053)) (node (lf 120407194837147) (lf 17248542897) (lf 139104396091621) (lf 12080783412)) (node (lf 819750800968704134) (lf 120410416439491) (lf 25233924152) (lf 131953475846196)) (node (lf 16174686381) (lf 8120868889) (lf 3408169) (lf 139653278580836)))) (node (node (node (lf 1597587) (lf 103915996881045) (lf 139103053717709) (lf 3547567)) (node (lf 86321931657363) (lf 68723570860085) (lf 16712016103) (lf 16107217008)) (node (lf 14832378013) (lf 1613893) (lf 132507192090855) (lf 16107315312)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 140754468831452) (lf 128655343566906))) (node (node (lf 1630343) (lf 855785096552431766) (lf 1004422578034032798) (lf 3408231)) (node (lf 118207768879251) (lf 16980091053) (lf 130307900137643) (lf 12483354682)) (node (lf 12819095703) (lf 13893165251) (lf 9372026984762366017742) (lf 126454038577176)) (node (lf 15906250925) (lf 62128917192783) (lf 140203706269886) (lf 14362083414))) (node (node (lf 918828892453732484) (lf 12416639145) (lf 1603340847750348836) (lf 3506553)) (node (lf 101715094462601) (lf 17114325151) (lf 68727060930661) (lf 16107233392)) (node (lf 810742502202318980) (lf 127557309087940) (lf 132507057856689) (lf 136350717116456)) (node (lf 16040452263) (lf 14899929238) (lf 3482023) (lf 15301640288))) (node (node (lf 401425) (lf 9150418326558640242840) (lf 196819494158374) (lf 11275378728)) (node (lf 102815008776339) (lf 17248526497) (lf 139104396091565) (lf 12483436602)) (node (lf 1384489) (lf 981897982156300482) (lf 17181909176) (lf 102266795671606)) (node (lf 12550840499) (lf 121510733373595) (lf 3178801) (lf 138553901154406)))) (node (node (node (lf 565253) (lf 846776247694688404) (lf 1135028616763703452) (lf 3342663)) (node (lf 117108525670547) (lf 12685107381) (lf 16175145189) (lf 17046741118)) (node (lf 8117414157133615939732) (lf 14295802051) (lf 140203907735783) (lf 16912621692)) (node (lf 129205167055019) (lf 14027448523) (lf 139104060407996) (lf 139650460008506))) (node (node (lf 368657) (lf 31339772813337) (lf 12986944728738600452128) (lf 3285391)) (node (lf 118208171532435) (lf 9298010295745849426076) (lf 129207851638955) (lf 14362402902)) (node (lf 1318945) (lf 15503843527) (lf 9372026984762097385646) (lf 138548666662936)) (node (lf 8707709976289488486564) (lf 16174948559) (lf 141304358969585) (lf 131955757547606))) (node (node (lf 9961593105864873607174) (lf 136901614297257) (lf 130307766132933) (lf 3375485)) (node (lf 6789122479188201341064) (lf 140200551866543) (lf 139104396091627) (lf 16912539772)) (node (lf 1368103) (lf 127557309087880) (lf 9445818464107210014896) (lf 102266661453876)) (node (lf 11215841098488869093392) (lf 6510272597) (lf 3244301) (lf 16643981408))) (node (node (lf 1450129) (lf 103916399648923) (lf 1071984270166999238) (lf 14227767301)) (node (lf 837756402579759250) (lf 1153025970829459616) (lf 9298240007368016167084) (lf 14362484822)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 1024107) (lf 12214599734)) (node (lf 12550824083) (lf 999920078253801626) (lf 3391797) (lf 138554169589866)))) (node (node (node (lf 1613957) (lf 1396149973103861782) (lf 69825498701911) (lf 3490145)) (node (lf 117110136316053) (lf 103916399665325) (lf 15638241449) (lf 10201653272)) (node (lf 6375596055) (lf 125908377182403) (lf 140203907735727) (lf 98966247473176)) (node (lf 3288703013) (lf 13893198023) (lf 141304358887647) (lf 125358553464916))) (node (node (lf 1417361) (lf 66524279136281) (lf 15772475619) (lf 3457393)) (node (lf 7895918115861830975622) (lf 12819325111) (lf 1071986469458493610) (lf 1106016)) (node (lf 1351717) (lf 127008023044291) (lf 1657386792662171696) (lf 102265856147496)) (node (lf 11879702699) (lf 14765695172) (lf 17249050873) (lf 1785952))) (node (node (lf 1302663) (lf 16711622837) (lf 1062977070778040516) (lf 3359103)) (node (lf 828750302635278472) (lf 9371806279240076607646) (lf 130307900350669) (lf 10201735192)) (node (lf 100617059377319) (lf 129206509478091) (lf 9445818463007429755056) (lf 12080382004)) (node (lf 11879702697) (lf 6510272537) (lf 3162383) (lf 128658162139236))) (node (node (lf 10403094675) (lf 105015911211163) (lf 1071983720075411622) (lf 1785989)) (node (lf 1286173) (lf 1597507) (lf 9298240007367613317292) (lf 1187936)) (node (lf 128104447402149) (lf 13758980293) (lf 876603) (lf 138550679928886)) (node (lf 33538661720085) (lf 68725987057749) (lf 3359031) (lf 139654083887216))))) (node (node (node (node (lf 1597573) (lf 101716973740181) (lf 121510733455517) (lf 3309885)) (node (lf 801725406134829203) (lf 846779546229620890) (lf 136905372803303) (lf 15436128358)) (node (lf 14832345243) (lf 13624729795) (lf 62129856897103) (lf 15704342545)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 141304224653533) (lf 12483035194))) (node (node (lf 1122439) (lf 855785096552530086) (lf 140202699612319) (lf 3457381)) (node (lf 47832447000599) (lf 12685058221) (lf 9150666052579048063144) (lf 12214255623)) (node (lf 10671579287) (lf 8412670172895966150788) (lf 140203773485231) (lf 14630977560)) (node (lf 12684992683) (lf 16040845519) (lf 140754603065534) (lf 138552693194836))) (node (node (lf 1417373) (lf 101717107974313) (lf 195720318328900) (lf 3424633)) (node (lf 84122774184073) (lf 12819292319) (lf 68727060930667) (lf 15704342535)) (node (lf 125905692598437) (lf 15637995657) (lf 141303419363561) (lf 126455112319016)) (node (lf 12819226795) (lf 1761367) (lf 3219847) (lf 16644784248))) (node (node (lf 1695919) (lf 16711622825) (lf 1892455) (lf 1089553)) (node (lf 102814874558611) (lf 17248542881) (lf 132507057823949) (lf 12214255633)) (node (lf 1035923583082487942) (lf 129206509461699) (lf 141303956185273) (lf 136351522422836)) (node (lf 16174686377) (lf 8120967193) (lf 3424553) (lf 128658296356966)))) (node (node (node (lf 106662426886276) (lf 846777897163571364) (lf 139103053717661) (lf 3227973)) (node (lf 99516071190675) (lf 68723570810925) (lf 136904835915945) (lf 16644087928)) (node (lf 12684861589) (lf 55530505150531) (lf 140203907735787) (lf 16643981329)) (node (lf 102816082665643) (lf 8707854109071898132676) (lf 140754468831420) (lf 131953878499386))) (node (node (lf 11342651529) (lf 855784546461073558) (lf 1144036915530023070) (lf 3424615)) (node (lf 100615985504407) (lf 16980091037) (lf 131407411962059) (lf 14227767303)) (node (lf 14966579351) (lf 14430036163) (lf 9372026984762366017710) (lf 128653061865496)) (node (lf 12684992677) (lf 62128917192781) (lf 141304359002361) (lf 125358687682646))) (node (node (lf 253969) (lf 12416639129) (lf 130307766132963) (lf 3539321)) (node (lf 88520954912905) (lf 105015911309487) (lf 62129722662989) (lf 16643981319)) (node (lf 1026915284316102788) (lf 114362498449544) (lf 141303419347153) (lf 138549740404776)) (node (lf 16040583343) (lf 14430027926) (lf 3547567) (lf 15435874400))) (node (node (lf 663569) (lf 1531963) (lf 1612349146650951718) (lf 12080685108)) (node (lf 120407194820755) (lf 17248428193) (lf 139104127590605) (lf 14227767313)) (node (lf 26940786663461) (lf 1053955576194228418) (lf 16712007864) (lf 116560447045686)) (node (lf 12148170899) (lf 122610245001371) (lf 3211569) (lf 139653412798566)))) (node (node (node (lf 1122437) (lf 846777897163456660) (lf 1135028616763637916) (lf 3342673)) (node (lf 117110136283283) (lf 12685107373) (lf 132506789388457) (lf 1105937)) (node (lf 1302559) (lf 15369543875) (lf 132507192058063) (lf 17046683665)) (node (lf 102266259734699) (lf 14027448519) (lf 1153060608667254972) (lf 117661971955796))) (node (node (lf 630801) (lf 66524279136309) (lf 15504023779) (lf 3375473)) (node (lf 118209782145171) (lf 1564735) (lf 1071986469458690250) (lf 1785863)) (node (lf 10805829785) (lf 15503909063) (lf 1974385) (lf 139648178307096)) (node (lf 3288719399) (lf 16174948557) (lf 17249067257) (lf 136353804124246))) (node (node (lf 1302673) (lf 136901614297241) (lf 130307766132901) (lf 3391869)) (node (lf 720660063086346376) (lf 140200551866527) (lf 132507057873101) (lf 17046683655)) (node (lf 56628003282983) (lf 127557309071496) (lf 8892402629997261095088) (lf 116560312827956)) (node (lf 97318524526761) (lf 8120885333) (lf 3260685) (lf 16912449632))) (node (node (lf 1712273) (lf 103916399583387) (lf 1071984270166999206) (lf 14228168788)) (node (lf 981871590655615122) (lf 1153025970829394080) (lf 8855504637150434525356) (lf 1785873)) (node (lf 10920724719606218145800) (lf 7315497029) (lf 1024059) (lf 125356540198966)) (node (lf 837769598330101906) (lf 120960977551514) (lf 3424565) (lf 139653681234026)))) (node (node (node (lf 1105927) (lf 1396146674501730326) (lf 122610245099727) (lf 3514795)) (node (lf 117110136348821) (lf 103916399665309) (lf 16712081641) (lf 11274616839)) (node (lf 10805829787) (lf 14295867589) (lf 140203773485287) (lf 100065759117336)) (node (lf 4094042157) (lf 14966972619) (lf 141304358887615) (lf 126458065109076))) (node (node (lf 1679505) (lf 66524279119913) (lf 15504007363) (lf 3482023)) (node (lf 7896026205551489900678) (lf 12819325103) (lf 1062978719843958954) (lf 15301640199)) (node (lf 55528894275619) (lf 127008023109831) (lf 13577312605488510795824) (lf 116559507521576)) (node (lf 11879702695) (lf 14765695124) (lf 17249050865) (lf 15302606948))) (node (node (lf 1433735) (lf 101716973658265) (lf 1062977070778040484) (lf 3383707)) (node (lf 828750302635262088) (lf 17248542909) (lf 130307900350637) (lf 11274616849)) (node (lf 127005338443943) (lf 120410282221763) (lf 1859763) (lf 125356405981236)) (node (lf 16174686383) (lf 8120885273) (lf 3211535) (lf 131956697071716))) (node (node (lf 12013707411) (lf 102816351084699) (lf 132506789404901) (lf 1089632)) (node (lf 4093878293) (lf 4765294659) (lf 1957999) (lf 15301640209)) (node (lf 128104984289445) (lf 14832738507) (lf 2072701) (lf 139650191573046)) (node (lf 1387141674337476644) (lf 68725987057741) (lf 3408183) (lf 138555109113976))))) (node (node (node (node (lf 1204359) (lf 103915996995733) (lf 139103053766861) (lf 3277119)) (node (lf 1220629) (lf 855786745484361882) (lf 16175145191) (lf 15704342533)) (node (lf 10805813397) (lf 15235342531) (lf 62129856897071) (lf 15704662122)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 141304224522429) (lf 125356808634426))) (node (node (lf 1237127) (lf 855785096552530070) (lf 140202699579599) (lf 3539301)) (node (lf 87421443301523) (lf 12685058205) (lf 131407546245323) (lf 12214919222)) (node (lf 12819095707) (lf 1630279) (lf 140203773452495) (lf 10201333784)) (node (lf 15906218155) (lf 8781650092566125297862) (lf 140754602934462) (lf 139652204838996))) (node (node (lf 1679517) (lf 101717107974297) (lf 195720318328868) (lf 3449251)) (node (lf 101715094462613) (lf 17114325175) (lf 68726792478821) (lf 15704580202)) (node (lf 125906229469349) (lf 15638077637) (lf 132507192074417) (lf 128654135607336)) (node (lf 16040452267) (lf 122609976533143) (lf 3416479) (lf 16913219708))) (node (node (lf 927837191354318982) (lf 16711622809) (lf 196819964190790) (lf 1187973)) (node (lf 120407060603027) (lf 17248526521) (lf 132507057823917) (lf 12215001142)) (node (lf 1035927981128999046) (lf 129207314800843) (lf 17181909224) (lf 138550545711156)) (node (lf 8855234388183685070992) (lf 122610379350219) (lf 3457321) (lf 131956831289446)))) (node (node (node (lf 1089541) (lf 846777897163571348) (lf 1135028616763703500) (lf 3342661)) (node (lf 117108257235091) (lf 68723570810909) (lf 15638257833) (lf 16912449541)) (node (lf 14832345237) (lf 11953868503918561476612) (lf 132507192090831) (lf 16644186232)) (node (lf 129204361732267) (lf 5436465223) (lf 140754468700348) (lf 136351925076026))) (node (node (lf 6198790635083801870468) (lf 1515577) (lf 1144036915261587614) (lf 3457383)) (node (lf 118208171548823) (lf 139100905971885) (lf 131407411962027) (lf 14228185172)) (node (lf 14966841503) (lf 15503777987) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 15906218149) (lf 12396644407632502292496) (lf 141304359002353) (lf 126458199326806))) (node (node (lf 385041) (lf 16711622839) (lf 128108474425541) (lf 3187075)) (node (lf 101715631349909) (lf 105015911309471) (lf 62129722662957) (lf 16644104312)) (node (lf 1026919682362613892) (lf 1044949476048404616) (lf 141303419314353) (lf 139649252048936)) (node (lf 8781505959783715651750) (lf 122060220711062) (lf 3383707) (lf 15704342624))) (node (node (lf 1187977) (lf 105016045559963) (lf 131407277777095) (lf 12214902838)) (node (lf 120409073901723) (lf 855787295642878112) (lf 139104127590573) (lf 14228267092)) (node (lf 31339370061863) (lf 1053962173398221003) (lf 140754200363192) (lf 117659958689846)) (node (lf 12550856883) (lf 122060556427466) (lf 3244337) (lf 131957099724906)))) (node (node (node (lf 1220741) (lf 1499191) (lf 1135028616360984732) (lf 3318163)) (node (lf 99516339658901) (lf 12685107357) (lf 16712016101) (lf 1187975)) (node (lf 2214846487) (lf 117111747289283) (lf 132507192058031) (lf 17046839422)) (node (lf 128654538801323) (lf 14966989007) (lf 2089087) (lf 14631469140))) (node (node (lf 9887797121271134814212) (lf 31339772715033) (lf 15772459235) (lf 3408241)) (node (lf 118209782210711) (lf 69823216705591) (lf 1071986469458690218) (lf 1785991)) (node (lf 10805813401) (lf 118211393151171) (lf 62129856716849) (lf 98967321215016)) (node (lf 7449485359) (lf 1080978823360118928) (lf 17249067249) (lf 138552827412566))) (node (node (lf 1433745) (lf 12416622761) (lf 128108474179749) (lf 3416479)) (node (lf 828750302635278484) (lf 140200551833775) (lf 132507057873069) (lf 17046757502)) (node (lf 56628540153895) (lf 113813212455107) (lf 9445818464107209818288) (lf 117659824472116)) (node (lf 11879702701) (lf 5839167513) (lf 3293453) (lf 17046683744))) (node (node (lf 1234000593027235859) (lf 105015911276715) (lf 1044962122311188646) (lf 14362386518)) (node (lf 981886983952629915) (lf 1153025970560958624) (lf 9298240007368015970476) (lf 1786001)) (node (lf 10920724719606218129416) (lf 7315628109) (lf 1040491) (lf 128655075131446)) (node (lf 1482805) (lf 122060489179290) (lf 3473717) (lf 136355548954736)))) (node (node (node (lf 188423) (lf 105015777091735) (lf 140202699612375) (lf 3375461)) (node (lf 6641530511650192507012) (lf 139100906021045) (lf 136905372803241) (lf 11275395112)) (node (lf 10805829783) (lf 15369609413) (lf 131407411994831) (lf 102264782405656)) (node (lf 7315365933) (lf 16040714443) (lf 141304358756543) (lf 128657088397396))) (node (node (lf 1286277) (lf 66524279119897) (lf 15772442819) (lf 3252619)) (node (lf 7896026205551422750854) (lf 12819325087) (lf 1071985919098699946) (lf 15301927012)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 117659019165736)) (node (lf 12819243183) (lf 14295793812) (lf 17249018097) (lf 15436824678))) (node (node (lf 1695879) (lf 136901614280873) (lf 1044961022799544484) (lf 3441023)) (node (lf 1269787) (lf 12819308721) (lf 139104127639757) (lf 11275477032)) (node (lf 127005875314855) (lf 129206375243971) (lf 1851570) (lf 126455917625396)) (node (lf 11879686313) (lf 8120967253) (lf 3260687) (lf 136354743648356))) (node (node (lf 10403111059) (lf 855787295844221098) (lf 136904835916005) (lf 15301640197)) (node (lf 10805813403) (lf 13356277955) (lf 62129856929895) (lf 15302008932)) (node (lf 128105521160357) (lf 15906480331) (lf 8389500989) (lf 116560715481146)) (node (lf 1387141674337476628) (lf 68725987057693) (lf 3522871) (lf 139654620758136))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x242e117856c9213197430f460784c215aa2efc5df0c66181a483c4370abd24162018592920707ac149820c9203157425b48ff81e20fda47ec29f0b2523ee078828691f3139402545e98552163a2e6c5cd0bd1179632385e491ef094c47ac4a30ad900460098011089123ce190845a91af13a446b48f18a06119a477c50308d1230615d88c091db057c23a48eb83de0b4414048e991b2178a473c5270b45239619a847291c7072403348e1890a159a46fc32708cd1806300829091bb096c2b548a5914a158a46dc6570be5236632b862091af13ac02548d584ca15b2469c49d0acd234618e83ba919f172432248a189462282466c2890b1d232e2138066919307ac14048c783de0a6414048c583ca0bda461c29f050123060f78226917f1924430846886470c8c02548bd8b96179a45dc41d11730d9c1fb48b789de012a45ac48d116709942b448b18816162a457c6570ca9225e44b85e6915b10841e848ab89fa11d2454c36907ed17e62e685f8914f0aac02548a58c86195c2f98200914716ec2b548a184be15b22fbc6250bed196e32e865a913f119c44ec8810c81226e32286470c71226620f83d0912f18f43244895849e15aa449c32106a9224623f8566911f13642c6488d84b616fc2b4488b866a11da444c2a905f1221e0f482490451221619a83cc910708c40ab820108d617c62f888818cba18a243fc387009521d61be8874909f0e8c427487d8a520e8c033487b8a2a019a438c50b097d213e0e68066909716cc2d1482d86fe069c025482b905a1f3c2b987d5109e20ac4258871109e20b43e785770fae15cc3ea87bb0df61aec33e82a30542012c43d83f306b221b42d5487b905a1f3c42588710aee1f5c13785aa909720b43e785730faa15dc3eb86fb0f7621c435d884b05a621e62d885a490e320b43e785770fae21c42b987d5109e166c43bc2990b1d21c6427882d0f9e15dc3eb85730faa1eec37d86bb10e21674436839f07e609bc2c7487586fe162a439c27307e121c641687cf0aee1f5c2b987d510d716c42d3484f905a1f3c2bb87d70ae61f543dd86fb0d7619f4203840900960a84427886d10e221ac2d3487190960fa4437c18d050521b616a82d300cd21ae41687cf0ae61f542bb85b10fad213e43581f30d7619f4006882d0f9e1eec2b987d5080615dc3eb842306c60fdc13c85ab0b4e0e8c2d6884e90d720b43e785730faa1eec20386fb0cfa102402582a1080615dc3eb86bb10d609fc14081a7031a03bc1f480670b1a16b42d583a3109d21ae41687cf0aee0b043eb48698a3216bc2d148658c42195c32148618c7a18ba42ec4a30acd210e13d83f6908307f441ec13b08c120b642087d70df61aec41e819310c2019c16a88430962219442e87d510d220b42d2486190ba1f5441e88430956064437d867d06b6012c151886090d312c425981930df61aec33e886700ce0e6c1b2839d07a20034040855e90cf0b5421485aa90cb21743ea8843107a064437d867d10ca0df4206804a90cb21743ea883d108612cc255859304e2157a420c85d0faa210c41e819303221bec35d867d10821eec1b4836706c20034033804b01e207cc204885e90c321842c94863810e0802430c83d1086217443087d490bb210c41e819303221bec35d867d0ae21f5c3dd836906ce0d8400680670096217407881f305aa0444140486183221bec33e837d009610243dd485f850204bc1f8485d908620f40c986fb0d7619f42b887d70f760da4425800d10b703c41f84859857e0a0242bc649088a18962e5862490ab029410d485382ae0862421c83d0326064437d86bb0cfa210c42987d70ae21f543dd80ef01e203a403388351052012c25a8407074a0fba429c843107a064c0c886fb0d7619f43dd80ef01e203a4425883b106a012c1f78851871612d2421c84307ee1eea427c3c91005210e41e819303221eec37d86bb0cfa0fd442587d70ae21f5442184090095212e212842300cd211e21d855e9087101c1fa483d8df619f441e88430aba0a14423884b0fae15c43ea87bb05460a841fa884d880e012a425c847107a210c2ae82870df61aec16a82d300ce1eec21183f6908f20f4421855d050a0a1c37d86bb10821f5c16a82d300ce0d9c3dd48438d761bec42387d7109620ec25f883d0cfa210c3dd836700ce0b4c42482869097211c3eb883d0d7619f416a828703e6003442187bb084a0fda423c83d0df61aec33e85710faa1eec423836910820a14424c1f3001921062b887d505462102423c4bd1052211620483f4907f12dc25f81b106fe012a41ec83f0cfa1aec41a800d0f761bec35d867d01de03a441b8369105212fc3ea85711079210e1b487ba90831bec33e85710faa1eec1508361009520fe07887ba907b1f5c41dc5250a46019a2eec5dd0ba300dc2e2c5c50ba120e627f8468906f10fc1b484bc906b10fc006483384321904418c65d0bf520be2d685a2905b16b4401482b8aee1f5c2d8858e9053138426f804a904f0d9c412c42307dd208e0f58293050120862ae8810903f0cd41e4481d8656206e1b1830890330c0c18084b4902f0d4c1a88381076d205612880da902702c41e6481182be11da407c095077d203604d83be9017200c404c3210775201e3d683d90f95200e4018805900a1e541ec8798900b0f7c1ea87aa90071e8c3da83d30fa5) (q (ReplayFast.packedGroup 6 0x99436d80b9126a1b7c04489bf0abe10dc21d86ff0e0604fc441498593821c4c4ae8985132226724e3c5b50b4d27162da856a93231bdc2e386f307960f2403980710cce1a5c424830505fe0fdc1df827304f2265417749858dee227c38787131382171c37983cb0cce1a5c4c880ab0abe20d44c248e18b7e23824c8c3cb00aa1a5c02c803d017226441e5807f0abe26fc1fb84ad138716d42d149c18e26227c38789a7934e264244fc89f0de517fe30585fe937f002c03f8946937b12cc14349bb80aa00e44dac08301e526ce0f4855e913f171c44f83cb01621b6c1f286fa931b07bc2af489f8b8e227c40f8702913f1b9c4da80a313661c4c2e383c90ae21c5c4c685630c82227c32e84fd0bf616ac15a821a931b00e401e898d082d227e193889e937318f43178466936f098c17749b58b8e0f2a4d9c6f70806265c37d49b1817224d44d7c07f050126b641a855e935716bc28985a2935301d4037869700b20d4c1aa8313067d252e0fa855e928701cc03882b51286252c17b494380e601c44a14961931a25843734893892e224a4d1c63d0c75267e0f6855e9113130c223461d80e601c412d88888c37187430d49518aba171c1fc86970cce15cc3838835086e03c437f83f7099612cc2c182890509161e16085868beb002c07889468b0f16d42db85868b9f100c40145878b0e171c02b803b0b56173c13f85f50abd173e38781eb0dc607bc373823503e61a5c33388490aba171c2d584fd0b0e015c02a803d007600e437d8951133e104407a8283032e12c428e85630c82173c314870308ce0c9c1898308933f100c4cbc3df0ddd26261b4883704fa0fda4a8c1eb0dc607bc37382350d2e199c424855d09fa171c01e803b0072105c20a89510a3a0da438183f70ac609f432088370b9e13ec314831b11be0c224a8c9850e25161e2e38697007a00e433385870e2625444248273082a0fdc1b489858ae61c1a4a8c5870b8e016401e80390b6e254420a4957899611124a8c5ab0abe254400580f107ee0a1c258836c92a3016402b86970cce255c41a852e8ca70f6437945f5895e065a2e4c3db0df5171e4c289510e26267c4c486f3130a268c38789a70dce16d44cb870b12a201cc038803b00720bdc17a822f04b60994133828905661b8c36f86db0b4a029427e89a90ca6195432c85cf0b8e17242fd86370bea08740fe8157027604fc0b687030dfe14ec23f8435098211724d4c289132e1c2c4a8871307f2160c2b984c109961c1c37b86ff086e0f9c2af82710979269e2da807300e20b1c12782f6934b1b6c04d825901b9268e4c489990de5265e4c289890de6265c2d986fb07b21c3a4cbc951130a262437983f9132d224e03a806f1125268624e8558932f1c4c4cb899f858226762ba86ea932f265c373871300e601c417b82f5045e0a244ce86531332173c38785fb04ca099c2d286df0db6144c052870302ae08724cec07500e6160c2b984c113371c1c286855693330f6437d499780e601c416382f7049e093438783dd0db525464c4895100b20154201842a932b015434b80c700f202e231ac65d0c69264e29984b4932315c438b498f856a0a24177498d80e201bc117823504761b8c36d809b01b9262e1f286da931324ec4c2c717130a15c4389498780e201bc058825501b526164a8805900aa100c216498387720d324c0c4ff08cd2536193894c92fb021c4be497f812a084a4bec30b077d25e64ad855e92e704fc2234909921217ea4a8c03d007225444b9841f082125ce4ae86ef0df625cc4bc870a92f712bc143497987be1c3c4bbc5b911a525ce01e803908220f9c4a886fb12ba1bbc4bb86e712e61c5c29a841900ea01bc02c80570d2e00f433389710e0614cc28185770e0e25ec4bc8325069a0c9c1e384670c5a172432f85990af20ad437581ef044e08b4129816492f3015c01d843f12f212fa4bdc0570076136421b84bd12f3157c0f7819492ef1bbc1ef870f0e2e15dc38385350dde01c4037805900ae25c438185330a060f8436d8977078e099c06d497780ea01bc01e8667069a0d4c185896b092e18a437f83250b9e206430f8975898211124b9c3df0e1d25c603a806f066a122c1a9496f87c21b6a4b6c089040125ae25186df12d3055c23449678cbe2596323862c92c702c412680da92c301c4037822f047e1b6c4afc0b101b5257601e8039082d256e005844092b30c1c181834e92af1a5c333843d0019255621a855e92a70c9c1a649518de6253e37783d30df5253627e84669297093c373494990ca111a4a3c36d07ed2516220855e92870ad415b82f505321baa4a0c50908d124fe0ab846a8ca3130c22245c38ca2170a2eec5dd00a524f6052821c927301cc0388235127124ee20f86f692731b9c16382f68bef17dc22348b186020dec19244e98b7a24dc45384e9116124de2c7858d081a235a49ac081017124ce0af8188914f0ab4453493190ea0daa497c5a30b4e0b2c4274915867a2452496c3870649249e49184ed09de249a495c43508bd24a649184eb09d2249e426804b124b0ab42c749238b161634155884d88122132490c5190766156248fc2c70b4d2476154820e90f70ccc23945e78a2e21ea2e5c5e70b96246e32485629233072c0c4491786620f3a48ac51508e5244e2f985c71223190c2b1490f835a012a486c43b08e5) (ReplayFast.packedGroup 6 0x76c1788a0d05ed12e625c88f513de1e8a41dc867119616aa317c6af0dde27d403384210f2d17be2d887a50dde16441758a01135a10a407581308b230a0408e82ee899f0cb41e644b98f3605b43ca8675005a036c09a84cf0b221e942b787a3140a23dc3b687950d5e1bbc2b887a70b4e109c25c886d046a076c3aa829305e1133e01680db11ee1db423286af05da0bac47a87a3099e12840c4818b02a605a409d81c30bde08d43aa862183d609fa2f7c56313b2190c193865706a218841858448899f19d401680d901b6041c17588f50f460bb409a88f70eda1abc37686730dde1e8441d87a70b8205642b182350eaa07ac411808d04fe03d448181a3109a00340258593065a0c441c2834c82b3140c0b586430c9227f432b863d099a133c310863b0c5e23bc478815302b20c9c0c1813b08920c2c17e830f069a18341d4863f0a8217bc0e9483b91f20f2a25cc4cb0ac627e44fe416d91ee1db43ca86af0dde19d4051816d0936205c3aa84b90f4e15b43d1883b046a158c320865d0bf608740a98a0b093602bc01680ab0312076c033800d066227aa41dc49b0ada1e8c47b876d014627bc40b8755093600b42b687a3046a158c32186410cae19742f985fb043a054c0c4818705da04ec43180dc8973126c35786ef097216942d38429084e21b40ed81cb05e20bdc0c48297019204e225cc8f70eda205c3aa849b0146119435786750b6a16dc2d887a30f421e9411a85630c86192432086570c7a19742f9863b0bf608740a984b9135e20ec4d8862905de02e40e881db00c6219c092853b0a5e0a04260843710920c5422d49b185120ba44d8483b8d5e1bbc27e84ff10ce16ac3cf80b9126a109c03f82870326019a25cc7a10d5e1bbc057802d097206242d581d109fa20ec29d84c50f3d205e0a389028973109c1e3881682db23dc357879b02da1e9c25c8a091417282c5034a0f823e283614b813894170a641798629023e02e2504c4b90f3605b43d38795015e1644503c5710f4928163d081e509420bc40c58293052a05422c8c02d0d5e1bbc33a829905e20bcc0ed81df026e019c025833107620d34188892d0712164225cc8f50f4612e44f749b183fa04ec0c249af823e0bac4d8462983e626ba25cc79b02da1e9c47b84650f2a1abc33a802d015628143d081e50942062c0c4813b02a600340b4832d0386072c1a88353061622c4181854d089212e430f879f0cba14243148468940b1e6c0b687a70f2a23d43d180ab005a02bc3cd88f7106a1db2501c32d079127ee09b80dc906b140c35786ef0cea15dc3cf8797106a157c0f588490eaa0cb411a83c90ac610744fe80670982064c41b416d8f2a05b447c85a682db23dc3b688f50f461e542db85b10f421e9426589fb0e4208ec2b186430c92195c31e86210c7618bc223813b13ce13f429d846903a206d40a9816d030927ee47b876d005a02ac4fc89fa93fb190c32486570c7a188431d862f088e14ec234813b13f9280635786ef0ae61e7c3cb883b13ff107c2d549fb8b6e1e842d887a5099627ec223813b12061d5411a85630c9218f431d862f0a7611a44fec1d102a6060a4fdc6210cae190c2b182350eaa07ac4d6c6af0cea15cc4d649f989fa279a08ec11d01fe04e24f8c9030ea923de4f888f70f4527de24f85688c6b18d431449f5883a1e5a4f9c3db0f3115be251856e93e3092c4608561100602c44f7c72107ca1e624f6c365061127ae18a835093d30c7c22d49e78b5623e620f879689e713042a144e789ce23e2278c4f1009213ca327c23505761db2308c6af0dde160c2ba857307f21e5c3bf879f07e203bc41d416d8b621e942db87a109fa1bb4356816d0e7a123c24d879d0f36132c223844508ce14e429d82fd071e066c0e983290bd6193c308416d89fa055c3ce84810f36132c29d816d088d27960af8224935b26b43cf49e3808e011427a49e18806163c4efc3f107de06c4081887500952776206840b0095276e17382dd044927662b1889d08d5275e00d845e93ab16cc46948e38052238a4e9c51b05a6169249bc93713a3005c00d83be939f04ac1e549cd8d6e019a436c06710da10a42d349cb8d9e019a2edc64f0bb52726180836c934f005c08688d69323005c00d83c0930f04341de495d858216aa4a8c6fb007a1c3c1ec889e8e0f0f14401403d8dee261c01e45878b66159a01ec5870e16227c01e895d078a12744d44587807a1c0c2e385870a0626442da87168b0f227c01e87030e2625741e2889313521bfc265858712a20c2c222861f0cba18a44b589a70dcd161e389803d0e06119c2b8862b0e2e195c32a87070b0e26724a8c07500de254a383c7130dee171c33386970ae215d42b987170dd61c1c2d389510abe212413c88a8937707a4107499189fa140c2d18716807b1bdc01e898788061bec4c3889e807b27244c8843b0dee171c33386970e26157c01e8849133900f621d803b007a0da41fb89bb04fa262443884fa93931bec37b889f13921c4c2018986939300e401e857d1126105a4e1c51d1385270613e855e937f0f6c36d49918e0e253c2b98712929f227c37b8403129d261e1e986ee930b191c311489f8dee1bcc44f870f130a100c37786fb1322261c4b749918b8e1bdc379889f0e1e26141e483270796100c37786e700aa1a5c02c803d0b7618742b586e304ce))) (q (q (ReplayFast.packedGroup 6 0x178633385e08bb319942ec4025802a009200ec6610039054600c8150805f005401740678cc6019a004c00900cd001e0038066801b1b2c00646b38d660032357c6af00191a9e353800c8d7f1b4c00646bb8d76003235bc6cf00191aae36b800c8d471b1c006469f8d46003234dc69b00191a5e361800c8d2b1afc00646338d3e0032305c6ab0019182635b800c8bc31a5c00645d98d2a003202ec05d0019016e02d800c805700ac006402980520032012c0250019007600e800c80bf017c0064027804e003201bc609006d175631985d480ef182c2f08076806f176401b45d38ba600da2eac5d5006d0ae628182b89197020c4bc48c3805624ba459c5bd1251202e2b0880a8adf09a42b748b1893222ca43ec2690c5121c60f588c290db08bc49c4867805621f2194c43b10e1074e03581d2861f008c194401380260c3a1d7c06d075d218e24b856c82a3068c0a8484f8b7618ea422c25b120518762dd861c906b006c4964799804e24d219fc02b067d0ede03a83b6813f005c04f40a1802e02820f3c07303cd00be012802e827301c409c46738056213a05cc027017102ee01380ba817b009c05e41638052058a05fc027017d059e014816682d300a40b4416580520592192c01b0649193e00c8150829b00640a6414f8032053a0a5c01902950476038811c8c8f0dec4e44645803622c231ec1ef13c918b61b383ee8bf70ec41a645e78b7e27da0b6c33d08f505660ac816d05821e9c35786ef057a0afc03385e70f4a1bbc33a85770f3e1e5c21d851f06ce12d425f882904f621120acc79902b20994131862d0f4512e6269858c82b312e40b686af0dde0af415f80670bf612e40ac89f68ab30e941cb85588c47154c1cc855a89731e6425c87a30c46098c316c3e50e41188e3ce87a109721e8c0b682c10f4e140c0ac85e70f4a0a64316879b0c7a16342c786730c8e188c32284470ac604ec32789f08ce71bbc33a86390a7615dc0e8879f05f2042c414462d82da0b043d386af0dde0af415f862d00cd179e0b682c10b8715c43d344b990ba05660b684b902b2122437786af057e218c16e82e3057a019c2e189151005170e0b684890dde1abc15f85e70cea157421d843d001a05b435786ef057a0afc03383b30aaa185c2e182848cbb15dc3cf44b98f32218c3d0816d05c2056417182bb0eda0b043d386af0dde0af415f8067056a12e2308c3670876147c25a44b98f461abc3778333091e184432e865f0c8e19142b1823b100612e4390465d8b3215dc20d879f0f2a10ec28f88e482b305b416e82c10f4e1abc37782bd057e019c0ac879b0c5b1bbc33a85770ae21e7c3d28797086e13641b384bd0b260644426415982da218c35786ef057a0afc03381590bf71e643d184a10766200c1f283310e4200b41a945df86ce0e9a0acc79d02da0b043d387a10a060b8443187a305c60aec3b686af0dde0af415f8067056a1e640ac85df0c8e197c2fd45df8c5a1914477856302a608ec2ef81888bf7166420c841b0f2a0d1619883c882b31e643ce816d05821e9c28188630f460b8417182bb0eda0ad43768673106a1d5411a85630c8a19040ac86470cba0d1432f85fb0b32086c20c841b01460f3c3ca48358f3a218c3d1816d05c20b7417182bb0eda0b043d382bf0dda19cc0f58903041e06040ac85630476200c390808d1069218e0b682c10f4e16ec5034849805a037241dc4ab07e9205e18a83088e0f135426b804a8caf130429d4655905216322edc19104fd014e2ed80528c2f069c0cb45d7806e185c2eb45c381e21e5a000c5c3000105b60b682650f46098c4f745c583a600dc2e285ec8c7f240413f460d8c7e183231ec4c109961e9431dc2990b1918be01680d28c5300b406d45df805a1c82174c4a3100505b6174856d02d916460d1827e85db14742d542e9894605b638388f70eda1e540b6879d066a123c1748435102e15b423b87550f46054c0ae82350ac6190432e85fb043a028c31442e98f2a05b43ce8335079a1e5417486ef0d5e05b43ce848f0bbe1e9c47b833505da076c2c88a0a8c2313f4280861085db0bc417b84b9141d0ba63ca816d0f3a0cd417681db05d218a631783d08c2324343cf42e985da0ba40ed879502da1e74247833511ee1db435780a30bde1e8c2c887210476158c320865d0bf618a405c81250502157423b85f382a608722c8c6af0dde00b4057835300ce0e5c1e442ed8f2a05b43ce848f066a1abc37782ed0f4e12e42f98a070dde0a642c8855d08ee0f440ae862e8be71bbc357879502da1e7425c88f70f4e281c14c89af05dd17be247856c8973123c19a802d03120d4c0ae83cd079202bc1cb806685db1e6c3ca816d0f3a123c19a88f70eda1abc37785b50f460bb4390823b0ac6190c32b8655097217bc2ae84730b360f4225cc5b70f4216c43d284cb11ee1abc4d789e705de166c144861085db123c19a802d0312057441d859b079105b63ca88f70eda1abc377816d0972126c40b856d0eaa1e8c11a82ed0bbe1e9c2b186490c7a18ec2f982f103a207943d085030a7613042b8858d0f4917ce14c8a068bbf16942d38849084e00b443681db12310bb624d88170eaa23dc3b6856d0f4608d42b186430cae17cc17689ee8573141428380530bbe0ae2176c02d01b2036c04382ed040204ec0c548498b4a169c1d2842910da) (ReplayFast.packedGroup 6 0x144e486cf055215d43484a5f88e611dc28b81629393010c33680050006098452f866a8087001400180430d2216ec4e44a5f8cfa27441f086749393159c001800500861a4424b84a30ad61a04319813f1392189c4b984c10b1a093c57249c9845e274433a85f914be0802021c9d10cea001400180431392125c251849d0d0218cc006813f0ae2132c22386930c4e17e410085b514bd2bae3cc83cc939308bc4e4856a94db005c00a8a6c939316d4441c5710d25010e2ae89c90d02010c4e8867500360054002800306a215b419383350cce220c04482670cd1220e002800304ca18cc09f88830d3e07bc33bc5750ce1010e021867695330d4454c835480872bb4001800500861a4457b8aeb0cf92bde201860895eb10943044af382ae18ca578c4230c11010e576803f008615f44e8841695df0b044e34aed8cfa19dc4c88aeb87a619d2574c4cb00192b9e1ce83f495cb000c154829903e92b8e26e84db00952b8604d820e95bf0abc158804a90ff16342c582af056221fa487c58d0b161174088890e95bb2784201858f0b160a84151838900952b6e07483f495b30bfc19f4ad78fae0f4c3d34ad5834e0a12569c281034a0a1a568c97302ae187c440883108d2087410c811905712b3e44d8562959b232414281c50c2d2b2e12482470f692b26168827e958f15d4562c82b0f092b0e37d80070d35293621d8a4c958309644814abf8b6a28a255ec12501712aee21e868486470ef41df811106452ae60168350956f115422b838c941315745044ab58012009a559c50b08e92ac60f1855694a7294c1004889827e222254fc06d153d22de27688b68c2b05dc09f86fc875f0ebc01b8614950710d45414aaf88fe1172512ca250af21da2519c48114652896136893914492aa61338862944b15e451288010b762aa2556c40307752aa62bc87d70ffe2aa4555c3df0f4d0eb61d683750a712aa62bc87ff0af21d3c11e85630c86200455487e3154e1f22554c8db027e08040438a4f0f912a9e2018808954b02641de4aa3892e1172550c49d0ad92a7e0358540942b01b450a4a9d84ce1ada54dc15311dd2a661ca83b6952f0e6c1b64a8995120fba54ac4d108b52a4e23086ab09792a460048696951f07c42af4a8d864e204a545c47d086a138c22e4a8982520fd2543c12d07992a16080807b013d2a0e24088e4950313642c94a7f87be1db253ec3df0e7929ee1f2871a94f3055c419c8330ac529de3718007001219ea53ac3d90f7129ce1fd879694e302c411383cd045607c41dd82ff005129be2b1870c94db02c406c4a6b86360eea512ca2504da24e2534c58f0b1a13bc4264a6787be1d6a512ca250af21f5a531c7d10a021f3a512ca2514c6299c1f0873294cf0f7c51487fc94cb0f4c3db4a63944e15e42bd87f50e2e1a4c4e6417780d201ac0bb41b9836e06e40b84a618812249252fc089145219a252ec4910ad12896513826d0af21c5c512880094b70024003802894b30f943994a57886e13742304a55886a11f422e4913922607f2529c087077928964f087a693bf163c4ef858a939b28942038409139929461ce864693c3100c2c7858b036226444f08a4f021a012c43a83f500f627aa527c40307792936285847294970f7c3cb4a4987c21c92523c0b11109291638086c10bb925f609f88d911b611244be8200948702c41e544e993a213a2520c45f08b606bc0a54a3f8162089a498c4d9126227742c5493189de10dc2c681ad034a118425b84bd06360e7c4984a3d886e13642c5858d08b60e1c08884109477125c2b34a39886a11fc2394a3786360c2251ac7bb07b21f12519c43511e528c612a856a945f122c2b34a2d944a103420589cd9052229c2c646f78dee2732515c5ff043128a6133856a944f15e43e44a258b16163c15688289447158c39cc739047208f43a847398e6e08d439c4a218af21e0a50fc18f0975287621384290011286e1cb83a106a528663a18a1787b21cfa50ac3ad07561772509c09d054e083a508ca110e72090438e4a11847608e438c4a0f824604e2506c7070969282e032839d141312fc3578194940b15d42b9878a94030e841ce830893fb016c02f842a93f300ac01383cc93ef04b405e49f58ae61f024f8c7f5098e1f8a4f5c12901e5279e263844493af111433144c5898a1fbc26387dc939300644eb493f8e9e1fb449f877c93630e9429989af80c210ba4d6c019002e08424bcc05f00b610ba49cc575126b15c43c9492f887e157a496c12d017524a6189834c8f6b23e43da4919829a0852262c4c509961f6a394c7cb07ca1ca247cc8f90f560f7439346c3877e043c1dd45c78b8e10043614915816a089a486c5750f0524060f381ab034212da47cc3d907ca1c8a47bc69b07b21a9a463c301062e1b1a35fc1ed0d7d1ed63e987b507b61cc236bc75b0eae0f643b246d3808e03ca367c019002e0852365c02b005211ea363c4b50d5e13ea361c3e7080a1abc02546bf812a1aee108820f035a053235bc48b0ad91ace1b483088d5f12d40d384be8d57068c0a5400d8d160032353c6770d651a8e33a86ae8d3f19bc35346918d221afa34dc67d0d751a5e34686b68d2b1a4c35546858d121a8a33dc66d0d3d19ae334869a8ccf1a1434b46638d021a52319c66b0c65182e338860a8c1319ec30446618576231a033c66700cd)) (q (ReplayFast.packedGroup 6 0xf7c37d4b1d86060c9258dc0f107e9266e03a80730982131c4cd42b385ee0b041594b1981ba036c03c80be962f026c1de4b1586a62b641aa4b1389b60c6425a83a306112c4615d8b110202208a588c243041d2c3e0f28552961b0ab44144b0b845202241134b038016028257bc211041a043457b4afd83d6083414ec29b053a012a57bc1b100952bce0f9869e95db0e2c088804a95cf0a842c64ae38b1e162c15188cc95bf20a4158858e95bb057423a4ad188522ad616585a694e316c4536c52914d30b242d24a5b8dce001c004869e945b10e434f4a0d83da1a4a4fec56310ca194243fcae707e119ae36d8009000e19aa001c00310fd27e60018adc93bf000c56f49dd80062ad245bc003116d27360018ae28cab000c32a49c9800628b2487c003121d0c8e0018322935b000c4ef4991800629a24c1c00314e125e600189cc9247000c49149418006296a498c00312610176001805c924f000c4bc4913800628322e3c0030b8d016e001805a804f000c013405f8006017a014c003005100ae001802a8d97000c36548d780062772273c00309cd1c1e0018706919b000c46b48b38006249a453c003114d221e00188b2909b000c426482d800620b2025c003009520fe001883e9053000c414488382220414141460984622b422f0c003110e2bdc30485e1119a235c41488830b1e16ec12a48cd80062bdc4fc86a7077a0264086866b0b1e0f742dd8696910f000c57b860900be1364276836d15e6000c02f860909b213b41b685e1116e2bdc4fc83bd02020fd44fe48838362234427a4693800627e2304caf70c12000c02d85930d26162c36785ad04a91b3e001805b00be27e4217425584aa1a5a349c3f110e61a0608180f28ceb043c4c184108c6b068c0ca4147828e16c434a85bb0d2e1a6c15486350cea164a31ac60908060f7c351414780061a04154805d0d26051c12b81e7035616320a3c0030d261a04154805d0bc217a42c6863503560e2c0f3804b09ea043c0a382148d27000c15485e10d9e195434286930b1a19d434a82c10af6182a349c2a905e20bd412c86930d9f298430446938006016c09c468d820e0bd2345c10b02711a2608280f48d03000c2f088b30c1119f611a89128ceb18d4338c5770d0918f635183df0d3518d600185e110520ac431e858f0b6218d231ec0030bc2138431e425f841e084c12f814c8cd30edc1a6463d909a182231ac0030562016c014802700ba095434b888704b616ec2c7810b021e0bcc10781eb05b5095600189f911ed06e621d847a82ab05540dc8468801f092c15d863c800b092c1154003800a000c367800f15fa1a5a007c6cf0cfa003c002800307c20f4c33486a704aa18d2337c43b0a422be2336c51d0b4902ee09280ba8ccb23340ff463594da003a302c5b50ad1180e2dd85688bef0fbc2ebc3a50969175629184230b5513362d585450b4d12c6126829181622302044c1c902c9010e31a8540808316dc16385a48037064c1434019878e0d3200bc19305a60a1a007c671000600140208691001e1a342dd884f0032211433d866f0036005c514866b077e08cc2608043000a000c33a80890ad6159c2af8265089a18cc340813f0bee0802007c6710086005c00c800f0cda0a4c109401582c611ea007c6710cde12c434980050006005400785710d21003e11a8005000618cc00785630c92218434084cd0d02136414844cd803600642318461086e250434442918aee1a22007c26d000a000c2b88691053204fc11a85630c86236c10081fd15ca03f400180050d22199400784c1033e0a4430285d7099a1a2c033c5bd0b19005600a80418962220a00ac00500061a4400a866b00820f8c33a4041800a000c304801b002e100c1e0403f8522175430140158cde08d42b18263002e005406c86411062098c33e8671053219bc11a8043008200fc00a80030032028c10d821d056a054c140827f030604940dd80bf01ea065c033841d06ce0fbc2018b028d9f000c00289c88ce312c434985790ce119de1f2866a8963001400186770d9e19dc001800515da1a4433784b115e21a5c4d68b0b0cfa16dc00685750c16158c32188af0086001400189910ae61a1448386810996160c3048289084a108c13f819300cd2c2e25885a4961317fc10e4af18b6a1692576c6770962000c00285b10b4a1b3e16482cb15e2019a33bc4b10b4616ac00280030b621a4416086768963001400186cf05962bb435384290b4e16c43488b090c12010c00280030aea182c07784b107ed2c262b9868895db1b3c002800315da1a5c1e288f6960f10941f744b189620a1a576c2cb000a000c2da8aec96070f7c33a46cf8d9e071c29286890086001400185730af61a44581860a960b055c11c88bf917e158a367c067074a0e7c29186ce96070b04580c29904fd26b6021822f046a26b433646cf8d1200140018b01007e000c2d386cf058203ca580c5b115ff15cc3484af387de1822367c00500061b3a0e0c1c103cd2506002800315e612044a0866695fb0f7c33e4afb82b60b0c1154af3800a000c240849b15e6199a021c67d000a000c0214af9832612da4c8c00500060fe41fd89910d45010e021869707be272257ac8f70d2d2bb657a85a695cb04fc4a4c9490ac527460978129050527264e886a28d9f0fdc3044043808619b40f586710006) (ReplayFast.packedGroup 6 0x278601c89e0926300e449849138072244a003c039000d002601c800891af00e446b44e78072139a383c0390e0d269e01c89a6926f00e449b48cd80722332274c03909d122ce01c88b2918700e446148a78072229a443c039110d213601c884c90cf00e4433482d807220b2017c039005d19ce01c8672809700e4025483f807220fa414c03910511a26142827f024e1a220cfc141088e067c0fe4b478072224c0038009005611e24afc25112bd2d1601c84050802012a5a1c251147d2d0621c8696967f00e44ef858d167b06bc1094a9180722a424e5c039084610944e54b3b8072235c27b429d80720a7259cc1b1035e085248cc09704b22462599c48b06952c7e01c80090c65234e01c822908ee234c23a4b13873e18061fb889907de0e46082896e833b1dcc1ef877882e301e405c41558462055c09f84490c3e189c44088310b9a17e4234846b043208740aa817103fa08041c88119033a03f402986009613072c0b149678b32259c2344afb88020fd2572c7c915bf15c43e34ac98ff215c43fd4abd897a12d40e381948c1700e400380090c152aee25d81c5032929ce01c84070812277c32a4a6580722b7c2c54a53807216ec4bc4a4580720c84404845b08be1b0c1c581af0095179e13285e686cb0d940cb488b891e222a51bc1f30cf5287629485aa92df04944b74a0b825e26824eec0e9050926fe2bb87609353128445549a5805a2c623a8c23b0ea1268609383f0933b14642d1499b8166016a4ccc12b0109265e053805a932b0df41b646a98f1a1e1c39d87890dd21dac3548608931f1e1c09f873a93170fdc1f7810501e5260e022841692e31e34265878692df01fc079496d8072169c46985a292d700e400389dc92c329cc3dd4951929e0fdc1f781050706105a4a7c39306f20eda4a1c64507ee0fbc0828387082d250605783ca9277056c112491b884e148c2d149158a4a1692488c1cd0a5d238e01c8009000e1a4246fc35106a60e0419248d3825619ca463c02d031522ae0168188913f072c449472387c21c8a449c039128121ee01c8429143a001c52d8029004e08b2436c1f710d90d5e21f83568a5b07c448a452b8072040402544138a560194296440f881e011c209486d82d628921abc35716251c5e11e8ae48e270c0c46346838d062912387c3a5141506e628e81b88e17092c57d46ff83de2b2237dc439146d1bce0e181948ddf01fc55e46e788762aea371c351072a0d5236fc039000e002433346db90f6199205dc07f0175199601c800700121b2a329c08f010915a601c88e2878b29943d2403980721bfc1e2870f11261bbc37d8569078a1c3c01c88630dfd0f1637d89990de6265c1e2889f0072202437f45c9856e0862236c2890cf907fe2dd858a80e716d446e40718b5a159a037c1ef05a2089202cc1e90162091c114405584d215b201ec153115500ee2368b090c6100e601c806f0e2e00ec01e86db0b6a181a01cc06f0e2e00ec01e86db007216b45144039807601bc38b85b5007600f436d806f0e2e099c01c403b80de1c5c01d85b100a9015e46f834c80ab1c3c01e86db00ae015402c87130b92132c3328a7700e208bc1318ae50dbd01c602c805700aa199453b85c90e26132c387806f0e2e1bec03980710e160b0417782890dc6190c32088af11b620c42c183f907f61bbc329803d0db6260c373896103fd1b8e02c805700aa19943718a768e17267438946658e1e00f433286da8b931c2c03787170b6e00ee387803d0db6172401d86658df60f7c4a88b170ddd0ace312891a807701bc38b805900ae015453b886d0e2600f436d803904c61b7c3328910807301cc038803b00720acc17c466591b2234c4b945c98e1e01bc38b805900ae01542e48a7710da253c2b1864311b6199458f83bd0ddd1996037871700b2015c02a8a7710da253c04386648b9301bc38b894f0dd501d612e809b109100f603a806f0e2e1bec1f2870f007a0f842e486ef0de60eec2b3834112760f22469c06f0e2e132c4cd870a8c13132c30448958a1a16dc381c2c10b4901d637d806f0e2e16d403a46eb8b6217a22f8c313077501d61f2870e80df01d438786fb00de262a10dc2990b2501be37586411062190c46d805900ae01542f88a7700ea1c3c37d807100de0f7c1ec89510dde1bcc4b189610dce07fc13186df027e294a0ffc07300e201bc06d80dd014607fc4c7821a8dd7016402b80550be229dc03a86e38e1e1bec1ef856307b21bbc4b086f28be301d438785f10dde1bec038806f07ca26922f8cb3300eb01d4377803d0be21c0c30e870b0ae2140c38985bb1286225437386e30ace0ef41dd856b132a0d041e646e38e061bec37989a9083625ac4b385988c3b16fc46945f18df625c435b86f304ce26fa03ac6fb00ea1c0c4b886e28ad3099c4b7407580ae015402c80750ae21c4c30e8a770ad208bc127826504ce1b9c36f86db02ae04fc2f845698b2e15c4389861d0b7601cc03882f905321bac2b484a3144917c64b685f108d101d603a807309fa140c38585bf13412cde2458474966b134c2c54b33963e1c3a371c3d30de507fe04381ff01361b8a598c1eb0abd231e18d88c6965f0654596c533096d2cae13086b6965305941154b2784962792592c36907dd2046241881090ab20c442a4307860e0cfa591c0f105092c862638446963f)))) (q (q (ReplayFast.packedGroup 6 0x31145ef8a0b13ae09bc0b88c3f0626017c2178bc7987e1a4a0b8c26f17be282c4eb83f300ca0b4c1668bc706822c341de8171079a10ba62acbb70ff509be50589d707e62c9442d83f100ba017c137859311c631142b8869498a7312c5484c5191ee2a42622c2c113ad2f7e4eb83f30c8a2f7c58d83ef178e31142d083a500121a8c02f8c4f15220f7c5614c4f893a122c2994c45897609ec1fa4bc7839a206402e49d793ae0c841f989d7089e2f9c5e3870f092e04bc0038009183230f25e3c3f313ae26862278be7164a0d0424b89a11576009c1e78c3c957718b400349d7978e31141f98abb1416311c627800713ae21fa627cc4507e62aec5058c4f062630644934c4f988a0fcc505882711c60fcc5058c45104e31362ba860a98970024624c00711ed311e4eb83f0988b0fcc55d8a0b00ca073440c805d06820ef45ec807907e20f34164842e98871ffc606c5710ff92aee3228bdf187630341f7870f074a2c740248aba981b19146064c3b839a287c55d43f387e630ec2278c0f174119c633886948c7b18f434b4c4190b6307c1f74c3f800e0e7458d4c3d8d2e1a8c1ea86a698772f1c5fe4c398f1e15d43fe4c378ffe30742b14c3596ae25fe0f6897e98672dc41ea86a2986314c43324c2f8fa21f343e7877318061d0a616cb57042530ae211841f181700240038c0a985315e43c04c2797f61ff2612c6a30d360f4c3534c23944a1e4a1f9c3f3174209bc2c98c2185822fb260fc6470602017a4c7c98f0ea530763be82350ed1306e12186ba9833107460bc009000e1a4a5f8c3cb079225ac05a833700550fce1f98ba1024e275e5ec83bc87e70fcc3228bf113ad30560a781b297ff0fd407886ce93af2ffc1f989d717d9005624680149827001c0064c1188822632607c2790abd275e3228bdf06820c2c168882514b60024003896b11c61a8c34286631132131c5b889d70c3e22041ea8a91093a122c251800d163e1b7c601c15710712ffe1f9864507ea03c413c8bff00b930063eb8ab787be1ffa1f9cc03156e0fcc60246d383d224721f9c64517be20943698c0107e52ade3228bdf068e303c16d8c1117b21b4c1f787ab049e128c5da8bdb03d22ada608c64507e9303e3228825181b1b4c1fa4c0b8d461a9c1e98ac298130f7c3c246d38012001c36983249807018432283f517fa0fbc60080650682300a602cc05180f15e42bb878a980b1e4c2bd87f4980710bc1e6896f0206164a600c59f0b152f6603d8bd896f70f3403f8b7a97ff0c0c2af4bfd940a1e442bd87f297f71e941ef87d497f31f8c3fa87fb0efa2fde11a89fc97eb1f5c5f9c3e50e69131626287e10fe6130c3fc4bf18b2609bc1fa4bef8aee1f6a5f6ca7517692fae5128a230f1d2fa649c85790f212f9e0e681c5096d2f963a787ff0ed208f43a787ed0ffe29e43be4be3883e200a5f0cbc50ffd2f7e097812707e52f765eb8bdb944a24d25ecc10101e52f5e512879097ab28943c74bd389fe2c125e8c8a70b252f3e5ab8bcd848608325e5c80317930d041e44a5994b21f525e3c59305ba162a4f3c44913ce1d8409f8746976715c45d942df85c20b7c2ab4ae184b22b825e2c5770fe12f0e3ff8bc1974a1e9a5dfc7b7177b0f643ea49f193e220025ddc3df0f3927c63ff874f0fc627c438b876882ab1f8436887110fd61d343bd81550ecd259e0ab8966977320043db841b0fa92ede38a86d50e9e1f8c3f687690c121df25dac801176715dc3f94ad795ae1ee253ac5710ec715cc3fa47498e921f743fb87170ec5201e40387de93e71f5c53a87fe8f57107440147958cba1e9a391c8890e790f5e39183d713e61c821ebc3d307ae1c9a391c7ab0e461e525d8c37b07dd2ebe11782350452296a5d6c0e9021a0a125d5c3e50cd52ea62b888e293bb0a744ee4ba7824a01fc05f489d913a158a5d2c3df0fad2e8e0f2848903112e8643f864707e92e7e43f83f50c8e0f025cec311069e0de41844b5d80962d5c5ae4b9b870e2d5a5ccc55d04212e5e0a18214972b02bc4b54b67866a2d9a5c9c645069d2e3e2148b8e972302ac0424b8f884e224a5c6c435090229125c5c0b1049a08aa16cc2d705b200225c4c3bf0d86027a410c48f065e20825c3c33b00552e1644f8476902310d44084b83867611ea5c0c2bb05012dfe00380090d292df6162856903d2090c161896b04512dee5b5847a96f3148428f896a96ef0da455e49e583d209144f24b7586760cf45b9c00700552dc600480070d4d2d6e0f4824516b52dbe29185aa96db07a4122893a96d710f40134b698352079a5b3c48f08f12ade108820f0d762adc5ab4af782922bdc2304b6585a216aa5b1c1bd03cd2d861c585bb16c20bd4178810b04ce012c0d3811d05052d861c581ab0096220c0dd81e709a6065a5afc26505e20bcc0ef810b00952d7604b820e96b7057c1144b598a9e15240d94b57854e0a940254b5587e20fbc07483610095176e15085da96a715ec3c14b518b7627225a7c5290b492d3614b829500952d2e15182a100952d2615d8224961b023c1de403980722c32576c03915d92bde01c8af695fb00e457e4ae380722b8a001c039000527e601c89f893bf00e44ef48b7807222da4e6c0391399195601c8654939300e44e4490f8072243a191c039064526b601c89ac932300e44c84979807225e2491c0391245) (q (ReplayFast.packedGroup 6 0x143c5f48b7e991307741a08c7f1912311c1de8c8106ce10bc646c3cd00f21a4a645c2b714f132261928645008e01241f783f5097627ac03f8195079a01942174c8799020ef2642c0ed00b521962b188650891320e1e680b5816a009a640c3ef18ee0fd263fc1dd0a1a02f463ec5b70b4931ee1f88c4700f6016a63acc7518f32e845278c7782522f6263ac99f064a191402383f512de0f344014c7380f6293a0eec1dd180931c63e9873107c21e8a636c791056e1dea610c3ef043e1912607c55d04ed2bd609f8766933f100c41a41dd868e0d045f580bd0b6e133447f851b03ba155a47fc423084a2f7a284c00701e509de4cf8af4843f0fbc62380630c8d05fe3cf83df0f9d05c60b885030a021f920b8c7e70a121fba05ec0bd02e2087c2cf8303060205fc13b884f17d905c60bf8c21181e05c41c3817f093a02f4136830b064a100c5a284a30916064416088430aba23fc1b383eb050a0a740aa82cf059a31565d48b7e82ab05542b88c5491ff12ec0e68c4f074a23fc02f4c0f82fe303c610c44f08ae2a8a607c171070e02f41928403184120660f5814e85c707140df81b284ef31b4607417f817a05fc10f831304ed087e1818301097a2f9c40c827b07ee04bc10f4277868e09dc0bf830305fe0c0405e859f05c631bc2098803057a002420e83a698df2fac40142e390060b8c1e44c6d85a6108c004475d8eea08d43ae4c6b832212f213bc88704ed30a61ef874284ef02f40bf8301060609dc607cc0f07ed1bbe1d3800884ef02f40bf830105fe0d1c13b8303025e2fb45f388190a1e002213bc2d305aa00242118519074d05fe0b882771852100c37784a10b822d141dc80bd0692123c15f82bb052a077c6358bed0322210c0d9855d02fe0a1417c8ba701b21a2a635cb45052a100c5f6819110861574591869298cb1f8c3fd895710011bbe13b8321185202f40b88277057e0af43778403094a31ac5f6861118c931ae40f8885083a25aa2cfc12f0b3d319e2af81f30d253056227855e93cf1f943a38a790eed1bbe13b832102e209dc2018c29168a0ee405e838706160d0424382bb052a078c4f381eb0dde31624f3c26d02aa279c0c88c1493cf2f844f88a2317de190c46c89e68ddf2d1414a81eb04de2b840d1828507d21bbc1e74c6198320f22617c41f17d619cc2d14c29858202f22efc4230a46177a5f5c41f079109be0f5826e84ef05c405e8835089e115c240849b0926088413b484397ce064425b84bd06ce14ca13bc83517d630a45f38c5d04ee0d9c42184bc84ef2f9c13b4c29931a2f84511864910c230bc1ef879497d70e1c0f58bc715fa105c17080029377213415089908443200c20f8bc8817b05c405e844f04422f9c5f5849713752fae4d0870f025e00224ddc1711376088405e844f17ce30a45f5812f0b8e0e9460c842e985305c44dd8221017a113c5f382b50682120424d849318ba318416d812b079e318c5f282d917aa0f546144c61879226cc16c8bd507aa317e61487b898bb0f9c25a83a50a6526ee11080bd089e05c44dd83e70b4212d262bc5750f1d30d6106821503da02825f5c0bd06422f2a0fac1f5136a22e40034b19847229e24d0c00b06d22682459c5bb11650b8e097841d0ad200240e6847a844302f41908b19025e05c405e8457089e0e1c551834117c62ff442682e30442200a171c2db1166229c17181c503652f6e20b8a0d178d2f3e109820d048e02825e3c10f0222084a58cc0bd13770c844dd49d780c6315a4ddc0bd08ae113c5518bca85bf07a45e742d98efe15e43d340d58b6222ca05ec17105b202f409783e71876035440c821f874a002206ac2d902e202f41f38c3b025e03545a2840307720fa462e838706920b7c21782db124e0e945e384bb010a18d40d0821f044630d40c18bdc85bf100c097842318bd03561c38835163a1c3c00440bd98ba0b640b8834106920d1c4eb84050772100c1898c6101aa0b7c4dd84a3017a04ac093805b010a07b45ee40bd817a099c51482e5163126ee201885590aa24e45df42df98d60b7c251848b137607346278367178e093c04483f712de08a24ddc5df0586238c5be8bda85bf0b7c0e68af5000e18441b384a507ee092c4b780d90f6921565f487fe85bf0b0c63340d5968a0ad424e84a113760b7c28882db0256048409380d507ee12b46318a2517d61e043b5871f0f1e190411d885485bf2d1455882df05ca03743da40bd817a0b6a4ddc9bb0a22143c162860b144a306e0f48c1a9377177c63582c315620b7c30582dd13762892635c12b024e016c0f8808498c305c416c89d708060d1c1a082cb059231842918c5e98d3319c2918c6498cf177c632c00715e902f65f38c3b00ba02f42ae83eb0109318e4cf805a98c3177c62fcc4d11c5317616c817106822f2409783e7083a30ec4b583cc98b72d5c1074c5995c21ed262bc06505b531161e7896f07ed0b660b882d9187b100c5fe4bdf9896272a5e3c1f100bd167e03181270c8e0fda16cc171070e191441a8b1d00160fcc5fe83f705b23012110c55f04420f3216cc00b0b3e108c16c858d1297277c4a549d78c8a20d400589a187ee0fce082812701e505c60b8832107e509de299827687e70fcc0b8844f17ce275c4d0812f187e125c18a8bc7187926861f989a102e109de25b8277120d09be14e821282e3) (ReplayFast.packedGroup 6 0x12c18e880299830fbc1f8837b01d2012a65fc027005208bc11a822b0d3d219647f8481087601e40ff848f061632ec34b867b0c66198c09f886497a701e45e98b54997b32dc65dc1f30abd06e605e8341037123fe03c80bd174203c447f8670991f0e841d2847a91ff323c20f805d11fd2f4e1508592975f05ec0e74af58d2e19ec014802700ba198c02f805b001a1a145d789fc8cef2bd43a6459180ba017c02d8c3087f70fec3d041ff80f202f40f581ff0cee0e1c1dc8b45053a164413746778cee122c0ff83bd00f202f404e8bd303d60c7414e804b04fe157c0c884408d7f07ac1498ae08cef07fc58b83bd012a1a5c33b869a83ff01e405e81ff070e20d414e8481092e124c46480f10d7d07fe03c80bd03fe2c6c47e8341196e2fac612417f82fe1fc265cc697004e017402f805b196e22646244bd3889e2cc24d8c05f135f12d442a85328d7f115c0f5849b063e0a74137827f119203a42958bcf03221a5c31986850cce00345e9869e83ff07ac1bd8645053a115c13f88c904de03c42958191183d01e603c89010d7e267c0ff495780ca26ba2efc3ef07ea2a244d889eb085e177c46546bf995e01e42518bdd12ae01e42518901195e096c35f8cb780ba017c02d8c5499133234493416182c208924abc0791202122c24e8325008e0d043228835195e0fbc1fa8957191132d649c8800996732045d086471963018c5ec499390aa17dc4c94caf80f232c42458cae996301e42d689e10b16163441a884d035a113c5514caf80f2240424e834109462fac4e28abf04b6093c35487d50f6e0f6c39946a98aea1aa43a94cad895a157a648c1e904921aea616c7850efe2f6e1e987809203125c03c43fb8ff20fec3e8413187ea2a244da40798262113c22b890117b60d0424d8c911956100c03c8b2f965e0b6203cc409109a100c1c382af10062834616820d04b2028403c83cf083a10841f3800710aa3012616ca0d185932ae3ff8ca98af21e3a5edcc91120204c422b83210936200c5ee838717b5329e056896a920304c44808593063e229a063c225018e08b2652c79d07be1f3264bc7fb0ffe1fd43f6874f17a61df2480c90117f930262bc878c8f1715e43c54bd580fe009a597ca2518112406098849302621204098844f120217de1b385f6920302f4098844f19222f5464b849b0b8224041a08b2f085e157c1e68799194702ac0134ca1831e327e0eb81b2965f04c4648844f07e2157c04189b5008a2cba480c06300c23214299890105ea048c1f84c9d804e00a400245d786ce175a64dc78508361e0264cc1e9048a083264bc13106820c8464b4bd5992204c4190849b063e2d5c16c8a2518122f5264bcc831005325644f822a99270fc41fa84230c8d32460988321044131d64da855e98cb1f3c41c87cc8d1b043434641dd85e20bd4131811c826304c44cf81dd00c62a2432386f386c22f420eecc650262267c0ee86f3068231d418e8bd098f701e40134c75933e19141f78be312ad1bce6328131133e02f43088c91188e0d0437981b9085d3196098899f18420d0463a4c6392de0f32328c6510f9d31662bb877690ab12d40e384bc84ef08d411f871c84bb15e43c3413197fa077413b848f068204c412e895710aa0184210812d0252249c62c855d0ca61ed262ccc5d141f31641de485584ba21540ee8bfd04ee04c412e8c430b82283a607c5790f11283e247841d18aa0d044ab80bd061632341de8405168a0f9c1f4818f097a01742ae80850156283c2b18be90c8623646324b2f80ba2cba4abc835064a1914023804907ea2a244b783cd136210bc2efc4bb00ca065212ecc3917fa04c41a083470bbe2fac401842504ba2d141f38c490897149450f425d86822fac40187b5161a23da0fac00711c6198c4ab800c826307745fe82770262250c1a08349017a0c2c225840507722d141e481f5181e09720facc43177e17043da88070dae07d43218563045e08d406c884912de047c0ef83f705e20d9c0d6896b0306056c3b983d90edd19b613180d882632ff413b8943068e0d0405e8beb0cda101409841f591b2255c0fa425d8286084412e87b492e3160c2ba897083eb15d43c641318bbe16ac2928131095a0fdc6428508826316ac29285df0abe318c0fa805b0102020c0988c69826a1ed20fac96b113e00140fa4c6398c631a2336c943089731ec1de427797fa077405e830b094a0d043798277037306e41764277894a10ec13b844a837310ec308866d084a166c0dc84b703861992225cbd7144a2f543c3873b131e1d4c4b8844b047a0aca379c43b0c220f24442842112d62de425b847b031e1bca648c43b064a19140248abc991f16ac63f83ee9917050c1064a0f845e283c0ed82f69913232c4f5421f843e2e8463b83bc98ff0e7c3234213834a084a0eec88703b9316604787b483bb0c2c63f8c89070e20d41dc84a1191e07746478b57190a016c0f6808515c2182e05987b483bb0e1c5ab8487106a2d140f184a103ba02f4305854505ea0bc412c868a8c170e1c5ab8835168a0ee4648836707ce182c25b855d17923162305cb57031e068c0038b7f0dbe182c10a82df0d2e18cc1178c8b0d3d324650f84bb141218d46164c8999122a24250864518fe0c2c1de8c8f012a016a647ca250f1e1e1c39d898f0ea6219611e8864991331fc0ee8c890a22))) (q (q (ReplayFast.packedGroup 6 0x3fc1c380bd0dde213420482b306820d1c18a827108261eac18a85f517921c82377c5d9003a03fc1c380bd0dde012c074811111060a040f983f7183e0da41b381930d261c823d5c3a707d60952390c05b18662a42377c5d901fe0e1c4c1463d8e7a055c3b645d98dde00742ec80bd138d17662ec831300f1176600e80ff0e42100c5a280bd0c7a095418985d88c7b2d1431e8191106d1c8624e86ee84eb09bc0f581a304e91bbe07f8403168a00741c380bd06820c4c03c86ef0e420952377c403168a1bbc2ae8ad30e4303c465c46ef968a064463583eb038118f62018b4504e2157456985d981e232da138cc6b03220fac1b38ad304e20a0a2cac18d0ddd09ce0158027079d09561fb8ad303e6307a0dcc191029e06e20ecc403168a12f41f58cc915a506e60f18b4d036500760dc80ff07d20f9c1c380bd03b2007420f841d084209541a0849709160f3458e896b135e09cc33e8bfc84e71654139884c8b2b105c0858111110606ec31e4255803a107c07f83e9017a2d14189807915a607cc36741c1969a0a0a00ec1b901fe0e1c12a801d109a100c2d6858d054232bc0058303129628c41eb401d84aa02f40dc81d901fe0e1c00e8417008a042c08881c0803b06e424581d904aa165407f8b45037202f41f4801d062632ba00ec26d15a607ac0f781f30626128c51b869f003a1764319800d0d22198c304866684ab06e412a867d8b76248a12ac1d9037203fc1c3859512ae095458e848b18ba2fb212ac0ff168a0c4c12a463d85ea1594177425581fe0fa405e82548b2b125c0dc425580f22b4c0f9892683b312740dcc1b904aa107c0ec879517c20f7c5e085338aee1f3a18cc1c70a6509ce150886e837306e418180ff07ce215439082559006076618981b981fe02f403c81b9133e100c60a81f30c7906e61c381b9064a30540f98be3196d06e61f48b4515a607cc12a40ff8372002c180830303b203fc1f741d98b260fd4544855f04e61a0207fc59503720c0418181f503b2002c05e83190cfa324c21289eb0d02011407f81c1894616d417a81c10b491c8620e8421001119ee1d28530863306e418083f501d22a240ec80bd0cfa108c2da80090c7e128c18c814f0cf519f60dc8301060607d45f6467b86220aca31fc1eb0526096c2fcc27f03760bc218cc45706320ace5a682b30095165624e81d983720c040ec83ee83ff1db449e872083b307642ca81b883b306e40ec8301060607d460241d983b206e4181830107ea07fc2c941d9837207642cac41f07a107762ca8b5883b306e418083f5151207640ee4275853a09fa0eec30303fe03a413a83130f56002405e81dd0bef0c4402541dd83ba06341598595903209fa0eec1df0b82077213ac45706360c6402582750aaf0a54159c18d193d07660dc830115120fd415981d88a67070c23d42b381d20acc1888b4c856702f415981eb04fe0c44025818d001210741e8c31310050ace25082b286f706345d781b285670c540a783110626012c5ac818d04eb1eac00441ff84e6157a0ecc1b906020fd454480e9017a07640f5831100960a7413f818d034207fc00441d983720c041fa8a89062a03a41a383110942012c5a6814f04ea00240c681d9036509d61d28ab083ff0e5c1d2855683eb2a242fb8855001106e603c81b9188207d403c884f00f206e40ff42038b66274a0ffca5116362bfc34241b980f202f40dc81ff10b60fbc5e98873196e32b42d541ff837207d403c81ff05460a842c5804b0b5a0dec5ff41ff80f209d40dc828903ea07fc18582b3083e0f44006867b0d22125c61286630996111431385f909460ef43198087027e080a159c079197a02f403c81f5073a26f424582710abd06e60fa8079017a164c0dc885b16aa017402f81910c7e2bbc62741b984ea02f403c81f503fe14cc0dc83d10cce003433d8691092e16541fa82b30aba09fc2578af08b2b198c2ec801d04da0fb414088eb09462bcc30486328a6702f403c8ccb19790ace4e084bc84eb12740fac8ff10ca01e40ff80bd06160acc405867d0682165459689bd16360fd454486970cf6017402f8275197e158c25d86430a6623642cd858b03e92cb6663837b1696151c1e88cb88b2b0d0405e807911fe0acc2ca89bd0b262c6c65c459590ca19f41a0807911fe0acc2fb8b2d163626bc25a859b0b2a32e2596c341017a01e415983ed0b260a040f98cb88cfb128459680bd00f223fc159880b03fe0a2463e855d137a2c6c34b867b0052009c3198663045a04fc33e869e937b15741f689bc98fb331c1bd8b4b1912143463e84b69913331c1f68cc9050e31f60c8829700952cb64058341056623fc03c80bd0b262cb42868c7c965b32f41f6864505020ef40f98c888a8f331c1f685f704e20a1c0c881930096043465b8547187d09c60f9827100ba2cb2666c9af19970fb46648280997b2c6c65b480b91fe32f4540844f056601e4190880a999307cc65b4987930e012a663c3f504ea12f265ec44f056601e4190831f1696202e5f18cbc8a8f04b404243d1884a07cc0788017187d0ace47f807903fe02f4185885b07de0fc45aa8bd306ce03bc0c883d10a8e128414a827f146e1a5c02e8cbf056607d22a3c3d111fe01e45aa819110ca02f4252829504fe18fc40c854703650f4603c885b00561a5c01383d110153316418821c9987) (ReplayFast.packedGroup 6 0xfc0dc84d309ae1c1c3f08b450aea067c3c341b9803a02f401f8af3133e0f4451281b90f0d11b65a28b5487a300fc05e8af3003a20343944375887e0da4480403f933e2bcc01f840309a61bca01fc99f15e6135401f84d70e0e02745128b450982067c3a987170e75067e074829708da210a04ecb45013a0ef201fc0bd133e2bcc00e803f033e28940dc8788833f1f3400e880d01fb0f94395403f933e2bcc00e84d517d215e42b8868f0e221d341e887670cee08f438b85630c86236446d8449033e08040fe837501fa00fa1e8c80d07a228da0dcc4d503720eea26ac4d506c20ed418e840107192c761f286d896330f9438f41b983722d12588c41907922ee257cc007163d29e61c78466946f2bd451b82b514f21dea57bc3df15892bd614e81eb14630a0413f80e914612bce44386ee958b15e45624af18ee6290c39346b3887e1aca548c6ed07be1be21bbc377088928de5ab81e905762c4413f8a318322012a516c023004211aa4f5c84d16a925d6185897503b9279e0d1814c933f221c5f646f3803a0eea249c13f16411156196802a85472df4113426b80922bda05ec2a304d6114c22a843709b202f423084930de6308a22ac49b054609ac4cf8455110e325a4cfc2a3133e126c611499f854609ac44380bd116e03a4330849b192d124e4cf89ea854709ac22982a3092610dc26c846113ce1bcc3c78a2d1449279e229826b0926136421b84610546279c379c145157a213437949e788a609ac24984d9086e118415189e7145b0aa44f5c149109a2a024f3c4d9086e1aac25e836117a2100c597499f835a136421b89df06c22af222ac1e904860aa4106845510e30524426859289273014151c26b017a22dc276845501d20a8c4c8849315fa0b844384493893609ac05e88b701d2124c26c8bc50cc205c4511864910c215dc3a3877712d21f92135c26b133e32d24e9c3f7020a27324e3c0a9004d2706401880d0f6926ee614873c933f09ac5f448fd846a1dca436c755046a1db241ec43713651d7e11e82410e351d1641e820088a7114c0ee444d8e8a1d7c436878884d702f4226845517da136c4e688fd131a09aa4c1c405100523f607481eb053a2f1c41d828484d702f45f689cd09ba136c249849b188603a41358843969a0fd425583690382175c15a81d884d7044420285c10dde2f9415a826b110606ec0f346ef8ae22fea34fc7670ccf08d43bd4547852a069c13f454587160fba236c1ef170109ae17882f5026e09aa180cb4507e109c661f885a82cf108c4ce40ff84f20d8c1fb40bd803a151c05e843708c2059c07f8301129609c44268a810546012c1b08b1b136109c621b81ad108609c45404301886e12542a286ab096d03fe4dd858a817b126c07f80bd08721a5407884930a8e198464b40ff817a1ffc2a3801d08c204ec0b3876901fe0514426898d0b2611b43be40ff817a151c00e846102ce124c3558c9703de086c42681ad057609fa05ecbe1093603fc22884390aba124c2a3821b109a0a844c880bd028e240c07882e115a502f60b880bd056a0aec39c857713cd02f62ae8301017903fe2a3801d08c21a7c3338547003a11840b3849308261aac10d884d035a175c07f86968ccf151c00e84610cce1a7e0a2869e8ccf151c00e84930ccd1a7e426821a8ccf11840b386ab02e2104c0a581ad0bae03fc3338633160a263434f40ff8d56052c0d685d7101603fc15f82bd0011175e0f98b2282cf23f40a4884c81ff052c0d681a90d5609fc07f81ef01de059a2a3c01d09262fb421b898312961a5437785d70a8e2f9c0978b7e93072fb421b84931306175c2a38be7025e2ea22a3c5d7135e0da41f383610a8e33324c1cbed092600742b8843712961a44377c1f301e2219442d83f710862f9c1b0836700961bbc003494b86d20c2425a83a3135d24f63e783d90f612406196830891ff0fc41f780e906ba012a437c7f313021fe205ec0bd16812196078885b15a60a041fb8b4502220df420b40bd8872157405e8667005218cc1168b05145920765a283ba82cf059c0e780089017207402f40ff8d5603fc0a547ab84b22d72377c12b0ddd1c860038a908ddf043c04246019106105a2ecc51115f116561b3850f09690f46120873286f72b4c5a2432586c60022180c0f1050109d6024898284ab232414281c5032d076634f86670d2e2c6431940ff835a0a0a05ec439004d01e612d86ba803b077424580bd03ba00740ec82ed0b5631fc293846f143a03fc12a80790c020f4212ac3870bea0f241fb80ef18a5088600480ef07ed076607f81d9080600745e541d9803a08840ec80790626250a0ecc0ff003a02f41928b4504ea0c041f58ad304aa15740ec4275864a077400e80ff070e088405e8b45077209d418583f701e20dec2ca855d060610ec57a459598d62fb21bdc48703b90c9611086ee83b306440ec422189020776390867d0bb20d0463785d90442191407f801d0e4210241a081dd188a200a0eec5d90442191407f8387064a007439083f7109a0d1c58e8341017a0a8463580ef03ba129420983a7001207541bd41dd8bb2088432280ff070e0c9400e872107ee03bc42682a1068e0d0405e84a10b1a15142ca81dc8e43176411086ef803a250a110c221062a2402227c9df179d088624b844f0bb20882227c4970926115c22785d9003a)) (q (ReplayFast.packedGroup 6 0x2f441b08c80806f006463880118022006407e40118dde024400c85cf00220e341de83bb150a2e82008c6ef012200642ef85cf098220a407d82ab075e00442b188f904ee0e341dd83130682320a008c5030c8619241c788d9134621840088447088a2a7c29c83ad11e205041d5803705fa183c309801307a60c3a1d7c03f003224021c7c5030c86192446c89a310c200442238445153e14e4478814106e20e3c1d745df803200742ef83bb0719177e00c86ef0b9f100c1c6c9ef07c60f7c393407f87e20f2c03f86808687253c1db839909690aae53d875a80af06442eb401980ae00645e2419d909a16140ef82f08213070c0b440198dde015c00c8109105204dc05e803f094a098c01680dd0132200a084c6ef0b9e086c6544019817a00fc25286ef04c600b400c80bd007e015c25286ef04c600b400e819d06ea101c42688a7133e32a202bc0bd007e12943778057021215dc3f241098f5e098c01681090033137c4148409026e037406d809902020062084c7cd04c600b4084819d8b260a6445382ad06c20fd4640896f01b104262018bba80af02f401f84a50dde042402b82ab04c600b4299819d07be19741dd831d12ea13d430f81df035e220454d818285571bbc02b801d0a6606741dd80c0833b100c060c3df0cb9015e05e803f0dde015c14c88a705560ab401c840706c200741c683430bbe318c1fa4057817a00fc25286ef04c600b402b80c109be20a409b80dd01b602640808803003322ec1db83f507e2191400c40c180ae164c37740578dde100c203884d0812138400e8803021202f401f84a5005a02441ba80570ac603044b1886c8183098c01680c107be1a6c3ad80ab046a036c0ce8af1026a2c7a02bc6430c92236443088f100ae0c9c4a783b7072e0fdc62282eb81e2017a084c03f017a129437782eb02121e842018b0d07760c4c33842eb84c62bac14c88a70072101c1b0858b19020bac4244aeb8fa2098c0168aeb0b2620a409b80dd01320b7a575c40305bd2b06203858a80af140c4ba805694e720a42c9468f8fa20b7e1ef87a083031e141ef877e81231bbc05e803f094a02440c08a73178a0aa42c984e11052137c3478ca88303024401f86ef017a12944fd8bc481231bbc05e803f094a0aa4048809d14e6164c4f188f904ae0604481820d042a07b409880a1183e0eea0c0c18105bd02761548257005a02742c989e316ee2d74560820d042a07b4098809b15d6051a5aec14316ba012a5bbc9e3005a095c58b82df158208340988a0d15d7253c322830506990b7e0a1804b070a0e241bf834d07ea0fbc19688cb0d9d027612b82a9080e21340a181df165e0b7c0b481c903860bc42c281b281231bbc15480bd007e12944fd8a730b2620a4270809d100627ec5398257012224743698a0d09aa0cb42108aea81230aa42c984df10521384347809119020da40a3468f81d220ec3474a7384ae0aa4201884d0812050c61a49fb84ae0aa40168a730b2620a404b89fa94e729cc1548407109a16140a181df165e328416f816896bb0e244e04b1187ca1cb2539ca7314c91bbe62186ef0fae2c445f941c583e603c42eb8281038a064415f8b4504e12d061ba869501e20f4445d82bf057a2dfa588c6ef017a00fc2528b11168230dc4f98a4301621074210870b16fd2d0637780bd18861f8c40087d707be1e9c32188d912ea15d43c98bed168227ca5acc6af08d92d064ee83750d29277607881f313b92c463eb8c4307be1e9c52ccbf30d7e27ca4f8cb3916891bbe05e86ef0ae21f82377cc430dde15c45de81dc8f5f1f341ec87ae8ddf310c4f880bd007e129462186ef0ae21d9c52c8563046a1dec52180b1083a108438588e294b300fc62186ef159229642b887eb0a06190c32088d90cb625d42cc8bb317d20ad41ba83d1196d296620c8a430ae21fac3b3877b046a158c324886111e20c9c5884963948602c44b18123163d1bbe37789f10d7f203435f8313141903f607e87cc93e315c452c49018fa20f9439746bf901a2c5c5cd8ae082a305440c144d787be1e6a084c3df0fa1041e0838109041d13565018a0c83bb15c43db403f910e128401f87ff09aa1e4c3eb8a2503ba2f0a26ac0bd007e1d3c26b87e30fda1ffc5ae86bf0ed227c411e871709aa158c2608b4d0c920074430890113e610742108b4089af221c250803f0fae2d7426b87930ffe28940eec1dd0bb32c5c5f941dd807e28945a287d70ffe0f9439a880d0136096459c81dc89af00fc05e8b7709ae2d642ec44d796ee00fc05e8b810f4e2d1426b85d9894227c226bc29509ae06442ec85d70d292e0601f8c0096ef00fc3ff8b5d0d7f1afc5fa4b5d807e2f0a5acc85b164a1a525a0cb7f0d2a064c2eb419f81d20fd41ce819f05012cd60e28280934f063413f4937880624dc59a858b119a269c0818b9e958700245614b2f84ae050c0c14b2d98f20eea591c95b197524061b4890101d210141fa4b1f8e163062579c1ef057628de5a68a30807f128401f49dd811e2e424cfc1910bae1a5a4ccc43f16ed240621f8369061225344894865887e0da4357484386c2043c025472b83e621944cc80068bb310fc1b485950bb20882347c1eb13ba012a01fc887007d0f4607881f310ca22ec14384210326001a0dcc1f310c900fe01f8c0c833f0af415f8720807f02f44cf8af309aa) (ReplayFast.packedGroup 6 0x23e43e986c700fe1aa42538bfc8d5301fc25186a891f31f4c393807e8fbb30243fd47d38fba1f4a465c1c902d121a63fc8503100121461c584fa8fa72f74102c07f092e01fc03982048cd300ac02f8668840b1f4c1028bfc840f05c427f87f4840b1b1c102801d063a0c4c27d81b1035e25fc65b42058d8e20341df809507762d1465b843f125e26841b4894b040a081c1fb81ab023a0bba41dc10513691f4e03f84970fa5201e63d86ba8fa701fc25187d28fbb128c03f47d38fa601fc1e4832d09aa0f2c63d80788fa71f4c1e244a78b6a169c2d18523094d0f161e287d484bb001c12e47d987a61e123e9c57100fe01cc56b47278b6a247a363c49d00fd092612481e91922157c585843f18f51a3620189ac8bbf13b4560457b90d21c821c8c3ab01390dde118876481030fbc1c883f680ff01fc0408376838b16c44f081c486ef1fc406ec57b0f1d020600883770101035630986c6817b0b241658720810330e403fc08100fe0354008407f80821a3403f83ab01ba0fc41f7839f017a311c40140dd8d1a01fc04080110806101c204880301ba177a05ec3cb12de011c1e4832d06d901fe020868d010200443938c210776200c1f883cb017a25bc03f89e30b251c9e040801108061c9c2c281c48e4f020400885b112451bce16b85aa817b02f44ff46ef80c6002c1b180f307ed1a36040837700211a06059896a8ce329fc3b9466386ea09ca1bbc5b112f10dce1b983768b2b050c64c43af87460e7c184805e8757018c030852e81bb0e8c589409f86fa0fc2040cbfd010203741d580110a4a148c229880306ea0f2c4cd896a810303741d580110a4a148c21b845301022efc00880dd08a60eac2918525189a027c21b855f00b601f41df409f875e137452b81a3106d02061ba83cb0abe0efc3618a0d12d602bc040809e875f0da459289d313310eae1d58595075e200a2cac01107560fcc40144518aba114410643f386622faa1d7c59500210eae1f980dd0022114c2d583af05960b242028401075607622cac9ff0b2a0f2a1f9c01101ba114c0318141080a0fcc2d5454586ce1aba1f9cbfd075727341d54195858e16aa06ec01101ba169c2d18195039a0fcc1658c4a87e7148c1cf83f707de232c1f94195839a02f41e58673162625aa06dc1210256036a06ecbfd032a037400885450a4a0e34401865d972a0f2a322c00715d2198a31ec25718b5151602081950a89184e1b088508a8b129400885ab05920b2c2a2860f92d60f2a06ec0dd17f9177e1e58beb12de0cb44a345a9859216aa253c2c90596238a06ec011008212940ca85a90a8a03720d2c1df05dd03762d485ab0a4a312c06e8b07094e1bca06ec5ab0a4a312c5a2840103be0edc47c8263005a04d406e82ef077206c40d2834d106e0cfa2e7c3d90f01151616582c705c20b942a245a987962f241ba859513fe14944b580b304e5165616480bd12d50d260168952832b06541a28802832b01040ca84f1003a018c2528011069216542d5839f07de0fdc2028c748b2b018c16382e105ca0d142a2c9a511f10d26032806312b60d242d5839f07de0fdc20280f28693256c1d783f307ee0c942204195808200441b38349032a15142ca84fa832b01041a483670022148c03284bb032a165613a882686930d9c008852300ca018c252882707ee2d145ec81df0b560b1c17081690b2a06bc0c18349077d165600e83be8a9716bc49b45498a360b242d4450785aa135e0dc805a899b0df41fb41ff8f3a18f40ff43af87e20f040938bd8875710dc5f384b70c6a11821c7c84d09d62b9a1bdc1f303e90bf61b38b58833f0b2c164819e8083010400885b705fa010400882cb05921c842db8166861f1c1c2ca42fd899a272c17bc51b0b49067e0b387208083010400885b70389010600885b7126e067c5df8573008200442db819f12790976004866283eb0fa41bd41d98a1200244a341c590062fac20f896d0795067e20f84cd185e02f620f89ce8083004428680410a92152c38388950022027405e819f0846260c62582c910061a341de41b584c60bda0cfc0bd100610141f880e3188d05061f88bd9078103f61ec8b7081f710fc1b481f48083128400880fd0a1a16dc04e8141133201040b385a5056a0b2407d41418a1a16dc04e8ab1076601042d282b50592002407d40fd912a004207dc00703b102f620f85a2813b0b2c21285a881230b5401fc009000e1a8a01bc27301560f2a008c03f002202f43ff86ef0fae00dc55b87a7080602443b4809d077a0eec185838919662fe427a81ef0576151a04ec0110dde1f5c55b87a708061bca048c6ef002202f401f84a50fae00dc3ff809d17e500de00887d70ffe1bbc01b882908120f7c3d38aa517e5015e43089a30a0e11a40da853a806f1bbc00e809100222f0a00cc19100ae20dc34a4011817a00445f78011017a1f7c3948011017a00fc25286ef0fbe1f2c3ec87dd0a0600b400c803701f620a409b80fd0cbe233c2b1880712be1d7207ec82909c2137c07e85990af20ad43c380e91076070207ec41913d6097207dc0bd0dde00443ef87cb006e00741ef83bb0f3500de20184d680331bbc05e803f13f61292008c011178a004400c87310dde1f4c01b882909c200e41f087a3195210245aa80e9038a067c1fa83690bc100de377801d006e024620183c10436))))) (q (q (q (ReplayFast.packedGroup 6 0x177623b889f08e517561cf839b08e5162623a83a308ed0ebe1cf83f701e214b41d74269894609a4455456f887201722adc4f700b914b621c805e89ef07cc47d44e590b6063447f805c89b71e4c2b8879089af10dc0c889cd0979117e098845b06fe012a098c45f035e116a05cca070ef9028626b803f80c2018c52b403b807e028420f8aef007502860988bed017204c42dd80a110ba301c6114131807e02e401d8421083a1064529861d09ca1b1c47a81311272136a272c6c710c5136e3f588010e9a1dec4348c6d12cd127e3b485710ecd04c662a82c30a5a32dc497843f06d2252c2dc813107c3011c02284fa817302e41f08bec87a30b9c26743758d0e1b1438285dc833b19fc35e86fd0bb905561c584f68173187401f83e1074e0f4424f8421033a09b436780b9125e0dd455481eb061605521e8c3c907960cc4196827318f60f4415e872a893f108420e83d1057a001a1f0c3a7033a00fc2dd8a53116607fc5148b23057e02e21d3c26511e9094e0b481888443018c03080ef00b608840cb837d0381067615d819d03fe07bc127803f147e14b40cf892f0f021d5c1f087350aee1cb20ffc5bb0b1221da0cec03f049e230405b82bb0a5a26440f78a3f04a607fc4498c9d06c60cdc1fb83ef01d2067420b8383070e0e2c1d386b3082616fc0f2849f0ab513460ad8188899f2cd414240b98d2602e4267425384a607fc114449186a60d441c083b687230fdc4ca83f084f70d4418188de8453108460c41ff83de0b3449d419f804e00a4114417d94c231aa01fc19f007e05f42da82c10b4e09ec2ef84230f6e15cc4cc417d807e1ee40ee8a530aee1ec2048c5730f6100fe4f7819f007e2114149825b03fe16d416086050c7e0bc40be8b68807f02440cf826d007e07fc2da82c10b4e0e442d28423113e2a8413d849107a61f343ad86b90df21f2c3e887d50ee618242b78742892309b43ce86ed0d5a05643aa879b0f421e9439e86090ed909ee16085b5053221dc203820596be16220ffc03f040a00fc1e98794807f02440cf8a5303fe16d413d80170bbe00fa0ffca5313250246048825b03fe16fc52e41ff812201cc459819f012221140a48bed03d6136c3d583d682cf0d9c1fa4091833e07fc2df8491012226d40b3449183fe22cc0cf84910f2a0f4c3e785730fa9124624884370fb2134422e85e70d56139418a8b4d0bae1a6c1e986a283ff067c2ea887d0b6a0b041c888b10b4e1694211889f15422ac43b6879d0eaa1e843cf873d0462300c55486310bfe07fa558c19f07a620aa550c24f00dd21f64598bed0bab067c43e85b50582005c2ef85d5007d21f6459875715ae15c443e49ad84ca218a43ec8b31359059e0b385df10f92a6e0b88598952b02340538084807f2b0c1e9803e93271e041e9875692970da44c9894b10aa31744a144e589ca27a24d8c047008a13da14ec29d009603a412a469596361a5226dc43709b60d8442a89af132631741ab83f701e226c253dc1eb053a2bf41078149012e012a530c3eb050528f65698196932307bc11247d989221f622efc42505aa169a101c9910bbe2d2a048c2030b66059c048803f084a169a2b7c56f07ad005e51e81f301e2005a283c061084a295c28340558946015252bc369044128f6292819300ba10fc506c369097d09ee21185d506ce148c41283f704ea214413d84ba81230b4c04845b984ea21421c7c5b9071e2b8a503c5710ef51d5e50387a685ef15d42bc8800833f1d5c40140bd8b6e067c0b389cb017a0bda0cfc5b7033e169a4fdc94f08991f6621b8a948eaf1f643ab8c2d014215d41e247578eae27ec3aa483d907a09224fdc3d30eb51f663ec880293331ec448a8b7090fb0f4c56147d9933227ec62f8a0d0fb227ec1eb81f710fa2892506c2d913f72afc1eb4915859224524f7c3d713a7099c55049cf95860f4c5b849b5859216cc17b487d805a128c50d842f025a048c43e49ad87a61f524d2c4ff0f3d26861c283b6933f077c0a28606933300ec401466d805a19b2227c1e9089d24662018b2c8b13162442742a7854e2462103c535040d087e10f83ba8e5703c4395419d8b760672334c0250cd117e615e85f884ab07ac12a45898b122d824c1c049167d21ee213887a9233011448c497983d62b32322c0090c8918fe15e863e92db0ee46594931926228f24b1c4051549254e0ef8b2e840f119410348f993422c92463c38b167515262db85488da7090c369436580ca0d92461c59717d11dae0d88aec8c0f098c463403b807616ec080444d87360d4a01dc8f900fe181c117824f04b60994461844d0ace0f2c1e485bf01460c9c3ee8c23144a140c3b5873b02ae00ea4a3c18b030e076c0b4493784b615b2491c25b10c5247e1c3845a91f30f1449c88c380fe1f4a3bfca250e3e1dfc1f087848fa716d42b347818faa15c43eb46c784b609945ee460780fe15b2102c5330fad04062b3807f840a01fc20183bd07e20eec080801d105232ca03fc07f092e01fc25186c70c0e081403f85ad0b4e20bc4618a6112f224441cf839907de15ac133802f069a1bbc41a46a9880e21344ef81af0b19181e102807f14a630120cec84d0812101c129867d114e077c0ce82f9058a04e2253c2d9144a1f643c040a18cfa16ec12d8a61055217a44268607035e2ce4106807d0141081603f8497040a) (q (ReplayFast.packedGroup 6 0x286233dc64910c228143f5886f064e1bec02e436386c619a2332c5a107d210045a2821f06420b040e081f50346069c2ae84608b43202410fc00d043e1fc42d0866514a20c4c006821f0fe2037458d86968ccb003410f85e78fe20eec2d0c40306f715cc3fe421f884a108c20f867b043e071c2cd85a10bce0dec5fe83e9080207022f3c41f001a283c332437b8806162c2c78635036213d216bc2d716da306a10fc21f0806108c21285e70016001c1bd8bfc8bcf107c2f3836311ed179e10f840317fa0b4c2f3467f865e0c22238c34b069a00b4252421f843e1094211841f08e219ee1b18c4888e311c459186658be20172238c2d3084611c4468836d0cc911c6189832f087a11ec18481c308e1199658d805c8c6b0c7455642138a0e1c820ffc06506ce07fc02f84bb1412025431a82128c8b2c9464283f08c6703b41fb46178b622722301c2c10b6e169a300c1ef13b61bfa2fac5b10d1917563f087670e2e1d3222fc51d05da10ec5a285450bea0b2c33241b3886a1754323845b1362117a0bcc1df05de05e40d945f5859228721bdc2d306f601722f3cb4508020fa40c681c089cb10d422d81310abe231c47f81f309c916e609a89b68b230f5c2c88313004a00ac24845918776100433483b7065e0d2a2adcba10775155e040836d0722011c4b7426f83d609bc14d81a305091336289884a88f32b64248447587760efc20085c7011e10fc33440bb817608b2229c55d06110d8e211842500110bf61ed87b285d70f6c3d842618846148c1b382fd07ee10fc175425d800e00240124101811e0efa052cb17013609844f88261101a00742b6408396e20f6c561407d93f22ab2006c5b5001a01f421188e680fb16d40068a6d071e2afc3358ac3000e00240158082801b16d4006842315de0402006c00d00fa0e3c2da8007122a28ec4ad408398c20f6c5b8407d8b6a0e3c006855f010602940f989e100fa27542b383bf08a613c400e40a5922a001c21188b8801b0e3c006842300be0d8c577898a801b27541c78abf0b6a11e400689c9122a002436f88e3014a11d431940a594b62afc33580090d261a9c052823702ae08742fe88d90fa6125c12e864500e625cc53b4479871e16d439382c7049e107c2d2892d19290036006847584ca2712006c9d5071e2afc2da800d00ba2afc18980731711003657c80090cd61b7c2978a5b001a1a1460185a502ae08dc31882b514550f46163824f16510e3e2da842515690d662908adc85bb0da44c542718a4212fa0ffc3f707de0414377419f802a067c2128aee833f005401d85b505822bbc5a78c2a81ff0b4c50e40a187060eda00ac03b002a03fc21e843b014203bc097838e814300ec47080a0819710d419a827b079a15b4065802e814300ec07f843b087a157405082bb049e05840cf80f106b1028601d848b007603fc21d843d0aba0054050841d03fe00ac5ba80f10ace0f442b640a1807603fc21d843d0aba00542178957124e0e841d280f104e211e41ac816304ca22d430182dd04ea02820ffc4750ad207fc23c447588ea2d1c23c805d038613da23ac67b038e156a1c7c06100b607cc1ac40ff802a0e3c01d842101fd0e3e01d80150916105c2ee838f085d11c61f6835d0381105e1d083a508e50e3e19d8c6686b328f414341978386071c23a40a1832e175a00ac03b002a0e3c050843b0b7203c442d83d707ee09d40328359082d0f5e07884cd10b50ce62388554814300ec00a84850b2214542ea847307ee0ce417540158076005403280a1087a10ec02f80f110b60fdc1be83d704ea105e20b81970222175a1ebc015014200ec21e805f01e20fdc42d837d087601945a585d70c2e213a07fca9d07ad028605080151976157c07f805e802b00ec00a85910876155c35e80f1099b13342fa4591814200ec15f848d0a63122c01d448d8bba15a43398474802b00ec245803b002a10d421d843d0d7a101c41a867e802b028400a803a83ff07342984015997607fc2af898d04f20fdc5298591060a00540e681c908f507fe272855f091a09e420483f70bce0c1436740a183fe0e3c0dc803b090a16e4050806300ca145436d45b9887a2bfc37340a1871e06e401d848501421394246827504420cbc2ee44e5805200ac23b448d87de0fc407785dd060a00aa050c1b90142142c38386cb01d222a20ffc03b03fe06e42ab848d09ca16e439586008d8b0ccc59946018aae00ec2c889430672206a2dcc06504ea11fc2dc815508b60e1c0cb86008b73147c51c83390d95155e01d843d086a1b12272c4e5007607fc0dc859109160cbc36744e5891a00ec0ff84e50b72122c05044e583fe11fc05089cd01d2220c25583f683ff07fc2dd88b4891b00ec42d86bd091a1b1c1928590891b216c01d83ef07e203bc3ec8c310b2213943ca88ff060a0a54367848d04fe11fc40c84f10aad1f6642d803b164a00a401586cb00ba313c23b47958b7621da395c61102fa16e2192c06500c60c941f746c790b62c9402f46c59286254436240a183720284337800900561b1a367c47708e6072c298448d891a057423b46c7970a1b2a362c02b16651af601d843b087a216c1f78c4100561a6e4a78b32802b14c400a468794c61f5a33fc3b70bea00ac012834e82fb101c5a5884d081220a40c8817c8c7f157c4f5887309c2164a2f3c8291311) (ReplayFast.packedGroup 6 0xb2443540fd80fe0a6c07e806500fe02045f583cb065a155a07ec2d300c2019403f800d100627fc2d3889f038e180441582d3001a03f440189ff09fa0f7c3b68159160a1cf207ec07f001a03fc65240ed8fd615cc3f240e7929e2e4a03fc00d083e108c212807f1815034623f84350bb901fe006807f013b00ec2da8a6c81030034401407f801a2f8a00bc7cf0f961d6c4448742801b005c04e850d001a010403f8405168a1c1c2db80d080ff0274413800d00fe0204322872115762c94561896b0056226407e40d183c6154a067c2f5019e0bc204ec081001a005c020854b013a0c8418e85490b6e034407383ef07ee10145a281e3124214242cf85a681cf16dc63f8647076624842a881e309f10276040800d002e010403f80e70b6e027428c83bb080a100455a81d8813b005c2db809d028210145a2840103c624840ec40e7810203463018016818f0b542d54041890e0102059c1c304fd02062128423083e00345ef807f802e146c2db8a68803b1b8430a86dc802f031c00680d106420c7403f801d020207b404a8617002e020405980e701da2a54305808481cf001c55d852303fe2d12059c0c7003a0a6a040c0b309f5007603f80d1063a0c84063841f0846109400e81ed012a001c29282d701022c344fb808507da039c0258a1f016706c40d7897e81032d141f3826f143d01fe0c78101018e01fc1a283cb01660a6c003407f831e0404063827700fe06545478523095a18cc003407f801a03440c7826106160c8415980c70202005c61c807f0102148c23c8145005a1ed20a2ca230c8623640a2408184ee0acc006818f02021ed40638017011e16ac2d182cb05c20b9400380d706ce020213bc0c70a4a063c2d44017802e09da130c0c708be0bb421d851d104e282c13042b3831e04042018c7307e109862b4848d068211ea0c7c41f001a1ed400680d1064209840638423020210940038525002e107c18e830b12c62c3402583e907ce171c0c7844b0aba13040d586531872028c05482c9039e054c15982dd0dae15d433342dd8ac6190c32088d91062111410e87748567173c3c24261801a107c0808403141d0406063801d0202098416e410181a20c4c02d8100828b0514224898f0aea19da080c01d01a20c4c13980d1001a00740808313018e0c1c03f82b2860f005c628410186260404063401d81a200340638313003a0c1c20f88f718710c1e20f801711ee272a00ec00d083e03443da80c706260404211841f12c620a400e82b3804a11e2080c43b0a3a1b2a068c0d1101e0402137c76b1679040613780c70cc6034400689c081a309bc15980d102020d1434083ca8203003406881010f6909de1308507000d03460688b88828b1e1c2ba87e081a309bc1dd82b3018e117c2018401168a00341df814505ba0edc068894104ed0b7603183671315034603f83b7162a0d2c062802d01a20c9c19f830706d223e40b286af045613f461c8a230c9226e43d74145818e098428381448567031c14dc5250b5109de03f83bf06960d5404780c505ba0f2c19f426f877609bc006841f0f6909be20080c7077e023c1b1852508e906e613b87510e35031e0dc80c717f906e60dc80c7043f25b452741b9818e30f41dd41a18756049c2d540f384c618a206ec04706ba016c07940c7818e037400681a10fe206e41bd800d08060fbc58b83f90c8d06e600685e70343031c06e81a106260c740dc8b45077209bc078827311ed06e618e831307de0db41cf895c8343031c0f583bb168a0a6c09881a1001a037440681b9068a27020dccbab158504c616989a6818f037400680c706420eec20181b902620dec3f841b9843e0c840ca81ef05a2157c1d7852f037215ba098c0dd018e0c841df8131056603c404783f7129e0e6c1a5834d093600ba0a2c0090cd104c606e83d7018e0c841dd8145043e10045a2895d0cd213f4297891108720634098849b0382288c1f586490df62184193857308ce1f92159c3210a5a202a0a2c21f08062d1419087f30ff21fac27f81450e9a2c143bd81ef05a2157c0dc84390d2105160a2849b0262118c21c876b034e175c348421f8642120427240c781ba003406387f10bea0dea0d0c2d501de2b4a063c21f080613c406e800d018e0c4c00e81a118220d2423882b307f30d143da434981ba087c20180c709e200740d083b906260c2c26283f908e20d241a28591005a19b45d389fb07ed1646511864311b211142b987da88e301941eb805c87f31fcc3fc87e10ece2fdc3bd41a192ba149c2c840c7818e06845918b8883430374006881f0f69031e10f80dd077e0684063800d01ba0d244ae83a3073211c21a4c0dd056714bc4ae40c781ba087c0d0808f05a60acc0ca81ef0396031a159c21f07f21014200840300ca0edc5a2818d05a613142788349056619642c18289105615cc13f828307b21a141f587b1065a114a159c985119e158c3ae82b3088d0d263b3877b069208d444e42b382760aca1a4c4c50baa1fac1a4886e834310045a2895d0a4e0edc2d082d501de0fdc1c88305125207045a6813501a2068417745a181fe219c12e834c843f03741f783bb18fe257206ec00d043e1fc433280dc843f087c190841f001a270420f800d0f6a199400685a108060f9c200821f0642107c5c683bf011e0d8c2b78a45093619ec2b186d7047a))) (q (q (ReplayFast.packedGroup 6 0x9c016826301b2023404d8075014e051405fc3cf065a09ca053c075004e00b413180d90136029c50d848f0946004457284271005029e01380f3026a00b413180d9011a02a422a802701e604d41e680a880eb009c0798135005a098c06c808d013605fc1548147014e02fc03a804b0286077c303844f091e128c0b4801102aa10b205fc32d065602a6215800d085d029e0538027005a098c06c808d0136051c0798135065600240ed832d015215a41348802815300b4131802701b2023404d8147065a03cc09a832b0012076c15480cf0b76200a053c02d04c6009c06c808d013605fc0a382a9079e01d4025814303be0ba4303407586220d441a684a1076226841c18592804f01d40558027065a0f2405380a90946004403a86bf02fe02fc0558027065a055405780b1005a10b40b4c065072e05a41a689530bed055615485b10dd604ce2c6838b082102fe099817b00ea02bc05580a70152128c008817f01ea02c401680bf031e07244a9804b004e0c441af832d02aa0c220c7c96b05b60cc414981eb050a06440258027062217ea05fc2c912d60cc405f417b826602a403a849b01561284278802702fe01d405880a70152128c008802d065a05540bd834d06222d5c025814312a60b8c0b4417f84c6025c09b884882f70d1c184837907260dba0aac075065a02bc05380a909460044016830314060d341cb896b059210b2099c0a90946029c03a849b0d7e02bc05580110942098c0168155004e0cb41a683a902fe011c02483b106f203d44b5830903b610fc5018823098a066420c813310920bbc144820b0306054c61381b50cb225940bd818f07be31943e8418f8fee1fa441c87f082f715cc3cf41338aba04cc0618b99041e04ec0bd8289039e13f40c788d9115e111c0da87e0831f186431b853907f610cc3e8417f84c6063c424813702fd063e1318097018607120aac0750156098c0aa80c3026e05fc188802682ab098c4248097038a0c4463d40bf884e0f2203ac07503d2055404d83bf0c7a0e1c58b407582aa01d404d8135077e2c5c05f838703650046006801082ab0ba4054c263015204d4424809700ea02bc05380ad005a018c58a89470286082c0258383070a164c0a2c8030c0a1d5c3c083d302a902a60538263005a0654424818f026e22840a2896b06620cac1ca802706aa02a44a38143198505160c780a704c600b40ed818902b60514055832d078e09ca0cac0a704c600b40468097018631ec0ca835106560cb44b580bf038f076c268419598f60c445ab804b03be0652053c263005a123c0e180a712d60ccc0c7835306a2026c0468c7b07320c5413d88ed11ca02fa053c48f04c600b4053812b026a016c424832f012e0d4c1a88381038b2d5c0d2804a838705740ed8188836b25844b841b383da18f20cac19503120bbc1118168832b019403081db031215a4177418f84c600b4424835306a204dc1c0817f96ae2e5c025414582d20194030814482ab07743dc4145867e002c05f4141814e04d43174127886a120422d4101833e1f2207fc00d0f0503f621b89cd08c2052455e837d0095039e073874f0fda081c58240e782e215e43c48b050e75037606283ce80ff037403f80c701822b12068c00d01a101fe0068bed154e01fc06ec7f1001a15dc3ff407f801a2ed407380ff001a01fc3fd85770fdd01fe06e8171001a104c2bb87cf0eee1f94582874707b21ec4210841d00fe076c08081f704ae03f2080c403001a1d8411a88bf02a6301415e821b039e069c31a84f481cf039c07fc0c70aee05fa073c0e70fde00342bb87fa81cf039c06e40fd88062ab452789191742086c1c4852b035e240c4df40e781ce301c2bb87cf162227743738aad0626319a073c57712790376201800d0efa1fd43f180dd183a08ec58b873481bb27f41858aac81a3107419a86ce818f00345e040bd8012304a04ec5250de5020631b854280ff00240038684807f04d40da400d801a01fc01f803b138601fc01f800d00761334040819f013a11fc21a81b30abe0fbc1fb883b001a00fc01d8081013a11fc0d9843500fe0fbc1fb827502aa038c48f804a813b00fc1c780bd007e00340cf803b013a01fc4738009018d02f605e8081007e003401d809d00fe16cc2ce848b168e250c4a886c4818f001c1c8898b000e03741b640bd807e00340cf803b013a01fc2d385ab0b66149c433800704ba02f2040c07f007e16b42d380c7024e0204006803b105e14744d5859f0d360fda063c081001a00fc01d807f0b5a239c4d5819f013a001c12e80d1017b122c073898a8103003401f803b00fe20bc2d6846f0acd00fe08080810ffa00fc62b4081838a00fe080809d00fe00fc04081450425020608080bd007e020403f895d028201fc4ae809d018e14ba01fc1010102027403f803f0b5e03fa01fc3c9007e063c19880fc831f0cf419d872102fb03bc1c841458a4625720a0c3a30791040608083f30101040603f809d0102183c00689410719031e040807f013a0f5c08089ff001a031c07783f104ea0882080c2d5001209ca063c96b10ce226201fc1010e4200fc16a8141018d040629181010b4505060a0805b095e13da0a0c17d0c7d04061b3882513d616140c884ba81ff177c2bd40fd8a5e031c390409d801a027403f80fd01fe1ff416485ab0a4a15cc3f840ff80fe) (ReplayFast.packedGroup 6 0x131c0ce40898616280202cc29b01120162162c4c70f9d0b0e16182c5000d0a8e0f482a288cf2df414d41e383c6012a231c4870766154222fc5b70a261c0a092cbd5024a002a22ac48f00210e0619a8381075600ba229c24f0d6d113e07e855e87230c844d083b708c601240a540ff81fe24d43c880950f0504f609e8390889b15e43c28a21118615e42cb8c0508060f946438a4f0e3e0d8404c882917a1112e450842f805e088a05fc0bf164d04f60068c048003111c222813d000110ae21e8c7a884b04b45bc40e78a6a039a0ecc00d1681068600681d88033003400c4147828e1ffa094c1290341108e07e8806817b07a405e4205840a1e5200dc1ef00350a6e0f4829a83e3208407a409594a6005202dc09500b50396072805a81d703ac02d408b8116016a047c08f00b50236046805a81e303c402d407b80f6016a07ac1f100b5002e00580f481f3002c07c409d80ca0184054809c884300b440a4417875e1cba209c3fb0f910b2e2da89150b46169c29182ca87e7003417b435986b20fca1fdc00d09b20abc17bc2f709b50abe15783fb033d0abe0068413055e0fec209800d082e15c45d2441f800e22ec4014417801a170a1fdc9cd01d213741fd441389b2273407484dd0faa1ff41ef87a507f72d141fa8369095607cc1428bad06450fe612c8a7a87e7001c28f86da87af0aa42f4858d021e1aa40d788290716231c20843d38aba2c2a14fc29f15910ebe54e87c3001a00ec4b183ae879708c44be43af8ff615e456482530f1a20a4427421f853e1fea055c0ab16d504865a283bb077a2e8418e852a81a3191c1c9802d0899032e39a87b907b61f5a00ac0cb01a2101c426867d0b76229c0d5812104b6032c2dd821f007622d400680150efd048617c82f102421a2a068c3af0197087c01d800d002a2cac02a84a712ee087c01d848b103e032c06843af843e00ec00680150b7622d42f4877e843f0ebc10f8aac875f100c3ca4253875e00345f68c0504a61e521e1c7610aee1da21d7c3af076327d43e343af872205fc2d68877109e0b041c5820482ff05fc3e443ab84ca17ba1d4c42713390e6e2bc878483db07a40f68b8703b90216042805a87232d4c3e041bd839606f42a9438f8b6a1c0a165c2cb000d0e360068740870b1d043a1800d0e721cdc512873b057608bc11f871903de28fc50b41dd83ba11ca099c1330b1d0dbe3f1800d0f790096012836e870308841e4437b80761f1a07ec1ed00b502f604b8247041d000e05e84d914ca223c001811101f905a60b4820c83cf0bcc17c81bf03cd0dbe21b84d9111e162c088804b035a2a8a012c4df0b1621d41c3802486c7133c0f9c1f300b50d760f9831b00b50d3e2878511000d0d261968812868f141453c8538861b08c41a3400180020c342e8434792e624244294339896e0e7c25e416d8a3e05b200dc2cd0035099e133856c861f0c8436143038e26219440e42ff85fe067c02a8302860f0c0c3cb40a181422c52181ca490f750bfe0cf8796840b2d342dd82048127024c02d4139964a216c02d4107820e04e217ac7350a021cb2176c38d18e10ba621a848105b90b8e0d7814c85bb105c2ee42db88a6083216bc2bf000d029e2ae843d014e247216ac38905a9095e12b8a1316ae05ea16ac38b0775038e07183f485a7145c28a8006820b22ec1b3841d07de041428f843b0c221abc187882910a10ace21d8ab2855f15c43ff429f801a1f0a14dc247147d09ee0058b8884ef2d1458b42738852109c003401f803e008410e86a484df098c4624269893623ca130c43709b2162c22d8387121d097e4d287a084bb096c451405d8b76017212ac7bb07a61e5a02fc3bb077a0e24295405d853e163c02e805f001a094e201801480bb0a7c2c6858f071602f40f5805d0caa012c4bc807b13050176022805c80bf0a7c2c6858f071602f40f58689034e012c02ec10f04bd016e02f805d00b6001a111c3350916207c110ca1b092102f614f858d0b1e223c45b84ef020a0952041c7ed001a1efa03ec5b5122a246c568825280570abc2c6402589b210dc5494007810619ac00380bd13a60882003c53504420024003802b004a01f411185650921094e00686f684470884004800712d600ac1e68b7115860f6c514866a80fb088411189c518aa16ec03e86f681070024003802b12d60f340414223800e00243518c17139d08863908009000e00ac4b583cd11ed084e2de84b8836b06d41df420b878e04b42ee41ff882e2a1c2ee41dd961211da033c2a909c6019a0edc31b07821dac23041d981f61a520e4c6f5001a1c520e2c77d001a1dc20dac387077906ce0228414833310f417f8a5e832b1214446415596960554140418f8f1a23c43c4417f8aee1f020bdcc8b009505e6359894d10c905a60a4804a82ab07cc2f041478bb21f5a0a2c31d0785050609680a881b700b413181c306a6036c1978b72819f06240c381df0c9d02fe21a88ed10220b14339403f809622dc4f44029805a098c0e181e51746181c4498135005206bc0d181ad01b605e2014c02d004e07941318ba30c0e02fc09a804b0c9e033c014832f062a0d3c0a0803f05f204ac08680d28283153409340cf84c6022c0a040bf808e01241da864f063e139c19c834e814f02340a3407584c600b41294027804e00b413180d9011a029c05f809b05d2)) (q (ReplayFast.packedGroup 6 0xcc0288035009e00c4026803d06ea25540ce825b027601ac036890b090a1c2403884c30a7a18e44c28b21002a1c4214dc23d027e124c474817684b700f412d87110066014401a804f006201342b9837484b70a6c386825b0dc208f419287090066014401a804f0062013401e837512aa0bf2192c23d0066014401a804f00620134545819d027e0c1a17ec051009e013401a80310066067430a88e911110a6e14d8711007a005600a86f4853700f412d86e10066014401a804f006201341ba829b11c200f40198051006a013c018804d06ea01ac036870900e214fc31c89851112255437e42cd845e1ada14dc051009e013401a803109820a6c21a8aae84b70acc386825b0d6d00f6166803d126e1c34159c6f907be0f941ec86ed05fa1b6214bca5502760c1a118c06b00da0c1c2b1813b0c9211744d184f2832f165c0e4403d807a1c440358051009e013401a803100da00cc0cb8709052e06742658543007a1c443708033006a0134027805100620a5c0ce813f059a10ec03580690c7217942ba861502e61ba4117823102a61b942c482c31321089e1138562852f0c94166843b08ba0fec37a4197852e0b3421d816b0566065c0b1803d0e2215d423a86e8852f142c01e871108760ca419785750dd20a5c41f4329859a00f43888a4d06520c140f985750dd10cbe285803d0e2210ec2ba86e9050a12dc38380e90de90c960b5814f02d61aac19282cd08762902192c459007a1c4421d86f5001a006441b81d9064715e437443078ac6225c0bb403d807a0b3e167870c807b10ec01e8239047a1b944d986e0807b0c1c38482cd087601ac03485630c92268c45e8a9f007a05d2183c2cd0b7a10ec28584d3096a15441bc88a704250b3e04a86f4859b0b3416783038df2090411e86d90dc20f7c1ec86ed05fb1afc37842cd859a0b3e245870c859b158c32488bd090205ac0358069003a05d40a982cd108e03f416786f107aa1bb417ac313077d0b3e21d82ce859b01ac034817502a612040b5801d0876211c07e82cd0de20b3e19d847b079210941e642cd87aa0f74376809b0db1087e38380ce83432d14063401980321e9c0658c00803315f45728a751272032c00c80cf0e0e101407482970599006610f843f01e20b3c0d08afb168a2d3400c42cf887e03c42ae84b306c22d34142421f85ea087c167836106ce2d340ee800685eb07cc1b482ce859b0fd40ed836903e509d61f287ba828316941e885230281098600686b481970e9c06541f1925e016a05fc48303e202fa12ecc4114a20fd2105c275064907760778858819f1ffc3eb8aab019e1ffc52c87d6819f1fec0ee825d0c8220c440084cb0ffe1f5c3b489f3019e1c5c3a74105851e0ffc2c140cf900215d43c987c90ffe0f9439a802d04c60a443be8c1d04c2028c10e815317da110c06787ed0876041440f848f0415033e22184650022033a130c02d0f92221406c801108de023a12ec7ff0fae158c1ef83e513e61e9c39a86bf0ed230dc11e8a430162204c3a78331005a257c38583b2843f0af442a8361146d07763f1821f03ba2002124ca8901520fba113c89b0a85087e3ff87d706422aaa0eec7c914ea077421b83fb08b507b642b856283bb120400841118aba2102071c111021a038c1b4808482c305846538226832b023c1df4101924611dc55483068197032c24b8253020216ec13041018196125c30e8253086e040422e845b062a0c7c0418801032a1aac2ba80ff033e087a0cac0cb04a610dc24b810108b60c5422741018196104c12940cb8202094c0658b511001032e06581010c3a094c3fd81950f9215d407f801b176d07660f9855e8203032c0808c22832b0b34400857501fe094c21d848b08a607742af832f03e5032e0ec80cb1656065422540cb83b22cac06541d984921f8c17a825d0c3a2004129825b0ada1fb43e481ed05fa18ac46c897503b224e217ec46b08d20c9c27e83cd0606108a124c7ed0e9e055c12442f585ea032a124c2490ef90bd656b80a50f9109261248252859f06846358b448293026c0a442cd812a1f220f6c03b03da094a132c3cb0c55088e04783bc843f12dc25e839f06d5081e13f82cf059a001a041caa910c6096c132802f06a101c60388223010600343b14083840e088c3e485b5145d01c61118071001a005440040718446020c3e480710f8d081e10f8223040e00343df821f0446081c0068322843f087c111c5970446105c34382fd010605c411183af0701088e04182670a02088c3e742eb887a016a111c59705ea14040b88391005e088c175439181062352103c2070fd90c8e27f87c08107122c0b8821f091605c404184730fe9020e245817109fe020a00dc01b08022bca00dc1ef125e006a18dc8690fd5063e3248861127e15e40c7401b931a04e4078801b07ea21fc0038a0b137907b621d855f0a6207b20edc1db099e0fc41fa839d000d076e077885e836f123c4994149836e052419183bf041e0c6c07e41b78422076c10a419b8a72150c0cd81b70b890d46190849706aa0d441ca839083b715740ed80fc88f3221405782e9079111de512819f01fd009600581f28007000c0124475887626321a2c273068a1972239c00d0f8111c604780d888df0cb41898ab88767048c00342dd87660d4a055c3cd079202bc05582dc858b0b143e5429b8992) (ReplayFast.packedGroup 6 0x24741068097035e22dc0a640e7804e05cc35f8133055201ac01082590b26014448e820d012e1044024838706fa039c04684390299039e0b980e702ef0cb404640e786120232028c55d03d603f426a832d0ac60f3432080a3015e20c410e842d02a61c3c64780e70fb900ae15481e700a200aa099c2a904b216c403381330b1a04dc0284173829e20120aec08d041d053e04d806d036a2d5a079c2a914e62a0415340678b7a019c153813281c30af431081bb05dd01b60278ae080d701ac3bd8571038901ae3b9806b009e29fa035c2a900da1dca034c8b710e1008601082390ee601a4035806d95c229fa035c06b004208e4338406b804208e415282770ee101a60108239009e19c2010c02700421d0c013804f14f9014617c81ab03cd013e07e809b05e900860138021137501361c685790e9d0086013825901362b8410881ad04ee1d0200fc04f0d9a007c02886b0803f1ae4035801f009e1b3401086c107ca1a6435f8069148e1ce200fc04f0d9a0084360806d0c8220c435c804d0d620f9434c8a47003d01b6027806c815715240034069809e1b3401086c107b201a4358406b8d5a013c07086cc80d3123c19a80aa809f01a435886b900421b042458267009d01a601086c1145e01ac29a80210d82008e2458a9d0701008651686310bfe0084011856b045e093c00f40218d9a01a435280f30d3208ec01040f380d21a94010823504721a84013869c80d301a402686b1004208bc409832d066203d41618a3e80d31a641f286b88047008c35080690d9a013435886b907be0f9435686bf0d3103861ef86b8804701a43668023047e08d411e86990d4a1a7402686b1012b204c0cc832d01e9008e03486cd0043008401189d880db158c366406b8b7e1b22034c2610daa15c42dd86d0809b1ad402686cd00a30f6435c404f87b61a62026c00d0daa02542b886d0808710e40ca403d83d2057c4f2824516b6234c215820e806b24343e34033832203ac070835f009500c62508b0e803b04d44cb80f2802b07240b982cf006600d4026804f00a200c400a83750aee072200ac1970ac61904418803d02a6080c37280150dd217240e44015802a1c2444a871502e60a641094015832e00cc01a804d009e0144018801d033a158c32088310c9221844d1806b00da01a42a184fd0982130c26587050e22010c3808015032e080c372803d02a61c542e486e9053213f421d829b096d005601e80150dba05740a982030dca065c0a782b50431053e01e85ab171e053a021c06909fa00f40a9820308ca23bc38a88cb10f1007601e8203032e05dc38481bd003a010c38284370ac619244d18a9f09fa042425b404382ee1c24026804f006601440188035003a1a0c01e815300d601b427f8043107100760de8a330dda007411382b30de1089e19a8478837b13040bb8709032e01ac036822682ef05dc2db85bd04b505de37c817709ce0f7c18786ec82ef1be400a86dd03ca0f643788495007a188c58781bd113e05dc4a08b1c807b005436e803d0e021be41ec86f111162d9c21e84fd00d21c24169899b11090ace1ea8b8d0dd901a60cb80688537064454888d70b2500f60cb806b00da0a6c38485630c92268c01e429b85361be214bc1e5052d0a6e00a86dd03ca0f9436c829784c626a213dc0e5009508c60d3805e8407080c07a82b304621be41ec83490de108c636c83e30dda0c4c13d42038df2005436e83d90de22c740ccc0b116860f3452183a10585065e37c822f002a1b7415986e1047e08d436c86e507b20f7c37886ed0162204c016832d08e105de11486f480e317c407a401580e21c34181801482eb07bc5a4414f8de20f6437c401d87c61b6200ac1c9002a00740b9401583920134027803300a200c401a80150d0601c438687090a0601a65678a9e803b1be4038870d0b96007437082a9009a013c0198051006200d400a868300d601a4038870d02ea055c37281e902ee04ec1068247163902060f482a9179900760b581f70102192445e801d0b7a07242bc86e904061bd2040ca6f00e30724038871102d6165c04086fd02022a9c37a4081809a013c0198051006200d400a868300e21c444bb87090a062a7c31c898501021b842bc89730dd21304427408180ba0c8a038c1970ae21c5201ec5410a06072200ac0810dc200cc0288035009e00c4026803d06ea05ac166870d04621c2400a819d05361c440a78324802b08c4384847d059a1c3403880150aba05ac14b84e30e2215d418386e9027626340f9819912550a5e1188709059a1c3403882968463020437082cd0e1a01c400a855d0066014401a804f0062013401e837505fa120411842cd81021b84038803300a200d40278031009a00f41ba88e10e120bf444885b50b76096e38a81738ae21c42040c03d002a07ac09e4071802a01c4166870c80e308f411c86e103d21b9200ac03300a200d40278031009a00f41ba806b00da096c09d8955033a005438484c3088e23640404015802a1c4444386f4802b00cc01a804d009e01440188955033a0054386825b027600f41ba806b00d22c8431385cd02ee05cc117823902a61b9411282c70aee1c5200ac03d006600d4026804f00a200c44aa819d04b604ec00a803300a200d40278031009a0dd4035806d02ee178c2f288d90c722c8438889770e1201c4261853c802b)))) (q (q (ReplayFast.packedGroup 6 0x190c46d8201027e1cfc076c4550f51024619083bf0d86021c02185630c86236c048874481932b2c0a4804f01361aea038c56110061ed4038814f0dad01c606487ad0ac201c4401873f047a039e2b1897d0c8503262b087b5049a01c439f880306422e340a483bf0d861b5c043823d0ac6190c46d809101921d12056c14b08c1024645b89cd01221eda039c251138e0362038c7a90ac21ed401682511006115403880a900e6001c0568420815300b412886e30626271c238407d830e06a40c4407182b606240ea81bf168a01c411240738ac211543da802d04a201cc0e3800680e7158463440678006094c03e87a900ce1f1c30b825480cf094c00182cb0b6a039c3e183a70e82020c3de80730eb215d407f838f0a3a1efc05480670ee1039e24e85870007032c56f85bb000603fc46e83a71449000e2b085bb0005020e4d68083147616d4080405d860a0172041ca3b0b7e020a054c07d122a0b1c0a0405d866e26ba001c7c504a61e54427838b040a0af415f800705761dc415a84c100ba1d640018b510f7a0bfc3a0830d02c61efc21d851f166d0226486857d07622b9405488c911d60a0414187590ee215740f98193046a001c0f6808916dd02a648682890b0619644678563045e2b1c1ec83e505261ea43928759052208d43b8406180ca01840544025801a070413f81290049038e08782b1041d038607a80b5161503364e8842c819310e44e383d2818b01240d940bb85a202ec47540c38b0a2a9441440af887a19fa055c12d0f31029e3f88761046a1dda04bc09701de029c12e83ba814f025c201809f801a2fb204bc2bf012e03bc1b48a8915f62d140c881c0812f03bc04b81f306020afc5694097813e07cc097812d03ea025c544409f83e6018c0be812f03ea03bc2ad409781de0a04569836101c6012a03fc83701f606445a2406b81e20fd200fc7390e960ddc3bc4003926212640014015802a066a000c015003e0002034c0150b89019e00f80150c11014e00f8a1480a3005400f8052809b00542e94041803e005415c403789c2017a01ac0350632058a01ac4bf073a10b403081628057123c21d8358804300ac0208021052600d2010c17304b2008401b832d00a100de12c8021042a00dc0b983cd018a0134028c0fd04190136188834d06f20b6a010c037009200ac0b986bf00d600840138259029a089c18f8051065a10e4184835f0ac6190441883cd1662028c0c0821d01da055c026405181fa0572023c5b7075202aa01bc04102e6011c033803700d2014409a842d01ce286a028c03702e60f34034803702e60104023806700561afc207802704b202bc2168a1b072e0e94062834b042a0144025814d02260c545ea405184b20854020817300d60084013804503522ce40d1812505de1554028828513ad01a601b83c902e500de0b98041008e019c0158561065a0cc401b8259085a0f1c09a812f01ae0bcc177809703c61702033c25900ce09cc21482c900d204dc02581d705e216dc03f832d078e03f409880f7011a03f4042407f879a0324110406984e60b24213802704b20bcc17785b703ae0edc025809701ae08541e3834b029a0c5403f4067940600da023c17300d6008401382590ac2011c09b81350096029c03383c9013e0cc40554067826e012c01382590ac209cc0eb82c905e216dc2cd85630c8220c40338335065a0d0425280fd00d1019e0eb825900ce0f340d180a30be6073a053c04100562b9204fc4d5019a0cd41a084a500d31144135406781860852023c17304b2027c020802b02e61afc01383c9081e09642b08ae504e610a416482f305de011c2cd81d716c6012c04b811316f612941fc80f900fd011e179854f05dd01060b9802b001a01a40208b57008e019c12c807f014e001c07082f6814f1afc20e84d504161eaa033c0af1159011e0b98259013d0106034802b0ac200340b9802704b2012402085c100ce079c1498047013f0cb403fc08d1946035a023c047079e31144b7809e808301240b982590ac201041da83f3052607ac0ee80e100fe08a41a58387198101a6015806902e6158402080a707e5039e06483cc8187030c1e640cd89aa0f3c061820e814f04d403f80a704520f22053c1eb0526096415e84cf0c4206340c9829d041e03c41da80cd12b22e7203fc1eb05260cb4198800701e2133a034c17300ce0f240b98067065a00da033c1730452003401585610b821afc12c8067052607ac2fc40678ac200340678579030100ae0b98021004e09642b082a9005600344438067026e01fc06680c3110a004405384d5079e083419383d700d20b944f3862101cd029e0bb822080ff221c154857d042a247403480fd09aa279c171883700fd019e443857d02e6009c12c8561014e247426a807f00ce102407940a782e6009c2b0809700ce280c0464067910e0aa42be825900fe08a4079882901c221341f381d718760bba015c2a902e61afc0138067004e05cc35f813300d60084028802b055205cc01382590ac2247410680cd0186063c0328331122e058c50d8397074a0d3422b84a5014e11ea0c7c02b04b224740618135004e05cc35f8133085a05dc1e740e7831e158a015c0e704b2009c01581730d7e04cc154858501e606542ae81eb01fa135419683cd015e10b450089d707120c5417781ab09e9065601382590552) (q (ReplayFast.packedGroup 6 0x54c419400180ce1f143dd8a4b00021f1c00984e900ce1f1402987bb00f201cc028401380021f1c009846502fe13a414c86170b620b0443b858d11ae102c20681a70049004e03387c50f76292c5a987c100021f1c30b807c800324342be8ae500021f0c03387c5008e0072000c0670f8a1eec52580150afe000400987bc8003010c03387c50ac6190c46c8000802b014c3ac80670f8a010c2b18643115e01040b589f500c219244d188db0f7619e40fe80550b060ff4218801480ab019c3e280430ac6190c46d84c1099601543de40618f76041426084cb0f7a10dc134404193ea01840a9826d0e8201043b881ef057601e4116892f0169018613687410082019c3e280430ac6192443088390f8211a43b881ef0576119427e85030f922d942d2806100de21ec213819300d901be0f7809d02ca01bc4ed824d0175018615d85a516ca07bc460822d05ce059404780608083019c3e280430ac6190441881570432087408c804116090006000844480a7019c3e280530039011e2db804704e6146c53440478b6e2ad4023405380a6085c3dd80670f8a008402840538ee2024c029872514860e8423340938ee2014c4098724811f1bfc5b2819304e5022603387c500f7207c00e4077825a221202dc5f100b501b60f7820701320a1a034c1cd025e0e94003405580aa241a019c193032200cc003835b06ca09ea02bc2bd05ad014e03382750f89013612181e905860bbc083811f0545010e02180670f8a1eec0268741048208e43b8805314961c9404d8c1a80a7019c3e2804d0e82090439287bb008608bc1ef81490f2d013602180670f761f1401380508087019c3e28759047a08d411f87410e4a019c3b887c50ae21f2400e80b10e160d12009c0670f8a15f43dd83df07ca1e5c39283211012203406280430d86012c522838b093602b2000c7bb051200043ac80670f8a0f7c1f2879700da1c92000c7bb00ce1f1414587830002252400e83e5046a1c942588770800315c43e4828b0f060b0403387c50f760f7c38b8741051a0a3c33c81f903f6158c32186490c9619344d1886100ae186c1a3808f0002150c1b88053009a04542c0860d0112004c17d8bd500f619b4028c3e50e49000646c871703a601a429b85eb0bda0dcc0288001022a022406f8077022e046c219408f8a760eb4034407980ce01e2041c2630116034a03cc01d0f89016e1dd83bd063a024c025405586ba044200dca6b0445000e00188e10035008e0cf80668007000c02a802306f5015600183c480772c0c4a2401b811e00ec001c61d00060eac00d800300aa10ba00dc7b700aa1ccc1ed87d48007023c00183a7011e020c3f087eb06361d3402d876717ae01e43bd81ef00360484127817505760a54059816480f309944b4405b8e9a023c40080830fd60c6c02a8733014a20f43bd823702ae25a431885ff0b921e440f5892f00b601e2052c08f17d9015602a80a9011e030c5ee80a50f8d030e0478bed00361f1a054c74d01061f8404788010ef62a743f58157145216fc3fc88ef0c561f1c05283cb0ecd00ee01d800281470e1c5d840a1801a15c4065409982060492047c00d00cd01f65138a210f2501ce4e480c30c2e01cc10d829911ae102c201819100fa07cc0478ca304fe0b9417080d680fb0c4c196843f01320efc1a180cd01ba0d32039c07d00e61e0a04cc33713d901f6136807301e6098c01680f91052021c03e843f0123023c65180d8810f29cc46888a680fb102c1a1807d077e03641898ca280fb023c196867480e7100c4b18c8714e60d8445340718fc61fd44fe87fa803b1584401807107b200743e58099154e1eea00ec07107b201f403883d90ac2024436b801d100601cc0438a4f0f75026603883d900fb2b1c5df4073847a03da00ec07107b215844018743003a0eec2b087b5100601cc18e804b013201c41ec8743003a0ef2039c07107b21d0c3dd8049003a15843da802d08aa01cc03e8a1b0c5901f62b088030f6a0074024845500e609241b4822280e701cc124836d0c8e0c1455c4073805a1b8c50d80d107dd00762b087b504c6158403883d9100603242b088030f6a024436b807107b2077c039801d01da00b40508065015201d200ec7d103be0124016848f171a06dc0e1860700fa2a643e58773034606bc0a9830b06260ee411a801d01b2001c0518333043a0d4c2fe83930732236425d865080e715843da802d0942040403883d90ac21ed4250899f0f9600b407381af034604ec14b81531006024436b84e9177e0314085830b06260ee4224807301b2187c3b988fd01463312085c7cd0f9600b455c86e3064e0cfc235862b11b2111c41b82c481db11543dd40e7894207840c540c9968a1eea048c07107b215843da8091004e1d0a048c56110061ed40b580c90ac200843da40718ac21ed440180710122008436b40918ede08d404887ad01da039c39f40f38c2e2892076c0ed01e50406080802881db0c4c185876f046a02443d680ed0ac6190c32088d91062112409d82230772042c0a9821d014619b2085c02d04c6061a080c33305b903e604c83bd0216098c42440ed8ac203b2079c76f046a02443d683bf010e03e401683bb0d8603cc1aa86e30706012c1db81e1046a158c32188db040204ec30340f98e7e03de09f88a481e70efc043876f046a02443d685610ac6) (ReplayFast.packedGroup 6 0x15602a8063046a014424f8025011e011c5e8405580c608d402e4025804a00e603181b900aa016a012c05100fe02e403585770af2019c0128829007204dc055808a8173018c11a8051093e018c11a80510786007c0318235105203e402eca6700b9022e05281130116026c0004099814a02b203ac09900f900fe156803e80c701d402880630372035403f80b901a601cc62c40d380c6034c3b940d7808e0eea001c5770005035600e806281a70f7c02e4091813e12d203ac01f00c606e411784a1012100a614b84a103ca072c03a8515005102463b9802d00c600741ef876d08de0242068c3bb101a0cd440f802f069a0e0c1cb83b6819f07dc11e806880ab08cc02a40cd860a2a5a041c315007e04dc04140cb8af20092064c439102d031e2bb8066817702ac05d40c58142164a061c80900ed02ee050804a8017028400540b58b1a162c05088a68047011c01180bb016a0eea05dc07d18ee000205aca510c8e32c405640b3917e1f9a01dc24503d2164c64c820f01c6050c46b803a8163011426b400187ea0002056c3f1000102ae204800081530fac00040a787da0002052c0e90001028e07780008143101c000409f86ce000204ec41d0001026e1b4800081330d84000404f891e036a015c04f005500a62478028812f0f7c012400b848e002a049c49b133d023e20588d08113060401240858556016a02ec86d00b901fe60e801480331ca400c4069870a01a203ec3ef0001000e00180a6803f000c00f4079800632aa03bc00305d901be001814680db000c3a4406b8006310a034c0030e95019e00187f080c7000c3bc406180061ff202ec0030f45016e001876480ab000c398401980061f7a008c0030949003600188028013002404f83b08013000400682f7003203c402e8003001a002417b801901d20fa410f80fa8013003417b801900c2018c1b4843f01de03a42b88011027203ec2608707053e0154321864911b22184222830b06122804193800911e2064c13887ea80ab000c00682f700321ff4008813900b603bc2b18055045e012443283a500d2227c57a822b093e08d405c40638fc215c41b7405d8006003417b801901de0154432834f06d20fbc0088571019d01560018369087e003417b801901de03a4025805507de11b4051838b0c26200c184834f0676017202ac003001a0bdc00c80e900960fa407d83891886018c2b8805507761e92031c04b01f60e241dd80c68033003417b801906d201b41fa8571002a0684454836900c50066001800d05ee07cc00c836305020a140c881db168a107c097812b07ee210c042401980ce15c4006801880cf003417b8295169a0d84033806a80db003417b836911520fd4033806380c62192033c0030ffa2d145fd4063874a10fc0c88c6b03620a0c4e881cd0011004600682f701d20fac078843f00c2004448980d48023000c00682f701e201843f0843f07d603bc3fe834f0022002429081cd10aa1fac260838b09f6018c3b58a3115ea158c0f7869e80c7190c32488d910c2111418581788023000c00682f701e201843fe80ef069e1fe427e87e1087e0fac074851f07461fac00886b306160e1c0258c6b035606bc26084450c3e189446c88810c9218dc23485630a76054c117816f030a1d32030c0ef01d20da421f82af09ae21540258357000d016e001800d05ee03c409c87fd00aa1e945df83c706261aca02ac003001a200457b87fc80a724140004023949e0002001c00301fe15842bc8022805703f426a832d0055011e2018000808308240f8402b81560f32011c0510029000e1298023000600d40204003808e00ac020892f04fa17c444188290716000c050841480a30034000404395b60002020c0410056010c02884a9050606c43b583bb062e261a028c02b0082010c023c07f0001010e0f9897b03b1010602080010326064404b846d168a001c1ce887f00d609f4497404180560004020855d141a07ca020c92f01e20a1a015c02b04f224bc01ac0f1000100ae000805702ce0d9c2008b4507ee2d340c88069050a15742a2402581fe1e3a00ac0cb0ffd004e46b805a801707a44ef80bd02f5001612381e913be02f40b4400180021efc04480670f8a002c009800515bd004e3e484290039002e0028ae500021efc03c82730a522a0c00287c70aea00043df807904e60b2400287c70f06117c4fa843b032619bc0ec827107c2002c1bf81c0800b00043df802500821ea4002807700021efc01280410f52010c216833d05d1001600087bf004a01043d4804300ce1f1402987590f7a00143e185bd002610b416980150e821c5c2608462802b07942448558802716f401280670f8a1eec0978123002609bc028401380021efc01280410f52010c03387c500a61d643a08a250e2e1e0c260863a800b1ef400087bf004a01043d480430f92019c3e280530eb200143a08a21047a158c32188d911121f0421d8013085a0cf41d28c8f131a00d2009c0010f7e009402080770f51001600087bf004a01043d480430f9215dc3e0802b00821ea400087bf004a010c03387c50f92014c3ac85770f8200143b8823500fa0a640098063025a005419d83cc808729c4139404180ce28d2012c00101121efa002c43b02be05b41618b27000a03d405b8b79170500560f9828104fe03ac0c986f6802710ec15a805702da))) (q (q (ReplayFast.packedGroup 5 0x2f40058a728067000400786d30102010403b403185762c0200cc0950039003e00c800f027900a620c8a431935003e0078001004712c400e4019801e000400c8023144a025400640238032000400980888033005c007c00f00ed004e15d866103de176c58081930066028c0528035000e20a4025843f096a0e94014400f80321134000829905761984542811d0026003c117804f034a235c10d814509e9003e0008661150a004c562811d0ac6190c32488d91346003c02b808507ca2224396400f85760a64125800f034a0bbc0b888d703a2195c10d401383de198415d82990bb6235c53983c106260392000c01300420004562803100460302018c001006215e404440318026005e039801c8003004c0108001002e1f4414c801300060b7c018806d0982014a018c263008e164c06b838909ea077c0d7802d0316060c247815302e202ca00bc0010fa200c416f400180862fbc021801300020084511864311b2005c02a83df0089015614c8057008e164c2bb84c10e2e1d82000c0130042010c00185630c82196c5628001004b0f7c0ac40018532011c0128593056a278c00083bb00be0c4c0f985468027004c3b983e50e39004e03b80131422158c320865b00aa0e6c01282b71631015602a8ac50aee2c4202bc5770e8d015601880768027004c03b404380560a6405580a11052012c0c8808a80570a642c98a730086026c04f84ab03e6015c5804013803a00ac0238013089900ae047802b04ad004e00983bc80630a640238031013229ca027c75f00d101163cd879f0eaa056439140398f3a1cf412f8b04806f28940444029814201d2009c3bb06260c740098a85169607cc0148ad50b25004e01b82a1002500de53980450025007e00f80111531007e19a80d105d6123c00f402989ea012c46b83bd021a164a012c02505321132012c0470b2600a4012844d00622a6c5c689e3006e015c04e801c806f011c2c98001014e08c458081f3062602ba000c001105a0a0a018c0470b2629cc26f80a500860e7404d805702a900a620c841b008e164c056807d006e0dfc066857707921ec2012c047015a166422680a514e601ec0b8401f83fe0f22001c01f000601540128039005200c42db85bd00fe15c403040038012009402e88a70b26014403f801f00ba02ac02581df0b2e01ac4538039004a00b402a822f0006013c03c80670117022c19c80628117157421f80350509013e016848f038610ec02d8343000e013c2dc406b80ba229c00f8039004a024c02580ab0b25017602a80a100ba00942d8821b00f1019e084815080c7064463580570152070202ec0250169016e21d851f0121) (ReplayFast.packedGroup 4 0x13b4062400b801e0084003c01b0d1e002c00d8001000e00dc000800f0036002c01180250cbe004405f83df12ca1e743cf8981151a0032008c4d9086e004400e82d9144a025a012c0230016006c0078001000e009451282d90ea6033c2b1864910c200a42bb802b0f16303c26c80268057140c2cc82b508d2054c5c58bda804f093402d81270586058418a80f48017008c00d80250016003c000800d0ce20f7c1138038804b002c603802300360092011c53300170004008801b001e002c01b401189b200ac05d80a10021002e21b80930936002a00dc0470002006c007401f808e006a00ec093093600b422d8083062a271a003c66103de00c405280a3116e086c05d80a9031a001c01a832b0191002e05d800a801f003c03b4011886e018c04f80b0801f000402380c2801700fc54040018016000400780231811003e480800b801e00040058027003a291c02c400b803a0004005801f002200bc0078243010207a4154814d01c22c2c0d480b7009a019419b822117e1007e00e8001001600bc00780810da60aa40a680490352013419e8077191a0c4c00f400b8016000400782a900660aa42ca86d303d200ec2af89e309ea110416a8b028067123c01e400b801e00cc00080810da60aa405e88290016279c046843f013612f2005c2a90002)) (q (ReplayFast.packedGroup 2 0x5402180ca8003014400080031782011c037400380060004002801f1781000e0008bc1000a000c00087fb0fc61da400387f509861c5c00c874e800f00140018001008e004c0038c2280070004001800b00e22f0418580d68017000400280171781001e07c8086800b2fd4000c001001e001c154800b000a) (ReplayFast.packedGroup 0 0x2400085bd016a13ac46680bb1249000602880010006031c00a40038002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h44 h45 h52 h58 h59 h61 h64 h81 h96 h100 h105 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4167,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1293 u25 25) u58 58),Z2360,Z3598⟩,⟨(R u65 Z408 65),(R Z1477 u125 125),(R u100 Z2676 100),Z3926⟩,⟨(R u70 Z664 70),(R u65 Z1673 65),Z2808,Z4003⟩,⟨Z993,(R u70 Z1944 70),(R u61 Z3168 61),Z4080⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1360,Z2421,Z3776⟩,⟨Z469,Z1516,(R u100 Z2692 100),Z3947⟩,⟨(R u71 Z720 71),(R u100 Z1733 100),Z2845,Z4021⟩,⟨(R u70 Z1086 70),(R u71 Z2002 71),Z3257,Z4119⟩⟩,⟨⟨(R u70 Z275 70),Z1395,(R Z2537 u81 81),Z3858⟩,⟨Z527,(R u96 Z1564 96),Z2753,Z3967⟩,⟨Z863,(R u100 Z1828 100),(R (R Z2884 u52 52) u64 64),(R Z4039 u45 45)⟩,⟨(R u71 Z1146 71),(R (R Z2168 u105 105) u122 122),(R Z3311 u112 112),(R Z4135 u45 45)⟩⟩,⟨⟨(R u71 Z311 71),Z1417,(R Z2592 u122 122),Z3897⟩,⟨Z609,(R u96 Z1620 96),Z2788,Z3983⟩,⟨Z942,Z1886,Z3052,Z4058⟩,⟨Z1202,(R u44 Z2236 44),Z3410,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1303,Z2365,Z3613⟩,⟨Z437,Z1481,Z2680,Z3930⟩,⟨(R u70 Z673 70),(R Z1687 u105 105),Z2817,Z4007⟩,⟨Z1002,(R u70 Z1950 70),Z3204,Z4084⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1372 u123 123),Z2427,Z3784⟩,⟨Z503,(R u96 Z1520 96),Z2730,Z3951⟩,⟨(R u71 Z727 71),(R Z1768 u36 36),Z2850,Z4025⟩,⟨(R u70 Z1095 70),Z2011,(R Z3261 u125 125),(R Z4123 u45 45)⟩⟩,⟨⟨(R u70 Z279 70),Z1405,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3862⟩,⟨Z558,(R u96 Z1569 96),Z2762,Z3971⟩,⟨Z889,(R u100 Z1841 100),Z2896,Z4044⟩,⟨(R u71 Z1153 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3333,(R Z4139 u45 45)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1421,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3904⟩,⟨Z616,(R u96 Z1628 96),Z2793,Z3987⟩,⟨(R Z950 u81 81),Z1895,(R (R Z3100 u122 122) u123 123),Z4062⟩,⟨(R u121 Z1246 121),Z2306,Z3515,Z4155⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1319 u122 122),(R Z2377 u112 112),Z3642⟩,⟨Z453,(R Z1505 u32 32),Z2684,Z3936⟩,⟨(R u70 Z679 70),(R u100 Z1720 100),Z2836,Z4011⟩,⟨Z1039,(R u7 Z1977 7),(R Z3208 u125 125),Z4088⟩⟩,⟨⟨(R u6 Z255 6),Z1377,(R u44 Z2446 44),Z3792⟩,⟨Z510,Z1526,Z2742,Z3959⟩,⟨Z735,(R u100 Z1777 100),Z2856,Z4029⟩,⟨(R u70 Z1103 70),(R u100 Z2038 100),(R u96 Z3294 96),Z4127⟩⟩,⟨⟨(R u7 Z287 7),Z1409,Z2571,Z3868⟩,⟨Z567,Z1573,Z2780,Z3975⟩,⟨(R Z896 u81 81),(R (R u100 Z1849 100) u108 108),Z2906,Z4048⟩,⟨Z1163,(R (R Z2222 u105 105) u123 123),Z3373,(R Z4143 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1459,Z2639,Z3912⟩,⟨Z625,(R u96 Z1635 96),Z2800,Z3995⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),(R u61 (R u57 Z3106 57) 61),(R Z4068 u45 45)⟩,⟨(R u121 Z1258 121),(R (R Z2325 u105 105) u125 125),Z3563,Z4159⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1344 u25 25) u59 59),Z2382,Z3759⟩,⟨Z460,(R u96 Z1511 96),Z2688,Z3943⟩,⟨(R u7 Z703 7),Z1725,Z2840,Z4015⟩,⟨(R (R Z1055 u69 69) u81 81),(R u71 Z1994 71),(R (R Z3236 u59 59) u64 64),(R Z4115 u112 112)⟩⟩,⟨⟨(R u70 Z271 70),Z1384,(R u121 Z2522 121),Z3828⟩,⟨Z521,(R Z1558 u32 32),Z2749,(R Z3963 u112 112)⟩,⟨(R Z787 u112 112),Z1784,(R (R Z2880 u52 52) u64 64),Z4033⟩,⟨(R u7 Z1129 7),Z2161,Z3301,Z4131⟩⟩,⟨⟨(R u71 Z303 71),(R u96 Z1413 96),Z2586,Z3876⟩,⟨(R Z577 u108 108),Z1579,Z2784,Z3979⟩,⟨Z916,Z1880,Z2910,(R Z4054 u45 45)⟩,⟨Z1193,(R u44 Z2229 44),Z3380,Z4147⟩⟩,⟨⟨(R u65 Z396 65),Z1466,(R Z2645 u123 123),(R Z3921 u45 45)⟩,⟨(R Z632 u69 69),(R u96 Z1639 96),Z2804,(R Z3999 u112 112)⟩,⟨Z979,(R u70 Z1935 70),(R u61 (R u57 Z3118 57) 61),Z4074⟩,⟨Z1280,Z2329,Z3570,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1294 u25 25) u58 58),Z2361,Z3602⟩,⟨(R u65 Z411 65),(R Z1478 u125 125),Z2677,Z3927⟩,⟨(R u70 Z667 70),(R u65 Z1676 65),Z2811,Z4004⟩,⟨Z998,(R u70 Z1946 70),(R (R Z3184 u58 58) u64 64),(R Z4081 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1365,Z2422,Z3778⟩,⟨Z474,Z1517,(R u100 Z2693 100),Z3948⟩,⟨(R u71 Z721 71),Z1736,Z2846,Z4022⟩,⟨(R u70 Z1089 70),(R u71 Z2003 71),(R (R Z3258 u123 123) u125 125),Z4120⟩⟩,⟨⟨(R u70 Z276 70),(R u96 Z1402 96),Z2541,Z3859⟩,⟨Z554,(R u96 Z1565 96),Z2754,Z3968⟩,⟨Z882,(R u100 Z1831 100),(R (R Z2885 u52 52) u64 64),(R Z4040 u112 112)⟩,⟨(R u71 Z1148 71),(R (R Z2169 u108 108) u122 122),Z3319,(R Z4136 u45 45)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1418 96),(R Z2593 u122 122),Z3898⟩,⟨Z610,(R u96 Z1622 96),Z2790,Z3984⟩,⟨(R Z945 u81 81),Z1889,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4059⟩,⟨(R u96 Z1204 96),(R u44 Z2239 44),Z3509,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1312,Z2372,Z3620⟩,⟨Z448,Z1488,(R u100 Z2681 100),Z3932⟩,⟨(R u70 Z674 70),Z1693,Z2833,Z4008⟩,⟨Z1003,(R u70 Z1951 70),(R (R Z3205 u122 122) u125 125),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1373 u123 123),(R Z2430 u112 112),Z3786⟩,⟨Z504,(R u96 Z1522 96),Z2736,Z3952⟩,⟨(R u71 Z729 71),(R u100 Z1773 100),Z2853,Z4026⟩,⟨(R u70 Z1099 70),Z2019,(R (R Z3263 u123 123) u125 125),(R Z4124 u112 112)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z1406 96),(R (R Z2567 u52 52) u58 58),Z3863⟩,⟨Z561,(R u96 Z1570 96),Z2764,Z3972⟩,⟨(R Z892 u81 81),(R (R u100 Z1846 100) u108 108),Z2898,Z4045⟩,⟨(R u71 Z1155 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3335,(R Z4140 u112 112)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1425,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3906⟩,⟨Z618,(R u96 Z1629 96),Z2794,Z3988⟩,⟨Z951,(R Z1900 u69 69),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4063⟩,⟨(R u121 Z1249 121),Z2311,Z3545,Z4156⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1320 u122 122),(R Z2378 u112 112),Z3651⟩,⟨Z454,(R u96 Z1508 96),(R u100 Z2685 100),Z3938⟩,⟨Z682,(R u100 Z1721 100),Z2837,Z4012⟩,⟨Z1045,(R u71 Z1988 71),(R (R Z3209 u122 122) u125 125),Z4089⟩⟩,⟨⟨(R u6 Z256 6),Z1378,(R Z2459 u64 64),Z3823⟩,⟨Z513,Z1532,Z2745,Z3960⟩,⟨Z739,(R u100 Z1778 100),Z2857,Z4030⟩,⟨Z1105,(R u100 Z2043 100),Z3295,Z4128⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1410,Z2579,Z3873⟩,⟨Z574,Z1575,Z2781,Z3976⟩,⟨Z898,(R (R u100 Z1850 100) u108 108),Z2907,Z4049⟩,⟨(R Z1184 u32 32),(R u44 Z2224 44),Z3375,(R Z4144 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1460,(R Z2641 u123 123),Z3917⟩,⟨(R Z627 u69 69),(R u96 Z1636 96),Z2801,Z3996⟩,⟨(R Z974 u52 52),(R u6 Z1923 6),(R u61 (R u57 Z3110 57) 61),(R Z4069 u112 112)⟩,⟨(R u121 Z1261 121),(R Z2326 u125 125),Z3564,Z4160⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1345 u25 25) u59 59),Z2388,Z3762⟩,⟨Z463,Z1512,(R u100 Z2689 100),Z3944⟩,⟨(R u7 Z704 7),Z1727,Z2841,Z4016⟩,⟨(R u6 Z1069 6),(R u71 Z1997 71),Z3245,Z4116⟩⟩,⟨⟨(R u70 Z272 70),Z1385,(R u121 Z2525 121),Z3829⟩,⟨Z522,(R u96 Z1561 96),(R Z2750 u125 125),(R Z3964 u112 112)⟩,⟨Z845,Z1786,(R (R Z2881 u52 52) u64 64),Z4034⟩,⟨(R u71 Z1139 71),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u96 Z3303 96),(R (R Z4132 u45 45) u112 112)⟩⟩,⟨⟨(R u71 Z308 71),(R u96 Z1414 96),(R Z2588 u122 122),Z3880⟩,⟨(R Z578 u108 108),Z1586,Z2785,Z3980⟩,⟨Z929,Z1881,Z2911,(R Z4055 u112 112)⟩,⟨(R u96 Z1194 96),(R u44 Z2230 44),Z3382,Z4148⟩⟩,⟨⟨(R u65 Z399 65),Z1468,(R Z2646 u123 123),(R Z3922 u45 45)⟩,⟨Z633,Z1640,Z2805,(R Z4000 u112 112)⟩,⟨Z981,(R u70 Z1938 70),(R u61 (R u57 Z3123 57) 61),Z4075⟩,⟨Z1286,Z2341,Z3572,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1298,Z2362,Z3603⟩,⟨(R Z417 u105 105),(R Z1479 u125 125),Z2678,Z3928⟩,⟨(R u70 Z668 70),(R u65 Z1679 65),Z2812,Z4005⟩,⟨Z999,(R u70 Z1947 70),Z3198,(R Z4082 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1370 u123 123),Z2424,Z3780⟩,⟨Z484,(R u96 Z1518 96),Z2695,Z3949⟩,⟨(R u71 Z723 71),Z1744,Z2847,(R Z4023 u45 45)⟩,⟨(R u70 Z1091 70),(R u71 Z2004 71),(R (R Z3259 u123 123) u125 125),Z4121⟩⟩,⟨⟨(R u70 Z277 70),Z1403,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3860⟩,⟨Z555,(R u96 Z1566 96),Z2755,Z3969⟩,⟨Z884,(R u100 Z1835 100),Z2890,Z4042⟩,⟨(R u71 Z1150 71),Z2170,Z3320,(R Z4137 u45 45)⟩⟩,⟨⟨(R u71 Z313 71),(R u96 Z1419 96),Z2594,Z3901⟩,⟨Z612,(R u96 Z1623 96),Z2791,Z3985⟩,⟨(R Z947 u81 81),Z1890,Z3096,Z4060⟩,⟨(R u96 Z1207 96),(R u44 Z2242 44),Z3510,Z4153⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1317 u122 122),Z2374,Z3635⟩,⟨Z450,Z1499,Z2682,Z3934⟩,⟨(R u70 Z676 70),Z1699,Z2834,Z4009⟩,⟨Z1032,Z1952,(R (R Z3206 u122 122) u125 125),Z4086⟩⟩,⟨⟨(R u100 Z187 100),(R Z1374 u123 123),(R Z2432 u112 112),Z3787⟩,⟨Z506,(R u96 Z1523 96),Z2738,Z3957⟩,⟨(R u71 Z730 71),(R u100 Z1774 100),Z2854,Z4027⟩,⟨(R u70 Z1100 70),Z2025,Z3291,Z4125⟩⟩,⟨⟨(R u7 Z285 7),(R u96 Z1407 96),Z2568,Z3864⟩,⟨Z564,Z1571,Z2765,Z3973⟩,⟨(R Z894 u81 81),(R (R u100 Z1847 100) u108 108),Z2899,Z4046⟩,⟨(R u71 Z1156 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3339,(R Z4141 u112 112)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1428,(R (R Z2619 u52 52) u59 59),Z3908⟩,⟨Z619,(R u96 Z1633 96),Z2796,Z3993⟩,⟨Z952,(R Z1901 u69 69),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4066⟩,⟨(R u121 Z1252 121),Z2317,Z3546,Z4157⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1321 u122 122),(R Z2379 u112 112),Z3696⟩,⟨Z457,(R u96 Z1509 96),Z2686,Z3941⟩,⟨Z686,(R u100 Z1722 100),Z2838,Z4013⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z1991 71),(R Z3210 u122 122),Z4113⟩⟩,⟨⟨(R u6 Z257 6),Z1379,(R u121 Z2516 121),Z3826⟩,⟨Z516,Z1534,(R Z2747 u125 125),(R Z3961 u45 45)⟩,⟨(R u96 Z771 96),(R u100 Z1780 100),Z2859,Z4031⟩,⟨(R u7 Z1116 7),(R u100 Z2049 100),(R u96 Z3297 96),Z4129⟩⟩,⟨⟨(R u71 Z301 71),Z1411,Z2580,Z3874⟩,⟨(R Z575 u108 108),Z1576,Z2782,Z3977⟩,⟨Z905,(R (R u100 Z1851 100) u108 108),Z2908,Z4052⟩,⟨Z1190,(R u44 Z2226 44),Z3376,(R Z4145 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1462,(R Z2642 u123 123),Z3918⟩,⟨(R Z628 u69 69),(R u96 Z1637 96),Z2802,(R Z3997 u45 45)⟩,⟨(R Z976 u52 52),(R u6 Z1924 6),(R u61 (R u57 Z3112 57) 61),Z4070⟩,⟨(R Z1263 u81 81),(R (R Z2327 u105 105) u125 125),Z3566,Z4161⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1346 u25 25) u59 59),Z2419,Z3763⟩,⟨Z466,Z1513,(R u100 Z2690 100),Z3945⟩,⟨(R u71 Z714 71),(R u100 Z1730 100),Z2843,Z4017⟩,⟨(R u6 Z1071 6),(R u71 Z1999 71),Z3246,Z4117⟩⟩,⟨⟨(R u70 Z273 70),Z1390,(R u121 Z2528 121),Z3830⟩,⟨Z525,(R u96 Z1562 96),(R Z2751 u125 125),Z3965⟩,⟨Z854,Z1789,(R Z2882 u52 52),Z4037⟩,⟨(R u71 Z1142 71),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u96 Z3305 96),(R Z4133 u45 45)⟩⟩,⟨⟨(R u71 Z309 71),Z1415,(R Z2589 u122 122),Z3881⟩,⟨(R Z579 u108 108),(R u96 Z1617 96),Z2786,Z3981⟩,⟨Z931,Z1883,(R u121 Z2943 121),Z4056⟩,⟨(R u96 Z1198 96),(R u44 Z2233 44),Z3384,Z4149⟩⟩,⟨⟨(R u65 Z402 65),Z1471,Z2674,(R Z3924 u112 112)⟩,⟨(R u6 Z650 6),(R u1 Z1644 1),Z2806,Z4001⟩,⟨Z990,(R u70 Z1940 70),Z3158,Z4076⟩,⟨(R (R Z1291 u25 25) u58 58),Z2343,Z3574,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1301,Z2363,Z3610⟩,⟨Z421,(R Z1480 u125 125),(R u100 Z2679 100),Z3929⟩,⟨(R u70 Z670 70),(R u65 Z1682 65),Z2813,Z4006⟩,⟨Z1001,(R u70 Z1949 70),Z3200,Z4083⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1371 u123 123),Z2425,Z3783⟩,⟨Z501,(R u96 Z1519 96),Z2729,Z3950⟩,⟨(R u71 Z726 71),Z1746,Z2849,(R Z4024 u112 112)⟩,⟨(R u70 Z1093 70),Z2005,(R (R Z3260 u123 123) u125 125),Z4122⟩⟩,⟨⟨(R u70 Z278 70),Z1404,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3861⟩,⟨Z556,(R u96 Z1567 96),Z2758,Z3970⟩,⟨Z886,(R u100 Z1837 100),Z2892,Z4043⟩,⟨(R u71 Z1152 71),Z2214,Z3331,(R Z4138 u45 45)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1420 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3902⟩,⟨Z613,(R u96 Z1626 96),Z2792,Z3986⟩,⟨(R Z948 u81 81),Z1892,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4061⟩,⟨Z1212,Z2304,Z3512,Z4154⟩⟩⟩,⟨⟨⟨Z35,(R Z1318 u122 122),(R Z2376 u112 112),Z3641⟩,⟨Z451,Z1500,(R u100 Z2683 100),Z3935⟩,⟨(R u70 Z677 70),(R Z1715 u36 36),Z2835,Z4010⟩,⟨Z1034,(R u7 Z1965 7),(R (R Z3207 u122 122) u125 125),Z4087⟩⟩,⟨⟨Z188,Z1375,(R Z2433 u112 112),Z3789⟩,⟨Z507,Z1525,Z2739,Z3958⟩,⟨(R u71 Z732 71),(R u100 Z1775 100),Z2855,Z4028⟩,⟨(R u70 Z1102 70),(R Z2033 u36 36),Z3292,Z4126⟩⟩,⟨⟨(R u7 Z286 7),(R u96 Z1408 96),Z2570,Z3866⟩,⟨Z565,Z1572,Z2766,Z3974⟩,⟨(R Z895 u81 81),(R u100 Z1848 100),Z2903,Z4047⟩,⟨Z1158,(R (R Z2221 u108 108) u123 123),Z3341,(R Z4142 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1457,Z2626,Z3910⟩,⟨Z622,(R u96 Z1634 96),Z2797,Z3994⟩,⟨Z956,(R Z1902 u69 69),(R (R Z3103 u108 108) u123 123),Z4067⟩,⟨(R u121 Z1255 121),(R (R Z2323 u105 105) u125 125),Z3547,Z4158⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1322,(R Z2381 u112 112),Z3756⟩,⟨Z459,(R u96 Z1510 96),(R u100 Z2687 100),Z3942⟩,⟨(R u7 Z691 7),Z1724,Z2839,Z4014⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1993 71),Z3211,(R Z4114 u45 45)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1383,(R u121 Z2519 121),Z3827⟩,⟨Z519,Z1547,(R Z2748 u125 125),(R Z3962 u45 45)⟩,⟨(R u96 Z777 96),Z1783,Z2869,Z4032⟩,⟨(R u7 Z1120 7),(R Z2061 u112 112),(R u96 Z3299 96),Z4130⟩⟩,⟨⟨(R u71 Z302 71),(R u96 Z1412 96),Z2583,Z3875⟩,⟨(R Z576 u108 108),Z1578,Z2783,Z3978⟩,⟨Z907,Z1879,Z2909,Z4053⟩,⟨(R u96 Z1191 96),(R u44 Z2227 44),Z3378,(R Z4146 u112 112)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1465,(R Z2644 u123 123),Z3920⟩,⟨(R Z630 u69 69),(R u96 Z1638 96),Z2803,(R Z3998 u45 45)⟩,⟨(R Z977 u52 52),(R u6 Z1925 6),(R u61 (R u57 Z3116 57) 61),Z4072⟩,⟨Z1269,(R (R Z2328 u105 105) u125 125),Z3568,Z4162⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1354,Z2420,Z3775⟩,⟨Z468,Z1514,Z2691,Z3946⟩,⟨(R u71 Z717 71),(R u100 Z1731 100),Z2844,Z4018⟩,⟨(R u6 Z1077 6),(R u71 Z2000 71),Z3247,Z4118⟩⟩,⟨⟨(R u70 Z274 70),Z1391,(R u121 Z2531 121),Z3854⟩,⟨Z526,(R u96 Z1563 96),(R Z2752 u125 125),Z3966⟩,⟨Z860,Z1798,(R Z2883 u64 64),Z4038⟩,⟨(R u71 Z1144 71),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u96 Z3308 96),(R Z4134 u45 45)⟩⟩,⟨⟨(R u71 Z310 71),Z1416,(R Z2591 u122 122),Z3883⟩,⟨Z580,(R u96 Z1618 96),Z2787,Z3982⟩,⟨Z933,Z1884,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4057⟩,⟨(R u96 Z1200 96),(R u44 Z2235 44),Z3386,Z4150⟩⟩,⟨⟨(R u65 Z405 65),(R Z1476 u125 125),Z2675,Z3925⟩,⟨(R u70 Z661 70),(R u65 Z1670 65),Z2807,Z4002⟩,⟨Z992,(R u70 Z1941 70),(R u61 Z3167 61),Z4079⟩,⟨(R (R Z1292 u25 25) u58 58),Z2345,Z3579,Z4166⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
