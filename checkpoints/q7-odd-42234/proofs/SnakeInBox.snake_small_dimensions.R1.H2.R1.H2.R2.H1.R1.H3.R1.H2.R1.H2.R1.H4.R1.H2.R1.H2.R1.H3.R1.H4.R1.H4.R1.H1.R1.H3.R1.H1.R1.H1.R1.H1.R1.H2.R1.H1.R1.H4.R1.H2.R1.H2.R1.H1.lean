import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 13422878792) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840344261) (lf 69825364418639)) (node (node (lf 1433735) (lf 3522851) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 128654135607336) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12175256455500821782594) (lf 61029808136231)) (node (node (lf 18143619768341) (lf 3178833) (lf 18143619768341) (lf 18143619768341)) (lf 12617810068) (lf 941365585509941392) (lf 1062978719843958954)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 16980091037) (lf 119311441764553) (lf 17248936113))) (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 16912539772) (lf 31339370061861) (lf 31339370061861)) (lf 56630687948871) (lf 23623090256)) (node (node (lf 1543675923) (lf 3522861) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 119860189937736) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 1071984270166999238)) (node (node (lf 7969822186296669536392) (lf 3359067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1405189058262794264) (lf 14430134467) (lf 15906726061)) (node (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 1794139) (lf 679987))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 14630920282) (lf 128104984289445) (lf 128104984289445)) (lf 8486466157489772093574) (lf 15369789635)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 15638241481)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115755) (lf 117112149942421) (lf 61030076833871)) (node (node (lf 3422855203) (lf 12482723845) (lf 3422855203) (lf 3422855203)) (lf 4765294659) (lf 999920078253867210) (lf 140754200363192))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 116558433779736) (lf 58827831861283) (lf 58827831861283)) (lf 128107668906183) (lf 130307766132963)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 139653278580836) (lf 3288703017) (lf 3288703017)) (lf 16040730831) (lf 61030076801099)) (node (node (lf 10537361557) (lf 3195245) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 1540282755446259734) (lf 17114718415)) (node (node (lf 10773096719422698307588) (lf 16643981317) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 46734143692867) (lf 1135028616360984732) (lf 140754468831420)))) (node (node (node (node (lf 1204357) (lf 141304359002361) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 14362402902) (lf 11745435815) (lf 11745435815)) (lf 8412634141899923931268) (lf 140202699612375)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 109963645616186) (lf 7315234859) (lf 7315234859)) (lf 120410416455883) (lf 1612345298024710182)) (node (node (lf 10330320810210796666888) (lf 3375445) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416508055) (lf 5704933443) (lf 59930565189709)) (node (node (lf 6375858207) (lf 3539321) (lf 6375858207) (lf 6375858207)) (lf 4228341791) (lf 119311441666201) (lf 17248919729))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 10201735192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118210990497987) (lf 23622975520)) (node (node (lf 3422740499) (lf 3309873) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 136352864600136) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 50031738724379) (lf 3277151) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 8043744303020015894674) (lf 139104127639757)) (node (node (lf 270367) (lf 3539327) (lf 270367) (lf 270367)) (lf 4228358177) (lf 1558297154224209946) (lf 2039929))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 15436226662) (lf 128105521225897) (lf 128105521225897)) (lf 40136939708425) (lf 15504007331)) (node (node (lf 10182981046450943836164) (lf 3309887) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819243183) (lf 138552827412566) (lf 12819243183) (lf 12819243183)) (lf 5436465223) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 87650737709102135901454371) (lf 14227767301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 97322144410151951708749891) (lf 999919527894007962) (lf 2072701))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 128107668906181) (lf 125909316706469)) (node (node (lf 10256777031044682629126) (lf 3342663) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686313) (lf 139653412798566) (lf 11879686313) (lf 11879686313)) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 12684894365) (lf 3211631) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 119311441748119) (lf 131407411994799)) (node (node (lf 11611185315) (lf 17046683653) (lf 11611185315) (lf 11611185315)) (lf 46734412161093) (lf 8523604059) (lf 69826438225983)))) (node (node (node (node (lf 1335431) (lf 141304291885304) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 15301927012) (lf 127005338427555) (lf 127005338427555)) (lf 1630279) (lf 140202699579599)) (node (node (lf 270353) (lf 3457321) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 125356808634426) (lf 4094009381) (lf 4094009381)) (lf 129207314784459) (lf 128108608643239)) (node (node (lf 10330428900450345582600) (lf 3490133) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12349390998) (lf 5839151123) (lf 68726792429645)) (node (node (lf 14966595743) (lf 3391869) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 136903762026649) (lf 1153052362330144976))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 12483436602) (lf 92919941079177) (lf 92919941079177)) (lf 127008023060679) (lf 6778806339)) (node (node (lf 10403094675) (lf 3277107) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 10404368998033204142098) (lf 3408225) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 186922681647124) (lf 15906676909)) (node (node (lf 270361) (lf 1106053) (lf 270361) (lf 270361)) (lf 4094042145) (lf 122610379350219) (lf 25233924152))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477220814650114056) (lf 1876069)) (node (node (lf 10537312403) (lf 3440961) (lf 10537312403) (lf 10537312403)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 136904835670185)) (node (node (lf 2214830107) (lf 3506535) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 990909030104334484) (lf 13503584176538181550126)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 15235326147) (lf 139103053766861) (lf 208915598770236))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 8560226109437932765320) (lf 130307497435301)) (node (node (lf 118208171548823) (lf 3457353) (lf 118208171548823) (lf 118208171548823)) (node (lf 1378133375235407890) (lf 138555109113976) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 1712209) (lf 130307900137643)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 122609976631447) (lf 140203773452463)) (node (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 6376054815) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 15704580202) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 1144036915530088606)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 138550948364346) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 131407143526599)) (node (node (lf 119309428007061) (lf 3424599) (lf 119309428007061) (lf 119309428007061)) (lf 3825541145) (lf 14698586323) (lf 13429788191944442740780)) (node (node (lf 12819095703) (lf 3506557) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 1117012018962530456) (lf 1153052362061512880))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 14228267092) (lf 128105521160359) (lf 128105521160359)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 14161240211) (lf 3359035) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (lf 14832771277) (lf 136904835915977)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399027) (lf 121510599237843) (lf 139104127590573)) (node (node (lf 88521156264080) (lf 10200743941) (lf 88521156264080) (lf 88521156264080)) (lf 1441185969645944864) (lf 121510733373595) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3326229) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438747504683) (lf 17046839422) (lf 32438747504683) (lf 32438747504683)) (lf 119310502125765) (lf 1603340847750594596)) (node (node (lf 117108525703317) (lf 3490115) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 61030211084363)) (node (node (lf 4093911069) (lf 3441003) (lf 4093911069) (lf 4093911069)) (lf 104466222637226) (lf 52232641372183) (lf 16040943791)) (node (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 14161633475) (lf 1135028616763703500) (lf 141304224653501))) (node (node (node (lf 1302673) (lf 3440925) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 117659019165736) (lf 129205167022243) (lf 129205167022243)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 14429642899) (lf 3195211) (lf 14429642899) (lf 14429642899)) (lf 12684927125) (lf 114912858317001) (lf 129207851638955)) (node (node (lf 2214846487) (lf 3506547) (lf 2214846487) (lf 2214846487)) (lf 16980091067) (lf 999917878962176150) (lf 17248936169)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 117111747289283) (lf 69825364451415) (lf 141304358887615))))) (node (node (node (node (node (lf 548883) (lf 140754602934462) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 14227767303) (lf 96218610196643) (lf 96218610196643)) (lf 125908377215173) (lf 69825364418591)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 136350717116456) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12175328513094859710530) (lf 1612349146651181126)) (node (node (lf 18143619768329) (lf 3211601) (lf 18143619768329) (lf 18143619768329)) (lf 103366442385556) (lf 1728595) (lf 1071985919098699946)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 136903762043093) (lf 17248919785))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 17046683655) (lf 26940786647049) (lf 26940786647049)) (lf 98530627489893313900199942) (lf 23623090208)) (node (node (lf 1812111379) (lf 3440943) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 125357748158536) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 1071984270166999206)) (node (node (lf 7969822190145161576584) (lf 3391835) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515689) (lf 14430134419) (lf 139104127639781)) (node (node (lf 2214846493) (lf 3441023) (lf 2214846493) (lf 2214846493)) (lf 17114325151) (lf 50033349713947) (lf 203416228479026))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 15301640209) (lf 128105521160357) (lf 128105521160357)) (lf 8486466157489704943750) (lf 15369789603)) (node (node (lf 46731190509587) (lf 3277117) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8707854109071898132676) (lf 15638241449)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 121510599237829) (lf 61030076833839)) (node (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (lf 5033730115) (lf 999920078253867162) (lf 140754200232120))) (node (node (node (lf 1417349) (lf 3326231) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 117657945423896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128106595147913) (lf 128108474425541)) (node (node (lf 47830433718291) (lf 3162439) (lf 47830433718291) (lf 47830433718291)) (node (lf 11215841098488869093392) (lf 128658296356966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 12617996332616565440534) (lf 17114718383)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 55530236715075) (lf 1826911) (lf 140754468700348)))) (node (node (node (node (lf 1335429) (lf 17249067261) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 8412670170696942895236) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 129206509478091) (lf 1612349146650951718)) (node (node (lf 10330428900450345598996) (lf 3391829) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819161239) (lf 5704933395) (lf 59930565189677)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 136903762043033) (lf 17248886993))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 11274616849) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007083520195) (lf 1859683)) (node (node (lf 5570224147) (lf 3162419) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 138551887888456) (lf 15906349229) (lf 15906349229)) (lf 7315529805) (lf 15638257893)) (node (node (lf 50031738740763) (lf 3318163) (lf 50031738740763) (lf 50031738740763)) (lf 16711622825) (lf 1744981) (lf 139104127639725)) (node (node (lf 2214830105) (lf 57349) (lf 2214830105) (lf 2214830105)) (lf 4228325409) (lf 1558295504352788506) (lf 3080313))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 15704342545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 15772442819)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 16712016073)) (node (node (lf 981886983952629915) (lf 3408231) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455803985946) (lf 990910679573217476) (lf 69826438291503)) (node (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 121510733455565) (lf 25502392428))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 128653061865496) (lf 129204361732267) (lf 129204361732267)) (lf 128106595131529) (lf 130307766132933)) (node (node (lf 10268893331) (lf 3375433) (lf 10268893331) (lf 10268893331)) (node (lf 797232803100295312) (lf 136355146301546) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 122610110881991) (lf 140203773485263)) (node (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 6376087583) (lf 210015244632158)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 15435874311) (lf 15503515811) (lf 15503515811)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 401425) (lf 3506473) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 101715094462613) (lf 3539285) (lf 101715094462613) (lf 101715094462613)) (lf 104465954029718) (lf 6107586627) (lf 68726792429613)) (node (node (lf 10671579287) (lf 3416479) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 136903761928345) (lf 1153052362330144944))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 13422362641) (lf 128104447402149) (lf 128104447402149)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 14161191059) (lf 3178809) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 14832738507) (lf 16712016103)) (node (node (lf 87421711769747) (lf 3440993) (lf 87421711769747) (lf 87421711769747)) (lf 16711622809) (lf 1531270608053633044) (lf 16980484301)) (node (node (lf 88521357631641) (lf 1187845) (lf 88521357631641) (lf 88521357631641)) (lf 11806195463340117327904) (lf 122610379350171) (lf 25233924152))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142154248) (lf 59930162520133)) (node (node (lf 117108525670547) (lf 3506497) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (lf 7449731147) (lf 9150634525732254580904)) (node (node (lf 1946378261) (lf 3539303) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 990910679573102740) (lf 16040943847)) (node (node (lf 15235080355) (lf 14630821978) (lf 15235080355) (lf 15235080355)) (lf 13624729795) (lf 139103053766813) (lf 208915598770236))) (node (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 8560262138234951729288) (lf 1062977070778040516)) (node (node (lf 14429659287) (lf 3490121) (lf 14429659287) (lf 14429659287)) (node (lf 12685090981) (lf 139654620758136) (lf 12685090981) (lf 12685090981)) (lf 5436465225) (lf 131407411962059)) (node (node (lf 8117414157133615939732) (lf 3359091) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658900734477227884572) (lf 118211661586583) (lf 9372022478413690945710)) (node (node (lf 15369314469) (lf 10200743943) (lf 15369314469) (lf 15369314469)) (lf 97926681079912863791333380) (lf 8523604047) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 16643981319) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 1144036915530023070)) (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 139650460008506) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 131407143526567)) (node (node (lf 6789122479188201341064) (lf 3473751) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639529) (lf 14295916739) (lf 15906726117)) (node (node (lf 14966579351) (lf 3539325) (lf 14966579351) (lf 14966579351)) (lf 17114325179) (lf 9150562459341049888920) (lf 1153051262549885104))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 14362001425) (lf 128104447402121) (lf 128104447402121)) (lf 7896134315035445444742) (lf 7181459523)) (node (node (lf 945840594210685075) (lf 3391803) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 120407060603027) (lf 3539297) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 119311307530437) (lf 9298226494919463764140)) (node (node (lf 1335331) (lf 10201636888) (lf 1335331) (lf 1335331)) (lf 1441185969377509408) (lf 122610245066907) (lf 141303956054201))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 58827026571307) (lf 92369177608216) (lf 58827026571307) (lf 58827026571307)) (lf 128106595147973) (lf 1603336999258325028)) (node (node (lf 14295441557) (lf 3178821) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 61030211084331)) (node (node (lf 4093878293) (lf 3457387) (lf 4093878293) (lf 4093878293)) (lf 104466222637210) (lf 1540282755446358086) (lf 17114718439)) (node (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 15235375299) (lf 995415378645057692) (lf 141304224522429))) (node (node (node (lf 1433745) (lf 3490077) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 14429708439) (lf 3244363) (lf 14429708439) (lf 14429708439)) (lf 12617973924) (lf 14027448525) (lf 1071986469458690250)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 972895731106496662) (lf 16040927441)) (node (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 52232909938719) (lf 141304358756543))))) (node (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 14228185172) (lf 11342766243) (lf 11342766243)) (lf 125908377247941) (lf 105785658223678075989245982)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 12175328519692063703115) (lf 1612349146651181094)) (node (node (lf 31338296188951) (lf 3260753) (lf 31338296188951) (lf 31338296188951)) (lf 12819308711) (lf 5839167571) (lf 1941613)) (node (node (lf 4228112407) (lf 3473785) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 119311441764505) (lf 15906709713))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 10920724719606218145828) (lf 17046757502) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 98531217785703672605851654) (lf 193520355377184)) (node (node (lf 3422724115) (lf 3178801) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 126457259802696) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 1044962122311188646)) (node (node (lf 7969822190145161560200) (lf 3440987) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515673) (lf 14698569923) (lf 130307900350669)) (node (node (lf 2214846489) (lf 3473791) (lf 2214846489) (lf 2214846489)) (lf 1144019321196232862) (lf 1558297154224275530) (lf 1859795))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 15302008932) (lf 128104447385737) (lf 128104447385737)) (lf 1646665) (lf 15772475619)) (node (node (lf 46731190542357) (lf 3309885) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 1695823) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 121510599237781) (lf 69826438324303)) (node (node (lf 3422871587) (lf 13422362629) (lf 3422871587) (lf 3422871587)) (lf 5033746499) (lf 999920078253801626) (lf 136904768684216))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 119856968712216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 119311039013061) (lf 128108474425509)) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 122610110882003) (lf 140203773485287)) (node (node (lf 11342749859) (lf 16912449541) (lf 11342749859) (lf 11342749859)) (lf 46734412128323) (lf 6376087639) (lf 139104060407996)))) (node (node (node (node (lf 1597573) (lf 17249067257) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 14630838362) (lf 15503532199) (lf 15503532199)) (lf 8412670172895966150788) (lf 140202699612367)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 117660227125306) (lf 4094042157) (lf 4094042157)) (lf 120410282221763) (lf 13208364209366475784230)) (node (node (lf 10330428896601853558792) (lf 3424597) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12752191654) (lf 6107619411) (lf 68726792478797)) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 136903762026697) (lf 17248886961))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 11275477032) (lf 97318121824421) (lf 97318121824421)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 3422773267) (lf 3195187) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 50031738707987) (lf 3342687) (lf 50031738707987) (lf 50031738707987)) (lf 16711622809) (lf 46734814781461) (lf 16980484325)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 12765570287405265141786) (lf 25233924152))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 15704662122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 10268876947) (lf 3375425) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 16712016041)) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584825526706189451290) (lf 990910679573217428) (lf 13503516619794991923246)) (node (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 139103053766869) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3490073) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 118207768879251) (lf 3408201) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 16040845519) (lf 130307900334283)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 122610110881943) (lf 140203773485231)) (node (node (lf 15369281699) (lf 1187847) (lf 15369281699) (lf 15369281699)) (lf 55531042054213) (lf 6376054863) (lf 210015244632126)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 15436144742) (lf 15503581351) (lf 15503581351)) (lf 56629748359235) (lf 1144036915530088654)) (node (node (lf 663569) (lf 3522857) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 128655343566906) (lf 7315365933) (lf 7315365933)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 119307280507029) (lf 3359063) (lf 119307280507029) (lf 119307280507029)) (lf 12752044182) (lf 6107586579) (lf 13429720636300764741676)) (node (node (lf 12819095707) (lf 3441021) (lf 12819095707) (lf 12819095707)) (lf 11732696719070832476190) (lf 1117012018962530504) (lf 1071986469257216176))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 13422960712) (lf 101716705222823) (lf 101716705222823)) (lf 127007486173379) (lf 7181492323)) (node (node (lf 10403111059) (lf 3211577) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (lf 15906480331) (lf 15638257865)) (node (node (lf 102815008792731) (lf 3473761) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 1531270608053633044) (lf 16980484269)) (node (node (lf 88521290514576) (lf 1089553) (lf 88521290514576) (lf 88521290514576)) (lf 1441185969646010416) (lf 121510733439179) (lf 25233924152))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142137864) (lf 59930162274341)) (node (node (lf 14295408787) (lf 3522881) (lf 14295408787) (lf 14295408787)) (node (lf 16040452263) (lf 138553095848026) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 1925227)) (node (node (lf 4093878299) (lf 3359083) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 1761367) (lf 17114718443)) (node (node (lf 15235113123) (lf 15301640197) (lf 15235113123) (lf 15235113123)) (lf 14161600707) (lf 139103053717709) (lf 208915598770236))) (node (node (node (lf 647199) (lf 3244315) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 109962437656616) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769480) (lf 1062977070778040484)) (node (node (lf 10671546515) (lf 3539273) (lf 10671546515) (lf 10671546515)) (node (lf 12685090965) (lf 139654889193596) (lf 12685090965) (lf 12685090965)) (lf 5436448841) (lf 131407411962027)) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 122609976533143) (lf 16040960233)) (node (node (lf 15369347237) (lf 10201653272) (lf 15369347237) (lf 15369347237)) (lf 117111478853827) (lf 8523603999) (lf 1720444884026638398)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 16644104312) (lf 22542605918217) (lf 22542605918217)) (lf 56630151012419) (lf 1144036915261587614)) (node (node (lf 1712273) (lf 3391789) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 116561655005256) (lf 12684992683) (lf 12684992683)) (lf 1053955576194228418) (lf 127008828350631)) (node (node (lf 7969714099905612644488) (lf 3490135) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639513) (lf 14295916691) (lf 16980484331)) (node (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 1117012018962432152) (lf 811091))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 14362484822) (lf 101716705222821) (lf 101716705222821)) (lf 8486430125394151096454) (lf 15504023779)) (node (node (lf 1220629) (lf 3506491) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 128108608430249)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487979) (lf 119311307530389) (lf 1957999)) (node (node (lf 2617548835) (lf 11274616837) (lf 2617548835) (lf 2617548835)) (lf 1441184869865881632) (lf 122610245001371) (lf 136904835801273))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 102264782405656) (lf 58827831877675) (lf 58827831877675)) (lf 119311039013063) (lf 13134568224772871192612)) (node (node (lf 14295474325) (lf 3195205) (lf 14295474325) (lf 14295474325)) (node (lf 3288719405) (lf 136354743648356) (lf 3288719405) (lf 3288719405)) (lf 14027448519) (lf 59930565173323)) (node (node (lf 10478020867438799962132) (lf 3539307) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 855787295844155546) (lf 1540282755446358038) (lf 16040911055)) (node (node (lf 55528357404707) (lf 15704342533) (lf 55528357404707) (lf 55528357404707)) (lf 8338874188302428700867) (lf 1135028616763703452) (lf 139104127525053))) (node (node (node (lf 1695889) (lf 3522845) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979639883) (lf 1892455)) (node (node (lf 7895918115861830975622) (lf 3260747) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617973908) (lf 14027448521) (lf 1071986469458690218)) (node (node (lf 6375612447) (lf 3375481) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 999917878962077846) (lf 16040927409)) (node (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 69825364451407) (lf 140203773386943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203706269886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 14362001415) (lf 127004935774371) (lf 127004935774371)) (lf 7822338331541218279556) (lf 122610245099727)) (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 113813212455107) (lf 13208364209366475784230)) (node (node (lf 18143619751945) (lf 3342673) (lf 18143619751945) (lf 18143619751945)) (lf 12819308695) (lf 6107603027) (lf 68726792478821)) (node (node (lf 6375596055) (lf 3506553) (lf 6375596055) (lf 6375596055)) (lf 4228341807) (lf 136903762043081) (lf 17248919761))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 10200743953) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 113812943986883) (lf 193520355377184)) (node (node (lf 1812127763) (lf 3211569) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 128656283091016) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 1269787) (lf 3490139) (lf 1269787) (lf 1269787)) (lf 2039993) (lf 14698569875) (lf 130307900350637)) (node (node (lf 2214846489) (lf 3506559) (lf 2214846489) (lf 2214846489)) (lf 4228358201) (lf 1558297154224275482) (lf 1851602))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 15435874321) (lf 101716705222793) (lf 101716705222793)) (lf 44535120453701) (lf 15504007363)) (node (node (lf 10182728842672787832836) (lf 3277119) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (lf 5436465227) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 3422904355) (lf 13422862408) (lf 3422904355) (lf 3422904355)) (lf 5570617411) (lf 990912328639266970) (lf 1153058409375531192))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 96218878664867) (lf 125354526933016) (lf 96218878664867) (lf 96218878664867)) (lf 128107132035269) (lf 130307497681093)) (node (node (lf 10256524826167014998022) (lf 3227975) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 10805813397) (lf 3162479) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 119311441748167) (lf 131407411994831)) (node (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021443) (lf 6376087631) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 17249050873) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 15301640199) (lf 11745419427) (lf 11745419427)) (lf 8412670172896167501956) (lf 140202699612319)) (node (node (lf 139273) (lf 3424553) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 119859250413626) (lf 7315267629) (lf 7315267629)) (lf 129206375243971) (lf 128108608643271)) (node (node (lf 10330428900450345598984) (lf 3473749) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12752191638) (lf 5839151171) (lf 68726792478765)) (node (node (lf 12819112095) (lf 3375485) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 119311307448473) (lf 17248690353))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 127007486189767) (lf 7181475939)) (node (node (lf 10134659219) (lf 3227955) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 10404224882845128286226) (lf 3375457) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416524441) (lf 186922681647172) (lf 15906676941)) (node (node (lf 270365) (lf 1089543) (lf 270365) (lf 270365)) (lf 4094107681) (lf 122610379350227) (lf 25233924152))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 16643981329) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477224663142154308) (lf 8634112179769926238370)) (node (node (lf 117108257235091) (lf 3408193) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 15638012073)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 972894631594852500) (lf 13503584176538449985582)) (node (node (lf 15235063971) (lf 14362386518) (lf 15235063971) (lf 15235063971)) (lf 14161584323) (lf 121510733455517) (lf 25502392380))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 10671562903) (lf 3424585) (lf 10671562903) (lf 10671562903)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 8781650092566125297862) (lf 130307900334251)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (lf 8389107757) (lf 119311441649815) (lf 140203773452495)) (node (node (lf 11611218085) (lf 1105937) (lf 11611218085) (lf 11611218085)) (lf 55531042086981) (lf 8523604055) (lf 210015244501054)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 15704342535) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47834058006599) (lf 1004422578034032798)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 136351925076026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 119309428007063) (lf 3408215) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 14430150867) (lf 13429788191944845393964)) (node (node (lf 14966579355) (lf 3473789) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 977398781112287384) (lf 1153052362329948336))) (node (node (node (lf 581639) (lf 3326217) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 14227767313) (lf 128104984289447) (lf 128104984289447)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 14161207443) (lf 3326265) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (lf 14027432133) (lf 15638257833)) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 186922681532436) (lf 139104127590605)) (node (node (lf 88521290481808) (lf 1187973) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969646010400) (lf 121510733439131) (lf 141303956185305))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 114912455614661) (lf 1603340847750594628)) (node (node (lf 10537345173) (lf 3547567) (lf 10537345173) (lf 10537345173)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 61030211084387)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 52232641470535) (lf 16040943823)) (node (node (lf 1017906985415508131) (lf 15301910628) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 15235342531) (lf 139103053717661) (lf 141304224653533))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443753096) (lf 1044961022799544484)) (node (node (lf 118208171532435) (lf 3162443) (lf 118208171532435) (lf 118208171532435)) (lf 12416491669) (lf 12396576851988690042896) (lf 131407411765419)) (node (node (lf 2214846491) (lf 3424627) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 999917878962176198) (lf 17248936173)) (node (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907571876035) (lf 52232909938767) (lf 141304358887647)))) (node (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 16912449543) (lf 26940786663433) (lf 26940786663433)) (lf 56630687883331) (lf 6376005665)) (node (node (lf 1204243) (lf 3457325) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 117661166649416) (lf 15906218155) (lf 15906218155)) (lf 1053962173263995074) (lf 131407143297191)) (node (node (lf 7969822190145161576596) (lf 3539287) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 14698602707) (lf 15906726093)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866527) (lf 1117012018828214424) (lf 811059))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 14630469649) (lf 97318121808009) (lf 97318121808009)) (lf 8486466154191170060422) (lf 15772459235)) (node (node (lf 15944596496403) (lf 3522875) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468967) (lf 119861129461846) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487963) (lf 121510330785941) (lf 69826438324327)) (node (node (lf 2885984291) (lf 11275378728) (lf 2885984291) (lf 2885984291)) (lf 1597507) (lf 120410684874907) (lf 140754200363224))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (lf 114912455614601) (lf 1603340847750348836)) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 138553766936676) (lf 3288719401) (lf 3288719401)) (lf 14966989007) (lf 59930564976683)) (node (node (lf 10805813403) (lf 3178861) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 1540278906820018198) (lf 16040911023)) (node (node (lf 55528357437477) (lf 15704563818) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 1135028616763637916) (lf 140754468831452))) (node (node (node (lf 1302663) (lf 3359011) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 126455112319016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979607107) (lf 61029808365639)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (lf 12349374612) (lf 14027432137) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 16980091053) (lf 999917328870719638) (lf 17248936145)) (node (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 117111747322053) (lf 69825364451359) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x231e425896b118d32460f986c30ce9318e39a8c5d86fe1f8262cc41b0d05313636d834a986b14643d34bad8c7e1e9a581c1f30d8618fc38d86749123224462689e09223132c61a484f804a008429b482380ee208c42748919606038444881051222318a5d3c38518a924465d68c0717160c644de820d13b231641c28c5d13820da448889c90b1a271420d8c91105e267462a8ba69923009400f88eb08a131761c2839b18ba27a2647cc55190f26744178c0d925e188a5d6c3170f8a2e2c5d6831913792eb6012801f183e1aec4e28bad13b122460708b03190e06c4010801f022221ac414889111e23032645c50d0bca169a643c1b1003e00840888869104e2344432882f133a301c1c283b718aa27a4404839b13ca0da44e04c33828a1722581c9cd01c2321c0828c3318922c0c2c189c9101a27a43db8317063226f46458b8a987f30fc29b4c8d9216264c4984c8b804a008440789e50a6e2424485890d105e2094413899d126226543f686290f9e1f2c39e84f106c61c143ca822d05f52c0e4d989ad003a0c644de8c07171608241028b030af615e4274819d011532261e5843c990f273407080250042007c0d8811110ce21a44128827121624cc6428b7d0a6e2722642c5e30c45320e3a487ea990310442bf4c7f904a242c29b4c7d864e1f1263dc5e30fdd31e60d8811098ef0de43f24c75828a0d82639c72f00d522564168894911f260c4474c71978e24f2637c19d05a60e92636cbd3170131ae0128023177131a62018672985f1ccc6174c63862e009400f8319137a2e2c10687c113b21b444e28bad98c6106c5d68950922324446044c6796162432632c62d0d05318e0fc820d0da21b1c4ec89c513aa318620d8c5f8c5a1a2262ecc55133a20bc4978c5b8bde188a62cc80f13c9303e10686a2981b0094011801f17160c9c0fc87c1181e089c60689c498af0e6c1ad4c558bde1fba629c61118a31dbc3ff4c4d83623132627c4310d41313618e8021003e0444625c86d1056261c3d74c49870a301a623c623188b1fac621cbc7125d2f764008bdd10053106169808a98670c5c18c8c33137930fe4868629187b209c499491192221f3c415899896672ccc4ce4c3b8bd2188a61cc3270f8530de2f98627186b13343f54c0f8046007c3688c0e98671b343e04c31932624fa617c73500d530b64c38c2b927221b2614cb85125d309e36587be984b1cfc3464c23904e2602438c98b10e130864c0898311a1307e3688bcc983b1fbc26c87ec908f01dc098884710e726344394c1b8f5e2f243f74c198ab6135c3f54c17905e30564ce87ee98270de41ad4c1185f219e2607c2271379302601280211811303622889bd083608344ec4c0b880a01aa604c5050a65301e193830e980b0da43e74c0390522242600c607092e17225ffc3f90a952ff639c806a97f71d6c4004bf9886e15fa5fbc7cf17eb25fc5f9c99313212fc641289910f9d2fbe2c187c497db160c3e14b99804a00845cc4beb8d661efa5f4c5170af52f9e2f487ee97272e4c1134bb7976e22425f2c60b0afd2f8e0f982fa97c312642e44bdf8eb61ffa5eec6130ec6022a5edc72d0f352f664bf87ae97af0c8c1884bd5905624425e9c53317a3250c4b8890e979f264c4854bcd86621f125e5c72d0fc12f264be8bc7933e26725e0c62d17812f163418bc3970a25f25e0c0250046196c5dfcb550f612ef6304857e977710643414bb98c5a196a5dbc97113092ed65c8899c911325ec44448b9905e22e25d9c6b50eb61a9a5d8c431172d2e4e5c98890975f100c23b4bad88a223ce41588f297571c8c3f04ba98b1a1efa5d3c80d13d12e96210855b09b21a0a5d1c9191306268a5d0c4310d492e7e4bd88e6973b18d43d145f78a1a17dc210855a973710443414b998a0e14ca5cbc5170b0215ea5cac8f1172720a44c287b0972320bc5c7c97d0f612e363ad879897170c9c1884b8988a2132422a4b87884218d43a08682970b267c4a44b83897a01aa5c0c3ed0cb52dfe316865896c312cc5b04b7d8a2e160c2bc42b18562098a5bdc3c3094a12041f98b7991ee262c46d4b778cee19d425f873100d52dd633b8675097e101a5b5c4eb16d52dce13c870296e31d4c3814b6f8c5e1c1c3714b6d931e25564cf895496d70b5c0454b69901a1ffa5b3c64900352d9631786e896c709cc1b04b61896a1f7a5afc26906b92d76405880296b7190c3d34b5990162d5e3b087fe96ab24fc5a9c99312fd2d464b8894e96232c440034b4f817a14c25a6c39f0c26201a5a5c80b0ffd2d264058800968f05142e14b45882213ba5a1c82912852d061f6852e967f15742988b3d9666245259dc4c10df52ce638e86fa966f19143d34b358a5e2cce4178908966317440354b2f8dfa1c0c15584b500d52cb640587e096571c743f24b298eaa1bf2593c80b0fbd20ee423881980b2206441d4b259026001a591c64b09321c02590c64b0c9a006a58fc00700b2204c4c58838963b21144c58900963720bc20d89490d052c6640587e2962f1cac394806a962b125c30685c0962710c42bb4b1180ee205c4c68846961f211c03b4b0d8f962c2e4138994961325cc4cf897c960f0f441e686fa960b10443444b038a42148c00d4b0181e615ea57fc20d0d492bf60f282fe95f7036c2a74af981b60bfa57bc029016205840a3807900d5) (ReplayFast.packedGroup 6 0x76417f4d799ae20c9c5284d778136025c366825496172c2c4a04d75864e0bea6b9c09b012e34ba6b8c53d1a6720946684af988361a22343c73f0d0914f652689910d0e28b429e8a5115f234cc1928a2906c60c5c3d88981104e23444be882f129218bc6b18a5506f228c40d883b7077a0e141c5821b14b2202c400873d0eb635be3428a489a672be46998325145134ce0ec83010a7a294457c83170f62261c415886d017a34cc63c4d6d8e1235a61f586569abf0f8c20984509a671a1c5168af91026293429e8a51062e1ec44c3882b10da02f46af8981104e24cc46889910446040c1dd8d691a6535ae2878b249ad30e1431185e30bde2d7452c4d618bc617026afc3171ab306c40854af983b20bec0ec8687145a356457c8a290a7a357c528481d8a2220726acc53d1026242c51c85050aaa07642cc85311aaf02f4642c32505fd207617787a2902728f46b083251322293469981d9127e1a1c51681df03b614f451e8d61103a28e45148a511216293403e805f00b626dc6ac80bd01be005c04f80b3016212746ae89ed136602346948981104e24cc6ab83e7000e204c40a883900b206b42988507148232142e44d59949a24fc29e8a510d0e28b40ec81df147a358440e8a391aba28a418b89ed136602346948981130e209c41588d110da0c041b18d5906f203040628a31036201641db83bd10720e241118815021e216c074481d945228f45168a510b0228d46948981130e209c41588d1126621b440e4d6787be15426b1c7070f992076020831713da02340d88111021e02f4050830106c60edc1de818505be03a442f881d109201dc27986289ac3242c6b08a290b12161451a8a3907da358c05e85369acb14242858b1e9ac7026404b80f3023535863438a2d0a7a29440ec82fb1abf35546acc3631ab13576317870907de195a6acc31f03621ed44c08987104e20ac468886d077a088c0884d578c5e356229ec687145a076c0ef893f12160764526862f0a7a0c9c6ab8a3d0b16160c5148a391ab3195c38485370a5e14246a84d579aae356451c4d5b8d66203c3e04d59949a18bc32b87050e0e29546a4854505fd355e28285331aab02f417f4d13813a026c689453d8d0e28b40ed81df1216351451e853d146a16342c98a3914520fbc1f385051aa214c26a9c32705fd35464f689b3011a03040628b1e8a7b351432a8687132207641f68a39064e14f26a5c49d07b61e9a29ec6510b2201ec03c89f100be01746a5873b05fe203c29e80d501fa0c443e087a70d66353e0e982169a9b1acc69f4d4b85fe0bec2a283631a921f3452a4d49901e1f7a6a3c07b00f20de41d288090fbd35162c38583146a0fb451c4d43870a0c52443c007110e205e4c688169a8306c41de4d35835e20ee41d80768d0f07643438a490136025c69a4d3f813a026c02f805d0eb62e3469ec73b0f2934ee148828b077934d635b820d049d1a1e0ec8d350d0d34e637486e5094e120269aca4d06462644317809b012e092c12a81f90f6e29443d5897d105e2524342873f14b2202c699ca551a631c1c3e5468783b22934317809d0136025c34387050f2e1e6c39e86cd14a20c8c12581f91a71045e08b859e8d0f24fc0ec8a4d0c5e195c1ef8687146a0fb451c8d3114a234d46994d398d0a252469bc82f12fa1eaa69ac317063a2be45144d33949a18bc0ec83df0d0e28d41f68a391a62294404d80970f6225f44c0882f104e25244998323049607e434286890e7a1cfc20d844714b228f42c28a290ffe178c0d886269a63026c04b86cd1a5f0cac12a4687813a026c04b86cf0f32093c23882550e7a07e420883170d0e2524417897d0f620cac5284b8d813a026c4058b8c9a5b141c2974d2b90720162694c3170f61349e317875b1a4b1a0c5244d198bc617a468c4d239a1e1f3a690cb0d1301347e35e831f145934761f686569a37335c32b4d198b8229025e9cbd30cad345e1ef8470964b20545924d158836156a688cd11130d344e382879a9a232f542984d0f932a209c4c087ae9a1b0fb432b8d0b961a2502684c3ed0cae341e5e8852e9803147c6004d0580ee1d34426892b12d9340e12e82610b4e1694094812d08fe11ec58f48f7931623da680c3cd0962103267fc1cb06120bfa67ec5190b8533ee3f187e10bae30ba67cc62d0c5e2b943a98aea99ef08341294cf5897612dc3394cf38ebe08443514cc78872331a678c4bd080d33be29084370d4215fc3af875d01f6022a676c4bd081933ae3af879899d3017402f809d0e761e6a673c63d0ced3396020811099c72b2c2c18abc99c3147c2e485c10afe02d42e9814699bf15e422e857e9663174c5984cdd885e1a8266dc7a50a9d2fa62c28be896a72d4c3d84cd98d6a1a8a66bcb550f553356485882519a724c43114cd192fe1eaa667c2050621333610683109997268c664cc230f5523c64b888f0998f1d743504cc58e0a19ca661c213062133062f28622997f277438389d498ff1ebc63f897e997b0adc1dd4cbb979e25fa65cc2a700d532de19987c2996b0ccc3e04cb383f20c42658c82f195f24542ad4cad8f9632ae5e3898e9953162c3e24ca7992e1a225e5c363179532963aa8b68994717bc62a8ca19746156a64fc9831231327659e855a9937267c48a4c9985fa0a9c17f4c97970a24f264ac6b30d7e324e4ec8c6b13a9)) (q (ReplayFast.packedGroup 6 0x191c5b34def8c7a1e9a6f2c099012e0c5c18e812314512cfe51c8a3d1bca294459f85e30132025c6f68a290246047418b80bd1b1336243d74ded863a37ae0d887af187b188c61e8980993b32746d64de580fa01e402f805b0c3a17844048c389a3f0cb45144b3f9472178c03e807900be016c30e85e1167e29444048de4967f28f40708b3f017a347a6f3cd29024937966f28d1f1872294268fc0e1147a14142ae8915105e24244be852f07be379c00b80eb145234a468f8a3507da291417f81f3145a37a618f87b09a3f027404b807d13e211dc23784431a3e1ec26f3c099012e01e44f88ddb01f937960708a3d017a2cfe2828b3e9bc7017c02d85af0bb5378664d897c9bbf02f417e4ddd80f2016c05c81489bb70c940924dd98132025c6ebc11d060e04926eac09d01361d5438e87969ba7293431783b3105236a432c893d105e25246e68651013a026c04b805f136e203469f879914921cf43418411083628d42c68471081a0f3c6de4dd1870a373e0708c069b9b29645268829076618bc328809d013617bc6d48659127a20bc4ce8dbb0f321cf429e4dbb813a026c02f805d101e1fac39d8d278e7a1e52414c3b3149a18bc4148a590d96349c51a8659192e35da414c7b707662934317882914aa1c1c32c893d105e25246d1c6cb1b4628d2414c7b7076629343178dcd0cb21c143ef86cb146a2e0451c88290a7236ec2868a409b9b24f441786cb0d6628d45248db70a0614142868a391b7629026e5c5050a5d37260e787a69b8f1cf43414dc58e7a1faa6e1c41108e136d61958db49b8317342e04dbf98e219626ddc591145228d44a183b30ca2293402f805d136e20346dd873b0b9a15442048dbd87a21e9a6ddc62f013a026c3cd87970d9a1acc39e8a2d1492010420d8683129220bc475893d08a219641ef87070aa2173452a4829876629343178d13105229642f78d270cb224f44178915133a1574070830f1b730e143f74d27949a027404d807d00f61c146d487b70d661dcc3cb48299a260ecc526809d013620343e086b31492106c6db882f127a2dfc38287070f2e295439e8b271a4e17344a78a411052179448d855a9b6f106c4068a4d0c5e24544a4855b0d06178c39e87fe9a2719441d98a4d0c5e027404d87bb0f7a344c3cc86590e7a24f44178949133a14f452c8d3f1b4136d604d809719ed36ce19583109b531c1c6d98a5492870ecc526862f017a250c51480db147236a42c58593147a28d428283ed18d936ce4078d129b53294452683b3128628a406d8a390c5e36a451e8589146a36c666b8b809b5329444a18a2901b602f451c87ab1b1325fc412890b1b59250e6c489431b5136be19887c09b5729640d88daa9b5b14142984dab8bde311a6d4ca4d0c5e0ecc52a8da79a1619626d2c1a70c4d368e02f805d0ca21cec526862f013a026c67487970d661cf46d0cc591491367e69087ae9b3b20946cdc9910f95366604d8097062e33da6c9ca4d1adf18bc6a6ccd70cb1250e4a1880b0ca203fc6b789431a9a016c4db87e30a8a037c00a80170166364c3d34b098f462c243d84d938c9e34fc35a859e9a9b016c4db88090fc6151406f8015002e02cc3d38d4d0c9d35de3598d771491250e6c98d6f1286361c3f14d9784261aa26cac2130d49361e02f805b1b29250e526862f076603fc6b78d891b2602f403e807900be016c4db87e30a8a28e406f8017016602c424e85c90c3a361c5288d45128536562a285da9b27361c4078a509b0f361c6c483b3149a18bc32c4d899ade03fc526807d00be016c4db87050e0e29546c4880f14a20c740d887af1302209c49987e50a8a176c31180df0b32147c2f180170162364624e85c89b1335bc3828a4d0e0e1f8452a4d6f81fe02f4526862f013a026c02d89b706c635bc5288d890e0a1c1c52a8379146235e44be897f130220bc41288271292242c4688d8f14b2202c59387970a8a1cf43ad8a3901be292429880b3015e1a0c2828507082228f45de8a409b1f0c746c6c38b1b1706c41db4d899ade29441d98a4d0c5e19646c3c93f104a25fc6bcc31d0f6135be07f80bd07662934317805b136e35bc51e85831a8a28e406f8015002e02cc6bc89438cba250c414890f0a6d35e63288a4d013a026c382870714aa203c3cd86b31b0935be1b180ff0ca2027404d805b136e35bc6bc8705101e1e6c6a486b30a8a037c00a80170166361632787a69b0726a446ac3b7105b20b446a4d7986c635bc4078d789b031dcc3cc4d79876629343178d790cb224f4417891512921b2c51a8d810d6629226c0c41b0d121a0c0fc873d0e7e29643ff85e30ac235fe0708b8a9af30bd43e04d77883635c639f86829adf0ecc526862f14aa1c1c6b189951a8f209c4a086588d2b296429ec5ef0fd50ece52681d90a7a209443388cf129635c45288d791aee28b434a82ff05f602f41b183791afe295451e87071a8e28a418c8d5901c20eca6a3c5910b2628e451a850507da14cc63387d28d2b18bc0ec8d77145a027404d805d00b635ec05e8d7f147a360451485910b26045451c8a350a0a0fb4299890f1052250c32b82fb0e0a2e2c18783831a8e07e43ed87970f821cf434a8d6e9b0328b46bd80bd03b20c646ac80e105f60d8c1d9c30f070a06c418c811104460eca6bfc5870b1628d45148d7d8362010418c81109af7) (ReplayFast.packedGroup 6 0x1cf40d887b5130a26044c38971130624e44a7893310da1a0c314844b021d366618f8d99145939ae51e850d0bca28f4070855d122a267c4978e6b1cdb38445144e6b92fa1644734c7ab14a1399e3148e65927224da6ecc53f0a2e376451e8a291cc317946f64b138a2e2c4a412c39b1049397600b81451b212fd62378a348deb1bd43d34825904a209c02f805b1016177c2f0851917ea34a63aa880697eb0d6403d805d04fa07543d34b6d96da1b92417cbf50fa91a4e1fe86730d260f72412c05b00be1f6c2f085df0a3229541b18827100e1e9c39e880d14a21d6c3e7898f132220bc412894912fe34a4524862b061a07e43424e598132025c19985911c7d394e1808e5183b219626d1c5030f4d2cfe72e8622904f178c7298e51104e20345288ded14522cfc1928a551bda28a43d5897f104a2644614c0db05fa20ae1b187ce904f394c52a8e51105628f459f85e3013a026c02e805b1cb2294461486b30d7e2924522862d1cc21f3c4c78995105e209c4a489411b461d54400879707361c141c1865903b235d2730cb3f06c60c9c61c854505f930a604e809b0f7e1e642c8858d0e7a1d6c72b8a29146a29240d8841b0c4630a43414e5994aa027404d8e610e7a1d6c3aa8e571492293472c879b0e0a398e3e58d339a662642730c7ab12fe20944c887cf06d228c472fc39b100139663d5897d12fe20bc412894913221a0c3e5841b1cb1397664d892e9cb729343aa87969cb31c1c51a86c11489395e3ad8755149218d45264e558d6a1b04524862d1489394e4158b3f00fa01e42e686169ca320ac03e80790c39392e04e809b1c9538fe06d812490572cfc71f8a511c4e20aa727ccab0f9d20ae4158e3f1c9b1ebc5284e4b8f361e643828e498e7a391e3e58e3199561faa415c82b1c62295471f8a590bc6027404d8e4592fa25fc4178825133a26443f587cb0e7a1c14721c8110f2d39061b48a309c7f20ac52c8b3f0bc6160c71a8a29064e1f1471ec6cd0d9628b451a8041063206c4311892f126620bc413899d10d21fbc6e8810e9c77188c71cc7cf1c6f2fcc4984e358132025c0798e33865a048a718cb3f00fa01e42e6861a9c5f18d43414dc78822371a716c0d5060138ae28b807b00f227c402e805b136e1e9c5ad863f0c8209f400d80d501f202ec0a5839b1c530de41ac4e278132025c18b831d145203cc2c281229057016c02f86090bbe2cfc2f1809d0136202c6ea882b165a1e6c3cb873d0eb6389c5244be981e62fa2713ca4d0a2e389c52885830d7e1b2c71487c29c4f145c6f68a290b0a37b451486350f5625f441789490d0610445804e0581b628a2415c05b00be18242ef880b1baa1c143968a451c4e29446c985e30132025c4158ded1c09388e1d486229b270ecc6c9482b862e016c02f86090bbe1cb45228e2714a2202c6ea8a4d0c5e1c1459f8517013a025c7118e1d171a1cf452487ad12fa25fc4c3882f104a20ac4a4893f10da1a0c32b841107be11d42bd854f146a038408980bd089204345144e23862e294438285170eea1eb4400897d12fe26044178825104e252449f88d10cb20e1418b83070af61e9c208868f1492388c34486cf145a086c1dd8325036228a2713c05b00be18242ef880b167e145c2c187bf0eea389a714c05f136e0bd43d3854f07a21022713c7bf0d661b2c3e18e231001389670087a69c4701f44f883070af630563d383d708792cfe02f805b167e305430485da982b378c59f8a390bc6017c02d8a590bb6147c2d885b3102a305404d809d0e3a1e5c39e8e23105e26743f98385071628c43d386f506c1388e497897d0f56294431181b1145238862c58cb6982b387c38e807b00ba1f6c3bc880f0dfe1bec52881d50f5609ec4be835b105e0e1460a4e1f8e3a027404d8e1d0e7a1e6c4078a5117b7332c3f54815949a29644f689b3011a2f6c3f587ef0e7a0b043a2873f1492386c52887ab12fe26044128827121624fc499862302f601dc42288151072387435586b5148a28d43178d5d07da2e0468e85370526055c02c4e1d813a026c3cc87d70f29386e04e809b101e3516359879897b7027404d899d134220bc412893d12fa1eac528880f1a8a291435f8bda9a8b1b5404e809b00fa01ec3178d450d961acc51a877307da385c3cb4d458c5e1b542aa8da90f7e204c6a2865c9c330d6c5184e178e0a195a70ac4310d72161c23a4e138b0e1f12708c1b10c45383e4d18e0d93062532705c9a717aa14ba704c71d0ee51b864908973133a16943d187eb08f218ac370873d0df62932703c6450df538165148e0381e6048a6fac05b136e03cc07c80de9bc7017c02d85e0967f01f403c861d00be016c2f08de300f201f430b85b3167e178c6fa4e01802a005c3274df9922e264c4ba4df58f4e28f46fa8a51101237e459b863d148a20a46fec3270f8137e651c8a3d0a0a01f44f889b7149237e432086430886006c6fe8a350b2e106c2ad8915105e24246d680bd1bff03ac05d4dfd813a026c04b86c508e2199c3cd4df9949228e451e8a451bf628d43658df89bf7141420d8b3d87da156c59e852e9bf3027404b8df707ae0f442384df7813a025c03e89f100be26dc221840d08e137d651c8a3d0f5216643d585050132025c4be897f105e209448a890b0aba36b40708df3817a0c9408d4df187360d825b3c9f1136e))) (q (q (ReplayFast.packedGroup 6 0x26dc4f88ea48deb352c52c8a550dc2147c04e809b00f601f43d7897f1302264c4c1899113461f2c3e7870511ce0d8c3cb87730e7a1fb41c28c0514621bd41ac48e7813a026c38287970f361d4c3558a4d0e0e2912424c1590c451a66370851f0d31204e3708a3d0a3e209c409857f0af2212434cc7a70d1e1a6470e48498dc2147c4f8807d1092162460a48499492104437085cd0f52147c514859f1af211844c28e1d12e21e9c39e894f0c561a0a409c6e10b9a28f46a5851f136e27c407c8df501e628a440984111092239c3ed8e7891cf292452c8ead063a1ebc4c28971129e1a0c3168d8f1489212637088158a3e2052409ca3d01f21b8428f8813102b2d9c3d34813947a03e4524884901e61ea437085cd0a3e209c2bb859f1472205440948498dc2352c52c851f136e27c439f8e571499205604e80970f3a395468b8e9290271b8451e851f1a9629642e68a3901e61eac4c08983134626144b8894f12fe264c49f8a490f52209c2bb859f088a27b4046807b00fa1a0c3428eb7102a1dcc2fa85f31c3a1fb436082bd148a01dc40988490cb625ec1e088e708453ade370851f01f226dc4f88e5796421e9a6a5c6e10a3e209c03c807d00be3adc4058dd51c32200c3ff8a490e7a395c3d5898512e2253c34184110736352c6704eb794aa1b8428f882700fa017c3d5897f130a264c4b88991129e3adc39e875b1cae1d545248a4d0d0610443e5857f0e0e291475c8ebb1d7b19043d34ebb936e27c45ad801a9d73005c05a8d909d6f209c52a8eb58f5625fc4c989910ffe3ace602882514613ac628f87a69d531be41b04ea583aa2c8413e4e83816a0d6a73cc7a706020f5c0e7801a8f6706c431446e180b6017c2ed8ea914a23a943d98a41104e1b8470c8a591d0617a451e85170af21eac4c089831cf23abe0798a289d073aa45288a410f66026404b850d0bca1eac4c0897d1306267c73c89151452157407080db023938664058bde9bb32d4448d4b91813a025c4f8807d08ea11dc1fa844292932e444a446e18dc237626f3cbc90fd51b867548a511d4a1ecc52088270fb61f5c4058a590bd2379c51e86e10f55379e70c8e27183537667548a5114923a9452088271bb23abc52c87ff0e7a3aa45288de7148a18b43d98a41104e027404c80970f5626144b8894f0d0610447458a3d08363a0c51a8a2908de15240924eaf8bd22f6c756c09d01363ab26eccea914a23a94520809d01360c5c6ec8a590bd21eb44c0898313461fac756c73d0e7e1e5c38e8a4c9bb30c5c7548a510f6629044138803060e37643d68579064a28f47418a289d531ecc7548c389c13027404d807b00fa3874704879a9d57292439f8a4c9d53203c7524ea79c1e1faa752c05b00be177a751c7cb132a3a864c189190ab53a7e08e8a289d3b027404d87050e0e1e543a98a4c9bcf016c02f8de70bbd3a6e1b18bf69d331cf43f64e97870a0c32735c6c5175d366e4c987051b35379e3d98a41104e379c7478a511cd61f6c70e86ab0d821b0c4058a49146a28b452c85e906361ed44c0897d1306267c4d189150fde386451e850d1a291b862fc850d12fe26044be89931306267c49189a30dc138661c2807900b60e2c518835b0292377405a85788dc31b842d387ef024e0e141a18e189cd7379c7354baf813a025c5d74e6b813a026c7354e95824a28a2749c7ab197614ba6f3c73d1482379c3aa8a591d1e38ac5284e918d8231a2747c72d013a026c4078e8d8d7e1e6a715c5e917b5379e396873d0f66290404e809b0132025c02d805f1c5618f4355875b0ce61e6c52c880f14a2176c2f485490fd6268c4ce8983133e260449786230362379c5144e2b80f6016c03e805f0ee638ac2ed4e8b8a2e15da715c72d013a026c405879b0d7e29443608a350d8628b418d87b5130a25c44a78d771c5628f2744c63d03e61ac433b4e7787be14ba6c7c31d0e5a1f841b187b11302260c1bc88d11b1e28c26d0c38b0fd92d4e5a9890a8a53005400c85289b0f212403b4d778e7a1d6c689ce571b412f165e287aa90db1aac33947b39482209c04c809700b6017c2ed85df1b0e21b4689811b0b0a163c18b8a3d146a14342f287b314b2202c74447b38b2229442c28a3d01fe39dc28685e5176a31540c287eb058227b404687b312fe25f44c9899f124624542d285a70ab6133c0538d2580ee212c4b5886101cd344e43688271a4a29442c68583146a28f428685e51d16344c4078a59013a026c524841b0ab6246c48e89711272253c4d38e8d1c3a1e5c35f871d148a29343168d769d1b371452c4d13901e027404d8e1b0d661d4c3e0879b0e5a344c5224e8b8b0628f42c68a3510123a263ff873d0eb6395c5248e8788363a162ad891b1cff25c44a786829a4b39fc52c8a290a72209c40587ab130a25c44a78e83147a15fc3ff84110e7a1d6c72b8d249d0726044c189330bca3842740ce270f6939fe5148e7d8bd237b273dc6c3145939e64998e109ce317a4708486d81c221b452c8e711cef17a42c28591147a2944286855d122a24744cf8939125e25f44d38e758c463154739c3ab0f6939c64368a590bd203845148e71147a14342ae8915133e24bc7084e718b062944737cded145139ae396879690db14e44138e6b0b0216142c18a3514a2389c40587a70c5621b452480f916cd21b651480e10ffe) (ReplayFast.packedGroup 6 0x19246ca4ec38876137427587949d830e645b54ebf85a209f275dc5d70baa01aa75cc5ed0c4e13242ad4eb7833a0e9273cc7ad17861a2272bc2ff05f605b406f4d0986d22a525bacb75005a19da25dc4bb0a012f763168d088acb159401d803d1715159672b8565101a2f741d08e789d6b25d43d14ea5888e188274fc3ed154139e62b28e571cf139fe0f386749cf30e8c0454c41807a3102736c7631cd70e744004daf8d9a36ba72bc61116b139563b18e4b8742200271ec029005a153a704c5071681309e2c38c269bf31afc33d4de38a3e170a6a7c5170b0615322b2c80d0aaa026c04e8699164e378c3ff8e1b0f321b3403d89f118721ef42b685650622353c3d34de3901a1dd46fe4dcd86f21f8a6dbca1d011534de0cc857e995f184c1d18802966b170c2e283d909392c36316862f15c521164c58844933b0f3424e499195a6163455049818d06325c32b4967805205b4617494f8f4637e42ad4839949220e452c881d14aa14e452888270eb63ad241cc81d14aa14e45288a450d3202344d985ef0f5625fc4c089931306264449989a30f9e1f2c31086230a7a31540ac82950e0e1c4448882c100b21d3441c88299316259a40eca45103a14e452886e114921a642e68a390a0a155404e80971d2620a41ef83ed0b3228d448ac6b508ed242e70c8a589053292434c86e10b9a28e4282853914a21eac749897f130225f41f683e71326260c4cf890b12662454298894f0bde20a452c494f81fe27b44d9855b0aba188431180a10992055c212899d11c920a64138e18903b1a6437085cd147214142aa853914a2291441389ed011a18b4414859901fe20743d5897f130a25f44c98971133e242c4a789150a621a0c5d286890abe156c15f80a10be2349240ec53914a2207449fcd371229207634c841f0842104437085cd0a7215544138a51105216542cc8a450c5a28e428289ed013a026c04b808d13661eac749897f130a26041ef83ef132625c44c18471127e242c4ba894f11a214c45868a591016375436783b3145a196418d87050f2e2cb439e83630d0a07f40fd8803070a0e6c1db8a31103a06a45884b0d94a21eac4c089831266108407f85ef0aba188431180a1035e111404689b309ee240c4cec98d10a6031a49bc52f17a2196a414ca45147220a452c862d0cfa14142aa809d012e01e402d89f100fa1eac749898512fa0f7c1f68971133e2fd451a894f122a11bc344855f088607e407080170a4a0f4c2e4814712330e6c18a48298a0a17bc3d58e9312fa0f7c4cf8bf5195d14e648c86991d1e203c52285391baa374c41445398dc224642e68a391d1e291440786990a72292452c8e090bde1b2c6fd8a3490531b8448c85cd14723a3c52286990a0a14e452488290d9628d41f68b351b6d24666f18a550d3214e45248827133a16442c68a29146a106c48c87b70d7e29143168dd3126e329452c85ef1c2124de49989311306264c4a689910d061cf46e6491988362c3452c85ef0362188c4998937130624e448c89a71c4f1584590cdd118a92c3652a809d013620345b4879b0e0a2c344a68d76933b1b846f185390d32209c59086bf133a296470ec80d0f7d267641386e10d3214e46f18b210d7e29242aa8e1f146a106c52a809d0136026404b807b00fa1f9c2f78e1d0f2a1cf43b9853d0c7e268c4ce86731306267c2a48919125e158431180e103623a7a70ec7050e36293439f8cad0a792c8652a8555148a29243168e1f146a106c5908e1d0d05387e3658b909c3b252c4a68993130626444d1853d14b22da43aa8df59a6229326e6c09d01361e5c68fc7050f952c8639e8b6914b217bc5228a490c5a155404e809b16422e443ca8a350e0a106c3e58995131e26444c1899f132624644a6899d126215843448c550c4603840fc83850362347c1894b218e7a2da452c873f149a17bc28c87a70d962da452c8519136e27c402f8b210c9610242a780cf1c7a28a26ddc1f90d112fd604e80970822106c5fa45398a72209c6dd8dcd101230526e6c5391b761a643598a590bde387a6ddc5390c8a1b8402d805f186a17826a5c58d1cd53386633852e921b260c4864c158eca1ffa29cc6b30a721a64370805b00be20a43df880d0bc2296428c85ef182a26744cf892f1cb239b260ac80d14b217bc6704829901e1efa37acdd3148914e634c86f510521a6402d805f182a178429c85911452203452c85ef0362188c49b8939134e33866f78dba982b20a460a49419306250260ac09d01361e643ad8a590d3229542f78e4a90531a6437a8e8f1a7e37345224815923a24e44d387ea8deb1ab44148a448d331b8451e851f0f4e28f441386f514a21b8428f86990afe30542c588150b9a01e402d89b700fa017c6fa8eb91a96037c1ed8ce09beb209c3708a3d0a3e1a642bf8d8f936e27c407c8b209a97147c2bf858b00f2016c4db807d00be3ae424e80df19c33384193837905f91a6651e86f514a230542c3881513e201f46a583d70d31352e3708eb114791a6634c843c982b1bd45288c390dea2944407881490d3260c43448ef9cfe269240aca3d0dea2944370851f104e016c02f85e10b062df42bb80f90b06147c4f8807d102a0c9c3e286cb1829204e4c188ee8deb28f402d805f1026352c37a4b138b022c4a6a5ce270bc11bd66a586f50f52204268bc07b00ba)) (q (ReplayFast.packedGroup 6 0x3da613c8ece9ecf119423487949ecb065c0a44f6398e601ac7b0c4050cf13d7e16882d503ad3d7610886a89eb709e478886fc9eb33c4437d4f578d8219ca7aac08909ca1c0c4cf827a9ea71ad43504f5189d213941ee4f4f80fe020c30b4f4d807e00ec2bd4f4b89d2110a343c6350d0d3d167a28f4995de1c1c5704f47832e051a7a2caef1e762b827a1c94314893d065868f3f8e0e195a79ec96b124e3cee31786569e73021430e4f37805600a417f46198c9a1e9a30ac619010e185279ac19b0af53cce041807f0c393ad63bc87830df5352628d8cef8c961e9a512c19b01f9288632386a0943b1e9c0e782fa809b025c0264a198a3215342a580dd133a051c2e34a159422177c2a54a118a9e05bc2a54a0d8a3a1e9a504c07d00f2185a4fac8270b9627d2502c0f9061d280614c86fc93e300544f849fd80ce051a4fcc03f007a1aa24fac5b10b9e267c03549f181aa27be17f82fd13cf0a9c0fb49d382f221124e3c58d137f1ae43e249b789320f724d8c58d135b1b143e2499f8df60a7c381499383620c641de498d89361bea4c5c1df16fd260e3238cee92f714e46a4401b939e006a4bcc9cb12f125de4f3897692e7278c4b9497193d625c24b5c9df12d525864e38960927326ec49c492b93b624aa493c9d7124d248e4df89229243270c490491d93a62472045c9b7011524164db890491fb26d447e4039804e00e2017c9af005d232e00e88ca809b009c0264049804e0122025c0270095010e0478042808b023c02240438062010a022c0310089022e4d8808a8027004c04540118022022a007c00f0115006e504801a92f3281400d49779442006a4b9ca1d003525c6512801a92d7286400d49619402006a49cc9f5003524ae50a801a924f284400d492393f2006a490c9fd00352476506801a920b27c400d48fd93de006a040c081003501fe03f801a807f00fc00d403d807a006a01cc039003500be017801a919726b400d40838106006a01dc03b003501664658058800f232c00348b7919622da431c8cb10c520de465883690b3232c42c4077925601da41fc96b107d20864b58820903f25ac40f48f992d6241246cc96b11f921f64bd887c903725ec40d488592f6221242fc97b10bd21564bd8854906b25ec41a4881931a220246bc98d12c122fe4c688f8912f263444b4853931a214a43fc98b10fd216e4c5885a913f260c44f48bb93263ad243cc99310f122c64c98922915f264c45d489d933e2272426c99f109922b64cf8920852f235c14b41c991ae07220aec8d702b922ae46b88be90df235c43743c992720f22425c9391095228e49c8926914324e448e487b92e221ea3d1c9790f45227e4bb87a2913b25cc3d143c991b20f22178c8b105e1220645682f090ff22ac178487d915e0bc2161c8a305850a5e450829690f7227c14b4879913a0a5a0e4c8810391213643f81c882bb21f40ae484b90f60572421c87902b901de4268076907f212c03b40599086016241ec83d00b1208641f8058800f2084003481f903e001a40dc81b000d2dce3268b728d27191c34949818c5a2602677c01319dd3b0e01f8ec29cbb149c72e4e798c5a39e278bc63f1e2d387e2c68e1e99d3026c6744c258c6a3092760c03f1d8133ce3248cf296e319145b842e381260b8a064c0210191078601181e081d300cc07440e78066039a100c0350401108e01b8422884b00dc21243f3804a0fca5bdc02516f50fc601283f08087007c02144f7812a13da022c01f0089031e01080c69e631b1470944bb813a12ea71ac58b1c69322601f8c889bab202c6ea4cf1805a33c26dac6bb1b6933b60168cec888700fc221443b807e10ea21fc03f087d110601f8440887b00fc21e440b805a102a026c0390099140604e850081bf00a406f42eb81360baa0dbc099036d012601c8048837302640dc404b8072012a158c28705612dae01f8b6a81fb00ec07e4407805a101a0dac0990369085e01e8216881b00b42064409805a1022207c02d081d07de01581f6933b12c44ce4d01805a3402797c6c70f893cb624b85c0973b10e43544975932625d45ce44e18f2613843cd4f2b892e13ba4adc97112b53ca641787ae9e4f343c6b14f25978e1faa791c04702493c865da853c9e3f1bc42e34f1d8a1a328278dc5f91561255e4c989569e33100433d4f178e4a1bec25886729e2b065c1ad4f138a1a2aba788c71f0e4201aa787c27106b1211642280769e1b0a7c13e4ed588363b52717c41b1c5d3c2e27886269e1318bc3a64f07834218a2782c5f50fdd210602c892b10813c0e2fc8f018a1a156a77fc79d0cad3bf63e78efb97e6245a77cc62d1565231e4638076902f205c0034ed39da6189a46fc97b11bd3bde13b83589deb0d8c1ac4ef3920623764c688dc9de3011c08d4eef83a20d62776c63f0c8609f41ac4eeb85360d62774c73d100d1f1e36885870f8d3b9e39f87ea963b13dc58e80769dcb09e41ac4ee38da21f12770c5e30aed3b7e30488069dbb104476e4ed59daa1a0a76ec4f108dd3b6e36387c09db312541ee4ed78a1a2ac276ac79d0abd3b4e27884749da310043394ecf86c20d640b18b2e98e71cc46394e2581723892471c98b11c53b36106830c929b260c4a686849d97084c18a4b618b820aac0b18b6100d53b2620d8ec78f5637842b04ec5932a24cc42487ce9b2b) (q (ReplayFast.packedGroup 6 0x45660ca85c8a2af0fbc1f38b1ea2ab22744c7515389ca171a3eac19103691c9e389836f0fa91c96393872500d5454606d82fca29f019c032873aa29b0d8c180514b8abe45266ec8688a28f1b2c23b5145883e1084588514386fe0e040354b838fc21f7c1bf8381170532e63f087df0cea05c465c5141827a171a89fc3cb088544f60b2835ea2770d6c14e836085730ae40e18262a2730d6c1af82cf1e1944de0f98674a26b0dc40d583bca2670c9c5c5830d015e0e6407e513187360d62897c4a507e144b62aa868903f20c3418883a301f944ae0fc8e969fc719147f15129864e0c32893c03710324482892c6110ede201a891c6470c9225aa890c4d5223f06245874c0b8a9a153c0b88c0aa23b0ffc869511b8022004c01d45fd8bfa320a88cc7530d45445e2bd911589d23222889c3df0a954446202886ca21f02540478455146544362fe87eaa217141c2d351098a0a441e2ae91059bc21eba881c87120dd44064c788ad0b4943fe5ea87a2a1fb116c1e58408a1f70f4c271843aa1f3106c54e4bfd8e6e2ff287bc3e9089d43d601b80330abd43ce02c8906a1e30e2c84387eea1df106c876c6830f3a156a875c6b30f8943a618c908e84430edc11083b8a1cf0db43e750e592663b147e04101993e24347fe81011b59438e18c90e183620eea86fc51f2069437631c81fb0d09436e1e690d98962102286bc5e91fad336e2c686c50806336c33b50d58826430a869c5170b02152a868c5850a99433e28c85cd0a9926b62c989aca19b1b2c3e250cb8a2e14647b750c9933620b484150c78e9210644778c82a18b100c2a750c38a1e156a860c6ad0f8942fe3888713103142f61968ca8a17714142ad50b98d72313a4dfc593137d38ce079858b1c6542de456892ea16b18ac5cd50a7a14e1702859c7c9102142c638d8672a15f149c3d34f9d8d5618f47ce50ad95d618bc56e50ab8252169a854c04108a1429e0cb85c6a14b085435450a3841e0c32850c4d7089d427e45788cea13b2a845898acea1373f3453250998e461f9284bc7230cf1425628f8fcaa1270e4c1c88b0ea1231c4c4c5508f8716420a846c0d302e5422e3f7839107261f3c3e5862120120dac255883aa1130d1c1a582ef0261421e83e89a0a10b12bc280508386d2362a840c7af20ff25fc83ecbf3180941ee80783ed0e22076c6b2852ea0f338445384ea19346106c75050778a2e153a83ac16b024941ce65587eea0e3128c310506f82fe029c098506d8082043a835c18502f6043a834c5910f85419e0088922a0cb00444b95059a0b229b2831d03f133141862b0855b0156039a82fc0a10a22157282ec73f15c9416e2798626a0b3178c2f78fcd158d415e2c1859114c5007e010801f1122043282ac4030cf5414e201854aa0a31444053855ca09f21dc098504d82f6188a60cc6011831412e26b855a994318046508c82a01317cc804504987de20ea823c2ef164941160628110a087269c820c1b1207f3994311503d8fc61f8439c8b3081872114587902d1a2214bc1f783e71a56030c40b503b87da114281cc6b5189d40de8168e92a06b16247e5503383be21145879033205a3442819c0c5018234ac1f28816a06318cc3188816a05f17bc7fe502d8a12142c40b502b87be19da814c63f0ce9409e4228d8710360f94695502583a209ea811c51f0b163f2a810c9650e2d407e2828acaa03b1afc570501b81e6405a80cc51f202a084c2bf86071fed405e2c484310af5405610984391fed404e1f68532a023023c049822aa01f0fb4297879d1701403615b82bf0449402e4228d2b07de14da1f2c50907ca14ba804c9110c4138d65148e351479401e2238626a00b0fb432f50038c5e2b12800c3ed0a6d18ee284863b113d3ffe326826f0df93ff6282855c9ff706a41db4ff98a0a227a7fbc013001e00f27fac6e5094e1ba27f9c63f0e4e19e27f8c04108a93fbe31e86ab0ce93fb631787090dc93e6631787471f31211e0a982bb108d2d863f187df16c2170a7f5cb170fc13fa6272899c9fcf240427b4d119a221eba7f2c7470fd93f8e3a986a09fc31e74296865a9fbf131c2414fdd8a12142c5924fdb8bd23dca7ecc51510353f5e1c5831b18353f5638b805912c93f4e5238a1310753f4602081b1021d3f3e3658aac9f9b145c2c28fcb81e615e27e4c1fd03f62c427e3c1af0c453f162c2854a9f87379c3d64fc19a563efe27a86209f7b1cb43c84fbb99ea14027dcc0f3061d3ede6118fb586361eba658ccb112f93ece73286209f6305c42ed4faf8f820cb42cb4fad905a26a27d5c9330c453ea6279883a9f4f1afc33a4fa590aa21d27d1c6350e7e22ec4d087ea9f4313ac21d4f9f8c7a1ab43504f9d8e5a19d27cdc51b07fa0f727ccc659161e1c2440c4f9787260e4441d4f958202188a43dc1df06ca0b8412e887a9f27164465b4f9181c20c3a7c7c12d163d3dfe45d8f7e9f1b215441e4f8b8d661f023a6c96d0e993e2604a80910c4d3e1e38e87de9f0b1acc35048f990ee23e427b4f83958217945664a419482004c007801112393e061f9800711c1340e45689551a061b9243dc70b10f53dfe4d08f729efb0fbc2974f7b8bca2a327bccab10bca2aba7bbcb0f10a6031a7bac50d0ab93dce1c587ee9edf3dbc7b8c5e90bde2afa7b7cacb0bca2b5a7b6c26b0dfd3dae30886130025) (ReplayFast.packedGroup 6 0x22c208846f08e61e2c3bd87fe918f3cdc19388c6935f2cfc2ad48c780120034005897900c2273c79b89730f5625fc4be898713122fcc64d8e65105a38f448e918f12ee0c94006800b001225cc49191c5136a26bc014802b127206c431483011bda301426583630bde17c44c983b705be231c1ca4e3d801a002c00489730a1a179468a89611c7a163c8b550bf81ca17ec7fe5049864a3cda4f1c2e103be089200ec9df13ae26d44d7801d05c20b7c8248dca811701844e7850513be275c006800b0012248c31687ab130a2d444be8c9b174a25fc6188987238a26d44d7801d0abe39e434180e501c607f47e48b0f07ce0f2445f8657094e1b64242406388360fb4854406180c627ac8b280610e961d2479b89df13ae26d44d7800d001600740048327064a46cc4b9893912ee1eac0d8897f130e2fcc7328ded0c521f2c39387cf0bea12ac1b8883a80c3018c4f58f37001a002c00480610bc60c9c5ed897280c3018428f89df13ae18b479b91c501160c1c2bf84110d062d444c287b5064e278a045c06313d645944ef89d7001a002c00489230c5a19f479b91c5136a26bc00e808b0112085c18a80e101e624e40d88327236625cc4bb87ab130a25f44c3898916a22f1c615882d0d0a1a0c3f687eb021e07f4890821f1cc644d485f408b8cfa472c03189eb22ca01844ef89d7001a002c00489230c5a3cdc8e289b5135e007404582af230e24e40d88327236625cc4bb87ab130a25f44c3898916a22f1c615882d0d0a1a0c3f687eb03f2448418a8e6301c21c4c388810f1032087c89a51878a3e003407990950afe162421e5165801a002c0048f37238a270c193832512e624e43d58989105a459403189eaa2cb46f46c64063a38a46f4006800b00123cdc030832712e60c9449c87ab131220b433e860903620edc1c291cb22ca201a030d1bd001a002c0048923123a47ac4e191fb1e6e0c9c192806112e624e414787ab131220b44c94061801a002c0048923123a47ac8c38f37238a0c9c192897312721eac4c4882d00c2272c2838e9280c3270c0318061005a00a40159204a30f270c8fd89df13ae18b479b91c5001a002c0048655064e47fc4b982ed03f61eac4bf89851176300c28391f1230d47fe4e189df13ae18b479b91c500c601840168029001a002c004802b064e0c944b989390f5625f44c4882d23fe25e4902c5170aa20c041c187db1bda06c46c685e3076e48144f551fb93be275c3168f37001a002c004832712e61eac4bf8c3116fe262c32b81db237a481c8fd89eaa40f277c4eb800d0016002479b832712e61eac4c4882d12fa0c9449c862d238a00b4014802b1e5225dc18091ff12f2145c2a887db1bda06c42f183b7240b0e1440151ff93be275c4da89af003a141c1f783e7113a0bbc40d883d025206ac062815ca3f7003400580091e6e0c9c86b8972a3d70024006800b123a47ec1c2839b23d627ac26291fea4072f3c298520192fa2f1c5f351ff9e6e277c4eb89b5135e0034005801d00120c9c8d9897312ee1eac4bf897d17e62f1c3f787ed0bfe1d2c4228e630e261c4469591fd86e21f3a8fdc00900c219f48e58149001200340058f37064e46cc4b989770f5625fc8fccbf32305472e005808501f6472a8fbc0fb0629461e4bc918712c147d63008c82a30f16048c351e78a1a479a8f9c73f0fd947c673c8449044d47be27882db0f2947b62788470a3d70e641cb808aa3d31d8c1cb88069967038465951e78bf215728f2c38d224d478e1c7883aa3c317e43f751df86c647763f291db8f061f8a8ecc50d0bca15728ebc5050abd47562e084ed0df5474e3b5860d100d05ee0bd817d0fdd4746185857ea39b201c3bc8802a3930b4c10b49df93be278c8cdc0290056354a4efc02d0056277c8cd51c797e6233a8e1c1f90629277e006800b0012471401680290056277c33c87050e5a25dc3d6897f17e645343e649df8c7e277c33e800d001600248e191c5005200ac3da897f12fa26245f98bc7105a0bfc180832506c624e48e489eb0e7e368449091b3238d47261b191c5239e47248e651cf86c60e146c551cd8016200440191650ec6066c8e5c21706294726006800b0012202c8e3c7cf12ed471618b8f36a38700a401591c186460bfa8dfc2bd05660ed284bc63f212d46f6014802b229946ee0d88ded237318a426584f6a2bf0fb48af8d1ca36f106c27b51b5870a0eda8d9c029005646c61bc8300a35f203c5f54f8d9f1a031a8d6c5070a6146ae14583b4a3530d8c1ad50778b0a41da8d3c27706c1469626a8682a34709dc1ce8360a34309f41af4c218f5e30841db519f85a20d828cec7451089466e4ed91998d56339a8cbc7110f954656051812ea3271ebc8c8cde10abd463e01680290b9a463628c8550a31717a43f791898b4e0e14093835a9187208446151878a2e38f28c2c3c30901460e415835aa09b17c482651818afe160421e517f913a25f28bec5e3100d0e4e1c98f04a2f70eec0ac83b4a2f312a46e55177a2ea0edc0ab8daca2eb056c6d651738b1215e28b8c2770df945be5f986530f9545b63a990388ca72f3c45d86530a5d45ae6f68938a2d306740cb835ca2cf06c41db88d1184635e28b2c7630ec2022a8b1cfdd110607828b0c6310c662c928afc79d0a6506360928121031a06d28aed0411331456e34480e51f91))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac5c885ef0f5625f464d855d1ffa140c51c8e3f95ee20e42a5805f175f36f42044b9195ee292435a8af7172217bc5228a49013a026c04b805f08ea11dc20883cb07be10345d787af12fe25f46188bc71936156c3ce87eb0e7a195c6ccc7050f292ebe04c8097062e366471f8a2897232bdc524809d0132025c3578baf08ea11dc51c841107be14145c8891711422f3c4c385330f5e02f418b8d991d292e4628285ef0ab52bde04e80970bde1eac4c2897d16a2326c57b8e77146a2e4451c85050ab6104436084749cef326c5e389ed013a026c04689b3083634542b090ed0f3a1444287873d0e7e1d243f78689149a061438d8fc91cf61e5257bca4515ee20748268a54972319f42aa86c117212fd615e87ec95ef17bc3d5897d193625fc5e78af7145239dc9168099012e140c5c18d150aba2fd451a80e10a82461a57bca450f5625f464d897f179e1f9c2aa807900fa187473b922f2462444c3d589871cca25f45e3897f1862308c31689ed011a01ec03c89b300fa195c32d8705052648d45208af714aa14f4762871123ea31543a580591032241c587818502f63b2491bc4f70c4d2bde02e805f0fca33f41bc8af6a46b1eac4be8c9b178e25fc31689ed011a26cc28691e123ce38ac45d855b0582039407181c1228939de51c85050ab639dc5fa52338b822902918c54d245f1eac4be8c9b178e27b4046807b00f226cc03e85030a3a146428d8b830aba241452080e501c606ec8f08e2b05824512826c5ef13da02344d987ab12fe25f44c38c2317e62f1c7328ec50f9614f48fa8c550e261c443a5904d1075376e6ed8a290bde37b26edc099012e376a916c0db0a9948ae1ef8bf4a1b32c1c86c5229862247241875227802e037a84fd09f068d489613c8700a43b0bfc17d816d2439488e17d922186ea0ddc035521f8c860bfc17d86750cee05b425f921d855601aa90dc27706b20b5c37e515b970a326c876855b0ac21d243ce850f0a22456a876cb85193643b290cc3310666012290bc8a3134d484e28b9212a42b190c33c52138b06152a908c4c102e201aa7ecc5131fb140c645885a522161fbc26981810146054c160883f1b0e2c3c43b881b206204bc907c2ed117548362f487ab12fe25f44c38e2b1d2622c45e38e6507de0fb488587ef201218840c082c11639482e1bd87e0a41321dc0974d698e2235a24aecfbf0c42188c2798159107522ae317870b04ba1b9c1a588ab12b9481e3f68c1d02f60adc587465f804a008c32f52059372289c42051fb8d4647ec35051ff8d6a1d4c7f186a323f710ac109803ea3e301644b28714a3d7035406e8148a2a714648a98cfc91b3120c46c8876a39f02dc51251cb94520044009800f127147161868311237b066407e51b385fe02cc72b50c38782430a5c1c07b00f201f428185190ab61794520400980122e0a8a1c0092285446e004911a97fb00245fe472580121c927f5c0091fd532e60048cb8981700246054b6180122d8281ec0092079405600490149fef00247fb5019801240627b1c0091ec53d6e0048f5a9ed300247b44081801202027a7c0091e9d3cce0048f329eb300247ac49f5801227d203fc00900fd00ee004803a81070024041403d801200f27a6c0091e9900fe004803e93f300244fc4ebb80123aea639c00918e53b3e0048ece9e2300247884e578012395a67dc00919f530be0048c2e966300245984b7780122dda035c00900d52cbe0048b2e962f002458b4b19963229528cdc4bf0811463e2fc87eaa30f163c08e51678962126a8b2c31d22cd44d60b18146a23f18d444f50498ffa15fa79bc29b04f53c2e0b281489e0f132c88f4edd87da258271ec2fd06020cc40fb4cbb8c8a1aa24f5c32303ed277e2f7862093af18b44e189bb139e275a4edc6b508e126ee5bf898b1375275e7e48b0f044a0a3c40c49cf83fa403434249c383be26ee0ed8b1e805732ec299402981f60c3a004cf3700120c944dd401d8c8a1da48b8400d8e7a1bec23c85a480171d94400400983623cdc4e791b3138646f48e2800d0016002419389730f6a262441683b7071627ac4e7802900560c048e2800d0016002479b832712e61ed44c4882d003a276c3ad91cf1691273e014802b229a0034005800912ee4714006800b00123cdc1938d2312e5272e0c980fc936b064c0a448c78d6e303a2acc2e11325022e3d08530803b3cdc191801c80c3106c016c50d0bca156a013c43d0afd007679b8327118e140c4ef89d7001a002c00489230c5a01844e789730f5626145a8897d19362e944c4882d130e30ac4bf8bcf238a00a401580270bca17c448e85191396412449c81b101160c042ac83630216264c062801c804f231c281800d0016002403089cf12e61eac4be8c9b130e39940168029004e156c68a855d0822258407089b512f238f44dd858f08de04742788f069c7b003400580091bda25ca4dac00d0012002c4b987ab12fa326c03089cf118e140c68a89610ab610444c38e65005a009c2959049127216640d88f0b08dd231e03089cf001a002c004892313be275c0168027118e14ac282919b12e61eac4c2897d130e23c464d8e65209224e42cc81b100c625844da855b1dba189a4dac00d0012002c4ef89d7124601844e788c7233625cc3d5898511e2412449c806312c214ac2cc802d004e178c2f785e513d6) (ReplayFast.packedGroup 6 0x3e40f9857f04aa1b2421e52518a0e23bc528863d149218ac04e809b0f5e34444bf8985017a2f3c5f98b510a5e1f3c3e584ad06c60a5438283010cca07cc3ca8a2d0e7a437434183c11aa139163d2858901da009a34aca4511de294472287ab12fa2f1c4bf8bcf1862192c32689050f4a18ac04e809b00be4944929855107be444c32b84690b021c1451e87950e7a1d5434a52538c9619344828a4511de29443228a490f5625fc5e7925117e6017402f8a392482494c0fb9254a4a723bc52887ab12fe2f3c9288bf324a6076492ac82b0601494e4778a510f5626145a8897f186218ac04e809b012e35345c08705146a1b3c2388dc70f2949463fb87a500f601e403e80bd016203542e18a39235a2902927c0f90afd391652288ef14a218ac52683b30e0e35323fbc8ef14a21fdc52c85e30f92027404d8e450f553aae31e863f1d55492604e809b00be444c33186670f293a0e4778e689a2f1c1c73147f791de29443d5897f17e6347c3fb4c47819e16723fbc8ef14a21fdc62392490ff6345c52486450c7a1adc5268a45145a1c1c18d8d9e9a2f23bc52884450bc619f43d58ded12fe28a45f98c0514621f3c4778099012e01ec02e83631dda0d6c1ac86d31a2e0cbc0588e83023549264778a51013a026c03d805d0f2e1d543fe8a4d0f5625fc5f987cb0f9e1c1c1b18a451dda30145184c4791de294462387f7146a1ad452486cf145a1b0452285e30f4a492451c854b0b1e39ba924c8ef14a2178c315808d00f601e44d9807d0f5625fc4c2897d130e30c45e78b511936399484886210c4649245208609147a14146d69179174a055c879d0f309ed49264778a510f56261c732862112fe22c45f98c23011a26cc28387cb1d8a3a4c2d284ad1032131c921c90309ed311e1e883df11de29443d2862b00be311c522924108121fdc234854d0f5625fc61892318cae1c1c5268e498c9a48c2623c6630fef027404d87950fee1e6a477c09d012e01f47248c47148a18f431f864111de28d42c386c5088611c43339242a0db178c2f2923291df311c522863d0c7e1afc92187051d1e2954320807d088a10f472487a511de28f42c58a290f9626544c7899910d22f1c732924914b220343e083170362188c2f18daf0afe28b4070906ca493017c03e8c47148a18fc320849d149a18f452485390e7e4922477cc47148a18f431f86bf149a2924315809d0136106c9278799101a296439f88ef0a79493e6238a450c7a155431f86bf2486199c22286430c82241472485390eee1e9465a8597249b03542a85243813a026c03d807d0f2a1e6c4068772988f311c02f85391c9219449218f43248f1934325923181aa24126d4cc9b005934fe5a889a50a79311e69f86511c92027404b805f147249046238a350b0e1b2c9234c479c9218ac6238a4d0766374c5c08a3d127a2f1c4aa8da912f629543838d0c9b53293469f8a490ca214e4315805d00be1c1439d856514b21cfc3f586e308f23462623cc471c921edc315809d013648c46d48796a463311c3668a2d1c921edc1f68d3f149214e431589ed011a26cc39e87550eea1bcc52c87df14aa343468c87130e221fac6fd9231134628f4486858b0a6e41ec0628a289b0314147434c479a7e2924724862b188e28f46e985050836360439e87551d0a492e2f78a589b03027404d87950e0a2f72623ce490c56027404d858b1452360462387951b531c1438e8d0d14a9311e29c873d0eaa1bcc52c8d190362311a6c0cd3f0c56027404d807b00fa29346d48d0d14aa203c2b28d809a7f194472485390c5601f402f86450c8e1acc52683b31a7e34f424e8da914b21cf432c893d178e492668c87ea9a7b027404d805d00be386c69e52479bee0f5c23852458de61702921c7a50b1a444c2a84e498f4a14e47248a390a9630e404e809b00f601f44069245148a18f431f86630cce490a922c7a50a72392451c854d248a03545b3524580be1e9429c8e491472152c1e8865108121b2c61c880d101e153404e809b00f6017403e80d5120a193439d92438ee61e52770d1c7076d392661c85390f4a18ac04e809700fa017c2958ee1148a4904407880d228e295452c8a35247e39245248dfb1a1a28f43838a4d0c9a192c482843d01f215ea724ca55148a027404d805d00be19143598a4d0e7636a47248794a4830f44206523f8f4a01ec03c807d00be178c2f78a3d0aee15e42f48d1907ae290424e85c30c9a02d4482523d9d1e295268cc7a51a313b8631f8a4d0c7a29243208c390f4a027404d809700f601f4407880d0d7e295452c87730f2a1cfc3828667228e1f2c21e898f178e14f43f58ee1147948ee0a285c6a473383c3f652318d9628d43668a2d127a25145e38b8517aa14f486e86830a6e38d420a8d509cb7027404d87050e0e396a917c7551499461e43480bd0221444e1e884088deb159451e8e8f0de93a5661889169cf70f448cd4e3f9a92376e3d3851d12092e4604c8097064a048a57bcaf714921eac4be8bc70bde2e4451a8e3f130a300c3f78385130e30ac0708315061e07e41068317064a28b45148ddb008208a405e83ad02210bc640f82f0968314145a04e7787be19ca71fce3f14721eac4be8c9b205d33161ef8cc50f9538fe73b8b9115ee29242f7893f0aba158428184110f56379c39e86a10c7a38fa73bcaf71492)) (q (ReplayFast.packedGroup 6 0x2862022c695148a23bc52887ab131220b44c28b510bc628643d2862b1a9a0114344868508222d042bb40458d2a18ac4778a51148a3534382894314723acc1f38445049e1eac4c4882d130e30ac4c28b510bc628642aa87a513da02344d990210d06104426a84230aee23a45cf8589106e28a48268d8703fe07f40038045018206c4084504d8b36295434a881d0fca0d8c4778a51031205f418e83b6a0671c1459350218b36295434a881d0e0a2d0491f8b2714b12d062cd8a550d2a207438287e506c623bc528858914522c9c52c87e9063a362a127c695148a23bc52887ab130a2d444bf8bcf0bc6286433e87a50c56027404d807d01c2061c2bc857f08220f5c21e84610d061a242c4873d09b20afc514824f1b323532127c1f9128628e44778a510d2a29144f6809b012e02344d981d9037a093c516831f2065286634a8a4511de29444a18a39147a1eac4bf8bcf14322d0451a4a1980fa19f4702869511de29444a18a39147a1eac4be8c9b0a0a017c920809d012e11c42378a1901c2157434a8a4511de29443d5897f1862166c52a881d20421f7c382871d07662dfa810c80b249538161eb8442943319f450c831706220c3c0e986cf239128664778a51128628e451e87ab12fe2f3c50c8e051b953aae02c86d520413816702859b14aa1a5440e87050fca0d8c4778a51128628e451e87ab131220b41bc8a311a860ed4147897f179e45dc31585051d560bbc45d4eab928628e434a8a4507ce0fbc2cd8a55103a1c143f28379146223bc5288a3d0f5625fc282862b13da02344d9883d241e206a740c0cd0235392614783b49c0b1a5452288ef14a21eac4c4882d12fe2f3c618862b0cae2dfc18a8695148a0ecc326864b120a027c0ec894314720f9c1f78a3d13da02344d983851c0a28b48bb89c29c0b026c04b8d1b8646092a50cc67d00f6074c367821692871a542cd8a55103a1e944a183d11d5615347248a1884730c5411c830e9433293468d8a3d14321a544778a5100be250c8898eab013a025c23a8431149210447028b51130a3a02702c59b14aa18ac04e809b1ae21a0c52c873d10161e6250ccd1b147a1e942cd8a550d2a2074755854d00be250c88988ef14a2116c5cb8577015e1b3c5168a19168626143d6831f1c092866755894307be1a54522859b14aa2074315807900fa195c38287e5164e186c1bc8a189a373aac4a183df11de294434a8a450b36295440e862b15ee296459387051a353aae34a894307be23bc5288a450c563aac1d98eb38f562d5432d4eab91de294402f86951286444c2c08a3d0b1e28a423483df148a166c52a881d0f4a18ac04e809b00f601e403e864514921eac4bf8c310cae196c3828eab14b218742f79235148249143ca4eab8b36375452a4e83a1a6110a4a1c59b14aa1a5440e87a50aa229142a5924712851b862e686e08d2b18f431f859b14aa1a5404e809b00f601f439687950f36202c3b946958d2a268c4778a510c7a292431f8a4d0b362954315809d013619843d5898516a21b0451a8e830d32106c3418d710e7a296440587969d07017c03e863f0c8212742cd8a55164e296468c8eab0fd5209e0d283b68d2b308c741459b8b361a5433e863d10711a562cd86e111de2944413807d00be292434a8a450c7e190432189051cba28c448ad07f0f551a564778a510b361a6482687ab14b225fc5f986950f951fde0a2835e8d2b166c7598e5a8b3723bc5288cd70f4a166c48a8a390a961fdc9158a4507a20f7c34a862b246148ae3d2854b07a223bc528807d0c7a414c21e8e8b0f5628f44c28b512491245634a80bd0fee23bc52887a500f601e403e805f122a18fc320849d0b8229048d68f8d979e334248ac8ef14a214ac5228cc9132a3e343e5469591de294434a8a29063a24526fac7070cb1245634a8a290fee166c3d2854d147223bc528807b00f201f402f922b147a14143d7897f179e2fcc2978df524b2245431f9251093a48ca48ac59b147249641ef809d012e29141f69253146a2454327525987be027404b864107ae2914237925587da28d2915c8ef14a22f643fb859b0f4a15dc1eb85790d2a28a42a68a3900f601e403e8bf31bea241405a85c3148249443e58a451f1b1c1c9298a4c8d2b1fdc04c859b0f4a153451c88ef14a2025c092811d062e03840758b6714921ebc4bf8bf30d2a28f42bb83d7120a37d6321864d1bea291234ac8ef14a21ebc4bf8bcf0a0a464c9158dca8b371fdc4778a510f4a01ec03c807d00be1a5431f86410c86127448285c11482495451e859b14523e3451c80cf0aa249344a492489f1b28a428686410c86241404f863f149a23bc528808d1366033492687af1a2225fc5e78bf31b961f3c3e584ad22ea1c3c7c6525790aa031a926c099012e0c5c075811a8b37495434a86410c8624144778a510136025c07f924d062e0c7c51681f304aa0bfc36480d50b35493603c807b00fa1e943fb805f0d2a18fc320849d0b82290492a8a3d11de294432189050f5e49444c28a3916a24934924c63d149218ac2018a3508361a0c39e9248a4ab01e403d807d0f4a1fdc02f86950c7e190424e85c1148223bc528863d0c8624147228a2924aa1ebc928897f14722fcc2c0843d0afe1f3c05783630aa219a418052558c82190c482863d11de29443d2809b012e01f418b831f145a) (ReplayFast.packedGroup 6 0x3e6451a83ed1f7e4284411884512de34ac1498f091a39428627990a08ca7011432990391469194e6188b81200a1e743cf8652a4cb364c51e8a511f3228d49328a2901e616146f9cdf3147149b61c2926b864a0c3a6f9c3ed0f5625fc5e785370132025c6f95269903617d46c35267864a0bea932ca511b2628f43d589871cca416e0d89264a00f17cc82d4f999afe1cf402290389b27294457b85551afe1cf43f38d930d6a28d42ca859d01fe17bc6bf873d0f5625f45e380451ee631545188f99248e1e9a7ccc38d071e2bdc2f787ab130e39944be8c9b12fe30c46bf89ed011a26cc52683b30c5e1d1475986591b0e1c2c42f8f9920c206bc8034d9394a2027404d879524b21c146c94dcf817a219c0884d7f9afe29443d5897d178e373c5a0524d8c5a1a126e7c07b00f201f49268dbf8bde2f6a6bfcd7f071628c41c280451b7e28e43d392671346269c64f8e651876373c8175267808a1e9c03d807900fa14f4926ca3d0a3e499a61dca3d1c6a06c461d4dbfa49a36fa933ca411bbb17a43f54dbf808a1e9c03c85190a3a146c6ee890506c207441868315065a03f26bfcdbf149218b474e8a5124ce28f42f787f31346327c70690ef0d0a07e451a8a3d1afe387c51c4d7f9afe40ba933ce9d14a2155471a81b10fda269c7329265968230ee03d807900fa147c61d8a409d3b332c3f64dbf8fda268c4d08c2317e61eac5288dbf14aa1f2c3598e9ca4c71c1c3178d630cb20d8c0ec82faa4c3072c0fb4dbf8fda268c61187ab1b7e29428d7c9a3193e3ff26dfc09d0136386c359880f235e1d4c3cd83b3149a1c143178dbf0fd93ab64078eaca4bf149c2928904a4bb01e402d925d002a09e40a3525d80f60174482814504f5496e1e9843ca4b3027404d87990f2a1c7440852538a761e9a928cce505c5493e51c924d8a2e2d02925c50d0bf23452924c14519f9491e03e805f0a32147428d849b16e62412922c7ef247f06142ae5235830a20ea919c5051d250fa61f4852ea4630cb43e24eab870a3aaa915c39b061d483e23c87050df5476e1f68e929a8b027404d875b1a8941368b783f280c7018c825c41b22b623aa810c1d106c13abe29287a69d570ed41cd8e409cdf0394301855c9c8b13648254c1999362f1c60c4b478a4e2d1a6f2c1ed0601370e1c68d198e961fb25b3c9a3134224345f98cc50a5d1a5624c8694968301143d34aff83b2089a4edc3690f99250e1b783b4921712642e048ef8d622bfa472cbc90fd91a560dd89048b37379418e8eae808b250c51c8695148a276c51a83ed121623bc528804514921914526859b14aa207431589ed011a26cc47287b512fe25f44c38c31178e39946ae86570e0a1c2c5938a591f8e28663f787eb1a560e341c7919c91cb23940228a4916ce23bc5288de5063a03ac51449db91ca0114524805f0d2a250c920809d012e11dc347846e921723940228a490b36295434a881d0bc648fc48548e580be01f40228a490c8a191c24e859b14aa1a5440e88e50bc6346448548e591ca28a434a8045149219147a189db143229141d98943147223bc52887a50c561ebc4bf8c311682405c5c08a34968323bc5288695008a29243228f4311ca28a44ed87af12fa326c02f8943248228e404e8097147a165428286b51b86156a50cc04514922d9c4a18a3911de294407080ed221228f24edc045149249345b348e5808a292402f869512864904477809d012e03fc2cc859f0862276a022c8ef14a223943d58045130e399450c8fc7168228d42c48e6e96831a5452288ef14a2250c51c88e50f56261c732897f186201142cd862b011a26cc5c08d1d1f7e0ecc1498eaa91cb286433e87a500fa2d0441b857b01e623926c7c2ff015e395a5a0c8ef14a2250c34a87ab131220b44c28b511682286402f92410b36295440e862b013a025c23784110aea1a240fc8d8f0fca39141888a2906c60c5c0d88d43076d391604c809702460bd408e4d8f8c561a544778a5112861eac4c28b5100be490404e809708de10443448683168228642ba83d708ee02646c78a29024604742cd8a550d2a207417a91da9b1f1a5452288ef14a2250c51c87ab12fe30c43828b7f037a18ac32b83e707de2f3c50c807b00f201f46c7864d149a1cfc3678a59145a18240ef8a411aa246b26c7c6950cfa166c52a871d0c9d2d065a088e49697069c3114b4194321e947e548e594520114477824f9bda2942022c5e314321a5452288ef14a219f44a18a390f4a18ac03e87ab12fe30c40228a35170220dc1278576906f0f5c21e424f943219f44a18695148a23bc03e83b30b3e19343258e451209011634a8a4511de29444a18a390f5626145a8897f1862178c50c87a50c561114022824f0cae0f9c41b8b4107662394326864b037a24143448411249d2d0639e86950bc6166c52a881d247e2d2c52c48e5930a2d44222883709b2262441685e31432155434a8a450b36295440e87a50c5627b4046807b00f226cc03e8589076628a4326864b120a027c40b881b11ca108c34482bf1b0e17ac8268a410dda170241bc5e31432155434a8a450f4a18ac4f689b30d061a1420884d5084606f42bb88e50766205c326864b013e2412127c0450d2a29144778a510f5626145a885e314321e94315824f0d0610442bf85771b1e0eca127c8ef14a21eac4c4882d2042))) (q (q (ReplayFast.packedGroup 6 0x1c144bd8a350cae0f7c5df85030a2e146451e8a410c2e17943ff873d1d0d25ee328881d00c629646ea8e1b10161f7c3828a490c5a027404b807d16fe195c1d986f587be3a0c237421d8ca236d440e8a3900c629646da8839149218b437a8a51063a1ec44c38c2b130a2d446ea8a4d1aba027404b897b146a376c5bf865707660f7c1f3847708de1b3c2088a2d0d12262c0ed821d1aa231e26edc063206629624bdca3900c629646da8839149218b48198d1c8deb018c52c8dd512f61bd43828ddb1c3936d651c8839149218b40318a5914aa36d44068e5b19d2376e36592550cad33a60318a590ca2027404d87990eaa33a26daca39107203fc0318a59008a02344d9807d14a21eac4bf8987179e2fcc7328d31149a1d5473187050e261c4437d8ded0bc647f440c8903237611141f6925b0b3e14bc6e585030aee28f26d3c0151b4d2c6651e8505082201ec03c807d147a110c2ad83d507a641b241ccb19146a1ad441c4da78396395a66cc5230a422412627ceff0a5d20e66d38839163228d40318a5901fe19443ad8045013a025c02f86a1189e10ac2cc840d08ed20e658c8a350ca219f441c8db519b2084c32880451bb6386e28d83f5177d36ee45885a49b6b35240318a590eca2c6451a804500fa017c59b85190a3a126c482870303a233626d3c0631a8a29625dfc54b1e8615425cad25d19f92c660318a59008a1d6c58c88c714592c665ca806314b23514528831d0f6a261c6158985180625fc5f98bcf186206c44058a550eb62c6402089e302222efc51c8c051a6228c45269247166d2efe4f6808d1366031483d87ca972b018c52c8d4514a21d6c022809d01361e6435b8a2d063e2e543548bbf1b4d35fe0318a5900f201f46bf85170a32185c3ff4da7813602740318a590eb61e5c38282131b4e196432b8d1d07be28e46bf85170a32147428d8f4f0ffd369e04d809d00c629643ad87970e0a3514528862f0f6229344bf8dd500162fcc52a839b1c821f325cac041063e10446d38b9508a1369e20883ed1b4e28e26bfc6510cfa20e46bf854a9b4f01143d8897d19362e0c3d34d7f966e0eca6a2c80d1a892e0e28b8b83147935ce31981bd0cb134f63ef8a549633018c52c875b163229440fc80450d661a8a58ccd3d146a35cc020806314b20c740fc86510cfa20e40d887b5130e2624615882d021e038418a838507360edc518836306d22c62443c887040135ce51681f90136025c19186b704a534f6022806314b207e46534cd9808a018c52c8ca78eb633624d7c74b0fda0af4926498d9d361eaa329ce0d1b75166e72787ec80c7027404d8d7f0e7a166c0318db5149218b47568a550d9a1e546b9870503b2369a031c063147a01145168653126b145c3d3465380c628f42cd8651013a025c02f8a390ca628d42c386cb228e11d41e5840c8ca7166c6bf865314923ab452a873f149a18b40318a3d0e7a011403e805f1a1a1c145a0851f0a422632329c59b00c638d451e8d7f0e7a011485c8a3500820fb4329845108223e12329c59b00c623c449a8c3b1681018e6bf859b0e7a011404e809b0ca628a44d78a35194e28b469e8a3900c629243598e1b0d421e5452a84110e0a1a02031c5ef13da02344d98062994f26bc51a859b1afe1cf404e809b012e36d41958a490c5a106c3668d730f2a094c0ec870503f2329c32c4d3d8b3626bc51a8653145206c42f78d7f0a721cf432889ed011a26cc5168319008234f4524873f1d5a106c5268a5522b6233443288eb211e04442288a31017a0f7c92385509a7b01143598d3d0d46084c71f49af8aaa166c6bf873d135e387c02286b9141a47ea4d7c653145206c42f78d7f0b3644fc19389aea27f1cf404e809b1b6a1b445248ead14aa1e54382905b8c4637de71b87ca935f28e43298a29036215546bf859b0e7a19444d780790d9637dc00b801901fa48a24d7c5050bde011435c86a1082226ba329cd7f0b361cf419686531492011404e809b0d66386c3ca86a114aa1c14208868114723a8e2c890ea8d0317bc2828ea28ca7166c2f78555013a025c03e867d1cb228e46fd8a350b261b2c8a3913f08e9166e528859b14921eac4c38e6512fa326c5e3898518061f9c6bf873d0e7e293492c874b0e9227b40468653147a17bc57b905b0d02189c8db80ff0b3a111427b8901249f428442251b78ca628f42f78a510b3629243d589871cca35fc3a4874b0fce1cf439f8a4d24b22614601897d19362bdc82d86810c4e2f1c84a90a1871e315284ac9ed011a361c411885f120e46dc830468193da02344d981af036206a46c3884510be34ac8308681083628d43678a2d0636278a82dc7ab130e39944be8c9b13da023431181b1035228a46c3885f20c2106c51a858f147214146f9c3ef1d25194e52887ab130e3994329905b1451364e147829507792e4625586288ca703cc5c880f314a216242c28df31469166e5288d7f0f5626244168d93147a49942cd8653071a0adc1dd81b114523e660798b908ca7364c51e8a5124ca166c3d58989105a261c615897d178e27b4046807b00f201f432987ef183a178c2fa85e900ee2904454851f212a15e42bb8a2901c210c40d8810f146a0eec1db80411e130a3417146539b2628f4528924f071e35fc3f4873d0f56261c732898511e225fc618867d13da02344d98fc70ca6) (ReplayFast.packedGroup 6 0x1cf46df407980ba018c522809d01361eac4c2897d16a2326c6bb87950d56292420d807b0dc201e4344407b8d3229543d5898516a225f464d8989105a018c522809b00ba02746bb87950d8628b43558a49063623c44d983df0836113c0468451008213cc02d84ab057e087c755917d1d9242540d48185077501e60318a450136017404e87950d5629244d98445008a01ec03c807d00be1e7431a8d15149a178c2f28b070dfa29045ca8406811b13cc34c8a5500b612ac20d806313da023476a90ef0d061a2c0c3861f0c6a07f46c9871511ae2c3a370c69914aa016c02e809d01361eac4bf898517e62d446028a31104a1e5c473873d1a251a6602e89b307be018c5228e8f14a22bdc52c8b270d321b849198a3895ef018c5228e8f14a201744d98445008a01ec03c807d00be1eac4be8bc715ee1f941bc8a3107163dcc6d08c550bc617a439e8a3d148238fc2e085c3133a0f3492e86fc95ef294434c86e10aaa2bda71fc3cf0a2e101a57bc59515ed34d60d48d349c4f018c522809d01363a3270fc04500ba19d270dc7cf0c460a546edc17b12b937565e78dca9ba726742e04dab80820c6411549b39366018c52280451aff017433949b380c629144d986bf14a1351603d807900fa17946a28a409367018c52286ab136534f61ec849a9a5f0e6c18649b3936628f45248063148a1b0c02e8d2f008a01ec03c807d0cf207b46a28a410bca34f45c74d45808a497c3d34d3d993601146d18d149a5f0c6c5164d0d8ac233a65d18c5499b303cc19283109367018c522804500ba19e40f68cd880bb018c52287050e5a017229cce571b1e0054914405d94aa016e67487cb132a308c72687cb133620b44cc8e65131e22b44ca890d19d214e451c87c900c62914022807b00f2017402d807d136607b41938cd9147a141429880bd05fa0e0c19b87a724be29042f28fc70c46442c0d881a90146031c7d2812e99b3011466c87a69367224c5168a39008a27b404689b31a1a0d8c3d385031a5e0bfc1998a290362264c298852f0c52188c1db82df05c2031425488191e0d34be2818b4f14713436022805b05f60c0419980df01661e9a674c53914721f243e58995184639a44ca8c9f121a0c5c0318a450132025c03d805d00b6224c5168319145238d46d680bd02360bfc17e80e103da0e0c8178a5907360c346a2821698f31b1c37a45398a72398c528889380c62914363809b012e224a627c5f31905303606d8bbf865e0bfa504c32305f5224e0f98d2e8deb164419ac3350f8914e66ed8a2d0dea160c51e8a09149214e42088063148a1ab402286a10e7a39645148d451b5514e651686f5141229240318a450b0628f46a58a351cb228a40208d4514b22efc22883df008a018c52286ad0ce6396451485390eee37f229cc319036201140318a450d5a19dc0ec8d4b146a010429c807d1f3e1a8c21d81f90a36089c2a88893017a30ac0884bbf8bde23ac5e38c9b1c4d28262c18a3d00c6291435f8d4b146a39645148a0914b22ef64068dfc941306c420d89ed011a26cc2f7915b18191bd60318a45064e093e35f87c4843b164435f923080c7018c52c824f101a087234ac62d1a1908760318a59049e3514524862d0dea33a43658a3514aa1a5410e8d0d14710876127821d1f2628a237ac24f00c629642b28a3d1baa1bd234ac24f0a721c1434a8a091a791a561278063101a2962127c06314b2093c405869492f707340fb48c391860dca34aca510d2a0c6c5168bbd19a11a565288a550f6a25fc5de824f1bb61c4c3888707149a01144bd8eb514a21ed44bf869517e61de43c186fd0ca201743e78c0506c628c413c81f706011a565f98bcf043a28a44f6808d00f601e44d9807d017a036c0668a3923fa14c48d68d2b1fba1a545204bbd97e62f3c618821d145229544bd86b70d9e0cbc5248a350c5a1f3c1b1915114722e041f681d90a6e02f41814b8d81b615425c1c2790df925ee6ed806314b2027404d87050e0e48bc3ca424f94a2093c4bd8a549633147c5de497b9412398a417c82f0f55093e1278a5090732f3c6188c4e903b081418643b39bc24762127c24f1492018c52c8b8d0d6a28d404d809d0eb61e5c38286b7145a3754526862f1f6a25fc61886571a3a19641ef8d7f1471093e33e806314b23754526862f0ca2207410e8a29013a025c3d5897f12fa30c464d824f146a25ec51c87df0e0a195c32c83df076611bc7cc8b18849f018c52c8dd50f5625f464d897f186229343178651103a1f7c38286571a3a0f7c51c8bbf1706145c20d8a3c843b093c41c8a551412342c10e4a0980c6396c52c4839843a2d0c4c288391af2294241cc06314b2159451e8dd5049e1bd66e98c38849f08745a1898500c629643d5880d14a1087610e806314b231e452a86f5107229243168a09101a29446a68707049e2932504ca5500c6296472d86588deb018c52c821d0dea093e5a0807b00f201f428b8519147a282452085e5194a093a6dac3b7077a0ad417146f598f2295452683b30dea1c1c29c8dda8deb31e452a8a4d0e0e087441c8a490c5a194404e809700fa36d451a8e1b0dea195a6edce6314a136d663c8a55149a1c1c328821d10722924316865707be2efc28b8a3d08362e0c48b8d5197e634c263cc21d10722924316806314b2194403d807900fa20746ea880b0fbe)) (q (ReplayFast.packedGroup 6 0x146c00d82791a622b1295cd1eb06014ade3f390cb0fd52db63178d630e0e2db295ac7af062e145c28e851b00364ad418891c501b64a6c95952b5840a4ace18d8a789a0b1fb460e8d049c930a5472451ab852246aa958c14900d606541bd826d06b14abe1ab91b6a4231d5c3ac800e808b01149085219808a486290ec0452439488e0229222a43f011490f4009808a00228a1c0452285446e022911a97fb01145fe4725808a1c927f5c0451fd532e60228cb8981701146054b61808a2d8281ec045207940560229014a033011480c4f63808a3d8a7adc0451eb53da60228f689eb301147ac4011808a0042007c045001d004e02280129ed701147b54ebb808a3aea639c04518e53b060228ec09d9f01147674f11808a3c424b3c04512cd260e022898299f7011467d4c2f808a30ba598c04516612dde0228b7680930114024404b808a012a5b5c04516d501ae022806a965f01145974b17808a2c5a785c35f06b2065478552ad8a0a2c22955c6b50eba4aa621786a6a54f2b548f08af4a54b0114031800f0026004401f86a6a5471d6c65386a1085e025a950c62d0cad380e1948e02a53f1c7437f529d808a173c2e5806aa537146c28e82ff03ca00ea94cc16922a14a0619280db250137d63178df4a52f058c0a4529586523ee2949c6490c8e25ca948c6410c8625ca947c04522861f84946c2a906014196022801320c936de022860d0c1e36da945c7070d294a264008c4106294a1e3d284bf09821542942c04503e644dc33b84bf24394a0e5da91e0a44301149105281a2a20bfc93fc2a724fb05c41c1527b85560aa41815279a11e471c4ed52778c423f1c8795275808a2c5c37e5067808a004c8335273808a450c3968ed09977011418886a519761a8a938c4e724df147c2e48b190b8249960b28e34a4bf0e741ac82d1100d3c560ce8f14a4bb10642798452a4b71fcc92cce0f249949562e585c6a48f2b745668ae11cfa299a91ec2f5061d48be38086fb05a209ea912c0450022003c0098920a3771bec8dd86fea41b039c063885310b947fe02287551eb21bfc40091bb8c9a46de167827aa2ab01142e885d322863faa8a2c16f05f944fe022840320a619cc33b8a1109820aa40354dd99bb21582897c4e307a6126a891c019092a09f25d0c6bd1741448607c8314a223079c7af50b9810a022484ac43b20f7005c07e506d8ee2201a819c507241938d60c98e34a04b18b468e4fc9833a3f227fbc6ab0d453f4e40c85f5161d3f260ca85c29f4b04f41af4f9b885a15da7ccc2db04a53e162d585a5030646527aecbc324993d5e3178b089eab11a436940f781ee01fa7a7c995121a372a7a1c19901753d062f78dfb0a0a268c4d089a7121a327c5f98e651b9636b42ad87cb0f9e277c1f7815b08421c4c8794df78f321e4c27887051bee188279bc4db21093c1e14c82ea9dff02b40974ed584ae1b92756cda11956276a4c0c3ed13013aae10a86a29d3722ec4d087f49c6338c46984e8f88361cfc4c04e8d93b632ac7b94e83978e22b43f787eb0b4a0b042698d049d0318bc79f4e7b893210ea73bc707130139a6259849c9cb717943104e598a0a39368aa87ca9c8317242e08165028d38fe03285e09c6b02d40a34e27808a003c88d4e1f8be229426f5cd010b9217040b284bd0bc1377e104830c9aff06d40db8167008e04826bbc32b06c2074410b4d4b8742352a6b8c6110ed61ffa6a5c76d100135163b08d13808a0044009800f12ed33762398475096e103265dc19916d5310616a8062987703ec2bc4063808a018a5cac7070eaa2b125a0c0450c263dac008800f007a00ec18a4af7863637aa52cc6d51e811776022816100d517662ec80670bb9270e01189c294ab00dc8a24a51806a3f22526c9d91fa529263979110948b13b47aa4a3d8c6a35c2349c51b0d2528e632291fe946b02547834a31806e4482516c6491eb928a6326922493f31d9465d49ed878644ba4e5c6411f3526ce1669024920b138c92d46678cce39ea473c1cd1e6d224e3229122904b0114008800f002624aa370ccdd0135027605a89ca813701140078013002227e204cca83041a2b9204bc0451881018e0088ff680bf2aec57a902f15910176437891280b70cb44d6404580c6291402281ed013a1b82022c05b00be28d40318a45120a0fdc022405b80b6294402e809b145a0c7c51483170132025c0758e808dc3018c70f8a448137017418b805f146a018c522809b012e07cc36482548d330e143f6407b86c6377a02ec07b00c6291402f8a350806011602e8063148a017c51a80451ead01ee0318a4500be28d4360807a813b018c522805f0d8228d203dc05b14a228e40318a45008a01ec3d7897f179e14bc1ef8d7e80f701146d1405b80c6291402f8a351a961b141938a391e6226b451e8a290362023403d8933121a48f40318a45008a016c3828e771b95023600a81ed1cad01ee6a2862280bf018c5228045013a026c02e805f14a21afc71386750f2a20340ec873d14b2224c1938a2d00f606c418c804100fa24cc4d1853d18761e9a03ec869111e043c659822680f7018c522805f14a21afc34c8a5500ba389c4068a59013602743ca873d008a28a471a8e590a7a28e42828b6680f30c9c17e405f80f228f402f8445136638fc5a040798d321ea402e809d013601e452c88110f2e) (q (ReplayFast.packedGroup 6 0x4ebe1be806aa75b11949d5c4b7080d414e4da9052a75301ac2488f58a74f1bf438f8f111f4b48847d253a58332064c1b053a3929249327aec1f904262ba47ae87aa9217149448553a18f4a18f42bd857909d220da0d3c1a70c46061c087539f83fa4e763a18684a6a700449a9539b8a32454c4ce85c6a7331d5c3ac8e26a72f1e5c3c882c505321b0c17553959b9614bc2838abea7271b0c942539185de22729c7c765100d4e360f38b74a71726d49c4c58524594e1e2c2907701b6153425e8ebb228607bc18148c98b4a22b44be439591920e5283bc0db20ed4e1631e86b10d453e3e0948f8ea63710c498d538382c6052a9bfc61326fd4e0640592eaa6ff18440314ce187da3382967c63d259d4d9e0cb83611e2a0a7413e5363842a0c549b1857514594d06007821522414c4e1d0928897bf4d049898bdea68300549a7934107420e8c9a15341a69e201c34f9120a6274d04403906d26263b2c9b38f6b26fb00f418a534187420e8c3fc934126864df4041864726d60c2c354537da2364ce29bdc14310494de6695937790e204ba9bac361059a0c525a4c76316913e6e2c08f9aa6e7082418a537187420e8c009536f8aa204542a5536d8d7a41229b2d34f0c264d929b5c01308663daa954c3a301ea0c52824c76f25512e8635e820d08622e846ca86a70f4a4d8c9899048a6d3126437d5367886e00fa989c0fb26254d969a78611001d4d8e8fb831522424c4c9949361007547de1d191f6a6ab4d449aa48ef8c7a23ba9b0c4370d514d7e5d8935d81f24ca29adc2c90f2d4d662f193579bda29c29aac19d09da0b5c9a9c00f002625c29a8c4ed033a0b5c0085045835641129a7c0f90a4615fa9a6c30705f90a963cc8791054a0baa9a5c88510794d2630980fb07460214765869f1ed615fc291807ea68f12649174ed59daa0d629a2c3231d994d0e21b8439001e00fa9a0c2130c9200443b78b9ca67f0d8c17e533d8026003c008801aa6770c8c6665339a54a026c34787a50afd4cde10a90150afd4cd605080e8a6670da48418bf1119d4cc63b1876122354cbe1918ddea65b10142a5532b95462aac6b18aa6a6531924323803aa64f395c06f932580ca07da991c31f008230b63da8c2d02194c8618f804117254c7e351931d842a1b8298dc6bd0d4d4c661758ec2a62f07b417f5315842a0e8418653138ede1dc4713531182e215427b5cf6b0a4215fa987c04d0b2a0482986cae9150e3a24570530b8736201a984c75905ce1e52983cc450c494c1637f86fb03aa09ea8cec747233943de8bc90f69d0f1cfc31a8e86a32314148c887aa9ceb39b440087611c4d1f763ee8e74a6070de463b8e7585fa035c6174c8f8bde39d43e78c8f0f5e25f44c38bc71cca388e7118c54991f17bc1d383af191d39d62f78995131e26646118bc71cca39d2980c78d0f060ab297fc5071a214bee97d85c2a5fb146467e92fb8b8204f4248806aa5f3267c4d952f78a4a149c49552f58b063a2a787c37b1e1d4bce368858d17994bc6191921ca5df0c7453552ed840a00f2975ccfb25a24b9a974c58d0d963872973c7e10fbe17548a1427f853a09fa972c34f06960bb4177836d06d62c7a971c73f1d4e1a1a970c1e505f54b7e3f187df25a31ccc8a14fa18d463e8435252b583da19e24dad2b512fe2fcc28b92d1159226d496ecc0515194b6e0cd819d1d954b5613a8010a5a3145c28c89b5151a147428d801b25a21ccc61785d722864b5c3f181e510163dbc53c8fd715954b4628b851d0a36006c968853f9d7614fc0f4837f06014b4628b8519157e26d45468b2715964b161c592b799962f9a7b2c77110012e565ca837f07024ada5cac30125ae14fc5fe87e4936b4ad44bf88b112fa2f1c28b89b51eca0d8c5f992d5256a25fc458897d178e145c5ca8ac1136a3d941b18bf30a3a146c00d92db258a4b4296dc7a5039a09b47b152d986be06540a44f658a2e3d9456552d3872e00427b2c5170a322afc281918a936b145c5ca8ac1256a25fc458851d0a36006c28c8abf0a0626d47b292d300d60e6c1ac835b04e6049c09a80110ec2201c2f185a6a5af03741804f6587360d8c28b8b95158226d495a898516a225fc5f9851d0a3614643d28f6525ab0df4968c7cf15913d9600d8c7300d64b440f5829d158a3fbc0eb8361158607e47b286351dd21a124dac5170a3a146c00d85190f4a019c0348f63039607341cd8315136a0d82969c06504da0d641af839f02914b4613c86fd14521dac24d52cf8d5e1b82966c7e525970df41bd806aa5931f8c3ef837d17f94b1e23d883aa56f1e940358f6197fa3d825cac517172a2b2c95b92b512fa2f1c4bf8bf3258a2b243e7836306b20e1486587eea58b145c5658519157e147428d801b0f4a3dbc5f387eb070a1cf41ac83611ed20df456281490e7e064c7658ac2972b145c5ca8ac91deb202c9608cfb06f63aea5cad2b7256a25fc5f985170a3a146c00d92c50ec21d8c5ca80110f9a0e7c77a52c58f4a34c45628d1f0df94ade95a897f17e6145c28e851b003609e456292b7258734c456452b78a2e4adc565851d0a36006c1368ebb2583202c6e652bb873634bc40383150652289295bc5170a3a146c00d8279158a074413692b512fa2f1c4bf8bf30f4a4adc39e873f15861a8c95d8ac91d764afe6e692bd8f0631da95dc5170a3a) (ReplayFast.packedGroup 6 0x42a2a1acd8f062150ce5798aeb15522b1c57291f30836383c51e401f803e26e2683cd070cc630d468386bf1a0e43841ef942f2863198c3d3542f8a06149429389791d2625caa15d421028e374e0b183009a0f341c28c8dd321c24e6c0a290cf0b820d4c3f2839b0a3250ac3d383d11e6650b62c18f4ca857178ca0fc38507be507a867c99d079a020a6e9cd07282214641c28dd30fca4e6c3ef83632842058c8678e3508d21edc86d85c10bc61fec1d2808905a618742c28311062e50ac3f789a31352308c41687b51b1629b2a15d35915e53a3e56e8aeb15e22aa45638ae50e0e3a3aa12c6070026003c7a64f3d81f210cc01f4dd39a0e504479e83a505ae0b246e98089276a18743cb88111a9e50849cd540fa81e3dca6e9cd070a3202246e95423879610eaa0bc99713b5500e576873f15cd4ff69da87970f6e204279ecd070a324e6c0ca94211e7a18341d08013001e4ff40a353f5865e0bf29dac467096e140279ecd0727360654a1085190b8212c41e693f49a0f341c6808f3d276a1f7c3fd90e1282e1494a0154179a02102c23494170a3e149c79954178b8e05149ffcf4d1e654f7e01d92289e7b438468393df1e7a1b2c2058dbd8a4a36f279ecf3d070a0f7ca128d0107be2d1c2e08525081625dc4b9896b124e1ad49f1c7ab16aa296279ecd0127f60f7ca148013001e344c205896b124e1c1c79e8b43130a1eac3659064a7bf0e5c6834f45a7fe3d143f789a318461eb49ef4d079a024fec87094171a0e0e9468093fb285227f4a1185c49a0f34049fd93e3074a3404a1483df13fa341aa14c60d0b82509e29285270105341e9f085c70b8a004c00780971a261e9428187fd12f225ac49386a91a0e29624fec013001e27f420654258bc6507e9ec87ef134626846118bf30f562b745758d3115e1505e0428d0121c250742e3941f0b82508ca0b846901124f8c30e857b1c6a058c3f254238ff61f7aa0fcd0121c250742e3941f0b81508605893f8a83f0214a0b82c905ae50543cb86cb0ff62042a0ec5250a4e0202a0dc57b0c3950665708abd155a2bd45748f490d293d167a28af4a82f102c207801713f9505623384b7081d5026033806907054f8e22d83cb08154386a0490e127c650449694f55a2a248b41978f54a81343849f1941100220b3c04b94090c8619bc0eb54138ad610eaa08c19d032a33f2a07cfad21d1503603e89a2a81725046fa5409a8121934a005409810a4f8c28c8019002a4e6c0a393f927fb019c9fad3e508114f8e870801927ea4ff4321866f281200440a1819d0b8a267424893e2a8130b4ca03c27303ad50161ce839f00214ff69fa90e11a024ff40ce92d2a8071f941a985c6a7fb17140a192d2a7eb43849fa86c127f9500616b82cf0df94ff687093f508ce00642068d0127f6019c00a81470b8a4ff42e3851f0c3931c66388af2a7ff24f45a18bc7130a1fbc3d68af2a7fb00540a385c500220b2416b87fb0f2d4fd600c840b080e190c33784b127ea4fee0ce81950b894fd60088097059e075a9d8c3a307420042870d0e127624fd423480870a3200548a9854d27f305840a353f5a7624fd428c8b5aa7ef2f1c8f953f5810e43849d88019002a1024033814722a52be65658ae915f22ab29f2c4690a994ec600c93b127ca12249f1402b80561eaa9f9c6350d094fc655b863515694fbe28f8576a7db2adc9718ab4a7d72a342828a8aa7d311a422d8576a7cb021c870808927ca0e929f3c7ab15d54f969d890e1010e006400a93e1028e019c9f1c6c1080d4ec6870801927614f8630685c4a7633404044808727ae0e92870d3b10a322d6c9d8851900324384365840900d212c425b8dc90a321704276915306a61b3404482eb0f2e1ee417d53db95b62b0456c8aa3083628f2870d3b122a60d4c3f2838507be0e6c9ed85e309ca28a49ec90e10d6e4ef463850e1a762454c1a993db09ca28a41cd860709be13b428c90e0a7bf2bac56e8e8115e143863f2808900320f7c9e88069081211a435a90e0a7b74ec48a98353073604f428c80190b82122424b84e709b6102423486b500d6006420483df1f3643863f283850a9a20443cb82db05424f6463880db24460c5c87087b498e32bac56e8ae515e247cc6388a58a1c325f44c48bc7105a43848f993c70fdd43868708a6aa7b32bcc57a87ab16aa3d129eacb0d27b64ecc759905da0ba2baa9d9cadb0e7e2b629d8c01927621b2c35f840aa76300649d886c10d86101c03484b727664f549ec53dd95e63a4c55e53d9a762006436084070962019c33780150b8a0d4c9e753c18f562b929d9c6c10c1a1d849e093b2a76300642068d01081601a425b86cf27ae4ec49eac4ed011231dc9e853b1803234049eb83df081a019c20586b514522c341c285c527620d4c39e93d903b24f549edc7ed13462504611865b0f562b729ecc015279d4f5e306876127614f5657993d39d662b829e8c2eb1c854f3e17d8301064a037a9e6c33105f54f2e57a85ef15914f262f78ac0a78f17bc56153c58d162a9c20d8ac4961b2c3456d863515b14f0e5658dcb15794f063218eb0a77f17bc56353bd99961fba9ddc2fb06020cbc06f53b98c5e3aca9dbc6490f4d251e4168946a76b17141a987e4a76719bc3218019080e12c425b85c509de0d5c21f869703ad4ec62e08519081a102c25b845b09dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc948e754a18b9a33b2a4fc60d0c1e516aa4ec00f028d526e00a81f6a9331704a2b80871339525e4a08c2314b24f9aa46c40f291a4734307860d292b523c3d3549380c652467138314a91f193c0ea801103a61d8c400878d05b1523635a875b21b610242058801100e019c03492550f1a183c3068147002a003c14082d90d221e9a683d4630f9e34c4684440f9b7a103c68384bd28c151e628c92f528f215eaa30c6bf28c1522e16782c9055946861cb91a0a6ab2acc9aa8ac0a9130e743068012a90f09c4380440f9b7a103aa42c6c30d9e1022a3fc5ef158951e63038e26a7f706749fd5003a0062b02207cd0728f212f4207854928fe19bc7aa5483a3e64f1aa3fcd07097a102435a94790a92103c1ef947ea8cf1934a3354819c4e4e6424b86fea8ff4a749108f5503b20a6c0f4835f028a249c4b9892b0c5a3acaa3ec60928f62dac3ff4f2b8c1a1dac795547b8c124fbaa3ccd071baf375c676547786ae1722a3ac1991c4d51ce598837b207951c629e8a8ca1b316c43fe86fa97ef2fdc3d545af8a4a16ba6f4c6631d6116be00b84991bd1103e683840f21b216bca18542d9576141456450d99a0e436400b85252859519655b9465157951be164824aa8db2aec564923315e151ae4ca898f18462f1c3d587ed15e551968f98ab4a83f05bc0b88300a1c310f404384dd21c1436686c840f24831464a1850d9881e341c6ebc6c119e12d4e54593eb1d2529165a98dca881f341c6eb840f033a16c4a268a45160e13b40094a459bae341c20785b1289a067452285cd097a10240ce86cb0d9e0e94306941e948b12f4676924100322914009440f9bae341c207846721b215241fa94650b9a146436590e10c3251a60cc819528cf02ec03f54659a0e375c2078467097a43f43aa8b07081a1734795875516d21b3ca0f5463980a2a42a0fc3a30742344c007922520ca419c9dac3690636348a207c4bd276a103a796c0890749375e68384bd1e5a375c36591131869375ea3185e31bae341c79685cd283d438687083a4a6b70b5c9ad5463a8ca1b2ca3154659e5a518c2338dd71a0e0f7c2e6929d0a924f641c2881119f1518e68384bd1e5a4ed628c90db276a102267cccf928bb1e5c79fc2a105460c0267cc73d0fda268c4a08c230f562b745758af119f23cfa9dac0171bd1375e6838f2d0b9a12f41ef8dd7033a1fec3fe860d276a51749ad801328c31b2c204545d8c1a1ff43fd819d26b6516e6898db728b3004c008800f12d6249c383945399ae3cea6ebcf2d0a32341c6eb8017285b0f346f44dd79e5a14649fd8d07253a17342a185490b9e12f41ef840908d60e84a1686cb070a06d43d38dd70d6a1d8432787ff03aa073c3c682ad06c6514456e8a9715d62bc4383941716862962a28c7ab12fe2fcc3e7916514dd50b69fd899d001e37a66f485c8a7f7021c0ca899d0b913cb668384bd1a0233b492080170a4a37a42e48f2d033a0e940ce80891d6218729aad23315b9438616482d71c8543666808ced002e37a429285c89e5b18349b84de982ca06540a34d079a0e37a4796851917593cb66838de90cc6500479690e1070a518486c819d28864d5436283f728954d5686c819d1e5a341c6f486632802518487083852876517c27680130d7e517286ccd071bd23cb4a2990d89eab48841804de9a8a24feca088f2d1bd23d54a218d0721c20e149aa83f50d96512a9aad4112886178c28c838521b6517c2e3873d09da4d541ab80130e022584a2e862b0c8a20943fa89a31c1a3164a16933ca8a34feca088f2d1bd23d54a2185191a0e43843fd87fd0c1a2c1ca2f93b521b611a4a2c838528a13d561cb8f2c9bd34feca0885191e5a341c870838507be242c5a392fd19fa17040408927010609c41a990db08d2119ca3094630dfa18ac32286cb0d9e4194491945128b62d0c4c28f551bd224e2a31c9710102020c1c2873d0d963a74832546187363cb2a2dc65b03b24c029fdcf2d1a0e43841c28d0127f648ec86c945b28be1ff427680130bc6102c3659446a8bf1bec37f87a506ae171aa2dc2d7160e020286cc5c10b8a1e941ab87009e5b4364a2d94111a0e198ca008f2d07495176007944a9e5b516ca088d0721b2198ca0090e11e5a29143fd87fd0dfa4ed413d82990f2d3cb6a008cfd1e5a051c03291b70dfa1d541d2545b9a0e4364331940121c251740ce8a450026516aa12c51f2849517668390d90cc64384485945b8d82513a796c5271e5a003aa2ac19500fe149c2e1544fa876513c20354538d8250ea86cd45521c2341ca299411074a438468394532822515428c8b150026003c1c294570ffa1fec9da90d908d25144a2cc6cb12e55146009800f0f56262441687970d9e0b6c491922d21c624e286cd0d928a21022a2bc5190b82170c86d942127c951568708d0728a6504428c808905ae513458390d9010211a422d854d284202bc67e8b9707421872a29cd0127f651344fe94270b822914276924128a301a48dd49fd9a0227f400985c7081a1e94a27c069245d513616b8f6d2375512e4b885e3277a25caa24ce0f23e5511e4b993bd12e151165a390cf0b81510e00784e52477149c91d544192e225e400d896b12c250f4495543f817a0c02a1bcaa715022b8c562943714d550f62828e86a87712c41e684069e7b15e479e93eea87350743d354378836) (ReplayFast.packedGroup 6 0x54361c594831ee5542e7589509957a48cc56555078962450aa59ca510d1137a622d8de92965541654a8aed150243a45355503830a2c3aa59c9fd08b61aac36186c1289e52cca748af2a96754043d5897d178e52c4a2b873f2965540654d891515e9044e1868113062953fe39f8bc318b153f61c58a88a9e71714a798146a9f753ec9e087ab15d62aa455c943d158d53ee4bf897d179e2f1c3f594f90e7e2b0c6e58ab4a9f32b146e58ab6a9ef348c57654f58fde53bea77949ea9e7149c2e054f180c6389c18954ef8e7e538aa1fc363287d53b605e810aa9af149ca6b54eb816a00eaa74ca97071650caa73caf315de2ba43d58635130a2d4457c4be58a3e2f92a72d01f27b9538e1c58a92a8e3066ca3854dfa77e2bcaa38c1930b89407e80f8abca89f116c3318c35289d515e6d09470a89f116c3608663081e50eca2786fb0e0207443ab92d528ae537c18a51d5892e4752a70d2d503ad537e0cd85c4a9bb0e2ca6dc5ef151927f659389fca9b30d341a381810261535e18a806329a200f2a6ac60f081e4732a63c00f0276519c0355241883643b44be49fd88b6490422d89fd298d534e83280111d2625e24fec52713f95346107831493fb19bc36089fd080d533e55a8aaf1a2a2a72a66cae715923b2455554cb9bc23ff2a64c0650276020413d54c7a862116a9a5d34b03c145fe8bf87aaa98b1e9c11c864d294302bc01d54998df60b4438054938eda3db2a46c20905b152160f791c0a8cf1db413586fca837201c5e985c0a7fb07bc17d4f5da9324e6ca5b854c97a7139c4ce4467853a0c0222dc40f17a6119ca508f5d08b652143678067096252ac2e394bf1e8e02d47a64f5d8f4a14647c38d011d69116e5e994bd08b611a423394a1164e3e1c3f287791eba4ed61ff91429ebb52842068d0100ce01a42e085c7214e4c147a380b50112506a233cbd308ce1e9428c8527081a34040348701245e07344fec06728124f3a379c64d25aa1bf2233c9fd17a63d7425e8ced0a924a74204948508ce4ed49fe94670de61e9aa33d45d00fe05042e4819b01755176326826f0e014ff69da881127da3ffc3cb807f05321bf407a9466a76b2044a2e875924221d5c0088977124624849da89729ebb27f45e98f5d290a1b3c03380690962102ca5585c7297e429c7a3801524221bfc13d854d01120b9c9fe53ed826e05049f6806aa8af064c0a0831503a201fa7aec9fd17a652f435a845b08d2103ca4983ff0a9a52fca619457291a1cf437b86f3298a035479980dd1eba01aaa62c3ff0b861774058807f1ebb07a40eb81f91eba2a5c56e8ae515e649347078da09ebb07e43d5898512fa2d445e38f5d152249345494f5d9b423d74570548da91a178ca62545797a652f4234845b13fa530c20794930a9a52fc24b861d28ad531606e80d500d63ffc4b8892312423f5c4b954c38af653063d380f90c9a00eaa5fc5c1296e171aa5ed0db0da652ee3a98e06a9271034680806700d217042e381971e8e38d490886ff21fb26cc18a49fd97a627f425e90fd0812119c795840f19da4a743aa91cd0c1e16c47b69492a91b170ca2b85dd01624fb67ff807ea6fb508418049fd881e2f4c8e6860f0eaa5234234845b28f62c543d3864d297627f42a6922d01aa28949be49fd9a0227f437f85c7059a4fb2a5dc067081a03742a6548d881e2f4c3aa90db08121bfc2e3806700d226cc9f6ce35062933e65648ae71a2a2aaa5e9c40f07be523467c85030a32147c2938ced081a102ca0a8d0100ce1ad43678bd30fca0d8c9f685c527ba52ec0fc94a3862a528c18653ed828e38d40ba807f03760c5418781f9062e0c949f694bba9762bac5728ac70bde4b8aa5dc7ab130a25f45a88bc729621a1ca59ca7f15264f1c7eb54b1958a527c62a53ed94ae27a45708af315d22af45658a71274639e4015916501820b0452a4bd380d2019ca588bd327b13d16187830d0076083c7134bd38bc62c347998f45061e0c340fc8cff27da02f4a598add15d62bc43838bd2a96317140a394a5810e02143b993d099f333e4a5094af294a1ad4a5094b0a9733eb46c654b7832e5082a58c7e522860e0425885c71c4a3d1aa52ccf9294252bc20790db0812171c0338f471c6a02c47a6cf4d0da60c8c8e0823306253d363d3869106293a3e10a831499f333e4a46840f1d1e11a422d84670d6a1b3c2f183df296e52e47a28f4d250248b27a2cf4529493d367a689f11e66289418981cb05fe152406e8f4727353d36303860b0af6281471390a31e993d1618b8f450f5a25fc4be8c31178e52c2a5cc3df27b152de676840d1a02171c03380691c6a065c2bd94b58c3a022427693d09d1f178c1ef90db0812102c9ec8067094249547a38e35032e52d435b8e8f0c0e4dcca4e54b58da60c543488a0ca9671eac015897f0a0a30c45608ac914b22b12a58c7eb293e52b439f8a5915cd3a3e7478b0d0f5625fc4c2897d184630c44788bc7221e1fbc3f593b31d66195c01182932806296450b8a95158a2b8c8fa8ec51f2d52be2e094991a0152b61c58a9099f352ac35a8deb08ce523440883df27b2529467c9498a957436c20484bd0b8133e62a4929d0f5633e44bf8bf31a0e52a61c58a98a94f1cfc6d054a5952e0e2c638549f87162a52a46c40f07be523428c851f239a33b4593949f283a428c10783152947)) (q (ReplayFast.packedGroup 6 0x9b4134803f086654e2a9ec6410c8600eaa9dcae5147a2baaa9cc5250026050c2e45537956a48cc56155358bde2abaa38d471042d54ce14e87e0aa63450c9e7552f8f561cfc4724b5396a654b655c8a97158e3d3e7a78c04aa572bcca858a9696a724545a955299c6a15faa93c62d18b12c1e3aa8b06aa4b18d43445523807e00ec2be5517853a1c026ecce2f0836376222dc45b0c4551c6166947096bf0dec5af55118f5625fc5f98d0729ff37b453754f98b6644ec94e54f78b2248b2a3cc58328f153d63838e8ca9a72f1c64d94a5155a2b2c574901f1a295236173948ca97b2a5c8788af0a96b332ca52d4f50fd552564448200a86f50dc5535471858e0ab2a30d3b317b5513e553893f286f2adc5718ac51b7b141468a42379b7a08daa18c4df09da1e5a8eac525214e4754a4c8012a82b083c16c5407901a39b2754c5bd1d513716a8993a91b8a4d4a9ffc60f028a468ca2153e385d61e5a9ecc20305b14f5e53f873f15014aee2828fa2a0970814186824303ad3d8e5758af129aa2b727a6c5c10b8612c409e806a9dd713a427686a89ac31924a0382110021116e0d88a68881f09e41b0423788b6103c6b08237097a152494e8469a4423bac7aa42379ac2146411b94311e9a11a42a387bd08120bfc3d38069039e1b340fb4f4d9ac214642a680d5046e50c420786cb21b652ac7a6860728e13d3611b8d610a3250c4916840f0a9a1b2c86d80d528c2301a49cca4b142e2a9c57189dd14d62a048259436846f116c6b08519081e0f7c11b84690a8e24e486d84092956495491d8f63257600ec7a652bb8a324eda949c1e5177d3d8e2f186d31ec62c3494981d903ca25cc7598926a52747043694f63945225cc01f803b124e24ac3168eb303b20c0417f8bbf06aa0c5c2ce86ff16321cf47e18970927319bc331c4051ea908de22d8c771ac2146420783df0a9a037406a82371bde24e486d90a70d6e52f43d3864925260204331493987be0ffc910806b06b20d6c136827104d2050c4b9866392ee020ca2c42379ac214642a680d501ba02f4916845b18ee103c1ef8663127212c41ff85c10da608dc4b9892712ee1eac4bf8c3114b225ac9ff89d3807a513c3aa92ba846f116c6b0851907be103c63b922d0a9a037406a80bd0cc624e425885c107fe012c36990a7096e07946eb93d70c0e13b4a30823705f6092472142378da60bd47218237062524e6910806b06b209b4138897327c6249a331c5190cc619bc20184050d863d8c9119221050a0c5c1ac826d04e225cc4b0802f119623f44bb9445127224ac491896b0bc61ed431a8041264626144c38c2311e22d4461590e524ba4e7c4e981109baf0794008827304060b9c1ac82f5049535866eb8d609ebf2bc457a8ae715922bb455587ab0c6a53fa6b0cd6108161b2c6b0840b0d6a358420684a108b631dca0a840b081e544491d83df0d9e534c51494951ebe147c2e090a70bc6181c008827306b20d8c9ec9497294a52d4a6aca591616358aa5acaf1150a2b9c39f9526a94b2bac540831b29ed525e56e8a7d2766549a7afcc7707be48ec20684a129a601a403394f9145231dca528f5f0f4a52d42e04f5f98ee28a4a52881107be4d5491d8f5f292e4f3a7afc011280e3d7c1638796a92f0d8c51493d901124f4439e84ed0b8a0d540eb81f9292e2bc45428ae706364e8aa4bd4972a46268c29e8ac4a92b3584207845b2a220f7c63b923b081a128420586cf29a628a49eb94d52a2e5252a91d497132a358aa69c97312f2248c4958081124e00bc47e8977010601fc31687ab29a625fc75985090a162f3c5f989c30a6e056c3e754fb9e8a0c541929460a9f307dc93081cd06b20bcc18653e392d64f8c4bb4d618d7e3582a38cc07064e51c47a24d618cde3fbc6b05407a80e00426b0c66f0cc6116c2079511247631dc1ef86c10d86101c0338069094212dca928d6129f2147c2e0860729f61dcc7af8080a9f720449cb93d10f2e548c04054f9866e1684a7294fb0bc6537c9e385c10f56140ca17897f130a25f40dd8bcf12ae23c45a88bc729f2443c3438a3d23e61cfc31a81f9006a13540c4838d113a075c5878257117e220437480030901358691d93a914521cf44b9892312e20c6c7e1942f1ac1549e18d8fc2aa4b5354331845b2476103c1ef95170f4d548e16381d6aa2f140ca1791cd0c1a16ec5b194d2aa271d549d4551189623404910866f06b20d6c7aa81450bba09c413690ce9e8f40bc561445b88b61acc7a35461a8e203f27a3c45b2a261464a8895170d96518486d806700d212f4a9085830b82171c8538f470c3a005471280890eae548a79cc0891e71548e13d86feaa431464a5f854caa3f0854186551da94248a2a8dc519297e4e6c4ce9519810e5082a8bc45b081e544ca8885190d96518440691cd21b6019c92a88010c1e18343b1949caa2b0c9c17f87a7039e27baa89c45b2a221b2c20555118d7e116a4fec30105f60ccc06f445b93fa116c33186c1186a33c2750caa915e62b1ca6f8ea118a9542e6028cab99563682a3dce2f15d9513ea3d8edf09d610f26f4c0ef1c4d27f622d86ab13fa513c22d86c11bd22bcc3318eb129d137a64fe944f08b637a43f2950b080a450aa85c6c10cc60f7ca858eb12a1b1eac4be8bc7193652c4a88950d27d55446a868a8915262a34a87c5ef1a29) (ReplayFast.packedGroup 6 0x1eb41c588e50e7a1bf4a1c88e6aae72a24549892115162a34aa9c5270276034420d9553017555be97b87a6aabb146406e9564aaab2c8c4b95501830e5402aa9c0e12321552e18f804101ca1ec44be8987193630ac2b0950182fa043a70dc66d1c3654045794f5f980a2a6a70dc66d0d821b0caa58ae715e22bb470d94fb1ebd386e18b94a91c35552e33686c10d86552c5728aeb15522a5c39f95532add0cee1b5836d06763fd47cb555395ca2bac39f8a83149e278428f94fb0f4e0c5c192929114da027c6d083690716268c4d48e0d105a54ec34383b7083210540d28a50aa971eac360907f299953ee28f87a70c82190c332951d05fd52ce1f094b2a99b25f45e3898516a22a245498a950e7e28f471787eb08222a342f194478a3e510ea7387a68cd719ac11b543392fa2f1c6d04e1b976a47ca378c35f0de248ec2e3852506be0d6c13c8385288d19b66dc866d0cc21c6c36186c10e5e31cc09e94430bc648847aa835b01ba0e1475894331c365334a2754e5a53a454aa66d5551559510e09e87052442507c1ad85c3070a147ca198e631ebd510694e8cfc9df7473436086090c1e18342f186650c8619043d294432ab65334a20836329ca3bec1b054f19d923ff455a54e5828a16f401e94faa883190ca209544a99b019489d8375028a4f3aa21d1cd0c12178caa985b30b620d8c910837506c2495477dc27d059a0c54070944315e22ae456387cf1df63ff2a21c7ab12fe2fcc3e794cc8b7f36e41cd85be9b8b510c5a345bf846e19e40f681f51b8a539491082f329e21e2c26185bf2aba0d822dfc5bf0f4d53c66dc94f106c209f4aa5941d095e171aa78c145028650a473694f0a9cb55741ac5429a9ca50a2ab8c60d16ad554e1ad85b3239937166dc82370cf207d40f6955d1b895536555841b159137161cd83610b6e1e9a6dcc2371b8a36e431f9570a8e751cc3ef52d387324b4a6dccdc50d861b04ab986410c8619946dc8af3150e25c418d8c772362173405e94a1019a2af4688859f2742407a6dcd5730cca190c3208dc50d8236e4948814518ee46c460985cd294203341c2859f274250ca6dcd5730cca37143608c7706f20bec18b87b512fa2f1caa685e30b6636e4609554d8c8619043d2954d0106051460985c9070a24149a7956caa9b20dc3d285d10b9a3974aa69552aae7371411b9571aad219e2ab7d3bf1d4e2b1aab6cbc7182e4f1c8f9947eaad70d8416c8143002155a663b81f51661559ea00819d2a8132b665687ecaacb4a742a85547828a551c5a3556388520f72ab0c5c30b8204f4246806aaabb50e413e550f828a2d1c89d835b0b924a740b8944b89661782920c2370cf1371611b92411b8a18fca1e91712aba4d4a6e2d2410c7e45c4a1e86c3046e543c6e29541028606740cd840f042e0d6ca2586789b8b543c920863f22e21b0c11b867903ea07b410b8dc5033a066c78a944b85e60c4a6e2c5e30c7e45c4a1e8013001e512c1c287ab12fa2f1c6e2813d06ee0d6aaafd42d19f1543e920863f22e250f411b950f2a82557633c81ed2ab955060079064aa1f490431f86c1046e19e40f695412a1e55765d685250a4e01faa87c63f22e250f44128013001e4cf44b087ab12fa326c5d685032a1d45c63ac9170aa83147caa05557920a15fa013c0131c4e009aa1ec4970eae1bea920d43d0d822ab43618aef248255565748a870c6a2bcc3d5898516a24e7c4c38e6512fe2fcc57a8a2313d2295c2f187cf0f96188c38781a912b950f692085e30d8250f4aaa85e31c3555565728aa915d62b1c39f8ea79d4e38baaa4c70f0f9550f611b86c12482178c303860b1c362b94575873f25c61fac0fc89a71cca1884aa1881109e244849ad800e9c371eac4bf897d130e308c5f98bc71cca1fac3f78e1b05821d1439f8ae7154a3b143e58fbf0c461c3c0d48a4c9bb71fbc3f582c1253a1f3c31182851bb5386e3f787eb05823e2450b89dd15da2a9c70d87caa4831b0411b943d0a324904aa495572ab64a740fa86790c82190c4b85241a87a146436082372aaa555caad929d03ea19e43208643125625ac39f92412521556e2a5855101b61672920c5cb253a07d433c92230c82190c18b896100361eb42f79240aab31d2c42255578a3200540a28b4701aa551c2e581f51ea95556360943d2a931464aa0ceb10c82190caa094e7a69e5532742c73f1d0953962498082a8cb124c0095441828a510271fc0691c7d5106320864301023bb2a1ec6c10d860cdcaa4943d13d2288c5748abd15de2bcc54394e7155a2b2ca728635063607ec20d92ad07c2464405482f0a87b5524360944115ca2ae45548aeb158e537ca1e54418d82552411b9465168e554c3d386790a4a07b4a2055538c82190ca20d4412aa317bc00d54658d861b04aa487ab12fe2fcc7af82370f9e0d8ca32954f0cca07d40f687a70b6e5512aa7d41f279d519600a8527028a1724aa284b328c9552e75f9396aa931b0428f95490b822414aa5554daa7a15faaa5c57f0aee03cc2cf55498a3e1e9c32086430cca507c2f080692a8e0514a9e803f0afd551e2e484b3244255168d0835aaa874a443d386790a4a07b44b95465a44207d491183010cf20c5c05e86410c865284a388315070a50cc3d6897f12fa2f3c5e394651b5a2b2c56191f3158955064828c33007d54fe28f85c9028a))) (q (q (ReplayFast.packedGroup 6 0x4f3c9f3897d178e562c2e692eb0f063dcc63b8a94ab1725f45e38aed15c61fac3a58c8313ba285c525844512fe261c6118c3117e639948488ec5232e562602c8819120e561658784f702f6189a70bc3df1c2e08da9e7ca8115c62b6c58687ab12fa2f1cac28f73152a4f3c9de4ffb9032230c7fd8b0ea79f0de41c28e29182604f40a293cf2b0f0a6c4bd55858f5625f45e38ab715da1fbc3f5874b1906277450b8a4b12fe30c45f990912af255ae8fe91e29fa7015c5408ae30cda2b6c4ee8a1714962c3436984450f5626144be89871312300c5a88bc71fa62d0c5ea882d0bde2b14ab5947f156d55ae2e692eb21a61e0c11b547f863617d42f985ef22361fb43a58d87173e560c06193e99c92262a88dc31b0bea17cc3f4838d21ba3fb46c3898b03be0a3c14a88350456264c0214fd38f5625fc4be8bc715da178c5408fd30bde2b1488d831f1f9a29aa88dc5e30bde2b144c28b5128fe1fb439e8519131220b42c08fcd2aee4fa47cd8579082210a42a580f901f639e401d929d223607e4172950504da0e5cab5547f8fd255eca3f4fd3930a2d444d78c3121222fcc5e785e313ba285c5258ab72af23f4c18b831f14d6561c60e958521be2b12ac3c9dd142e292c1c287e91f721a0c56284d52b0b180c5878819240b45d43e74fd398622adcabc898516a226bc84892051fa5560e00281fb08461a22abcc3ef0e22195a7e9cc1d17e647f44ee8a1714963f4a902cab713ba285c52587e92af1015e33686d300ae29fc56c920519a23544573926991024ef2902cad91426291c58684450f5625fc4be8987186235445e38e6515ce22043f68c1d0e8e560c55a8d5d278e17d4902919d03b6240432c84f70e1629340d78628a40b2c3456c87ab12fe25f45e38881156a1fb43a3831b179e30c42f1851f1d624814700865924d2076428588bb05de2a4c1bc93cf2a9e04f42e155838b9a4bac3c1823721a64f1a934cc1d13b2284c5238f3b07ce49a2902c7ed0e8e30744ec8a13148e1c2c7f6c5f5018522061c294e306f238a46098145027a30bc63b8b310b9a0a6caa740578cda2c3436984450e7e220402b8bdb145627dc7f6831d14b61eac4c28b510d0e07e466c85ef14f13fb639f87ad274625fc4c2897d16a22f1c51e91f309aa0e340c480771b0e222c5cf8201078e071445d48c59aa225fa02bcb0d088a0c6c02b45578e7e2f6a19ccc3117e6498a02bc73f0b421eb49d18fc312fe26144be89871312300c5a88bc7185620b451e83390f92015c028804f0122014c047809320220ef46d081d906c60dcc51791b105f6231405e83250222481202bd1f3031213544ab81fb03fa00d439f8a311b0e225c5cf8da1078e015c45d43398f5a25f45e391f3130a2d4451e897f0e7e4e8c0fd81fd1f86168419c8d5114a50ce60c484d512ae2fcc01a8a311b0e225c5cf83c711760ce402bd49700ae098c7f643c789aa155c1e3842286730cdc19c8d632951525e45f88972b05220639f866d161a16845218a7d1102525c18d87ad12fe26144be895716a22f1c51e939f23e613541c28a31295a22fc71482570dd23fd41e28480910319b453e873f161a1b4c440831b0f5a3f0c4c28b512af64f22440c44506362acc56f8a0f1486275439f8b0d0f5a3f0c4bf898512fa2f3c5a88bc7147a4e7c86e91f309aa28c40c4902d1b0e22ec5cf958511020ce469155859566000c0528dad0845560e440800309021b8c374870b0571560615c86e8aaff23841f8557b9f8655ec341557d8e7e252c4d08a3d0fd655ee20885e32aed55e63d6897d178e26145a8897f179e3f0c34190dd0fda13540c480c2aaef16049f7553181c2043aa38c0e1062150ce07c8429007d4bc69789409141148d618d831d14b542d6549873f152936e606a918c8cdb42d4579866d0cd61cb46dc943324694266abb9098a46b2ba43618a8706361b0455687b512fa26244168987185626145a888f10e5a27a452b866b15de18d49cf94710fbe1f943c5914309861284246923529f654745658af903da0be47178971231a1d0404f8abd2a12534c1f08e1ea46b0d8c51189e914ae0c9417a8a71231a01040d88993157a497482283b7021e0b8491a54718e5a1b0c2e88b310ba617348a181f518c654c49808301002a005c14194a128e20b3c18a509983ea2cc484c5577854e1c8c31f81ed22861244917557583ea2cc43f254cd92b6269285ac66d0cd61cb46dc90b5286718fc33c81f503da2cc491790990922450a85ad4330cda1cb46dc86c115ca2a5c57594e907161cfc8f989a3134e3834732868703f242d466c85e3288f384453654338cda1cb46dc86c10d8653343d5897d178e52942f19447278e52c439f9432a88f147ca7d8eb1288e2d6c1928905106e170479e85cd0b3d5336a6687aaaae7163c57d556f81d600eaa8ec67905fe1904321951ca16b147c75890b529cd554e31b868295f7146457d54398afe386e230857891cb05942e4466d8cda19ac3608e1b0c7e1c6c4728ae915e62ab433c81f503da48bc248849900d625c4aae85270276034455e80bb01c23ac4565841b2321239670d871b0c7e19b4335867903ea07b4917849911ca42bc4b948e58cd6386c38d863f0cf207d433681ed245e1244035955d09321b043618eb12ae655bc4728a7514f2248caa98a7691cb0c6c31f871b03da) (ReplayFast.packedGroup 6 0x55cc3d5897d178e1fbc1c2900d1fae37b452e421b8cda1b4c02b82252af614642f1821b278e1604acc8721253a51042ee854cab3319b43698057044a55ec10d8ae714fe0c6cacc95ada1022a4aaccc66d0da6015c112957b04362b9c3d5897f17e61c9c4be8bc713b2284c5238923071a465cad1557b8e3e124427f83ff0b96130a10dc057044a178c10d8721253a51042ee8cd70c5a385c8c6421b843656ca924c28500d5086e66587ab130a2d4411b862d0cda1b4c02b82250636492410d87e92af6515a10dc31b131220b49f495770a561b542229573043555de048809307754fe667e890b24d336e48c693ed27f1086e18d898516a25684316959312fe30c4635926914de0f0410d526997e649a2924c31b131220b402b92490122024c1dd9221070a386a924c98516a25684316959312fe30c46358bf30cda1b4c11289230fd21a0c2089249212249a6aca95a2a493178cabb93ca924708dc33686d300ae08943f6873d075b178c91083ad24924bf486985ef2b310eb694e82712b5a1bfa112c0570cda1b4c11283ad14fe2b649348922ab1322043f7492393b2284c523844515ce248c25087ab12fe25f44c38c231d8a2fcc5e38e650f961fac3f790092b11248e4918ae6ab131c4c160958892471eac7eb897f12fa2a4c5f98bc70fde0e144158e1a875b089433680570da6248c38e823728fe0eb43d5897d178e56daadcd2cb165556de3f78385137a52b21d6c445075a29dc3d5897f12fa261c6188bc71cca56da833c00f20cd56de51589f70c5a1fac641874b27a10eb638e8237075956be2648682ab3f132431043ada8fe0eb4acf55ad8b720d7aacfc7ab1fae25f45458bc70fde0e144de43ad8c5a0c6c3d58fc312fe26144be89870e9630c45e78c0316a22f1c7328c6b2b263e241d6547f8e3a124427f85d109854f46311862102f6211448084f707de12ac32b43ad8fde320c38e8445071e0eb441893af89224dee27f84c2937b386c78793ae9063450c3f243ad908a20c418d8b310c462bdc14283ad0086030c0ed822a9247089433686d3088a248c4ea8a43141e2b7c3d5897f12fa261c6118ec517e62f1c73287cb0f9e1fac6418621052a1d2c25595889247089433686d3088a248c4de89f714562a143d5897f130a25f44c38c231d8a2fccaca8b51178e39943e589af19061c4cac4521ba1ce3e5a8bdc0b10601248e112866d00ae1b4c3d589871cca3e2440887ab06363f0c491873d00d21c7c24884ff21bf4f443cb82c50dfd248e4bf8c3112fa2f1c3f789232122567a806d2211c370d6c1ac813d2b35248e4c28b512b4218b4ac9897f186231ac4be8bc719061fbcacf88dd97e65654ab542258cda015c36984450bc6386c11288dd14fe2ad49e387ab0636147c4c2897d1312300c5e3882d1fa62a4c2fa89d91426291c2f186d51aca36844918d0503be40327e9c71d2b1e09c41bd8b230fee24ac326943d24364dec1af4d65870a3f4ca7149238bea34143f682df201a0afc8bd90e303b608a4021883110663f746f9881891bb178c46e89bd13ee28ac53b85ef0f5629e44be851f178e248c539947f1b421d2c6b2831d21be296a6b2c7ab131220b44bf8c310c5a35948d58fed9c9219626b2c5f50be62c3c4298989105a25f45e3897f179e35947f6805500020f04063900a92471c74ac7827106f62c8c3fb89230c9a50f490d835f0286419aa3fc38507163f4c5394d658fda1d2c587884510322294171917a91bb0c6c3d68d650bde2abc28f8a370f92178c36a844522364fa446e821aa2370e141c58a8b1fa73c3cac748ddab5e0f064c38e6512fe30c40d88b910c5212a4950421b8bea26145a895a10c5a564c2f98b0f11ae23744bf8c3118d62624416871710324a845bf81af07e20f0434186890fd2086c1dd4d65930e3994ad384451aca25fc618898b0c5a26145a8959318d626244168c03179e446c7244d65888a3f4a112ce1b0bc619b4369844528fe291c50989d914fe2ad457387ab12fe26144be8987179e2fcc6018bc71cca4f1c3e585f30bea1f3c38887132b5a3594112831f21be29a2112d00d0fda0ad415e82249acb076c32a85371d26056c6b255ad9426291c42295ad149956d6abc8818a8ff386ca3f95b3937a27dc5158a850f5656c64bf898512fa2fccaca8b51178e1f2c4d787132b4551fe3d58e1b0cda51fc36955af8bc629842f790df155d56b648081592b5713dc31455a981c2042a4dbc64b136d569628f93ef0af210b421480f90de6548a7e9c98516a25684316959312fe30c46358bcf0bde17cc2fa8fed1fa6361aa3fc98516a218b4ac9897f186231ac4c4882d12fa2f1c6018bcf088a5694529947f157556964c38e652b4a569e04a80910c5156964bf8c31212256544c28b512b4218b4ac98c6b17e6568e2f985f5161e47f440c55a183fa1d2c926559f870a52a491083591dca0d6c13881f70bba0c029f4c989105a25fc61893e8ab3b2aec1f7946cab3709c4035559984e23ffc591801aab2f25fc5f991fcab2b2fcc8cb5593806e00d43444e1b8bc619b402b86d32792147c75886190c96249c07c8e1b269d564638e958f04e20dec59187f7124e1934772943d22e20d7c0ca8010ab1f2cc497d558d871a1fb2ac5c4910985250e1708942a79f12b43e54fd3973e560a02bc66d0da6015c56d8a811fa6)) (q (ReplayFast.packedGroup 6 0x124438042498c961264a1e91712a71090602b87ab130a2d44316959312fe30c463585e304ca3b743be8241049255f4adf806709224ea43d282fb06aa1722adfc06b244205bc18154479f4a0d6424883851d321bfa76ec0570d9e1eac4c28b510c5a564c4bf8c3118d60994abe8279288e149c76e8978a88f09dc13c881100ae1b3c3d5898516a218b4ac9897f186231ac2f182652b7e124425c85c90f2e1d5ca2355bf80d656fca17c13d0b913b762938edd285d56fe24b86f72b0b1404721557d8bc63e942488a290dfe1c043ab8759288e1e942e45447828a050c68988fd2b613e967d2806aa73319348b880108c031e942da9486883b0ab43fb81d903c636c44b0426586ea0ba413243ad807a2f5a132c27103de0ab202bc3ad0f06015c39a87331662450c3f1405780ae19b456e8ae50da62bc413295b52afa1802132c057083a2a5c578866d075a1c1456e8ae50da61c84788871f1d1a053c5418a5b0bc62a5c578862d149e286c4f084451572537c2f785f30bea089410d851f1f2e099220ec05715e219b456e86d32b7e015c1d6866d0da61c847888a5b0cda1b4c5728add15062bc420e814f0e0a18b45278a1b13c2111455c87cb044a086c4ca898f133220647068bc71cca240cad08c832b091bc691086f0883b04f40a787050c5a293c50d89e10bc6510455c85f30bea1f2c112821b132a206470695a1161d0eb602b8a8315ca19b43698237075a4e64575873f288e2a5cae087eb135220b420e85190b9a1f942a583630b1e29b4ae1c3191b1910765758ae50e7e1fac4d18e0d2a76250454192e303f607f454b8add088a2ae46ae8ab90e7e1fac4d38e65134624344d28a4f1436278443d8fc71a56208441e8fdd10ae3e8c177881b07ce10742998da5018d5706ae085cd21a6537aae0ca9715062b7455c8ae515d61cfc3168a4f143627846d089a3134a26a44a08e0d10f620b46ae953b0d0e4e7c26a81f929be17d466c8b0f14da206418c83671b19511e1d694472aab173463b544780ae2b949cc8aeb0e7e0eb4541866d0da6511c97187eb03fa268c4d389411c1a3994a9d8ab915ba35742228a4f1436278463b8b31050a51fe7e394778c42206426489032b65511e336805727320eb436985e30cda0de463b94df0ba22cc42e9851f1d6250e470080f301be4d34234539980ae19b436983ad273208dca3f9477152e3dcc4d3914310621f847328b310ef23ffca23832505fa0bec066829b2aa951de33686d300ae0eb411b947f28ee26f40ce83972a82125c3ab929f28be09c4598547780ae0eb433686d3046e51fc4de9477072e0e643d2943d2a814e662f194df0a3e08dc491947f228620c43f08b310ef23ffc4b9939901f211842bf43ad80ae19b456e86d315e20eb4adfd5b52b7e1802abecaeb29be34c45f9957cab7f56d45758ae51aa255f49df55b595ca2baca4bc73f1c61180655c866d15061b4c3368add15e22bac3838ae50e7e3ab454b8ae50cda2b745758af10436178c3168a4f13c2168419b8601158e147c6a8943910ce252c4d080e101e60894a9d939f23e629b489381b1063231c6062810a8c032b9456e8aeb0e7e2bc410d862d149e286c4f086010c061414638838d161e225ca4b826321ba071c4ba894aa92f1c1c3728b6d12b20dc44a095b498e32b94575873f15ba18b45278a1b18e247cc1f789a31342383444f89570d0e4e7c86e9497161d56960a1913b28814da67b489730c964da2a3bc399072e550424b875728ee1bfa9ccd43901f64e64ad255238a3e0514a878c0106c2182c13b800e9ed319347b450df871a55aa1d6c05715e219b411b8a830da6437cab98a6d075a2a5ca91940e9b4b016440c89071b4956f63a484210d05369658784f71b4956ee7d68f72aa4714642f194df0b02248c2a780d50c32548a1d6d57b201a0e141d687ef134e39949f2d573288d0eb6abd900d075a1d5c3ac83992a81437e02b866d15ba2b9486f86d286db13dc31042658c5a09943a592392b4109965878d87173e225c36a8819029e439c1b685e1132a263c2e18e0d1172049cac182650695437e55c8af115064f9486f91f9a1e22a5a86fca8315e2086c3168445044a56ec8068069092213fc86f873d0eae1d643f595411342050c8fc50df9022437aaddca4f143627841c287ef134626844d38e0d17e63994ad091fd00b2206448395b3098a56de1cc83972a8156ce58784f72b3306a431253e595e208dc2f193e50922537c28f89230b92049cab18a9707160da4602950b131e1cf445c86ff04ae0d2aab1ca29028a25ca9f2c5e315e2086c55c82370c5a293c50d89e129be17cc2fa851f12460894ab18699152e30144cd882d21d240d45364699a01a4f9434c55638436268c4d08e0d17e65684ad153e5949e286c4f0873d0e962c3c40c814f00d617847ff8b4712e508963888d0b2af1086e8488b0b0e4d015e33686d300ae08949f2866d0da6015c112957b0436173441852fda53a4bf2491c64b0932558a10dc66d0436015c11282370da655cc3d58989105a25f45e38a7d14ce0c7c56f957b211e2a44806838512461fba10dc66d0da6015c112957b0436173438e8830843719b43698057044a086c9f2c7211e22296e94e85192aba03749f2421b80ae089411b821b0cda1b4cabd8a5a9faf55740354a5b9fae37b4ab98a5a9faf) (q (ReplayFast.packedGroup 6 0x29b290dca4f143627843f587ef0e9655aa46ecd690f3a0fa219dc241067623743d5897d178e52a43f748dd867609043368d1b11ba40963d5897d178e3f5ea7187ee9a3732ac54848dd867609043168d1b218e1eac4bf898512fa261c6188bf32b2a2d445e38e6518d626bcac987ef1f1223745458e4386d6486a46ec7ef186218b446e8d1c9baf3dcc5454d1b8676090402b8cd78d9e2a24655cccb1ee50cee33680570d9e0cec5558abb0f56261c732897d178e2b7c66b8ae70c5a36c41498a53143e1b5412090c70fd61d2c7df871712be2114495c17b0c450cee02b8265048219b43678cab06762a9455a83ed0f5625f45e387eb0fde1cf41c28f69201a019c9d4864b1256548ca9b4cab8f5625f45e387eb0fde1cf41c28f69201a019c9d4864b124e548c6478ac086770904316833b218e1eac4bf898512fa261c6118c3117e656545e38e650fde2d443f582c11f1231acac98ec50e4e478a46ec71311b90cee02b82410d9e1eac54e8a3313fe18b44bf898512fa261c6188b51178e39944d78c8327a1090633680570d9e090456e8aa906762bac6558ab915ca1cfc57887071a363ab454b4d1b8a322b9439f8af11552178c6a8894b134238bc3f68ac7070a543c812929d288255847a685c1231a050c4b990770bba012c2448dd699572b945758add25162bc219dc33b0a32178c02b86cf0cda32ac94e890b0b8252ac2488fd69957090402b85e306764b9454b8af10cda2b74572862d0d9e2aa45278a1b13c20a1439082e903de08dca6f85f30bea41dc0258a6d1a3626544cc89411cca35a4a3581ad195618a439e84f11c8551ae6958f97108a1d2ca354d1ba32e439c2fa85f3149e286c4f095591a56268c4228e0d0e96346c92652e584ca4bf219dc24106762a5c55c8af100ae1b3c554866d15ba2b945278a1b13c208642d083ed0c5a089434a87132ac655644ca898f1282243470688b925c9558e1f6862d134626844a0890d1c1a22bc972cb810a5e458c28481bd037e49343f484d925ca060c827433b84822ae457880570d9e2aa43368add15ca0cec38286948677015c3678241155219b456e8ab907da2bc4572862d044a1a54389833b134626844a0890d17e62e0429b87cf03b250fa132c72104c955662f985f521ce486c69595590fd91a6613887f703c625ca19dc5e30492537c2f985f50a3e1a6424895630b91090633680570d9e08642d08241161a0cec5218a0f15b24ecc551958115b50cee120866d161a015c36782190b420cec50f8a5315ce2bb455594032b031eac81bc97f130a25f44ab8b51178e1a1c51e91f3057a135451884150312361c45f88891a72070c100433b867609043368057206e1eaa9ddc37527f940de586897f1862385c367903712fe35444bf8bf3152a4eec1b5c71306d61f329ddc97d178e26145a8897f17e6292c50b89dd15c62a54aca89af0be617d4873883a9a3707e468d503792fe14642f18d51204a4a74a208b470b82558409e814312d601ac244801105ce080c0f2918d01b6012c68d502586ea23160f78a08867709043368b0d00ae1b3c2d088c513aa290c5078ad927662a8c56d8adf0f5625fc4c2897d17e6255c5a88bc70d0e28f48f982bd09aa10545188897117e1f2c3e7870f0e1a0cec240958099af335c81248c5848219b458680570d9e1eac4c2897d118a2d445e389e5143e294c5738aed15562aec3438a3d23e636c41f69036918b25fc4628bf3179e34c44278a4b142e56c457148c5918a2ada81bc2bd037a40dc518507f83de4eea825c0830939090633682410e0a412c7318adea097090478887210e0a178c33680570d9e412c28c929d288217040b090db2319412e3d5897f18622fcc3e590248483412c120866d0f5625fc5f9946315bd412e82582370482178c02b86cf0432561483f8abb15562b9c3168db10f5625fc6189025052626145a888af07da2a645298a1f13ca16842f985f51d26413e3d0850b22c606f40df924d0fd21d2c1a78347107e055482755858a324a74a2085c1092217748c6507f8f56090483f9584a1c31934a1e90e10021090e0b7941f04860bf29a3c0190c964d1aac2c9c113f628bcad88a92a1c31d64379504b8cda015c82595c915bd412e03282370482178c02b86cf2b0a1464ae58ae7279618b43d5898512fa2d445e38dc7209625dc07c857f21c208e2825c64d04de3ffc39e87ed070a412aae7c0d5238157361b18d8a9b8f192c24c83dd1b8e3d62ae5c0572b931eac4bf8bf303de20ac504558580ca09042f180570d9e38fcac293cb0a3e170c2e08e352aad56163d5897f17e638fc485805705d201a436795c90a4e170c2e08141092e4844ac255c9905655f40f1c1e304de0ab2ae3c64b0932267aae2cc05152557066028a8aab7f3014544557d980a2482120c5e30cda015c36782410e0a1c8497e87ab12fe30c45f98d1f25f72b7c812cae71556409455d42418cda090402b87ab12fe25f45f98bc725f5511e2488a28a5f72b7c2f1824904ca4f243e7851f06c64beca23827904ee249c0a285c918023b74aa8c49102de01aa120c5e300ae090413292fc8483015c36787ab12fe30c45e78bf304822a9455a8ae707da1f3c297853706c602f47f08f4383b20c0276ed50f1e86003a120c0570bc609941248241168e4bec3d2851f0efa09e4aa8477d9f4a) (ReplayFast.packedGroup 6 0x25f471a8bc717ca52c219dcb0d04322adc6d887ab12fe25f46188bc71a3a0a4ca5285a1067531ae02b86cf03c62a9c3bd94fd2a5d1dee33680570d9e09040f183c7161a1dec5528c6b209e2ad23bdc2410cda015c36781e3078e2d1c3bd8d1b2126146467e85c116c2050c3c187790f1a1f941bd92cb06aa0d4c3d59561091225f45e38ee712d64f6400850938aae2c3455b904f8f5625fc6188fd79a3a375e3828c769a37155c553477b848219b402b86cf03c60f1c586877b18d7146495e8b608ef71b3c10c85a10ef61eaa22ad037146e0fb488743c7961a08642d085d11662173414287ab12fa2f1c6b283c727664da21e3c9871cca25f45e3898516a225fc3e482190b420f1cac9833b1f123b9c3f78c83154e2adc54a845521250f1e5e78aa5156a0fb46d8853703b202f48e0433b92fa2f1c4c28b512b260cec68d898516a2564c478897f07da36c48878e93078e564c6188c6b115e2a542f985f5209d35963d5897d178e26145a8897f12ae2c3419b8d6514862b649d98aa315b61fb49f986831dce17cc15e84151462225c45f82b91a7135964be8bc712fe2f3c6eb877b1dce2a9c6b28ab69baf2f3c5528ab51acb0fb46d8853703b202f47aa477b930a2d444be8bc72b260cec3bd8d1b956e28dc1e3477b92fe2f3c1f68db10a6e1a660ec841d817a46c21e3c73f206d0cee5198aa7153a47cc51e86870bde17cc2fa82bd104623a421183c707ce3a4a0f1c24100ae1b3c336833b03c62b74554841d0ef62a5c34c8a198e3a08dc88d88308d33173434c8ab88ef71c7411b8dd722361c746eb92cc883b015c36781e3155219b456e8ae50676090438e91f91572107454b86992436268c64f8dbd158e147c50c469987da293c4f086d50f922cc41428f73134626844d3890d1072399429b8fbf0c46055c7ea441d8e3a092434c8b312b1e2d1c3d2841d12e5078e19d824100ae19b40f18d651a361c7411b8dd72b72019c03484912b1648ec514877b124e192c9d44dd7966216cc7e94d658d9e3f5c6b291e3204935963678fd70e3a08dc3168d650a321f948c6816d0f5626144be8b51178e371c3f783852989359636792f70f5625f45e38d651bad4bde7eb91e38f5625f45e3871d046e1fbc1c289bd22371244261878b0fbd3f5e59885b10b661eac4bf898512fa261c6188b51178e39947e987eb0fde1cf44cf94e30c5631acac994109fa70dec300c27106bd078e19d824100ae1b3c33691f903c62b645518ab30f5625f45e38c9b1b7a2b0428f95911ee62a420f1d1f90d9e18040f187ab12fa2f1c7eb871d1fa61e9497b841d8fbe09e43bc86fc83c71b3c8fc87ab12fa2f1c300871d0fd61cf40f187a5083a1bea0f1c7ab12fa326c5e387eb0e7a1fbc1c281e3223635963d5897d178e1fbc3f5874b1906261c732862d130a2d44ac9897f186231ac7b98a891a3a36c414991e283c718b448581e3168e3da4281851f003634544b046018f5625f45e38601154a2ad41f68e930fde140c6b246018f56261c732897d178e26145a8897f186218b463595930c02504659882850fd61fbc641874b29fa478e7c48fbf1f8e478a34cc2e90e3a09241bd86988677090419d8056a6d352b43f651f98e3a08dc28c85cd19fa17043f2890b0fbe463424887790bba4fb41bd942086771c748fc833b0f4a1f7c20e8eb4a5cb17bc54f445590a6235c22a51f98e3a2cc419d87a50b6a3ad4a9987008c032cc438e860103c5115631687ab130a25fc61889871cca23c45e783ed1a3a3a4c29b87170a16015427a8b9108aa041c063433b8bc61c7419d8a198b82107624888308677174459891431189078e38e82492b1e0dec174827103c610743fb8978848319b4120833b14322b74ada8af0a283525c5534a198676090402b86cf0cda51843369141161a4b945238a1313b22a9457187ab12fe25f46118c3117e62f1c7628d6923f22862972c66d22822c3466587eb0fde320c39f874b1496285c4ee8aa70f5625fc6118bf30de247e63898d4d05221f328a0d40317b50eb620d929d050a0eb44d189a1134e327c7068bf31cca43bc2b087cf0c461d2c0bc895c875b106c31690c70fd61fbc1c9874b228220fc48b893110c23efc3119061035a3e5a19dc33b075a0904a5e50659b7247e43ab8759282241928fcc519231a36e406e94bf1e22371c248849727f225cc3269566a28330c45f98d691c85376e7b4851926d225cc3908f1109324a748a04cd7870a0c4a19dc2410cda0cec3d5897d178e1fbc1d694ac8677332c1d6824119ae0cec02b87ab130e39944c28b5112fe2fcc61887ef070a538c3168c6b2b26385c6ed8519231a3524a624ddb8fde52a47c48dda8de343941c78844875b0cec28c824100ae1b3c336826525ca1bc494e871f092247e4aad8a292476152c6a4856d07594f4604a808f1476106c22951f9846e436c8a08f108de309943784cd78482015c66b80570676090428c86cf04ca4a74378871f092208dc514923b2ab625843258eb08de34a748068fa500d60d5caae86f1046d0cee120866d00ae0cec57291f915b9486e7b98a96a3f32bc455c91f915e21b3c554921b122e26843f587ef0e7a0e14806871f26d236f4a918ac6a4371b3c554862d218e0fb46188bcf17e62e04abc865703b20a4c90d89a71cca1f3c311853706c602f418181b1065e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fcc7af80570cda2b841248c3315e61eac4bf8ae90c5a30c470b8600a10b1e5c84286fe8c032b842f186cf155a2bcc3d5897f130e399457a862d186235a488785192236556c94e82650c01446e57085e3155a2bcc3d5897f130e399457a862d186235a4887907726ad443e5f98bcf15e62bd44f48a57157a3f1c1f68ded0e4e20f49ee853710aa424e28580c6986719b4369844500ae2a1c57a82490bc62b84574862d15e630cc3d5893312fe26146188b511c2e42448498ded2ae629c2849c5e30c5a27a452b8abd2af23f1c3108819120613dc26695aea0ff163c916504f9a563f267ee93911649355e2088c5e989b1c7ca23477d83ee073c0e6877c849309246268d57208e450c1c08733046e413c28c8cfd231a38d4a1082f51f920c3a827cc4d0492450c02b866d15c22ba46ab90470e6608dc3ef878b09860e042508a1915de2a6c5798abd1fae2ab448283ed2a12147ca9485c29faf1eac4c28ae10c5a1b3c543887b1fad411e2e891429aaf09241bc8c4d849231348ee896380ae2a6c3368ae115d218b457985cd16622af414287ab12fe30c44b18d5d1aae3f5e3d58989105a261c732898516a2288c4f48a57088a1b3c543831b273e3db481b81af06ce18a47eb83b6a06f34ac40c8845120606a4ad5496395e60a1454d87c915d2258c6abc8c50da5258e55e87ab131220b44c38e6512fe2f3c570862d144627a452b84450d9e2a1c18d896307de0f049e9853714e207646ab496392c63f1c0d783670c520edc26583871faf0e2458e4963986221044b18717107219641f381d91386027caa74c4d8492015c62692bf18d7015c57785cd0ba22cc42e98057157a19b45708af30f5625fc6188d5d131220b44c38e65130a2d445e78285066e1f245748c6b1fae0d6c1af83850536488c18b83b703620c945384fd780ae2ba43368ae1066e2af41428af30f5625fc5e7898516a2261c7328c311aba31ac3168127028a3f5c83f86d29faf1eac4c4882d130e39944c28b51050a0cdc51189e914ae11143678a8706364e7c7b68fd7035e212c1db80bd070a11a27ebcd2b10323fec4228903031256ca7b6c7410d061354a3f4dd784da07a49804c6b8c5a288c4f48a5711863f1c8ba815b035e14c429b862907da132c27b8aad12021b3c4718fdd2b062a1a626c71d18d62cc462687790fc1092602b8c33132a375c1244f4383f24e8a6f1c7cf15e9375e4158af48493092402b8af5186626547af4d6580020bb40df94d8849319b402b8ae115d218b46198995049231ac33680570c0131ae5a3890b12e209e4772835f032a04f478890e084932bd45708af30c0230141248a9a9867015c6648af28c032bd45798f491cc5092612487051e2205bc7a18d4c8493092430090e118d625c424b9427186518060a18d650c0251026b2c14306b60d7c0cc827912e2149c05d8d1b8b9205bca254c6ba1c24d4c4b882770fed313613882491ffe1fdc4b84883858a1e5a440c2cf06b5115605e8dac878f173467d833b9f0e1f7c617896702c64e6c8c642419e221d647b641e3802a037a02bc66d00ae1b3c12081e3161a0cec5728aa915d61cfc1e385cd1102178c77392e31346383462c8ac70c161154441823727361e0c712913519f5220e0fc85190a9615b45eb488184820f1c2e6851903c60cec02b86cf0cda33f42e08b6121b624143c1918d02c25554a9494e8878f078c19d8aeb15ca015c3678aa90cda2b7450d89e1161a090410c8ab907da0f1c44085e31dce4b8c4d189a1128238345c08f3b2a7606f4382870b082a31dc4418a96910319b402b86cf03c60cec5548add15720fb45758ae514362784586821911022a5c62689a3134225047068b811e7654ec34381bd0e161054441c1e122c6220c82388ba989b529c54b48818cda015c367824103c60cec1e38aa915ba2ae41f68aeb15ca220477389a31282375c79d4881878e537c28f85c3027a16e66178c76878f2ae45758aa915ba2b9450d89e104322cc414285b9070a22041c58a97078e16cc303860b16be5502440d3bf1bf62b1a2dcc3ed23e64f544d1890d1c1a14bc34381bd22c50f1e2e892cb16620e1428f929522760d642cf85b92a7e15da19dc66d03c6090402b833b0bc651841e385e329690f1e36783c708ab173495f43c7961a08641e387ab0bc625f45e395890bc625f45e3845512fe30c47738fd7156d11565528ee7154d0f1e2d085d116620a146b2433b83c6090402b86cf0cda0f1c19d845515b62b643d5897d178e1deea5691f288ab0cdc3d58adb15464ecc56c8a43161a16844bf898512fa255c5a88bc70d0e28f49ed8ee723e60af426a84151462147c44b88bf0b8234e423c82b905121b8a19dc66d00ae1b3c12081e3078e1dec19d84550a3233f4a5785c1231a1eac482816112fa38d45e394a50afe4f1a22aca9315c62a945868ab50f5625fc4be8c31115e2f1c68e84552a1a049c6f144558e0a22043f287ed06c6313219dc1e30ef619b402b86cf04820f1c58682190b4231ac19d873f08aa146467e94af16c246343d5878302c250844c2897d13121f9471a8fc916a22f1c41683632b261a1c77381f9206e0c4c0488093062e0ef222ac5a10f561cfc4c2897d11e22d445e3959308aa3b9a19dcc6b03c61dec33680570d9e09041e3833b0a3233f4a5785c1231a1eac48281612842) (ReplayFast.packedGroup 6 0x3c8f147858da6146402b87fb239216bc8f180d50a9e4aa41d084611e56003a206c39b201909ee00780131241090e02b88850eaa09ec3c190790f5625f464d897f17e630c438f87211e221e14382840d0d9e16544bd8243255e4bec3e68363136e00640f2864d087e3cac40087ff0c1e025ca7049b79bfe41e48bd88010ffe46dc2f1860f29e203844db81b702e616f409d87030c96478a4dbc32f136e04826ffc0d11bfe14948f14dff81a252fc24c91e28487090c78849b7848a0c0a4bdc6cf0eaa04f48068fa5234609e41cf90790ffe55c42f19489001e248699e882512f236f44b0440d80ae22143aa827b0f061c7c3908f110f0a1b4c4db897b081a2004ab893b0881b41e43d58dff00921664842840d124211bc2938b15088537fe6ff90858c9612643818fd7a36e20024bdc75522ea3f5c4bd87030b621ffa83cc6090ffd37fe06b897f17e6478c293813b1bfd3f5e442875502de05c418183170f5a25fc5f983250ffe07842f18dec936f41e4788477d8a4a26da13dc77d00ae22143aa8fd7223601949a390850dfa455436787ab12fe25f45f98c9b21f209ec00a81e50646395a13dd1e301a209ea87cc065268e221406b929304f7019413d94c923c650742e180bb0bc61824070917b1ffa158487c8ab4a2f74b74564515580ae1d5484286fd287a3f5c88d8065268e08dc8bd915521c2183c9d891cca2ab01243698065236e45528bdd11b00ca015c3aa90850dfa25ec8bd50859fae446c03293470efa08dc02b88850eaa1e943268b1523f21b3c3d5897f17e6478c09d85c30b8e183c37c800f05ce42143fd932ea3f3015c36991f90f56012490d897ea3f301940fb917b81ae321288dcfd70efa08dc02b911b00d61244ac5878b23fd446e02b888522361eac4bf8bf31fae1df43aa8fff23f21e9432592bd162a478c8bd91cd0c1e4cbc007517b8f5645ec4bf51f98eaa3ffc44291f8a57b1b4c02480570eaa3ffc44287ab12fe3f5c3be82370f4a192c58a921ba2aa45ee8bd8bf323c60e84007515580ae47344008edf1e961e2c8aa517b8c1e515288dcfd70efa015c442911b0f5625fc5f9917b2a2601ac1c187a5092252fc9fa517b910a1d547ff81ef243650f437e86fb28ce0a748bd521b865e192c17f80cd23c5446e02b8755046e1df436993af00d63ffc7eb88850f5625fc5f9911b23f350f437e86fb28ce0a7414d917b893245ec8f1d57d12ed45ee293917b001e183c2e1511b80ae22143258921019a0c944f7492192ee24544904fd780ae3f5c83cc377027a315a7ebc77d00ae274c13883752261274e11b875500d61244ac5945f0f1620023bec0570efa221640588848efb015c83c8abb0efa1b4c3d5897f17e6301454582431fae167c4e9510f873e501488d4fd79c7e1d54a898fd70c9a192c73688012ae225e41cf800e8efb41e455d8e3f00ae1b3c3d5897f17e63014545877d23f2443ca0f8fd6a237004c00789789faf38fc3aa95130bc21e94326864b092225e437f8fd7019a0514a8780bb04ee474c3078e26a0f3015c83c86d30f5625fc5e7911b0b3e478c121921aa55f56fc555521b9c7e1d54a8985e10c9a12448dd86ff265e09ea8f1c9d3048705c412149d39c7e1d54a8985e10f4a193424886ff04ee274c1cf92af1fae1724ab885e31bda472a4e9d5130c9619348e991cd0c1e003c4e9511b9c7e0cbc8f19347223605bc0b8816b06060794122812502361654076c0ed0075446e71f9347065e1d54a8985e10706193424882fb27ea1bfc88d88e6a3c7478c0b7817127e9478e1978e3f0eaa544c2f0864d0c96124437f91e3177e0bec05e80cd06a236b476f801aa3c708cc69750799c7e015c3aa86cf20f247e48f19175287a1bf437d85b1239a4ec48db51e39c7e015c2f091e3092247fa8fcc6cf1c7e015c3be910f23c605940b88c56a3c71e2c36780491c7e08dc02b87552a2617843d2864d0c96124437f8fd7239a3b7c7a591558b3211ba83cc6cf00ae41e48aa816f02e2477e19282fca2eb19340fb941ea2ab38fc9a387552a2617841c1864d092207dc37f830104f6446e0668080a0f3015c3678e3f0efa41e4887d41f1c7e1d542f084ff1cda4f8a83cc6cf1c7e1df402b8755283e544c2f087a50c9a124437f8277042e3f5c8e991cd0c1e5242823cf89178242445d292769faf1fec95785c89fa752fc8c64d839b0647ca78fc145010531ae15382a3049530ce58b87e4943304f478f8fa492c7147c7e58cd91f72181c3058096910b45547c3466d83de01aa300c99f25f90cee93d929c849319340eb420382ce05a417e41e194ba301453740578c0207842e691dd06761e0c11b918d0f1a146450c86cf0492015c61982f91b7220c4aad80db05ea52fc303860b0096092c2469353040600f219dc5cd06750786336805715c22ba43168a190d9e2ab45798abd049218043d5897f186234742f189871cca3efc6d8829313d2295c7e3883d110a34ac43888af0432168461981e11536258c8ef8d649433015c3368af3049218043698a870bc62b84574862d06361eb44bf89871862399470b8a190a3217342a5858f20f12866336805715c22ba45798a870636180436987ad12fe30c455e8c331536258c50c8aef1aba3f5a4b1c601208e258a619c60104920de495f8b310b663f4c635460180ae2bd457987ab12fe)) (q (ReplayFast.packedGroup 6 0x36da121c05700e62bac3aa851915ca2b743168783046e411c4a582430c1e18243fd8db721c2291c369957b136e1e146e39493010216c46dc4a47958e1e343678aa90836317c0fc82d904d64a74523424380ae47340398af115d61e0c02b904720ca08dc3c5875504864a742d78fff12e62efc3698f2b07460e84aa04bbf95d616bc94e8fff12e608dc28c86cf03de03545df92378b3a153a121cdff2b16090a832c94b119e08dc02b87550a3201cc54b8ae515ba18b476f8385022e43844db906520ee371c94e8a6d12e6420c06a831705fe07bc4f75047952e41f45784a478f0608dc28c86cf2ab5090e9348cfc8187291c9e88a3280e7015c0618073048618343078e75873639d49444ffb8022004c493437ba5822cc439a837b165931c630492a918e1090e02b89d300e5030e039833704862c3402b880b246e178c30492bf0f5625fc4c2897d130e26246188bf316a2326c732882d1f12030c22286cf208e4b744f28a1f15ce2b7c55d8ac92b3a2a147e385051ffa0c6c9cf8ba525ee2064a818ffaa5ef1c2c4c552dd9a6227545078ad914fa2acc9aa8ac1273e14148fe86210f9e1f2c5d284a9052a40da823c7ab130e39944be8c9b130a2d444bf8c31161a2b6c5718aed156e2a0456295790a0a0c6c82340c38f5625f464d897f17e6513c06192cda5262a8a95fc0570ff61824307860d0f0608dc3c585190f4e523c1ed801329f2556c2618785244209a41ac523780ae1de49858072a2eb46344f782ff03d24a72061cd3115762aac1f6946c80e7015c03980c322ea48da95ec3a116914aa628f9079287255c48e6876328e94a4e56c8ab31b7a2b0291bcb2725a247728ffca93151a2a249f58d14a2eb318c5984e1787463646a4e80131b2131c628f860920f255c48e68763022e009a0ded571246d030e1218073161a015c63887ab12fe26144be8bcf17e62d4464d8d0713ca287c5298ae715be2a645768abb1c2e45ec0de85050d9e22745d28a8505da4e7c43d831b2ae2030c0ba8e551a25385e28f860920f24734ab88763022e344a638c07304862c3402b851918e245d456f87ab12fe30c470b91ff2ae255cc3d38e01246e183c51293131a2548de3ff91cd24371d8c1d18d12a3ff090c586917515be015c0398c7115921eac4bf8c311c2e26145a88ae70a321b4c5558c590e7a556c94e85cb05d21ffc2f1860d2a22140419780db24f61e5a8bac24322d71eac7b6c97f17e6341a638c5190c1241e4ab891cd0ec6045ca3e8581004d045e3048199032a45ac2e4407384862c3402b880b00e6178c30481170f5625fc4c2897d130e2fcc64d8e651a0e45ec7c489e5143e2b9c56f8a9915da2aec282959d1f8e06f444e855b0d9e0bb4177841f150a206c43d883c822f015c03987fb0c1e18342f1824310161e0c11b87ab12fe2fcc08b8d1318e255cca884c71a65e1b4a08bc2431a0d01ce121805710162c3403987ab12fe26144be8987131230c45e78bf316a2326c732882d1a0e279450f8a5315ce2b7c54c8aed1576357408b917b0a0a22745d282ed239a0e140de84450d9e2a1418d939f10f645dc06188190be206a44819236837b2aec2828adf23b62aaa08bc24300ae202c08b807380e6015c3c18237136e33f46dc9175028d01ce121805710162c3403987ab12fe26144be898718622f3c5f98b511936399468389e5143e294c5738adf15322bb455d8d5d037a2b24a36850507da0f9c44e8ba515560bb417786cf1f92205c542890106364e7c43d95b30be2030a0dec24300ae202c03981178f5625fc5f98d0715da30c456f8abb1aba2b9c5298a1f13ca261c7328c2b130a2d444578bcf161a147c8e68385022e11143679439150a0384079831b27d24e7c5378f6d036231c481b411795762a6456f8ae7143e279436992af25f608641f68b810e1614dc29781d9017a1e848b181bd04c21a241a3841106c615fc2bb8117060501ce121805710161eac4bf8bf31a0e2a6456f8ae7130a2d4494e82850f0608dc58687e70b4247341c2807324360e8c8ff521b92fe2fcc6838ac915da2a6456f8a53143e27944c38e65130a2d4422286cf2ae62a14537951128a24e7c2f68367078240da8ffcac915ce2fcc36992af03de106c34481f923f32f5c8e0928123ab02bc07e407394a627944c4882d130e3994615855520ee29bc6f681b107820c741db83bb0c520d9c2658821103224a445389030c0a13dc03991b7aa0201041715175832a47328b5d4392aad45561ce8f690101446e28c85c32842154287cc3a11a513cae28c82371e56125c23085c90162153a86cc39b1a51421628087969faf1d543ff4fd395ce36f455d4dff8c9612648ea4a5b95be2e0455d4a1980ae274e1cd91cc92f7004c490440d9d524732121c0570eaa090c28c840d0f063c44390871f0b9e26dc52d8a190cce436c204870300323f5a206c243046e10343d5897b136f0194aae497b846e146402b897b00d212442e589d31fa525ee03581ef04ca1d547ff897f17e62214462829d1646573c8f1440d84861b4cabd840d0f0b296c035440d80ae221412186d3046e1eac4bf8bf32af61d547ff840d136e1e1440087ff2ae24364307897a936f55ccabd85190eaa15446dc93f9297e178c24c916a8f0b1e2c02b87551ffe08dc442878523a6473430789f512f716c432594931243) (ReplayFast.packedGroup 6 0x90e3fd878d0d822aa43048ac7083636dc3b185e3152e168428c89f515d618d412181f90d12252c4a8895316a2383445788a11cca345486a8fbf0f4214441b48a4f14362784a0b8ec50e1e34ac4388b2504c235940e4424385b21e9c321866525220a0406a8466822f083c02b811716b224b208bc20f00ae090c1078057125a083c57280730f060a0c5758635098a022413d805715e22a5c55c8c05132a383464f86c115521b0c5418a4f13c219ac8e681172a862b1ca96809f083636f450cc3e11c3e1a2213dc05704f60f1e40583c684f7083c02b827b125b218c8e683a32a81218e1d091cc84f7015c3b084c5041e2bc4039866b0d821b0c541827b0a321e9c3608665252203542a78c850b3909ee54b8aa90fce16842aa8edf070a3f3453681b10632420c02088d111a621a47328111021e188c0d380a10c0a03a4431892c841f01cc02b820f1432178c306860f0c123cac3d5897d193609ec5a98e7484f71b0438d840d273209ea795c0570c1e1834360866b13ea2d4c73a805696a7015c490866b0f061fec77d85be92431cb44904a199432083a4e5c5272a1d24864059472850718fca1e420f80e61b0402b82830bc618343078609041e1cb44058b27165a2cc42e882a30a021eac3cb898512fa2d4464d8b52841f015c14180730d821824307860d0bc61b0c33589cb0f5625f464d955f0f5625f464d89871cca26145a8897f17e64abc8bd94f101c2083c1d09371276224824e5c6090c1e18342f189f51396344c1d08f2a96a71cf43b1933d001e2094008801321de25824e5c6090f5625fc5f985190c1a1104aad89b7052e16c463986790f9e272c32183631c5a55f24fac5190c1218fc3aa89f52ab5083e957831503f2018c107941d0f4e18ac5a995c51d4a1a22795cae715da2a145558ac90c6a106c18d87b5130a25f45a88c9b0d1215840fc80e106290a0e03986c10cd6015c141872d10162efc5938b2d16b22cc42e885d305460a9c28086790f2e1e943208763239a364424e91588507015c14191cc82bf062c0af949c852f07d494e955a8507015c0398283052d39360b18382852f19ac63886c10f5626145a8822107460e8414b4e2f8966172214bd5710ffe4cf400788250022004c39e896b1c5e2582110c7550e360882141c38500e61b04361866b00ae1e0c3bc82830f5625fc4c2897d13122f3c5f988f116a2326c41692af044239344f28a1f14a62b9c54c8aed15762a1431a831b273e0e8c1d08d13098a045c8bd8fd3083645dc2f890f7161e2064170825d1c9246ac1b282969c9b393402b80730f061eac4bf8bf30cd61f3c1b183a31e561e94332937d0b85393602b83a100e61b0402b82830f5625fc5f987790f161e0c36181170cd60e8c7268f2b8f4e19e4292852703da478a726c6410c86199421f897b283e512c277411780ae147c08b80270f4e53ec32183250b3e3cf2141c38500e61b04361866b06f64a741418a8515560c6c3da8987131230ac4168e4d250229ba726c1b100820edc08881f5287d0a0e039866b06f64a743c1828303ea2634a45428380e619ac1bd87830ef20884699828286f733f48c6819528410a0e3c1929d0f9e07d41b186792602190c14142218c7e500437e88e70cf101ce02b822106f601ca6ebcb310e6a482a039c07300ae08846eb8db7081a2bac15786090c1e18342f18af115ca2b746a88e4d257e39d2726c931122e1c1c563862d149e278455c85051a6237ec7fe855b0c4639344ca8aa9015205e44a086cf14aa37d40ed8a82881b10343c18e6c881b09dc3b1839d22e2103437f4ddb9b6e1d8c1ce8ddb29f24ffa6ebc05713a60882472c497148e239458a4601892e18026b9c3751bad08860398057044235cc8e68b491b6d35ce03980571ae608826e3c2cf253e16c47c34d7390161e125dfc80b1fad291e788943c84871e148e6422180e62a5c578836915ca2b743168a1b13c2015c1218ab90f9e26544c789991282243464f8e0d1cca55e41108c71158e372c2828dad07da0f9c44e8ba5014a0bb440b89030f0a291a110caf1157218b454b83690f9e26544a09579133239947068c9f121a263c50d89e10ef2088476f8ac71b9614146d683ed07ce22745d280a505da205c4818a4789ee47342f1862084431de43c18af1157218b454b83690f9e26544a09579133620b44cc8e65184638345278a1b13c20e143fd81bf15521b3c541909107460e84aa084c5148e4f9c9cf8df5206e06bc1104a47a1c2125ca1391bb1c7e17020dfc62d0f9e26544a09579131e22e448683ed17021a5429785370e261e842848349068e054c0df904e848701cc02b82430f0a47346db88878ec620023c2c3a3074255c4aa04243848601cc5788add152e0da46b18995128226647328e0d193e53541ef870715ca015c3bc87851dbe47342f18db7055e221c9f286d2910f2b1c50d89e104321b3c554841b07c6345462f85111ae6221a3c2c24300e62bc456e8a9706d2358c4ca89411bea07644cd882d1c1a53541ef8ae500ae0e143c28a470da62a0cab98a6d0632420a523cac715e237d41ef85190d9e2aa420d8c5f2ab607640fc83a323f11e1602b87fb070a1e3428c8af1152e045c83b8a6d21060c5c18c8a8307420bfc367942101aa012c2e4824b28ca4bb2121c07300ae2bac3aa82431fae200403980570742))) (q (q (ReplayFast.packedGroup 6 0x1f1428f85771c7e49f490c8939085233b48a384b90bc205bca0f8dc91c794e66220858b0b0e4f543dd8e3f24fa42429bec7a1169e0bf2848c2fd02de037c00b934f01f2281421e8b8b05a6021c1d2508b94aa156a220d3d508824c4c63e4441a6261eec22085971c7e49f417e82fb02de037c2f08015002e02bc25e84b903ee2e2c603823105a611c41d28087088511062c993990b264ebc9df87a10b2638fc93e82fd05f602f408a816f019a14c45c585e1121224340e584bd1936265401e937d1a0e14942204dd9a122422c6ec53afa75e2a2a9dfd3af27a64ebc9ec8adf295a4efa9ecd3af27b22b249e58dfb15554f661c593bea7ab4c4c6fe50c995262b9c57494e314d24324ae253d395c2407c556862d07da4d1a9dfd0911bb218b41f6934706d214144e68a3b140e06fa9d7cabb157a2abc2f790f0a2832a4c573914115d14e6654d9085a10a2a429c8c4c109721e6a9bed3cb19f14da607c9228a6ab40f48329142a68f43fc297531380e64bb40de5301956e40bc56252fb92822dfa976c80f18c62cc496f52d1a5a21f8a330c6c7064e19843d352dd8afe4d3c01d52bf83ea0bfa332c07f010602046c844418efa2cec22046618cca1984a8e529380762e2a938d4a113dd456639f8eaca1ef0fb45564ffb874631047138b8a9aab301c07090f6996f003c7fd477b83b235520dec77b15ce06f403986cd0d7e32dc0398ca515d22a4c8a0d3c721e11dee0de80730d9a1afc8a08073037a32943bd8af50d7e2a6c3658aad0d9a45644ca8c04a2b32af457083ed121a4f0c29b851f229702f4a8a477b8ef601cc35f86cb155606f436694a9075a140c28f8ca315911dee0de80730d9a1afc3bd91418a320eb2636c3ed05fa0bec05e81d918d943be0e5803c9bb34f24878477b80e61b2c3bd8dd9210a1afc0de86cd21220eb4281908aa1234b94878508b86d20e2c65189cd1476281c0df8aae9947106c6515085951a2a2c8ac8a889bb301cc35f81bd0d9a32de28f83ac9273147c8778578875b0c9c1d6477b80e61afc36686cb13aa283c5518a4315221dec9e49293122e327c5f9893313463b14845477b94fa2a440399463133620b4874902314cd0eb630c95150f4e48a432594a0837b01cc36686bf0d9606f41d687b70f0608dc3bd8a9314fe2b645748ae3154a2b9c383836913b653544cd83ed105a2ad48748afb14d11dee03983ad0f6e06f435f8b0d0d961dec54c8af515da2aaca018da11346383451e8c5908224fbc564477b875a1e0c11b80730f6e06f435f86cd0d961dec28c854f017a24e45438aad15c22bbc698899510d22bec6be8a70927324e4683898f178e3256a58873f28ad24e697a84111a0e26544cd8e0d105a28f47e69504875b06f403986bf192a0eb45498ad915d22b8c573870712724f1ca7a49398b061f0c18b8cb724f229a21d6cc95037a01cc35f8b0d0d960eb457a8aed1556500c93293cb159231646ec8b5101c2269462487f4875b32540de80730d7e2c3436686cb22960eb4577893915362a1c7c9832714e20ce4467894b15f20c649389082927314645be908525e90eb603986cb0d7e1b340de8c9522961464586926522824afc54a89dd142e292c56285ef218e0eb4a7b8ac50bde106c5408a4b142e2774535893922b60fac49e898f2122390c8738c551a56268c64f8e0d0ac256840728844a57f01cc36586bf037a32548a58b0d24ca4504383873f1d5a4afa8a0d2e522814afe5468d3f9a7e3162954cd512513252c4d0868723e649c60fc9269870a44a2932c5831871486e6ce894aa2972b8456d8c390b064f249ed8e0f1dcd325603986bf0d96325456c8ae3156a2a94573870707da342e6988b0b1e75325603986bf037a2c3436686cb2832452c3bd8aed15562b7ca54940323e60c9c4d189a1128238345f98b812a4e4b0c0ec90230a711dee03986bf037a1b2ca0c914b161a341c4ca898f128238345e38c952b261dec6858aa729fa47ca685cd0b152a292c684949f037d1dee3bd8adaa3f336045644d0b87da1c1c6858a58a2b317bc6fd514b95762a2c55b8ab3157a1dd43838eaca1ef452c0fc830ca1df15dc842c905208d41f6565873f158939de553873f1559385e9d98ae08eeb2adc39f8abc837b01cc40688032ae21ffc3b18775046e06f428c837b0b96173c70b41bd80e620343ff87630e7a55c463888030d7e1b2c0de83a327624dc4412933d001e2584493896b12f2106c1f68e7696c314642e68b60a0cb1cdc2e887dea09f2d64aa050478b8249942e45037966216d4395945c9ff33fe45634fd78e7207ac33c4f3d89ce1272795cc110fc93bee0d88a6a9c3f07cc8e04d9b86fe23125a9c3a1100d2cee04380170926051c2e44b2f854e058c03549f581f6389a4cfcb310fb62312496c4eb09ce0f740414921906e15fa3c2c4eb24e116fe37994c70101103624b899e84f7486c4014243965e0a741c14123831e0664091420f89222cea08bc067098253ca039c05700e619ac360820f15ca2aa408b892115e2090c2f186091b6e3cac563839d081a2ae46de8efb0b7e366c48b424380ae274c08bc20f00e61b0402b81170c1a36dc3b182430e5a202c5938b2d166217441519084848701cc1078ae500ae045c6db87630cd6090c3c2880084872bc43608609158e178c54b8aa904862ae46de907d122d) (ReplayFast.packedGroup 6 0x17c44ca8999262624347068ff91cca372c6d682ef05da0f7c05e914115ba45148588b34a28b0f7c52789e1158e2ae4191914515062aa420d94b2a16318fc8585145864a0c8c5368599009206c423b84f10c512cd69be8e4d257e50241c1927d02c64514a138b34a28330144cc8e65132a24344c78f7d07da0f9c7e48851120213dc31481b1035e031a4d6c9ad037e4bb4a4e914099d3132493b49ad99d218ac316863522f22a4454a86bf064e1e9c4d693dca2f351846744f818c7218dc316879d06d21f3c4ca8999121a327c7328dcb181236b46de90f51ffa188405091791f015186316862b037e178ca538f391d6e4bb4a3086bf064e44a47269285042d518656f90f115c14ebe307949899d333a45498ac3156a06fc2f192ed1b322b9a674c1bf19d20c9c5468a8b27d64bb454c94611e722a6c75b8c0701c2517c8174ce999d24ebaa57cbad0759517e48b911f979e2fcc88f88ba9b33141460289951332243464f889f1cca30246e58dad21ea430c17782ed1f8e188c59281b11aab21440634ce9837e529c9768f391d6e178c60380e10336389c26f84ed1aaa2b2457a94a919d2017a6aacc0701c244a4193945f0a0a36642ae891717e64abc20d8d549b33141407086cb0f8a164c2ae8d8f122e072c5f9821713b608b46cc54a7837e5276307860d2933523ca4bce2700c62e2a9d7d49725da4ebaa4bc1bf0c1e1834a47947e935b26b46ec5493a65e0eb26e3cdc716911e665d18dbc89771e6425d8792a91f0e84443548b98ce1f2aa44ce25226951fe007801328fd221e406888692c3003c009801112c151fe0088978a8fb18fc38d9400a8e7203c6d7546d901a36baa35c2a30f2d32e640786bf19721efaa33c6cb0b263872a30c60d0c1e203472a9224a8bf43c456554558a1e107c4a7544b806e512a818c507206149de01092769ebb14647ae52b1802a4ac26ecc51f1bb14da600a9368a84b182ca12536387424d8a9b3c19d26cd49ce3609272a70f0cbc9c3544f8a0e16aa83cc76520f219140058c530ffe184c04d82cf0e06500425a8097225e1aa2a25cf8928fd40c601090309b4b3e246d2508b8122422a93bcf8924ed25767c4895c9377197c4dd4f5d9eba152a14bc519052d3b760a28edca40f024c90346619bde1982958d2b1029932862108ca0a2c7008c8b153638ee24d8a99cce2726714d9e0429366a51f01a49474b418c222d02472c60d11c93fee16b8ffa88d301a423454478a92546aa1fc19d28a950f629294d6a73f18d49cf53878a2e4e1a937c60924dd4a8e35a92a2a033085480c4963864a258a120c065048145563b691549247149449154338f4a539a2d7c5af1215504e0ce94889b2f19246cb54118a2e3e6a9c5c555271544463219110a4ab146492a5015842a40527adc64d1eb53f5e3218fd6a30b13a4a0951238112448a252c4a52309292631e8a48a39f15c48e75167879a459a022c2ab008930861c481a918414ffe0488093077940a63919028a11706a430f908aa7f317c4242c1a90c450f2645083c90ab617b424253ef87be372a9f4c38d0e961fca9f3c5ef1dcd0a0e38d8282a7cb18fc39190990ce94f8e1c58ca2a3db10448f653d98fb23c648a153ad934624349be503d8b0e15e4a1985769973203c81e872d19721f7c3208b31054e0a8c6fc93ad0f354e662e885d3166230bc3f082a320cb1e6c2708500837f4bb40df4cb9a0ca1cb465c523190e204c20dfc327037d471e60291c7211d11063ff88032ae21d8c220521f8a3e2eb20dfd313037e1f142c5851f2731447e415937c9f5f07cc5044d6b8a2235aa726c1ed243d325625e8672837f06fc7d78ae715922bd455d85052952328c9188aaa9433076418141bf837e39348a041bf9f5e48c40df931327ba28645468a9b0bde32545d191fe94334c4c0df923127ba3ebc19387c50b2e4ebc50c8acb20fa542a50cd31314321e943208643228a447c3e793d923c5447e4ca911f121a4df46d6940902c602f495f806a943314149428b67192a27a452b8aad15de2a1c602841b0c6a26544c7911f121a327c70694d305de372c5d28a18a7bb18fc38d86730cea50ec0fa81ed245d4f661b180cd05f93ebe91893131c3a20347d753d583da2dd29e9d49911ce1c029dfc13b017548c69899231064e37649cccb2f228b45142e152318b2648c288fc995131e2f1c64a901f223e2bba7d6cfad18a947160b9818f036d451e20884f108d945162e48e3f096649f48a285e0a10b1dec80041bf837e393640693d48883147c2c38027032a0664aab85c8837f0c9c22081bf15ce2ba4a7195c5131e2f1c62a8e4d158506fe2208e4d037d2cbe84882fd05fe50245974e4da6261f142c5851f1c9906fe2d081bf1532279450f8a5315762b7c57a8ac9279652a431685051ee6268c4d089a7121a327c44f88af1cca3df402f855b05da0bbc7e380e1083e10846038b8b103e206c1698877107a0e94837836502ea0d2c12c8d86837f110498987c5037e3764726c5c321220bfc17e951503de39326ecc5270a4a47148778e56837f4ebc2c98dd913d2288c52b8a9b15c22b2c80f8aad06d218b420d81bf070a35526ecd085277e1e846ec50918162058406f4441a7aa11049899091228143262c58334a12342443e2831706664322848ce3f24fa1eec2c3858b2121110622093132732)) (q (ReplayFast.packedGroup 6 0x9c06f8b348adf1e6c3c882cb05d5037e28f87a7279a0c9c9b48539039e46bc32095152b0e42449494027966a009c2c38c1e804f1b3406f802719724e9ca0c40df901e4e62013ccb928e62cd468d804b0656377c366851f1b5e3ac490887c50c5638042b790230afe03ec0138d8f03b207bc0f294bd00ce122427d80df09de0bf439e878106c6094c0fc8c97156a2b645528ae715c60fb43838d311616197264bcc9715662adc9548aba992f325c3e7894d929a265264bcadf15562bb45c08c970d0d408e1958ddf2925346e1959425204532e659a8cb90a3e0cac7588ddf0c82190c8d7814501f2281405d8399285e37143038d1aa9c353845c554e797ae538604b8c069db70cac76d4e698b9239a42e147c786561f1aa69c38523e552cea98857ea927181c305856d00c636ca2b7c5870ade20dc1eb8db3040a020aa40c1d30629512e23983d119b9377e1cb8ddea893512451e4c438c4e310c773542f81f20e5c1cc8063062150960798ccea047162c8118fb9072e50929e6d02301e60cb47dc860725a648a29d3cb3524233ac41958ed30c9a46bc502814501f20e646008097062146be01d803d0621443e1fd867298db18b46364b338bde1fbc5998dac9ca346bc7734b358f52015c728942f1ca22b0c55787a900ae2b2c59a8ac520fa18d49768ac929662b0469887071c62265c4c786950bc6256c5e38a9f0dca1fb412b838513960d840a18327180e331407e4e5983e64f3259ad3df0f52015c6268b349ca31ea402b94d324224bb47288ab515662adc55d910f157a4f9c1938339134139463d480571ca2501c406957122f22462728d2ed2422141472894d3161a1ea402b8337064e524c19385a1274e1414586944b290239643e5911f132a245c48690f51812372c6d683e7017a02944f781bb05e13946a6992ed242251b47288ab515662af43ba8ab71576535e2f78e309ca3141419892ed29a648445868daf101a3944a49cae915ce447c48b89a1164240ba728c5a10f52015c19b94d324224bb41988daf101a512c9d38b0d29021f2c4ca8941121a36b405e8e5105fd520628289e515ea4f2c50f8aed28063e8c9f389a31342327c4ab902f0ab61b94054841f038e0bc2a25d3a70a0a2c34a408f490e0e1c4438985ef13ba292c88f8dfb1e82245c49893e92896156aa40c50513ca2bd49e58a5315da500c65087eb1f461c2c38489a31342269c64f89571cca40bc2ad8fc70152107c41e8d2b10fa23dc0e38d38a74f14145868ae115be385ca5a853ca36b46d4403529385f20d7a908c7a900ae313490886d1101a3294ab8860f12313136326827929ae4e9c3ab801102860d7c6269220a423534c59ad2930f4a0eb494994d30c961e9497687a900ae2cd490883972925484684592110662192c0078dc5092e52049e682ff008a528437f8351180d5206845800f028a1e9424b85c909be484436683310c9652043fb82fd0dde52843ca822d17155206845800f028a125c2e484df1b8a484436682f9008a02eca40879506a208b4894508b873203d46034b35a11625c4040807f166932762828c9ca9af1d6413b93a6841f083c0355293a15e3b4c01e9292a9a752cca64c6bf17793b463978ed0a9674f7ca5954c780ca07d45bb54bda44201ac09e9544a96b447c4d054b38d7e1ea402b83271c9a1f14a5a87a50c8252cc2cb94bd03e607d4334804924520274a9e95452a8e48847a594c589fe11c2a5ed2230e5e10046fc54b38d7e0c9c72694b50c821e94a5981f325a34b4491454b3a9661cbc35f83271c9a32146fc80cd097a3ccca2254b5864e529c3d390af2452149401d54b386665272a53c6c706624a12a4ed22124460bf40fa80d700d54f7e31f8327215e3b4c35f871b1c9a44dc9ef54618c7e1c8cab48679046e19d2a17d407101a55c48bc933c9233018c7138918a7cb44ec13e4f2f86563cba9ccd3991b994f7620f9552a6ab39944ef52d181d654f295fc05b155949ce35f90b0996b1afc4068cb4a2f3183c1cf8802a21f501c4069571221e51fc3078802835b06b431151459c0242ba368d145028a468a19ac5930da20cd28aac4992a7145163b6827722aa192c24c8702a21f0e748874dd7901e375c6e6508b892e1d5c7698b73010535de1878d77062941be3f787eb070a1cf47b4502ba116188a769c64b1d5d3a861968cc58b2643325d3c497285e291a59acd13001e2094a3f80631c4e004c008933d062a249c46588fd1e822e9a4d6c49904f201fa4cfcbcf17e633146e54057935a2a5c5728ac715722cd402b94df133e18b431a8f8115ba2bac9f28af0933f2b1c579805729be2b9455c850507163a847b989a11346327c2ad8411205e03844d38e651f8e26a4416890d0b423664578902b0e5a267c83786431da60c949144ed394da166402481b11da541be396867524e655d24cfd355133e07cc9ec87e4a057107c4578ab90a0a286c52789e115ba3df445d82ef05da2c9440d8d2b10ea0d94837834b050e09641dc81a914a92cd64d68a9715ca2b1c55c8b350c5618b431a8add15d645145788f81215e1e9c60285e30a4a26549898973121a07b48158dcaa28b1c8c84c924127c92cd64d68b3522822bc2851d32f061e428c938941d19dd45064058c6316624b445934b35935a2ae454b8ac70a0a2b9450d89e10f92366460285e30bda) (q (ReplayFast.packedGroup 6 0x5572140c7650c8a0a0424c843b13f2025c166800b0f061bf2140c6450ed23ad4167800a82d714646f78863050214647d4816b29561d6c5104fa98eb63ea42e685cb275e218c14081130a32201ca9c878d074251949525539810e555291bc8070742083495284e30d4d3ea614081130a32170486d837b1ebb1d6c4034c478c8e192403f48638502044c9d785190eb60f1c8e687ff0f0608dc1bd85cf0b96218c1d18d9128ca1e3694080d5246d0a5e1bd880685030a0435582968503183c306875b05024a948d0843b2a250a061e393af0c1a183c51685e302260a0494e82850f1a36dca9b95688f1b0abc3b887ab13c2286c5278aa9158e2bac56e8af10c5e341c4ca8999128239946b486230c424fe40d78fa88ee325fc4c38bf31cca4abc6838f8913ca287c56486230c424fe40d784f51f510a061e3860d0c1e044c9d785190502003c3b8955a85030a043c6919b046d1e36306860f145a0a0404093af0226311c7ae4771846e4e6c8a78146850318343078a2d02263d94323875b0c1e14643c687fb214a005c1e986970b8e0b640a380650501082e3b8820b0d46554c35342978c7a0a5c1fe955c988f311c8c64113aabe044aa09c60d0c1e026a089ce6b02261aac9d785190c1a183c5169539253a17342d894132ace36dcab4c00f196e344c68b896aaacf0e74a7c54138eb6191ca09953717f609a4172878305b208dc34b83dcaa73183c30681130eb64ebc28c9539013654b4aad5539a75e14647368783046e556a92ac5190c8e1e9a089c519022637bc86d95390c1a183ca8694230eb6539c9528a21222602040a29254aa733714a5590db0fee54e2089c1131cd51fde32387f69cd73714985839b0ede569448c4113a75e1464306860f0eb639ac95287fb06ba46342a5859d042a044aab1c5010f2954565758add0e0e2bc21aed29d0b9616cc13482e50a0254541ae4297a75e18f414b8676aac3411c24e8e6900ce38d2aafc519166d5576306860f2a51556610586a69cd739ac95255579eaa0dd414d835eaaab201c0ca8e690b920f4c51055538c8e10ea7c5c80d1f15553e3ad8b68aa8f020448c554387423a3a7b2c3a11ec95196720946529f6412a9d7c80d275d54fe4c98a7caa77027418a55378c1a183c009416b879652aa01cc00f002600e20b3c1b502ce05ac2a655338672252a57dc5c91c4a390219dc5910a3248b406d8333067616441998afb046e1f12a98c77d1b720202a4cc33127754ebeab89499275e200aa4cc3a3293154b6333823697531b145d452db8d664b6aa94c43b29cd548e106832b19763b32993d32713dd1da63b48702a9e717242e0816516754d06013803d2682183c1cf8143271e53cca8ec1432a370e7ca875341807a009c359880d280e55c496dc75b2549468610a86470d4528b600c801108761dc451649bf866626fa799c771010210ac5104dd7840606d26e2c39d20d91fde3b784350d4100f601387f725b61924322803d02860674a87403d9bae009c35992db0c8a192432387f71b8a181c01e800f072e4d0201ec6490c8e4ca401e8b8a9b8b187479c8f3309d2137c27681451b8a1a9c9f28e3f041a0bac8d09515808a1e52a89c2150d4d54461668c74aa1f02149f2550d99e60042a84ce4f0fd553d6ac3835ea5b71fdc01386b329e253d467992db002153d601386b32a121e9aa78c4e909da1a829f2d3e506c13c7e16682d10d45272e13887210df91fde01386b31bae272c3d286490c8a39740a28b471c5e172471f808909121fda72ec7a529ea5432717c1451c5e2d1a4e5c0270d663974a7889ca9cbb009c359950913961d74a7086a10b9210d478f49cb9396009c359839929991fde2f0827d02e21fda136c26d06bd38be7178e5caa131494293950aa99b539c04b8b6b0d453abe37194cd0fd9272e01386b31bae272ca84851f29ea331c9db8eaeaa13375c4e580270d665434a84875d09d61a8421a82130105543632386490c7a224c4b8803d003600fc4bb89270bde1a9c39e8e30aa13009c3598eaf19e600440a194f3a9e60d82757cdd71396009c359950b0a4a542475783d32a7217243af813d0d46178416384c109721e52a85c03d007e1a92a84c5c10b86050ca73950387a600fa757c0270d661a94757803ca9f7139c2718d96a9ef004c0088ee2a9eb191c3248ee2a9e7074489454f1842613aaa74c32b1d99539e3528c410d41538627384e30d4113ae35184eb0d49524e6ef94929cef39dc55254939c4e539a6efc32b1bbd51ce271846ca85f18d43725419891a130a9efc6410c8602029e6c6410c86020a9d3c09d06c14e66175829905460d628aac71b0c7e45c2638cc710ce612d40354c718cee0aa43394b358882050c4e5840f00fd1106042808722a9009e59a80270c12203463884410f7d4a4e1cd88028eeb1dd455a521193ba285c525883aa04727545078a4310753b8e01f803b0afd3ac62c38ee29a370b9c104825294b7571457341bf9c220782013d2ed166a009c0df860b0c0e178c1938d1b1d62408c58692110a720764a70856d0f8a1b2c52d94a52831296e4d189a112822fcc6838a5b255d48462c58962a0470c9c35f8e4d0f8a15b49144eb1966a009c0df86070c16346c28f93df0759346e3668bcd0ada539a65cc6cd21912206440835e992f0d8c5f84b0b8b0e037e3658c7c804f) (ReplayFast.packedGroup 6 0x25ec017875502321e34403496f8a32242ca55911a8f1b14642d782c929560dec2e785cb1e22558a31bc02f0232436225bc1f51fe5113e31b945482334ebc017860d0eaa044c039844f1b6e2b946ed8a97078e2bc43c686090c1e1464aad83df12de37fc8708973023218fc5064119a1b6102437f84b7023125be382871b282e2b745a192a0889f044c01793af0c120f1c306875500e625bc1ef8b610c1e178c28c8f631f521eac4bf89851e8a2fcc478922512c2018c713933d13b6106c382844f09e20c543fd87909e8b4ebc30485e312fe2fcc6188519005e18343078113078e25bc1ef8f631f523d143aa80730f1a2d847a689db25422eb45484fa995562b24689841b1d921eac0708985175a0e845a88adf062a07e462f4f638f560f1c0898ae7005e4ebc304860d0eaa01cc3c68b611526183c4128f450a3225fc5f989db1e9b1c14870808101aa15342ce83a101d649aa7a2cd49005d2d86307860d0da224624b7c02f0c1a1d5408993af00e61e343048fa88f1b173c94e85cb0b623c44280815f8dfe0a643ca4119858a1e5205acad915463164560402f82be4ebc08c8b6115e22aa4017811312de24e49898a970b0a0da453680b5253a150c2a2878d163707d4398867a8f1b06c45758af1149e286c4f08add0f9e26544cc899b1ec625044348e65105a0f8c6fa86290c460764279844d05fe470418b8a83077a5404087811105be076c0508b10816b044c28c85c10b8624142bf8193016a50849989135269a3b7a0afc113275e04645b0807315522b94563841b15e22bac31a802f0a3225bc54b815f0b9e4a743c68c7303ea19ec1ef944705fe0c5c7a288d1250247045368a83210601041c28451100e23ac39e8b1a9e8b2b9420d88132502470453690a915051e365788a9706d22aa45728ac708362bac31a8add2a2a341ca0b899b1ec62d4441683df25021e34a938a6d225a1cf40d88317236932663b0930a96c300bc4058b6082333d14089802f12de24e42c281190a8a4c4c94e82850b9a14649488f4d132a308c3d7831719314a4657389e514a6287c5558aed153229bc31a831d0f6a06c46f68985130e26245a88c2b1cca20b431484cb09ea48ac341873d0e863b7c1c283b707760d9c40c88a7236e2c3a915c411089652ca47ec39b11f9487e76f877710053d16089802f12de4c4c08c8f451a663d328f4c2e903de09527a6c5cb253a173c28c8d070f9e531c0fa86430c820d8c71686649e8b044c08c929d0b9a25bc017828515ce2aac7a28aec9a4f13c46934f458c6a2b2454c8a1f14a627943d5897f130a261c5f98b511cca31649fc873d0e861d044229281100e07841c281b128a218a41b384f51a5525be08c929d073625ba6e9cae31a622b624b7c02f11fb4c2c89d87630ec2232e0a189188ee325bc3a7435d95ce2b24a3d8aaa823300bc08985190b82170c482811906ba15fc05a81931c4e4cc4a14930b22362d6c86d4653809a046a1aec35d02bf4ebc28c802f0b82057ca2390db0a9a16743d3866919090d7608993af00e6146401785c30b8204f40af851921b651147a68c7303d7190c0f5867482bf14649d7955a8233146401785c10112267404291e9223503661729562805f183406c85cb0a024a741e393af022618243078073005e55045548ac715d62bc4572876305ca046420d863509761e5454b83690ff61c1414f87d105b2194c4ca402f82264ebc039860d01b2172c280929d050a173c1e386090bc600bc157876305ca04643ca8c730ee21eaa017c60f0c1a18242f19537104a4cf400789610022344c20d896b119600bc47e87ab12fa261c61190ed1cca43943a0874327f2211208cc60d0ec60e741ae40d982320f1c307860d0c12044c9d7851900e6057caa08af1152e0da46e980d927360ff42028501243e31cc09d8b5b12e5374eaad83df1ec5057e08993af00e604641e386090a323d147d4944727360ff4202854d0b3a03fc307860d0c12178c6e98825267a003c4b080111c4e489401c8d1302be3b2420d896b005e23f408d83690f560c5c4be8c21193643b468a87410e8614446924dd38c1a140490f8c730ce2374a90fc7630f2a0b94035813b27be1e9a7d4c5192ab53d1608c83c7275e18242f181130a32556c1ef94472736049c2a6859d1f523d1456c8ac115462b6c548841b06d21eac4bf897d17e622bc64d90ed13b6345436d87a106993d165868f44a3431eac5aa92a09f532c3456f8f459d66076464240d98a3246342a5859d01b2033c63992910ce50466307860d0a3204647f4923b1e8a0ff45ad95469e8b044c304860f0c1a14643d3816b07a2193c0e9839d1e8a0c541928a24823318249d78519231a152c2ce936f023248aa3b4c2e904aa0aa43ca4601802209cca02835882d7183c30695370022193a089c11302d6487c089816b0c8a14644728609271e18042d7876529561da42e78f1128020e8c99c476986f64e3a300c7650c8a18246e28601169a4ce20b5c1130c1214640b5863d0eb61aac76f8cc72a7253320b5c1130eb63b7c1d181130c1205ac3ad8edf0ed2172c28c8e6b07424ce2735c609011210e49a794648ed305ac089875b1dbe182428c85c121b60dea0b5c1130c1239aa089c16b0c8a044c28c8769271e16bc472843b13f2218e1d180968ed305ac3b286450c1a183ca0982812342))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c1ce814518ea0d6c162922109fe1e5402284b5247500e68a0802f0c1a18242f1820b00720a5c56e916b15bd0a5e1e385bb0f5625fc4be8bf319360a5c8bd43c795722adc5458ab314ee2aec18d83691e4d00e62f182151a5e0c9401c8add1bda299a01cc02f0c120e745a482151a5e0c5caa18325013a0d6c1b185b10ec642e485280390c1a183c51685bb0f5e102c4bf83c7158916ee5548af12a2a0fb46858aea8b632ae455b8ab31e4e2aea205c505283a178c3d5897f12fa2fcc64d8ffd21760384208840b028a02ec1ad80bd06c600ac1f6932a8817507406c80810d520f7416685bd06c1082e35b820a879318f475543c797e64b0a1bdcd9305c234ec43c42e594fa0e849a242979ffa0384aa142418f4e4f7ca88831482cf1af4aac415f8f5e0384a65411d966216cc5af41138b762d8ca0e403987a2102a017c297253a044c3aa85cf1e223ffcae3811d005e55ec28c803900fe4fb406a80bb0332201a01cc241005e044c3aa93af16360a5c94e85cf1e22057c7ff8167078e55046898039244a30144ca8c230f5e0c5c18d91e920cd057e27e849702bd0a5e28c8113023a1d545b08167162a00bc83f91cb00224ebcaa083c7063a1ebc4bf8bf312f61464089811d02ce2c5446585c28483044c08e88fd25f9059e08e90f902250476307860d0bc64ebc0178519048236dc7138011007237b48e580db0b1e059c08e4241822609040898d4b0c1e1464017907f036e4ebc30481130da2178c58d957b0eaa1b541e385a10ff618641e483df08060fd4040809f01aa2834aaf854d0c561194172814f052e04ec1b185c70dda4c247b390a305b60c5c1bd8a6d1506264c82088d286f71ebc4bf8985130e26246188bf3115e2d44732882d1f1235047a695930b6216fc1bd953f14cd0dee615801f1d660a4c3888d2b107a21c447b8c2b003e0ef46b281b11036298c287837a8b7f29bc4c98a848b634a844ed8ade85cb3c4403582e51ecd0f2628c86190da2182401785511b7254c4a5f8f330b7d090694e85b104810dee20f83c8852f04ec846411382264ebc0178b1b0a320a5c2e7929d0b960dec20183f50a9223f43d38f4b1e7e19943ad8bd30ec2193c82393b129011996017851916a6201c3ca93fb09fa36421bdc297253a173c9d7802f16360dec6398e3686f70dec0179573052e172c94e85cf02264ebc58d85190f4e19943ad87630ec236441d188030efe27b461d8e0493db11b42388545290a0122332c5cb0b9e00bc28c8b53100e0e8c6c88665228a035482490e1060a45d2332c5cf0a322cec27e95730b964a7472081470cca2de471681e908e215148e0804886f70a5c94e811311f90a5e08993af005e2c6c28c85c10b860a5c201899d010e0deca2389ed1c4a433c89a87a7039e0c024f6d4470a32170c017907f0b8226747cd809d09c62f4c2018d9726764124a0d830513dd0dee28c81130b8227b414bc519005e41fc08985c30b824ebc58d8db9136e434c04e82970eb61d8c3b088cb06f6446c63886430c822c8c825511b8f4e0c541ed81d30c9d0a5e089829702264c2a61dc5811875438610690489fe72de42e44f6384fa44c2716c4fd28e505ae3b18b5282274ebc0178b1b02261834307800f02d61d8c7f48f6307fe4e6c91d9521027601ac1728e2d1ecd3d8e94e82e5005e100c3b183a1228a085435382d908ae0a7c3ca4b1b8d6a01ca0b5c113005e05ac3608db901aa4a747a58e3682d718343078113001e1d8c01785191b72035494e854f1e960b948a286b5042a05ac5d94267842a329a0b5c45d0f29044e307860d078e00bc9d7811307be100ca2d802f02260fd43b1808104ce00bc1fa80810c12146483f8ff28227183c306802f275e26dc089953700c6004401f8039176601cc23884ff00d62c6c0b54e3783ea19ea0b5c51902d61e9a089c9b7005e044c9ef8c731d21044e01795730c1228949d7860d0bc60f1c28c90e10b62044c03995670f4e0e841878ddb1c0a0c5c024847109e23d8c3d78af10c4238dc68350e1a31a00bcab98609144a146487094bf0f4e3ea41ed8080a1c30e74187831505ea0b341ac4267a53a0b9413383a128293fce5128fa9874253427b1cfb3130d084619480471a35044e06c8113194e08440404e2d85560aa47164d419a8229727a6cd4114d13d2e022928c9e8b2b7c6328ae69e2f021c24b8e409bb70e849b94c6188f217225bcc4e307a639a2591c067091a01fc0a34b0783da48524f6cbd3261525be4f68b790949180691086008c6f20c48a1928c8b7f0f4c7a544678952188208ccaed0c5e2b7a089c42b07b903663238649010100be01787550226046431b931301b218fc38d82831f761bf433a8795058a239a06cc02f02321d5431b811326262c8c9d785bf005e04643aa863702264c4c4b785cf253a172c788846701b255024b7c02f023218dc4b7478d95562b246308ade8b7f04640178113275e1d54039863716461e3431f871b050642c4a638f170cea1bf458394410b7e239a591c519010e2d842e7929d0b963c447ff85010f2a0a6415182a1164638b403f478d8c6e00bc3aa811912de173c94e8f110f1a119e7ff85190112125ca7980830dfe035447384668f1b34cc3c64b61921617042e18491026e3c449f6478d8c6e044c9d78073005e04645df875512de173c94e8f111ffe) (ReplayFast.packedGroup 6 0xd7601c816b228200bc1728443159202d468983a31006201c3bf873d262625fc4c28bcf16a219942cc93ef15da2b9c31a835d173611b2221c0b5228200e42218ac922f61fdc4ca875b18461ebc18b831b10f229e2221c0b508861fdc0b5875b0072201c1d192a50b7645aa443c64913dd21e640383a3181e33343d29237208d1fde3d5897f17e61aac683444385ca450405a816b00721d6c40383a31a26110c2ddc3c90426509c6f74443888605ac01c875b100e0e8c68987f710f20e1457681190b762b7a43cc31d063629bc542933b040e55ba2ddca99143e279452985050f5e4ab44bf898512fa26241768bcf17e620b47be8dcb22ee0fb41f392af1f921834695887b1509110e28287ab12fe2fcc35a86ab255e476c56f42e5a28202d401785ba816b00bc8a0816b00724c2c1cd873d10061de43ad8761123254740a1876d00320d84734836306ee110c0e681d103aa140c3328b771a5e166458682e5062e0c8c3d7804912fe261466e8bcf17e62d44995852f07da02d23bec1f30cf51db60a1839f06b51b6e14d827c8da345e482746098842182235ccf7d17a2357234cc20d27091996077926a8c1f00dc01991d7140d1836106936c8c1317b485d4601806e00cc8c88a068b7f0fb46d886990055081e324820709d516f61f6802a88172aa41f68adc82d700e40b543c98c7a3fda1e3cb7703e201aa089c365103100e6017860d0c1e00e408992db004d099e356863d29cd044e307860d0072182499e802f28fe178c08988252282344c48c83c9244904765eb9066822700e46db802f0c1a183ca3f80112a6e003c01f806313f245046898bb30eb62584a09863d196e0fb4a2c40398072044c08e8886841700cc692411d805e009c322876d0c1e183430482d3059e53344fc87030d7239ea089c02f0c12047408980390da2015c14b802f0c12047401c86d100ae1eac01785e30c120abc01c86d1023a015c089860d0c1e01cc2de83a10816082c4bf898512fa261c1e38c31179e2fcc6018c9b1cca00dc208841f1ffa0384a1e80e11f523e2460485050742099c7e38c0501c21b549978bad150a0c5456f831b03f23df44f18fd51375082e3d58ded145e27ec4bf897d130e0f1c5e78c9b1cca10846d68ffd27f2082a205ca5b132a37b44868c9f184629a46d68ffd0f5e102c192932f017a038498745bd805e182401c86d100ae00bc01c86d10b772a2c48a8aba8227044c01c42818092512a133c5050f5625f464d809f20be020401583df0ef9090639192412051082e82f8d24823b182401c876d0c1e18343228267042a0a0435141138eda202c6e340398c1a00bc3b18039004e221c40686b305a60b245f586a70976117467540398c12178c017803900e6044c08e805704164af48bd8ded132a298c61187af0636084453c420b80721824017811d00ae044c03985e30b424af410582410f55102e6bc831b14d2084453f424192fe25f44c383c717e6326c7328a5b1ffa3e241208a9515da0f267c08d98848310845e78c09006e2fcc28282af0c6a22ec1208dcb0f9e119c7e393f9108a0dbc6954241815203841578a9905da0e8452a830f01ca0c94537420b939228dc5018ab727e22ad45458abb04161ebc18d831d14ee0844530420b86d225fc4be8c2317e622bc64d8ec513b61c3c3868d2b041622ec2ad82ef05da0902105c8710f4214446b5826129b1047608984450c1200e4039802f055e178c08e83c91436293c5758ac715ca2ae4578850504162b7469889951332243464f8e651efa42ec31093f908422c721e4c11d022600e4039860907922b14564820b1a2e2b021e4c02f023a044c222803900e6178c10587ab073a0b942828b0d055e25fc4c2897d130e30c45e78bf31806326c7328c0921763ff487a8f890792374c210840b15b63f1cabc872728ed102e5f98bcf1aa247f46e587cf27f2119c1b79022879303841578aed15ce2b7c7e384211aba376c1878315150a0c5c19281f913c6369453742e5956e2aec68b8ab28417082c307860d27be3b44a6386012979090620f8b24822700e401786092282044c02b8241052f34cc8bd42418b4200bc2f18609007245040898057048214143d5897f12fa2fcc64d92af1a2a296a120c9c9146e2abc55b8ab515162a7455d83691d92106c3d5897f12fa308c5f988af193643b476287cd299e1b6c38787a1069a440c8724113a28200e430482af0bc6044c12089e114362b1c5728aa915e236f448b8c9f17e624cc3e793f906de2572120d1410c120abc2f18241139a281c54f8ac90f5625fc4c38bf31cca1f3c311836f03522572120c113073a00bc8a08609007201cc30685e30a0a090414b87af062e39341728c7506b20d849ef8081244216cc7dd872f07f65062172c2cd1a5d0a5e282897f12fa261c5e78bf319363994a1b90bb19f2372c3e586211b5a119c752870f19d109063d5897f12fa2fcc64d943719f234c49664113873a044c01791410c1200e42f18ab9155e2adc55a8a9d15763b243d580e112fe35441208ab2823b0e7408e92c080731d8c01c86ab079100e601786090bc6450401c8b1b19e63ccc105829715ba2b7c68382e51f6e265214bc29708162bac5638af1152e18bc6cc440b842a4c545d9831708221ebc1e3c97f12fa2fcc64d90bb22f50a5e5458abb06d216c418b93148417)) (q (ReplayFast.packedGroup 6 0x261c5e78c9b1cca372c016862107be47b249cc1d927a618ac32d48fd814a056c58f466b81ba19ac2c6840319b628440f689388cd719ac47e49398a3614744b848fd81ba0c9c63e82ff05fa19bc0b885528cd724e45388aad01ba019c2c181b11c3e0c9c54382fd0cd60c64020914324423dbc57a8a9b0c4624cc49d8869105a043c6e890828cd726dc335852b19c624e453880dd05fe19c44ae896b15d2019447e83270f4a037417f82fd0cd24c424b5cc690b1a100c3d28a1092bb1afc31e895d0ce619d41fe81ed141a25c24aec1b10aaa0374382872d15ea257433889b71ede188c498832717e60bf41b187d092bb019c193921c927331e402688ca91fb2ab420d8673226e19d41ef840507fa2a1c02681ed00d625c406e851d119629c40d883190082114447588f5193621bc030810f15ae03849df48cb81ba0ccc2c8929902491fde17582c505920d62165c8850ce6022416587f70f21221633984e10f361fde2328fba8f0b141c56b476d817a2344434810a8e630bf491180dd055201aa306ccfb0eee1f922f0c63f0e4a19e40fa81ed245e12cc03545bb957a43dc57045af88162ae2249c72114021e4a206c1f50ce9047671380630239026e9c783a101350b963589136845b1c34387883c82d7004c007801112d5015e1d0880280731b04280402f8072015c017954f004d05060099528822f507c4fe40b587a610ea02bc057007210340a082e5016a147c017808723a61dac24b8c01162a3c5c09d8e3f0bc2045c8dd40b5816a05acaa080571196050605a840d15e20b9454b805702d600e40a087851dbe0e141168b1924de124c2d79313180a0da49b280f3060e0c2c4cd897314da20b40d8908307720c6416d8a8303ca09322d7c14100ae0b94116926f0912021c28f8e6a845b015c1728141016a2bac0178ab9081a2bc4216843915522b94945822d15b9050605a8aeb05ca015c28f816b007255042d78edf0e7a03ec58c85790c1a2b94989921f0b762b743b6842908b239a433d814121de47da2ddc02f081a02d455c8af105ca2a5c60289991cca265c4ad836902ea293c50d80570a3e00e49458b6d16de2aa412f847910f217042e48a6d1c7e04dc0d8806b0c5212842638b1c881b00e45df803916b202d401c805702d655042d78b5c85cb00e49858761007205ac05a840d0b760b92368d34923ed103640586d0828f050c73440b580ae147c01c80b5081a23f40a3822d288508fe3988794845b00e43c28edf0a3e1fdc49c9313010e05ac017842d09c610cc26e8e410b8217248238e3f19e204ec63987950cf60bac11e822d0621051e47e803900ae02d43c28edf081a147c3fb8939262600bc043816b1bd6257458c926f26ca03cc183848909b622142388049028e170c71f927d0bc21cec0b7823e828f0124a109135028e453c11fc795047e0c0a4aec7851dbe147c3fb8939010e138c57d4939810e147c21c8e6b091249ba47ec0b500723262472c63d0d561a82206c0b500722d6205ac0570a3e05ac01c840d016a0e8c69448cb87461d5476f4885805e167c49c487981e245ca05ac03902d6015c28f840d05ca16bc76f88030c1a4c4c3bb80fb163215e405a876d08521164734867b028243bc18a40b580ae00e40b5851f081a03ec58c84110b5e3b7c30680b50e7a0b94586830f062e1ebc4bf8bc517e6296a3b6c837191219ca306c03900ae05ac28f840d1eba16be28f8199032a3fcc58c440d801e53da172c0570a3e05ac01c8e2f29ee050ca8e80191cd102d601c8b5c80af00e401780b505ca16bc02b87650ffe103405a82e5007200bc2d7805702d6026a2d7c2e5016a05ac01c860d0b5e474c3fb87a50ed91fde24b876b005e3c5c58a85c91c7e04ec78891ba8edb125c3b580870e06239452388e70a4e507c3b6440d892e19145b8840d1d6a26cc351477f8c56447a2d7c03902d602d430682e51a5216bc9d883a31a26489400783691a460c5c8d7476da8564f82306c8850169026e9c787650c8a0e8c04d42e5816a05ac01c82e50b770e6c8e98b3512310b9605a816b00720e6c8e98f0f137a246459884910286171205ad141007200bc05a82e515ca015c985876115e22bac0b580392a8254740a1839f0eda0d841b1837704ae07340ea87cf132e45e4403895b0ef21cf4a178b772a290b9601c816b005e450405a8ac715e22ae47ae82e5152e30144ca890d1b5a372c05e83df07465504306840b0b760c14955460d8c7a1aac3bf45bb8746102c306888725450b9601c82978eb64c2a05ad141016a0a5c17287aa8887033470f435d87464dc400791ae85cb0b941ae80b50072110c989914112fe16ec0178bf31a0e2f3c0b580391b5a372c3e787cb0ec202f41ef83630e0a267c4038e1f0fee0bf43d293cd060e38fc05d82eb02761e5427d85e08b772fcc683816b0072267c3d286410c8639a48f1814112f50d763d580390b4245041728443159202d454c835d0ec2201c1c284c515da2b9c31a850512fe26144c38989179e255c45d8b511cca20b417782ed0b751fde3bf87a5279a170c2e0813b091231cc71b806a8eff1e9c33b81ed284d16ee50f89e514a636b46e593f9017a16ec56f8e1f150a0c6c9cf91771b0e409c42a836522ca031a2ddc3e7000e205c47f8b0f094a097c3a18b6486bb45040b58d1307460d746bc866514dd) (ReplayFast.packedGroup 6 0x24244568bc726820bf44b890bd0ace080c77d85070b4a11f469886d9141e275486f87f08acf1acc7f186450ace1e9a4b8c90d132a2f3c4988ac107f64b0c30a80d7019a2b1472e897093cf1acc0a090eb1f16356c00d87811126279c5608b2326824e544fe83ed017a2a7c17e89bf06c638e41fd4b23a1e22a324f3c6b3028243ac7c58d5b00361e0444990bd0b0e2c8c29b89e7017a2ccc4d04b2396464d045f583ed14ce2cf45664beb94be2a8459ec1b1235a188c05e89311667325c17e4b2394720fb452f915d255d28e6533915d28c5279e85e8537017a1fbc1c28c071d9a44a45028cff264d224e57a8ac9217a161c53781b30362188c499892f121a2f1c2978f730a0e2a649a08ad48f0305046ad801b0d663e2c2aa8781137e224c55d8af515be50b40d98dcb1212243c5e38c9b115a2d0c7b990bb153210449a08fe315aa046457687eb0b4a1b6432b48938f0226fc2aa81411ab6006c7c58893157a16ec3e889ed1b964d04484890d15ae22b44ca85a50f9611e438294bb04cd224e0a090eb0f02224c4c78bc718aa0e146038ecd1645224e359814100361e044df88931a0e3f8c20890f113cd27c66ea891693cf15545488a8915164fac59e48938d6605046ad801b0f9e0d8c7c590eb0f0215549a082fd0c2a02f406b80cd022a39744b88893178525c67f187531eb6540c7ac489398922cca3c0c6b302823e2c6ad90eb00361e042aa85971126188c0d88a7114c243c452e89c712e24d141068ccd1bbe0e649558e26938f19241098cbb061925c65e989ef180e02f41c28b3291271554875801b0b2e05043598f8b126624c44868bf3180a224c5708abd153634c46d68aef017a19143a98a3913960bfca91949a912724bc5e3893117e61f3c62a8363070a0bec7669129180e072c5e947818aaa29bc55d81b10c4624cc4868c9f1b5a017c85d80bd01c2104417f82fd267636544f3401b80363a8c4e3804b21d6160c35987c11ab63e2c0a093452a46083466683850f4a1914323825301c202743c086a7082246147f98f6f17d625c468683fb158a24c45f9889292e329c413380d98362416a00dd0eb1f163a8c4e3858300363dbc4b88a7920ae2a7c1fd8319008206c406c49718d6605048758f8b1ab63a8c4e3858300363dbc4b889f10c4606c45338a6f14be29942868c0f132a268c3e783a90fdd303e3118941193e156c2088ea51fc63a0477d49f1926624bc4348c9f178e1fbc1c29129180e084c07089ef23ce02f46074971950e29c455683190ef706c4020862301b324cc434807d0ef6044200dd0eb0d66356c7c5814101b21cf492a801a91274b0c560401b93e2160c6238649112625c44bb801b29ae249a623c51913e2311a06cc51913e2495406c8c47a76e542a06cc649188e036404192a498cf29bc5428d7d1555303e5328a7b063235625f5cac9254e2e8c2b04bd393de02bc9934bd1999a170c2e3856d09ca2c625e6cabd132a26644868e650a5e18a42dd84f11c292f0e5598d31156d2efe4078dcd06f21f84617941f16f30594a7a4b6f95822abc54f8ce122f52d8e2f78c55174642ea4f6c5bb15364f0c6338c048fa3407c017869396c627b455742679e922bd2101cacd15aa1c1c56841b395560fb456f414182821acc1938e4c828318f43598267002e1f4463e83272a46080c7cf83c923f610dc1e58435042a165c0268673028206cc63942038d26099c3bb820296c727b476b47d18d26099c31e86b3298e29241fe851b00d619cc50880dd0f76154402282fc8d271acc6fe43fb9c22298a133c6b31bfa0fec31e86b32a16529ca63880f0f4e283405980b704ce31cc0358673080231f4193859705fa2dbc845838284cf203c359863d2a1628343d3852707f620347b780b70166140ca5380670d262394133873d0eee19cc193908b180e101c17e838500b60d8c3e887f1134e26a4732882d0c4625ac5b381b114c125ae5378a852b862a623e8caf516c62a1a349c80f0d6618f4a858a0d0f4e149c1fd80b9016e02cca5387d10d261a7c5b7896b1aa52dbe19989bf1bae194a4b5c5d90c7a06dc0b982f321824c742cb47d18822203c359863d2a161e9c29383fb101a3dbc05b80b30a06194433e80870876016c63e83272116301c22c82fd070a25ac1b1870516de1fbc4d189a1193e2fcc2ad87d115912dbe57a930d16c729c454d831926652d8604482ea8d271a8c275875f001d099e472875d04cd0fee359863d2a16148c3d3405d80ba0442101c7530c7a1acc3398bd30ebe1d7489b94c707ee0fec009804d00d631f4193820316c21a4c4c180fb033a301a5b0c0ef16c106ce07781b316c3035c08d453b8a76151ca3446938d260fdc2cb41b58d9a2f320c5c169031606d25afd3fd00d52d4e2c18517222e2df25a4c06115ad10660fa806a882b105420c8b1088c7148487782fa8467118c0264125808a4b9a091c32d01b6164460687c504660914186812302492cee1ff85529663191435d9522964704548948cff13dd048e0918dd6963b1dec2994b198336185a58ac9fd157126f627f89bd0eba12fc3ca4afb9592330456a4a478c5a353230ec7ab1786317a30bc617005e1872516c4c10bb527f629889ed8a0e141455f49bd885e13e4238495d8bca25724bdc1e5040a09424b9c2df070e438a4b5c63d0d5e19ca4aec97f12fa))) (q (q (ReplayFast.packedGroup 6 0x36b455f4063a5b238a201fc3790fc21f8c5d58bfd0e720594a0f81ed2a89004e7d083d50d49004685e858b16de3364079823b046615f2007c91d26a600bc52080110026003c01f811d104a018c5e594972a822ecc3ad896111ca249c3d8897f179e05ac4bb880b25d638244bc416ba92e5504031891d26a60044009800f007e04744128bcb0eb6239449387b112fe2fcc4fc8d3102d530fe38687ca823b018c08e838529212466233852e823b525caa0811d20ce0c6c48c93530f6a25f45e38c3e9233525caa08bcb0f6224644bf4bcb823a419ca4b831b2a8124666308c31002600440078919124e2f2c3828b7f03b2202c96f941f185d2f2ea4b95410f562624416867d002204747139229064a472c0318315070a525caa09067063657345964919a92e550408e90670022004c00787ab123225dc18d8989105a19f47138063062a48a41c28325239606c41db880b1795318668989199232525caa08c6112fe2fcc0098011001e55f2644c5ab094e1f2a63cc50d0bf216942ad83c50905047610c811c98eb3a64353491da92e5504630897d178e31d448e897d178e1fa461f4c759c4e018c6a187ee923b525caa0891d1bce3182638c3791f5d24760098011001e178c2f785e91239319e8f385f9102931863d7831b023931263608472988f483c2d24c3f8026004400787ef18aa2f9c2f1891da67a247428f8ee2981f1b343e24893836634b456a44bb8976224c1524beb8aea066ca734bd1a9e23cd4a734bcd818a14c25e1d0310fd52dbe1998e331f72063c6eb4b558662006a35dc6bb26764d74a9149f591de10dc10686b10c7a13ac34c91212a163b2c88889f4968712f4180941f0a92176a59ec9b50a992cce23e87410dc52c8e02281710c962c8a597c04502e2192c33c8b23897a0f34a8b806a93db1ec45aa8df493cf28fc0178a568e2b2fcc5e785070f9e1f2c297829502b612b4410805910ae23844b28715018e000c052904c8e2b2f3c283852f095a22c41f68715018e029405188bb0dba513a4b5c0030146513c88584d189a2120a489cfb3134d22f628b859111960cec83b922d097a177a455c3270035224e280806905d5211e133802f04051e0603285de8acf3bec311428b8bd243c200dc1410d6643ac7c58d5b00361e042b3828b1ede25c485e8587009627b442385e914ca2c8c547484795ae29c454d850703622f34602428b8d6605048758f8b1ab6006c2b38893217a161c02589ed16de0a2c1338aef15c22bd455685bb1536276c317899512822434842865c8517224c5b786b31f16356c00d81410ace43ac3c090bd0b0e012c4f6851f0bc617d42f9884715be29bc55581b302322bb4a5481b1051622f4455891313ce20b44b548ab953252a450f8a53200214bc6d088ab0f42268458788af04be0d1a4f3c913105a279a45ecb2f15322aac50f8a5306c622f4587825f05fa02f429b890912aa31845b248bd95320d941b38a6f03622794529881909ea22ac61f428b94de06c454c94a91556287c4f28a530be617d43a3919d161e22944558c3f0a6e13d44878913168621bc4168c6704320a2c1dc811386ce044a145c2e3051e0a2c32e48ab90e629bc0d88a992952287c4f28a530b4202f406080c5026222ac2978913105a2cbc17e82ff06c60a9c93e8bd112d522ae45f87a10a1240b4130834f117a399431484f5103212041b288aa908f05046ad801b0d66159c4498b6f1a0e263c5e38995121a3e2c8758781217a161c02589ed108e29745448a910362400405e8b3316792dbe28f8b36967b1fb41c28c071d9a44a467f8bd296671fa499f87cf133620b41dc83b705b60c6467b8a72908f356c2b386b3028243ac7c5801b0f0217cc2fa8893217a161c02589ed0b4230141c58369132a263c4cc890d178e22e473295a7164627cc5338a5f07da14bc29b8da10f42142c1a48847068d2c8e0a08d5b00361acc602899b105a263c5e38995121a0da41c58f8b0ace43ac85e8587009627b40d890e907720b6c67b8a7514fa40046d080bd0e7a27bc44382130d4527b655e8abb15162984602838b06d2471c0d8899b063220b453b89e7877208347cc48939f16006c3c088932a6a2af2449cf8b0ace356c3c093cb0282006c44980ff137e27b49e485f50be617bc9728a3b140e45ec5468b6f07da26544c7838b06d21e84285890d178e22e46d08349068e14dc0a982bb1eed224e6ad8f8b0f024f2c2b389e70bde2a6c6028995121a224a4f3d0eb0036165c6ad8f8b0f024f2c35985670bc62b2c5468a63238e0c6453c8dd92a46083466686450c8e4aacab048939ab6006c3c085670bc636b405e82ff1bb22cbc17e82a724fa170a2b3c7810036356c7c590eb02824d047b785550b0e159c44989710f9626544a0890d13ce17a467185bb1a59279e5588aa1159a2b4480083ed0c5e02f46bd865c92e32bd42f48ad49127099c3f8c5e904051e060a08d5b00361acc87587810fe22aec55790bd14c206c4311893117e6159c5e147f18d6605048758f8b1ab6006c3c088930fe22b2c85e858714e216ec0d88623126624c44868bf30a5e30142838a9b26822b5a3f8c6b3028243ac7c58d5b00361e0444989e7179e243449889950c4618843e584ab0fe245ec85e81be8fe31acc0a090eb1f16356c00d8781112624344ca87cf052a0d8c5e789311f12) (ReplayFast.packedGroup 6 0x326610686a695fb0cc457e4c15886e28825dfc39f001d1ce69648ebb0e72482a407c6c7101d2d5e28f85231ab2251c9a8840f252e3b9253ac61116ad251e6ac92d51ad522169d884391b2d203e321938c8acb02f470f44658bd23b9a01ec47d258d002e322800b0eca30540ce8c990c2d00464a392ed110a1b2c35986cd101e00442aa85651c4200f41938c3926d2160c6718e57153a29dc5458a611d3207641c58041063206c4a0687ee81eb21a40874011910a1b342328bbf0022203c4a392eb1515004653a89471b92221436586b3101e3a0455a8aaf1872165c07a93e3002131be20d91491a2929d64a388850d96203c9758a9c944b0c3c1868a25002a085a1aed3b106b9251e4a3852b14ea03d64078c6325be0ccc2b292ed110a1b3472a87dd05d637ac25c87970ec203d47fd866494eb251c2b28ed0928f4bb444286cb128e2a845568a7514be33ec0d88623007a24bc5448a7d978e3f6a53ac8850d964bb44a38aa1155a1acc23286cd1b92203c67d8bbf154a2a8c3168a75138a2a247b98e211346269c54f8c9f1c1a227c73289132b420bbc176902a928f14ac6e492ed110a1acc407803d14fa31bc5678ad71cba251c7108ca3157d251e976803d151e2b5c44286b3159e1b3453d83ed0a5637245328319064e14e463681d906c62ee44a38d8c98df14ac44286b30d9a11944078c6f1dae0c9c61c853926d24c9c0e781cb171615a43d34ed798de3b4629588850d96203c2cb8c3898df2214359880f1c4214ac53e803d25da1b2c7b78c6f0a5638244848bc719363f6c8ff4a7d807a372444286b308ca203c56c8ae1295a29f47108ca3158129f6232803d15224bb456688850d9a29f43598a67008229f45338319064e14e40ec8ed09b93221435992ed1d02119436686930a06203c71083270a724da46e493269da33f6c0d8940c9d4b1c7437e4e998bd22ac2742cacd0a0e2aca740c80f25d539ee0728a509cd729d453c8d1514fd39761c58a8e817702ec03f4e47900206743ff40f5801e185c3b18b68807703d401d4885901e37f23c2c78515791f7e19882fc88cb203c35f872d08ca1f043ef87e102e20a8c03584bd097237e411e856e88cb1cb435f880f0f361efc3ef87e1272205c4832806b08ca0a9c6fc42cb910a0b2c33a492d80fe003c96783f7125939063608ed09c733e448ec4e3795021c1c53e4e3387fa19e2717c4290b122c0231cc639117607143444e2da25246f45c54d718bf23dca120c7230c7e425c1208b42945b1f8c51687e09227244c7b94d4b9ae2352c657ccaf001d380e2088e029c4f035c83a4e25a42e169a70ac0190c864f52701c73d1f3d37ae3ef8fb10fc10b2e16582a105d521b631e886c9bb30bac3ca4dd781ae477a5a1cb430fc92eae4b287188bc300fc3918f87175600240b885e081a3034403f440d8e72103267accf50add375622b93aa9ba713b430b4dd18bd2310a6e3c41905f534362f780e11a1936e631f871b1f4d36de0ec807c81d713a40cd800e815f083435b832326764d1400d838519762bcc99480eb015e29c417e836322c9364633485508193043c08880a101911d5e3ab8759001d31be295802715ae0cb45748acb1ede31bc5708dfb155a164c00887c498df0cb407f8a5713d24afc20d8061193a245c35f87c1101e1c5457a4011957a009c574801115963dbc7e78dfb203900461968fb919b231bc0084d7f9ab237ba6bec7a50dfa139c3804b9d8ece2e726b2cd650c8a1e9c28b8d590a4e424403c4d6b8f4a148428f84b58dfa1c0c25a849a9acb0c9c17d82fd2b0e35941af47bb8f7615e26b2d0911ab7145c1d64d598a46148403f4d53872e469a69bc0871e5933564998931121a2fcc03dd1ad00f61f3a5f0c1b119a9236626388d8968f0e7c1ce800e935b184c007490b8bd2391a3dec5cf004d034e069807e8d5b242c5a3807e8cef327c486869313fa533a337c327245202140cc82172251045672682ff0cde48a408a80af2942363ca9e83fd0ced19be31e8ce70cea12fc90e46618b161ef42c1808d0d5a14e4914866f0ad21982292c52517c1149e13c835e850718fc141871b22aa272c37d86fd001e4ea44d68527168e563c0b78edc87231d2c1c887ec9a6744043e54d25aa562bc268bc6750ce607d4202806a9a2718f43578d1285530aa40fb4d13a9e2539a358c6b101011bae32284b5225e1baa67fc7cb15e933ee2f48aac8cbf197c4ea4cf78a4e149403f4ce98afe15e4218859e8107067469b40818c7a4a1203fc07f0106020400746eb8dd61a82670c5530aa2145c2ce4cdd8b764f0a09bc1370b8d336e10686b719191d7e3af875d001d32de2fc8ad49933139477592f916e1325e2178f52991b191488c4c618c8a3d625e5c3251f712ece3968c9096d747845d191e69483199c3d349f586464eec75d8c7692f30e841d190e1001d25de456898e92c3011c7e580f31c0606446bf46998d3227d410688ef16d6066418849278bf23c7248ec7eb05821fba412c5f91d0917761958a80853f0e8c007423b991a14c201ec80f007908ce4868dac822f152c2a684bf0bb900f61bc87e30466045c01785cd007908ce1bc87e10fc6130401f801504663fac035913901624a3a119c06502de38f208bc3790fc21f8c260803f1e160a7c75d806b022e05bc0e68e3c80c70de4031416b9562)) (q (ReplayFast.packedGroup 6 0x3b9c4d18c9f1c1a15846598c24984f4a1470f8e4d037b190403f40f5837a51b40de8c27101a3e4c0de802f151e004454c8c2725d22a245398a9314ba0c640d88041167e2a3428b858301ea178c311893310d2043c08880e1017a2d4c2a740f5994a2df468380e101ea265259fc5e5167e0182092ce01024a3e1a5cdcc9f1c1a156c2b08c5f015639ea0decb9b151a004454c8a931536309c548862d138228bc4fd81bd0b1a2a242f7841b1a7e431c3a58d5b193e38342b08c5f01c207e45c54d5b932a1c9c512c5ef1346493c87241bd9ab62e6c5468a9b1526309c2f78a91037a2a3c28683270de22a24651912b15fd06f610c8c271736004419d832718fa06f479c8eb71449356e0da8a729737309c2c181b5184e2a440088a9915262a6c6ad8a95216a1c1c31687cb1c6226542f18e0d17364bd26adcd5b184f2a2c0138a8f1ece2a6c6138a5d0bd206c43118933121a06fa613cc27065a331465c8ed6984f3d9c54d8a93004e2a2c5478a91151a309c7508a889ecf3d9c193880d1eef1b2c3e04f679522009c5478a8b00222a644068a8907da141c5498bdd0a5e1c143838909152a326c4568ca50eaa178c40085a523fe11e4a268f669de717946fd4c278bf237ea0bbc17715312c7e19d802691f32a2431e8a910c8a2a543838a2f13f61924323809f14e622ac54b9453063627b41f583e31e520dc44e14715928a2f546e543e989b20adc42241779382141c29887cf02b614bc3e584ad145e0a5469588710b4e028c09781770c4624cc4988c23037e2a5c3d7831d0e2906fe29585070a5e0f7c29889c1145e004454c88ab152606fc54483ed07d22a4435f9273152a23e48ff90bd14ba06c4311892f178e3b9c5de8a9a91f3141c48b8c9f17e622c44998ec50f9e1f2c2d38623052a028c0bb9378837f141c0088a99088a270451788ab152606fc4848bcf121a22b449889951d8a169431087cf0f96129c263829521e506fe00885070a5e1b2c22288f9037e263c4cc88ad1cca169431084670786131c470c3f31de613da0dfca911532141c29783df235a11144e08a2f13f61f3c3e5829502b61c1425680590ce62384321864107e6016c04f8005037e42dc58f48f980222a64283852f235a14ac22289c1145e3df41f388f91a6247f43938d2b10e223dc4b588b1126226840df927728ce17f454d496b8a0e169c2d2896b025e01d424148f99516141c4ca898f133224344568e65235a14bc1f683ef1512309c2d385a50146054c2428621025e131c47c4c278bd2179454d8a8d101a309a7b3c6110c2648925cacb9503da03527a6c0c51a213d263d7897f17e64f3c5224c3fa3fa30fc69590df233a1fb241dd595135e20ea495c5f512552d2e2fa8b4a9e6b056c29b4ed1979e1c548d64e5781c24762703c3290b122582637c6470c925282630c581227d2dd6223852e966703543d34aff8c5a31ba02ec05d0a610f862838041132a26644868869111e39948d6852f034e02f406083e105fe294457f4b1f80422c7a47ec02111f9203e00c880e940b18d4599492d827e543a431ccf7288905360a68ed08a471d4c630451d9ab240f228dc7651c0d053681b8cf681ab146c0a6407f81aa01fa09cc13900fd04ce099807e827f04fc03f40f981f201fa065c0cb00fd033e067807e819b033403f4145828a01fa05cc0b900fd02ce059807e829b147403f40b1816201fa05bc0b700fd027e04f807e802f005c0a64149802e052200ac015029103f600a80fc811b093404686130c22025c291408d849a02344318523861e2814a9e87a688c72a149908aaa811b110c046824d010e0224231842d28664d3c4968e5703e6085a231c24d08c603e49e687a688c7110c043808d049a15e499b922928da167a221c24d179603cc66c83a307424dac9bf933716b6085c221807e849b1e9428b85231ab214841268311061e3ea4877839b27624dfc8d984630afa2dd45ac94088afb10b42c4857c96eb2dd420386790f0629d2126cd590a2e03cc04641e783ce092c12686c900953cce28384a91d253cb604480850c2e43e2793cad50bca2b2278ec1b114dd075e0f681d69e2f2aec545933314c128365068d4900fd3c3e857861900fd3c2e502881d00fd3bae4e48f8d181104ee09d807e9963141465887ae9dc7141460c406382de3aec2e680d50536018a76fc31103a648a276ec73d2a4d3b5e0268b6e8f3317e43cc91e0904b18d44124ed18a36175475d872b28ba09bc6be849a9d03036c6424e2d8b221f1258fc5a70b4a054c1e18b1e9c031f8c2eb8fea9b9f533427594f106164cda607c027067600bc5388aad0f8a1f0c0088af515de146460781b1150e1afc3c1831900822b8411b83391b9e153a6b4c0db0319335ea99952695f300bc0d88a870632004457a8aef1c2e009c28c83270672219c3788e770082452c08846f18b1a43322eec67d005e385c5868027002206d42c185910b1a41f42ee8aef15ea0cc419c894b19ae2be22eec02f16aa39dc20d874b0e921cfc0088e1728062c3467d82190676177439386f10d12335e0fc8e2d1c022832378c5ef16a238344d28ec513ba292c50b85ef18aa1bc44a08c9f1ad215840c292108bbb17bc4ca898f193e38345e385610d12315407085dd03f2335a6f5c583036937267738a3d0bc6104497a4d6b8ebe1a9a67dcb55004d) (q (ReplayFast.packedGroup 6 0x15d400783990d3e1a5c47c469f89d61f2421c8575001e0e8c22f80ab088a1a7c1068bc909751a7e27587c9087215d400783a304ce06540ce80fb070a117c18886a3062e1e947f982030bd21a7a2bac4eb08be1c143e4821507420e5c164857511f21a8c28e87930f4a0c443dd881091f31f2435b88f90d66545247cc7c91d0a117c3d8897f17e63e622bac4eb0f920e841338215070a178c2ba8311062e1a7e3e48c1b209113ae22f80ab088a1f246cb8d5914423a1434f8385010626fc2bf85e309d62f9435386b32a2a1eb44be8bc7182a0e841cb82671ee623e260ac5e30f92003c30887ef04cd2f96275870508be365c6ac869f137e15fc04187c9042a1a4404b937f09be1e445e4c8ab102113ae22f8d971ab21a7c4df857f01060e143e48a211d0a373c35490a50d6640649bf9515040613ac13349bf9b2e03e418586470d511a7e3e490490f92117c5108e851c6e365c6ac80ab137e1eb4133898718561a7c2bf8e8f1681288635b8c98937f02ac22f8d971ab21f2471b8e850f6225f44c38c23178e30ac732869f0afe178c762891d1f7e1fbc1c7901d1ff51a7e07080f31fa23e9a275d2010f61117e3e4875b04ce22aca8a875f08be3f3c07d873d26763a143d88e2b12fa080c5e38be50fda1a7c6a1445f91561f243ad82670e7a36fca8a43058f925454103875d0112099c3d7897d178e0c1446384eb0d42084c21a845e860b1f24a8a82070f5e25f464d8bc701121924323830508bf26fc7b643058c8e19243d2875d0f92083435384e926760384a7591e71fe6080a103c75d0f923a1418e8207118e3e9c323956f267502ae3828fb10d6a117c05580890eba3e8427e879511560c124dfc2eb05460a649cc835f070a05148f08202860b1f24a8a8e850f5e25fc5f9830504ce0bac14c82a32262341a182c7c90fce2042055cfb1015622ac3e4842b0d6a28843ad82672a2a30547e7873d08be3a1479040ab9f621ad405583050ebe544c00743098f5e2f248c743058d6a36543e4845f1d0a22aca8a83090f5e25f45e38305125a3db2182c38507460c1463a826686131f2445595150d6a36541848c151f9e117c742830f070a06741d1819504ce4a0c1018cf71cd1143e3af80970d4d02ae7d8841101560c2460a8fcf0f92117c74289bf0f9254543d7897d178e326c0168203005e099c9368c54815710447d88c151f9e1f2422f8e851c6e22aca8a87af12fa261c6118bc7193630ac732802d003e080c01782670bde32c476285610ab6408c7c4803301561e7428787130e22270c02c957f1d650c2660a8fcf0f92117c74283090822379c824c8ab2a29411e9a085191cd1379e07087c90f5e464c4be850d1936080c2b0802f0bde099a184cc150f92117c74286b51b2a411c01d864714421a9439e875b061203847e787c904ce17bc6f38c670f5e080ca8a86f12055411e35a845f0ebe3d4c3538c6f0612221a60ac6b50862365482380fb1829411e3e486b5086236546ac901b1f4e15fc2bd85e30b0e346e6f6951488bf1c141918167841a4aac35a8ecd199a0664007875f0592346c0b3845f0f2941063058607001d13863c984e10ee540f656c870715c540de3e48e851a4540c6359880d1eca1d6caa78bfb0f220e8c26f92daa05722ac013502395b61c343878a4313aa1f247628059120e188427b84c9122200b44234c158ebe305407c451d886e10e428e501f865203cc666501da012404e66489329fff17bc3d7897d130e308c5e38e651d8a3efc80487af12fa2f1c48e90a11ff73fec56d871324213fee387870720453fde30192449f9f2b143838ac09f6f2adc3838ab29f632a9c3838aa29d0b3ec418b8e8502322b7c542831b2a2a006c6628ae7009a2aac4658abb004e3bcc406826716de500c7b891f89de72aec7108ac91e4e37ea742cfb1062e38dc779831b2a2a006c6628b0d15b2013455188cb004e2acc7428fb71c422b047c1945f1a293ede56c8b0d101a099c70b8b6f1f6734fc5604ef39c6e3ec418b87070636545400d8cc5009a2a9c7d983851de62adc465c0db0b22232c0c64ef38e0e2b8c295802704063bcc406826716de1e645624ef39c423bcc5624fb395c62c348948bcb03f22b1420d8689129630c45e78fb303b249841538b8122a22ada7d9c2ff1d0202f40138ab70d26404a7d8cfb11c6e0c647d34fb1950a0c645374fa794d61c1c5334fa18d6a13f43c84f9f932a263c6118bc70f5e1fbc2f48ad29f373e6c0c980149f3753ac0c981489f330f246834d358c42188c2558d349f27320c3a491a49f231d245dd4f8d8bfe0e3c3f74bf58e962fd49d14f81882200b234cc32b0d31002e83c800a9e1f19147874ea3865a3a8a07ac8ab01e93d9e193830d1716066483d4e7b864e084c73d4f39a76e1e9c323807e9cf70c345c58e05833203f2700c61900fd31a62fa95988a3b03e407d950c837f159429840f58a3a009c5478a8b00222a6407a86bf1bfa203454d85e9037e24245e7890d178e24c44ca87ef1753188c1d487ce8a3b03d428e83270d7e31f46fe880d1c01147673d80f500b616345d484030d8a2974024847708e606c427884dd25d249cc3c38a9b216a31a43218e050a3a178c9834f2f83622cfa73dc0f50d8e3cbc19592f328da38062c18a8d153617bc5498a89083603d46598a950e3618fc92986729967) (ReplayFast.packedGroup 6 0x489a4b1c25706bd17fe5868ad91c2e2a8c7d98ae08bf70ce4944445f8ec2109e5df880282af164419687c5198a1b3402688ca81571f240ab8fb1060a54540558ea11f4d02ae3e483052a2a02ac7db81571f62099e2c680de8157055c7d887c9060a545458587c9084e099c1829515015614ac01382030a0e2c347e785f90362188c4988327223d109e3e483052a2a20340ab8fb10d9637f2182c96306090f8628685fb01ca1572182c5ff08be109c3e483e112fe0c14133802f040632fc7d38ed1135a3eda22fc45f00da01bc0388ffa935b1f24055842707c225fc5f9830504ce00bc10181571f622c3465f845f0a3a40dc6838fcf136a0d8c4d6938b20ee220425e81650bbd26b62ba941110f2003a213c1571f62258c7d389ad084e26b43e4830504ce00bc10189631f4e0cbc0ab8fb1008e1b3c108839b06ba341c27e899508ea327c208842d005a3f3a213c32f008e1b3c108897b0cca003c18784fd2ade109c23a49ad8f920c14133802f0406258c7d381571f62011c367858f0b123edc7e7895d0f55258e3e4830504ce00bc1018ded0bd61f241828267005e080c2ff8157197e117c18e81b11bda1ebc2f3898713123fec732882d00de18a46c990f291f30cbc6b445ff86e22fda182c3050f5625f45e38dc312fe2fcc22f8c4f0f7617fa341c3711a450f8674287ac82af055c3e4826707c254543d5897d178e1a0c3ddc38f1e091a0e18287c902ae099c4be8bc71b8602ac586898516a23e444bf8bf308be17fe8fe8ffa82af1f240178203088a02ac1f09515161a32fc22f87ab12fe261c28e8bf31cca3f3c3e795a706e2055c7d38ed11f6e4e2c83b8935034b12f488941578f920f84a8a80ab0f56261c7328c2b130a2d444bf8bcf02ae0c14586845f063a06c43d98ded09e6178c2f58ffb057e48ac5ba85171f6d055e05587c907c254541828b0d08be140c0d281570f5625fc4c2898717e62d446158e650bfe099c01782030a0e3edc2c28fa70f6637b42f3831d03621f3c2f185eb06e248ac7fd82bf8d120afc34145ff81562c3418287c907c254543d5898516a2564c4be8bc712fe2fcc65f845f1f22370c3e7829506e23fec036838f2b461fba0d2c0ab0f920f84a8a8305161a32fc7e787ab083614344c28c23040623c45a8802f27a2564c62c868904ce0afc70b8f911ab5055e28180ab0f920f84a8a8305161a117c0d282030a0e3edc3dd87ad1a4626141b1837106d22d440ab88471f4e23e42f1857708221a24341873d057e13649858ffb0bfe099a47cc7c907c2346a423c32522a11eee3e483e12a2a1114055831d1f4e3f2c3dd9076834b1f241f09515034a348c18e89631f4d06963e4802f04ce0f84a8a8305197e117c14a837112c63e9c18e87b5130a25f45a88bc7034a1c1c51e91f31dce290c8f241a5860a02ac3e483e12a2a2c3418e87b5130a2d447c89593131220b44c38c2b12fa2f1c4bf8cbf08be292c56d881910762fd4453838f034a1fbc8db83ba8ef73b843e743e187c21dea3ddd11516010f863e4884704061eec7e78305197e160c2c58fb71f4e06c41938cd50c46569c2f185e90bce099c406946d1bfa38dc74289d307c2341a3bdc7c9108e080c3dd8fcf088a0c9c61c81b5101a38dc742804d04ce2dbc2f4877b1f4d211e3dd8fcf01561f2401780270a3e099c2c188471bd6484c2a78e371d0a4a7405e8849064e1f0c4b18fa703620104088886911a224cc847862301ea178c3d38d7325ea0f5c03f48498b0631f2423c7bb1f9e02ac01385830e0a08dc63e47bb860a106c22280ab161a1f2419387bb040614340168b3f122e06c488f8fa71f6e1fc6465812300991eee3e487bb064e0c1420d80ab161a32fc01780270676099c7d38cb3142e292c56d87131a7e431c3a585dd144a38dc4098b9b0082357a3ddc5ef0bca211a34fc1971aed14762f2851c8d2f141c88f451d92fe25f44c38bf3193639943e782950a3915d630889ac8a3b22c4286855d1092188cad388bb0b4e05e40548d2b067e4dda275c70f1dce47cc8938a3c860b02ac81e42078a1a2c220abca950e0e2a42055c1571f9e1f24103826701560c1474288ab1ffe545222fc7110e1a2b6a182c20702ae3f3c22f80ab088a1c1435b88c71442191c761843b11560c12103c1571f9e117c38287c9005e080c27583a307420e6c00790312a2a147435b8a21040e10443d78da912f914763e48e850d3d13ae382903109d6178c3e4802f0406055c7e795151bda3e9c1929345061e3a1407083b30f6113ae22f880682af117c3e4857502ae099c40393631681055e275857502ae03ec18a820d1c6e1a5c208845f015622ac07d831503f20c3c18b87050f9254543d88985180623c428e8bcb1f4d1476020822923de114a0abc7bb0aea13ac21c841101561f2480a800f062a0c3415780e10a3a03cc18b86b30d6e3e9ca8a8e3700821ec4991898512fa261c4788bc71856114c087906b095624440ab47bb8aea13ac21c841101561f243dd9015001e0c5418682af01c2147407983170d661adc7d395151c6e01043d89323130a25f44c388f1178e30ac2298c1d0fde043c255950102af055c7fd47bb915613ac21b857501f63b2c6ac830f062e10e43e495150f6225f45e387ef0bc61eec0a387f08f771f24a8a857501f60c3c18b869f9eda1ec22bac4eb0872))))) (q (q (q (ReplayFast.packedGroup 6 0x1e946ac81cb0ce9004e3d2801294af2efc2a8840522860c02517c1bd0aa1289e09c806a93cf17942f789e691a7312c08748cb86461b246134799a026569a1d3cc0d03ca0352047c08f149e0c6c3d68c6d130d024e31f871b212e0904a8386fa811f30d4036806f00a201c40278053011e293410c80930122234c18b8319144e3314519804d119628dc0138a3f074e1f3c4ca899b102620b41dc838517964f421d3c319144e0c5c036806f00a201c40278053011e293410c8363074e0da46ba8a2f19ae0e6c52b879914763db40e58cd891a7023c10c88d327fe55dc1b18369070a28bc66bcd752252072c10b8089059a36fa469c8d318db3994ad34115864e045463e440d87ea152a047c8ab149e0c6c206808e986b00445294bb78022293a047c08f1156293a047c31b176e02f404780910f56261c4c48c2b105a0444513926706c64ffa5dbc31b0f5e2624416914d27fd10360ec840d0f591c8e38d8c34881b2edc80843f7a05231b420687230ce64f4c1fb84b128763aec4184c6da8c24262249c6fd0f26124c16282ea96a72bd4a018f44969f43740fd8c5f09ae108a476c64522d91e168dc86228cd71f3c3e583710e2221022eec66b0d9a31f43358b5500221e142958ce30b1a2ab42c88a7103622ba457a8b3f15ae1464798866b0662012c3668f1b12f6177464c8ed30f4e01fc3ef918d2812444a2eec7850b1a2ab4570866b066214ac6718aef0bba335a3c2c7850b0e164c53888ab004e2d4a3c2caad11da1e142cb48ed81fe162c4764785957a19ac35d8ae9004e2b5c3c2801118da0d8c6f18995121a38245a78e1f15c131b6335833118da39645704fb387be154a7d8d4eb0afd3eae07c80ba9f4f18b45604b11943627845884b298c7e2ca2659c41b196530d63228c349f3300bc5054f959ab2406a7b6ccd923923ee2798c02f0cd60cac36680af004e4a746af92f3009647a2795c1ef05fe3c7e6a4807e9e370cac0a08c27004d3c163d7897f17e61f3c770c1f306c62822761cd8915953aa60a2835e9d430c745384c7fa2860bec1808317017a31fa431ccf710c63fa42e3446f8b1211bc23b843100e523ae06a858120ee434c2a78a11009201fc035842911d53a3e46f83f2971b2e545df8b8c9cf703745fe4e698bd61212725c423099e13542d24e478c6638de176889c964715342a78b23081137e6410883d10ee206c1e18f84826f33dc0b8816d026e126405d4de9aa3e37a4187415982b2056c08840cf819e153a6f3c0190c9a3712275c70d09d5334e0fc9132981f56843a5838d2471278e78d8aae90cf239c04491668803372c1ef8621228e42ea1fbc63f20521c8c9e9867322ce10041fb808911ce3712335c86713c61b14607858d080626c4335921918e611dc6fc84ff0831303e43389e30282009c02d832714e23cc45a9c1b11ede2d4c6694b49882211ca4f1c8ab15c22ba43168867064e278c0088af50de2433455e87d1004e164c88f8f6f14e22be64988e1093c70c9c43388f58b0e4332475c4b908dd219e47a8a71155a219c56581b111d605045748b3f15ae0c9c01385190cd62eb460786bf18e6045468b81f50cd206f4ab248eb9156219c4f18a8715c223d4538831903622ab40208acb15d2106c59f8ad7064e14644758b852a4e0eb457c48eb90ca23ac0888451017a0f7c8ba49e395962ab466e8909193622ac5748027169123d644680ff10ce2ab4476c8ab00222bd455e8acb14ae27a4574802715ae01847688916911b013466a48679dae23d455e8aad14e215545438a5713d2288c0088af510ce2b842dd8b5310b9219e5438aad00821afc5a988671bfe038445583271c2a48a242ec31903620104433888d119e23b449890451bfe04440d384511fe2188c05080e909aa13d442e8861103220fc4f182bd12852d4e0088af5157a2f3c5f98c0501ea4d0456b87cf18ea46b247aca87155a29c402085830a2e23d42bd92f501c2178c0d88dff10d23eaa47aca87155a29c402084111bce0f7c4558b5301c2114447a886f1bff06c418c810e9bcf22ac28b85830a9e02f45438aad14e201041938dcf15c2004457a81b1063204444338339075a2bba6e7c6bf109126b61938e7b1359371637e870109ce126a6dfc35907320e5c0074da981ca038c5884d918112021430b8dc49aef2c6418a4d6992f24d124f8c9f12175357e1968e2c9ab701fc17e4d4f8c92191c03f8886834b145c2c18d4f034a153a6a1d0a1174639ba68dc6470c9201fa689c933134617a41708c1b035a3f0258ecc31179e2c7432d4cd58666232a64cced3193132fe5fa8c4d070a31ec3564c998a321e9c30c86ad028a354c2e39153001e50fc7544c75817a0d8c03c4c358ea61bf260dcf8d108a46748864c0b85fe07d460582fc982b30d49a04bf58a32403462684910e3e172c2e38dff02892f9678f8f070f292f265e48bbf9d760dfc5df4bc9972a2f245fe80dd07021544338830097932f945e48f2b037b190c0de4be5972a15445e4c40510612efe75d81f506023aec0fa85d717fa15245e447398e722efc75d85cd0fae07d45a18301179319e47eb81bc977f2e5463b8bfd0e6e03747aa8d910f4d2e6e2f28f9523b103c680b858901e2344c2bb4b418c8203e2580c1611f35292e05c8d8494870b5ca3a49d39c8e392c00749ad8f4e27bc8d980b3264a) (ReplayFast.packedGroup 6 0xd65478177151500ce18287ca8063024c50d803713ee0c6c2288093143600dc4fb831b0066024c50d803500621eb44c28c03044e0764740403780e6284c99d8093143600dc2b289f2806f024c50d80f3140e1eac4be8c9b045100ce0498a1b00e6284c01880331406063c4fb845313e60c743d7898512fa261c4788c9b1856183c08680bd041a387c99d8a0f01f600dc4ff875f2635114e229818f13ee280c0398a1312fa326c80f860e806f00c401b903a88a7024c3d58a1a88a3114c4f9423d8ebe4c7a0c7ca030126286c300809314360c6c0498a1b0f6208f4511845113f6261c615897d178e0e2c3f785e90bc601cc50982191416147c2b08cd901e62f2c192901b042615fc99b818f009a10dc066811a8ac300c401989aa88a300c44c38c2b12fa2f1c11e8a23006611445e589aa88a301cc5098385072e0e6400784390ebe365c4df8d5918f615fa11ec45113ee024c50d85610f5a11444fb823d140e01cc509861d13fe261c61586b500e6284c2188031006636547ca89aa8c3b11444fb8561140600bc50585070126286c0398a13006a00c43d88b9312fe07645e7852f1c120f7c8cc8a0e8ac3024c18d8a1a88a308f4503807314262e84501802f1416141c018803713fe1584297890f11e211422b0c07314260f7c1f68e89141d08f650185550126180450d4229806600dc2b091d90bde3e64511409380e622ac50940738452024c01a803700e618ac31a862d142e283c38d861d0d161cf435f8db90f261f043df823d0595198640087ff280215d2039d5930c3a283c4a888f300e6281c1148093006200dc33087c7066227fc5f6903b1405198611495930c3a283c4a58c31012601cc503867d064e30e43308bed0b0e07645018b8113fd18764a9889500e6281c11480930cfa00d40188edb13ee187411381d90cc338841938bed0a7118760498073140e08a476d83170f8219843e1435d9caa15d2114c61d13e6286c1148a2300e6281c4698317063627dc0798bcb1bb60e6c1ae857513f62d6448a8a1e91a7286c0398a070452288c04987af130a2d44ac986351a96285a30eca1b0acb0c74229c031006606c44694229845215944ff8093006a00c401b87ab130a23c45a88453184a317c34584f1142e283c39e871b0d861e422b2c073140e159430e8d590d1a08a611489f68d1b0ca4a12461d8aca01cc5038589045227dc194896084530c6c114456593e615944fb831f0453024c01a8031006e1ec44c28c0311e22d441148c2518be1a2c16d8a17141e1cf438d87930f2e1b044ff84f108a515964f98d79130e30ac18e8035006200cc01b8e79021a159450742418e5e3c62049ca33143e202c3468a1b147627dc0398a071466287c30e8a0f146e00d401880371446024c4fd83790f5a26145c98b5103b230941208a168127288c30e8a0f00e6281c5198a1f006e0cdc1c59449142e18fc5d683f71ab21de40f68092947701cc503861d141e28cc50f8a3b13e6387c05e868d146e286c0188033185928ee70f8323284a356475e80cc946f286c18b831d063627cc4fb94251c3e03343208bb28c3b1a3450d8035006e1872519c68d143600d401b861d0f921a3450d8073140e283c5198317063a27cc221881094671a3450d8073140e00d401b8a330f5a26146918b5106d2564c34589fb0c5618d439e930b169a1e9c50b861116ad28ce34690b293cf1604862468d901a288c4f38a0f006a00dc346873f142e317c0088a1f1446252c5a88bf3134a28cc60289fa946701cc5038a331ab2147c83785e9141528ce0398a070cfa18643d3864b1466282c2f487ef070a03e46034a33804e32fc0a2807f1457172caab929c8d1b004450f862d0cfa00d401b868d12962d444d28da10fda1fac07a83850bd2282c0138d5117ea285a4f3c9e7101a288a4f3c073140e19f44f38a0b004e160c51587b9049d28ae0398849140d279e35f85e9064e01cc50380351c9a35649718bad142d26b60469434935737fc4f9479983e6002433d407380e6282c2868035006626ac01b8799143e17942b1891712362fcc4588b5118be1a2431a8155809e1f2c3e785a50b4e0a54253815523e11e663cc801114351e663cc8073806600dc0178a2300e6286c2f78ec680e719f4013802f144601cc2f789ad193e24cc6af8e1113e526b60178a230bde00cc01b856080e700d40198037135a283c62f8951114201cc505802f144617bc2b0407380e6286c36589ff006e00d44d68a0f18be25444508060935b01cc35f8a1a80e719f43d480730f33282c286893f21e9033e3218641019d123e35a8ceb05922fea061c3270f4a26b45e99228812b33dc09d80ba812308349a28323267632ec63782fc811f22c4885407184f209c409f8135091e01aa037c0871b7d01b60088ad280a732dc564405191fe120a027c799149e312c0278a3f004e31b451d808f1456279c7c4893310264bcc061404f976e294c6368a3b00da01bc0288071009e014c6258a4d0f32293c0478a2b012202542d089e70c4a24cc4988b3f121a2fcc51992f3146e1f3c63a89fc98db023c5158799149e0cac3cc8a4f011e28ac6368ce38d9a2fba636cc4b0f32293c0478a2b146e009c51f95a7126624c4008890d17e6294c8d687cf017a0d8c3ef4c4b811e28ac3cc8b55149d2ede3cc8bb681e3356421880f0986b)) (q (ReplayFast.packedGroup 6 0x30406285090cb620fc410838d0e9607fc92c87ec816f24244868bc7132a287c5118d1880fb39d403e880d0bb901f60a086bf00fa095485e80b684ab1afc6af807c816f1f9c8098ad504aa01f435f80b7157e31544d18c9f1ede1a4c02d8c3e816f0e141968d5f19522ac41878abf01c240bc48b899f0c8618f4968407d828201f453286bf0362095453d8319159e29ec3f387a913a20c9c63e8bef1c9a48a44c88abf1ede0384020841b021e27dc432407d8fce1afc12a8ab111562b3c163807d03da0c9c3378e13245241ec55f8f6f01c202dc5d68e5115a101f612a8a7b14ca0c6480981b115aa22ac56782c703b21afc4e88aa11c2a01041938c7d245201f42cb80e10ad226544d1810f175a47f43e5886b15a22d44340d39f09d50b1e35f811504ab404c56a86c717c6309c407833103e61a04025825104aa0b1c4558db923d22b3ca538ad11c3e2824320873f212203441b183830b360e149f2468183e6309c5588be315421b1c8098ad50fce27448648141157e1a4c5678f6f083634546518ca11b721a0464f838d15a21c3c5124c278d8e309a5f1c33514ca1b1c8098ad50fce0cc47098be31ede0d8c34f5015816e2eb273ac6bf1bf91a7e0d88e3a88bf03d4a03845f0ffd13b61cd880109da523c73a819b0d3d404e3d4806c8ee320643b850118112021430b500b8182270a7ffc16f07020bf27fdd49510453fce9f993c49fe322c448b417f82fe00f25f5d0ab216e06b2589d03916262ec435a875d17d5209620d88249fcf06c418c8dff266a04427eec25f04ba00f27eccae714d2503c53f4fd7973e208a7ead3a7180d3f461b082cd27c93f2607c922896d301fc337907a897720345b484bb09be0a927e0c27916652236662888c96c32d842414fb791ee196a7d3c0d50aa114fe29f80d49f331844a084f978a2e43426ecc0890ec237627c7c8211fcd1e0603487809f1322c42d34f4583ca47027a0c39b2a76315a798c07f0a993b6e3228eda9e33036c6f78325262e035277cc1cb05fd3b6e3b387028d3b192432380f90f4a06540cb83150d3a15fa02bc61700ae003a090c0db065e163c023907f25360482768c5d50e660ffc9bd4dc18bc617a46e08ad296c322fc41e401381aa145c10980128a0315bc8328b610a01277620289dc9817145c06d83250b0a302a763c5a115923c9c67c802d0eb63a2620888e49d071b0c613c323184d0a7e1d0829e9c871e9495a80d49c0b2a1c7ed8a729bf3331c3af8eab001d378e36090549bb756a42bc4da987760a344614da58b1e154a6c3ce29151d218e0a288629a6b190432180cc9a5734ac007424183e60c8c120922293bb1cbc33d42ab93d2276439f89dc826f34d409b85190882126432590a7253a09c4a4382ab22d134d609b801902860214695c39927c9345e6878d1381561f2a09bc143026e51041cc913a828f2bcc57093a315d104de0a38519033a066ca7c8137214d051e28c8087028e0674a7c814306c224b40e88f150a32050c9cd85510336067417a83129a0b2bc46b18adc826f050c1ad913b0922103c09b806a9a072d6c5d6892c99d719043218ea897870c4418781f91785092613c8248997f07a40f783252ade48a265bc70f0e1a196a64ecac729be17940178ad298f706bc0d492310cb531d639391fd0cb51006732840098db49cc576405180b20142625c81b104530fe5678d15154130b617c82f504a9306e77c8ab497eb3e9c5614bc3870a496a5dbc83f0cb519ae410865a809f013c3354b11809e2c425d9c04f23e100c6018804f1bf12e86018804f1b512176027803110b913ae02784ea96af00c40278d34964b00c40278c1a961f013c0188d12807b013c018803c87d3013c01883e8944b013c0188a249077013c018883a94ab013c7684a538062013c61f4113809e044a20ac031009e105247ec031009e23f2528c031009e2f0a527c031009e455a51fc04f269508b6027822c8417013c1054a3b809e3f5251bc0311f9128d602780311c8528ce0189162946300c46d24a238062013c86f4a1f809e00c4ad14a1b809e00c46824a178062013c7c74a1380624582507c031009e4672505c04f1e81281e018804f1d05230e02788c29407013c018903293ff00c40278d0293f700c47ec49f7809e00c48ad49f38062481a4e1c031009e270a4ebc04f0062275a4f8c031146926ee0278031137526ae0278a3092c3013c52a4937806240b2487c0311fb9234e02780312015211602780311f2d2106018804f204d001e0188006903f00c440f48178062205a40dc031103520fe0188b24907b00c40278b0e904700c40278d869043013c0188844903300c402788228f8f00c4027883e80ef00c402780768f87013c41047c1809e210202cc04f00b11efe027883c8d17013c40c465b809e34aa30ec04f14a1183e70795268c031afc2b2cc731a2d15860278031194217e43f78ee7123a3e3441188ff0ac2327485d89f1122e0f9c5e14561809e00c431685f9083e08942418d330b4a1c4c451899921bd12d620d8c9c85e300c4178446d92822ee2229cdf515be2aec08c81b30cb5114651484b31bcd0c163cb935b05d508a61888e050619063e56a8adf1576141c0d9893682ef2e2c89483a301f9047e1bc913d14590436367846c81271c0c27284b480e70334076811e806f073c066864103ed) (ReplayFast.packedGroup 6 0x33645c591291592014c07083850a1a4a9c4d18c9f0ac61bc4aa6401b80362b2402d8aab09762bd49e5885d0d3214644378ae7175a2bb4a018ea690df1a644378f1d0976006c9e58af50c7a305407a891b990e3dca34cc86f1e3a006c564805b155612ec9e58af500da2cfc311869915cd21be35f8d5f10bb22ac25d801b285a2aec564805b15564f2c57a8ae7004e3f4c6518ca100da245c64f838b071e0e3425a88b1126620f42d388731f8e4652362c63d2a451a66499892f193e2f1c7818e03231d0506050820a8037050435f90bd14de1afc78e801b1092009a00dc6bf097625c400d8a850632016c55580411c2224cc08a83271b6d006e35f84bb197229bc34c832b17de2aec013801b12e2141c7088933037f24340df405b80b61b141938e1280b7050402d8ae7159212ec57a8f1d10ba16340138abb15f624cc497890d178e372c9f383df18d921763628c7c900b387c91444bb89762ef23b5cb19061d12ee36584ba853b072c10b42438f4a00bc6ba82ff02da50241218383243a1dac14e8d3d0e011ee61cd8f68897751b44028aab0f722b24017807d0a1a3c9c42e8ae719f2246c5a8948f09761cf43aa947a90bb1d6caa790110975201655587b9159200bc03e850d1e4e203436686bf0d662a1456f8ae719f22bfc48f81f910de0c9c5c580e10f8a29bc8348ef28f8b01046ff47b9901a1ee43b087630aea09ea3dcc80d14ea274a3dbc80d17f5148632085210f4d0f3632083cd0ce51da63978c948deb058c7cd435786c60da403c80f50736315c5808c0680af08dc7b7880d00ad08de1ab823710ba22ac20ac0270a3252ba11bc357100a00bc2ee823701ea0e2c1b485e311564c4c01393c71abe18d439f91f3134626847068bf31ac64f2419389b11c9a4b94914866f18b241eca2490dd273e273404f85f508290d5e67d832b0f9200bc36685dd046e03d41c585e30a321bd4979804b06ae18643d3863f0c9652ac8f489b700fe0e0c71e435790ba00bc2ee835716aa4f1a1abc6cd005e17748f989a11aa23c6c9e44237805e177402b85e3268204dc28c899110ba1e9c11b87790ebe357c1ab87691b660caca4981d3061e139c1c285c92ada05144c78641133d1da62f180572682264411b87791abe0d5c09b875f0a321e9c1938ede86af4d0428c8137013a41ec2e484e7208d08de9a085190f4e015c4c8813706ae1da43db87b90f0608dc359854f1dbe055c8ea4769864e4d046af899106ae14643d387c50ed2074c11447698a32178c3b48cfd0b92510425985452aad1da604e81450c8e48a21abd3410a321e9c42e8137005e17742f186cd06561bd4979949300961da404e8ccd061e0e141a983572ada33ac4c7899f9a624f223b4c5190b92510426d87689323146409b85e325fa1d5c30c872104e2571c47cc6ff028a125c6a9800e80af015c6fe488d904232da402c80514f1217656288058bde17942ee802f00f9015e02b85dd0bde3dbc2f186b30d961afc5619313004e2b0440292a91589015e2f1802f00fa17942f585e700ae03d435986cb0d9a1afc6528ac3153e29e40268ac11a263f3c34a899513362abc434882d19aa298c401c04112e6094c7f340578bc6200c3ff839f0ec2015a402c1370a324bf430c87570e4209c4ae386ff1d523cdca3545fb88663b62136c5d51d76173496592b104d9033e2018e910f4a033a2c3c5d51d7617341378de689db0ca4247d56f0621117e023832f1c4e23e2150c7c11151094e42f882284a309441508252880317a42f18f7121362ac2198c36f1b263ca205bc6b50eb6123c152407d91562b3c03e8acd00222b54036880d016e29ec4e883310d962a8420080f51872117c53284ed157e160c55883ed180a2fcc42e44ed83620c641b48c051c761dec4ca85e3070a383476e880488bf100407a80b706621b2c0268aa100da004456a807d159a203466a8e2115622afc1f68f4e880322ac0368335901a0cdc276845e86632ef403642c782c6354a061c2fd05f6561c1af806f2122058400a8149019901b600d8ab1016e01b45328333111901b62ee87a900da2b5406180f5016e29ec18c91c6818717743d4806d15aa01f400d8ab1016e22ac56782c715a20c9c1d686f101850b1e03e92a91599030e28185172196035455f906f174630fa00dc0c320262b541638a650bba02dc53d83190362471c07a832700360c9c05b8a7b14ca0c6403e8acd0a562b3c29c85fb15a235941b183750ef6498474b42c7816e0cb465486cb1dad030e55f8f6f01862a8403e8acd1bf622ac5674255921a327c20040c3957e14ac2ee80b700fa2b344e888ab159e404c56a8a0b27ce14f462a86cb15a21cf41c28e5d1ed231f41d68593018508960dd883e816f02dc5588deb1b5e02dc55892f315420cc403e8acd157e0044366880d16aa2b5471685dd1ede2b3c53281b1083643c43118e3b01ea24cc1b18e0d00f2334c62f40b79b5e089440686cd016e299403e8acd04aa2a8485e8abf1ede37ea12ac0b7066a299205bc0b720262b5205bd46d016e08965aa8ace816f02dc5508c1f0b0e3dbc2958693066201f4566862d223e2be205bc07d159a2744a368b550bba2b3c3168695044a1c4c05b8933126224bc7068bf3178e3e4c63a8a230f761fb43a58820816f1a54389862d044a06c41f68b4b1c22401c05b85370a5e))) (q (q (ReplayFast.packedGroup 6 0x29ea50cca19159a07cc03e8ad3131a282250cc07d15a62f8c55889d10f5625fc4c38c31179e2fcc73287271cc61c443e7831706c60dc41d78a1900b20fb44838784943314bc29b80bd14323f825f1c07d15a60c5c3d5897f17e60c746148a6497bf18b47c9883a88bf163c22f8120936f26dc70f437d86b20d841be8f9a953f1bd41ac47fda55a2ac2182c80b1caa2d642ba83051002374c03e8ad30cca37b4532430580fa2b4c4058e5516b215d455f829f0ffa137c9c08c6315624b7c54f8acd1bda299419287dd0f220c143678e9f24652d665ae8b59053d2f564e882930cb601f456986550f5e25fc5e7890f0a5d2ef603e87af15a52e8e574802f159d2e363d7897d18323d243354b558c7a1e9c3578b5496fb03546f74b67861632ea5aac40301aa07b46734b4b81aa3cc25a0cb9514ae151c0de8678872b01dc1ca405b91760bbc02d488d834e223259fc7050e4a3ca406e914c966318b462f82bf1ff5195e1f1865696431e743158bf31162311c3e540cf8b1e033a580c40517192bee14f8af9a8622d621cec39f073a003c3b0871d16b2139437f83510fc12a9643984ba953f1cb44008fbd0d860c1208fce190eb62fec51084e9053d00fe96f802f007e0de45968a2d0fba047ca0f832f2b0d29d63e587cf23fa0a542568bb294a324944ca8c88944b18f4391875317c9274e5e58aae938b03b42bf461f89ea187c08983b6837f06fc4d149bf80ee22a24dbc0d71a6a2dda356cc4d0d5926c623d85a4933f381c3468d589257261c732897d178e24aa4c8ce492356291a4b8c58120a5254e0d78e3a92a3252c4d08dc8923f3e342fe88209223206c47d48f98bf218b45c28c9b115a27dcad095bd1cde169420f8b60816b538405a48878c92191c0668886912b1bf4783879690df0fb479d485d8bf22f1c4568c19031e169c439812e8d97009401085348b27215441144279cda29d42ba84268753018452a891686af164c19683571f160ea22c9c3570752164c365884fa6c615d2365c3a906ae2f7c2c946b3910a10e46ac8677937e15fa2c9c3570752164c3e587052061164e29580571332399431084f106ae0ea440686b31c3a51b405b859686af0ea440683270d960d5c295884f1eee165a1abc3a90b2600bc1ab4593909e164c42e89c50d962a7c55280ff00ae0ea4017807d0a0e14ac65a8335154603d43168bf1122e42ec20f87cf132a263c33b88ad1c8e417c8558a371aa9217642785930d96015c1d4852b10ba21bc65a8efd259921be1d4833506d203d242ec3a9005e01f4704890d132a0cd460280f485e3285c178484f8752203e4068c388d970ea440686ca8eff006421e46cb8752523c53a8cae849b0e6c1958eb1101e09341878b410f4d0ea62ee86cb00fa0c9c3bf85e9104a1fbc3f5891d1f1a1cf442789310c4640241d488230f9e21543de484f8bd2141c5f988b1223e1f2c68985a50c56483a412c9a31342269c4868e65109e09523bfc3271156141c35f882513421dfc5b348258bd243c407a87ef123a3e341c2882506c61f3c4cc87bd1cca21448048820904b396466b47bd8a0e26544c78999121a22b473285310b4e38447e380a3018d1b2e295902a8977028c0a9812e84ab188c0d88a54820335645d6406d978e22b48c5405b92aa227437186e505da11fc23d825d176d014e008801b9156016c55d84bb004e01b428380530d96006c56f8af512e2095456487bd02022c8402f42559616014a080c9a71cca268c029805b157609543118593020229ba3dec917193e2f3c4d18dcb0a620f9c5284255934609544d346bb87de372a2c6c9a11162268c486853102a6169a0c7cf8d123a20f2029c053009a063c2c68aab00b62aec00d8adf097622ac5738b6f12e237ec564405380a62cc4573818f0b1a2aac02d8abb00362b7c25d89711bf632e456441b3840a09220c7c8ab064e2aac02d8abb097616340368507003606cc56f8af515ce18b458e89171262252c9258ac9031e50d46c791b303f2317c208857f0bc6114e78e8622831f163402d8ae700362b7c316818e80a7006c08c858d00b62aec55584bb15ea114c564805311562b9ca018d8088a7114c542858d0036046402d86bb19721ef40c7c1d9031d1ef619591c11aea05b48d981e30f1b489c6c2445380b6086422981d9064e1e3456488ab1dae14e23c6caed00b62aec25d858d00da141c5558af5104a22ac573445380362b7c55584bb0b1a2bb402d806d08a625145ea86999c122aea2c6c05b2055089e64c81370a323b4c3de929d0eae1864788827111f1037e7b3927080b7016c537858d1592160c78e81b5150a0c6406f8aab0d3201040fc878d12a2254c61588950222089c05e83271af51e362c184bb036a22ac573801b15be145c57a924d075a500a06fc58301bd1a662c68ac90b0612ec0da8a8500b629bc55580410d32178c4b892f516fa03846ff886b16a21044455801b097610545a9469980b612ec78e8af5190e49a43f7458d91562b9c00d86990b1a12ec57a85ef0aaa553402d8a6f036221740fc878d207e254242ecb8b22520e14686469989762bd42f7855511562b9c02d8a6f13ca06d45428699125e27dc06f954c8d33016c25d8f1d18b62bd22b1ca0f0cb50cee4888f8e82474edc03f405b82463a8c57384bb065a006c57a833b01b63a0403689ef0396) (ReplayFast.packedGroup 6 0x11ce558807d15a61ebc4bf86930a0630c45f280ed18fe405c0ec8bb9159d10a64c38e6512fe2f3c1b18ab106ce056c7e38a8f0a6214dc0b585e30a060fb492f8aa10b1221e42bb842d001d022e0498ab100fa2b4c3d7897d12fe00041b180ff15ae274410183ed07ce2a8404588c30f7e196c5cf84290a5a391c51b842f8c5a2f62214caa1156201f456987af130a2d444bf8bcf13a214c46d6816b0a06243c0dd8be5019a03b49fa901714f62d3c567408b81262ac403e8ad30f5e25fc5e78c3100022b541b18ad706ca0a545478429017a022c3fe4429951e0a1432891b127ea561c9308a7b03ee361c4c581cf280a2b3c3b7842f0d51080e5e78c310a5e14dc3ce850b018e215c3e18291052a1972000c0ff00fa2b4c55889d114321ebc1b7837112fe2f3c5f987cb0e221efc42a80010a5e01ce8498536800303fc50c807d15a61ebc4bf8bf30f96080c53d832f06de27441b8871100b2241c3df88550cb6261c7328bcf07be0fb41f38aa10f0a011c36781a1105206ec00080c713fa1624039842908e520a65f987cb0e22243c8b788fd1a21080e1b789d106e21c4402c89070f7e20d403e8ad314321ebc4c38e65130a300c4bf8bcf1862010c0ed8bd48087403c3c28043076208aa049c07d15a619441b58c9915aa286404988290f5a25fc6188bf3167e036c654836304060c0456781d903ee2ee43c08d66995301f45698c9915aa28646914b3f80fa2b4c64c8ad514ca2cfc5fb4c2999de01fa59fcc9915aa01f45698a19105229ec3d6897f17e614ac4e8837104062b3c3d68989105a06c419889871cca30ac57b83c10c521efc02c84cb10aa241c61484f69053326456a8a190a5601f456989d1167e2b3c3168a2712fe26144c38bf316a230ac7328d310f961f3c393871106c60dc43df865b00b221544148907194a29940d88ded019218a43c284cb08960afc3a78c64994b036c9fa420386d6326456a8651166e344a049c6511932024c1018ad5143201f46cf8ad286d70dac06a4c99a7022b5a3fec39d0ffa18bc5684c898c8238ca240c91109011ff603e8ad31016109c55f8ef50ff90e763aa880b073a20025ecc09b159d2cfe04d8ad6946b2b4431a8ad70be62b4439f87ed1fea1ba451e93f3057a0f1424088bf13551be6326864b0df213942718fb106bd10967eb842493db1c346cf454183122082228cd5904f235f21bed131261609dc2ba436b80fa2b4c1b58ad514321ebc4bf8bf301261e9468987cb0f9e1c141b18de503da150433c436b80fa2b4c4da850301262b449c08ad721960df44be836a86fb2f1c64d93e70fde1574567838501c23b2a136c5d704d90dae1be87ae8127024c9c0836a86fb01f4569831b063a29ec1d38a6481272b5450c807d15a6024c8408a8e81270dac1cd809286d701f45698ccb01260e1456b807d15a631544da86188127024c694807d15a60dac56689ed159e0df456a8a190f5a25f45e3897f17e6274456b9595189e18644da90cb18aa41bc51a8a8e86fb11441be90cb0c310df61be872580fa1eac569437d8e4a114456b89ed159e0dac566864d130a25f45a88bc70e3a1bf47b9873d151e49341be91c28e4b114413c81cd04de2a3c75d8ad70a5601f4569871d0fca0d8c3928317063a0bfc06d8a648e4b01f456987ad12fa26245e3882d1ee636342004451901604921b5c0930c9a01f4569836b03da2f6456a8a19167e103e8e6867486d719341b58a8f04f23b9420781630e4a114461f436b95ae0dac56a8bd98e36161c0f68831080a425a1b5ca1900fa2b4c19b864d0f5a25f45e38935157e397462a427586d620ea08ec1630029024e04987550c2a145c30c40938c9a006404981cd1ed2047427286fb04ea20045ec8b170fb24b5a5ecc705151e01f45698ad514320da47944275926a185208ec64d0032024c0e8827513da2b3c08e819b062927b604d89ed070a01f45698ad70c9a2f643d7897d178e326c3d38503136a432c2ad87f308221cf46cb4bd980fa2b4c18b82130f4e0c4428189b52196038449f855c93db1934765821301c20c3418b807d15a61e9c28189b52196441a3b2c1972a35026e6448a8f073601f4569809b109e2f6456a8a190f5e25f464d8abf0bc61d945588ffd1bda03849358a648ecb3224547839b13da2b4432287651ed228324f6cc89151e01f4569809b17b22b5450c87af12fe2fcc64a8acd1ac627b41b181d91e2a4ae462b4c958c7a1e9c5aa86ab0025322603e8ad317b22b54643ca192101320e4058bfa97b3026c5dec5e30609123e641848e813701f4569809b041a29ec18d8e1900fa2b4c5ec8297151e2fcc6028ad481370a5c547875b1c320f2456a8acd14320da45de897f17e6358c4ed8ad10e0a026c4fc84e30a35320e3239371086a1aa25cec645166e35641098279173a36fa63ac18503123ff2636d54914a5316e05589da988f03ec2bf4c3fa442101433c81ed05f23e9a614c04101912d2e3178d6c8c3b0de4048440d81aa10345a54511954201f456990d513a22b3c61f8ec90836320c3ce851101c21a240fc861d06260c8c53d4c27864a304c84891b0983f36fc37ac6f506c13056acd8dc4944f28645de407184ee09c4038800f0916448c5134bff8e221a2a5f2c5031c5e1a4a0acc7af130e30ac0ac8d2297c703545ff8b4a943301f45698a190636)) (q (ReplayFast.packedGroup 6 0xc8c0b591b1039a561c6ac8def175a2b3c7738ad082d70de484891eb06d6021c78a80fb0f4e05ac2bf8d1b106d0a365e38037070a10a45478c131b0e0de404580010fce178c7b780c306460a3461391b106d603748f5816b0f4e3e6c043869d12410a367b7825712aa2e145e381cd2b0e35646f78bad146a2b3a0b5d09123d60dac61d40c385fa0c3c848819323d500de04587bb0002299421487ef0fda3074061803715a9030e0d8807d15a60c7404589d10f5e348c7cf898713120dbc732882d07760adc049ca1f17221f2a01bc1b100fa2b4c18e87c90f5e261c4c48c2b1cca20b41dd83b7056e0fa414688a5118224041b9805502b618a492884f6800301f4569803715aa0c942148a8f00025274250865102d629ec18d808b13a2323c6cf87af12562afc4bf897d130e26245e58bf3178e3994416838523fa40244a18a53176500de1928429151e0004a4e806900fa2b4c0b58a7b06360de439b8b0101260bf463b8ab103da00dc05e87691a221aac7b68692800305ac1928429151e00041bc8847018500060b5807d15a62b343d5897d178e25fc5f98c31064a03fc2148a8f01162b54000852b01b6100493189ef20de2b420b5c32501fe022c03e8ad30c3e07cc566816b15aa28643d7897f130a25f45f98b51178e326c3dd80010a56117c20087ef070a2f2c7668511157d00060008ad482d7187c0f98acd064a10a4547837905fa211c05e8ab10e4a25fc5e7853702d60fb44cf8aa08c3f0c942148a8f0c3e26546118a2715aa198e1bc8a088c3f187c17d400180021f3a30fc429151e0d8c1bc87cf15a910a604587e700fa2b4c214831b063a29ec5328725130a25f45a88bc71ee6178c7b780f319b21a346ac857f267607e430f8bad08222b3c6128ad08c3f2b343f3898512fa2d445e38f730bc63dbc0798cd91ab215fc99d81f90822317c56744f5a286375c5af442980fa2b4c2148ad501160e2c19b87e713a2187c55887af12fe25f44c3898912562f3c4578bc71cca20b46d08f730e7a3dbc33184f514ca0c9466c8669035e20e40338069094226cc1d883b506c60d9417e865b1a6a283c93a8ad087630e2c4f983b110e61a2c143908890730c948a18dd71b8d19a61db83bb0c520d8c1b2836707d20bf432d80bd095214da27ac73d071627440d88d8d077618a41b2836705b60fa4278865b09ea1cb455086c10f29198e03e8ad30116187c3d7897d178e3dcc6d08989105a261c732892b12fe2ac41c589d1159a198c0d88d8d07760d941b383e90cb60fbc5c888388cc72b3404587e700fa2b4c3d7897d178e3dcc7b785e3071636842148ad514ca03cc66c8663064a19a45678879842627bc6ac8bf9019919a619287e71ede3364079873d0cfa47cc7b68edf15a20744752466399b207e4079807d15a61a3499d8d59159e320473c461f88522b5403e8ad301160e2c3f3852b0f5e25f44c3898912562f1c732882d1b423dcc62a8c1d1ede198c56684010fce25f45e38f731ede178c6d08989105a261c732838b13a206c46c683bb0c520d941b382b707d220f432d861f07824272331c07d15a627445df897127162a8453281b10f660eec30f82b7107910a603e8c8715a5022e2148ad5144e25fc5f98c0501162b342148ad515ae289c4bf8bf300fa2b4c547839b0cc6299433487cf1bda0d8c2f1913118ae4c2c694909108d2379475f4669951e198c5328ad70736022c566842915aa289c4bf8bf300fa2b4c1b587a7037a11a43e78ded06c6178c92f8eec8cc72b5c2148ad5144e25fc5f9882b013514b60de86690cc514863d28bbf080a28ba239c6430c7a34d4ab78325100910be5e5829f01e618442be43058a4253aa049c3790602035c69a8bfd168619e2045c09300fa2b4c0458a651af2261c732897f17e6194456b8ad5180a38446898a8f0bc64362049c07d15a6022c5328d79131220b40d8831d15ae024c1b183b7070a0c142f18b5c81272b5c296809315ae01f4569880b165a4b7c516871d283e2b440ec8d6e81370c941cd8dd718ae3e6c187408b811601f4569809b105e2b54214c47315ad026e56b8429085e026a214c70509421c4456a91431659026e56b80931562022c03e8ad30f5625fc4c4882d0852026c349850b0f4222bc4e88835076e392463d8349151e0e6c5e54835870a2f2a04dc429012601f45698ab10f562624416897d193626145a8897f179e022c04d8ad69053293c749409b80fa2b4c7be89d101360c945678829157e33645e581f9070a0a7c9d183b7076a392426281a9035e0adc335482981362b3c03e8ad31efa27445d287fd10520e14187830d01c207e47fe93a30bc63ba2414c3b51c9245dc32d8821237e0adc9d147fd835231d41db4473977a2d62214c09300fa2b4c55887ab130e39944be898516a225fc5e780ff15ae274418b8a1906362b5453d809b159e18b42398f7d0a5e14c445d83ed26fa02941bc8a8f0852214448080c7035e1e12239c5030d26336407981f904124dfc582857e88532c747238428811701f4569809315622b5c1b1808b063629ec04d8a0927ea2b3c0ec81e5017a18b43d58db1019a25fc5508be5240510a61f38a368117024c558807d15a61ebc4bf8bcf1862000456a836301fe2b5c4e88429011612847be83ef0f3a142c29b80c710a2243c0dd847315423474296c7051659) (q (ReplayFast.packedGroup 6 0x2ad453081a706d206c4a368e3b0bd217721d6c327048608741a9c011003623d4195c357007603d460289991cca29840d880570c45090e1338011082a0874455803b065651b419394c9075a05dc06f81cb04850cae20a83531b5e0caa20ad26506a722ac193835319c6093a1a9c03b01ea006c40685dd00ae421c01d8f7301e90cae45585dd007603d410e841500023f6c122c01b000222ac2ee803b01ea015c7ec89a9105a269c73289a3193e0fec28680611cd643a452f421d80760ccc195835319aa38b42c880db043a41a4404843f009a091457e830301aa5024591443f81b616441998e2d19aa00ec235915105fe49fc2a94353866633141958011007603d401780011156006c1ab8ab5153a30144ca8c9f00c22abc85e86cd034d0cae2ee88ab163e00042f48011007603d4878801a84a31b947ee86e282ef27bc5b4922881bf2e2c0bb80de849f004400d824f0d7e09441ab884915690946008801b034e373c12741a786ae155401d80f514ee2a7460289951332266c43488131cca20b476b8a610632010492e81a71005093e008801b06ae013401d80f5049e29dc54e8c05132a21a45b783270c3e298407087c4849f004400d804d0f52160c45e824f14fe29a4128880f0e49094618c803b238e03d2127c011009a22f401d832717da20342ee824f119e26844a89505082a00042ee803b1fb603d2127c51700360eb411bc0ab1b39089e20d86c682af073436d413781ba06f4300407d8a96285426084b30df500ee03e803b0a3204dc6a48f0f044d04de193807d0de208dc01d807d0a321e9c0ab8bef17da54b4909929d026e0f5c3478d731f9104de03e803b026e51e497a839729f1055e03e803b0a321e9c11b81570c8618f43208edf049e5284128854310c5094601d807d0a321e9c3218641028a28ac2a841578076004400d805700fa14643d3802f0bba055c3248647028a09441c290731a250946a8f93e482af08dc01d807d0a321e9c09b8edf04a20e1418681d30c9e055c83d42518076004400d802f0bba55b44c78d12846f00ec03e823729324a7211bc43f070a01f4979832b00761b345f7802f0bba04dca498d5f00960944666956d127a14643d38db303a6004400d8237098a18ac2d0852b22a605141a98641015628240ec845b0cb22b0456c8cb315b5116e73b8aa3154e3abc4b7865c84a30c2c04e825129c910fe6ef832b007601f428c87a7026e53a440e830f27ca05141eb9479163e027219ad3e51f3601940b18f6280770cd401d432d83a21bd4777403b8076014a0d2c8710cb503be28b8d49298100ee07785dd1156000403e803b02ae17a42ee80ab1b3a268449887eb1c2e159c2ee8d31131e26645e38e651dce116a01dc0ef00fa0c9c378803b065a1c7c9108730807701f46a488ab0f4a193470083ad034a1f7c30a843f244212e401d94930eae122c27d84ee8973301c1ecc35301750cb603e8b330f4e3f046be92d3183e301a077c07d01de18fc59981ed1b7103be03e8e8300fa1afc42485dd000217a403e86bf1abe22ac1938e4d01aa48a40708b69013a0bf41bb922118e610142a884b901de1fac3f7873d070a1e547ea82c527c903be4d189a7193e39948ec83fa80fb22ac07793410d2615a4493807d064e19bc30f907b202a2f4a077c8ab065a4d043498569124e01f491480ef2ade192c3d383d9079e1d5c4e592730df607dc38f921c8ad31a4c03e832711561edc2c5861f0ad252ba3dbc07d11560c9c34990cd18fa30e476b86bf0f061de430f80c317a51a4e349833587361edc19a469380fa00449a086930bba006c1ab80011d3217741ab8ab716160d5c76b8a610362188c4978bc71156119455a4693a68201f4008801b06ae17744f18693156e000419388ab156a1dd42328e312a12268c5598363193e1afc7268079299e19bc91494a1198a41ea493c5290c311b1e49391e0849b3d1c55a407d802222ac00d8357268201f455989c900020cac19a8ab50bba3a6412691970f9e1c9c1b8868b0d8a268c4d38c9f1cca188c0d88a611972331434994ce8d8b17f40c7424d932a263c4cc8c9f178e39943f78623070a06c41878a6101c2479c4e9407d80360d5c9a0800106561ea44e887cf132a327c03e8725073609341878e57155d01f600d835726823a643f3801b06ae2744363832b2a1238ec362873d03621dd4530863f21621c6c662807c93a30d8c72c494383520e3c1db492187be130a47ec0f5152d23060de85108e4b1774579469d88fe11ec5db467188fe16aa273c7010dfa139c6df42ad85d20ab2334d5872261187e1888da7245114462a88a57080a19c441844299ed23b3c38d8c3f0df601c41ad44018d16490a1f4c71b19210dce2c08b3c86d715d4985428d8bc64c2a0b5c71b0c7e1bf474886fb1e6e4e5a061c64d1705022e10081c3000a34e203ed43b0df500de3d38b370c92191c49680f9266e0c52000c07d15a60004532831d171e000453281b100fa2b4c18e808b13a22f1c01b838d01862b543d7897f130e26245f98e65105a024e19880930c45030e0458bc7006e0e140008429151e304c14687eb0e7a05ac04e838508522a3c6098d8706f20004061831506463bbc166821706e6424468d836b0f4d0dce60991b108d2561c13e863d00e22ce20b5c037070a10a45478c131b0e0de404580010186) (ReplayFast.packedGroup 6 0x2b1c2868c9d0b4902d647286ab0169075624a84e31389074e38d8b28823b00443aa802f0002352c4058af1023a201c9858fcd152e2ae41b487cf0a0e2654486852f07be08842d7411d9a961fec5e540fd8e36033a06cc02f0002178c2ba8f75159100ce07e839b005e00cc04280d9062a3ea4166821506b20d84525816302910366019808901fa0e6c0178c1f059a0b44697930b062e178c08e80f301b2345ca7f40d9802203f4019802f01120e6c60f811d05a24c2c07985e315e2545406c8a6c823b00cc01780890736307c168833880670e6c139835b06c600cc017811d04f607543d38257065a03f413e81d30e7a4c2c2ba94a284fb00bc1cd8033023a0cb4697827b03aa1e9c0708001064a473c9858761001e03ec29489b507661eaa139c02f073600cc08e827b039a3e6c03381611ea908be0558f2883a700445788aeb16da2b7208ed3e504e62a7a019c327006502e656f82f115cd00ce1cd8315005e00cc05c81d1023a0d840cb930b0eee4a4a05cc01101fa00cc382839b061e0c5c18a802f00021f9c9f282171e1a049c05c875b17f60d643d3930b0f061e241b185e326ce15d430b832505ea48840249287137a1f442d885a7124a228c48689990f9a224a019c39b062a00cc3d381d3042e1a44323869b125a4c2c95284df27321e52019c01107360c3c18b831503f203f401780b9042e2c340e88eef023a0d841b1819726161cf40198aeb15ca25346824033961a1eb44bf898517e62d44342803315cd02e61cd802f1d964f9405c829704fa0d640b1822e852f0e6c765802f00ca08be0a48765052d03f607e839b062a08bc7779131059a3c3413e806900ca0a641cd8315066608e41e387a50c82340c00787612616137c3ca422f873603f418a822f03a20b341aa93e485ab53c4985422f87360d840b180fd062a00bc6398327066a08bc199857500323b2c0e5811d239a19ec0438c350afe15e422c843c845f004411780fd06c60e6c187831505aa4c2c2f1832517ee1a7c536433587360c5419a833305aa0ce6808930a866b0e6c1b08315005e190c0e5811d032e103a199c2170eb62394355930b09d24d9c952432787360c8c18740fd873600bc07e86f506b103f607e839b005e09cc168930b202203e42b88ebc84e74f9413e80651f3503f61cd802f04f609cc07e427ba74a047211acc572122379207ec0fd261608d407d8761001d08d611780fd261600bc1cd832d1a5e0c5c0dd80e1046a1ebc4bf8bf30f9e0d8c62b87610326003a11ac011005e00044f08aeb158e32742868f75122e327c4588d9d0b4e169438786dd11763b14056869c81fb00bc1cd832d1a5e066c2ba80fc845f0e6c017822f04f64c2c11a811d04e607442ba83151a5e03f619280fc846b0e6c19383151fa20e6c193831504f64c2c1178aed005e049c11a82cd06b2058c0a480b901620e6c18a821515ce02240fc85e320220ccc208843d2a4a279c4a588b106550cce008839b061e0c5c57887b512fe22c41958be929fd0cae017800122162aea11ac39b064e09ec985822f001e13a426f832b06b2058c4728c7304690cae13d930b045e003c26f84e907360c9c78688e504690c9e1cd802f066a00bc1cd8089183e0b34697827b26160c948e787a70c8203e4808427b845e0e6c13d83270656467c9f2432b805e3e6c03281631d7e44c2193c39b062a1d84620427b845e0e6c017827b023b0d6408e836084f708bc1688d44845f0e6c0178087010a08bc0cd8193183e4c2c13d8d2b02ae07543bb87790ce908be1cd8315045e4c2c9b38197204108be008839b061e0c5c18a81f915e22bb439e822f125a3b2c573894927e508be3ad808700321d9413d839b061e0c5404282170eee4734194822f034e19ec1e58f6a85e3004439e8af1061e0c5418b8f4284cf1bf403886fa846b0c3c18a8217047208d43ca424f819602ea122d22118ae44c41be816104ee0bf410b83251e81083e32595c7041d090e67b819d03321724aa880ba843b33dc8208c01174e192c0a241b584ee0e5ca4641a780222bc4537802f1e4e37b20bbc75b144104de2978531018a293a08ac0ad08fe11ec17840f58022278454b8aeb025a04a434e40798a2e153c18083d1039e03e202bc37504d20d7a029d077097a32946069387244249fa01dc5170f4e00ec05d8145027e003c1cb8315042a186c8c085788077074c9698314804f0de439c401b942e16a2008c03b01ea22ac02983330022331400d805706ae009c55a8a9d180a00044ca8c9f00c22abc65c824e80af014c19987f080a7014c03c88ab007603d4008946d1bd6006c2ee802706ae3a64878405380f208740d3803b01ea04542ee8053002206d400d85971d0602ac746405380ae014a08ad46d00f1037e017800080f3069c008801b00f2532405588ab043a00bc000824f06560c9c0bb80df039635d41b187d3132a250432f898f115a2fc4498803b05fe03741c182850376015c07a83fb0c4628e4310850d1df6535425485a50b4e0f0c50b40799156069c10e80110036093c2ee83270076015ca5289a1134638344d4882d2a0a090c07a8fd90e7e09140138ff3067207e42ff8b8b22523d9c09b8115013a34dc03c8b1924fe502424e85c484871afc19c93da843b099c1938352834f00ec07a88ab0486009c000821d075a004400d83570656)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e2069c011150629b418c80d285b348d43d5908113123c7446a42c5900e0a7ca0883850afa0c446d183171e2e034c68887ab017a2624180882d06c62fdc78e83b6819700443698575100e3564a1c8083001e13bc24a80f8806b002c3aa8035003a0dac008800b0eaa00d4061864504ce146c23c81d518ae0d8c0658af104e625dc3e740cb8016146c23c81d5005e00040658ac91e4e1eac28688c8834b069409740cb80161d5401a80c30c8a099c4c68c56806b002c28d84790eaa191437e81d5005e000406589b3059a0744034912f026608843d5897f17e6283401a80fd1e4d08860088af1152e09cc4bb8c04826715d46ac91d1100d032e008800b0a3619140ea8071005e000465389f907a6138c21d80cb15e22b7454b8aa9180a26544868e09126a2ae2065c0cb0f5625fc5f98935180a518c5458a891b46476a065c02f00022b7c55587ab12fe2f3c49a8698801700bc39082210196002c3c186eb191a26cc5b840cb84421c140ea802f019604cc13e82c505ab3c9ca7f42cfa186270a162ce6304fb00445788a9714da327413dc3690d3d04ce008802f000201c40ea87050442032c78880ff026627845788add152e2b945638c9d0f960da4316850d1b3a38ec4ca898f113e391c48b81a905de3c047ba824581ce107c0b4c81f10c104ce731814f15322b7c5648f2715ce1eac8d0850d0c5a25f44c38a4722fe326c73281d905de47648618cf908ce03844e1832501ae2a1477881690605032e065813304421c8438f8f110eaa03cc6a5802f17960c9406b8cd90ff626cc381912f0afe3be46ac41338022032c788814f03aa01c40178001026609144f28af115be2b9c78e8a6f063a35e44bf898713122f3c732882d132224d434c8ded0c520f042f38400848b0044017800100e21c14110813301963c440a787cb132a26644cd890d1846399441687ab13c22b7454b8ae514da0da40d883b9126a2ae431186290a0e1a547348f7d0bce1e14200890105ba2082099c755070a201c3098611128e032c3d340f78a9a15442c0919a8197032c6a540d380222bc454b933314d9032e00887551e221e94326864b01ee1bb43c382450c2213bc21680f90cce15e406580bb02c605942a88dd70b3d032e00880d30196167a07bc0f70266034405d4245801e1e24377864b0c9a1e943908f1100e21d541d080f9291a0b6493080d10602058c05d42219e221d5413e8f110442193432586ef027237c2110c22104f61c140ea802f00020b3c73181d50e0a09ec3aa930b0f723cb41628e5f0f0e1e0c38f8f1100e22b7c57391a12a9a0f7c1228471008e069a167ce63058d0b161cd80eb09d20c54187800f042e0c5c1948f15034e0d8c79442218e3e1d546c882c5059e2d1c9528807032e0882167c755058a0b52163cac9127e00b2162c7550f06397a13dc7551e2209ec008802f0002143413e8ac684f73c443aa827d04f50a5e2ba87fb1ded09f6985837d058e15d213dc01103aa2bc4382802f00021f2c4c788ad0e3e32742d381270443488462b41d58e3a202c1ce875518c61f847c39143100212cc8dd41d380a64e2a0dbc4010c410476388851c816b22c42d38bf316421f3c19f88ba80fb0afc3a74071823a0e6c008811d016a074c3aa871b018618fc37d807100fa06dc85886790d821b0c026835b05e648841bb82f9096606342148594836f04743aa871b0c7e1bec017916709ca4c2a05ac7550e36047406180b501aa2eb205ac7550c7e1c6c37d811d073a074c061807104ee00bc2ec80b5100e0e7c1a8800f036e2eb424a848b016605cc60a40b5805e1f9c03e87d1016a18fc3aa871b0df611e400085e30b4a3324492411d8c7e1d5438d86fb03a600bc08e86c10cea219c858411d8eaa18fc38d86fb00fa3cdc05a847903a64e5c405811d005e00043d5897f17e622c42d2850d22f5047601780011e4e1eac4bf8bf301fb30147bd407d816a18fc3aa871b0df611e40e9802f0cc2202c07e811d03aa022404282cf22ce251c40385e3006a161403e4035805e00043d5897f179e2fcc45880350b4a141c6028aba83ab1d5438d81d30c7e1bec08e802f0aea201c0ea9167044107563aa88070e36074c31f86fb023a09f42718be92876088208ecb4d018609dc0078d590aea075207ec75501fa201c1cd875501fa201ca3e871b0c7e1bec0e988e70cea19e43608935287503f638d87550c7e198440580b503a6178c2ba82770f5625fc5f98ded03c102d631f8755016a03f43098611128e1e9a07ec0110eaa02d407e871b0c7e198437d811d04f61e5436086ab120a201c49a943b0b3e08842bb839f08a2251a13dc63f03a60b1414c83e905d5047601784af09b61e2c14b40b58c7e1d5438d86fb005e02d425784db1e6e126c36083cc816b00444f0863f0eaa1c6c37d84790ca200bc36a827b15e209cc05a892511463a444868999064e2ae207ec01113c218fc3aa871b0df611e40e98651005e1b5408e80fd157209f4178827b15e209cc49288a3121a2664193ca7527290bc63aa871b0c7e1bec08e86c1005e0bc213ec6c1005e09f4178c4af09b60a5e1e6849a84fb16243ca82c505320bac023847508ee10b48b3411d8c7e1d5438d86fb023a02d60088aa908f200bc0008ac7193a143405a8ae51a2a3fc4139427b83a61c6c3aa880b272d09ce008802f0002) (ReplayFast.packedGroup 6 0x1a2c5d982031066240c328865507be16bc0218b1b124616242378a830f3603341238f2280a300445788ab900161c944f086d5158e3274282826f21e223f40288001014e0dbc03880670942124432d852315ca328405a89a31342282c4868bf314ea372a05ac7bb123a2082053c5050f9e38ec4ca898f036206a44868c9f178e3064298855d20be022648e820a80e300444f0836f201a0e143f78b631346269c4868e651b96119c310844709921002028c50500161c9436a88250f761fbc0288a07131e24bc5d440518022002c39290f111fa20943f78385231e1cf4837850513c21b142b0885315ba1ef431f871b0f9e00d613391a88017004436a87e7005e00043aa807103aa002c01a8089014e1f4405a818313c22bc456e8ae5158e327455c80511bf609bc0ee83df0186372a0c1c7e70fa200bc00081b503062b245738abb04f6069c3d586cf008e25720dac025139248cc4e6418383063de45578c1b036a2aca0c1c1831f06179c8ed87ab17ee3a4c4bf898706e20dbc1f78a551cca06de20087b2830737b452a893112fe188c31087af075e1f3c4ca898f0f7a24344568851272a169447b846707863f7a028c0110fce1f44017800113c22bc456e8ae5158e327455c81dd04de37ec55486cf01864e541f38183126624c464f8bf3116217dc393805104e5060e00889e10c4238442788a6d14aa011c48b8f8108e1030e4848bcf121a326c49889950bee18843938400816b00443f387d1005e000436a818313c22bc456e8ae5158e327405a8ab915060774316826f1bf6086c32d87bf1b3221c447b885511fa030c04f81fb12122f3c5c28c9b12622e940db41fb80222ae464e8b15272a031c1f38e11216e25aa0c1c02f00021f9c3d5897f130a25f44c38c31179e22c46018b5119363994649818315be2b247938ae715760cac5428e69005a17dc35d8fc720a20c6c20f89d683071eac4bf8c311926261c7328bf3179e1b540fd818315862ad42f2825483f70c9c559418397ee0dbc1b883630f5625fc6188c9317e630143e588b1179e1f44388862d0cb645fc43880cb08f21bec37f864d0c96561c18080bd019a27f40fd40cb8b4a16ac0c18efe814f352405340b58022192c37d849508f2006457882730442228c1338b471332460a053c02f000201c40ea80350112032c0058755014e02d413b845f194a0d8c5fb827baa9a0b1a13bc02f00021d540ea80710016022401a80cb014e02d429581fb85aa07ec4e68ac117ea298c3d5831d036237b45fb8985130e0f042f585e706e20dbc5a88c2b1cca1efc32d862910aa208420080c908960afa0fdc50d0bca37b44dc8a670c5a06d63d581dd12fe14746ce40b580222bc45638c9d016a29b413e81b1018638ec03f8323267d02d6008845f194a2aa41b18efd00c1029e008802f0002032c29580a715e22b745638c9d15060044286862d13c206d404f80fd0186245c05a8a96836b14340ee821b04de196c43881b5083e00b448b8c9f17e622c44998c050b4e4fe409741b58f7e237c28689c3103607ec57f83f1036a2ee474a85f684df0dc44a941dd8e223674699893120e106d64e187bf0802237c31083f108da24ca07ecf750a1a02a482887a31146169a03ec41f00fa4f72053c7ab12fe30c464989871cca25f464d898516a2300c458802f0002032c07e8adf15923c9c54286230c5a14340168ba523b24fe4310831b035e16942d3841f014e128c4eb40fd805e00045fb8363108e03f4061807f0cd20c0207ec7ab12fe2fcc07e81e08197004457289d915ce2b64561850d0bca37b453480cb14fe0c6c3d58d9f17ee25fc4be87130e220dc44588c9b0cb614742d390511425032e0088ae5131a3292044c1b50196022401a81d500e2077212cc1b10f090776017800103ba074412c8915152109661918cd117e6296c602862d0d2e2a2a0e8c9e515322b7c5738abb0c5a141c8ed8e930f5645fc55583e707de261c17782ed133e399441f8f1d12021e120dac0890eaa4c2c0da85748197004401781d515e201c456e8089006a00040658a97180a265448681d11552382455c81dd8a2e186401783231a9203e470080bb061e0bf40ca938283a3004457881d10a2e160430c840d0f0249f41918f1f05f907460088445152e30144cc8e65132a24344c78ae50c5a278455c8507133e29b47348f7d0a5e46b40d88e1107ce031406087850c52179c4808401104220fc12c82ed03ba07fc42640cb8eaa0a3400887550016109c0ea8af1261600bc0008575052e09dc8d183630dfe049c3e7847912ee16a2044c011001607540388755005e00040658089010a1bcc0e888070bc609bc13b83590dfa1bfc1b1864b08f2126c8d18069024e02c40fb82ff062e16a449288a3184626643d687cf15e109be00881d10eaa075440385e3179607845788a9704f629b20f0cded246a29bc8408a5c83a30e84065c7550aea201c065829f002200d400580710eaa10b427184dd0da61bfc3ca82991bb1032e3aa85752616032c2ba8755100e075414f81e103a215fa0f0c00b0eaa1e946ac8d7d0df609bc26d8dd883a30e1407080f3060e034c0e882d917ee2a620e8d2350f5a25fc5f981e1130e30ac1b182fd036253b2065c0110eaa15d440387ff006a002c0ea80710f161b4c065864d01861bf447381d1053e504416280f3060e)) (q (ReplayFast.packedGroup 6 0x314c62884e909be23943b7870501be0b640558adf0f2e05dc21f8aab05d6059c3d582a312fe211c5e7869881b3002c019870501be036414f87f9032204cc17b829705b202ac56f88c7082a2bb454c89e502322b24555870b0e123a1416382070f5614342f2841305de0bb44bf883f116242ac32d4297864a0e8c3fc83a1053e037c6f782e51e324b3c294848f06160a5c059843511c90bde3fc819102660a7c382816711ca137417286ab298e3762099c3a1053e10e444281330d5106463fc87fb053e1e9431e80eb02ce10e433b41678156069a075c6490c8e0c94ab78ccd02cd036600580df268a05cc075863d05b202ac74287ad0eb62b244be8987100e179464d8e6520220364070830f064a114a0b9c84f224a201c83686d1001d03ae9a2800b00661c1406f85c703f20854109875b100e178c0758fef05b202ac56f8aed15322b244f281190e16143474287ad12fe25f4458817322fe42ac7238e8105de20a455d41738bc653fa075c5e3268a07642e484630d4253c420880eb001e0c3c0cb8191062e0bdc17987a701aa0f542d7835d087605cc0558e410831118e35586b50156118a2e4d345064a37a420a94f10d560b640558e8515be2bb45428aab058e4ee42248b9288c7118c53745c78f4e528c7ae435d9592090c6588aba869710c46ca8f94850f0f9c7348c4a8347202c1ae8b5882fb0e24095834b06920ed41db828704c21e8417781a302fa1a742d645c58c6a46fc9ce45c38c6a1d045dd405b92fe016c4be45b58aea03ec07c85770866003a0b3c63d110d020635a89c706220c3495585b5033218f43238c6f001e49c417e839702ce0204399940881030c8c66d808102ce49ec035873b07020242169ccd905a62f2a2e0c3231e55032e3d080ca8a871aac2a145b780d218da04dcb950135047e405811e8b6b0c1c5b344738c8211ca2d0c5a10bbd16ce2d0861a8b6316842ed40178b42005a00ac5a1002905262d081488b5f16842ec45298b4214a224fc5a1093d126e2d0849a829716840a5459f8b421852000c5c7000116762e18000828b0514000413b827600022ccc5cb0001165e2e780008b2b174c00045918b66000209ec13d0001050e0a180008b1b16dc000458b8b6a00022c1c5cd0001123624680008afb174400045718c16000224bc497000115a6303800089131224000449989320002248c4910001147e67b80008a33147c00040318a320002010c0210061159e16f8b0e8ac300145a7427b84f6090a163c2c70485150e38d8a248a4b141c2c6451b90162be2231c463048514463838d0a81db356407641b5836a09da1e3c6c3078d026e5df8510805f00bc04d44a98952238227dc507136113d618f8ce484831b0412044ef864a3db2271c891174113060128a4e8047008c51f44b980d2555a245c7ab040511d63d5824288df1eac392446d864a13d2235c55512e1116e32585fa88971af46b443f78c7e0fda223c64726c1110628b8c60887f1d747d044298c7a353a213c32312f510563ae8c96881f1af44bc440d86464a12108c6cf0421102e28b89e687d3175488e414d829a03520ebc64303ad0f4e775827685cb18f417243d1a5de09521d9cbc104ed0ebe1e58dd4875b03847ba439f8b8200021cec5c500010df62e4800084a71eac20d897d193643b483087490e96094a1bac57f09ba337c21e432981e60ca4188436b8c920854323835286af190432180f886ab06c418e862723de0ef21a9c0f90629093e06e80f681db03b41274011802241720a3c011028d0ce60088c9c866b00446e0433380223382196c01119d10cae0088b10864f0044856430380223492178c0110b5d0b76008840a85b30044a8a42d5802256da162c0111ff10aee008955a853300449e0429780224c3a04cc01101310a360089058850700442ca427d80222a0a13bc01113c1099e008859884ab0044575424780222042121c01115e108760088aa8841f00442ce420380222b1a0fdc0110b3d07560088ab88307004453640c380222b9204ac01115b901c600886d280a3191441b403580220144578800b0e4a204401a85e30bd2000428f80710e7a1d5c69281430b92170c24886f71c7e3e92038c011001620445788ab900a200d439285e90002147c2fa85f30bc627840388995131e266c48688b9105a030c54b8d2507160da40c18127180217242e18095092238fc0dd806b029e075441e82af0e960adc0078ae5076a0c5c07d8cc283ab21cc49b8131014614c20c1c011152e147c1a4834b0f420bbc17682bb0a5e2eb458883e715b9025628f85c90a4a170c2488e3f00d6034407c80948187147c3568c4d1c7e060c2e48491201a48840614183827a083c0a240c3980222042928243001d01c6008800b0e4a17a400085e300a22bc44f08c050f9e23f41b786ad189a0a0c71f8add232e287c157821d001e2cd40a18441048500d60088ab900161c9487888fd00e21fac3f7906f0e7a0e146ac8035016a060c25080c306c6386c5e58bad0002491c28381dc81870044061418380221fbc1c2826f13c2196c1b780c39c7606c45e58a6c806b0044627900915ca24c43228bf30f961f3c382803480e3004455c800b0e4a43c447e826f13c21b544d189a1134e20944a0890d111e2fcc73280010f961f3c70886230c421c141b78a6d03420ebc27884ab189a) (ReplayFast.packedGroup 6 0x1312231c2550e121c2c328817100360efc19b862f08c6144c28a8533a68a4cec35b820d1a6e03ec521950d088e03e228ac72507160cdc28a81831c22305c49745298ae215a4007423b8a0e08ec70842158426356410a830b1d6e0cb228ac32517960b4c66c80f31d6e21e2289c725040614147bf44e98d6a0d2a231c25502e21c9400d801101861c9477389a3134e327c73284e8877f095423183298e4a0044176833705de1e8412a862f04ee368419489a3134e243464f8e0d1cca144c2f183390bea17cc28c87a7077e06747e58bcb0afe162469b8836877f060c5e680c30ca209dc32d84c1108220fc29995a1077e02f413e8f450c9d144e3928011018613a626e8725064a06745e144e584ee080c5b18fc7083e2eda0cec0e101e60672231c2ed05de14ac392862f04ee0ca423189a3134e327c73284c509ba0c9407587a70a32147c101821328e23ff226ece11030513162f18339091f146421fc7a7276e191c21f446387163dcc6d087bb183a178c19c8747065614641df87a7276e10fe07580f906590ca63d085e91fb604344d0419da05e080a0cdc1970295006e32882d903aa05c4382801b0062160c3f283290246066c2a883a1073e00040cb948883371c9447e838b04aa030c8f989a9105a00441b180310872104c2a5819b0b3a178c272819d0b0a15b40c18d8d062e2f0a0cec5e30e4a0e2c12a80c323e626a4416820320220a643b9821d0b1e060c0d88d8d0772310c18c82db09e209f43678794833705b4a108e35032a48f2091c72511fa0e2c2c187e500620f540b684390826152c0cd859d284238d40ca843f0afe10dc091419b89ca066c3af8617001e15ac68d90a483371c9447e838b0ae2066c0ce843f840631544d4882d01b60d8c0c18d8d062e0c3a21cc39f296e0002209cfe9133a54642ce43d58e4a160c3f28363006215441d0800102c638d4018833511fa0e2c3f789a90f4e20b499d80eb08520e8e0c183171b190e8625888308653160c63b429984aa030c008860f27cd01d63d380370c920dac3238569028a34aa00dc65105b205c439285e900360a6403a838d0fe6269c73288fd03aa38440d281828567549c101924d03f20ca20d2c379108d01d614c865105b2075400d81710e4a095438587090c5e0acc12a85e90fd62684458847d00ea23f413b85a50b520e8428a81af03490e8612a847d0bd21fac98389a109e622c44ab821d0b4a16a4374850d024e095c10183e925960d7a159c29905650bde0d781a90cd50ace0b887250bd209543858277188a2d5a14cc17104aa1c2c14c86d90e4a1d1c3a285e904ee16a4458893116ad0a6612a81710e4a1d1c3a2865105b2006c47e870b024e0a641c28c1285331c942f482770fde269c7328b56803705c4392829902e21c941c583370bd2095438587090c5e09dc45788b10566006c36f82f70741006e0b887250bd209dc12a87090e160acc4ab88b10c5e006a159c8b10bd20aca1d0c5a701ea3a6a17bc7a10b460d3a00dc6e90b4a0984289801a85671d143a386d90b5204ac094866a853326847ed41718ca2095416c81710346080a07ac8fd05da03d20b8c0df0a1a202c38587090c5e155419c82770e0a4e043f081d506f223f40868917126225fc3108fc702e2036414c41719bf617dc200410d91620bdc23f85a4807f02ac586870501be1f9c01f89cd158a2b2456087090e164e045ac8b2d0fa22abc2f183790f563a4c1d18a8c807f02ac38280df0a1a00fc56f938116b2202c5938b2d0bca395455981711bda1f541ae8a66807f02ac586810d056600fc576803307422aec06f80ab0bca00cc54c8aed0e161c244f2850d0f5648cc1d1c97f07ce0bda1d0c0df108e3a0406d82a703b249f413d93b90b1e3eca01fc0df0a1a4e045ac880b0bc600fc1d089c9156e2a2c38587ab22fe25fc17682ef11621694855869c87431c145938b2d16b205c43ea880b0bc6395406f850d06bb0b1c3d542f7916222ec88582ed142d0b1e192897f12fa2f3c64d8dad0aba02f40708c850622046c118829c8567037c2868ae713b22b8c9c0880b0e121c2c2f28ab5007e45fc3d5923315260bb44bf83e7142e3e22086c0ab0e0a1eac4be8c9b058e0c5c06f91d9005a0acc070841114d229bc18780612702202c5969235053e297c1338009228613e408642c78f56261c732897d1936037c1598a6914de29ac03085f727021c2438585e514c249dc97f42b39cc2037a14bc0c109810a1e062840083c30c8c3f28a0905fa3ffc0f281ef1ab23aec3c641d18fb64df205cc0d90016068c055803305b22b7c57689e515322b9c385870903a214ac0f0857501723f343b0941114de201c555831d070a3c743da9165130a261c4c4836702262d44615882d0f86229c1dd8857019201041718743056649320f0c00b03460b6401983a103c107460d1800b0066074414f80b903c32f2c3b1932f22fa07820e8c0df03462aec2838ae715be002c0198a9913ca2bb458684c508ea26144be898722fe07447498b511c8e39941778a85273e0a1a05cc575053e003c40380fb01710646216857e826717940c840d98e0a0364099829f0742047a0c8c62f0a1a1eac4bf897d22fe22c464d8e4705de42ac86a869d0035059e14f876f109e1aca08fc11f1016146c62e82ea8267320c06cc00b01b22fec7b2829f0ede))) (q (q (ReplayFast.packedGroup 6 0x171a0dfc0f50e4a1e8400a809504aa09dc38281bf0e1e1c3436185a903aa0b940f980c30cf60f7c2e3c52f12122f3c4868bc71262265480485af944647ca2d4c0151d060252296c1f3192214b433d41bf802a02543828243037e07cc5ca8bbf14122d0499691428ab70d5c9d044c98b2a15b216cc145017506fe0ea8015048603d439287a1012a1c1417281f30022198c47e81bf1b410b0e013837905fa0bec848853881eb132406f80f50bce17ac16c80890f42095416187c90066034c47e82ef05da30141c383430656263c23f88ad0b55132616c8089002a0254741817f812a07cc19189ac81eb0b6407a8089002a025412a80d901863a0c06f870504fa05fc1dfc5170b02100c8698b0714222efc47580690b4105fe06f81830f4209dc10e8041063206c43118933126224ec4348e0d116220b408887c5273e169c2d28d9302a605fa07ac0df0112060c0d887a1002a02540ea823b1c2202f4498893b116220b470f910b0b4a09f409383191b2603d4019839b18250b6606f808903061e8400a809504060ce416c81d504ce08ec70880bd1266243464f8e1f01b2372c2ad804901860f7c208841b1892087216cc18306722f24110c1b1048638ec1b482d88113005404a825504ee02240ea83bf01be302c19c84c5048600cc38788fd04420bbc176836912a61a721dfc015012a02240ea84c9077e145c2bac58501e64e843d344c98112075400a80950e0a033a1dfc08903aa005404a83bf098b2c0441c43bf840603fc04481d50e4a0a343d0825504ee090c387870d04de196c05a898f030320ac42340f183ea1402044c01501e2090c1df87250112025412a84c5030220d42648909178e47cc3f780c30bd214f628c8dee89931e84382852f07be21b43d0852f07be14c405e8705018647cc4d4882d1c920c5c58382ff03e613ba262c7a10f3e005404a8255094212ac25384ad0a5e24245e78bc712aa24c431085e90a3237bc061801123e63684374838511fa095c965835883031c9407f88350f4209dc38c823312be259446b81af0a2622dc4d189a713522434732882d0a623f1c0ad85f50be60edc1dc883d05be0c82078c3bf0112005438287c9048e1c9404a825501e2030c1928bcb0302534a078c2e50c7a1aac7f794c7198e07b42b780f11f750efe044801503c6025216cc03311f90b0e0d1824283c70c9422140898f42005404a870504060ce40f1824301121c94161890d193e14c4297855d017a0f7c0708b07064a036440242c381be03fc3d0825504ee234449289330b4e169473480ad0db21b7c23f847d05b223f407a82ed068603641478e490656205c06182c3116a07f419042d986f200ba044c1e3002a090c19c80950e0a02244d18f730fd623f40088473107231dc355876881130ce410180ff0f42327c2ae80a905b202244ef42d9993e156c264890d0a5e2dd486184a88113080c3d08933125e327c5e38c191fee022205acbc7183202d2119c0591755078e19c820304aa09dc1378cb703c623f43e4825500660c9439281810a7a1d1405a41e38f3e3662044c7a104060ce4044855c83031e843cf94b482e3322403f40b39bde3af47e440b18f4217a471287ea803705142c68ebc802b1c1412a87090e16194416c817100360efc0c080b10a561e8447e87250e0e31dc26280152362507c05e8325244e078c29894a1016624245e391f318aa1fbc06182030bc60cb200ac31711fa0de4295865104aa1c9413b80850a72059400a8323064a07dc0c182b300d206c418385b10b2216340a287a70c8e0f5c061857f23e6360c10189a31186056c119401582ca00540f4856d8afa01aa262c3bf11fa194416c870504aa05c400d818101621314392453986be22040ab44c586f214ac29c937d12122f1c8f987ef098a030a29cc5e9275a1fba042c08502ae01ba058c8fd0ca20e1429c8c7706f20c947148c1302ca0bec17e958702ae07342368085016205242be4539870a14ac47e865105670de47148c1321220bf418083232b0d060632882d9077e23f400d852b0e0a06042b6850504060acc1c28bcb06f238a40f09587099f309c29c42b3803615b4284850b04aa18bc0b88725077e060406180110a2a1c2c13b91f3134626847068957056609f486e924d18ca206c44c88fb05722d942678d388567006c2b68505040605c439281810022030c2ba899f056608722bac01b0ada141410181810ca20b641df88fd0e0a0de40f0456d82e21c940c080c3077e006c12a870b0c5e227c4d191f30e4a095406180111f4617cc2fa862f1176252c44f89590a2a0e3441e8897078a098c0e18686878b20f445f862f16ca34e41e28a3c8a2b17a42838fa283030efc00d825502e21454283862f21fe141c39285e90e161c2431782770a62227c492910b02a61f0c43b8507113e24944d185a522161b64051812f03021fd228ac01b04aa05c4392870b0e1218bc13b851504060ce4282889f1266268c8508fc70ac7158c3f545158ca20b641df88fd003614ac38280578a3231dc9db87a70b2a15f4323806b028a12e402b80cd18de14a419645138f76118e50787ec877f006c12a81710e161c2423187250be617d42f483bf04aa18bc13b838b0a26030c00891f31346268444f863b115e255c285851504be15ae130832a8a2b0d1c69c83671f6d144e39285e90a56) (ReplayFast.packedGroup 6 0x874020838924ba200a0b9c2550112030c31a80270e4a037c02e801502e6090c0d181d50a0e030c1018339058a4d1c2278933129e396c20d8421095105ce013872501be075428382550112030c31a805d002a09dc3e4870d02e6080c19c9347089e088413783a91d1e08b20b9c705002a009c3928089012a09a412a870d0e1e1f24013872501be07542838089002a025413b8705006623f4602899513322434732817f02e60b440c181b11c2214c431485e7050d0b461928e4d09dd05fe04a840d08e605fa134c6c30d8208740b9c1d504fa15543e480df0a0e00cc47e8c05132a26644cd890d10d23994416852f1cd20f7c58384ef0306200c3d984cb1c21059e0b381728113009c06c8724804f005404a87050112009c0f68fee804f005402e8255004e07540448705012a18f4355867307be0b7c6bf82030a0a372c1348908855b07b42d4428986f231dc29c876902ca16c2134cbc7113a1b5c3f541f19afe37bc6ca85731d9503c6294859c8113009c0ea87e700ba005404a825504ee1c14061801101e20b5414481bf03e2090c123870f0e1a1b0c04482af05ce1e6c13484f106c654243e785f313320bdc733408983aa004412a80c3037e025416a81f10486022415683630b360e1494a93e52122387a044c0950d860222156cfaf012909a636184e10f260b5c168835883e3146431a82330d86022417185e30a523b9c17389a112ae0b9418185950afa1f6c03581f104d20ab2181c7e500024b2c23c84af0dd21e5412b82d706c10b962c881450fca190488792ca85c71b0c04482e3027a051432083cd0ce60f1c25e839e85c71b0c2ce837d0b2a15f41e6849d1e7a01ac26d82e9047d0a2647e8015012a017401380f105aa086412a80c30c6a00443f381d504ee36841c589a3134226a431d889f115e20b418187c91dc2142c1a3834904be0a24130890f103622944af887505c61c641dc8055035204c216ac255018614540ea40f18186009c0ea825500ba005404a80f111fa06fc28a85190f4e2d6c32083571f920514172859d0ad214a416a937485cb14645ad87a70c8205141ab80bb05ea006e28c87a716b6006c4408d2b0a5250cc1be842d120908ce96487e10afa4b2a0dfc20306724aea078c25500ba009c0ea8011002a02546d080f1134e033c2558e65064a1ecc0c140f184fa025413b80cf064a060c6d0838b135220b42e340cf818618d407889a308ca3b9c19c8519019d03c6162889f0a06033e5ad80b28113190c73f4027802a095402e8089004e03c40618011037e269c73289a1115e268c7068c9f0c6a060c12180950e0a0a3411988fd019e087417287e5259610142798c59040513ce28b8fc485cb08742c1826d00c203542ba82028467090c04a8bbf0716090c04a82770e0a1f941b18347019e097c144821d122613cc5ab40f1802a325404a40278112090c00a809500ba09543828027177e23f407880c3149220c2078c09501ea0e2c0d88d8323e60d9c4d380f11cca2e42078c27701e20a5411940f18716025413b80f504663634144909e8113005404a8705011203c40c141bf851a3b9a078c0cf043a1f9c3e4824704aa03c406180110c6a34fc605820281131f9c3e4824704aa1c343878015012a14ac13b8705036203c4061801101ea02241b183710606016448382e5037e09f4253c6c30a590b9612a821d0f0a100c7488de3125e2c1c3208539178e11940a241bf8e1e1c343df885500820324435886516a22f1c34040f586323a0c13e40898fce1f2412380f1018606c40448d8281e32d5417280f0811309dc741827d071e0e343e789991cca173202ec01504aa02240c180f50e4a06fc13e805d03621e8404a82770a260e2c1c6838f11fa009c25382430e1e17242e6893117e61f3c50f83710ac517360d885c90c52188c804833b0bde287c4118041132a217c4348fe68b9326844d38bf31cca287c31145138a560c640d887a1012a09dc2e488fd004e129c121870f0ef60dc43df865b00b2215428989071346269c4348e650192172e02087848b930c640d8809504ee471c1218b950b92269c4d48e65105a2e442e345c9a3e637bc06145c7863206c46c99083076e0d9c11940f19fde292435580f0899f00c43d344a78e0a128425584a70e1a090c96587e50b0617a431290b70b49017600a8095011207540c18705099e07b402e863d0d5619cc1ef87a105be15b22d4c51f1bdd15b65f0852e85bf35fc19c405d811207540c181bf04fa0c6407a872503621e8400a825504ee030c02e8d8323e60a544d189a1134e26a44868bf31cca20b45c883bb05be156c5e682328ab7287c708405d81ea1c9400880c3002a025426781f503da02240ea81bf04fa060c0d887a104aa09dc3828385071623f42ad8243048e16a402e83df00820874360856f0ce613c427f86411ba248840a285388ab731dc609812702ca02c42b6405d871e0e341c5831903621e8402e80c5014a32dc43f8821038a17cc97144cf802a025404481d5030606fc13e831901ea1c940d887a10f3e095413b87051fde030c00884cf0d8208740fd80410b8e172412185a91a7e0f7c101855b0cf11726392838b11fa0e1461382c28b8f360c8f983631346461c18044cf8186075439282770e0a19ec1ef85a90486133c70591f2899f1c941c2838b099e23f22d4c70f0e1a)) (q (ReplayFast.packedGroup 6 0x3a0406d81a5064a211c2628f97054e450c1018105043a025447e93810e661c9414c83d508b6038499d811681ef060c00b93810e4a048c07b836306f2450c47e83e9071636347d6820281ef2f249c08725030606c43f28735185e1ccc06e830105fa0c8c0fb9587003203dc1018339123623f46e6860d0f0e36fc1af8e29027a0e1424f859f168a1b1a07bc51701ed048e12a93810e4a060c0d8801704960d8c1bc914311fa1ccc1c58d8d1b0623340618bc71fb6048a125cbc90496083c3f28c2f01ba093e199854d079e466a125cbc90a2e1f9439a8c2f01ba093c18082fd003227aa113c4910871067e6a48e01060101e62c08bb11a3601e204ec5172711005e9c08016813310a4033824a802f089c04e819f002e0fa40258317013248d421485d500ce0c343d388c1088e1ccc96f81b904973d142a883f901f23c2c05d9469029508a63ab929e83730be412582c900fe0f6c261878b0f1e30b20cfc099044e48d404e8067185e27d200bc3170132089c91a809d0baa10a4190822900ce06e4276838509120c4c9b9820500fe3b44033848d090e005c2cf819f001d122603380e11c6a12fc21c848916321672276c31d14e2298c2f793bc897f0c7452e8a6314e2116e1c58b6a84531754107822917c50c8622d820f0a99089e04e85d5062e3a0406d8847044e10a40f2855107f255bc05d818b023608c42764227813a175404c938b034a4e04090831b14f229cc0b0c5ef1955048618d8a86820b0ffc6d2409d81320c5c8a1884705fa0bec06e806b03de48d204cc161062e027407080991d02211c1538105022f498418841058132036c4238e81054e3aec7cb82030702450c0d280ff02c2027407083170432048421481e50642154445983f910b6027c05d80e702ea052c06f811681330c5c0c1831904fa366c04c914300d6037417e4099862e060c18c827d0852366c75d810505fa116c2a6837911fa026406f84bf041d04160338105030630bc18c827d1b363aec3f2410583060c6413e8d9b1d76058404e80e1062e259c0828547199e2f8a082c183063209f46cd8ebb062e10a41bc8161013a038499d80c3020a089c18783110412081403f8d4907ae0f6c12a8439098613c46e88725053e3dac27c82ba844f0c5c0c1831904fa10a43d34099863209f40b080950e4a0e2c11382030132111a113c725043a058404e80e1063209f499d80c3044e045a0b0c4c503060c6413e8e1f03e63ebc0de80dd1ec2450a04ec161013a09f418c81831d02036c423858f054e450c75d8b3a813b0c5c0b093810e4a366c75d81210852116c06e806b07d2080c114807f013a1234768445b85fa4ed42a84161a7020582214c51701aa0e9c114c2050451058604a831702c2080c28b80990f4e111c13e84291dbe0c640798182888f160c28b8317270e012c18683792286111c2a88f4521b60fe407c839f06220824294444785f210e4125848d00fd0c3618b82fd06171f9407dc0dd185d026628b8317097e037406d818300960c6413e8d9b1d7602641bc89f5143a0bec619844f227202140a440998e4a12fc06d8183063209f406e831701f60bec619844f03b2095400a85e9061602641868d371486111c06194a525f6268a04cc1f925c60262185d33b0622030c0fc92e281f712fc06d8183063209f428b8725062e450c17c82c90bd2092c03f80fb26760c4406181f925c6352412a40fb84fa1c9407d830b061a4cbc0fc8099001e4b8c22d825486170c2ca3783a484970814125881c8593151c1fc8be31e160814125c3110496066416483a4897f145c18b82ff05fa0a9c1bc914307023aec7cb854d0aa2060c1fc831904fa3d1478580f90a76052c05d41618e4a0c5c08b809d8aaa319c5b58385071623f41bc81a506b638a417e82fb013a0584ac38063267630cc00841178aaa0c5c25f80db03060c6413e80db0062160c10782bb21b610e400093bb022e31da25fc0310b061554392821d012a0c5c17e85b70aa20de48a190db097e00041cf81971ba6404498283d50531158e0c4923e8a6b084c114452d8bd23f0a28ac5eb1079144e86e832a89e71e841a185a685af0e2c3fa82d7134209744ab942e89b7125c1cf44af802a095410e809503aa0bc438a886e89571b0c3be449d97a215da227d2e100fd10de326864b1ab510d62488700884304f41ee8f5b028910360ca839c87bb126432586fa86c319143b38360879b1bec248806a877f1fac69386208773162479143a98a520e7a1b0c4970df50d6631e8cc6869312441cf43478e7a4c12181c13d00010b9e2818507073d0b960f9832328690b8e0a2859c8327064c18a42df8d5618f43af88c711ca3aac3709423086a4c6216bc50707161fd44d088b109f6043216ac32529390b4628c87a6850f26544d185ae84d338dc51b42218032191c21b8d5907b904d631e86ab1bf1034e09a835a8113028c29a405d87be21b2013c77f0afd005612a8089018618d4013872501be017400a80950e0a05cc9c0824301a6080c19c850d113a1e8c4c788a1114630143e780610b4e23f41b1821d024e14e46f140d3804e1c9400a817301121c14069417f8b4a42dc31140eda0ee0ff428b858520ee48b425e85a1283e05940f680ec81a7037c04a938100663a0c061827d048623f4602899b105a265440988690aaa302c1df818301a6) (q (ReplayFast.packedGroup 6 0x38142a8804110060f7c5c4419b870a03dca7e949f07164d1452e8d410ace3812028c51707020de430c8d491c021e9c07c8051017505e64be8989178e20b41db8be702a1052e031837922860dfc0378179002e01e42ea81170f5e262441689871cca25f45e3898516a225fc4ab855509420d8c0a583850336073c5388a9b155a2bbc5d18389070e170c3e389290c0a37b20e7c38f071a0e2ca56949f14ba35040d88c3700ee226ca7794e30d0e0f140e182b08337450c28b87a70e66175479c836b0aa214a41d0839e82f3145c3d387330baa12443268d49073e03e42b885290452513487e414b92fe25f44c38989115e2f1c615882d003e0ed41db814b02a306c4538414b82f606c40d783b114b901be03191430baa12841bc836300f2005c1078be3037601bc3d7814b0daa25f464d8bc712fe22c4092812302a202166ee838b010a135c7818a8c829725f464d8bc703760494091814b02a32a6c5568acb070e179401691d921aa105c271414b870a377407e838b0fd23b2c1d68a8c824b25f44c48bc7105a362c091406f8baa00c403782270a99048e5318a5d1ae229c2042c38f071a0e2c41e8a8d117e31e2037c031010a1532031c8472702005c03c812300c614fc75d88c50f5a261c732897d178e25fc45881250fae161c2eb858300de00ec08881490a1a17e46ee85a50e7a11e437f829b033d048e5958062813753ec76d4063a702211c03780630136160c75d853f024616042a783f5060207a407c8b970af202ec21681970b65048e04d8ebb0b0601bc0318079002e23147a58f3f02921ebc4be8bc7029603dc35a897d130e2f1c7328be71bba1fa41df409b80c601bc03c809b0aaa0dca04dc06f00c6026c5e48079002e1f8c3f2860d23ba1c143c3873506020bf40ec8323055249840e7815107be1a8c58687ad024635344be81a527663c920a8c0490aa211c44da90cb08224414780409b80de018c5e48079002e00c43f187e5013615342a887050f061ddc1ef83f508b20c040ec814d027a04ec0e586a7161a1eb40918d4d12fa2b6ca5693f715b105360008fe90b39018e00b807900de053418581510f5a261c615897d178e160c2c08517017a1e9c03180f714e24d5c0d885e31bb5054668d8b12829b01bc03c80170616160c75d85490a8a23140248149029a1ebc4be8987178e326c73280fd02221ad45a48f02829b01e418585831d7623140a480170f6a052e4bf897d130e22c45e38e65022a04420a4ca71150e069457b41158a1a2f9c2fc9188822306941fd40fda94a53745f3409b985e1f92043c1a50c41021601884390826152a037c847010a026c75d872b0b0e14fc2eb858301fa04441808a0d1a920a6c07c80bb00de01460cd814b0afe021c028406f80de36fc37c822882233aec3958bbf0a7e1754107854f2226436ca4393d3060103f6042809b1d761cac2c3853f185103ee32587571eb249d424a826b001d02169c0884701362efc29f85d5175e005c04d8079177e3aec46287b5130e30ac00f897d178e0a1429f85d70b0603ec2a78301041e07a42aa81150f4e12e404280fd022104564c4882d130e30ac4be8bc71c0a04545568a71153637b42f585e7100504564c38e6512fa2f1c5f385e9201253f448e8fbf05ee188a07ec30103d21e9c25c8469010a191ca758385072e4d0c2bf85e317ce4d5a07dc079002e026c5df8ebb0f6a25f45e382850a7e160c05e80fd022a346c03180f701f5018e2a2853f0bae160c136806300fe0bec1eb8e8b0af64d9c183814906b5045604d853f0f4d03ee5568aef01f629c207ec01700f21ed44c38c2b003e39944be8c9b12fe22c479c8b0d029a06941fd86230a1a476477d81791eae03f42d285a708f604540a887c31c8e48220d2c5e50bd22b2a0a6caa31582018456c41118292193a07dc7b5130e30ac4be8bc715c206c427a810b022238140708a09015e2f5c0ec8ae903f24ee42248e7881ef17a4a52409b8fca026c28b8a4101ed026e3f2809b108e03ec0a6409b9cf6026a0a6c20f049d048e57091a115d103de28b80fb0aa101e600b8079024a03dc1b183790fb6045c3ec81232702450c09287db020a060c1f4820306f223f41b18725071652e462a410581b60412091d38111fa1c941c5812304060ce462a89a31352327c4168d8d03063a0406d8325029a140c06a855d039651c20a6cc551346250404a855107be436c49c41238e4a145c04e8d491c0215440c190db1b1a0cd4add40f7a702211c0c181b101ee01e436a82770e4a1c745e487e50b0e02542c18ebb0bae05342f488c5166e09f4061862d0076080c2868d430c4624cc4978c9f178e23e407e8fdb00aa217201dc5811a923804a6180f9085a00ec05d819b0af103de03c8017043a211c0c193810e3a1c943f281b10b063aec2f488c50c4609f4499892f008221a45e381111fb61fbc05e88fd070a11a203cc0f71d760dfc42381830362231413e8bbf064e025412a8583002a005c9c087250bd2048c2228079040614346a1862302fe24cc497847f08fa327c5e38f0308ca24742124079802e005407b85831d760dfc5df8095064e211c462827d030606c49c087250bd2048c0d280791625069639285e904aa030c82184648247060c10e80410c4624cc4a08869022202f47294117a2862e5439b84050a4230442a840f781ee) (ReplayFast.packedGroup 6 0x1d43d543138c420294126c47d09ee031c42c8906831f141c3f587ef1f1a3dcc3a283ab031e188c439893312622434045c8b10a6212ec885407580ea022c4be8bc70fd625fc4588bcf002e3e347b9824d15662b6c2838745062614c2126c0750116005c1268a03156d09364be8bc7123a1fac4bf88b1164a1d14480824d09f6261c732897f179e38241b6424d92fa2f1c7738f730fde0e1400b8ab5049e2a2a03ac7ab00ea022c4be8bc7049a2b6c7738ad8866b264446183b6849b09344be8bc7011601d4a5282990fdd09364be8bc7011601d400b8b0d066a52941268ae327d2261c7328c9b12fe2f3c56293010a0a18246de8f7d05710d5646187fc85731eec45d833b0152189c0d8820a849b261c732897d178e25fc3f78385041e2f1c3f587451dce27643dd891d1f8e326c5e78c311586093428282b8866b2adc2ab8ab480eb01d43d542f78f4e271c28f4075811601d400b897d178e3dcc3f7826b152101d63d5807512fa2f1c17b808b002e1fbc1c283078a3210fc3d3836b0a510bde045897d0cfa0bdc5628bc70fd624743dd8ee302350bde4bf8bcf130e39947e3897d178e3dcc61880170fde1fac3dd8385141e18bc1869345049e29cc54693eb1efa0c1c32d81df83be196215cc8bb1efa02a4183820b1a3a06c4136c33b0c4d01d6045826d1996146400b8f730fde2a2c1c2807484db1eac00b8aaf12fa2f1c7b98c55151609ae1c2824f86f2093a045c5e907420cd428c8017075a09ac04587ab12fa2f1c6d087ed04da2a42045c5f30bea0e8400b83350a320eb41358b0d1d3a0e141c5838d041e2f2c03b881915262a5452e888b113623fc3d5831d12fe26149d18c3112ae2d4404583c525ee0ae2155c07705ee22a4153426b8bea17cc2f182ab1c2e1fa43d3826b15c61d2c3d5898516a20dcc1e8835486e7336407981f91aae15fa1aac7ab131220b44c889871cca25fc5e78819120e29ac77d83c1076e1e141aa921084d72c3439f8747141e0dcc18e831b14d24f5c079868d04d615fa1d6cab7156a54bc1c2838b041e2a2a1d0c3350703178c28c8017087d0cd62fa85f30bde2b145609003066a4f1c39f87ab178a25fc4c2897d1862255c5a88bc727e647cc6e18da106ff26ac03b83c5112e22fc44582b925ee022a19ac0170bde2abc560837f29b60cd46d089a31846122a19ac5ef0e7a0e0418e92b3066a298a1c0c5f5141e17cc3a3838b0bde27341b9437f802e17bc56083810f5e0dfc4be8bc70fda0e14609813d056616e4075858d0f4d0e0695986b70c390dfe2f985f50e8e283c3f485ef139a005c55783738f5e25fc4c3898918622f3c732882d120235741a4865b02660bdc27b83b706ab0fb479a43498e1646ac32c40578a324edc02b8379185e04f489c433581d6231a199d2df18c61322190c57d06910c4e8858aa5031d0c3660489cc86173e1c2ca857d22863faa119d2c9046616545fe43078bde1c2c171c0b50cb50b5e12a8635002a09dc16b41178ac60e541608116859347cc56142bd8d6e2252158c6af086236546bf42a98d92387c0f98faf02da4f645fe8798854f0eec78483b684532c5c1148069106108060e2820085372ed46d04299802e09b61c2820e84d70f5c327424f9c524d14ac38c2705f5092e1bc8b9c8463141c7be4229962e0f32113c51f0f4d083e5e582b2839f07d420e41b98a3e0b8a05bcc83081e0a7c27e80b683374e9418a418b81161a1a0bcc0611595054687d8b7282670bdc3144125835e3302091c9871cca06c41e081ad0802189a08dc0770e99045e15e8146806f1e9c32487a7006e191c1cb839901f24d0c2bf4105836230f207ec44d1e75038e2488001013310840a1875680f305b40b180638aa2436c0004051829a154200bd38100c6450c2ea807900a24e2c08280db06fe0de41b18017064a1ebc4be8989178e326c41680e30132046c5f383b7155a2b2c0d0806123b22ba40708cdb0ca5038e00b807900c6450c2ea811700a204149c587af12fa326c5e38e8103b20c94250837901c603f408dc385034a38e45658f73151903f64bf897d131230c45e3882d17ce27a45708a9b155a2b2c57781330c5e3fb2071c051064a3a0403191430baa01e49c5810501b60e041bc80310aa21ccc1d0814d073e062c71a90111d6e046c18982310099026639485d5006212441cf80012022065c3ab930480a34e0402840858382008a028c09900c6450c02883e9088a175408b84a106f20d8c03c80170f5e25fc4be8987131204944588bc719363994416812301c61b540428a9b15960e1c610850d034a06c475c8f8f0c4d038e5e383e901c62b8454d8acb15de18bc2868ed1034a227423c83430b59038e6ee80fd0e7a1fa435a873306a90266031914300a20fa41ff85d506f20d8c03c80170062154405e82f508721244246807f03764edc3d7898512fa261c04c8b51178e30ac1c2801f029629c454d8acb15de2e8c1c38c210362042c07080e3062625840fc952482970e2ca6d94a4813325f44c48bc7105a0edc77d815100df520ca52405180c601bc0a58051002e01e43d789871856007c4c4882d12fa2f1c4c28b5111e225fc45888af1846012c1bc836302f20e140cd8a7115362ab4577817d00c6450c2ea83791536145c2aa873325d61e9c0e78ae90b86200c7028323037202620e7d3451e72))))) (q (q (q (ReplayFast.packedGroup 6 0x442328fa317ba02c44d189a1134e1494056890d12ae39947be852f140a50bc734862107ce10040e3825b065501d600b81d50a0e1c942f4809500ea268c4d089a70a4a243444f88b11cca3df470485310b4a3844189405780e6005c0b98255012a015c0618725002207440ea87a1037e140c0dd82d30a52077a0ddc0730e4a095400b8173064e015c00880c303aa07443d081bf037626844ab86e308f2269c73289a31c1a0ccc0c18e110a16142400880c3012a178c2f985f505ce1f6c3eb81e104fa568428941df81e63f2c2bf85890822260410e41d1802e01cc39281d502e60954193809500ae030c00881a10a320ccc0dd89a31342243444f89570dc611e40ef8183064a0b4c0e883a883bf01cc3928255002e05cc19380570022075404a80c3034206ec4d089570dc611e44d1889f285e071c12b890d1efa14645e681df073e15a410788fd04ba0ca2107c3791b7d077e2ca857d0a5e14c40358285052d06ee3928da10fda0a6447e41a184ee080c19c81bf1ca24f9c65080a9134626844868c9f12ae3df485d942f0dc6107c0e3848080af01cc00b81d500ae1414101825502e6146404a81d5087e0c1c9db87a70ad215c432380eb012e1d7c07c818317ae09f40d0821d05ba07ec437857b128a104447990a883431ad421886a680af01cc00b817304aa0c9c0d081bb0a321c9404a81d504ee01d402b93b7134626844d289a7135223f44a0890d113e255c732882d1efa3f1c3d3843f060e04dc3238529042a060c07c82af06222f5c18b827d1b1a21ec437833d14621d1437241bb84061c9404a801703aa01d44d18941193e40bc85d80e108224cec437821d0d6a365428f87a701d6099c14041a180e60e0419c4137a03621bc10e40759ee61fbc13588fc80e701d4237801700ea2af45708aef0c5e25fc4c28987131230c45e788b118062d44732882d00e6141c7048231117614bc29883e7014a39a428381371f8e38442d2824d0c4104de0528aad15c206942f381bb15d204dc090831d133e29c209bc0bd155a27a40e489d7026e2a1c0d081b114e20cbc1dc41bb814a2b840578121037607260d7815b0f0a0ef41db8901056a20820ddcaad13d204dc0d88a71018e3e541128850826f18bc3148401022f1c2c69d865880e704dc03a8ae115de18bc039810592fa326c4c28b5112fe005c55e8ae1062e048418e8a71015e11b457481a90fa22b2c58e90bb07be16ec20886cf008e5312039c075026e2b84577807315d2041408b41a98a3206a2082c519130a2d440828a7103530dcc0c8c2d30a51045e4bf8017157a2b8457489871cca3f1c4be862f13d21f4456588bb221202a408b8a9b06d6391c0d483a11051045e5748017157a32c420f9109015225f464d860912fe30c45708d5d130e39947e38989105a26145a88c0313d21f2419b811714e2083c54392f706aa275a08bc0e5022d01ce09b801700ea2af44c38e651f8e25fc5e78c3115c22bbc31789e91aba064428c93b7020a29c47ca8aad0b76347438587c310ae01cc749419192fe30c455e8aef15c2261c7328fc70c5e27a43e88acb11764424054819115360bb40578a8703be20a20c8cae10c5e093a09bc07515de0bdc1b6851915c22ba42f1898516a204dc18e83ac826f01d457782f706da14645708ae90bc626145a883ad00ea2bbc17b836d002e04dc0c88a9b0f4215544bf8c31157a2b845748d5d131220b44c38e65185626145a88c230c5e27a40d883a103762a1c9cf83b106ce41140628629077a0edc421821f044627c41a281c9126d0ec62858509130a2d444bf8c310cb6270c471890f170215820ddc01700ea2bbc57082f715d206c41d080ff06da04dc0c88a9b066614644bf8c31157a35742f18989105a261c732898516a227a410c87a703760d9c31485c51b6a0edc2658541114906ee10c865b0f82243c45481bb1b6a193c1b183db03c21f5c17341918a322b8457485e3130a2d4400b8191075b0dcc538420f86f20cbc9fa930305f6035c2be866c832314644bf8c31157a2b845748d5d0bc62624416898718562f3c4f481b1041e0cd41cc8397018a003c29b810b0b7603840c843a1931220b44bf8c31074104de199851912fe30c455e8aef15c22ba46ae85e3131220b44c28b51179e18bc4f488bb06e629c40d88bcd066a2a6c17782ed075a0c8c09b8a86875b0bb41778957179e18bc0e88b1d073e130423c870b04ba1b9a19ac7c9066e083c1c2833487431c2c69d8b7e86db25fc00b8abd15c22ba431789e90fa22b2c45d85f106d6045e54d8017157a25f464d8ae90c1225fc5e787c90666045c090831d06da29c21b5c62f12fa326c304897f117626145a88957179e30c417782ed04be464415f8b31041604de97b813684bf107c4b0881b04be1d0c47d8d38822f25fc6188ae115d235744c4882d12fa326c4c28b51179e27a408b899122ee230c32d85c51041093e55e8ae112fe2f3c7be89e9049e16fc1b58399072e2ab4538875f0d6a03ac37041df8c5e1c2c0ef42f78bc601d45778017015e0484247897f15c218bc3e88acb117625fc6188abd15c202bc6ae8a8723b62ab435a83a114e203ac19282f6874325fc5e78985157a2b844f4836b15360bbc176887b026d0dae4c4882d12fe2f3c3e48337049e0e148bb836a86db0cbc0e8930286d706c46d4916480eb) (ReplayFast.packedGroup 6 0x25f45e3898516a20e3c1c6838502623f1c0b941cda94600020e3c831092201a403383dd04524c1432683532021070e3d589871cca3f1cacf815a83271c74418814b09221d5c0c9839c82e718b4056871d1f263f0c39e83dd02b620c40a5806700d212441149305253e193480882cd06a5056e2ca857d2492066a098c3850fd2536c9d1851903f218643d3815b0629042e4c8819a81ef05cc07b805702160c6c18e8131062e015c185867d0e3a1eac9de897d0bc62f1c6d0873d07ba052c2ca857d0fb601ac17d81ef197e48d2098c0ad0e3a2a445398a5d0f5611b44c2897d00d212440c78b51178e178c0d487f320220d1a085c0ad0e3a1ebc4bf898512fa26245e788af16a22f1c416810b1ee636841c9808f0722307462a85e30e7a20f40a583dd10e616542be806b050a066c4ea8ac10a3218643d380f9013e18ac2bf813110821044176834f03861a220cdc82110a21ebc4bf8bcf0766234c32d8df30782424a085c10b1521056e32580f88217262441689911382261c615897d178e26145a887ed0fde30743dd8c551b861cf4a6d882110460f7428c81a910be186452e809f03620f0407483b70216056c32d417380ae02b438e80b1152605cc18d831d14fe29a4236818f0bc64ef20c7c4910afa1c740a5839d0eae065433241738daa1ebc4be8989178e20b47b98da1183a0e4c2f193c70e7a046c0a58519056e15f430c83bb036229a423684ee829720c403383210f4a08a207bc057015a005c5598a8b01622ad44e487ab130a25f44c493bd16a22f1c41685f30bde17d46e18aaf107a06a4530831d019f36341e0811281631c743a986450df6124459b858b106102b638e8099015a15f424880e31452147a056cd532596149c1ad835f0a3e0e64138800f00d6125c2ca830280eb1654035402380ea3df4011408f835e0d9c1db4023804628ec52340758c5a243c519895f148e3acc1f7871680e717cc2fa82aa80df15840ed8db080af01bc00b817300ae01cc0ea85070e4a17a412a80750186004431a846505ae3e8c05889a111fa049c4ab837912c61b9203ac1d50a0e1cb47ce86ab0c7a21b414483df11fa14bc53e890880e701bc00b817300ae01cc39288fd071609540ea814b00ea030c008863523e6268c4d089a71352255c732882d0dca098412e808f015a1e84067832509b902b6047890d00ea030c1c581d5113e0bbc19e891909ca14640e6852916b60b4c1d180b2811f178c0e6833880e701bc12a8725002e05cc0ea80570ca201cc061801103a218d4101833927ce14144d189a11d0e328448689570dc62dec6e540738a7a02b2037c06f00ae1cb400b8073011e2af457787ab0a0e2a6c4bf8985130e26245e788b116a230ac732882d0a6214bc73480bd07be21b4574897505de0bb45838e1f150e4e7c07b8ded0b4a42ac063847d0b2503de5438e6913d206942f285e709de208c40c8a711036241c0d8880307ca1e12047c07300de015c3968017011e1eac283897f12fa2f3c5e3852f00ba03da047d2c5151501ce02b808f00e61ebc638812080e7023c0398ae900de005c55e80570a0e25fc5e78531017a261c7328e69131220b44c28b5115de25d445889e9066e31c41bc937d23622a1c29c8325024e29c49cf910b0b562f3401e85e705c20e54871408f866e01bc02b872d0336141c039808f15c6022c4d1890d184614bc7da83df09562a02045c5e917ce1b147c68873011624c44bf8e730c45022e2838bcf0115023e66585e90fd624743a28f8d031e20f43d792ff10e625fc25d808e833701bc00b80730eea38aa039c06f00ae1cb400b8f9d0d5618f4144406f80ae01bc57780730336071ca58419b9346308c3d7814b06362a02039c05700e614f40e8407380de2bbc02b872d158a17bc63b857d1bda0b54535406f80de18ac168819b00de18d402b807315d24f1c81240738c5601cc7ce419b80de18ac16881ce815b1cb40cd8f9c80df01bc02b80ad0a7a074428c8b5b002e07340a584ef26b102b603780ad00ae005c3e88acb03be2ba40e78a9b029627a40908a870f5e4ab44bf898512fa261c4c482ef05da2f3c4ab8b5119363994416939f03c24fe44b08cb083c317c42f6825f0abe082c5e6884106ca15620a5c3330e5a32447d78e1f09561e943ed814a839f01bc0568acb00ae1cb46388c77024216542be8d89039e01aa0efc07500ad01be0e3806e83a314645ad87a70c820d5c0a281d1037214a41cb937483a308cc3ed801a838f015c29e85190e5a005c3d3847306ae071c0e685e30a5252944d18c230f5e0c5c91a82090621073628c87a706ae11cc5ad872d0afe15e40fd86c105521164059867b05e607d426487e4838f0de400d8c7680df015c03a81c7199601ba0a5c413087101be0a5806e838f02b402b872d002e31c463b85950afa0b5403582c3246a07d43d791b1184e25fc4be80bd070a2f3c5e38dad059106fe39e8e88833721b431e86ab0f4e147c10981eb039a365435182df1d82066a056c017157a015c03a8775156a2f6c2f185ef155e14643d38473286629842088d79130a2d4451e4075855a3e72039c1ed044d015e039801703aa015c3928255012a0c9c0b98075015906ee0ea8507036208ec708856d02fe02f449883df05e211e445882210d6a10c48858d95024e35647d540ad8a0e17a412a82770186)) (q (ReplayFast.packedGroup 6 0x37c55785e5005e2a2c0458ab527e22adc4e487e70fa225fc4c2897d130e22ec5a88c9b1cca0bbc17694cf005a0aa453b939f090a2582017c007002e0de41cd802f2262315c11a82c3184e055c92f82cd20220c1418a408b80ae016e396805a80eb0c8c3584057800e002c02b406d8016001a02bc0070fce005c5ac880b034639542f192df0fa2015c5598ac11bda299c19287dd1ffe1f541ae805b800e202c72a8c83023e0a7a02bc023002e001c40592df00ae1f9c0d187d116b2178c72a805b158a476c6f68aa714d602dc036405b8046015c00380170fce068c3e88b590bc6037c03a87ab0c5e25fc4be8989179e22c445d8e47105a08c45cc852f0a62169c2d284f305de04341f3815302560cfc23e8817103e1c2c02d883d10ae0adc063831d076901d600b80070fce068c3e8880b25be476c5ac85e31caa2a245468ded016e2974036c3250f563ffc3ea82c680af005c00387e703461f445ac85e301be272455b8a8b155e1eac6f6862f12fe25f44c388b11176326c7238e650b4a0bbc8ec93f908fe039a011c007002e0de41cd802f0565001e02b80750bc218fc00380170046075428387250bd201b447e83f71fb63ad44d084791b7501d60118095000e005c01181d50a0e1c942f480570daa01b447e8fdb1226268c4d089a70a4a24344588e650a6214bc7be910b0b4a38441f380a3098e120c063885911fd01b600380170046075428387250bd20de40368909125e14c470880bd23be060a011c00700ae005c0118abd0a0e01d4090831d160629c457091db0f562ab402386cf133e25745654075800e005c0118abd0a0e015c38e87af12fe25f45e78c9b0a5e0f7c03a863f0ce621b458386c115d22ab40308101159501d6003801700462af428387af12fe2f3c29789871cca22c44be92ff13d2015c36a8ae10b763df41f380751536391c04585a522161884263848301462442045c5070f5e25fc5e7852f07ce3df48ed89871cca39a44c4882d12fa4bfc4f481a50bce23b40e48ae90c5a45fc13480a510a2240412c80c680eb005c0118007157a141c3d7897f179e2b847be8989105a4bfc05e89e900ae0de417e832506460524538824b03622f3419a8ae880d317a4283897f12fa261c4958bcf11622f1c5038e65123214bc2d2891d0bfa0f0c5b040238046001c02b86d5002e01a42f48cab0bd2141c03a89a31342269c48688b11cca2464298852f0b4a442c73486210786236425d40758bd2141c7c68be7123a1fac04583ab0236134c0bf406980d21eaa011c00700ae1b5400b87af12fa2f1c7c680690a0e008a034c97d178e25fc45885e917ce3f6c1c28a8b1826049c6f68c8b13a62982011c5e9140e3f6c045400780ae005c00380ad004501563a983c8804718fc38e85e107ee1b0475a8491287620c425b8074800f008c02b80ad11fa0254392871d002e02c4061862d00d20c5c02a809f00ce12842be8491000e146419080010a5238d4a26830e800f0e2c3f789a71cca268c06181d504ee080c162850516c6328c65082ef05da107c003890709ee31a431381b101d1015619c80550a32450c41887a70c321654325806b118a3f22034c023012a015c05880c30c5a1c9405688fd07161c7400b80690fde26a4416809f0afa1f941b18d8d1286060c0c7819101d31fbc4d18c9f0186075413b8203058a14145b1855d05de0bb412240e782d2039a04fc0230e4a015c05880ad11fa0e2c3f789a71cca268c64f801703aa1c748a188310b2a38440358183118a06741928edf05f632fc24c93d280d302c406180ad11fa0e2c38e85e3067217cc2f785f500aa14648a188310f4e18642ca864b01f201ac04f85790afe0dd420888c509de060c0fd81b108c201a43f68e0f18c901a639e874b0f8e2184074879505b63cfc3b683ba80ab178c19c85190641008e07b8017157a015c57087ab130e39944c28b51015a2a6c0588ae901f6008c1c28389070e01547e380690386056c31084cd18c901a638e8831020a1244034873d0eb21d5c0a38529032e07e40e640698e3a20c42488069015a071c98282cd253d01560568a9b070e0e2457087ab130e39944c28b5112fe30c4574862d0daa1f242f181050b2a15f403582850262319426a89ab1042056c46b890100aa06bc38b8d1d0f0904c626c8770820b1c740a581730e7a07e40a340fb81ee2b8402b80b115d218b43d58121063a041453885e3031e11b2011c30b157a2b843d58989105a261c732898516a225fc5e78c3115d202b454d808f1322008c07d87db1c2229c419281a905fa115456540fb95c227a438e86d50f9220c4250849114764a841ef937b0b75008e57087ab131220b45748991015a2a6c047898516a225fc5e789e90e3a1b543e485e30262051c63281f9082213540b985950afa01ac07d815b03fa07fc01140fb8bc605d42f880fb1596146430c92dc82e71c7441881930296124420687568263178c18587ab131220b457486d50e7a0f740a585950afa1f6c0358131056e0eec0d88a71064a32fc17d413189b21eac4c28b5113d2066c3a785f112d22b2c34581a9078229c207bc057015a005c07b94ad015a0e2c545871d01622a4c31687ab12fe26144be8b51193604c418b831b063a29cc52e846d035215f424893eb29b647fc58e84ff124104c61c580ad01622a4c3d589871cca) (q (ReplayFast.packedGroup 6 0x30140974227864a3a0442380db03da07ac91480d50aa20ff4ab741478162298209bc5c3273e089a097c9c101622a2a067c137004f04bc01380cf011a0642067c12f004e063c0b980cf1d06435c0ba412f804e063c0dc8173019e063c0c8812f1606071c14d412f82ea3ed44be8bc723e63dcc0d1826b0399009e013822e81130b84149822a804f56b484080cf004e3c140444027825e009c0678e830516009c4e08a95046e29cc4c28d2116a21c3c386939f028d04be0678b0304864204044c02713822a2c11b850712fe25f46118d231b3e2f3c5e3836f06e217f47c68dc3028e1f1c52884ad10ee02240974243819e009c3d6897d130e2f1c61585fd1f1a370c84087c710c21c6c31f8e911606090c5398a890aaa302c52e80411fcd0a061c48826804f08bc0ce80cf2b5a009c3d7897f12fa2fcc5e387cb28ae1c1439e873f296218fc58186fd0df6124c9cb86c11e6d009e067826b0a3256b43d6897f12fa2fcc5e387cb294a1c142f1828108e62f2c66c808b01e6324469b802723910a063d6897f17e61f2c4c38c2b12fa2f1c4c28b51003e420454a8dc323fa13aa046c193031e023413dc73f0a5909ae28c8bac84d30c344e44267955e1dd47904261888206f4205410b8a3211cc3d340cf819e09840b9818f0f5a25f45e381cd1ee5033e0678261032205cc0c7817b03261eac4be8989178e20b41c88393189e06e4047810a84c31eb44bf8c3117e6324cae29463045e18b44bf8bf30f961c4438989871cca25f45e3898516a2097e4d78f9304b71f2c50f8b56845f420454d40cf845e06bc0c88173031e05ec31687ad130a25f44c48b51178e20b47c989af072620f412d8257019e065a12dc18f02e61eb44be8bc7072626145a8897f12ae08640b1814a845f08bc3d6897f130a2d444be8bc7130e399412b908104b330c46498bf315262a6c5488a5d135e5654393855a84af01b4740422f8432095c1b4822f02c70c8c28b8d490f4e1864700843701f2170405d816302fd095e54989c115360524548425389a225aa127c73d1e4103a60e681850322062c074825283cf08140f3416f8d821604205840308d605bc23b84ff043d0936130834d0b461b9a113c041044d06fe0c2918f037e3c0a125c1b923c20612014c3990051091e256836f1765091663986c3078e18fc270424395262a34544893f249508ee0188dee846f3ed453940a7814e075201bc529006d08d665b87ca8467313c5e78185039a074402f90bb1b7a1fac48c867f057108c628b87a716b619041ab807f05b108a62cb806a844f22343e542258a2e2eb2110c191039a3b9c0d1410d8b2e166403540ed8e0a0054476801d8ea6191400e86fb021a3cdc15e4007800e03b210fc0070b4100d60038034842f001c13d4215800e296a019c0070065083e0038452834f001c0d3420b800e1a620ffc0071d8d07f6003954c83f7001c5a941f5800e3a120f5c00724fd07860038f1c83bf001c67f41d1800e50b208cc0070231073e00392f0839b001c9e541c7800e500a0e1c00708e906e600394a8836b001ca04405f800e017a0d7c00713c9068e0038aec833b001c123419b800e090a0cbc00714dd064e0038aba8323001c573418f800e2bd20c5c007155506160038ac882ff001c1c1417b800e2b7a0bac007150905ce0038a9882d31c4c5ff415b8e22367a071c5990e3e038a0abc52902a7125c1be414b800e2b9c7c988231112206447f8aed280611940c541498f5a25f45e3898516a226bc4bf95950c5a30c45f98149131220b40a5817b071e565c15082a682971a0c5ef41498e261f341488658828f1eb44be8bc7123e1a0c32d41379a1e002c689410d821a1e42098c38d1fc9049e38280ab0c8a1d4c37e86fb09261ad479b88831129046e804811a823f4d7c589410d9e6e1bea082cc9b178e14342fc918f18323fdc48e811a82033e34507958d164903ee11b897e81ef146409b40a7800e1c941218339014e080a074c603277a061476440e7836a02c204cc13d1e220262058c0b10f55021675992a105260212063c7af12fa326c5e38ff7171902de1b083dd0876365c28f8b36816329544bf40ad873e12640dc40a38be61d147e1409f961a2c22046c0690f55022e28c903480db0b4c14e8cd8805f1464294802e80b7145c79c402f89b616740a1800e805b2a445458d1d1511008e2838f12801312c424d4007800e068c00440178bce1452004c02300b600b400b81d504060ce4003806d10162d6472a872d18c60024017405b80b6008a036ce1f055201d405e821d096a030a011c007001600b404a806d0186027c13e862d004623f419c800701be005c0ea8507002a095435c880b1caa023496f8c6305d6060c19287dd0115027e016801703aa0254101833900da030c6fd821d0646001c06f801710162d6436792df1ffe16c461784ff0f221d8414f876a80db00b40038017040601b4257880b016d0236283856d07ce141c11d8beb1c2203044e18d47126500b6003800b000e068c0164057864607cc0468cd9286900b601687aa805f2c1c17582170a362bec6bb402d802e001c06f87e70fa200b402b897f179e14c405e8e1f130e3994734802f10162d6472a872d18c6178c17583fb0117146c57d8665001d00be4c38e6512fa326c2f291d9024a2e6c82f920c805b1eac0038057002e) (ReplayFast.packedGroup 6 0x11cc17281b502da08240bf82e9048903563d5897f130a25f44c38c3117e62d445e38e65192608543e58f5f28c61c4c38885fd135e096a04fc0790026074c18e8a710516297203cc079013e02de3d5897f12fa2fcc5e395c51ebe515c05b873f28c62c0ca5840b78f5625fc5f987cb179e09a44c38e6512fa2f1c4c28b510c5a1c4c388825e813f004c04f831d122a297200bc013063a096400b8a70813f14644cf82d3179603cc29483a50afe0654482837c80f3004c741809f00f20c745388a5d02c2298a03cc013062e10a422f88471d0206d40f581ef00f201aa04fc01302c602ac0e983d1063a29a4538915914b9023e3d5897f12fa2f3c64d826901622ad4557924b15390156543831f14e1011621e89c4802f0e4c5f990e714d226e45338c4f04e9004e022808f002e004c02a818501be14343d8897d193607fa00bc013008a023c0c28055002e1ebc4be8c9b0c7a037c3ad8f811ea5023e00b8167002501560228173002e004c0bd805503161eb44be80df12fe30c44c4882d02ce06142868e471936255c06c87e7035e19f400581a302323cec68e82070cb20fac1f1819305de076440b881b1d0225a40cb808f23561efc1b381ab076d023e1a086e5058239143a840558f5a25fc4be8987193639940b380df030a1434618844b02ea03640bd800b0346046479d88bb0cb20bbc2f2812508ce0b3a009c045031e005c04786ab01aa015402280170c7a1e9c0098e150f6235644be8bc70495015600b808f01aa02dc02a86ab01722924018806b01ba165c2a883fd013e084c6f28cf304fe075a06ac017011e01140c781b902be4a0c1588184814310c428c8571188d023e0228173031e044c0c587ad12fa2f1c4c4882d12fe30c40dc8017031e30747b9817b035e07342f487bb011e03540d1811906922d2c0504113808a063c0b9815f0276044c0c9415f827601140c78173002e1ebc4be8bc71ee6178c24781cc827701140c781b9002e063c08f8133839a4ef2089c50702f617a43d78bb500d225fc5f3862f116213cc45d40a18cb6211423140458f5e25fc5f987cb002e0114382886d07be005c02281130c7a1e9c28180a08237067467a85008227011400b86ab0172292403580dd0226343c3e683631bca2df2089c017008a1c147f781ed16f902de3558e150b51015635580b90e4626cc02a402d815630c45f987cd1a120da4548862f005901160228d1681230d8c0484045801608bc02287ad0daa005c33e89871cca25f45e38be71bba0b043dd811a808b011408987ad12fe30c45e78bf3026602dc3828f110f9a0d8c0a7836915122a2c548802d14e6375c46e915f200a18c48058a5c816f005c3a9813b008a02da09dc519166e005a04bcbcb19b2084c04b80cd28d104ce00b812380622cda089ccdb002d035628c8b36819f147c0f291b2817318f4a6340a18f5e25fc5e78bf30a5e570204fc13b0299020610683230101011600b804501b2367a022c19d002e1ad4022809f0f5e25fc4be8bcf17e62f1c3e587050142341c31e807510da531c1ef856f2786115ca2b873d11c9028635a86450ea6336c755879314020baa04fc19d002e1ad421888ed1b2a35643d7897f17e6341c3e5863d11de1c14165849c808b067400b8b550f5e25fc5f98d070d6a19143a98cdb191a3f8c755821308560a9406a807f08ba115c2a740278806036c2c790c50aa6035472180451bc9005e06780270016068c0b9819101be069c0ba815f032e07840e1897f130a25f44c3898916a2326c6158e65105a4e7c04f80170316170c0308e691005005e0f08197088a1b0400b8261030a17941074017979e06bc0c98507179a37b431485e7002e3ccc200811304ba0dea04fc1750322002c0d1898516a24e7c4c4882d130e3994615897f12ae30c431a81af01be05ec04f92f70782155405c8a050266048c3e284f50cae200c0c380a1035a26ea091c3c1131220b44c38e65024610042f5812906ce0724425415f819e064401380df047e057c0c587b112fa326c03081e30309057e11f86c1047e069c067802701be0c940f182271c9a06140c992290bca057a11fc1a7019e009c06f817b0f5a25fc5e7809f04ae10bc10bc20b0315027e3d689871cca25f464d817b02ea064400580df030a00fc28685e523b204948d08a47013e430c23380a91385069e0678191004e037c10b81a7047e062c3da897d1936018402b8184847f1b0c09741a7819e085c0f081970432009c00581a302e6064406f817b034e1ebc4bf898513120e84618895716a220b405c832316fe28140ec82fb06c60a042e289bf1b69085e10b823783e61b0c4db4217819e064401380df02f61eb44bf8bcf0456062c10b81d3041508ae367845f008e064c4ae899f030904be0f988cb1c3e3ebc1918d8f036a05b4187806b053e0ba43b084fd047d033e013800b025e033c01380df0f5a25fc4c38bf31856085400f90810f5a25fc5f98a95151a1f2c4f686350a39033e09780cf004e002c3d6897f17e60854115805721021eb44c38c2b003e39944c28b5112fe2fcc54a8a5d151229cc3e78371026d015e741805684571eb44c38c2b12fe2fcc00580df0d82098400f814700ae30143d6897f17e61f2c4c28b51152a29cc8fe8ded13da1c3c9cf868b002d04be06780270f5a25fc5f980ff01be11cc1929393044e)))) (q (q (ReplayFast.packedGroup 6 0xc4031403781d60e9c3d340018026000400bc00b006500060008013002e08dc0418037009a064431e86ab0172010c022404d811a009c003818b030a1ed46f08060806f004c00b8237006e0134033863d0d5602e408d40678026005c0008037031e03fc08580e88003005c11b8043000204843d6897f17e6019c31e86ab0172347c08d40398a32067431f809922e200e427385290dee0df2033c00115d2010c5568013002e08dc09087ad12fa326c16a872f00ce302c0bc80ae80cf0c940908abd17ee0d8c17e82fb017a01b47614001802e000431e86ab298e010c0098237008b046c39782d4800300040218017046e03fc02280f3011d011619280448003010c0098017046e000431e86ab298e046c026c71b18e60ddc09e80d71bca44e2023cac3008e14147fb4047978e2b0c55a8ae30a0a3064636402d812e147c5d64001810e010c0098017046e0134192847305aa019c250872f015e044c141831b031a02f402380970132354c21a80010a3e0d4401640478f5625fc5e7826912fa2f1c4c28b511846099c6cf8c8f1a222b14387879d008d000604b80990922147c066835b00020be459740af85aa11cc4238599187d021e085801680bf1c6c31f80388087005c009803788e6390416a4017802e010c0bd80830f5a25fc4c2897d179e2d4404380af0316082c0c78bc70f76064c0c58c9b01fe004c06a803703a206140e6805f0b7a306448e8140806f1464169803681ab063c07f815e815f010c043819302f6005c04187ad130e39944be8c9b178e26145a8897f031e004c0b98191011a06a46e18232810f010c00b80db01061eb44be8bc7031e0c9474089ef039633640c28e9718a9019655a8f8d02c9011e5628ac31f260a1a021c0ff00260674023804301e6398c0738705015602bc55e401d8f96344c382801c8087005c03287ab12fe30c45e78bf3130a300c4c38e6502a603fc5708a870242010a032c01701b6004c192884713de0d8c04b80ab105d011e00b80ff0026111406a89e915c22a1c237812112fe26144c3815b18622f3c5f988b118063994021804700ca2b2c0d28727010e143409285a5098e1002021c15b13d22af40ef87271a4647f40b4865b1066240c021865503b6243c74940d5802e03540b0416586e22f7a032c0db1f2e41dc1ff8d132442087c7aa806502ca149c0fb40d5802603cc06a81738d6a03ac0b940d581fe039c06a4173847a05c61cc866482c31eac4bf8bf302a7344c097c0130266025c28f4113991e29e206ac7ab12fe30c4649897d178e26145a88bf314ee2acc06a8ab50f76303c10d815b02262f7a023c0db0062163c83f854f0b2e16641fa806b1eaa07a40a284b8802f005c0c78047065e03fc09792b7070a3b345e580e8825f005c0a940af803a04ba00bc017008e03fc05780f301ce04bc55e40f3931a211a073c50701e5005e023845f088a086407f80af133e039c00b4047808e05ec0a987ab130a2d440c780ff015e057e07481a90321054e22f8193031e02bc4cf8191039a1eac9de897f12fa261c1c68bc71936399411940af865e1adc0af40978132025a023c047002602c43d5897f130a2f3c5a8815315c202bc66e81a91745054e0a980fa82bf3b3410680eb197503ee07d87aa82a7004c099851f027707940d94133802602646a9898d005904be3d5897f1862324c4be8bc7130a2d445f98ab3153a306c55a8727232e3e443dd89af1076044e50f826e8163036c1d388471e8a488407185990aa205341fc8144812f09e4293864d24421c7c21a404788be1b3c02384450432267c0408211084e147c00b80ff0f5625fc6188bcf17e6324c04b8acb15c21f440ef92050e2645bc6d68f7d0f7e029492b40978f5625fc5f9898d1a2600b6009809906b60e141cc93bd001e178c0a9401793922af45598aaf156a1eac2f7814912fe25f44c393bd2b2a2f1c73283ab071e0e34136401380260c5c00b802d246a025c0f98e1f1f5e073c0b6817f0546079c0b88e1f1f5e05b491381b503e6073c36184ab025e101a04bc097005a004c18e8196812f005c005916a807f10a47cc829f103a4cbc2da830e805b005c009803f012e0c5c01684432566037c04180d501fe0f4c05840b7882a0a7c6f44097807e00b478c8226807f00b40098317016d00b6009802d002e002c0fa8e63010500b6089801701be002c01f87ab12fe2f3c0168096807f005c0058113074e3a0442381d303b20d8c0da81eb057610241e58177161a00fc4178d4d02f5044e00b80df022608ac0e14113802e10bc225800b007e398a079ce93004a02c204bc21702f5005e04b8013062e005c07980832566323c09040f38d6e02041069345267634dc65d81990a1e03ac84a4097802e004c18b8533246a3ee41698cd91a6e3adc1098d5901e62fe404b40d982ea0c7c0cb40d5863629da05bc4732725027e18e8a6680f30c7453440178026005c03c8083863605d203cc013002e048403c8c8f256500e637d86fd0926124424b8039272d01e60099235062e0116036898d05f5005e00b818f037204cc00b8013063a065c0c88317133e0b4c66c8bcb0d1a07e469b8eb7074a35643d580450106261420883d716a2317c9c9817a802f01e405b8e830f5625fc4c2897d130e2fcc5a88bc71cca060400b407980f206740098317013e03549c98faf1c3e) (ReplayFast.packedGroup 6 0x4c44f687bb03623b141988a4c80b71eb44be8bc700be00044c38c2b003e26244168e6512fe2fcc02d405f800229a453593e714c5016e6e181b1012501160f986c3094e277463980dd1ea9006600687ad00322ad455e89c9156e008634180208033003c0098e83046200043d689871856007c0248e65130a2d444bf8bf3001e05bc00c8ae914e22a1c5778aad0d0604da00cc7ad12fa2f1c0008e7d003100864be8bc7130a2d446e184eb1a410066534846514d500363d6897f1162003c00c80210c7e1c6c5818abd155e00340ce824f00bd008600c800f0daa1eb44be8bc7002600b4010807c801b0c2428685f90019008638d863f1d2200040ce816b0e7a37745388acb1e5e2ab200cc00f00131c6c009863f04d61e9c6ac845100322c1c0048a28802f01142a8400f8026005c010818f00b6064c00081971af225f45e3800f034604c40bd897f1862357408c8989105a261c7328c2b063a06bc0f080630f76028c08b806702ea2084480865b0b964112033c001032e0c740c781af043202143f687ef0e8e01ca031c02102f6003c0d181190002065c18e805b032635e44c4882d12fe30c40f08117031e028c4be8bc70f7639f44c28b5112ae004c19b8191038e26bc9f380771032052c1e2889b11d201bc131400f80261b54010805b032600040cb8d79131220b44be8bc7063a063c0f080690f760264007819100c60e141ad922106ee124429140638fda32f450d400f8042063c02d81930002065c6bc89871cca25f45e381e1186e1eec36a8069131220b464d898516a225fc5e78c31063a05ec0d780130c5a26bc1198821103220f42aa88e9001e05d40378937179a3df432d8d931315016e009805b00660084031818f0042019a042c3852689018e042802100c61eac4c38e6501be00040f081cd0c45021602d8013010a00cc0008021032e0c740c781c70a590216010819100b604640d1817b0002065c009833701be063c0e3831d0f5a3f0c9d1897f130a25f4618895716a22f1c4d781fb1f2647cc0c4837e80b7016c010800b031e019e0008197063a1eb44c38e650bd2083a010c0230041018e009811f0085013e009804f0c8a00045068279042614d404d824905e636fa012c1010cb5008603180ab00020084012405180621e9c9db8d1b0c8e0514028402180421adc03180ab012220ba031c06300421eac4bf8bf3033a049c3e54065809e191450681511b2d018e66d802080b7004c031805880ab050c35a92ab1ad6358421581448087145c267805b276e191c0a28042809f191428b93b7141900860108023802e004a010c023015600840008025a46a367a011c6d500420004027806500ce008c02a87ab004a25fc4be89c914c22acc55a8a77155e565447c40558002008455e8a8715c227a45748a7100aa2b2c5228d890f5a18b41f783e7018a03044bf898512fa270c6188c0316a2326c32c89cf217e17dc0b4883c80cf008400092350f5a25fc6188c93130e39944be8c9b130a2d446018bf3179e004c04b851f009e01940998abd150e2b845748a7115964f0c6c491fd0c5a18249fc83c1255a0f9c05289d680cb013c36a8021000248d43d6897f130a25f46188b51178e324c0338d9f1a460a540128abd00ca2aca033c5190042000491a87ad12fe30c464989871cca2fcc2aa804f02662af45438ae115d229c410d862d15ee06c41e091fd076218a48ed84cb0801013e009804f0042016436a8001246a1eb44be806700f901ee14782931b55019e0108001246a1eb44bf8c311926261c732897d178e22c40098d9f1a4604441b1811515c218b408e40598062038c04c922106be561c0cf404f8042067400980290a2e18640778d4900fe02ec09c813f1e2200ec3ab80710f220dd426f85b28053145c0718099244222041af802f04e208a2010c013004200a401940258a0e004c19b87ab17ee3a4c4bf837106de00945e78bf3116246b43e584ad00b21f0c47f88771f0a0f0c12940298016008607d804f00521eac4bf8c3119261b5410c806700f600043d5897f1862324c4c28b5111622fcc5e7897d00260cdc01191ad0f9e01f40a391fd06de14bc3e580c1095a00845d980590f86001431c916f11fe21dc4b584d5010901ee1918219009e000401487ab12fe30c46498067130e39944be8c9b130a2d445f98bcf019e04cc3e88ae115d229c45658ea1278634447a687271efa476c14b8633174a06da033c00100ce2982014c029009e086400083230f5625fc6188bcf17e6324c0a3807b00cf2af455980671569021624180ca8053004c04c800f8a320c8c0148d5302ae003a041c031064604ec46282fd086e02b406e844f1e2a01ac1fc8f510c2d013e73180ab0016013a033c31d0291013e03380ab0002013c041809f00f21c44316831d1372298c28e87aa809f019c05586d50f5a25f4043804f00fb2b0c0828ae8809f019c3d6898516a225f464d808712fe30c464988b117e602ac36a852b043200040468acb15c229c428687130e2218b402785f707c222744b6807d2b2e05a43df8085107a237c1f8841b057d023610c8149158214342fc8154810f02ac041c01300db145c191813b0f4e03bc3258437061e38041ec40678156018e0188013000209940718099244201ac1ad80dd0b2e4712026d5970cd501162cc859708323d52021c4b9021a)) (q (ReplayFast.packedGroup 6 0x36844d08bf3180a002200fc0010e4a003c39e8011003706740b54019801e146400f80190036003c118801f800223f4010801e804b00243e58cad132e0e144ad8ed4804309ac007c0010042003c0618001012a000439280010012003410185f90a1a0774650826f004a0e343a593e90b36328c4d3836f08024d52012c0090a1a32842fc81dd004a367448b8931134201849fc833b13bd0096004800d0e262d5c32d80b5125d003e00080c30e4a0254010800f0026095400a80110002080c0ea85050c5a0682009c0010069003e000801301860254392800f04fa0164607802a801f000400980210062025419c83232776003c07182290062038c910808280430004004809500521c942f4800f006a145c00980250042060c0d8819d01de352430c807f017604fc09c8757007601c471d8df706c63cfc3fb40298002009413e80950e4a030c6078013005200ae00080090e4a0054008802b071e32b2015c00100121c94008801504aa030c04a862d1a26003c4ca89970be625044ad883d14b21b8c45f84a4804b000400980950e4a00942f4800f00da00d2014c0290069009600080090042060c0d880c3012a18b43928323004a075401a8255002a0044689800f251632b46ce89970bea0e3449889a112b618a437184a30675009600080090026030c392802904aa00540088d9d12962684343912b0fd900860008013012a1c9401085e9001e00d406d809d20ee008c25e9221043e2de47aa40218012000404a802104ae075401a8255001e14442f1808b05b900860008013012a0084061402380a60272010c001001202c44cf81d5006a087400a8694802f3404676839e8027000400488fd003e1c941c58369006a005c13e8013030606c418c877a8027002400088fd0e4a095c009401f80020024392801500223ab200bc001001223f4392816300270ce4878400f800200243928255002238c2006c00104ed0026000819a800b00c400b400381ba06f42b240018046000c0008005001a003c03a80d90f6225f45e38c9b031e004c01281bf0d5604d41cc81f0800700140c8818f001e00340c98001032e35e44be8bc71b8626145a8897f00260cdc00481a3038e18d43438a3d23e63e4c1c780771032208c44588e9003e141c8c78975038a21f41008003018202a49918422803f00140c7800f001a00040cb8d7912fa2f1c004801300360882004c191031e00040cb8d7912fa2f1c6e189871cca326c4bf8009032608cc0c7400d800a003402781a30002003c03a80d90f6a25f45e3823b031e04c45928851130e30ac5aa818b032e05d4020852b0d56292405c806b029e0784064400d801a00040028197063a064400f81a3000a09ec0c7401f801a0014009800f008a05d40c8818f0002065c0d7863f0e360024748818503fa35e42fc89f712f90036009800f000a063c0008197005a08c46bc897d178e0882002c00f0002001418b800d0d6248d2006c00d000a00047508079001e0c5c000923503e6363c581830f07a20e14a97400d800a003c0008013008a48d2002c0390056008400087ad130e30ac0078005003e25f45e3897f17e62f3c3288683001a2af46cf8d2d0e0a0172006c047001a2ada01cc02b004200043d689871856003c002801f12fe2fcc4be8b550c7a000400986ab008a292405c922100d6037418081d9007229c45438aad264207e41e486a50ebe3b0406940398d5602e4524806b029e2f1c01c8047820208d201cc0011cfa29aa017ce151afd00ae002800f0476003c00980258d5618f46f7851f03da084c70a8d9516ee015435183771d820d6a010c00f000a008403a863d0d561d4c2a190b1075e1a82010c04f000900363e787cb048e34b2002c02f001a00143d6897f179e0c344c4882d130a2d445f9800f00422ba45778acb23fa2e1c01c802b004900e69cf85c51dc22a1a015c00114e203942f8910880431eb44bf8bcf061a14ac4be8c9b178e2fcc015804700421eb2015c7ad12fe2fcc8fe8001179e0c342958989105a25f464d8bc7130a300c007865114d62b8c5628dc323ea14147a48ff7018e20841b7833111b620bc724838500722a0403d8089020e040c0159191083e0fca01cc00103e60c8c6c7830e805f00bc36a800d000a1eb44bf8bcf061a14ac5f991fd000229c43d68989105a25fc5e7800f0ca24f0c0d88d9f095a0cc45d9402f8daa003400287ad12fe2f3c186897d178e2fcc8fe812f0f9e1f2c03e85fd1f1a34b414a8dc3104212b432d4025904232dc6cf4005801a1eb44bf8bf3001e0024012800114e247f45778ae90c6a14ac4f48555130a2d444588bcf00260cdc00d8507235a367c88f8975018232dc116832310fa238c5438005038218e40e293211c950096295800f0026006c3d6897d178e25fc5f98bcf001e194428387cf0f961b2c14a91fd1a5a12b40128bb2803714641688b5b0c820d5c0a280bb01a231cc01780b305ea006c44080f0805f09042558cf10299006638d863f22e22c0c04c8039005e14a41be84b3244100360068019009a099c55e404d80b6004c00780450032003400089e915d229c45438aef15961eb44c28b51170e4e7c4c4882d036227b4198804d0082106c0ac954b0cd5013602f85f10099017e4c38e6518463b14518405b803200343d68989105a25f45e38c2300be016c57193c70146) (q (ReplayFast.packedGroup 5 0x346c32385990b2e051425c806a802300040048007030600140d8819d0e4a000c08f80ed00861f2c2f49062800b000400488fd0e4a001c0c18003000a09f40ce8319024e49e2003c0090002001c005801504aa1f2c4ca89410002002404a8e8103b237d2003c0010012001c0ce809500063a040b8817303b21d7c00e8065132a502c12a40078002002447e819d000e1c9407f8003051a049c7464007806e000a002c001001223f41b48e4f00021c9447e838b0006315429982028007000400480030016005412a80df01860014328800704060ce42868d9d122e24c4030821d001e009c0ea87cb1a66396c304899508fe24342548dca801f000419c84dc800f000400480030016005406f80c304aa001c3e5899712b628144cd882d133239944c788ad1172075428380050c6a00cc02b81e311fa09f40c18369063225cc4c981b11cd21dec170800e800f0004001800501be001c0c18001001200340d8800501ea000c06f80c30016095431a801500663a0c47e827d13b60da44cb898f1336256c45c88ad105a28148418973132605f441182e1001e1e8412689fa801f0034000800f002211fc01e812902ba0d3405f856a802316ac1a286e6801f000417782ed068619c4195400580020024001800b002a030c04a800503aa1a5410e82550c6a00cc47e800f085e080c19c8d98801f0004004800d0006002c00a80c3012a00140ea869501be141c12a87cb132e256c50289991cca26544868635030606c45e68f7d1cd21e1412889010e862082002c009001a0004001800b002a037c06182550f96265c4ad8a05131e22b404a8635006623f40028203067209cc2868c8b13fe11fc723812b025a1d0c1954005800200240068003001600cc47e8369002a037c06182550f96265c4ad8a05133620b44c788ad117226544348941012a1554002827d04ae37d40c1831912e6264c0be88230446217c7f340058002002428b8003001600cc47e8369002a1f2c4cc8e65132a21a44a0809504aa008c19181830362001410e804b0f6638ec6fa80fd0bc6076450482ff02da02f40bf810923d231ac0708205047215fc03f8433053d00161918581007d000e0008009000a000c3928035001d0016004800100061c94002800f802a004448540058002003c00180c3000a080c00087250bf218fc38d8e91043a006c030873d10290016112800e8007000439280c300320084001801304aa0054008863500021c9405383630049000e000800900420064101800f0186007c0148255002a18d4001821d24363162001c6c10806000c0024029801e00b4010c0090002006447e8369014e000439288fd003e) (ReplayFast.packedGroup 4 0x48001000e00140ea8003006a00543e58995193e002c3ad88e5082200341018339217500360018167001700240008005006a00543e589991cca263c5e3800700061aac005802f0012000400180070d56001401a80150f96263c5e389991cca002c1ac87250c7a10c4a73834b014239c40c140078012000400281d5000e003400782f1291634b2007c00d002200243e5898f13322f1c73280050006003c005832501d602da008c00100061ad4003800509d210c40c18d95037635642f1832d130603e2006c001000a00d400a40078012000406f8095000a0754001803504aa00541938d13132a263c4cc8941121a21a45e38e650016146400381830362384431485e3065a0384006821d05e2400407e865d017a043c0ec831705fd003600480010006001406f80351a26263c5e389991cca002c28c8007030606c431484f11c22178c35a8431001a01244c1801708e1003604080028017000439282030672388c053400780120004002803503aa344c4ca8941002a095404a80f7000500160018c9500020024002800d000e002c01988fd18b62664732800e801b00140b38002800b0004004800d000a1c940038183012a000c0d8801104060ce413780130a1a003c71d81dd125e0dbc17140138062048c26793b700a2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h56 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z919 u27 27),Z3956,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1731,Z2399⟩,⟨⟨(R u71 Z309 71),Z3486,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z4043,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1874 u5 5),Z2613⟩,⟨⟨Z528,Z3689,Z528,Z528⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2059 u112 112),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u90 Z1526 90),Z2251,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,Z3976,Z962,Z962⟩,Z1763,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3534,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4104,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,(R Z2641 u123 123)⟩,⟨⟨Z577,Z3733,Z577,Z577⟩,(R (R Z1399 u26 26) u27 27),(R u121 Z2104 121),(R u120 Z2783 120)⟩,⟨⟨Z739,Z3882,Z739,Z739⟩,(R u91 Z1578 91),Z2276,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z990,Z3998,Z990,Z990⟩,Z1797,(R u121 Z2522 121)⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4125,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),(R u120 Z2685 120)⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,Z1439,Z2152,Z2818⟩,⟨⟨(R u1 Z800 1),Z3911,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1644 1),(R Z2323 u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z4021,Z1022,Z1022⟩,Z1833,Z2568⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨(R u32 Z1174 32),Z4152,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1994 71),Z2712⟩,⟨⟨(R u70 Z664 70),Z3811,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),(R u120 Z2840 120)⟩,⟨⟨(R Z866 u26 26),Z3933,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1695,(R Z2381 u112 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z929 91),Z3960,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1742,Z2420⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4078,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1880,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z549 u44 44),Z3707,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u91 Z1356 91),(R u57 Z2072 57),Z2759⟩,⟨⟨(R u7 Z706 7),Z3864,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1537 32),Z2258,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z3980,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1774,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3550,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4110,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨Z590,Z3754,Z590,Z590⟩,(R u91 Z1409 91),Z2112,Z2787⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3886,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1590 32),(R (R Z2300 u46 46) u61 61),Z3052⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨Z995,Z4004,Z995,Z995⟩,Z1803,(R u121 Z2529 121)⟩,⟨⟨(R Z446 u26 26),Z3611,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u71 Z1144 71),Z4130,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1965 7),Z2689⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),Z2161,Z2823⟩,⟨⟨Z814,Z3917,Z814,Z814⟩,Z1661,(R Z2328 u125 125),Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1839,Z2577⟩,⟨⟨(R Z500 u27 27),Z3651,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u120 Z1202 120),Z4157,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3820,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),Z2200,Z2845⟩,⟨⟨(R u90 Z876 90),Z3937,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1704,(R u48 Z2385 48),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3313 u96 96) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3966,Z937,Z937⟩,Z1746,Z2425⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3512,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4083,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1886,Z2624⟩,⟨⟨(R Z553 u44 44),Z3713,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2080 57),Z2770⟩,⟨⟨(R u71 Z721 71),Z3874,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,Z2265,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z3988,Z980,Z980⟩,Z1780,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3559,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4114,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨(R Z602 u5 5),Z3759,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u90 Z1416 90),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2792 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3898,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1601 32),Z2304,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,(R (R Z1823 u44 44) u52 52),Z2541⟩,⟨⟨(R u90 Z453 90),Z3616,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),Z2693⟩,⟨⟨(R u6 Z635 6),Z3791,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,(R Z2168 u122 122),(R Z2831 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1676 65),Z2363,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4031,Z1039,Z1039⟩,Z1848,Z2586⟩,⟨⟨Z507,Z3656,Z507,Z507⟩,⟨(R (R Z1237 u26 26) u27 27),Z4165,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,Z2011,Z2736⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1497 32),Z2209,Z2850⟩,⟨⟨Z884,Z3942,Z884,Z884⟩,Z1715,(R u48 Z2389 48),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z3970,Z951,Z951⟩,Z1752,(R Z2431 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4088,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,Z2632⟩,⟨⟨Z569,Z3719,Z569,Z569⟩,(R u32 Z1392 32),(R u121 Z2096 121),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z729 71),Z3878,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1572 91),(R Z2272 u112 112),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z3994,Z986,Z986⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z412 65),Z3589,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1122 7),Z4120,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1946 70),Z2681⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,Z1429,Z2144,Z2797⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3903,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 Z1611 32) u64 64),Z2311,Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3420,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1006,Z4014,Z1006,Z1006⟩,Z1827,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z460,Z3629,Z460,Z460⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R u7 Z1978 7),Z2703⟩,⟨⟨(R u6 Z647 6),Z3805,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1476 u89 89) u125 125),Z2188,(R u120 Z2836 120)⟩,⟨⟨Z845,Z3927,Z845,Z845⟩,(R u65 Z1684 65),(R Z2376 u112 112),Z3199⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3454,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4038,Z1048,Z1048⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨(R u91 Z516 91),Z3663,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u90 Z1312 90),Z2038,Z2745⟩,⟨⟨(R u7 Z691 7),Z3840,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1514 90),(R Z2219 u123 123),(R u120 Z2890 120)⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,Z1724,Z2394,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3957,Z925,Z925⟩,Z1733,Z2401⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4045,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1875 u5 5),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z532,Z3690,Z532,Z532⟩,(R (R u90 Z1321 90) u122 122),Z2064,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1531 u96 96),Z2252,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,Z3977,Z963,Z963⟩,Z1768,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3539,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4106,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),(R Z2642 u123 123)⟩,⟨⟨Z578,Z3735,Z578,Z578⟩,(R u91 (R u90 Z1403 90) 91),(R u121 Z2106 121),Z2784⟩,⟨⟨(R u32 Z742 32),Z3883,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u91 Z1579 91),Z2294,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z163,Z3380,Z163,Z163⟩,⟨Z992,Z4001,Z992,Z992⟩,Z1798,(R u121 Z2523 121)⟩,⟨⟨Z428,Z3602,Z428,Z428⟩,⟨Z1132,Z4126,Z1132,Z1132⟩,Z1952,(R u120 Z2686 120)⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,Z1440,Z2154,Z2819⟩,⟨⟨(R u1 Z804 1),Z3912,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1647 1),(R Z2325 u125 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3430,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4022,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1835,Z2570⟩,⟨⟨Z478,Z3642,Z478,Z478⟩,⟨(R Z1186 u56 56),Z4153,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3816,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,(R Z2196 u59 59),(R u120 Z2841 120)⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1696,Z2382,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3292 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3961,Z931,Z931⟩,Z1743,Z2421⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1881,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3708,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1365 91),(R u57 Z2074 57),Z2760⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1538 32),Z2259,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z3981,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1775,Z2488⟩,⟨⟨(R u1 Z383 1),Z3553,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4111,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1921 6),(R u120 Z2674 120)⟩,⟨⟨Z596,Z3756,Z596,Z596⟩,(R u91 Z1410 91),Z2117,Z2788⟩,⟨⟨(R u32 Z751 32),Z3895,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1593 32),(R (R Z2301 u46 46) u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨Z998,Z4005,Z998,Z998⟩,Z1806,(R u121 Z2531 121)⟩,⟨⟨Z448,Z3613,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4131,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),(R u120 Z2690 120)⟩,⟨⟨(R Z630 u69 69),Z3786,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1452 u61 61),(R Z2164 u122 122),Z2824⟩,⟨⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),Z2360,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z4027,Z1034,Z1034⟩,Z1841,Z2579⟩,⟨⟨(R u91 Z503 91),Z3652,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1210 u96 96),Z4159,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2201,Z2846⟩,⟨⟨Z878,Z3938,Z878,Z878⟩,Z1705,(R u48 Z2386 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z939 91),Z3967,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1748,Z2427⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3514,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1889,Z2626⟩,⟨⟨Z556,Z3715,Z556,Z556⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),Z2771⟩,⟨⟨(R u71 Z723 71),Z3875,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1550,Z2269,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3991,Z981,Z981⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z403 65),Z3581,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4116,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1940 70),(R u120 Z2678 120)⟩,⟨⟨Z607,Z3760,Z607,Z607⟩,(R u90 Z1417 90),(R (R Z2141 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨Z766,Z3900,Z766,Z766⟩,(R u32 Z1608 32),Z2306,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,(R (R Z1824 u44 44) u52 52),Z2547⟩,⟨⟨Z454,Z3618,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4137,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1974 7),Z2697⟩,⟨⟨(R u6 Z638 6),Z3792,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,(R Z2169 u122 122),(R u120 Z2833 120)⟩,⟨⟨(R u65 Z834 65),Z3922,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1679 65),Z2365,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,Z1849,(R Z2588 u122 122)⟩,⟨⟨(R u91 Z510 91),Z3658,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u90 Z1306 90),Z4166,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u48 Z2016 48),Z2738⟩,⟨⟨Z682,Z3833,Z682,Z682⟩,(R Z1506 u26 26),Z2211,Z2858⟩,⟨⟨(R u90 Z886 90),Z3943,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1716,(R u48 Z2390 48),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z3973,Z952,Z952⟩,Z1754,(R Z2432 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4089,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),Z2633⟩,⟨⟨Z574,Z3721,Z574,Z574⟩,(R u32 Z1393 32),(R u121 Z2098 121),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z730 71),Z3879,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1573 91),Z2273,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z3995,Z987,Z987⟩,Z1794,(R u57 Z2505 57)⟩,⟨⟨(R Z417 u89 89),Z3591,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u7 Z1126 7),Z4121,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨Z613,Z3764,Z613,Z613⟩,Z1430,Z2145,Z2804⟩,⟨⟨Z792,Z3904,Z792,Z792⟩,(R (R u32 Z1612 32) u64 64),Z2315,Z3097⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1008,Z4015,Z1008,Z1008⟩,Z1828,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u90 Z463 90),Z3632,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,(R u71 Z1988 71),Z2704⟩,⟨⟨(R u6 Z650 6),Z3806,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2191 u44 44) u59 59),(R u120 Z2837 120)⟩,⟨⟨Z849,Z3928,Z849,Z849⟩,(R u65 Z1685 65),(R Z2377 u112 112),Z3200⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3456,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1860,(R Z2593 u122 122)⟩,⟨⟨(R u91 Z519 91),Z3665,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u120 Z2040 120),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,(R Z2220 u123 123),(R u120 Z2891 120)⟩,⟨⟨Z902,Z3951,Z902,Z902⟩,Z1725,Z2395,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3261 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z926 91),Z3958,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1736,Z2408⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,(R Z1876 u5 5),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z533,Z3692,Z533,Z533⟩,(R u91 Z1353 91),(R u57 Z2067 57),Z2753⟩,⟨⟨(R u7 Z703 7),Z3862,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,Z2253,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u52 52),Z3978,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1769,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3545,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),Z4107,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),(R Z2644 u123 123)⟩,⟨⟨Z579,Z3737,Z579,Z579⟩,(R u91 (R u90 Z1404 90) 91),(R u121 Z2107 121),Z2785⟩,⟨⟨(R u32 Z745 32),Z3884,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1584 u96 96),(R (R Z2297 u46 46) u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z164,Z3382,Z164,Z164⟩,⟨Z993,Z4002,Z993,Z993⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨Z434,Z3603,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1958,Z2687⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,Z1442,Z2156,Z2820⟩,⟨⟨(R u1 Z806 1),Z3915,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1653 1),(R Z2326 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4023,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1836,Z2571⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u120 Z1193 120),Z4155,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),Z2197,Z2843⟩,⟨⟨(R u90 Z873 90),Z3935,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1698,(R u48 Z2383 48),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3295 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z933 91),Z3962,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1744,Z2422⟩,⟨⟨Z315,Z3509,Z315,Z315⟩,⟨(R u6 Z1071 6),Z4080,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1883,(R Z2620 u59 59)⟩,⟨⟨(R Z551 u44 44),Z3710,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 Z2076 57),Z2761⟩,⟨⟨(R u71 Z717 71),Z3868,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1543 32),Z2263,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3982,Z978,Z978⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z385 1),Z3555,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4112,Z1105,Z1105⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨Z599,Z3757,Z599,Z599⟩,(R u91 Z1411 91),Z2126,(R u120 Z2790 120)⟩,⟨⟨(R u48 Z752 48),Z3896,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1595 32),(R Z2302 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z999,Z4006,Z999,Z999⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨(R u90 Z450 90),Z3614,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),(R u120 Z2691 120)⟩,⟨⟨(R Z631 u69 69),Z3787,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1453 u61 61),(R Z2166 u122 122),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),Z2361,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3437,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z4029,Z1035,Z1035⟩,Z1846,Z2580⟩,⟨⟨Z504,Z3653,Z504,Z504⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2004 71),Z2732⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2203,Z2847⟩,⟨⟨(R u90 Z880 90),Z3940,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1707,(R u48 Z2387 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z942 91),Z3968,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1749,(R Z2429 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3515,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4085,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1890,Z2627⟩,⟨⟨Z557,Z3716,Z557,Z557⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u57 Z2083 57),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z726 71),Z3876,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1560 u27 27),(R Z2270 u112 112),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3992,Z982,Z982⟩,Z1784,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z405 65),Z3582,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4117,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1941 70),(R u120 Z2679 120)⟩,⟨⟨Z609,Z3761,Z609,Z609⟩,Z1421,(R (R Z2142 u46 46) u58 58),(R u120 Z2794 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3901,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 Z1609 32) u64 64),Z2307,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,(R (R Z1825 u44 44) u52 52),Z2560⟩,⟨⟨(R u90 Z457 90),Z3619,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u71 Z1155 71),Z4138,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),Z2700⟩,⟨⟨(R u6 Z641 6),Z3801,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2170,(R u120 Z2834 120)⟩,⟨⟨(R u65 Z837 65),Z3925,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1681 65),Z2372,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3445,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4036,Z1043,Z1043⟩,Z1850,(R Z2589 u122 122)⟩,⟨⟨(R u91 Z512 91),Z3660,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u90 Z1307 90),Z4167,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u48 Z2022 48),Z2739⟩,⟨⟨Z686,Z3835,Z686,Z686⟩,(R u90 Z1512 90),Z2214,(R u120 Z2886 120)⟩,⟨⟨(R u90 Z889 90),Z3944,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1721,(R u48 Z2392 48),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z954,Z3974,Z954,Z954⟩,Z1758,(R Z2433 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3528,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4102,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1901 u69 69),Z2636⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,(R u32 Z1394 32),(R u121 Z2100 121),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z732 71),Z3880,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1575,(R Z2274 u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z3996,Z988,Z988⟩,Z1795,(R u121 Z2516 121)⟩,⟨⟨Z421,Z3595,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4122,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1949 70),Z2683⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,Z1433,Z2147,Z2806⟩,⟨⟨(R u1 Z795 1),Z3905,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1613 32) u64 64),Z2317,Z3098⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4018,Z1013,Z1013⟩,Z1830,(R Z2566 u58 58)⟩,⟨⟨(R u90 Z466 90),Z3633,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u32 Z1165 32),Z4150,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u71 Z1991 71),Z2706⟩,⟨⟨(R Z656 u46 46),Z3809,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1478 u125 125),(R (R Z2193 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨Z852,Z3929,Z852,Z852⟩,Z1687,(R Z2378 u112 112),Z3204⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3458,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1866,Z2594⟩,⟨⟨Z522,Z3666,Z522,Z522⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u120 Z2043 120),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3858,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,(R Z2221 u123 123),(R u120 Z2892 120)⟩,⟨⟨Z905,Z3952,Z905,Z905⟩,Z1727,Z2396,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3263 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3959,Z928,Z928⟩,Z1741,Z2419⟩,⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1879,(R Z2617 u52 52)⟩,⟨⟨Z538,Z3696,Z538,Z538⟩,(R u91 Z1354 91),(R u57 Z2070 57),Z2758⟩,⟨⟨(R u7 Z704 7),Z3863,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1536 32),Z2257,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z3979,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1773,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3546,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4108,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),(R Z2645 u123 123)⟩,⟨⟨Z580,Z3739,Z580,Z580⟩,(R u91 (R u90 Z1405 90) 91),(R u121 Z2109 121),Z2786⟩,⟨⟨(R u48 Z746 48),Z3885,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1588 32),(R (R Z2299 u46 46) u61 61),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨Z994,Z4003,Z994,Z994⟩,Z1800,(R u121 Z2528 121)⟩,⟨⟨(R Z442 u26 26),Z3610,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u71 Z1142 71),Z4129,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1962 7),Z2688⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),Z2158,Z2821⟩,⟨⟨(R u1 Z809 1),Z3916,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1655 1),(R Z2327 u125 125),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1031,Z4025,Z1031,Z1031⟩,Z1837,Z2573⟩,⟨⟨(R Z495 u27 27),Z3645,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u120 Z1196 120),Z4156,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3818,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),Z2198,Z2844⟩,⟨⟨Z875,Z3936,Z875,Z875⟩,Z1701,(R u48 Z2384 48),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3301 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z935 91),Z3965,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1745,Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3510,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4081,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1884,Z2623⟩,⟨⟨(R Z552 u44 44),Z3712,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2078 57),Z2762⟩,⟨⟨(R u71 Z720 71),Z3873,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1544 32),Z2264,(R u120 Z2905 120)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z979,Z3987,Z979,Z979⟩,Z1778,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z396 65),Z3557,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4113,Z1110,Z1110⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨(R Z601 u5 5),Z3758,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1415 90),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2791 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3897,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1599 32),Z2303,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z4009,Z1000,Z1000⟩,(R (R Z1820 u44 44) u52 52),Z2537⟩,⟨⟨Z451,Z3615,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),(R u120 Z2692 120)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,(R Z1454 u61 61),(R Z2167 u122 122),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z828 65),Z3920,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1675 65),Z2362,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z4030,Z1037,Z1037⟩,Z1847,Z2583⟩,⟨⟨(R u91 Z506 91),Z3654,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2005,Z2733⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1496 32),Z2205,Z2849⟩,⟨⟨(R u90 Z882 90),Z3941,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1710,(R u48 Z2388 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z3969,Z947,Z947⟩,Z1751,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4087,Z1079,Z1079⟩,Z1892,Z2630⟩,⟨⟨Z563,Z3718,Z563,Z563⟩,Z1375,(R u121 Z2093 121),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3877,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1571 91),(R Z2271 u112 112),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3359,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z3993,Z984,Z984⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z409 65),Z3587,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4118,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1944 70),(R u120 Z2680 120)⟩,⟨⟨Z610,Z3762,Z610,Z610⟩,Z1428,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2796⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3902,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1610 32) u64 64),Z2309,Z3095⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1826,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u90 Z459 90),Z3620,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),Z2701⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2181,(R u120 Z2835 120)⟩,⟨⟨(R Z840 u89 89),Z3926,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u65 Z1682 65),Z2374,Z3198⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1851,(R Z2591 u122 122)⟩,⟨⟨Z513,Z3661,Z513,Z513⟩,(R u90 Z1309 90),(R Z2034 u56 56),Z2742⟩,⟨⟨(R u7 Z688 7),Z3837,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1513 90),(R Z2217 u123 123),(R u120 Z2887 120)⟩,⟨⟨Z894,Z3945,Z894,Z894⟩,Z1722,Z2393,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z3975,Z957,Z957⟩,Z1760,(R u48 Z2444 48)⟩,⟨⟨Z368,Z3531,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4103,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1903 u69 69),Z2639⟩,⟨⟨Z576,Z3724,Z576,Z576⟩,Z1395,(R u121 Z2102 121),(R u120 Z2782 120)⟩,⟨⟨Z735,Z3881,Z735,Z735⟩,Z1576,(R Z2275 u112 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z3997,Z989,Z989⟩,Z1796,(R u121 Z2519 121)⟩,⟨⟨Z422,Z3596,Z422,Z422⟩,⟨(R u7 Z1129 7),Z4123,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),(R u120 Z2684 120)⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,Z1434,Z2150,Z2817⟩,⟨⟨(R u1 Z798 1),Z3906,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1640,Z2320,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4020,Z1019,Z1019⟩,Z1832,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z469,Z3635,Z469,Z469⟩,⟨(R u32 Z1168 32),Z4151,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1993 71),Z2710⟩,⟨⟨(R u70 Z661 70),Z3810,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2194 u44 44) u59 59),(R u120 Z2839 120)⟩,⟨⟨Z858,Z3930,Z858,Z858⟩,Z1693,(R Z2379 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3477,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z4042,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1869,Z2606⟩,⟨⟨Z527,Z3670,Z527,Z527⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u120 Z2049 120),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1525 90),(R Z2222 u123 123),(R u120 Z2893 120)⟩,⟨⟨Z911,Z3955,Z911,Z911⟩,Z1730,Z2398,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
