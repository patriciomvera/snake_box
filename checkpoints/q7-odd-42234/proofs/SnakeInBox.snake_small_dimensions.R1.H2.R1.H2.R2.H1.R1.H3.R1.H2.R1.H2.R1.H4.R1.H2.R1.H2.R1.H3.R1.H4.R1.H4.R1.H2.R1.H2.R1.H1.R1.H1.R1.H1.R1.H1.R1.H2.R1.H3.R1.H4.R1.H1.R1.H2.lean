import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (lf 6912598055) (lf 127007486173379) (lf 13134568224772871192612)) (node (node (lf 1302663) (lf 14630821978) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 16040714443) (lf 69826438291535)) (node (node (lf 963853893275631750) (lf 1916945) (lf 963853893275631750) (lf 963853893275631750)) (lf 170427658059798) (lf 136903762043093) (lf 2089087)) (node (node (lf 4228112411) (lf 119860995244116) (lf 4228112411) (lf 4228112411)) (lf 8523341855) (lf 12913148743045081579550) (lf 3211553))) (node (node (node (lf 73733) (lf 3359091) (lf 73733) (lf 73733)) (lf 10920688686960707141640) (lf 972888033719779464) (lf 131407143526599)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 6107619411) (lf 140203773452495)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 16711884953) (lf 17249067257)) (node (node (lf 8191210140627843104918) (lf 15705260122) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4765294659) (lf 140202699579599) (lf 3391797))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 1053955576194228418) (lf 6778593321)) (node (node (lf 46732801122323) (lf 15301640199) (lf 46732801122323) (lf 46732801122323)) (lf 483379) (lf 51132995624981) (lf 1153052362329948336)) (node (node (lf 120407194820755) (lf 139649252048936) (lf 120407194820755) (lf 120407194820755)) (lf 4094074925) (lf 68725718605909) (lf 3482023)) (node (node (lf 11208532131) (lf 138555109113976) (lf 11208532131) (lf 11208532131)) (lf 46734143692867) (lf 17248788641) (lf 3375425))) (node (node (node (lf 1286277) (lf 1187973) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 14832738501) (lf 15906726093)) (node (node (lf 7822122132367603810436) (lf 12080021521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464594523139899412) (lf 1761367) (lf 140754200232120)) (node (node (lf 10537361557) (lf 125356808634426) (lf 10537361557) (lf 10537361557)) (lf 1135011022429913260) (lf 139103053766813) (lf 3293455)) (node (lf 99517413499043) (lf 7822338331541218279556) (lf 15369789635) (lf 3424597)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 8486430125394151096454) (lf 129757741858980)) (node (node (lf 1695903) (lf 15436128358) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 1712209) (lf 17114718443)) (node (node (lf 18143619768341) (lf 16912449553) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280873) (lf 14564384921) (lf 1720444884026638398)) (node (node (lf 6375858207) (lf 136353669906516) (lf 6375858207) (lf 6375858207)) (lf 139650796044462) (lf 17114587355) (lf 3162407))) (node (node (node (lf 1122437) (lf 3539315) (lf 1122437) (lf 1122437)) (lf 97318121824393) (lf 50032947060803) (lf 1071983720075411622)) (node (node (lf 3422773267) (lf 12080021511) (lf 3422773267) (lf 3422773267)) (lf 3288719401) (lf 14430150867) (lf 16040960209)) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844221082) (lf 51133398278171) (lf 2105597)) (node (node (lf 10625473221738958618640) (lf 126459138850916) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 97322144410151951708749891) (lf 14967087313) (lf 3522869))) (node (node (node (lf 6198790635083801870468) (lf 3359103) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361715875) (lf 5167996997) (lf 131407411765419)) (node (node (lf 83417800140907063963435012) (lf 1916935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840787) (lf 1531270608053633044) (lf 811059)) (node (node (lf 981871590655615122) (lf 117659824472116) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107741) (lf 68725718556749) (lf 3178761)) (node (lf 12013854883) (lf 55531042054213) (lf 1153043565163249824) (lf 3522881))) (node (node (node (lf 1679517) (lf 11275378728) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 5302214727) (lf 130307900350637)) (node (node (lf 1237015) (lf 13422362641) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 1540282755446259734) (lf 208915598770268)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 16980353229) (lf 3227927)) (node (lf 125905692598437) (lf 8412670172896167501956) (lf 15504007331) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 1035923583082487942) (lf 40136939708425) (lf 1892455)) (node (node (lf 139273) (lf 16644087928) (lf 139273) (lf 139273)) (lf 11879702699) (lf 14027432137) (lf 16040911055)) (node (node (lf 1261025489527668744) (lf 92369177608216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136351858458792) (lf 14564368585) (lf 140754603065534)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 4094042145) (lf 14967038111) (lf 3457321))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 101716705222793) (lf 129206509478091) (lf 8121016421)) (node (node (lf 12013707411) (lf 13422362631) (lf 12013707411) (lf 12013707411)) (lf 11879702697) (lf 14698602707) (lf 16040730801)) (node (node (lf 10404369013426366930962) (lf 116559507521576) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1548349) (lf 12765570287405265141786) (lf 3195139)) (node (node (lf 725166411895472272) (lf 139653278580836) (lf 725166411895472272) (lf 725166411895472272)) (lf 15235326147) (lf 17248805081) (lf 3506487))) (node (node (node (lf 368657) (lf 3539327) (lf 368657) (lf 368657)) (lf 1053937981860438178) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 99516339626131) (lf 16912449543) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 117112149942421) (lf 1859763)) (node (node (lf 4093878299) (lf 15704948788) (lf 4093878299) (lf 4093878299)) (lf 103916399665325) (lf 14832853205) (lf 3244301)) (node (lf 55528894275619) (lf 125907571876035) (lf 1859683) (lf 3342661))) (node (node (node (lf 385041) (lf 12483338298) (lf 385041) (lf 385041)) (lf 12685025453) (lf 7449731143) (lf 15906676941)) (node (node (lf 5838659603) (lf 14362001425) (lf 5838659603) (lf 5838659603)) (lf 846777897163571364) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 14832607389) (lf 119860189937736) (lf 14832607389) (lf 14832607389)) (lf 516127) (lf 9298154428528259072156) (lf 3490073)) (node (lf 8412490009117514285188) (lf 56630687883331) (lf 7315693667) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 110514274869385) (lf 7449927719)) (node (node (lf 1319057) (lf 17046741118) (lf 1319057) (lf 1319057)) (lf 11745452199) (lf 5839167571) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455804051498) (lf 119311307448473) (lf 141304359002361)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 1441185969645944864) (lf 140202699612375) (lf 3178801))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 828759099802157192) (lf 120410416439491) (lf 8121016361)) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 434227) (lf 14698569875) (lf 17248690353)) (node (node (lf 102814874558611) (lf 126455112319016) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 990912328639266970) (lf 3326211)) (node (node (lf 6644080675) (lf 139653412798566) (lf 6644080675) (lf 6644080675)) (lf 14161633475) (lf 14832836817) (lf 3440955))) (node (node (node (lf 9887797121271134814212) (lf 1106053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 15906480331) (lf 68726792429613)) (node (node (lf 117108525703317) (lf 10200743953) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 990910679573217428) (lf 3080313)) (node (node (lf 4093878293) (lf 109963645616186) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 121510733455565) (lf 3162383)) (node (lf 88255274378863047984037892) (lf 117111747322053) (lf 6913024067) (lf 3244363))) (node (node (node (lf 9961593105864873607174) (lf 14228168788) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 14966989007) (lf 139104127590605)) (node (node (lf 118207768879251) (lf 15301640209) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163456660) (lf 999917878962077846) (lf 140754468831420)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 8523341883) (lf 69825364451407) (lf 3244315)) (node (lf 3154452519) (lf 127007083520195) (lf 55531981545509) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (lf 88859811084653856798556166) (lf 127008023044291) (lf 125909316706469)) (node (node (lf 1433735) (lf 15301640197) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 14966972615) (lf 69826438291503)) (node (node (lf 963857191877664902) (lf 1917073) (lf 963857191877664902) (lf 963857191877664902)) (lf 170428463366166) (lf 119311441764505) (lf 210015244632158)) (node (node (lf 6375596059) (lf 125358553464916) (lf 6375596059) (lf 6375596059)) (lf 140200551866543) (lf 12913288357382577569822) (lf 3277089))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (lf 97318121824421) (lf 972891882211819656) (lf 131407143526567)) (node (node (lf 1812111379) (lf 10201653272) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 5839151171) (lf 140203773452463)) (node (node (lf 7969822190145161560200) (lf 15704719384) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 136903761928345) (lf 2105599)) (node (node (lf 1318945) (lf 136354072559706) (lf 1318945) (lf 1318945)) (lf 5033730115) (lf 140202699579551) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 1053962173398221003) (lf 8120770601)) (node (node (lf 46731190542357) (lf 15301927012) (lf 46731190542357) (lf 46731190542357)) (lf 417827) (lf 51132995510293) (lf 140753461969072)) (node (node (lf 120409073901723) (lf 102266661453876) (lf 120409073901723) (lf 120409073901723)) (lf 4094074909) (lf 51133398294557) (lf 3514795)) (node (node (lf 11476967587) (lf 139654620758136) (lf 11476967587) (lf 11476967587)) (lf 46734412128323) (lf 14564335777) (lf 3408193))) (node (node (node (lf 1417349) (lf 10200743941) (lf 1417349) (lf 1417349)) (lf 7315234853) (lf 15906480325) (lf 15906726061)) (node (node (lf 7822230218758660702340) (lf 12080783412) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136010772) (lf 1540282755446358086) (lf 16711876792)) (node (node (lf 12684861595) (lf 126456320278586) (lf 12684861595) (lf 12684861595)) (lf 1135011022429913244) (lf 14832804045) (lf 3326223)) (node (lf 125905692565667) (lf 8412634141899923931268) (lf 15369789603) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (lf 127005338427555) (lf 8486466157489772093574) (lf 125909249589412)) (node (node (lf 1695919) (lf 1916933) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 14027448521) (lf 16040943823)) (node (node (lf 1261025489527685140) (lf 16912621692) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280857) (lf 136903762043081) (lf 1720444884026638398)) (node (node (lf 86441664369572614550798358) (lf 138552693194836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139650796044446) (lf 14967070879) (lf 3227943))) (node (node (node (lf 1220741) (lf 3252619) (lf 1220741) (lf 1220741)) (lf 101716168335497) (lf 1486230763086635074) (lf 127008761233574)) (node (node (lf 5570256915) (lf 12080701492) (lf 5570256915) (lf 5570256915)) (lf 3288703017) (lf 14698586323) (lf 16040960177)) (node (node (lf 50031738707987) (lf 98967321215016) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 2105593)) (node (node (lf 10805829789) (lf 15705342052) (lf 10805829789) (lf 10805829789)) (lf 13356277955) (lf 17248805085) (lf 3359031))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167055019) (lf 7315497035) (lf 1071986469458690250)) (node (node (lf 86321931657363) (lf 1917063) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 12544200348022960848916) (lf 679987)) (node (node (lf 1286173) (lf 119858847760436) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 68725718556701) (lf 3227913)) (node (lf 8338730055520019054755) (lf 55531042086981) (lf 1153043565163184288) (lf 3547567))) (node (node (node (lf 1679533) (lf 12080021509) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 6375989323) (lf 139104127639757)) (node (node (lf 2080579607) (lf 13422960712) (lf 2080579607) (lf 2080579607)) (lf 103916265447573) (lf 12617996332616565440534) (lf 208915598770236)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 516155) (lf 16980353181) (lf 3277079)) (node (lf 125906229469349) (lf 1630279) (lf 15772442819) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 1035923583015338118) (lf 12101424440460528091144) (lf 7449927779)) (node (node (lf 270353) (lf 16912449541) (lf 270353) (lf 270353)) (lf 11879702695) (lf 1712333) (lf 16040911023)) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (lf 136351858458776) (lf 16711885013) (lf 140754602934462)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 1441185969645944864) (lf 17114587343) (lf 3162411))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 792726454291169416) (lf 120410282221763) (lf 6913040457)) (node (node (lf 14161191059) (lf 13422878792) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 14430134467) (lf 17248919761)) (node (node (lf 87421711769747) (lf 117659019165736) (lf 87421711769747) (lf 87421711769747)) (lf 4094124085) (lf 999920078253867210) (lf 3219847)) (node (node (lf 1335331) (lf 15705358438) (lf 1335331) (lf 1335331)) (lf 13624729795) (lf 14967054497) (lf 3522871))) (node (node (node (lf 630801) (lf 57349) (lf 630801) (lf 630801)) (lf 1053944579064430763) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 117108525670547) (lf 16912539772) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 121510330671253) (lf 1728691)) (node (node (lf 6241361947) (lf 136351522422836) (lf 6241361947) (lf 6241361947)) (lf 103916399665309) (lf 14832853197) (lf 3260685)) (node (lf 29140078370853) (lf 117111747289283) (lf 6913040483) (lf 3457353))) (node (node (node (lf 647185) (lf 13422362629) (lf 647185) (lf 647185)) (lf 15906250925) (lf 7449862223) (lf 15906676909)) (node (node (lf 5838725143) (lf 14362484822) (lf 5838725143) (lf 5838725143)) (lf 846777897163571348) (lf 999917878962176198) (lf 141304224653533)) (node (node (lf 8117414157133615939732) (lf 125357748158536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1040447) (lf 1826911) (lf 3522841)) (node (lf 8412526040113556504708) (lf 56630687948871) (lf 6778806309) (lf 3359067)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 26940786663433) (lf 119311039013061) (lf 61029808365639)) (node (node (lf 1450129) (lf 1187847) (lf 1450129) (lf 1450129)) (lf 12819226795) (lf 6107603027) (lf 131407411994831)) (node (node (lf 7969714099905612644488) (lf 117657945423896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051482) (lf 136903762026649) (lf 17249067261)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 175926021586976) (lf 122610245099679) (lf 3211569))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 129207314800843) (lf 6912811049)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 8043744303020015894674) (lf 140753462198480)) (node (node (lf 120407060603027) (lf 15704850472) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 999919527894007962) (lf 3350935)) (node (node (lf 3422871587) (lf 16644915320) (lf 3422871587) (lf 3422871587)) (lf 15235375299) (lf 17248788697) (lf 3522875))) (node (node (node (lf 1286289) (lf 139269) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 14027432133) (lf 1639370194458083372)) (node (node (lf 117110136316053) (lf 10201735192) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674136125476) (lf 972894631594852500) (lf 141303956054201)) (node (node (lf 6241361941) (lf 116560715481146) (lf 6241361941) (lf 6241361941)) (lf 139100905971885) (lf 139103053766869) (lf 3211535)) (node (lf 95119098552483) (lf 125907840344261) (lf 6913024035) (lf 3342667))) (node (node (node (lf 1302673) (lf 14362001413) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 16040730831) (lf 139104127590573)) (node (node (lf 118208171548823) (lf 15302008932) (lf 118208171548823) (lf 118208171548823)) (lf 4228276247) (lf 999917328870719638) (lf 140754468700348)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 69825364451359) (lf 3277083)) (node (lf 6912548903) (lf 118211393167559) (lf 7315693637) (lf 3195229))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (lf 96218610196643) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 1695879) (lf 15301910628) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 16040714439) (lf 1648378493358686254)) (node (node (lf 963857191810515078) (lf 16643981329) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396149972701069334) (lf 14564384969) (lf 210015244632126)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (lf 140200551866527) (lf 14967070935) (lf 3178789))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (lf 101716168335525) (lf 972891882211803272) (lf 130857387704518)) (node (node (lf 3422724115) (lf 11274616839) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 6107586627) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 102816351084699) (lf 9150562459341049888920) (lf 17249050873)) (node (node (lf 2214846489) (lf 138553095848026) (lf 2214846489) (lf 2214846489)) (lf 6644342851) (lf 9371950412022486253726) (lf 3473717))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167038635) (lf 1053962173398212802) (lf 131407546245323)) (node (node (lf 46732801155093) (lf 15435874311) (lf 46732801155093) (lf 46732801155093)) (lf 417811) (lf 1531274456545771588) (lf 140753327751344)) (node (node (lf 120409073868947) (lf 109963242962996) (lf 120409073868947) (lf 120409073868947)) (lf 8389107765) (lf 68725718605901) (lf 3547567)) (node (node (lf 12013838499) (lf 139654889193596) (lf 12013838499) (lf 12013838499)) (lf 55531042021443) (lf 1153043565163249872) (lf 3440961))) (node (node (node (lf 1679493) (lf 10201636888) (lf 1679493) (lf 1679493)) (lf 7315365933) (lf 15906611405) (lf 139104127639781)) (node (node (lf 7822230220957683957892) (lf 12482723857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447603) (lf 1540282755446358038) (lf 140754200232120)) (node (node (lf 14832345243) (lf 15704997946) (lf 14832345243) (lf 14832345243)) (lf 1135011022429847708) (lf 16980353237) (lf 3227925)) (node (lf 125906229436579) (lf 8412670170696942895236) (lf 15772475619) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 783718705347707014) (lf 8486466157489704943750) (lf 1062975421309026468)) (node (node (lf 927837191354318982) (lf 1917061) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 1712335) (lf 16040943791)) (node (node (lf 1261021641035644936) (lf 17046683665) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614182553) (lf 119311441666201) (lf 141304358756543)) (node (node (lf 10805829787) (lf 139652204838996) (lf 10805829787) (lf 10805829787)) (lf 139650795946142) (lf 14967038159) (lf 3309863))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (lf 101716705222821) (lf 1486237360290627659) (lf 130857387475110)) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (lf 11215841098488869093392) (lf 14295916739) (lf 17248936145)) (node (node (lf 10404224882845128286226) (lf 102265856147496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846779546229620890) (lf 12765570287955625000986) (lf 3162371)) (node (node (lf 10805829785) (lf 136354743648356) (lf 10805829785) (lf 10805829785)) (lf 13624713411) (lf 14967087265) (lf 3408183))) (node (node (node (lf 7379454313395251101828) (lf 3408255) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167022243) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 99516071190675) (lf 16643981319) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 1531274456545656852) (lf 203416228479026)) (node (node (lf 2214830107) (lf 125356405981236) (lf 2214830107) (lf 2214830107)) (lf 68723570810909) (lf 12839352759550854397980) (lf 3178765)) (node (lf 1351717) (lf 97926681079912863791333380) (lf 1153043564894748832) (lf 3391811))) (node (node (node (lf 918828892453732484) (lf 12080685108) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218155) (lf 7449731147) (lf 139104127639725)) (node (node (lf 47830836387863) (lf 14227767313) (lf 47830836387863) (lf 47830836387863)) (lf 101716973625493) (lf 119311441748167) (lf 208915598639164)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 8523341883) (lf 139103053717709) (lf 3375385)) (node (lf 125906229502117) (lf 47833655337027) (lf 15772442787) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 114912455614661) (lf 6913024039)) (node (node (lf 401425) (lf 16912523388) (lf 401425) (lf 401425)) (lf 12819243183) (lf 1712329) (lf 17114718415)) (node (node (lf 101715631349911) (lf 102264782405656) (lf 101715631349911) (lf 101715631349911)) (lf 136351858360472) (lf 14564368537) (lf 1153061708313116862)) (node (node (lf 10671579287) (lf 15705227350) (lf 10671579287) (lf 10671579287)) (lf 175926021685296) (lf 17114587295) (lf 3260715))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (lf 828755251310133384) (lf 129206375243971) (lf 6913040425)) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 14430134419) (lf 17248919729)) (node (node (lf 102815008792731) (lf 119858042454056) (lf 102815008792731) (lf 102815008792731)) (lf 8389107771) (lf 999920078253867162) (lf 3227907)) (node (node (lf 2617548835) (lf 136354877866086) (lf 2617548835) (lf 2617548835)) (lf 14161600707) (lf 17248805073) (lf 3359035))) (node (node (node (lf 368669) (lf 1105925) (lf 368669) (lf 368669)) (lf 1417261) (lf 13758980293) (lf 1941613)) (node (node (lf 117110136283283) (lf 17046683655) (lf 117110136283283) (lf 117110136283283)) (lf 837768498751226002) (lf 990910679573217476) (lf 15168323762)) (node (node (lf 2214830101) (lf 138550545711156) (lf 2214830101) (lf 2214830101)) (lf 139100906021045) (lf 16980353243) (lf 3293453)) (node (lf 55528894308389) (lf 125907840311491) (lf 6778806339) (lf 3162443))) (node (node (node (lf 385055) (lf 13422862408) (lf 385055) (lf 385055)) (lf 12684992677) (lf 14027448523) (lf 16980484301)) (node (node (lf 84023517438318590189256710) (lf 14630469649) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 828761849185206420) (lf 999917878962176150) (lf 141304224653501)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 8523341871) (lf 52232909938767) (lf 3162395)) (node (lf 1368103) (lf 113812943986883) (lf 59930162520133) (lf 3391835)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670247) (lf 972891882211819716) (lf 61029808365607)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 16040452267) (lf 5704933443) (lf 131407411994799)) (node (node (lf 7969822190145161576596) (lf 119856968712216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455803985946) (lf 16711885001) (lf 17249067261)) (node (node (lf 14966579351) (lf 125358956118106) (lf 14966579351) (lf 14966579351)) (lf 175925887369248) (lf 140202699612367) (lf 3260721))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (lf 1342097980676988962) (lf 129207314768067) (lf 8121000009)) (node (node (lf 29138736029715) (lf 14630469639) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 1744981) (lf 140753462198448)) (node (node (lf 120409073885339) (lf 136350717116456) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860077) (lf 1810525) (lf 3416479)) (node (node (lf 6644097059) (lf 16913350780) (lf 6644097059) (lf 6644097059)) (lf 8338874188302428700867) (lf 14832836769) (lf 3277117))) (node (node (node (lf 1417361) (lf 1187845) (lf 1417361) (lf 1417361)) (lf 3288703013) (lf 14832771277) (lf 15906726117)) (node (node (lf 117110136348821) (lf 11274616849) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136125460) (lf 990909030104334484) (lf 17181909208)) (node (node (lf 6241624093) (lf 117660227125306) (lf 6241624093) (lf 6241624093)) (lf 139100905971869) (lf 121510733455517) (lf 3244303)) (node (lf 99517145063587) (lf 125908377215173) (lf 15504023779) (lf 3375445))) (node (node (node (lf 1433745) (lf 14362386518) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 118208171532435) (lf 15435874321) (lf 118208171532435) (lf 118208171532435)) (lf 170428463464486) (lf 14564384981) (lf 139104060407996)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 69825364418639) (lf 3522847)) (node (lf 3154436131) (lf 127007486189767) (lf 7315693605) (lf 3277149))))) (node (node (node (node (node (lf 548883) (lf 3342687) (lf 548883) (lf 548883)) (lf 127004935774371) (lf 7896134315035445444742) (lf 129757741859012)) (node (node (lf 1433759) (lf 15435874309) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 16040845519) (lf 16040943847)) (node (node (lf 1253401) (lf 16644186232) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 16711885015) (lf 210015244501054)) (node (node (lf 6375596055) (lf 15705210964) (lf 6375596055) (lf 6375596055)) (lf 105015844126878) (lf 14967070927) (lf 3227941))) (node (node (node (lf 565253) (lf 3506547) (lf 565253) (lf 565253)) (lf 101716705222823) (lf 1663051) (lf 130857387704486)) (node (node (lf 1812127763) (lf 11275395112) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 6107586579) (lf 17248936173)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 1794139) (lf 17249050873)) (node (node (lf 2214830105) (lf 139652607492186) (lf 2214830105) (lf 2214830105)) (lf 5033746499) (lf 14967087321) (lf 3506485))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 1679437) (lf 130307900137643)) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 1531274456545771540) (lf 811091)) (node (node (lf 837756402579759250) (lf 116560312827956) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107757) (lf 68725718605853) (lf 3383707)) (node (lf 11476983971) (lf 46734412161093) (lf 999920078052524192) (lf 3473729))) (node (node (node (lf 1417373) (lf 11274616837) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 7822230220957885309060) (lf 12483436602) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 101716973740197) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 1135011022027194524) (lf 14832803997) (lf 3277077)) (node (lf 99517413531813) (lf 8412670172895966150788) (lf 15504007363) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 1035920284480454790) (lf 1646665) (lf 129757741613220)) (node (node (lf 1187857) (lf 16643981317) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 14027432137) (lf 17114718439)) (node (node (lf 1261025489527685128) (lf 17046839422) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716906541208) (lf 136903762043033) (lf 140754603065566)) (node (node (lf 10805829783) (lf 119861129461846) (lf 10805829783) (lf 10805829783)) (lf 4228358177) (lf 17114587351) (lf 3408169))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (lf 97318121808009) (lf 120410416455883) (lf 1071983720075411622)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 11879702701) (lf 14295916691) (lf 17248936113)) (node (node (lf 10404368998033204142098) (lf 109962437656616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855786745484361882) (lf 12765561280206010400794) (lf 3187075)) (node (node (lf 10805813401) (lf 138553766936676) (lf 10805813401) (lf 10805813401)) (lf 14161584323) (lf 14967054545) (lf 3424567))) (node (node (node (lf 237585) (lf 3441023) (lf 237585) (lf 237585)) (lf 837765199746654370) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 117108257235091) (lf 16644104312) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 119311307530389) (lf 1859795)) (node (node (lf 1946378261) (lf 126455917625396) (lf 1946378261) (lf 1946378261)) (lf 95509714816837451367415836) (lf 12839492372788972978204) (lf 3195149)) (node (lf 29139809902627) (lf 117111478853827) (lf 1153042465383121056) (lf 3195205))) (node (node (node (lf 253969) (lf 12482723845) (lf 253969) (lf 253969)) (lf 11879686309) (lf 6375989319) (lf 16980484325)) (node (node (lf 5838675991) (lf 14228267092) (lf 5838675991) (lf 5838675991)) (lf 103915996881045) (lf 122610110881991) (lf 1711436585126035516)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 516143) (lf 139103053717661) (lf 3408153)) (node (lf 6641602578041397330052) (lf 56630687899719) (lf 1876069) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 119310502125765) (lf 7449927751)) (node (node (lf 1187977) (lf 17046683653) (lf 1187977) (lf 1187977)) (lf 16040468655) (lf 1728595) (lf 17114718383)) (node (node (lf 101715631349897) (lf 109961363914776) (lf 101715631349897) (lf 101715631349897)) (lf 1531963) (lf 136903762026697) (lf 140203706269886)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (lf 175926021685280) (lf 122610245099727) (lf 3309867))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (lf 828759099802173576) (lf 129207314784459) (lf 8121016393)) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 14698569923) (lf 15906513073)) (node (node (lf 120407194837147) (lf 125355600674856) (lf 120407194837147) (lf 120407194837147)) (lf 33539064504365) (lf 999920078253801626) (lf 3260675)) (node (node (lf 2885984291) (lf 138553901154406) (lf 2885984291) (lf 2885984291)) (lf 15235342531) (lf 17248805025) (lf 3391803))) (node (node (node (lf 630829) (lf 1089543) (lf 630829) (lf 630829)) (lf 3288703019) (lf 14832738507) (lf 68726792429645)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 8117540287063797563540) (lf 2039929)) (node (node (lf 6241394717) (lf 139650057355316) (lf 6241394717) (lf 6241394717)) (lf 139100906021037) (lf 14832853149) (lf 3326221)) (node (lf 55528894341157) (lf 125908377182403) (lf 6778806307) (lf 3195211))) (node (node (node (lf 647199) (lf 14227767301) (lf 647199) (lf 647199)) (lf 15906218149) (lf 14027448519) (lf 16980484269)) (node (node (lf 87421443301523) (lf 14630920282) (lf 87421443301523) (lf 87421443301523)) (lf 846776247694688404) (lf 972895731106496662) (lf 140754468831452)) (node (node (lf 2214846491) (lf 15705112648) (lf 2214846491) (lf 2214846491)) (lf 8523341855) (lf 69825364451415) (lf 3195163)) (node (lf 2751782947) (lf 118210990497987) (lf 59930162520101) (lf 3440987)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 3288670245) (lf 936859236700815496) (lf 13208364209366475784230)) (node (node (lf 1204243) (lf 1187975) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 5704933395) (lf 140203773485263)) (node (node (lf 7969822186296669536392) (lf 125354526933016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 14564270233) (lf 17249067257)) (node (node (lf 14966841503) (lf 126458467762266) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 140202699612319) (lf 3375413))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 981897982156300482) (lf 8120999977)) (node (node (lf 46730922074131) (lf 14630838362) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 51132995625029) (lf 130857723101360)) (node (node (lf 102815008776339) (lf 138549740404776) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860061) (lf 51133398294605) (lf 3449251)) (node (node (lf 6644129827) (lf 17047568510) (lf 6644129827) (lf 6644129827)) (lf 1613893) (lf 17248788689) (lf 3350935))) (node (node (node (lf 1679505) (lf 1089553) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 15906513101) (lf 16980484331)) (node (node (lf 6641530511650192507012) (lf 11275477032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387137825643986964) (lf 990910679573102740) (lf 17181909176)) (node (node (lf 10805813403) (lf 119859250413626) (lf 10805813403) (lf 10805813403)) (lf 851282596235411612) (lf 139103053766861) (lf 3260687)) (node (lf 125905424130211) (lf 125908377247941) (lf 15772459235) (lf 3391829))) (node (node (node (lf 1695889) (lf 14630469637) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 14966972619) (lf 1957999)) (node (node (lf 711652314142883974) (lf 15436226662) (lf 711652314142883974) (lf 711652314142883974)) (lf 170428463464470) (lf 119311441764553) (lf 1153060608667254972)) (node (node (lf 2080595991) (lf 117661971955796) (lf 2080595991) (lf 2080595991)) (lf 8523341871) (lf 69825364418591) (lf 3178785)) (node (lf 6912532515) (lf 127008023060679) (lf 6778560549) (lf 3342685))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb043a187b105fd2d5630388fa96a703bc2724b5185720b725a7c7dd169b03bc3a387e709c92d165a282dc9697027404d86890cbe1b025a4c67f0d7d2d1e24c84c4968b216c3cf4b4386121b7a5a0c499098d206e04e80970c82206a59fc5550df51f26220853a8e8b1d143e44b3d85820bfa59dc0ef16730dac17f4b378e521bda3d5c7ab10961db259ac89b10ba023c05f80c313c52cce1b983028823139c208810c8e6320f439849e593ca01e2598c3eb09cd2cbe07784e6965b19f435f4b2b85720bfa547c0c5151d2ca61998396964f0aec19982da9463027404d871b14612c963a680588e5f126406284c68e5b1cbc3964b2387de138a590c3450dd92c7e06282dc9037107c475476180f21a143b0880510352c7641d87d486c70eb422a83e686c30d8c0338360963712ac29a4b198df61be42b78aae962f20fc3a3884913b12b062498ac0962b02dc07f4b138d26082c3134b11942a10fa577c40515dd2c3e232806d0ad619f2586c46107c12c2e00d84030c4a18ac349820c9613141c4c84b078a3a141c4b74b0588c20f9a581c6930d852c0604c809d11e6141c2e64aff805a00bc43a863b0c8222244428afd8bba182a57dc043022127c64f889750c8224e24f8c6330c6a24ba2b0c56113e12be628f85cc95ef0ff43124af58d8a2bce14b86ba95e3081411a4aef8d221892576c6550c0d2bae16589fa95d30f7426f4ae7850a0e6a572c27500d92b8e1b9870495c317440fa862695bf0c2c3704add86161b7a56dc5e50c492b663748ad7948e20fa568c689142d2ace1b9870694ef28ec2714a5f90661faa52ac9f509c5216e42587e6882703bc20948358bbe1b52400c02500460ae452f47d383d61dc62ef87418cba1822209c0e915a2223c0758ad70825122641d8800882721ec013802300421b644178835106e1cf43a087430fbe1f4c3b881110346216c44b858f14e22acc43b85050992133443984970a7a13ec2e583eb0912104a42dc6d9105e1cf43ef882d0e8e21243d5887b06e6295453b86cb10ee28d442d4ad795a203ac074888f10f6009c01186d9105a20bc3a3873d0f5621243ef8ad709fa21dc2648a350d96216c391889690b7216c42983730e0a1c1c17e84730b020a343b1c8070e7701e439d876295af223c36c882f0e7a1f7c4168747109221ec559889706e62b5a559ca71156621da56bcab314ee21da568c0ef15a12b5619d831a95a7141c36e4ab189622ac2568ca2f10f52b3e1d584089567009c0118ab2959b0d5437e4acb828a0cba564c67100d92b1e32e86be958b1a043814ac387ba181a560c6710d892abe33a8aae939b27343d14abf939a1f8255ec5a115771a843874ab987fe189255bc29f01192ad63e187a190861e82559c4c9146a125c43f8ab18b0a13d2557c67700d92ab6404877095570f743054aa987fe13e2553c3d909a92a963d5884b0f811cfe39f883095471864382477590761dd2550c19f07192a7e38384730e092a7619886fa95370b2c1944a9980f204bc3ad8777907a1dda524c6d914921c1a54bc4e308e21c0a54ac35506512a4e0138023151d2a460f58608951f12642644a8d866a1bb23c8c7410f212a2e366879f109620821e9c3d309a92a2633d806c950f1a3c3884a8590862102541ca470f3d28d6013802314692a0628086dc94ff142c36e4a7d93ba1e7a53dc50714f31c8436e4a7789521c1c27e8a758ae613d2539c505092a1732538c4a909fa163c27a4a55804e008c416882f0e8e1cf442487df099221dc25484fd09ea15cc2c78a5494df29ac3d54a6d895213f427a4a6589562992535c74714d320b436c4a6786660c62532c5510a69298e3ad868300f11ea63a287a894c3296c3ef4a5f85be29763d08a5b8e7a296641786d894af292436c4a558e0e225a529c7430fc529463f18a4f90121e9a526c8430fbd292e18486e2949320b4523c84b109129162cc84fa8f1720ac3c547b58e8e1ed2521c2bb1483009401182de94670ffc5194a3f87ba109251ec6650df128ee3f58833109d28e61ff862a946f12842ba83f309c528d624d84c8946712a427f84f694631a3c3614a2f8a0e28b639586dc94570ffc285862b0d9e13da3cac8190f2928a615d833b05b5285622b8a14944f12a428084f4944b0ae4424884f0e8e1cfc3cf87c10f5e0b741cb810905fd288e305860908c619cc0364a218c16182423183e09433121450c4a1f8d4612140464a1d849a194a50dc6870ca52866151808c942f1c7c3874a1588b21bda191c6d3064614d2509c23f0655284634a8a0a903f03cc07889d2901b207c4064a0f898a0efc3034a0d870a168c38b4a0b8e361c3a504c1450a69202e3a0880a940f03bc17f4a0581de280e0628a0189ca131c4fac9f50fcd27fe38d86f893fb1cf43d082dc93f7179436a49f98d121c424fbc0c1098d27d63a387dc93c300240eb89e093e712e425b801c93e3157c03649ef86b219aa4f6c2d105a600724f5c64d0ca609e422c806c93d31a2432649e78e361bda4f2c75b0e9f0164399c7330e9d1cb6396800893c700244f0c0590e5a20ec3a649df905a277642587aa8cd719b4335806c93b710ec2ce853293b30de438249d7868a1baa4eac3ff09e5274e0ff820113a3002403c8731107a1d6a4e7c75b00f1273639f88449397081c31549c9808e08d24e3c1eb0c15) (ReplayFast.packedGroup 6 0x1894203801b096e10f4329853b049e0c9436a4aa38d321c3a4f9c2e703ca27cc36a46f395461bcc483850711e52e2e1b98746970f0e5c55282fe95471d0c3798b8b120d1d1e15c8bb116411bce47986f30e8d29ae27f8b9a8e8f2e1c487890b0a7a1d1c36c8831813a026c4178831108620cc420884f0dd2195436087af8cfe2b8a3a3c90b0e8e1b6429e882f108621044f686e88e8f2e1c48783730e8e03a43d74849958e23ea3d9ca6b11fd1ebe1d384b10e8616ec27a474791fe2e1c487890b074e12c43a1807d00f614f41c685bb09ea1ebc5d988e7013a026c37486ed1642195419888e30e8e212418187b30f9621445a48704909323fc04d809703ea07ec46f8307046d1ebe422883f1066212c3d7884915460c0a5d9ca8d05822ec64228b7705fd2ebe3e587b28de72e1c48786f3175b19fc1b98bab8db220c4419884f0e092e8e5d186f2970f1d0c3918b8694d718c431b88fb11d613fc5354ba98032100c07f84fa962b19fc32647e3879213323a3c07b113e03fc58a80b506510e9e3a1809d0132016c02f83a70e8e1f8c2b84ba78e362e96347870e8e8f15943a34b9f85aa1b523f5c09d012e108a3a3c743013a0e9c04c85cd0e56241c3a1809d074e02642e688f712161d1c47d80970a7a18f431888eb11fe108c39183eb07fe243c4798577094227b437487eb108927b604e809b0caa2e8c35f481f840e189a3a3c3a70e86027404c85cd152a0e9c40f805b00be15c43a387430a7a2e2c48389ed11fe29ae31b8a6a93db241c254890b09e613d41ff88eb13da2e7c47149ed895213cc2018a5b13d92c0641988310db127b6430889f1726239c4f68b00973f03a42ee890b120e2e7c04d809703d61824119865503ea1ba44228b7716652e2e04e80990e56173241ac2cb10692c0641a89028e8f1d0c04e83a7013217343a38a958e46243a3f5c8330fd6138a535ca3f11d51d1e47988f70aee1c04250881f121614f4559884d10861fd429681250e8d28fe04e8097147d293e1f584e2946307343044a05859e1b5240fc3a70e86027404c87e38e5217323efc4a909e50e9e3a1805b00be16ec1d388f3160213f428289070ae22e94475475b8fc6293c16e43a791ee016c02f853d09420e9c48385130a421474477857111b623ac3ad88fb079213143ee884b0fce29ac487857716a51f560778b5306e61d765b382fe8eb70e9c483805f00b6144c2b8852111b623bc47b84a100fa01ec29e875b121e15dc50288e3071a03bc5a983730fd21fbc42188090fea1ec429682ff024a0adc1608a948eb716ec02f805b074e241c28985710e861c4c1b4852111b623bc29e875b11ce1d7447183550cde1be23aec0ef018a0ae45a082ff13ba1f723adc7430e2601f403d8317070d1d3617f881f05f911c63ae8078874f23dc1d38577121e16ec5c8446987de2cba1d3c8f7094216ec44d808f0a7a11a448786d9105e20c441688431066212c3ef87f5109e1f9c29587030e0e138c272828f08e206141d380790eb620f43eb874d11de15945c5890a8e9b1314224842a88d323dc25086d908d21d3428f8a308e9b20b442587e716c511a647b84a1105a212c3f384e3105e210c3fa8841011e217429e890b0dd21bb4295852d089605441328469074e01643a6883b0faa10aa5d2c09d01361b14337863d11f52e8e3438902974319bc4ff4b87970e1c3a518ca3111d52e7e32188de973b0e9c2154b7996f20bfa518c637146223fa5cdc4a913a91f2600c81450f912e661eb8606972f296c3764b9589422d4a5c9c33b0dd91d0e2d5874317232e1c04e809b0d85296e52d88408e7b1cf442086e8970f1a244814743970e1d0c03f807b0aa216925c3c5ab0b1e2e1c485890f0ae614f45c5c09d01362e2a3a3c90f00fa01ec1c68ab310921d1c41f86ed06620d1419a88e31536239a5c7cad70dd92e3636c890697171b1436186550cfe1ba456b8702943b17b450e4b8985720b6a5b7c31101b60c523a1c7430b1e2dbc5c3c573121e240c32f809d01361bcc33f86c50e4a241c5c2ca5717070dcc38446f3813a026c36186f30d7d2e0604e809b0e4a1b0a5bfc0c505bd2df61b98ab316f70bf45bcc84f16ef20cc3d74b75818a2dce53084c696e3197c4814a95952a239a5b7c74300be016c2c2857096db1b645b5c82d0e8e21245594b698e321b7a5b3c7ef10121ec25b2c7e91086208a4fac49907de0f2427189f509892d2e04e809700fe227c02f8861081a0f9c20f4a6b8e322d2c481474391de23cc24c85730a7a026404b85a70e8629ac48386d9105a20bc3a3873d0fce1f7c5a080bb02362d8e5a988da96c323fc5afc63111f52d365a686d896bb0cc43764a6b8b561b7252aca551681280e24c8a028e8703a447788f3093215cc3a1890714071394500ca6b0fcd1d0e477853d0ae616ac50088e301d223cc24c87431406236a3a1c8e301d223bc47984990132025c03d889f020a0ae400b80ad016a02dc091830d11be2d743d887430fde13925aec07d00ba0c0417f81fb06d20dcc1b588ff121e239c388832f0d320942500c099012e01ec44f8a0116ba241c081830b02452d7607488f30932027404c809700f6227c27287e70e8e1f7426283bf0206048c18388df0c8610944754a0181d223cc05d849914012d6e42d882c969b2d344164b5996a62d5e3f780ef06d6)) (q (ReplayFast.packedGroup 6 0x318616087f298bf148c36e4c5d85761fca62dc6d913453146628812c8ed31da42384c598fe6213262bc3cb0989313e627892a98ab18fc4994c53933a18fc49a4c518eee273a627c63f1299229e19988a6989b0b0417e4c4b88f2120c2114c4986d60cd41ca4c47849a2fa2274c0ef09d131160cc8148988726c4620c63f128130fe1268c150c9930f660a864a9877194c44a824e9873010401e84f6986f120c2064bdb8332051a5d4c02d17b52c2e1bc870691af17b416686d491a712b42f586d4919f067408248cb8bce1892026c0970099231e077891c9187136c0b784d4917f099c32648af802e0b3c45748bb805a00ac17c48b7808200fc317488183862202459c1d5145122be06a88ab85ea0bcc13a81f0914f0aec451c1d505b5227e1b58394913b10f41de48958c9609b4329488184d207ba42cc5e7161521562598ba8803b21f400e484b90f2212a421c895108520f6448883c9077226441d4833911a20ca415c875105520a64368828904f2194413482591122092411c885104520864348820903321c440c481191022042046c8610119202643088088ff7217c3fd403b805200ea018c85700611efe00f87be809b00a4026404980520122025c0290095011604880330089023642c808c802b0054046401380260232008c0110119007645d801c909722dc00e484391a6007241ec8cf003920ee46b801c9067232c00e482b91660072414c8ab0039209e451801c904b231c00e482391860072410c8a700392066457801c902322fc00e4809913e00723fdc89d0039020e041801c8103020400e40418082007201fc03f003900ee01d801c806300c400e47bf90aa0072042c085003900f601e801c80b31efc02c40098f7e002203cc81900f11ce640c87388e6f206439b479d90321e7239ac82b0e691e1e41587868ed320ac3b4476590561d923a5c82b0e951fe641e88108feb20f43fd47d7907a1f5a3c9c83b0f251e2641d87888eaf20cc3ab47f39086208a1d4c84307511fbe42187f48f6f210c3db475390961d4a3e5c84b0fe5062e3e5818a8f771f2c3dd47738f961dca3e6c8090ff11df640487ee8d9b20a4366475f904e1b323abc8250d991d4e41086cc87531f341d4418b8efa062a03cc75f00f101663ab80588ea31d4402c47398ea60162004c73900111cde39b80088e6b1cd40044b0b802a2c2a4e9c03713a52ea600a8ba88f9312e43e44b138bd22c4a50fc041143d03d601a80f49437179450d42ad812a0ab20d4c0930351076601281d8840700dc10143cd804e0f3261ac5e91395011601080448193008c0644acf80822b3a586c02f16192c160178b04881b010420644078082101a205c04108151026020840887cb00bc1f2404d8076013206fc02b01bd038e01580e281c300ac07040e58056039215ac09b056906c604c81b0809300ec024404b8076012a50cc041143103fe01e80fe820700f40814101807a0402108c03f0421083601f820c820b00f408243e1805e0f82073c02b01cd083e01f820e842700fc10943e7805e0f9a1f1c02f07c50fa601783e883e700b40f941f1805a07c20f7c02d03dd30060158c00977711545dd4363805e0d8a598cb310c5930ce21d8532986310143174c2f8d7a11ec3624c2d8c7a25b2615c43b0bca1a6c3254c298bca18ba613c63712d9309602384229083210436c4c23808e048a610c2db0f4720cc3d14c1f8aee260260ec5dd03d2182260dc3db0c1d2106420882e983306641944c17894225fa60ac6610cc601b2609c66b0df11d663ac8078886310c43254c1184da0942607c58f0e2530361a686ec98170a3c14682fc900b056c16e475580b220143aa4c098aee12842714c078da60ca2602c6bd08be1b0a398c73100111cce02c87330f350a0e141828105f9300e05d82dc8f9f20f43e74c01815e05840724bff8cfe0fac3124bfd81de24625fdca3b16a5210642188410dd52fe629186e297ef1a6438b4bf587a2181a5f9c5990e2d2fc6250898097df12543614bed8cc2192a5f5c3db0c0d2fa6197832702c627aa564c67315912f9e160837906350e2e255855b0df62c6c299827902c6285403643898716021c1c44be5870215fc3834be3853a09422b7c56f0ada01b25f0c5690ad601b25efc06900d60d7a5eec33512c928865108bdb805e182a5ecc2c106d60bf25ebc6971791208e41186cc97ab077c3044bd393e226aa55bc03f156d2f4634b83830e212f3e15886970d852f36015802f09b52f2e138835e9793163c3874bc78952140426c4bc5833613ea5e1c01900362e7a5e0c5350a6e0ee42204bbf8ba626ca5dec1630a711d6641d875897770eb42204bb9805605b45574b658d9a2d942714bb7805600bc26e4b5f96be0c9447f853d176d205e41d8816976f242c48389ed1747296c3744b5f96be2e8c47f4b5f864a2d7c4834bb585760b6a5d9c7190e1d0c961928743013a026439585cd0a3a23ac47f863311f6027404d86c51763197448147e790961f9c2734b9b8d0e1892563c90313e7027404d8687158d0c9648185e5074e1bcc04e809710c2017c29e85550aa2242c4778499064a23ac28e8423084a0fe41df83e70dc62e6c4f943258de61d0c48183a709c201f402e889f00fe103c343832493e7218444f86e91642195447189f30c112e6e55f84c48fc320cc3f043258bca) (ReplayFast.packedGroup 6 0xb5443682cb10e22da41b5889907160bfc2bb85730f5a20443db8535024a2f9a16ac3310da62edc43c82b7001e003400582d7168a0b542b983230e3220442bb889885cb1c9c2d386fb06621b4c5db887910fa0adc007800d00160b944148ca30ae62d146ccc8650a421b725a2c499018a2d145a94ca38016003439385a70df60b9416a800f19460c8c4084ca3801a002c00787270b4e1bec1728829056e0cc43698bb710f221f465188851b3220840ea82db0f3e291c16a87191132366e2bb8ab29b33126415b800f001a002c18682d5104e1c6444c85770fa9169e393800f001a002c2d38d1b1055169e2b2887910fa1c9c005800f001a15544088ca3110a126429e82b7079213143ee89dd10b61b7429085a7104e2d4c2bb88990e260da45034ca38da2328a6cbc7e916a5328e01685ef194618225d9c68911191c6638c871317660a8c1c28d95811a1a7c4464d93851e27926c8c60b1109294652884c49b1f018c03082cb06160d9445d4d8d87960f144f14d8b8da22ea26c4c00f001a002c546881905962c844144d878ea620fa6c2c47f0a71360e1868aff10413606369850117990e2e430800f001a002c07782ff0f621df45a98c9d0942212c1c588109aff06c42d98d7d83221c4a68bc4fd1a2d199e334866700d935ee03480670cf935e619882f69aef0fc41f989d09aeb0d6c1ae806c95cb1be437b860902e22b926b9c7dd0fca27743b982ff071e042a6b6c35706b235b26b8c2ff1adf2ebc3664d6d8ade01b423186f69ad71264062875b099135a624a84229acf0eac2064d65892a173a6b1c0ef125127f64fe87ac9ac30dac4b54d5f865209ac1974d5d95360cb414d8c109ab70d240d3839c9ab30bfc25183710eb1355e36482da8327064c0d84d558bae0af43ab49e183a227825cdc5e51735354e1a586590dd5354601c874f1a8d353e19d85411a9b0b7452884c69a97065407f4d498bce17a44194d4788de06244e744a385fe0a2c18043ed89460fb42734d45817a0afc16e4c3b8da230ea6a1c013002a00f26a0c579158934fe34386269a7b00ac01784de9a770f7c3034d398cde1bda69bc66f166d34d624d852c9a671ca437d4a5d818a2972698c1b903b132ee65d89ce9a5f054c6654d2d83060a244e74d2b88a233d63aa8cf49a5320fc3e5852a9a4f1eec4234d2594a61d7a690cd21139d348e255855109b11d8e3b185809a4332cc3a94d1f876611f42034d1d8e4e1b7268dc51d0db934562c8858d19292a2633c8a888e871d0c68a4d19805600bc43c856509bd1d0e04c809d0e86173a68bc4a909b1345604c809d0b99344e01c803509cd34462ee8ab8900701e44e788030b02126c3a783c70a7e1312687c8a71339343606284c89a1714442a884ab1981275628289d4867f0cfc3764d0984c61baa40ec81d0d09341e0fd8c4c9a0b1354681c3ad08aa0f8a680c0df09b933fe2f181e30c111d2e3a5875099c7126c262423d99c606a20dfc1bf047933f63d182dc9977075465d8cb299f72a143d649cd939a2e4a67cc9cd05b933de1ee84da99eb204c32d4cf38932138a678c47d08813396672853299df19743034ced91021942675c17905fd33a61bc8a0699cf17b436a4ce5833214e2671c0790f05037e0b080af01bd33863db87c299bf0ccc18d433985760ce254cc2bb05ba0c6c18c80c103062a62402c6650df90ce619c880499bb11443a7433d867a1bac12d831898eb0b0463a431d86320c74164812e99b7238c0088015002620a266cca851519335e31c894e99ab2b5c38340a782fe029c0974cd38c7626e2668c64312f90a1e143823c999f1ddc0974ccd8f461ee2665c54d0e721ff252eca5d05b933260098820998f004c41e4cc58db2233212cc1b704b208f2209c0230042104c0864cc387ba183a660c3dd09a932fe0e789e2997b0f5c26a4cbb81820b824fbc49f13ed2a5e2be8a96997315f453b8ac4996b1d6465a89ce96f303a45bc41118186044265bc6fb0df219ec2b04cb5964a0f0c3984cb38bae17543984cb1838e093a53ac7ad109a0bfc38380e914e932be33285df0c1132b624c899a995714341ff84f69953127c0608b72878712741e184c48ed30bfc605876901e9329e64e88f2994b19fc35e4ca3910a19944464ca1956a0b7264fc5ed0486193264ec49909c9326e051812f0ef61e741564c9989321d5a64bc2bb0672031c16e4c95802a004401f4c838c16181c0e08c828e8317743a04bbd8bba182254cc28915310e2e2ad86fb0dee09e42558bb707162ef4332867900da058c0b6853909ba2f6e23f8bba977b156c37d86f704f212ac5db838b177a05b40368a150a7202bc5ed4bbd84f212ac2ad8bb709b2137428b846307c601b41d68bbc992714fc62b4c91877e132219bc2bb066d323e24e849f0e59289e2b980e9144d129e2538734991b23f446289e49917190c4b94c89894a1fca643c1cd164d32163058607190709dc0f74c818cde1aea19bc33718ff074c16d4c7d8cca31f42b786f698fb19ec2ef86f904ea09ac306864d0ca20f5c2408b1098f7083463cc01b0382288263bc74510a11d963b2877898eb0de417f4c73890a101a638c5dd0c4931be2ee860698db213c160875698d704ac4f14c698cbe1bda633c2b90fe523de47b80150022004c4084c658ea629a2631c63f127100261e680090fa1))) (q (q (ReplayFast.packedGroup 6 0x1b64417882d0f42277442d8d4505b60bfc2518301036a2edc24b8d3d09ce2d4c2888d4710ea0fb43984bb78a7a2eda26bc02f005613f425484d69a670f1439a475d8016003c00687a7107a16ec29e875d066234ca68cc707153e1d8a3aec2b910be215c015800f001a007c0058a5d109634f45db8d170a22125c43e86d910ea03bc417882d0f42277442d8d4505b60bfc251830109ce0fb45a981b50e62351a2ddc00f001a002c3d3883d0eba21e406285bb10221f8e24d8b728b77002c006800f05721e9c41e875d10f231144218555018a041c36c8a5d16e620bc19884970932293400e85850a6a352c2dd882b0a0a2ac22ddc7e30b7531161a28a5c8ebb003c006800b005e00ac3ae88110956154426e475d8eba0dcc44c800b001e00341b5881906d21e9c41e810705ae311468c88431aff296c5904c458a4e002c16a80610b261654622808d1b4e0cba3aec2b91b5236ac44c8d7f0b1e21f407784a10eb936ae007800d00161e9c5b6883c9b53003c006800b0ae635fc44c8577003a13f46d54d7f801e0034005810705ae3464421874701d203bc538801c9a3312f403180610aca346438e86fb0e1e0d7c6bf87130b960e0c1c28da388f602326b9cc45011a0a7419747a78572003c006800b1b7a21f40778dbf0e4e36a40628d73168a1d6c16e84110ae614f43d3882b155a147408581a30b9135ce6de887d1b7e36a406280ef057237046b98da29b7f36f443e80ef0572003c006800b10860d146df85130a3a21e443a8411818a12646b582dd0f3e1e9c42d8aad082136fe005800d001e210c1a2806300c20b5c1b38dbd10fa03bc15c82d5005636fc29e875b1096348c3a3836906d60dcc40c889906521c8462287128eb703143ad872e9b7f0d146de887d01de0ae4017802b09be21e40628b4505ba15cc3cf87a713ba2ab417f810b06e6068c44c87210b9136f62838dab10f236f429e80c5057236fc6e082dd0f421b74390889906e629d26e0c00f001a002c198834510861c9c37d4dbf8a0e36ac43c8dbd001e003400584b11022150468e88429b7b002c006800f1b6e210c6ddc345057203146dcc2dd0f4621145904db78a0e34725a7c49b0e5e15dc5a747ab821a1eac1804cf999f21baa1c0c38105fe061c3834db5814604b26c4c38101d60bfa5adc6d916b6139a529c63d110b22146c4802f005a183a2ffc75f0d9a294c3d484c90bfe0b7a6d9c4ab09b91ef639c87bc9b6300bc0148b8715fd36be005800f001a212c28a8d189b5b15dc3d8877d16a536ae2548bcc9b53003c006800b1096144c68c4da7849622323aec75d16a50e2e1c587b09a9f126c6a74065801e019432284409a9f03146a74da596ba0bda6d1c00f001a002c29e85551022126c2634b4182ba05645a04bb38da62eca434c23310d1363e33f87089a5b16243894bb38a1213d22ddc885100a223216ac00f001a002c16a85bb0e52210a2ddc2d50da600bc015800f001a002c5d9884b179a16ec26e4bb39b46363c41c8745105a2774523882f0f6e1e845428bb31132003c006800b056e217c42b801f1a5a20641658829068a2c844eb837305fe0bf416d839702ae15243828a9f02f20a3413189e49a5b217c42b801f06da0cd44ec8a8d067a2a7c18d8319072e055c2a4874f1a59368e6c7882d148e2ecc559889886ff0dfc605870497671c8c16a4ba98496193216acbb305aa2264388870f033e1b4400780650b12164c046843f0536194c44642d59766363c41689dd001e003400582d5107a0adc3688ba9110a18c4444862703ea36861b982fc9767363c5d988990cfe20b45238ae29b2b2a146ca86e89b3f18fc41044c389860b7a6cec6871571365652687f30bea13126c7c00f001a002c16a8d8b8db220f26c4c65d11192e1e24a84249423164c5084b01805600a40d6819b023122ee01580290246047c0d180e9170d21c61cb871996021f121b2c6971b290b5638c886d05960b5445d887100c601843928364945728ac57f42d58e3221b416a800f001a002c1848821145a142c57f4d838c4a360631586930419228e2ea85d70e591c66007800d00161c64421872510e32b4c16a46e1861a1b8238cc6d11752221416a8d8110f200bc014800f001a002c38c850b08421b8c1ff882510e20314432830d114521c6007800d001621c4451c635104121c616a8d8110f20adc369800f001a002c186834505ba1e8c4228d890a7a150440885850a6a352c55847198da22ea444282d51b0221e443a83c90e321e9c529887115fe21a445185070dc5228e16a8d8110f21b4c007800d00160c34266853d0a8220442c285350a0e352c27a487185aa360443c800f001a002c06288650a1e360c37147198da22ea444282d51b0221e415b800f001a002c38c80c510ca143c371830d10420d144514719856e0d1416e42d5856e003c006800b10fa0b54421887110f21c644148b69104e362c442872b0dba147443a83c919470d146b54b698a4228b238cc2d50e32363c432471990e221e4395871890e31b4c2898bcc8e330adc43e80ef059621c436f836b05fe1ec43be83090932139c1f586dd001e003400588210da2147443a863b111220cc312862b0d3a08322d3c75f07171df459742e58a421b8a16ac87d001e003400587270b4e0b943708521104e1bec19882b70da6003c006800b01de) (ReplayFast.packedGroup 6 0x28ae16a802b005a22ee1aa82f69113209c434c0ef06052196017886d05aa00ac0168da510c3211439f86d9145a22423c5c3c509890236046837311321c8c04683730b762262046c02f10da0b54015800f001a002c016808d175e20e436c889105ea1da61848db110410236007800d001602343e2873f1b160bf40fa82ff01d200bc43682d50056003c006800b005a0bd4184830b1042209c0fd80ef111228ac00e47478a821bb2046c2fd005e21b416a802b005a0bdc198808c8b6f126c2a084c68b5b0d0463f44d786820b6c12ec25d07290456104862c811b1e2c1ca406586d635c2031c78703b100be031806105ae00bc1b3808d1132002c007800d00ca00742c784d710ca16b408a82d500c6003c006800b06d20dac40c83271a8a1c5a2d6c509005600a40d680fb0235045615c800b001a003c0178843068a135c4328065003a142445d808d1132163c2d680e9022a0bfc3a38baf0a7a20e42e487211b1516b61a28509005600a4007800d0016046c5388ab1034621e440883970a821f0c5428b20811b002c006800f005e210c1a284d710ca019400e85090572217c42b802b00520dcc04682ff01d2046c0d183970f8a1f043d18a4705ba1c1454f838101421da2046c34510be215c00f87ad16ee2a143d087c5109e275c59082db02920e5c3838705153e098c2288157050a05f44f2402f89ae2194005800f001a019400e8509057200ac014808d11320dcc01785730b5a16dc5598b79023516b604688990016003c0068065003a00bc2b9837309ae219428482b9005600a4559884f10a22ddc3a282ff01d2046c0d185ad0f4f2a741cb402f8e52023444c837309ae2194005800f001a019400e8509057200bc07482ff175e20e436e8d8a805f135c432800b001e0034032801d0a1213d4367800b001e003426b886500ca0074284802f005a1b7441e87a71b211d763a2847a86cb0a8c1c6408d89ae2194005800f001a019400e85090b1e1c743878713054602341b2811501f6368c2e643658a1221840158029023613e40d68a18811b135c4328b0106c9019626b886500ca14840468a79113116ee16a8061001e0034005836906d61c4c38888190b2616542c48d72811b0234007800d0016135c432806509c214843ae830d104216ec43c849905720b5c031806106e621a4421836716fa2a7c5f28bb7170e0bf25dbc85f10ae273c3fc8345003e1eb454287a10fe6275c37682db1976098c2a4865a970f003c006800b09ae2194270875d061a20840fd888903ea0dcc5be87050cfe0d1424c82b9005600a45db811b03460e5c3e287570ba2189a5bec34506e60ae442788510f462ddc3a282db05fa2ca610b8148919f15042bb8cd5164121a6032872709ae3662046c00f001a002c26b886500ca1384290875d061a208415c836f055207e417e8b770f8a023444c8149108621a440885551b820e52434c00b001a003c26b886509c21d741868821057207e42bb8b7c82930d141ca408d86de0ae4007800d0016135c432806509c214843ae830d104207e417e8b770f8a0aa413e802b00521c84046811b020a233c0cd8712811b1c8416a806300c2003c006800b034606b41c9808d06620d141998593108620643878b3f0d3e0524128832c80cb135c432800f001a002c41e80650a3e21a2529c2b906e203cc17f487583a632fa434ca5310e91e2e15381f5005200b410e886880cb16ec007800d001620f427084d710ca0ae416b802b005200b43ae831100ca12ec3c5889906e61b64416883913ba1d1417f82fd01d207d408d81a318660e6a3c5c2d705aa018c030800f001a002c2c4878b06d20dac389871710321c741b38329064e050c6a2478b89ae219416b806300c200ac014800f001a002c3c5871d0db2210c1b3882d10720d144ee8745072e2edc0d1811a8f17135c43282b9005600a4007800d00161b64416883913ba1d1417f80e90236068c1cb8331068a2cfc421406585ae135c43284e10eba0c44007800d001620f410a85bb10f2126427084d710ca0ae442f8857005600a400f800b0db220bc41688390f42277442d8745170e019408d80e9020a2edc251830109ca139c0ba833108de0b7416d8471018206d43c58d7704050196007800d0016068c23d8065103111ee1b58b2880cb135c43281ad03460b540318061001a002c5e68331072e0da41b988990e3a01940a4832f08f61c546a2c29d011a1a7c128447b8b26023414e871080cb1c742aa85890dee14cc2e2871508f601925e6c4d710ca06b40d182b9005200b45e682fd073607d4619c2a704652f3616a806100160da41b983291132052438e8b3e970f1b6441c8745105a277426b886505ae018c030802b0052003c006800b10860d9c1a28bb7170e046a5dbc4e105720b54007800d001603a4082819505fe066c1b5832910312e1e26b886505aa018c030800f001a002c0d181ad072e0da41b583731032226419483270292162438b8713053a17041288c3301191e9e007800d001618f4415802f00522e1a2ddc4d710ca003c006800b097a14546d788431a7a154440884a1179a34f429e82b90b751d7601580290016047c091818f020916ee3678345005e00b459088450f461d5c16d85f31b21135e2dd853d0016003c00682b90f4e20f43ae8843188a212c26b887d01de0d1442f8857003e)) (q (ReplayFast.packedGroup 6 0x62e076857f00560ddc0c54a0f952a017c2bb8499141e23ec5a58d738e56241a5a5c89b011e21745a54a0f80be15dc02f8499103635cc485405f91e6017c50789069ae701746a1cab3158f213c42687e1150a2b1c2624bb1957e16da507c72b1a85017e02f88fb11e6206c485889b011e01f403d885d00fe283c2b9858f0b0a243c47b854109362d2e36c8b73105e20b45268a47098a1c0c1e28c7c941f1bcc479809d01322d2c2e3405f91b61bcc479881b1216226c04e8099011e01f403d885d00fe017c28285c70ae6163c2c2890f11ee150424d86d916e620bc41680c3149a2a143f78a47098a1d1c3748d350a561c0c38384491ae5017e46d8bb111d623cc6ba8a0f00bd1b6e21e86da80bf01ec03e807f11ee12f402f4a0f9036242c24d854100ba1b644178a4d141d35d640d890b1136023c03e807b10ba01fc2b9858f0b0a243c47b854109361b645b9882f105a030c5268a850fde291c26287470dd234d429587030e0e0f1c6b9c265030211b46c9405f91e612c4379805d00be240c299843d07c2181a6b3c54117452f3619a86ea97030d1c1ca481b8e52206a5b8c373140d2d8621e85329697141431e88ea90372dc440d86f6965b1dfc0d44809813a026440485c6903715541d348098b0a28fc47946db849a20221dbc3b70811188e12f83948c431c7437d4517828a0cb202ec90300ba241c2f285df16c10ec603e807b00fe15042c488f680bb359c2f78a2d00be0ec428b88eb1ada18cc02e88fe876317bc516809d012e017c1d8805d11fe18cc475850b169501762f78a2d0136025c2f285e900ba188c310881b11be2f3436d823680bb027404d805d00be2e045964b4b96960edc20f4d7180520e5a1d8c3b107cd35b61d883e29acf240c2ef88fa979b01745a181f31799350e2838742997b1fcc3d68a0698b3128462c806096bf0d144204aed895a32f2563c3bf15da1ba251fca3f11d6350c47f863d158e23ea51fcd43147e2d7c5b6809d013215cc2e34d478242048c0568104947f027404b8a3f0846109447783eb077e280424c809d0132138c2b985c70a7a351653084c49a871384308809d012e01fc31b8d1511d534f606d84d89a2b108c6b3842499c305bc586801901c1227e1b582c1113e338418c4d07849a194265bc2f505e205b465b4cd585960bc465fc35106a601b265dc2cd0bc60bd417886090c1605b42318cb784f201b2659c24b064e0a8c3264c9586120c2c0244c7f8bee196a253c46502e201b2252c4a5094d31f63f7852b1a6a1c1c23681810146053c147807908e2273c3bd8735196604b416387f298a319ac2b58a9d13c60d5c37c45318a6214ac0c0815318a119ae37d86f706b2278a1aec66b06ba1bea623c4950a22171261fc2090c4d30f63828a9f00560a144e74c3b859e179416688b7059630ec1d986249873215c1618734986717dc6ab4c158956361458d482791b6004c00a8011104d304e15c82fc97d32f8417e82ff03f603bc4904be19326341c4ae4bcd8136025c119400b801635b25dbc00b1ae92e1e0058d1496f3002c6a14a8980162a22333c00b0ccd2d9e0058c1295cb002c5724b19801632da587c00b19292c060058c7c95ff002c61f4adf8016311a041c00b01052b260058c3c8103002c040403d801600f2042c00b010900fe005803e958b002c61c40418016010245bc00b116d15be005856e955f002c5644a9d80162f82515c00b17d1288e0058c1493df002c58c49eb80162c3a4f1c00b155d1586005856093c3002c511406d801601b24e6c00b13d519ae005866a9133002c4f7489188c60f8a446c5770e05222622a843e910b09a4127487d89321f52384c57f06ee1c22378c3450de10f2e1e583c513c121b6005803f008218c443648798362172a436c8250c531794343862888df139c23784e490cb068c2e541d183a20af416f486181de042a42fc9cd145120f62f2869d1751208634c871085ab1aa42e5421b821e086c1cd428b8afa2b120ddc4a103750a0615386be837715dc272408d86ee2792030c5770e0d00be24c84e6805b14cc243864a805705ec0be870680532a143e1400f8516003a00fc1bb036a0b6a007c2810729002e0058884801b2d9c273400b801e00340058061107a0234017886d005200b436c882d107227743a2802b072a0a9c410882b003e21f442f82d5047207d4183888890bf003c006800b00c2367c41e401f8a0a007a42bc2c5093e1fca16ac029005a08ca015c02f10da0b54015802d1af12086005800d001e018431e883c8ed302844f145bb8782278a046c88d06e622641b486890e461c42030c00f00160034017886d05aa00ac01682f50612208400f851d15fd007e017886d05aa00ac01682f70662002c006800f011a0b0440c8a2b1086007c43086ec803f00bc43682d5005600b417b833105ea002c006800f003e1da4448401f80160034007802f10da023416088191456210c29e8d3d10f215242a5806111320dcc42f8857003e1b64417882d10722a1452387450dd61c1454f8707072e0e54142817d04be2792030c00b001a003c017886d011a0b0440c8a2b10860184432853d1a7a21e42a088110b122c041988adf107a1b6441c8745153a1c8c2dd4adf8e422b7c38985c9070a06c254ec58915392c06017886d05aa00ac01682f6953b0e5c0d187230b91) (ReplayFast.packedGroup 6 0xccc4b44b518a3a10724fec9fd140d2d3602d8013002a004442144218842108c22d83e6968b066c50c4b3d8542242e02d890a966b0ae45a24b1b8d9230e21e5c02507952c3e01c8d7696170aec6a74afb910e3232573c6711a752ade3498c3e952b17b4683425b8d3230a20dfc25b037d291614c8cb080f711f403d48858386221251fc0b51a9527ce2f28d48904b016c0098011002a20924f6caf7116f016c0088015002622da487c05b156d242e0098b0e920f1dcc3f24903877e183a47fc379189923ee1a28b8891e70b4436a48ef89521b52475c0bd05bd239e5dd853291c7070431548df905e2a1437848db950a275a44dc0db060e0bd242ec7230e1d212619d86ea9063146c3f5481b86e6304a0e4c1c9041920260e0820c8fd70c3437147bd8392084a3d9c1c303e10d3e3de834e8e870934326473381b60bda1d3c4b11489039600b80e4874307d45ec413186d62cf2090c3070a32036c611409d85720c0204dc0eb021d026615c8a06812f2e3c382407f84be09941ce407d838207c203dc3b30811016e0908d7300b623bc03e88eb0a22025c04c809d0b8e0e8403f807b121e20242d2809b07fe1eca04dc05b11de01f447585110fd5023e0ab839680fb0e9c483881b1216026c473807d0e32312203ec09b11ce0b041b583a7120e206c4858335011e217403e88f310821b6412f882f105a2a143db89dd151a0c6c503845102a61ce43c1887102ee06a203ec09b11ce0b041b583a7120e206c485809700b623bc04e8099011e01f403d885d00fe138427e84a90262171c48785730b0a2c2c53a88f7109e2a143db8b77151a0cf414186430a8a151c39982ac8137048454a809b074e241a384c2cb0da90e9e39581208137026c04b805b11de027404c83a711e613f42e3857317091b6e1a28b50874f048440d890b0136025c02d88ef1136023c03e807b00fe28fc28a85b111b61b64417882d106e20e45428a4713ba2ab43a287030e0a1c241d3857d0aee0da41ba89ed0eb223dc3fa8799095614cc3a188310db61bb4228854d00aa356c0ad815715f60ab2418c05b11de025c09085b10e8612ac299881b121620b4523870506d2210436dc33112061b6c193409b920619fc090872b120e027404d863d10911e36250857716451d0e0a28b1a874f0adc5b84121813a026404b85cb02421624487805b11de1d0c2898907030b15cc5b6412180b623bc3a184fd11e6144c483851511b6027404c80970b9615cc03e807b00fe23dc2508b4c812f016c4778551074d0176383818509c9016e40d890b00ba0484284851f11e623ac24c805b105e2a143798a4d0246025a379c349064b152c376409780b620e43a2805d0242142447984990742243c40d890b105a283c5238097020e226c047885d064a1bcc39c874f0eb21e0c4f681a915ce1c1202dc05b17191bce1a3889b011e20bc4168a85148e283c37587590cb20dd447d89030e0a27cc34188fe864b017402d8907012e206c4858107011e21743bf8b2503520d1c36c88411072097c3a2839c824715241e384c482430e84487805b120e027404c8a3f0de6171c2b98ab300b6295c483405b8742243c1b9805a812f0e84487837700b6241c3c68a4880b7026402e8521012e206c48584bd0742243c192809d0b8e15cc02d830b024203a4383884f109a297c65387ef150a20c202dc07d00f601fc66d805b061a237c5be8ab280b7026404b805b0246048405680e490630264192809d00ba14842e385730742206c485807d00f601fc2c2838d11ee15043a38b21151a34d419888e311ce049454d478d8742243c02e807d00f601fc2bf857b11e61bcc47b850910110ec60fa830287431c8c5c84131813a026447986f30b1e171a02fc52b0dd2109c32a864a80bb0e845c6878d121e04c43a1805f0932236c40d890b013a0264192851d0b9623ac2b983b11b2e126402e8a4d150a131437483bf079219545aa43a18262027404c88310ae6172c192881b121604c44178a85106215cc04e80990b9614f402f8499149a236c262882d10b603bc27383a1098e030c3a184e1097a023c42e8525081e1bb4374844f04ca016459a87d105862d8e6ca83cc906320b442d805f09322d8a3c6c131013a026c04c878d0b9615cc41887030cfe1b0a418c05f013a0264098878d0b9615cc24c8bfb11b51e3609883251036242c5c6853d1061160e10d8cda826304c46b9421b818a0d1415c89fd16e104c640d890b026215242a0854b00be126446d889b011e217436c882f105a20dc41c8a4713ba216c556874501de2d4c273846f1aea0d1c02c8b250ea2201c6ac86c918720fc410d807506de160c181828d0e09086e047889b10ba2c946ac82c30eaa1e343a78d51139e0c0c0d2821b040535d636c882d10b603bc2378b531036242c42086d910721d144168a47011e21746ba825f00b21d3c4038d850b0606941b888709b0b226c0478373187a0e5a6bac89b011e0e541b7837306e21cec4038582952f031417140ed81da15fc2724a0f90b6291c54b4a09897228224f6c89b011e0dd41bb89ce8317079417b4131941e017c24c88db1036242c047885d0e561c8c483890f0db22dcc417882d107202fc0618a4d150a291c26286ed0dd22a3422782650e721d3c3bd8131031635d44f688fe9aeb226c047828b139e2d2e1ba86830e09)))) (q (q (q (ReplayFast.packedGroup 6 0xc544554e8d8c960a743284e8b840a072a744c2dd12993a1e4cc898b12aa2a3c4934e8583b6072a0a0c14101013a0e31889b69d0316143ef4e7f86760c7a73ec5ed0492193264fc1370282327c0364e7b8a6639ec29c4c9f993e0202614c2b9185139ee0cc8e2c9cf313f45584e7786da258273acbe712c939ce1b689689ce30db44b24e6f8aa22c1272cc19f1cb139b636a82d305a22b12735ca3f09f139a64cc89550132249a72ac2cb1ca9349e19a8d271725399e2ab806c9ccb262c24c89989cc705bc0b882f69cc3257407789149cbf0cd44c54d279a4e0c6272ec9b7138218e449f4e5b951a2582419c015002620ca72cc089032e2eec29d4e5797ba1bb272accbf05ed394e0cb8081097214d2728c455075a0f82727ca470e0a26fa726c2b912a12f865f089329c97259c4a982bb0635392620988629c8f2564722c9630c7624b266fc2bb19bd290e521886e9c8726344b589571252270c15d8c449c83022c1c34e3f8756101a71ec30705e538ee2ce8533096e12e40424e39802a20ce00888329c5b02bc7164e37868a2532277c4ef080d38d61c18385002538ce4b3895b14ba2452718c2a305361932717c19f032e14da716c161028d094e033825295ab0aec56a4e2b92ba12644ad4e298bd21b52713cbbf1355106e20d8e2588b60f82711c9d305f9388603684371591387e165864d0cc2288c6c5ccbf1b15387614f838c9c37065405a81049c3326dc2a0899e9c2f0b4c1974b61896e2d8270ac6cf0bba13dc27a8483076d37ee0098dfa86b70d6c33b86f891770b2c45d4c15895630545dd85389513156c2558b190dee1994544816302da305429c8bbb09b9384e5a384c50936263a708c1dd1a0d2be624a8af888cb14442324e0f8daa0b3416780409c1b1b4417a4e0b8bca1a6455c4e098bba381e0ef8a209c0b13cc27a840501f62de2701c5031a7931ae2ee8626824f049c635456d8e3615b24f6c5dd13d911962ee84649c03349c18d4cf9818a33e26ffc403008137f61a283969bf7004400a883a8223069c0884df9896a12cc41d4df78d221a4c5bc4df58d861aec13982b49be71e1c3a84df1887a369a6f7c403080a00440204ded82d206c200ec0150022004c00e4deb8092108a6f4caab09b1379e03683df09a937962f485e7007911de23b84069bc714546d484d89b2f162c6cb4de18d1a377e15886be96cb12645b24ddd8a8214ba3c2c5350a6604f421b806c8c3b0d14007839505b6135c10b82030f0a076200fc3730c3a176400f4cdd868a1f14422884f02920e5c4eb8b2104be30f40ab8cdc9b9f1b3c329889514892ad61ca8ab505b518862b286208ed31c7460741938b9e064c2e2456d93de373c37c86f70ada2eda00fc34505721c14427884d10a21e8c5bb8a850e8a0bf417f8b2113ae135c16e801f02b611443b44ddb8df61bdc6e7c675176d31ce3138c730c55373619a836d151a2f341cb83950a8a151c130874f18792aae2548dcd13261b3c5558dcf0c4d37660f28608849309240094dd78d461c426eac35906ae01b26e9c63d12dd37466e889ef06ae15ba6e8c71b0cd52dbe1788b6f05ed31463948c509b9f1a1c4ca4aab895237344c984af095a007436781c1040e24cc31f864313222aac4b74dcd895212bc256801d0d9e18dc31c863112de24cc4c8876183be2aaa311c705153e1d82130c2650c450976130825c83ef0b0c0fb8da09b971b3c4ea4c6398c624dc31c89a898c718c463144a7935e18fc49f405b80b6129a64ac05b192932de02d8cb699ab016c66a4c5180b63142335c05b0cd532ee02d8cba8017016c0054bb780b62eda5c3c05b170d2a2602d8a888ccf016c3334b6780b62d9a572c05b15c92c6602d8b189603016c5804aff80b62bfa56fc05b15bd2b2602d8ac88027016c009401180b6004200ac05b002915be02d856e955f016c5574a9d80b62a72515c05b1455288e02d8a229773016c5dc49ef80b627ba4f5c05b13d5278e02d89e28ac3016c2b04a1f80b6287a4f0c05b13c1012602d80488097016c0254a1980b62862036c05b00d9273602d89cc9133016c44c4c65893231926e4c69107fa18b26e3c05b1216004400a8013008218b26e2c65f0c9d370e02d855d0ab201b26e0c723181d36fe13b82f6998f016c00a8cc69b7b016c0f58a910c16118c65b4db58e5629fa6d8ca5700c132fe02d8cbe805300a45e642d58d4e0b52664c05b002a33226d7c165171930660cf8c189b571b4431588cb054208326d4c05b0ac6159c0364da78ca2192c14e824e9b4b18e44964da380b6004c008801510310d7602d835d0ded367e02d866f17d62b92232c05b07ba3304303860b1186119413b806c9b3311f41d9843e9b2f016c21b806d0aae04dc29a482985a60b444144d938d461c5a5c6c19517191ace2e486b30b8d044e0898167036136462a086e89b1704f41964d858c62253a3c2c7890f0935de297852b030636d26bac6950e1d35ce07e80809ab73454118c05b04620122182c37905820c1207bc0f70101356664686e89a9f1af46a5c26705693526054812c9a77276456b8bcc9a0f081c11a4cb18a0e13ca653cbcd191b2b5c5594c39948e1f2c38387030a560a3c236876098530b044a14bfb88ae11025c8c53b0a6605940a34b8d816a051a5a2c05b0e262d143874b7980b600445bc4b55870a) (ReplayFast.packedGroup 6 0x285c2ce81910d2e368a2d3c3c907de18ec597892d0fd20c245268a8f12850c2e7ca8f810b4e26a44c9836b0582126457c8a0712420c2c1868ead13722b444d94af9866a1eb45bb8a850fe617445df8ad113723bdc37545a79f2a3e042d3899106d60b0424c838b15f20c3408b8f7c95f3264424c838b123e03bc50387ad0f621fcc3be8e2709ce2b441f78d5b12e50e2e28e852112e6247c1f7838b140d169e7ca8b070b4e2be418681171ebe25ba57ccf0d0e5612546ad85cd1a5a285c2ce81910d2e00722d3c5d31f0212642d3830b061a30a43f987ad022e18cc76641178e56125457c85c5022e109421183ab1cdd169e2e98a791ab6169c7bf4d5b8e5612542e685c502d6399c0d88089010e356c36286c30cc61a92583cf811f3218cc5834f998a3a14847bf85d31f36169e2d383791f313e6e69683691f330b047cbc4990ba632f27c0c72b0dba14747c045a7995a25f44cd892907de169a7cac72b0dbd3e067c089849a5f0cf4697831a9f270b046b78ea69f2331d44a14f8f8eae33727c6ccdd16ee2ce27c5c0c519fb33f466e4f8985821fcc3d68b7098bb12645598c5d10993e1e13a806c98db12640b0cc6d156502be057816101c13e1628787ea9ecf3d9c4d84f838c6625ea7c0c9830c6625b27bfc633122d3df64b98f7b8c7624da7bcc94f129a18cc4a24f77803212e47aa853a9eeb058c0b48bc10a6e11d42e54f73963219e45db4f7192fa19044a04d259a4a13127b7cc6912c93db64b0863512593dae392835b0ac2376a7b4c63312b13d9e319897c9e8f3d1c4934f658956154428984d485cb0c2c1724f63879225f27b0c26f04e20bda7a9cb771ea53cf60088f3c9e1b18cc4b74ead929e23f4462888712c63a747868eac9b672cbc0778db30fe13d7e32089328b4f0b042d34f5d838200fa7adc63b12753d6631d893e9e5725b431d89308cf319e47954daf8a6636bc29d4f578f720c6a700c2c1066a2f341b58e00993332644cb4f55890211027a9c9b31d4e24ea7a8c9dd1e9f26545038922973f006c2f08b9e9e9b058c0364f4b929a174c4a74e41811239027a4ce671b2e14ca7a3c98b13321cbc4aa4f459d4e26d2772c5df1dc93d0e22b853a9e83177c718864d110a183279fcf3513753cf6009801510453cee044808b0d2a0e1c38a4f3985820c6a79bc82f150a2f344178a8513ae250a799c011002a3cca79ac6890e1d00b62f5843d00593cce79788429e631664387489d896e2272797ca8d1031305607c803c82f305e40d4474d86e21d3206fc0df18293cb612285168abf157c6ea86f89e57157c37b4b1586da0ccc15d8b149847147c18380d7035e308a3ffc0590ffe153a794c24d03953c9e5dc86f69e37198478d4eb985a23ae2792c2d106593c8e14d8328996f09dc65b4db3975e0c0a2adc55b13de31a437b89e31772058c60a8db29e430ccc1ca44e987de13a2789c6631e253c7e5e689649cfb17b47728e7d002537c600d85eb1be139f63468e7c9e3b2a344b14f1b886e2a5278cc16f00d93c5e2f5843d1dca2ea476e4f1580da32fc0b782f89b170b2c6c5806c9703124c5c04f1386a20acc12281e704f53c4615c875695bf17b41688ade9dd30b4c7744f0f908a3374046c37501193c363d18cdc9e17024c04a839a999300446644f09976e1bf2782ccbf05960ca4193813d1e093c1e32c83470dd522762f5889c9e0b09140364b818cc210dc2a98466811f20e43a2882f150a0d2404786ec85570aac5c04325869a0c923d9c2690f650236379808c9683152c5a086ec9e071ca437f418d831a3c060af81b09dff154462348059dfe07b42b088049dff09d433285df03ca2edc21b8da69dfb02242c58bc09df719bc2aa8b369df3035c17c4ef78caa2c5277ac0e918e934ae0ad8d2a962b1ee442783190e0a08ec58a4ef386760aec18c4ef1834e2792323c7850a6e1b4c323832c9dc70dcc4e14e3b9dc638ea777cb77182516762ce8d748a2f0b4c28b4eed959a07b42b04ad995b21c12775c4b70a6a14cc09e843300d93ba60a28a091abe399a663c011198d3b9e369832e97531a345d44e678aa6399a772c43b0d16192a771c43901093b8654d832d0536094276fc27506cd3b7625b8015028614ea76dc34512a53b661bc8d609daf270c58b89669dab32fc1658ea89da707ec4984ed19caa0b2c1348ec29d9f09ac3284ecd92b224bc75389749d371cac74d4ecb92f624fc32089ae9d9326ac4bb864112753b1e22886ea9d8b0dac4b04ec3997e0c9a760c499164500b625b8ce5005a3a3400a4ebf8e3e2f4275ac2d11d693af62f488f29d77082c0094eb98482072a75bc9b9128218ec4be4eb5849a0cba759c3df1ca93ac60a1858b0a6d3abe4b0892d0c6a258a73dc2c112c938b62558e7b182a2eec0448e2c9d5b26a449c88a7129d07160e286d49d5718d44984ea985ee0bc418580e09a5b1c846964c8d991a2a3258bcb1715193a9e0fd8bd89d4b1bb419a8b2112853a8e19a834512853a862b98ab29a7b145469e4e9f816a00f274ec36d12c532b6656898c9d37162c29b818d0b953a660368e9781b2378a016c43b00593a565598dfa9d27378c18a46498876161c299431f93262d4c4904287863e0a1c18d42438c92090c29b813700d93a4634487149d1f29044354e339c66250a3eac2c10fa902b6056803c9157)) (q (ReplayFast.packedGroup 6 0x1b242c485870b1615cc2938d2f093a221c47e8825137226dc13e8e9d191a329c38385490a96213454287b7067a3bcc3aa8797037d127629385730b1234bc16b85d3093a0c2e3ed8ca5061639c44ca8c5d12ed329673b899112e631763838b6594763b023edc9b1061626fa24ec5730b12161c2c585d30ba20b5c395849d0fb62d9432a865d194e26f25b2c51d0e561b9424a8af50d8a1824009826f045a07ba3edc5d30d9226bc47c8883194a2ddc00fc01f1b4112766fd89b1137e10b632e8af4875316b42c48573075226144c9896318ba26e21d4c5ad0b12161c2c58573093a25747158da312d6256c29383a90aaa1c9c7b743a984fa239443788ad12d23d044ac83ef1d822d941f987e914be0af415f8a4d109e048c38383770e76273c3ed8731085a0f041d44f4192d20b5c57a865513ae211465acc290ead12762d68573196a127279fc7271a353cc618786e4996b1c9c2aa86fb05ae1bdc13c835f02d20aec32f8987196a265424c875f0efa3a567608976996b14746b2449d8b5a16242c3858b0ae60aec2938d2f196a23c44cd887b11722664646836d066615242a58ab3109e21343d18757150a1edc24f849d09820cf418c82e10ea206dc39a4cb589320aec65a875f0ea61fcc3be883f109a3b045e68e950caa3cc457ac72b092a2bd2798cab312f93bee15886bc9a5f0aec4768877131a262c1998c8d06da329c5598451109a2a143db8d2e9dcb319c3f44ee18e5e24a26f8c011002a37c2415c011002a004c4154df18026212a6eec5df0cba38c265ac99918ba271263ec6351275158639285610db92c563928d5a8b5b045c4da85ad162a174c63e4b158b5a045c58a8c7d9df626b258ac5ad022e259c4cb8989136a155419982bb09321ca4319875312f21e7c24a8b1f0b8a147c49245ad822e31f44e08117136a26ec2ed85d90ba6174408b89ad12ce265c4c48499136a2334482888f0cba37744e183f3162a1f843d185ad196a031c2a584c6996b0ccc15d8ee10a922c5c4fb8c8d0d0615fc65a45ad8cba045c4b38ddd13862c543d18989120a223c4668b3b124a3b9415d82d704aa16b46f8893d081a0c2c612c51f092a3092770cb250e5a030416e4ddd8cba1c8c34487150d76192c7a084951ca131f608b89c1022e259c1998989132e126415d8753107e1bac54684510de61d5c42789b518fa0ccc24c82bb0ea620fc3758a8d08a21bcc3cf8905111e33d41318b8898fb2334482888f0cb21d3c63e89c313b22acc341857f07e6273a63ec7231e7d029e1bc80a69603126c63e4abd868a3e2a129c2b904a52a2624d8ddc916f2a2458048218d323cc42f28821157a1c3c2d188b686b71ca41ad8a9d1bb5388e34c87210e1e16242f285930e22067c45bc90f0c5e22dc14d86531c6211646cc4d2785fe03cc0788e2298fb008c63e4a9988e62a6200fc037003d30f604a8c3c99730aec69343f387e632e2768c2cb1dc135761658d5c9c5b01ac76844d389a638b2729c19f1ca5382600d8e089b57006c6d54b3985722ce273fc2bb1cfd3a0627e8e8096a312545a84aff8bda2bfa76cc3171db113be24184ee99c3134c6704ae78bba2b9a414c2cb105122261d6888880b709e402d4f59812602541ce4f53937218c44d84ee58cba3b92541ca83163d1bd637a8c1b176d3b364bf8b0712312c664cd896b125232b41608d6f160d19e67b889b0822f045c33c87250aaa31a233cc1171ed61c942aa8b3f0dee2f7c7ba89e28ac31c9458c866f0cf21bdc2f0856104ea09c4307841b0d8919e633c866f15c92ff65fe897e822f28bc08b4eb78e3e1b7a65dc4590c0d27f60f28cba8fff118430346e19d0e11343ff4253818a27f208bc11704a61b844db872b1e1a2b744bd804b1e023d62370c253022e3c344de830b9d9a1b82129c1170616094c3958f0d1dee2b740258f011c8e33b60258f0119da3ada780c1eb0612084e65d8239046a0ac41094ced9ea632961b683350f8a21144278395179a1c1415386551949094e69687210e1e0a8c129838697c314843f54bbf8b963c0429b430b8616045a370c5df0cba181c3048e5119d90c2e1858f0d0e562efc614897f12ba21ec47888b91292266c19a836b1f16337448d8b770a421b845f04b3b86da2cea5dfc72b0dbe1b74290830f1d9a30a45df8f5f92b625ac4a1821b12292efe19a8bbf12462c1c3d687a1163e25425dfc87711da22d44c6894706d624640778bbe9e1b1cac68d430b8e5634b45688a1714f21b7c2ce86970a3a14841c3830f032e0c2c36784b9096e381c0404ef78bbe197430386091ca207b40f28da69d9b177c32e86070c1239440f481df1b4d3ab672886069cdf07945104e599d1a22143284d5b861a1b7a5fcce410e2d2e7e1868bf884a71c7c38986df142e1a5434b8ad1168608445cf86cf0da612e425b808103ca278412981ca973f065c72c85350a76115c22085e10daa0b9c305430b8a6a14ec22b84411eee2e7a08bca2f061639bc4d789b71f061cac28e86e5022e356a737c30b136e26bc39086dd0a3a3e0a5dfc2c11f190c16160833b1ad5029e5bb82c117ce1d5c18c80a7037e08041824b3b866a0aec7c54b0785822cea2d3c51d0dc50c2e3958ad31f2a3e0418589611c56169c290830d022e2be6496864112b1169e4ae89630e5624542d389590a3a12546ad85cd1a5a) (ReplayFast.packedGroup 6 0x38c62886dd064604f40c6838b14463aac11f8b3d05aa08cc13b8e66847f1b0c2dc823f064e0a9415b81f5130e3d9c713899509321fcc3d68da087170ac4043808b0e56356c0258efb0d1a2cf41238233056e07344df8e27132a261c24c87530f3e3dcc1b9838a86470c8c2c18e6700b6284a2c1c23f1dce14d2191c2b10e563bec362829d048e16e4191832a848f021c045829d167a0cbc1938233027a3b7a04fc72b16861cac6ad804b18a2027c1c68583091a21e42ab8e67056630bc13682771d5608cc3de8326813f1cac0448143048e064404f86a5145a090c2e586bb0d8609cc7334243892616e477e409f848e06441b481430e56356c0718c51013e198c7338f490b92191c24b85c2813f091c2af872b1ab6038c62886dd0dbe090c159822d044e399c7a48a091d62394c36786d3013e072a121c55f07ca2e041b481430e561af436285b90a6a394c12184970da60cb42e1c3310b5b16b44c6899b1f2a255a2d6c5b30b86261443b88ed116a260c2d689468b87170c43d88f1117225247a0891a8b870e2c15c8f7887170e2c44388c511fa253c55e892087170e2c7cb8f7e8b6726644c5895504a6249a123c14301121cac6ad8ee90fb6040435281a10dba16f42e18e9b1dfa116435d40e38e56091c2c3858b01c62da47ce8f990b660d9414a829b15821af43398d8a8b6716cc09e80af155e38b4036849315e62b022d9c2cb15360cbc65f82911581127614a86c288bf006c64240e3848e162c2c38c510e56356c0258f010b060ac45608f170aae04f422f83311e460b4c36e80e30b6605ca22fcc51048e162c2c3872b1ab6012c780858308be15cc24e8bbf06ca3bec32a887c977f3144123872b1ab6012c780858b0b0e160c22f82b115823c5c09e8bbf0caa2f0243ece4d10f92f062b9872b1ab61274628858305621b742d786c3053a0cbc15b887c893b26344cd849d12ad21f64de8f4b10fa252467c891a90fb21f44914bbf85621cac3628b358b5e1b7222fc65d0bbe2ea2123c72b08be091c045848d071a3ba45df8b6910f2154c2ab8e671f162cd25dfc48d0e56356c43c85571cce2abc1598c2e90f3172c0c681b10a6a05a4603424788be2efc6288bc116d23e6c7ce82470aa6155c73387c91f15091e3958a0910f23dc40f281ed1f3d08fe5048247047e3e7e775808290f332fc1a9849310f13e7641588250c7633227cdcb691f331cac59a4bc1977e1cac6ad804b1e02160c1588ac11e2e155c09e8bc09e2f0ac4557806d1df607a459e82328b072d3400e8df11bf6160c4134bbf8e5610b432e8e511e2e2c341f084930b8a14845df445f8e56022404386dd1f32117c35285570b722abc35d4f99885a157c3ed8e51161a38ba333c5df048a199c3284e95909e297c4c38e9513653e5612989289f1f39447c6ccbb0c0e11640364f8b83da3b527c1ce670f093e061a289569efb00ac1cb4cbb8c1609dc3034b3f857236e23edc55f02863ba475a80808abf021c04487da88bf050c75885351dfa39443678cba86b31c9c2aa8b3f0abe0d646ea845f142a172c2e28eb10a4206c24f2c88b119224044f24f779106230447c89e49eeb010401e84fa9ee7255415c895516fe249a7b8c2cb1d5204f479142eb85d63c8a479c5e311e53dbe5dd860e9e473c8c1964f6b8d8a1aec14b82b49e972acc1b98f4a9ecf3d9c4dc4f69856208da673c2d119cd3d2e48c898b128e0d145124f4185722af2795caaf0c0d3c6e1b982fe97f714ec5fd85349e2307a43074ef7818a1eaa776c3ab19093aae13c836696f72dec3824d338fc21d5c26282c5058634ca2cfc59d0b3e20ca753c71f1685387e16287349a5f0b2c2f6824d1a5e387c345801302860cb478d8cbe9cfb0ad435f4d5f9d56260a52ac49914a934be346824b1c3d240e32a890297d719c45f54cef8bbe0b2c0f28f2899db019c0f689e0994b0c246de4c958bbe1994776860898db357c1284b35861e1b7a00fc2b9003e0ea22cfc59f070a1c4a58cc2b9163d157e2af86f68fb710f476e45ad8ba60ea22b0c7070e060da433f8ade87530ae41b98f8e86172c847888844813f10f41268080805b00b44a181170616161c04f8ef712c90c2e08b858712c6258404f8f68805b0c2c01683a90e4e3dca1d4c1170b12161c3958add013e3bdc67689bc814f177c548409f8e56147424a86e5192a3452016c30b022e16242b980a7130a264c4dc8499005a26dc2aa872706ba389c0b0402d930a26a408b85891372264c24c858b0b0e209447e8887118a15cc6468ca70a7a15242a586550cb22c944d98e7d005a020c04f88a30751029e1858f6b022e16242c3858b0ae6029c4cd8999003a329c5598655109e1cac4ca8b770d1a3bec7538932814f045c2c485610ae6149c24c85ad0d92174c4d789b111f2220c19a8c8d194e0db455985490a96213c4268a850f6e0cf459287750f26029a2d6c561022e16242b98c6d0e562b7458c45619ed6045c2c585871be216244c685731316261c653872b0d1a195477d8af51e550c2e08b85890b0e162c2b9894f128e336c2b085d31e960c2c4a84561822e16244ab89490ae631b44a3421383d6084a216c5df19dd0ea60b0896284fb16b42b9858b0b0e16241d4827d12c6368c2e9896112ca256c16b830b885a0c2a24ecb35125109f613e85550e4e15846348e2684fb))) (q (q (ReplayFast.packedGroup 6 0x3e326d1c9e103d201b2505c6971415364e2ee840a958317945604d8b8c6226426a7c631130534be5e6895a9a5b18dc4b74b818d422e0267cca0119e5322e645893681c70a9c0714cbb87d618b205ac0b50b121c8c77f4cb18d6a0a443264433886614ea64fc20918db011c1194bd38a2e2f4a62ec0471a2930fe11b894c980f016c6df440d881a10725fcc5dd197510ce23e83b317f5051e03484330102051a5f9c5dd0da921762f48626846f3b1411b40b5816a1a242c4885c971b2d842998535086e04dc5118c9e970325d4567c63d13510ede1db8acf0c0d299679b86d88b3b079c11940b58b3a26ec05a8a1f9366282631b897693b70acc0f382388e2f18cc4d546a18c6218dc4b94599936611d631889aa848f0c1c6de40b5848e02d43918820816b02d4123419592ee18f44d540b58b3212ac73c8a651d0202d40ca84050806287c0208b8d1c6a2fca123c4ab048e15442c48a6513b62d845fb8197080e243c12d42478d1e162412384ab08ea1c5c3508a090bce16ca504c717070e1a8414f84070c5911d60448b8084fb17741eb88f3180e1b52123c4ab0b120a8c3478717070a371c123827d0a6628245fc427d9b8e12ac6e18ebd010a051429d847508fa18b410682b30d7e09e413e42478bce091a603c2d30b052fe61f285e91c752f4e4d78e371d112f0631e863f125d2efe1048c6a971f0fe420e4b8d9b5e11045fd8069171927ce06a89f295f32be44b04b818e2e065c5fd853b0766232a350c6a117f12cd63478a16915f22bc4f9459d8e3e1672579c36b1b4516762ce858915a1239e15c8af28b3b16744734af385fe2a946fe48e7895615447b2858911cd2b2e28d86dc95831a7461f4a19880e102a509ca21190a07bc03583e093e31a74329489d813e22741c28d2c913b027c016871f1d7e167443ec68f1b8d1ef61c18dd685470e0c6c942478d421004312409f805a045c12385e70bd2179404f8143033e1ef204fc02d022e0d643958587054621f4008809f05222c0a43ec02d13e6091a43ccb7716551f6e1c685ae8f7b021c04082d30b5d1e1658980128c8f2e3c3814247822e00b412182471626162c0094247805a045c2c582430b66091c2c180110646027a123c243002a1a4c2d682468b5f31b419745ad852e0a4c31343598b5e16d436e432385320a7431342438906121c3124117805a045c2f285e90bce1b3c121864713e5090e044808b010a0e347744117805a045c3958691091a0f9436186bb04e6399c2e585c50a6e14840c642379322026448f41f39336255c04c892883932634770899a822f00b439587bd0392005c00d82d11626004c0a18bfb09621b7c36e851d0a42090c08b84070c56071c196832f03220c3c2e58553197d072601687bd0b86191c2c183230b5a07cc76e83b3039107ce39582af0fb62c0a0e4c02d0b861ef432385ad0f0a0d64384872b0a4e1894205862b0cfe1a4c0a181f50daa0adc0e486dd17c216f40f9810103420da45bd82368fb716e436e47bd8e561a1c5cd87c91f060c8c25887bc8f930914331864c8f7b1b7428e84068f0b37fc65841f3938a0dcc0f94647828a191c50446e1811602241c6424184820cb2323cf430f91170e25b84b90b0516ce205890f1432189a2d6c5330a6a050c20583b30081160e01f80410c55157e00a80131ee9145e15c894c893b0fe46d5440b8c562cf43124117880e30d408b43e5890211f4312438b8c4e12143154117880e00fc315402d805a162408b87211a5a0e141c1859d15a238d471c43438c662092016ca2f1e1a00b2151c365093a0e3213ec26d0a2d08de4c6899b12ae24a41a2825283e7266444989c51212255449381f301320d0c1a087ad149a1b847a341f386e616ca04fc2d3159500b636b809f04fa00b2070c9f101c1038e11d82a481c3157c4b9409f8e560384043838b0596027c346829d05460c9c65f84930aa6102c11b409f8e56038c04f838b01c207cc14a829b07c9102e2b9840a87cb301435e8cbf1b16145c03383e4881726fc4ca8e95156507ce2058cbf092607ca205c2cb15360c9c09e81450f663aa20f9c08b08161cac36186bb052207cc5e9455f9ef626a2123c72b048d0fa63838ad70dd507ce3308a2307d204f470b8adf113a020a070c09f01c607cc07043e584ee3b5211bc8790a4217120f9c5870b1608da070c09f01c63144395838b01c20e34044814303e61a942af8d2f07ca394c0408b811cce32fc79641f3859637d42498cbf065a353c1368e670c8e19f2070c72b07162b74165809f01c63144774823f0b0607cc7ce848d185e1a2c43c8d7b1cce038471645838596301435e8cbf1e0a19f46bd82771d510e2e04f8f9a847f0ad41338271064d08de6648f3d0c6a20920f9c0890fb61a9204fc72b1ab6012c04f85730b0e162c11f82b103e60c2437282370b5e0a8436141f38e56356c04f85730b0e162c11f82b10096038c0f98365048f2cd436141f38562162c2c38c510e561b742d786c30d8a2cf4123823305a209dc0f9423f803a20ac6f888251bf60dcc62e409f8e56356c025809f010e0ac411f8309046e08e470e820503ce3ba404183239cce3baa11fc09f0562021c3958d5b0096038c628823f06d20d9470e8efb180a08cc13b8e6700da19f409e87850c8e125c19885ad0db908fe04f82b1010e022c3958d5b0096) (ReplayFast.packedGroup 6 0x35c4376407d97361a1c6cc864a80330d6c3958b4300fa006c2f38d83076600643438627041a0c8c32940198e562d0c03e801b0bce0b9c00c89be85cf1cac3478627041a0a7c73c83590e29040665680b517e1006639586dd0a262d0c03e801b0bce360c176889d15ba28bc502851d1d961c041c48401076600640808af90cfe1a4c00a8edd024a0b9c25d4af98e0235846c183eb0c4e07d41068e811b6616b442283350d7a238e32a86ea85db28bc3958701140a1b742898af9168601f400d85e71b060fac00c851d15ba3b2c47182ed0cfe189c0fa820d0b5a301435e86551af63b541738e950dd5238e502872b15ba28bc5a186dd0a3a144c03e801b0bce360c1f58bf10e022be400c88e30cfe189c0fa820d0b5a301435e867d1af609e476a8ea91ac20adc6b78e2891c72fc4765870111c62cf45848bfb06e63b7a59ec977167a1fa44ca8bfb965e33cc2bb891c967b0f245268e130a82268257cc07d0e562d0c00d85e71b060ed474486de91c70dcc77042ed8d920dcc382884f16ee3d3a173c33515f1045e24c8f8880fb1cac36e851d168628bc727811700fa17a4471407d940a1cac5a18a2f0dba1474727811700fa1a3c33f86df05da0b9c17487b31736144c56e81f11b0601ac7b082770ba21b3c7aa86c506b60d642dc85331cbe39d459e8ee117f62be273ac32d064e065c1b24e5f86d20c9c6b0407d8c4a18b42f4820d00fa0a4c13b86bc9c9f101c23b808b1d35045e39586dd0a2614745a18a2f15ba28145cd81171b061b3c368835b1cbe22745f88e751d8619fc34886931d6216bc3ed83690336020405c80bb1dc226847628e4f0fb93b864bf898d17fa26040dd8edf94761c12758c0af031a0bdc758805b05aa06642d24ec38c5a0834149829f053230147614e758d1e3afc106862c9cbf1cac1ad8e5f0d1e285c388862d0b2a0a7c1c34e5f8e562d0c08b8d830ba22e6c36e8513145e2b7459e89651cbe2fee19a89c51332126473a4b3d97362594517872b16861b742898b9b137e2b7459e81251b061b3c2e88e751dbe18b4106808b05262c0c1ac8bfb17e32fc4210897e9dbf1a4434989870932108400e858b17f539d66b082c10d9a1d5c5d7884f1c5207d43d7862c967b358477081f50c5a19fc4df84bb8976213457144bb8f6e39d208bcb9b0e561b742898a2f15ba17a4312862b0cfe1a3c3488b3d03ea12ec2c581171dbe35861b98d609dc338a43d687b71e72259276fc9bf1c522ddc4278ae29dbb162c29b85bd034138a66268e61060512ee39586dd0a26005c1668a2f097638a276cc8c7131d3b162db84c912f60f244d74ebd97fa0c0a758c2f71caa0d44755c4931ed532962a08986940b1774502801b03ca2ef46528c710d4e1b7428e85131441329639585dd140a079430582cd194a2c4c00d86dd082e28845408477080e3a6e3488df49d2b3a044224bf188422fc2502c72b140a17745a186df1b020eac1da8afd1d130b9c36a4db3922a25747158db29d032ddc52f8e7b122a25747158b2e9cf73b646264a058bba160c1678ca5140a1cac36e8d810a3a11dc2038e79041a0e2a73cc5ad160536062ee8d8118e1394e63886911b2528162ee8583096a281223dc2b908f53936559837310f2213a71cc9570db62712650c7c1148e1f145bb8ab3144e3c6a23dc333194211ea120c2d1048119b637d866d153936ae0f6806c9b431e8c58c898c86af1be437b83571539228e451865a99fb0d1467e4d8b87ca1102675c395072e0aa4778441f87f20f4420f4af19b16264a210c49b0932263a082c01b03ba27f45788013020a0fec2104cd980320412475c2bf11d520ee25684af10752cfe3718b39967e027c6b0830912ae2634186892912d60ccc1298b3913352cfe1848957131a0c3449480c5134e34744e283450a822cfa59cc957057224a44c6809f12d60ccc58f879f13ba2ce40748ab0981f2acc56b8ea496530d141b98b2119ba211c3d18b770e8a0b6c5948da0966b0d142a0875a94230dcc5b8869f96ee3372204c69f0d321022505c729188d22fe0bd8cea8e9b18f44bb4589931a3d8c4d843a79b56262205ac0b5074e00b42c48b348b3f198c45f86bc874f16241d387231e69157e0f68608847b14f466c414d82ee053411e43a793761c8c1d3859f0b123cea1d3c723141616243a684b1181e0e9c2af474d9422167c39189950e9a2592717c63912751d3616080b5130e2404464888b0b120dac36c808f105e20b454287b713ba216c546833d0e1e15243a6868f1365385e48a8b191285167e3918a0b0b3d37c60d4839a942337c44de8e17141628444194e178b121c4c2aa81971c5e285477e4ae18fe62b8417e4a0b9376282c70b85890e461a5c38a8bdd052a38e271dc335108138e635e8e358caa2102505ca0b13793876351870e941716245054e178e4616241c187129c1f1774707474d893231942ec85db08de01dc3a64df18e3a26f25c8c3b3080d051e0088bfb172200440a38440801b25fc4ad8bfd001a3b323b2c7650191375e33986be886720b44ee8b2a874f12c40cd819708660e9a2afc0110abd071e0e3820c9b8f39ec3f944a38ba21fca237c751164a1cd423780f10945370e0f5860e9b7f09a41284daf85723192017c039006a00bc45c446f8eb21cb4078846e9b5725e41e489ac9a9f353c4c24bbb9776)) (q (ReplayFast.packedGroup 6 0xae416282c316e61b6405d882f106e293454287ef155a13140fe852d0a56208c0a783a307922c6c39b872d0ef21d9c3a4812d019201140d2817f021d05f600a817d1052336c0a38cc702b205346fd80b511ee126c009801116e61b6405d882f105a2934542885b098a07f441183c910560a0c42183551c7a209c5a984ba8507126c6ca41fd802a20a466d81eb11760bdc5ae8b4c82fb051c663817d1afe2d320bec14d1bf60054419871b0d1202d432f8711162227fc1908dc482b3004c00a801106ae210c0a68dfb016a23dc24d8147198e029c3fd87bf16e61b64417882d149a2774262815910320e1c09882c1189a061c05087f310fa0e9441289d30aea1da400e4159828e331c36c88390e8a20b44ee882f0f4205346fd80b511ee126c5b98013002a00441ab8843014e0c5c0ac8397072a05540be81fd04ba2e241ad8cda83fb05346fd80b511ee126c52684c50fde029c00a801300221fec3df8031069e07f459287510eea1d646bb828307462c6a1a7c14d1bf602d447b849b002a004c00887fb0f7e15d4235801d1aee1dec44c8739078e20aa0acc31700260054008835710860f0c0a68dfb016a23dc24d8147198e2dcc0ac86d9105e2934262882d13ba0d5c0538015002600443fd87bf00620d3c1e381fd105615d425dc89900390f0e198814d1bf6095438e8a9d0df507f624d8a4d098a1fbc1e184490a5e35dc05181830ef21ddc39a89cf163607f417e434f96e6056436c882f149a131441689dd0ff61efc018834f164a0ae46098ca90fe606f41d2872c86af05346fd80b511ee126c0a38cc7002a004c00887fb0f7e1b644178a4d150a1fbc2db84c50de62a3437486ed04ca113c5928775163a35dc1d184ba814f05346fd80b511ee051c6638015002600443fd87bf00620da41ab8b4d0db220bc5268a850fde029c425849b0a821d1c3798d7f1e5e1ba42628331068e336c2278a9b164a0dbc1b881250eb234d42358a88814f05346fd80a70a6300745bc8a7086af05346fd80a7003a0da43b440a78026005400880a710860dac5fd430b86160d5a053caf306d20dbc1b88833028e331c0a68dfb0db220b442d882f0fde1e8454280b511ee12840098015002201043fd87bf0062242c12d8825146e1d642718cdb014e0cc41a3834915362c9409285450a0314bc22586e8814f00440098015028e331c0a68dfb016a23dc36c882f150a1e842718cdb0ff61efc37688410a8e151432a8b250cb2029c79e44e38ff61efc59082b9068a275c2a3854505b6098c592414d86e605321a1c4a10aee14c45ce84e2829b1c041c68ac5169a294428088250d060d0c4168a47153e1c1c41c874513ba20bc3db8a85002a004c00887fb0f7e00c4401881905820cd46e68381072e0c6c3b18acb0299200e1a1873f002a004c00887fb0f7e00c45628b4d19ba336c0478a510a022094341882d148e1c1c2b9867f10663c4c401806110223e0c78286cf00d23882565c85b13ba281c07786cb058a0b0c58784e690072b145a68343105a291c3838573153e20bc5428a4d0026005400880410ff61efc0188b79003a226427c8f75105613f4258884b11ee36443a3857b04ca200a562c343105a277452383730a0220941ad8cdb1826186400a8013002227645fd4a8384ce08ca528c1471756331a436c14710d9226600980150022010401d85051ad119b6020890b0c55156e2ee862a8a03004c00a80110ab50d0e0a386d9198d0c2e44c866c828f051c4158013002a0044020803b1b65051e0088013002a051c280801d0686209c1858cc90c7620942adc04115890c2e1858dfb028e0054009801114a2210c392855b11ee12842bb8b5917f529461858dfb028e005400980110ff61efc018872b0a261b941848cdb08b70ae450843438e562b2c0a3430b828e144c53c41478e56005400980110616208c42583c908b6051c47b83430936004c00a80110082242c3158b430ba2336c36f82b9061a1d4c41387dd1a19051e00980150022212c020890b016a00b404f8dfb0c5a2e6c315881915e62d0c33f86cf0582336c36f814706660c342b9882715061c2a22dc0150026004418588230c823322185c40f061610b4419430b8026005400880411ca60c2c66d803b1e020f8422d846300d61cac7b5430b8026005400880411ca600b447b884b061614f42a088430e4a34e2185c013002a004418588430e4a19bc37b8833161a10b2185c013002a004442580411ca600b447b849b068a0c2c2e88a21106607342168b89077e2942562cb9b106514062808ac49b6714746b44d718aca31a2691c373057233f2562c4a9158933ce06c81af023532b6310856504f2279a655c56509b1301633789e697f7314440c486d998e20cc0098015002221b25b1c5731c992aa62828aa8820b1434023830701f603e40828040807b03ec07c8785007913c6278819d08152c065808702967b0cc43a3402980523122584c04908492be66558ab901f637da0d8cd150112312c0b5c5c50b9a05ac0d8460d890a108a1d6c05b02e217ac3068461075a3b3c0364815895a0f5c26e805b0c190b6647a80b5121902965428a4d09361d1c37484c504ca05642278b250e7201643b387d1102a2be405280c905b2228c3f940a5800e02945b14af9949a126c262844f0792196a25dc46b08550bb62898d2285cf) (ReplayFast.packedGroup 6 0x255a22ec7250dee1be40b886dd0ad201b413885b90d8908b6392866f0f0e1b7c37b86f902e209c4036846108ba183c1168f6a8f0f19bc39286c50dba16e437b429385420a4c35e47678aca3c0a3b0c3071df11cde41089508de3006c2f18e6e87ab0f5403646b9859a0b3c04040d181a2020233dc67b0abd105620a8e248b2b164c2ca44018bba321436f830f18be360450984011c7d1ade25a87088b2b165400842d385a60202315c01b0bd231ca22fc51314590e2e1c5862b18e638fc22f469d8036005c7ae86088d1b1a2c34680108cdb12d45f9464981de0762322c2cb0659172e1608d6f1899170e46d884c8b77193424086508b471a6c61844598c9a194c22c843e896b12d425980808b071c3c3888bd1033e00422adc345152d14c606c817109b1149639386de832f0cb419381970719138e0a389be8977051c4d044b9870a0e0c00844b78b460042069c0d30101121e15c8b7e82472ec46c840bf893616dc2628123018602fc2dd446b849a3c92229c68306f61c12224c5d9191110d625784ad01021b3c3b0443183b62a0c742441d87f2101e1e7841c854b3b5c4e042498022082c124869d05490f1e2f38403077713cc2c683a389ee13c427943579b52379a194c6090c0e07b41ef806c845303742b384d883e309dc0f842238486102a020c5e508b23664020417f840e072a07ec4b9096e020204ec19f1789020e250817e81030204041408590b6291c03088c709cd020e0428083002101f62bb84a10fa901063228624807f1a1c4e1809d007e010433084930d7d01064e1809d0e5200fc4e285e5156e0c84103807d0caa03f41e3804081fb27142e1883b134e359c4c640418e52271419081f5007e179455b820700fa1954194896b0cc6288c3438625045200441c686490802010409c82d301fa088a114c35704510ca673d824f99f62f32114c2290356081c2f28653049e04d41114229826e14e203ec6870bca1afc2df85b5091a004403e85c31719088e36c882f150a27144d3884113ae1ba419889570a8205cc06e898c81fb27140b4815f065238ec4b5403f8e521ae435a82b105661a1c2f2822300da00fc2188010807f1a1c2f2862705661a1c2f282231c42269c03682b1054e27140fa820704520eec325896b08aa10d401f813f05a6189401f80890db220bc52684071bf22e1c07e84f5017213f405d83a2880f0fac4cd84070942109428f8d6316b50e8e2db898c84470acc4e286870bca01a411184490c9a192c12683a288930a9c4b583bb076b07d4190422385620044615806900fb179403e409d8d0e270c1da82a705660ac41e1806d013a00441c6848d0d76195432f89c5005225ac22486d9105e20e4542874508a6172c241862913ae089c1118cd512ad114e0d181af1bda06341ce8a9b1f0111264e283c794b60f1a04ec6870bca027431343c78a7a1ba21e1c66109261aea04ec3b505620acc34385e5040e089c1118229013a197c54e864d0c961aec37f8a4508a6375204ec9c3054e07d434389c5077625ac36c882f105a2a143d089dd078619543308a230d6e06ac1e38957013a1bc44cd853d170e172a1e3c1ab06a630ec78a8c190b9502764ab8e39013a02ec07480ef023224a21e1c6870bca192c35d845307470e8c5cd43bb98922a9473d43b58d0e270c35e86c3092a19741d2c9b10c7a25f21d1c5e51b32170c1abcd971b310d56349869100210d3e2e585c9092a1492190c5e51a7d0a3e4b18b0712410a0e160895c848f144466042358d1e2ae2109c66f152107f606d8515195507660308a3b037505fe2bb8a7700c104161fb810482fb0c1c02381eb048e27f41098afd059e0f442c14159806a00dc04e414d8e060a3c38341478bbe199437b860708c22b92087c2b30d89032637d856b16cd029e68789348077193c4e686c10776123421f40319c821c442438712802b022c21f401398e60ed431540119066004c0088015003a20942f2866c803b007466481470c72331a00ec013002a0044020890b10da3cf42ad8825028e331c36c801d0026005400880c9109605342988dfa803b20b44ee801d014e304c100885b105e1e84542814d1bf60054009801110da3cf4064884b016a23dc3fd803114a628dc3ac84e3108620cc38e88b6803b242c0098015002201044368f3d0ab620940a38cc70db220e43a2882d13ba21b479e8cdb03d6004c00a80110192212c053814d1bf61fec01d87bf16f2242c11a8233060e0a9c413839b034a29c400e80ef1596080418140c9829a37ec0098015002202d447b80c90a82210c38e853d021e336c1ae8832821f051c66386d910721d1441689dd105e1e84526814d1bf602d447b80c90a8614fc24d80a7042a005400980110ff61efc01882b918262cac26b87510f0e043c16f84c9036a07641e583c901e212ec415410f829a37ec05a88f70192150c00a801300221efc3fd853f014e051c66386d9105e1e8441c87450572135c3a78781105a2774595854110861c7429e80c502f21e9a064c0150022004c0648819058205346fd80b511ee051c66381590936029c3fd87bf00621b64417882d149a2a143f787f313ba1314799852d0a56174443e83a5189a109c2248825037a174c0938f3d106609543328da68193051c6638159029a37ec05a88f70936085400a801300221efc018831702fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c3c4896506d6080c4df868f0f12259419a82c1016a26842c187c50f862ddc54287b71cae0c6c2948ae08f131c8c5e885950e1d160e39186550d7a1aec153848d1892160c4b2420386e6080c04786d88407295c1014773855a0e6a101c373125a2a7c101806f00e21dca101c3730db2080c41c874504c11d366e58ab8840724b4445874f0f022acc2b983730e0a1b64416883913ba1d141018075051a0a144d58303073603a40d480ef132a2aa43a642038db220b44ee8ab30ae60dcc54f8611111624b43b98be50af6061c1c0899513420c0c16184b1040627544bb4203964a1e24321820290c3218449d492d8cae26aa241c48308fa14ca483c747130d21e614a80108b1b16342c8801090c318fc4d547f18d422b3a111c7a709ed03e63d384f709e603ec07c82228f4f1b3c4e584b4807b100c202803c8ee726ac32c89e480bb15fc02e44618b2a1c521f1c46107c517e63948d708a370dcc66e44c38af60ddc383439f868a1d1a0dac5f9098502665168521045a25a41cf895b036a026448a80190a0e250c4ae872f0fca1ea475187a6873f08b41cf894312d2146c48a81b510de2394456851314f225ac22d8c0f1716289c4ae451b906224b41cf89430a3606d443788e5115a08b44b4882114f225aa1cfc019013106d60da845f12b507be0e081ee836b026400c81b4871f1324483810c836b250c43788e5115a06d44ae850714f636dc4b589690a82257c55880e91ac221e466e41b5836a148448a838f12b2250c1cf89690e4e30a4077841106622a621cfc4bd0a82257c05a8f5e836b0e3c24c84e11286026443788e5115a34744b485410a9615244af80b512d635846148a630752337441981f5036a17443d18b7714be189c6398a530cfe0e7c237870518ee135a1c7c51d1a3a25a42a0895f016a25ac4a1809910de23944568d611852348c34f8cdd10662af426081f50eae073448a85d10c4e19fc3828b7d125a0c344e440999e1a02645f08e46813328bc48a895908be256c0258963005a257c24d8a4f12ba39841f7863b09ce24b43f487f11e021e843b98baf1286385c04c80c5071e2182531c96b10de23944568d610d3d29462f08080949f293c38f8a50949f28bc4ae822d12d225ac527886f11ca22b4289872b1d5e2f8437289150612116c4a14a4f92c600b44af8aa512d625844ad849b0ba621bc47288ad045a25a42a08a4f0dd21bcc78386570ea21d3c699884f1a822acc571857b14c52a9675b822d12c2258c55283091ed92a964b4802d12be256c2a08a4f1d4915ae24a8bce8ad31c7401dc0b50cbe1a24634856b153a15a401d80c888e711cc1428758949f256c2a0849b108a1f8452f84c5077e0f244ac8aa51b6a2d44527895c954b36d428e895d14f215dc4b54a998192259254bc59101f62aa2544c54b0187030c5b94a838db220bc542854910da113c37440a5949a02942db4a778b2a1c4a528ca7b12ba08b44b480b512be29e468d85130a4225644ad891514a23a9c00c8e4494a3250c6148b3480632e9c3478a8700621e1c2c785950b66243c5e785e70c5a125423b4a0b8bce17a405648a38a2a136457680ce9023325c54c40038006228a18fc4e1063d12ce00d8810895f0b0467444ad816a2cfa14bc29719610f1e25983c681ff159450540d5895a03fa040c0d5010104e609c8080826704cc040413f827e0202065c0cb0101033e0678080819b03340404145828a0202058c0b1010102de05b8080816702cc04040ff895e020200bc01701fd28e649f864312f528de48c891d0e8e249a50bc1a30b8d284e06c856715d128467b9898a93ff05a40af846a93f302ec2db49ef97e2269473489271b5a26624e9c541169d242e1b989c491ef2c8c4b844e5826a3ad218fc31f09ca2c8c077891691b71c844fc48c79c32261245dc1f518d504ee09d8080916f27f406882f29133335c495487d8932283a436c4991a890b4e16882d290970f445c748438aee2d94030469f8d3e304a342c087032d01de03a80770d0920ee1b988ce88031b746ad85dd18be146c56e840118f20e2a07cc0f91bc920ce66e8345184116ce0cf85b28dc7144c37140df813e144c06f482b86aa18b2245c37312ad0c16245842281bf027c525883105da3d942a880de813f2f84517882b016a027c1168f0d18520c1443b88ed116a262c4c6897f123228444a3430592a220cc4b58929138a1624182899a906730a44de883310ee23b445a897f14222462419c92304362652113c627044e1b0a415c01900590b3e36882cd059d20a620188ca904f1c4c55d8e1d104b0e140084823853e0842410c2b9165113b625a8c3509da1b8a40cc5a11ae920462f18e069007081c51c42cf859e37fc6c147258e56141c00c8f308df30aec3af45cb86d6172a33bce270fe500ee1358271007511764f785651e4e32aa16ac089010e1a92116c2d50e4a19dc6ed86df0dba1be416a845d0cbe08b476447fb86da257a335c061129102e605c808085ab117439286770df619ac16a8d610cbe1b7458a8ddb0662141c28988030ff61e7a401cc290fa91fee6148f508fab25444918b1f130d0b56392867708ba278c37d816905a91efe26e88911ada2f0a16ac7bf05aa285a3dfc59506b22f3a3d3ce1712b519de22e86770cbe08b44f547878e22067c38746f98a460c3a2dcc96b0576) (ReplayFast.packedGroup 6 0x183c2ef84d28e6f177c4f24725837e23b43d08a8506760aec39284a111e21bb429e8c031a2d1c96542872510911cc632e89e48e4b0aec3f985d10caa1e845188a28837f2a140df8b928bef17dc69841bf950a150416c884900e201bc02787b70f420cec15d837905ba3bcc56a80c1098204bc3f9877b0f2a06fa2d1c0b5008614f42a8802d003212b429080b512ae08b44e2889d0b72263449480c50b451c8631c89408e3f2edc17b80bb14c2133200bca6b1466067400b4717819e136a34ccad71b2119e62bb8994891f123c1ed84248cef307c4bf4481910a022c44443d18bbe32bc3328e590c0e22241ed83d101162214240464785a61b5224ec49d0d71078e0f1806c8b4f07343b889be8b47026419d8db88087117c39586dd1e1a25f44a08cd312823c344be85211252010c28381011336263400c89570cf203142ee838b19060efc077838e86170c2c4df44818c9a1944240843e8aeb1504193c5770c8d0a7e1938e75032e0a7c313450b8f9e0f32273c5dd1521101636784b50c4a189c2028eba81db2f9451d80ec88530ddc0d28dfc837703bc0dd430b8e4e0c2a17cc6870c990bd606880b8858b17bc36b8c430c6200fc4dc42a3869634246ab420d87ae1ae20fcc2f505f21b4440a86b883ef178c52841b38c7224aa05fc92b09ce254c66b84e712a6244c49588e110d622a428585a70aea255436c882f105a20e45268a850fde291c3a28677129206cc4ab848b03ee373455984c3153e023c1558573017e03a417f83030d960b140fc8079139e1dec3a78731025a1514214852e817f238443588a91552251405f8a6d128d06ce48984e712a6142c2d3857512aa1b6433b8949105e2a140d989431d4604c43a380e914e2251a0d9c91309ce254c285857512aa169c36c86771292163c41c8745105e293415189131256238443588a912a21a642f28bf7141a0da400888550556168c169820d11de06cc55c8947017e251233bc82d10b603bc2508b5b172a06ec1f5857312ae19dc1b48bf712a119de0778677060515d62d3850b122615d44a480ef160e250c23a89570916076223ac71d08e91b8e2ca82308cef07d412d89508aeb139c4a9892b0aea1c6c39b45a789ce29bc4a9450b89ce254c4a585a714de244c0778953016a255c285867f09162dc418186cb03ea1b64416885b1661169e4a484e712a624ac4a580b50aeb255c285867f12a217943218ab91289139e187857509ce1c944a444e79226139c371894689cf03bc25e849906ba255c24581d91296227404c81311f121ec45bb85d10efa213c2738bff0e0915d618785750b4e25122bac92b0c76253a285c70109162eaa234cca513410e0e2a3875086bb29e41ae801907060d74711850b0a0e144c2908575132a11a404c457586ba388c290892288d330a41b48a070f5a25443d083330fa90d761c180990a0e144c29080b506ba263c4bf891b08d22524585822d133111a6283835d0a3a25bc390899316860f0631d893286bb0e0c04c850b06d21c042838513020214742908721016a0d743b787ad0fd20c7c11682c108d22d0c734828f1d9a2c1c724871f11b224742ba85411a4e17641e08d2488d31c040808677125e244423489388cef02641608be88c1b1504546435d8cee26cc289850707060264160870102021fcc2e8835d0a161974306467786ba0e0c04c850b0e02141c28981010a3a148433b871716ae248a33bc65d0bbe1836718859515a10d76283838301321c0428981010a3a14841ae89731352247c1f78b57165d0d7628385130a4214741c180990e420d7441385d30e020404160860d104a19da413c70102021fa418f857315a21c5a1aec22d01321c0408080b512ea261449088c707920b04692835d1c4e1fa4412cad10ae60c7a1aec985149a19dc7098a8f0a7a231c1ae894e8c1b1fa41c180990e02141c289810118c10e0e28583850706004439085951ae9142e285860c84170e2c3de808b010e082c50c8eed1b251ef663d838a8e3f25c44a2896d1616245a38bc97708d2248a05fc541017d183604c88db0a3a148428980b5045a18344de89b3134225dc4c38923161625447538f5a8c1b1c845434583923a03144c0450b8e423afc53b4475904e1ef42ca4231904a1c4a101c4751376160c101892313561c5c4bb8b9f18f9080e083871712ee11d44dd82030caa1c7c496850b0e56125457a86e50d8a1aec118860d0d4924b623a89bb0e5611d44dd8203020e1c5c4bb8655092a147436286e5036308c40d8471f88ea26ec38f87171a3625da052c54101491dce0158772880f0fdc203488b86ee3df238bc7170b051686633895088eb11d42c144b78b4212da3f2cda9188d1d6e2a38c0c8b07080c4d9431b85722a2c58c42038fca080c4dd875b01be24ec18d868f137e160c5be89508fcb0c6c34787af137d1d6e4d0831b0d1e26fc33f820313760dcc382884d150a160c4a8834516fa1d1c512893b130e20c44914583840600644dd431b840626ec18d809908be00644c3889d12a2268415c849b0b06248c06285b70fba1f943a987a916fe17dc4d5458384062da44dd431b840626ec18d89bf06f2160c5b489228b07080c4dd801912a20cec22f898704a628bc4ca431b840626ec05a89a108be006453d8789130e254461489950132150419d8b690eb6248a101c203137e)) (q (ReplayFast.packedGroup 6 0x1f0407780a7148e23644728061106206fa149c095028e242402088dd012224142838a4b11c20ae414988ed19420b62149c0950122241402088dd0a0e292c470814712121c0404984bd0526150447a8ab1113a03a46b088e685270244482804111ba141c52588e1028e24247c28dbb11b1051e048822d12090256048839912090246048838312110246628805100a601bc0388073009e02547bb87290082237431888fd028e07d4472803117b224345bb87c501210256039807100de014c02780510e62051c0fa8095012611a4486829306d20e6c3e28b7717b20e4c472446980822374039807100de014c027805108d2238439b8a9085271c8c1498a7688d3051c0fa809106e63bbc3e244118d9e1a7425a40138d9e004a0a3c05100e6014c038804f00de051c47e832113c9051e1c189090e5218c447c814712010e0e38c838287271c8c3c48bd10d2a1b8a1c1c09501260e6c624836906e62394486872317a229da196c43519810be60028a588443088444d81dd01a9088606d889b03ce378a020c221120a01bc038805100e6013c02980410c722bea16cc3451eb10886037807100a201cc027805300822bec31d8f0d11d10106039807100de014c0278051008227920eac3cf09a906fe44e88f480830be448485e5008224140df88f90cba10b41df864311d20c2c56188f111da21b436c854110720b643a28090837f0e0c020c019008102461b98f0a808301042f2821506420c8c0e340418d0e238417c89090bca01cc038806f00a6013c02883d11eee075402081bf076a02420dfc331012a024c3c78791037e1f1c4728a2b06d20e4a0eac05100a601bc0388073009e0f447bb82f912122e6c1908a1b076607d4169809111ca00143c7404180a2014c037807100e6013c1e88f770d0e238417c89090bca0c840fa80910f1e06fc472832d14361934511813d008102460ea8095012208821e8c65d08f50be620888f90bca199417c867b07a22a7456643d1995e11a433d86650c0e39641e884551ca215bc7844469992a201217cc215082223e42f28665195e220417c4411845a0e0e31f8904867309ac54e4337917a223445c430d8bbe157a185c5e51b390b164d88043058a270a0e4c721137106de122832c822701b46d48aa68087072428e845f00863cfc4e281b7068a263425689a70e8e21146d08112836f010c0e4851d036d072639586df0616010c6ad892908be0724283899b01de0c344e2898d12fa0c244ab82b9068a1042186c72709c50c2e22f898d0086162419b8309061a2ce44ab89290a0e0ae44cd8d6b068a0ccc4e2830b12d50cde021845f0b12263429289c50e562f845a183371252255c28382b91946266a0e4c1c900850cde59f8042836f292c4ab41138fd624a2055caaf0ce63a5a001c0250eaa204c59281cf191e03043f9800310e9001608980ab000a1e8419d82bb05ba13bc4a08337116600940df8a85109234ac3764005842a00143d08a8506760ce437640ab950a212419d86ed08a213bc1318025037e1edc15d836d1de62b540db81530eaa204c1c187f30a5202aa1c1c26318fd02ae2778a851092098c19d86ed08a206fc01287550f2e1ce43bd87b705760a1c055812f00ea06042914005857606fc2778025150a0cec376884908a20b843f982630eaa1e5c3db87a105ba130466583830a520014143438389de2a14424826306761bb42288025037e11a41c144ef8f4228a2234ca8506761bb42a3884908a206fc3db82bb08d213ba291c2591de513be17087f28227044c542833b0dda212422881bf0f420aec3f98a4106720a8c6198cf482272a1419d86ed109211440df87b70f420aec0898b2714820b7419c82630982332c3a888b508d1044e542833b0dda14f439184bd09de163c27e8a710b92063c0898d1689df2a1419d86ed109211440df87b70f420aec5938a410672098c6658751094222e423444d38ba62642252c8cd111e2742241c5df13d111a629484a5036e39fa170c2631be617da06fc0df014e2a1419d835d134e1d1c4c641c996721b9206fc1c9014e1e8419d80b5008611a406f82e1095a26341908483040e03f2241c0b50086037c56085a30d0e2e6c2418b191bf624a46728b8d0a4610f427742e1814e168c3d0833b05760b82234c0a70b461e8419d82bb005a0b8625586e68393029c3d081c9016a26fc19d865d0bbe18240e68bb48487090c2d941c9814e0b841ae8a4d134e144c2838521131a15040e442e18f422a1419d82bb10921bb451482dd0caa14f40e680bb0c121b3c2ee85df09b200b423440a78f6e2a1415d89d706da2c8432a8ef315aa08ec17085ef0406029c23d845f130a00b42e984d313011b9e2898c0309b1029e3d08a8506760aec25e8b1f0e8e029c016847b8bca0be2053c7a1150a0cec37380a717c228da170ca8516421edc1b68ad502a6275c22882bb067a06fc3d08a4119e906fe1708905037e0e661ae890c837f06fc47682e1120a02540498a8506760db459083990a7a1f045238725017611ea392cbc711e2018417688f489a714a43f942e180a6013c038807300a201bc1708f770f422a1442485fd14510b860df88ed00e601c40378053009e01443d08a8506760aec18b872511ea12ac42486ed0caa14f417084dd07ba28a447481cd0c12177431b8afa85c302ec17081cd0c12) (ReplayFast.packedGroup 6 0x3c8a2cec59d03f91bd60ae83c88dcf296c372c2030dd108ae08e811b04560c42371c1590ea51a8e47b899e851f0a3c4c944d389a6264a1e0c993078225ba00fc47916ee007a34fc38f04691a765fe81d88cf70dcc077821b03b2252a332c8771232116c4a34623866e08d230fc9b71332242c4d2897b1086262a048c87b133214a44a440719966065a017c02f012101060178070800700bc0208002894b010425242e180820b822fbc04119e9146e01780410a3502960178041014916ce01780411a3111ce020802f08e5168e01780410d3d1626020802f106515be01780411041157e017804116010d0e020802f068514c601780411b1914a601780411a451496017804119f9148e017804119d5116e020802f08b511be017804108dd14360208d26801300bc00444f7805e010455e44ef805e34ca1d4c041005e0ea200fc02f0082007a275c02f00822cea271c02f00823c3a256c041005e1d8a046c02f0082023223dc041005e188a093c02f0082049a23cc041005e3372238c02f008230e2234c02f18790f2e01780410795119e0208d50881300bc64743db808200bc40843c98082332a1ccc02f0e690e3e017872c870700bc02089ce86bf00bc0208470866f0104017875885f700bc020873a80f300bc020807885db010439c40598082016216cc0410ea10a4e020874e846b0104592421387b2119a0fecbc1191505860b089b4837f36a468b416192ce3e4c49e41598582259a0abcab3137104864e18967136a26b42e9816080a3179c2f48d728073143457c83ff10b213dc2f48c14806f305427a40358caa109c32740338d7222da017c035006600ba01ac121119a29bc01c88c5006e00d418082b713f62322019c121119a2aac24b80328017145438e8cad0aca18840fe84d50a62002c1af40339402344a017c033005e235401b8035105a2774599403382423312017c121119a00cc452802f0c8622c2017c02f117200e446280511182177411a405182422334019863f114900ce45a8039118a00bc45c858f0362055c45481bf080600cc36784b5040e189c20488c8806700e446281bf0806014401988a080a3163c28484f500a23054351820910b900ce019803502b106fe01c88c50b1e00cc01a87a709e614244508159818a04340ac876c83630ffc3d389d481f30ffc28680f882af00bc45c8039118a055c70588c882af00e44628121119a22c431e88c10bba07ac347805318e100be45a84e102422334500802e824304844ee8037006a0d7459988d4824300e44628121116228bc1ae851d1a3a235446881b100820dcc45c87c1107e00dc01a88531036393459089d711ce1ec42bb815704c211443be802f1995048622f8121114206fc460864117c222920dfc121114228bc01c88c50e561002090ca2f117222d401c88c5037e23040908499006600d4062810d0eda216c68941bf945e22e445a849900722314019803507920e3c06281b1803222a2090ca05115100e601c88b90362048454088b5006e00cc01a8a7f0dba22c4287863b114222945a188a905723bda0d8c039117223340d888d51b820da401a88cd006e0b620d8c037006a0bb2068c60b0c1e1b442f185e1155e034417b4121837e22a409088cd0362234431888c10c6e18e445888a5042619bc0f586d11986183c37a88b5077e0f6c37e853d0e3d06c609088cd0c6223040d888b50242233401b803505262354176c37305b329bc1814293816a22f42a0849b024223340df88a90c7222940f586d9105e293454284c512061ba20d8c121119a06fc4548039117200d45558631118206c441689dd026222b4384863703ee22c427f8cf6837f06c4416815993ba05620d8ccc5024300e451788b8807300e40d8835d11a900e64668631118200e432e88c8807300e44688631118218e445286371162048445e81bf116a2b0c66185d103d622a414984a11a250a4e09088bd09423b920dfc4e1005e15043f48a4d150a2d1c1df860f03d62c8445440398c62230431c88a50c6e22c40d888d509c200dc01c871b0cde1bdc6cf85d1037e22d401787ed101a187c33f870f19021c4435e878708f221e20dfccc303d215ba0d8c121117a128401a80390aee13ac3be8837198a00e409088bd094200d42bb84eb14be213c27083370242232427086110cfe1cac0a388c10c6618d445888a50a3a12545f086e503621b0a0a3c72b0bbe197421686bb091a222432541218242233401a80390c6e22c40a388b509322d6a0a3c121119a342c31888c08243184401682ed01761544255822d11a2048469e88a902b229f436d4121805a0bb405d8037006600d401c88a10f56043436587e70ed9025606d81210442011c18381ad0d72336408f40938d9e178c2f0871681230b0c70f407396060a5454340718082216c64e80f1148e21f4383814d05f63482037c22d1345014e30583ab1441014625b8e04809f152462b4021808200843a58044808302444828093008223d40168513037d010604a8107028e2424037807100a201cc027805301262bec14988f10122241402088dd06ba24342bb81bf0a26147447688e9009615041f789f514aa23e40628f0111c106fe0488a2d120902560488905008223745f088d881270244482809300322382049c095052623c40a389090122241402088dd01260dcc6fe88e70f86))) (q (q (ReplayFast.packedGroup 6 0x94e07a82ad0f3a1daa115c2630bed08960378c5a823301bc4d18a5b00de268c2a481191afe252a08cc06f13461524546895f05961b644178a4d02321ba44ce8655089e268426285df1522125c49a8bf3043318e44cf41898a9221b436c844f11bd046632b854900de2e8c4d1410d81e60bfc0c48a0281671b644168a0f1506188a031c2b90db220b44ee8a4706fe20bc3d08a850fe60a8c192830105fe018c48d8a8316b6119c50140638db220dc556882f0f420ae4062848716e6043410c806280b70b44794400d8d1e177412181ef157231ac3128bbf13da081c1fc819b0322089436980b300b600345cf80470231016e1fc81ef0bba271c0f58a91082a105c17b805b0b8d08962ee862507f2383c63585dd0c4a2efc4f6819b032207bc55c800d008e2e7c1fc82070bba1b540588119823208ac112841715f9003631283eb04862e9c1c28701020202d41b4835d001a0c3c4aa8999124e2d54129430f98523a8c1878e330db220bc54280050e8e252a0f7c1ef08c90f761aa8c6a83df07bc1ee8bf91b52144426f41ef886a0f745fc8afd07ca07bc63585dd1586133c1ee8aaf0d52036458443e587ba03540f28afc879b077c68343c18d0e1afa069c0d509aa13641ec80d300d90e7606a872c8737011c1198c9f040e0044067873486df15b438d8dd118510d662a28358806b14641cd40078d9a1d7c3ab87bb0f9a211418c852b0dde08ec01a4001800e00041e643598fee2114280432d84020dbc17e42e185c215142a0887705250b8643f89810a920a4a16fc8390e8a20b44ee8371117e0e5a0bdc39502f60e720dcc9810a961524542887f0fe60b8437540638a9615243d08a4d09920b7c16e81b503720d2c03182d8863f18f44ce408d90721d144168a47105e2a14046823505261c1423987811be10c3e49289671312268c585895285d724744af84af06f20b0416acd890b650a863888e0c84d30f742888495047e10940f48048847f0f7428884951b520cb4584422788be051a108c3730a52007c05d849709b1051e1ae8043013e21dc4c2814704173b4c0a8c3730b45051e1ae804305ae027c5f08a2f0cca25fa081c4c31a820cda070c3e51721037e32e84b6813f027c25e835d00860064016806f0936150406f8a2d0a0e03845638ae30cfe051c33c8ab281c3027c39580df0dbe12f478686f1145a2b745a1801906ba174436786d10bbe178408181510416084407082eb017103860578139155e03846d58e54842300441c687db047e04e45578c2e8417021c16a8df50926106c65f8197027e03441348ed082a30d7404f8019145a141c25e802d00de150424d804301322a3464688450aee0a0c3ab410381be177c368835d013e006451685070e5612f478686f1005a01bc56e804301d2386c0818087033616bc6b081d9132903860358eaa81bf3c3404f872b16860064070409f9e1a12f41ae8043013e1cac5b486dd0a0e0844037802d0bca1b7c3438b9b061e167c1138e6706b22d8423b409f96d2037c25e835d008628bc108806f013e3e6206fca2f01be01bc2a0849b1e1a12f41ae80430542082c5168521078215dc18f87e914be2a143f7884f0e8e054437443c1897a3c3406f806f0542082c1e042a186ba010c5f0821081bf3c3425e802d01be28bc105c5dd0415037e25e889d013200b4786835d00861cac5b48a2f0dbe0a8433f80df13b10a862ee8c6b18e2089402940df909e21345bb80df12922c1c48942118a4e08444a4867b12250846108883b123508462a08dba841f083c108882305422b7a25bc5df0d6e0934677864d05420842236c0270046132a118cbd1103212dc11843cd8e620f320c0c0a3029e04b20a8c2650a5a054432a852b0896109c3838703029a060433f846d0e4a2792097c12f0eee0e0a34fc0c50149187e13285f6853301844ca422d845a0a622c1c30b1379157e3f48a5f149a213c5a384c7078a157a166c1a900f21e0a14cc45f06ba242c1668b69124e00644aa898b145e266414c82cd16d20064517835d13de2712166c35d138a28bc786845f005a187a14cc253113a0ccc04c41c78532071a0c5c2cd0315144e33887fe81830304063869e8a1b20bc416844913ba14321cdc3dd01262b0a182c6cf09b1057e08d815f017108761fe8304830f144c4d3806f13461b6441c8745105a2774523837700561c1c1cd8187043a0c0a289c06f13461b644d3882d148e263c2898573095a2d2c1ba899f0e0a19fc3a6864312e1144e03789a30db22dac4d3450f868e01fc42044018d1e01cc6fa406f80de24d4200899d0c82144a037c6d700de117c1ae8043134a260443f872b17c22d0c48e894b0977031429444018e5610020fdc37303f6168a200c6d700de12ec4cf840106ba010c4d286df0a1e252c18489350c76144e78689708a1f247443f845b0a52263c54085828977100448e835d00861b74569898f0a26260425d89a5003219ea200c50f0802267a287cc5f12e2356c39c44018dba143c20047398c7624d239bc93d0c7625e239ac1ad01ee046a278cab914d628cc34884f08e6301643e8472d810213620fcc0db060e07ac0fc47278c560352384c2610bed0f7e1ef87088e4b177c325462b840e18aa390c0671bae09bc4f0471f982a046a38cc0d902e51c5e28c84de8e2317842f180cc8e1319c430746fd997e) (ReplayFast.packedGroup 6 0xd7402180a70f863c344b6836d066a0e541548397109a1fa415d8877085228bc4bf8a9f0b1214941af81cf017a04241f68398830f28bc116809f08be24c422f822d013e0d7406f809900860b94160897f066a0db443b8ecd12321eb45bb8a850f6e1f144278bcd151a0cf454f8be5030d020e1f78082830f11442914177838636fa0a3cc151c29037e22f80df013e08b206fc98708be051c06f85df0d0e1974395842d1a3605da06fc14706ba010c116809f08be22744c281d51da6061c06f867706e62acc4278b7716d23af20c3c45f045a027c0c341d5828e19742ef822d013e117c5488186828f08b404f845f03aa07e40a3872b1686251a0fcc35d008608b404f845f03aa0dcc43b81f9128e0ed42d141f9845a027c22f835d00860dcc44e800315d60c2452584ed0a421a744bf41d5845a027c22f889d03f226142f286870e560f0c31281d50c4d07e6116809f08be357a0eac1c71b32194a0dcc17106cd016e2f6805a830f089c4a34129857604a43ab8f56804b008c01282e2830b02644b3417d8086270a0bcc5ed0e8505de728864a82d70d1c2fb411986da11a41c887770526095c18e410b83ee180c75940eb8a160e0a046c2bf073102161bf847a80eb0694075810a80df05dc0bc401584062f32007c4950a0a05aa001c0031296003c1ad89a4801f000c4a5800f06e601bc4d180150db220e43a2882d13ba291c4178a85097a21fc379870515662a7c042834700ea13845f28a8305d6023407fc28d10d101d603789a3002a12f4001894b0db220bc542882d148e20e43a2800f06e61bcc0428347153e2acc380887f030e046411a829309121e6c2c080750ee502161cb86eb072a1bb413082e108d1003e4d3800f12e21c8c03789a3030a18dc5d2899e801f269c1ad89a50e4601bc4d186d910721d144178a85030a12541f28335151a0dac1cb853d10c9000e007895f000631444d24003868a0ae403789a3002a12f436c8d7f108220bc2a585490f421b6c5c484c104c6000c0dc4015802a269c042894b001e0f92042c06f13461b6400a89a707ca20bc5428015134e0d6c4d28723030a21fc19a8a8d02fa26841b48e90803b13f41ab4015802a0e144d2401586e601bc4d1801512e2260443f801d010a0894417873f150a11e44a582cb01fe07e437486550c7a18dc0ea899d177a267a10fc2f705e6062c0f580d51d2507e61a38331130200544b8887f0dea111c03680dd05ee075603789a30c7a087c4ce81eb126903fe1b9887f01fe05f6417883902fa2a143a282610dd5021600a89711302257c0078335129601bc4d1863d043e18dc4ce8935133e38d4273401d803a0cd4042895e803b007412a806f13460dcc43f86d902fb20bc0478a851d8e0f22042c06f134600544b8898106620d144a5817d063d007603789a30e0200544b8808501fe0cc41a2894b0596268400e82451ce905f6165806700d62abc0f68b6f1caa07dc54840ff80de2e5c4d1408580de268c00a89711302257c0078a8d129620fc31e821f02fa26740fc8934803b1f242f285df0fe100564c0818510fe02144cf80ff134a00744d38373044a20bc41688390e7e2a14523874508f21c144a589a10cfe075429e85631b521bb454686630662257c16582450f92065c32785eb002907560c280ff134a125428882d10b8e068c1cb833512be27fc57f401d830a03fc4d284950a221c8c62387e50b9a075434b86951afa00720eac1850e4617340d1853d0e2a0da40c882e702d60cd41a2895f12960b2c06d8f61180e1b02069c0d503aa034a042c981030a125407f89a505f602144d387230d1e1aec3f282730d850bee0378981134607bc6294095892a1c8c2004085830a29ac4c7851110fe0dcc112882d0e7e291c4ee851b0e0a252c33f8095123a3b645b883030d9607d465d808485d701bc4d1898f10fe108437980b285a303540ea839c830b061417589a684330bec40e418580de268c36c882d10b6061416889a4830b06144c7821912e21c8c1808573150e267c35184e9061e247210cc06f13461654391821881c7038c36c42d180de268c2ca830105a21b6407183e58726257a071c8390e8a20b44ee882f0f6e0dac071418580de268c2c78185134d0f4e35e85b50d7d038e160833517b2312418c81f501c50e161ad894b001e31444af430f892e002c5f84301860201bc4d1830f0e1a0e144b88219892a2f3c039821912690e1603789a306020c7c6ee89a0861f01bc4d189a70ae60da45244301833e16541c642d185a20bae037818513450b464d386970b2909fe15c837e84a7125435d421f80de268c32186390c7e25c44cf81ef1339085e32b829282fb257c4ee8a4705d60b041bf417785da1e0a0a7c0d507a60e72098c1eb054205f2097c33305761f143e187a30f6e0b7418c8cdf0512060c051814f025d028619982bb109e213442887a30f6e1d1459382dd0632337c1cb84d7072a087c0aa827f02ee326a007c33305760c5c180836b044a20bc416883905a20b7c3d089dd0e8a2c9c16e8bd90262135c1ca800f042e02840848252860301bc4d186d90eba20e2168c30105a2257c15d8333105e1e8416e88390e8a20b452387b7134e1fec2bf8395072e337c0aa84690146333a168c95f105e001416889a48603257c4178005134a20b45238ab3134e0b46394803b1341)) (q (ReplayFast.packedGroup 6 0x291c4ee81f30e0e15cc14c858b885215620b1c42902da058c23f84dc80fb05f40e7818500fa08922c3c92912d62c1c4cd456b8da615ac06a447f80062f6c249444393e613c21dec3bd0886022423f88548b0b0d544654523932a39c403044398872148a2b8c3af09bd157606d855c8adb053c03643af875e22422b5c2f705e60774171456989ea2d14279455f8952380a2aec3d90e2d156637b86fb04f20d9c2498a151e99006e00d8aff143a01a421f4557886a19422aac13d0aa22bfc0a245538c66089a2a8c4370bd6192a29bc5e9103d14b62ee853709663ab41b3452183be081c02d40378a12163425a8521006d129e7468a95002203f423b8366887710ec2538a950a5914662f2869b0a3114ee2b983668a73192c3e4843500d914de21484cf09a6143229ac007013d03c607980f1063d04de09b8492896712cc07e45338bba2bba298c06d027a124a297c03b0c56225407e850706cd14b628380fd0a4f10ec291c46f06cd148628483c68a3b10d41b345198876192a289c13d0005091e22c8429048d14360a2849280d715dc760406780d6019c25143bd8036179c20184b50779142e2df86bc8a0f1174232806c890b108c2428d1482e305c45de85131f0d0f5609e83d50289099e13382af032d0ece1d98cf08a0315cc24944b785e60bdc0f582e288af087c24984571b150c8e16980110f0a0c8c25b44ed8bba1a4c10482b10c5a1afc1b5860689d30acc6eb44d38bc62f52267c5e11731042e0f58a910216183a25cc2f305e202bc0bb44b7828a0cba240c42b17e505de3228f2302ed10f6240843d00210ff62f48e6c87df1c8c2304269933208b467c898a847f08fc01ac3ef155e00d211fc269047e19cc661405f8a82126c54287ef00bd0f7600389508737126c6c3874683b7243c1ee40cf984a0ff40238495083a0acc1cd827703b61afc067873506a912c6104882a895706bc23285c680df1b1c037438b8aee0e2a070c6cb01c106d636481b4894f019c33344a58a4e1692251c5270ae1110e2938442887f149c21f44458a4e1112001c5390005124e29a8002828305040014145828a000a09dc13b000510e621c80028913156400144838aba000a09bc137000504f609e80028287050c00144818b36000a23bc58b000511be2c3800288cf161400144658aae000a22fc555000511762a9800288b31544001443b8876000a21ec597000510be2178002886f10f40014435886e000a07ec0fd000510ae2588002885312ac001406f8d9201ba1c5c4a10abd007e1b9801e81f317741c540318e4600c201cc0f90071108651c822c88371ca422e40a7896a029a089c5110225030601180c0804f009c2984009804e002220bcc55044910562548726880f13fc20344018bba22ba1f7c51914250fb63488af687cb145467943e38bca27c2098c30702610c36334830c874f17a4401403f800e00fa1cec4a704590e46621817c870b200414d436b875610521b3c53300050d7629b8002843f14ec00140a7982a029a00cc019043d0d5e00c86e2869f0064455433d80321cda0acc01902b10c7e00c84a48243006409042a580320a9218ec019069d00fe00c803e862b00641d3431380323d12188c01919310c3e00c8ee28613006476d43018032392a17dc0191cb90bae00c8e4285cb00645b742e380320c52170c01912790a6e00c888e84b70064189425780320c42116c0191381089e00c8978844b00644cb41f9803226220eac01912a5073e00c8924833f00644da4187803226b20b0c1dd1d15038e0528a5881c314ac29781831a91032e215852e816b0354040839d07c6136a01dc0e10c4900a66c2894c800f00ec00c868901961c8c5e48569000e0e4c543802908c202d40018997135a12842e980df0ad6058201dc68901961c8c2b4800707262a1c014872308c2318c1588bef0d4100a600c872308c226d44db80e312c5001e1c98019016a000c01486890e462f24720803b132612844b182c1136a032c4d489b7110e0da419a8007002205d436c8841105e20b404786590cae277442d87f300df17542eb846e800f1a2439180070ae61c3a003c0290d121c8c720803b12c626dc19a80b500062f244c984a10582221c1b481870ba2128c3668753000e019465e87c30f7620fc2a3854500dd061e00c8029136a26dc71a8e30807702d42f28aa3033e1654487829b04b627c41d984588053006434487231792032c05a80030c22061c25c80df092a00a40ac899712ce26b425085d30fe605843d68b0703862492014c68901961c8c0c384b90076037c24a86310d761b0c4d789610caa0a9c01441c3808e147c68a406f866a0e5c19e806e830f1a2439185930e1d037e35080de821320bc30882b90a1a134c3f940df803225e431989ac81971a2432e80cb0bbe192c05a83930cba177c30484810859032e32e8482817b080c42040a7819602e204fc019137502664a189691afe0612032c2c100c9020e00c8b53132d010e682864e805b02d40014019845a027c1ae804301be026422f836d017a029c4a38019045a027c1ae8043005a26140018a4b0a0e14744bf808312d9029e05e822d013e117c43b80a717c22462053c22d01be02641ae8043014e1f0c3d6833506da0e5c63a81090a5102f6116809f08be02f45b48918817b08b404f845f01be02644988187128e) (ReplayFast.packedGroup 6 0x2fb41f341b580160e72020c00b12aa255c4a6886b0302018c08386d9105e20b405289dd00821424233842b03a20ff40748f908083002c42d89dd148e21ac083895512ae02944a4810f00ba01042b981b512ae1a1c2f286110a3e1254255848b144614e4382847b1852302a100c6d901ea029441741d188ce10ac27a418184b225441018b5e80732a5c01c83550809018e0318007130e00b41c9800707ba09644918b0b12c9018e0058063053608b40ea81f9039e12ec0be406380c606044c18987061630b20c0c00b040206044d7891f0a2e31120c0c06304360c2c1008275030218f448b41818bca031407a86d9105e293454287a10b6e354c19281d108561b5415b8b7f0be6060424f8409079608d42a484cc84eb002c185826b8c7a25ea10dc06304b2080c36c882f150a3644233842b13aa0652100c063129a254418581b58c7a2512048c46706c9018e0058063045a07540fc81cf02fa086c1124063801608040318877131a24644c5845b12fd018e00582010122220c4d78063136102460da8091007e3102048c00b040209ac07a86d9105e20b454287a113ba216c1928d5304ea031415c8487012217cc632427592362a0c079806f1b5d09ae0058999124e03bc48584330db108060da89131292043c0778b5b0db20fac41689dd09160ec431441b592a2261c12c89bf0406210407a86d906960d344178a850dca152411a81b500c7247c4c8849901de018a0dac9230db220bc3d08a4d018a074420484c9036a080212cc00b137908de00589af0406275a100c18115120af415f8026837724540dd895c830303142ff40098a221092000c001001105c61eb8d0082570ecc289407b88560d9c249807b1cd504a61af838307320a4c29f89f6821f251c24c894880cb126c60b403194160c12005c0650a6a00c40058065180a19bc003871b0c6e18e44bb893b153a1254087403180ca001c4d9800b00ca17745d08c050cde05c2005c065000e027c03280070062019438e800b0b1e1da45eb8129070e06445398b8082530194094800b8062389c1ad806507ba1c74380800b0202314461487f3046e318c5c080470a3e12545e7848518ba0fbc04483868063019423a8031012a07f2094c71b0461032e16582e3097100be24d8a4d098a0f142638a350b161fbc3f982c1005e1de43ec8181019504263438c6a805f1b2c3c5802e81eb0e1443540c9952621ea035c9830c7e24c2032c729021205f4187826b0cbe019437b80c908bd01961ad81d50572197c00581f90e52061c162819f0ba631440c283330b46126c37c87570d9a172c032831b02521df43dc884f0f520804180831900d62ed409580f504b21e543b5406b8aee01ac38582270cfe094a135c09f021304241358339078603242ac8f5281930d6c32f872918a2177c51e86f701922f7c13a8a9c8ab304241e1835b18a235846148a69075f291c4ee808515c6186417e433984d60b1632f86870bca1934064c72918d20ce40644085948e2774261808484d70b14337810907863144005835b0db220bc13587a10ba218244b28c8712a10b161d78109078631440058e2705890f0e394845f0856119c2ac42c58db20b1441743af98a235844df835b0db230a4308882d148e27741d6c38101090b164c3849b1b8d09ae417898709361682084c729075e197c1ad810918a2177c51e86f717be2a7422f826b04eb09d42dd8651075a10fa084c3af07861b6462882c506b620bc3d0800b18523a3c6b0882d148e2a7c2d181f300c225fc4c9849b0211168e394845f18d10f0e1d7835b0cbe002c30886870bca193411d83c31ac21b6441787a10b4600fc4d8896b12ae229c4a045a3905e20b43db8a4713ba2b8c54f8c290b460a0c1bf82188b47256c533894687871794343865f0e521f2454e86ff078637521d7c9bf18a2358400586d9105e20b43d087b7148e261c3838ae312ca0d6c1d785a312a1105e20b8990831b063424945a5828611dc24945a386660f6a2cfc57716d9166e023871e89e710ac23384f28b2f06a403f40f196ee05643ab8f1b0bae175407843658856275214ec3ff022a16340d8422387fe14140d883a70b2216341e38223022a0b4c74f829d06ca0cba020c4990081164e23b80108b17126c649428381e60a0c1c040f38afe03cc5014571821a302c10c40c38a86030a2b4c42b06cd143607e850c846f1eb411b8631051d15961b6833305760b6c55a879f054e291c6c786be8aab258c31b89588a4725f431b89b8811b0af404644df929e106e31b894487fb13cc27a840307fa30521b7c435000605a62aa81430d1901f6103862c8017159403e862113ce1c744f18169001614446b2400b8aca01f44f38621177230142fc800b06de027a005c56513ce14542b8800a86df01f438e82dd0bf231441ad8565180a279c3108bb90cea0dbc36c882f105a277461f863f0f7e125c3f98e27006224ea16ec4a909fa163c2b4407d8aca01f428a82dd0e5212542e781af13c61bda1d7ca570a450b7603e85f9137e159469b835b0bf214542b2895105ba136426f83af166d0b76628835b18521ca405d80d913c61d9c1988bcb05ba1e7c35e8a470f5d0a666818d6d0ca107ce245866a80fb15941ad85f90e52314414c81f302fa073c0ea822500fa03bc5b1858a853312a427e841a83e735841ad86d9105a)))) (q (q (q (ReplayFast.packedGroup 6 0x18dc4be43618c6e09d20a3caaf1b46134c0a340938952140c04988c31e550b7617c855484971c8c16e4001800214d41b0800103aa092c0be43618002067c0be81d5030e08b414d82b9061e05442c486190bfa170c382435b88b6073a1a6c6ad0b8d0d2e2f5843e80cf179421484590b4a149c0338010868715ec383424b813e08b414d832103ea0542033c24b07c610dc323400b8016019a19cc00b08410cb600584a284d3002c1344099801602620dcc00b03710c9e0058a10864b002c48542a580160a9218dc00b1c710c260058e648603002c7a342fb80160bea16dc00b1d0d0b160058e72857f002c6bd42b18016224a116c00b04590a8e0058954852f002c493428b8016262a142c00b136d09fe00589c484eb002c4bd422b8016266210bc00b06c106a6005867c831b002c4d7415b801624fa05ec00b12d101fe32c821680ab2a1459089d708a200143f787a1105a20e439f8a4710b61d1423c828b17ca2d2c1c183370fae1fd43fc877f0cb6015403f82630a9a06a44758342800329640058001129a26bc4418a850f422c844eb845117a623ec0ad822a80c71224330836e80a3002c03140018c62014452c8001129e2a144eb87a10bfa23ea03ec6d900ef0534416405180163a0c000c00100a2001c1c9820314c901460058063000300040e9818c800301dc028800b135e38dc03e800108b21b64420882f0caa080c00280bd12c1014603e80510db203d413a426b9ac208de36c80f50e7e11e201dc03b0a25075e15883d2819f13f40eb406f88b210a40374051801601dc0c6800104d6033c02886d9105a277410dc00b121639a202bc00b112625a473982bb066602844ec8ab3153e04bc790888b072e0a142398799055a015402b84d7199a04620c6c07d036a2d7c32a820303fa05e62f286870c9a125412986bf052e352a05ec6870a32154441e81790b261432028c4f114d60ffc5198051096210f203bc077031a26c400589af1c6e000410d84a909fa075c05e421b8b3e26420c6c077031a074e01f89be831b1b640c6807d105e1cfc0e941d7878e1a1c5cd8ac10a6e37bc2c68d7309e9074e3d0851b00461b6a0a6c85b148e12842bb888d141e01740a68218831b1b64005882d031a266431e858312f506360058a471216018209bc511092a10741d3818d053900c62788a3309fe00c203bc00b00fa04dc4d789b100ee38dc4204077801626bc44186110caa080c0fe830b132212842bb84951c6e074c03b8451089634a459041d3878224dc12a81d3056a159441e896080ef15dc25085f70cb61d6c2a3880f107e0c9c40b807708e104de1c8807d026e2d7c0da413780fa06d4101863f03fa17c4433830b126612841d44009892a002203ecc4f12ae253400081d7091618f44a28137001610a44aa84bd08b21254288841d0db220bc03e873c819f144424a8429008e033c21283d91d3101f6005886b12aa20bc416808f150a291c7838bcd15661c141e489430ae619fc223850d06ce124c03e813d15fe0eca09bc00b12aa000432a82030bca1a1c32584350a3210a422c849507823784159801100da11dc09b41d792ae2534245863d128a25441858db1129106365198d7306a9060632082e082d30c2c04f404f985a260a020c00b04d500060008535001601040008187033e174c0fc81d5045a05a402786590696075c16d87a50f3e1e8c4058753108a180425f86ee809f05a40008041030e002c0cf817d0ba607e40ea822d0536013c0c085290016126c270817d045a13045908845107e0c3c5bb8a4707020cb42d94181801607541168753107e1e7c18486eb0bfa0b6a027c00b045a05f40cf85d305360894188849907e61d4c3ee804f09c505a60008168818f0d342a580c71b7105a615c81d4818b0d342a580c71a99000600080411a9d0006000802d07ba0314086c5411afd0316005800100c7001c4de4001808200045c04029827a288c0b440018016000428280410052018c6318495135e220c0628107008e309436c842507ee20bc58283e7150a0014052846312c210ac1b78236818b002c4d7891f0db203144178a4d0b6e030429e8d7e8003002c020802900c6318c24a840f135e26a44418001020e147c0238c2518ba1b64212847d18960fd44178b0507ce2a1400280a5046e0d74231816912c100060058991093226bc48f86d9151220bc5418a4d150a1e84547810d0bb2176c000410d9b5e2642060c42b08ce141424a806f831a171a000c2a30001018e014804100c618c44dc88870579018e0058e82805300a4020c0410a6a010403180c1021a0b84037809e821b00e408640c1801601040fc8225093205f40ea8187045a0a6c15c830f0a4a11e41d485890fc235542ea81d7009e0302086c2270c82061a020c041000e0602080c7230d1e001c28f849500e61b0c35d859504e627ac2e24041808226344a386d90e7e002c4c580f390ee146a020c18100c6010401c81fd00df1a1c5608537006d0106020821b00de26c44c88a831b5e03cc36c882f105a293454287a1148e277443e8b41054609fc7bb406f8436010407a86d9105e20b45268a8513ba216c6a98325057a266c080804f057236bc086806e857b09d436c42b78db220b442d8a4700ba02ca13ac73f0a35086e00589af04d6060434385e500c6147c24a81b5008e309421283f906c6) (ReplayFast.packedGroup 6 0xee0008045007608b414d81d502fa01c405980d901570d6c1124071807608b40ea8185000a1eb40be8071039e02ac2578224815708b40ea8185000a1eb414d80ab09fa13ac0fc40ab9dea0742038c03b000201140ea810f02ea08b40c28005109a1f0c15d817d0bba041c03880ab044a07e424c80c506da0524559811113b1043e01d810f030904466fe84731659043e0228355007608b40ea80050f5a05f400088bb11fd015e2b98a168077000402285dd00ae02cc06c803b08ee050c08781150b4a087c22c8266821f050c23b8089000202cc24a81ef0db220bc5268a85021e14f422e84650a0e0c043768aaf0662090407e821f022201240bc841f0881044615981e907823dba087c14308ee17742d2835d01fa0ee45f58d8b0cba14840bc403b81b202cc1aa810f022a00ec22c84650a0e044455781db04c6004208ac0fd08522c4c097403b821e012c1aa80b30bba0454008825b02320f2c01d849306ce04f45dd411984123da208ac5dd091a11bc08c849315ce04f4390806c821f0d542ee8495022a0624087411587da08da087c49506aa177408a8049083e2fac1e5872100da04f4289810f092504560f7835503c6004427681150cba2abc338812a83c737242378439040e143206cc0b30bba02ac06c808708ee050c0f1812f0b4a087c133c4651f1d04be259812e83c706b40a184770112125428f884b0956171c1698aaf08ba141c0b883c10882087c67f80fc81b302ac1aa80d90222076c008823703c611942838aaf04c70abc35e85bf0d7d08de3c280fc83c70d542ee80110166046401dc03b0bba2abc2d683d283b702cc045812e83131c84283417184e2099a097c5dd0f7904662ee849306ce04f47c7411186aa02cc259811100220824276882b155e347c232851282231234237811109d2141a088c52d092604f455740d9892a147c42580d8821f11bc22040d98bba0fb406c40b38bba119c2158aef0166216406c81430b4a115c23286870cba14e206cc5dd03b60c8a059c0b30bba2bbc215846701222adc00881430b4a087c23285071ca22abc78840b38856116427e827d09a9015e02b807984c609fa02bc045000217bc02b886b0546250c03c8ea306da028425e86d9108220bc41c808f150a1d14752826108a20f22050c36d12920a8c435894715061b644208839011e08da03cc0010bba138403889130db220b452389dd128630a41bc837f05a9015e022861100f209ac11580bd058a015c0508ab313b22f9454f812f1e420aa423d40ab95ce10a422c8515015613645de88a301b2078a03cc045012209ac02b864304e901c621585090776017601e81d0808b0464022822d053607540be819f03f201741128499003d0176022817d02e20004038809e808b05c408c8001008a263413f889712ae0d1402e899b03121b646bf8841107214f42a58745137e19542f785df0876129c5d485f7086a10dc008825504c211dc036836909ca143202eca590856119c13f8957150a2c8429e8493005226fa022c119008a21ac4a382a3129e01e44a4810f0db220bc4168839149a2a14523885b0e8a2d0402e8b4b01660d1c420848b04c101e60228171000201c44a84045808a096436c8045105e1e8439f8345004a0e62022c1710002177c32e802908762ea40088045110e0a1436c8d7f0e7e14f423c85a506d23ad407e4045800219740b8843b0bbe2ea4008817500e2046415b822b06121b641f9882f105a20dc5268a47155a2d2c03c83370ffa1d241b080010cba10ec17d840f051608540e18045052e0c0416d8111089a153a15bc5ef056e0b3643b897f00aa1b6215bc6d9105e1cfc52680c90a35070e24a81c280ab015441740718cba00a42ef84670856124c10f853d08ba119428384370a720914169867f00e20cbc1988369012e368c17d417182e209fc0be826392ae097e17c896a82e304640b881d5033e07e40c280c7845a001442687c306760aec14d80c709d60db44ec888b072e2a7c34182cc82e305c408c817b05460a2c05e82c50db20ccc050882f156627643d087b707b505ee751817b10d6251c4a789431292043c1b686d9011e21044168839148e1d142298261056d05ee17c8ea31c56258c437895d12b62a0c36c809907e62104417882d10721cfc2a584e304c6097c3d08a470e8a143c2ad817b16960b3211bc7450e1105c60b882a300ae085417d41719d4605c44a7894309c230a436c836d105a0b7c52384530b6505c636c882f0e7e1e84521851a8233000408c817d02e208dc04f4171845a00040ea829b030a0aec1b683b10b110466000823f0a46000408c86d9105a291c22c8429156623cc2b988a3092605c428643f58c7218dc497423788b210a42d285df0cba1a342a8864680f7116427e846700f50466000823f097a17bc11b86d9105e20b441c8a850f6e291c3a283f510d60a8c4a189491d463a943758be506da21c4228808f02320e521fac36f105e1e84521800512c601544ae43eb8156134c451423788b2000411f84fd1a2e119c6b083eb07ea134c44c823705f50fd655781670d650fae22c84fd08ce10a4451807a87cf33444a043e38c86056a1e5c3d111021d021e2c2850c72056a1e1c985076718e449843b1839a1dc404f43a7949a150439780a4873b18ec11343998a3625421c2cda512c50dbe1b0828486cb)) (q (ReplayFast.packedGroup 6 0x4002803b004a01c403e809303aa03140c240938166177436c882d148e27743d7862703ea358461482fc811b125428283ff036237aa03ec591010e177401c8509035a03ec01b84f91c12014c02681c1023631ac072816f069a1722038c0010a6617741aa801108161e146888829156e16b400085dd00e219c41f08c8480e3000402ac6bf06d631ba012c5dd095213f41e380250b2213d40c78d73038a01162ee8bbd00e21aca012c5330f0a19b4299878506aa13f41e384a90bba02c405b81bf1a2e13d42d48720803f0f8c13a40058076000400281d502fa067c04f8025053608b40ea817d044a128400f40258bbe067c14d822d004a01140fc4025853608b427e81fb04220b842b185671b45002e34c8b82800b00ec00085ef000a002c1b784df00aa1b646bf882f0a820284012898c80ab148c02a807d1325015625e85ef004b1b6441b8025155a104c02a8d2c804b0d14417882d10722a143d08a470e8a1d6c59089d7004a130c5a581030a8a1dfc2cb82348017001401d80010bde103c11f80650016255c151894f128e25242a08577150636c44368cf906ea0ddc075400b847e002c13f8089821a2632005c23f00ca002c158828504560a2c2bb8db107e609a45c2837506ee0fc430d835f011a3192005c23f022a043411f85ef0599001601d8001012e00144dc895706ca09fc24a823f131a150424d8b750c7224a40878940800b001426f800b00760464005800500760d841fa80930221002e00284df09fa000400284e10016221c142837308f20ae42948b770b120bfc05d81cd01d237a470a8070801700141fa809709fa00142c8808906c2000427083451afe210429e865515da37a426983b7015a13e2002c03b000208fc0028119129d0016000823f092a025c01d800505460bec145849b056205d408782970db22dd415c882f105a150c52e87f30892293452383410bb635045a58128800b000411f8495012e001401d80d9025e002c05f412f928e126c2a0886b0bde043c48986d9151220bc5268a85098a1bb4374812b889e05aa06cc001047e025c002803b025e04ac005c505047e12542c88087035a03ec5d985c709f2002c0dc80d90d0a1064440842d0c16178c128412f847e1254087812f0a82126c5ba8863003d04be1a2891910ee05441b98619144a1c12087c5050b2206b407d80470b8e002c06cc48f1e32046a04bc09713720d9400086391282043c4df409781b2137c06c8097025e05264ba81478c8624e2097c09701b20fd204bc097110e0af4142409781b200ec1b08093012e044636c882f106e2ab47248057184d025e27e863710e60dcc1a2821102a214f430c80968127000408380930402309a049c50909520fac04985630ace0f5c0a340d981b2253c0d9800101b2043c4a840d9800208fc01d80d90232044417d8001047e04ae095854109362dd431c8910825721dc1054119850a045608689848223043c12c810f0222150424d8b7512450446087823f130d043e28284950bbe19743b8868d1bc2192c35f801108fa08bc21140d9800208fc01d80d9021e221c1428985127215042b7410f800200ec06c82fb000200ec06c823f0766126c31c8867003d036611f8495184a0fec00880d904b21b64417873f150a0e7c07940d98cba3782050c887130a0e9c4c94079984e261202bca4d0d3e16da002c03b00ae08b414d81d502fa067c0c282bb000a0cec3d687c3109a27641b685890d060e5412e81030f320c4c156405780f2043c1428361021e0a8c050833305760a1402b803b000208fc1458a5d01b20a5c2c88505035a03ec31c815b008e0e2408d8c010341043e050803b1d46043c4a7841b06da000424a823f128e15043a38b17108e19fc4a887450cba0a041ca410f85f2028601d80a10aa903662cf822a818f164428285cc80af00ec0008057045a0a6c0ea817d033e061415d800506761f0c4268217018e0db455984c313b207e403085250b1237f41ca825d013e089405d81cd02aa0a9c23982350cba06fc13d8545047632e2062c1f9045a2c2c0e7405780ae0dbc02b84df00ae0b72038c56713c1015e01d80c500ae036413f40578076000411f80c500ca103c02b853d0bde01c44ab894f128625244a38577150636c44368cf906f60df4075c3f307e203aa038c10f00e1031600080570a7a031413f895712d6169c42f40c58a0a000411f80570076043c1518285017a0a2c15d849b058a0ccc0628397072a29740d182a7052e18e40ad8c25008e0fec1fb848f00220cb40b7859b040a077c636410f800208fc02b853d0076043c4a78943128e126c7528b17108a184c65a410f85f20286000823f0131015e02b84df00ae0dbc16e8057800217bc11f8057021e255c15189431d460282087c057000208fc01d807102f6036611582c51b6101c612f827e80af000411f84950076141403889570546250c4a38ea30a820db4646805705cd02ce175827e813302f44ad8541013101c6000823f007601c44dc827f12d616e44c68ea3000a0e6c3d686151cf501c60008505007601c405982bb047e125414282c505160ccc24d80c51e420e5c15381a30b8e096432e868d07a503163e287c10eae291c30989d8816700ec0388ea3000a21347508505092a171c0d180050f8635841cb4071800208fc05e896310de256c022c49b003d) (ReplayFast.packedGroup 6 0x144420e86b901d203cc06482bf01f20124171800907b232dc0d440f9800203e413b82790e6503e60008da90aba01b2064c001001e03a407981ef04061254288841d0d72358404d804905c6002420086d509a203242b5409b80021254288841d0d7207bc07a86bf0cfe0d540d6810301f214f404d40f98002144405085c703c215cc07c8732820700040d685111b5215742e3806d0ae6066438c80f986620fa41c840f58002036c24a8511083a1ae47b08da9056a2c4c05040f381e605e400086870bca1254288841d0cc2288c114832107da10fc6e740f3800214442148229144605e2074c001001e1254288841d0d72038c52b80e90cfe03ac6d481e705661afc1368c0713e605fc04040eb8a6e0282074cae3137d039e1aa8ddf002101be00084950a22107435c82210852116403784d90452028423b89f3012e044c103835503960acc13683d281c7000424a8511083a1ae43438537014202046d48f61180e0f0206cc541131a02c66cd897e815b080c055cbdd108102762a0806a81372b641c840858a22125462381930b9e06ac252407184063c7a007c071000e096403880070136003c0428a0914de0a3a042c00100e2021400780b70aaa1c8c2c78f3b013a1bc405586551c75003e038809b001e021411f8007005a1b64417882d150a27744b2860d1d99026e0008085015a02dc0f5809a815b00040388085020e001c0168131047e38bc44380e3130902ae00084b50b1e2a441db85e10e2613ec5eb8d73070d027600084a909fa1f7c1148aaf076d026e18382a113c22a443b086550191023e6de8000810b01c40038203011e001c1018084801f163c391800e811f18c471d8962810b38ec4b0407b80f60002038c00100e202b417d807b8fa60962038c001015a026c03d80ad1ac201c44b183350582023c4c28747010a20fa047c23f12ea26cc00087d3028d01c66b0807b015a01c40478335013a02ac41f8906813b000419a87d30c7224c41608747075e20fa038c07b015a023c03880010bbe19743e98ac3016d023e4b28001015a1f4c1c240718db20db4417882d1072023c5428a470e8a2f345468d4100e2114c130845113c901ee00080ad00f6026e4dc863912821f4c4df407b81b226cc00080d912c60b0403d89851ac202b42f787d31272027452389dd01362b8c54f8570813b258c443883f0f823c7404e8bcd055602c206cc0d9015a2eb4072c0010cba177c2a886b90daa376407e40d994d202ae52389dd15c618645ec896480f700040568429048e116469e807b0db220b44ee8587000210a422c8d3d015a091c03d80b70fa626544b280ab124503261988840818f370c00040c58652000205fc0c910ed02e6066811e816f0fd40a440ad812602b47a940b385920e3a056c0ad0db239dc4418961105e20e40478a850e8a396c5e68261016311442fb40ad8c62221c4b18e9d066a1b644388841105a20e4047807f148e1d142348394811f0db404740ab8db2277c25740a180021444168409d8a960cfa04dc96306f20b0452389dd02ae0dfc54f8381095902662328a22812f00040f381dd1b5215b2049c2850c620632044c2d7000101f62a28547046a049c3c9828680cf019c04f40058856119c28380050a6101c61be8342805700ac04d40258b4a149c008400588561472000c0010a6a0012000c025000a0004034c5dd00771c8c3478a8704861c3a006c68f0e46025424a800d00e61182012c005000e0964034800507ba001c016803b00ca00944c34069800a01440028723046201a2007c495001e031c0c88dc080d30f74016806905f20262034c24b000901165578c1b00d900ee000823f000a001c50f40258a822dd4100400580760114002827f02fa02244ab4005808a009401d8005045a07540fc8225061e233a002c045004a0014308803b00ee01c4034407784560c946d84071820e184400085ef040201944a3897f10ee03cc15c857702a20ea41b987a3156606f463b861c80d301a411681d5039e07e44e9822480d31b6403b8065044a08ac4a4891b12fe15045ba4045804a0004002803b00e20f2c12b804500d226fa022c1ef009a0112038c001000a07bc57380250bba00ec20a8da30ace0fac0e9806981ea01a411680ab03a901a607a86d9105a1cfc52389dd03e6146c10d404580d206b4022406995ce17741aa85151a8e06bc55789e100da33fc137872101aa142c4514045810e07bc0268045101203e2022c5150bba2784022819d07c9015e3248224804b0004002802500e201f403480bf00ae03d418780930459015e000800500760094038807d00d2164442c80bf011a021c2ee86d9105e20b441b873f148e2ab47248057012e19fc31388091441015e13f80571319025e382832500ae03ca034c001000a0094038807d00d203d4187822d03aa024e0be81cf03f20ae427b40698002001401d802500e201f42c8808d0096024c12d83cd010e1b64417882d0e7e2a143d08a4700d2197455786711822027433f86ab012e08e430283bc813b04d425a882905a635cc05c816d0d0901a6025825b079a12d4034867f0d0e025c201809d09f628fc60e8bbd17c60734195832706621d1c4a380f31319025e25a82d31ae604fc05c80bb01ce059c18d81a106d21c12034c5dd1052189c29b82d3027e10446b980b901ce01a41f08c6e8127))) (q (q (ReplayFast.packedGroup 6 0xdc25a803d0746033434985ad02be2abc02a408f8002177467682cb01b62b9c65f80188117000432e8aaf06a604f406b818b1ab90226000808b01fa20d2034c001060e07ac150808e806b000400380050a3e12540598069006a04c42f780888167000409885dd021e212c5f58cbf00da035c0c5813901661a1c76840b3800217745f58cbf021e028c7684089820e0f0c04486d8814f000409882cb0bbe0c3410780a317d62fd4677868d00da04d405340a3800219742ef8ba9061a39f2044c0890a82126c0038317105e1cfc5268a850fde11b46c887470de6099405140ad814a02c2051c5f706b2113c22584cb1aee028c3b240698002001c0028131015607240008007000a125428f813105961b644168a4706e61c14383867f0ae603942558069155e17842f186bf028a05c415a829505220cba055c5dd021e01a404ec507000501a60008beb19da32fc036813d01ae062c7684005800a06d4002806903f9026e0008459085234f2034c00500d2026c631809d00822e8a04dc00518c6000406d8005092a147c00382cb01ea10740558da90ac6301c72a81790d7e1b140f0820306aa17042d5809b027e03dc1b481a08157000406d851f059615741828cbf1caa1ecc14f4069800a1b644178a8518c601a437486e50caa05e2034c0070a7a2184001c0010596000a020c65502f2080a001c0290116000a002c069031a0104000800705960884034827f000a0c1c023851f092a308c61289db084a01b41d5825900ee0d8c2318a95020a02e2034c00500d2000400382cb0442041c027849b0a821b645b9882f00460292034c0050002125428f8047084a0efc0328007059608846a7854114c2338a002c007000a009412c4005800a001c0ca802580020b2c78980290116141c001c0fd0006009421a86fc800b000400382cb04420c1c02380650a3e12546118c2513b6109403683ab0a0e0d8c00280ab038630dc034850d1c36077408f82f101760cc40008203008e147c24a8425077e019400382cb0442353c578849909922afc37540ab88ce15a2002c001060e011c4ed8c2300da0194002802900d2070a045c0010052093423585ed197e19842ab406988ba11bc217835c803b12a400e40658002308c0738a230205014617a8000807b03ec01e85851829005e2b984aa801f11bc2c94009843e0d9c0b28ac8800f001c0288008801b00042888495083a1ae422181370072005c1a74009800e09fc05e800f0c221b644168a4713ba0032003c00f000e01a405680090db220bc542806501e61ba2032c001001e001c056802f001219542738c6f077e3294045849700ca0b3c5f94009800e003c01780ab0002001c00480ad001e1bc4017810f0caa31bc72885070db220b452389bf01fa14ec55940ad8002001c007810f15ce01b406e80ad14b600043758da90662062c06a84dd041a0062056c001001e001c573810f00da03740568655177a133c0f286b901aa19b436c882d13ba378c06c8586815b0004214800f000e043c0178ae700da037424184dd07ae1b644178a85021a07940c58bbd0662238a043c96d0c8624c2017c10f07a229140844007815a00bc0438009000e07f204ac5470a8a08d4059807c800f001c007803f1ac229a40078611148e2774030800d12b900be00481fd019e003c00380870bca00fc55b8d6115de00440ba86d9105e20b45428a4713ba025454f849b0a8236440458e5b0bea00ba067c00f001207f425480ce81d3179447740d990b62774523800f0c2200340dd4095801e18444c6800d12b5021e00481fd001e1a1c01685e5001200fc1c480710db220b45238ab30ae614ba039c6870bca14ba038c6870bca10ac56d8829156e14dc6f7843d1ae6050427a81a10b7a124a006c2c106f20eb2004c00f092a0024003868f0e4602540068073053a094c36181010b2a0fbc13987e5070e06444f5831c801301c432a884117ba003c00486d9105a27746b0830b076a38a2004c0710caa003c0048039010e1b64417882d150a291c06c86e8810f000424a800901d2003c24e80710072147c0438655015a2abc42581af01ae1194420833102e6062c09d40878caa358432e8087013a03e437440878002288c06b81af0cba19541c4800f0956119423b846f0b9e1ad412481f11af22102038c001001e03a424e800902f2021c17186d9105e20b4523811100e231bc4fe83bf0cda019406c808a80e32a1403841118002003c04386d9105a277452380e905c601240bc8495012202b42c385dd17d6043c20f89fd156601b428380fd02761402043c00f01d205e404380ad021f00042ee8cec810f000428f800f007203a40bc8009092a02b42ee8beb18de2ef4425806d077e07940878065010e14f4045c6d9105e293454284c50dda0cd44ad4087800206bc06685c7010e0ad435f835501ee04cc08e82e902e5021e04580870949043e28380fd021b04ec23f40f9907e0e445238061082d03a6074865501f202aa081c001092a147c0988307008e276c2128463035103e600080e9001235840078611061600fc5118c2314ae1b64571882d13ba38a4146847b17ca0a0c4bf40e98002003c27380e9015903ce2a08d2e81cf000424a851f060e011c6128e11043a0fe407380cd0e6903a624a800f01930f0415986870bca193452283208013000424a800f03de) (ReplayFast.packedGroup 6 0xc2436c80ef105a291c4ee885b0e0a04dc1814001800e0e4c000802500060084003808b0db220bc5268a850216000400883e7004a008c01080810db220dc55688390e8a20b44ee8a470c22001c045848100e900960128011010d00060158021004617745f58007019e00940088003000100ae01080110079009601080110046000c003808b01550086008886100220084040806a804300440fe80230006012400380630049004600880230bba00dc4f0800701fa19c406c8101000602bc02a8129021e008470480f28043001c008802301fa195436c882f149a00dc33880d90176022c2ee89e101ba04a4080898702460132008c00707260044010802b194a1b9a015c0210046004401f802b06160204027402b8db220b452380810161008601881950062080c0018011042a103c36c86e7108220b441b815d155a39244c38549068e016411a8021100e26fc00189dd148e0dcc5598705153e248c015858101fe0cda018c029000d0046008803100721b9c0118007011603a40224039806200e437340318022008c3088003000e022c018804b012e011436c882d016a0e92022c0230c2200fc36c882d148e05346e980cc806314f40118003000e00c401c8511092a0284075841d0bd200d41038691088a3ae404286a70426030c036403981c6008a008c0250dce000c0038023004a080c21484bd0a7a011402586d9108220dc198815d068e2ab401c8e49028604f41e4844700da0acc08c82070021011603780228073022c79180bd1542124a011c0070726014401182850c7201ec0ad4023813a01442f78079016e0f0c01c849b0a8200f436c8b73172e20bc0118349149a2a14093403d8006001c2ef810d0cba2fac5fa8033819e01b41718032807301e404e80510072011400383c3016e014404586d9105e293454286ed0dd20cc432a80b9007a000c003808b017602bc2668135077e0342022c089000d00e600383c3016e0144045853d00521b644178a4d009a00e40568115026a04f40a28aaf017100e624a80030092001c0678069008a19c4247803901723dac2d8850c809b000c0038029011602ec057804d01ae04d424b8c9101a10136026804480f302740288003000e022c06280c700f2126c2a086d916e620bc05d8a85167a04ca063c0c500a200dc003808b008a02b405d80c70fc60144094809d130d031e02880c50252027465240c580a200dc04e8003000e03142598103018e117406780d919c20342063c0370006001c04580c7015a02bc06b40c7800e04a401b80cf00aa19c44f080c70bc2051423f40c580a202740038129006e000c0458495008a02b406880bb015e3c8c05e80c50dc2141c35284e8818b0efc04e86d9105e29344c3847f092e1322022c00700d20154022403d822a02b40a2803d01e502e62f08bf4813b01440038101047e02da049c0b902122abc0624051812601446a785990103000c36c8837155a39244178a85149a001c0148541014a338c3a38d91013a113c2fd861e80a3001c1c985991702318c003808b01ea01444698da9092a144405085ed049a04bc0cb80cf00aa27341ec868b0819014600380f50952339c27f84a9000e022c0698081019e01b40b288c31e4602f41e7838d03360142040c4ff09520f6424884db080e0202046c08d1052288401b8338824f049c4c341378cfe07d459840758006248c4ca837301de01d43828303051a11ea095c003000e022c08080ab95ce043c17180cf00da02e405541278a821d1c6c8812b19c501d60018007011606941b88075072e0cc405d813282171d1c19889f90265007625484fd020a0072080c03702160f7c55780c38172036204ec49b018500a604e8069011600a40db809c81af022c791800f092502d60a68994812f105427e83c7020a02d404b82070bd214dc5898431046616346d486af0d621712008c145041210e400840638bca1a1c3e48da90a22028410e801a804b001c012808b0852018c01480cf02021ecc06b411d824e04740368245053100960128006819b366c4c840cb952a0332001c0070726000a000c0cb000104d60bb80008217042c0004133896e0002098c55f000104be0b08000816b02d400041298fa60002093c14f00010476168800080330064000411b95d6000208cc59d000104560c58000806700cc000411184420002068c0d1000104361868000821307dc000408181020002066c0cd0001041e35c8000820b08a400041038de20002080c645000103f6273800081f7041400040f9980e000207bcc23000103d6789800081e73b4400040e79c5a000206ece630001036e69e800081b3395400040d785ca0002067ccbf000102fe46b8000817b2a6c00040b981ba0002059c0db000102b617b800081570bcc000408b85960002034c351000101561a98000809b0bbc000403d83da000201cc1e5000100de0f58000806b07740004005860e0002001c001000e0b2c0028069006a09fc001803d011e01dc01c804d0de200da001c001000a001c04d803d0bba02ac6768002807b000401a80070596001403483c4806b000400382cb000a01a401a803d07cd000e3788002807b000401a800705960014034804d020e02dc087808f0de200dc36c882f105a293452380bf015a000e045850701fa31bc00183d508fd00de00085dd059601a4577850910b2)) (q (ReplayFast.packedGroup 6 0x4e18a8ce2801f00040c3802d00260c3c00a809f0002089c0078180802b00040098225002e073c016817d002a006401281848033000c12784ae802b00040018495000a195404f804100520322009c001002e006404f80050856179400a840300250066000809f005a0014014838900e1005e0008003005a05f40c3800b03f200143088019044a126400b830f004217943438029001e0614170801b0476193432a8e01194e34ec0c1857d0512086200dc0030002061419a8159113e0c6415487b90f6e03c44268a9e801f0004001802d044a05f40028611005206140ac8335001e19547008bcd194e34ec0c1883f0afa08643da82890631003e002868700e6075c00740178006000400280650082027c0008003000a019428f8495005a05f40148179030a288c00b8ca680330014284805d09e5005600286870bca10ac23384fb0c5e28fc0e3849301321932004c09f000a10ac23385e50d0e002421b8013820e1b52008c00102d20012005c0050016177401d800100160014087801d044a004425081ef012605f42bb8d9b109e2ddc52f8083039e378c047801307420612008c00b000a043c6d48ae700da024c214801109ba0f5c083816300310046002800b001b00a4017400b800214d4000800b039e05f4006830f0022015a006c001000a019c006401180020044006c0010006001c0be800b039e061c25e8185066a0db40ac800d044a2c1c3d68b77150a1edc4278bcd1e0e2a345f380610cae054c1e4400d80060db419a8005095213f40068a75150a1edc5e68015151a0c6432a86870a7a08ec021400b800214d4000809f0016026c00286870035004600284a90236027a005c0010006001c28a809b02fa061c0c2833506da056400582250aee31646cd8c8d194e17542eb884d0cb21edc03e400b80060db42548131047a29d2002c0010a6a00040cf817d000a0044011801f03f2009c112809f000204a4170839d0006001c09485df0aee150424d85ef092a2fac08680a300da19fc0a58575111a002c1a3884d0bee1fbc225852a804f000404f8001000a067c09482e1073a0014011865d0252177c24a8beb017204340538032804700040018011000a061400f81f90a8200845468129108a00ac17040118002027c008808900090046000800502fa0614010812905c2004433f803113b100460088020803f0004002819f013e177c32e812915860cf2008c0e5000b00040cf8187003e000c00380010022061c002822502fa00e42bb81f90a8200840cf89f5044e125401183170ba6009c2ba888d00160cc41a38349109e213432a865705da0c443f78de10ef634d409280a9017a04b40ba838c804f00040018187000a08940be8039002207e42a0819f0716185c60440118002001401c8023033e027c0008187004e004200dc08b0166006c6d4856301f21f24122803f01cd006e06d80d515be1b8400d401180020042013c001044a022c0be80f5022236a40e78027111a213c5bb8633044e028401a805b061e07d443440278002000c0228f07044a12843408683004e1ba437683490079009e00180070a8e15141498026808b00041128577108a20fc52f8a470ac202843c68226804f00040e782250942009a01ec0010006001c0e7822500fe009e0768382800b00040cf8187003e000401c80050046067c013809f01ea011a013c0010006001c0e781870ba605f40fc849b0a820c3c013857b0af200f4022868315b21c1432c8657109e13bc16c40458006001c2a0803d09360d7c1c1807f008a364201ec003069200f2013c0030a82126c5598d59109e213432c87e10eae2a1442b82c30de6009c671404789fa12a46d4810509aa288c0368455152a0472002c001033e061c002801e808b13bc42240398072008a01fc64f0dc20d2a002c0010046067c06f809f000a022c0888509092a309402380f7084a03ec1fb8a2306c6032c08f403980020092011c001033e061c00f8001030a067c0c385d302fa008c0fc8039039e00fc08b8224807f000401c8021033e061c011803f0aa6000424a80c10a7a141c152866305662d2201fc003000207e40be8185066a174c1cd854109361d1c16482c7054a323442286810d0615ec3f0878b063d00e60008003000e008c0fc817d030a0db419a819f030e174c01c8225093205641ab8121062220fc2bf857d0f72213c5e686f306322b8c03f8289070500e60008003004607e40c28335033e061c2e9850902b20e6c21584670aa612546128047084a0eac1b18b0506cd008e000817d004600e411284a10aee048201cc001004600840cf818709fa12a40828a230072154a01ec1a705cd00e60008007000605640be818506da0cd424a811304aa0acc35f867f054a2b8c5bd884d03fe1edc22480948047000401180208063213c015cb770625004600882e0804b00a404f402388b210a40cf8187017e02842a940218002027a00fc63505c100460008635030d001e000829a800708b4000c0070726000c000802304fe00842ee8011003e1b644168a47064a01dc55987050ae619fc046401f8002008c00381ef0202007a008c00300460084000827f052e001c045848104560c9409580108043000413f8023000e06d40c683250c7a09d40108db1044608aa010c001004606d40c6863d04ea0c9413f8003052e01bc048822b0023) (q (ReplayFast.packedGroup 3 0x7e40be8009044a126400685410aee350a006c001013e0014006800680130004001817d000a001c2ee800b03f2004418780090936150456387050cfe31ac6388053006e071c1e8809e801300040044007800214d40008003000e003c00581f902fa0c3c00982251b36076442680ef0149004e0018001061e05f400581f9001e150400280151ab21ba456c8573108a19fc3a687e1002500560018001000e0014187817d001607e40078541030e184432a809f0cb2195c2f286870616005418a85790af6338c3ee87e1148e27743e588450e0a2a343798219046a1dd4325842701c2302a00ac001000607e4559805f1099) (ReplayFast.packedGroup 0 0x5000e177401d80010006001c00285dd0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  intro h27 h28 h32 h44 h52 h53 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u96 := (R u32 Z1587 32)
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z916 27),Z1784,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z308 71),Z3922,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1116 7),(R u71 Z2000 71),Z2823⟩,⟨⟨(R Z524 u91 91),(R Z4005 u53 53),(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2252,Z3211⟩,⟨⟨(R u7 Z700 7),Z4114,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1553 27),(R Z2404 u48 48),Z3470⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3833,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z972 u28 28),(R Z1849 u116 116),Z2632⟩,⟨⟨(R u1 Z370 1),Z3943,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u57 Z2076 57),Z2849⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,Z1456,(R u112 Z2268 112),(R u112 Z3296 112)⟩,⟨⟨Z735,(R Z4135 u53 53),Z735,Z735⟩,(R u1 Z1644 1),Z2425,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,(R Z1901 u69 69),(R u52 Z2663 52)⟩,⟨⟨Z431,Z3965,Z431,Z431⟩,(R u57 (R u27 Z1229 27) 57),Z2124,(R u120 Z2909 120)⟩,⟨⟨Z619,Z4047,Z619,Z619⟩,(R u32 Z1492 32),Z2335,Z3335⟩,⟨⟨(R u65 Z821 65),Z4165,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1695,(R u112 Z2477 112),Z3614⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3902,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),(R u70 Z1949 70),(R u120 Z2782 120)⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,(R Z1294 u58 58),Z2170,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),Z4083,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1529 u96 96),Z2365,Z3388⟩,⟨Z876,Z1741,(R u121 Z2522 121),Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,Z1795,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 Z312 71),Z3928,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1126 7),Z2011,(R u120 Z2834 120)⟩,⟨⟨Z528,Z4011,Z528,Z528⟩,Z1416,(R u112 Z2256 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4120,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1582 u91 91) u96 96),(R u112 Z2411 112),Z3498⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3841,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z983,Z1857,(R Z2643 u116 116)⟩,⟨⟨(R u1 Z385 1),Z3947,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1168 32),(R u121 Z2093 121),(R u120 Z2888 120)⟩,⟨⟨Z596,Z4031,Z596,Z596⟩,(R Z1477 u125 125),Z2283,(R u120 (R u112 Z3304 112) 120)⟩,⟨⟨(R Z761 u48 48),Z4147,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1661,(R u112 Z2463 112),Z3570⟩⟩,⟨⟨⟨Z188,Z3880,Z188,Z188⟩,Z1043,(R u6 Z1912 6),Z2742⟩,⟨⟨Z442,(R Z3969 u53 53),Z442,Z442⟩,(R u57 Z1235 57),(R (R Z2141 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R Z628 u69 69),Z4053,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1497 32),Z2346,Z3351⟩,⟨(R u65 Z832 65),Z1707,(R u112 Z2484 112),Z3619⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3906,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),(R u7 Z1971 7),Z2786⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,Z1306,(R (R Z2195 u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,(R u112 Z2369 112),Z3425⟩,⟨Z884,Z1745,(R u121 Z2529 121),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z949 u91 91),Z1803,Z2594⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3934,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R u120 Z2049 120),(R u120 Z2838 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4015,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1423 u91 91) u96 96),(R u112 Z2260 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z720 71),Z4125,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1601 32),(R u112 Z2415 112),Z3512⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,Z994,Z1881,(R u52 Z2649 52)⟩,⟨⟨(R u65 Z402 65),Z3955,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u120 Z1196 120),(R u121 Z2102 121),(R u120 Z2895 120)⟩,⟨⟨(R Z605 u5 5),Z4037,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1481,(R Z2302 u61 61),Z3319⟩,⟨⟨(R Z786 u96 96),Z4152,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u65 Z1676 65),(R u112 Z2467 112),Z3578⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3886,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1053 u69 69),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R u121 Z1260 121),Z2152,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z641 6),(R Z4058 u53 53),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1512,(R u112 Z2356 112),Z3375⟩,⟨Z854,Z1722,Z2488,Z3641⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3912,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1097 70),(R u7 Z1977 7),(R u120 Z2791 120)⟩,⟨⟨(R u27 Z490 27),Z3995,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1317 u122 122),Z2214,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4104,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 (R u27 Z1540 27) 32),Z2380,Z3437⟩,⟨Z894,Z1760,(R u52 Z2542 52),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z954,Z1829,(R u52 Z2601 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3938,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1148 71),(R u57 Z2067 57),Z2843⟩,⟨⟨Z574,Z4021,Z574,Z574⟩,(R Z1450 u61 61),Z2264,Z3291⟩,⟨⟨(R u71 Z727 71),Z4130,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1611 32) u64 64),Z2420,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1003 u116 116),Z1889,(R u52 Z2656 52)⟩,⟨⟨Z417,Z3959,Z417,Z417⟩,(R u57 (R u27 Z1220 27) 57),(R u121 Z2109 121),(R u120 Z2905 120)⟩,⟨⟨Z612,Z4042,Z612,Z612⟩,Z1487,(R Z2327 u125 125),Z3327⟩,⟨⟨(R u1 Z802 1),Z4157,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1684 65),(R u112 Z2472 112),Z3593⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3898,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),(R u70 Z1941 70),Z2771⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,Z1275,(R Z2166 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4078,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1517,Z2360,Z3382⟩,⟨Z868,Z1730,(R u57 Z2502 57),Z3665⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3918,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),(R u71 Z1993 71),Z2796⟩,⟨⟨Z504,Z4001,Z504,Z504⟩,(R Z1321 u122 122),(R Z2221 u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),Z4110,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1547 27),Z2396,Z3445⟩,⟨(R u27 Z903 27),Z1775,Z2551,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,Z921,Z1786,Z2577⟩,⟨⟨(R u71 Z309 71),Z3925,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1118 7),(R u71 Z2002 71),Z2824⟩,⟨⟨(R Z525 u91 91),(R Z4006 u53 53),(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2253,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4116,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1575,(R Z2406 u48 48),Z3472⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3835,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z978,(R Z1850 u116 116),Z2633⟩,⟨⟨(R u1 Z373 1),Z3944,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u57 Z2078 57),Z2850⟩,⟨⟨Z579,(R Z4027 u53 53),Z579,Z579⟩,Z1460,Z2269,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨Z739,Z4137,Z739,Z739⟩,(R u1 Z1647 1),Z2427,Z3566⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,Z1037,(R Z1902 u69 69),(R u52 Z2667 52)⟩,⟨⟨Z434,Z3966,Z434,Z434⟩,(R u57 (R u27 Z1231 27) 57),Z2135,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z622,Z4049,Z622,Z622⟩,(R u32 Z1493 32),Z2336,Z3337⟩,⟨⟨(R u65 Z824 65),Z4166,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1698,(R u112 Z2479 112),Z3615⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3903,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1076 6),(R u70 Z1950 70),(R u120 Z2783 120)⟩,⟨⟨Z471,Z3984,Z471,Z471⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4084,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1530 u96 96),(R u112 Z2366 112),Z3390⟩,⟨Z878,Z1742,(R u121 Z2523 121),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,Z937,Z1797,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 Z313 71),(R Z3929 u53 53),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1127 7),(R u120 Z2043 120),(R u120 Z2835 120)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4012,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1417,Z2257,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z709,Z4121,Z709,Z709⟩,(R (R Z1583 u91 91) u96 96),(R u112 Z2412 112),Z3501⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3854,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z985,(R (R Z1875 u5 5) u53 53),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u1 Z386 1),Z3948,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1174 32),(R u121 Z2096 121),(R u120 Z2889 120)⟩,⟨⟨Z599,Z4032,Z599,Z599⟩,(R Z1478 u125 125),(R Z2297 u61 61),(R u120 (R u112 Z3307 112) 120)⟩,⟨⟨(R u112 Z769 112),(R Z4148 u53 53),(R u112 Z769 112),(R u112 Z769 112)⟩,(R u65 Z1670 65),(R u112 Z2464 112),Z3572⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,Z1045,(R u6 Z1915 6),(R Z2747 u125 125)⟩,⟨⟨Z448,(R Z3970 u53 53),Z448,Z448⟩,(R u121 Z1249 121),(R Z2142 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z633,Z4054,Z633,Z633⟩,Z1499,Z2348,Z3353⟩,⟨Z840,Z1710,(R u112 Z2485 112),Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3907,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),(R u7 Z1973 7),Z2787⟩,⟨⟨(R u27 Z480 27),Z3992,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1307,(R Z2196 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 (R u27 Z1535 27) 32),(R u112 Z2371 112),Z3427⟩,⟨Z886,Z1746,(R u121 Z2531 121),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z950 u91 91),(R Z1821 u44 44),(R u52 Z2595 52)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3935,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1142 71),(R u120 (R u112 Z2051 112) 120),(R u120 Z2839 120)⟩,⟨⟨Z554,Z4016,Z554,Z554⟩,(R (R Z1424 u91 91) u96 96),(R u112 Z2261 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4126,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R Z1608 u28 28) 32),(R u112 Z2416 112),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1000 u116 116),Z1883,(R u52 Z2650 52)⟩,⟨⟨(R u65 Z403 65),Z3956,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1202 120),(R u121 Z2104 121),(R u120 Z2899 120)⟩,⟨⟨Z607,Z4038,Z607,Z607⟩,(R u32 Z1482 32),(R Z2323 u125 125),Z3320⟩,⟨⟨Z792,(R Z4153 u53 53),Z792,Z792⟩,(R u65 Z1679 65),(R u112 Z2468 112),Z3579⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3895,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1054 u69 69),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z454,Z3976,Z454,Z454⟩,(R u121 Z1261 121),Z2161,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z642 6),Z4060,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1513,(R u112 Z2357 112),Z3376⟩,⟨Z856,Z1724,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3915,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1099 70),(R u7 Z1978 7),(R u120 Z2792 120)⟩,⟨⟨(R u27 Z493 27),Z3996,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1318 u122 122),(R Z2217 u123 123),Z3198⟩,⟨⟨Z682,Z4106,Z682,Z682⟩,(R u32 (R u27 Z1541 27) 32),Z2382,Z3439⟩,⟨Z896,Z1763,(R u52 Z2545 52),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,Z957,Z1836,Z2606⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3940,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1150 71),(R u57 Z2070 57),Z2844⟩,⟨⟨Z575,Z4022,Z575,Z575⟩,(R Z1451 u61 61),Z2265,(R u120 Z3292 120)⟩,⟨⟨(R u71 Z729 71),Z4131,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2421,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,Z1892,(R u52 Z2657 52)⟩,⟨⟨Z421,Z3960,Z421,Z421⟩,(R u57 Z1223 57),Z2112,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z613,(R Z4043 u53 53),Z613,Z613⟩,Z1488,(R Z2328 u125 125),Z3328⟩,⟨⟨(R u1 Z806 1),(R Z4159 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1685 65),(R u112 Z2473 112),Z3596⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3899,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),(R u70 Z1944 70),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,(R (R Z1291 u28 28) u58 58),(R Z2167 u122 122),Z3097⟩,⟨⟨(R u6 Z651 6),Z4079,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1525,Z2361,Z3384⟩,⟨Z872,Z1731,(R u57 Z2503 57),Z3670⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3919,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,(R u71 Z1994 71),Z2797⟩,⟨⟨Z507,Z4002,Z507,Z507⟩,(R u27 Z1334 27),(R Z2222 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4111,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,Z2398,Z3446⟩,⟨(R u27 Z907 27),Z1777,(R u52 Z2553 52),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,Z925,Z1789,Z2586⟩,⟨⟨(R u71 Z310 71),Z3926,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),(R u71 Z2003 71),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R Z526 u91 91),Z4009,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R u27 Z1348 27) u59 59),(R u112 Z2254 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4117,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1576,(R u112 Z2409 112),Z3488⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3837,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z979,(R Z1851 u116 116),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u1 Z376 1),Z3945,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1158,(R u57 Z2081 57),Z2858⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,Z1471,Z2273,(R u120 Z3301 120)⟩,⟨⟨(R u32 Z745 32),Z4138,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u1 Z1650 1),Z2434,Z3568⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,Z1039,(R Z1904 u69 69),Z2729⟩,⟨⟨Z437,Z3967,Z437,Z437⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2138 u44 44) u58 58),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z625,Z4051,Z625,Z625⟩,(R u32 Z1494 32),Z2337,Z3339⟩,⟨⟨(R u65 Z826 65),Z4167,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1701,(R u112 Z2482 112),Z3616⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3904,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1077 6),(R u70 Z1951 70),Z2784⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,Z1296,(R (R Z2193 u44 44) u59 59),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u70 Z668 70),(R Z4085 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1531 u96 96),(R u112 Z2367 112),Z3415⟩,⟨Z880,Z1743,(R u121 Z2525 121),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z945 u91 91),Z1798,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3930 u53 53),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1129 7),(R u120 (R u112 Z2045 112) 120),(R u120 Z2836 120)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4013,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1421,Z2258,Z3247⟩,⟨⟨(R u71 Z714 71),Z4122,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1585 u91 91) u96 96),(R u112 Z2413 112),Z3505⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3858,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z988,(R (R Z1876 u5 5) u53 53),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3951,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1186 u56 56),(R u121 Z2098 121),(R u120 Z2893 120)⟩,⟨⟨(R Z601 u5 5),Z4034,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1479 u125 125),(R Z2299 u61 61),Z3317⟩,⟨⟨(R u112 Z772 112),Z4150,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u65 Z1673 65),(R u112 Z2465 112),Z3574⟩⟩,⟨⟨⟨Z190,Z3882,Z190,Z190⟩,Z1048,(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨Z450,Z3973,Z450,Z450⟩,(R u121 Z1251 121),(R (R Z2143 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z635 6),Z4056,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1500,(R Z2351 u48 48),Z3372⟩,⟨Z845,Z1716,(R u112 Z2486 112),Z3623⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1093 70),(R u7 Z1974 7),Z2788⟩,⟨⟨Z481,Z3993,Z481,Z481⟩,Z1309,Z2198,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1538 32),Z2372,Z3432⟩,⟨Z889,Z1748,(R u121 Z2532 121),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,Z951,Z1826,(R u52 Z2598 52)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3936,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1144 71),(R u120 (R u112 Z2054 112) 120),(R u120 Z2840 120)⟩,⟨⟨Z559,Z4018,Z559,Z559⟩,(R (R Z1426 u91 91) u96 96),(R u112 Z2262 112),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z4127 u53 53),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 Z2418 112),Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1001 u116 116),Z1884,(R u52 Z2651 52)⟩,⟨⟨(R u65 Z405 65),Z3957,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u96 96),(R u121 Z2106 121),(R u120 Z2900 120)⟩,⟨⟨Z609,Z4039,Z609,Z609⟩,(R u32 Z1485 32),(R Z2325 u125 125),Z3321⟩,⟨⟨(R u1 Z795 1),Z4155,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1681 65),(R u112 Z2469 112),Z3589⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3896,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,(R u70 Z1938 70),Z2753⟩,⟨⟨Z457,Z3977,Z457,Z457⟩,(R Z1263 u91 91),(R Z2164 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4061,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1514,(R u112 Z2358 112),Z3378⟩,⟨Z860,Z1725,(R u57 Z2496 57),Z3661⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3916,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R u120 Z2793 120)⟩,⟨⟨Z496,Z3997,Z496,Z496⟩,(R Z1319 u122 122),(R Z2219 u123 123),Z3199⟩,⟨⟨Z686,Z4107,Z686,Z686⟩,(R u32 Z1543 32),Z2393,Z3441⟩,⟨Z898,Z1773,Z2547,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u52 Z958 52),(R Z1846 u116 116),Z2607⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1152 71),(R u57 Z2072 57),Z2845⟩,⟨⟨Z576,Z4023,Z576,Z576⟩,(R Z1452 u61 61),(R u112 Z2266 112),(R u112 Z3293 112)⟩,⟨⟨(R u71 Z730 71),Z4133,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2422,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1027 u5 5) u53 53),Z1895,(R u52 Z2661 52)⟩,⟨⟨Z424,Z3961,Z424,Z424⟩,(R u57 Z1225 57),Z2117,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z616,Z4045,Z616,Z616⟩,Z1490,Z2329,Z3331⟩,⟨⟨(R u1 Z808 1),(R Z4160 u53 53),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1687,(R u112 Z2474 112),Z3602⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3900,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1069 6),(R u70 Z1946 70),(R u120 Z2780 120)⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,(R (R Z1292 u28 28) u58 58),(R Z2168 u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4080,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1526,Z2362,Z3385⟩,⟨Z873,Z1733,(R u121 Z2516 121),Z3707⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3920,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,(R u71 Z1997 71),Z2804⟩,⟨⟨Z513,Z4003,Z513,Z513⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u112 Z2250 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4112,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,Z2399,Z3467⟩,⟨(R u27 Z909 27),Z1778,(R u52 Z2554 52),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R u1 Z16 1),(R u1 Z16 1)⟩,Z928,Z1794,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u71 Z311 71),Z3927,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u71 Z2004 71),(R u120 Z2833 120)⟩,⟨⟨Z527,Z4010,Z527,Z527⟩,Z1415,(R u112 Z2255 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z4118 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1581 u91 91) u96 96),(R u112 Z2410 112),Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3840,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z982,Z1852,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3946,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u57 Z2083 57),(R u120 Z2887 120)⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,(R Z1476 u125 125),Z2276,(R u112 Z3302 112)⟩,⟨⟨(R u32 Z751 32),Z4139,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1653 1),(R u112 Z2462 112),Z3569⟩⟩,⟨⟨⟨Z187,Z3879,Z187,Z187⟩,Z1041,Z1905,Z2736⟩,⟨⟨Z440,Z3968,Z440,Z440⟩,(R u57 Z1234 57),(R (R Z2140 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R Z627 u69 69),Z4052,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1496 32),Z2339,Z3341⟩,⟨(R u65 Z830 65),Z1704,(R u112 Z2483 112),Z3617⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3905,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1952,Z2785⟩,⟨⟨Z473,Z3988,Z473,Z473⟩,Z1297,(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1533 u96 96),(R u112 Z2368 112),Z3417⟩,⟨Z882,Z1744,(R u121 Z2528 121),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z948 u91 91),Z1799,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z315,Z3933,Z315,Z315⟩,(R u7 Z1130 7),(R u112 Z2048 112),(R u120 Z2837 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4014,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1422 u91 91) u96 96),Z2259,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4123,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1590 32),(R u112 Z2414 112),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3859,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z989,Z1880,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3952,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1193 120),(R u121 Z2100 121),(R u120 Z2894 120)⟩,⟨⟨(R Z602 u5 5),Z4036,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1480 u125 125),(R Z2301 u61 61),Z3318⟩,⟨⟨(R u112 Z778 112),Z4151,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u65 Z1675 65),(R u112 Z2466 112),Z3575⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3883,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1051 u69 69),(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z451,Z3974,Z451,Z451⟩,(R u121 Z1252 121),Z2147,(R u121 Z2942 121)⟩,⟨⟨(R u6 Z638 6),Z4057,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1506,(R Z2353 u48 48),Z3373⟩,⟨Z847,Z1721,(R u112 Z2487 112),Z3633⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3911,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1095 70),(R u7 Z1976 7),(R u120 Z2790 120)⟩,⟨⟨(R u27 Z484 27),Z3994,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1312,Z2201,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R u27 Z1539 27) 32),Z2374,Z3433⟩,⟨Z892,Z1754,Z2541,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1827,(R u52 Z2600 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3937,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1146 71),Z2064,(R u120 Z2841 120)⟩,⟨⟨Z570,Z4020,Z570,Z570⟩,Z1428,Z2263,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4129,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2419,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1002 u116 116),Z1886,(R u52 Z2655 52)⟩,⟨⟨(R u65 Z408 65),Z3958,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1216,(R u121 Z2107 121),(R u120 Z2901 120)⟩,⟨⟨Z610,Z4041,Z610,Z610⟩,Z1486,(R Z2326 u125 125),Z3323⟩,⟨⟨(R u1 Z798 1),Z4156,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1682 65),(R u112 Z2471 112),Z3591⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3897,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),(R u70 Z1940 70),Z2770⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,Z1269,Z2165,Z3052⟩,⟨⟨(R u6 Z648 6),Z4062,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1516,(R u112 Z2359 112),Z3380⟩,⟨Z863,Z1727,(R u57 Z2497 57),Z3663⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3917,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R u71 Z1991 71),(R u120 Z2794 120)⟩,⟨⟨Z501,Z3998,Z501,Z501⟩,(R Z1320 u122 122),(R Z2220 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),(R Z4108 u53 53),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1544 32),Z2394,Z3443⟩,⟨(R u27 Z900 27),Z1774,Z2548,Z3737⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,(R u52 Z964 52),(R Z1848 u116 116),(R Z2620 u59 59)⟩,⟨⟨Z368,Z3942,Z368,Z368⟩,(R u71 Z1153 71),(R u57 Z2074 57),Z2846⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,(R Z1453 u61 61),(R u112 Z2267 112),(R u120 Z3295 120)⟩,⟨⟨(R u71 Z732 71),Z4134,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1640,Z2424,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R Z1900 u69 69),(R u52 Z2662 52)⟩,⟨⟨Z425,Z3962,Z425,Z425⟩,(R u57 Z1226 57),Z2122,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,Z1491,Z2334,Z3333⟩,⟨⟨(R u1 Z811 1),(R Z4161 u53 53),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1693,(R u112 Z2475 112),Z3613⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3901,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),(R u70 Z1947 70),(R u120 Z2781 120)⟩,⟨⟨Z468,Z3982,Z468,Z468⟩,(R (R Z1293 u28 28) u58 58),(R Z2169 u122 122),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),Z4081,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1528 u96 96),Z2363,Z3386⟩,⟨Z875,Z1736,(R u121 Z2519 121),Z3708⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3921,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),(R u71 Z1999 71),Z2806⟩,⟨⟨(R Z521 u91 91),Z4004,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2251,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z697 7),Z4113,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1552 27),Z2401,Z3469⟩,⟨(R u27 Z913 27),Z1780,(R u52 Z2557 52),Z3749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
