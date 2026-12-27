import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2269478 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1785991) (lf 286739) (lf 286739)) (lf 3288703019) (lf 5570617411) (lf 486447590205374506)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 8855234388183685070992) (lf 128107668906121) (lf 132507192090831)) (node (lf 119309428072601) (lf 532537) (lf 1728595) (lf 141304358953199)) (node (lf 2751766563) (lf 1135012671898730652) (lf 761937) (lf 3309867))) (node (node (node (lf 319495) (lf 12482723857) (lf 319495) (lf 319495)) (lf 12685025453) (lf 46734412128323) (lf 62129722712165)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 129207314784459) (lf 62129789829200)) (node (lf 102815008776339) (lf 34638710399019) (lf 50583239802948) (lf 141304157569216)) (node (lf 3691323431) (lf 106115691372703) (lf 15369789635) (lf 3244363))) (node (node (node (lf 630829) (lf 16912449553) (lf 630829) (lf 630829)) (lf 7449600047) (lf 125907840344261) (lf 110016382146554406048989228)) (node (node (lf 954848892909928580) (lf 138552693194836) (lf 954848892909928580) (lf 954848892909928580)) (lf 1499191) (lf 7315497029) (lf 8892402629997261095088)) (node (lf 10537361557) (lf 102816351084699) (lf 5503500310) (lf 3293453)) (node (lf 92919941079177) (lf 35738356260913) (lf 125909316706469) (lf 1089543))) (node (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 62125695672361) (lf 113263053914246) (lf 139104396091565)) (node (node (lf 252219172996694036) (lf 17047715964) (lf 252219172996694036) (lf 252219172996694036)) (lf 9076653869361651925142) (lf 13893198023) (lf 17047675062)) (node (lf 4362346525) (lf 4362575901) (lf 8389369941) (lf 3277083)) (node (lf 1400875) (lf 141300197728433) (lf 60479716769830) (lf 2080901)))) (node (node (node (node (lf 1597573) (lf 15704580202) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 13624713411) (lf 130307900334283)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 8560262138234951729288) (lf 140203773485263)) (node (lf 7969822186296669536392) (lf 4362543145) (lf 680003) (lf 140754603131118)) (node (lf 55528357437477) (lf 35738356244535) (lf 6174670880) (lf 3244349))) (node (node (node (lf 1368199) (lf 13422362641) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 55530505183301) (lf 68726792478821)) (node (node (lf 1946329107) (lf 17047224384) (lf 1946329107) (lf 1946329107)) (lf 4094058533) (lf 129207314768067) (lf 62129655382064)) (node (lf 837756402579759250) (lf 279256166205636634) (lf 121510599237829) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 105015911309487) (lf 59930162520133) (lf 3318163))) (node (node (node (lf 1679505) (lf 92369177608216) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 8412634141899923931268) (lf 139104396091627)) (node (node (lf 3691175955) (lf 16107913328) (lf 3691175955) (lf 3691175955)) (lf 279253966913945622) (lf 14832738507) (lf 811091)) (node (lf 14832345237) (lf 846779546229620890) (lf 14564262040) (lf 3244303)) (node (lf 97318121808009) (lf 292768064666533936) (lf 130307497435301) (lf 10201636888))) (node (node (node (lf 1695903) (lf 14631108648) (lf 1695903) (lf 1695903)) (lf 91882494582086001678942224) (lf 40136872591368) (lf 9298240007368016167084)) (node (lf 84122774184073) (lf 1515577) (lf 1712209) (lf 8389492796)) (node (lf 106113677910169) (lf 8389107757) (lf 68725718556749) (lf 3178789)) (node (lf 10994520702001000833058) (lf 7121298999747529801888) (lf 132506789388457) (lf 10201653272)))) (node (node (node (node (lf 106662426886276) (lf 16912539772) (lf 106662426886276) (lf 106662426886276)) (lf 7315234853) (lf 14161600707) (lf 131407411765419)) (node (node (lf 10134659219) (lf 125356808634426) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 58829040083011) (lf 1080995317913600174)) (node (lf 32437539397651) (lf 101717107875993) (lf 14295916691) (lf 140204243271870)) (node (lf 125905692598437) (lf 1432179870104240174) (lf 6778806339) (lf 3350935))) (node (node (node (lf 9740061028098951421958) (lf 1785873) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 3288719399) (lf 11953940561512800755778) (lf 68726792478765)) (node (node (lf 46731190542357) (lf 128656283091016) (lf 46731190542357) (lf 46731190542357)) (lf 4094107669) (lf 5436448843) (lf 141303419363537)) (node (lf 6241361947) (lf 105016045559979) (lf 990910679573217428) (lf 3350935)) (node (lf 100067236438150) (lf 140200551866527) (lf 59380406698052) (lf 3162479))) (node (node (node (lf 1417373) (lf 116558433779736) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 1630279) (lf 130307900350669)) (node (node (lf 100615985504407) (lf 131956697071716) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091763) (lf 15906513101) (lf 2023651)) (node (lf 10805829783) (lf 35738222026797) (lf 120410684874907) (lf 3178773)) (node (lf 128105521225897) (lf 292766964886405152) (lf 1062975421309026468) (lf 12885991488))) (node (node (node (lf 139273) (lf 138549740404776) (lf 139273) (lf 139273)) (lf 106114751783081) (lf 128107668906183) (lf 9298240007367613317292)) (node (lf 101715094462601) (lf 466999) (lf 7583965257) (lf 141304224653533)) (node (lf 864779649611399312) (lf 106115557187741) (lf 121510733455517) (lf 3211559)) (node (lf 129204361732267) (lf 9445602264933327044768) (lf 131957033566376) (lf 12483354682)))) (node (node (node (node (lf 1613957) (lf 11274616849) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 8338874188302428700867) (lf 1071986469458493610)) (node (node (lf 12013723795) (lf 17047175226) (lf 12013723795) (lf 12013723795)) (lf 3959840803) (lf 120410416455883) (lf 62129856946257)) (node (lf 120407194837147) (lf 101717040758936) (lf 1744981) (lf 141304224686273)) (node (lf 1368103) (lf 106115691405487) (lf 811043) (lf 3293509))) (node (node (node (lf 6198790635083801870468) (lf 15704342545) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 125907571876035) (lf 68727060930637)) (node (node (lf 117108257235091) (lf 14631469140) (lf 117108257235091) (lf 117108257235091)) (lf 32989107339284) (lf 5436448837) (lf 141303419314353)) (node (lf 4093878293) (lf 103916399583387) (lf 680007) (lf 3178765)) (node (lf 252227970163589156) (lf 9371810785588751483038) (lf 130307766132963) (lf 3342703))) (node (node (node (lf 148437156888582) (lf 131951596797976) (lf 148437156888582) (lf 148437156888582)) (lf 1450033) (lf 581699) (lf 139104396091621)) (node (node (lf 819742003801809030) (lf 138554169589866) (lf 819742003801809030) (lf 819742003801809030)) (lf 105015642742935) (lf 8707854109071898132676) (lf 1859763)) (node (lf 12819095703) (lf 8389107771) (lf 990912328639266970) (lf 3277079)) (node (lf 8560081976655523119240) (lf 106115691323553) (lf 6644359207) (lf 15301910628))) (node (node (node (lf 1187977) (lf 109963377180726) (lf 1187977) (lf 1187977)) (lf 132503030833321) (lf 119310502109321) (lf 7584210991)) (node (lf 101715094446217) (lf 3825655849) (lf 941365585509941392) (lf 140754468831420)) (node (lf 2886000675) (lf 139101174472877) (lf 139103053717661) (lf 3162411)) (node (lf 128654538801323) (lf 5033730115) (lf 59930565173291) (lf 13422878792))))) (node (node (node (node (node (lf 548883) (lf 15301640199) (lf 548883) (lf 548883)) (lf 3020251173) (lf 6644359235) (lf 495454789460115498)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 8560262142083443769540) (lf 132507192090799)) (node (lf 6789122479188201341064) (lf 466985) (lf 696403) (lf 141304358953151)) (node (lf 55528088969251) (lf 1135011022429847708) (lf 761889) (lf 3178801))) (node (node (node (lf 581639) (lf 12483436602) (lf 581639) (lf 581639)) (lf 15906250925) (lf 55530505150531) (lf 68727060930667)) (node (node (lf 1220629) (lf 128655746220096) (lf 1220629) (lf 1220629)) (lf 102266796662930) (lf 120410416439491) (lf 62129789829168)) (node (lf 120407194820755) (lf 33539064487979) (lf 50583239802900) (lf 3162371)) (node (lf 3154436131) (lf 140200686117047) (lf 15772442819) (lf 3293515))) (node (node (node (lf 1207006484530167824) (lf 16912621692) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 11879702699) (lf 125908377215173) (lf 110016824881924623630434348)) (node (node (lf 1237015) (lf 17047388244) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 7315628109) (lf 9445818464107209818288)) (node (lf 12684861595) (lf 855787295844221098) (lf 119311307448473) (lf 3326221)) (node (lf 128104447402149) (lf 35738356260897) (lf 130307766132933) (lf 1106053))) (node (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 62126769446957) (lf 1646665) (lf 139104127590605)) (node (lf 252215324504653832) (lf 9076626847213796245654) (lf 16040714443) (lf 2072701)) (node (lf 4362346521) (lf 8389140541) (lf 6241820701) (lf 3178785)) (node (lf 58827831877675) (lf 141300197728417) (lf 6577242150) (lf 1187847)))) (node (node (node (node (lf 1204359) (lf 16107044871) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14161584323) (lf 130307900137643)) (node (node (lf 5570224147) (lf 109963645616186) (lf 5570224147) (lf 5570224147)) (lf 450611) (lf 8560262142083443769480) (lf 140203773485231)) (node (lf 7969822190145161576584) (lf 4362543129) (lf 679955) (lf 1153061708850118846)) (node (lf 6778331173) (lf 35738356244527) (lf 1859683) (lf 3162431))) (node (node (node (lf 1630343) (lf 13422960712) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 55531042054213) (lf 59930565189709)) (node (node (lf 46731190509587) (lf 116561655005256) (lf 46731190509587) (lf 46731190509587)) (lf 4094058517) (lf 981897982156300482) (lf 132507192107241)) (node (lf 981871590655615122) (lf 270248416591036442) (lf 121510599237781) (lf 3227907)) (node (lf 100617059377319) (lf 105015911309471) (lf 59930162520101) (lf 3178861))) (node (node (node (lf 1286277) (lf 100065759117336) (lf 1286277) (lf 1286277)) (lf 11745452199) (lf 8412670170696942895236) (lf 132507057873101)) (node (node (lf 10256632912558071889926) (lf 16913219708) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 252231819058266134) (lf 15906480331) (lf 811059)) (node (lf 14832607389) (lf 855786745484361882) (lf 121510733439179) (lf 3260687)) (node (lf 128104984289445) (lf 292768064666533920) (lf 1062977070778040516) (lf 11275378728))) (node (node (node (lf 1695919) (lf 125355600674856) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 43985364631560) (lf 8855504637150434525356)) (node (lf 101715094462613) (lf 4362543159) (lf 5436448841) (lf 8389361724)) (node (lf 106113677893785) (lf 8389107741) (lf 68725718556701) (lf 3195173)) (node (lf 10994736874783114616866) (lf 9445602264933595545776) (lf 128108474212521) (lf 11275395112)))) (node (node (node (node (lf 1122437) (lf 2080775) (lf 1122437) (lf 1122437)) (lf 7315365933) (lf 15235342531) (lf 129207851638955)) (node (node (lf 10403094675) (lf 128655343566906) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 181424519471170) (lf 1144046262788145326)) (node (lf 155033018785810) (lf 106115288604825) (lf 14698569923) (lf 141304359002353)) (node (lf 94569275629700) (lf 1432179870104207406) (lf 6778806307) (lf 3178821))) (node (node (node (lf 9740205143287027277830) (lf 1786001) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4228259887) (lf 11953940565911115702338) (lf 68727060930661)) (node (node (lf 5704458261) (lf 131954818023496) (lf 5704458261) (lf 5704458261)) (lf 3825508373) (lf 5167996997) (lf 141303419347177)) (node (lf 2214830101) (lf 105016045559963) (lf 972894631594852500) (lf 3178761)) (node (lf 1384489) (lf 140200551833775) (lf 59380406698020) (lf 3211631))) (node (node (node (lf 1679517) (lf 14630977560) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 4899528771) (lf 130307900350637)) (node (node (lf 100615985488019) (lf 138553766936676) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 14832738501) (lf 2023635)) (node (lf 12819112095) (lf 68723839311931) (lf 120960977617098) (lf 3195157)) (node (lf 128105521160329) (lf 141300197744829) (lf 1062977070777794724) (lf 13422862408))) (node (node (node (lf 270353) (lf 17047027752) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 119311039013061) (lf 1957999)) (node (lf 119307280507017) (lf 35737953558569) (lf 12396716465226405969936) (lf 141304224653501)) (node (lf 2617548835) (lf 139101174472891) (lf 139103053766861) (lf 3227943)) (node (lf 129205167038635) (lf 9445602263833815416992) (lf 128108407095464) (lf 12885426183)))) (node (node (node (node (lf 1105927) (lf 11275477032) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 1613893) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 129206509478091) (lf 62129856946225)) (node (lf 102814874558611) (lf 105565532782744) (lf 51132995624981) (lf 141304291885296)) (node (lf 2751782947) (lf 106115691405471) (lf 7181459523) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 15704662122) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 125907840311491) (lf 68727060930605)) (node (node (lf 117108525670547) (lf 125358553464916) (lf 117108525670547) (lf 117108525670547)) (lf 30789681315860) (lf 6241787981) (lf 132506789224625)) (node (lf 6241361941) (lf 105015911276715) (lf 679959) (lf 3195149)) (node (lf 252224121671548936) (lf 9371810785588483047582) (lf 128108474425541) (lf 3252619))) (node (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 113812943986883) (lf 132507057823949)) (node (node (lf 819742003734659206) (lf 17047568490) (lf 819742003734659206) (lf 819742003734659206)) (lf 135801968320663) (lf 14027448523) (lf 1728691)) (node (lf 855771900802187414) (lf 68723570860077) (lf 120410617757850) (lf 3162395)) (node (lf 8560118005452542083208) (lf 141300197744817) (lf 7449665575) (lf 15704563818))) (node (node (node (lf 1319057) (lf 116560447045686) (lf 1319057) (lf 1319057)) (lf 132504104607917) (lf 128106595131529) (lf 7449960495)) (node (lf 119307280490633) (lf 3825655833) (lf 1080978823360118928) (lf 140754468700348)) (node (lf 3422871587) (lf 139101174472861) (lf 995415378645057692) (lf 3195179)) (node (lf 128655344107691) (lf 5570601027) (lf 495455339820105802) (lf 14227767303))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15301927012) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 4094009387) (lf 3615931174303144902723) (lf 131407546245323)) (node (node (lf 1812111379) (lf 138550679928886) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497287824) (lf 7969930299079227113608) (lf 140203907735759)) (node (lf 7969714099905612644488) (lf 466969) (lf 5704933443) (lf 141304358887615)) (node (lf 6778298403) (lf 1135012671898615964) (lf 663585) (lf 3211569))) (node (node (node (lf 1122439) (lf 12885426193) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 55531042021443) (lf 62129722712141)) (node (node (lf 1677893651) (lf 131954281152576) (lf 1677893651) (lf 1677893651)) (lf 3825623077) (lf 129206509461699) (lf 508967238280806448)) (node (lf 120409073901723) (lf 2287666513556575436826) (lf 46734747664404) (lf 3187075)) (node (lf 3691307043) (lf 140200686117039) (lf 128658163130562) (lf 3342667))) (node (node (node (lf 1286289) (lf 2080785) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 125908377247941) (lf 110016824868412175078228012)) (node (node (lf 1677910035) (lf 15302606948) (lf 1677910035) (lf 1677910035)) (lf 34638307581975) (lf 14027432139) (lf 9445818464106941382832)) (node (lf 14832345243) (lf 855787295844221082) (lf 14564360392) (lf 3162383)) (node (lf 128105521160359) (lf 35738356162593) (lf 130307766132901) (lf 1089553))) (node (node (node (lf 1695879) (lf 109962437656616) (lf 1695879) (lf 1695879)) (lf 62126769446953) (lf 44535120453701) (lf 139104127590573)) (node (lf 252219172996694024) (lf 9076653869361651826838) (lf 16040714439) (lf 68726792364093)) (node (lf 10625612834976674545680) (lf 68723839311917) (lf 8389369933) (lf 3211553)) (node (lf 58827831894059) (lf 141300197695649) (lf 7382548518) (lf 1105937)))) (node (node (node (node (lf 1597575) (lf 16107233392) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 15235326147) (lf 131407411962059)) (node (node (lf 5570256915) (lf 116560715481146) (lf 5570256915) (lf 5570256915)) (lf 483379) (lf 8560262142083443753096) (lf 1144046262788374734)) (node (lf 7969822190145161560200) (lf 106115288719529) (lf 14698586323) (lf 140754603131070)) (node (lf 6778363941) (lf 35738356211759) (lf 827491) (lf 3277119))) (node (node (node (lf 1122313) (lf 14227767313) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 55531042086981) (lf 59930565189677)) (node (node (lf 5704425491) (lf 14631370824) (lf 5704425491) (lf 5704425491)) (lf 3422855189) (lf 1053955576194228418) (lf 141303419363561)) (node (lf 1286173) (lf 279255615845777434) (lf 121510330671253) (lf 3293443)) (node (lf 95668787273862) (lf 140200551866551) (lf 55531981545509) (lf 3309933))) (node (node (node (lf 1417349) (lf 102264782405656) (lf 1417349) (lf 1417349)) (lf 12819226795) (lf 8412670172895966150788) (lf 132507057873069)) (node (node (lf 87421443301523) (lf 2080986) (lf 87421443301523) (lf 87421443301523)) (lf 279253966913847318) (lf 14027432133) (lf 679987)) (node (lf 8117414157133615939732) (lf 1548349) (lf 121510733439131) (lf 3293455)) (node (lf 128105521160357) (lf 292768064666468384) (lf 1062977070778040484) (lf 12214902838))) (node (node (node (lf 927837191354318982) (lf 128654135607336) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 43985364615176) (lf 9298240007368015970476)) (node (lf 119307280507029) (lf 3825655849) (lf 62127843418185) (lf 68726725247036)) (node (lf 725166411895472272) (lf 95509714830349899919622172) (lf 121510733455565) (lf 3227941)) (node (lf 10994736881380318609451) (lf 9445602264933595545760) (lf 132506789159081) (lf 12214919222)))) (node (node (node (node (lf 1220741) (lf 2080903) (lf 1220741) (lf 1220741)) (lf 3984766962290204688420) (lf 14161633475) (lf 1071986469458690250)) (node (node (lf 12013707411) (lf 131953878499386) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 181426532745291) (lf 1144045712696787118)) (node (lf 155035032059931) (lf 105565532897448) (lf 14698569875) (lf 141304359002305)) (node (lf 125355601207428) (lf 1432179320012849198) (lf 876643) (lf 3195205))) (node (node (node (lf 9740205152083120300038) (lf 15301640209) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7449485359) (lf 112713432342723) (lf 62129722662989)) (node (node (lf 5704491029) (lf 138551887888456) (lf 5704491029) (lf 5704491029)) (lf 4093943829) (lf 6241755211) (lf 141303419347121)) (node (lf 4093911069) (lf 103916399648939) (lf 990909030104334484) (lf 3211529)) (node (lf 26940786663461) (lf 140200551833759) (lf 55531914428452) (lf 3285391))) (node (node (node (lf 1679533) (lf 125354526933016) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 4899528771) (lf 139104127639757)) (node (node (lf 711652314142883974) (lf 17047519332) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015642841239) (lf 15906480325) (lf 2023603)) (node (lf 10671579287) (lf 4094124077) (lf 120960977617050) (lf 3227925)) (node (lf 6789194545579406164104) (lf 106115691389105) (lf 7449894983) (lf 14228168788))) (node (node (node (lf 401425) (lf 102266795671606) (lf 401425) (lf 401425)) (lf 132504104607919) (lf 128107132035269) (lf 7584211051)) (node (lf 119309428007063) (lf 35737953558553) (lf 132505178595529) (lf 141304224522429)) (node (lf 2885984291) (lf 139100906021037) (lf 139103053766813) (lf 3309863)) (node (lf 129205167055019) (lf 1597507) (lf 131957033337000) (lf 12886007872)))) (node (node (node (node (lf 73735) (lf 12214255633) (lf 73735) (lf 73735)) (lf 15906218155) (lf 46734143692867) (lf 1071985919098699946)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 120410282221763) (lf 62129856716849)) (node (lf 120407060603027) (lf 1531963) (lf 46734814781461) (lf 141304291885248)) (node (lf 30239724216359) (lf 140200686117051) (lf 7181459491) (lf 3162443))) (node (node (node (lf 7379454313395251101828) (lf 16107044881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 125908377182403) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 128657088397396) (lf 117108525703317) (lf 117108525703317)) (lf 32988704571412) (lf 7315529805) (lf 9445818464107210014928)) (node (lf 6241624093) (lf 105015911276699) (lf 5570617367) (lf 3244301)) (node (lf 252227970163589128) (lf 9371806279240076607646) (lf 128108474425509) (lf 3187075))) (node (node (node (lf 1433745) (lf 17046896664) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 109964519030918) (lf 132507057823917)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 7010591510958326464662) (lf 14027448519) (lf 135255098540210)) (node (lf 1318945) (lf 68723570860061) (lf 1810525) (lf 3195163)) (node (lf 8560118009301034123400) (lf 141300197744801) (lf 7382777926) (lf 16107217008))) (node (node (node (lf 1450129) (lf 14631223350) (lf 1450129) (lf 1450129)) (lf 132504104607913) (lf 128107668971721) (lf 1648379043718709294)) (node (lf 119309428007061) (lf 4362543145) (lf 1080978823360086160) (lf 1153060608667254972)) (node (lf 3615787041520735256611) (lf 864795044787617948) (lf 1135028616763637916) (lf 3244331)) (node (lf 128655344124075) (lf 6644342851) (lf 495455339820105770) (lf 14228185172))))) (node (node (node (node (node (lf 1204357) (lf 15704342535) (lf 1204357) (lf 1204357)) (lf 7315234859) (lf 13356277955) (lf 131407546245291)) (node (node (lf 5570207763) (lf 17047142454) (lf 5570207763) (lf 5570207763)) (lf 8855301943827363070096) (lf 8560226109437932765320) (lf 140203907735727)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 5704933395) (lf 140204310388927)) (node (lf 3020234789) (lf 1564735) (lf 6241787937) (lf 3309873))) (node (node (node (lf 1237127) (lf 12886089792) (lf 1237127) (lf 1237127)) (lf 15906218149) (lf 46734412161093) (lf 62129722712109)) (node (node (lf 46730922074131) (lf 138551351017536) (lf 46730922074131) (lf 46730922074131)) (lf 3825623061) (lf 129207314800843) (lf 62129789599792)) (node (lf 120409073868947) (lf 279256166205636650) (lf 50583239688212) (lf 3195139)) (node (lf 3691372583) (lf 140200686117023) (lf 1876069) (lf 3342673))) (node (node (node (lf 1417361) (lf 2080913) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 7822338331541218279556) (lf 132507057873125)) (node (node (lf 3691192343) (lf 15705260138) (lf 3691192343) (lf 3691192343)) (lf 279253966913945638) (lf 13758980293) (lf 9445818463007429755056)) (node (lf 14832378013) (lf 855787295844155546) (lf 14564360344) (lf 3211535)) (node (lf 128104447402121) (lf 35738221944865) (lf 128108474179749) (lf 1187973))) (node (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 91880723694654925561987088) (lf 43985364631620) (lf 9298240007368016167116)) (node (lf 252219172996677640) (lf 9076653868811560468630) (lf 1071971074416656582) (lf 8389492828)) (node (lf 106113677910173) (lf 68723839311901) (lf 8389369885) (lf 3277089)) (node (lf 58827831861283) (lf 141300197630113) (lf 132506789388489) (lf 1187975)))) (node (node (node (node (lf 1597587) (lf 16912449543) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 13624729795) (lf 131407411962027)) (node (node (lf 3025491222364862709779) (lf 14631256122) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 417827) (lf 1663051) (lf 1144046262788374702)) (node (lf 1269787) (lf 106115288719513) (lf 14295916739) (lf 140754603065534)) (node (lf 10773348923201055662114) (lf 34638576148527) (lf 7181475939) (lf 3309887))) (node (node (node (lf 40134926082057) (lf 14228267092) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 11953868503918762827842) (lf 68726792478797)) (node (node (lf 1946361877) (lf 125357748158536) (lf 1946361877) (lf 1946361877)) (lf 4094107685) (lf 1679437) (lf 132507192074417)) (node (lf 1946378261) (lf 105016045559987) (lf 990910679573217476) (lf 3326211)) (node (lf 100066833784966) (lf 140200551866543) (lf 59930162274341) (lf 3342701))) (node (node (node (lf 1679493) (lf 105563317338136) (lf 1679493) (lf 1679493)) (lf 16040452267) (lf 8412670172896167501956) (lf 139104127639781)) (node (node (lf 100615582834835) (lf 128658162139236) (lf 100615582834835) (lf 100615582834835)) (lf 279253416822489110) (lf 14832771277) (lf 6577340466)) (node (lf 10805829787) (lf 4362575931) (lf 121510733373595) (lf 3326223)) (node (lf 128104447385737) (lf 292768064398032928) (lf 1044961022799544484) (lf 12483338298))) (node (node (node (lf 1187857) (lf 131952670539816) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 128106595147973) (lf 9298226494919463764140)) (node (lf 119307817394327) (lf 3825655833) (lf 7583965261) (lf 68726725247036)) (node (lf 864779649745649808) (lf 106115557187757) (lf 139103053766869) (lf 3309861)) (node (lf 102816082665643) (lf 9445602264933595480224) (lf 131957033566408) (lf 12482723847)))) (node (node (node (node (lf 1351813) (lf 10201735192) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 15235375299) (lf 1071986469458690218)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 113813212455107) (lf 1974385)) (node (lf 102815008792731) (lf 105565532897432) (lf 981901281160872082) (lf 141304358904001)) (node (lf 125355869642884) (lf 106115691405495) (lf 811075) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 15302008932) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 117111478853827) (lf 62129722662957)) (node (node (lf 10182981046451145187346) (lf 17047289928) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 32989107339300) (lf 7315497035) (lf 141303419314385)) (node (lf 6241394717) (lf 103916399648923) (lf 990910679573102740) (lf 3227913)) (node (lf 26940786663433) (lf 7084410014100092207262) (lf 59380406452260) (lf 3309935))) (node (node (node (lf 918828892453732484) (lf 128653061865496) (lf 918828892453732484) (lf 918828892453732484)) (lf 8781505959783715651750) (lf 598087) (lf 139104127639725)) (node (node (lf 819738705199775878) (lf 131957099724906) (lf 819738705199775878) (lf 819738705199775878)) (lf 100617327796375) (lf 15906611405) (lf 1859795)) (node (lf 12819095707) (lf 4094124061) (lf 120960977551514) (lf 3277077)) (node (lf 8560118009301034123428) (lf 141300197744825) (lf 7449894951) (lf 1785989))) (node (node (node (lf 663569) (lf 105565330604086) (lf 663569) (lf 663569)) (lf 106114751766697) (lf 128107668906181) (lf 62129856929839)) (node (lf 119307817394325) (lf 4362543159) (lf 132505178579145) (lf 140754468831452)) (node (lf 6644080675) (lf 139100906021021) (lf 139103053717709) (lf 3326247)) (node (lf 102266259734699) (lf 4765294659) (lf 1925227) (lf 13422362631)))) (node (node (node (node (lf 188423) (lf 12215001142) (lf 188423) (lf 188423)) (lf 11879686309) (lf 55530236715075) (lf 1941613)) (node (node (lf 14161240211) (lf 14631305280) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 129206375243971) (lf 62129722499121)) (node (lf 120409073885339) (lf 34638710399027) (lf 51132995510293) (lf 141304291786944)) (node (lf 3154452519) (lf 106115691372719) (lf 15772459235) (lf 3195211))) (node (node (node (lf 368669) (lf 16107315312) (lf 368669) (lf 368669)) (lf 7449468967) (lf 117111747322053) (lf 68726792429613)) (node (node (lf 702645114753925252) (lf 131955623329876) (lf 702645114753925252) (lf 702645114753925252)) (lf 32989107224596) (lf 6241755205) (lf 9445818464107210014896)) (node (lf 10805813403) (lf 105015911211163) (lf 581655) (lf 3260685)) (node (lf 252227970163572744) (lf 1581121) (lf 130307497681093) (lf 3219847))) (node (node (node (lf 1695889) (lf 100066832859176) (lf 1695889) (lf 1695889)) (lf 35737416605737) (lf 113263121064070) (lf 139104396091597)) (node (node (lf 18143619751945) (lf 17047617648) (lf 18143619751945) (lf 18143619751945)) (lf 9076653869361651925158) (lf 16040730831) (lf 17114783927)) (node (lf 35736342732825) (lf 4362575917) (lf 6241820749) (lf 3244315)) (node (lf 8560118009301034107016) (lf 141300197728441) (lf 7382777894) (lf 16912523388))) (node (node (node (lf 1712273) (lf 125356540198966) (lf 1712273) (lf 1712273)) (lf 7084346957107568115856) (lf 119311039013001) (lf 140203907735787)) (node (lf 101715631349897) (lf 4362543129) (lf 1080978823225868432) (lf 139104060407996)) (node (lf 1351717) (lf 1135012671898730668) (lf 1135028616360984732) (lf 3260715)) (node (lf 1417261) (lf 5033746499) (lf 4058770143806306730026) (lf 1785863))))))
set_option maxRecDepth 524288 in
private def p2269478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15744e54a978bda206a54ac1a105952a4e41d867f0d852a4633f8a8f8b2a20ea546c61f0dd92a2e36585de951318cc3734a8786a6208a542c3971045273603e807b0e2a2732541c6750b2a1772540c28b056d29662288a5894ff29a436e4a7d8316253253dc18b0b6929e630f85b094ef02cc15d4a758342177a539c18b056d29c61a7832894df011c3e3819294db03f407a80a094d70a2c3674a69801e1692533c0b3102d29960c582be94c7114424249ef8b1e27ba530c05b008a027c0954a5f80fe01f433f86490d85297613286a294b7140c2904a598ce6177252bc451090d29562c786210b65294e41d846514aa028c5278843105e163c51f85b30aba294a52aca4f1086163c29585b314a7187c310883f147a211a528c34d0dfd293e2c78a4d8c5216ca525c04309261e7439c4a49852627a2523c465107629162c785b2948712b42ad4a418e261be251fc5030a4528f638986f6931f10ac4c74a3b89e21a8251cc4f10d511196232818b103528de0da83c8946b10a42d84a33883e28c62298468945f14243924a2d818e286a515c50b05361b3a514c41b0a69289e30f86fe944b18a43744a238342178a510c525143f158c50ec5050a0e240a50dc389059128662c7862b085a16c250bc58f1279285600287710e4f1efc3934a138ce61c42508c161122b245402c4a0f85e20b2a506c20f04120f42505c0c70e530a2c16545e1818e0b2a232c83b0b1e178441f86210cea05fc2d885df0d4605cc10487e300fa01e403785df0bba1a84351819907ee12e423281d505d2282c39487270e761e540028043085e0a440558507057204f42914a0b84621f8c03788ee940f0a2c16445e19076178450388469413180c2fe84b70925281e38987171086209c502c62911ed280e03e807903aa077c0cc85ed13fa20aa2f0c83b00fe01f42f0861f0d861b1c33985ed1405274e03e807b06020bc44e98826940720ac2c788fe93ff02bc15c496b816625aa2f0c17f1076163c03e80790b62178417481d50332177c339884713fe2806178881e93ff1b7c38583a30d8b0c0441345e19076163c0bf841b0bc220ac03e80790d8a07540cc89fc8d8b20ec2c7817f08361784415841f11fe1b144fec4570bc527ce1a783ca8d8b211c33d867302e61b144f9884713f719cc38749f3870e207c3f1806f13e51b160d987e305821b7c18681a90e16209c3b88387075a1ca44118727051a0d3c1948005010a0ae22f0c07f00fa01e42f686c503b2121c339819908a217824fcc1d90ce606642ef49f7860227d6146834f056d27ce145893b059127c622b882a93df18844e149ed8e72010a4f5c28d13d3140c36749e783b2206a4f2c07d00f60ba417883e9072e207a4f1c34d0dd5278641189df86b21baa4eec39d07dd276e31489d98ac21b9a485c2910e4b1c9448549d78c521b9a4eac50313a1274e4e6881e93a302cc29149cf8c3e1b9a4e6c3a307e1272e1b186ea939319cc47f49c781660ae24e2c6230dcd270e21585b08f3b1ef43ce43818812131c226437f870201441bf49638a1a155232fc7191382257c32f896293831bec37c857912f526fe15d82bd05d20d341f9495f86f6257a268c4d1099a172a4dec30d05bd26ee4a084aa9373134c22349b789a611324d9c9af0cc619944d949b5935e198432f89b3923e015c4d8c37b0df526be37b86f906f2247e2ba891e935b138c26d86c493571a1427a86c493530e8c38649a784fa0faa4d2c61f0b95268e112805693430664171499f849606c2352c61f0d4926763a587b50f19266e37d834d057d26662ca88fe932f167c36e474f82c6039a398c0590e621d3a4cac3590651264e36c861693231b34292498f89e211b24c6c1270695262e1b986fa9313196c02b49878c3e1ba24bdc65f12f526162c685dc9307115c4c0c58d0bc525c61cb897092ff0a741d6834492fb0944036497b8cc2015a4bcc43f0a5d25de14982c692eb1e0c3adc7bd0eb51d763df875c92e70a741b9834492e30a74170496f86c60afa4b6c5950bbd25ae281852492d30d4c3754967894e156a4b2c66500ad258e2bb86f692c312a42ad495f86f2015a4aec29f00211dce3dd877292b71c5437b4959888612324abc64f0df125562ca86ce92a7115c234477f8ec21ed43bf4951851a0d6415b42ed85160bb415d494f885616d24a6c58d0b652506264894092971e743de87929293173c2e684d50cba015a4a3c58f0c4217f24a2c58f0c5217ea4a1c4cb043a015a4a0c4cb0ded0cde36d83370aa924fe34287130e1124f631085b09277032447949398cea1a8249bc17f056d24d615b893382fe1742498c0a3057524be0938554925b0e6c1a2492b818e0b22494c1a1058d249e26b8614924b1be438086dc92471b4430a4921815a148a480c005031a240248fc57300ad24761bb88fc92370a8400849198c2e187411484cb00ad245e345868900d924563a3891380862446394873a921f19d42ef490d8e4a02b4485c723000924262d184a90c35241e2d18010920b02d4481c0051203010c39187bd0e7123fe22b85dc91fb195c32a805691f7129c2a948f98c6623de1b186e891eb116c251841891e706940d388f1800a016439387bf0e8d23be3a3805891db0a4c36748eb881a102430a48e98622042a473c30910bd2396178830110ed238e094800700ad) (ReplayFast.packedGroup 6 0x181e21a87fd141e181c36a898707c22b2459749878da210d42f587fd105e1f5459888c116120d341b8836f00ae11044c385ca8c0f10d450785eb0ffa1f5459a827104ee0f8456480db02aa00442d0843911861c441a381f90c0e172a59ac43510f6283c14585eb01861ff417882cb0332077458e803707d2054406c4a0f886a1ff450783e11592036c0aa8b350daa0d1259aca0f07c21ff421a8ac901ae00dc13e88bf11762cce59688c2941f283c4614b3186e62c261f48ac902a2036a507c8bb1612030c21a887b0e2e1c5445f88c10c6625340bf81d703320a2c5074b2f81b605541a24b2d8e2a23043198a1316352c262f688bf018610d443d83bf063a06cc41687fb11861c54460828b05e20b2c16481a716462c22595c91707d12ca60d285990bbd2c9e41787d5069a0dcc1b8836f056e230402b817f08821ba4592c61f0ba52c8e33c899d80b226741c84b21868a2c5c1f44b1f869a24da58ec34d07c20adc0bf81d695930a845644b1b8b1a16cc35185df02fe096458cc19903a92c5e0a7813f02d92c4658885dc886b10d436f88c2962b13a42424917869a1ba2483c6330dd110d6461830d053a0b7c0cc84351156115c38886730bc910d6461830d053a0b7c0d5819912e21ff441787d5122e0554069897f069625cc3868011069a0dc41b788c10e2e1ba402b81f9117e187c3198435120e22ec2f585ca922f1ff441787110ce6245c2ef8b138b2a22f2588c6c90a812c3e22085ca961b0d2c1a1814312312c2e01880590e8a1cca53fc61f0d51262610889128cd319744c446678cce0154334409f813e29fa584c6330d4625341048b0784ce2c1602c87450f052c0e02980510cd50b962a982290286250402b42dd85ca1b5416e4b01818e150257fc24f03f12bf62bc857700ad2bee1ef83d305bd2be6029805506f92bde27886750c461a8257ac3a101a20b82579c89306a6228a578c58d13852bbe1c482c692fb00a44be4ae18d0e0ebc3854a2b802a006429947b1851a0a2c43a44158aaa155c20a84ac8e8b1ef43a24759881212b23a3c015003214d239dc7110e120e7439047398f7a1ec234ec8330ade20bc28188370fc601bc2ae858d15c2151c06e869d0a42109429185dd0bc6150411f893b0106032e02c80cb0e961ed43ac469d88b21144419856f0aba2b842a288370b1a20bc28187e300fe01f403c806f0a42106c24388470d3a1c4c52f85ed08ca206c2d9861f0d8619cc2ef819f0342066c40f86df0e1a0eb44118a2b11e11a762ae88330ade20bc2818ae10a8e15142288aef104e20dc290842d00f201fc20d84870a46211c22c858d0fc601f4037883f0be21a742ef8199016a1d1c0ea817f0b6618dc02187390f7a1d1402c825d0d4e161439d47478fc601bc188881f015a23ca39dc1990b1a1f8c03e807900de07540bf85b30c6e1a7c02187390f7a1d1402c823d06020f3a34ec0a30fc601bc339867900b21d1c3df873b15e2162434c869d129a2bcc05a804295e705fc03e807b00f2283410782e905ee0f3408181d5103e0e1c16d871095e301bc2c28161008618dc13186a895df20cc2b7855d15c215142a3882f0a06211c41b858d00fe01f403d80790e2a2bac2918aef0a42028c20d84870be20c4c1f88103139a0e1c0618a07103d2bbe38a8a5f08ca16cc30f8a41069a0dcc4118aed851a0ada575c71513a52b8641b882f108e163428187e300fe01e4037805b008a1f9c02f8521083610ac2128a99105612142f1854108c20664061893b001e144c207881f0ab62b8436f812915d30eb41734ae7851624aa572c1990bc52b8e13286a8953301fc03c845108ae2a62570cacf12ba103c2ad4adf8c26156a56ec58d14f52a961c38aa495b70a2c17882c895b3003c04b8a4295af030c503457d8afa1c3256ac09d02512b4e059852695a310ac233495d8f8e1f9c4ae4acf80b6011414e829f02512b3633986a0959710ac2934ac9812e0d12563c67510752b1603f80790fce017c245848d086e1182561c2a30db92b060178468957f209c4b48822957b16f436e495980fe01e44ac4abb88ae2ae62788466956f106c2904ab5851a0ae2559c17f13ed2ac641d862108ca2912557c2c50bc92ab6164893b058d1d263a480589557115c2a04a918ce62a4447f49d385d2274a554c59d0d9d2a9e38a89a8954713c42c4460f8afa0e743074a9d801e049c5214a99890a20aa2bec57d0e261c5c307c8431532209a2beca9d00ba011c2be86d5068607e42be8a9d0daa0d1436887010686183c2a786150de2210c54fc61f12371574373460f8aba017c02e805b0092011c022812b001e07e425586150c3e1bc437388428afb2a7402e80470e2215f41a183451236298430786dc923715340938a9f0db915f614e881f05421f9c3e3891b0db61b643888673153a017c02e805b0092011c022857d0de22a8c2bd812b068e07e430881b1154e10f420c85d10b96064c2f5845e954f01f403c80470f8e20dc0cb858d0bbe17740d08451103610640ec84370bdd2a8e3f387c71236017c02e8aa30d212a9606182c895471b6c25489090682156a2bec7e70f8e246c36d855d00920114421857d154612a42ad8341139e2422551c05f00ba1a42550c6330b612a7e02f805d0fce1f1c4838690953b1bd4421834d0aba1baa307c60f03f12a6e30f85cc9533)) (q (ReplayFast.packedGroup 6 0x24ee00f893a91e70084479409f813a027a56cc51515b12a7628a8a9c936b1c644da4b478b3e2d1a5aec67513312bd61878af484d301d4134416580e60592133c07504cd06a601081a889e701dc27941978432065a5acc07d16b1297e3898a5e937300644dc4aa78dbe2a9a4dbc019136d13f603f84fc88c300ac230445d8056117222fc02b08bd112e00c844a807b009401e44ff80fe13fa27cc07f09f113ee03f84fa817f005405f40c1802a0302140c07d050109fe03e827e850b01f4142428780fa0a1a01cc025007105c603d81708077009401d416d80f605b206ac02701a9036601380d881af009c06b40db804e036a223c019088d0a0e03e828282df01ec0b741af805206ba0d8c029036106b601481ac889b0064226444980321122227c019089d2d6e00b8196832b005c0ca4193802e064a58bc07b162d2c6e00a8b1a8eb3131c3ac438180320e02391c58d0b2e1664002818f0e461ef43b44b59842e0a0a5abc16305fe0f2a5aac14b0afe2d4e02a838496a3129c30a4b4f8d7e137c36341c983920e744614b4d894e139a59ccb39117d2d2e01b810c969310e420c4b478ca2185426385ca933b192c3268056922f07cc1a1474582761baa21ac74500b107260e488ab1186245c1898851086a21ec4ce89fb018e2cee22b8b10922f26740e488ab122e22fc38786730cfe266445e4917839222ac21a887b133a2d1c1b988c1122e187c14582f1069a0adc0bf836f105e1f541b880570c66188c45d88bd1676167c30a84c70ba12d1e1f5825904fa2d1c45f4917839222ac4ce8b49117e09f448b83ea969313c44fd86a0968f13c44fd86a6933b267445f871711852d160ae8588968711ac23683f708652d062b3836b0dd52c26120823f058d02be057836b05712676584831310a210d443d828b05d20efc4ce4b3f85160bc41b58b3f0dd52c2658488c2967f04ec15c4b09961210d443d81c911561ff441787d50e2a23042788b3b0e221b4436a845715ee11ac23388bd005a106c58681f50362077412c8a390c3e18cc2e588ba8e83010c3d4874096132c244614b3d8d9216c2584c697086a21ec0e488ab0ffa20bc3ea8715118213c42a28b3b0e221b4436a85ef08ae2bdc233846b117a106c0168b0d05160bc40fa81b1161209640e58a391643187c2e84b0983aa05fc15b82bb069a028c584810916412cee41687fb0ce6115c2f285dd1622165c49d4b39917a2cce31186e896630a2c06382ef05952c9e06182ca839310d443d83bf03920ba418988510516267618e882d0ff62672507c7350e4f1c9c00247998f521e624cfc4010d9d264e1338911808624443c2498793260d0a49bc043085e1cf43cbc7bb0f2d181e1198231058d072621a887b0c0e267c42882ef051617ac0e48937130e057459383ec926f267c4288607086a21ec17780c705160b2449b827d117e09641df8547166524de21a887b0c0e267c42882ef0bd607241f583f1069a05744c38936933f10d443d8607051617ac0e4882f0faa00dc4cf86d10daa0bc4507827104ee2cc402b84410b96173c328817f03f20adc59bc34d06852cc61b8816b07d92c7e1a68b1d81460ae2507c3eb163e077a303c1c91176267c21a887b0c0e214406382fb141e09f445f8b1d04b22cc23cac7bf0f29283e21a887b07d60fc41a6815d130e0a2c15b8a0f0595181e0e4899f1176181c13e88bf163a096421a8b318dc227ec3514b1d8c3e18cc4608b1986e61be2507c17f1631267e0e4870d1185181e01b88bb039210d443d83bf063a20b43fd83eb069a0a2c17882b702fe077c0ea85ed033222fc163858d1646177a0e4c43510f60c743ea8607141e1b544cf83e707c20d1458e828b05e22c6c5978851018e0b242f5827d117e096436883bf105a1fec2a38b311646072454d86a2963b283c4cf827d117e0f9c12c843510f6181c18e88bb163a0a2c1788b2f10a2031c16486e1077e20b43fd8715118218cc59186a2965f00dc0814b1d941e1b544cf83e1068a1f5458dc093028203024cfc43510f6181c50786d50da220bc3ea899f117617ac14582f11636214406382cb0332077458e8987165b05741f44b1b8bd600dc0ef81dd02fe064415d82b701460d34081834302d6092c0fc80570ca22c3a4cfc435141e1b844cf8a0f0daa20bc38b8715117e23045908633122d267e21a8a0f006e1b8436a86d1086a1ff441787d50e2e1c5438088bf118218cc4a68b1b02fe19d40ea88bd133e2c32507c43510f6181c5078b2d117609c4178828b07ce0efc18e882d0ff62cbc428899d818e0b2c164823d13392cd63c7874d8f521d3402c4b338bd60c7441687fb16632c8c3538b1109d211442454b2f90f60a2c2f587fd006e040c05182bb02fe06c40ed4b2d941e09f445f825911861c54460863314261a8a507c43510f6283c2f5828b165a0d345974937851624dc0ef4b2d886a21ec507828b0bd620b441787d507d20574178898703be07740bf819103320adc15d82cb0272031c0648851016e05ac3aa80570f7612bc39e804306d2230438a88c2941f10d443d88bb141e2cb41a6828b165f0bc415b8b1d02fe06640ef82cb006e031c4284b2d917610d443d83e902ba261c4618717165a22fa507c5ed117e283c1a68373120e2302507c43510f617b445f83e902ba2ccc4c3c02d006e214406382fb01c9) (q (ReplayFast.packedGroup 6 0x28c0a080930252102426382b900d2016c1a684ad11fa1bfa628c64f0dfd313e0c082ba93ff193c2e84357851a0d5c4ff4c4d80ee01cc2c44c4b86062fe2624c63f0fd5311e25e8914988b131427c4c43943a14825f5cbeb119930b62b088b897d721cc181887317d630b462040898112044a620c9df06b20a345a088450aca30c41944c2d985a230c2868873133e2faa61ec58d0b69267e1ac89df16821ba42ae856506b2230c5f088d5051a21144098aed178e0ae40c0873d0e82028c3aa87810a6a106c22188b7187a02dc619802f08d2100c4cf4c3d810a021c19586cf047230f25dacbb5016d30fe00080b6987b17e40f54c3b894213e261cc4430ba530de2368828986b110c2974c3395da2f1c0c0890298630a345e382b90e5e02143b08112985f1d6c4f64c2d97d630ae2b089de984f10d461388ee98531bec37c8665123d02c621a88ef17b630842918521085a10944f680ab0e4d029e21a88ef17b6029c6108522814f02c40538c2793da10843934c258b2616443934beb97d62382611cbdb13a2308628285070e4d307e2c3846c9837167c2e64beb97d6306c46641bb816a02b44f6873d0e4a1cdc0cd801d03752ade2ae8ab69837306c4394c1d869e2d5a60dc847108a204c3f0828d06062e845fc8bc711aa26cc454834f13ee0ae40c080ad183630740898328983b0c0c42387e1108a204c5d088d5136622a44fb8181178e2fe41c58c0698371d7c3b0872b0e5e157c2104c19853e1f5a60bc58108cd30562158524982701c403a81be9823043c2aa4c0f88561484364894e981b08d411f81b898170ff43674c098a46149c5e9842d13d9301e21a874911de27b45ed842112421caa5d0c28d03162f5c5d049218a0e2482210c50508421482602c5210b16106c2e84c03869a1bea600c0ad0a491dfe089877f03d52ffe35186a104b62e425fec58f17f7062c2d94bf9851a0d5c5fbc0b505712fae4668beb11c12fd6006800b005112de2fe84b70c052fce3ae876b03d62fc6195808502252fbe2cf86530ba12fb6017846c97d71f8442388c317d314342b782e497cf18d45f2c4ef0d412f8e3a580b697c3062c5764bdf831616da5d8c0b70eaa1d22172c6fb0dee0b942aa4ba5974a15cc2ba8bb097bb23f437c4bdb8ac6157c4894bd986062f1e1468bc697af0aec364851d0b692f560c0818714392f4e28285070e492f4632180430f5d2f3e0cf819b11e12f36051834f05712f2e33286f889a3134427c4bc984ca0f225e3c355178b061c15b49bb8c9e26ec57e86f6978700840cd81b50e562bb41ab873c9783235c27888b0937719942cf86f9044a086c2e886170c3610f427189ba977f140c4aa42fd84ca0bf41e44bbd8c9e172a5ddc5cd0b9e187c32c844311be22dc1328a389773143c21e8418976f0d3415b4bb58eaa1cf25d9cba50af215dc5d8c8fd12be1be25d7c833001a002c3cf4bad851a2e6a5d5c431000a1e6a5d4c28d0d9d2e9e395875e974b1bdc37d837b11f92e8e2cc872497430a3436782bb15da16442c980b5015a0d5439289ed173f157c2168520973b1cac3d04b9b8a062e662c686ce972f0c041818862972b0c0c178885e90130d3c4044b9383e218625c8c4ef12292e3e44988a3171b0e24194447388e611dc3604b8b8f6a28943df4b89910218a443f4b878cd2015c22285d0970b267430a4b7d96fa2e0e46d862911a92e0646d88df16ff19d42fd4b7d91b62ddc46a4b7b8b1a2de631485b096ef163c2d84b6f96de235c31488d096eb1ab4359861496e7143c2d186dc96e310fc242403b80f200ea5b7c6230c66233a5b6c00705452dae12581f7008e002a5b4c80d10fd2d9e42980c710f92d962d1801096c714cc0a4852e96c30d643744b5f8546009c01482dc96b3014c0944a738b1a25ce0d0853d8d9e178c29e82ca902b18543fc86709023185c3f885d0901b062c4a84809851a0bf453942f387120bcc1e4480590f20a7c3de48018b3e143421e87fd895210623fcc615043a18723fac163060e0f423f8c21903251fb6149838905e624a23f5c189129900463ee80108fd31f543f647e78fa21faa3f2c7cd0fd11f7e3ef87e68faf1f843f247bf8fb61efa3dec7d30f791eee3e487ba8f6b1f643da47a98f961ea23d1c7cf0f451e7e3eb879e8f870e5c4b9406d8f8e01b23c8c7c70f211e2e3e2878a804b004c012401b8f82006a0cbc017032d00f61218b588077004c01e4039802600e201ac01300750076038801c806301c4018403380e200d200ec01d006500c600e8030806b007401a406d8f8601b2006c00d00d9002e005806c8023203400847ed8ffa00423f5c7f500211fa63f680108fcf204400847e5902a00423dfc80900211ef63fc80108f771fa400847b5900a00423d4c7eb00211e8e3f880108f3f200400847918fce00423c5c7e50021018e031801080c30184008402b80560042014c0290021009601280108037006c008406580ca0042013c0270021010e3c88042800b1e4400247778f221dda396c7a90e591dee3d487a280b31ed402c472f8f6a1cba395c7bb0e551db63dd876c8eab1eec3aa47378f761cda3bcc7bf0f3d1dae3df877a8ea71efc3b5474b8f7e1d4a3a1c7bd0f151cfe3de877880b31d2c02c40438e86010a39ec73d00851cbe39f8042800b1cbc002472d8e5a0012395c72b0009) (ReplayFast.packedGroup 6 0x14cc3ea8d3b815a28fc3cf855d0aa933f617880c90daa0a2469d82c9070e33f269eca890fbd34ee14482c91a6e34ec3ea87e11a7a34fe36a83870e2219cc00480071a2600442b085810f3e1f7c35087150c3e1f4437f8389066e1e8a69ecd3712421f5269dc7d50aba248269bc009000e1b6c00c80150a6a157469b87df1a7315bc3cf4d379a661b9a68ac6db0032005429a855d0012001c36c80170ba2187c3788d14959b0e1c00480071a26004436a87c10e2231d45664d358192023a699c009000e344c00886d919db006400b8cec9a27344c3f04d2b831a0d7c15b4d139a26001c00487130fbe34bc6954d3183ea185a697c6db1a5b0024003855d0ac21d1c3f44d2b9a261c5c3e8800700121c4c4e587de9a531b6c00c80150012001c2818d278f3e1fa42b7853496db2db438545a98b521b9a692cbd30d9e16b42924d238dce140c2d4c6cf0b52148268fc2bb0b5e149a68ac6e70fbd344e3f086d51a3e344c68a86d51a431a143844d1f8daa1c3268ec70d16db0e741d18b6c9a370e743864d198cb2345e37487de9a1f004c00b8d0e9a2b01b457083b316d9344e1d883b516d934460ae81029a1f09f40ef4d0d8c8e1742685c92b0f75342606382fb0591341e2c885930e4934160268013002e076c0ef82450505340e55387e09a0306840dc4cff8b26240a179c26505e533f638687e099f70434084815102dd33e60d087a899ef055c2ad4cf58c660042679c921031a061405a8cf1885a33be212890299db187c31985d10fb133ae00a801302d203440814ce982ae0eda673c16f0205339633a85dc99c718fc1b286ee99c306345224cdf8ca6194402b4cdd8342165c16580c90e55336e20884dd08c1336622c88f093471be437b85cd0296268a66bc40708c133561a2821b069508de11b817903d1334e13286a69963162c36b8cb10b61334665f8434999f16cc666c6cb056d332e1d68342999312cc2174901830a2402663c3690c7e1ba2662c593051e1b3a661c023122933061ac82b8997f0b2411e82ca88a714242298540997b029414882b8997700dc244490f8b2a243a65cc00d004d32de2fc832a996b14243934be186062f82659c015003214da658c41b0a5d30de03b8071186d32be04880be995b09ec3614cab8b6a234a654c175040607aa653c0b301c132960bb818e953705fc54d4ca3815a1caa650c46f080e112264fc34d15d932762ce872a9937062c52a4c9980ee01d435349658cc62592609cc13031620d264bc42708cd32562cf864f002e00642e84c938046007c2a04c918e660072486c90d13d9323e216863517bd2f261a78bc8991b322464589ed0aca18e43734c8b8ace0d743754c8986b6321e31d86e8990708443744c818886172a63bc6310dd10c1e1838c6d82c60f3a633c5990336177a625c4091883131c224499f98ae14d2201c87308060c0c61588c3119a14344cf8c40980b115c2334beb8c6a18dc39b873c977713bc5d0c38b1229100e439884510260c0c5dd88c308062e8446a440391c221cc5dd88c317b20c0c5f584030e3222a41a789f718963012630c50311853016461817f0cb20a342818c0498972114409858317b60f2c1c588ee880723845dd88731186312c5ec828d17d61c7c201855d0de2237c5df85a7108a236c2cf85030d9e14841fe841b0ba21fc430b867315521cf43a087970f5a10c43228a3a955313bc26086a0880723844398c4b17b20c0c1468aa908062efc46d44038606211c42288130fc20a342cf8c51069a257c15b82b9095e05fc0568bd5186617443678403083611042908c17116d2aa61df88df10e62114409828d0c3e193c46d8c61016602b455485030d9e16742cd87270e561d9439e84ef17e705942c44aa98a362aa45f94c6191b6237c42288130576319c63085230d922f542598b8098c316045ed86a118bb19dc4774c05980a1b3a62dc1e1021e0caa629c59b0d9d2fce2af851b0e7a1b3c2cd872a977721cc18188e117d6316c38c88a9069e2f8446a8c5d10ba31dc38c88a9069e0a3418182b9014627dc0c0817f17b2196428c8847108a204c3f0831d119a15bc62985530aaa14d437f8543091e131c0878143083622dc02b821b1776236c1948bf3071602a44778c610e4d2eee38c88a9108e1f842cf89190d5a2eea5f9c10f063a0ca41c588ef0e962fcc05b85f701021d64034812898bb22a41a7828d10e60c0c15c80a3063a037463b88cd0ade31746294c5b91c221cc63b8c6d11aa320462d4c6d90e6237c5f5871f18da217464188cc98db237c640887318da037463b853518ae15544664c838606211c3f0828d190615bc286834d12be0ae42228c85814614d2641c56f108e1f8462886ff11b6198c3328057017a31ec2a18b5d116d316e181828d03160aec0518c5a990315bc4664c6d8836110c63688b698b728a462d4c7f82fe24c262ecc5d0a6931f611e8233037931ee286856f0a6131e6278886498ef14344664c7580ee2e42639c29f0fcd31c630a86f10aa531be1a782fc98db13c45f64c6b8c8e172a634c5d10fe2186a633c5270a4a157c5ea4c658a2a0a7c36e4c638e7e07aa630c5090b36114c20244ed89da18943504c5f83c20c9a62ec4430a91316e1818be117be289e1a68a2698b3156462bc141012602fa62ac1a112ed314e286856f0e8e14bc29889630aa6)))) (q (q (ReplayFast.packedGroup 6 0x2414583bf05aa1f143e0801500261c5438b87df00220bc42bd87470f461c4436886d31a5a27143df878d03ea2a3451583910186031c3e485430fa613c429d858919ce05745918103058e0c4c67c4a8d800e00243ef804b009e1f542bf8d1500da23ec3cf478d8686185c1a68a8c8e8f00240038c2b13be1fa42ae879f0a1a1d1a2bdc009000e1c543ef828b0f8a004c00b8387073a0f5c1ed82c70f9e06641ac89df19160754194856518621ea228bc56115110b5e3e682d717760bc414583a70ce61f143e0804b009e344c3ea85171a0634742ae857b13a224843e48169165234dc3c6815a9a6f2ca40b487c50f8200540098009000e055409281030f9e0c4c3d481a10bca25dc1c78cd89a3b002400380691a2a1f7c37b8acd0012013c30284ac9a2b00240038c2b0f46345409285549a2b0024003879e9a070b543808d028a2f1f541d382d50096002402780070da6145c38687150e2e1f7c2bf80110ac230ac4e287a30f7e04942ab86110695344e00480071a2614343cf4d138ce6339c5154d038dba162c3674ce78f8a2ca467387c90a861f4c22b85410bba17942cb893a99cf0bc414587c50f8203740638549197e0b2c2a084630342336421a80a50e6600cc071478d818632fc66c854087231f143e08cbf0592016421a878d191a0e42621c4570fa52eee3e686730d921f1428587c78a1223cc2ef42d78f9a2eec0358687049e1a2c3e38c430012013c25682d68f8f1f345dd86870d161f6c5b687d90012001c3e3801097771f34026806d0d0a138c34481f917760b5c621cb6d0fb52c861b9834285af1f6c00480070022140416b87150fbe2c844e242d785aa01340258019009e001c00b82d702520e7438683430da20dcc33685d0977701b434487db0012001c34280110fb21f1c3e68b6d85162552590c009000e1574566c5530f3d1f1e2808019002a002400385030fd21e7c29a856f0aba34f216bc5010012001c2ad879e85ab00240038d1300221b6400c801705aa2b343e582d70fb2173c2e885eb0c3e28ec3e942d78012001c16b87e5053a1f3c68e87d113ee0d3c18082d51a26004436d87c1031a2c8412e87c70d4213c43de8b6d0796345463a87e906ae28ac2a187c896db1f143e0816117211f1e003800905ae1f9414e87cf1a3a1f444fb818d1642061416a8d1300222f9c3e3855d0f8a1f042d7869f1a6e16243ea816118852c86003800905ae1f9414e87cf1a3a1f441a7830105aa344c00887c50f820f4435383c902c22eea566cd1d0fa20b54004800705ae1f9414e87cf1a26004436c8019002e099440486a316421f6216ac673159a1f84004800705ae1f9414e87cf0fa20d3c33986d516da1f24388800700120b5c3f282d105a92db65ab83870e212b365b687e08f8f2b34003800905ae1f9418087e71a061f1a5b6c7c70daa1c545b642d5800e002416b87e50096005400982d4959b1f84003800905ae1f9414e87cf0db61d1c3ea8bf91a8a1f243e386d5009a012c00a8013154e0df437f861f159a19cc38882d105ab0ed416a8ce6959b001c00482d70fca0a743e787c7154e1f441a78d1300221a84351858504ba098c56683ca9a8b1b6c3a387d50012001c16b87e5053a1f3c3e38289060a02cc15c834d069e1bec3f387150fc1350618289c685af002400382d70fce34763f087c70daa1c5468e4d3f84ba2c243534d3b897212ec52d4d2f99fa0f2c09b8133147d33f609e8139147d0b5e69782890012001c1788cfd058e344c00887c105ae069c63a8cfd05e234ce0b0836107950b5e67e8009000e0bc43e38d1300220b5c2ae8d330d52289c1e44d3385e20a2430382d71a6e1f543e28d2f17b61f0447742d785e234dc3ea8d2f051233f416382d70f8a1f042c481611a66181c1e382b702e6309a699c009000e0bc4689801105121b643e287c10032005c35386a91612187c47785d1122618d43ec4d2f99fa002400382f11a260044131835f079134a65ed80b50a45345600480071a26004414487c50f82098c1e08bf7172133f600380090fc21f1c36a83870e1a1c543e8838d0e2219cc1788d1300221b6400c80171a2a1f5469484f119fa1ef43ec85cf0ba217ac30f8a5d0f5134a63f087c70daa0e1c38687150fa21c443398009000e344c0088d270aba34fa67ec7c50f8223bc21a8cfc9a4f1a9c1e285889a2b1f843e386d5070e1c341448d150fb2163469486ce99fb002400382d71a26004414487c50f8233f461286370c6a1b3c4f68c21016a061415d4cfd85ae0a243e08c250d9e16cc675c1851841238e19a81f68f8f002400387c70fbd038606380e08f8f34cc69786e685af00240038cfd0fca0a743e782d70fbe34bc4ef42d78012001c16b8cfd0fca0a743e782890db6006400a87c70fa20d3c15c80ad1a4d1f1e004800719fa340c3f242d78f8e012c026804f000e002467e87e5053a0ba418087e7060a1f2467588e306061f2c36a86db002a004c00b8d3b02060b5c16a81d504e201b43cf87e10ab6138c3884d3b9a82002400383050f92344c00886db003200540ae8d3b0fd214d42a1855d15461f4a69dc7c7009601340278007001233f43f2829d05d20c043f383050f9233ac47186db1a75350e0d5839f05b935063e3804b009a013c003800919fa1f9414e82e906021f9c18287c919d6238c36d8019002a) (ReplayFast.packedGroup 6 0x179c6214b198012001c30f86590fbe1b9c37483590bf60da41b583ff16312f0e00480070f9a096c3ee8019002e17442e78c470c3e19642f387db0fbe1f4c2ca86e70dd20d642ee85df0bf60da41b58455163312d46a747cd84b61f7416b8019002e19cc3e685d10b9e1acc3f086df1a311f3633982d70da21f84258c7171a31096e00480070032005c12d86751ac1096e16b87e10746002400384b70f520c0c68782d50f8a359458c8bd9051a096c2c5859f0bba177c36787db0332100416f82e7061e030c3dd84b10f9a2a9c3ef44b18d4617ec0db84b101c6021c5e1425b9632002400384b70f52319c68782d50032005c2e8861f0d46096c5b087df192a1f6c36e85951ae12c663f08009000e12dc3d4830318ce0b5c1d18d0f05aa1e8c58c86a304c2096c6b686dd1ae216543df8c951abe1f7a6b8c5010f8a1f042ee86cf052233626b6cc6705ae0b543e08009000e162c2cf85dd0bbe1f6c0cc81b70bfa17ec16f82e7046e0ffc18780c30efa1cac3dd80a501c52c6600480070c3e1f343ef8715163135960048007096e1ea41818019002e1a84353861f0f9a17443ef858b0e2a177c37c81b5069a0dcc57687ce9a1f0b5c681c6df0fc112de16b80190012001c00b84b70fce0c3468780111a0617ac3e98b5d1ac31efc2cf8c950ba21f7c30f8d5f920e1b9a687c2d7061a17a46874d1987461c2a681c0190026005c2e985cf03be187c2cf82590ed71f6c33a86a2896f0c0400480071a320d341b1835f06c20d3c3ef8c950fb616543b580110cea12dc2ef476b8cb2340a25bc009000e1f6c2ca87a30f8a1f046af876b02f212dc48a476b83660b5c160876b0ee31dc40d44d5f85ae0b54026822d03f2332c3f0476b8f8a1dac4898237096d346600480070366169c16b82c10f82006400b8d190c3e17442e98d030b16167c2f580110fb61f4c31386750bba177c22a817b1a9206a43b887530e4e063c14882b69a9308f46a44d4f8f8a27b439f879d046e352e249860282f705ec0b982b69a9308c41e44d198012001c0d982d705821f1400980171a32004437487df192a1f6c33a85950d421a8c2fd85fd0bbe096412e826302f206640d481d50ee612c4188877d0e7a1eec1ab823693ff167c4ff4d198012001c68c8d029a8f0a5c686c5070d9d33b621589c30d921492623c019002e3432515c5610dd51f3600480070c4618cc67687bf0b3e1f6216bc2d70fc10f0e27886a685af001c0048d5f0f46311c3e482d705aa0134025801500260f0c6a483870f9a1fa45158d47020928ae1e1800700121f343f48cb305ae35241c3804d0096352c1c286f50e1a1b4c51547cd9abe0f0c6a78d6505ae1f443e682eb078635246a7828b1ac135263e68c470f920a2c16b87d105d6012c00a80130592030c6a481049a9f1f3462387c905160b5c3e882eb002a004c1c68607197e0f3c0618d4e978b0d7c5e243c38f9a0b5c3e882eb05160f0c6b3c38d034e0b1a1e1c2d70fa21f34175828b07861f545fb8d67058e35ac0d28d6c9adf0ebc1a14d6d8f8a1f046034d6b86be0adc6b4c2090791359e1e182d70fa21f34175828b0faa357c6b28d6181920b143e287c10a7e23bc6b08a5b0f82178c2cc83fd0e4d359616b87d10f9a0bac1458bf70a061f143e082cb0a8223bc3ae8115160a358452d83f711e535863e2858317b60d7c50682b6960b02b404743c38f9a0b5c3e882eb188e1f2414585430fa635841c68d670786142c0648aaa87871f143e088ef0a321f143e0874b07862c146b243c382c20f0c05b82b89acb1d2c28c8009000e2a8c05b8d6505712a8e01f836105720f4409d8aa304d1359e16b81b3062a001c0048d5f0f4635841c38c470f920b54026804b002a004c6b380c30206351e0b7814f068a351c1c24d678f9a0b5c3e882eb152b0a2c54a4d618f9a0b5c3e882eb1a6635826a4c15d02de054c0a78d489ac30b5c3e885190012001c6b08d6586c6358e6a387de9ac31f3414582d70fa20bac16480c9188e1f143e082b91ac20f226afc7cd188e0a2c16b87d105d61f143e08389069e357c1e5816105720b241e480831ac3181c5d84d5f85ae1f443e682eb069e2bb41c4897702e60a2c5fb87c50f820f241048607180d357633f87209a930b5c3e887cd05d60b540048007079627cc1a68d4894370bac50d4d5b83ea0d2a6acc73d1aaf1db40c74d558ac2272a6a9c24b0c2d35460fa83af06952fde1b08bf69a9f057408249f385d60e244f94d4d834a309a6a5c7cd05160b5c3e882eb05aa002400380c301b605541648159071235261a287a29a8b0a2c5cd4c47800e002462387df1a9235143ea4d498012001c6a3ccf90f3d311e3e682d70fa2058c14582eb06c602bc15b8b57141a0e3448381630f8a1f043778c470b11241e0048007120d35163e680c705ae1f440b182eb194d34f631986ee85af0b5c3f04d378f261ccc00e80b3085d241e483879e9a3b03742a44d1586d2321a689c4290976119a681c019002e17a42e94cf980320054673c56f1863143429a45ad8b5a1b3a4d3c719134d2eee31e8a8d8ad21b9a483c009000e1584696850d0fd11e361ac8a248e8f0fe4249439186b2241a16bc2d70f9a00540098007002e0a2c1c8870f070e0e941d380db05e206c416382c90342031c3e587c9062607541ec81028af71b4c3844391800e)) (q (ReplayFast.packedGroup 6 0xd8c37743cd885a109448042d78ade1434152c6ff163e14d212dc45903131254202406d8b1a057c0368183031101b64a687eb00d906265e788ef037208344894183833e30342ef415f831201b60c18902809f140c292818b0026109415d82bf0d960a4467e85b30e56084c39e4015800e00a4013828905160a343f287a30dbe2ba2009c185051e0aea004c30d05b9001e00982a504b61f6416b8009000e013c3e8806d03660c443dd83cd0faa02cc21080150576001c00482d7002601b402787d106221eec1e687d504b61f6415281b30166108400a8bf70b1a06140af8c0f0b61057e12d87d90f8a10b421589130e6a00cc3a740158166096c3ec87c50d9a1494216842b084a005439989ed0066057c073442186be063415f43cd8012001c3cf8009000e013c3e8850d19f21f7c69689ca85b713a45a2406d80da001c00487e90f52013c3e882a504b61f643e2879f19f21f7c16d80dd031629f41b1863d0c7e0afc15b8b4105222ed216dc31b002501b612d87d90012001c3d4804f0fa216341528bfb031601b461e894f098210945e28015134d01b612d87d9031629f461e82bf0576084c1b0806c85ab00bc518406d84b61f643e284c1084a00544f6404f84b61f64004800700260b5c2c6830d0f522fec3f082d707461b7c12d87d90012001c553870d0fbe1c5c67a401385ae340c12d87d905aa004c16b87e10746163416f804d8332284c2ef404b835a094c6a9401987da0fa435c871a802f107c2c885b4802b1f04148828f0e49004e687801300da1f4a009c7d10012001c16d80151a0a1ea468789070faa1f84281804b0012001c008826504b61f6400c8013009e121c27486a919a6187c31086730f7e13ec16b804d00d6136c3888619075a07da00acd0f002a1f3c3e8800700120d3c146825b0fb2241c3ea82a505ae0b5403687bd079a005c17082df10120ae43e580b3035610843e440178f9e1f441a782db04b61f641528013002e0e1c5f087cb03be09641e443cd85b6241c3ea8019002613d424384510a062682036c2db120e1f543e882a504b61f640098017085624343e581db03be09642c689c3129e06140c68c0f01660ad43e483cd1abd005668789070faa140c00a87d308ae268200ac9070faa140c68782db002a012e22889a0802b0b5c00c80150026121c24484f50a8e012c08180d100da1f8434383a90e21268612d87d905ae0b542a08981018626823eec45113011086068806c85b70a9412d87d9120e1f543e887c105b61f745ec87cb0bda1f4c215858d0b62253c1088185181e02b405980b5196612f4261842108da1c94399803099671f143e0891313da1cd439280311461303e3e287c10a4a149c3668bd309862fdc4f64bd984b61f643e287c10316243453e8c3d085a10944d38291051e1c943958bc5057e0d7c1b0873c978b096c3ec8425085a062c3e287c1016634dc0dd820d037d269e12d87d903161f143e082bb178a02cc0dd490d84b61f640c587c50f8210ac4a78c0f17be1b2436585930b22130c2928bf7178a243216dc25b0d2e17c434b82a5120e1f5412d82d705aa17bc5ec89a705b6340c16f42db84b61f642c682d703320b6c2ef86730e221f825ecc6970fa20b5c02680150026005c1c38bd903aa0b643f083ad0f9e0a341a789c707961f240ae8b2e9887097463a4b158d9a2742572c58d0bbd241e00480070fa2358c48389ca87cf0d8c5ab40ef8e261c32025c2d705aa012c077816f02a60b82152cd170012001c15287e905d20c143e483030f96096c3ec8013002e16346b083e703aa06642f18ae50a86310a572c25b0fb2002400382a50fd20ba418187cb0b1a004c00b83050f9235841f381d50332178c2288019002a0434659815d0aba115c2c48b150f790f9e00a801304fa0f9c572810c9ac30b5c3f089a98dbe26a2572c25b0fb2163400980170a861f4c2f7845715ca076a6afc2d705aa0b840618aab8a062aaa6a7c56114b534463408614854b345c68882a4934f0b5c16a8d0305c10a96174800700120c0c3e5825b0fb21f143e08d5f1a9e1b2c3668291051e0a94153894d0b6a148c26184250ac2158c39587df0e7a269c31b80109abf0b5c1d187e09a2300240038d110fbe0dcc3e7828d1a9f096c5cd87d89a230d3451543cd85ae0054009838705b234441e64d198a06150268bc3010fa132562cb85990e55311e344871097b3091c1414b198e221ab43864a37875a1c423edc2e70f9b0c3c06a425184a206b23b5c253035912de0aa80d484b7002400384b70f520c0c16b82d50032004c00b825b0fa228dc00882650ed6187c2e885d30b161b442cf85f50fb619d435385dd0bbe13a42288199090a1f3416f82e701ea0c6a3b5c009000e12dc3d4825b0fa228dc00882650ed61a8c33a87bf192a345a3b5c25b0fa2002400384b70f5228dc008826506c61f7c64a876a946f096c3e88009000e006400b8b190ba2187c32c8a369633002400384b70f520c0c2c5825b0fa20b5c3e287c10fc22c641c383ad0f9e0d3c4fb828d06520c9c1e481810d9e0234117850911e12f0e14886ce96331b5c004800717861c4c58c83630fbd2f0e368870c9633002400387130fbe34b43754a3791ee1f7a3e6c2d7070e1f841d687cf069e28dc4fb425b8032005c12d87dd0f9a2f0c2c5859f0bba177c3ed8b190ba6) (q (ReplayFast.packedGroup 6 0x1e452f8715107e209c185816319720f442ef82650332279a16bc05b00ba017c5d7817710861a5434e86d70a6a20dc2978a530b461e4405c8817060a024c36c85590c12184c16b86ff051a0d3441183730696209c4fcc38716ad27862b788328d2b012402f859f0b4212b436b805d00b61a542ae8d7e8d2b168402f846102ee210c2cf89e10d2a20fc41d807f00f22d7441584870836110c4f8ca5b105d1a5603f807d00ba017c32c86c10d8e1c4c34a49e182ee210c2c5807f00fa16e44f0883f0bce20ac22b85dd0ce6211c38986c293c3162c2cf883b0cea17744f0881b0bd627c24f0c58b0b3e20ec33a85df0bba16843c880810fc601bc633819f19b105de0bb88330aba017c02489f9106e167c2d08791153a27824fcc1770aba211c4fc86e6949b049c1a449f982ee15743718633107e2a4c3078717157d05de02486d702ee2934417852f13f2362c41b841b0b1616d42d88633107e2b140c58a9693f31b5c4fc852e949b293428c86d700ba016c02f8baf16361552526ca4d102e05dc36b8531105e15844ea4a4d80f605dc36b8531105e158403c81050186140c2a08d7b14b505de36b805d00b6017c02481770b3e16842568d7e940701ec03c82e90206033c50049f98b3e20ec2c584431056115c5ae85dd107e19cc6ca4177808e20dc52685a30f22020450182e916b627e46cd882f1776331c6d080b302ed06ee31e86e682ef331c6d080b50a061f8c0378177085610941e68d9d0376206a0bbc0b50b161f8c03785b10b6a18cc0bb4da18a061f8c0378013147e14942b5856919dd366e02f805d00b6011c5268b5b13f2168c3c886d71b35367e3928b4113d927e641b858b00fe01f403c80490836362c2d885b508ee187c319818b107e206c4fc86c09b3b162c03f807d00f21f3c2d9894f107e187c41585ed090e29643604a03906e168c3c880810bee1b6436b86d10b1601740238b5b1b3a18cc31e863f107e280c40d81ad060620340c585b50306106c3a28d9f07ee10942f1882f034214d440f809105c5367e037873d0fc6367c0cd872a8e8b0dac3a282be9b3f1f8c037873d13da1cac39f828f03da05f2501c58b140536762d1879101021b5c2c587e300fa01e4037805d00b6017c37385b30b6229f40c68185083612fc40d81d50332178c1fb872513da15ac4178d9b975e366629a80930aa9293641b858b107611945264d978db21b4418682e09b2b01fc03e80491b1616ec2df86c09b2715844e24d91881a11326c7c1270ab12a4e03f807d0c3e18a45494d8d8cfe20ea6c5c40d0891277603e807b13b9135620684d49b130fc41ce8382950b0a2c1468a85103d361e082809b8a62026c06d4d8586c60ae26c1c29d16e61b742888790989f0a3c6274d81821a042c04880da9aff154c5d74241848233626bec48b19ae12326bdc41b153110ee328843b0c2a139420c4d7984fa1afa6bbc6210bf531064758c408f731cc43dc4d7585421f926b9c3af03ea1a2c6b8c7111adb1b4430b47af8dce1bac31c835d13d9190636a83450696052c10d805682ef0844156804313da1b3c3d785ab02ee19042cd87249acb145428987e49ac7135c0a580569ac31bec37b837712f528d631e8a349abf207c005800d0fc9354e3758583079535166a382950e5534e602187af0c8134de40b800d00161eea696c28b05d60b1a68bc6db0da60b7c171815901a9336e2468cdb0911343e23b89b89a0b187c37b4d0387960f441198cf984c624524cfc05d00b6017c5d7841b12c603744cf4cf38a1a2eba66fc5110a1e1e4265cc61f0d361bfc1a683d0981b0ba40d98463181a205c1888d45103d001e0038cb892cb001c4b24cb3800e337a5eec00717b92ece0038bb29347001c4d142e5800e0b92614c00718512e960038ba4935f001c4d74bf5800e2fd25f4c00717d12e1e0038b869377001c4dd4063800e018a5c2c007170901860038060804f001c0134065800e0192014c007005100ae003802a95fb001c57e4669800e19a2586c00716192676003899c9383001c4e0497b800e25ea32fc0070cbd26ce00389b292bf001c4af49b5800e26d248fc007123d250e00389429293001c4a44057800e015a48cc007123123f600388fc923b001c48e4c0f8a0629aa606c7e300de2f660598163002610840738c23178b1cd401945ad8ac2210c2af85630a06274c22b852507ee2f144e985030a4a157c2b1806f05220aec15c820f00861e6c2d68430978b300c3f1806f05720afc14783cd17552d7e36d855a968b23dc4134b1f829605141a34acd99e628fa3eac6cf0dce2d041fd85650ac224da26ac4d508911e7e3ea879f0f6928c630f88e294272d743df47d5800e34e43ea866300ca193c25686db15991e7e00386db1a721f5430f80650f221e7c2aa8553099612b447e8141134f240429a49a1920214ba486cbe713d9240620d88e38b1a16c23f0c543017d1f5669c87d48fb3150c08247d5800e018c37f88e30faa1bdc3f087e70fb2004436d86d900ca240429a841b121a186c3df8a170f6a110c5ae87bc921b131c25548e38436238a483c22105051f5600380610faa1bfa480c34d0512028c18082b88fc3001c1e983df06e62d7a3eccd39147a1f5a3eac6db0aaa0cdc3e9c14302511f460fe822a8f9f18cc4a647cb843207da3e4c14702d91f161788a808f83) (ReplayFast.packedGroup 6 0x1a740bb8047008a012437b86fb0cd6360c1be4095908e1b7c05180a7102e01144178da5018203b404a82e3147e06642d6898097bf028c02e807d00f2207c14582bb02fe36d2542c05f00ba016c2d3869d014e205c03d8b2f175e2f7c06d851515092f7e42389d308ca20fc2d3869d0dbe2734384870d104e19cc1c38d0517ce1a8c6998da0941f169c34e86f70df6187c1a68a0f10362a4e42389d30316333a507c8470b4e1a7437d834d08ca1bdc30f8463014e205c03e8079141e20bc4e985ef0b1a25342d8817f0836077c188881f19be297e1458daa941f119441f85a70d3a1bdc30f842b09e211b42c9c42b014e1f8c4e18bdf19da164c2c88031015a283a232c84714be20ec2c785a70d3a1bdc30f84650b65104620884849443211c3198a93107d280602e805b00be1584679882e814f163442380a7107e28044218a211bb21c5c2d98629107619fc413884306c61f1440f86df1b961c426ecc843108e2a4c2d94a219402210c053883f108e01bc182818b031a2d04510863d1526244c38b8785104e058c1b18dd787960f4411982689443288441f4acb8cfe1c5c1ce870a94432d843748823069a0d8c413871713b92806053883f0b4e28024cfca7d1035029e2c6899f108618cc2d887cf0d2e1f8c0378a2114fa063439083bf16822b2c0538aa909de375633c8b070d5128864cf88430b1a18cc2d887cf198e06146ea87c10aca029c20f8a209bab267c4218b410c6629f4663858d0b62211c4138acb014e12fc4ef86ef1b3f208c1a689dc814f267c42183051682331c2c686330b6201bc021879b1b3e029c2ee8dd387ee10ba6cfc99f10862d040378cc713da1f8c65cc67908692b2e319858d00de28d42788a3912261a843c2867904cd28863f1806f05fe0d8c65e8d9e933f211c4cf830b15d6209a4cfc8470b4e1a74565899f0c3e1bdc38a882702c632e24cfca210b1a16c42d3869d19be267a565ca210a3216343f1806f15ca17745f38acb0b621a8435183f709e208c46e8c42f1aff10d43c94acb8b1a177457288470b4e1a743f1806f0c3e1bfc37b834d0e2a32f40bd88271a923362510c82f144219cc053861f1595029e57286a30462029a565c5a70d3a294405982d70b5e0afa510c82f0b1a1f8c03780b3002635fc41589c308562b2c31a8637144135fe6bf858d01ba01fc03c8dd30b62106c6e84dd38b4e03740bb807f00f2187c310883b0c2a0e046e84d7f8b4e1a7420840a78166004c3f1806f129a0634053441180ba016c02f84610822103c6bf4dd18a8e121259ecb3d0a4136ee6dd89629b6f164c6db4dcf8c421a8250aca15035137361d189bc9b970e1c1d68c1d104537260c6820b056d371e03e807b061a0e5c1f44dc5851601f403d80790f8a0aec1a680a307d22a9408147998f321e1a6e1c4c3097a162200ec9130e6a0072653c1630616329a6e0c63713d936fe28a85130f2136f65ad81de9b7701740238791024e07da6dcc6490ded36de0b985b29b6b06c40ea4137826e0f2a488c91104d136ce1b18db185160ae26d7c62311ed36b609389629b57321415c499183ee26426d4cac901a9369e1b3856b0dd5109e2b484270a41369603d8079008a368e086810b012203026d0c7e300de33e612e8cf89b3b18ec13186a2950f0e1c5434d9b835a0b726cac07b00f22a6451f85410146030c0824d8b8b9617440e685f49af710ac52d4d138a261b72643c365190d2a1e1e483ad150d24be28a892e97771b9c4d2c41b13492afe1a986e8948f12a42a949c785160b1a4c8c6930c2d1a562ca85fc8c132d7441542d7860a271c059899082ef1a5441b82d7105e162c3f1806f0a0605dc415894f138610ac22b821114b614942ee85e31a2604ec11f891482ef017c3628695106e0b5c0248d9102ee210c34e86d700fe01e402e805b090e1824523883f1562168c3c88baf150b025c2aa4a478d2a20dc0bb884314031a7450086f70c3e19245234a018e26211a362c41308c118260bb88430c120ba45008847139a1b12304c609150a05dc42186950d3a187c37f834d106e0b5c41785030db21b442c587e300de2afc2da8aed0f8a0afc21684251046331440f80b5015a1cac1b982e70e7a209c1c38ac5841a0f2255fc695106e0b5c41785030b161f8c03784650b5e08440c285f714b6149426180b5015a2a5e39e89ed0e561e7412d4a858d2a20dc16b882f0db21b442c587e300de16c44a684650b461e440408a8505ce207c56683cd0516147c09e82b8950b1a5441b84650b461e44040838705ae20bc34a88370fc601bc56683cd0a3e04f469782b9150a209a304c58b0d2a20dc16b882f02ee210c34e86d90da21f8c037805d0332177c0d681b10bda071441f82e1108e2ac41c383a30b46209c3c88d2f010218244f3c94d079a16c2304c61f0d361bfc1a683c885af1a5441b817710861a7436c86d70da2162c03f807900920b5c20d840d1b16182429880a30f22024405c8817060a16c42da861f03161bfc40d834d05720a341458823103e279c2458847075a294e17381c505c1279e34a883705ae162c20d85b50316206c0238b5b0092362c03e807908a211bc4c0819903b1182634a82d7083620dc2c5860908ca16d2304c84702ee210c34a869d106e0b5c20d858b0b62187c37f834d0dee16d40bf80491b16150c40b847700fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1f403d87c505160d3415d8609108625441b18823104e0e741f44609812a20dc628855d106615bc2c4860901be205a3c8c69d012a20dc2f4817714de174234ec095106e187c32c859d8136210a0dfc00f02510676423809b1086275440b81bf107e296c20d8519012a20dc0ce88270f22182434e859c8f23026c4218095106e206c13286a30f22193c56347918ce6025441b81770ba21fc430b8ac6837f296c20d85030a32025441b81770cb2172c2f385451b290076037826515c628e40df8d3b0039167652d841b13aa205c28c8095106e182432786591076167441f4609812a20dc0bb85cb0ba217ac0e685451b4916762ce8a5b0836140c28c807f00f236546728a570a89167604a88370bd618220ceca5b13aa205c2818921012a20dc3f1807d00f601bc38a82cd10460a3436783fd0f220d344ab83f307de20ec189830f070e167440d881f12ee1c9c0ce88ee8f230a3420d8095106e05dc15b817f0ba21a763278a8e859b1c541b989dc8137026c4ec882e84830e0c1f440a7851a255204dc05d00b6011402f809b12362ebc05380bf16c236b441140a78136025441b805f00ba016c48d8baf0a1a14d422185490a61026e0538241059a026c3c880b9140605fc03d80790206033c40f88f71b8a209a04dc2cd013602e43c8409b814e090404d45ad88ae305a04dc0a7012a20dc03e807b00f204340ef85430bd220ac04d883f08ae13c4233891b145103860b180e0859b025441b843d0a1e246c29a80a30a5e003c053805d00b6011402f80bf0a8603f4415845f08ae0b342f4883f16ba20ec4008bae859b029c04a883702ee01f403c85cf03ba05fc0cc85e30d961ba45b088f705760d3441189e5104d09061898b44814f206c3f1806f014e207c0d082f90482178c37486e70d96166416685650ace164e66e873c8483029c40f82f903420902166c20f041606e2120c451012a20dc3f1807f00f201bc22b882b088612142a18817018e0b2c16686cb052a0a5c12085de814f164c04d80a68b271b7c42340a782ee1b7414e85ac813728043734095908e029c40f86df012a026c389883f02ee017402d805f15622ebc21086dd12ba2b3c2548b5e8843016c02e805f1b7e2eba075c58d159a16ca053c847012a026c38a88270b260e2441183870842206c17b82c101d6029c40b807b00f2016c145818b0f8a0aec1a680a302062b2406d45938842206c423809501361c5441382f701d6029c40b807b00f20a2c0c585928843211c04a809b0e2a209c17b898f0332271c423809501361c54413838d131e066417b80eb0e2620fc2d3869d014e205c3f1807b00f201bc14582cb0186040c051842105720d341b083c1172229fc37f498f81d6169c03e8079008e2d6c0ea45938592030c498810281d7211c04a809b0e2a209c053881700fa01ec03c82e901d6208c4c7881f05260e2416382c90332030c4cf881b13ee0d3c4f9817f057205840ec80a3020a269c4d085931055269e04a884701361c4c05388170b4e20bc2a185ee933f06cc18a498f814e205c1888809103503ae1748847012a026c38a88270e2620fc05388170fc601bc02e805b00be263c40f86df06220a741d6881b031609940dc819905ce030c07580f5175e31ec4178c8f0a06013c2a080ad0b1a060c0cd8cd8931f267c4c7882e8b270254423809b0e2620fc053806f085613c4236859317d600c24c7c28b108e025404d8715104e0ba45fb82c1062a06cc389883f014e01bc5428bdf0c6a18dc4898735006226844c7882a9343211c04a809b0e2a3034413499f908e025404d871505820c540d9828b05d2209c389883f0b4e1a7405388170fc601bc4cf834d0f8a2c744d38543105613c469f89a10b5e2c2c23649a780f601e402d8d86933f026c2d3869d0dfe187c4cf89a18136169c34e80a7102e03f466f89a6933f011c04a884701361c4c02485a70d3a1bfc33580a7102e05dc4cf87030e0a337c29785310dba02e419d879f081218724cfc5a701361a7437f899f0db614345308344933f026c2d3861f0d3a268204dc095014e205c421809b0d2e18cc39089d30626267a4e9c09501361a5c39088430c66211c03e807b13a60e745954a0f8a8612124e9c09b108618cc2d6cb61104511962a185308137210c41f84650136211c04a8717104e0c041b185ad0316206c2f6882b0b5e18f431f80a700de1bac5a0874112261e1c39a8dd70062307a2d6c63d0c7e029c0378745056e0afc375872f052215843ab80b688cb026c423807f00fa187c3148d8d0d81026e3748847012a1c5c1b18826812b02544218a21168a211c4e98843014e205c23283130136206a232c07d00f6011c0228d8907e5026e5108847101a367c3744095941e20ac04a881b0b4e1a7437b86fb0c3e0d34549409580b6169c34e80a7102e01ec03c809506260c4440f828b0b5a1194417854301361f62232c84713a6119441f828b104e169c34e87e300de2fdc60186fd069a1f1415c818d030a2f7c31a85ab13da2f4c3674c0385162fdc30f8a8517bf1f8c03780ad17be2cf42168425079a1f142d9835f19fd2f7e05687e300de157c28f85b70b6206340c2859112052a165fb87e300de004c21082bb1812157c69289ec8b5b211c4e985a70d3a028c60182b8812b211c4e984650b4e1a745428bdf012a211c4e686df0b4e) (ReplayFast.packedGroup 6 0x11c02e882f0886012202ec095106e06dc415801d008a179c41f85eb103609943078177008e017423b804880bb140c28c8095106e06dc415801d108e1b7c02285e7107e17ac40d807b00f2369402e80a3020a030c16985410e222a64339841b19a61604290405d8a0606dc415807f00f2149451f841b0aba1042024c1930ba10076022830100fa00740228177009220bc4fb8cdf1046211c14e805b8dbe1b72024c01d00920a240bb805d00b6017c0374049848201244218095106e05dc166883f0d3a172c20d859d0aba296a166c07d056e1a5c1668049108601141a6801d077e1b7c38f8a210df6187c2c942cd803a01141a78823053a05dc21086dc8483017c02e805b003a025441b81b7105605dc2e7843912ba01be0378bae833b158c291407d82ee025441b817f0b9e017c02e805b036e20ac5d7801d08722574037c8470dbe36fc36e401d8092210c0228095106e05dc40f82eb05160b344178bf704820374281819d0836149452d855d0abe16742e6861f0d3a20fc00e82b50b0601146d083d0803b0114175828b17ee1f8c03e807900de0adc1af801d17b6206c0ec81991a5a0e34477459d812a20dc0bf85c914a20ada0cec81f008a0bac166882f05162fdc04a883702ee1f8c03785cf0b9605fc30f869d056e067441f835f0abe2f6c2c18da111de0e341e742cd808a207c175828b0092210c0db882b012a20dc0bb844313c2173c0bf8cdf190a0aea120c045077e0c5c40b881f05d60a2c04a883702ee01f403c80b314ee05fc2e781df083627c440d409b808a207c175882f077e206c18a89f11b4a299a024c09b0c3e0b3441785611396011641381b71056025441b8177008e0124022881b0bd60904417844312b2150c16685cf102e1a742ce817f060a19b44f08cdf108e14d438a80a313350906022881b104e090442189cd15d6211a4e6c827012a20dc0db882b008a206c2f582411086017c02e805b02ee01f403c89d30aba2ebc4e689dd02fe077c2e685cf0626167420d8759102e02cc29285010aa5277640f828b056e0d3437d8715108d273612089cd1085274e120884313a6207c4e6c30d139a211a4e9c095106e06dc41585eb02ee01f403c89d302fe077c2e7831308362b4c40b49d3851606dc415807d00f620ec15d82b7102e028c1a68313165e2a941f44241812a20dc0db882b0bd601f403d80790136158430f824113a6207c14589dd102e0c4c0ef81dd02fe066415d80a3164e2cba4eec095106e02cc53b852702fe106c2e949d393be208c4f18dc6848315844ef882313c62792022c0450482210c04d861f059a20bc2b081b3012a20dc53785d30836296a41dcb1514ed0b360db882b012a20dc0bb8c808483011418181b3104e06dc4158095106e05dc120882308061c54166844313c2173c37d817f193d0b3618181b308060b342ce883b0c3e1c5404a883702ee20bc2c986fb069a2bb40bf85cf08360a3415c80ad17f21f8c0378a5b0a06157c367859b1865164e2ae819c859b025441b81770b96274c4ad4241904e0b344234045908e01140db882b060606cc41387e300fa01ec03c806f13ba207c18c81a105160b2c16380c3070e09044218715059a0fbc411834d178e0e3c3e282b90302028c3ec882f016a301a120c095106e06dc41585e7107e0c0c413804513ba207c14581a1058e1f8c037809b0c76090431c8b2318ce29d45a0859293bb025441b81b71056179c41f805d00b60c0c0d9806f07461b7c1878817154e210c04d863b1682090431c88230e7a0a744ee83df035a36a417349dd86061f8c4ee870b069a19cc65e8c670e5628062cb84590bb9090614681b71056025441b835913be30ac15c855d140220bc05180af888614d2022c1b3104e01f403d805d008e01140d68847015e207c4e68240815f209c4238095106e06dc41585e7107e0c0c3f1807d00f601e40378047008a068414582cb058e030c1c383e907e20d3438a82b9056e210c1c180a30106061c0c0809b063a040c31c8b23102e29d40578597120527c63f1806f0a4a149c366855f0ac62f5415d49d3812a20dc0db882b0886106c022804913e215fa4c7c29312a9183e30f859d158e1a8a304c36308d30bac54041b7908e280c22b81b70c1e29fc2f141b794c2210c4c78827012a20dc4e9807d0d3a01fc50186c10bd2206c18486090836115c23481a1036e207c36f8a870e2129fe4e9869d0c12118c0bb805d00b6017c0248595107623ac30b8baf1b76111a501ca9113a5183e2ae8a611086263c41389d30d3a01fc03e89691046183c5014a6193a61a74304841b108e27c451e4a57834234b2514ccc308cd288638f86f893a7274c41f498f9442210c4238609083627c44c7895a93e315744f089f0944301fc03e809b0c3e211c4e9883f0e2e280e54886c293a718244e3c41b1575029605282ba934f1d642a949a18c5e24524cfc7f1068518263048095106e05dc2e5898f8d3a167441f8b5d10751e463f886168c13025441b81770f2220fc3048b5d107617442cec095106e187c327859c8c131e4423185f503860734304884705e2207c180882700fa01ec023804515d609061d188330481182622b8791107e13c404a883708c617d42358b5d107607340e185c502fe211c304881f1066208c4fb8951104e273442148338dbe0a741d682de8c13)) (q (ReplayFast.packedGroup 6 0x38744ca88949c77055c4b14e3984ca228271bcb6f11a6236431088dc9c6b235446d8a1711bd38ce0828e318f622e5c15c8e2f016621ec49488669c5f2124494884a9c5b22346a0884c9c57095412686169c5321cc18188731252221a713c1570aad38960a081289c47100c44b4e2193fa22da70fc28d132938764ca888b16ba224a4a9c9531165386e28188be9c331b3c6f98b129c2f237446c8871110a385633a8e138b2a29d2642c6df07463212708c95f0dfd383e281888c9c1b158445d4e0b9bfa38262da8b7b031621b2703c3d707aa1b0a636c8a318da215a5becb7d11c1381670288e094f721cc53d88d49c0b21cc46a8b8317f5380e4698add10e138062f28457116137fe22b88b29bfb16342ca88ce9bf723846fccd4f118537de5be8ddc97fb235c4378bfd11a137d637f86f706e61c7a6f9c5610a4137ae6f58ddc9be31b8436e4deb9bd637b26f7c58f0b6937b645d88bd142e22fa6f5cb6f13b137a62ab83330dfd379e46e88b516ba23626f2c8a511362d744514de390f2220c57b888094af229c4428a5710e1378614589289bbf23dc37385611139377646e88d9142e234a6edc37700ad37662ae8dd9001a002c4ef87a29bb305142ae80530c82332c1ce89cb00bd372e47982c69b8f015c2508b449b8b055404b80da9b7f014c02a83829b77179c6404a478a26291a6dac38f11dd36b60cf8da98cf6177a6d2c6330b6536862158a190fc7253c49085270fc614826cfc56f170e1bdc4b28d958286258a6c6c6810d061fd213fc6c30d7a090c10b85e904fd31063688b45133a31026c4c6a1134b26942334d878f06099a6c1c78f072935de1c084869ad3033c18d4d63968234545ff4d6192b61bec1bd89649a8b0c3c16e4d43806a075269fc16306c623e46eb4d2587660ed40064d178a662d8c05f40ed8a6a03b42974d05862233fa069c3b501a60b9a67fc3b519e7034416e4ced8c462d82672c36307953386188803b0209337e1cb834499b3091c3614ccb801600343eb4cc98eda1cf2659c4a91525327e31186a2992f1c84386428383ba076c10f8282991f087c1404c858e421c22631c103027e05ba619c68304e61b02614cd3b192d307e570870b0d0a1fd260bc6b90d6608aa604cc090aa9303628689631813154c08f84a100ad245e1ba891686170c2c42782f710950c2e18582fb10ed300e0148d16860f09941834bf5864617f25f5c039090927c61c489f097d30dc41b7805697bf1bfc5eec37706ea015a5eac37515f92ece3898bb2958b084c5624bcf841e35a25e3c33f14f92ee605c8464803b00746b14641803a19025d9c01d1ac1001e00e800692cb00744b24ba5803a32ca5cec01d17b92e4600e8bb2934700744d142e5803a0b925c3c01d18512e1600e8ba4935f00744d74b69803a2fa25afc01d170d26ee00e89ba968b00745c2400b803a002a006c01d00192bf600e8afc8cd300743344b0d803a2c324cec01d1339270600e89c092f700744bd465f803a197a4d9c01d1365257e00e895e936b00744da491f803a247a4a1c01d1285252600e89488073007401c4035803a00d202bc01d00ad246600e891891fb007447e491d803a2472595c2b7057616d409c84c10e792c9e0c6894d04260ada58ec01d0ae215b402b4b15844a2d6a585c70b0afa0b9a575ca230d960b2a4f8c2f713e12b9e1c489f095a7007447e8616959f00742898057123e12742a94ac9803a0ddc1ba833300ae247c2508556958f007400687a8957305144114ab1875e0d0c1278710954b0b3439e4a998ada1562549c61b0c2a093c0fb4a91803a002c00687a2951f29f430c4a878da21c1c30a4a8587122a0617b8aac94ff19fc30c870b14fb09340fb4a6f803a110c61a85cb0b9e2d8c26b822700ad129625281f894cf04642aa4a6192261c9c0558111011d208e0aa882294a307cc30b4a2182ae1552501c1e7173927c61a9829312d22afc644897706520c9c26181310c4627b46a4817918c5279601b854693c3078411549dd82b202824e9c4db18892736308855a93370334030497d844a0d0a4aec9ed0e7e07a24acc4571309241626484ac91cf225444884b710c1211e448818b10c1210e5b4885e907f0bac473483782b20eda417c55b0aa60514094482b80a215fa413c8950c662242411c0970251207e4e588a09037272c452481788562ae23fac01d0016001a3f1c505030a2412262c4db098a13ea34ec3810ab6154c0a2868f89a615fa346c1e10c39183e1d9868b0e15172612a86908b7f0074006800b0fbd1676244848b099a11322c9c03703bd15f612984d5803a2fd225bc63314f906de2d181b6892f0bbc573443b8c5a3382210c01d0282015a208c68d00d61a3a166c6cb1a89092e0d984028483008c66c41b980422f3a0dbc497087505de2c78d7681370c346a1409587f2332203fc29d199501f62d08bb880f7092c0fb40798b7e1352037c48909ba123202fc01d001600343f3405d812e12da023c0b9014101164be801d808a0efc0db882b012a20dc0bb801d0bd6179c40d8b97107e09943078047103e06840dc817f0ba2106c22184770135011e4238045012a20dc0db882b003a179c41f85eb1036099430786df008e205c3fa8dcb069a0d8c1a78843104615f437f4047808a025441b81b7105600742f3883f0bd6206c132860f02ee) (q (ReplayFast.packedGroup 6 0x3acc6fb8e5b0ade3b7e2ae88e11dbb1b9c4ef88269d73209c3734e5b8bda3a2a6fbc39f1bee39bc75984370ade14b423a847b08ee134c650855d1cb63ae41d383a51db73b743448eda9dbb2d3476dc5bf00163b5e3da8a8900213ae62b785710a1a3ae42b7850d0aba0e1c3908ed704aa0edc41b8153020a0f9e1f38ed9912e229c60e885a87cf3b6444483e710993b661ac8ec29daf1c2436886d5150e38ac2a783b7106e3afe05080609d730ecc1da8c851d721a243068ebe9cb70e7c6fb8e6f08ea11ec23b84d31942157420d867f11d61134286852d0ade2c745a68e5b1d6b1c5c6564e5b8bda0e1c75a8e5b076e20dc0a98157020a01840508289172e3b4c768858d0b6a38bc423892b1085396e33f824d048e396c3614ed592522182769c897110a31544384ed1912225a44504eb5870e0ed41d985bf00162a44563805f06a60c246a94e6f89a63b442274cd984aa33626fbc39f1d6a39bc2b7841b1bee3ad47698e6f073e15bc2f68ece9da70e7c2698eb51da314346258eb108913b3e20188931122225c4238a4e9d8b208c2ad4e53801a002c7294e6f9d6a14341cf8e6f001e10247574e6f9d6a143475e839f163a15bc294852d0ae2134c20d844908f611d47378ec51d813b3604f81289d970a7c0324ec58aba3b147638ec99bfa32c2763c7170d0a32b2762c3b70b4a3ae2761c6eb114e2d5c42d4ec19d7a1d6475fc00b1d5d3af603481571d771d642ad4eb9870e0ed41d186df02de1b74169829f18e61eec3d187df06a62d5a737c39f1d6a11d42b785710a1a106c035806704aa091c3ac855b0252027c38186c31cdd3ade52d88ba9d6b0e7c759c9b70a260e04758c00f1d5f2d642ad4ead94b62302741ce370dcd32c671b86e712792d660a2815702510e7e1cf8b59196216ec2e38e83087a3ab4715892f181a258c03281f30666185c11586af0d253ab62868c0d12c607cc19e86170e0e265a741ce83073e2d64755ca471d5324bc3eb4e8396b20e741d6839f19620e1c523892f1d061f9c3f28ea10bd61ea417b8e3b802a24a2658cea90a1a2d641cf8a47125e154c3da8c4b0fae0e7c5ac892f148e018c0328e3b12c60ccc37f85bf08ee30340f9850d0aa6106c2c68eab0da218343848cb10b6a18cc0bf8c1700213aae523858d0836185c33f8aa100213aa65ac839f07023a0a753c6150c321b5c19f85589d07154c2ab86d7067e186a5accb591d0610f471d839f0b7638ac1c389631d46043c09487a302861bfc70f87de9d070e7c5ac85bb1c560e1c20d8a471cce17ac22085e71d223a8c3d480111d063144708834d05fa1f9a751c51511f6002a748c15700c214542aa4e838fd2353c3ef4e679d4237a42234df3948e1fa42818df296b30e7c7338b589ccb14342a98555189638947324ab5956a22625acc3811c4e363c72c838116b200342ac844d0dae37a602a8a929b1f09545c98a8e877314344ca439f87720e7a4cac92f1d050ee61dc899496db14546c74995925e3a042a985130fad0ee61d683af1d2224bc7408e590aa6357c006850116da1efa1cfc3b9073e1bdc1e986fe873f37a47518995073e269e22183bd91b622dc5ae88de873f3a8c4ca839f1d22269c1de439f87720e7c0fe8de91d46111428685c70aa6258c3ac84e309b63a0408e8057195a09ec1e9822a958322dc4398ac110b92ce6375856116713a7e44c8e9f11c13a962ca89fc81e703cc0ea4ea3932a106c6fd4ea1898e10242234e9f91b633b446f4995877237a41c383a3132a1434221844512c6043c74f87070e06154c3ac84db1d02047402b8cad0f6238f274fc3b9074637a42dd8e9d8dba0274151499587460e1c20d8e9d0aa615542638409021e111c2f585e71c2e353c44687b113293a7628085130a2a39a63ef87e91be7106c6f94ac188ae2b021dcce911cd20ee403587591c9d3a26449862311293a1646d862311bd39a66f485bb1d0a143474486df1cd13a6e45e8e9991562d7445f4e97952216fc61587e89d2b140428985150fbe3a4e6f987e89d2301a43ac8e2694e30a345384e8f9186226446d8e8d851a2efa169c10505a60432745c40311313a167428e890a2614547258061076d3a262aa855302ae1d64743c06b076d3a166f485bb076a1b7c73486db0a2614540148025004e3a0417185571c4a04a4029813f088e11dc2f58105063539a636e85550aa602747404de99bd214347348963024e3a0e740855293fb06844fe4e818eb210240324e7f85e20ae273ec885092e216a73dc2f1110d39e64498e779122211c6f749a78a1a01ac4d34e75812e0352739cb5d111539c620d8e6f9cda37745b7cb6f16c139b64498891142e2252735c475099a13e2734cde91ccf258c0ab8e250a1a154c26384090892399623b85309cb71ae42f68717032a39461bf822a9bd339441c08de91cb5398e0ca822a9cc3235446d858f14f5396e72d8e509cbf002c0084e5d8f7e1ed450b80109cb70e0420d892f0aa6144c72987de9ca339441c08e271cb22d642ab4e598aa6395e289851500c93956006800b0b7e394e3df8b7b0f692d66006800b16b21132728c3811c9f392c2a94e4d82fe0752712c0931c49392e289851500c524f646988d9127a2372724cb6f0dd1391e44b88a71c8b20244384e4388ea13342274e4188de101c2254e3f86c6228271ecde71c3b) (ReplayFast.packedGroup 6 0x207a1ddc1cd081a1024168839f15ae247c1dd8c6d83e6186a1ddcad705a20e7c48f837509a6113c2f68e43039a101c20485131d7a06542ad833f07752b5e0e68ac18a261a72550ca5b11850eee60b822b19b21abc183c4e7001909461d783b1001a1a1427341cd85a20e7c269855d060e15bc58e81cd04a2206c55085bb1dda0eea550c39f060e0734269825110360b4420d856f163a15747648eed0b16241e46a88df1542238240dc5e90bda11221ddc8db11be2714470432f9dae16fa128c251060e0cbc12885f0865f110c2fa4251839a0b441c38251072e0c6e443828b1c5109461cf83070ade0b4429682510b8e110c2dd81cd163a15c42868c6f08361c74197881b07761b84034812506363aea40dc03b075605bc1698ac0865f01ac7358cd884a30e7c183856f039a2c74168825106de09ec19781f31cc50cbe6fe8e0484a30e7c269844908ea11ec0e68307163a15bc29685710a1a31bc168841b0e3a336412886e1077605640928ebd065e065418d432f8db23afa18dc1f30dba185c357832e84a30eac14e816f05a60c6c5be81f304a2074c17186d10c36129c66541d38fea36342538618839b0e7c183856f0a5a15c463782d109a615741c383af075a0e741d8816f039a171c22189070bd213fc22e81d3169a002c02f87f50b7e009477341d3903600d40e98de7020e378c4728ad69037379c6f188e505160b2416380c30332041418b81d504b231b44e2881a920f0c1c0e684430bea0b441d6839f18de0c1c1d881cd088600ec1ce857102de14b418a810d172e15bc58e850d05a20eb41c38e7d05a2171c2dd839d073e15741c38ec3069a342c4838e6b0d76136c687ceef0455342e1508b6593961f9a483c39d075a0e1c36e87030e0e09fc1a481270fca005468541cd873e0c1c168839d0ae20ec40b783ad075e2c742b7852d18de134c2ae838708363284224847b08ea241c68785f1039a3b240868b4d1a6e017c2df8d5f05de058c6724907875a0ec41ce83af070e382c68785f11d9207cc0d88b4d0fea16fc0828906969b1a245a649078db2162c18b81d5120e0d2409387b515422d92687c5ed1c062e5c68781f30cfe1864253800b158e38ec6af4e0b87620e741d683af070e382c76481f30c2e1a2402f87f50b7e3b9e1b181051dcd382e2f68e031a1e07cc33f86169a1f2e5c705887f1bc221aa183c39f05a226dc4dc85bb0b8e17ac2f383071a1d3bb671581f30c2e186c25386929c5f0aac0598e2e9a1f26dc269841b1a1e37de28a855d1d81343e6fb8e2b1a1e3bb42538ef18c363bbe19f855a9ddb38ac349861706761b844cb4d0f87560a741cb8997050a343c2bf811f1dcb156c2538dfb9bb216fa6fbcdf71bf6247c1ba8b870e3e0f6c1978df09bf715746fd8e169d2b220431188829bf73a143734df7872e1c7c6fd89a7923e0dd45c34307873e26dc4dc85e70bd611ec2e385bb18de0b44269841b134e0ebc1ce82851a1e0eb418a8e95060d343e48f8ac903e608aa183c3b1073a0eb41d7855d070e15fc08f81470ab63604253800b0fd2140c183432f86760cbc11549a7875a26dc4d3855d08363b924d3c3af073a0a141d883ad09a60e1c20d89a7123e0dd41158b8706761c0c36e49a7862a15742bf89a7028e36024d3cb971c2e0c1c3668e1b138a21b4494888085a30e7c4d38eaf05a131be2948d0e85a30b446fb839f0aba31bc2b7889913be2382774c02503a931be2ae841b137217ac77042d1873e269c7578df70b7638ac2ae8c6f0a1a110c2b8852d0a5215bc58e82d11dd23bac1d389670dba2a1c2538a9113be16fa4b3c2a315aa259c0054eeb870e0edc41b83e702a604140e981069dd3269c6fb85bb1c560e7c2ae83870bea00ec33f86150c2e129c10b8e6b0d861c5c1f38315106e0422168ce2b070e0ed41d186df02de1b74765829f05a231cc5488025021a0d3c773cb571a6d3abe2898eae98df269c6fb85bb073e157420d89b90bd6179c63785151d8131be71584d30aba31bc1d389b30afe05142ad84a71d2f002c74b4c6f870e106c52d888d10ce22fc637889c9d83296c3f44eb185f224a2757c00f09523aba719c55d1c653a6e52d8e9a9d13379c728c9df1d121b9a719ce5b13be3ab24d3c9a70a261024758839e934f37dc7198e51134e39446fb8e6f8bd23a2a728c39f1c6637dc28685bb1cde3b041cf8b1d0ade37dc221850d0b8e15742fa8e51074a09dc6f386eb069a1f42760c39f1bee16ec719850d1cde15bc58e85c70aba0e1c2f48ec11cd61aec03581fd04560d345ca86eb1da53b0658e856f0a1a3b9c1d28ec71d813b9e2868e519d7a39441db4e6f87661b7c7374e339bee171c2dd839f1372343c23d85eb0bce38cc7474ee18806396e4468e0f0a41394612682471ca138ce2ae841b1cb6247c2ba8ee1136638cc7728ebd076e38940358eba9c67106c7198ee58a02148445e88bf1dc7219c70a887a93671c544d94e339d7a0e1c0b783b700d6093412387590456156c1a688231c653b862ba855d08360ed41d183b30dbe05bc737851501820e1c1698501060f148445f886710a20c1c44e4eb38fbe00444e287be9cdf3b0476586dc9cb7134c2ae841b0afe05240a38e5b1c2e1bac52d83591119396e1c383a307661b7c64282d30d223b2c36e85010a423b0c44688c106a622726fbc39f1cde)))) (q (q (ReplayFast.packedGroup 6 0x379c6f18f191126222c57b88949e3336341ac8b33171d33b600887df0f4633b43df4b8d821a0e7c0e68b8c996f2b1c6af87bd1d4a1efa5c6c4430bd214344b1810f0b8e16ec20d85531cf21d646f486df00d61c5c7858b5f025202040fe8c17069a32dc44b88a7171a221265bc6e90dd630dc65b86c90d9a142478c8b8f1e36222c4fe88609e370ca41958389071e079c3f988f09e3321e442f84571e2f06e42f14cb78b023c5465b8c05111532de1498b8f196e1b3a78acc0510f137ce3f68d64873f073420d839f0a021b4c28a8df3188e392c749ce930b7d37ce369871116322dbc7258e590d21256e4b688d8873f04341cf895b0b7623ec73384410aaa37cc38086171e22015c789ccab16f13c46028811d1e1f018c0fb495b821a0e7c2dd86dd11f607342aa8711013a1a2c4ad4e198fd230ac3d14ae7905a22fc43d889d15ce22326f9c8fb039a1c3c345800b12b737cc2df439f839a0e7c36a8e78873f04344ad841b0b761b7436f839f0bd6385c59c87b11c320d647074f0b823a3a02783cb6111192c5e1f583ef06262c5a767c0630d2137a65b7870e92b704342f3839f9d42154a086c39f1d9e1b5c28683811e0e01a4033810d0c2a256c3494d8d914a0e244414c039bd221ea1f2c52502761482086c3e51b1a3b3c28a850d089a014c22584771e0e11ec369839f1e161bdc37f85010e3e0f7c1f180c1021a300c6fe8f0d8f621b3a785c06700d20734784c6910e2138e671c886a9e0f0f94767850d0702363428a844d00a604a42ab495b87ca3b3c2868d8d089a1bfc4ad8af89d9f0f946c685530702312c23b8ece9e0b032412040918122009a6f4c389113924f63d889e887cb24f41f286d70a1a11341c08de8901b3c0c250861703e22032781c615049e186a77dc2f1060a212a76ec55d1db9241e46a858d120d39fe73f887e9dbf002c76f4ef180c63b7e2df87b5002225ae31988e28d3b23044b5885a87cb0e7c1f285ef0d3a11dc76f8ef09df31f64084831302dd3b6e033869287cb0e7c49e8ef90bde1a7423a846f08f6073420d8efb0aba15c42968b1d07ca1b4436a86df19563b6c78186731dba234c42088850b1a16d45728185034e1774120808100c13c0e0ff86171d6a086410b81b100c202840ea80c3019a1ec41748edd112e234c407884111ba221442d88e3197e0d5c31a89149e03277c44a4cab8d1607c430b43e5969a1c4434583e50c1a156c4b3ceb516f10f96386872104ee1c443458b4d0dba259c0308efd013202740d8815b07ca07540bf8f01195616344694f01987a3bfe4ef88909dfb0a7c03049678fea15f400489669df70e7c2f784771de21a7277cc39f0be1001e73a80069def2d844494e7583560b7c17383111ce939e6388855316df138c3ac493d873e39c2224ce6d16de24f21cfc39f089236346dc8efd1cf136e636b850d1b720e045ba4e798be611dc2248d8d1cf23b3e7678c7a9cf3363477d4449873e106c22486d70a1a112c1c085ed0c2a19fc73c44498836112477c8449073e106c2a984a11ded3bf62f68d0e9c53226471488e09df70e042a94ef989a63bde40d8e789d6b048c0304d6985ce0b7c6b480269cf3100c42149b79dea16fa406c05703ee02ec0314449873e19fc73c84d3136e2c7422484751d6a39e426981cd1036398c75d839f09a632842248475169a073433f89b7163a206c296841b16321c3c36886d516ea185c2a781f11dea018440680a09deb002c5638a910f6a3bce1ac8be0901b030c3d88b95101a210e44888471879203642182c90712228440688629cf3343c23b839f0cfe39e4368861507023bc62988ecf8aaa399404980609cf3073458c439f873e39e428689b7089a112c2f68ecf136a2be437f4ebf804e0b8273ccebf073e17b420d84031cf13afe75f8d8d0892112c37f865f15f12e361498b8c9dcf154c73b8380800f002c00384d505cd3b5e47f88b49d8721fc4408b8916ed07ee0d781fb04ad3afe68785ed073e3b3a735c82314a50e7e0e6839f0da62c621cfc39f147a36362b789b6873f343c73585ed039a36341cf427584ea1b0a6c6c7170bda11ec34e870f0d0e1a143578e770eb215c4296855b1b8a2de40a783f10fb20c625bcc00b02510e7e75d8dfd1b1a3afc20d8963021e0e7c5bc4d8d8836363275fc55d04a13aee44b8871110a229c17c83891da539de2a98e6500d21d62735c1cd1cc71b7c58c4e3b851a38a61ac832a9b1b36345bd8e0b9176383452d4d8d95e628ac45e4d0f98961124269855299b3234c4c188b496f3387c4488b7911252a860c58dee873f1ec41cf888115e62e3a1cfce7706b22d845128b8905a30e2445042519da21bac4eb8af2839b0b441cf84d3039a144c204840719b23af412885c70872363448f8375170e37b40068aa109fe382c38f83db1a1d382e38284e6954307341688251073e363448f8375087a157420d8a41154137b6126824704553636128839f09a60b440e684090a2610f4685c57f023e156a637c5130ab605142bf425185a2073466c839f0aba106c1288c6f0ade3b2266cc40d0812144c7784c6f873e09442ae841b0777296c6f64251839a103420482d1073e0eec58e8c6d04a11aee178887e84a30e7c1dd8b1d039a106c2ae82d10812101c2b78b7d0a260e7412886bb0ab637f419f833315af08ac0bf8cab0b6a) (q (ReplayFast.packedGroup 6 0x1f942fa8a7508861b247494a2b9e5a00240af8c0903e63b7c497834d0fbe3cbc2218a2b0fd13cbe2dd86170bea19fc3eb42758d0e1c5c13a4f2d82be26540044f2b85163502794c02700520ba417882dd0fc93b7e0af8009181239761ba86fe9b7323bc65ac50b19692dde6f78b770c5239025efc8cf10da22040c587c48897220c64d885e82bf1454286841b17be112c0af8e5d1b7217b4550490388b2240a550c7b50f522a843df4e5d8012057c37f850d17be0e0436b8e5d1cd339a430d41c38386095a72ec41b0a2a2f7c72e4deb9bfa177a0afc50d17be112c22684af0a2a106c6f585ed02bd39060c588709bd714345ef8e410702390c28a86d708363b7c78f8dea9dbf14341c085150dae106c7948f03169a3b7a794c41b1bfa143471b85b10a092f7e5ef84770a1a1512793c10d117d39a619c855697bf2f7c28a850d1cd12f7e00486ff06e6143428a8bdf088e014c0608501083600943f4802700c21494059816f020a1eea5efc50d001211045ef85151cd314047344f258b2a180a791c7bd1427284c0084e0b8ac222f2282ce0b11a5057e3f487a900c61ed400d878b0fbe0194030858d0ac23a4c2da85050a0e057c29381390dd53c8603180651dbf018476f4dc78cfe371a78fc0650d27185478186929e1f14342a989630eb201a47124df7914622043f6886c971b1c445b7868b0c220a14115410d8ac22372004c10d00122e342b789b90bd637dc2b78ee18aba38b620d8ee09bef04340048b8d0ade26e42f585bb083626cc2b7855d1cb62e5c6fb8e2d0f62296c433887b180624a2716c6df0dba0a7c7604b8d971a04347378e2c9d7f296c44e4b8d839a00240868b8d08862c74286855d0b8e16ec71685e91d7e3c54339867f1e1e278c78dc8b513322362787c27b1e1e08aa78cc16906313c5638b870e9e1f1a1c33f81fc9d7f203475d86df0dba0a7c3ef4e2d801204345c68443083615746f18f010dd60d64716480d901a1baa719caf31bcd2e3620d8e3295e71bac3738af30c4622544b488a4813701845c640098012043404d86f70dfe3afc222895f1cde1c7a75fcebf083622dc2d6c8c30b5a296a739c6f71ce61bfa75fc4410bce39ce4af871e9ccf236c43988b71d4a221a04dc009021a39bc04d4e218aae38840944e3d91b2353c45e4e2389762fb2710c5150aa537ce47b888892cf237c46d88731c2a221a04dc0090136259c1de4df18a2a3c526a1c8db0b2a3882676c8970ac22232514cf19112526464498d931129026e08680091cde026a0e8cced116d026e0048991013604342dd81cd0836259c2fa8e670a1a28a45b5871b00321b8436e8963027e2b5200cc01903a20fba514c963021e28a2643c26d045526464b38009021a16ec0e685f51cce350c733850d12c6154c2538eb50a920c44643899100a22de2643c1ab05ba30de04b80269453238461b889911be22a445b8abf12d2321c64585811c3e0e2c2618a289a8714342988d4312c536fe18088a89a873ad471249678012043420d84430bd6230c71185611dc10e0e11083828137026c004810d0b76259c733850d0aaa3ad43e68df092cf00244b3810c8f9b050c56a409b86fe002408685c70b76259c2fa8dbf088e14345b588fb01361f325b5ceb512c5259e1a684430bd6230c5158e2281370c3400581ab013609c40678d428f9b0bcc10d8f0e85e7185c031869285471b6c3698ebf0f9a3c52004c10d0b76073400489b30dfe28f46f9896716d638f42aa87b10fa60204087834d08360bcc151839f171e30dc7398f1991162d7444a4e738a123c6a151c7b10546255446b42a38f6230dc1518f1d1e3239ca78ec8b11782301278cc6cf171e166c78d42f388ee11ec22185eb069a1ec40a18e251b8a05bc1794e3d8dbe1b7414f8e810fa61562718c1130655259e6f988fb021a002437f85bb0aaa154c0a184c700ae32ac4b34e2d9576222a6c6c035062e0752179c1051c5a38c46018d8d1a82212c42482f3109d37ce00486ff039a1b4c28a8f131be61f4c71e4f158db61b4c01482e69c7b1c445b785569be71434369810d136616ec0e68c471cce17ac38885150db61b4c725857d1522017c5638d691be50836353820d0d4100260048e3d1e27145403041eb86560ca411c81ea9e23046402b4e3d96be00226f1c8dd157622d2676c4570bc92dae03380690eb2154c3698f0896bf3ad42aa4a6d801604744a9ccab00ad20361ac836311110e7e43c888316ba2202079c67f0e1d0026086839f0886111428685c70b7607344a988fb16be002436a86df0bea29b4676800b0d1632ac40682710c2e015c2988b6b023a03ca676c10d073e110c5af841b00222aec3de4a6d8a1a23ec3908ced00161a2c38740f38a9229b407980a099db018c5c6ca910b7e017c6af80110f1627c2004cb5f073e14344a9810d088616ec0e686dd0e1a002439042a390f213c478a40098a1a23ec4b18711013a15f434585f50fea00241514b5f873e14344a988fb021a171c2dd89630cfe185c7888f1316bd254e086839f08861114286851912c6043c7128531171a33b436f85f50a9203743d88de71bc60bc457b83130aa6379c20d8c370bea171c3ac806b1e16015c09481ff04ee02040d881fd03aa08ac016834d12a61ba437582b90c7204ec5da4af78f622bda676c5bb0dba02746764af79c7a) (ReplayFast.packedGroup 6 0x296c428834f06ae3524661426b889e113420d8aeb0bda0c1a0e6c37518da29041dd41c383fa00241c0815f09a6113428982f30ab615d40078d910aba106c0e1812900d2073434983ba839b07f4004815f09a6070c2ae844f0bda38b20e1c1fd00120e040af84d3089a144c179855b123e390c6c88ca1039a0dd46368125068217c420884e7001a09ac0e1434183fa00241c0815f09a60bcc6c8891f18da113c20d85ed1cc10c1e6fe8eb70b6a296c79642f383fa00240af84d315821132004c30700121024289800f03fa057c2ae81cd08360d042ba855b021e04a40348067081a26cc23784750e220bcc34882891212078472d8ebf069e0caa23ac40d02be0d0448f83070012144c2dd86d508ea23ac484821b124911d62068307001210e40e6815f0aba07f41a0846f08363a6a237c43908362bac3898ad70e1d10361838009001e057c1a085750812144c2ad812900d216ec0fe840d0d263a3a206c1fd02be0c1c2f48ee086830c1c004840908190c1e6378add0b8e16ec0af81cd139a247c4d98375060e17ac1a0891718da1b545c64341839a057c4e6891f080e2dd42a78340880f1b6c2a68cd4868331bc1838439139a2b740fe81cd0ab6049c1a086d50e220194767434188ea11bc0af891f06ea16ec269855d124a139c7004307939a057c48f837503fe31bc3718add0b8e16ec2d381fd09a615740e6841b1d42111c27f83f50a26101c2ad8125060e1b541a08711045619cc12c831d190e325e45f8e1b0a410c1e1ba8925060e0d0a643c6a30d4e326425e8c870a42149c36485df016a1d0402187810f5a1e9411b8d4b0c89321e27888aa939b31bc56e81fd02be134c0e6841b190e15fc08f814b163e19041a287110db62732643c55d1de131be56e85c70b7607f40af84d30aba0734637891f0aea0dd45c3871f190e3364237847508720b142088c971c0310e420d8a9d1d813366750844709fe31b428984070822156c2738125001931be0fe815f09a615740e6841b18de015c08f814b068a1b6c150855b1d0212a47604c9789ce152c2a78b7498df07f40af84d310552b762e381fd02be134c2f38ea1088e144c203855b028a049402b8add06ea2e1c35b86ad060e305a58bc867034221ea56ec1fd0bce3a840af84d3081a111a56bc6731542266452d88aa9543296c45e481b92da3802206c1fd02be134c63741fd82be15bc269855d039a106c2068aa103fa17bc21b80091d9215bc58e8b170db233540938f2083fb10340af8aa10ade2c742b8850d0aba073440d800f081210dc2ad8add0252019c0a78aeb03fa37f42f982790836325c1bf8ad6992f17cc13c87171e2a0fbc339834d1bfa1bac76b4aeb8cfe23aa56ec1cd081a057c2698aa11942206c2048add163a10dc2f982790a1a156c2b7855d024a003434381ef0386336412b4add8d0a1c3c35b84e6903710340e68b1902be134c550841b0012206c56e8640954310340af856f163a1434269855d039a106c2dd8443087a00245758aa1162f15bc58e81f318da153c3208f35192d2bae0af843d088607342068529001216ec58e852d0ae2134c58c85e90dbe190401d8dc5024e153c0928c6d162e05bc0828b9715d5394e2ca85e295d71ea43f287bd0f76068422b80c715d52c5e78a86730f7a26643df440d82be15bc2ae81cd0836103458b85ef086e00247648b1d058a1b6479c8cd4962f10340af856f163a14342ae81cd083616ec221843d00120b14550cb75024e00443df89c51bc50b1663681f30a9e129c66a82c5068d0c1e0f78306881b057c2b78ea5163a157420d8aa1162e10345be4e039396228a206c40d081231b440688e0962f057c2b78ea509a6073420d800910362c5c5be4b758ab633541508e80962f2c740f98f3f0db2335456ec12715b92a860af856f1d4a2c7428681cd08362a84204840d086e156c2f98b7d04f624245ba821b162d2a86752815f0ade2c742b884d3039a106c004881b17d23cec7018345024e2a82701c1950542321c0328e0300c2394a79dc1f3032a3cf2752c15f0ade14342ae81cd0b7617a421e80091e763cfc4708ea50daa278c1a14f3f963a186c2a78cd505421f5a79ec27b17d208aa79dc43d0bd22c7428684d303e63a943208f39824e1f5a752cea505420bca79bc21b0c353cd65f483469e67222c43288790fda226a778cead1de2271471e4cd983320d343758cd89d4b110c179829d1aea1efc3d48ea50f793a4e2b0887a990f2fa4643805682bf057c2048e928bc321ec2f088509e6327b4392829b13d13cbe3728629171d0b461688890838b09c41f481c504ad3cb60c588669de322fc7938a5a990f07bc64341c383de070c1154edf830a16d2749c5130aa535c63108dfe85e716ec36e42c585420cd4179415f9e5a057c004841b125e154c2aa8edf098e129c09282c51ae2206c7784d71858a002420d892f15bb1ed456e87a8945719fc6b842c59e5a3b7c004815f181207cc49781cd0b76171c30b8673145617a42f58e93068608ac14e825904ee1f7c3de87e511ca1f9c1b184570bca2cec16283c89d2706cc2a984a7181207cc30b867303fe24bc1a68337132e0bcc00d87bd0dbe1f9422b87c516761774064872294570024796815f181207cc2dd86170ce6171c76f8555024a154c253892f039a106c515834304560a7435782490f52))) (q (ReplayFast.packedGroup 6 0x2d4627890b05752b7605a8361057d2ace14d8240949b14bc3eacc310a86315a0f6c2a90fa905f62b08b4112421d0439e87810e5607b40be496790d629d443f415f93ae2b744a240ed860624ca00cc019063629340af859f0c9e03b42e88e8b0322247c54984a11c21057e00c8a4d136a237c46d8675077e204c42289671d1606cc2f588b709e2057c106890f04622c1a4b3c019149a26d446f88db0cea03b430f8965023e1f0c4b385eb0d4213c445b4a4d80320c6c4548a4d0b3e193c07685d115662262526ca4d0bd630641de4a4d9152306446f887304ca236c33a86a30c3e293260cc0190bd21964526c0ed1d151a4e11b85950bf508de46b8bc10d41074624785fa803335342f58a4d11c2006444c823711be204c422831b1d3e0a342cf8c8916c2277c30f86390aba362c3498c1903a219cc33c861703c238a4098891483a322dc0e88b3b0332030c16e82e3070e1b4c6088e1e9a9b00647454a4d846e238400c889906363534526859f1cf624ca6a6c0191132221c149823711c2237c409884510e60be4494838f1a9710d464640cf8ab605145d24027819e009a6a2ce9505f221bc311886c9a8721844498e1310e934c60138a5299bf187c5b04cd9828a156a499cb6112a2187c4994b1f84ce1a9a557c457155e2cea571c2f110f5194608e85548b870d6414683268977166466e440d92660aea18dc5c3001108de737801981da08dc3288ba50032047c66f824397d232da00cc0ed046e2e943298651081a00642f5811f025a187c1218b1f19b2211440988e110e622a418d888711be0d8c2348ae3071a061c25d8914963f2fa46984427870e0bca121c55d02961c6c66c831b070e109c58f82430501006608f861f19be2fa400c8d319812155c36d8d118c160d2200cc5f5025a15740a3857103921c6c00c8387108a204c47088871cf61bbc490828b058e0da40d38d4c99bf187c64b4cd991c21f04454447586de08741a1423791c208dc206c0ed0c8e17a42f3865d0cd211d42064cb7853a337a23ac11f194211d2213c3eb07de05ac18c440d823e328421383870819328658e8962884f047c733829d068a00744b18426992f2384643c8f711512e065c088b4867b16842f48c6f070e0eb41ce833d18ef0ec41d683af001609aa19ec065125e157419e4c6f8da22c625c0c561115527363df87e9002a2efa3c8c00d196d0b1600485d1058a17a40c985e90fe203b4112899f00fe11bc0c0826b870e0ebc1d8826a88df11bc72c426b9abe09ac563433d94ae23944e588631bc221da162c0ed001217443c885e9032617a43f88225089a0b144cf807f0a1a0e1c38183af07620bcc36e800d067a128c2ad4791801217442f481930bd21fc4076821f044a11344cf807f058a0e1c1d783b105e6003434284a30d86137403e42c58fe206061a186d5163103b600480ed0302167c2e889a70f221a4c162891f18a20ddc02b84a116da3c7a162c59f044a3bb41628c508f23167c2f486ad0f21269e4d386f68303060452689cd0b421f5c093818101da37d448f8375170e1c7c3e18966939b06044e68a4d8bd60ef24e6c0ed001217440c087f112ce0a746fa891f044a2e1c1a183970e3d07f617e886c830303b42f489b503fa162c36c85a110e6236c6d687d7024e22a41848813108a24bc48f856f03fe0dd466a88c3133e0e1c0f081811a66301a0fec8db0b2a03b42f480090ba221cc3f88193044a1bfc5c3899f0aba15bc35b86ad0fae230c49089cd0fe2064c112899f0fae07f41c3831b07560ea466549cd87ea211425184e708a23c5a4cfc2a1149907f60c98225043e1fc41a181fd053a04944e640ed801203b45c0859f0d261f5c28a899e8d27144c349499f8542049c560892f0ab63bb471584a1094e015c4cf800a8d2712a420c861509ca1a4a5c0c0ed11c208de18e88db11be19d42ca8e85108a27145998d15170217f409e84b50e821e0411b890e971b16847914b758a2615542a9811f093a015a575c8d91506237256ec55d15af123c2a94ac1824e24bc66a83450ab62c740a584c90afd27360d78257001923d647a806481db00242f480ed0b3e16ec4158ccb024a27340fe85d0939b0e1c1d5831a83fb1fc40fe8192933f05640a480a092fb1b6c1a5496f853a35d2415c6831a611f964be81928b77129c688430786d231da076c5e70bd200242dd88e11cce350c0cc829d10e6143418183070a5e14d42a480a301fa03b417182dd0da20e5c2e888a902fe25ba183c29d0a1a15744e586eb11520d341cb8307068a1b7417381270399171e25f8e228b77179c2f4842708eb23844618e671a8622dc6308561072e066422b854113a2030c6a2885c830306040bec28f033605f2237c4a300c9113e251800c889b0154415442791c2230c6aa88a8882332b402b440d972e230c422881310e6350c45b88e118c222a46d3819f11ee109c21a8ac513d90d061128384860f1b4436a86e10ba20e5c4cf42f38fca1ea4135c2f91bc107f61128346839b168401341c38a260034092855a82bf22dc1e188de8183380c46c400983fa00241c0815f09a6113428982f30ab6247c0ff8575001e113c23d84771b22157420d81c3039a208c094814f04d617c41dd88eb1212086c10b82190df21c543398c971d6e03040828e5b1d7e32645f3858d0bba2b940cc81d505d2) (q (ReplayFast.packedGroup 6 0x23542c6817d1026211448385ef018a187c47e812d0aea0f8c461850d107629e455ac53518ae258a41dc0bd08c90f8e2c68eac81c719e457282310d4503166278907018a14342b78e60818b313c0be88df003223544098845120e17bc23185f10366230c1f1885d01660c14009883b1bea226455a828d06ae0d5461187350066038c70880c513cd384631a8f4913d920ee42e8305118602cc0098813108a15742b9891f13a2149c4af81ff10762f4c21688991b470d5c4f643e3989e0064483817d0bde17c45c28f47062600dc0048e110dfe014c6a683e308fa368a7a4c01305762f4c2d785249e8f237c48f81ff1186157449088d51026211463085210a46109405a8b9f122627b47a2872511de068c5724f458cf223ba7a1c1f319d624243eb4c4f803223542c6817d11be204c42289070bde118c2f888a90e3e313c46d86210cea285c2d986a1030a063427786a3150609741fb8dd1102621140584c4f915223542c68813108a36fc53c8c4f0c3e23f474d85b311c604b42ba8899069e2ad40518f411862230a7a0c0ad0799313e46a8813108a118c0d98c4f10ba2f64461856f0ded313e7a088c30ade313a7a0c8d50dee237c40988450aba247c65b892103fe22645fc89f7079a279c0c28f298c6a2872756c9e71a1b0a446864eab8e8e1dee3bd87869d531b345fb49e78b1a279a74dc8fd0aea3a3e48e86fa9cc33844702c4a10aa520ee0f9890904ee07cc0e48ceb04561eec0bf830510753666182884c99d707cc4cf4cb78ae62f7437c4c87824e0192627c50d0a8614ba232c50d08c930fe49d8ada97c31c7c37d4ad795ae05da5bec4fb0909241e00c817d11aa237c470858d0bde18cc4228463120e1f3c0c681ec963f150422c88f305952b763fc8c0c83db07b43744abf91c218cc6434a1f8e9a31d43c38b1e909f0ab42da47e39a8e23ca2d6c84d109e25a442d4495929e063450f417d82fa26d424a417d803223542c688e102fa22642d6850d14f22d844ef8b830aba3ab46cc8e9a8b5b05f444c88e11856230a0bec01911aa16340be8eab1c0a16b42f688c30a1a154c24787e294f70c1442e47e3916e235447088db08762e0c18e858d108a2df421485b3030a057c5a086010cf625722d6c8e111aa2e0c7a38e0482fb238424a80190aba05f44618b1d1e860dbc3268f4082fb157447089e30aba0c744708495003223542c68a7913ae236c0be8e7b072e32dc2a68145024e2964794417d91aa275c2c6890b1026211466387e3116e17b44398a7b031610940c1817c892b006446a858d092a16b456e8c3f11320d346df828d17c20ae443980a314f22c9c6188899115227dc2f688b7102621144618abf0abe287a56ec4950b5a0ddc1ba8acf123e3aa22d6c4950b5a313c56e86fa989f006446a858d187f15742b7891f03fe2afe46188991152204c4228dbf1d160d3c1468921101227dc5fc85ed1a820f340c288b719d63a3c50e45ad892a22a400c8abf187e36fc2d689c115bb1acc37f45ad91aa236c21d88451186286456e85630e7a313c2f688b7085616b2627c8d5102621cc730818b084a147c62782bb05221caa56ec8db11aa286421d858d1026211456e4c3f91b622a400c88d50b1a204c422855d0ade247c46181ff143236fc56ec9211b4222dc2f688731cc2062c2128add00d92afe3248eab1e82247a24ac8e11152006446a88451e8a3d2444c8353157e289431e863f092a14644b1810f191627b439e89130e7e1d543c28dbf17c20a3415c8d3f187e07aa24ac01911aa23844548899157e18fc31e8353144a21144618da7092a27b27a6c00105323d2e0ba8e30892b1e74461858d102631844f4829b05321254392842508b210127a4cf451d5600644708b83190d3d1e2f689c3116d3d16454855d139623827a1cb830dcd3d060f9882b133e1f5a79fc24d06893cf610d86d112313cee0f783429b2b15bc4e086f71b2a25ea79cc18b06060ada796c17f057d2e4e4ce868317252f5e5eb86ce9e3f267c3ef4a1f851a06143f18a1f0d9d3a3e27587351d1d1bf65ee86fc99d71b3c67585b49e2f0d3c18083c888431924004850d0ade258c2a986ff148e30c425084211d6a0dd47124f158a161b3a03bc63f0b66083c374407180ee01c422b846a9ddb0a741cb8ee197d20d9a76bc50d0a5d1f8e21587e2943b149c29080b514393ade3738b6119d93ab62868ea5963a32842a984a1084230c2659c5a319653a7e4b48ebf1cde10ac44e4a598b4612a420c8a5916893a6e523805100c21e8c14681290b1a1b3c28085549d1f00c42364e818b4612a43fc4d7b916a35ec4604e6f911625a444d4af191a622d457888c0958315843f449dd85422b044ee800a9057168c25485bb1056070a733c7df0fd235543f34e4383e6247a716c2a11581303658e8c0c926324c46184e298c96128427b843f0ada1362711cb411225384e0398075079d380e32484a109ee15cc26c4e01894213dc26c4ddb86ce245c6ed4411933a10421b3c3450686047c1b34dc382c6370c2c484b911c513ce27985888ffb168c3fe4de1918210b475684c30b610d9e0f98056826f0d9c09b86ea9b23008c01085e29aeb247c6044d4d8942136260cc4c10dcd06ee2b281ba94f3106c53c80088ad715ac67e86ea921710b431e85b08f5705842c446438606190c3d587ad0e82) (ReplayFast.packedGroup 6 0xfc2307cf470af61c2438783a502fa23ec208ca9116c216fa0bec1451dc9041600c80c50d6604144ce811f0cfe1934324817d0af61c24604855b0daa2d54688417d818a04143268c0c820b05f406280190cfe1acc324861f0e121b7c0828ced16c23aec2f68af082fb05f40628411133911f636f860e88432d846f944118a1a155408c82759cca074a0bec0190cfe0314359899d0c92187c2ae85710e12041608285ed1ead04164068af0818b006433f8105018a1c5c20980190cfe031438b8f47020a197c286800902fa291c47d84110bda26dc13a847d0a5d104600c87170cfe30ec2f941d38a1a1554712853482fb006438b8a7f0cfe15c420881d30bda13d47a389a90e1e0e1c1d28eaf1e91031608280190cfe05f40628413981a1c240f98d6c818b00640be867f020a1084384870f0da21b7c7158a870c2e12a4062855d163a085c36181d30bda1bf20bec17d020a14340048c4f02fa244400c85f303661c4c1bf86b90d6e041428680090d2e15742b88b1d03fe27d42098d4d11a6229c44b858d069e0c0414689f714b20ae40bf8ea71d6a028c60b808103c231541c383b507920f2c19288850c0e0584089897504d135360be8c6f8aba203262acb190daa1b7c05081b1019a3632209ca2b169a16ec209845c9457002c0068ea693eb041458e855d02fa0064389837f18aa07c40bf8a2b0766239440688a713ea225a62ac1f1182d2446082817d0a1a00244888c4f948e155475a8e25186124462f6817d00321c4c2ae891118aa2c62488c105163a0064389817d06fe17b40ca8c1703e2157435b8eaf1d4e244400583b50df924462868009169a129c238855b012614ca0bec019020a05f40d985ed0e2619fc34b8c0d1ae620ac0ff81f30c2e1864515858b094e0e1c1d683b100be16fc4728d5f001634cc1b187bd0f161ed447f8a351a5a0f2411f891082fb04142868f4f163a3022082c0190cfe05f42f681050e2e30ee13e81d30d8529fe029805514fd074e33f87090e1e1b4454385bb187504160be85ed003219fc08281d3049a348451e894f923e15cc13c84f90d8509367a98e0083a700640828c6f02fa19fc2f685450e121c3c36886df150e185c71584a9018a157462781491dd50416637817d0bda00643898e6f020a19fc58c86d10da61b542dd8615094212a40e985551d6a29b473041d3895212842ae854f0afe05240e980c3014239820e9c80d15562302082c01902fa17b463787130d721c0c0e98a470d6e00246a683871cde0dfc7488f511cc2392c715824d076615542c588e50f622c6c08e882300ae05bc115854502fe073c0828dfb19da2544469894f118137ee2d6892b1bf5074e1c3867f0aba11347578ea7151e29f428a84a10a9e185c02b86d902920284061815903a60ecc47287b1059237ee43f88851d3e21d2637c0190cfe31bc38b8dc7873a1c3a637c01918de1c4c33f87090da63d4c6ba4c6f803219fc701870f0cfe0ebc1d88c6f0e121b4436985bb1b8e37ec6044e0398de380c7338b190da63022733c55d10562c6465686d31c59380e381882b1c0624bc7334e038aba2d54656851505422b7c36e4cad96ca1f7a56fc6d7024e2b7c4cf4c6f8cfe07cc48486170c32129c63783af0762002c7ad417d803217cc0be8e03136a19fc38b8f47195a32cc74b84b11a421c2c1c383a51e913a5e38b867f0da2185c53e870e995b19fc38b8f47195a13d474b84b10e160e1c1d2800d1e913a5e02a80510afe1b443698553195612a474b4e03803219fc1ce8acb1e9e1b4436a86151b8e12841b8836682fb006477a817d1c03247c51e417d8be605f47018ef50012380402b8cb31cc214543284f57972e1b7c3d88ebb18aa3834749858d13d229cc4334e03803205f42ae8ef518aa380c0a28149163215746598ea70a2a19fc53e86170db202840ac81d307661bf2701c55d1dea05f4659801918aa19fc6e380570db21284547861900f635a437e4c558dbe1bf64068eba82fb3bd42f98009003205f43898e03123e1bf20becef5003205f462a811f1eae3d627adc5bf00be2b044e54f578da615520becb5500323d5c33f8f5b00a612846e386190dae05f458c4f5b80323d5c02b811f1eb3006458c8c77094e395c2ad4f578cfe1b4436a85bb0c2a31dc26483669deb006433f8ef50e261c247a9c0510cfe1b44569821b14813bd600c867f089a3bd47a987089eab002c7304f538cfe1b4436985530c2e32ac25480c50e1d3bd600c844d1e9e0dfc0ca8c1703e23bd47a8ca47163239847488ea29deb1b4436986df0b763aec52385551d6a3bd27a7c0190cfe07cc48486170c32129c6378387075e0eb41d88f4980160bca753cea70fbd39be45a8b811cdd29fe6e38a7f00ad3d1e1d3870e8ffb144c3fe4ead9c1a234a753c7a312d21f9a062c6d30dbe03142aa4e618fbe1e8c3f38ac112d13156004867f1b8e015c36884a11a9a3a9c35b870a989f11346e38a7f0afd308e1d88bc7801a002c3f44ab59cde22d253fc6d1094229fa483c87711123154431417d978e156a062ceb5067e0eda00cc17d11be006446a89070be206cc2f78c4f077e031446d8c23118614342b78e61142e106c55a4e618a1a150c297841b1c69308e46f88db0cea23543108813108a29540718e350d46243c212820904ce05cc3c187850e4a2f6c49040c58032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118c08285191bfa060c44b88710c5a21c44208b771c820c0c5fd828d165618ac36787970a1210ba31ec1050032013c38b8d950a1a03146fe85ed04fa29e431e839d0c8622d43d9c9fb1331190e4eb8a250aba0d341f5852f0626152231ec0c50032013c38b8d950bda01c40828dfd0306225c45a899908ae0a3433984b58bc61b3c28489a90e1e22141c38c3e830700640278717018a37f453c810513ae1574286815f0ce63d1c0e94105818a006402787171b2a236446785191bfa1a5c08285f308c621b462488391c120c0c0c58bfb0e8a060c31e891300861ecc3cd842f07ee19f42ee41058032013c38b8d95018a37f44678a790bda22c44ac86731e8e371c46c889313be15740e9407180e220a2060c00d0f6901b61d68e62809f041406085ed00da12d400c80c51bfa190c539804f11a501b63f58018809f2e5c5398b77101e210446088711bc2109402780ad016a01b2321cdfd0d2e233c41c8807117a21b46d0818b0a062fec3718bb3187a2e7c48f842503fe190a060c019020a03043f5cbb3123e19841ba8a408303233c45e88b108ae10ac56885811541030625a8019018204140628dfd0fd62bc45c08a59096a030408280c51bfa006440f8959030219cc2bd44b5896a17b400c80c11b2a1434082831d018a37f44b986730d0a31dc58c86df196a25144b348098dbe0a7458544b5803203046ca8105063a03146fe87eb1012203c42088d3114e22d44ac843b060219cc33d870f0e720e1c4ae8d6d1a6612d448a48098032143408280c51bfa060445788a111fe272c1b188f7060219cc2ae861f0e72002452f887e830300644eb8b7b02be12fc33981810e7223923f5c8cf11b2228c4588959060219cc663870f0e720e1c404462d8c5a1faa527c9d716f628943148a4f097e0d3409e820f068627b40f0879d0e8e1802539ca73103f383440f4da191b2228c11dca37139506064eb855d144a293c107813d069a18a418e815f0aa6123c30081e102ea08ec0f481810f020e1c3a08e131049030606085ed0032041435687390e26031465a89731b423ab400c80c5020a1c4c35680c10bda25cc39c8cb5063a25143698b19070e295c539c6291bbd25ce39c8cb5172e0c746fe850d128a21ac43f828b12e525166d08b9714e615742a9848f1bfa25126d0cb97103e275c539c88510e20a2c5394cb591b22736451836317bd12462f182c30d9d03060608019020a1ab439c8713063a03146fe88e509222bc451b89cd091e257475649cd803224bc2a98513139928de70588d88923006438981050d5a1ce447280c1063a03146fe850d0aa6123c248895d106a200c45788d3114223fc4e588f7168219ec21a85650c6227b24aecd6d128a203c42088b5110a256422b828b1612178c36788ef034a32d24a2c43b16f628943148945149e12fc1b583630c0219ec0c2882512b91ce636f8a3689231c4c6fe8697119e236441c88b1146a331c248856712b2115c4f685e30e7208fc33e40c180321c4c0628dfd0aba36e40604d7b93ae35ea578cdfd0183207c06089d7101e210446088b515e218b46d04db98aba006408280c5163a07fc2484d8d914e2214070885a89231c4c6fe84910dbe030440f8d6d93ae344642088b5110a115c14585e318771b3c543c5091423142c47944918d5a1c4c6fe8a37163223941c380c10922207e40f88d28923275c4078841114e22d444284571a660a2c69681a7155a10d420f8509080a12444f6494f93ae207a404cdfd119e236441c8807114622c44408ce5146a34b40d38a10892b20244334105929e17b400c8105092a36540628dfd150e247c3308c3b0dbe29043d8834d1a2227a445d886710122272688c7b111223ce44304c3b8032041424a894f018a2a1c48f81ff0bda36546fe8709163219cc1c38c3b172e1fbc4108893111222344308d2f1b5a319c6034c4f927e1b7c6274b898ce61a1c005800d0f7a25643da494f803204142f984951b2a03146fe8a870aba247c0ff8661171230ec36f87b1189e253c3398d111a9b23fc4574d1193d231564ac88aa989f01a40358685076e1c3a61dca871a421c2458c8687187614045d44c3b8aea15cc5218157076a156c2568c17801e105c5614a4396f200345214b8991221fbc4108893111636844464a87950e1b4c1724a878e121aac51e460f8dbe34845c44495818a37f424a860f11a6229c44b8a870bda39125c4c6df0e122c643438acb876a16fa543c0c51bfa183c46c8897114e210440788b508ae23fc2f1867b02f70a34180834f0d9e05ec6dc460f80320314128855d0a1a39dc3074a7f922619ec4774a599182140c4698a191082203c45a8af108ae23fc215862d0bc608fc1f28914936f21ac45087ed10fd1ae6451885701c22202082c0190e261acc00486b9018a37f408289b7092b27d4407884111a6229c44b88d91182202450c849510e217b445a49f584a233b47068b610c5230ac45e49b78a1a183c4bac8a7112e24461a78301051a36aa307c963021e094461880a31c4a055c58c86df08421ec43728b891e5e39fa082c37f0aba0944407884111a6229c44b88d9069e20244fb828d087621c40bf85ed156a36844608b1d04560784193838707122c6436f8884818b006433f80c50d6619244ce864b020a183c1ce8acb17d21b541b3460f8032187c30746b78626) (ReplayFast.packedGroup 6 0xbc4359885b019a011a359c293018e0b2c65f81a504821aae2a0850911e5071e58e82770c2216fc65581f104ae08a40e381c48c230e941d385be8b77006402785f10bde0374390847b0b761a2c20886710b761a2c208855d139e1574375834d163a09dc28680090d561844115817f1e021f3c77f46ab8ce6156c09180610b4610644ef8451130a22420a8c30d07d205440a782e10ab612a477e4411801a002c3da80110c6610422ddc5bb1dba19c65238b6a8b771c4436882750aba2c743fc84a908c216ec4e780088b7715b427d8b1d04ee1574375834d0b76187c10e8411038a095c0e3c7c9038e283a2ddccab0d5911ee39083a5074e0f6c1eb800d001613543da8025002216347268da4867b1ddc3d24197806e298a06ec197009e037471b8dfd0be2006423d833d00d21b7c38884e31cae156c72c814515aa39aa23dcdfd1c6e1c14642833d9d6e0b1644b88c1149222120cbc04f01ba199c00485ef0be201a46fe81d30e420efc28c8e3708c606cc2ae8b1d196207fc37388dd11a6225c46c86750bfa1a8c0bb81e504ce1e6404a40dd80d2013c00c8689094e0374162833d102a19c436b8196867b014c26b8e20858b013c06e84a700321a2403586150c321b5c0fb8197889a23ea06ec4a700321a2403580690bde17c428688fb0ab62c7471287210ff209dc3688711190a0f5c0d880dd044e0754240847b0a65037628680090c3214cc0cb848103a901b634383a50e1d013e027801901ba01b4135c6590b7501b602780dd003201b42f385e90f521acc19e8791058a196c3558a9d04d61c3a3c8c33d003201b42f385e90da21684570893100161e42359c019009e17a406e806d0d0a0cf4690870f0af61b441c3839d058a187c334811f0aaa15743738a56867b0064359833c8f53191c6b9882b042a24c40058d5f0f16006c3de87a9134f115c0d082f914461794365859919ba2c243a4493187621b0e03086af8a2a38b22ddc713134d0cf619e82c484bf1974334811f194108562cf85ba81bb013c2f3831b0032037432c8713020a26cc51e8a41189e247c2b985750442089427c85d10d861b4436b85a10d0e2c6452184ad19ed037602785e70bd20c6c00c80dd16321b4436986df04be1c3c35586870d5e19fc34285d1042a093438786850cfe1a1c33986df126125ce0a7813f16f124c60bf89310f622e5415b860f869a183c35649319e6626646d04215842a093644b88d9137e21c210ac5d1042a24c44b18c310a5e389462b814f049924c62ae85710ada278c521860f87de3c641f5421582fe1ec45ca82151019097e00c8717009e17a406e8b1904be1b7c75d86d1063625cc5ca893319d9097e027801901ba2c6438b86df0bd23aec00c86df009e0c6c36886b30ba205fc2f489730f622e5410ac55d1261037602785e90636006410a825f01ba225c46c88710c1e26fe2ca853d11091d2e2ca853c8bc31d2c5df876481bb037400c8215009e179c2a285e0928b13242ad4765911a2c5c4bb887a8e97060443688810d9624a22f0c5e70bd20c6c1c3874b0eca26a45ca8a5913520e1c5ca87b1074a0e9c01d86e70dd6187c35686850af617842a94765972e2964406474b8aba113437386eb101a187c1d383a50d5a348436880488bc3136c3618e0707b236042f08e2f147d178658b85e08d5b0d64548425f8cfe191c31f40dd8032085402785e70bd20c6c28c850d103e15c458e856d0cd2097c06e88d910e222d422b85950c1e288c44240dd8032013c18d85e90aba1bac1a6866904be20341df89a904f60e9c1d287b11486348476386d109d2136c2e885890ab605fc0ae813516b20fcc040831901ba05943b2874b016e26fa12fc67f0c7d08561c3804f0bce17a400c86b30e2e1ab44a28e6f13f6297c4078841114e225c46c88c110e216541848dad08ae34bc61488ef1226097c0f18ac5179e0d4410a4a5f870e251402780190e2e17a418d8b9712e6157452ccced1266387c36b8c1093f70e1c2cf85bb1c56185c0f089fb15963aea4fdc80d0b8633b24a2c6ad00321c5c359804f0bce17a418d863f128a203c42088a7112e236443888b50b2a36b422b817b0bc525ce00c89678e2e20324a2c019009e0c6c40f871718dd207e4b187b39862055c712463f8b3e38ac2f9c6170f961742126c0fd07e1031625380c519b223ea0c1c4a715b90416389867f0c92093438440c5933a16ea027c019018a37f40278105128a233a0c0c8bd112629244404105809e26d4027801903060e7408280c51bfa060431f871716321b4c2f9881e8c7f0e7438b85ed1af61ecc5c041818e2e37f40c085ed10da26a4387862d1101060e02789b5020a03146fe81830c7e225c4f588c08c7f275c512835919d9060e41c8807117a236451b8e3d1126242c28186e7084a322c2d4863f05323cc2082c019009e03146fe81050306251638b894511220e744b988af0bda26a4387867312cd25ce38b87b2928b1c5c4a288af0bda25ca29ec2f903420a4c29e497390d626a443f896705f20684339897712bb0e1c3874945906a266422b86730bc618f443f84b18dbe12c231ec293187518ae3428b888307013c00c8183073a18f408287171b2a03146fe862b103f21c4321c9a90e1e2214316c67314e918ae00c839d0a1a1c5c2f9c9fb02bd060e0628019009e1c5c6ca863d0be6)) (q (ReplayFast.packedGroup 6 0x64047831b009e17d4273845f0ffa0cf427f80450da604fc03381470c3e246c5338ba4828f167c2f9413f8636013c2fa801909ce117c3fe80450da6167c2e281470aa615542508271174a182c09f8143038909c65368062828f17d4138859f063611ec2bf8147028a052c0e283e90ab6182c6c545c580163862022c7090e220e9c1d283db07ae18fc022800b0b8a3ba227fc15f0e421c3c31f861f11ca276457344e78b3e01ac253845d8b7607dc30e441189fe11745a6433d8032013c047831b067a1c843878709103e1b442ae87a915e50cf6208808f0032013c18d84e7067a1c44368880103a61ea43e448018a1a0c6c23887c90fa330d43ea89628f9f16545bf474b91ae220c3a5886e8f93157472844718a1a1ea461a896308e219c23d4c571163a2e945f782190c2d0cf6286881f074e0e942b8856d067a290a273c01908220efc047804f02be0c6c2fa845f09ce1c4436887a90aba2c740c889cf0ba11ea6038896303a61ec40878671073e387417889330fde2254445877b96462aba338c8011d69044618d804f0221139e047831b009e006440f83a5022315740888b1c8823023c00c804f02be0c6c034806b03a615742b88b1d09ce1c3c1c383b7067a04442f5841089cf0064047831b00d2074c58e85710aba01ac027815f0e4204442f584e70e221b4472885bb894e1fe2273c387067a10463738d451d2a277c3d88ed4867b2e9431f415f8dbe321438841118bea064413b86eb0dce0d3430f80dd97de1f4204dc3a7152200340058d5f0fd21ed41498b9a811f037402785f10366006404d88dd101e210446988970b1a023c46081110ce62f9c57285dd02be0d744df415f91a616343398ae511ba1a2471b88d91bba0b140718db70bf60b040d4833d0e8d04462c6870f190a0b12047c09b11a6163444b804f11ba03742f881b30bde0064088867302be0d74442851911a61634420880f08c62f9c57285dd08b2278c0d388d31082203c04784350c6e1e4c21788e286bb1b7c38682551595057e339850d112e234c40788dd00d21a242718e3711b2156c2a98145025215740408cb10bf617f45f3874707f2280a088c50d0136234c2c6889701ba013c2f780190e1e1c241c38c850da222141498a79103e15b40888611114e0bdc495885b0a862f34299411191a6163446e835d1c6e236433a85fb15061a84247845109d2139a04dc04f013600643d4815e813700640af86d1009e1f2447685bb0032013c0af86d10dbe1f24476868b082219cc2f8809b022215743384111877e06cc37589df11221fbc44a8821104e038c3e786a3041e2c1a04dc0190d16013c088855d148e258c091809a822304443bd48ed8032013c0af86d10dbe1f2406e870f141e1dec4768dfd1d0629e42ae881e941f0e941d3841091db1dec476815712c6157408848ed882209d454f8e2a8f9301a413a855d0ada3a0c344835d894e20520afc0dd009e006438687090ce609540af87c90d12283c1ae83a7001a23b2507cd25076a23b23e4ce3713ea1b9c4d487c919da28dc7498501131d057e00c804f01ba1c343848255141e10441d3815702be258a507c50d0d12138c71b891b0aa527ee5d4889693c70a4c542435d86ba1dee41a88d1112222844f8887e86bb16341ae83910f210d7644a88f91111057e2ae8ed102231b9c37588270c660d4c45240dd8222013c2f881b30e420efc1ae8dfd1c6e037446e88d3112e2364460867501c6377450c85fb0bfa1a8c3a381e302a31dec13340dd809e0d746fe87210222037400c815f02a2172434880670ce61f2428085130a2a0a8c0c087b112a91f2671b86e70aba3c9c7068ad7146d057e71b8dfd0da61b7c0c086e71e4e383433a815e86bb013c390811101ba17c400c87c90ce61a2c382870106ba2374407884111a6225c46085bf0b1a2b945f385dd14f2066422887fd0d6626fe44282931652069c281845911de24ec53089278c6e16cc282c2090d450ff62c682c486bb013c2f780dd022200643e4868b0e021c1433987210be2141452388ed124e0d7479383911c190d7623186eb0dce0d6c1ae83fc924f33b475c48ed801620ac3bbcac10dcd1416226855d0d1619cc23186eb0eee0d741ad86e70c3e32cc41583fd91da20d446885050c721cf43cb843107fa0fdc2ee48ed8b1a18cc572879103321aca415c00b19ea1ed23e4c04f0e42044406e80190f92234c308858d0e221b7c16247c9809e044406e801902a21ea636f87770f52163470689de8f531ddc3c8839110fe292445d47919c3623b444147779122225428b888c88f7128449341518be211ec00c4111809e04446fe850d0bde054446e88d311b219d456b88d911a6237471b851908c6157465885fb17ce02544a587468b771a4403385ba8ccf38dc48d4151809e044433380091c6e14342f786e70aba05422ddce37123609d223dc47b0e21044606e804f0bde17c400c87210b76234c2c68a790222071e2868151949a258a088c61111a6163453c889711ba0efc28681b3163a15b40ff827709f6071c339868b0e022b942df8199011e22140a886b30452086c484408f91a616342ee845915ca21044078293034e24ec4798a1f0a160444054808e8d670c3477e82de838f2c7430887110da21b5436f87f9110a12a423081c7163a1fe42a784a9112e210428687df0102) (q (ReplayFast.packedGroup 6 0x23941f1846b8bc212ea1f1c7b10ce622443f78895104222342c6888910ea2f5c5f3892117ee2ca41e68a1c865b011437a80190e021c1448f86570aea15bc2ae868b0d120f8c492828909ce11ac196858d11410cb614f8289069e27dc1968efd0952242462d855a88d701142b786f500321c04382891f0cae00242ba855d0d161a2433983e3124a0a7c2a889f7065a247c32b800908d63bf2196c00d06591546639846b8bba11443fe43e38db218347628a52854721ec4e8884a829b011400c814d03ef1c545c2414d80320114151846b0da615ec38885f3070e1b5c0fb87b111ca139c1f1861f11fa1bcc096814d0c1d0f8e37f8617069a317a0fbc5f3070e1b5c1d981f70c3e23f4379812d07c6183c180814d851a05321f1c8910fde20841f1888c829b1b5c1a783cb05720574051814d021e1544346832483ef1bfc30b821b03ed17ce36b891f0a961fe2235c019008a0a8c23587b109ce17842f98555021e0ca41a686ff0c3e23f40968a710c1f22843f9882507c622722f9c91f0aea195c27f8f3d097517862738c030bc22e6c16845e1973621fa2e2c05f0712357a27fc7090e221bd41c384ba89cf22445cd888c88d7006402282a30dbe1c24388838707660ed4235855511f6043c02f8a71152111ae1c3855d123e1bc437a81ff08d612ee25d88a1175a227225dc28d13ee0d3c78b817f064e09644f0446b91221fbc410888d1112396c7078b9f124233141808d3319dd10664fb832d9d821ed43c5801b159a1fa218fc34f11490a8e286856f0aaa09d45238eb4838b059c36e85d115aa01440c941678db216846b4411194ba2222076c4e509c61064032409980d2019c348408f9d6a156a024c68916a1011604c8045009e006407680490b921a44047816700ce044436985130a2a1c34728872105460cb2088ce510aba3c9c51b85530c460c7a04bc09715b2156c2648554811f0114027809900921a44033808f0636074c3e488dd112e23642ca8a830a722ea2024c04f01da02640228673011e01a427181110092059e44b88c11d1a2362024c4e30ce60c6c0b380490a0239447938ced146e2ccc2ca89550c462fd2024c55b0aa60514226805709ae01220b3c6d70f92154a088c31b0a1a074c2ad8571025202043e488dd108221c446c8a830b2a36b4633824081db0264047804f0bd60444022804f013203b43488067011e17ac18d81d3027f157474440ed811e17ac04c804f01da044609f8de681db01ac034808f0bd6026418d804f03a6157471981111bcd033e2a38bea8133023c0b385eb008a006433980ed101e210444b887118ce026436f87010e0e221475d864305260be44948cdd071e1d2204cc0450ce603b404781670bd621c404c8c6700321a2434585bf112e2104067888505260be40d08929059617941c78f0481db026404781670bd6011400c868b0d12167c18d80ed039617443e589091e2601840c98123089a1552067c0cf0a263c4a067c59f0dba3bf4523844d019d03b600685c48133023c0b385eb008a006434586890b3e19cc18d850d038a02644078841112e16fc43880ed0dbe221414981a105f229d4165897701920cf61c7833c81db21c444b88410dba0a2477e8b95110a3b4c0d08a75071e179416585991e09026600c808f0636167c02286890d16059c2f5804f01da026436f87010e0e072c2e88c8f0a1a11ac2ae87d088d7203430786ea81331a2434580ed038a14342cf86dd1dfa2e540e5846b0ba20e9c0bf8061024602644b1815b0aba057478086e70b121a7c499847190c2340443a41c58a1a033c3298bef04322422076c59f1522002c0768ac682cf0064047831b009e17d420e81b3008a1a2c344867308be1ff40b381c50b7e22d44428b3b076a3bf436f80c314a5059e18d80190d121a2c02785f5083a117c3fe85c500c2145409185550aba059c40641cb8c3e2e9430286e7023215742ab416780320e9c18d804f0bea051c2cf86eb0dce0d3430f8d8b0ba2072c54983e90942059c02b446b8e422034386855d1441033e2548a47019e32ca20ec50d1d4a051e0c88bee808b023c027801902be01140a3841d0bd6385a20ec04f008a051c6f3431f891e1f3a0a3c08f0636013c0a385f5063e011400c804f02be22140a3887105f2068444b82931082203c4608929071e140c16580c90d9e0cf62cb859911e10c7e2cf87a908e2074a0a3c0450032013c0af8885011e0c6c0d985eb09ce117c0a381c5916a115c46e84f11082203c4608d19018e03246f1846b083a00c447987331746178a0a3c59f0f52258c33881d2808b0064027815f011e0cf402285eb028e05f41968b3919163bc437381c506b613046a28e95063e1d2c4e28839100e21b40c084bb0e790cb67938a370ac23b8a0e2c17d0dce351474a82930bc105f66a188950cea224a0a3c019011e013c0af833d008a17ac0be859f0636071419687110da613fc2ae8ced0aa6155452384a1028e019c66f8270828f337c0a344ff8b3e1b9c30f8810865b0e9c1d2863f001a002c30f8776838b0cf4027808f00320c6c27f417d8b3e01a403584a70c3a18540f0861f174a07141c387110da605f447d41c58dce15746768e930aae0a4c087832c808b0cf40278045027f39447938b8116ba28da022c08f0636006402784e708be1ff419e84ff008a0e9c1d285c4808b) (ReplayFast.packedGroup 6 0xeea193c4e3095907ee087882304360e1c52940cf808a0064027809d0162033c193851f03f50a1e45288830fda21ba0fdc5530aaa0b944d9831b09461b44381854b00a6014408c811d050e07ec23784ac83f707ec227454b92ca1bfc2e8822506f9128e2aa810f13661c441c384a31d39147e1938045019e15540878019009e0274058855313661b7c2a586430e22113c1c3851d09461b7228ecad51d96014c25644a38b721bfc1a6847109030a341944471912a218417e8888864f006406780450aaa043c027809d016226cc2f5832707750f8e495885687773794514839f0712086a193c10f13661b7c15ac711070e086e5148a711bc9033e00c804f008a0274058831b0406086c48f86650ade15d42b989b302fa033c36885d102fe27dc452886310ee385445140cf862a17d418d80190e2211ac27d80cf16b2156c25685a11585033e00c8711001e025c25684610ab6033c58d815718c605bc24081068437247c33285750ae626cc36f854b0c861c2452182850dea106406e8ecb1579080e48f866513660c6c2f581910ba21b4438487110dea0e1c6f680dd04b228a478b8de481d715bc0e940b1809e17c404e80b10a1a1404075414d8a2a144c72b8ece81d737f478681b30582080c6fe8ba88163013c2f8809d008a006410d80b10e2a0b9438a8b69077e06cc2ae891f07760de40ff8673094603ac30f86f881d737f407582b50bf617f435184b303ca3aac13340eb919e20e440380eb117902c6027809d043602640a683270aa6123c13a80b0864f0534027809d008a15742b783bb064e128a0a6c04f013a086c04c85f1008a006436f814d0aaa154c27185c90d2239d43e683e315a90536160821b0ce6013c2f881b3013a01142ae856f077637f40a682b5193237f41468ba908e20c041a782b90a3a22ec3fd8ae5067b35240bd42b59c362ea2159c8bf114a329c42c420391222254410888d11260534310843b14aa243c5ed80e3030a1dc20c0c8a305ee2202058c0b11bfa06043c882b313d20a4c19e887e816337f444888951126188452a86750162080c2ff40e1911221d4070884c85670cf445d422f911a383c29140b191221fbc44a8821111a224c43a86210cea2ca407180b08437013c04e8dfd0bde011400c82b31dce0b942aa8715021e086c30387b111ca08bc1a686ff0c3e0ad41a789e911390ad63d88dfd112221d470785510b660ad469a422f91ca1ec4117888d1cda181428f82b8845f1ec411743278f621784193455191221fbc44a8821111a224c44486210aa1181e36f854b013e1f4c09483e396061bfa159c09d1bfa013c02280190aba15bc1f1861f0de21c3c38483bb070e1b7c3d884a30c0e1aec57185b3056628fa303cdfd17520fec4f484ff8ff620b4556887a864f0eec47284711e2e0c9c12e860711050c9e1a7832688d701a474343e3808a00641f18715135d0f8e022891f0ade1574027809d00320f8c116864311ca0eec23887b10aba1814235834f0dea2574193c3cb1c2637f44fb82b9026613fc5d48791064e021c0f382411505190e36f860f87661c421f1c0450aea15cc2b7855d009e027400c83e31486152c47283bb08e215742b787b10c0a15cc2ba8a43123e11ac1a686f50e1e055c2ad84ad07ea0e1c1e587b11bfa0ae4099818117520c9c194851d010e079c08987fb174d06066fe81808c0b22443f788951042223444988890c4224842a8cbf713cd152e36f83b50e210f8e022891f0ade1574027809d003201a41f183b70e1e1bd423583ba88e3229445087f3104a227423888a288d7128c3d8846a89ff233c4038f411179128e44887ef112a2084446889308e32b3452a441980d2003c25181290ab50f8e027809d0be206cc2ae80450ade0b040a680190dbe13fc48f433d8cea05da0a6c8910fde225444688930cea188452a80e3167a06145728921084a285204ec045009e02742f8864f0b3e0c6c2e887f10c3605342a58c51044a064a0a6c045009e02742f8864f0b3e0c6c2e887f10c3612840a6832d98a21554112814300ad0536022804f013a17c400c89b30b3e193c024831b0ba205fc3f886170d1604bc3398909172e247c112892500c23bf4040814d13ee1fcc412886310ee241c19e8a74829b2254430888904ca11c2097c05f13ee2a4204ec0450032027418d864f0b3e051c4d985d1123e32cc0bf8c5106fa050c2aa85150fce27dc3d1409d808a00640fb8019008a0534344868b013a143419685150a261b6c36985010ce6013c2f7846307c610643d888e500c2017c2e28d5f025e1e2c00887b50fd22fdc5f38d6b143612ee617808888331a2420c88fd0c0a155c08c8143000e1c1437d44198dee1c1469843e38ce606cc44887ef104222342c6888915222b9418086cf03322f643d88d0510990cb628685150a2615743d184190fcd04be02f85c514e1027600c814d009e17bc022812f05ca155452385530e02043c30686050dba002437f8289013a0d343e98efd0436139c117c5e10651086e3ea8ed6825f011448f865703fe15d42b7855d0032053434586890bee0cb45ce834d043624241f187b111ca139c2f08329064e0adc15c8175010a04bc11788a10fe6209444e83cd1d7d08be1e4822f0efd0f8e36f870d076a002c02f841915210cb6022891f0cae07fc2b7855d029a013c37a832d0f62)))) (q (q (ReplayFast.packedGroup 6 0x15cc5ee891f0aea23f40f98586866f0cdc36d8ddb0caa128473486fe866f1b746ba83370cae1bfa240c481023e25942e586ff08822f72240c557082a131c24040ed89c6156c0938ae101d92ba6270848295cf16840314ae18b42019256ec801087201924c6c2a1131921ae457887f13fa21aa56cc6d50da207d4586497d95a225f42aa4ad78da619042aa4ad5843a08a41a44ad1925e07bc5ba8062959b167c0f98ba50c352b2e56385cb0996015a563c5cf044e172a361c6c30387019c03481c29587201c41c8914957b200c41a891495730bbc53b4aad84e606ac0ee4aa39146275c4504a9f9e7e0d223f4c5a10fd12a662ba897a952f272c44244cd8916122426684fa95171da40c7490589aa0a0a432c55b120a15522a5c6210a962974432444b8896220226cc6ff09b22f72503c2eb140d2a1643f88810c42220a539c49d17b929b62ba891f12ca06442e6424984920772114c229070928be74d8a2e94d31bd45ee84a116d9161e2c38c6c94cf072445d88bf118212dc4334a6395160b1a3ebc65b161d1a965b687d68013174400485cc8b0f153c1a343cf8aba0f241e7834d0b0e1a9437f4a618a060a2c17586cf05721d242cb8599194525be26a800d0fea357c4b78ae88f731ee433e4a5f99aa07e252cc4f119f21a9a52bc7250f2610c206ecb8701ba2f72529c63917c91eae3d58912902f115c40b40e582c600b40724a4d94d2319251ec25d0d4528be65b86f6945b28840608a1d943a0a840938d5094470ebc1d880c09443019c0e18930943f0ebc1d8805e838712a40e14a1d8d1607d403185a30952187219fc33f0c31286e6bf8a0e942b0ebc6114a0f8b1a23fc2ee8be71ba5283603285a31a25280e2b08bbb1a9d27ae06487251919278648f8554848b077c0ed8245036127762cf8c6a93a305dc50c8492937f235432788da9377193c332895d8f96185a2a5c6750a9518fe327863e8f7b002c00687bc8bb31ca42ec85408b2709dc0c88592833b02d40ce4929973e24946948912924b18dc0c6894c8f5f32243d7483b806e20ea415c1231055147677e851c8eff0a443bf40d3853e034a484cd9f1375241e16480c91b9505ee010817a920718dc70848f582c22a8a17fc2ff1a7d23b66108a6090b332645ff4857824e277241dc5431df1080e01282029057012453641a38b32068a408c00d1055147614e851c8f53167c3d446b38e26313a1d0c3a10d65200672b88f48fab14b478747d38a2637c23e8c5951b591f3667081068f930c04699477f8a0e2c123bbc57110751dc60288b928e973abc52340d38dbe034a3a3c51117711bce36f8dcc808f144402346bb8a1a2a62036c71700d91a7e2b78ed6894b01ac252469389661d1a00ec22900391a3648989ed11de068c39245938626164a338c50313a22fca218caa9086119ae1048211141a16143544563816a158c51f407580e601d41e846518ba6173c4b286d70b4215d432887be8ccb193c60d433d86020d3c3fd882d117a2c4c19e890e834719e40d185de8cc719e46a485de84ab1b7c12a4607815a140c5cf8b27030a3d0454b45e18bc22c9c0008c068c0b2e7c59389ed086a17fe33d81a712d9085632382148bc32e7c5938bd113cd16f604281ea86bb167c32785cb06ba17322dcc34f08d1154644e885105ea21ea1bec5510dfe050c1be4551899619aa2a5c6211475147e3638b4f09f1128e06e86591345120626585ca88e3142c517435d9d420c8678187cb0c350bd614982f514590a1e1438894850b003c28a83270ab50956384868906b9094e0348eda8437018403280631485080e015806516f907ee33a88da838b22d42158de28183002c060416789c202c2088c2931731037633185730ded033e1da805e8163154c55c855a813b291c5af4045809e0274067814d0032033c3698711070e15ec286804f008a027428086d7016226cc18d80dd172e059c0e2861f0222094c0538254822322544498675022107165cb86ff0ba20d340bf8aed08e1059e28a85130dae1bc42e8817f1cae392c030812e81bb033c00c804f008a02743698711070e1b5c05889b3063617ac101821b0a96043c0298e570829033e027809d019e026400c80dd0aa6138c2be848f008a02c417287010e0a15540fd831b01d619cc4d98167038a187c088825302fa29743e788a282fb386c05388d682232254088886081bb013c0fd8019008a0274058831b019e026407589b301ba059e0be8b970f6237dc2ca8ba913d2142460184fe81bb006436f8045009e0274058831b019e026407589b303f615d448f81ff0cca15743398b9701ba1b742e8828915aa05fc2ad848f02ce094c14283bb056e0c8479243bb93ee228a142c25513ee2efc44e425591ae2f24451425390da16542514167911a24841dd40dd83f60064022804f013a02c418d80cf013203ac4d985730aea247c0ff86650dbe157433985a10b7a0c9c2ad810f025202041dd80dd04aa094c0b340dd850a06b406e8167069a0e1c24044a393d6219a1ddc7ef112a2084430888d1126396c1178a8318ce2aa405a890283f70064022804f013a02c406780990ce626cc2f581fb05ca15542a987050e02043c24784e30776001c3e686ff0c3e1a4a0fdc019009e011404e80b10bd60c6c06789b3123e15cc2ba86650322174436886d90b420c9c2ad810f03f6) (q (ReplayFast.packedGroup 6 0x15b458e855d017e04cc38b827b13521ec409f89cf0a3d04fe38b8841116a236422b8595139212d2099c80d108222d446c88a7112e165422b89990bc619ec0bd40bf809a15bc09f807d809a2c742b680bf028215bc1ce86af06de15746f381330dbe057c14e824315621a442a784e500ca01f47414141873a013c38b827b0e1e1c3434286d509f211d4363413386de0c741cf81411bce04cc5c68237158d04ce178828b077e07fc2fa827702662b6c0e68bc107c616241898b2c839b14ec4aa413380e204cc40388b10ef6235a099c6eb138a1b9c1b5880b116618bc53f8998817f013405f856f0ada2c742ae850d0266013c0e68387075a092412f843d06662d94110c12710ae0a142ad84db0d82085c110899e8667229c44287df092e281c150812710b6030c02341cd8d5e0b8c124843d195904ce026856f0a3204cc026856f0e4202fc2ae86af0e1e19cc0e68237887a3c8a05fc04d0ade2c742b8855d017e08dc1c383ad009e092412f8ac70ba616841a081910432267c17942498492272c5514237809e1abc11b82e385821b7c14e873919aa1a1c342812512dd08de11b86d10daa2b1c6fe824900e2272c4518a4f114109266fe8d10846f1c4433981cd158e168465641cd9e36253c4588959119d02fe026856f0aba02fc6f24133870e0eb409941419c6e1b9c6f341339bca239411b839f0042379c709836319ca0a2c50381a705722d5c0998083176102fe4e58de6809b050402780bf0a1a15542a981cd009a1c5c4d48dc500f21f543ac8de9135a14c41ea827d07b2152401d810280f314342aa87b30e2e2d6428685550e1e1a144b981d3186214bc08c8c5701fa0e0a026c1cd009a14342a98c4b0eb2136c263840916de05045ac804f0aaa043c1248e79070e11ac28e86dd08de01e408e86c100ae096413c8b9716a620345aa8e1f0dca0f2444442498da21b7c11488e50f620ad44108248856b2d8454d89508493222c449887508ae16544aa8a870bc508a64538885112e0e245a9404d82822d640e6804f0a1a15540878911009a0e1c5a98b5516fa0942026c14116b2143402781cd122215540e98c310a5e028c62b80fd12ea01343d8822904a101366fe86df009a33fa114c4210dca27f20e6c141009e14342aa8553023e04941dc81cd0e2e0e74387870d0c561b4456541cd8a1a154c05f8555024a113c08f892f0282013c5ac8229186214bc56580a318ae03f436886d9039a2b8401482e300be16fc00a88e51b0908a60a08b590a1a154c05f8555024a113c497846f03cb208c02f4141817e14342aa810f0aa6050407d82490452106c5b7815f14520e7c1f8883d1016235c46e8b9b1ca215940f181e50ace2452114c50d0aa6155405f814101f609240228b9503a6026408c8acb0da2207c3884141817e14342a982290e420ad40a08b6f1bd23af40af83b682830ad402282290a1a15540878553091e244457b814102bd0ad605f850d0aa61554124c92f024a113c79142379a5a0e7a114c50d0aaa043c2a98229008a08dc4888b6f056a131c3688f0b12ca015c37f82250b9908de6258b9284532da405f850d0aaa154c497811f024a113c3cf8229046e1c0c19986dd0dfe25942d24237889e0d0c5ee8499142508a619c89430dfd02fe286855300d61d6403380bf03a505063398236817f02fc036850d0aa601ac3ac855510ae0e94618852f18ae03f407b8a7316ea3c8a07dc71516d102fe05f804f16b214342a9806b0eb2019c2aa81d30d0e01ac1d7811f15a21c4436a834304520e144a2826f169902fe05f87210a1a154c035875900ce074c1d7870d0dbe2e641cf40bf80d613f428685530eb2019c2aa8ce70d3e074c051814101262b4405f80fd01f6092426c806284930ebc033806b1bfa17bc59b86730afa09242ee883308962c644358d7110d92cde38887390daa2cdc5c54ba3823a018a488c50d186214bc2a98549017a02e456585a10f4624443f349fd91ca0ae2436c8b113fa21b21f8c29307e22e8c33a8f1c9747378c5998329155e22c25cdce3b11b90fc61ac8de287070fb41c183f0973323946f38de505160d8c6d54b959c6e28a45b08de6972728a44888de497170e7c4728db09427284c3de4b89912e30744534b8791a62fec4384b858246219258ccb1917f92e0645382f511092dfe286855300d6019c3ac81d296fb1b9470f8891144a224a5bbc709074a1c825b6c8dd11b205dc46942379c6e08dc2fd858f11a228ec4574b5f84a2391c4694b598e2636525aac42116a7225c53888a696a31bac44288d31c821f12539c36f04da0fa226cc9650dfe29cc26c49cd93ae27325a6c4f90d812cee4698e3f1cfd208e2df83631715014e05884ad10ca014c41149318a1a003c1508127126203644978b2b8a56028206bc3b1024a035a58dc50d0d3e1abc68b4b19846e1a843518e39193631e2585ccd70999017602e82e6960f1434583444b889621fa583c689094e060c2ad85a3190d2c16005800d004924162cf8a6e8b8b17145484249920a15f41244b03817214ca579c3b702ae156c60b886495e3144c254882e8833156c2a981450831297e52f834a953b21fc24b8854952f07cc326861690af049c42b892e882b2d5420a894580a62d4a42bc94515391b6e43b88851d262a5a0b8ca9f10ad035e06b817102b51956145887e8b0f) (ReplayFast.packedGroup 6 0x13142708483090a17ac01c4203807604fc221850d02b214cc05180d3043a15b442b83190c3e3a54178828b081a16841014385801a080a0acc13f0076110c069856f163a15c42ae854306660cb418c81590c3e1b4436a8c810ba217ac3f8822518ee0d0a199c03b0a8624c2196c03b08862b844004319807604fc22180d3123608720acc73b01321a442e4815902da1c3456387210bd60c64539421d8ade2c7401d84430a1a236446e85950cea08744388a75110a1b7c14e83ad0dba1abc2d087de843b06442f58ac70ba6168400e821d1e3d034e2868555125e047c06941978762049466a413f84e615bc2ae813f04e615bc2b6850d032e0cb436f815f053a0eb4526870d01321b743908be901aa2ac41738d9703590cb6139856f1c6e157401d84630a321b9c171ce3711b22374420880f11a6221433a8ae50d42285c0d384ef15d60fdc6e84197807609cc2b7854305c6065a17dc73b0daa1c3c1a1836f0e410b8e139856f0ccd065e46e88d90cea38dc0cb84e90d41065e6fe8e37170e065c57542d18f8a2212139c50d0aaa047c497803b132a034a136ca810cea28020acc5a11d65055e71b85fb1dee2db209fc41b1d91046646c858f11a5040e43f82d11539034e286852f0fc230c2038c84b0e9e21da026ca97181900ee02680710cfe013c13681190a1a034c034803b0e221b4404e8571163a15b44ce84f9027e185a01dc04d00e219fc027826d0232034c03481050a1a0e1c3a583a702a6055c1da81590aaa0b8c2ae803b05e60c541f380b9020504662cf8647042a13442e686170d821f2c13987f081a7034c026807104da143408c88fb018a157436889671a41046608c8070856b160c672411984da013c02681050cfe0ad42ae8571163a15b44ce811909f228ac38b86bc8233013433f81190e221b4465542b58a1a291c68781d2823314343a582471a1e207c2b8856d133a2d32069c04d00e20414136804f0cfe22d422b82b500ce034c2cf864712ba1732069c04d00e2041402788d3130204640cc8069009a041433f850d0ab60b8c254887100c206840698884823301c4136804d020a19fc286815702321c44387899d18821b4438b86150a9e25d2171c50d0ab63284622864d04f21b0215ac04d00e20414027867f056a234c2cf8647042a13442e686170b7e30cc3f842b5820a22d422b880f10821a5c2fb8959130208fc3dc426d809e013433f8c0d160e01543268a9709f21b04368827918ee1c4212ac3a70e41072e06382fb19a1060e091855a8267167c56340eb89e208341e18ae517ce08c448a407184aa0efc0c180eb008a04cc026850d04da0ad4339832d00e20ccc0e588b3111632341ac8b6113be1d0c30f86330aba22bc2aa859f0b9a043c0bf8e1f1c761f1411c8392839719cc0228519039601c41718f011bfe23fc4ac8b610b1623442c089a485c7322c27886a10c720b8a1c1c4f108ae3622171c45714020b8c23341cb8ce6225422b88ff12b213c4233858b1122106c0e585ca866722d446e845711fe2564278858b1b12234a196c673008a14343de800b001a16fc417801108ae183427886a11b12204215ac18304da0954075804502660134286815f056a0ccc1c1832d11150e0e2868383065b0cb44ef438380e2117c1df889508ae13c4233841b0ffa2dac2ae8b1d0f5207fc37588e7104e22441b581b31472038c21489928667011415a807108be22d444b8de3110a115c20d87fd16d61ea4469858d0c7a260215aca910b7e357c3568b610f8a187c408817f183509b6026850d11f6129c20c856d082109560c180eb009a09b433985f70a1a01c412a88b3116a226c4458ab5191a36741a789f719160a342ae875b0e7e15547a6810f03d509560c1804d056a143412a880d065b157404e4255830603ac390804d114e225c12a8885051a0e2419642b58266060c075804d04da1a24022850d0016017c54885bf105e0c045b0860d056a2042136c18301d61c84099804d0a1a057c38787b1070e0edc0ab85550aba2ad4406832c81d70114026850d0ade02740754183826601346068055039a060c1ce836f0d861abc1b38b070daa00340bd87bd0e761e2c33984571402179449d8b108307013460681cd0266060c3398689144200340bd800b00be005400d87bd00e228045578a808307013460681cd0e42014439d84130e1e1b445d28223044e0ec40c185ef160a13540ec8c76839b15bc32b8e5c8267013450e822d00e204cc07d81cd116622d43fb8d4b11150736026868b02660e9407d815f00e2287411681cd04da202c44a8f011106322c1ac8b610aca23bc4c487c484db013434583a50e221b4450e83330aba2c741368cab03e2194c12b89df0332260c4484333809a287403389c703a507360338de308ae106c0e98b1d0f5209b40f888d3039a095a099c071009a2874022868b00ce01ac075872102be04cc384870f0f621b441c38e2b0c3e0cb45b087ef112a22243e4845709e228e43e08cf9097e119a196c071114e203c6f18ebb110a106c20e8a81083e234a075c50d0ade03ac5238d0f088a0cb433242e399122d8439e86330f2e10ca124c715172108de0f08e30839b06644c0417b92de1b7c6af41418c3204fe10b86c0826722cc45a88291136222c3de89f108fa21e205fc6df0e2101f61d682e2809b01342b7807d008a))) (q (ReplayFast.packedGroup 6 0x340f241298a1a154c2aa892f024a113c04b84ad00562c1427b8b70812f13d4574402980422d6401d804f0a1a01ac033868700da08742ae8571163a00a43218129001e025c4328e2501a603a433485d303221bf2069c16f0a86034a094c029043a15b42b8806700d60084027850d105e12b420b8acb007600840278687043a019c2868029105e15c409481570c8615740368b5916be088c074c5ad04a203a2111c543197500a6010821d163a09bc2b8855d00da1a1c01d804f16b214341d7873903de1c4412b86d10daa06645638159069a00741a086c100520c5c58d847f03be2d42014c5430a66028c014803709121f7404a41cd806e07620d7c03716bd040e3d8822904a2040c4718b7b1d861b945c7415f820e1f6401b8314826709441c38ed881f70c4401b8aac81a720ec18a8106805337f44728bdf012a00a45278e4105a1025632a8b3a8053304c40c402181f600a404a850d035e00840af83850d1218340c1800a804306bc069841b0076110c07d8095005204cc022843f0a1a073433986890016048c18c855503fe15742948b0b05f600dc1438021065907360d780fb01a600a404a81cd04463a8c2ae832f1639088e069803b088602540148133087e143409183190aaa07fc2ae852d05c5073604a8133007610fc28685430eee1d1c05c8057039a1b4438887090e420e9c1eb83dd0016041c25380b0839b00ec21f8443012a16ec40a800b0a9e033402386d50e22095438441af81a6106c01d844301f602540148133087e1a2c141815f0da21ec40d781cd0446187c471883506f9088e4158cab194106be01d80d308860254345843f01f60a0c368815f00d613ec0148133008a150c3bb8d7d00ae00dc0f88cab035e088c12b8245074a26dc4484133943a093207dc0290076034c21f844308360254286856f0aaa03ec04e892f0e8e09d4049811d1d4631ec47e868b08f220ac09986d10c1d091620d858d14f209141c9c0371af9091647185b5031609121bec8d110062154469887f03963232122c8710c6621ba0e6c895112e25ac4484133862e2394099861f0dfe0d3458a8245039909de0ec81db04ee0c5a18ccf1119410bee17d858d0b6a211c4ef8e40805300a401d80d3088610dc20d8f20805300ec069843700c200a20e6c84315da040c0c5885f10920bd443140298a1a15bc07d855501a600ec21f84370886106c04a81cd023e1ddc0a186ff0c3e03540148132839b015c0e681288053092436f87a300521eec3cf87e705ce0d3c4fc413391c6040a074cb81112d03864c288d281a7087407080950ade2c74074824d008a04cc01d8095043a03a4007850d040615bc070824d008a034c18c837c81a714342958c570ab6129c26280d28633025410e850d007603a4101856f01c2093458e81ff0aba19cc34483190016008c091855b0c1a0cb41c2c6df18c90df604a821d0a1a00ec07482030ade03841268b1d03fe15740af832f02460b8e0af8081050e0b8c0108387065a1c4438786d50e4202841df80c306fa3c044ef882116450df62ed88410d562212197c095049a002c2dd86d10e220e1c171c7b105c6277c426849710e90b8e42d8d09110909365838a210015080e2a18b0281d3025410e8b1d01d209340228133043a143404a80e9049a03e4070856f0aba080c1718673063211443fe8060865b1ec41968f010dd6277c64c884d10ea22440e5836b12190cb63d888dd1082234c44b885b110a072c5f383051b450c662ee858d05f722444ef88d285c708742ae856f01c20934286809501f2080c58e8e8100c10a1e14289df109a21d46cc8a0a850b216c5988884849b025410e80e1163a07fc2b7855d160e28840f98d370b7e00340bd83050516006c008878b018e2d044958729197e0e1c0d082fb039631d433987830d4e349c13340e9843a038404a856f0ada2c7401d850d0a8614cc1268045120a03a407cc069094e20ba074c045014613ec6be848301d200dc07c845108c21b14254874b035a1fe416e86730f62261444888d306b239fa126c09500762c1c510838481c302542b7856d163a00ec286806b00ce287434584fb008a057c070824d001e0a0c36886d50ff20364230854f1656120a141cb770e21093604a8067143a2bc403140e1808a00ec28685430a66120c05c8af108c1034e2308482813f1ec447280e11982363204ac0d3013e00ec04a84431ce1027e01d80950886034c3ea841b0a1a15bc2aa80fb18f6154c5bf846508f211dc3ac837d00d20144094809f0dbe0c5c0d88e6d02060a0c1438a171bed025601d8095038e15b458e80d3008a2b1c2b8850d0b42086c36c86d10ade1574126815f064e0a14058810f06320b9c171876a86330e1c1d18e5116a50b8e368870d1b2e1c82126c03b012a071c2b68b1d01a6011456385710a1a168410d856f01022b1c368858b0aba09340c885d304460b8c33987b10d9e394442087c711090b8e38487110e420f5c1d281b103ad0936728824c82af13842078864812b08742b7855d01a600ec231851905c6057c3398dfd0892055c349894b01290b8e23185191ca20b8a10ec1c70075080e006832e82b30ebc79d413f95a235ba069c03b027e110c069856f02b200ec221850d0dbe057c14e83ad0dba03b434886af15cd056609f803b088614340ac853304060cb409380b90ab6) (q (ReplayFast.packedGroup 6 0x10d43b0811302660a4c4bb8153029e27b20a9c35107920804192414f8082157c613817313ed05067098cf912260d441e44133912a22445cf8c25122619ac31b85b28253162c4f44103869a0bf2065c01f019504064428e9312d100e62a380390b3903a64aa80d9947e035e15586ea81a71e4444a40bf8cea22ec3108a55142e1a8c4878a0f041206d43cc8266813f1d6c366850b08e2079c71840978a06025c4498c2b11b1025e2ca89fb012b1584406407d9752222203cc82d117a2c4c4608a4f117501a644e888d092a22ea029c8bd113a22ec50288c0809b116428182eb19a206943c9824108623002023c89d00770cf4446402b8e422024442402982fa2252012c607057100863fd88bb142e19d450d4015804200a433f804f002a15c458e899d004a1c5c0344025802a2c7401080290cfe15c44ce8e810aba00ac01d804f16b2009402680611d6a011c388838702a60ed441b83e70a8602e40af40478da21b5436f861703621f2c10b8047062e075c37e4047819a011a026c02900760084027802b002a00945ac867f163a15c44ce804d0aba28aa026c4f5094e0502012cb1d004219fc2b8899d16b22c1c0268a2103e61b4436c84d5160a1864388854f18ee0d2413c834103b10056286802911f600ac010867f013a2d642df804f1d46291c00a871709621c3c1c3839d05e62a4466f8d78802b143401488fb0056008433f809d16b216fc2aa810f002a2a4470f8387017e171200ac50d005223ec01580210cfe02745ac85bf00be0c041b18ea3148e00543fa82b901460adc0bf802509aa00ec0278555181a013403e811f0da2034c388827718ed00ae01d8021005238a433f8b590a1a019c50e806d0c86014c2ae8571163a26740b7802b1d021dc40f8826f0da21b642cf854f00c61c441c3837f0456065403c85430172011c5a580c305d21ec4164888513be21d203cc0d90142028c04f4053807601e4010850d0aaa00a4523867f143a019c7128e290a1a14c45d1805280f300a450e806703a501a613d86be80a7267402b826f08e500ae4ce8952805300ec010804f16b214340148443087e00ac03687171352014c03485530ab615742b88b1d04f626ac5bc8ebd1e8e19cc08040698e2e2dbc3ac84f513561af413d866e80a7008438b806d0076110c20d8b590a1a0e743878de90d0a156c0928e54805700ec014843f086e0084286802b00a62dbc34386850aa615c406b821a80a700ac01d8029088600845ac80790aba014c04b86df02661c42029c02900f214a42b8855d00561f5401d8437088600845ac850d00d21c4475e816f00a606bc16940538a1a11ac02980d280d300a429485710aba00ac3ea803b086e110c010804f16b2143436f8b5f006e025403484f501a6059c24540958a1a219402980d3029e1f6203cc029005600ec21b850d0aa615543ac806900f2025436f80e9023a0192074c4431d99025601d850d00521554087802b0886106c0108b59020501e601d802900561f54232402b807600a421b844300422d64286802b16de1a1c342855b10ae04940f2402b807600a421f8443083600845ac804f0e7209cc2b88b1d0a5a095403c80d3005600ec21f8255086e110c0108b590d5e018c032824480f31ce40108b590a1a371406d82a115aa0882015c3871bfa239454e8e7d1d862dec2da86b9055a0f8a014c021009e2d6428680290056025438b89a901d219cc34280790aba15c458e856d04f6290c1d3870d0da22b1c02781019bfa1ec408086e70dd6187c1a686c705b60fba080c84111a6221457281a7034a1b3c285824101c101e603c802081d3008438b803b0a1a3d1c0e98571163a15b413d89ab14850256015802900760084027850d043a15c458e856d012a19a456385d30b42087c10d80d70d0a13d436040d7970a290a04ac095043a2c740ff855d005600845ac80d70b5a0944420880f11a6225c45383050716370c1ab891481af16b41288b88812f00845ac80e8812b08742b68b1d0ae200ac01d8021009e143404a8ac70406168410d40958076150c10e856d0ae2157401580290042013c5ac850d012a1b7c04b8a43076a1c4438686b107262d7a04bc4f5035e123204ac03b043a15b42b8855d005600a4010804f16b202540348b5f0446008410e8b590aba00ac2868461081e156c08782510451025601d8543004214345218097040620ba015c0290076008402780d7012a1c5c4d4839d044e1c3c38686850daa071c2b88b1d04f60dbc0cb83ef07d60034582816d0056040424440d7804200ec027850d04be071c2e98c81163a15b410c8191044a1b642d0807d0442109c1a14095805200840278b59012a055c2b88b1d00fa089c094868501ae0912094c03b0042013c0ab8b1d00fa089c04a856d00522d6412a8128844f00845ac803b0a1a0ccc12b4129862e2c742ae804f048a13d413a82790d82187c11381d7033204a213ac039090e116c0154157804200a42868555024a24bc5ac846f048904a614287c115450256014803b0042013c2868543025215b412b8095024a0ec412a855b0c821c340ab86b10905095e42b8127012e156a04ac0210076013c014854302522c7403e85710aba2d6404a4255824a0ec4126c6410e2102562a1816f048a13d42468037012a0c5405180db020d025604a89cd1c8221c41768884848b) (ReplayFast.packedGroup 6 0x1c0158045007601d42d3822d03ca19cc03f82031b2638f44498c8b15523224561407f91b22374420880f16ba01fa0f2c64305061b44501813f91b2165416240759182223409f87fb105a08b46a588be807700ac00a8007045a01d40f286970d0e01b4321803b0bee07f428185611da2085c4448877052616a210bcd4f084a10b42b08a3f0a06324c4b48ce3104221d448a87310e920bdc05587a5059a050458f41fd9082203c44b8885114e1ee40d741e580ea140c0158015000e08b464981e50d16190c0f8856103fa23444488835086a1eba0fec58d0a2e034a0f8c3fd11a507962818dfd1c6e1b3c0f28e490dce043451b8ced1c1a19d4191894683cb140c6fe89fa80eb00ac00a80071182223445d8075027f1a1c036864301b7227443d8c0306a60bdc6a94075802a00ac4468007118201ae1c888be80570054003806b143a0ebc09f802b0d0e013c38886d10da601d406d80e90b961d642698d0a81d319a432d811f15ad036e035897d0aa6047c3ac8aca80eb28746fe806d0d2e08b400a8d9100ea20e471e8a3711b2233c451842b085a338c3988ac30f4e0584279407580da01d445389db114101d650e8dfd045a01d46d3856113b61bac37383650c5e2af203acd91045a210446988ef143210ec2b1891280cf33f44f68213041e16ca015c015000e28741d786af027e00ac2d3822d00ce28dc46c88d70dce1bac31c863b19fa2b0a033c50300ce237408680e880cf19d45ae8a010a06324c64c8200805708b401583bf00ce236446b8517119d019e03388dd13b62342033c675121e364c0af88d280570ebc03387210e1a1c3c36a86df0ce6093c06d8343069a00ac45388a51b26228a015c3af045a019c03581e500ea00ac6c9888280eb28042818c9305ee01d43a482cd12a9079651b88d911ae34f4467413f800e0ebc3578a1d002a23040298ae700e61a1c027806d0c8601e444e41199292064402b407980f221ea03ec2410a820b0c2f1407986c623dc54d87c480e722f441688bf0c4619d44e28b390f9e1a8c50085650ace082c525405380f21b5438680530e2e299a01dc9f502320b12003c03b0a0601cc003813f008a07944d981f11146165403e41e5827e01cc00381e5114a22540fb81fc83cb00ec281813f00e6324c003822d042e07dc0f288a082831634281853f0192178c0a088f283cb209428181e4842f37f4281807d154e3c3209fc073000e00ec1168a1d027e20943f988a51146074c33a8b5d0b4e01fa09fc3af0e2a0dcc38686d5027d074e2818c9303ce06d62818c930cea2d744878a01193208040afcc9914aa188450c86a3036a08242b1899280e71a1c027815e800f001c022807303e2074c101c89503fb00540be41f180ce01ac345859f0c9e2d1c6558cb304e2392c4f041d38076001c0398045077e074c74681f102fe0eea0f8c03b00d6194420d875914b6157472741d38076140c64985a7045a2084514889308c619d403fca01040101ce01d80070a0608b4649807f0d16190c039883d112a04cc4414073845a005401d800700fe1a2c321807282670e244f180030265065e281889110ea16345cf84e71a8e062614a82cd048205062128188820705044774073820601cc40e89f31041040e1df88e50f62140c64984e711de2fe44fb89290cd621fc60381a515dd01fe00a8007005200ec03f8503192608b40f3407f8076001c33a8c990a0637f4649822d0e6223bc3d2819712522242003c1f1075e074c127898d15ce037438086730076287418e8503045a01ac6498a01000e20f446b859512da26642b180590bba22cc3b0853f02da04543bf81b910dd001e2818c93075e287418e822d00ce01ac64c82030ac61d343c7810305820a7403f839506960d3400381fc820722040818b2906be301a101cc991402140c64985a7045a2664100c73111de1e6c2188a5b0b0208345ed41f180760ebc50e8503045a019c0358dfd1926074c339857d049e26342ee845103ce065436f829d10660b9c1a580d5000e03d407885f1099a37fc2a58d4c83cf140c41c88d7119e079649488ee832b0efc4728dfd0a06324c2ef8a0111fe17740f2883d110623443a482cd032907962818c93193223bc3a481e5125221fa0f2cc990a7e28042818c93059a24a402641d3943a0ebc03587110da61b5442b813f06ee0dd45678062832b158c302410394c2220201dc015045a00ec44e81f7136a26cc45e80bf117d00ee081804500761a1c0afc71302be15ec12386bf15320b9201dc103008a065401d8015111a1a2c332864302fe16e443d403b802a00ec45f41af9402278a0cbc6751506280429c8a090d9e079c5594195802a040c4468045077e20b411687fb0e921cdc03588bb02ce1a2c321887b0aa2300c17b87ed05ea278c1498aef0eca00c41fa8a3303321184455803702b205bc1238d8f03b2195c5ad416f8e1e1c4436886d318e105662628d76820708b400a87fb105a1d343c78a1d075e2c4c0af810302cd04fe09f8159123d040e00a8a1d117a0ebc0af88bf0cea0c74116806b16ba22ac2ef816f049e2634573816d10ce2c5c70a807f072a040a0b7c3af143a01ac00a86430e222c5c368816d8bd629b42404167917a22fc33a87fb105a22ec3108a1b11c5057e34381578e261c3a0a0cd2f028104ce28182f7192634bc709805911de))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c432849d0ab501f61ce8b1310f6072401488670e2e18b438740798ac2140c2918d930dce007c62688830516248405a862f0c6227a439e859b193901b615c82bb06aa3562029c5631242296c39287630ce234ec2788baa809b0084029804d012d014e010804d002a20b43fd88c1117a227444689690aca159c18083530dd218c45d08d52809b013436f82c1002a00840038739075a0a7438687210d0a05ec092841500a5013600a8021009a04fc036850300f228dc0f2889280f301b409f85951aaa21dc524888880db2234601806c80a704941d88344809b005401086db002a008402680bf00a601e40b388a280f335540b388d880a7013c0298015113a230403c8015117a2274460887b0bfe0bdc3fd882d070e04dc15a86eb0dce0d944d040798d5e1fa403c4053802a014c03e8a14817f22fc45288dd021a272a03ec015117a230445d822113ad013600a80210d2e00a400f8023009a228a039ca0115522a94540404d91b2005411d402980e62302011cd9303a62212010c015004226cc5538023005226d46fe80d2805300540108aa7136637f438a8697077e364401488bd119e26bc30f80e303cd00a66fe8d910d2e19d4487802903a62a1443f80e302bd00a643d85ff017d008e38a839d06e61c3437c86d508ea247c4c54021809a001c01080230051011e36f88a501de24fc06740298dbe235c077893f076a349400587be8047013401080150dbe008c49f80290042013436f8023127e1ce433984e509be0a741d686df002a26644b688b3033220cc17380c305660c4407880f50916121418d85f08047165400a80070046140c36f804700fa03bc1da8ba9152101f636f821b1e11011e36f8739075a03bc34840238dbe22fc077893f076a2f1a010c021002a011c281801f0046228c41288890b2a19d45ae8a010d9e0a6c14c872b000a1c943d0879b13a2282421881e31d7e0f942af89ec804700540268021000e011403e80470046224c41c801f07760c041a7856302fe0454328841b1542157c2c18d02822b1a5c6fe866303cd008e33a8a0100ea32642ca801f0a061a5c36f8301014e158c514802301da04541c381950c4a089208ac503014e243c0cc867505ce030c08a40ed8db20a7c56e40238cea01d40118890808f0054010804680fb1a5c36f86910e220ed46928a91178e002c74687be80430054003804d075a1a5c39c86910ce632645008021113a1fcc4518de516ba01f42d380ed04021f44431407d836a06044504021802a013400386df0d2e1ce43398a0119321a44271829d004222f40b6814d00f905b62b18503100e37f44678925173e34343464021809a001c36f83ad0d2e1ce404c867319321a4426f84e509c60a7418e890f033220cc17380c3004204562ca8d9100ea280464c8563032a189434689ed0eb60452010c0150d2e3a64010807d0a2a05b406a407d8dba01f42ad4021804222ec0c0c62101c505b607880f509160c6c242409f843207e203ec12715c101363718015000e013403e88bd100e20e4451888111ae0604281804f0516158c04f889302da2bbc46781a70bc1027e00a88bd04d637f44f4407d809a01f404f81898b2a24f20b6c6b30e26128c36886d715e603ba03ec04d00fa1fac441407d809a027c2ff807c822b158c08a877e80fb1fac2818595107a2efc14b829500f9027e00a87fb1626227445f887b05ee0a2c3f5888d071225dc3f68ba9069e1f246b58f17034e09a404f8782809b01344408181002a22f4451816d165228040c481a7071a298a0c4c839100e23bc3a487790e4e06246a385a703f905b600a88bd1072201c33c816d11dd06262818839100e37f446786cf1a8e2e7c0c4416d8a060a2c49481fd13d1013600a804d02da007c0e98e8d10e9074e33a8c990a0628044878b5d034e23bc494820082db20b43fd888d113a21ec33a81ae80eb098c31386a2809b01342d38075003e074c412887716ba19d4500890f034e0802076c16d0e22089c2ae891f14b6101c20d80ec844f24bc5708adc83a723940268075003e169c33a81d31a5e32642ca8a01032a1894313822599f21a341e7892084431574497846e83a732645ae8a01121e08f4100419599321a8c3508d3b19f105b636885eb14da24bc56e41678b2a303a03ac697002a20b443d8675140238544878e9910ce23cc04087e915ba05b2026c0150d2e059c02681d310ee0884450404d91ca007c03a86751932065443f865516ba2a0c500890f071a24ec02641958d2e1884351825d032901d6709807510fe19541364223824a0ec438886d315ae15cc2aa41678d2e21ec45d8167044319d410ec1a715c9086e1da8d251cbd085e31382610d45054e14983891612040a03aca55179e28647098d2f0046244c62e40238c42373c62186a2803f008c00f8d1880db20b4460888d117a227443d835305260bdc09b86e90c5e18c419484bb059100ee4468991112d00ae1c084c502b227942414007802a001c015807500761a1c0368643012a054a0f2c9691146263c43b4153845a21044078897110a229c14982f707122bbc1648d2f0113032421a8059029e1d844f6808902a500ee00a8007005601d401d804503ca1a2c2cf86431406169c11688dd1082203c44288ef03fa0b12101cd190bb60b2a0fec5970b321c9c0648aab1a32175410041e5802a) (ReplayFast.packedGroup 6 0x3043e982e7160a004440b882f02b2201201dca010a062a9c523804d0aba247c2288a3f189a07fc2a085dd0bca020c2c681b91142224439189f680571b5c306808e805300540108105000e006c00680230ce6011455386df117e2f1c45d889d076a2b942c68be718aa06642ee845100523bf417382df01860344174854710a203942ce40298dbe1c3400a8aa7113a041445f888d105a144c52384a90b4602c448f86f10c360b740ff87cb007a0ba403481cd069e214433183571985008e00380450dbe041400a87110e96086c1da84610016008c027800b178e2c143da8159102e1ef2011c82f0dae18743fc8a7c80370084082800d002a001c00d8673008a008c4d9859f0c9e19942e587b111ca05fc3e5841b19ae186c0148a5b0aba2edc628402990f62ca401d4023804207dc01081050036001c00a800d0046007c02286730bee00a443b88751abe21fc4ac8ae50b1a21e42ee845100560e2c1188f1680570084281804d10fe2e7c441881d003e23bc21a806700560c24029402b802a217c01580611aca060a029c26514ba0f4431b8161122501365238ab70ff900a628180290526013441288a511422ca45008ae5034e24ec2c68b9f11de249c476404d80520bdc0294029904222244488a0115ca013447982971501008e00a8673105a1fec446887b035e07dc44e401b801a0084003801b0e9600a402284610046013e2cf89ba804700340228503004207dc00383b719d2008c1c38105002a007c0278877103a220c43a887f102e2e7c43c802b02b220fc42f802d020609940cf81bc809f00540108105001a01140fb8007076e33a40118387009e22944508889102e0a4c44d8eb10056218a027c015001a00840fb8105000e0edc674801f008a008c1c385f705ee34bc709804f0a0622544488817173e33e4445802b02b2218401681a1037901ce67c8f168053008400d81f7000e00341db8ce90046123c3a58387020a005441687fb113a223443d82f7052601142308aef05921d940d381a50192090429d81af1276175c202841b0c7e00a2011ce270be6156a00dc02103ee04140068015000e1c440b786d10da61b5425480230035014e02783891c25013e17b804d12ee069c099404d87120e3447787490ef2065a01dc48f105a2274446887b05ee0e2414989770eca0b240d380c9048214ec27f8597080a106c5de8029917600ac20f88aa804701140d88061013a0204091855d0aea2b4c3e5803d11ca008c2818a3f14b6028c05080c3019a1ec468c82a307ee0b2c62688f280472274446887b071215443b280cd03ae076407f815a803717146af8a91178e002c02f82930022006c3c582f71a5e2bbc16481a7019206bc0a78152801b00840038023001a0b0436f83ad188e1b0c0bd400d8042003401d86d10da61c1c01484a71dde187201dc023004200a434484a70e76395c062855b0db2049c5064029801a008c00383b10b7e005450a839d1aaa287a006c02100761b4436986d5001a1a2402488fb003a11ec1b3400d8076008c35780210d8600540038bc70b7e357c006801b15821e2c02686730cfe00445008b290052169c0298b29140228fc52d82f71b3a013c69780ab155e295a027ca0115522964039838d0401013636185bf0daa1b4c3688b0d03e630246ec847b0afd00ee01186af00421b0c00a8007188e1c443868bc70b7e357c00686730cfe006c0088ac10e420efc5008b290052169c0294029802a2f1c2df85171459008e0108007004600ec16083ad053a311c48b8ddb02f6247c25081250aad008e010803b0052008c06e859f0e0a161c19b4023804200a434486730046001c02683b1009d013601d80070e1a013c0e180610a2a0132027ca011abe002c00680c10f1616343f18ae4809b35d45348cea8053008401d80290e22167c3278ac90c2e390c628403b8da61b545178d750e06245a014c2230042008c38887090076129c72b80288077140c0038a231abe163453540299cb235d437881f30c31008e003801500461a2450a8bc7038628bc030892f14d22b7c2c34023800e00541118023178e1b4436984a718e228ba011c007002a088c3888709178e129c72b8e590ab61bc419f4021809a0054010800700461b7c1d189a90e221c5c33986910132138c014804f0a0601e400a89a90e2e00ec014807d00fe28dc728407f9b2605f203ec5a7002a26a438b8029000e0e8c36f87110d2219cc46c8de712b601fc07681990fa226f443840799bfa37ac0cc86cf05120b7c173830f0162145406a404f809a008c4d4871707461b7c388809900421abc02781990ce637ac35780070e221a4457081990ce62b7440d404f853a0e8c36f87db1065008e0118021009a00540278079027e0624615889280f3011400a88c1117a2c4c44680791176005443d82930e2e2b8c1ac8b610a7a187c36788671af21bac4a885010aba05fc2a98b6f0ba501e600a878d1119013e014813f00f2025c09f4023802a0084026807d073a008c05f8079009e1c5c386870f0da21b4c34280d3019e03a42e540d3802a1d642ad8553023e1a3a067c5610a0637f451f80d70d9d01e603c88d6817f0054010804d00fa008c04bc5610a0628fc6c9856b1a2a1b9c00f8c4d015a220414586390d9e325439e4023873a001c40788d90046237438b870d0e1e1b4c34285bf024a)) (q (ReplayFast.packedGroup 6 0x1a2434580a4814302840304111851a2262086c5e70fad041e00c85ca81cb135c00e80e4820b21a40038872820717342e985a113721bfa080c3ed07e6091c14040ff8542018207cc31119e503d6150843d00c103363408683014900e605983050c6e00e429282d70d9a033201cc0b3060a004c2d78039057e04f467840f38e4e108c48940f18c2e138c30d40ed96ce1502074c3a91ab503961a28475028a015a05dc0bb00c103861458ab881b7291c497806081af144c4b040d58a22143c030406587360292031c5150a260186030806500c60292069c6e711c1033e47b88e0819b04f448140c9830a000400982b702722ed2062c8a9000e227a061c5eb190103062cf864f0dee172c26989a2817f1a6c1e840b1876a0292055c62f0dcd02966658007175d0276327859f18d1026e0d082f90bbe1b2c16582c70b2e17946338aaf018e03241208725192231f204cc8fd0dfd025e368865314a102562848c52811f230c2b088e0811300740a585a30ba2134c2048f3700ad01fe52386a480fb001c43e889f1192231c33f84b080f320c4003884480e73184003806880db2e0c470406b918a232c31488c680d3140c45c406783561bca02fc6351b81014e54a8886809f1154478404d985a232a024c05712ca2c3a023c16b169500660038018808b106c6fc4039860a0a44052402b886a2fec6c340298d16190a012c78103d1008e31786310e79008636f83ad0e19006e31c8a8c802b140c1788b270ac62e7c48a401182d21ada006c65d0d81002e20d8526800f003401085f7002a001c00580110d12008c623870900360e8c390821500521b5c024861f004a276478340259182210440788a7112e00944694029894e1a2400a80f911f6156c226811d133a2a3a012c58d0a060c04146834f13ee0674012401b804200340088689000e008c62384a70036167c2dd8a7d0c39006e010800d0016004400d80070d12008c623870907ae0f6c38b8029007230ac0154039802a223443d88bb117e0a4c2c68a890d9e157428088fa8053011400386890046311c1c384a70bee00544608897110a0a4c75888710052234c2cf85bb0c3a1f2c03d81d68053140c44288dd112e0a4c4078841173e00f439888ef0f4a050468c82cf08b2176c0234023894e1b4422e401b8d1211ac623870f0da21b4c062872080230054005800d0042001c00d80110dbe008c1d1803b0e2219cc0148045007215846158a91045e028c02689d51099013618780d102d2041c6cd8b2f0a8900e628188970b7e237401c859918ce177c2ee88710332114402683a08073140c0ce828d101e21042cf85a7007215742af8a471dfa2bd442d869d060a02cc6a08a77083601b41aa817f164a216201cca01101e169c52d892115520e0c5d54029905a23044468bc7117e322c6468a010eb61fec146835913be15745238efd15ea21441828cbd12a23d2c3924023800e00840148011802a0084006800b0036004401c80070046167c0228a028073001c00a80230b4e22142df861100760bc40278897110a0a4c4208a010072241a027c8dd112e2214149880f1082169c33c820311de030c063853f03fa216c2f181691276056c1fa8eb4807323745008885112e203c420838f155e0802011c82d0ff62304446887b178e0e9c01d88bf191a32e41498b29140210d439281a7071e03241674011802a002c0068011012a229c44b888505e2008a00dc00b001a008400a800700361b7c02783a300761c443398053008a140c0158c2b0b7e234c07081c515ca11440cc804d07423bf457a803880a72304446806b1175013e0038021003600a636f801500160034014874b076a3d52014c7111aba1c3200dc01500160034003801b013600540058021001a006c01d8029003e00ac02785611a9e1bac6458c4d0dce0d6c260891311de014c468887f1e8a068c1498db5034e28044f582ce80a716345448790809f0054006800b03e1011e1498b2911da18dc282894c807b19e410e402b8056225a01dc71701e500ae4488517112900a600a882d111a21ec45d82930b1a1b3c54385390bc5006e0088503003621dc45081111111006e008801b00460bdc08040238202007c149838915de384c69782c9034e022200dcd55112d004646080db1119002e010800b0022167c327804880230084006800b0d1207dc253816f08d600540228011002a007c003868903ee129c0b7846b020a140c00d8023104a011c450858d173e2494494856300521b5c07c88fb0102157452d84250d1900a6024861f01c623ba011c1f7020a17dc011883d11a20c7c2c68301051a158c01289f680471a24253816f070e0c041468563069e27dc78b8d6b1c260ae412e80ad180e23bc0ba875d02260c9200dc503003e208444a8891173e24942b189ed09ce33141488c070e4a19e45004011913a22341c3806900460044180828d069e3c5c0bf831105720f2c12c81d703be028c0ae82d9006e15143e64011913a3074428400b80420034003801b00160054553859f008a19940bf864f06ba172c21c8011025d008e44689f71139002e010800d0036008c3398007154e04140148503003e002c1c3821b076a3264548805f01822e7c2b1807280170084082801b0052007c00680230ce6011401d8461001600ac008c38500c1002e36f82c1000e00543fa800b09aa) (q (ReplayFast.packedGroup 6 0x2894261856112261d0439e87850f021d540738717113e0c0415c82ff02bd039e00380df0b4e2d840ac867f0c3e1c3c1c385c303c2185c368870881bf2d8431988c88183084466485ab1949024e0d389ca81130fec605405592aa015439583fb05a9015639e80230b8e1bb2022c0ff069101061558136807f0494496402b887e36aa00ec8df001200142d8801d005613c42b188b70836230c466856f038d00ae46f86a10d5208d401f83bf108a204c015401d91be16c400283bf108a204c00e804109722f9c35482350055007646f85b10b66002400283bf108a204c0c58185031a059c4f6873d09e21cdc019801d11860f345e98bc2803b13c445b841b0282028c00e885d0a861a7c466401d860a1614073400991be23840048633035e237c002800911c218cc1df8845003a22dc27880550b1a36945fd8a3502cd0076002800911c2237c319805508c61464422801d03160114439405586d6159c3774045908a18cc28c8463003a06340d983bf102616342d88045097237545f3404583660efc422881302ce038c63a401d8b6616dc37386e90b22159c2b28369126d002647088d5003a3a1400480450b3e04ba022c8d511c2007474280c10b3e187c022402f87323c0c2508ee0801322dc46f84f1000a00744708e8500aa106c23688d50c7618e430f83bf108a02243728589026a1cbc3b38165005e037c4398527118610f422288cd0b3e06040044089803a238474288d50b3e187c46680090112023c375408982fe238400e8e8511be22dc46688d5000a0154278841b08da18ec31c8845087a111404980891c461cd2049c17f005e21cc0c88057060a25443e280d71132090c4434089800a00c40d98e8b0f8a3bb4443405591aa167c30f81071199007606988d503621574466808f0a1a30c4297801901ee022400e8055036e16840c140898a1a30c42e5858b0b42167c04988db03a2156202ac08f11aa06c42ae88cd0a1a14bc02a88b70a86022207bc08f11aa06c42ae88cd0a1a14bc02a88b70a86006446f81b5190200740db80898996143462c8c3080ab235404781b10aba2334286852f186223842b285670ac21c6c00283bf11be21142788a3902de08d433981b501120154374834d0416264c39e81b30f2e2d0c017885d01fa03dc080408991aa15740dc8a47011106e646a8019036f172c563866c8363237c06988cd011e10f42228443116e05bc0d881b58b3e07ea0d8c67303f602262ae801d0012185c10c805701ae258a002c8a9000a022406741af811e034a0d3c55d0a6d0226044800511c2237c74288e10c6623542cf88b71152069c04789ca808b01142e541a791c218cc46a812f8c3e3204060c0191199022600288e11152237c04488d50182187c31c863b1d0a167c23188e1108a0c041b188cd025e05fc15f82b70e8a272c05182910e7a157404785610eaa14340cbc0b71a3a14c2097c009119903060028c968113001455f88de800b001444c88a90e3e3a2c6df8111069e022446182b90182028c097890915f223544668ce70292106c51840c191b6001438f8e8b1b7e044404488c3113222a41a788df0182235450b82b90836028c0a0cce7119903066cf88cc811306cc44c88a9069e237c409851913ee0ae40bf80ad028223540d3808911b607ec053807517a62a2a044c64f12ae03044ff86f70112065a0d3c8d502fe16640b9890f0bbe236c4df8673018227fc37b88eb032f17ac4dc4141915222645fc89f7069e237c4228813028206141e681970abe27b46838663180d065e7948b3c800b1c7c00288db145e233206ec19717aa04ba002c71f000a235406e88cc82ef1b641448934800b22a446f858f0c4221144098301142e16cc0d783010b1e0c7442288130d9e0014043850705722334461834d0ade1bea002c301142e163c36783fb0c4216cc0c2818d17f61cb400287810f0e1e6c0d3817706c22fdc0b0842f07a2097447a41a7955212cc0d341af830a06342c78621063a0a2c14882a9035e05dc5548423096619dc39680250c0106be18e816107960f4412e8b35072905de2c787410e7a1e0439583f902ee069e300867703d1065e74786f6827304d409c80e6832b02e429941898ade1bfa0c1c52b0126258a0c0c19100ae035c650417d80fe31b458e417b883627fa0b8c6170c36138c255416f9476237a0b6c369190633320b3c6a10d52082411a899282bf02dc00085bc8247173c2e985a10cd219741b880610245057642980b31171056e2f1823f0bb9042605c810882b32e0c371800700d5003e61b8155001d054e34c87ab1e89053e4f6805f031a16da0a6c42b0d9216d44e1818b031a06145e9873313da130c25e852708da02cc018414b81aa29ba09fc185027e33120a4c56f1ce505162b48c1914b5050631b835f031a333a09fc6c90d9a2f5a079cc250b6616c40c280f282573644346407f800e01fa08dc0071e8503a614e80e880c3046c03041218242018205cc0b900c1049e09380608127024c030408181020182007c00f0255047601b88e881b70e343a4401d8c9e007430f80db000e238206dc00716c2226206bc11d00c100765d2811f01ae03fc329864f01b604fc030801d029214540b8413f81b6395c253855b028a049c02b81b700c104de36685228267232400388de825f1bec2bc8b9c82470d2454f81f8822b) (ReplayFast.packedGroup 6 0x2c740e341418282360a0bbc1fd138103d607a817683ef16344c0815b03ed012e2a1804a83fb2f545d941a987620ebc0528685127e1924368861706621be20c4c7c5056e333414786630352177a0b8cd9d0bbe04bc0b98d56829305043c340fb80de03ec052413387d21ad41f640ab8aca02aa05ec1670f4102d62d084090b9501e605680b500f100be429888f060a0d5a00cc0bd006a06ac1248b910cbe00640b8801d0c3e0624017837907c20f7c6de8e8a817b092432f8133116e2aec20d88cd19ce14342b780bd11fa38140a441ab84922332023c0bd008d05c6124859f0c9e19942e58445087a257c0a4817118a2086457e404b888636ec36b804a808f0c4c023409386c60afc66680a30b6a106c049411d806e0c4403780a5035607f402b843f091a133c297410981a20472037c037062201bc21b8027021107f60ed821f03b907e63f887e483ef05643b981a883e3110c244848d09ba1b1466d8a6e83db1e7408b41eb82621eb432241e984620712072c5eb0af22594072405d875a01744bf41e7933602820f2c1410f0e09a2058c3b30161078e2cf83210ba102be06a80ae830f061c1b487c483bf19e451e41d98c6218bc08b408d8e2a0e7404641d7892215020e9c57715fa257c5e5407982ca045a008c0790021030603c80c0829b01e469c40db81b601e40a6415380f2036c0a9414f80f2053a079c07901b603ca01cc0db00f200e202fc07900bd032603c80c8809f036c03c804e8137036c03c809a83a3036c03c8cf0839701e406d81ca81d701e406d80ea839b01e4543401581b601e400a402380f2008a065c0790195072606d8470825701e409541c580f2264a0e1c07917a106f606d807919f106e606d80791e8906de03c80db13cd06d603c81ec8363036c68341af81b601e46b141a780f209020cbc0db1841065606d8bd28307036c03c8c068303036c63a417d81b61cb20b7c0db0e4d059e06d872a82cb036c392415f81b601e4477415981b601e43a4415580f2036c21a405981b601e402c414181b601e43a6413180f21d02021c079008504be03c873c823701e4489411780f227b2083c0db0e45040606d8079164503f603c88f281ef01e406d89a6803b23542c6801c81cb30e40c88afc81b71ffc0038812809716840ca401f87620d0c0f98345022e04842d183f501be055400388fd0c2a1be433987150e0203942ae8afd11721b7428080f70096007c03c889f10fa2ca4490828b0e56036c54040f782ba148a072c1170131037e0f98121022e127c02b404b85ce0b84188804a811b0dcc36a898b01ca1be203fc06100ad01560ac86e6807f000444c402f805e168c093803f00fe1aec58e8be9023500fe2d181270db2184c2508be9069100be02a802f02fa12842538be9007e029202ac0ff095205f2008c457018e0bbc3948b0108a62842000c0110806322c0d9805500f20d641468b610dd60844261872f01821d84367808d00023d2a046c05516c208441ac86eb098601e43a087810e7a1db43978761051a063c512808d03d501561468359057a015403c8b610dd6130c09d80df0b4e03dc07e872f1a721d8436785f917e103f61ac86eb0ac20a341ac82bd16c2081c19580850dd604ec07e8aec81ef0a341ac82bd0dd604ec5b08aed00f2146c04380f7040e0cac07ec1130ebe1d5407e40f7810e146c09d84c30e5e1d5c07e40df851a0d6415e86eb02762bb406f851b010e03dc07ec305016d03de1ac86eb16c2130c00880790eae1cbc66388d481bf0d645768305051a2d840ac85f706b20af400888d506b21bac09d8b61098601e41468cc7198a1cbc3a087610eae1e040af80f703d50156008824b01be2d8431983590dd6345459980fd026238ec02a81751aae1df207ecb6106b21bac2618d15166601e4146872f0e8203043b087810d9e0154046c08d022503de2b580ad0225037e1ac80110dd62d842618d15166601e41468aed057a0c1409d872f0e821cf43ab878102be146c05686cf1026325202ac359051a0ca471d8239195100c62f4827d061a077a008c0df000e01e41ac86e3051a2d84375861f0aba0134462803116820154311802311921d5400882b912aa039e05185190a0236ac0438443032d0046003830305e20c04182810510fa227c42985e904fa0e8c6bc8b4f00221a1c5d74055800e2d0401883590dd6037c46286e3009a231c07380550b3e0d643758b610986187c03c828d12a20ae44998211010e111421e89ed02e21d6c11b40e781be001c1ac86eb118a231c2cf8b4100621b8c026851916c2130c03c828d0d9e039c4a882b9126605b4060841b08861d0439e8d39115a1e043aa84f117da057a073c00700ab0bc4180887d1352227a018c6e3000e0d64375804d0a32037c4628b610986187c03c8b4100aa0c0c1808305020a227c38b88c9166618ec46389130e7a167c39a8797018600c445684f1168501560038b410dc60d64375804d01be231428c8b610986187c03c828d12a20ae410887410e7a27b43c087550eb6015438b88c91666231c0af859f197a24cc222843d046e05c202acb4106b21bac5b084c300f2254410889ed0eb61cf43aa87410ede0a3415c87ff0dc6013446285190aba1c847a68697031e34e44aa8501010e36ac05b844300aa22b206fc00700f20d6414680df1de62d045b086eb198e)))) (q (q (ReplayFast.packedGroup 6 0xa2414e887d1ace060435383c70b1101fe1a6801b113e00bc44786ff0aba261c0f98afd11720104033c06702521852033c01b113e00bc44784c900fe0932027c01b113e0d841af834d0602187c46388cb005e223c1c383ad10fa0a2c7588d6710d2019c0274081832a1b3a027c04f0236057a027c3b1022a187c2608635118a167c4ab8c5101ca185c38188b90676265c28085208047187c465801b113e2334011834d06be2904027861f1196019e2ae86fe809f2324278801b113e16241e383c302a6130455d4023918e232c466804f004613ac2608c04809f006c44f83011a6605841c383d10466019c46484f1017e162409d82b90d960a3c148804e80cf19fc0ab40238036227c46388cb005e223c466802300ce2324034c67f0e2606a43874067860213c440b806703d5008e00d889f0602231c465802f111e233445c80dd0e262324278802300cf2b14108820d08d219e40a040238262046c3d681b901d6191200bc01b113e0c0446683630046005c4e586e90ace15940338d1511f213c4097811b0ee606e46698189018205c2033c8c7119219fc00d889f139615942b383630dd200bc447873910fa1824108812f0086045c0a687a50b1a020200bc067118e035400d889f06c600bc4478301115a23dc30f80690036227c03388ad1682272c2b288c5198e010c3d281310f0e04bc3cb8117060223dc2ae858d002e0bfc4298543012602060c285af0392096c36780798522059a00bc8c50a32006c44f8301031630f40498017085d01a62cf844301ea030c2e88997032607e438380968047006c44f89cb0aca2d0447b863102621e1c011875503b21d0c0338363144a15746d785950a320c04017806900f20adc15f8291016e058c5ab8dd70fa20e5203cc01b113e2d0447b80230eda1d544e585650c62046c2ae8363144a165403c828f031e1f440af4079918a019c00d889f06c60c0436780e7057101a646280670036227c1b18301051636cc07386ce80cf1b8c00d80e3113d013607f8345068604840fa8bae8037013400d88cb119a1c540468d1a807b00f400a404d911e0a3402688c50b1a016403388c7003606ac4654067809a2314033858d0036232c1df865f119219d4058404d809a006c46588cd0e2a00ec03388c70c9e255c4af894109a6078a033c88f051a165402c405d841a099a026c01b1196233438a81d300771c546b0401b81da006c46640258c2a274c360401b8036019c012803b0a16142429d80fd0e5100ee00d8025051623241ce89550076231a012c8c90e2e0086010887c8037009445c86e3009a036400d8d1500d21b3c29185990b2e01e2012c05d0ce62334012802985161ce443e402580ce00940d9805d1682345401482b90dd61ba415b855d0aca18cc060812f118a1b3c3aa80e6805334545a08679005218e408d81b88053019c68a81b300520efc37380850aba159446281c50b3e28e445685eb088602bc63f85ce80bb00940d98029077e01745298d151682019c09781c50462068c11985df0d96165c46682c702ce21f4040829d0dbe2dca02ec6a30786187c31988ad118a167c0614029877e231c48786750156327c68a8b4103d1009618e886900ba066c0cf8029118e19d40558623042e1a545a08131004900a618e8869020221f446680291351017618e8869020221f414e890f118e035402e8ae5118a265c36f88cc80bb21f41cb8673119a1b7c38580298dbe0a7401481ad10662bec187805c8203019c1df828b1c2a068425b8187058e0b2c46388c50b3e04045948a750b2e2cfc0d7861f0c7204bc0b38081010610f42064085810a238a07dc1cd0d9d038e02689ca809f013c2ee40df832a1b3c14881d1109e1492058c9251936188450b85fb0d46038c0a8869280ff07d40f980df014a126c252807e80fb07b4249406587320192037c1350b11019e174830106060bc4182886910a602c443e889f00ce118c2a1810901f6232403785eb118a01f431988e31b4a06340da406f8a86011c08480fb006e0474037850f08c2133207dc5430bda03ea084c1690211019e43e889f0002223c03388c9119a0a741cb86df0e2e25c457a8c1e80cf0a741cb88ad16ba233446386df00ce2bd462380a4820f16cc15786e881db000444740b191721b8c02686eb056228fa042c3630b1a16cc2c6836906d6038c0428a39036902165fd81c5146a06d203ec58b0b1a23142f5814a80d7041c2ef85dd02e6069a007c34306960ddc007402f863a00ba02cc9e9117100be447834f0602233403588c900b20e1c1c4838b10fa057c36f87110ce600bc1e885830b0a349a017c88f071221f41c58301051a0d3c15c80a300d623241df826504c60f14434807d025a158c09d802f1172162418884f1115a00dc2a18cfa80fb23240c0811b0b12130c350405986020a341a782b913ee34cc6b583c9183a097402c808514e1016602c876102aa1d4414680b70226060c0ba832480d7223c00088cb069e0c0414683bf0d2e2334035887d0712359c7588d6b03ca0f22035c6df01de1acc0584017918a005c45685910b6a0fdc2d985090a86214c07688cd00fa231c0358621175223245d9888e80fb0b04182861f00fa232431988cb04921bfc44f834d02c627dc5ab83d104ba050203ec5f705821a5c33f807d0e7227dc44741fd918a001c46a41c7919a) (q (ReplayFast.packedGroup 6 0x3ac2d080b901e9004e003801301de235406a81111b7e2264454834f0572028c00d80050d2e3a2c0d9834f010614c42a1885d02c630746eb838b029103be06a8013010602a404480ef06ea2f7421f81c6802703540098083115236fc0888899069e01346d540138106004a001c0750006039607280870199004e02788b701e603bc1a68013014614d4026cc4b0099004e46a801305722994145845703ed03d662b80a881e7022405440f181aa050c05440ef97c225ec37f40ed8c420072067c06d019d03ae79685d081cf01d430d40e5813601f42d1861481c7038c07880ba81c71b642d1809b069102ee0f98c6d00ca022c79a40b58abe2aa429340af81aa031405a405d89e201741e140918cd205ac1b8813280d701d4026404986f6012202dc0071cf500ee044800280670c0c082402181c6037407280af0122030c4b280bb07ea110c2f585cf02fe028c01080d5036600ec23182bb05120a2c147829102de1cd4019806b00b6001201dc0e301ba039405780910186259405d83f5025a110c2f585cf02fe187c05186e3077e00ec15f82bb0d960a34147829102ce1e241b6820511b603642fe40e380420374072804f007629ea048c0dd01ca02bc01086d10db2168405d809112ca1bdc37f80e305d23bec02783d305c1038e06e80e5015e168405d89650dfe0d342f584430ba605fc05182be81bb001c00440218bd600dc01040d983f6237a06bc065068902d604d80a8801b17a400680890136168405a85cb00d2134c026400d8bd202a4025808d010202d4256832700ae136c13c800c819316845a440c58b4210f42e540c1811a020402b40bf8df21bdc040895e817b150c4bc40b78b2a35246d4401585160052058c28f019101460288acc8007156400140a98aaa000a04dc1270005025e06b8002812715b4001408d8aea000a045c54f0005022608f8002810f049400140858a9a000a041c56f000502062b9800280ff129c001407d8952000a03ac4a10005018e031800280e32774091406b861601c2034c5e90231011e2a1804680cf1c5c4d440598bd6164a027c301018901362a980028097156c001402f8096110c2a180d516c619a2015c4591402056c33e402988ae075a011c5a108161742010c54303e1001e0038002803f05fc4ff401b860234aa00bc6470b3e185c6dd861513a609fa007c1a705223c52001c0171196006c44f802f111e0c04466801f0bee16540018021119219d431386210c4a2314541890f0332008c4aa85010802003c43e85ff1c2a2ca4014808b010e281c15c8361078206043534029860205940be8769022e1dd40c783610311003e1d686df053a0b9c36e800f0b4230dc66a8a5f15fe190a011c01b113e00bc4478289051e0a44145887d075a1b7c173800f03c2180c1ff80bd0925008600d889f005e223c389802905160082001c01b113e00bc447800305220a2c011887d11920eb436f80ee8007165400d889f005e223c18080291192255433a8939004613bc001808705721f3c03a836100f900a602c871302ed008e2ca8675127213bc3e785fd1506243c1ff849302f202f200fc0171196006c44f802f111e0c0446688c7004601a446481df003e0e1c1d68d3310fa0a2c5038d2d1ad6069401480fb0b2e175c0b286a109de045a014c08b0d9e06042eb86a0803f233400d889f005e223c00b88cb118e01a4464802303be00ac00f802906be0d8403f864f118a16342d982a90d9e142c079815e8053007c00d889f005e223c014801f0036227c18082b9009e013445c80ad036e2314327806718a1013600d889f005e223c18080d5009a31446d589011189013606e86f10099013e00d889f005e223c180812d17ee23f445c86ff009b261c0f98afc803f006c44f802f111e01a4464830103be19cc34481150d421a8c026801f09de06f41fa815f05120a741b082b910fa02a4594816e8057233400d889f005e223c00b88cb118e01a446480230602077c1a68bdd095e00ac3398a5d14761a8c13181bd02be056469987530f2a1dcc0a0818905162ca40c78bf70b1a16c4044842e8057006c44f802f111e0ddc5ee891d119a00ac37a804f0da21c42027c01b113e00bc447834d123218540fa83350672126c24f84c7014a1c4400d889f06021b4c36f887d05160ae46d580a303ce0572015c70b1282248a011c8c7002e232c00d889f005e223c466861f004622b401588c90cfe1c4c52081a90e162f741bb86d112822d12015c01b113e00bc4478301009e00ac1c383ad16ae34cc1e48ac510fa097434d828b1652281c0af81830572020c5f1402b809e006c44f8301118e232c03580850ce600ac365828f0522198c0d385dc8057006c44f802f111e232c5ee84af06ea0c0415b80811172035457e802a810308445fb811703d616340c28080810b232c00d889f005e223c463804f00d60ddc5ee861f0602021415c80a30e221c3c36886d30daa2b6437a89190c2a0ce424d849f098e02840528dab13360572042c01b113e00bc014888e80d7006c44f861f005e223c37f806b130e07cc57e88b90052019e00d889f005e223c033898680d7006c44f802f111e0c043398115003e0a2414e82b9056e21f41088d67013601ac28580830bb21b3a027c01b113e0c0430f88c7119600bc447834d06be0d8402786ff0aba01fc3398115003e) (ReplayFast.packedGroup 6 0x4400588e1115200044e580cf1132157400980d501510046002800b0032163403b800111322d040dd8117002201b42d986e9030a007a008c1310f6e045c097858d0d2e14642fb80210a0200540e48013000602c41218011110d0086367802b00f1000e049864b0005007e15481c90d9d006e00280088017002c00280dc8017006c0fe80070032002c00e85611a4500762b082a7026d002e005801b800e230a005c0050d2e002c4698e0d0ad61bac02a86e706d217dc0a2814c8017001c0058019800a238200ac5090a16010c08b879b02ca10bc76f401381122674072400b827e1634663856b1216037c08b40058016001438c80bf0cc225ec06089b08017001c009800b002a3a2c0458084802b002c0098005002a0064032889900360164060807300a2029c46d401b8026002c46f8015118600640328111113221740248305016629dc6a088db01b22fe44aa80b5041e243c08b81730329006601183bc802b021c1de80190041002e46f88870016236c00d80150016236c443801311be00141df81b30626007446180d90bfe243c5948199003e22dc02c85eb006e03040ed81dd02fe09643e28a270d45007e27883c309da01741068783038a06540ce401d8016004c01083bc802b002c46d888711be005400dce1510e5005642e800b110e004c2d388df036600544618f2b0166038410780d9165202d40c787690ede06540ce8130802b06cc42e800b11b6016c443801311be00141df8083004222dc27880d90bfe24e41e1820d09da187c0e28df506ae2262005c013001600ec745400b8016004c443828b00b60014189801500b2007c04640158c9e001405f803b0032167c46f88b706ba13c4016807a8017004c443885d0016021c461401391be2354022803d0026015c745401391be235400a88c3007a006c02b8111002622dc01b8073003a187c01c855d00ae001418780bf0dfe0f4c03585a3004e365a01cc9250b1a2e7c2b189210a42109409540138ac6004a00ac8df11aa011400d803d000a020c06a80570029006e46a88df008a217400d88c3060a00f446f88d500ae044401c801c8037237c46a801b008b03b446d401b90ba0c1401e8005008a044404180d50036007430f86ff054a10fc4af401b8106006a022c053000900f646f88d5110e016c01e88db1c6a011402388c30ac603aa023c8d511b6035420d8c9b0c420a2c00283bf010614bc6d58543116e13c42148075027a01ba022c8d5007a236c46f8621148a061464d805b110e217402288c313de3cac075819d0272065c5e24045807a38d420d80d5010603d429a403d91aa011402388c311be221c145803c8027036c3678b9f0025011e002804d01aa020c00ace8b002a011c05e8062807302cc01c8d1e808b237c46a805b10ba011444c8357110e0a2c00e81cb00bd006e2a4801a80eb13c41458a3b0d522c246e481c48047193c2cf803b00460146002864f0076167c628895f06f201d4549401f800a0d344af82b70882007a01dc64f000a00ec060808100a102360608c50805b00b40e7817b08d9022e04180d51bea03cc4b240878106001400c8c5112be111403a809c810b0234032c0050f860a740328089010e25946fa80c1011602140f780a50136116c064408d800a0dcc3e1829d00ca02243f889650bea040a024c0570b3e0014186808d0bd619940c880c1009102363278005017e167c01a807b80d63144011c0c1011a02040a381911d42111c011861504a606fc025406b800a257c1bc83e101ce01d403d832103a9002e0598f2b01c20d3400540518b3e02ec03f8050801731440bf855d001627fa024c04918a100662cf864f000a030c00c4065800a0e5c590406392be026202bc005072e1f0c14e89170112018c035805680a71f0c62b829d000a1f0c1cb8373122e035457e80990a6a006421b8060809b020c01d4045808a00ee031803a808b00141b9808d010223f402b81f301c500ee00283730dfe026401d807d00fe182c07f80651641006e06a804d0a5d005600c8004802710ac60a814f015a06c2007c8ff116d00160038004801b01cc4aa400580260014006800f0036167c3248899080617a41ae86650b96018c0868191087201a404b80148037001400686490146003400280630c9203945ee8015009607cc03e8044801f22a4002800d001e014c2fb869700261b8c46188d51132013c088801b17ee0d3c15c80ad036e070c0398b9e80a71924072805301470204031800280a703a414e8bdd068a0d2403183ab03e6029402b807f011a00ea00ac06b0152023402b400f802622a446188d5110e0bdc1458d670029003646d859501f6028c07d805311520b0400280f1009e03bc18e800d10e61f440a089e9051e0a4400781831a320d7c5ab80ca80a703ec07880051152221c17b80b7110e003443981a100a614fc729400d8cb2018c00640fb8026230a078c0131186235446d88a9009e03bc075c0eb0876163c09f81950d9e0a440e88525055a37ba075ca1901d501ae040806a81df3aa40ce40eb8876045a05bca491131028e08889e88027001c45480a30026001432c804f0b4e020c06a86ff069a2be444c8e8b022227dc0d985e902fe199407880a911b6015c08780b703fe0cac0ac81751aad01e614780788147004c0028659009e020c06a86ff069a2f7422285350146))) (q (ReplayFast.packedGroup 4 0xa004c4410872026c1214005807e0062001c0030012169c4618019003e30ac4e58899115215ac00286eb04260d34020800f001a236a007c6970bee053426085210a02004c025807d00fe03fc06b40038012008c0018019115221cc1b186eb0ace159447b800f11b61f440aa81d8801f006445488f70c3e00442d386970bee167c00b814d1b7619cc0b6800e8007008c004801910e63a2c5a0800311b602ac3e881550055000e2cf86471b7622dc07b80d50006221a011c023001217a400c88a90002272c47b88990aba187c057402380320024011803f005a1b84017843d01fe00a406a8996805f008c01680090bd22774014c8db116e221c2ca8457005217fc2f1850b0a1206940b7815e805b002401185e9088600bc4ee885d11b6221c2ca80c705160b2c36780950a1603f2015c307022d008e00485e9007e0a74011844300e206440e34023804e008c1cb830d0bd200d42a48aad0062027c06a802b0b82111421e8be900d201841a3402b8bd214cc5b18669195e365c2e54027853a0e5c18685e90122031406a80270172365c05085cb00c2111403440238bd2167c32389dd018a111403480610485008606a8002800b0014069401f800a023a00ac00500d90046002871c8013001c00488d48007000c00982428013001c0028009000a) (q (ReplayFast.packedGroup 2 0x2c006800300b6013c0198001001600242a282e9000a191c2cf85e904fa0e5c01280cd01a205a407c810b03821732004c00300b6013c019800100160024006c019118601cc46d801d12a9002601985e9000a00244ee400b804e0012000c003009e016c00588d50032163400081071132008400a4003800e) (ReplayFast.packedGroup 1 0xe006c001804f0002000c033805a8003000c182885d0002000c019804f00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2269478 : (runProg 6 (evenMask 217) (s2269478,get4 s2269478 0) p2269478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h47 h48 h51 h52 h58 h59 h60 h61 h64 h81 h90 h107 h112 h122 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2269478 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3962 u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1060 6),(R u1 Z1655 1),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z368,Z4072,Z368,Z368⟩,Z1212,Z1845,Z2835⟩,⟨Z572,(R u60 (R u26 Z1388 26) 60),Z2064,Z3242⟩,⟨(R u26 Z847 26),(R Z1530 u90 90),(R u48 (R u47 Z2437 47) 48),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1097 70),Z1698,Z2754⟩,⟨⟨Z417,Z4095,Z417,Z417⟩,(R u121 Z1261 121),Z1886,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z618,Z1430,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3316 u112 112) u124 124)⟩,⟨(R u51 Z907 51),Z1566,(R u121 Z2522 121),Z3665⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4011,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),Z1731,Z2776⟩,⟨⟨(R Z472 u90 90),Z4121,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1322,(R u6 Z1924 6),Z2908⟩,⟨(R u70 Z664 70),Z1471,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3378⟩,⟨Z980,Z1589,Z2577,Z3897⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4034,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1176,(R (R Z1798 u107 107) u115 115),Z2794⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4167 u63 63),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1371,(R u71 Z1997 71),(R (R (R Z3050 u107 107) u115 115) u124 124)⟩,⟨(R u48 Z755 48),(R u26 Z1493 26),(R u48 Z2341 48),Z3446⟩,⟨Z1004,Z1628,(R (R (R u51 Z2617 51) u52 52) u179 179),(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),(R u65 Z1673 65),Z2732⟩,⟨⟨(R u1 Z379 1),Z4077,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1216,Z1849,Z2846⟩,⟨Z577,(R u60 Z1393 60),(R u57 (R u43 Z2078 43) 57),(R (R Z3258 u111 111) u125 125)⟩,⟨Z858,Z1535,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3601⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3991,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1103 70),Z1705,Z2758⟩,⟨⟨(R u26 Z427 26),(R Z4101 u63 63),(R u26 Z427 26),(R u26 Z427 26)⟩,(R u26 Z1274 26),Z1895,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z627 u69 69),(R (R Z1451 u61 61) u157 157),Z2154,Z3320⟩,⟨Z919,Z1571,Z2547,Z3756⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4015,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),Z1742,Z2781⟩,⟨⟨(R u43 Z490 43),(R Z4136 u45 45),(R u43 Z490 43),(R u43 Z490 43)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1940 70),(R u57 Z2926 57)⟩,⟨(R u70 Z677 70),(R Z1479 u125 125),(R (R (R Z2274 u107 107) u112 112) u124 124),Z3385⟩,⟨Z989,(R (R Z1609 u64 64) u160 160),Z2586,Z3904⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4039 u45 45),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1186,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2801⟩,⟨Z555,Z1375,Z2011,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z771,(R u26 Z1499 26),Z2346,Z3488⟩,⟨(R Z1025 u5 5),Z1634,Z2686,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3976,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u6 Z1076 6),(R u65 Z1681 65),Z2742⟩,⟨⟨(R u65 Z396 65),Z4083,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u26 Z1226 26) 57),Z1858,(R Z2855 u115 115)⟩,⟨Z586,Z1409,(R u121 Z2100 121),(R (R Z3263 u111 111) u125 125)⟩,⟨Z884,(R (R Z1558 u15 15) u63 63),(R u57 Z2496 57),Z3613⟩⟩,⟨⟨⟨(R Z162 u2 2),(R Z3997 u45 45),(R Z162 u2 2),(R Z162 u2 2)⟩,(R u7 Z1116 7),(R Z1716 u2 2),Z2762⟩,⟨⟨Z434,Z4108,Z434,Z434⟩,(R u26 Z1281 26),(R u6 Z1909 6),Z2893⟩,⟨(R u6 Z642 6),Z1456,(R Z2166 u122 122),Z3328⟩,⟨(R (R Z950 u81 81) u115 115),Z1576,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4021,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),Z1746,Z2785⟩,⟨⟨Z506,Z4149,Z506,Z506⟩,Z1349,(R u70 Z1947 70),(R u121 Z2936 121)⟩,⟨(R u71 Z717 71),Z1483,Z2320,Z3412⟩,⟨Z995,(R (R Z1613 u64 64) u160 160),(R Z2592 u122 122),Z3914⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4046,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1194,Z1833,Z2805⟩,⟨Z561,(R u60 (R u26 Z1379 26) 60),(R u48 Z2028 48),Z3198⟩,⟨(R Z791 u112 112),Z1510,Z2362,Z3500⟩,⟨Z1034,Z1638,(R (R Z2695 u115 115) u124 124),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3981,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),Z1687,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z408 65),(R Z4089 u63 63),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1234 57),Z1880,Z2862⟩,⟨Z610,(R (R Z1425 u90 90) u124 124),Z2117,Z3305⟩,⟨Z898,Z1562,(R u57 (R u51 Z2503 51) 57),Z3639⟩⟩,⟨⟨⟨Z188,Z4005,Z188,Z188⟩,(R u7 Z1124 7),Z1722,Z2767⟩,⟨⟨Z451,(R Z4114 u45 45),Z451,Z451⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u6 Z1918 6),Z2903⟩,⟨(R u6 Z650 6),Z1462,(R u47 (R u43 Z2181 43) 47),Z3372⟩,⟨(R (R Z973 u52 52) u148 148),Z1584,Z2568,Z3825⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),Z4028,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,Z1163,(R u51 (R u43 Z1760 43) 51),Z2790⟩,⟨⟨(R Z525 u107 107),Z4160,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1365,Z1952,(R u121 Z2943 121)⟩,⟨(R u71 Z729 71),(R u26 Z1488 26),(R Z2327 u125 125),Z3427⟩,⟨Z1000,Z1621,(R u51 Z2610 51),Z3926⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4065,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1202,Z1840,(R u51 Z2813 51)⟩,⟨Z567,(R u60 Z1384 60),(R Z2059 u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z804 1),Z1522,Z2374,Z3517⟩,⟨(R (R Z1053 u69 69) u81 81),(R u1 Z1647 1),Z2707,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3965,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),(R u1 Z1656 1),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z370 1),Z4073,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1213,Z1846,Z2836⟩,⟨Z574,(R u60 (R u26 Z1390 26) 60),(R u57 (R u43 Z2067 43) 57),Z3244⟩,⟨Z849,(R Z1532 u90 90),(R u48 (R u47 Z2439 47) 48),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1099 70),Z1699,Z2755⟩,⟨⟨Z421,Z4097,Z421,Z421⟩,(R (R Z1263 u81 81) u90 90),Z1889,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z619,Z1433,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u51 Z911 51),Z1567,(R u121 Z2531 121),Z3668⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z4012,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u71 Z1139 71),Z1733,Z2777⟩,⟨⟨Z474,(R Z4122 u63 63),Z474,Z474⟩,Z1336,(R u6 Z1925 6),Z2909⟩,⟨(R u70 Z667 70),(R Z1476 u125 125),Z2264,Z3380⟩,⟨Z981,Z1590,Z2579,Z3898⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4035,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1178,Z1799,Z2796⟩,⟨(R (R Z551 u44 44) u140 140),Z1372,(R u71 Z2000 71),Z3158⟩,⟨(R u48 Z758 48),(R u26 Z1494 26),(R u48 Z2342 48),Z3469⟩,⟨Z1013,Z1629,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1071 6),(R u65 Z1675 65),Z2736⟩,⟨⟨(R u1 Z383 1),Z4078,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u26 Z1220 26) 57),Z1850,Z2847⟩,⟨Z578,(R u60 Z1394 60),(R u57 (R u43 Z2080 43) 57),(R Z3259 u125 125)⟩,⟨(R u26 Z860 26),Z1536,Z2488,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z1707,Z2759⟩,⟨⟨Z428,Z4102,Z428,Z428⟩,(R u26 Z1275 26),(R Z1900 u69 69),Z2886⟩,⟨(R Z628 u69 69),(R (R Z1453 u61 61) u157 157),Z2156,Z3321⟩,⟨Z929,Z1572,Z2548,Z3810⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4017,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1148 71),Z1743,Z2782⟩,⟨⟨(R Z495 u15 15),(R Z4138 u45 45),(R Z495 u15 15),(R Z495 u15 15)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1941 70),(R u57 Z2927 57)⟩,⟨(R u70 Z679 70),(R Z1480 u125 125),Z2307,Z3386⟩,⟨Z990,(R (R Z1610 u64 64) u160 160),(R Z2588 u122 122),Z3906⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4041,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1190,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2802⟩,⟨Z556,(R u26 Z1376 26),(R u48 Z2022 48),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z777,(R u26 Z1500 26),Z2348,Z3489⟩,⟨(R Z1027 u5 5),Z1635,Z2689,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3977 u63 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1077 6),(R u65 Z1682 65),Z2745⟩,⟨⟨(R u65 Z399 65),Z4085,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),(R (R (R Z1874 u5 5) u39 39) u45 45),(R Z2857 u115 115)⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z1418,(R u121 Z2107 121),Z3292⟩,⟨(R (R Z892 u81 81) u90 90),(R (R Z1559 u15 15) u63 63),(R u57 Z2497 57),Z3632⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z3998 u45 45),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u7 Z1118 7),(R Z1718 u2 2),Z2764⟩,⟨⟨(R u26 Z437 26),Z4109,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u26 Z1283 26),(R u6 Z1912 6),Z2896⟩,⟨(R u6 Z644 6),Z1457,(R Z2167 u122 122),Z3351⟩,⟨Z951,Z1578,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4023 u45 45),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u43 Z1748 43),Z2786⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,Z1354,(R u70 Z1949 70),(R u121 Z2937 121)⟩,⟨(R u71 Z720 71),Z1485,(R (R Z2323 u111 111) u125 125),Z3413⟩,⟨Z997,Z1617,(R Z2593 u122 122),Z3916⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4047 u63 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,Z1836,Z2806⟩,⟨Z562,Z1380,(R Z2034 u39 39),Z3199⟩,⟨(R u1 Z795 1),Z1511,Z2363,Z3501⟩,⟨Z1039,Z1639,(R (R Z2697 u115 115) u124 124),Z3953⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,(R u70 Z1091 70),Z1693,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z409 65),Z4090,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1235 57),Z1881,Z2863⟩,⟨Z612,(R (R Z1427 u90 90) u124 124),Z2124,(R (R Z3311 u112 112) u124 124)⟩,⟨(R u51 Z902 51),Z1563,(R u57 Z2505 57),Z3641⟩⟩,⟨⟨⟨Z189,Z4006,Z189,Z189⟩,(R u7 Z1126 7),Z1725,Z2768⟩,⟨⟨Z454,Z4116,Z454,Z454⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u6 Z1920 6),Z2904⟩,⟨(R u6 Z651 6),Z1465,(R u47 (R u43 Z2183 43) 47),Z3373⟩,⟨(R (R Z975 u52 52) u148 148),Z1585,Z2570,Z3854⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4030,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1170,Z1773,Z2791⟩,⟨⟨(R Z526 u107 107),(R Z4161 u63 63),(R Z526 u107 107),(R Z526 u107 107)⟩,Z1368,(R u71 Z1988 71),(R u121 Z2944 121)⟩,⟨(R Z735 u111 111),Z1490,(R (R Z2328 u111 111) u125 125),Z3441⟩,⟨Z1001,Z1622,(R u51 Z2613 51),Z3930⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4066,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1204,Z1841,(R u51 Z2819 51)⟩,⟨Z568,(R u60 Z1385 60),(R Z2061 u112 112),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z806 1),Z1523,(R Z2377 u112 112),Z3519⟩,⟨(R (R Z1055 u69 69) u81 81),(R u1 Z1649 1),(R (R Z2721 u61 61) u181 181),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3966,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u6 Z1065 6),(R Z1661 u161 161),Z2729⟩,⟨⟨(R u1 Z373 1),Z4075,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1214,Z1847,Z2840⟩,⟨Z575,(R u60 (R u26 Z1391 26) 60),(R u57 Z2072 57),Z3246⟩,⟨(R u26 Z854 26),(R Z1533 u90 90),(R u48 (R u47 Z2444 47) 48),Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1100 70),Z1701,Z2756⟩,⟨⟨(R u26 Z424 26),Z4098,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u26 Z1271 26),Z1890,(R (R Z2883 u64 64) u184 184)⟩,⟨Z622,(R Z1449 u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u51 Z913 51),Z1569,(R (R Z2537 u81 81) u115 115),Z3670⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4013 u63 63),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),Z1736,Z2778⟩,⟨⟨(R u43 Z478 43),(R Z4133 u45 45),(R u43 Z478 43),(R u43 Z478 43)⟩,Z1339,(R u70 Z1935 70),Z2910⟩,⟨(R u70 Z668 70),(R Z1477 u125 125),(R (R (R Z2270 u107 107) u112 112) u124 124),Z3382⟩,⟨Z986,Z1595,Z2580,Z3901⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4036,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1181,Z1800,Z2797⟩,⟨(R (R Z552 u44 44) u140 140),Z1373,(R u71 Z2003 71),Z3178⟩,⟨(R Z760 u15 15),Z1496,(R u48 Z2343 48),Z3470⟩,⟨Z1019,Z1632,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3972,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1073 6),(R u65 Z1676 65),Z2738⟩,⟨⟨(R u1 Z386 1),Z4079,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u26 Z1223 26) 57),Z1851,(R Z2853 u115 115)⟩,⟨Z579,Z1406,(R u121 Z2096 121),(R (R Z3260 u111 111) u125 125)⟩,⟨(R u26 Z863 26),Z1539,(R u57 (R u51 Z2490 51) 57),Z3610⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,Z1110,Z1710,Z2760⟩,⟨⟨(R u26 Z431 26),(R Z4104 u45 45),(R u26 Z431 26),(R u26 Z431 26)⟩,(R u26 Z1277 26),(R Z1901 u69 69),Z2890⟩,⟨Z633,(R (R Z1454 u61 61) u157 157),Z2161,Z3325⟩,⟨(R (R Z947 u81 81) u115 115),Z1573,Z2551,Z3816⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4018,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1150 71),Z1744,Z2783⟩,⟨⟨Z501,(R (R Z4139 u45 45) u63 63),Z501,Z501⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1944 70),(R u57 Z2928 57)⟩,⟨Z682,Z1481,Z2309,Z3388⟩,⟨Z992,(R (R Z1611 u64 64) u160 160),(R Z2589 u122 122),Z3910⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4043,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1191,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2803⟩,⟨Z557,(R u26 Z1377 26),Z2023,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z787 u112 112),Z1505,Z2360,Z3491⟩,⟨(R Z1028 u5 5),Z1636,Z2692,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3978 u63 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1079 u150 150),(R u65 Z1684 65),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z402 65),Z4086,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1231 57),(R (R (R Z1876 u5 5) u39 39) u45 45),(R Z2858 u115 115)⟩,⟨(R (R (R Z604 u5 5) u15 15) u45 45),(R (R Z1423 u90 90) u124 124),(R u121 Z2109 121),Z3294⟩,⟨(R (R Z895 u81 81) u90 90),(R (R Z1560 u15 15) u63 63),(R u57 (R u51 Z2499 51) 57),Z3633⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4001,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u7 Z1120 7),Z1720,Z2765⟩,⟨⟨(R u26 Z440 26),Z4111,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u26 Z1286 26),(R u6 Z1914 6),Z2900⟩,⟨(R u6 Z647 6),Z1459,(R Z2168 u122 122),Z3352⟩,⟨Z952,Z1579,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4025,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u51 Z1749 51),Z2787⟩,⟨⟨(R Z522 u107 107),(R Z4152 u63 63),(R Z522 u107 107),(R Z522 u107 107)⟩,Z1360,(R u70 Z1950 70),(R u121 Z2938 121)⟩,⟨(R u71 Z723 71),(R u26 Z1486 26),(R (R Z2325 u111 111) u125 125),Z3415⟩,⟨Z998,Z1618,(R u51 Z2606 51),Z3918⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4063,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1198,Z1837,(R u51 Z2807 51)⟩,⟨Z563,Z1381,Z2043,Z3200⟩,⟨(R u1 Z798 1),Z1516,Z2365,Z3505⟩,⟨Z1045,Z1640,(R (R Z2698 u115 115) u124 124),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3985,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1093 70),Z1695,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z411 65),Z4091,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1255 121),Z1883,Z2869⟩,⟨Z613,Z1428,Z2126,(R (R Z3313 u112 112) u124 124)⟩,⟨Z903,Z1564,(R u57 Z2506 57),Z3661⟩⟩,⟨⟨⟨Z190,Z4007,Z190,Z190⟩,(R u7 Z1127 7),Z1727,Z2770⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u6 Z1921 6),Z2906⟩,⟨(R u6 Z653 6),Z1466,(R u43 Z2185 43),Z3375⟩,⟨(R (R Z976 u52 52) u148 148),Z1586,Z2571,Z3866⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4031 u63 63),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1172,(R (R Z1796 u107 107) u115 115),Z2792⟩,⟨⟨Z527,Z4163,Z527,Z527⟩,Z1369,(R u71 Z1991 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z739,Z1491,Z2329,Z3443⟩,⟨Z1002,Z1623,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4068 u45 45),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1207,Z1842,(R (R Z2830 u39 39) u63 63)⟩,⟨Z569,(R u26 Z1386 26),(R Z2062 u112 112),(R Z3208 u125 125)⟩,⟨(R Z814 u145 145),(R Z1528 u90 90),(R Z2379 u112 112),Z3521⟩,⟨(R (R Z1056 u69 69) u81 81),(R u1 Z1650 1),(R (R Z2722 u61 61) u181 181),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3969,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1067 6),(R u65 Z1670 65),Z2730⟩,⟨⟨(R u1 Z377 1),(R Z4076 u63 63),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1215,Z1848,Z2841⟩,⟨Z576,Z1392,(R u57 Z2074 57),Z3255⟩,⟨(R u26 Z856 26),Z1534,(R u48 Z2450 48),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1102 70),Z1704,Z2757⟩,⟨⟨Z425,Z4100,Z425,Z425⟩,(R u26 Z1272 26),Z1892,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z625,(R (R Z1450 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u51 Z916 51),Z1570,Z2541,Z3696⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4014 u63 63),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),Z1741,Z2780⟩,⟨⟨(R u43 Z484 43),(R Z4135 u45 45),(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1938 70),Z2911⟩,⟨(R u70 Z674 70),(R Z1478 u125 125),(R (R (R Z2272 u107 107) u112 112) u124 124),Z3384⟩,⟨Z987,Z1601,Z2583,Z3902⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4037,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1184,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2800⟩,⟨(R (R Z553 u44 44) u140 140),Z1374,(R Z2005 u111 111),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z768,Z1497,(R u48 Z2345 48),Z3472⟩,⟨Z1022,Z1633,Z2685,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),(R u65 Z1679 65),Z2739⟩,⟨⟨(R Z391 u137 137),(R Z4081 u45 45),(R Z391 u137 137),(R Z391 u137 137)⟩,(R u57 (R u26 Z1225 26) 57),Z1852,(R Z2854 u115 115)⟩,⟨Z580,Z1407,(R u121 Z2098 121),(R (R Z3261 u111 111) u125 125)⟩,⟨(R Z868 u2 2),Z1545,(R u57 Z2493 57),Z3611⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,(R u7 Z1113 7),(R Z1715 u2 2),Z2761⟩,⟨⟨(R u26 Z433 26),Z4106,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1280 26),Z1905,Z2892⟩,⟨(R u6 Z638 6),Z1455,(R Z2164 u122 122),Z3327⟩,⟨(R (R Z948 u81 81) u115 115),Z1575,Z2560,Z3817⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4019,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1152 71),Z1745,Z2784⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1946 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u71 Z714 71),(R u26 Z1482 26),Z2311,Z3390⟩,⟨Z993,(R (R Z1612 u64 64) u160 160),(R Z2591 u122 122),Z3912⟩⟩,⟨⟨⟨Z315,Z4044,Z315,Z315⟩,Z1193,Z1828,Z2804⟩,⟨Z560,(R u26 Z1378 26),(R u48 Z2025 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z789 u112 112),Z1509,Z2361,Z3495⟩,⟨Z1032,Z1637,(R (R Z2694 u115 115) u124 124),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3980,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),(R u65 Z1685 65),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z405 65),Z4088,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1232 57),Z1879,Z2859⟩,⟨Z609,(R (R Z1424 u90 90) u124 124),(R Z2112 u107 107),Z3299⟩,⟨(R (R Z896 u81 81) u90 90),Z1561,(R u57 (R u51 Z2502 51) 57),Z3635⟩⟩,⟨⟨⟨Z187,Z4002,Z187,Z187⟩,(R u7 Z1122 7),Z1721,Z2766⟩,⟨⟨(R Z443 u2 2),(R Z4112 u63 63),(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u6 Z1915 6),Z2902⟩,⟨(R u6 Z648 6),Z1460,(R Z2169 u122 122),Z3353⟩,⟨Z957,Z1581,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4027,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1158,(R u51 (R u43 Z1754 43) 51),Z2788⟩,⟨⟨(R Z524 u107 107),Z4158,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1362,(R u70 Z1951 70),(R u121 Z2942 121)⟩,⟨(R u71 Z726 71),(R u26 Z1487 26),(R (R Z2326 u111 111) u125 125),Z3417⟩,⟨Z999,Z1620,(R u51 Z2607 51),(R Z3922 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4064,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1200,Z1839,Z2810⟩,⟨Z566,(R u60 Z1382 60),Z2049,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z802 1),Z1517,Z2372,Z3506⟩,⟨(R (R Z1051 u69 69) u81 81),(R u1 Z1644 1),Z2700,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1095 70),Z1696,Z2753⟩,⟨⟨(R u65 Z412 65),(R Z4093 u45 45),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1258 121),Z1884,Z2875⟩,⟨Z616,Z1429,Z2135,(R (R Z3315 u112 112) u124 124)⟩,⟨(R u51 Z905 51),Z1565,(R u121 Z2519 121),Z3663⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4008,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),Z1730,Z2771⟩,⟨⟨(R Z468 u90 90),Z4119,(R Z468 u90 90),(R Z468 u90 90)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u6 Z1923 6),Z2907⟩,⟨(R u70 Z661 70),Z1468,(R u47 (R u43 Z2188 43) 47),Z3376⟩,⟨(R (R Z977 u52 52) u148 148),Z1587,Z2573,Z3868⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4033,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1174,(R (R Z1797 u107 107) u115 115),Z2793⟩,⟨⟨Z538,(R Z4164 u63 63),Z538,Z538⟩,Z1370,(R u71 Z1994 71),(R u121 Z3038 121)⟩,⟨Z751,(R u26 Z1492 26),(R u48 Z2340 48),Z3445⟩,⟨Z1003,Z1626,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4070,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1210,Z1843,Z2834⟩,⟨Z570,(R u26 Z1387 26),(R Z2063 u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨Z845,(R Z1529 u90 90),(R Z2381 u112 112),Z3522⟩,⟨Z1057,(R u1 Z1653 1),(R Z2723 u181 181),(R Z3961 u45 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2269478 ok2269478)
