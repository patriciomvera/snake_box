import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (lf 1044931881714614408) (lf 8412670172895966150788) (lf 59930565173291)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 16040714439) (lf 7449927759)) (node (node (lf 84122774184073) (lf 15704342535) (lf 84122774184073) (lf 84122774184073)) (lf 66524279119897) (lf 12765570287955625001034) (lf 17249050813)) (node (node (lf 53330676293663) (lf 119859250413626) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 123710025212113) (lf 3195163))) (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 12101424440460528091144) (lf 62129722712109)) (node (node (lf 1812111379) (lf 10200743941) (lf 1812111379) (lf 1812111379)) (lf 434227) (lf 5704933443) (lf 1657386792662171696)) (node (node (lf 102814874558611) (lf 589841) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 68725718605853) (lf 141304224686273)) (node (node (lf 1335331) (lf 136352327729216) (lf 1335331) (lf 1335331)) (lf 105015844126878) (lf 6913024035) (lf 3162411))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 7315365933) (lf 6241787981) (lf 132507057873125)) (node (node (lf 46732801155093) (lf 15301640197) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 14765695124) (lf 8892402629997261095088)) (node (node (lf 6241624093) (lf 16643981329) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 123709890928797) (lf 3293443)) (node (node (lf 10773348923200854310916) (lf 131955623329876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9445602264933595545776) (lf 129757741613220) (lf 3424567))) (node (node (node (lf 1417373) (lf 3391859) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 5436465223) (lf 9298240007368016167084)) (node (node (lf 1237015) (lf 12080021511) (lf 1237015) (lf 1237015)) (lf 4228276263) (lf 8120967241) (lf 2072811)) (node (node (lf 6375596055) (lf 138548666662936) (lf 6375596055) (lf 6375596055)) (lf 139100906021045) (lf 15101321435) (lf 3162383)) (node (node (lf 11745419427) (lf 126459138850916) (lf 11745419427) (lf 11745419427)) (lf 111063963566275) (lf 132506789404901) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3277139) (lf 286739) (lf 286739)) (lf 1400875) (lf 56629748359235) (lf 13355938164705535475786)) (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 11215908654132681342992) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 720660063086346376) (lf 16643981319) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115288703129) (lf 12765570287405265141786) (lf 141304224522429)) (node (node (lf 53330676293657) (lf 128655343566906) (lf 53330676293657) (lf 53330676293657)) (lf 4362592303) (lf 1153045214564942032) (lf 3277089))) (node (node (node (lf 172037) (lf 3375457) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 58829979639883) (lf 68726792478797)) (node (node (lf 5570224147) (lf 12482723845) (lf 5570224147) (lf 5570224147)) (lf 483379) (lf 12470404363979179180050) (lf 141303419363565)) (node (node (lf 837756402579759250) (lf 14630469649) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 68725718556749) (lf 141303956119745)) (node (node (lf 6644080675) (lf 15033172040) (lf 6644080675) (lf 6644080675)) (lf 11806208975238779568176) (lf 59930162520101) (lf 3178801))) (node (node (node (lf 684626317392527492) (lf 3457387) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 7315628109) (lf 130307900350669)) (node (node (lf 86321931657363) (lf 15704342533) (lf 86321931657363) (lf 86321931657363)) (lf 11363464594523139899412) (lf 14966907031) (lf 811091)) (node (node (lf 10805813397) (lf 98966247473176) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 139103053717661) (lf 3449251)) (node (node (lf 99517413499043) (lf 125358956118106) (lf 99517413499043) (lf 99517413499043)) (lf 9445602263833815416992) (lf 1612349146651181126) (lf 3359035))) (node (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (lf 7449468967) (lf 6375989323) (lf 9298240007367613317292)) (node (node (lf 10268893331) (lf 12885426183) (lf 10268893331) (lf 10268893331)) (lf 1396146674166186006) (lf 1549304248956256280) (lf 1925307)) (node (node (lf 12819112095) (lf 116560312827956) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 14967070927) (lf 3293455)) (node (node (lf 1035923583015338118) (lf 138553766936676) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042021443) (lf 16175145191) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 13893165251) (lf 13355938164155175485482)) (node (node (lf 401425) (lf 3441023) (lf 401425) (lf 401425)) (lf 12953460911) (lf 101553901283135817486237712) (lf 131407411994831)) (node (node (lf 828750302635262088) (lf 10200743953) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614280857) (lf 53332555817045) (lf 25636487230)) (node (node (lf 106113677910169) (lf 12885491776) (lf 106113677910169) (lf 106113677910169)) (lf 4228341791) (lf 1153045214564843680) (lf 3178789))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 981897982156300482) (lf 62129722662957)) (node (node (lf 10134659219) (lf 589829) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 5704933397) (lf 132507191877809)) (node (node (lf 1946378261) (lf 15301640209) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 123709890977997) (lf 1157563659344150720)) (node (node (lf 87650737709102135901454371) (lf 16107044936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421881) (lf 1603336999258325028) (lf 3326257))) (node (node (node (lf 368669) (lf 3309935) (lf 368669) (lf 368669)) (lf 15906218149) (lf 15906480331) (lf 139104396091621)) (node (node (lf 117110136283283) (lf 16643981317) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 1622166) (lf 2039929)) (node (node (lf 14832607389) (lf 116558433779736) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 9298167940976408625308) (lf 3211529)) (node (node (lf 15369347237) (lf 136354072559706) (lf 15369347237) (lf 15369347237)) (lf 5570601027) (lf 13208364209366475784230) (lf 3522875))) (node (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (lf 12819243183) (lf 14027448523) (lf 7584211047)) (node (node (lf 1253401) (lf 14228185172) (lf 1253401) (lf 1253401)) (lf 4362543157) (lf 52233044189259) (lf 68726792364093)) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (lf 7084401006900703232156) (lf 6510338141) (lf 3195157)) (node (node (lf 15637880999) (lf 138553901154406) (lf 15637880999) (lf 15637880999)) (lf 97926090784102505085681668) (lf 16712016101) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 44535120453701) (lf 1941613)) (node (node (lf 1450129) (lf 1089543) (lf 1450129) (lf 1450129)) (lf 16174686381) (lf 1008921229322190992) (lf 1076488969238724782)) (node (node (lf 50031738707987) (lf 12482723857) (lf 50031738707987) (lf 50031738707987)) (lf 16711622809) (lf 51133398294605) (lf 141304224751857)) (node (node (lf 123708011454617) (lf 125357211287616) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 6778806339) (lf 3162407))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (lf 4094042157) (lf 5167996997) (lf 68726792429613)) (node (node (lf 1220629) (lf 14630469637) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 6241820693) (lf 141303419314385)) (node (node (lf 4093911069) (lf 15704342545) (lf 4093911069) (lf 4093911069)) (lf 35738222026781) (lf 139103053766869) (lf 3187075)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 106115691389089) (lf 130307497435301) (lf 3473717))) (node (node (node (lf 1286289) (lf 3441009) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 14832738501) (lf 139104396091565)) (node (node (lf 117110136348821) (lf 1187847) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 6510256153) (lf 140754200363192)) (node (node (lf 6375612447) (lf 126454038577176) (lf 6375612447) (lf 6375612447)) (lf 106115557187741) (lf 6510338079) (lf 3244301)) (node (node (lf 1368103) (lf 128657893703776) (lf 1368103) (lf 1368103)) (lf 97322144410151951708749891) (lf 130857454854310) (lf 3375425))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 13893198023) (lf 7584210991)) (node (node (lf 3825410071) (lf 15301640199) (lf 3825410071) (lf 3825410071)) (lf 8120705081) (lf 51133398212635) (lf 1711436585126035516)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298010295745849426076) (lf 6510338081) (lf 3211543)) (node (node (lf 15637881009) (lf 136355548954736) (lf 15637881009) (lf 15637881009)) (lf 125908377247941) (lf 61030211084387) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (lf 1044936279761125512) (lf 1026937276964839556) (lf 59930564976683)) (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 16040845519) (lf 7449927727)) (node (node (lf 101715094462613) (lf 15704580202) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023577) (lf 12765570287955625000986) (lf 16980484317)) (node (node (lf 35736342732825) (lf 123157785346106) (lf 35736342732825) (lf 35736342732825)) (lf 4362592315) (lf 141302345490653) (lf 3244315))) (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 1663051) (lf 68726792478821)) (node (node (lf 3422724115) (lf 10201636888) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 5704933395) (lf 13577312605488510795824)) (node (node (lf 120409073885339) (lf 1187912) (lf 120409073885339) (lf 120409073885339)) (lf 33539064422427) (lf 68725987057749) (lf 141304224555201)) (node (node (lf 2617548835) (lf 138551351017536) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 7181459523) (lf 3195179))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 7315529805) (lf 132507057873101)) (node (node (lf 46732801187861) (lf 15301910628) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782372) (lf 14295793812) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 16644186232) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 139103322218701) (lf 3326211)) (node (node (lf 11611185315) (lf 136353669906516) (lf 11611185315) (lf 11611185315)) (lf 9445602264933595545760) (lf 1062977070777794724) (lf 3473719))) (node (node (node (lf 1679517) (lf 3424627) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 6376005711) (lf 8855504637150434525356)) (node (node (lf 1677910035) (lf 12080701492) (lf 1677910035) (lf 1677910035)) (lf 4228177943) (lf 6510157849) (lf 2072795)) (node (node (lf 6375858207) (lf 102266661453876) (lf 6375858207) (lf 6375858207)) (lf 106115557138605) (lf 123710025195727) (lf 3211535)) (node (node (lf 15503515811) (lf 128658162139236) (lf 15503515811) (lf 15503515811)) (lf 1613893) (lf 136904835916005) (lf 3424579)))) (node (node (node (node (lf 548883) (lf 3342675) (lf 548883) (lf 548883)) (lf 58827831877675) (lf 56630151028807) (lf 13355938164705535475754)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 11216124826914795126800) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 828750302635278484) (lf 16644104312) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184565) (lf 14967087323) (lf 1153060608667254972)) (node (node (lf 87045020344130017658339344) (lf 131953878499386) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4362592287) (lf 1013431976714698912) (lf 3359011))) (node (node (node (lf 303109) (lf 3408225) (lf 303109) (lf 303109)) (lf 1053944579064422562) (lf 58829979607107) (lf 68726792478765)) (node (node (lf 3422773267) (lf 12483338298) (lf 3422773267) (lf 3422773267)) (lf 417827) (lf 1744981) (lf 132507192107217)) (node (node (lf 981871590655615122) (lf 14630920282) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455803985946) (lf 68725718556701) (lf 141303419248833)) (node (node (lf 2886000675) (lf 15301640264) (lf 2886000675) (lf 2886000675)) (lf 11806208975238779568160) (lf 59930162274341) (lf 3211569))) (node (node (node (lf 237585) (lf 3342701) (lf 237585) (lf 237585)) (lf 12685025453) (lf 14027432139) (lf 130307900350637)) (node (node (lf 99516071190675) (lf 15704563818) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 1818822) (lf 811059)) (node (node (lf 14832378013) (lf 102264782405656) (lf 14832378013) (lf 14832378013)) (lf 68723839311917) (lf 8265136760400524181660) (lf 3482023)) (node (node (lf 125905692565667) (lf 126458467762266) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 1612349146651181094) (lf 3391803))) (node (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (lf 7449600047) (lf 7449731147) (lf 1957999)) (node (node (lf 10671562903) (lf 589831) (lf 10671562903) (lf 10671562903)) (lf 1396149973103722518) (lf 1549304248150851608) (lf 1794235)) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 14967070879) (lf 3326223)) (node (node (lf 11879637157) (lf 128658296356966) (lf 11879637157) (lf 11879637157)) (lf 55530505183301) (lf 16712016103) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (lf 10994736874783114616866) (lf 15503777987) (lf 16040960235)) (node (node (lf 663569) (lf 3473791) (lf 663569) (lf 663569)) (lf 16174686383) (lf 123709085573325) (lf 131407411994799)) (node (node (lf 1269787) (lf 10201735192) (lf 1269787) (lf 1269787)) (lf 12953526425) (lf 53332555817037) (lf 25636356158)) (node (node (lf 123708011454623) (lf 116561118134336) (lf 123708011454623) (lf 123708011454623)) (lf 516143) (lf 1153045214430625952) (lf 3195173))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (lf 4094009387) (lf 1053955576194228418) (lf 68727060930637)) (node (node (lf 10403094675) (lf 1089608) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 51132995625029) (lf 141303419347177)) (node (node (lf 4093878299) (lf 15302008932) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 139103322218715) (lf 1157563658807279808)) (node (node (lf 11208532131) (lf 16643981384) (lf 11208532131) (lf 11208532131)) (lf 106115691421857) (lf 1603340847750348836) (lf 3375413))) (node (node (node (lf 630813) (lf 3342703) (lf 630813) (lf 630813)) (lf 15906349229) (lf 14027432133) (lf 132507057823949)) (node (node (lf 99516339658901) (lf 16644087928) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 14899789974) (lf 25233924152)) (node (node (lf 1302559) (lf 119856968712216) (lf 1302559) (lf 1302559)) (lf 95507501207548606221221916) (lf 1826911) (lf 3227913)) (node (node (lf 15369412773) (lf 138553095848026) (lf 15369412773) (lf 15369412773)) (lf 5033746499) (lf 128108608413863) (lf 3195197))) (node (node (node (lf 647199) (lf 3473785) (lf 647199) (lf 647199)) (lf 16040468655) (lf 14027448519) (lf 62129856897103)) (node (node (lf 18143619768341) (lf 14630469639) (lf 18143619768341) (lf 18143619768341)) (lf 3825639449) (lf 52233044189211) (lf 208915598770268)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697964) (lf 53332690051153) (lf 3227925)) (node (node (lf 15637815461) (lf 131957099724906) (lf 15637815461) (lf 15637815461)) (lf 117111747289283) (lf 16712081641) (lf 3424585)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (lf 102815948431523) (lf 4899528773) (lf 62129722712165)) (node (node (lf 1712273) (lf 1187845) (lf 1712273) (lf 1712273)) (lf 132504104607917) (lf 1080978823360118928) (lf 1974385)) (node (node (lf 10404224882845128286226) (lf 12483436602) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116998273120764056) (lf 68725718605909) (lf 141304224751841)) (node (node (lf 7084274890716363292816) (lf 126456722931776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105565935583406) (lf 6778806307) (lf 3211559))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (lf 7315267629) (lf 6241755211) (lf 110016382146554406048989228)) (node (node (lf 29138736029715) (lf 14630821978) (lf 29138736029715) (lf 29138736029715)) (lf 33538930286629) (lf 12544200348022960848916) (lf 141303419314353)) (node (node (lf 6241394717) (lf 15704662122) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 121510733455517) (lf 3195139)) (node (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744825) (lf 129757943210180) (lf 3522869))) (node (node (node (lf 1417361) (lf 3457393) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 15906480325) (lf 139104127590605)) (node (node (lf 6641530511650192507012) (lf 1187975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228325427) (lf 8120868937) (lf 17181909176)) (node (node (lf 2080595991) (lf 128653061865496) (lf 2080595991) (lf 2080595991)) (lf 139101174472891) (lf 6376087631) (lf 3260685)) (node (node (lf 6912532515) (lf 131956428636256) (lf 6912532515) (lf 6912532515)) (lf 13356277955) (lf 1071984270166769830) (lf 3408193))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 14966972619) (lf 7449960551)) (node (node (lf 2214797333) (lf 15301927012) (lf 2214797333) (lf 2214797333)) (lf 8120639513) (lf 52232909905995) (lf 1711436585126035516)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 6510321745) (lf 3227927)) (node (node (lf 15637815433) (lf 138554572243056) (lf 15637815433) (lf 15637815433)) (lf 954875284410613892) (lf 61030211084363) (lf 3244363))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (lf 1044936280432230536) (lf 1630279) (lf 61030076801067)) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 88520954929289) (lf 16107044871) (lf 88520954929289) (lf 88520954929289)) (lf 11511308769138242387992) (lf 12765570287955624935450) (lf 16980353213)) (node (node (lf 53328528777241) (lf 125356808634426) (lf 53328528777241) (lf 53328528777241)) (lf 4362592303) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 58829979623499) (lf 59930565189709)) (node (node (lf 5570207763) (lf 12080021509) (lf 5570207763) (lf 5570207763)) (lf 3557187619) (lf 6107586627) (lf 1657386792661942320)) (node (node (lf 102815008776339) (lf 14227767313) (lf 102815008776339) (lf 102815008776339)) (lf 32439015923739) (lf 68725987057741) (lf 141303956250849)) (node (node (lf 2885984291) (lf 14227767368) (lf 2885984291) (lf 2885984291)) (lf 35738222010417) (lf 7181459491) (lf 3244331))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 6241755205) (lf 132507057873069)) (node (node (lf 83417800140907063963435012) (lf 15435874309) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608782356) (lf 120960574849172) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 16912449553) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 139103322218653) (lf 3350935)) (node (node (lf 12148056227) (lf 138552693194836) (lf 12148056227) (lf 12148056227)) (lf 9445602264933595480224) (lf 1892455) (lf 3522871))) (node (node (node (lf 1679533) (lf 3473779) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 7449747535) (lf 9298240007368015970476)) (node (node (lf 2080579607) (lf 12482723847) (lf 2080579607) (lf 2080579607)) (lf 1396149973103820838) (lf 8120967193) (lf 2072763)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (lf 106115557138589) (lf 15101321423) (lf 3244303)) (node (node (lf 15503581351) (lf 131956697071716) (lf 15503581351) (lf 15503581351)) (lf 55530236715075) (lf 15638257893) (lf 3178821)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (lf 58827831894059) (lf 56630151012419) (lf 13355938164705535279146)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (lf 11216124835161333661712) (lf 62128917192777) (lf 132507192058063)) (node (node (lf 828746454143238280) (lf 16912449543) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622745) (lf 999920078253801626) (lf 7449862207)) (node (node (lf 87046200935750735069642768) (lf 136351925076026) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 516155) (lf 1153045214564941984) (lf 3391779))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (lf 1417261) (lf 12175256455500821782594) (lf 68727060930661)) (node (node (lf 5570256915) (lf 12885426181) (lf 5570256915) (lf 5570256915)) (lf 417811) (lf 6241820755) (lf 132507192074449)) (node (node (lf 1286173) (lf 15033171985) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 105180088500219139439820828) (lf 1157563659344281824)) (node (node (lf 3422871587) (lf 15435874376) (lf 3422871587) (lf 3422871587)) (lf 11806208975238511067168) (lf 1603340847750594628) (lf 3244337))) (node (node (node (lf 368657) (lf 3211631) (lf 368657) (lf 368657)) (lf 15906250925) (lf 13758980293) (lf 139104127639757)) (node (node (lf 117108257235091) (lf 16107044869) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 14899789974) (lf 679987)) (node (node (lf 12684861589) (lf 105563317338136) (lf 12684861589) (lf 12684861589)) (lf 68723839311901) (lf 9298167940976811278492) (lf 3547567)) (node (node (lf 125906229436579) (lf 128657491050586) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 1612345298024710182) (lf 3440955))) (node (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (lf 11879702699) (lf 6375989319) (lf 62129856929895)) (node (node (lf 10671546515) (lf 1105992) (lf 10671546515) (lf 10671546515)) (lf 1396149972701069334) (lf 1794139) (lf 138554170359994)) (node (node (lf 10671579287) (lf 123157382692916) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 1008928926708908190) (lf 3473683)) (node (node (lf 12416508069) (lf 131956831289446) (lf 12416508069) (lf 12416508069)) (lf 55531042054213) (lf 136905372803301) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (lf 10994736881380318609451) (lf 15503843527) (lf 15906726059)) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (lf 132504104607919) (lf 132506252353743) (lf 1080995317913600174)) (node (node (lf 50031738724379) (lf 12080021521) (lf 50031738724379) (lf 50031738724379)) (lf 16711688377) (lf 68725987057755) (lf 210014103650366)) (node (node (lf 106113677893785) (lf 119859653066816) (lf 106113677893785) (lf 106113677893785)) (lf 516127) (lf 6913040483) (lf 3227941))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (lf 7315234859) (lf 1053962173398221003) (lf 68727060930605)) (node (node (lf 10403111059) (lf 14227767301) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 51132995624981) (lf 132507057856721)) (node (node (lf 6241361947) (lf 15435874321) (lf 6241361947) (lf 6241361947)) (lf 35738222026805) (lf 123709890977949) (lf 1157561459784024256)) (node (node (lf 11476983971) (lf 16912449608) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 130307766132933) (lf 3391797))) (node (node (node (lf 630829) (lf 3375473) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 14832771277) (lf 132507057823917)) (node (node (lf 117108525703317) (lf 16912449541) (lf 117108525703317) (lf 117108525703317)) (lf 101167217803412) (lf 6510256201) (lf 141303956185273)) (node (node (lf 2214846491) (lf 123155503644696) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 6510338139) (lf 3178765)) (node (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 5570617411) (lf 131407143297191) (lf 3277117))) (node (node (node (lf 9961593105864873607174) (lf 3506553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 14966989007) (lf 62129856897071)) (node (node (lf 1677910037) (lf 14630838362) (lf 1677910037) (lf 1677910037)) (lf 8120639541) (lf 51133398278219) (lf 208915598770236)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697948) (lf 53332690051105) (lf 3277077)) (node (node (lf 15637880997) (lf 136355146301546) (lf 15637880997) (lf 15637880997)) (lf 125907840311491) (lf 1117024664621465828) (lf 3457353)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 5436416071) (lf 68727060930667)) (node (node (lf 1204243) (lf 1089553) (lf 1204243) (lf 1204243)) (lf 16174817457) (lf 1080987069898653840) (lf 62129856946225)) (node (node (lf 10404368998033204142098) (lf 12885426193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 51133398294557) (lf 141304224751809)) (node (node (lf 8264866511433774596240) (lf 128655746220096) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105565935583390) (lf 7181492323) (lf 3227943))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (lf 4094009381) (lf 7315497035) (lf 110016824881924623630434348)) (node (node (lf 46732801122323) (lf 15033171973) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286613) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 4093878293) (lf 16107044881) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 123709890928845) (lf 3219847)) (node (node (lf 55528894341157) (lf 126458065109076) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728417) (lf 129757943210148) (lf 3359031))) (node (node (node (lf 1679505) (lf 3482023) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 15906611405) (lf 139104127590573)) (node (node (lf 7822122132367603810436) (lf 10200743943) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228325415) (lf 5704851481) (lf 16712007864)) (node (node (lf 4228112411) (lf 131951596797976) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 6376087583) (lf 3293453)) (node (node (lf 6912598055) (lf 136354475212896) (lf 6912598055) (lf 6912598055)) (lf 13624713411) (lf 127558852591782) (lf 3440961))) (node (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 16040714443) (lf 7449960527)) (node (node (lf 3825410069) (lf 15435874311) (lf 3825410069) (lf 3825410069)) (lf 35737953542169) (lf 52232909905947) (lf 17249050861)) (node (node (lf 35736342749213) (lf 12482838586) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 6510321697) (lf 3277079)) (node (node (lf 828759099600830600) (lf 138555109113976) (lf 828759099600830600) (lf 828759099600830600)) (lf 1026932878448541828) (lf 61030211084331) (lf 3293515))))) (node (node (node (node (node (lf 286727) (lf 3227987) (lf 286727) (lf 286727)) (lf 1044936280432214152) (lf 43435608825923) (lf 58830516477995)) (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 62127843434569) (lf 132507192090855)) (node (node (lf 88520954912905) (lf 16107233392) (lf 88520954912905) (lf 88520954912905)) (lf 12953526453) (lf 12765561280206010400794) (lf 141304224653533)) (node (node (lf 53330676293661) (lf 126456320278586) (lf 53330676293661) (lf 53330676293661)) (lf 532543) (lf 123709890896033) (lf 3178785))) (node (node (node (lf 73733) (lf 3342687) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 50033081278531) (lf 59930565189677)) (node (node (lf 1812127763) (lf 12080685108) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 6107586579) (lf 1657386792527724592)) (node (node (lf 120409073901723) (lf 14228267092) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 68725987057693) (lf 141303956250817)) (node (node (lf 3422855203) (lf 14630469704) (lf 3422855203) (lf 3422855203)) (lf 35738221944865) (lf 1876069) (lf 3309867))) (node (node (node (lf 9739988966106397196292) (lf 3441003) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15906218155) (lf 7315497029) (lf 139104127639781)) (node (node (lf 83418980732527781374738436) (lf 15436128358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363446580124630417428) (lf 120960574849172) (lf 9445818463007429755056)) (node (node (lf 14832345243) (lf 16912621692) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 139103053717709) (lf 3416479)) (node (node (lf 15369281699) (lf 123159932829786) (lf 15369281699) (lf 15369281699)) (lf 9445602264933327044768) (lf 61029808365607) (lf 3211577))) (node (node (node (lf 918828892453732484) (lf 3539315) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 5302214727) (lf 9298226494919463764140)) (node (node (lf 10256524826167014998022) (lf 12483354682) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1396149973103820822) (lf 8120770585) (lf 1925339)) (node (node (lf 10805829783) (lf 12080185396) (lf 10805829783) (lf 10805829783)) (lf 139101174472885) (lf 15101321375) (lf 3260687)) (node (node (lf 127005338427555) (lf 136354743648356) (lf 127005338427555) (lf 127005338427555)) (lf 55530505150531) (lf 136905372803303) (lf 3195205)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 12027628456416746422278) (lf 13355929156955920744490)) (node (node (lf 270353) (lf 3408255) (lf 270353) (lf 270353)) (lf 106114751783085) (lf 101553310987325458780586000) (lf 132507192058031)) (node (node (lf 828750302635278472) (lf 16912539772) (lf 828750302635278472) (lf 828750302635278472)) (lf 16711622837) (lf 1810525) (lf 25636487262)) (node (node (lf 106113677910173) (lf 138550948364346) (lf 106113677910173) (lf 106113677910173)) (lf 4228341807) (lf 9445746397716005126304) (lf 3424547))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (lf 3288703019) (lf 12175328513094859710530) (lf 62129722662989)) (node (node (lf 82814444134824463330082835) (lf 12885991488) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840803) (lf 5704933445) (lf 141303419363505)) (node (node (lf 2214830107) (lf 15033573472) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 123709890978005) (lf 1157563659344281792)) (node (node (lf 6644129827) (lf 15704342600) (lf 6644129827) (lf 6644129827)) (lf 11806208974138999439392) (lf 1603340847750594596) (lf 3309873))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (lf 12684992677) (lf 14832738507) (lf 139104127639725)) (node (node (lf 117108525670547) (lf 16107217008) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 1818774) (lf 203416228479026)) (node (node (lf 14832345237) (lf 10201137176) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 9298154428528259072156) (lf 3383707)) (node (node (lf 12148121765) (lf 131956025983066) (lf 12148121765) (lf 12148121765)) (lf 5033730115) (lf 1612349146650951718) (lf 3506491))) (node (node (node (lf 253959) (lf 3424633) (lf 253959) (lf 253959)) (lf 11879702695) (lf 7449862223) (lf 7584211051)) (node (node (lf 711652314142883974) (lf 14227767303) (lf 711652314142883974) (lf 711652314142883974)) (lf 1515577) (lf 52233044189267) (lf 2072701)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 1843297) (lf 3178773)) (node (node (lf 15637815463) (lf 136354877866086) (lf 15637815463) (lf 15637815463)) (lf 55531042086981) (lf 16175145189) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (lf 96218878664867) (lf 1035941177349128326) (lf 1071986469458493610)) (node (node (lf 1319057) (lf 3539327) (lf 1319057) (lf 1319057)) (lf 12953460909) (lf 132506252353741) (lf 1080995317645164718)) (node (node (lf 50031738740763) (lf 12080783412) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184537) (lf 53332555816989) (lf 210014103650366)) (node (node (lf 123708011454621) (lf 123158187999296) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 7181475939) (lf 3309861))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 3288703013) (lf 1679437) (lf 68726792429645)) (node (node (lf 84672462880915) (lf 14228168788) (lf 84672462880915) (lf 84672462880915)) (lf 33538661834773) (lf 6241820741) (lf 141303419347153)) (node (node (lf 2214830101) (lf 15436226662) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 121510733455565) (lf 3162371)) (node (node (lf 93469629776035) (lf 119860995244116) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389105) (lf 128108474179749) (lf 3424565))) (node (node (node (lf 9887797121271134814212) (lf 3408241) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 15906513101) (lf 139104396091597)) (node (node (lf 117110136316053) (lf 16912523388) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 8120967253) (lf 17181909224)) (node (node (lf 4228128799) (lf 125354526933016) (lf 4228128799) (lf 4228128799)) (lf 106115557187757) (lf 6510338127) (lf 3195149)) (node (node (lf 8412526040113556504708) (lf 126458870415456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5570650179) (lf 130857454854342) (lf 3350935))) (node (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 16040730831) (lf 7584211023)) (node (node (lf 2214797335) (lf 15033171975) (lf 2214797335) (lf 2214797335)) (lf 4362543129) (lf 51133398278171) (lf 208915598639164)) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401632412) (lf 6510338129) (lf 3293461)) (node (node (lf 15637717129) (lf 138554169589866) (lf 15637717129) (lf 15637717129)) (lf 125908377182403) (lf 1925227) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 5436416069) (lf 62129722712141)) (node (node (lf 1543675923) (lf 1187973) (lf 1543675923) (lf 1543675923)) (lf 8855301943827497320592) (lf 6107603027) (lf 1657386792662171728)) (node (node (lf 87421711769747) (lf 12886089792) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399019) (lf 68725718605901) (lf 141304224686305)) (node (node (lf 8265006124671624773776) (lf 131954281152576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105565935485086) (lf 6913024067) (lf 3309863))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 7315234853) (lf 5436448837) (lf 110016824881924623227781164)) (node (node (lf 29139004497941) (lf 15033475168) (lf 29139004497941) (lf 29139004497941)) (lf 31339638464533) (lf 14765695172) (lf 9445818464107210014896)) (node (node (lf 6241361941) (lf 16107315312) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 139103322218709) (lf 3227907)) (node (node (lf 10773132750418740527108) (lf 128657088397396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7121298999747529801888) (lf 127558718357668) (lf 3408183))) (node (node (node (lf 1286277) (lf 3359091) (lf 1286277) (lf 1286277)) (lf 7449485359) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 7822230220957683957892) (lf 10201653272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228325399) (lf 8120868889) (lf 140754200363192)) (node (node (lf 6375596059) (lf 136349643374616) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 12913153249393756454942) (lf 3326221)) (node (node (lf 10847144907794593103878) (lf 138553498501216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13624729795) (lf 130857387475110) (lf 3522881))) (node (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 14966972615) (lf 7449960495)) (node (node (lf 88520954929301) (lf 15436144742) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023605) (lf 50033349713947) (lf 17249050845)) (node (node (lf 35736342749209) (lf 116560715481146) (lf 35736342749209) (lf 35736342749209)) (lf 4362592315) (lf 12986944728738600452128) (lf 3162395)) (node (lf 1044936280432230564) (lf 1026937276495052932) (lf 59930565173323) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dfa5c3c387106e2e161728b8391222e0643887c096ff244c5bec4dd12452dee4488b7990e220f25bbc5eb0dad2dd630d86e112752dce4938b7189b6248a5b7c66f0e1d2db657185ae96d70c3c36c4b69946216ba5b3c6e50dc6246c4958b6587062a3a3efc89707561d363a687de96c728245a74b61870e0b92504ca0910692d7e246869e96bb143c2624b5b87d616b25acc6230df52d5e1bf82e696ab1c7c3854b5383120e0c1d54b518b2e18941f785ac969f188c37a4b4d85ca2b0656087c09697165c5a4c61b0b591cee43d873a9447288c03a4b4785420b9a5a2c6110c1610f42164b438cf62c225a0c30f040d2cfe33d85ca967b0cd41d54b3b85fe2ce6151833505851d563aa80569417282c4374b3787da16b239cc2a70e6f1ce439b4b3586921bda599c6990d852cc606082c4965f0fb4596c5ad141620d2595c0750d0a1da441288508fef082c10785030a02045408c842b084a2872200c8790fed0dd61ee844d08010dce1ba806106e52ca637b887d164f1d3c4458a14958b125c5624a8186d62a02592c45708a616ea591c68f03ce1762589c41516252c8622c83fa963f11642004b1d8d1e1b1258dc6e30aaa274258cc16702e60f12421c6fb10fa1d3c421885f0c1213ec3674b17862606640874b0d86ce0b4a583c5650b1128e63478a3895df19ac38a4a8b83322a2a2c2c0d702150b8e1718585114a0bd42c28b0d11491eee3dd8aef0da5161645882e30b0a136c45a458594aa22841868b0701c2035c08584c10b0a133a58ac29d07812ade0158029156d1fd642e87f496271a342eb4b1191161d3c587c86b0da52c1e58382e2961b0b8c01580290da621b43a387b5156d2c2e464862311812c261c38710960f22f427088b0960b0c4436d4b038e9e222c38b4b0185de1b6a57fc74b0de52bf617786dc8e9729cc43e42e391a21d2c17786dd0be60b8a3a5c8d10e9629544508a9186321b6a3a5c0e111a2133c57e874b114a1b7454888ad0e4e0b8e17188cc952300ac01482a1058e1ecc3a7888b15212bf652a88a10e962294070802b00520c5c45682a1058e1ecc3a7888b099e2a462a98837870e1c4a3a5c837115a295445083110db61c9c46686dd05c717c42f5874b1182231417185950ce22a445324afb949a20c254ccafb118920de52a88a106221b7436d838715321c64466874b8be217ac46088c514ca19c441b87110e96224a54cc387074617c42f585f3118223143998a6515c62a6257dca6511812be60e98af78bde16f23e9c87b0fa52bd60e985ef0c8216f2232c46308c92bce1838ab295e30c1c5454aef8e9a21da576c35505a11dae183829d077d1d1603a87450ed52bae19f832895d30f6c20b4ab785420b1a52aca55156d2afe329806694ab29544568abf15992b9e340870e95cb1c4c571ca731061295607c80e1070e2952570cadf0ded295657088a5054200ac01484cf0aa62952570c02d005629f42f985f10bd6233446088c50ce21654388888b0e9e20c42d84a65805a00ac5324ac58ca61b1a32bc65715892b7e50487b695bb19c456dc5950b912b662ca85cc95af165433885ca95ab1c3c539882895a709ec0444ad18bce1b5a567cac90fb51196232870e959b0c5436d4acb86161b6a564c8810f692b1e2b084ce906722044194ac58cb2019a55fcabf11612b0e369867114b12b0652f8710957f138c27388bd0e52234255bcab711a12af633d85d08f7b1ef444687d895771d24437477f90f21dfa55cc86f10e21f7255bc4e711612ad6389846f0e211e0643d878094ab0b1c52a87b295670a741e34ab187f2019a557c33b0ded2ab636787b3111a217a555c3f3097d2aa632e8066954f17ac552c3150db12a8e3a7888b0e1d2a862a9870e953f21b454ec88110fd2a6e39486d695331c94388867111992a5e2b384ce952b0c2c36c4a9394321eca548c8330b961d1c41d4a8f8aaa1c4a546c4cf0aa61c4a545c29d07912a2633585d8950f0cd41934a858e9a1eea541c315053a0812540c36900cd29fe38e86da901f22044074a7d861e1b7253dca250f7129e62ce867b0b9129de29f84be94eb21ac539c88d111529c631688c094df29344354a6d8d4a29ae437887110b129a628a86f694cf102c2e44a658b2a16c23cec8690f391f263a787c894c70a8c530c02b00520b1a52fc871112129762ce86ce94b729544354a5990d6295e3a7888b0e2128be51787b494ab1d3c445871294a7127c45a4a518e4a1b5a527c2a3067e0b0a526c88d1071292e1f685b0949316542d74a478c6618d402b4a4586c6019a521c49f0d9d2906150888b11221d3c3a487b30fb21f0416283ab01e60b9a3f2c7f710f21f9251fc5bf0b7a116c32a8066947b16fc2de845b07f528ce2408a329477165c30d860a94731a340444a378b2e188c3044a35911a210a519c27f011128c64198a2f910221b2516c85d107d28ae0ed81dd141f283c0074a2981720b1a513c8730b5a28963a5883694471d8c510c0570e7b1cf43ab4a1f8cda172a39bc737001d287600780570e6e21e43aa4a1b90d6286644687bc942f1fdc43c88008c9b193c3268066942b0e343884a138c5a28461a486f4941f01d439d887b0ec528363b1807494171bcc504c7491105281e06884c2940b071416a4a0381ae130a500c0d901ae019c48982f7123d27fe17a82f912c9) (ReplayFast.packedGroup 6 0x1d2c37a4c518c5a2712627c66b0bad31360ed85a10b95312e2aa8c498cf61c3a623c33303720b0a622c1d315d9310e31686a10dea0a0c19983c09883154c2654c3f83b207f261ec5f30db130ee2f886d8976318b437a4839976220e261cc4e3134930de3508c358dea30ce54e8856957f0bbc17a896906aa0efa330c655157d197e32f80650cc11fb643c87ec986316bc2d9859907e130be154838d065130b603180610cc50e760b98177099d0e6e1ce808307352ed65da8a1498571b2c5c58710945f28bc1614c298a92151c0334c278a8615140334c2580c601941b84c23891a19b430e869e9843262419d899c947b28f401a85be983f115c24c4c1d8be62daa60dc8610d9d30660e385bc95a7010c5694c17806200d42614c1592fe304e4be84d51305290e1f68a430b5a28944324c118b2a165c4f5476190f21d82607c3dd08652bee2e48afb0b59303601880350989302e15182c2980b188c379481190e220423e0c69f0f82215a5fec87110692e2e5fe88928aa3152c2a88539124e14cc5c54b73870e300a2a8c50f0a962dcc4a189470e9e133c0708551122e1b9c375893b12360cfc594838d0cde19ec601893f126e247c5e0c72715a115462a585510a5e24bc5b989430e9e133c2878bab178e244c2618bc1071a1bac48d4bc1899e03844a38bc1180a30263938aca980b247c0c482f70dd6246c19d82a907561ef41734bc1928e3014388830f0dba0b545e085b7126515463a78b731286152c4a3809b012e016402e850f0aa216443928729127e247c1c38c050e22223c440887f17762abc5cd4c078dd2246a602c93f0cde1b9c49d4c0385422cd41788bfe980318b456e8bbf0de51fce43887f296e72dcc2a5852f173d2ffe4418b8105cd1f163f087c497fb28b42e44bfb83a607f25fcc38d05cd2fde00f841301de134a5fac5950c5a2cda5f1c313077d1f064408be28a971d3c04d809700b201743e0854b0a9e1bfc2c84be991222f66438886f17af0be436947c18f82250c5eb8bd8976f29d43874b3396221c4a3e0cbe917b214fc49787c1126624ac2aa86e10e0624ec599893f0c3619bc491848d176d2cce04d809900f201ec5688b3297e70b9c5f8c0e1099d2fbe367870f14bf297c4314be98dfe2f663e089330e9e026c04b805900ba143c4a3854d0b222f641778be9127e18b4379888310e220f45f7894309961b742028add0bd624da5f7cbad17b12fb648984e712452fa63958725123e0be44a14bd98e9e026c04b805900ba15342c889470f8224cc44f88db0a1e2f644a187250e52133c49f891f099618b420286f3110621f4438888d107a222c56e893708262fa41fe891b09860e0c0588711004619ac2f58beb83c617625f4c6e9127619bc5844bd98e9e016402e854d0f8224cc4a3850f0136025c2c886d3141621b449f88810e5621fc48f86f3155e188c5cdcb9b12351f065ec805900ba15342a789470e9e026c04b85910a1e1f044a18beb17d2245a5f5c50f0e9e2fac4a188db00f6132c20b83db0986248c06b8be497d7250c04d80970b22251c26584cf0826248c5f7891717da17845f54bef8136025c2c88be997d2220c438886f175a1b4a5f4cb3516fe247c48d872b17d224fa5f6c9471286026c04c807900b6227c46d8bed0e56247c17c86d310da21bc440887110fe224455786f30dee246c30c83330dd21b042de866b039a1c44011822906fa02d41984bed92862fae3978beb012e02545e3811117c92fae1848be589ce244a3e0c09b012e16443928729099e247c49f8be512361f045f4cbbb17351f06070893f10fa223444583870f821c4417786710dba178c49b47c190fa2234445888310e21f041c382eb0e2207643358671126e2f9e2f185d897cb03841c18aaf110621f4438888d0f82222c388866b0ce224dc2f185d90dba076417782ea97c721fc3794bd997b2248a5efcb110e212f665ec894317be24bc29f84db124d2f8605a84ce97bf13844a14bdd8cde2ed45b74bd98be22f625edc85d10b52f6637f86d697af14fc5cf4bd58ca2026c04c87190bda1b1a5e9c1d30bca16fa5e8c3830e212f3e2cb85ae979b17942dd47658eca01d25e5c5e10b752f261c682a90e262e0c173482d905e20b25e3c07711b6035c06880ee977718743794bb981c20b9a5d5c097012a0c445d54b979226035c184811096ff0cfc37b474f97722eec3a786db12851d3e5dc8b97128e2dfc2a9850f175a1d3a5ddcbb9172e251c2a9850f05de2eec3a7894294171b4c3168a0a8e9f026404b8b0f0e9e222c389883706fa247c1e28333178b1bdc3a3c87f0e8e2f0e43686d297771b5c5dd85f112652eee5dd8bc191161d3c43e86f30c5a17cc49f4bbf949a21f25dec07711b6040c05880ee977720dc18a891e977301ec03b85830a1615b25dbc70f176b1a7c5d9c88b1763223442a4baf86fa0ccc1df4bad812e025417782f505f6245c4898bab81ae04425d4c74b0ded2e9e3798ba58e961c3a5d1c4e512252e8650586d2973f24bc2708922973b24bc271892297371ba449d4b99953a20aa5cbcb7f00f601dc29c853f0ad92e56336859d0b912e4e15082c2972303842684b8f81a20b5a5c5cb8b125d2dfe5bf8b8f125d1d2641e874911221c3a5c7cb8b124d2e3630c85ac971713544914b8981820b1a5bfc9270b062dcc4a186db0632)) (q (ReplayFast.packedGroup 6 0xee621f883f03e623c44938397073202241be885b05de0c5418983b91386254427289b917be19ac62781f10bbe11cc23f859090b727046218c7513721b9442d485d882a177a42dc9c3107e07cc1be89c518821c44448888f112621c4440885d10de21fc42d8c87137631ac3694c878c5a1b4c379869f05f6143c24289510332164a620c1f3138a270c21f883f11e2249c1cb839901120df4643896905ea313c2f286d3137621bc50588710a1e22446208712990f10fc0f989c5138620fc4788927072e0e64044837d188a26ec3168c8d10da21bc440887110fe224437987130a1e31062a98c4108e6162263acc9b188710fc41f8aa690c32ecc38848359102218452e443f887e26f441f81f311e2249c1cb8399011220d44dc84951886270c63a83b90aca164263acc8911e2249c0f983970732022424a829d06fa31d46438bde99130bd417d896912a20d540cc8af0990f249c45b866b0cf61b0c3ae89be98eb0d640cb83c898870c5461e483598860c5418988351385310e6218c9a98a306541e44c43887e20fc61e488b890611d4362483d8d7e11dc363443f937a07cc4e08671107e0df462889c3087e26e441e82ef17bd20f64de89c1188607cc338837d0e22222c448887110de1b4c17a82fb18d625a44a889bb06aa066431683c905061a8221fc9bd138231444e1843f062620d62728950887f26f44e08c511386310c0f9867106fa0e8c49288b50e22222c448888f10e2220441a883d10de21fc369843f18d626ea628c9a5107e0c5461d89bb18a216540f9867106fa1c44448889310e2217441a883d10b616b456e841988321a7a628c6e518a1313e20a8c4e907f321c4dc81f311e2249c1cb8399011220fc63a89c3191a21bc4388c88991b23c449386d305f625442b28c8c991320fc0f988f1124e0e5c1cc808906fa224438984151881321e64d8c75907e07cc1dd8c718bd61b7241fc1f306fa31c44e18c75137631ac41f89bd1586270263acc71138620fc4de859518e2270c0f983bb06fa270433889a509c226e439189c50c5a1c44445889118ea1a7a638c9bd03e60eec1be83a3124a22d4393871d0e5227044e289b90ce21c44448888f112621c4440885d106a20f443f885b18e210fe3388ad70b2a18b45248add03ba1a7c2d686f5047a123421f4c8187b61772424c85d109131fe2a9858a98ef0e4c3884c6b85de0bd463b4c6385861ede43887b6988f07442de484591022112523c95109ce269241fc72b0ec7321c4dc4757993219f403a876310f61d5c64a862b0c52015a3dac4970b1d1d76321864500cd07ce63189c3134a31fc0f98c63138623c449388b7193a26e43ae89c1053a0f041e3833306aa0d6c1ac8357033225a44e2806700920a8417a86d3092e21b4439888110ba21fc3da883f0dea0b0c6238619037217bc2f486c303fa26ec4de866b03b216a42e5475d98c6270c4d28925116a23bc640896905ea1b4c436887310de220442e887110fe1ed442d889118d61d7414186a50d42121c5238c438dca2712523c2f505421c441c9839500ea1d8c43d87571912291a3aecc6b18c6270c640896905ea1b4c439885d107e216c43688810f6a21fc1508c9d137207cc4788925116a249c45b83c1078e0ccc1ad8199138a01246218c470dea26ec3ae85e5189a26f2640cc9d1372318c4e181f3134a0d5464083c2993b318c64dc9c3190f13844d247618ec201d20f9cc63138626940f989c10e56321a64cc527192f0d4437b4c958dea1bcc1a8834f0a4a015a649c26b04d20b92648c395191f156438941f398c6270c4d281f318ff0c4c63f4c8b817e0d441624c8986a21bdc55fc13f058907ce63189c3134a07cc644488b90b22154438888d107a21bc44586d30e220bd416e896915ae31144dd41f383e6187463441f383e61a6c63186ef0e5a322c4e189a511e2249c55f828305221a8442c885510e2223441e886f11161b4c388870f05ea0bec16e855312d2254462289bb15ae26f4646c4cb099e10540758088991723c449388b70cd619c44de85d70bb2105420981e503c60224011856703260494076817883e7318c4e189a503e632264e28723190f13844dc475d8c6a1bdc16182c5038204fc3cb875d148d320e02b875d904a1d720f9c69b18c61bbc39689c3134a31ac37489bf0c3a2afc14181f30d422bb442c896910e20bd443786d2957f1ba44df861d19060ccc1de86f5157e1d1a642cabb0da5320e1df8c81833231fe273895098fb187437a4c7b8a2a26da63cc6bf08ae1b1263bcc4512d1318e6318acc98eb21c441a883d0b5a106456e4c6d880a132a61acc350d3d318e6368315134a1c9c38e8729138227144dc848d18c61b742f589bc98e72dbc3a58bba98c7318c638c9bb18df17c436e4c638c5a1a7c42c885510e2223441e888b18c531b618a8927116e19ac6368c6f138217cc14e86bf07821b141ac835708ae019a637c671154e26f2636c727138231ae3378c698dd226fa633c197078931962ca89ba98c72b742028c410e1d1fae2b084ca887f0f3421f473b8e76003a21fc6a10d3e0a2421f87af07e220943f5473d8512015c39e87aa98c3015c1f887590fd321a43f44c5f84ba096c1724c5d81720b12623c3c1188e081a3f3c87b0fcd30fe0dc8c3e98b7186c4df4c5997661a8262bc5150de5315633889bc98a7) (q (ReplayFast.packedGroup 6 0x35126a7c33f0546353616280b91a972dfc6a4c50f0981351e436886b0f9629cc19484f30e25351628a855516fe350e3a587129a83056c053811c9a7f1edc3e648218a5a1d0c4104d3d827e1eee3dd82c49a77178c36b4d398f960ca269bca9d1a11310e62180c69a6b282437a4d338cf627ba698c601042534be22584989a5b02e426088ee9a5713044e14d2989c22482693c3f7097d12a6004800d0951349637389d89a4718141094d2181860b2268fc59712e534764ba867112e1346e4b9866f12e9346641e84989a2f166c2cc873a9a2b275c33d89d89a271d14413855e9a23276c33789d89a1f1284251873a9a1b06d41134d0b959234263df888f05ce33243894cf7866a33da683c4d709aa26ca60dc2e71926306c0734d058af20eaa681c3ed0b65340653988e699ff19c44cd48cf9186191c32888cb0cde233a67ec99d0cde267a67dcc1f114533e625085a30f1d33de060883f19eb2b3c1624181866a06041d54cf385460cf4678c0c30589010e00d8017008533be305843d0c2133b6050811c99d7192c2e04ce98bc216f2245c62f09161a7a673c89119cb1edc1628ce381721302670c9fb0ce227c266fc4e31369337626a896699b7136c4d44cd98d0e175a66bc7d1112d33564eb867113b5334e3388a1499a312842518736999f13544d34ccd89aa253a61ccc3912a1332e3df888f11be0e341738cc98aa62fc2663c4a70e7d33164e986e11399330e271896097bb186c2468bdc99831b4c53a88de997f24d447e8a22997b19bc50a4cbb93a213844d34cb98b4632de2528808996b0cd41624cb383722cea5dbcbb70da532c627089b4995f13844b34cad837216f2655cb25093132a62e48a2d11262852653c4a7094a045c5074ca593e612344d74ca388021d5264ec5e30bda327424689ec99430e3459f4c9f8e9a225a64ec5e31359326e18b86de97df167433d8bee992b223c3874c8d8bc6175a644c0d5098d321e1fb83e098eb11cc24c4c6b87220e3c5114c4f8bce1b62622c1191439310e3b987589883029c284492b9256006c00b80190fad30f61518808983f0c5c36d4c1b8ef61d92607c8df17ef20244474bdf83161d0c3c44b1b9636277259fc2a905c92c8626183db09a12c7e4ee851513a12bee1bf833b0751243e06c836505a5242e03d80770ad9241e0b5819c920709e413e81b688f711fc23d83e091ff011402084d091f7167459f48e791be239a47ac66d0c1123c660888ed8c4616b2473c83712f5238e2cb85ac913f227c4f9862313c9237e1c6871291b7260c4be84e31295235e4c382a9071a0c9a463c03300620b5245dc8bb118e13842738954918f26a4272894e917727744af84e31365227e30e862d13c522364ea84e512ad220643d854d097d21ee261814f097d21e65bf86f30c5a25ba438cadf0de921a6031812890cf011402185de90cb0ff425f4023919e008a431c8b710cd217e46b886490b7234c431484f9196217a417c8b3109d2096453882e903f228c412481d918e207a40cc8c31039205e45588188faf22ec40b426d913e1f5a044c26d10b500fe017803e804f023401b80268037006c04440198032022200bc0170111008e483802290cf23c40114865921e008a431c90b0045217e4818022909f23b4011482f91c6008a412c8df0045207e47f8022903b23ec011481991ce008a40bc8f500451f5e46d802280ff01fc011407d80fa008a022c0450045010e02180228103020401140418082008a02bc7d700ad003e3eb800e8f631f5c3d84075904a01d23a0c8250e811ff641287fc8eef20943bb475b909e1d6a3a1c84f0e851da643487688e7f21a439f479590d21e523bdc8690ef51dce43487728ea721a43a9480b90f6207a3fcc87b0ff11e8e43d87a28f2721ec3c9477190f61dc23d0c8790f411e6643c87988f1f21c43c743d990e20f623b3c8710ecd20264408c1a836322040d84807910220623e5c8810f951e36446878c8ebf22343af47e1911a205a3e8c7e10fa11f8e417881c8d9f219c367478f90c61b3a3c6c85f0d9d1e2e43286ce89532024254476d901612a23b4c80709510f663f183d883631e340d847678f1e06c23afc78b036102be3b680ae80eb1da403a475b8ece01d202bc75f00ad1d663ac80568e871d6c02b400f8e86003a3a0c741001d1cfe39f800e9487165c5214a4185e62902574c59515f528ae01d8a2a957b006c5fb4a0180622802552c59d1579123e2f88aa481cf00e4073428b81220a2a146c0910519062e047818a831b023c0c640c78052031a144c091051106fe01581be838300ac0e041df8076077a207c03d081d0fc601683f0808f024c2474027804e011a248c0930921031601480c490b7026442d4a5f860e311252ec09b183d28e60228ae8946700d4590449d806a2c7a20bc045082d0ffe01a83fe8937026c24e4499813612620cdc09b0935036e01880da81bb00c406e40df8062037a024c097033500fe01f8048833b025c0ce487f808a28ca077c04101dd0fee01a83fa853f026414f419f812e067a0f4c04303d10ff601a83fc880700d420141d78066075a437c44d181d0dd601a837490b7090c14f483f83120bf41d5437b80ca0dea21fca5d14be1c5a1dcc727187907ce0f988f1124e0e5c1cc8089107e10fc1dc829d147217a43628495134a26e455384e11385) (ReplayFast.packedGroup 6 0x2ca4441887d170229cc3e482e7156a0ca404f80f502b6306a739c0150026004428784b91ce53876018802f1c393976018802f05de0bcc73d482591560e34154889d113200540098011117e3a4c4128d45067e39d45bf8b29110621f43db8b8114e61f246488ab506520c9c1328a0d0f02218c46983151d2a0bcc67d87270dba31bc72e4e95858a0b9c0988d409d2700c400a8013002200cc74482d510b60c24272881e87630b541d882d69d230f3c2164863802a004c00888628fab1d0c3ea83529d1300c40198e889d1f1b4c3c6886a9d1b0d9c16b4e8b89b613846e088be9d130c2c16a4e878d3e10742e4418187020602647c391191d39c673883aa9d0b0eb409c83a8919f230c46785c09d0719dc2ab870e9d030e545064e7f83ca39f614882809cf738744514e798726324c3884863806a00c426b88629cef227400a8013004a004433586870e221c3c40e83931c662b6a431c4c310c539d600a80130022143c2918e73981a218a738c17b01c200c401780f70212228a737c199078d39b626f881e96d32da43694e6b982e218a734cc17116e399e26e88b29ccb03ac0cf4e638b32166c39b4e618ce230da72ec5eb1cba008a438c8710589397e3948aca9cbb230c1e6881c9cb70f340114e598f1a21f20b5c16b033d2f3e0de8bce9caf192c32480669cab0c44729c0d705a5394603180610ccd393e1b6836f00cd39361bf8e4905cd392e44186f49c9320243df4e478d3e29ac3694e4584c206ac1084e4383a616f25ffc38705422ffc5084e419066215a71fc34d03060eba71ecbfd0f6e16bc71dc6cb058538e60b580489c6b10e41f84dd19ba216b2600c1d30c96192416882d5029a019a5fac59b054a1e3a41cc34f0fdf18e437a44198b360a9440443cd8c5a16543388bf50e1e0f342e48ae9180220ec5bc802d088a20cc54e885914921bd46e6869f028208f402b84650ae6201420f8046879b19c45fa870f0b2a18b420c846d1072216442b8bfd153a16b437983cd1c6a1fbc2074e35888a1f9c25b83f09c6700f471948398ce22fd4387846d083200f4388883902c616543168dcd0d3e1d843a288010fe238d42d68a25110a1bcc71bc4410ae6011a71ac46d079a103a5fac6710b2a18b4448888f11262ff45bc8a9d17b629242d68a6515ae1bcc37a8dcd0d4208f40d1844504b605045108c830f561e5c1448a11037d106633885950c5a2fd4387889111262ff45ed84190b592fd63388bf50ce218b471a841d0d3d38d601e86710b2a18b442c885710aa2ff454e8a73149216b453286f30dea1c4411e83eb028220e4719ca211c552fd62ca862d1b9a216442b8bfd153a16b45fa86f31c630f8c4928e2f8a1e12fa41cc6710c5a099c12e8ad710721a82716c16d01dd38ae2368e2982c62832713c2e704ce0ba2712c0bb054e0b12711c34905fa1edc5fe82cb058602fc05d86cb054a16bc2d886370c720f9450e4ab18982130c0a88ab0948b243c5224a1f8b3a287a710c53f0b11387e00c801b008138760cc81109c37156c5734e1989ba26ca70bc6870bb1353e54e8ac91a9d2c1e24a8b069c2b1b9c437850c9c27134423f8a389c23120451c4e0f87c612fa706c3f91795382e2ad870e9c1314fc2a185330a9622dc54089929c0f125c2c94e0589b62642701c49f0a05380605880da9bff0a6c3614dfd8a7e14bc4e94dfb864e37e60d28231042506a60d481c094af295c43e4df78e52307a6fac62d0d4d37ce316869e9be3139c4d84def8a3e14846354ded90fa1f842804deb8fa222226f4c74716fd379e0cc858c96630bf45984de58982130c29e8de387b60ff26f0c52f0981377e2c6859308ea066a6eec4dd1325376e3948d3a9bb31c3c5b7867113d5375e2b38565008537565a58dd395c62dba6e8ca250f15373e4d584db1375373604980910d49372e4d784db137d37261c78dc78cf21c42554c65b155137160a485929b872ff42d74dbb89b626aa3a7c74f1b7537060188035116e14fc263474f812e026c3a785929b7f136c4e04dbd90ae1a7a6ddc097013616426dcc53f098136de33787109b6b14242808119022a146450e4d2185460cf46904db38da634044354db189ce26426d7c57d075536b66d28da90eaa36ae29286330de536a629383430ded369e07082ec9b4b0d046d1c6350de9368631586f49b3f0ac41944d9d8bc616f26cdc4bf1b330f7422683fc97332e642bf4d97817213126b6c09f01cd28a60dc8a289a6335b40c641af835e34c26cac7b705892b7e56f8b7e9b272b7c1624d9189aa23aa5c5c68108162e2c5734d8f89c623aa6c2c4cf098202c46c24d49817235226c6c5e30db933de17e8cf69b17133c5c08bb89b130e0c3894d8789c626426c2c4c1097e35ac06d83db0a1a018c37384790865341e4e18d0713b9360e32085ba9b031dcc0634d7f8f42084a6bec5e10ca216f26b7c5171add35ee4fa859713cd35e61c18d77866a20fa6baca1b0da535ce244861f0d3d35c66b584c09adf0454281418b831635b63ad87889ad7050c05980da9ad30a8c19e8abe9acf11245104cf7854633da6b2c873145a173a6b1c55511bd35861a086f5046a0c9a6afc391071e28325fcc2a917f135761c18d549ab70c9c19582b1023935664bb8d57995e25b26aac33b03120eaa6a9c917002e006c00c882498f7148c63d4d51871a)))) (q (q (ReplayFast.packedGroup 6 0x8e43504ec387123b0634187109d7f0cec37a4ebd88c611bc34f454b8136025c2a5874f0e36250c63f8723123e0e1c75e454b8a66152a75ec723123e2fa43894ebb84760ea275cc6230b5d3ade04c809500f207a417c82f5123e2fec48b4eb58c6e1bca759c51f0de53ac628085fb0e1d200e40184909d5f146c5dd4b2d8c5a2cb2756c51b0de53aae05884d09d530d141d54ea79846148c42b8a9d17753a9624683ed0d3e39042d64b2f8a462cba751c0d709813a862d886cb058d3a7e14e86be9d3b0dac3264e9b8c36182274cc14f14663a5e00f80dc9d270b54168814d1d250d7e1ae835f00cd3a5616a82d10b7a16fc0a6845b1d27094c0334dc784ba371a745c5eb14f93a2637986f70c660d0c3aa4e8184fe0e8404286949cf7186c59b4e7788ba05440334cc7894a331a73ac70b1ce713142dc82d69ce317a4736c1e50bb12d6e31b8b5a9cd71c8414e86c69a0b34142b886f69a0b22243a68d049cd31c4455a881704be2832733c02d005616ca00ac01505561cfa31dc057109618ea5a5c5a91c7528c63698a311695395e06880d90255393e15082f105c939363368972948b0a1c511401180222912714c0111c9d375e0088dd69c3f004470f4aa980222aa270ec0111cad30060088c009563004455840438022010a03fc01100fd01f6008807c80830044020408180220202022c0110089219e008886698530044614466180221982613c011184d1d76008875c8caf004432b4a8180222a0251fc011147d019e00880668c9b00443264dc186660b22630ca9d10121bcc64c83d10a4a148c6304da3897e33ee22d83fc99e30ff42624c178dca0e82517c2f5054228bc3694bfb860e2fea606c4631c512cf62468bb491ff004447f4adf8356077a50ec1bb054a0b1a469cadf149d233e31c834b0de9232e355858e918f143c59a48bf8a421bda45bc55d0e2522be1a880bf05951aee1e183bf0d761cb2453c67b0e21228e1f285990b61216e24a86bc902f055c0ac87128faf09c414f43618dea0d1654e87da833f143c37940338ce2173a018c1930b15008e1338022804b06b40d182c28047096c1d44015855a128c4044013813e2872008c025114e00c401982d706660044009801500460aa440b819f10be216c1b086f711062aec369834511a50d8601288a70022004c00a80230552205c0cf885f0a1e303445b851b0fae0054008801305521bac40b419f806200cc1b082d68047008c4578387033e216e01288a705de231a0cfc025114e00c4019885b0f8a21dc369819f11a5216e00a80130022228c3ee8abb068a1b4c42d48ab8a361bda451c2e7004a229c01188af006200cc16b83331ce10d1601288a7006200cc0cfc30f05a905ae3928ad082131234352405f868a0b0c01ac237075100be2918b7e804b008c73488a3006a0094075805f005e00c4084816b099d00960088013002a009442f8023115e0e1c01a88bf00be067c73488a305420bc4018802f021203841738b8111221c4c2aa86e30fad00960118025115d22763ca81c0913311b42e44035804622bc0088013002a00d442f8025869239a445182a105e2227444c8031005e0e1c01282e701c204240bd83ab0fba1f643db8a73058a1c4455a85ab013e306a012c349113a226401287bf17022a7456487dd1122284459a82c311660eac3898711156a08fc224813b04be056451140358022005400980350ac21f5c6e0849f0aa6008c457838705420bc444e8899004a1b9437088ab11960cd46848ac90f96201c65c880918160c9c2d282310c0e36d201ac023115e0e1c6e08011002a004c15082f10dca1b8437184cf1156232c3eb80e1093e0b9c7268b810b2e224438880350066233a560c79d03bd230e56082e691670d241d4482f868e33c2412c2f106fe2cf207ac713156a344a011c01300220054735802311a600540088013105e135426e88bf104a228a011c0f5006200cc01188a706aa0b5a431c66f1475207e33e87608b570e5417381610e250b0622286f28047305c01182c11166005400980110b56139c40f484f869e368a3a9c39501ca0b9a2d5c3131c390b0673a88be8047305c07a831d002a004c0088023053a218c45f872b058220ba011c2f5006a005400980110066008c50588c30da621b454e86f30c321702160c03500660b0446185ef0b7d0b0617a82a1113a0054009802500221b4c436887310d620cc54e8ac90fea28b45398a190dee1bcc41c83510c3218dc31187550eb2288442787531cee1b0c35f84850bd220742ca880905820b1c0dd85ab19f61084273802699f7227444c80250816102439b80a905ce389c74042c18b2a1e8450c82a11132009405282c10b620f9439b81db0ebe0b941318214982f03d40088013002a1b9442f4b158e422c5207ac0f5182e0054009801110b6217c00a801300223a2c4174c178022004c00a80f510be305c45f8cfb09b239aa67dc0110026005407a885f0e3a33ea60bcdc10026004400a88251cce207a412c3171c3903d6455882501ea229c60b8e8911a5305e07a8c17114d397629486f2982f00c400a8013002200cc16a8c17061239b445b40f5871a0aa444e8899004a0cfc72e80f5058a1ecc3db8a7314321f24441871111be2ad41738c93065235845bf86f502c21d8422481350ea903d619f838d0552227444c8e7316fe) (ReplayFast.packedGroup 6 0x25449d86e70dd224ac48d83831a8a3b7c48b405b811624cc672892707ee016c02c80f700f201dc03d85510bc616f402e87330dc21b8c34a856d0bb206cc773826c80bb022c69d893280b73b6402d805d17da199437e808b126633942da86d680b33394045893300b6017476c80591d6e2fb42da86650e3a1b5a02cced9011624cc04d809900b217b439386c680b33b6407b892f127e016449d8095128e1c7460f8edc812b187404a405999ca01ec02c8a391d950166672805d1dc20fec04589331db2178c2de8eef011624cc2f1855100b209b40e684c10dba0c5c06d4eef81ee339402e8ee107f6154403b807b0dce15b47734ee181ee24bc045893319ca0fdc5cf4bed811624cc30c864717d93b665d689429daf007406d4eb7811624cc30c865117d9339607b892f0aa212fc5cf49279dae249a5f6c947012b025476c8926973b0cfc4384b7d81820bcc162409581ee24bc04a894312463b740458933126f17c4772490b870e152e5208836812b03dc04a8ee0812f155c57340959216022c4998095038e3adc5ce808b12662df404a81c704da033404b409580f601e403b8bed1aa6242c49b80f7125e022c4998099012a33942a582070bde24fc491848d05ea19c4723454b85de0c4c48f86d306920a844368ac90a95339604b82ef173b0c4c48f807b00f201dc5f68d5305420d245ce88830aa233925cec07b00f201dc5f68b9c812f025c04a811097db022c49981d317da3bb606b8ee3861a0b525bec08b12660fdc2a884be968338bc379490b811624cc2f28099012a242c48d8b7d12863b8c46f888f153a3bac48b81d316813bae19f86f49dd3074c5dec30705a1242e491808b1266179407b85510dd6242c5d68bbd12853b9e26080b1099d3b9618c86dc9dc715442a98bbd89821b745de84ce975f0e1c7274bad81ee13844974ba383b22a225ceca111aa5244e48980f717392cbe2ca8b2e898b035c2624b9787560ebc12e828a96e30a841744a018b36068c2d7408b9402250c07b892f01162e8a087c6830e22099c5b3408b972e21ac50c886d159201ec03c807716e2354c50089430116247c07b892f09ae249c5d682a10626026404b8095021e0444070854b175e0b9a5cbca01128603dc49784d70da62eb44934b719402250c045891f16e22e5c49347ef86821fba5cbc0f7125e025c04a84e5172d2dc65008b709dc32e8c4974a019db2249c2d38a009dbf2eac76ec4e312253b6e00f80da9db3248c76bc0f709aa24ba76acba90e213b2e07b807700f6132c373856c9b3b08e41454be58ab22dd61c5871296cf16542e54a298c46165c5a785af066606e416848d98a2a301244dc6310ea9022e2d380f7125e026c04c807900ee016c03d805d16ea24fc514866b0116250c2f986c50d821c6430c8667128e1b44373892a8da3145457f8cc0811703dc4978b75127e28a433582f90da621ac539886d10661b441c388d90116226c5f289370b2a1a04341892316ce251c5ad8c91106e1d84682834b069a1d525b3c0f716ce24ba660c555106d301e1ef841697cb0e8c07b809b013217a436286c10dfa1cc2514ca2912862e6e17c8b11161128a61c3871116ea24fc2f98387112228a453e891694532e043db85510132025417882a11c9e2e6c0ec8927040228a42604bc78be629f25cfc4d5124d2e6e5c087b70132025417882a11c9e0764100820503720c645c4891296eb2dd44a18b7d81ee2e7a5bac69b01ee24bc1d185a71402249c5be891306323b2c5828a7d0e6617ac49189370ce216545ba8ea496fb169c5008b7d124d28062a88099012a01e402d805d097e13041fe802107b613445de8bc70dba075c2f581e903f903de07b89228e9f04ec1d5454b81720b1406b891681ef1d3c48d8b9b01ee250c17c85510136025c2c58553198103de2a5894717361d3c48d833b0aa2301c493809b012e162c2a983830982237c1548891112e1edc5c0874d14023b6417380f7075528061d1807900ee016c03d805d14022f923a7cb9b180e249c03c807700f63b5c4a1874f05ee244c5d58be585e2354a3a7c0970aa2026c60389271dae250c2c585530a96251c5f28b9b00f201dc03d84c101721c3c44887b71daa15446038927098212fc3a787250a96016c03d805d01a22f1c26886e914720f6c332826d07fa07346ce4ed980f601e403b8c07124e244c5d58d530aa213041508c5c9daf152c4a38be51736154460389270136025c03c807700f60be42c585530e1e22443db84e71226130405c80d71dab354c769c3491da30a841624be58e9e152c4a3866b0dd224ec337867b127e24dc39289431da61544603892709822f9405c8c07124e01e403b807b01ae3b446a94ed38136026430c86230d8217844994ed18a96251c5cd834905f20a844384b9b8e9e154460389270136025c48f87290e56250c49f858b0aa62eb4369886b14e62dbc46f8b9a9d9f148428f8a20980f301c48f874f0e522dc2766c34d1d5f14ac37b4c07980e2dc65b88942980f0e1c04b85510136162c2a98713111e2a743a78725127e025c2a8809b0b16152c4a3807900ee01ec2b08c0712563abc49d4ecb812e025402c8111021e02c406f4c07812e154404d858b0a96251c03c807700f61584495851b155e301a522c2f905d50a161428a449d93178c36c4ec78cf231da762c6350dea)) (q (ReplayFast.packedGroup 6 0x8400e83e307fa018c7c981290a1a154c7cf4f9b913e3e6c4f44f9f8dc606e41be85e9038a1c4c448888f17fa2a747bb8f9d913e16cc37a8985067e25ba517c33f145d3e6e4fb861b13f53e6679086d29f2f1cac3614f939f263e560bb816f0a193e4e00c805b04ee06da7c8c14302513e3e04286eb1f1b021c1d04d859b0a132a7c5c2a315d53e262ce85ca9f0f262c4cf897513b633dc4ae4f858b5a1bcc7bccf7913750eee4fa89e711da27f21dbc3bb076e1b0a7c1c3091ca53e064fa89e713de27f44538ae311e134ce69989f49eff278c33d89e0982330444f1859d13c13df614b82549ef70f344eb4f798a4627527bbc9fb13ee37544f44f75937626fc6ea89c09ee725dc4ba897312de27fc5184f7188a60fea7b7c6f30d3e396e22088209033396c40c4f6d8a7613027b5c9f10a36272a7b4c06300ca0de2726c72b1c9929be5b38a6f0da53d9e0e9830705b1381e3958e069ecb114c22c85929ec717bc7814f6185621e327afc5e50bad3d762f28f5b838e28f27acca0301ae130422c8c291c523d5e0e782d89eab17942ec4c45822a31127a9c33f1dd63d466f583289e9f1aa42de4f4d867e31f27a5c4c310f6036a7a4c583097d3d1e14881fc9e8b104c0224f4389be136c4a74f4186920eaa79fc4130bbd3cf613886c29e771a4c34889329e731a3434789329e6f1e543ac4f358826105400b80449e3f0cec6aa8f1f0fb53cce0338f3187f212fa797c0630292066c2c54e939dc213023ccc1d51d261702130c1a304c208c43cc4f2d862606640854ad595aa15fa40fc67f103d3cae2f48e6a9e53146c2834f2786ca0d8c0334f258692008c161805f0f33077c3cc81c080270e1c2e3859f0025359e1a487dd1106224445983ab14222cd411d8e690276359a791c3a9159e0b0a790c2fb05f2253271cc5931c721622009c34905e20a843888891111e225c3db8b81153a1d3417282e7166a284402f82c5004a04fc22480128e9319ec3a488fa9e3f2a745344ecf8e521b6a190c891111e21143c783210c1537be436886b153a29cc6e48ecf1bde19dc7054def872236946f787611d113b3e4358a731b9221b454e8da50e262ad42ae8761141a3b3c7444f1d8a42288a6bfc37f1afd3c6e11080189e33162c35c858c9e2f0d641ab80669d7710945114b2b8e222ad45954e9d84823aea01ac23d0069016602c8e9c9cef016473b4e9380b23a4a74ac0591d29004602c80109c5301647144dd780b2375a554c0591551387602c8e1c980301646004ab180b22ac200cc0590031005e02c80168037016400d4c2980b230a2330c0590cc1309e02c8c268ebb01643ae465780b2195a540c059150128fe02c8a3e807f016401f487f80b221fa033c05900cd193602c864c9e2b09043ea44a18942128c5154f13837a292412082c29e2316542d64f0f80b214ec29b80669e1b035c0a584c09dfb035c77e4eb98b2e3ae2785c059007e07f2784c2fd1c493c1e12882d69e0b016461486649e0701640e98e949e030e1c4cf4eff8d960ba26bfc2f91afd16462c6859108aa066a6bfcd7f0da50d7e02c835e9dfb016472982d500223bee127815106ed3be6129825105b13bde6ae8ef5868a3afa069c0d306120b4a779c5231809232e35488ca9de3133c777c0b101dd3b8602c853d0a82019a76fcb7b16cd1dc63b887789d1f0c546388971077225d436d8c6f0e3a3a3a1dcc31507710f7e23c83df08613b762f585d8928f05b44a346b78b1a1adc2c54ed982920122765c61d12e53ade2f085d89d37139c4b34e8f92de0f344bc4e7b8e563a7a738c5971d1d1e663cc8790850f0d2c14383a89c9b06642c84e358f421d526bfc8770e9a21ac50c886d0f962a7419d82a9155e3afc6d28b3f06520c9c22481350c3a1d5401181ab1afd38b614d83c89c5705dc2c74e1f80b21afc35e829b092e309c540870a80fb03b403e4e0d855220246844d2f88e234ba6dac88f1429354e1c682a905d93436379874b106d33961e68974815702ac08d4cbf97a21d2c75f4c7b83c6080a606c3ed15d1301e1c68bff90122fb64478716974b2e946024bd58cf625ca5e7cebf175b1d2c6c44bab94e61f84389870f0a0209ac2358b2a91db165c4764b9f8552258a5abc2f116ad2e4e72c86f295a7262c3168984928f02d4094494392ca25244b1893f85ee357249dc4d5135924ce02c80171c3d24be4ba8e4d12e124ae63d89b90a36271a493c0e901be0442491c0eb099d217e02c80190036005c42f404384fa0164021491f98f61bca478c5f711e1246e3138bce922f127c6da40158d960052489c2f117fd062e047818a90cf231465f481d8b2e3a6a2a8c6531c190f3e2cb8e7a84db1a3c73841af8126303207bc03d1c55026e1e78e34812b08d40d7408b84ea343203dc479180d01e605a8e2c80ef016400c80170036207202ec059002e006c00c886680b7016456940438032010a02cc923175a250c02d8eb7011624cc2f685bd037201744a38059123e01e403b807b012a22443db809b1aa60d2404c409b81ee24bc5cf8bad12862eac489409985e22e4a04acbad1286016c75b80990136022c49985ed0d8219ac02c8b09123d0176045893300b62f5476c405b99ca03dc03b807b175a250c02d8a3900ba251c371856d099501765d68943127e249c07b892f00b2247c03c807700f6) (q (ReplayFast.packedGroup 6 0x148c4eb4ff993763fe44e2500d942a261202ec6e700b9402e42f867111be262a42fc8df130d20664ff86d280ef005c42f807700322062804c1e1036d401e4ba900585ea0b12801c1c3036d3e863168eea80bb3e8403f8f2507fe3ff402e4fff839e0b427fec3fd08a636642b0816487770eec7c04ae3879a267a02ec3ff07c60ff47fe805d0be923b657188ec80bb154c031872d0ad615a402e8ff31fe20bbc7ff8ea31ed2400414883c0a00321a47b94fff85de241c7908291078d3ff61fe80631b323f727fdceeb12d93fe64e083cd13793dee4ea8f7b13b53fde1c3897a9feb0cfc1964fe789a23f7e05888fe9f431b9c7d04fdb96f62f427c8cf9105ad2e7e1508b9e9f431b8c7ed43bb87761b4c7f08fe710da21ac4198a7311e23e843874fdb9fbe15847ed4ff3931a279c4fa89fd0c46237c57188e29fe30eec3698feb10da20cc4764fdb9fbe01fc7ed4fef91ce0ddc44882d117fa06e42d88dce9fb7142c2a983e307fa0ffc2f48569082e3f6c7f786d311760bbc2608ea309a203fc7b486bb13fd3fbe436886b106629cc7f488ed0e253fb64be84e113053fae1c6898e91db0e344764fe9931e27c44fb867b142923b64c288ed13110596286858b02ca3eaa7f3c985070626627f2c98f0706268a7f1c67b17a13e064c689a107063e027f0c989070626727efcd9907fa018c22c8fdd8a1a251e4a384ce9fb726341c68f80893b14bc24e4fd99f5a1bdc6028c209faf263c4ef89a312f235dc4b04943928625b203fc6eb00fd3f567ea86710cde27aa7eac9ed0cf627ca138c27704e209527e9c2f512dd3f460b989329f9f105c2664fcd931a2dfc4bb4fcb89c625427e4c4d512f93e8e29a806680ff01fc7d14fc7936a13844ef4fa39f463f161ed84ca9f833f044df4fc397aa28527e0c8a713793efe0a7815105ad3e8e7d185e51f1a105c2654f8d810a3e32619c9f513fa27744d989ef13f23d346198c229f7b0cfc19d89649f5b261455789989f473e8c03fc50b00fd3cf613f8f3c9f4701fc22c8f959bc6132a792c45907f93aae38e8c1e96072c0c418407f8dce01fa5c7c35f05ad296e4f38fa313f90ec617d895680ff1bac03f437596f6229a094c0251e4901fe3718f9506ea04a41d883f714b6178c1d0808700fe105c75584c094b70dd41d883f907ee0e6c7ca85b702520df47de83a104f609c403f8b8f1f5a154c52d8713111e2a747a686d305de13040fe80cd007d3d364c689f513fa27e47a689769f5b3eb41d84fbd8bde0dd25c7cf27171d3eb67ca83a1010e3eb21d8c3750be20ec27a9c6f70a4626fc63e89c097c30a8c7a943b186ea04a41be8be10aa60ec42f785e50ac23564389889115762fec7dac9c313ea3ed44fe4bfb85ea1b4a1d8c12906ea0e6c7ca83a104e209ec2db830717f60b4401f8f2707ea01fc06583b097c33e541d0808710de09ec13f850d17c23eee51c84ca97c3177c5f08f4480bb1a5402e43dd889a0f741fd4fb99e4e0b5a7dbc98d12ee0a8c1944fb5936627744f78ea713f13ec65bd8a789f5f262430e898a9f2b02144378f949f3b0a8c19a832897ef16745fb88a694c725d44b8896712da25cc7538968945f298c45443b7933a229c4cd43758dd60dd21dac67b0e2d0dd63718375145e04a41cd83b707423ebc2b083b49cab3a8c260803f01a203640fe807f039e0fcc03343b5945e3e741d080870982154c138827b1f360df41f185eb14720c5426886db1dde04041da8e5503fa3a3c0dc87131122223c5fe8a9d0b66261477589e89f3b154c51783e31eee1cb41d0827104f60df42fa87131122223c5fe8a9d1f623ed47ce8fa903720ccc0fe83c9007e041c2604fb59d46130477780d11e8a13421dbca2f076e0e842b08fae97ab2f544b843b787360dd451783a1010e09fc1388faf15ca0edc36187270aa628bc1d0837d07c617a47c084c1182209c413d808706fa0f8c51c84d11dde04040fe81b90e2622445fe85b11f6726ac27089d49f630bbc1dd4a2f810a28ba7d7c375010e020c7d6c86f1f5714347c884c09f4b27dc7d0c67b13e13e7e4c48985131a28c44c54ecf861a0b4a572c45309310dd6375837490d327fc17889a087772b94389889115761b4c1dd437586ea05bc43443759d9e0dd428681770ad2006c1ff4f938e421b0a7c8c0b31f212bae57587d10d9d3b3e13d827f01063e4c1be86e30bbe3e7c7d0839b07c63e942a983151d9e3e1660887131122223c5fe8a9d1692227c7c24b4993d227dc5a489fa9f53227c37a4fa19f3e09fc1388fa10d861c9c1cd4f9f9f2609ec13f85df1f3e17d27d1c9ef079a27e27cfc6e31f2609ec13f85df04e2020c7d0837d07c61b0c7c08fa31f2e3e942a9871311222ff47d38f9f1b953e9e4e284d713bd3e7e4788f9e9f4b0dd4434850c9f471b8c1ba873110d21584286486987fe100c00f88689f43114c2014f9f9376135c4ea437780c601941bb4f9387b60ffa094c6eb02513e3e4cc834912dd04a67c78a2f003209dc02d81291c2b16dc0db4a2f82ee05bc70a41298dce3e7c7c7886f0106008400e83e307fa018c094850d1f2628bc1be81b90aa61b8c60885610be607140fa86db0e663a3c3898891111e2ff454e85b1130a27944f18f4d13d128be0dc85530dc630441be81c51f021c4c4488bfd0b6226144f48a2f12dd3e7e7c7886f0106) (ReplayFast.packedGroup 6 0x252a836c4e712c141ae21b8066a0d31fe46af48278a5e3a8a2afc745104e13842af50678b6a0172832c33f1651418e389870f1e0219c481a50619faa1c42829c55313f227d45b7889317b6414a82fcbdb184541764228608a0b726d482cc9a50a4626a282bcb811c9d41562878aff95fe1c42829c9ef136627e44fe89f5184615844ee504f953a31f21dec589077a162a825cf0f0ec63e8e2988fa297f70e5c5fd4da1869e3682823c34f0ded41160ea8b8ea083280c45d50378a5e12fa807c1991e310eee49c89011192359c4fb407f93de29e44fa405d80ba01fc22c83bb08053fce4d0834912ed3f164c48987168625ea1ddc6eb201e0eec7e24ff1937212344d24fef938a3ed626d89b49f4f25cc59a899c80bb01fc1dd845900ba3e527c2c9af09c227627c0c623133101761fb805c9ba7011402084cc987330e44dc4dbf878a1b541df4ae59b7e26c2476c9ad09b626f2285c97713fa263419f90408777142c03fc05d07b61b8c26586eb15ca154c02e86e7077601fc6e985610be20f8c2f58f751f0a23b48214f759f363dd44fd4dd39f02020c2a983db003e0f8c1fb8561098213442f58fb50e66374c7d34fb5952203ba7d3c083062a0a4481b80ee9f0315a42b5801a9eef120c34a4f7593ee26d44e289e920a6277a1ffc3ff13b1395626a89da9ba70ccc8224bfb852a0f12572c5f30775298e4d589bb09ba255a26bc70f0cf6411a1ddc05d1f8a1b8c02e807f0dce0eec53185610e5a0f8c2a98f7707b600842fa85690ad6006c0f285df0cd609cc6e98ae509ae3dd2572c3e31ba61c3c72a8bb7111e0bbc54e83c106663ea2531c6e70aa616dc1fb83f50ac217947da8fd520862edc448888f05de2aec54e8fa717f6298c17c82d106663c9c7a989968777158402e86eb0dce17bc03f8ff10e620eec1ed85690ad62b94827801a87770f8c2a98c111f020eec17788bb13fe3a8c7f784029fe30f8c7f886e70aa63fcc3b1c4d70ec53fc62f483e30dce154c1ed8ff31fe222ec26084d11d4603fc82a833305ea412a800c4490de939560f283e31ba62edc1778e552001415614e83bf05de3fc47f943fb87f61c3a829c5970cde3a92828c38712c9413e34786c304de177a6e9c9f513ce27e430d8dd296670e1c5994dd393ea279c4fc8dd311c54136389904716de3c0266dc3871341135e26b8cdaa09725bc4bc807712e5412623a84830d85411e41b899ca08b30447ea870f1122223c5fe8a9d1f522d22821cfd50e1d41064fa89fd00ee279a81fc387133931665b7866f18b140f610d81b6a07719bc4fd50398e56162281ac38713350dde1bb89c09f9f21143054fab869231f202ec6eb00b92d8e1aa8f82893b2664311899c87ff148c4df407796c623c202ec6e300ba17ac02e85f3093a01741ff900f00fe36641fe806308b23f3c7b49035062a13047d58fdd0ad615a403b84170522134481bc0ff077d40d639984c10db60c647d54fcf9b320ff4031845909823a8c7e74ffd879a261224ec3ff201e12747fe43ff87fe403e2f8805c970b0e345c28a149fd322445c08bf89f5735ac7d5850c9f9f3f747d5c56b0ad23bbc20b84d0975b066c04284751f5528ce50485ac820b04144de437793f6148c4ed4105a01e27c202ec37700ba14e4519405d80ba179402e85ef0209241e5d68aae83f3132c2028a78820b0ddc03f8105146614ec787852f0e5a27bc4fc867113fa2634287881913420a5c0fc833316512066557874b17a104161bb850f00ba16dc03f8a330a7612f4787852f0e5a206414b81f906663f1c14b86f7110621f45c08abb14e61b4c45d82ef078e3fb408285532015041626780e1020a07f40ec8d5283f307e41e08313033a241c0428b191f9d20667f4881910da21ac54e8a73205640c64c789f113f6268c816c67117a13fa67718f990dce3fa2815c6f71f7a258c59a897aa04b3ef480b8962a03f1bdc3798c210c3a262c557899e86ef1b8c1bb4fe38cd628521bbc05d0bde0dda6acc9d713063f8c4cb486f92fa0e0c4c843fb8e263f8433d902686ef4094373805d00fe0ddc1fc83fb10de1cb46ac85e518663fa436982ef1176130406a8067052e0f1c07f901589a2133c23f84169fd33f54439886b17b629cc7f48711071a26244be90151305356680f886f8ac23eac437847909950fee1fc872f0bca0fec8158d59103230ca815c5612055407e75188ba9ab33f5481843fb9d4640b21bbc5b707ba0fec03183770bca40d47da8fd5203e35647ee855305ea2eda80fc307203e0b442a983330d76223c54e8fa71b963d4c63e89daa06b15847ee5033930e3bac4b8501f87ba3f727c8c61d0d410dde22983dd0b6e0ddc80f85e51faa3ed47c889ff0da640c64358a73205f28547fb87109f230b4417786d310d629cc47385531f22143235dc8df0d762622815c5892056066a816c8bb1bc2158476cced90b1940ae2388faa816b02d40204ecb9d9625d2814c98f1306148c4bf5027930e0e0c4cd50258dce0214437856b0a1a05b4267500ba0161c3a35dcb6f131507e635d81f90789408e03380d50981407e2b0901ea0430354749501f8e5e162267fccff133d092e1258378a03b335c50a501b864e057408e423b8d4a08ec34f5019865a0ca41318212a02f0d244bd5015930e308c4c550139e6e06fa808c37f13250176371805ca01f))))) (q (q (q (ReplayFast.packedGroup 6 0x2e343698a290a161ae4478841b14f11ae67c285610d7128a636982ef1b9628a483e4b458e1e1c4c1c6908e8de304ec5cb4667916224844d7867b0e1e328c7d8446d91222ff4236450b97fa2e34378446d971a40da201c1bb203106fe14e83070e563c9c1e0407f94b213b40df8909128227bc4f389b313fa165437389f50c4619ec20189770dd626342858eeb07d60f94441888510fa2de44248a7300fe1824388846d20d210b22afc91b141220e2201c9ef0cf627f431186eb131a32fc4d08307186636d20dfc55314b213b437381bf080624c447c89e11356278c2af86d309c2139c4ea8b4512ad157e439886b145a29cc47d8a79114e099c23681630abd100e0df86e714b230442a984ed080625144f889f7136a3e9433386d309c2139c4ef8961168b14bc807882713fd199e436887310d620cc4228a2d14e623ec53c88a704ce11b407b84090f461fe45a2838d1c8a189c11885ae880706fc3738a5908062d4478784bf00ba116c3334b5194b2154c0328f9520fa1bc681b90408d7326bc4b98f8509ce0bfc297895b201e2672359c35d1ffd100e608886d10662e3454e84ed0dd61acc2018623206621b441986231cce2a745a7886b14e6211433d8f6f114e182c18f8918880721b454e84ab1272240446489eb131225cc3f78403053a267484c90528d6721ac539886d153a20cc359862314520c1c5a846b390da2a744c487ef0de1100e4358a7310e628b44368a9d1272240446489eb131225cc160810f080621b454e8b7f0a1e0a8c19f82c11192240449c87cb159212ac2b786b320a6208435c899d1ad204d417783010652256c1be8e6e96a342247e28ebf076d1bc64358a7310e628b44368a9d1272240446489eb13120b04087903720fe155c2ac8da914451ace4648901127221b454e84ab0aa615bc82990391339100e83f85570ab2426a0dfca591b9e1b9c52c85530de21acc35a8fef0ec616247d1853108061bac0df46f194b21b9c2a9805d16a2308c3788fee98471d8c6118bd71c091bc6608904f0de141fe4eb89d9117a24b47b7504f90da20cc82786231cce2cdc4908f6f1359413e26d89ae96a31bac7f781bf8ec63044276856f037e41f44368873216620cc54e8a2d216a16bc7338eeb0dea0aec4c4897f11ca24645a88986837f15bc14c8065045a13b40df86d32102291c1778bd7071a413c44783b70e563c9c852504f9866372a0dfc2b3182221b485881bf0de326f44df8925116a3dba0dfc86d106606fc7338b37124226b47b789ae837f14ac4368833209e21ac5398873145a1f2c31186f1127223244f589af13121d543ac907f021e292c3d087951bf206fc1578326a16b188c6e550b390d629cc4b88973122a41fc45350b1953a30146e550af90721d52856c72b15e141ee83c84e120f542ae4b390a989b625a2853c1c3043a0952852c31303320f22851c0cb1dc542864c38aaf1335427e4be8aaf1321414e2ca8a1105fe2cd431b86d3104221cc3a78a2d0e1a058c1c490530b91427681a871082af055c2bf4b7b93de27d433d894111a2328c3878b7b00fd426e64c8a22a13321b4439886b153a0b045168a73119e043c8495097811e02441d6446188c2172284ac8010921424e2ab8559141a2884293834d0ded424622485ac8e9f21dc3a6886d153a0d343a786f685832a74419863705823c42845c03d0076173283fc59510d629cc4398a2d021e1c340b18b670b9200ec829c46d1a253abe1a88eae9d6b149475a4b8d87c62e3402e504f87de18dc2d6504b88d23a42651c70f111e211454e889117fa2e9475c88f1169e28dc222823d0282119c6518e909edf21b4439886b10662a745168a731d7223c46028b4f14f2043c453823d088a05047194c3390662a7451443d588da0f542074b5194f211b447d86d310da21ac4198ac914e6246c5a888a702c6099c7198a0d018628746878be985422022190c88f0642413a52cc6e314b227f437389f50bde27e430e86eb20ce13b4619905303a626cc4f789f50cf616744c6890911a228545da8891111e121c2448b79108a01fc7c48c4d0c161824202840903b20824211842d09a606dc1f087ff008202740074a598dc61b9c8338be90bde296418381d30f32170416886651cee115c25f8f6e967b2cf44ef4f6f8ec615841de4a479e86291a3ccc0650f31308e395904b0b1a16240cb849700cd2fa637186eb0dce419c2768a590bde074c2e086191faa422c4498bdb111e2a74848907f17d2268c4cd891d115a26744c88da518fa308c26d83431edd2fa65f4908aa12327ec4c58cbf133d423e4c3867b13113816702899294b31b8c37586e720ce17bc52c508d92fe2f444c94ca593e62764652869e82b70aa47ce8b5702b6029c515508b942a3f12844c38d1f89421e4248892a10b14ac2948754986726cc4f789f90ce226344a089091e9a30cc441887d0ade2de4539807f20861c446e4840b0722344a600c1d318021702841cebd08da21645bc8a78a10325f426d897ea0ff25f426d84e712fe280c4a54a5989da296483e8fd5164f2c9c435507d8da641e427084db20ee12fc297907b85ea25b283cc2f512cd41de17a896894b33f544728919131e25f44c5898912c6187417a86d31c8e2edc52c848d090e0e541c98d12a0eb1584297900ea0e70cfc1518326a0e3139c4ac506f89ce) (ReplayFast.packedGroup 6 0x434e0e98e95040e080c13781e8a1a31cac14a86410d161afa867c01316c143362f990c4a1971b1452eca5d0d7d43263a588de98770c6461d50c390921e2a859c7550eb21cdc3ca80bd03820b22825c3811f39410631881bd149131860158c609b7b0d246de47578cfe1d5a190c61d06413a266d28e8881a70d940694f59861a3d62794c49f1e51004e01d80129cd302447344c319cce30c27fac8a920813cbe0a78f2e9ebb00847ae4e1f8e56387a5cec2a317391fae14b87ea9fd30a8c7fa4f0588ba3c127dec3a321852d163908b449f0f10e48254869856621a2748c4391d213a6625e8e989cef094c73b4f61811e02441d74ea58c8e16f26aec67314193466050901899ef21bc4d4899112ce33dc4a740118dc6004266bc9d713da27ac5ab89ac99530e0c5e88cd71f3911462288662975b265c4ce899116af186c752492f9a321b1a082c2c516a21eca008c0110dba0c3c08284cf01c2004436b87250dba2a6c37382ef063224bc4c789f1134625e47f28961175a3d82497cb9f125e25ec4b1898b13121874489492f9faa357450a892f16ae2242082cca9062a32a418781049abb0e347f483b6868b2abc1a28d5c820b32a43738105131e27144ef89a312f23f9485941059952041426780e106322e7c7c390c913063ef44aa50c98a461364864894a9f0f25fc45a892511de264c4b490991f0d43264a6895b0cf6206274ac1cd1d29431e0e9830f1d2924be4ba892f12e6187465f50c586321b7a85ec3832179430e7bd82f7129142860e68a3c9f7b3ef445e88f7125a265c850896c9fb7268c4fd90b91fb62b72860c3110db93e1e15482f11f0d42fe3948c9aa17b0cec1518dbc8093059c02450bb9702359a850c3831b793dee17882f3129932767bd89de820b0bbc4f88105204e428464e8a9d06222e7c68450b399ee0c644b0505f8f1e359a7c3cd6716af2e045ab4dbd85fa03046cacd951acd35561788d089953004436e4c9f932213744a64c9d930e27c44eb899b204e256485083451aa930fe4b7861b12e52eb619a8a40967b27047808f8682cb26644c2896f137627544ab838319ed01de64f8d7880231b8c0b2807f002201dc833903713ae327485989f1130e27b437389eb1faa18745da4165a16600444f8807713da261c4f0862d02ca275c59e89711dd622144d68bdb091a1a7c3738fd482cb14bc81b8d9900ba116c5d68164967b00444f890b313da2784316807f061e1b9c4d689eb1faa12346198dbc80ef00444f889bd130e42cc03f807712e21b9c4f58b3d13da0cfc63e888317fa0f3c4d64b3d8be2278203bc07f0be201fc0088987216627b44f886e713d63f5430e89bd126a23f446289e118220c3c4d68c3307da215c4478077165a35cc34f81410682121c63587108b9b24ec4de401180fe17c403f8ca909961014267801121661b9c32f8c111f36017481b84bf0986143c78780b901623d2c18c8a9102022e7c3998e8f052e17344c789fb136a42e459e45cd9ffa1bcc19f88830f6e2de41648c3f0b99056e1bf815a995342cc26586e7080a3e6c82f8c111ffa42ec85b8ca8a1770f344e089b11faa303282fc9e9138a26d485c8c0c965f2cbc1bb8f75079a3de2597cf9b1eea1bcc597888513ca26ac4ea905f13c509ee13d81e8a17319c44fd50b78ce2279285ac98f138a277c4b089a312f23f9467b4e6f88ba19a2008c07f0be201fc1878e6f21661b9c32f805d206e12fc36d85371e1e00443994e6f80fe17c4737509f89ba2582737d0b31cde27ec4f489c50ce226d43738f9b213d39be03f90b31ffa39bc4f289bb0ce226ac3738f9b13c632fc75389991cbe2752737d0b300fe3ff43738f9b165e397c1e6899f13e619ec65f4b2f879a39bc4d88b2f13b53ff67fe898aa16717cc03f4b41953a2d02858c4d513bd427e6368c0ca137007c0775099871a25fa848c67b135d422633d89bea0ff092412783c4802300447ff507d83a2095283ac7cd06513d46154833b1d7e0dfc7a8506983aa17025c4c99312ca2e244a6505b828a019a829c4452121413e4cf833512e90206240847d07c20202675c1d119d530061838c0091eb167447a504192321f527d6cfad0de61bdc569862d0676267a81cc307038a0b62819c297077d40b64c58ebf133d40a615488089fdf0ffc4fb4fd993323afc4c24ef39fb240a47bc83ff0c463afc4c98ef3132d163e0cb858e9f8b0c4c1e34fb19f7a1bd27d1c9b520b6427a7c2c30d022207dc16c4f6f81d201023efc7df114d06d613a81b503d1318654e86f5056a318277ccef91e1d296628788930b162f6c242869e83c307847a345f585ea2d1a112c225036d01fe03f8a590be93d864fd89a3205a263a737c9c1079a2712651c0a5018d308e390870b0792065432b4b7b99a23d8439b4b5185461e325a2c65906d21c2a514cf17072e0f1206ec01d01b91fae18381cf03f91ae626d892480ff1b8c03f4667866a0bfc1d4450b93060a8c4b6446d8b62111c31e407f94b213b403f86e708da279c5bd89fc88db1b9c03f8a5908da27847bf89ab13c61c3c4488b7914f2101427087eb13a911b652c807f0dce30442858fa51fde3f1c236870e8a1701fc37386eb0a1626b44f589870c462f3c4cd84db09c2139c4de89d720ea2562285c4ed00fe1b9c3338a590dd630445a28891111e2ff45bc8abb153a)) (q (ReplayFast.packedGroup 6 0x20c14f820103b21b943708b9f209a22445c08b6105ca0e344bd519989a2132c0ba9198990307b467a8c8107f933d6031806501b600740eb4707987e468467a83f907ee1c1c260919f03a2071c03391a7819e23fa8cfc6fd0b791c1e6148707188d467661f8ee52342467467a8e130dfe13048cd8eeea1c72e0486e4cf5987e468425f8c290e0e438a412c33519ea20928cecc3f1dca29f48cf50dd973e43b284ec1751ddd30fe8d087190be217ac8ce8f590e361c748d38c29097e130470980d501c2019c22d805d0dc2304484e8c3f235d42767ea87c3170228b444890dd0aa6132c20285c9213930fe7ea91ad236230fc42a8a732351469e38d871d234e134426580e10aa61b847ea90dd1122224c5c08bdb235a46bc8d88c3f987e26648d5896ea36325b48d58996a35f3c044cf8b4712e930fe61f8b5ea35b259c4c891ab870e2d1a61fcc3f0c3640fc5a3899ca34f01946f191a6a3531c3c3888387132e15544ca519da34246748d3c6ff097d46762f585f1233946967ff8066a347138c4b651a18dae1b6c54885f10bd60c3c8cfd197233b4674709ce13099d46768cc919b810a05d47dd51999dde03bc260801f0a8e0ff238cc5f30e321b5a8cbc4c31e9602c400f9014913718bc44d492b8812102c50745119256274c4ef8511138946562d288089b2b0d246ca46d98bd61b6223cc4790865287e4fc89ef143e27d28c9c7eb00cd46467938f5700cd463e4198eb90376246c54e8597180a2d3c82982b506a220243ac8cc710413c3606c83111e1a044286fc83d21bd374e26780eb1ba54636473874b2055462e4c68b9d12ed462617a8caea30f276c27089b0a30b21ac53986baa30745844e151819ef60b928bfc2f712bd45f60ea85bca2f7047480c4d318bca390a0aac155025e34c28bcc6290c561d6272ec6331cb945de0cc895ca2eb011c14487b110093f160c88fc4a2e71edc04c51718bd62daa8b7c8450c1945b6808916c9ba7005c6e95085823a06941964e899b4a42147444b678cea2d9a8b6c9b9132625a46bb8950a2d70bd44ba5169936a2d5c4f45167823a0cb28b2c1d3061a0b425b3c1dd16cd458e0f190cca2c326cc1f689e6a2bf2f5c4c9515d93060dfc4cb515b947e45660e88066850b35cc14251578bd639b28aac52320553fc67f889c09d4f3a9c4dc4f079cee3c1a56dc9e915b627c28a9c86913fe25da8a8c2f505f625228a7c9f713f623d44f84e9183a207fa3f2c09b0fca3a428a6c9f70b2e27a28a5c97312ea31f44bc51498ec236b28a3c6cd0651451601f8200a28745044bc41cb839616f216cc0d705b1092e1e1824b078d3f667cd8a9d108a450c7d48c21146e3f628a1c9fb13ee20744f44ffb9ff6260a8a0c98f1f3a268a147c357051e0efa5f1c19117c544fe4fa89e70c4627f289ec1e51ea9061e0c383aa9af30d246bc513b8cda30d289cc0cd09853be675180d706223be41888a0300ba1b7289bcb9f110622243db874d226e250a359c30f0d651ef617387bd1e8144de1a482c29cdb1a4c73651358e361b5a899cb3f13152d5e2cb8b56a2632e045a3512f964600625d4cba90e1d44b61c389a2a25711fc24185d6a2531ccc36b51278de61bdc3168f8e84df09cc13785d884eb09d413c85d8a24b26c433789ae86f7018c1bd487f88fa016c43f85d8a24719bc30d8597210f18248438710a2431054265511f96fa25526e9c01b0032374a2eec5dd0bae09f434a511d8bd607942ee511b938219bc4df4bad933226742cb8bac88fb177402185d688f311f423c85d6a19b176424085dca12342444d64b2f8e4a4332008cb2f0ac21bac0085119a21a258288bc59d0c15445607f858a98a7314c3894f81a07e0e1c7c05113938a427c4da511184a2075a887c985130e262c1e6898e96fb0a845be510d92b225741e6895695c72b8c4cd4bbf977e2eea885c817075544262df82510b7535e615082f11b252cbe6bc83b90dce44243718b2ea2133e8c6bc510786161b72844d089137944162f686d6977f2efc53c51039192240449c8a22a203230447c8931144543fe22e86649f470c546374d799f462f1c37580110aa63e8c3718d7921e317cc7724d79a16a43c4473888f112e2a743a6902b0a4635e287ed0fd1f9613744aa50fd9f9626a287dc62312e543e637b86f51fde188c7bc50f7870e0a841788d3689af135c81a8712a1eb25444e2896921e70d245204fcb9f96253e4d284d9129d3f2e26a8fcaa1e326e445e88f7125a265c4ef895512da0e1c6dec2a11b7943be33085ba97232e445fc50ed85ce2fe47fb50eb930626e44cb895512da0cd459850e989620b127d1c6e30dd600442a990e71ff23274831888f153a13547d150e78e6617c436b50e593260bdc4a850d38be20c3c8694d79932625444b48d7912fd33de67b897c9d4f27544ed89a9079e276266bc4d513612cbe7fc8c111d4e2cbc7ea8cd686eb0dd453c4bad933e2eb44cc4c3f987e25d25a3c2f1168d438e0e885c2a1bb437481a90dd189240fa870cba920c5364e6c986f6a1bf32ac3634ea793ca27844ea89e913563a9c4f150dd9faa1c5286dc30f0db5436603180610cc9435e03081d5147d431e2f890c6a1ab170402e85bc850b123414286a4a19f0a8417890cf20bd33964b8896f19ca25e282fc2a1070e0bc482f4ae395c62662607c2a9181d) (q (ReplayFast.packedGroup 6 0x315a2c7c72b0b1d32de37383df0c2d090e2cf8cb68387070c1219002a3db005c0f38f1b0d260a02018c5670061240e0f389030bb147ae20984c9899615942644a0787fa281c47f421b80ca086c1af83308993134426484ca8103291c04085510bc2435c03390c9117502062f280809e673b8479951e3802e47862b384cf02ce162a040ca47117643248ee8e1d1e0a03440404f0589823c1c78251dd8b7a16ec0ea83f900cd432606c854109810206523808111fe07345f5848192063ddc34a84810995020601083f701013a06337895a88fb44ac23e4e198bca3c0a611c55521912ef62f59106935315544d44b0d9cce230254ac1e3036d1bf6349801688a30e6400b414b952a052c370845082970d9c183829d0e42195c578814b184502067a285d701021772228c6fd177a17941838a9506ce2c3416880cb04a2071447f866308a2116c7a283e0977b38641b38bbc9c330d9c18386e51c323a041e0829103d6176486686949d0305a47c6887e9c330f241e181eb1d02176254acf1d152a291e523895f1c32270a54ac5eb0e3a2a52715c723032638ac1e151a58cde27e278ec90f08bb116c22e4eb18bd20a740ff490f860e243c79391a488bb117425f4e178d0e019432186c108961ba470b86169ce33c5c1cc83c49c2f022c70b4d759386146c4e84ba98d1e1a3400b4a1d8e462a041e1477d975227f20fcc99103f2267c8ee891d11d222b4369886d10e621ac3be8a9d17b629cc4bd86e90dca1bac4ce8cfd209a268c4ca861d1ae61a842ad855d1d8e1bcc37a82391e391df61c681f9133e247447488ad10d629cc6db899d0dc21b9c4d18def132907e68ee877d03f2265437386eb133a25ec7fb82a917ee266c6ba8ca103b22874817866b1d6e39c44cc4a1da3ba2c420fcd1dd0da607e44d186e512f647744358a731432478447341f9a3ba28744ce86e912f607e46ba8a278d0e32840ec85e90bb128768ee8a1d0e8e3ac250ec9910dde143c7eb8515132e12fc1f191dd03f228744cc85970c46289c3694a1d8bc22c4c50e8567225f09b400b4a1d8bc203a450e4eb1980a1bcc4cc89910efa47740fc85e109ce253407485531d621b4a074cb130996133c07480eb225e3d12758c86b14e621b44038eb09e7313844cb477da3ba478c4bd86e9133a1bac4ca84a7132207e42f48f39099e154c366891d11d21b4c5db886b0cd619f433f8a73143217642d581d90eb60ba43be84e701cd3ce68ee91e312f61bac4ca81f9123a23a44568b130992132c07086cd0da621ac5398a190b56389c17481d90bb219ac79c8bb701da156c7a287650342331a6bad1dd1ae9478e8ee91e323d321ac8f3ca73143247968f088dea3c7477436951e199922fe27a5c4171472007c7a54dc59b8a38e28efc65115f147764ff8f211c0a035c77681cf1d2647628edc0d71b713bf624f8b9298873a8c50184591df9171e1548a191aa6171c0ed8cc70f1907e6369886b14e628640fc83b70e261ba42a9897b17e22fe20fcc99b1fee1ba40fc899c943b139c4a641f98cf607e209ec1bb00122874161813d188547664cb84e11321475e01c803b16e109ae387826b0e252ace1898ab2a3ab1e8c39d81192031474e24685150f810ebe34e83aea3a325fc4a591cf89ba25f28e6c30b14fd472e1fe84c2a39326446ee894ca38f18b462b51c59356186c4d74c5b98b626ea8e1c529238318a4379429f849a0a7a5cbc2ff1acd2a0e0c18b968487090c10049338cd6185a022c32f185e08cc109401b8be62a0a00cc38705e20a846ca40178032006c00b8045126613428ded1bd0db546fe18c8a91237b1b742f98732a377384c26151b5898611642604cdf92c2294466f89de9e1b195c06c8db8808303ac074912f0081297658e826f0d1e2972264c4c902ea11f2732d12b08fa05d4268410d86223c3406b91b5021a044438e8e649deb3bd457d41f98da62edc4398553145a07e2794c00b01423ca47018469085d46e626084c307f215328dbd067206d46d67868ef914063a8c8d9c4590a99392e71e8e4aa36301842a651af89c626ba8d6c20d064d46ae2aa89d2a353179c53e51a394e633028d0d1a10bce43047e551a18bce05ac860919fa1fa26e28cec6e913b13fde1c68ff6a1db2e04448902ea1c727244e98623139943761c38994a02f03642604fd79346146c4c94b1d84de2c7237cc33b0df13c9679284c29dcf384c51c80851ddd209615088249b0f42e43874c81973a405c4384b218de61bdc21e81331e292a4e41b838722622242383cb9f1642154c26780e1190240ac28784c1017230fc86e8a930e0d320687188829643320405c84c10a1e4632058c0b101b71304261845907fa007c1ed8b2101de05d426540b19b0e154c26584cf01623d2c06d83db00c60ff26c3cd870f6629cc36e83151dcd361e36e83151fae25344cb86dd062a361a7ebc6ff0dba0bbc18a80b91fae43b401f8ed10692277c4b0818905420e1c16383ad03720a0c10081d9170d43b64b391a312913f5e3ec8a731dcf20dc4a6899109c6265a640cb9f187e239c44887b70e0e3f947eb4707973e250c1628349067e25ea37fd1a10dfe1c1a61fc7d914e61f745c088e7199243b2383c707187e3b948d086dd0e36467401f82ef14fa1c7438c84bf09821b8c640919907b610541fe806300ca036c77385530ada) (ReplayFast.packedGroup 6 0x26c43f28a90802b005402e89c1136237dc72a4015a3fa017400889cf138227ec28d849f1362267c78080150222241c374898a822347f44d8805d138200444e7849f13f6146c4cf8f01002a27b449e8905119a154c2ad855d099e0384374898b10320444341876482232abc40c85c710f900564f6893d120a23344f98fd520c20dd45fb8ed515fe223c204834d002a45e202ed1fd13da24f448288cd03f625d439c8111133e0bc450389cf140a3c04570805d20ce27940768595171a19345fe8d6713f52b860fd89750222267c50389cf15c22cf439990c4967b281c37189ce95c324f448288cd1bc202e400c86e313f5281e088873903f647f44cf838712ea0bc4150893d120a23347098d0901c22a7491883cf0aa615544fd84cb13b628e4239871b1c41044618b86dd0be20442502c0d51ed91ce625f8937098602e428787390dfe27ea39cc1fb12ea04446bc899e83f7035c26181fb01ae0c447768e53140a073c47f83f30c62019a0fdc01d003e44e48518ea303a61164503411193ca47f44f683171d5627ec567873900c203540ca84c10222143c29d8ee102a207ec4e789db1f0a36fc2aa897506fa1c4c6a2888f1ffa2a746028694959f0c5c36e4739862e2b3c06b91910e723a8a567c9fb23fa37dc4ed8acf15c21b9c4e74ae19bee276c4ba91fd13da35443748ffc959f27ec0768f9b1faa273c55ec51523ed253e08b8a22928742ec727407380e201cc34247e58e36395236fcae105851a5637489f288c3359c1a48c62879f2cd46a4801887371b9c07642818dfe09ca102c0ed040717cc52840ed82ca03b4371865f050201743719037193a3e6c10284bf0a1e1bcc441888510fa2de45ed8a731f363f548ff8ca516be27b4624820314f10a0614086e304e508163718c9d1f363044102428181da14bc2b08ee514fa3612139c6d70dba0c54399420593d21b8c25584ed04e627ec4f88fa513ee37646ea8891111e224c5bc884517b6118410242738dc627ec4f88fa513ee12ac27685532106132c2028add15d220ec5bc884510b208168a7869f091a1f92101c55318d907ae69a85b283af44440eb8065125d05960768e8b23fa17ac05885610a5e3612076c0ed063209ca076c0ed07721bac0088b571fee03b42f586e3007e07ac141816505de294485a8ef311121d344a188b3239107ae01f81eb0dd62d5c0088b9f01da17ac371820504020bbc0dc8a51216a3bcc44191370f6e2e220f5c6eb00222d5c7fb8b9f01da17ac37181ea82cb1bac0088b571fee2e7c07685eb0dc6059410181eb83b2294485a8ef3110622245c0874d2302250a0b2c0ed002217ac0f58edd0d5e1b7a076c3cf02ca007c00e86e31f362d5c00885eb0dd61a542b08ac7224200fc076839b002e079413a826f0502080433581d700ca01842198fdd0a1e444c7fb8afe8d2b1b8c7cd86eb167a42d47798883110a2ff45ed8ea7129e123434f911b09b23a021e7c31504e731c400841658022059401085eb1e8a48b488e8abc82cb00442f588ff22c6078c2ec8695010633dc37180110bd6458c0f185d90d2a09cc3358b570dd600fc7ba820504020bbc18a81b9173e2b3c5d68b3d02ca0f3c1ff4cf781de2b1a5abce8b002129ee6888a1513050f3e3378cf716ae0f3c53d90eaa4632a4c4ba522f906229cc6db4a05861e2812916c4130bad48ae0a6824f059e0dc28b6c3190db145a618a8c7095c72b8c4d150fd89ba47fa5d6cacf175a43f44fd89f722d2277a87ed137203d3e1e4ba8f8712dd3ef67e5919e98731bfc2f88ee5226a30e437f85f1226a3b9487e4f5b8be23d6a7bdcfbd1ef625927bbc5f11dca00fc8694abd9eee1a540428abc959f264c4b4897f066a45b45678c0aa2ab268c4c99155132d3aee2148ebaa45310148cc5227895643f2912c54315013e4e14a8f92a44713744a452219396127c4de521f934e127c4d2521d9392127c4dd521b92a2127c4a9521989c625628ccc4cb09a246640ba8eef0985485e4d3895309ba26da90ac96b093e25a2909c08501061a62908c9950706260205bc0b711fd347e68f896e876b0e341da4f8792ce0f3c4b447fd88d208443d387fd00ea15747c34dc39b862162581c38d1605483e0cc872b079148361fb85c09c5b309c1b48e2ca4170664390830906ce0f24069829b0cae309c903486f936226bc4378db696ab14fc5aa52098cde2ed26f6c32f1bda141a903c367240b1c8c38550a1804242825b5c5f116d5480e84c8db6a2fb19748be4ded8fc61f3a345c6890d16005a339cded0de5118633984610d3d48062ca859b03bd2ec63888ed5111e146c54e89cf17622722771c73b07ce2882724c2a91c922cfa42ec69110b92c260bb80168e731164261463181aa0544260462f882a44ac26542b998e2127c1f6869b0b4e1ca438d89a311aa2514486896113e219c42ca8b0911222ff45bc878f0b5a16c456d81a70c6218bc20482b90a3a226c39c901285730fb42d382b919ca2ff440885b1097606e405c8ee2a3ff26c44da89ab079a26b215ccbfd10221e3c52582b9097547f618c8c70a3f726e42aa89b6a3f30e1c5398a190e22393c335867103b23b744eb51f78aaa2e9a8fac14700cd47ce79984c11a4e469a8a4c559229147566e48ab51b6e0ca4193815f046247545064d879b0e27c28f8c683071e1c428f7c5151bda)))) (q (q (ReplayFast.packedGroup 6 0x2ec44dd510785420e1c69b8a10a1f7091c1984d5d908a13d447a46758cea35727e8c27f1fa143ae3168ebea1c7272c4de8f81133543160c98016964b2c940cd4f818a362aba6f5c953018226da585c4dd12d1227e6f58b7e8eaf220c4488c910ead127637588da82cb43ec413849d0dde059489f8bd70dde059489f84db220e139c86284e1223a209c24e8b0b10d62aec44f8a7300d201bc1c58b970e2643ac2ae9236913f4604413849d10d629cc7618161182221cc5168a67211621b454e91f72262012c1a686f70a42149c68984d6840b0e2c8854165904e1274377820521c6465486282f7113e43ac1a482a102ca127c88391cf1f01059687582a1104e12741a490c502c230440b2878f220e220c8e78b34913f2f1c44f4f81904e3e0469b86f69d533aa437b51cf82c2143c84ec4c1097e3b9c709909d099546b6031849708b238e2102c1610022227c10280b18be62f1c87880b0904f1bbc41391ad227d209e413923085c30b8440451c98c5631244538e3314f1325e2908c96a30305848e450498a1e2f12413c827218a139c87d4827913e1cac413910720921ef46f380650536143c85283331e4e46045e250498c32227c39581990aa60a745599049214a0df40bb8713002e224479e8abb092e1b4c793918185ea43aa413c4db21f51ef67708de682cb0a845568b7c82c31bbc0b0913f113e209c3938725093a44740b290e30a2a33044478a9d166a1ef20b2c6ef02c2059489f4827913e1bbc0b08ad1227d1ef68d490ea82c3460424e82f91f0205843a787bc82c305844488abb0f7b46045eb849c82c346047c0849d0dde20dc55a91cf223a0be48fb92352262157440b816121c61ef487590fb09b6139c8838827218948d68c0849d106e154c12b923521f548de41390e2a46b473c88e92352242005a91ac4e7218a159c491523383261cac35884971ce1460691991cf23024472919c5e9113d48c68e7911ca3ef18dc31489e2a3a315942b38016a39f138487d46998d7e20f434c51c993c2188c4f551ad8772227a8d5c53d0981465618c889f0be61b728a7c29b1dc1216e3958ba910b6453a8c0c89f0e561bbc8c086d7227d460644f86190e56460420a914f22c643ec26780eb09ce43128c0c619113e132c8b1c72b0aca159c8a7cba9002e0a5435f51398556465223ec4d1099603ac23e513788aa1262020c413082a010288ed11d13a944c689889e30c72440a898c62b0c46440288ec62313b1441e4df8623137543ee4d78623135543ae87d896ea18b256c311895682db1cac79383c30782065c14d8066825704ac0b6801c825702d40b6812a91371d5444d81bd0b6522665738681113142ee0dd85b0a1470bd415085aa94cf1a045334abf85420bd41a88abf17893ff62f4829d1d3e1b043958d2e9f930e1c5cb4b758aba2dd27c2c1990e562aca664c3491155304e30c8abc91b73f244a590a3182625ec7c2896311b61bfc4c7918d19922dca609d16918253f268fe8c128b730b340ea85b916ef3b842634ac78b7a47740ea81cd1409072681b8ee10dda072410e81b691b7236c563897f0a1e22a448c88e516ee1c6c394898f12f63e144b18ce300313e167458c1296ef2ddc60948db982647f446d4ac79f92304c7458c130bd6258c4c188a91232239489a898f0a36260456380e1153625ec7fb82f12262359a609cffd1f0a252c4be8c1309ba25fa7fecc13182931b62f68a5098271bfc4c78c130e0e262a609cc13061e258c37f898f062a409418c894b130e25ec7fb867118d9304e6378ffd0e32263c60987078e3243c45e383b90be63dec52887069ffb261c7fe898f0dfe304a85ac31514fd304e60991d0a147473c4bf4c1392fe304c7c2c9871f0a263c7eec71b15213e163778b2f131e24dc7fe4f759df2004276cc19b010a11d476c4f6d88de097c3b04f6b8e1607446134a238582043c5114f5b8cf23d161c487109e770bfc3698a9f14253c7e8e3898a858f0a9c05e82c69e1f1e7c0ef4ee39a2e16bc2d681bb1dc5377e06a8aa90b760fe41fb8ddf00cd3bce2de91dd03aa036426085491e1e1bb254ac1c715293a9e0af81631f6d39967758deb9bd641ca72acf1d1c85393e154873f0e761d946af91ac9c4336e429f80d51a4e2aa47998ddf839603326ecce65099518560e381e30b7a18540db4dd582ea3cea08fc11f016d36fe2608d27019936f60cd84730aca132a6c3c8f509e21bca6c2c4cb099e105405a8fdf00fa130400b853d1dc2086478b833092870bc44a147bd85421ef2412c2f11049351628590ea91ff03b403f412580423d6a068c0d111fd048609088fe823f047c47f40df824a23fa064c0c911fd033606688fe8197032c47f40b3816623fa04ec09d11fd007e00f80de8257007c095401d803a04aa077c01d01dd34d64a889531156258267bcfd713292ece5d98b5e994b150426081491bbd31b6520871098c746ac6c34bad957a25b25c6c5f1218e38743208ee5232e384c140854109823b9c777856709952d5e00a895c967b065c6ef4ae1919a241449e89fb002a25d44ae8f01133e36f44e04a07932a127c4c94a058a8247ca3f2c1cd036d1ce64e289b712fe25444c98f1f137119362f891068b8f3dac4de40cf91fe033c26044b389b6259a0fdc4db135904460e3900880bb1b2437984b30b59005600a805d1382) (ReplayFast.packedGroup 6 0x2b2419f8cfd0052028464187590eaa1e5c3d387730efe35247778a131fb6302c17e80c71f0212d408e8071012a20227edc1a503813bbe4e08b3116ad352654e8a11166a11243e583831f1604d41518d611a960cfc56490731a9233f616282c905fa00ac0d28b571906284c67e4d4b9a9624747778925011e2a7459a850f098202e44124d4b9fb602e46a54fdb9fb62504036806b00d2013c025804d15920cfc15182c505de401449e82f3122247f4818c867079a31bc49850058e4e307c17989109fb72b2419f82a31a9602e48024fab8f4a40627cac4f71011352e54e8eef1a9624927a4c5e91d3d3c1605c82c903724352777ca9d16fe12ac56485230a3624b44948eef1282004478280c123fa2442782c4ab0022023c5c389110bd642fc412891c9ddf2b2419f82a31dde12d48024eef85460cfc28d8ac91dde02f48024eef8546202454e8eeb00d601a402587cb1dde1e0c3d2811d012a3fa2777c2a310120134564833f0f2a06a417a8c0a835316a40d44b5d96ba2cd274dc52117893a0614a872b0332483c1e38e771e7939d619d8bc480ff178403f4e738bd201fa19ec33d203138fe53586a6898b1acc2624e0b8e1639d406c8aa89bcb166c68cc2af0f1933f63cb81c099eb18a48e4424f849e05340334cb58a0618b4379887d14e6220c408870f0e2609ac33b815d141a1fe465a843907d210ba65acb2d0976028468b4c038e963ab208fc07d023d24d606b89348207040c709421b899613440ba821a94af125c52b4be7819a130252bc53d1c7116e61c38a571f550ebe394848e82ff33d40bf81c913f644d4705407780ee2d920e4c17f0392446c5ab84dd2249072667a81c919fa2a6c688817f1bc907263778fd519ea19ac1d183af1a361b7436b8733245a43240248c8d158e3ccc20a85b91e0a442459284bd039203421d7c17f16ae0bf41a483a313e619fc49e88cd120a3f542e28f010032359c4a180bf0f6e00940ef91070f3a45e20bfcfd523fa19bc740817f1a32446a0bfc66f1ce627647408cb513ee24e4464890119ea2a6c67e86dd05de05fc1d78d1b1f4e22243a683870032300c5cec0f31e810ebe67a8a7c82ff33d436e830f19ea19bc73989d90dba0bbc54d8cfd1d0232d44fb86770cf2346c1a48be711121d341d78b9d1ad6147c0bf852122060e1c143417f871605fc7a04b9d9bc202e45ce849c875f1a743198635075e38fc0bf910297cf19bc65a89f706923f5467a866b14223ea430c8be703da16f2739ce810cde46ba65accf5226a39cc65a8e809ce747f47ea4cb5996a4492705cd111bcb2d5c27191249ad7273c33789cc9a3313744d74cf58bd63f5265ac4e31a212ec626584d10ace426a5c3c33f16f92076337881c960b159400b4add96ea1d8440f8e0a956324f446689051e02359a49ac2d503aa2ac41694903818e002468c47d78cee156c5db436f86de1ace614836d0d650dbe3eb8aa901b20dbc73947d7897e130406b894d01b20fe4714806713221c2c0ea917d05a21b5427389a08d6730a40ea82d7185207542a48aa9097a170234bc515208d174e554870a86f73a6c4a442b991222aec7cc429f807e03bc0428a390bc6078c0e1408983a20802024c1eb00920a7c04485830a7a150426784cb1c02378c261408980920a7c38d872903d600fc25f84c1017235ac15c83db07fa018c0328cf506f63b5c7ef84cf1c262a5c2a98f350bd6455c0f28f7b1f3608043eb80890662236c5cf904d1122223c3db8a9d1f6225e465a89a2857307ac26084cb09a2159c777429f83d60ae426584d10ace0a7c77791aa87773b6c76b8fe68573379436b81eb057217ac77342b98dae01240f585eb232d012602490da853f132c268856704373bbc84d91ca809307ac02484cb09a2159c2c18eef098101260248a7c8393240c8f1404983d601247a484c3097e40dc29e83df2192133c09580e11dc21c6c36a8e5f007e3bc40428083073a072488c84170d66073c01088db03d207f410d8697053e022430b421b9faa2b8c17b90ed17f10726770871b0826174c068821b039101260f58de307b614f422980490aca17ac20b4049a192397c26780490b1507ae1dd8b05062207ac7518a030b0614f46378f9483d724dc1dd90c10bd607ac37583bb160a1c6c1888df7002a03c47fc8ae323fe0e1c15c893513c2272485b851b15fe1ba48ca4935870e1bac00a83cd0c5a171c57f86e91fa907ae46d8add07762c1438d831105523fe40088df7002a03c457191ff07060ae419d8b87176219c44f088fd118a24d44e590e30b8e0fb4316859b0b3221f487081eb14e61f248ea42b98e3627a415c89d2970f0e0c19d8bb10ce227842e383ed16592b761dd85eb21810eee7ee89371dca37dc2f58ce505422b8c17883871a1237dc49b8ee50bd62b8c7ed838719ca0bc400a8add099e03845a38b81112236dc37483ba95bb2b8c1788ac90542298454e8387002a154c8318891112e2e1c5c08add0e9a00ec509909713c22cd486783cf003212d47fc4add96f22e0457189e913e22b7420284d101c244b45a34fdb926e3b946fb85eb19ca005446d910b13d2268c46a8945136a27c48188fdb1122223c205840917022de43e5815b15ad442e49b8ee51bee17ac672902511b60a8c00a8ff715c60bc48838d090c5a2a7449888f9118227841e790b70022)) (q (ReplayFast.packedGroup 6 0x31143d28759203214845ac407f8e5612542f3856f111609cc484845f010a03f40158d4b153a0cfc77586f70c32112411f807f13a21484635894f13ea1a2c14e86c29117117c07e802b04e6352c54e833f1dd61bdc224823f00fe222c255889d11ba254c465c5210b521d6244ec0fd153a3bac11f833f0dee11240158d4b15920a8c1808c8b0da620841c68d46911703f454e8eeb047e0cfc37b84490056352c56486ef054634d418084df19161b4c47789b718d6351a03fc07f16ad179e24a872b153a0cfc77586f70c32143c35e84830b110e3e0cc920f092a20f4362888b1cee232a07ecd4b03522a7419f86f71dd6112456482a3059200a407e85a7027e179c31d838f0f9620241c6860120e5179e54e82a30f962f221c7cac905460cfc1648a9d0dee04fc2878eeb0172302c1398d4b0f9612d405285e7046a3584196815d09ee04743c18773071d179e05284b5027e143c22480b900521d0c3ba838f818e0c0469540fd95920a8c19f82c9153a1bdc09f802918160e3c25a80a50bce03f406345e7953a0cfc37b8eeb0892352c3e582a30ede1dd43bf8743046a3584196839109ee04721c7cac905460cfc1648a9d0dee04fc77584490052302c1398d4b10120e3c18080bb1212279c73190ae871f0a8c54e8eeb02ca17dc564833f0592302c13982b3071e3f4c4f3438f953a0cfc37b813f1dd611240148d4b0f960a8c41c84190e86320c3c287750f4e240c80c851b0bcd06a66a587cb15922a7419f82a31dd61bdc63e884f08920e3c255889d0a4206a460582c900521d0c64187750f4e03f448141a9913a1f2c54e833f18fa213c37b8eeb0892352c290802b19061e9c5bf84f70f2e0a8c0d48808913b227454e82731dd61864316833f0dee143c1c784ab15920a8c4e889e71e0a34aa1c7ca9d1a9609cc62788d113863a243d0877f1d5e2c0419f86f71dd61f2c56482a3195a0e3c1644c4f9602227654e8eeb0c5a213c19f8c7d0dee1f2c6278cad026a3fa45bf81a5113a1e92656c02b153a3bac316833f0dee11244278c7d1a961f2c15187431906112c3c287970f4e20240e08b7f015a069480d45e7953a3abc19f86f71dd61f2c15184b5017a202408e815d0bcd313e54e833f0dee3bac224884f18fa352c3e58ac90546302c1648301005204fc3a18c830f0a1dd43d38903071f12d405e88090bce0e3c1c8809522cd179e8398f8b0bce0252580ca9d067e09cc37b8eeb0892213c63e8d4b0f962b2415184ed115614846ba88b511de1d0c64187590eea1e9c2d48c0b05920c0448145a9953a0cfc37b85211dd611246a587cb054616a45804be79bf241ca5bfc33f05460ca47f482631bf12c06225880895fb26ec28d89c8941f24244688a0e949f17bc74f494f84e623444848d4b0f9641cc7c5820d022a253a2d4c4f7198e06947f4444b847e3cdc0d4427395922a7419f82a30b523534139844b0e522c02225cafd0b52112c5648a9d067e0acc4cf8eeb0dee18b430c850f1332349c52785f10b7a3dec0e38be6949f293c0dc85f10b792bf61018273889609cc57e83b9132d2bf61398a9d1dd618645bf85ed195a09cc5bf85ed067e2b2457e8c0a97930e346b04b7f953a0cfc534827308962dfc1dc899496ff2a747758b578dce059236cc2f3179109ce6a587cb15922a7419f8eeb0dee11241398fa110722d3c4ed8b57119a29a42938c830e861e9c3c28c2f071a0bcc8398a4f1c4a37e42f3c071023909ce54e833f0dee143c77586190b522b24151827313aa17c42de81b919c60b22139c5e70db21bbc2f882728db32a7419f86f70a4e29a46a587cb13c223044f290b718fa213c6d6877f0f420cfc18e900d185e0e344488d4120e62e046a981db03ba084a2f3c6ef0b8f17ac13945a995922a7419f85a90022171c2f386d916fe00bc62789db18fa3492627c72713aa3b2418b911e96ff16a454e85a70bce0cfc3778b7e8db3179c2e385a9153a0cfc37789b90db2169c5bfc6e721f11b6654e833f1dd618640088ac91376178c2de81b918160bbc76487270dce3d4a2f3c5c70b52004418a87290db1171e2d4844b153a1bbc159831d22aa004454e833f02d6267c63e86e7133916a62258a9d0dde16a467b8b7e8b532a746908315153a171c2f38729067e3b246a48fa1189e2a7419f89c119fa2334482851b0b51352654e88ab1375179e3948ac9153a352418b90bf1d92179c4e48fa1139d352619f82a31bd60b1417786d88b8f112c5648a9d0b8e26dc4ca8d211bee2e1c4a94d218dde14445bf45c78b8e112c54e833f1a42264c4dd86ef0dee0ebc2884d21953a0cfc45545c7953a0cfc3778d49118a26f447e89cb0b8e48842d4c6fb0c4618dc31c8d4b0f962b2419f82a3187a10642cc85a9188a40646908e349a93112c15183cd0b2a20245038cfd0772273a67ec49f07722702225c7cb153a0a8c5088383166a18648398f8b041233f46a485a702ca3e042258fdb137a00442ca8f95136d317636e84c105de31727edccfd063a1c1a225c6ef063a179c3438cd90c2e1b9c65b844b0d7a1c9438385109f032b2454e833f054612ac0178b3111561b9c54e833f0dde271c5978d349a932a7450882a30f960e0c6b08b350892352c7c5813515920bc45308c83149e41cc3cb8fda99fb2a7459a87cb07063e2c09a8a11089241cc1518d611a96) (q (ReplayFast.packedGroup 6 0x134536808d0bd2179449e910114d61b4c337887312722f6c3708768811b1b64694892d0bce24442fa8a6d23d61ef4436886b14e602344988f551c4219ac72a8945122a352c48c86e90e221c3c1be8b7f0aa636140e38480811b1ef443987f514da34a449685e7122211f420286d912420234049842107c617644348a77128921a64398bdb10da20cc2fa85e712220c4c536806d00d601a4027804b009a19ac4348a6b220624f475c81b91d611ef62d486d28d733a443de45f5924224745348d29125a248435c83870b52024404783ad0fba1f645c08a73151a03842fa894f122929b65368ab914da2484273891109b62494034806b009a01b4025804f10ce34a45f3892c983b125400b4be7862606642d48b57127a0a749078bb115023c5c7938945123224545cf8bc9800a34225d8c53d1c0d29b649084e7122201a4035804d00da012c02788671a5224b42d4809101262dfc536893c96ff0df47c28387123929ae2d486d314d637325acc61b1c8d1e0e2d48782957324742d48ab896af16a4048809314d92ae65eb8ab9212d29b63388a6d0da52c067498aed81aa3cca534c4e7122116a62d48774904f187489d416d8e560a74436886b153a29cc388837d15e605b41e0819306661a2c37a8827140b17bc562494f81ae3bb40e78e928b5316a417c891c8b530bbc49084e709b6244449282f5122a16a475190c90a7a4642481c6e51231232e1a48f60913b104c5d8488b9242139c48884db09c22494003892c86c30d847b045d381b21acc2e945a989b6139c2d448698122024c33586870d4a24f23c1c387212d113671f86d287bf19046c186870dce185c22683df19b11366492892d09b224423bacd2912591da66fa89448bbf104c2ef84cb1baa134236cc9250cab136c49045e789ce24822d4c92501ae2442196cdc705110c060c985870d163e5a15fc309241d092e1838aec83af075c290851f1905075e37b86f3069a18dc64141b3852e019a09ac5bb0b7a0fe40e381d1140a019a07ec1c703a247ca03fc31901ae394c7518ef9098618c48d9406fa3421ccc8b8401b862a1c9c14e85f30036307410381b303ad001e33086552041001654e833f04e6001437b8ac9000e21a46b44007953a0014775833f0dee112407e823f0056352c3e582a30e86112c3c2880900de0e441c188e9113a001c004908480df2a7419f86f701fa1f2c8398f8b034a13dc0034005800a01fc07e87cb153a0cfc37b806f071a41cc0d28a9d1dd60cfc37b844901fa08fc0158d4b0eb209cc48482a3089616a4003880880df09cc0d489f90f962b2419f86ef05460acc18e812d0a4e04d46b489dd06520bbc395819906fa092a002cac9153a0cfc37b800505ea35a2002ca9d1dd60cfc37b844901fa08fc0158d4b0f960a8c3a1875919061e143ca87a7057e112c4048005113a001c00481a5064e0cb41c8811c800f03f454e8eeb047e0cfc37b84491a9600ac64187a70eb21e543a187850f960a8c0e08b4f203202b408e807102ba2f9a002c00500de001c47b81c114d22d3c8bd42bf81fa00ac54e8eeb067e1bdc224823f1a961d0c3c28755057e01fc3e582a30ade1cac0cc844b10122acc1be90731f16069405684f7104204740378cd0857f2a7419f80fd03522b2415182b3120a227418089db0bce3abc44582bf200d179e0d482b3153a3bac19f86f7089203f411f802b1a962b241518821027e401a180c1a9120a22741598a9d1dd60cfc37b844901fa08fc03f80f10056352c3e58ac9054600bc64c87430eb2320c22587750f4e20241808b4f1206401a180c795047e0704004800d0ed101fe0d4827300fe27e4482895d113a137c180407f953a0cfc03f85e70db21e0c53488f711391e0e4a984e5138d1b661398a9d1dd6186407e81b91ce616f427685e7153a0cfc03f86f70db21e0c29184df12a91e0e18089508db32a7477581650bee13b42f3833f0dee112407e823f0056352c3e58ac9054612ac17a82c51ad21d0c64187750f4e240c180ca9d1dd60cfc37b844901fa08fc0158d4b15920a8c1808c8b09ca20822f3ca9d04e601fc775833f0dee112407e802b1a960a8c4af8b1f13ba13b464c844b101203f40158a9d1dd60cfc37b8449047e352c3a1878504e61f2c159831d185e02b408e8d411d4e1b6203fc2731196257c17988cb04e6257c564833f05460b140608e25191624242f3807f0ade03f40158d4b0f962a74617838d20e60694118894f0df61e0c3ac88210f2a1cfc27b81c10b3220223c1ca9d067e0a8c6a5827301fa01fc2f388cb1592257c6458e25058a03044e187cb185e0e3483981a50462253c37d850f01720a740dc82b3063a10dc28f8b010f061e9408e815300e23a9c3a980171bf22e0444883b513de07948a24b01921200ac3ca873f03820f2c2d38cf0929f0a74484872b0372186474f803f0402010c0a9894f0c6e16f44f3494f80561d0c3ac844b0f0a1cfc40484a50239232e5648a9d067e1bdc17a8d6911170a8c6a580fd00562a7419f86f71dd611242258809047e15bc56482c5096a208444e8d4f11dd179e2b785e704e6222c46e889d1ce6254a44ec0fd153a3bac11f833f0dee11240158d4b1195222e26f889c8bcf03f401582731a961f2c54e8833067e0a8c4848e7313a217bc2f489e7136627bc0de81bb048616544048b5b198e) (ReplayFast.packedGroup 6 0x30401988fd040e064c2b3858d1762133c2658ee10a8203ac0b9841305360f141fe807d1e4e3b5c26143158aca4482103c03311fa23ac04688f7012223a42f4885a807b23ac01b8909040e00cc47e85e1018216ec1fb8ce90aa2074403381c7234e3a4a01dc92f0e160a6c6144039862a00e404888e901821c8c29f803b0e16194432d8b3d155100ee01c80c1012223a41b4836b1e6500e606088f9007a23dc370853f12021b94472836111c20a8c01d89050c3600e201dc09111d2030401e88f70a7e1c8c01d870b150200cc24088fc8077186401e88f7018214fc37288e506c2238415186e1120223e401cc0371212030401d803905ea0ba43df883306cb383c4714361818200f447b853f012223a413dcf1d240d024601b8909012200dc13d8908862b00f447b427b807600e426c40c191de00dc48484db11d5023601b84e1121100f6239803791d6030446e827b0182237401988fd007a23ac01b8ad10092023213dc4dd11dd030601988fd22da00f6475803311fa00f48fe88dc807b00f4046c4e311ed00f601b88f90e4a1c6c3948905121a23a4316803311fa00e4745891311c100de01988fd1a7600cc47e85e3006e243489a88f7007a23cc01c871d11d202342aa8a9311c100de01e88f3006e0bbc01988fd0bc6023447091d70f7e2a7456486d7018223a4394831711ee363c46e40c1966a3324769850f1a5902361878036807b431c371890d006e0bbc47091d70f7e09cc24e40378066363447e40338066023401d803d006e165447c80c10b9e19c48828904806f09ec01b908a84f700cc04690db11c10306019808d006e2dac470403790821f14019808d0db60bbc8eb4033921200ec01c8037120a00cc1b0884105ea0be417d87c511c223a446e8d5311ca23ac5b184db11dd00de01b88dd05f616a201bc3d3006e023401d803901821f0c4398d5311ca1b4c17782f505f22384474835515150306046803b007a28b45528ad90b9e240447c866b0c8217bc35e4037811a00ec01b803d090a125c475827b0fea28b40608421154a2b6426d83e3120223e44778ceb1dc109ee01d80390f8621cc6a988e517ae1b4c47482f503323c5c57888e0818300dc01e87f50842136c1f184bf11dd023601d8039018223842fa827b011a23e401988410f8a297c18a408d811a24241e9827b0bea1c8c1e6890c84f7023448485f5120a1cac1e9420789c223da083c1d3060e0a742f78e95040e07fc1b28f6704f600fc083876a86cb17bc0e98365147d17d6474808d12120be404689090b5300ec01c86d310e621ac5168a191dfe422a26cc3871489113627388dc8183023448482f5018100ce01d803d00650f4e22688f68183030447483d3120a1cac47b808d08e72424226c4e111d50f4e046890906c300ec01e86711aca1b4a060c08d12120bfc8eb80918f8a21dc5eb408d811a23e401d803d01822414393872511d223dc048867b12022b6401d803910821f1437483159aa62392048c595007600f42e88a2d11262f44387809111b5030604688f900760f343388ad7121a28b438e86e5112623a45e888e48123155437588f2811f1ba446d408d811a431c470408d987224342f885c5011a23bc00888f30a36023c4748a9b1b2223da047cc39121a00e45b9408d987224342f880390dba3e8c17791d711d20a845b987bf0692143c5648c5c80db19ec1ba83d3210d01ae86584730d8901a63ff842e809b449c67b8a1315f9012e2df83db1479006e0468941011e006c48e804b061e0c6448a8911009a251437f892501822094481404d811a2504025830f122a0a8418c891105de006c48e834911961f743ed87b7153a0b1459880b9124a231c260404b803602344a0804b009a013e37f91bc809b012c496892509aa2482025c315011a2504034806b009a01b4025804f0122219c38d8725128a24f463783cd22010c5604686db1281006e046894100d201ac026806d0096013c048886706c2251400d83af077244041e6893c80370d844a2808d12820c54226893d0be61c9c64d848f007e006a226c08d128201a4035804d00da012c027809120610d8604690b5128102460488945011a25042f58361125a29f448a82a123fa05ac54d8f7b127a247488388cb187e1874374893886c302344a0836122d224721b0c091128a02344a085eb011e29f448a82a1070e0bc446583490fba3aa43db850f0a4631744924091811a2504638808d128217ac18c91350dfe1362046c04d009e01a4035806d0096024488085a90da621b44358833153a28641b091030b2e023437586e5125225140b28c050b5a3ab471840938e560f1436281931839023604681d90b52024a1b0c5a90da621ac50c808d03b21ba4049cca1123102461b0893d00d201ac026806d0096013c0488b5710cd0246048808d03b216a40f281e31a62245415089210da621ac50c82e901c213844968dd7099d024630c8361127a16a4048809308990d862d480910caa24943b4891d0bea186432886530cc225141b08ef50692246448a81d301b22e3a2fac769123a17bc2fa8e4312291da63ba85ef11161cac14e808d03b216a474f883d0d8e19ac021923312320aa45c246d98ca22a045aa45f5811a07643c1838720ae1f722f3c29d0ca22b145408f6b0b79120624b8f2a811b16a4048806d00d601a4027804b0126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f741e78953165e273c18c82f71392274c1e68c711395123e76f871085ef17c424782f7132a1ca44d389c7159e138c4a9441d83b219ac75b43cf89ba269a17bc937242e24dc01f8c3913a60bdc20e896a85ef254c17b83a321ba22e41508d37079d123e61c8be7091e26544e98d3b139630ec4a983870ce21c445b590f312d52f9e88289ce87bf17841ef4b05960a3bc25efcc0107f2243a5d5c92d0ca92e5e5409204970b2a047be4b839e1a2d5201dc6510e4215442f08a810db200ea5bfc20d041624e25bdc20f0e6d2d8623f8ef083d302140418417004207a2317c62f03c607946eb801716af01f42674b2ba336384a10dc4591bc6086a590c4010ca92c7e2b68fba8e13035c614870915b92bf603291b095bb0c347ab4ad981a2130253ec20f11d120161b3814b0e16151c48747ed8826321a2e1c0d7061a074c16a457b87f2170a233c4cf1e5e380220ece8b21a509366608b8316c102261268088881f23a4197437581b241a40334003874a16743388375081e2dbc0018847108a2de442b8e86881f22444498b7917b63a1a1d2c59d0ce2420c3878891111e2de442285c908ce23d21bac671074a103c5b780031092211444288570de638dc34f400384b60dd40b187450ffe1da433888f5222e000c4418b79157623ec16e86d280071bd43798141046610ec2788673000610b2207c88f11262a744228bdb0de623d434f843b0af6011a1d2c37504b619c44008805081e1d843d8870f18b20e2c4478a9d108a0a2437a8233222d0dd612d859d0ce21c4457f83751586421c44788930876119c54e884517b61bd488b86a10d3e15ec11983a5083a45d2207c59d0fda1d840b1837500da103a12dc59d0ce2096c4498db71b8e098c53e8f9084b719c45ed8a2d0d42096c47d4a8d82fe2a322e1c6530b852b5e462867b11912b460e2824a888b111455cc1410f052a964fa82f512e52a8e0b286f2951b46944fa4a8b93fa2d3c4f3489589021e323dec62b0c521952142ca8b0dca26342b78b1b13a223443e58807108a182c67786111366188421584290f7a1c3c1578893112a2f6c416828509f22a32142c48d09c615fc5468117022a0a145064a8d871a0cba545c56f1636168c2d28b6f111e201c4d987bd93a227742468a8b13fa2a343de8d730c3e10948b78856951b08ec55188549517187458f87c094fb3f3c42b47bd91a21b944c688e914ee10a453e85171ade1b342538b6f15aa1cec44781390f7a34e253ec655071a1cdc38a82b1111e1f2c1974a778a12141444585170ea929b63ff834300ad29ae7b784ce868f1cfc3b24187868e061a534cc65137928f62f891fe922f206c44188910a06140446f891694570bc44728b811201288e39b865494431d8432a41d785063c5c1e0401b8036075a507c01b141d112e00d844a8c77006c31d4a0d80362f7a019c03300363f224a2c01b1cb5250e00d8cf49137006c44d40f58066006c07a49418066006c56e46758066006c33a47578066006c3ab493d8066006c7274939803600cc75d4931803600cc771492d803600cc7b6492b803600cc51149298066006c4a14461803600cc23043cf8066006c1e747fd8066006c3fe413d803604f2492c03300364522490c033003624aa48ec01b00662e5a00cc0330036006248cc0330036365248bc01b1641245600d8033231d0556019801b02a9244600d9012921b006c7444909803645e2142c03300360a12482c033003642ca39ec01b0e79240e00d803320bd2406019801b219d23f6019801b217923e60198b7a8fab006c3ea48f7803631820adc01b02b523ce00d80331a2523be00d80332125004e00d801291d7006c0198b2a91d300cc00d8c4491cb006c0198d66903f00cc00d881e91c3006c6bf48dd803600cc6f748cb80363c52250c01b0941231e019801b1755222e0198cc690d300cc73441af806606ba420c0330036388a07bc01b01ed2096019801b122d208600d8e328fef00cc68747f5806633423e1c0331a2d1ef6019801b1abd1e0e00d8820831700cc0c547758066006c60d474180661d02007c033001d1cee019873a8ed700cc00d8ca68e7f00cc39f473780661cda3b4c033003628323b2c03300361d923b0c01b00661d823a2c03300361d123adc03300361d6a03ac033003601d23a1c01b0e851d6600d8c8280af006c02b475580361d62339c01b1441195600d87548beb00cc00d87f68b9f006c51545a997aa2d3226cc5ed0cc247720b0c1611741127625f91ad07f91206154898c88e726344f789e70b2a303a226c85d0df90f4e4bf91fb11bd0d861c68ac2840f0644075810a81833dbc0854091803600cc3e582a9142a237c1c68bf91cf216ac2378c1b00ea02a405387a7101230bc19782331a4502360bb8922807b273c28d89c080730c9c19781331a8100de00d80330a36127c31686730de621f453987e116de32d2019c033040e2382019c033012223a478e80c0806723ac10388e106c223ac01e803305de030401b8909011a23dc10388e121920244474853d09ce237406b9190806700dc4848039121a023447b820711c20d842878a0b006623e21b0c0c1006e2424751844c80670304864809111d200dc01988fd1e660d8c7c18080840f00dc48482070da621ac50c91d6840f00dc17a8908807b241404888e911d600f404688f70e56) (ReplayFast.packedGroup 6 0x152c30e904317de2e9c6ae888e8a9716742a9855d0ab631642658b790f1e10142e884a5094e173a226c2030091072610181c9009200f20e4c03d039207ae2f88b8d0269072649b8c6d069207244ae8f0103d507261a48c6d126e11340e485b8889b40fc4ad81eb94824182026cce3003100f60178993002226f4026803d03d50ebe1c38928807b17c4636803d0ce200bc15986ef070e1c4477290f483d7013401789bd002226dc4c98349116a1bbc4dd8ff90b2a2cbc4a88903070e13bc2a5408f96ea386c3b0404d805e26f400889930dde01342d38ff9166a22243a68883170200bc45a890116e635e41c382f1165e2e7490d404d805e26ec02689bd18da2704338861d1032023c4df404d966a00bc4de804d137607ac63689c083d719c41c38afe809b00bc4de88b50dde169c1e68ff9165e25444d2834911061edc78482fd17fa1654444874d0b5a21045ad83e5037a06ec39b87a915061952017c3af005e07ac46183af009a3a2c2264aad813e0b9a461d0c70099175600b84950aca3932291c3ed11c5113637790fd22190136017804d024b1ca4566404d805e080c2268125005e07ac37784ab15c23dec02680110dd6236c5cf8ff704e61efc44782e50a462852026c6ef0956013454e806f193d11364b3844d2445148e33581d91db9113601781eb075f080c01741ed9f0e25ca092c6ef095600bc29183190a3631b41d78ae1024a07b4461887d14e62ab48308553206a40fc2658405177d07b60178c6d03d60ebc7bd85230632146c374902b173e3fdc69b41258dde00bc63684ab075e2b8463781250be207ac291831923d613240f6804b0cd617540dc8b0b089a01f454b4b0b8a3612ac461887d14e6220c3db8f7b0e220e1c82882a11711230e5dd8fa68a4700bc25580110bc6294429141ed8bc63d5464681ed0095148e375802f075e409446d86e702fe148c447902e8a471bbc54e8273229501be15083871aa900de0168029097500be01788c3095624dc7e5402f918600bc18c806f0772155466b84d5116200dc4d5402f8956004437588db0a4600bc8d086e702fe2852017c06f0956004437588db161617ac461802f11061edc5c38acf19992c2e66e88c28a47230c291888f153a1b9c551406f918612ac2918b0b199e2cc454e8c2b0dd63fdc46d80110dde26441548d0905e201bc4b34c2b89aa230a08ec11d0f021da2585cb0b09aa33044c84b0b8a46223c54e8b3116160c62598c4ab0dee0044375902523423eb2585c5230aaa13544c8890711b6148c4478a9d158f1ba45514aada0860ee426b4949983e489a461c8c313b643c491348c389563ef4377869b11861ccc4a4916d19392526377869b0e6630ea461c69b0dde489c46191fd1939230e91385f1159d1c6e271894c86df01fc38c871b1fba0dbc1d188651186252429f84bf098227ce6e284531db1252646d83831292259c37086e3135e487c4f989ad0b3a229c531d029111d27ce38d917092933f744f98b0b129127ce38d90da918701fc461836f10ca01fc38c89f300923f7453188db1fba44d45568951066a0e0c52085eb18aa2f42556c71b0db60bbc7ee9135066a0a8c1c18aad166217ac37189591a12486c2ca8c3c955b1c6c36d82ef05460e0c68549f386de219446d8335054601fc370871913ca1b8c4f983190b2e01244e08eef093e2ab2432c6e500fd0dbe03f86e500fe0dbc38d8acc86df3f744a6899110ca2b1c4cc836f1bb92b1e7ee894d132237742d38719009121967ee894d0e3226444328ac70b4e13740248992958f25344cc8ddd0e3644d429f870b0b6a12fa432cc2510ca2664461c5f1226921967ee894d1322169c26e8fdd13263824260814d1db621921cdcb7504d61da2088c39b031901fe4da807f138a13544ef88c3222601fe088807f0be6337a3c4c4650ec242521cdc75b0f110446088807f12c226d402484e313bd01fe0888ee5152247f44da85f31186277c39983a300fe25e41cd82a1022227a44f8859519c227ec46a831918c622444498bfd16f21e3c5ed904116ce313444581090f5a0a22461cee50be607aa2f6c6e915190a7e374898e84df46dc54d4111822217b452889df136a43c46614111936a04444e290b1022227144da81eb213d04467d190e70be209bc0f58111099e132c077808502ce2c942c58ee1053e4422088c6d70b0615942b3909d002e09d4088426f83d61b5c01f88c30b0615942b384c11a4e47cc00b8fe7082e09bc0e8862f0401230e2658405099e03844fd86dd05de268c89688c323d601f47ef8f3509823a4c13a853d0a8230ac4488b81168e25e47838ac6985736dc38889f70cd6387465b48c393e2338461588c2829f019c793814f05a531763d1876898b3187442388831b0d313e05e80c31445311675f8f51110613f43c747418e823c3a035c29d0bd201ac2eb42d986120b6260ec8170315306e2a4865698031d643d74be7a3461eca5b5c88b10112d761a482cb1c7602e42d883e316b9272e18c89d11227136c4d347258a4a149c51043cf8cee1da218cc9a7079e0c644db43cf879e254c77285f3139e47f44e582f713920f3437f89d2879f269c27182f71392271c1e787250e361ca44e789d3132a18b41e689cb1d1625ac86e8349122629040728f5b01e90f3e17b86d70be6012218cc31909aa271a18cc3cf12a6)) (q (ReplayFast.packedGroup 6 0x1ba44df86eb01f616e44dc851123f63304639888f13822a748d08b3512d116e60b581f313261ba44df817f138216e474589688ee31dc407344838ef235b223bc48308ee162a4e9cabd19392746066810a8287050c0a384c0939f2a7462b49cd98ae1bd44b68349132d272615181170f1e41d24dbc02900560b2a4d3c0c70591265646d898c884b10ac2128a2293030a6412a48038ce6200a051c0a315590e9e1c18869074e1e04339822f1ab5002655a82a9012200243ba496b867634143898b0b120d254e4908b949253084c01c491381ae3b3a470c00f0ed922e6153873e8ae31564039870e888b08ec144431987263b020b6c81f142905562b886f281f7055418c89d112260c644e880fb02da26541c382f9117211144b586d310d62aec539891d1b6e3312222c31913a203ec34d816d132a0e1c17c88b9088a2384369898110d629cc38886e91ad511164d3831913a226dc49489d281f70c644e8816d132a269c4db844513a61b944c080fb12d624a68ed8952888b05b44ca831913a20be44e789cd12522cc44368a9d070e22e455d891d12d6272451886f3088a186457c89ce946305b44ca834b136e3b842b788b9157210dc80b806693930c644e8816d132a0e1c17c856f11722724436887714ea2a743a68e9d0de924a618c89d102da26541c382f90ade22e44c0892905520cec369886d14ea2a743e58d60939b05b44ca8a31067627344c04a31946208b418c89d102da26541c382f90ade22e43698a7590da1d3c54e90010f0527360b689cd132928c60b68995125227244e6c34912d62734222c6e908892736030866115f1272618c89d105f22f12494c31913a205b44ca82f91cea2602222cc6d063227444e4816d132a15bc369886d10662a7446789c9117227340b28aa3169e11144714129869224a41508128943b18cc75e4a0580ca018c79949c7800a36d23dac72b0f6a2e5a220c29d1409099e5fc875301c6173a132c2a11cf106a60b1826711e505b60b689cf14620c644e88f8504c905b60b689c713a505b6220816d117206a450e460da1461d82220c31913a231b434d816d12d622e44e6861d143a35ac436887310d62a744228bdb14e6213c63e8bbb1b6e2dbc1a8860d04c629d4220869e94eb19cc0d78e468c1b182c30685a3087611a4590842c943b31b459841a983521ba44c049c7938e0c644e8816d12d60bd43918a3103320c4c1e1835b13021b844e686d314ea32f20d9c723150228741e08197036528c60b68c6314612cc618c86d313a12bc62d580f494630c644e8837d02da25ac2b786d310d629cc50c87110542272e2d58c9301e911461cb84508ba718cc5104585853a0c1c1e042bf82422efa0b6c2bf063227442e98585139e31b4369830702d90afe2c289cf0ba631b418c89d10da621b454e89cb14620afc1324a3186663c9c37a84970c323e5a4e5c585053a273a4a9c4e712a5243631b86728b0b272c18c89d10ba631b4369886b143229cc4368a9d0ade22e418e838d05522fe45988ab50b56038418481990b0a24344db49cb93020e8c15985d30dd20c644e88c6d0da621cc5ed886d153a1a6c45c89cd1ad6187463e8bbb1f22391c0a0823908821f522e9cc6b13a62bc42e989c90dc227341b3831913a2272c4db853f05b2254c25f82fb07c628c2635c9d306320d9c63589ce95e3274c3918367190e1c2c6fe8af0990f174c370870304a2321c331845b139612fc4db4c8786ce0c64635d20b1706291a2e9c72303a60d9c18c89d11d1a0b442e9830918d626da598c981143229cc18c89d116620aa473c49c7938e254a636cc6302aa272c4db8c6d132a0c644e882fb12a6320e06b8e9306c62b72132c26512a52aae5558ad899030b3c2604c7b833231c65d88f27215931b618c82f913a124366e48761121905b6335816c98d7137c4a94c658b2a22644954c6392d60c6417a89d098c316bc62ac2bb0de92b0614e920e94032b043b242ab94020aac1724c2b9402077a4e3c31913a2099627389a682ab30ac4e340fb8632274418e83a3242231445e8833505fe362455a811d01f60eaa08ec33505461f743ed87b70f960b141938f9d04ca057c0508131023903ee18c89d1063a0e8c9088c51156a2f4419a82ff102e30ac07d87db0752097c07a40fb866a0a8c56487cb058a0c9c7ce80fb04ca0552628c2ff162130ee3d4828a98570c6465d45a18b421cfa5f7c02f00fd2efe198827504512e761838f02971b071c2f28c7a9713018c65245bf8d0e1b02166c6dd232e130c16685be970f0f942d64b739bbe1302262c3f909892d164e1849f1069294e529888a870b07741c282e495e3272c4db4169892a125c39581bf1e4e2bc40b4819700b6464a0d4c86d035223744b54b3192a6260417d838d05521d4c07a4b2f85f20e1c5858571106d2c2e44b874d1b5d2b8637489ea839307241b74a838542389a485c0750f5d146621285190a0124061898c508e373f5438d88411202422238dcfd50e321c6c69949019faa1c6469984db2121230e14e90a49083066429f8bb1168a408a38dcd1509c242422f9c01112a247ec48545d18a4a47022a5c9910a960bdc4cb85f31dca1c6a2a5c6ef05ee439c57142f783920a8401e82b30dde080c4cf8ae3126e07ac7bd899d0c3a152c17b8de10dd602e4640454b933a33fc4cf899b115a) (q (ReplayFast.packedGroup 6 0x13c008830b0dba036c00a90c70dce23fa00ac02f01b6013c00880151cbe275c034802101da280c90c402181b6013c0088015239a397c57e802081db013c008830b01da11640a740ed809e004400a8e5f005e036c4eb80691d46486206dce8b002101fe6cd861680931acc705402f8b8a013c00880151cbe0c2c0178acb239a1b7402480d7021a46d40fb8f2705b1012600e8011218e4462017c04f0022171406d801d1cbe01a432684e3193900761dc804e802b013c0088c09009e00448e68049002a01fc07e802f137618b40768ff11372007446d8bb502fe1b9c48f874b07a503f6863801081b742d4027404981da3ef2008c049009e1ca455380108093012400891fd1f7902ce6e18b5e809303f405986ef009e00445e08049009e2f042e340b38022013c2f18ddb01661c9c14040b39a76004602783b901661b9c059801101b6040c008804f04de23fc54d40db8166004402780db11fe31bc8338317232d036e059856f05020042059c04f1f46049406d804f1f960c5c53f80b307723fe206dc12501f6013c00e88db01b63aac03f8d511d1d049605980ed1372040e06d804f1d562b3c60f87270be2327206dc04f232e427425e8fa301b503b6092804e816700bc1b7807f009e1c744a44069809e01a460491cd01663e8c8ff40b3809e2ef403440b18aae2492034c04f00d21c7439380b10dba17ac51e40b1803a236c4b3804f00d21c7403f8005111e1efc17791e480d32b34027c04f016202cc2e280110be230e47728102809f007446d80b10166171400880fb009e2e7c03480ed0286155400a88e70ce222444478bfd17022de43e582430392172c3c785c9243e48745039215081629940ad40b3816203b42e680b101da47f47e540b180d202cc058815102e2266a0a8c0b1009e25942e2854b01f902c603480b302a2171437f873301610546034804f016605444b881718bd60a020a8c2f1003a236c1bf804f173e1bfc5e4807e81fb1bfc03f406f91d2059a034c71900fe00bc00e88db009e01a44b48993000a01ba034c01d0e321c1c03f404f809e43c402790c10be2013c00a80ed01fa1234034817102fe007446d8151176903f607e81710022487c0348c1101f602cc00e88db1352303a027c30f009e050a081c07f020600bc872406982e201a40a14171861e013a034d0c7003a236c05985f701fa03b47ba80fb0aaa239c448888f11262de44038bdb02e21c6400a81750392303c25284a7093e487c90e9221116a3fc43388b67189a2e2c11d848b0ed6003c0348166839329a426a893b0b2a26aa0baca910e123a8a0b8c311016646f20b3ca770a26141207ed1fd01f9054662d84d5238903f607e81439f9603b207ec6ff01f904d63058b7f0c1103f62f580fc8257220c43e8b8114e6479207ed1a901f9040e03f802f0166007446d90110e7103f6059912881db02cc07680f101fa467c027c0b3009d03f607680f1061e007405980fd00fe1bfc6a287b30e32276c4cb91f912d903f6059801d11b60c3c4b6800500de265a079c005111d03b60768719016625544cb801d11b647f437f8c3913ae00444dc89d501f6165424f8cd514c62f42077c7dd11223a141d68ab516ea0442076c0b3237e255205ac557171502ce1b7802f016602d44b48e8b06de00bc3778203218e3fe205ac36f005e02cc45a8993039202d48fe8950816b0dbc00e88db04e61f6c3df833b07060bf41d582fd17f203cc00c40b38406007446d836f016601242f889371fee2e7c7bd8c3f1a1209cc4b28afb050600fc05a889d026a18bc04482011dc203f205ac0b306de007446d8049173e3fdc49b8f7b1a1209cc8128a9d0dde07ac8a540b3a18e0122058c6db0dae2a4418780b10be2086c8cb40b1898212fc081909c807b317410840219d46427200ec01d0dd2008437f844d007a03b407d86e902fe01fc0b280b113a500f600e8021089a1ba437f807f02ca0ee48788bc71ef602cc0b54021803a02c42dc81f300420dbc01e86ef12d22f1c7fc40218b7207cc4c9801d0dd603ec4dc80210dd2270462d817f13721bac07d89a523a62192010c01d0dd21c6403f81650da1007600e802103e630e45f74021926e00740588c391eee01fc0178969132600f41a485f2803b24dc00e8d270a1e0fdc261887b0dd23b6c37284d900fe1bac0bf80211cae3bc42a9847b0ada005c770821906ba075419882710c322e9a010c01d07ee02c443d84c31db60b3437586e51a4e00843748083073a02d42678a9702e203ba05ac083010a1bac43d84d90dca130c374807902ce05d405a80ef8a9a2bf422e82290b820b3c19840b59dc2164436a8798803b02c47bb801d016224dc8cb8e13165603ba059c0b10dd202cc883854a81672f545d6401d803a02c437480b31fbe01f426184c1016a018429d81510a822c7c043822906623e8c1cf40b581663f7c8da8067208a02cc7ef86eb0982143c05886e90dfe17c47d1807f23720bdc5288bd520a23b2c57f40b38162405200ec0b1003a02cc05a91ba803b050c375812b003a05c4267416b8dd603ea058d169144614442f591fd0dd200fc058816b00922274317813508ba022433240b18a2217ac36b87330162154458986eb04da220400b83f722b6047c0f181c71e9e3d5208fd1a7023d288e37f85118a2216e601788648a23219437781f31326) (ReplayFast.packedGroup 6 0xa143018500813b0c940bf809d043201ac0b881f504e61b9441381c9059a0bc41678995066a21942878c290a8e14e42a4822d0aaa1d2c30f88818e3a09ba037c20f00dd21962f982fd059a265441381c9066a0e0c17885c711be093444781d90f960c9c10484c11a4e12fc5b98e150199209e06b86b3098109262718202813b01ac0fa82f104e60b3c30c817d0c5618a404e850f0a4e1d543b98325059a12ac1398171059e05fc2e181c9049205d42ce8b4311221e3c6518018849305fc377821b0aa21784674892f0492408a04ec2730c5218ac0be82cd00d605c425581f5059e1864192817f0b8607241b78b35110621f43db8a730bde2d0c0ba855119d21c742dd81b9038e04b41fb82c9013a36043aa477d8dca08620fac30b03ea07ac03581710542170c0e447258c42187c32a463f80ae212c31f468d97ca2ad43b44611877212ea157c72106b60abc795870b0d1a44da2b5c56b0ad2005a2fdca4b0405145e2cb8bfe855f1c847a4406b80d607d6178819d89aa080a035c5a706560e7c157861904e6067403581eb0e421c2c614829b0a8e17a4497406b8dca26542f982fd0e420ccc1b381c903ea19ac03541f58546189c3128597059e0e3428b419d8b4e0e7c19581eb055e1b944ca85f305fa09cc31386250b2e0bc4167861902ea00440ce833306ce072415181f48a2f1c5c5ff888f094a1f2c1948a7d064d07d61da838d111e2ffc42987cb1972129c32a8b7b064d0676390870b1852151c0ce8085242612646ff419d8e421c2c614829b0a9207d40438c17078a0f04189819c83eb1c843858c290a8e07d400b42798902301a0fac29b0e4224bc24c86c31e7a2c5413c81f50e310abe2d3839f055e17ca281c1c90b8e3b4227cc88b0ea90c96078830a855f169c1cf82af05631b944ca42af85e20b343be82cd07060bc413986270c4a0b3c15788070f96155433e867f0bfa17ec43285170ce61da408b85090d9a0cba157c845100e1f2c166838305e2155413986270c4a165c167871511220abc3088501041e145c0b383250646209c10142af900e1f2c166838305e2155413986270b2e0b3c30188811ade140c27c832f05620abc212450385e2155416683830f962204403831d0a061c945ff48818d9a13fc19745018c22140410784a500dd219633e867f0bf6141408b81151441214e40387cb1ade04548a348278c4a189c3aa86730b2e0c9c1948603041a083c08b88e911161da41f2840707b11e6627b8bfe8e970e0c3a5877d911e2d923a5c2a30f96201c1938f9d0bea083c25288e88e4b2654157802e8703201c1c0842b0a010e0640388091c060abc474432b84e609bc30d817082fb09cc30e826e82b30e0408b832b06520ea41d5822f041e1b34158817d02b21094284422b8bde0a640e586bf045607444c0422b84f208aa38dc807227220d4156842501551bb64b68caf03911b9e7c291508dc7127c72c88aa8a9b0c4c1e4814d021510fe13981750e3610fa082c2a302090cb635084430d490a36196828c80030a9400040ab8d9a02aa001c61d000513b6276854c8adb13b4376454f89da15b229bc4ed0a9d10d62768434886313b421840fb8a6e03ea29dc53b01f5048e09180fa824f049c07d45398a7203ea2b5c56b01f5158e2b180fa8ac3158407d45358a6a03ea299c53301f514c629880fa8a5f14bc07d45698ad203ea2f9c6e301f5096e37380fa84671874336848d0d3e215c422825b10aa29cc3878559012e17cc88b882704661c943e042858dc60a1209ec38714550006000813c84cb0bd413247399d3227ca39ace6712611cce28d8f288e63021c52e472fa29a2d221c7c72b071d1cb60318a568e53018c59e449b9b7a126a393d15f03d5004e00983ae8e3b17bc8ad4519893e146238cc06517091c260148c4e8e0f1c8c71646ff80562442225c02b089518562f286148dd70c1c8c8428f872e0a3a36ed07904051b6e7e981708daf41dc0f546d5a1022652368cdcb04e519367f689948c5f22340b845f389c20b3a2f8c3db1ee107e60fc82cc85ff355c17f91d88a1b143407d45eb89c225b2034cf6f00d103ce07988de8023004469945e380222d122e6c0111549171e00891528b730044545428580220a122a5c0111129120600884808a2700445074473802211ca288c0111af51366008877c8917004452340818022020223dc011143d1136008918a87a700448c143b9802245821cfc011227d0e760088cda86df00447f9435f8022296a1aec0111f6d0c6e0088f4c862f00447cf431180223f32187c0111ee50c2e00888ba85fb004458d42f780221cba178c01113b90b3e00888d0859b00444d0428180221cd2139c01113e909c6008831a84df00444fc422980221cb210dc0110e61086600889fc840700444d941eb8022270a0e4c01112ed05fe008895e82eb00444f741718022279a0adc833097e0f8c788415184020c4c01f414f838a40220a1c0111a0d02ae280850702be02aa092c9790a2a25b2086c0d11e4a2b62081cebf18ae260a07ec11b0a0900860108ea281db0044790917f1341036e0b289cc819300445bc8abb0da6287a034c0c9016d013e3a28852805f0044468898d13ea046408a84248043280c22c89131dda3d641af8efa803b00444cd899f13422b8c5618f2113fe170c702401580221cbc4f94011803a)))) (q (q (ReplayFast.packedGroup 6 0x342b0809903461cac0cb85350b190906179817e846b12044ca80a703d609cc11a81710a2217cc1c6849f0f1e224436787d10c4e189416782cb065e0c9c099811702db05b432a42358dde026400681a30d3612044ca80a703d609cc16786190b4e17cc24f838d05ae0c940bf8199046a098421b8449088e2e5c38382ef04821804165c78f11220b2a120c38d093e0b3c80e832f0232045c50a8891111e20445c08cf9227212ec173873b090508d630c822d048208d461383270f6a1f2c2a98bec864b265404c800d071a18640d186ef0be6169c34d8481014e07ac13982cf064a09841168241046a309c19392070f9a07243db8b7c864b1864006809903461cac21b8b97150208ac61342d78cd600442f08e1e859717f450a4261893e18fc28e8115047e1f3440d832f0c06141a0d1c099001a1864195817d0432068c9038367184e150c0ea8fb90b820b441848e988347265404c832b001a05f410c838d014e07ac2f9849f0e4609cc137861f0c4212041678619039209843d981a305ae0b2c15e81050f1e33e42d2870885af26540be8219014e17cc137848104e605d42f1888f19790b2e28085e5184e16f438581b91b8109863e48b510b461694300840e83470e3430f86210c3233cc39281a306661c2c287823f112232f211fc49f19f21e3c2d286010bfe23a46f641a3893e0b1405e810519f2068c3c741058f9a224419240998902265405381eb04e60b3c166837f059607242e3833501320cac13785a70c42187c5468db7169a22443db8cf919e6009448240998596171c0e48995059a0dfc1398099073e08642d380050fb6223c10c82cd059e239445387b7025102662f98995059a0b2c0e483350b8e0dfc24080a703d609cc1678619093e09840ba859d0bc6152c4e481050f1e392441d87b301861f340ee81db01320c9c0dc823f0bfa0b5c31287090caa1724206876085af2bdc0b84261814e07ac24f8995059a0b2c0e483350b8e0dfc2408273059e171416b8c3d16a21e3c724888f0f661f3404c8327047e0984312832485af265416682cb03920cd41bf848104e614443008d7d064e06e48b987cc85972654166837f0902029c0f5800d04e60b3c30c82cb073e05c4288832b0e3e17cc3128627093e1e3c3c687cd112220c4406832506661c2c28782d7037217ea16bc49f05ae02e4308432586520c9c08b81150bfa083432a87170ab61d82165c61915f22654166837f0902029c139861902fa09bc10c8db7111e34c40ba82858bc617ca0e6c561099d068e2d28736814f068c30c828515f2029a0d1c2730c3200341428325014e056410c82cd03920dbc2e382a10c56169c1678619070e0ebc00c84610372068c67481750fbe04dc0e087951211056629f8b55097e36e41fc814d0e39029e1928285001a09cc30c817d04de086429f839d1b6e22445c08d27097e0fe40538e290dca3a8c8648ad909023bcc0768067039a0b4417381f101c2400c267821723a1029e142832502fa0864006827304de0e746db88910f6e0b345c088970e9a223c40387cb16f2169c10182cf0392171c1508baf168e36e405c86e50be6265419a8f9d064e008c1658159014e083c4a98260864b0a140068619064a05f410c853f1e622e5a192c285001a2814142832510f61c72192c285001a186419283bd080e09f639588c30bde0a74527803f0d3209f4100440787f21cac2db829d149e1c7434c827f18cd0ef61fc85e1077a0f662a0871c877b216c0c9872b22c61632192c00d050a0fe436c82191e4e072478b8995000a223c3df88df0aa62fc40e4872b1aa62fe40ec82ef05e617bc14e86b902fd0a160068619073e0cac29f8b5504c621045cb8497233212fc1de847f23a228e43478f9284c72d5429f84bf04931b9429f871f098202e412480d70e5a38a2124c9950666171c612850307fa1ecc1ed8a19172107d650183f714063a8c22c84ed1f7e051c0e680688343074c16b419d833a07aa0a8c29d02a23ac204ec29d02e2179410c872121bd01ae2f2868f03ca0a4c2ed86c10be216ea01dc5ef183100360a1806b02e2186404e800d043205f401d89950342004410c8107138e07220d0c99504321544487829d0392001444785e1162632ac7f186c08077003410c817d013a01ac0b88619007615442f08f1700de2c4c22880b78bc2140438e8c19057d00ee006821902fa027403581f504e600ec0b5403d84c600f201dc17504320bc4625888f106a090c25381751896223c54e8171059e186408385ef039232643de8737034200ec03782490406138c0bf85bb019a0fe426091f5016d09267b7824902fd01be1fb85ba80770194030871c801b1b9404e827300d605c417889950a9205d401d826f151a17cc2aa800d192a187c31082850c0601ba006c06b02e21864139809d064a15240ba803b151a09bc31084bf07f20f8c4ca85f305e2155410182cf001a12942d1842b0a021aec0338891111e04b41ec8807050a1c942038167041a045c3b0406f859e201c03782848a9317cc192809d00d605c4139861906160bc433d8c4b111e130425f8b7301aa0fe42db80670e3a1c64137820905090c964ca806b02e209cc6148619064a05d4280c5e5188d0c9629c8501064a223a280cc4b05e10c9633d859d05e214e42aa8c29045a15242a3850f1102211440382cf0c3e) (ReplayFast.packedGroup 6 0x265443e85531cca29cc23f82090e22005c73f8010814f0724179817f00c618642e382ef04de06cc10c814505e208a40538191032a005c70e82910b9a2a3455e831b10fa29cc65e85e28637086437a831b066611441e040a78366051411482190392018c30c85c705de0dac4478a9d000a1bd44ca8333014d0dae0d9814504520bc410c826f03920a8403186190b8e0bbc648851907860dac1c6899506b238745468abd0bf10dae1b582f08a3318641be84511b6e1c4c3888ab5132a09cc2aa86790eb61da419f8eeb17c2399470e87850f46220c6fc812d0f6e33b4164436b9b6e1c4c2fd8272828b06cc10c826f03920bcc0bf80630c32171c1778199028a005c14884ed111e14641df837d06d5146617785c70c3207240d9821905e605fc0cc8063028a005c14884ed111e09bc28c8995071a0daa28cc1b30c32086473b82ef0b8e0724179817f0332018c0a28017052213b4447826f06b23c5c70e84570a8a1732276ca9d000a1bd44ca8333072e0efa1b5c7130e22154c33586710a3105160e482f302fe171c0cc81b3043209bc15080630c32054c1b584ed06661bd4441887d170229cc2fe86491c3a3c5c0a28995071a39943898dc919a62ad42a9876502f21e740708adf05d917f60d98619043213b419986f510fa29cc1298e7703920bcc0bf85c7033209bc2e6866516de115c63f44ed8b8e018c0e482f302fe09bc0d9821906d6066430c82ef206613b470e80670b9a43fc22b845b0a8a223c54e831b02d63ab425f81ea8a8b31fc5b744ed8b8e0bbc0e482f302fe018c04191d11e5e081a1b5c37d08a205dc4ca8005111e1c44669866b0a3106ce0e482f302fe018c2e382ef1552196c1b581b30e4615148528291002e066c71541b38c8e06cc1be8a8d04de1864178871111262f6c5af82028367191c2e381c905e605fc5548195151a0dac32d826f05de06cc1df82f1050613b424682028bb732f415844ed8c321a8c276886088ff06445f180eb04a6416c0bc445f88ae066a091c29704a64292031c47f040611fc0e482f3024609bc03186190b8e176c70e86470432117c2fdc55504b5117e246812d08be0e8c2fd86790bfa1bcc43e888714e620b4648818b0afd17f628a825a8bf72af412d45db80c6048c23f826f0b9a2a342ed8219046605d423f81c905e615a40bf45f9871a178e0b589948bb709bc30c84ed0b6f2ecc38844d3882a433489581d91b4e134a276c38d056111fe8c480638246171c177806322a20bd48b5896d08fe25e427685b51c3a1734001831512e116d603090208a93130c36b44ed8dae018c261c4db0db911fe32d84ec80c7048c2e382ef04de072417882f302fe06640318aa91c3a08642e68a8d0a9211fc36b84c30b6a019c87f84930b1516d604380850c32019414b825309060efc57f8563074111fe70e8a8d155208640cc826f0c323ccc22e829708fe16d42419055097d11fe0ba819900ca0a5c748848308fe07642a987488a93048c70e8a8d155208642e381c905e605fc0cc8087010a186417785e50a92019414b8e9104a6120c0f183bf15fe0e842878dbf0dae158e28d816a8a9338742e68aa90432048c2e381c905e605fc0cc826f00ce43fc249845b097e1b5c2c584c38aa6158c28d8c7280c70bc42e381c905e605fc09182ef00c60184261828309da19942a482188ad3179420a847c8a9309bc30c86e90c2626541c6833f18a639842a9851988ee05d2276c087010a305c0d944c383920bcc0bf85c709861c8c271c36b1201130e0318061024609bc30c866504320bbc2e3806303920bcc0bf81990906159423f869108ed11fe0cc81750ce21c4452c8afe824718642e382ef053a17bc32886610ca61904091847f03920bc4179838f02fd11fe2e3829d05de454417a838f12d9048e2e685ef0b8e0a748c482ef03920864179817f032a11fc2418569162605d400888a70b3a2bfc44790870a1e0014211850d02462652241c37d071a0efc78b899488ff2af4589801088ef17949168f5503c629aa238c58b033611c423b861688830d5c1ac8f32881f365c164440d8ab2155c38686a50476371c203c90b05190ef63958a8106d60d6c32b9225092e3e3479e8b090f690e7e26d86d68703020c043887e86ff474418a8dd2865706445d443258e46309c2c9421781a243243f282171e650b5e24f85f2852717bc14986be84fb127c1c18717111e201c28c838084c3346447c423f882e28e490684c303aa3b6a11ac5310a6a019a082c72b0881029e22883c28133072439582f30bde0a740bf883d08a23e12006c09902d60264006877c80d713740bf400d82fa059405381eb093e02640068273059e18642f78105002217e4698806b1626072400b8903046a0b32082c17d02ca17bc05381eb0a3602640068619020a34c40358b13002e08d41ce836f1da908d62f7872b053a064c5628e70820b05f40b285ef014e07ac28d849f01320c7400682730c3205d4082872b053a2b1434c8f1717f609f40cb9158820b18ac16782cd073a3b54388834d111e1ef43bf871a813309cc11a82190c5218ac2408995014e07ac167838d0132146c11f8891020a0d0c50a88df156a1ef433f855d0ec1068e491848a813308d41cf800d0346029c04c82610c3217bc2dd426187ba0982165cf27092e3932130c5610e3a14c44a3850c8133)) (q (ReplayFast.packedGroup 6 0x1ba45cf8963071a30bc46f80f582be1da407a811909fa1f0c3c74293a3a2374a10ec08705ea08742f785e51a3908762a4808705ea0164059806f1832033410e8d1d0a0202b605686dc843b0164043866b0b8e0a7435f872b20f5021e17a825105de171c17a854906d625e4059819907020a4c8b5821d23a216d404343819dc20a5c1c0421d8166171c0cc80590b16121461a862d1d961b6c5808d2709820194066821d08e10e062878ee116523b544b1837d06ae0efa043c0b30b8e066417a854906d625e417780870a1e3b84594828f12c5021e2a482f506d625e405985c703320a4c8b582ef010e019458086db0c5a1bd41bccc3510fa121404aca731542162a043c257010e2294033819b045a0a3c2c58b9f12c6154c2b0838d11be2ca462985210a3e223c32a87cb0f4230bc19380950f310a4e2a4836b05ea25e402c80b30b8e0bbc14e907b0dce1cac0cc920f06fa2ec478b8ed50e22143c4478631097e163454e837923a21bd4122827f052605946cc861686d70bd402c80b30b8e1b74270896d03321c8c29f8123897e3d945cb4063891a111408440598166171c02c80630dba0bd41c0896d0e56048c1b5839e8703462403141558b5a16cc2cd823d0dfd04b626a86d680c7171c059805903660e04178821903920bbc14e861900c6190c3ae8195090617ec629833f08fd018e2e380b300b206cc1c082f1025a086403181c9059e1b6c30c85cd11c620c45128bfd14e622143ab81550e1d0e0609685c7016601640e482a105de018c36d872b02460dac36b829d241e39dc3958f850332186470386b70b263c5c0bb86b507420e042b08175093e16546e8436b83322ec42da8066825b0bbc059806300b2171c14e83e307a604b43958199241e048c5d88e771912019a120c5e9162621fa0d9c29d0cae1c84271412d816601641f1806305de171c14e83d3025a086417886190366190c3ae819501aa120c263850f0a761bcc2aa8d4283670f8c031820307a6106c0598059025a086403185110b9a072436d86190b8e0bbc18d883b111e29e40ba85e908fa2c4c13684130082005c26782070aa6033438781e3151104b660d84be8167454412081c880b3018c36d86190b8e04b40e4826f040606cc2e6865f151a1444179805905e2123405941b38b8e018c096820303921b6c30c81b307c60f4c1dc841f0dc208641af840f05e22d04370821903920a8413786190746215c4478b5f0d4e3b1c64886770a8a1d8444187a90f6e0a34116834f037a0daa207c21904de03c430c83a305de15bc22b831509d21b2422f881506361ec442b888f0d4e1464146822d1cdd06ce031812d040609bc0e486db0c32171c1d184c30d9216540ba81b305e2123437082190b063b1c648825910ae2d7c2a286a70cee220c3b08bfd0f52103c2d94259906609622c1c891111e2ff412cca9d18aa16ca0d9c5f700c604b413781c90db618642e382ef033206cc10c84570dae0c5422f82590b0639bc447858b153a3ab42b04583836608640cc85f704de117c12c8e6f0b16154c46f847e88af06cc10c81990bee115c13744c380c604b410181c9054209bc36d86190b8e0bbc2d68831144a20cc539888510ae3b1c2a282f1033206cc10c835f1ba20c5422f84c28a8b09bc0e482cf0746123435386e1043220e475a8c990e7902ce9048b5f0166216442b8855037606f45fe884514e616b4305881d0ffa2dba0d9c19903660bca28cc315033200c42c584c7002e154c14881e50e26177c1be91ed0199130e36485ad165a2894287888500623e8437a8017132a0ccc1488451077d11fe374899488af0c5412c845d0cd1096630c822d00ca0a5c12983bf090611444ca8005067e3e845f08e65111e314c4418ec7156a057c5fa8c5d042506ce32781b280b3186433c8ec7111e224c4228bdb16be1a84178828304b21c8c51d90a500b209ca207c1bd05190dae737840e85e70664179865e863720cc54e8c6085e71c8c091866308ae0c92096c2f5025a09468c4896c825b04b42e381990e46048c0d9cc270e460c94394845700cd04b617785c700c645ac17a89790dba13844b6819903660944672865f025a1c3c3888a150aa60df44b1858b08ae19a478b9032825b0bd42e3861900c61b744bc84e112da223c4498a9d17b6136c34f86d7090a0c5409680310df9094630c850f1cee39bc57f837d206506ce2e382f500c61b744bc84e112da0664672865f05de19ac26d86d7062a117c096887d14e606cc73b8e6f04a2091c09190330b06132c267841302e63dbc02d81b68367162c2a988df0dd2258a096c3150c321bcc2878031002e079479f8da2815b1384749896c814f010423e40638dba02b436b80a705ea4544031812d0cc1051629d84c080c7029c17a81450b9a02b436b915100c6171c177916b0bd606640d9865d0cb6066c19241b3833225e486c800312e21794799829704a63a4488483bf03c60fdc02d817313a1051605686d7014e0bd48a88e1d0dba04b627085b512d902b626180a780c6169c2e382ef03920a84179817f014e0a7432886610ca6190410c819509061734096817f059e18640a28451132a001419f8eeb17c239944478c531106057c105820f041a1c4455a87b70ec21da4302876f0f221e3c0e087f7015a269a0a2c195053a18641df83c706660d6435486f518a6) (q (ReplayFast.packedGroup 6 0x26639083b31f1a0e8438591371e79021e03d877d00f600440ba82370b8e00342e681c900b2021c0b8825901320bc212ccabd02d5021e2ce831b1076223c043423780f6016405985c7004e096414482f103321c8c1b59225150217cc16486d70dc2173400682371eca2f32144c07b004e1b944ca826f0406123437085cd001a482212cc02700f609bc2e382590e460bc4158807b040612340ba86710511096603d8175004e080c0e482a10166171c12c833315020da41ad8995071a0aec0cc9225057a07ac164cf65097d0af615e8493033216442a98561093e1b8421f42bd83320c9215dc43704de19c416782f1091a334c448888f11262de43e58bdb185e08ec05685f284b301ec13781750ce2080c01380590166171c1b582f1091a09644ca8289976a1b8400642598dca009a11bc07b040607241508a430db5089e62680af0b3e1cfa057cc4d0b9617240ee8920815b045c08a81190ce61d5433a8c4d0e7e167c20485c8804f01ec10c826f03920a841678059016602b42b780270cd62a3433886790cee05d405786db0c5a1ba44ca838d000a0cfc7d08be1111e314c07a8882821339b42ec81e3043d02be2f280af0c2e1ba430a85011cda089a057c5bb07ba02542808ee0812b13042808aec804f042428780b30b8e02b40cc807b0432080c13781c9012a009c1a7884f0c6a0de2013c07b04320724013888f112600145ed8995015e07bc34f40af80f608640e48027111e00144ca889317b6143c05985c703320bbc242858b03de0664350828309da4742013c50f0166171c0cc807b043207241778ec70e1e1c4450a8553072a265401384850b15009e1be82370ade0b3c07883a3015e009a11bc199086e14a478b81eb02f740cc58040af86a207bc61a40278e7a208433986a50ea21da442c80270ab61fcc21084b70f05025608480b30b8e02b40cc856f00f60864101826f03920a8416783a30db618b404a8c350d3e0af415d834f06a2216442b885517b62ff412c831b14e6340c45183eb0d92166c387871115721d5427982df015e1cfa04ac2190c5a143c10182cf090a121c244809502f60d4433981af083e160a0d7cec70e1e06bc388417b8dea30dc43e8a731d8e1c4414683951215025610c884f012a21f2084c0ad00f60864101826f03920a8416785c7074605ec243848902121b6c31686f315fe220c4428393072a2ff43db8bdb00ea1d8435087af05120144116834f046e226c16483e307a602e45bb410980f609bc10c81c905ba31cc084827285bb01ec0e4810900f6086413780b305de17340068bbb15fe220c44282dd16f22f6c23d86a10bca0d5a0bdc07b039208640bd826e86af0a0c12882f5838e078c0ff410982120862112c1c703c6089210fd1d1043d09462a9821fa3d629aa0f7c6e9001905ee3e0800d0213419423f40c1852e0d5c10f907c815b01ec10c826f039202cc2e382ef05e202b406085550ab2155c084876902f63b1a0c5c25b001904262e3807b0392086417880b305de02b40608555021209bc167818b0a4e1494339884f10fa29cc50a85e28317171c03d81c904320bc405983a305de02b4060810904de080c24682cf0f8218cc31a867306a2326476a888510fa2f6c539840c824f049c0bc41098aaa096c54640c184de080c178848d04320b3c06081090a4a14540c58673069e18d42fc8c52831709bc1788219025e05ee44780050bc504ee33c83ce825f3b1c64883cf0e1d0426060857f15aa20ac41486790cee2a74539884f0de632442e940c19932149c5cc40ad85e208640568351193204ec097887d0f9230bc4ca85790bda1362056c2f1043209bc16780f1074602b42ba85590aae062c33c839315fe18cc31a8a0c815b08a4178820304de05ec10c80f1074615f46398273015a05d406086f709b221f433c867714e632440c540c186660cfc1e183c9132a114420a885d03de11f2056c67109b21c3c199889307922f6c141810880ff01bc60c80cd018101ee17a86dd0bd60bd403f8963015a01ec19980b30b8e0bbc0cc8251077e0a441bf4251862a114210ecead02d501fe36e839f043a0bd41c680ad00f60ccc02c80b30b8e46244b682510e22237c3358d1b0aa60c5423b84cb099e0a4c20980eb1ede0a448538f1b1dc201fa128c0b305ea46244b685c7033245ac03d825112f20d0c056833305de22444478bfd153a0c54149829103ca0efc13f913d1e7e1b6c43c862d0a1e12fc1f183fd086e0552128c2f50b8e02cc02c807b066609441b5c723214a1c2c14b8c26815b152417a821d015a0dac67240ad85ea02cc1c0840f00ce152406a80ac881f152417a838107f21b7425f84e11dc225b21c0c2f5043a01ec19980590166171c177829703a21b7412a83810b9a429c10f84db0dae0dac90680cd09c2103c0cc896c881f0f241df8277074205cc796822887030bd410e916b12e2000c4bc84db06d61b5a043c0871f11087603d833305de02cc2e3829d241e41ea043c2dd0e2101ee17a825105ea171c02c80870cd601ec73d8d1b1a3a02cc18a8e6d052501ee17a86dd09c225b42a480b3010e0bd41c085e917aa171c14e821d0cd6016417781991f2e483c5d8863100ce091430b8d9900f612fc2c084ca8703087436d808705ea22948b58d1b0cf219dc36e85eb0ade1b844bc862d0dea220c43e8a730f92) (ReplayFast.packedGroup 6 0x130406a865716aa309425f801f07fa00bc1ed896309a203843698a1b17f100be3728049173e007c05c80d50cae2d5419987ba804b012400f8237059a0e740e486e1054209bc1678273001a2a346db8b4d1122223c44b87b7108a1d3402f86e50be6265465c833519520094011802f023223d43a042378dc2053429f86e51fee012425f83e3098202e400f823707f22c4447390610aa60c540cd9115099d08de5cf801f061e0c5c36987bb10d60cd48278a731b6e26720a6c2370e3e14fc0248db90e5a0934328870b029a093c71c83bb1afa12547a5424d8a7e12fc38f849d07b6466211bc049049a0e746dc82630dc207240bf82cd148208da131c04903920b3419a82b0849b1b840248db90dca3fdc15c8237a0c2413418a855308cd07c601e8a3a8093012471485471d460c2c0248e2904fa012471485471b7212fc380873883cf079c6ac89d88093012461481f101ae08da0f8c0490a7e0c2a024c6e10091079e2aa83fa8357260c6888bd08193114c24d404983f2012475180c91b722e0c25f81ab0dca46641ed83fd08a647847788553230a2f5a0d5c4bf1b7203645c18d271e662aa48ee83f903aa0b4424d81f123c2085c582418990da20cc70785ac81933a8c18540498dc209cc02482cd070e06241378db711222ff4064853f001a09cc1b281708313012406490c90cae098a064c2f1019214e41668cc111222ff4024800d04e605c41858a0307c6238a064c0c9059a0e1c13b86e505fa12044738d8b112103261788273059a0e1c0248511001a0b3c13b85530e26224444788971702201c422874d0dca17cc2408995049a3a8c0bf81890ea62d4c1d683370672317c49c860f03560c8c0b340498dc209cc8ef826f059a09dc1c38db71122225c5c0874d00920324372848117e503261c3827304de36dc44886b31b724744693821701a207640f380c880930b3413b82f10dca0a044ca8049066638a45a984c502fd09f638f872c84f32aac03342779eb203b211bc36d15b908368ec82cc840f06645d841ff8aaa2eda0f4c0a3018d07760428b60832317244f0412783d6127c2fb800d059e1e2c3c78bff1092206c1c8860b026a14742fa411584f22652057c0af02ea309c32c85010dca1204299853f03d6127c2fb800d02e214443c688310a46080a057c5c5022a0b3433d859d0a6614fc0f5849f184e08b428785f7001a0b3c093878f0f9a211c304911708561b944ca838304fa083c2ae80ae822b05d408981150a7e122a08ac115024f1b942404115822a19440828b96822b045409382d703d5049e0b881130cf617dc00684bf07c648a4574411582e217dc006859d1ba20f8c25f83d282271c7c0898a811185044e0cc85431c0d02ce54785f2815f2654139800d0c16083430482cf026a10a401783391b3e144a044c0d91a6217945e983f907ee019c06881e30111021e29882351e4e0a6c3228301079101ee307860b0cfa10b2038c20f065d016628d8efc803f171c11b829d00f6016405982ef010e1b8410c811302ea049c5608f850666007c36d81911f2e125c24a8f1704b6080c2ca81c9132a001441d8a670f7e0df415082cf01e207740f487cd0f9e1f445fe878f0fc622245ad849f03d604540388683015d045625280f1022a07fc0a9855d002e09dc30b84231b3238bc28241ff8b9e1d946a9877b01cd045608b811509ee1da437d86390ce507a60e48995000a20ec53387bf059e0d748398117041202bc30b868308621d941e5877b0b9e039c6a941dd894e046457541919f0a2b0414e868b0d123f442b38399040e13347268f69049e07a435681fe803f3e14395819902260a742f78a4f00fe43441c7868b1fa2474410384cd0a9a007c20b412780f6049c043412d87261a0c0ee848e816b165405a821905420b3c28a85551aa204b40288351192e1364441887d0d061e3c53984a7094a324428987690b9e06ec3af87a3042904b62aa859502de02d4096888311221a5c648826b144104b62ca816f17fa04b431c81bd0b5d04b615085950f1e35443ac8755025a1e9c4458683042a06ec0ed876682df3ad45048b5a825b155455e870f11222de42ca86370f1e313427c407f8bde01fa093c2f10dc208640e486e9132a354412d4113853a17a4144809d99b2385c63a85be810f08dc03d80590166171c177800d010e0a24178809d055e0864089812d0cd62ea43478abd01d60e642b58126825b0bbc2e380b300b208dc043828900f60bc42f48203053a1b040b7849908aa114c25f812c82df10542eb4113851217a414e819117521b0408984750a9e05aa089c5e901d1027617785c70166016411b8087051201ec006899502263d24195809c82270e3417885e9053a07243908219138e0cfc5f08d5118a619ac08985530d823ff42eb850d08aa31d204ec07b132a0e3417785c70166016411b808705120bc42f485cd053a07241508f490d8e24bc55983c90cd62ea469784531ed211540bb816f097e1bbc28686d7013a155424f8516851317a414e8f851cf60e3c5d48fd1152d021e03d81c90022021c4ca89c7046e01ec02c80b30b8e0864144819906d60ef47c24289846e171c03d82190e42265414e805901660bbc14483c90782064404c428980f60bc410c85cd02ea004400682cf066617cc1c6859d0aaa0ed444787cb108a214c61781170269))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc14081eb056309cc006817103920a841018a430be50a0615780250e4614fc1408db8855f01dc3708a8d04e60034178826f04062d7c42a8a730bb50a160b882f104de080c17e8bdc84fb1d9444588f282970c7c6db4077829609f403b8f590ec509f6372814b01e201dc00f8b9f0da621b44358a73143209f437086bb0aaa17ca13ec9830b5609ee1c68009142907de246840c83db2d8c3b1419b930a25fc59b897c82970c2c03bc077029606460c88025244a1c0c1b54191804a0c4c0cc82a502461c8c2c9858d0e5211d4554819b164a3d942e081f7124e2c5a0a5c0770916048e01287230a7e12fc39483f904f9037629f80250e460664179812280ef1b840a580771822009406e801f15ca1b4c436883303220ae4199835b03da2e7c05082848323037400f814b15ca1b9413d40dd829601dc01283670dca0c1c15c80dd1ffe309a06ec02506ce3f54608920705a6186461682d11d2e03740dc8fdf1fce133c2028553201622445fe8b790b5e064213dc6d3050a21ac26f8a73129632f44ad414b8a7e36e403b80250e460a04048c53f04f6009203bc6e10296007c15782b10dca17cc03b828509be136c24f89ab0da621b44358a7314323794048428596220a1203bc98512c6262418b897f0da612bc03b42b9804a0bcc1b542b18296007c01287230a7e1b946dc86d3230a154c6f38276855f2b9401287230a7e12fc4d880c909ce45dc2c9414b804a1c8c1b388050296122a152c02506ce3ba2071cca10e822fe407180908297052c1b54285a40626fa03bc61b00ed0a0625f8b89019216242c98565033228e41dd427d95522e5a13bc31508cd098e861860a842b1cec3bc876901ce2a0a0d8c1db042a06c211bc2430b422022105ca17092104563438eb68197428c479407181960b52016c4a105c100ae016802900563a84452402580e204540128142826b446c846411580e200943b140af85460cd46fd8b3a81432b24874880880e31b84038839d004a07ac16780a1001a09cc13186510dca08dc4ca84810be6127c05781750022167408a854b0f1e15743d9884715f204d467981c8815f00940f5871f0ca202bc2f9849f0e160ccc3728995059a0b3c6be91df0372072460587b30f921f845a8814d185e0c9c2d285a30232082c303893d0ab62092131c071004a093e37284810be609cc0f58171001a290c10140718dc201c2126ca7314322dd4124ce7911d501c60fc80a1049208dc32880710dca0934369886d10d62b2453985ef205e16f48478cb317a9093605091df0493092417c81f8849301c460886e51fee00942f982490e4e136c24f8e0d12f909267fb886d10d629cc7e0902f093e40a484740718dca3fdc050871f004a01c432885e117962c4c24584c9052617c458e424594e62864817841d05c901c62f9802503f21a6c17c86d305f21714436886b14e6286481788e7156a2dd403886cb1cf223ac2cb8dce80e301c424f880905521b52038c7cb137e25fc33f82a90eca202452984fd00e108de8ef801e83e30bbc781801e83d30e1c56141e7886614320dbc561099506064c588cd22660aa42d58180830f0eb46ce83aa83031284404407790da21cc4358833108a10645ed8a73123601da050c6e10141031e1ce871081671f0c09d404f809e1a12050c0250da21b9405081810cde009405982cd132a2f441c18891111e1edc5c0899509020a140ba80c70372074c0e4801f1671031e2f284d300961772050c6e5004a060405082cd001a26540f583b902e20e0c91788e2814319bc06380a083030094572826e816719bc05980c789b62e6c4c840b38cde0094050cb9b132501de5b78db70cde3af40b181f08093195c29f8db9097e052467d859307b61aac2eb40258dc2028402481c9059a003413986e5132a0a8c1c1802502ea00445e8859d1952421c448878f09fe17ca012c0a10dca265402482cd00ee00942f9801f05e215541c181c9040602cc06385511afa17840dc8b1309320e0c19a82a305863c8c3d9828314e62bbc36040c7801a09bc5468bb30e2902ce178855507060cd4151865d0ca230a45468ce70e29028605089910142009479c40a18dca02cc05080c70be6012401282ff161e0124012807703021554680418185fe142c4c183350da617bc436886b159229cc16181e703723a92067c2a51171031e03b80a10ca215442f0806f0a02306438e8c29019d02ce02480250dd90286024802505fe01dc2d384ab0dc21b940c08383036e0a8c19a81ab0166224444788970f6e1f2c3a68b3b058a017c2728f9d064e061c0d281c101421e5c3bb80c683572c440d541b7809200946ab4181930626244c5866f03fe17ca0a6c1172095027e151888b11d21e9419e87548047008c3a040778dca01242f981b7003e012401282f10956155416689950706072419a88e7029a01dc448888f112e2a4c5c088530e9a027c0f481810ee106de02480250dca17cc0acc2ff1b660bfc2aa88bd0a16265c4ea898312da457419a86d310da21ac43b87cb14e61d3419486670756046427e88690f8630f20a6c2cd17ce140a017cd1b17362592012c14d0a7e009401784c1097e035432b8b5502b20922017c025029a14fc26080d50cae2d54372804906e20914915833301723fdc3708b9f003e00bc6938d7d019a06dc3dd81d90b5100be02486e50a7e) (ReplayFast.packedGroup 6 0x47ac07484cf1ca233ec071415982d62612071ce01098d00ae017802b01c63ecc4cc89e504ae43dc03b40e3805627947d985e91356139c4ab8f8501d205dc12040db804a27a4436886b153a29cc50c8c970de6368413290a30a3e44042ad867d0e1d00ae01586d28127165c395829d146e183c335820918f239fc78b80928057038c017886d15762a7401582a5050a036c3748158854b2334144c99f1e022392142c56f153a009c255825702ca284445689151339095e2f491eb0d0e33647368beb1e6a47445ab422d80662642015c0e3005e08b48c3829d0bd208b44368a9d159220cc01384ab0056095c62b8ffb122a467212bc619013a0592116c56f10da2a7441c8c9710d600145648833004e12ac0158915045a1a544c5422d94e60a74395822d0de61bd428f83330ce60c5414285530ab6157426787691632095c00b4285853a17a45db87130cd60df473d8beb012644440f28150845b17a430c81650d0e39ea071c2890da600940178285004e3f1c012886b143229cc13290a310da211441982a113f623542e28281054a3b841168645229a27dc2d78809197206ec44580e30f4a1d9410884290c1d0a9601289fb0bd247ac6d14285850a0a2601289a313f617a44da8b330aa603a48364285804a27ec30c8fc70503009414e85e90e5639ec363866b175248cc3698b27131d08e63748984824f2dd440f8f451281049603e8178805f00942e28027095625e4452896f024a1a6c0d680390746096c0174039835a282c31686d310da2a7437a814110d629cc7638a1910e62f6c3e58833007213842928c910562049c11e87e7186106b6505862d0da621b454e86f5028221ac5398ec710e62f6c3eb851f035a19cc1588b75024d06b6505851f0da621ac5398ec7143221cc5ed886d100e20cc316823d04723ae45b486a10d921b2c2cc85ab024e1d943fc87c30f3a10bc90082e505d21c346204125824a06b401289790da621b454e82811f620a920d6c025074625bc45289790b8a1b4c4368a9d050a1bcc37a8141051225b429282b10fde0a92092c97512de0494012905112ca22944bc85c50da621b44358a9d14e6286446788370e22006c2a9879f099e038452282e704d206b40ef41258bd225bc14e82af004a0e8c45289790b8a1b4c5d0886d024a147c2908833153a1cac37a82b1045a08f43f78eb912c625cc3438e170d8a019c24a808d832e0232158c6d310d62864539886d106619cc3ea879b05520e346508e790556077a157c025053a0e8c2f4896f114a25e430c81650c6e16fc34384851cf625b409285550da62f14435887514e620b446f857f0272232a01cc1410c5a07ec36585970b3616ac09387810f461f4c405852d00aa084c1a9838d00722fe2152c16b12c50a26012897912de1b4c4368a9d0dea2e8441988a5004e12ac2b781fb04b6347a142c02512f20a0612d816484930e342d5824883f705042d79053047a1e0a089c295002d009e00f802681233d6c1028126804f0094089888f10ae1efc013817104320244137862d03d6072416781fb11062ff4408821d054216ac76380c3024e19cc39a852907de128c05e84ba83f7009410c82cf1d5e07ec15085ab1d8e049a10ec34f037a38f20fdc8391cba19ca093c769027611946f94113804a009c0b88219012209bc31681eb03922a740028ead0bc5028624f8236804f1d8c0938dbb004a0244013809109661b4c4368a9d0132001457286d50c5a0872048c09102861d8c048c01f022605c404881750b2a07ac0e483d301420a840fd40a1804a07ac0ba848b0b2a072410c872b05423e14461837d066602843df824f01720b143dc87b3144a1e34478849f04b609ca127cbb91e5907ee01281c904320b341b781fb058a364c3d984ad0f1907ee25c84b11cb22cd2061c3510a56030c6c941b3869e06f472541138226049e4dd8969003e00944e288b50ade1b4c4368005122a31a44bf412386a234f45e241139b760244259809903f6044c00f86d2822721b4439886b145a29cc50c8a9d1d5e20e44198a990213165444c80ffa14624aa04cc0251f690246012809903d6072410c848b054217a423e80dd00820034288809081330094245856f013222d44b489bb138a007c369886d122a03744df40998916026406ec6870bd2042204cc025091612cc26d89b513561b440b285970bd211f402082a1012301640e6408d86b2024203bc025133227a40b28a10809309cc0ba80110b3a049a012c02500ee0a7402486510bde39ac04680250e42194441e8caa811b009439085ef0bcd012603b804901ba044c0918025053a06cc189802501fe02342f986e50e423e342a7809909960f2451c8705097d03fe012872107820f1c5408705097e130422980ff0d863844268412381ba0c2a089c0dd0ec6048a06ec04900ee0374245853f1b7212fc773919881bb044c0124049804a01dc14e87210bd201241368b13002e0c2c07481771f89012603b85e9004a1c8406e853f00923cac24b8b9681bb01dc245802503660c4c144409188a20f1203bc0dd054a01dc370827301220a120c8c17104de2f741014091804a03741b380911dd201dc091c6e1049d037615780dd0246064424540dd8dc201dc0b882af001a09cc5468281056207ac29f8db9097e1b9406e827707c626542a98b0311c50ac603b82b08503)) (q (ReplayFast.packedGroup 6 0x27c44f68005238e05ac887407ba146219a031c0250056014c00d86d310da20cc54c886b14e621cc5168ce5193a165444c806315c62f9403d90b9225a1c4203dca9d107232644954063804a006c029802b0da621ac5398873145a043c2ca889917b621b46728c9d074601ec85c89fb176e2b6c2ac87610e8a1ea43f882a11012018c1ea407b804a1b4c4358a7310e628b443688331532286454e8c9d107232640844073804a3f9445380ae80a7014c03980e700f503f631b85251741039e369886d106600ac54c86d310e628b44358a7310da16544198a9d047a286415081230211036e2938555094a14142bf842f09c2082a03dc01b12da01cc01586d310da20cc54c8a9d00a601ec6d48527158e258a03dc5950da621b44198a9d047a21ac5398873145a25b46488c6480e7014c5e180db004e12ac015801b12e2275c34d86d310d629cc50c8265153a20e44628eb519321d0c40380050ce6213432a877f00e612a4369886b14e610043d0884510661b2410880e70ae2188c4788eb900f62e1c47b40e7953a20e44628eb519321d0c40380050ce6213432a877f00e612a43cd81df0da621ac50c87790d9a0ba405484e501cd01ce369886b14e615540ff88d9094e1454135868508d601cc07e40db8056006c4b889d7118a1a6c369886d10d62a740028eb5193220e44c38673109a05ac539855511b214542b888c680a7009434d801b005625e44f88053025e05ac01286d310da21cc516886b14e6043c2ca889913be312c64880da825f00944f886d310da20cc56480530d9a3c4c4398a2d10d629cc0878595113228643e589df131e323c3ad80750f0a1e9c7f58ca117f2229c54781db1251036e252812e80a700944f886d310da16545f4401b804a00ac01380530036339401280db095615bc369886d10662a6448a8005221e0f3434a40db804a12ac2b786d310da20cc54c8915000a2b84887401b80a600ac0ad801b0da621b44198a990da621b434d80db01fe259408dc00502d625ea07fc6d310d629cc4398a2d021e21b4160859510662a7411e88770e9a03fc40b838b0e9e30040c340ff8b2a22640878c6500ea0d343d786f11789036e369886b14e621cc51685951132043c43682c110662a7411e8a1901b6259464b80fe8037056c0298bc3005625c44cd88c50ade009c2558a9d1072284459a863700361e0c09f8018803700ac4b8899b0d36009c54e8839118a284431b8c970e861e1400d88510eaa19cc564834916962d3c002880710661b4c5ae886b10ee2aec0dd8a730e9a247444582050712202443382a7019e156c3698bb710d601cc539811b0736109c284415b854a056c029802b004e1b4c43688331532096c2ca86d310da20cc54e823d10d629cc4398a2d11320abc1588c9712561574389837d0dd23e1415cd06f12f90ac61578963040e0dea11ec6390dea08f42d742af8da621ac5398873145a21b415783431d350abe54e87ef0b2a226449582ab871a22da152c6d310da014c0158971004e00144c3820712b2139c4d642078e56230c1038f1682b7014c0b28027054a2e84369850f02b621b2152c0530056009c25588c512e227ac369886d0ade2452097c025159220cc2ca88d50e8a1d9442580cf10123c4c44581bb08da2922029c025005625e4012856f13e21654369886b14e621cc516810f054a226443688d500a627ec6708ac3025e2eda029c025136a096c012869b0bee27c42ca86d310d629cc4398a2d1132043c50c886d159220cc0298a490b62228c22390a3004a23543a287651096033c1554053804a1a6c2fb8807106627c42ca88d50376428c3ad8765055e1e14445805307d6414c4048c3d015610f42d642af804a06f40dd883313e2165446a87450eca212c445863d10122e1c06742ab9e2618f2152c02513e21b4c4358a7310e628b444c886d11aa3e945db8711025f058c3b288f3054231345b541138e561a2c35e86bf092a044a06dc6d310d629cc0478655069a3a6a053c2a3150d00ae01780db014e0aac013802f0056036c05384ab1e7618b450586d310da21cc4358833153a2f6c5398a19161a213c37a8351054a3ad409742a5909e18b479d82a4825f1d6433987af051a1a9c2b9812e85571b4c0acc86d000a0562152c9451be61a9c33c8677051a18343d440e3804a26d2057c0251346263c7f280ae81b700ac01786d310da029c00280e3130a1ba406d41af835e1a92071c02b014e0a7c01786d310da2a744278c9710d62864539887317b620cc79d862d1cce19cc3d580e2853f18cc28f8ba081b7009434d89e31f36036a071c28d0d42428c09d40a7804a00ac36989b5014e21ac8f3829e814f00944f4886d10661a6c4fb872f0cde107c5ac405f83b202a45b84055814e0732015c0e30056017c02a411d932e0e1c472405f82d6409412d81650e8e1bd202ac02f0056038c0b58051804a268c46a898f1fca0a8c19a8c5117a2362455a811d0cce08141d5825f125a1ea4145805100aa017c69f83a682530e1c0944241804a32c2071c02b005e0a9412080e30bd203a618580e904da15aa152c02f0056038c1404285871a328455a82ab14010a060128fc681c7079c07182418da621b4002816b1315079e013852f0bd21cac2b0831504ae47ac0e680e90b1201e424b81e681c70094013852f13f617a4140856104ae) (q (ReplayFast.packedGroup 6 0x36dc3508df308c6058c12e840680a7009c00d81c9001e05c40b38273001a06cc2888053004e003c18a801b013e265422881e709560724167856f02e2059c48a888f0f7e06cc103817f04060a8468485ab0726024c1a880bf10e1024e2f48939019e211c049409f803607240b3812b1dd5014e25581c9059e15bc0b38273122a223c41d800d02ea02bc00888a711f6226453c810f1892157407b87650f460a841c68c4d1c8a222c1314001803605c400086e904de07240b3899502563e82000c001001e006c0e4817104b611fc2fb8167059e014c12b817480a716541518005067e3bac41d888f1c96220c43e8899021e06f40dd8bfd0f1e1f240799053013d0006007801b02e2059c316826f04ae009c007801b02ce05c4316826f04b618dc31c85f703920b3c25581750b2a05bc11182a1025a014c441887d0f6e2e045bc878f14e6226425384a50b561d842898655037622bc0004053863a05d42fb817102ce0b3c64b8053040e05fa029c655025a0a842ca81f500a61efc41d81ee844707240b382cf132a0c4415188d3110621f40dd878f0f92027e252809e82df05c40ba859502ce18b413786370c7217dc167852100ee19540b78995054204b4103817f03ea014c27787bf111e2b9c3a9876883eb1b3c3c588090f8a28b40f7c88f0ea622643b0416f8b2a001441d888f1132043c1c688b70ed103ce1518b9311161dac7d5400f801e006c0b3836f039205bc00d800f059a0bc45f2816706de0724079899503de284444188890f6e2e043a688370aae0e7428180c70542028c41f877482df223c54e800505e62654374827281e72f940b382cf054600145e883831b121efc3ed846f1aee24640518774801f006c00781c902e20bc4079899502ce09bc31682cf0dd209cc2888a8d0abe07d46488b6f0aae018c101848d02de30d41a8865483eb157c3168891111e224c5b68bfd17b6238c5af88f682a307943498397044639f2079c16704de3e8400288830f7e223c5fe8167079a18b46478dc90509018e40f8c770ec1017e0798166801f006c1788171004e018c0ba81f5001a09cc288800f003607240b88167059e009c187888310fa2ff45c08a731d72238c0dc81bb054216ac3c683d100be155455e84a704d619f4289405f8bd212ac470805f02a10c3e00d816718ae05aa007c01b05e207240b88167059e009c2558995089a0a8c19f8eeb1c96220c0dd8bfd0f1e238c05283d1001e35443b641f58dd207d2067cbfd16b616bc2d6875503760f9444580cf0f1d07d600d802702e2018c0ba81c902ce265400287bf144d009601281f485ff00942b642fd804a14da17bc025221d0076012801c802b009400a42f3804a16e2172c02520750b86012911885bf009489642dd804a2b8a16bc02518850b4601284d8859300948ff42bd804a3f5a15dc02522810ade0129142856b00947ec42b1804a4362153c0251ff10a960128fee847300941bb4229804a3e9210ec02506bd086e0128fea843300947f24211804a1992105c02511a907fe01282f683bf00944fb41b1804a08a20c2c0250435059e012821882bb00944d1415b804a25e20acc02512c1055e01289c4826300944fd4109804a27c2073c02513bd02ee0128372816b00944f440ab804a263a031c02505e2072410c85c500c600340088abd138e178a04dcc490e92223c7228fce80c700942ca869b05e2072410c84ab0bee018c12d85550136273c62b8abd1056223c44186810d061c4c5fe821d0b5e16b40dd80bb016a02aa05dc0250432315c43e87e1059e10e41f391ef02ce129c0ae851281570b3c33980aa8137009417885f70b2a1a6c10c82cf0c6e026c441887d110e2de4539882d1132043c05d80b599221d8440980b5004a155410c85150f1215fc0c284ea817729cc03b80ab99221da204dc025043218dc31c82f10a2a0c742fb869b059e326437b8077016a1d0c3c287550aaa165404d882b1076223c44c810f0e26200c0ab876881371fa42ca88330136090c40483f12176222a04dc807159220cc05582b7056a026c7504063804a16540e48219059e26541518005067e20ec4478899021e323c3b280750ed21dcc3d3806301761bd42268e4b110621f46fc878f0f923fa40988ca281770cfc151863900ee3264293887d1b261b7c3e481310805018e01282190392265419f82cf00c601dc37a844d1c96220c05d81bd17fa1cd203bc6391219018e19f82a30a4e02fc6c9401b804a006c4f4896f0056278403189e50da621b4002898500061ba44f14063804a006c4f480e71f1e2664031856f005627844b788c102123dfc60889e302ca01dc442887d11122124539874d0c123b0c624820508d21d94479842b09f6033c3c640e7804a039c00d89e9005604247bf8c1113c60594097c6d3176e2e8443684f120b90426012801b13d225bc369886d000a08e2073c0630056009c057c52f0e5606dc2b0858d0b12379c0cb84951472105c76d84c680c7009400d89e900c63e3c4cc89d5004a27a45978bc480c7006c4ea80250746006c4f4869b005627844b788c10da621b44358875153a29cc4168c99012e018c0ff85550a2a315c34b8c4b0d0618ec221857f09ca3072031c025003627a4369815912dd014e15085950eaa1d6444587a7037606c200dc025003600ac0298c9d19ca1b4c4368a9d00c6) (ReplayFast.packedGroup 6 0x29c15d91f11c36069408c834680c7012402080510002169c34d8063114a02a44b840638046012602080ab12c622a44bd86d315763fdc47240418026003c02090ab03261cac02480008083004c00780010082017c011803a80bf064c39580498ace2ec41ec858c80831b5405581930e56021400086d30ace21b42c68a9d0a1e150477086f70cc20a6c19980b7163208fc266401380a2003c2b780010026059c16781c902ea26541518005067e1f6c447804101760b3402f83831b122dd45e881eb123211847a083a9006a004405c81b9026e0a0c49686550c823a4c12a851f0412227a020c001001e01440e48167067e0a8c0ba804903d6146c2f780408093003c395800100a2072402485ef004d01260b3833f054605d426084bf1a4e2c1c05c83f9082e10c416280a30f721ecc3db8273001a004442488830b3a2d4430484f50df501060208273001a0044024859d1085004e028800f0002004c037806302b5009e770829b0a82198402086c70d7e20f434c80270b0e010c13f803f20fe0802031c10901561b4c436886b15921f2c53991f11c36018c0ae807316ea3172031c0e30da621b405284db00c5029605585411dc2198405283330bde1cac020822a814b1b4c4368ac9181606e42f780d480df004c287800f0002033c452897112c62e8473a80a50c3225944b9872b0d16293a013cee1004e072c03786c7107a3dbc2c08a390999033e009800f0a1e37a406740d58a8228fa067c0010daa032e29e83d8816f1cac85240a58da62e845e2887310d60d0c5168a7323e2250a009c0510002169c34d80a5002622940ad897112c602a64b283830da639d4436886b10ee1d3c28f8069953a29cc3a680691d7d004e05280510026082c084815d0156086415186d310da21ac3e58a73056e053470d91f11b1213f408c82370ec9004e05280a9204a014426080b9173e3fdc1628d930f662a1453987c911ce13cc2778f8b0d9e261c454801312f50296028800f00021cac052896312ce1b4c4358a732152130425f8d27160e28e41fc843101463f0a052c00f0002029407180b7017f136c0ab40b781c6001c057c4e702b1029600780a50153008c36a40a58002130405c800705720a8c19f87ba8147190434586171e363f9a04fc72b020a3c5c4614051801e014400085e100aa158424591eb039a154429780790a1a096c23c409780aa122a028c16b001e01440e4899502ce15bc048c005111e1efc151838d1396271a02fc167000a223c3ed833f05460b3c16680c311fa0e0c5e8820507562ad4341811080a3017c02890aa80d33a74453863a80a31a6c007805f00d201442b7825b0daa0014447809107f50146028815a8123001444787bf05463fdc55a8e79019501a6007825b0ac2017c007800100d2198429a81970d6d01a614e80010bde003c3958e9f0d3209fc7c2848a807702640ab4007800e00ec6df405f801e14bc00084c10ac2017c01d866102921ada02fc52f1a4e15842608fdf099d01063208112801f01040a1804105e202440b3851503920b3c000800f0b8a169c02f82f10392059c6a880691329017e1668b35110622243db874d025101063b18001001e0244020805f132e25b40c280970bc2154438e80e706922c4c3748731086a005c3f6811f1832186487b86f4812f010402f8997117a039c4b6800f0b8a00042d3898322ba001447287db0f6e04a202fc763048200040078091008214542aa918d0bc2154438e8b130dd209b421a80170fda047c60c805f17d5024e0b5864c8123003c00085e101d101fe3de8eb30ca901a62a88f170e3a0a742f08b130dd209b421a8451002e1fb4034818f016e1aa473840698aa21c7403085e1245a1ba45f582be80bf19ac60940418ec6000400785e10aa21c741858dd90626065406a80410215003e007805f0285018e0ab800512fd017e3b1800f80d2072402f831d02ea0bc4167816709561ba41508273001a00442ce8abd00c622444478b810f1e2a744228c990ba23684007860b0c12015c3d083d71c8a1db405482e880c72af42ce82a1012e3244453806307261d6c0078883110a1edc3c788490952182c01e8231069e0b0a007cc990ba2003a02fc2f1132a059c02f8011138d017e2fd805e80d3355c140800100fe0614011864d012201a445e8c85023901a637480690c3205ac2aa89cf111e135a034c3f907ee17bc60c892f0532019c0908069061501fe140800101260fe4185871d062603540ca84c100fe143c30c8ba081270004048c5ef004f21ec8774023800a2f0a007cda10ca9000600d81c902e2059c00082cd06de003c137862d142606cc441888510fa22245fe87b717022f6c539874d01220e7428180a31e8204dc39a400f8002006c0b3836f059a003c2b781c902e20b3c01384ab0d36024c4ca809f0b8a0e7415083af003223942308bfd170206ec05186e9001a09cc28885ad122a240c3ed83d10045027e00d817502ce05c40e4800106de1a6c0078027059a059c167839d054204b41d78019027a11840ed80a5037a027c252888b0e6e1eb414588b30fb62a7437a8c970c6e195204fc52f0099024e151800507061f6c447871311661c442308205125a097c0de8c3a80a735c419840018746006c007856f039205c40b382cf004e12ac000800d04e606cc48a8857111e014c1378a8d16de)))) (q (q (ReplayFast.packedGroup 6 0x17944e38ba3194100ae005800700922a340b5800b00550126020856f001607240b386e901222652011c07309160184005807303d6001c137817503920e8c07882a1040605ac0b380c30ce20b3c24f851b00fa156c2ae80231122223c3db8b8116f21e3c54e8243189a3974756821508960b1a011c6711d8e01d43b287690f5e0124441888510222de45ed8227004602f420f84ba80fb059c28d849f018619c4167870f05a2009c448888f069e18cc3db878f0eaa112c16380a080e7018418e800b000e09bc0ba867103920b3c0b38203054205ac374817d04e616741d2807317762e9c57f8b93110615741c984a716f2089c3b240738b3a19c428785210a3e130405c8871069e19543d0809b09de1e3c62c4063888206641898b0100fa0a5c0e8828f06fa11448e88711169a22440ec8b8103fa093c08084cd207a104406640618016001c13781750ce200ae0e4802b02cd0106005800703920bc40b38061132a1ba40be8a8d04b100ae4e389948017007c03180e3017e001c031800b008200ac369886b0bca0c548f58b2523ce02ac3748451088201cc0ef808505ca2edc77085530a02091c54a8d848107020c1128dbf1dc2192c28040839b7e12fc04a81e3038e40f41fc821080c7007c031837b0126020a042c04100160c54228803100a609d400b408380c6002c041804080c7018c005802b0082021404f88a512ce1b4c46e896300e642a204fc0850127023c0314073862a1144039408f8da621b44358a9d159229cc50c884f192e2adc76390a3008d023646e86d2810b0104005802b036e073420984151ede0a4c18985e505220bd2031c00700c601040038975001600ac189856915ca0664580806105260a3c4c5408389161584003852f04ee1302020c281003e01046ab407b9d061da46d5867280830104369406185420014665404190da21ac54e8ac9000a29cc50c8041109e2adc8518265157e024c023c7d7053e2882020c007230d002e005805f0016001c030804702620424020801f15860df407180bf00e7110403e4061803e006a023c00b0156001c00581310212007c1b0402384760a34352400b803e0184020856f0746001c03d88a512e21b4c68e8ac310da21cc5db8a9d17b6058c01187d71d8a1b4c4358a7306321d8440087a90ed21fe43b28873145a3134445829f17b621b4403800300e60a3429086a5178a011c09982270a0e002c217407b80c2008c04182a10da60a7c3eb812310da21ac54e8a731432213c763807a8107008c03086d310da2a7464b884f10d629cc564829f0ce21f5c387855d05420c645308a2080fb0664189817a804705ac0114049909e3974757867280470124030807d00462e7c1d186d3053e048c436887310d62a745648bdb14e6213c51780738ce23b1c03940238046261a03ec061008215bc1d1807d0122261a03ecb9f000e1b4c091886d10e621ac54e8ac917b629cc50c884f145e3b1c80590a30ce223cc50e807280c3007c00380410036018c189819912ea01f4580802300ca018414b86d313163c5c1df886b06fa29cc8308e1d018101f60038ae480c737c44ae404186160a041d18007003e010468e896d12e225d45db86d3158621cc4358bdb14e607dc4b340418746010400381b1003e0c4c03188bd19aa275c4ed8ac30da60a841c9837d10da21cc4358123153a2f6c539884f00e610dc0eb832c80e719cc39e81ae80c7007c031406f869e0702031c3a3000e13844d689b10da619c4561887310d62edc5ed8a730aee1032020c007003e0124020821b00a30424026cac30261012600f800712e225d41b089628083001c0208cd5138e260a020c01f09c2008c4be4035930a3c7c4c14007803e001a009c343117d003e54e8da9191e3192003c001000e003c00985e1162647ac01a80830ace0a4c267803f04e22e3403e40138002001c0078013006a122c04185e11eba087a01ac5e1162644ba009c5e1162644bc39585e10326159c2c684cf1dc203540b9907e800f01440078001000e072400982cd02ea0b3c0b3803503d6127c09e4035859e059c065804c804f300c3874013801e004c0008027013e122a013c001001e004c3958041004d001e01a8013000e1b4c4358a730dd22f548288710800f003c02489ad20e2000400388ec809300d4028800f000201240ae80e30da621b44358877159229cc3a68ec316ea023c3c387a9015e05742b7869b01e2001c16f8157030e0a84417818c80930124245804900c601bc27388b1190a08b2037c3491142412402640639b622532024c001000e012424f84db116204f44c84049990a0122003c0cb000d01264c988b5006500d60098051001e00d41cc80410092122a02fc15909ce038a024c56703261cac0758e4d0b1a05e424b814705f901062b381930e562ec42c6914f1ce100d6009800f000201040718035017d0106009800f0082122c39581990baa0a545fd8a29066641247034041801e000401ac72b004f17bc103829d004e2c1c69384c1011a105c1dd401380a21a6c0208167059e07240ba89950546001419f87db111e004c1668bd10706118434183a9006a023c61d401380260144007800103261cac2b3805f09163934075858d092e0a742a682fc80830104009815300a20124031820b02b604240ae821905461b4c436886b15921f2c1218a731676) (q (ReplayFast.packedGroup 6 0x640038ff70016261c4cd833b055200744de851b11561b8c40c887d0f92093430288d6803b00044d684e70b862562005c02f000e0074030806300161b4a031caf50001018600e8061211e2e6a030c00115ea001a00ec00100323fdc0038af516220eda005c38310da21ac43b800b153a29cc3a68ebf155e386c45382ab23e23a742249102801f00647fb801d000e169c561898b119a003a017c061005e23b2030c0610ade096c00c80070b4e1b4c439886b145a29cc1fd80630b3a23ec45388990351018e7f08989133a2324007402f800201842978ea3005e001a030c01900c23fdc00385a70da621ac53988a70e22096c8478ad7001e2672030c9871336409c4b589d680bb122c029c6d310d629cc15580f1009101462b78046809321ac50c8a7304f621b200cc019008747a4369404180024324799806506c6075439586610536483412a81b51f72085c1ba91d1147e12f458390c51e3100be2b0852f1a4e130426581dd082d008e5ef800080331b5400c8006803f000418489348033000432690c91e6607541b182d90571003e56186d31cea21b4435887700162a74539874d1d7e229c74e84490c75002e1c1874e800f001c00c801f1fee002c4f08999130a2304021400b8032007c7fb80070016003c46280411335003e00c801f00161b4c436887310d620cc54e8a2d14e6286454c87ef0046003c023400b801625ea00cc007021202ac05a801902ae16542b782a90da621b44358809093e011a00fc01f0ade00bc4f0898511821b4c436886b14e628640118047871a0aa45398a19008e237a017c007005e23b2023ce79156a011a017c01f0ade001c2ca83cd0da621b4439886b106628b45398a191532043c44c8051055e014c017838d030100be2b786d310da20cc54c82c1055e00bc0b280490915014e84c82a915e1014600386d4809300042b0872b03320c24043858c808f16ac479404393762b0c3698e7510da21ac43b874f0a5201a2020c9bd06761b4c73a886d10d621dc3a78529153a29cc3a687ef1b122f441028bab075100ce15384db059100be369886d1066165454e823d10d62e8437a8f1106862ae41f4865500ba098200fc763000f001c00f8109016a1654055820b0ade1b4c436887310d628b45398a1923e2226415488df194216ac40481db04f900ae00081cf038a3b8413c402980020a7463d8307037e161457984970a7a11746408193160e3e5c0218f0a803f1b4c435800723ce007a011c2ab055e386c80682a9071a3284004824304cd007e00082f7130e22a44c2869b01fe25ec3698c7b053a21b454e801f097e143c7708ba115460d8c30c83012159007e00086d310da20cc14e83070b2a0f8c78885b10c3205940dc8f0b1b3207640da893314dd006e237825f11e5001e00380198156039c10d86d310da21ac5398a190e22323c2728008800f001c005833b07463fdc3698e7510da21ac43b874f10662a74539874d15323afc1d483ab1d3a11243398868800f006c00380190da621ac539801f1ac6275200fc6d310da20cc54c886b14e60abc4eb855510bd001e000899b1332001c4568ea30552143c011834317890066000801f060e1b4c436887310d628b412d8833153230443178a730031008e369886d153a1fbc4358a1914e621cc51685ab18c9007e00080d71d4614ec07d86ea8037001417b89871152260c4c2869b0b2a1b4c07e886d10e621ac43a8abb10662a744038a2d14e620b411e8899192224ac2938bc51546301409c813304b6155406d89168033000454e8833186627ac4ec823d001d002e17b89871152261434d80fe800f265c272894c800b0acc000c01f000e006c1378005059a07241678167001617141ce80010542006447285a70f6e2e0409487db0fb22a745398a11166a213c7ad8ab50b5618cc09f8a208037007c005801b000e001401785e512ea2594369886b14e63d6c43b874d10da2a740ad88a520a21c443a78287156a1c4c335913d1ebe2fac79a815300f6011c479401b8016008c00285c700361b4c4358a1914e605741c38baf0e2207643358f54804700a40b58023000a171c00386d300562aec5584029973e00147fb80230692171c36987bb157600a4472402b80460d2400285c70da62f14436886b10ee148454e8ac914e61d3442789b7040a009e7ad8046804700142e38007133e023c00285c70da6046c436400b800e0014015800b000a171c0138023008201244628c850065012600285c703d1002e00285c7004e008c00388cd190a002a020c0050b8e009c01180071336267c00e8003207e023c12d402b82ce0b3c0e482cd06de09bc0ba8671073a04f400c8ed5017212d428784c103d5009e002800705be0142011c005000e25c48288ac312e9002e00280070511001600f800b0392008c00282a1005600042d38041000e059c02486e902fa09cc013855b0aba014c0f5851b1d5a016457f88830b4616941c987b70a261da405e82c70f2601bc6c940538016001c0208023000200ac002816703921ba40be8273004e154c02482a1062a018c13b8441099e1144749807921f61402013c007001601242f2826f02ce31cc013850f03d6020c18a84c10882114413b805304ea4742024c5e50cd648b42eb8beb227a105479a91d108a2064c06f8124800b0004011800b039226540b380050f7e) (ReplayFast.packedGroup 6 0x1b5457280131122223c4498bfd153a2f6c0228561036e073412d81a3082610547d480171ede0ccc0e281e1020240e2022c0451d5a136c31689aa808b00146d2805d134a26ec31686f30dea0d0c28f8155083e1a7c35386790e79004e029802915ca1b540098cbd0da1004e014805315ca1b546e485f70026136c45889ab0c5a0aa41c68a1504b60aac02c8ead0276166c3e1887d0f4604643e48044802700cc014805315ca1b546e485c5116a42644dd87130e222ad4154862d0aa6096c155813b00ea1e7c009888317fa2e046158bf105d9004e3f786f30026147c339405380660024014800705de00c600080311dc20d8c7ff403380a600ec24580070012014c01982ef00b600a44768ae500061b4202dc00103a6066402d86490b82114c22c83f50b1601c48e88221029d016e0008f271dd100ce02980290065014e0048029000e0bbc02d80530002074c16a80d91e660194487405b99060002029c2fb05c1013e4878000805300a40038043808603b4024804d85f23812024c94f0001010e00382f9041900de4ab83031331008601080008053002400382ef001600947a182fb12a10096000800b053a1cac864802b00523c2c7c6805b032631c2005c00103323e14560800b02ee0e8479384971d02381a00fc72b0a5e06dc5838a39097d002e00082cb15810026000876306163a8c5018459121d001e00380430155001e00480070da621b400580730a36007c026880f093e00dc03c400b8012001c369886b14e6007c12d813509b621ba003c00b000e00bc17f800b0012001c2f080828013007c027802500121b4c5d0886d0a1e2a740244051800234c45e985c30562116c01f80670112094c0d0400980a20094027801f00121874026899f0a1e145400a81aa80a3007c2fb8009004a1b4c4368a9d1742143c0278049802a01a2004c001004a002c00386d310d628645398abb10da013c00f808101e23fdc024902f11ce2a3c763869d0aba03bc004897a804b0004027800b000e1784037855100ce03640408e930049013e3a3825b009e007c0058007203e143c0008ea30101013e000800700161784037855100ce03640a2404b88fa074c0254047800217945ce401f803e013c369804700e6146c5d086d500a217dc03d40518da621b428d880f093e00dc4358a1914e623740244047809e007c369886b10da2a7402386f30dea050412d83a310e62f6c03e805100a5011e02786d310d6014c2b7825b008e3eba03ec005131625fc4c491c30cde3b147fa407b95ca1874368407991ba1b52029c763003f002c00f800100160204003404f800e002c01ac0010bc22e72017c5e100de0f7c0458114801700bc0b2803500c21b4c5d0814110da21cc4358833153a2f6c5398b0d00163084029902d10de19bc5b784ab056a3b145af869f09e22512005c02f02ca00d45d086d3009e002c28d8072801700d4017804f0da621b454e886b14e6211403e883307460144005404f80f600d401781651742143c0038031000200bc0b280351742143c75184ab0da621b44198a9d0746002c586886b14e6018403c88df14f637240584035805e013c01a8bc300a705944198a9d0dea3084029833b13222664291899280a726142cb819a806b00bc17f80010956013c01781650da62e84436886b0a1e20cc54e8a731d462c3437a8c21006a261402985970ade07ea01ac02f02ca1b4c4368a9d0dea2e8434d803480a725ec4c28983205e239c46785250cfe23ba027c02f07461b4c4368a9d1066002c003804f09160584029850f010a01542b0900e810b0594369886d153a1bd41a0834310662c344358a731ef241641528597166e07ec8298c8f02d9020e04b8762809f013c03dc02f05fd01e60178165006a2e82027c747000212ac1d1869b005e059455186f50a1e3a8c369886d1066002c01ac341005e0594369886d10662c344358a1914e6050400385c5010600d48068047192219f433f8525220100d6369886d1066165c0fd856f0615002e0b28b0d15461bd40a08989130a165c829800a805f00d4027825b0da621b454e802f1f5a143c28d801500e722d403c401580023a8c2608015097d013e00380350d36096c2fb85c51fee1b4c4358a73143207e481788e7156a2dd42a9804f099e09a407082ea80bb29c4586403580ba1b4c4368a9d106600d404286d310d62864539825b0bee01244358a1900f500d602e86d310d62864539800704b617dc01a80490062143c5058ba1118201ca018c001219200ac18a83071d4612fc01f80c90062005c0f28f468093001c2e28083131500d6369886b143229cc4368a9d04b617dc00385c5006a0aac0418bf90092295446e405d84b6021c02e86d4810f0004043875d0c8a03640698e930615021e00385e9053a095c04e408595a6001437986f50282262c4be897f130a39741f6815481070aa4124407980f225fa03ecaa31f5230547bc823907fe052c431407b91ba0b8c5fc407991ba2702039c8dd15a501be86b800080d3040c62b899680c31b4c54f8fa8809b262c73a899e805f3eb401a851513b6265c87589d4803b0aa459f82e701ca173a00ccf630001003e000830905ad002e0028985047a1f52003c0190016042410c804d0002002c00c815d000e2bd41148b9a8017002c017800f118a261c04689ec801f003c005c69b005e))) (q (ReplayFast.packedGroup 6 0x5c41e9801b0de6220c5fe801d11c609ca00ec00f01ba000200dc00300160004245800f01ba003200cc003000a07ac28d890708fd005e0028f511dea2f3c65f815f003500460018011059a05c400583d304b6003428880190bc5004600780110016122a008c5610e56010c0cc8e4d0b1a125c11a80790536483a007c0030286002e00580010bc201bc0198003000a003c17882cd001600040088cc1111e273c30c80888023000c002800f073a0b34000800b0bc207c4008800d02d62654240824510fa3afa008c00100161ba4017400f800200d4005c00f00160c2a007c0010056002e010807f001d0026001818a8003000c002800b002e00040f5851b003a0034008839d15fd000600480010006265400582cd002600760318008802f05ac00180170017024c004c003000a001c00e800b00120b340ba81710b2a0e743748273001a00444538aff210e007e448888f0a4213d43c78a9d22720ab44678424803b05ac0054019800a28cc75f400b8006001400581eb00120b344ca8013067605d40b8859509021b8c12d400b8006001c002801900120b344ca800b009205fc1c1833b02ea05c42ca848101da080c096801d188a15742ad876900ee14840c18ea8803b000c003817502e20b344ca83830b2a239c2398b8b1122129c2528b81003900660018009002f0b344ca825b0025002e001800902ea002c0a14013800600140068011197d002e00182f102e200840018005000e05fc166899507061204076893f1dee0d143ee87d9089218e42938b8114e619cc1c2868c8013002400580650e56230c01c848a8017004c00480590016122a009c00900b20092004c005000600240b882f10a2a155400986e9000a001c001899502e200241788555074605d42408473071a237c25384a51122223c5c08a9d139e3ad46d487ef00ee19543e3873703b62cfc17680f900e1004e001800504e600445d2400982d6000c002800704b60044006827300b2120400981eb001205d40b885950016158410183d3007e303404d8dd111e2102c20484a31062293451a88fb189a18240ec873f01061fec11a842d0b1e41aa009c01f001305ac00182f10012000c0ce40098006001400384ab132a0e340ba81710b2a096c139800d0022229c57f803b111d001e00182ce800b059c001c01700060014076801300ea001a001c013000a0204009800700320024369886b14e6418403a9035207e000c7804019804e006400486d310d629cc01684df000a25645a1895a805b21ac5398873145a21b44cd88ad133a0edc2ce88fb11320e54016402780120064369886b14e6004c0038001004d00ce0468f32804f01147e0400180ba17bc000857b0cc201cc03e401980260014245800500820c2a009c013002f001402f4013800a122c00c8007009600cc0028f9910da20cc009886b14e6005c004816501da2e8428a85210a1e018425580190b8a00dc1a58027002a276a025c06500b2025c0278069011e0fcc20983e1089e027201cc097009e14f404e4037800a03b44cc8039133d00ce002848b00320014019802b807e17a48f5808d014200ac0f18beb1646070c10091d11dc21abc35885888067001418540198032001424540198032001401980091822012c01b80ed009900de608800513c63dfc01b812e809b2e84369850f0311012e6088033003212ac0028f9901da21b44358ba1106629cc54c803b13c226645a189e280772a7437a8141106616bc11e9053010e1d0c25481a7101100ce00c8005000e025c0278091037200246088033076216bc512809d110a067a019cba10a1e0272014c55d072a1c4a00cc16500131ba4003400580120014010803a800b00640038033000a012c004809f06661bd47028bd91105009e5ba80268033001c00c8033000a012c374807a800b02940148009000a01345d04005802e00a400c809900122b942e2851b057a22d44dd82f90009026600b8029014a006400482a70a360262052c02900322b943168dce81332e8417c82dc80a7014c04c40678e66019a002c005035900e6002803880032be400040a383420002050c10d0001027e8b28000813b2aac000409b82d2000204cce190001025e5688000812b170c0004093820e0002048c24b0001023e0688000811b4324000408ba1420002044cd31000102060408000810f001437f4085800a1f52041c7eb000101fe5b1800080fb2e3c00040799e4e000203aca5f000101ce06c800080e30014182406985a60002033c005018901961aa800080bb074c0004059860e0002029c30d0001010e184800080330064021404b8002035c5018b0107f24112022c38713250066000830d0031010e000804500860a04022c017006600044a7869b0012013470286d310da21ac4198a9d14e6373c467804501ba059455186d11cce1484093807e808b373c369886d106623b454c80fe8087253c01d40338ec600a601080098002001c1aa91650011004e02e88cc801300040038b6303e602640008009000e2d8c0f98013002e146c57284db005226ac89289af02ca282c57f859705b60162014c001000e2d8c0f9800909b60b240a8837e802f05ac0034013800207b400340098002001c5b1830906aa2b043b14007800e010c029848b00a600ec0008053006600242f2804a8013000401480090066014c1d1800705de) (q (ReplayFast.packedGroup 5 0x40078003001a002c00280070022004c54681710a220054166839d018e2bfc00f9122802b003c0018001000a0044005801502e2004c54683a30406005c441888510fa2ff45ed884914e63ae46f98f91147600a438881a5090e08bc01e4017800600440078001000e002c00280150a2205c40098a8d180a3ea4290851f010a3b14720823c802b0004001800f001a0014008800b0a2205c40098a8d197a0e341908aff09ea448a009c001001e0014006800300260b345468cbf0bc5004e00980470011004e00185e3001e0014003800d0016000c00880010a2205c45468cbd071a223c1908aff22462a7442283d708763ea43f78a3b0686015c32a820f0ffe208c3fa842d0a5a11a40c84011801e000c139400f8012003c0298080801f1ba4001800b000e001412d8171001a17dc4ca800f03d6127c756888310fa29cc3e48481071a00447638a1511be37940148ab5027603d43d18c2f065e0d04109400f80120004001899504b605c40068481001e0b3402c801100620bc2008c00b000a308c8e3400f800a002c0038cbf1ea22f3c08b811901663112006c00b000a002400186190c5a02240b8400980260054001800b000e0014007861900ba17041f186330c6a18740ba8203002207ac00682cd073a19c43888891111e20445bc8a9d100e313476686550eaa10043fa87730012146c26e80670975004e000800b000a000c0ba82730cda05f400881eb001a0b341ce801315fe158c4ca401580160014001800d059a05d43388cbf08fd00460058005000600040ba801104e6080c11982f10cda05f4006839d15fe143c00a40118016000400280030022003c04a801700ba0034166817503fe0e743388711111e2a7400a80330a1e14f467587390df201f44ca40178006080c1788003001605d4006839d0ce216da008c619001e01742e08011000a000400180070016003c1fc82030c6618d40068175073a19c43888891111e2de43e580150a5e12f4051807d066626540568c2e8023003c04a830a801f0004001821c801b0004001800502ea0874006800f02fa09cc03a8003001600142ce8671132a12041c68bf715fe13d4843400f8002000c10e82030006016401181eb09aa0bc402d806a801b0004001800b000a001c0ba820304b609cc0be83a50b3a19c410e8075132a4824669838d0912223c0369087153a10b463e8da514d9002e000800304dd0006000801101020014001800b03d6006c00b851b000200442f0808b001e0b341288d0d0032003200bc003001e15bc00d82cd000200442f0805502d6096c0768995001a005a00dc001006a004600280030016122c0f580110a36) (ReplayFast.packedGroup 1 0xf0002000c0068005151a004c00481eb0a362bfc1c6839d132a01d40034009801e00240008051000f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h58 h59 h61 h63 h64 h84 h91 h100 h105 h107 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z1000 84),Z1744,Z2707⟩,⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,(R u71 Z2003 71),(R u63 Z2823 63)⟩,⟨⟨Z555,Z3969,Z555,Z555⟩,Z1391,(R Z2297 u61 61),(R u125 Z3188 125)⟩,⟨⟨Z749,Z4081,Z749,Z749⟩,Z1537,Z2463,Z3443⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R Z1822 u52 52),Z2757⟩,⟨⟨(R u1 Z373 1),Z3903,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2072 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z612,(R Z3991 u100 100),Z612,Z612⟩,Z1433,Z2339,Z3305⟩,⟨⟨Z792,Z4099,Z792,Z792⟩,(R (R Z1586 u91 91) u127 127),(R u57 Z2503 57),Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1077 6),(R u6 Z1920 6),Z2780⟩,⟨⟨Z437,Z3925,Z437,Z437⟩,Z1286,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2908⟩,⟨⟨(R u6 Z653 6),Z4009,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2368,Z3325⟩,⟨⟨(R Z868 u20 20),Z4119,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1635,(R (R Z2592 u113 113) u122 122),Z3575⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3835,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R u7 Z1965 7),Z2801⟩,⟨⟨Z474,Z3947,Z474,Z474⟩,(R u27 Z1333 27),(R u44 Z2240 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u7 Z704 7),Z4030,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1514,(R u107 Z2409 107),Z3382⟩,⟨⟨(R u84 Z925 84),Z4147,(R u84 Z925 84),(R u84 Z925 84)⟩,(R (R Z1687 u105 105) u113 113),Z2674,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1004,Z1749,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1184 u20 20),Z2023,Z2835⟩,⟨⟨(R Z575 u108 108),Z3973,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1413,(R Z2302 u61 61),Z3200⟩,⟨⟨Z758,Z4085,Z758,Z758⟩,(R u63 Z1543 63),(R Z2482 u108 108),Z3472⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3758,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),Z1866,Z2761⟩,⟨⟨(R u1 Z383 1),Z3911,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 (R u27 Z1229 27) 57),(R Z2086 u43 43),Z2887⟩,⟨⟨(R Z627 u69 69),Z3997,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),Z2346,Z3309⟩,⟨⟨(R u1 Z802 1),(R Z4105 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1609 u64 64),Z2548,Z3545⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3806,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1095 70),(R u6 Z1925 6),Z2785⟩,⟨⟨Z448,Z3929,Z448,Z448⟩,(R Z1294 u58 58),(R u107 Z2214 107),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z670 70),Z4016,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,Z2374,Z3333⟩,⟨⟨Z876,Z4133,Z876,Z876⟩,Z1639,(R (R Z2615 u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3854,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R u7 Z1973 7),Z2805⟩,⟨⟨(R u107 Z504 107),Z3953,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R u27 Z1346 27) u59 59),(R u44 (R Z2246 u43 43) 44),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z720 71),Z4052,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1522,(R u107 Z2419 107),Z3388⟩,⟨⟨(R Z950 u91 91),Z4151,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1701,(R u84 Z2680 84),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1025 u5 5),(R u107 Z1783 107),(R Z2726 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3883,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u84 Z1194 84),Z2034,Z2844⟩,⟨⟨(R Z579 u108 108),Z3979,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1417,Z2330,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z771,(R Z4090 u100 100),Z771,Z771⟩,(R u63 Z1550 63),(R Z2486 u108 108),Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3775,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),(R Z1900 u69 69),Z2766⟩,⟨⟨(R u65 Z396 65),(R Z3915 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R u44 Z2121 44),Z2895⟩,⟨⟨(R u6 Z638 6),Z4001,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1475 u89 89),Z2357,(R Z3313 u127 127)⟩,⟨⟨Z814,(R Z4109 u100 100),Z814,Z814⟩,Z1614,(R (R Z2565 u52 52) u58 58),Z3551⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3824,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u70 Z1941 70),Z2790⟩,⟨⟨Z457,Z3933,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3052⟩,⟨⟨(R u70 Z679 70),Z4021,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2381,Z3352⟩,⟨⟨(R u84 Z884 84),Z4137,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u1 Z1649 1),(R Z2620 u59 59),Z3596⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3861,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R u63 Z2811 63)⟩,⟨⟨Z527,Z3958,Z527,Z527⟩,(R u27 Z1376 27),Z2278,Z3178⟩,⟨⟨(R u71 Z727 71),Z4057,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1528,(R u44 Z2436 44),Z3413⟩,⟨⟨(R u84 Z986 84),Z4156,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1715,(R u84 Z2688 84),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z1800,Z2753⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u84 Z1202 84),(R Z2059 u100 100),(R Z2858 u127 127)⟩,⟨⟨Z599,Z3987,Z599,Z599⟩,(R u84 Z1421 84),Z2334,Z3301⟩,⟨⟨Z784,Z4095,Z784,Z784⟩,Z1563,(R u57 Z2496 57),Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1071 6),(R u6 Z1912 6),Z2771⟩,⟨⟨Z421,Z3921,Z421,Z421⟩,Z1277,(R u44 Z2130 44),Z2902⟩,⟨⟨(R u6 Z647 6),Z4005,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1484,Z2361,Z3318⟩,⟨⟨Z845,Z4115,Z845,Z845⟩,Z1619,Z2586,Z3568⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3828,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u70 Z1949 70),Z2794⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,(R Z1321 u122 122),(R u44 Z2236 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4026,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1510,(R u63 Z2392 63),Z3375⟩,⟨⟨Z898,Z4142,Z898,Z898⟩,Z1661,(R (R Z2642 u113 113) u123 123),Z3614⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R u71 Z1997 71),(R u63 Z2815 63)⟩,⟨⟨(R u44 Z537 44),Z3965,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u27 Z1382 27),Z2285,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z735,Z4061,Z735,Z735⟩,Z1532,(R u44 Z2442 44),Z3424⟩,⟨⟨(R u84 Z995 84),Z4162,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1736,Z2701,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z1001 84),(R Z1745 u100 100),Z2710⟩,⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,(R u71 Z2004 71),(R u63 Z2824 63)⟩,⟨⟨Z556,Z3970,Z556,Z556⟩,Z1394,(R Z2299 u61 61),(R u125 Z3192 125)⟩,⟨⟨Z751,Z4082,Z751,Z751⟩,(R u63 Z1538 63),Z2464,Z3445⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,Z1852,Z2758⟩,⟨⟨(R u1 Z376 1),Z3904,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨⟨Z616,(R Z3992 u100 100),Z616,Z616⟩,Z1436,Z2341,Z3306⟩,⟨⟨(R u1 Z795 1),Z4100,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,(R u57 Z2505 57),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),(R u6 Z1921 6),Z2782⟩,⟨⟨Z440,Z3926,Z440,Z440⟩,(R Z1291 u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2909⟩,⟨⟨(R u70 Z664 70),Z4010,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,Z2369,Z3327⟩,⟨⟨(R u84 Z872 84),Z4120,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1636,(R Z2593 u122 122),Z3577⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3837,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R u7 Z1967 7),Z2802⟩,⟨⟨(R u27 Z477 27),Z3948,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1339 27),(R u44 Z2241 44),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 Z706 7),Z4049,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1518,Z2410,Z3384⟩,⟨⟨(R u84 Z928 84),Z4148,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1693,Z2675,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3706,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1013,Z1752,(R Z2722 u61 61)⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,(R Z1186 u20 20),Z2025,Z2836⟩,⟨⟨(R Z576 u108 108),Z3974,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1414,(R u125 Z2305 125),(R Z3210 u122 122)⟩,⟨⟨Z760,Z4086,Z760,Z760⟩,(R u63 Z1544 63),(R Z2483 u108 108),Z3477⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3759,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1056 u69 69),Z1869,Z2762⟩,⟨⟨(R u1 Z385 1),Z3912,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u27 Z1231 27) 57),Z2117,Z2888⟩,⟨⟨(R Z628 u69 69),Z3998,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1452 u61 61),Z2348,Z3310⟩,⟨⟨(R u1 Z804 1),(R Z4106 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1610 u64 64),Z2560,Z3546⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3817,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1097 70),(R u70 Z1935 70),Z2786⟩,⟨⟨Z450,Z3930,Z450,Z450⟩,(R Z1295 u58 58),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z674 70),Z4018,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1496,Z2377,Z3335⟩,⟨⟨Z878,Z4134,Z878,Z878⟩,Z1640,(R (R Z2616 u52 52) u59 59),Z3591⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3858,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R u7 Z1974 7),Z2806⟩,⟨⟨(R u107 Z507 107),(R Z3955 u100 100),(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R u27 Z1347 27) u59 59),(R u44 (R Z2247 u43 43) 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z721 71),Z4054,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1523,(R u107 Z2421 107),Z3390⟩,⟨⟨(R u84 Z978 84),Z4153,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1705,(R u84 Z2682 84),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1027 u5 5),(R u107 Z1786 107),(R u125 Z2728 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u84 Z1196 84),Z2039,Z2845⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,(R u84 Z1418 84),Z2331,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z775,Z4091,Z775,Z775⟩,(R u63 (R u27 Z1552 27) 63),(R Z2487 u108 108),Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3776,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1065 6),(R Z1901 u69 69),Z2767⟩,⟨⟨(R u65 Z399 65),(R Z3916 u100 100),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2122,Z2896⟩,⟨⟨(R u6 Z641 6),Z4002,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1481,Z2358,(R Z3314 u127 127)⟩,⟨⟨(R u65 Z821 65),(R Z4110 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1616,(R (R Z2567 u52 52) u58 58),Z3563⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3825,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2791⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z4023,Z686,Z686⟩,Z1502,Z2382,Z3353⟩,⟨⟨(R u84 Z886 84),Z4138,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u1 Z1653 1),Z2630,Z3599⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3862,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1146 71),(R u71 Z1991 71),Z2812⟩,⟨⟨Z528,Z3961,Z528,Z528⟩,(R u27 Z1378 27),Z2280,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1529,Z2437,Z3415⟩,⟨⟨(R u84 Z990 84),Z4158,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1724,(R u84 Z2691 84),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1035,(R u44 Z1801 44),Z2754⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3900,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1204,(R Z2060 u100 100),Z2859⟩,⟨⟨(R Z601 u5 5),Z3988,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1424 u91 91),Z2335,Z3302⟩,⟨⟨Z786,Z4096,Z786,Z786⟩,(R (R Z1582 u91 91) u127 127),(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1914 6),Z2776⟩,⟨⟨Z424,Z3922,Z424,Z424⟩,Z1280,(R Z2142 u58 58),Z2903⟩,⟨⟨(R u6 Z648 6),Z4006,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,Z2362,Z3319⟩,⟨⟨Z854,Z4116,Z854,Z854⟩,Z1620,(R (R Z2588 u113 113) u122 122),Z3570⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3829,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),(R u70 Z1950 70),Z2796⟩,⟨⟨Z468,Z3942,Z468,Z468⟩,(R u27 Z1323 27),(R u44 Z2237 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z697 7),Z4027,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1511,(R u63 Z2396 63),Z3376⟩,⟨⟨(R u27 Z913 27),Z4143,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1670 65),(R Z2643 u113 113),Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R u71 Z1999 71),(R u63 Z2817 63)⟩,⟨⟨(R u44 Z540 44),Z3966,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u27 Z1385 27),Z2287,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z739,Z4077,Z739,Z739⟩,Z1533,(R u44 Z2446 44),Z3425⟩,⟨⟨(R u84 Z996 84),Z4163,(R u84 Z996 84),(R u84 Z996 84)⟩,(R Z1741 u100 100),Z2703,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z1002 84),Z1746,Z2713⟩,⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,Z2011,Z2829⟩,⟨⟨Z558,Z3971,Z558,Z558⟩,(R Z1401 u20 20),(R Z2300 u61 61),(R u125 Z3194 125)⟩,⟨⟨Z752,Z4083,Z752,Z752⟩,(R u27 Z1539 27),Z2465,Z3446⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z1048,Z1860,Z2759⟩,⟨⟨(R u1 Z377 1),Z3907,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z618,Z3993,Z618,Z618⟩,Z1445,Z2343,Z3307⟩,⟨⟨(R u1 Z798 1),(R Z4102 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1598,(R u57 Z2506 57),Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),(R u6 Z1923 6),Z2783⟩,⟨⟨Z442,Z3927,Z442,Z442⟩,(R Z1292 u58 58),(R (R Z2168 u105 105) u122 122),Z2910⟩,⟨⟨(R u70 Z667 70),Z4011,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,Z2371,Z3328⟩,⟨⟨(R u84 Z873 84),Z4121,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1637,Z2594,Z3579⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3839,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u7 Z1968 7),Z2803⟩,⟨⟨(R u27 Z480 27),Z3951,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R u27 Z1344 27) u59 59),(R u44 Z2242 44),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z714 71),Z4050,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1519,(R u107 Z2413 107),Z3385⟩,⟨⟨(R u84 Z931 84),Z4149,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1696,(R u84 Z2677 84),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,Z1758,(R Z2724 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3881,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1189 u20 20),Z2028,Z2838⟩,⟨⟨(R Z577 u108 108),Z3975,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u84 Z1415 84),(R Z2324 u105 105),(R u63 Z3231 63)⟩,⟨⟨Z761,Z4087,Z761,Z761⟩,(R u63 (R u27 Z1547 27) 63),(R Z2484 u108 108),Z3479⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3762,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R Z1874 u5 5),Z2764⟩,⟨⟨(R u1 Z386 1),Z3913,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u27 Z1232 27) 57),(R u44 Z2118 44),Z2891⟩,⟨⟨Z633,Z3999,Z633,Z633⟩,(R Z1453 u61 61),Z2351,(R Z3311 u127 127)⟩,⟨⟨(R u1 Z806 1),(R Z4107 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1612 u64 64),(R (R Z2562 u52 52) u58 58),Z3547⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3820,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1099 70),(R u70 Z1938 70),Z2787⟩,⟨⟨Z451,Z3931,Z451,Z451⟩,Z1309,(R (R u107 (R Z2218 u105 105) 107) u108 108),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z676 70),Z4019,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1497,Z2379,Z3339⟩,⟨⟨Z880,Z4135,Z880,Z880⟩,(R u1 Z1644 1),(R (R Z2618 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3859,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R u7 Z1976 7),Z2807⟩,⟨⟨(R u107 Z513 107),(R Z3956 u100 100),(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R u27 Z1348 27) u59 59),Z2276,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 Z723 71),Z4055,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1525,(R Z2432 u127 127),Z3407⟩,⟨⟨(R u84 Z979 84),Z4154,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1707,Z2684,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1028 u5 5),(R u107 Z1789 107),(R u125 Z2735 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3885,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1198,Z2045,(R Z2856 u127 127)⟩,⟨⟨Z590,Z3983,Z590,Z590⟩,(R u84 Z1419 84),Z2332,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z777,Z4093,Z777,Z777⟩,(R u63 (R u27 Z1553 27) 63),(R u57 Z2490 57),Z3491⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3778,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1067 6),(R Z1902 u69 69),Z2768⟩,⟨⟨(R u65 Z405 65),Z3917,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1274,Z2124,Z2897⟩,⟨⟨(R u6 Z642 6),Z4003,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1482,Z2359,(R Z3315 u127 127)⟩,⟨⟨(R u65 Z830 65),(R Z4111 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,Z2579,Z3564⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3826,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u70 Z1946 70),Z2792⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,(R (R Z1319 u89 89) u122 122),(R u44 Z2234 44),Z3096⟩,⟨⟨(R u7 Z688 7),Z4024,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1508,(R u63 Z2385 63),Z3372⟩,⟨⟨Z889,Z4140,Z889,Z889⟩,(R u1 Z1655 1),Z2639,Z3602⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3863,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),(R u71 Z1993 71),Z2813⟩,⟨⟨(R u44 Z531 44),Z3962,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u27 Z1379 27),Z2281,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4059,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1530,Z2439,Z3417⟩,⟨⟨(R u84 Z992 84),Z4159,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1725,(R Z2694 u100 100),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,(R u44 Z1804 44),Z2755⟩,⟨⟨Z368,Z3901,Z368,Z368⟩,(R u84 Z1207 84),(R Z2063 u100 100),Z2863⟩,⟨⟨(R Z602 u5 5),Z3989,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2336,Z3303⟩,⟨⟨Z787,Z4097,Z787,Z787⟩,(R (R Z1583 u91 91) u127 127),(R u57 Z2499 57),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1074 6),(R u6 Z1915 6),Z2777⟩,⟨⟨Z431,Z3923,Z431,Z431⟩,Z1281,Z2161,Z2906⟩,⟨⟨(R u6 Z650 6),Z4007,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2366,Z3320⟩,⟨⟨Z863,Z4117,Z863,Z863⟩,Z1629,(R (R Z2589 u113 113) u122 122),Z3572⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3830,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),(R u70 Z1951 70),Z2797⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,(R u27 Z1327 27),(R u44 Z2238 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4028,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,(R u63 Z2398 63),Z3378⟩,⟨⟨(R u27 Z916 27),Z4144,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1673 65),(R (R Z2644 u113 113) u123 123),Z3616⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u71 Z2000 71),(R u63 Z2820 63)⟩,⟨⟨(R u44 Z543 44),Z3967,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1387,Z2289,(R u125 Z3186 125)⟩,⟨⟨Z742,(R Z4078 u100 100),Z742,Z742⟩,Z1534,(R u44 Z2448 44),Z3427⟩,⟨⟨(R u84 Z998 84),Z4165,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1742 u100 100),Z2704,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3701,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u84 Z1003 84),Z1747,Z2719⟩,⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,Z2017,Z2833⟩,⟨⟨Z564,Z3972,Z564,Z564⟩,(R u84 Z1412 84),(R Z2301 u61 61),Z3198⟩,⟨⟨Z755,Z4084,Z755,Z755⟩,(R u63 (R u27 Z1541 27) 63),Z2476,Z3469⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3757,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),Z1863,Z2760⟩,⟨⟨(R u1 Z379 1),Z3908,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R u57 Z2083 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z622,Z3994,Z622,Z622⟩,(R Z1450 u61 61),Z2345,Z3308⟩,⟨⟨(R u1 Z800 1),(R Z4104 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1601,Z2541,Z3524⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3805,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u70 Z1093 70),(R u6 Z1924 6),Z2784⟩,⟨⟨Z443,Z3928,Z443,Z443⟩,(R Z1293 u58 58),(R (R Z2169 u108 108) u122 122),Z2911⟩,⟨⟨(R u70 Z668 70),Z4012,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,Z2372,Z3331⟩,⟨⟨(R u84 Z875 84),Z4132,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1638,Z2607,Z3582⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3841,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R u7 Z1971 7),Z2804⟩,⟨⟨(R Z496 u43 43),Z3952,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R u27 Z1345 27) u59 59),(R u44 Z2243 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 Z717 71),(R Z4051 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1520,(R u107 Z2415 107),Z3386⟩,⟨⟨Z937,Z4150,Z937,Z937⟩,Z1699,Z2678,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R Z1768 u43 43),(R Z2725 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3882,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1191,Z2033,Z2839⟩,⟨⟨(R Z578 u108 108),Z3976,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u84 Z1416 84),Z2329,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z768,Z4088,Z768,Z768⟩,(R u63 Z1549 63),Z2485,Z3481⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3763,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1060 6),(R Z1875 u5 5),Z2765⟩,⟨⟨Z391,Z3914,Z391,Z391⟩,(R u57 Z1234 57),(R u44 Z2119 44),Z2894⟩,⟨⟨(R u6 Z635 6),Z4000,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),Z2356,(R Z3312 u127 127)⟩,⟨⟨(R u1 Z811 1),(R Z4108 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1613 u64 64),(R (R Z2563 u52 52) u58 58),Z3550⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3823,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),(R u70 Z1940 70),Z2788⟩,⟨⟨Z454,Z3932,Z454,Z454⟩,Z1312,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z677 70),(R Z4020 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2380,Z3341⟩,⟨⟨(R u84 Z882 84),Z4136,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1647 1),(R (R Z2619 u52 52) u59 59),Z3595⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3860,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1142 71),(R u7 Z1978 7),(R u63 Z2808 63)⟩,⟨⟨(R Z521 u91 91),Z3957,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1375,Z2277,Z3158⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1526,Z2435,Z3412⟩,⟨⟨(R u84 Z984 84),Z4155,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1710,(R u84 Z2686 84),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1031,(R Z1795 u100 100),(R Z2749 u113 113)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u84 Z1200 84),Z2051,(R Z2857 u127 127)⟩,⟨⟨Z596,Z3984,Z596,Z596⟩,Z1420,Z2333,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z781,Z4094,Z781,Z781⟩,Z1562,(R u57 Z2493 57),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1069 6),Z1905,Z2770⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3918,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1275,(R u44 Z2128 44),Z2899⟩,⟨⟨(R u6 Z644 6),Z4004,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1483,Z2360,Z3317⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4114,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1618,Z2583,Z3566⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3827,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u70 Z1947 70),Z2793⟩,⟨⟨Z463,Z3936,Z463,Z463⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2235 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z4025,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1509,(R u63 Z2390 63),Z3373⟩,⟨⟨Z896,Z4141,Z896,Z896⟩,(R u1 Z1658 1),(R (R Z2641 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3864,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),(R u71 Z1994 71),(R u63 Z2814 63)⟩,⟨⟨(R u44 Z534 44),Z3963,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u27 Z1381 27),Z2283,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4060,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1531,(R u44 Z2440 44),Z3418⟩,⟨⟨(R u84 Z993 84),Z4160,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1727,Z2700,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,(R u44 Z1810 44),Z2756⟩,⟨⟨(R u1 Z370 1),Z3902,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1213,(R u57 Z2070 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z607,Z3990,Z607,Z607⟩,Z1430,Z2337,Z3304⟩,⟨⟨Z789,Z4098,Z789,Z789⟩,(R (R Z1585 u91 91) u127 127),(R u57 Z2502 57),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1076 6),(R u6 Z1918 6),Z2779⟩,⟨⟨Z433,Z3924,Z433,Z433⟩,Z1283,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2907⟩,⟨⟨(R u6 Z651 6),Z4008,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2367,Z3321⟩,⟨⟨(R Z866 u20 20),Z4118,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1634,(R (R Z2591 u113 113) u122 122),Z3574⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3833,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1120 7),Z1958,Z2800⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,(R u27 Z1328 27),(R u44 Z2239 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u7 Z701 7),Z4029,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,(R Z2404 u43 43),Z3380⟩,⟨⟨(R Z921 u20 20),Z4145,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u65 Z1679 65),(R (R Z2646 u113 113) u123 123),Z3619⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u71 Z2002 71),(R u63 Z2821 63)⟩,⟨⟨Z554,Z3968,Z554,Z554⟩,Z1388,Z2294,(R u125 Z3187 125)⟩,⟨⟨Z745,Z4079,Z745,Z745⟩,(R u27 Z1535 27),(R Z2459 u64 64),Z3441⟩,⟨(R u84 Z999 84),(R Z1743 u100 100),Z2706,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
