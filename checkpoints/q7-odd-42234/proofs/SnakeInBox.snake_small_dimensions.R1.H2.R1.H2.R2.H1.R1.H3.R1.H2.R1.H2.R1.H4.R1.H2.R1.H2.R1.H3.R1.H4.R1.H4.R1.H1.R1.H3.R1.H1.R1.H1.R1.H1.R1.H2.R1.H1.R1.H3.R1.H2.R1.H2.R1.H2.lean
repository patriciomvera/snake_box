import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2457881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13429788191944845590572) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 122609976533143)) (node (node (lf 385055) (lf 679987) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (lf 15235326147) (lf 105181121531399715726983196)) (node (node (lf 6641530511650192507012) (lf 3162391) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 138553498501216) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063694914) (lf 53332622934096)) (node (node (lf 1946378261) (lf 3195229) (lf 1946378261) (lf 1946378261)) (lf 104465954128022) (lf 1712335) (lf 56631493189671))) (node (node (node (lf 1597603) (lf 16980484269) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 15435874311) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 123709622493337)) (node (node (lf 270353) (lf 68726725247036) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 139103053717709)) (node (node (lf 14429642899) (lf 3162407) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (lf 6241755211) (lf 1013431976714698912)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 1515673) (lf 102157552558725185994768402) (lf 1071983720075411622))) (node (node (node (lf 1122439) (lf 16040943791) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 12482723857) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325167) (lf 414381199000682522)) (node (node (lf 5570256915) (lf 17114710206) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 128655343566906) (lf 4094042157) (lf 4094042157)) (lf 15503777987) (lf 69825364451415)) (node (node (lf 119309428007063) (lf 3227961) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 14832738501) (lf 15369789635)) (node (node (lf 12819112095) (lf 11274616837) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 50583239802948) (lf 1908905))) (node (node (node (lf 9887797121271134814212) (lf 16040960177) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11745419427) (lf 16643981329) (lf 11745419427) (lf 11745419427)) (lf 104465954111648) (lf 53332555817037)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 15638143173) (lf 140202833862815)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 14966989007) (lf 486444291670442020)) (node (node (lf 123705863954585) (lf 15435874309) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 972894631594852500) (lf 131407411962059)))) (node (node (node (node (lf 286739) (lf 16980484331) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 12482723847) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 999917878962077846)) (node (node (lf 1302673) (lf 1728691) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235375299) (lf 139103322218715)) (node (node (lf 1237015) (lf 3195163) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 136354743648356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 53332622835744)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 15101206733) (lf 56631426072614))) (node (node (node (lf 172037) (lf 1957999) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 16643981319) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 16711950553)) (node (node (lf 1319057) (lf 16980345020) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 15369609413) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 3162411) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 7315529805) (lf 6913040483)) (node (node (lf 1302559) (lf 3187075) (lf 1302559) (lf 1302559)) (lf 12416622761) (lf 14295916691) (lf 16712016103))) (node (node (node (lf 1122313) (lf 17114718415) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 14362001425) (lf 56627600613411) (lf 56627600613411)) (lf 12819341473) (lf 122610379350171)) (node (node (lf 12013707411) (lf 3162371) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 117661971955796) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 69825364418639)) (node (node (lf 119309428072601) (lf 3309885) (lf 119309428072601) (lf 119309428072601)) (lf 33538661834773) (lf 1695823) (lf 15504007331)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 279256166205571098) (lf 50583239688212) (lf 61030211084363))) (node (node (node (lf 1286277) (lf 15906709713) (lf 1286277) (lf 1286277)) (node (lf 8486285992611741450374) (lf 17046683665) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 139652339056726) (lf 3154468903) (lf 3154468903)) (lf 1044949476048404616) (lf 140202699612367)) (node (node (lf 120407194837147) (lf 3162443) (lf 120407194837147) (lf 120407194837147)) (lf 6936804533563976614036) (lf 16040714443) (lf 128108474425509)) (node (node (lf 15100813465) (lf 16643981317) (lf 15100813465) (lf 15100813465)) (lf 33539064504365) (lf 52232641470535) (lf 1071986469458690218)))) (node (node (node (node (lf 1204357) (lf 130307900350669) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 14362001415) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091061) (lf 136903762043093)) (node (node (lf 1433735) (lf 16712007864) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 123156577386536) (lf 58827831877675) (lf 58827831877675)) (lf 55531042021443) (lf 121510733455517)) (node (node (lf 10256777031044682629126) (lf 3211553) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (lf 129206509461699) (lf 123710025212065)) (node (node (lf 6241624093) (lf 3309923) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 6107603027) (lf 128108608643271))) (node (node (node (lf 1220741) (lf 69826438324271) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 17046683655) (lf 125905692565667) (lf 125905692565667)) (lf 2089151) (lf 1794139)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 138550545711156) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 53332690034767)) (node (node (lf 2066179465188917542920) (lf 3309867) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 12550840499) (lf 3984911095072614334532) (lf 7181492323)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 12416524441) (lf 14698569923) (lf 15638257833))) (node (node (node (lf 6198790635083801870468) (lf 131407411994799) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10847144907794660253702) (lf 15033171985) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 12685090993) (lf 122610245001371)) (node (node (lf 14161240211) (lf 3227907) (lf 14161240211) (lf 14161240211)) (node (lf 15906218155) (lf 126458065109076) (lf 15906218155) (lf 15906218155)) (lf 8486466157489704943750) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3350935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 7449747535) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 14362001413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 121510330785941) (lf 61030076801099))) (node (node (node (lf 1679517) (lf 130857723298000) (lf 1679517) (lf 1679517)) (node (lf 216195324652584968) (lf 102264782405656) (lf 216195324652584968) (lf 216195324652584968)) (lf 5570617411) (lf 53332555767885)) (node (node (lf 117108257235091) (lf 3244303) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 9371954918371161194702)) (node (node (lf 102815008776339) (lf 3293515) (lf 102815008776339) (lf 102815008776339)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 130307497435301)) (node (node (lf 3422855203) (lf 17046683653) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 47834259308566) (lf 1941613)))) (node (node (node (node (lf 1335431) (lf 16980484325) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 15033171975) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 16711885015)) (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11953940565910645915652) (lf 139103322218709)) (node (node (lf 118208171548823) (lf 3178789) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879686313) (lf 138554169589866) (lf 11879686313) (lf 11879686313)) (lf 1053955576194228418) (lf 123709890896033)) (node (node (lf 14832345243) (lf 3309933) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 5839151171) (lf 1071984270166999238))) (node (node (node (lf 73735) (lf 13503584176538449985582) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 52232909905947)) (node (node (lf 1812127763) (lf 8523595838) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 12027664488512300269574) (lf 53332690001951)) (node (node (lf 252219172996677640) (lf 3195187) (lf 252219172996677640) (lf 252219172996677640)) (lf 1466531) (lf 15906480331) (lf 7181459491)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 51132995625029) (lf 16712016101))) (node (node (node (lf 237573) (lf 140203773452463) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 15435874321) (lf 127004935774371) (lf 127004935774371)) (lf 855787295642878112) (lf 990912328639266970)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 14027382921) (lf 123710025162959)) (node (node (lf 50031738724379) (lf 3260741) (lf 50031738724379) (lf 50031738724379)) (lf 270245118056103956) (lf 6375989319) (lf 59930162274341)) (node (node (lf 10625473221738958618640) (lf 15033171973) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276715) (lf 121510330671253) (lf 486447590205374506))) (node (node (node (lf 385041) (lf 130857454665904) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (lf 3615931174303144902723) (lf 68725987057693)) (node (node (lf 99516339658901) (lf 3178773) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 125359358771296) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 9371954918370892693662)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819259543) (lf 1513262256791076880) (lf 1062975421309026468)) (node (node (lf 6644097059) (lf 1105937) (lf 6644097059) (lf 6644097059)) (lf 11658900734477227884572) (lf 122610110881991) (lf 68726792478797))))) (node (node (node (node (node (lf 155655) (lf 13429720636300764741676) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 11275395112) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 999917878962176198)) (node (node (lf 647199) (lf 6577340466) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 138548666662936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 105181121531399715726917660)) (node (node (lf 7822122132367603810436) (lf 3211543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 139653010145376) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 436900847076114464)) (node (node (lf 4093878299) (lf 3277149) (lf 4093878299) (lf 4093878299)) (lf 101167016493206) (lf 15101206735) (lf 61029808136231))) (node (node (node (lf 873787397950718084) (lf 139104127590605) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 15436144742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1432179320012783646) (lf 16711885013)) (node (node (lf 401425) (lf 139104127525053) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 139103053717661)) (node (node (lf 14429708439) (lf 3211559) (lf 14429708439) (lf 14429708439)) (lf 3959857203) (lf 7315497035) (lf 1013431976446263456)) (node (node (lf 14832345237) (lf 3309935) (lf 14832345237) (lf 14832345237)) (lf 2039993) (lf 14430150867) (lf 15638257893))) (node (node (node (lf 1237127) (lf 17114718439) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 12483436602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325151) (lf 423388398255423514)) (node (node (lf 3025491222364862709779) (lf 17114579134) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 14430101703) (lf 52232909938719)) (node (node (lf 101715631349909) (lf 3277113) (lf 101715631349909) (lf 101715631349909)) (lf 31339638579237) (lf 15906480325) (lf 15369789603)) (node (node (lf 14966595743) (lf 11275378728) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 50583239802900) (lf 16712016041))) (node (node (node (lf 1286289) (lf 16040927441) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 16644186232) (lf 127005338427555) (lf 127005338427555)) (lf 103366442483872) (lf 68725987057755)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 128657222615126) (lf 3288719399) (lf 3288719399)) (lf 15638143185) (lf 122610245099727)) (node (node (lf 10404369013426501156891) (lf 3227975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447589) (lf 16040730831) (lf 59380406452260)) (node (node (lf 15100813471) (lf 15436128358) (lf 15100813471) (lf 15100813471)) (lf 846779546229620890) (lf 990909030104334484) (lf 131407411765419)))) (node (node (node (node (lf 548883) (lf 15906726093) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 12483354682) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 999917328870719638)) (node (node (lf 1433745) (lf 15168323762) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8338874188302428700867) (lf 123709890977949)) (node (node (lf 47830433718291) (lf 3244315) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 53332488618016)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 1843409) (lf 60480052314150))) (node (node (node (lf 303109) (lf 69826438324327) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 16644104312) (lf 99517145063587) (lf 99517145063587)) (lf 17114325179) (lf 15101272217)) (node (node (lf 1450129) (lf 139104060407996) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 15369674949) (lf 9298167940976408625308)) (node (node (lf 13745439023113) (lf 3195179) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 6241755205) (lf 7181475939)) (node (node (lf 2214846487) (lf 3219847) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 14698602707) (lf 1908967))) (node (node (node (lf 9739988966106397196292) (lf 17114718383) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003282983) (lf 14362484822) (lf 56628003282983) (lf 56628003282983)) (lf 12819308721) (lf 121510733439131)) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 3162431) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 5436465227) (lf 15772442819)) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (lf 270248416591036442) (lf 119311307530437) (lf 61030211084331))) (node (node (node (lf 1417349) (lf 15906709681) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 17046839422) (lf 1384489) (lf 1384489)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 83418980840616371454885892) (lf 3326221) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 123159932829786) (lf 4228243499) (lf 4228243499)) (lf 1044953874094915720) (lf 140202699612319)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 14966972615) (lf 130307497681093)) (node (node (lf 8264866511433774596240) (lf 16644087928) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 52232641372183) (lf 1071986469458493610)))) (node (node (node (node (lf 1335429) (lf 130307900350637) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 16980091053) (lf 119311441764505)) (node (node (lf 1695879) (lf 16711876792) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 125355600674856) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 10268893331) (lf 3244321) (lf 10268893331) (lf 10268893331)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 123710025179297)) (node (node (lf 10805813403) (lf 3178861) (lf 10805813403) (lf 10805813403)) (lf 1405154423310975000) (lf 5704933443) (lf 128108608413863))) (node (node (node (lf 1351813) (lf 69826438291535) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (lf 17114325167) (lf 52233044189259)) (node (node (lf 1812111379) (lf 69826438225983) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 139650057355316) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151012419) (lf 69825498701915)) (node (node (lf 252219172996694036) (lf 3178801) (lf 252219172996694036) (lf 252219172996694036)) (lf 12148170915) (lf 14027432139) (lf 6913024067)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 16711622825) (lf 14698569875) (lf 16712016101))) (node (node (node (lf 237585) (lf 140203773485263) (lf 237585) (lf 237585)) (node (lf 10847144907794593103878) (lf 15033573472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12685090977) (lf 999920078253867210)) (node (node (lf 7748434236364146507923) (lf 3260675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 14027382981) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3178821) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524986916) (lf 5302214727) (lf 59930162520133)) (node (node (lf 1318945) (lf 14362386518) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 117112149942421) (lf 495455339820105802))) (node (node (node (lf 1679533) (lf 130857723297968) (lf 1679533) (lf 1679533)) (node (lf 252224121671548936) (lf 116558433779736) (lf 252224121671548936) (lf 252224121671548936)) (lf 6644359235) (lf 68725987057749)) (node (node (lf 99516339626131) (lf 3260687) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (lf 58829040083011) (lf 8265145767599913156766)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163456660) (lf 1712209) (lf 1062977070778040516)) (node (node (lf 6644080675) (lf 17046741118) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 51682885550102) (lf 68726792478821)))) (node (node (node (node (lf 1597575) (lf 15906676941) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 15033491552) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 14564384921)) (node (node (lf 927837191354318982) (lf 8389492828) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 138549740404776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13758931139) (lf 123709890928797)) (node (node (lf 14429659287) (lf 3195173) (lf 14429659287) (lf 14429659287)) (node (lf 11879686313) (lf 139653681234026) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 1013431976714764496)) (node (node (lf 10805813397) (lf 3342701) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 5839151123) (lf 1071984270166999206))) (node (node (node (lf 188423) (lf 16040943847) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 11275477032) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 423388948615282762)) (node (node (lf 3422740499) (lf 69826371108926) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 123157785346106) (lf 4094009387) (lf 4094009387)) (lf 12027736546106338197510) (lf 69825498701903)) (node (node (lf 88520954929301) (lf 3309875) (lf 88520954929301) (lf 88520954929301)) (lf 1466515) (lf 14027432133) (lf 106993846205060452603936802)) (node (node (lf 6375858207) (lf 1187973) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 51132995624981) (lf 15638241449))) (node (node (node (lf 368669) (lf 9372022478413690945710) (lf 368669) (lf 368669)) (node (lf 11745435815) (lf 15436226662) (lf 11745435815) (lf 11745435815)) (lf 104466222612656) (lf 999919527894007962)) (node (node (lf 46731190509587) (lf 3178761) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 119861129461846) (lf 15906218149) (lf 15906218149)) (lf 15638143175) (lf 140202833862871)) (node (node (lf 50031738740763) (lf 3293509) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524872212) (lf 7449731143) (lf 59380406698052)) (node (node (lf 10625756950164884652048) (lf 15033475168) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911211163) (lf 990910679573217476) (lf 495454789460115498))) (node (node (node (lf 647185) (lf 129757943038128) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 125354526933016) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 117108525703317) (lf 3195157) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 126458870415456) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 9371950412022486253726)) (node (node (lf 981871590655615122) (lf 3195219) (lf 981871590655615122) (lf 981871590655615122)) (lf 12013854871) (lf 14027448525) (lf 1062977070777794724)) (node (node (lf 6644129827) (lf 1187975) (lf 6644129827) (lf 6644129827)) (lf 12685107381) (lf 122610110881943) (lf 68726792478765))))) (node (node (node (node (node (lf 286727) (lf 13429788191944845393964) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 12080021511) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 999917878962176150)) (node (node (lf 647215) (lf 1859795) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161600707) (lf 123709890978005)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 53332622934048)) (node (node (lf 6241361947) (lf 3293533) (lf 6241361947) (lf 6241361947)) (lf 104465954029718) (lf 15101206733) (lf 60480052543558))) (node (node (node (lf 1089541) (lf 139104127590573) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 15704342535) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564859) (lf 14564368537)) (node (node (lf 663569) (lf 16980476124) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 8265136760400524181660)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 5436448837) (lf 1013430876934635680)) (node (node (lf 14832607389) (lf 3342703) (lf 14832607389) (lf 14832607389)) (lf 12416524441) (lf 14698586323) (lf 15638257893))) (node (node (node (lf 1368199) (lf 16040911055) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 14227767313) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341497) (lf 122610379350227)) (node (node (lf 10134659219) (lf 140203706269886) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 15503843527) (lf 69825364451407)) (node (node (lf 119307817394325) (lf 3178813) (lf 119307817394325) (lf 119307817394325)) (lf 31339638579221) (lf 15906611405) (lf 15772475619)) (node (node (lf 10671579287) (lf 12080021509) (lf 10671579287) (lf 10671579287)) (lf 279256166205636650) (lf 46734747664404) (lf 1925227))) (node (node (node (lf 1417361) (lf 16040927409) (lf 1417361) (lf 1417361)) (node (lf 15503515811) (lf 16912449553) (lf 15503515811) (lf 15503515811)) (lf 1597507) (lf 53332555816989)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 136353804124246) (lf 4228259887) (lf 4228259887)) (lf 1044953874766020804) (lf 140202699612375)) (node (node (lf 87421711769747) (lf 3260743) (lf 87421711769747) (lf 87421711769747)) (lf 103916265447573) (lf 13893198023) (lf 130307766132963)) (node (node (lf 10805813401) (lf 15704342533) (lf 10805813401) (lf 10805813401)) (lf 855786745484361882) (lf 990910679573102740) (lf 129207851638955)))) (node (node (node (node (lf 548899) (lf 15906726061) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 14227767303) (lf 12013887651) (lf 12013887651)) (lf 12685058221) (lf 123709622509781)) (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 121510733455565)) (node (node (lf 47830836387863) (lf 3277083) (lf 47830836387863) (lf 47830836387863)) (node (lf 1369121227842879504) (lf 139653278580836) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129207314784459) (lf 123710025212121)) (node (node (lf 4093878293) (lf 3195235) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 1728595) (lf 495452590436827174))) (node (node (node (lf 565253) (lf 61030076833839) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 16912449543) (lf 125905424130211) (lf 125905424130211)) (lf 1564847) (lf 16711884953)) (node (node (lf 1712273) (lf 139104060407996) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 1826911)) (node (node (lf 31337759301653) (lf 3244331) (lf 31337759301653) (lf 31337759301653)) (lf 11289668610479358230546) (lf 7315497029) (lf 6778806339)) (node (node (lf 4228128799) (lf 57349) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 14430134467) (lf 15638257833))) (node (node (node (lf 9740061023700435124228) (lf 140203773485287) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003266595) (lf 14630469649) (lf 56628003266595) (lf 56628003266595)) (lf 12819308705) (lf 121510733373595)) (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 123159530176596) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 3277119) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286629) (lf 5436465223) (lf 15772442787)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 279255615845777434) (lf 119311307530389) (lf 59930565173323))) (node (node (node (lf 1679493) (lf 15906513073) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 92369177608216) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 125358956118106) (lf 7449468971) (lf 7449468971)) (lf 1044953874766020744) (lf 140202699579599)) (node (node (lf 120407060603027) (lf 3244363) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571348) (lf 16040714439) (lf 130307766132901)) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 51682885648454) (lf 1062978719843958954)))) (node (node (node (node (lf 1597573) (lf 139104127639757) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 16980091037) (lf 15101272279)) (node (node (lf 1433759) (lf 136904768684216) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 126455112319016) (lf 58827831861283) (lf 58827831861283)) (lf 11953868503918561476612) (lf 139103053766813)) (node (node (lf 118207768879251) (lf 3277089) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702697) (lf 139653412798566) (lf 11879702697) (lf 11879702697)) (lf 129207314768067) (lf 123710025113761)) (node (node (lf 10537361557) (lf 3195245) (lf 10537361557) (lf 10537361557)) (lf 1405189058262794264) (lf 5704933395) (lf 131407143526599))) (node (node (node (lf 1613957) (lf 69826438291503) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 17114325151) (lf 52233044189211)) (node (node (lf 3422724115) (lf 8523726942) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 116560715481146) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 53332690034719)) (node (node (lf 252215324504653832) (lf 3211569) (lf 252215324504653832) (lf 252215324504653832)) (lf 12148170899) (lf 13758980293) (lf 6913024035)) (node (node (lf 6375596059) (lf 139269) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 8043744303020015894674) (lf 1908965))) (node (node (node (lf 368657) (lf 140203773485231) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 15301640209) (lf 96218610196643) (lf 96218610196643)) (lf 12685025441) (lf 999920078253867162)) (node (node (lf 1220629) (lf 3293443) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 15637995717) (lf 140202833862875)) (node (node (lf 7969822190145161560200) (lf 3195205) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270246767524986900) (lf 6375989323) (lf 59930162520101)) (node (node (lf 53328528793625) (lf 14630469637) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648923) (lf 121510599237829) (lf 495455339820105770))) (node (node (node (lf 918828892453732484) (lf 1071986469257216176) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163589128) (lf 117657945423896) (lf 252227970163589128) (lf 252227970163589128)) (lf 5570650179) (lf 53332555767837)) (node (node (lf 117108525670547) (lf 3293455) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 138553095848026) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 9371954918371161194654)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (lf 12819308723) (lf 53331750412365) (lf 1062977070778040484)) (node (node (lf 2886000675) (lf 139271) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 423386199232135190) (lf 59930565189709)))) (node (node (node (node (lf 1335443) (lf 15906676909) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 136903762043033)) (node (node (lf 1187857) (lf 8389492796) (lf 1187857) (lf 1187857)) (node (lf 96218878664867) (lf 139649252048936) (lf 96218878664867) (lf 96218878664867)) (lf 14295802051) (lf 139103322218701)) (node (node (lf 10671546515) (lf 3227941) (lf 10671546515) (lf 10671546515)) (node (lf 1450157) (lf 138555109113976) (lf 1450157) (lf 1450157)) (lf 5436448843) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3162479) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 6107586627) (lf 1044962122311188646))) (node (node (node (lf 319495) (lf 17114718443) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 12080021521) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 423388948615282714)) (node (node (lf 5570224147) (lf 140203773386943) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 13893165251) (lf 69825498701855)) (node (node (lf 101715094462613) (lf 3178809) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 14832771277) (lf 15504023779)) (node (node (lf 10805829787) (lf 10200743941) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 46734814781461) (lf 2040041))) (node (node (node (lf 630813) (lf 16040960233) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 15704342545) (lf 127005338443943) (lf 127005338443943)) (lf 104466222612640) (lf 1810525)) (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 123159664394326) (lf 15906349229) (lf 15906349229)) (lf 14564335813) (lf 123710025162911)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447603) (lf 7449862223) (lf 59380406698020)) (node (node (lf 10805829789) (lf 15301640197) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 8117540287063797563540) (lf 130307900334283))) (node (node (node (lf 253959) (lf 811091) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 126454038577176) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 117110136316053) (lf 3227925) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 128657893703776) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 1843297)) (node (node (lf 1286173) (lf 3277139) (lf 1286173) (lf 1286173)) (lf 12819161239) (lf 14027448525) (lf 1892455)) (node (node (lf 3615787041520735256611) (lf 10200743943) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107373) (lf 122609976631447) (lf 68726792429645))))) (node (node (node (node (node (lf 548871) (lf 15906726117) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 972895731106496662)) (node (node (lf 9961593105864873607174) (lf 1859763) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 123709890977997)) (node (node (lf 7822230220957885309060) (lf 3162395) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 436900847076114464)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (lf 104465551376534) (lf 1712333) (lf 60480052543526))) (node (node (node (lf 73733) (lf 9298226494919463764140) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 15704580202) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819325103) (lf 136903762026649)) (node (node (lf 1187977) (lf 16980476092) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (lf 14295867589) (lf 9298167940976811278492)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 6241787981) (lf 1859683)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622809) (lf 14295916739) (lf 128108608659625))) (node (node (node (lf 1630343) (lf 16040911023) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 14228267092) (lf 1368103) (lf 1368103)) (lf 12819341489) (lf 122610379350219)) (node (node (lf 10403094675) (lf 140203706269886) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 15503909063) (lf 69825364451359)) (node (node (lf 119309428007061) (lf 3277117) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 8707854109071898132676) (lf 15504007363)) (node (node (lf 12819095707) (lf 12080685108) (lf 12819095707) (lf 12819095707)) (lf 279256166205636634) (lf 414377900465750036) (lf 61030211084387))) (node (node (node (lf 1679505) (lf 16040730801) (lf 1679505) (lf 1679505)) (node (lf 15503581351) (lf 16912621692) (lf 15503581351) (lf 15503581351)) (lf 4765294659) (lf 51133398294605)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 138552827412566) (lf 7449485359) (lf 7449485359)) (lf 972891882010476680) (lf 122610245099679)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 14966972619) (lf 128108474425541)) (node (node (lf 15100813469) (lf 15704563818) (lf 15100813469) (lf 15100813469)) (lf 1548349) (lf 1761367) (lf 1071986469458690250)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127639781) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 14228185172) (lf 15235113123) (lf 15235113123)) (lf 12685058205) (lf 14564384981)) (node (node (lf 1302663) (lf 16712007896) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 10256524826167014998022) (lf 3178785) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 128658296356966) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 123710025212113)) (node (node (lf 6241361941) (lf 3228003) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 5839167571) (lf 131407277777123))) (node (node (node (lf 1122437) (lf 69826438324303) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 16912539772) (lf 99517413499043) (lf 99517413499043)) (lf 1564831) (lf 9150593986187843240088)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 136351522422836) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172895966150788) (lf 53332690034775)) (node (node (lf 18143619751945) (lf 3260715) (lf 18143619751945) (lf 18143619751945)) (lf 1482931) (lf 7315628109) (lf 6778806307)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 14430134419) (lf 16712016103))) (node (node (node (lf 11342651529) (lf 131407411994831) (lf 11342651529) (lf 11342651529)) (node (lf 10846892702916925472774) (lf 14630920282) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12819243169) (lf 122610245066907)) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 125358553464916) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 105785658228184424664121374)) (node (node (lf 7969822190145161576596) (lf 3309887) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538930286613) (lf 6376005711) (lf 8634112179769926238370)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 121510330785989) (lf 59930565173291))) (node (node (node (lf 1417373) (lf 15638077617) (lf 1417373) (lf 1417373)) (node (lf 252227970163589156) (lf 98966247473176) (lf 252227970163589156) (lf 252227970163589156)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 126458467762266) (lf 4228243495) (lf 4228243495)) (lf 1044953874766004360) (lf 140202699579551)) (node (node (lf 120409073885339) (lf 3260747) (lf 120409073885339) (lf 120409073885339)) (lf 828761849185206420) (lf 16040845519) (lf 128108474179749)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 51682885648406) (lf 1071985919098699946)))) (node (node (node (node (lf 1204359) (lf 139104127639725) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 14630838362) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 123709622509721)) (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 128654135607336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953940561512599404548) (lf 123709890928845)) (node (node (lf 10671562903) (lf 3326241) (lf 10671562903) (lf 10671562903)) (node (lf 1450159) (lf 136355146301546) (lf 1450159) (lf 1450159)) (lf 981897982156300482) (lf 123709890961569)) (node (node (lf 12684861595) (lf 3244397) (lf 12684861595) (lf 12684861595)) (lf 1515701) (lf 6107619411) (lf 131407143297191))) (node (node (node (lf 1105927) (lf 13503516619794991923246) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 51133398278171)) (node (node (lf 5570207763) (lf 8523726910) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 69825498701911)) (node (node (lf 252219172996694024) (lf 3309873) (lf 252219172996694024) (lf 252219172996694024)) (lf 1532083) (lf 14832738507) (lf 7181459523)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 34638710399027) (lf 1744981) (lf 15638241449))) (node (node (node (lf 630801) (lf 140203773452495) (lf 630801) (lf 630801)) (node (lf 11342766243) (lf 15302008932) (lf 11342766243) (lf 11342766243)) (lf 12416589985) (lf 999920078253801626)) (node (node (lf 29138736029715) (lf 3326211) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 14564335815) (lf 123710025195679)) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (lf 252230719546621972) (lf 7449731147) (lf 55531981545509)) (node (node (lf 53328528777241) (lf 14630821978) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 121510599237781) (lf 495455339819909162))) (node (node (node (lf 253969) (lf 130857723101360) (lf 253969) (lf 253969)) (node (lf 252227970163572744) (lf 119856968712216) (lf 252227970163572744) (lf 252227970163572744)) (lf 6644392003) (lf 68725987057741)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 9371954918371161129118)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (lf 12416508055) (lf 1513254010252525584) (lf 1044961022799544484)) (node (node (lf 3422871587) (lf 1187847) (lf 3422871587) (lf 3422871587)) (lf 11658617006051033448476) (lf 119311441748119) (lf 59930565189677)))) (node (node (node (node (lf 1597587) (lf 16980484301) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 15301927012) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 15101272277)) (node (node (lf 139273) (lf 8389361724) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 15369543875) (lf 139103322218653)) (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450153) (lf 139654620758136) (lf 1450153) (lf 1450153)) (lf 5167996997) (lf 1013431976714764448)) (node (node (lf 14832378013) (lf 3211631) (lf 14832378013) (lf 14832378013)) (lf 1515689) (lf 6107586579) (lf 1071984270166769830))) (node (node (node (lf 581639) (lf 16040943823) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 423388948615217178)) (node (node (lf 3422773267) (lf 17114710238) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 14430036163) (lf 52232909938767)) (node (node (lf 119307817394327) (lf 3211577) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 15906513101) (lf 15772459235)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 51132995510293) (lf 16712016041))) (node (node (node (lf 630829) (lf 16040960209) (lf 630829) (lf 630829)) (node (lf 15503532199) (lf 15704662122) (lf 15503532199) (lf 15503532199)) (lf 104466222547104) (lf 53332555817045)) (node (node (lf 29139004497941) (lf 3227913) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638077637) (lf 140202833862863)) (node (node (lf 10404224882845128286226) (lf 3162439) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 14027448519) (lf 55531914428452)) (node (node (lf 10805829785) (lf 15301910628) (lf 10805829785) (lf 10805829785)) (lf 855787295844221082) (lf 990910679573217428) (lf 130307900334251))) (node (node (node (lf 647175) (lf 811059) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 128653061865496) (lf 128105521160359) (lf 128105521160359)) (lf 14161584323) (lf 105180088500219139439820828)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (lf 12175328519692063703115) (lf 53332690051105)) (node (node (lf 2214830107) (lf 3178845) (lf 2214830107) (lf 2214830107)) (lf 104465954128038) (lf 15101206735) (lf 61029808365639)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 118211661586583) (lf 68726792429613))))))
set_option maxRecDepth 524288 in
private def p2457881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7a658cb790a2d320e2678c82995f16b426687990c16211c4228123013532b630c862915b932ae2a084ae994b211c43c4ca19942208c4128ca499531cf43bb4ca79942208440f8ca596ae01d4651c4151151328645288a708262d5a64fc5ab0cb6194c30580cd0d2a05e226bc60509ae182a64ec1bf0396117a5abc69516ad326e21888c299330ec40f48152992f18ac3914c9588220db2649c4c50f312fe63098bf899231b6438d4c8f8f561e6a61cc19f0a8a30e2646c31f08b5322e2c584ec9913095c1c14c87865e0dba642c6d909861822641c8450f3132063f8877298db12ac2f24c3f93ca1fcc4ee4bfd85b201d21d3c3a711252ee663689e080b304245fe89e900b20e441c789c1138a2fc461f8bb898db2f644ee4c3f97ba2fc412f841d18d92536043842311e626844a64c1f84722fae3db877480b330fc086810900b227c42188bf1138a00ac014802706ae0d6c09c832107ce074c1c08387073e091c4e0826d17cb0c2c22f4059805600a4013813900b22fac4e2405980b226d40158027135a0cbc5f88397083a0e0c45c88b71852091c36481db121e232c4768be5010e2784173825f183d31fe4108417114d31f639f888a98f7202434488aa987f04245fe89e9187e0e3c015802917d72f1c1ab89c906423074212839f070e27041238bea987f2ff44f48109138a2fc421889f1065e0e5c1c1841d187e0e444e0825f18db278445b8bd9105627744f282390f6e1cfc4038774987f04244e289d117e210c44f8841d00b226d40148027000226b445c8139037231b408881db120226a44874bed8a9e30fa5f2c32f17ca10741c38381048e0e645f64c79875230025f3c3a917cd30260168029181131de19883fb06d531d61d4831f08b131b601680290d5a1bfc35985c913aa27342d5860f0c0923de4c588d9810e236447b4bfd97fa31b2639c41d185131c61f683c698db042463689c507463074637cbc7139131b608483a3004e00ac5d08247187609cc4e04c6b8b2e1abc31e4c69910e1fa261ec5ab1879319e44085c498cb20cc45a4c638d5a22e2630c4071159317e40d807498bb10444544c5b89561dca62cc81f10f5315e40d887a98ab10941ef4c4f83ce311640f8c38985710c45f84bfd8712049c5fe89c507163112609c7290f092ff6084832f1742304c5fe842d11221f0c6278c2a98a71ca43c44c5198362732627c9af004a1df4134801d03fe0dac1b7840f0c46040a60ec4251839313612f879a98970cdc21d83de9893131c3cc4c478606026a622cc3b1381310e01480270271310635d8709187f154445a4c3d8da2181261dc7bf112130e641080748f1b20ac3c64c37894e176a483c9a9120d30d645c855d116d30ce36d88c298630cc41ef4c2f810e05844778c2d93562422615c7a913c130a635b88b8984f22d41798422984b107445c4c238bda156c45a4c21873e300260fc26d1381307619b8380983700b40148c1498331b7c5b84c17895a01d260ac58f0b89304e197839d0701304637185130cb5303e200833707bd303625085da9817209403a4c098ce61722603c3b31121301642188c098071a844524c01863e11825ffc61111252ff61ce889297f70c8c1ab4ba9805a00a45d44bf98b46181a5fbc619111d2fd62158b3a97e71acc45c4bf1865e0e5c1c04bef8b46183436d860497db27045f5c02b004e09ca5f2c9b5135a22e445b855d17c92fa611c836a97cf0c7c2314be5906a021a5f1c31f05152f8642188be97bf104c03a4bdd865e0e641c14bdb9032229a5ecc729005a00ac3af4bd78cc6227a5eac7290ebd2f4e2c1872097a326bc0128bcf86760ce40114925934e24925e6c3a311212f2e190888297931eac421879e978f0c8c5e2c02b00520d5a5e1c3a311252f062638ba6977f1ed45dec4ab09dd2eee40788a6977310c44f84bb7896e17b42ae8784976b0eb44484bb3898e1e725d8c8f1175f269c4b14bad8e62220a5d5c5970d7e12dc2f64ba3872e2e8a5d4c5910b892e9e2d1860f0c0d2e964218878974710442314ba1865e0e741c14b9f8f52223a5cec411114d24be4d0892e97370c8c1f683529733150403a4b978e521d725cac0f70bbd2e4e2068074972316444414b798a6e2de25c7c5a30c2218125c6c4690a3e13ec24b89691352254a5c5c7770eea150c40e8074970315b45c04b8990b215b404d4b87855e1fba5c2c83b0fdd2e0e39587f30fa52e06183809a96ff1d240114b7d8e561f6a5bdc2a907c92de629c88a487ab22241ea865496ef17042588b75891a122a5b9c74311152dc642488be96df29e40718aa696672ccc0074b6d81aa170a5b5c2130ef12da606a835696cf05dc32a4b6588520f7a5b1c4910eb52d8640487e696bf1d144454b5d907a23025adc8cd001d2d0e007822116852d662d985b100452d5e349807496ab1fa43f782dd0a7201d25a9c80911592d4642a885301352d3e4778b4d80c2233c4714b4b9192003a5a4c74b0a2a1fb25a3c74b0e9a008a5a2c00f1687018446489a911c12d0647689a912e92cfe40b881500e92cf628986e90ca52cee19883fb07bd2ce64438b26966f131c3014b358a1e122a599c087119a26ac4774b3191de021a597c48108fa1f9a596c5ad0b5e008a595c2590f392ca608d8606964f097c3ce4b2581fa1782591c031018e06540bc808900e9) (q (ReplayFast.packedGroup 6 0xf9c0c182c90aa611bc0ab80b900c2238462589a9148623244b483bf001e13f46cbc739110534f6527806300ce34f43534d95810e23cc4d08905021d34f669e8d879b0e29aa69eca530d6634f26c9c08711e6268448a81d89b1f29ac3598d8e9b23165c2f74d8f94d634f605680ab015222d445c8829083a34f443b4d8d865e222a6c5c82b1169362640c88769b0f050464d4d858b462cda6c1c01f02ee0d7a6c0c83d118d35fe08485f29aef0e8c2304d6187da227a0a0c1411ac219746bb4d7d887623026bdca5f1af320f443b4d7794ce02ac054843108be35d61f3889e9ae7210c41e8a5b0e62297a386c7ab0f6a296c3948a5682831c340a0808d01121a3c34c86f29ae30f9c22c4d6f815602a46b6cc2508c135ae3f8889a8e1b1c346b0cd6114ce29ac356865d1ad302b405588b5113620a46b3c7f110ed35963088bc29ac710945214d6182820234044868f0d321bda6afc33707b935762588d249ab303546ac4d5b82362fe26acc48d0bc1352610f8b968e1b337c372806300ce1b6c35380ad015602a445e846108be0e241f388a30802104443d8a43147e0c8c1cf87b514ae352451d414180ce018c0a0870d0db61b94352470d8e1a1ab45358d55101202b40558d229aaf02b4055887a9aab297c53588b5105220ac52d87ab1aa702b405588789aa31fc43ad4bb19762021a6a7c0e306ad352610f83529a87202442d4d318152029c5d1c11b0742054a5bbc0ab01522e8a386c14100ce018c35586d10d510506046808902821c3437c414180ce018c0a086ab0daa1aa20a0c089011a1c343798647148e292c69881410672221c356865d13f626ec19d80230b1e2ddc2f6478f80ca26ec101823c828334c44458089011a1c3437986491a8602ac05489fb13761e3c6a487410e86008c6a5862f1996051c0a080d29a970e8c05580a9199535266a48d4b0f7a298a6a5c70d1a8622343178d2f14ae02a405381071a9635361d0814a9a9702ac054814119952e9600e801f0e9d1e3e4458ba50f1e337a6a4c0ad014e34cc243848109d134ce05680a7011a27ec03389bb09a212bc2744b7f93f626ec3a38b7e8e1b1c346994d47865e34e639e888a9a67291c5258d330cba34e46a2ca37015602a468c80e3147e0e5c23183e70822227c5334d43948e292c699865d011a022437c8d39146e350668c80e3185628fa69fc0ab01520e246654d3d9146117a69cc0a9014e34e269ac21f06b534ce52386ad021234ec5254d3194961ab432e808d0112019c03186450d521bec3528d310e1a34cc69a8109148e34ee2c785ee9a6b291c05480a71a6a28dc69ccd37029934d652388891a6a229c68c80d501c628fc1b8806513760e6440c823e9a6b02ac05484629a67191403380630d4a1c343548089011a1bec6988889148e292c356865d114634d46998a371a720e04460808b13f6334c51f83870732210c1344d39811227ec06781249a67291c525858f0152029c69c8d33029a04242f74d39949602a40538d370736055269bc0d51a3134d605680ab117a21da699c0631376032c0824d3180420074322806700c61a9436d85b49a5f02b4055883d101221da696ca5f0f7a338439585d69a5720a443a4d2987ce0d4a693c58f0b8134964148784999b20a445a45d7999a1d72083c107146e175c30d8a4a8baf297c67085d701aa347c5338a470e5634643ae865d19e5175e68f8a670e56175c679875c9a4722d4690c82910ed347e3958d1d8fe61d7268dc673113534662c785c29a2f07543844d1584ca1e82688c2650f39342e34488a8820f041c688435f8a32196a083c1070fe2297c3f988a714cd041e52f8d110fe6299c208810714c60f9c06a8ce1147e0e3c1ad410787ce049c3a880ad0156018c4dd8d0b1a221fc443d88a50f52175c083810306be007400f80cb1a271d3c4454d1199c2297c687c72b0eb9343641587849a17297c67d8a669a1329ac683c6b71169341641587869a070e5c2314d018cba178a67fc599119533de2088a3e99e71fc44524ce199c228ec10f8cf719e533f63f888ae99f71fcc44e4cf7872e28fa679cce11476087c51f821314be33dc53387f3113a0f9c6794cf98b2616545a24cf799c228ec10f8a3f042610446794cf581aa321a679c32f06d533c639587f509261d6a677c7a91121333605680ab199933b64fb89b7013a03640708b4499d71464244888a99d30f9c1b54ce790521e625adc41d070d23364d588cc919f233c2488b5a969f2d3c0434ce18426338452d80ab014e1eb412f828699cb1f6c3ea852309f5338e06f8354982b038c60a4ce194be1cac10980ab014e0e7c14182470f0e20a44158a6b19bf10c44604cdd850e20a41238786974b02b40558ba499b723840304cd98d5a1c8266bc42508b13356215845e99a7163c668c0e30b852d2e24684e89197232c5a54ccf883a0f9c22f4ccd8fe221ea665c43108c133260718354982316ac6084cc7810e20dc47a898913450a4614882950c7a18ec0ac815d09f213d45a24cc5935225a2661c47d0a6a12ba660c1ff06ee0dba65fc5a50ca9300e65e8bdf103e300a65ec8a9114e1a8c6224c578b12315a65dc39f04be0a2a5efc41517bd14fe29f853b0ee532e642382630f3532de1cf837e9817302c659c69d10462292605cc0b196532d60f3869f0e3d32ce45288a70d3e) (ReplayFast.packedGroup 6 0x91c60e81091bfe07344614dff941e291c04d8dff16a3231c4148b510f0e1cc45694dff8d5a1ba42f78b598b2e2b2a5a3c9cf148e283c19b839f183a0dfc12d825716b220a412f8ad110562b4c18f8dff1542179c44681090f822d1c5398e03159a18bc1c78e009c07162c43c4e018d6e17cc258846103a604dc38480490ae613b25a3c7c1066e0e7c60e837f04b6095c18f8dff0226013c6f18023168e0a3404d84bd16aa160427482a7093e090a6ffc3fb167611641ee80cd038a064c1538b47013637fc03a880b0fcd2d661cf833706fe097c568825716b12fa61cf833707f62fa25acc33706fe091c50789cf116a1b0456587870e4e2d626ffc5070a2201d401183ff02d60f7a6fec4a90ee52d561f283dd032e2d5262fc81d18bd257e4d4895e9bf71d743b1872d092937e612f837e9bef09941c34df58b4a1a3c4548cbf1be7194c16e819716f201d26f8c73d1bdf13143ce48f18cf223c444f4d118e9234426f6c439170137ae18082b29bd31a8c35080749bcf1a7434f80749bcb0dbc1b581a10205378e21781170701378601a87769bbf08b43ba4ddd8b223342623c045188d376e2c885c09bb3212c21e88c09baf1bb45b84dd5862a212c43c4dd39096374622088c09b9f00c401a85e0980f1efc6034dcd8e622e426e5c5a30c22177a6e4ca2b0135371e0e5860a9b8b1bbc6e1c443118537062cb88829b7f1ca43958b0e9b7b087c3ae48ed935223b26ddc323110536e623e85189b6f00c40d08c449b6b1abc2f64da3806200d42f14d4d94b60dec5338a570cba226c4cec7ab1b45258e4d4899c86f7295c1bd8bcf0d7e1a2452d835f0d1e291c2c785e7015a029c32e85c112c612343178d3f8f5613ba4b1ca5b06be1afc3478a470b1e1a24529865d0b8212442e189630d6e34fc5354963824e27dc04e85ed0bde1c04382854d0356061c25d8963134e244c0ec4d3f82822f821bdc6bf0d1e2f3c1af85e70d1219740a08a5306f618bc523858f0152029c69f8a6b0d6e17bc08485c301aa353269fca570e5234fc6978ce10eba1fc445383e70822100451f8a431b5b0c8c1a9437b94ae291c6d68a6b0e521df42c785e7015a029c044806313f602342e0848d1aaa139c3c485f109a2091c084801f0b62120c32d837b02f236ce21d83869b5b163c35b85c1091a35542f6488f8f66223a6d3c82b1a0d367e52f8d858fe6226a6b7c6b7074635ba6b9c2470f11355605680a70962139a6a9c337070d350e42688be99d70cdc4454bcf8f7a2f325accb5911150dee6d68bcf0906196a1afca4b06f60d7a5bfc60f1b090d7e1af8a6b14ce02b405580a90cba2d2e44d889f0fe20f9c43b8829116e107422f48f183121c12464c0f706d90dee35f8a4b0b5605041bd860b0c0a23242668bcf11161e443ca8d5291930d7c26d8d4286f7292c1af8121023628dc1bd84b111e2296c35f868f148e29ac32e8da70f0a21f439488c914ad23c635f85ab16fe13345e7888a86f7292c09086bf0b5623c45bf87ab0f3a0dec44548f19496048452d8ceb0d7e1a3c523865d169623c2675c6bf06be29ac2d58141011226ec4fd882b19d6297a5a5c0ad014e21f43868b4b0b8123c635f8a4b06be29ac3448a5314b627dc04e808b011a1e143c38d731aaa216c35e86bb1aa622dc3da82ef14ae021c67088f10ebe269c2338963097135ce35f85ab0282048404489bb13f633ae5a38d9f1115327e5a3888a86bf1afc2d5814101120234033835f1a5e2f8446188bf14b620a46b987850962182c21d837919d6327a1afc35f028202b4054878f8c2a1c8a1afca670d7e16ac0a08063011a019c32e86ab1b6620a44218d73107a296c52f87850962226c484860b0fe21fcc2ea8a5706be36d43a0888b0ef21dcc6c687b70f1d36d64dd89fb00462f3c5b9435f803e03341af4db3828222fa6d8c7e507c936be1cf8462979f26ec4fd8bce9b5b02240318337067605e26cfc5ab0c16048419b8339193e14540114d8f90521fa26c3c3b108b11afe0a080ad0152018c03386bf1b0e1c8c3524d879b3e1a645298a4f0282361c5f08d8e9b57087c1ab4da9815a029c4fd808d09da13bc24e84d09b0f296c6cf869914a6293c6c386b3116a369e05680ab105220ac43b880914bd350e05680ab011602346a98d4310f535de05580a9083a35da6d2ca5b1056297a6d1c0ad01561fc43f988751076297a6cfc1410d7e018c0338d9e9b4310741bf4d9f815a02a439186a6977b02b40538bbc9b1302b40558d889b3b12c42f64d9b8f6a316a6ccc819015a02ac3d9887a9a7b1acc45a4b77896224262d186028d7f34f435f86151495232640c88a719a233da2dac01d004216d235fca4f1a7a050432e88c90d821afc3618a6b12122dda6b4c7b510f52dde45f862b16ed3516478808696ef20a4523859713ee02b4053809d136e28dc4218d7314b634642e08b910f0a1e1c06c848d08ce12c40fb800f09d223443e089a7147623c412580869213187c69e48c99a7a293c2cb89f7013a19744648a6b0c7618f445a88b90bda17bc179855b036e11bc05c808711de26ac484896b16ee291c34c8d6914cd2dde68c85c10302147c0af84fd07861f4444149698f461dca470c38f16ee28fa464cd3d0cba232434c862b1a8a291a464ca4f0b2e17bc2f689f7013a26dc32e8a671136227c31d863d0a46))) (q (q (ReplayFast.packedGroup 6 0x3a9e581866315ed3a960e181ea9d47317c03a84ad0ef13a86180830504213a7e13187a09d3b0abc72287e89d3739143f34e998132159c3f78a1305613a5e3d587989d2b15ac2b3848a9d27011c02186069d2315ac2684d058e623412747cafd0cc62bc2744ce891d1b2c6c3f98b0c9d1707240bc4e8996363a0c5864107820e295a743cdbf0fe61d6a742c9a913223a0e395875a9bc300cc6f04e81806600c41b746f58e9a0ccc44546f18dea025c3784e7f8126023c37c4e7d8b4e1d2c4454e7b839a049273cc4a709cd39de24e84e69ceb1d1c3cc4e7386da0dcc199823e9ce3169439f84a50a2a178c3f38a130cb220445914e6f95f2198c5764e678cc62b72505ca0b1cce226a736c035094a303a735c5e10346176a734c1210701399e44e83ed154e198c5524e1985961fa2657c9890cc627e250fc01d066a287a607c043008a0e12519c07102f128be02380450f4128ae44585df0bb60c8406480d5094a0d5419c89a6941f08045074a27843e2e6a511c5a50bc2177c2a086470d22284c03a4a1f81ee286e1b7836d05b208fa505ca0b1135225631187af8f5e225250bc5150915284e3f382d10fdd283e166823c94172aec3318ab8940f08745cb4a038e8e32ba011c9d3004527fe4e789fe93f727bc4fd49f993b627e24d7c9eb135d26ae4f989aa9353279c4d449a7938e269a4d0c9bf134126564f189949323277c4c8498f9386263a4c6c9cb131926264eb898893771094607409b9376026a4c2c9bb130926064dc8980808300bc0204037936200da4a8c02512a126ce0198e1880a300bc028404b813e012a026c09f0099012e01c804a809b00e4026409b9366026a00dc01b0135006600c809a802f005c04d40239426008a4ffca0f004527ee517802293f3286c01149af9456008a4d5ca33004526a65138022934f281c01149a193fe008a4caca230045264650f8022931f280c011498d9416008a4c4ca17004526164fd8022930327e401140918122008a047c08f0045011e0238022808b011401140418082008a01bc037004525464d780228127024c01140438086008a030c95100c1003e4a8800e922f254448b40879312021a46ac98911a925f64c4898492e326244b848e79342239a46bc9a111ad234e4d088d292df26844b74965934225924acc9a112b124e64d3893891a3269c4684941934e250248ec9a7123923f64d388fc91bf269c46f473b93561cea479c9ab11e50cb64d5832c92f726ac4ca496b935626024a5c9ab12d524ae4d5892a923726ac48d48fb935623ea49dc9a9129524a64d48928924326a449049019352240239dc98d0e7524e64c7873a91eb264439d45a192fa1682479c97b0b410cb649c832c91d724ec196408791ea021a473c8f3010d0186475806091cb239403048d791ce0182007c8d7001d235646a800e91a7234c00748d191a2003a5c3c74d170d39963958b90995f006c6574c39815230e26c1c5b31b05330619c8cc08f1b1cc43c64ded808e37b26f8c7a51be137de19c8df69bc70e846f14cb98e9232e25c4c04717110c36051830c970b1d145c241d9814207620edc0a103b503a601480e881d700a407542278056089a111c02b044508960158224822300ec088410f8076043a127c03d049d094601e825084a700f412944b9807e12e225dc03f0975125e0168496971b00b45c64495805a125224cc02d0931012e013804a8aef02942bb4579814a15e2026c0270099039e01480e69c330b3470c4cab806a32aa268c04709a104060188100820700c4081410580620412028c04100a107ae05481ea9703011c5c0412580860492122c033048909a60228268895f00d425742438066090a11fc033047d09060198240847b00cc11e4c3b815230ea70dc0311c3536e629a8db8998700d46614e63866e37e2596c4251659398602781529cbf144c3f64e5d899e1e8272dc1e708c5396640488a69caf15bc2b088789cab21cc2b1887a9ca7144c3a2884f0fcd394602784ec9c9f144c2b84e39809e0552477c19308b9238e71e882f010e23bc4d588e31c721fec3fc80609c9b127c2454e4b83920f7a724c5971591391e06b81329873229c61c88a89c8b202c40680749c870a9c1ee4e41831e227a476c8ed010d38fe16882b29c7b19e471dc3f5113d38e644e889b07ea0fcc33b80609c6f1af445c4e3581be0fd41aa4e33831e0d52474c061131223a2718c6c10b2e17b2717c87d0eb538b63318aca9c57070c2304e2983ce117a713c729159d2336466800e92b726244ad4e258e521e144418471097131a663483dc9c47018424a88e512af269c4ab4e2187ce0f724aac9ab12a9387e20088a69c3b12c42f94e1b818e06540824e198402090a70bc04f02953856104820707b9384e25887989c23198c44d4e0f8cba1c12706c2cd07b9382e41488c69c130bf41f24b418aee2d040434e07855e0f72702c6ad11691f0e3e188949c030f9c1098352993f16ac4454c3b837a064c0f54b518ae6139a596c39f165a30ec56a4b4787ce2272596cb4715920e7c19b837f048e097c5688c1d0246283c523825b01362d4456c89cf04ae2cb464f87870e521cc45678c7d15a537fe288848a993f283c1cf833706fe307409089cf04ae2cb412f8ad11056327c5694b51941e291c3768b50968f2d1c56c839f066e0dfc12f8ad104b6) (ReplayFast.packedGroup 6 0x20bc3fa87f707d63c8e2108f21883e2d3a78fc3231b813b6644383809a533b6475b872b1e0e34a44eb8a4f1e3b3af45784d298e5634a4789ca3b13863c4a78cc5ed0bde199445c4efd93d6298c75e8b169a5322e420e821f0e5621f419185b71e323bf475e80a90156298c22f838d1a513bf645c80251df93c6645c89e51dfb17b433285ee9db30c8c4ed8a5315d6165c77e4d779d6e35dc4e98ae915ce292c75e8ed915c53bfe09487049db322d441583a31db135de6bb8af713ae293c57a8ebd15e233be45a882b074633bc5774d778b2e3bfc6bb8ab3156228fc4e383a31d7a224478c8aac9e3704241c04f19916a20ac3d48aaa9e2f28fc4e3872b1d7a2ab278ac15d168935de6bb8a9b1476270c6014f139d7a2a5a6bbcd771e260c8c2cb88830e5622e47834f1398522c82788c627074d35de19185971aee220a786c8fd11c919960db8f03007e107c45a855b11ce23b447f89150cca18f438281591e19199619186650cc2336c1f483591b5a02c41c580e89aef1ca46bb8b131e170e8c6774d778e5e1cb410f83230b2e16dc6bb863d02b205741dd83591b5a00a41c4838b112603a431388f913fa232a6bbc65d0e561ca410f8d770746224c44886271e223af445489bf07ce3c2a788c7a9161d3c3e2ad8cc69e1b0eec0ec8f0b871636b2784c0b90c853c1e4f98a6b1d7a2c6a782c9a3106d2ec601f841f116a156c5d884ba9e07029405087089e0320244524eff9602276c5298aa706463bf675e8afd1df71cac4414ebd9dde1a8c3508b3f17be229a0d8c1b1083a10c475e4ef995f22b7c3578aec9def293c00d801700322622776c3231dd93bd64ea8a15149a2a3c579821f071a3b3a779c497001e2572771c62d074d3af675e8eb711722b1a75eceb71d7a22e456c4ebd9d6e3af445c8ae89d7b3af476fc8b915ed3af675e88b916193af675e88b915653af645c8ee3160506c675e88c303613b5614887d483633adc76a8abb156a27245048abd153e2ae455b865f0b22170468c863d0c76124407280dd03613b0e761815e836317b42f78ee10362220c0af832511a2242a76aceb71daa2a845438aa7155227145028a3d154a2a8c32f85910b8218f431d8493092205640ae85ed0aa63b84441832911a23b7c4b688e509fa3bc63fb8a069dc31ca43978ede9dab0c8c75b8ed5159e2b2456b8acb0b2e27344e78a4711061ca4396872f0e562b4c777865d0c7a18ec0ae8ee09ddf22944548415167d3b561918eb71daa277450e8af915be2bb4776c65f0b2e220c2e08d190c7611b406e851f0bda154c24b895312be232c39a84ba9dd7107c0bf4edb883e365276ac3231daa164476d8a9114722704500865f110617043948757152a3ba47674ee7867209a276dc21f0b223adc76d8ee3160229444ec8a190646220c394872d0e5e2bec7738ee9871233ba773c32306ae36b407280dd07ce0fa446888a911ca19747604ee583b2235c48a4ee38cbe164419188831752346431d87290e5a1cbc06e8ee19dbe17b24b7c1d909fa25bc48a4edf807e154c76ec4bb001e259a76dc21f0b222b745088a4913a20c8c4418ecf0e520e2476cccef15c13b565758a8f15b63b541c4838b14ee18b44494ed78cba229276ac58f043e293450a89d51d9f0c8c44183571b5a1cb439780e501ba0fa44658cdb1d9319c4760c4930b813af64618ebc9d7f2a943578aa29d7b3b3c75b8ebd15762ad45048a41153e2ae455b865f0b2234f468c863d0c7617bc45c870101ca03747644ebd9d9e3adc75e8389074222e445a8421083e3afc1918bc71d822a445498a8b147228045468a8f0b2e3b12760c8b51daa2b3c5228a0d15962b24539821f0b2e17b41ab88830ab6035c3968ec09dab3b440718357043e2be456f8aed1da7197c68c4ed193fa28d453c817f14ed3b3e75b8b1f161a2c0c4f88a3114d22a745638ae915b22bdc559821f0b2e197c1c683230b82220c24984910b860d4c31e872f016606041f48b449d7b3af456a8aff153228a45308b0915e62b0c557865f043e22e4210841f1d9a0e2c0bfc5910cbe1c043828bed11ce24540ec817f0c793b3638281d308ba3b2e1f38dac9d7b3af455d8ab51412290455c8ab70cbe164469e85c30c7a18ec2f788b90e021c140c380b31d9306c40af854b05e63b0e6168b309d7b3af47618a9115262a2c5438a8d151e0c8c2cb8ec79402270451c88b90842107c762c65f1106170c31e863b0e5a1cbc38080b30a962cca761c38d15422a9c552865f0b2234f431e88b902b6107c75f4ebd917222d4210841f1d7e0c8c5e38ebd15222a4c5458a3914022a3454785970bda197c31d85ef1106156c2e085c308d202c4760c72f16653afe5508aa7140a28f45528aa30cbe16442f685c30e0a18f42f7855b030e02cc0948b3111f6039a75ec8b9083e108445a83231d7a2b3c50e8a5515f22b7c57685970bda197c441863b0ab61c0423b87d10a3a2cc44a584fc9d7b2f1c19188b9083e108410f835307ce0fac1f4845d08b6074c185826f04ee091c01e809f070a042475e8acb1b222b2275ecebb15d62b742c885ee9d771c146208671169d3ade75b8eb915d61b0456e4eb98d661adc56d4eb796062ba43578af69d6b0a843f54eb38bc211ec3034eb195fe198c5794eaf8ac215ac2764ead855e2d52755c0ff081e0db2754c1c902f5)) (q (ReplayFast.packedGroup 6 0x57412882b51e263d4c527821f071a0c8c1a985a311720eec7b08af50c1e3d8a7a8c4f11ea13d9e10f87291a9231947b2c75f166214b45a64f6386ae03542ef8d590cba21f431e4f61843e0e341a983e70b46183c1ab80d50bc212343b18f5f8fe2229a7aec21f0e5235243af852d1e063d66402806113353d4e5858f1d94ae277c75e8b06949f1acc4eb8a4f1e3a2bd2789cf531aca3bf215ac2511e262a6a128cd8903620ad45498a8f1402270451c8eed1a7a3d64418892504a21cac19188831e96167c46882191eb70a540fe4f598d6634f4418882f1a8a3d5e21088b8856b36240d8815d056a2bd458586b313da29945168f251ea7359458e4f25843e1cac1c6875d1e4a36b215ac3230b463d4c15a86b315da2bcc395821f0c22224c1c48d589eab29645108b4e9e333114351c31d10ed0ad67a98f19043e1cac19188830ebe11ac3518357016e0ad2351c38917fe35da15ac21f0e561d7c016875d0fee1fd43f887c50646168c1da8d591b5a184430983e707d627ac5318a2914c222bc47286a31bd2234418e81ed04820b7c15a8095085a07ac22f4f538c1e0e3419185a31ea61cac10f8d589ea7168c3078dcf14ae300a7a8c65d0c7d36260d8815d1b122bda783c60f1ab136265598b211b12359458f4d598ebe35641ab4d8986462c3454e821f14d227c42db838d06a63c1c1f583e90e563d2c3ae875f0fea388a5bbc957092906c60ae8d890d5a2ddc5818a191602276452889db14a62a445758aa703621b143638afd16fe3d1c57d4f4f8b46184c7a6c11b0c092dde6c486ad02ba3d3435989d7149e2bd40d88af116fe183c577882b0e622ddc3c24f4d9b121ab40ae89f313e228c45348a6b153a2c8457b8ab303621ac435a8b1b16fe3d1c58a4f4b8e6e16744414f4983b21c2a7a3c3230e62220c2cf859d1c261e1c4168d4511a20a5410a81fc9c27092c1248b329b1336247098b209e87362c57d4d8982ba36247a18b13116a20ac58c8f458e7e201c6cd4f438f461cf445a882918913bb64158d3c9b133bb43da8d889e5720944534d89916a20a441588191b1221c4439831d1e8637847954f438e7e279c6014f3196fe2f04624856f039a1bda776ceed116a20a4798873d18913d063bb87731e7b0b6c11e4f2f903221c2795cde90a7e2f7c4574eed8b46183c6e787a31e5d3bae08d838099cf0fa410d83529963257c4a941b1901e06c46f488a48363209439f88a705b20b3c3bc87e90fda12942b48cb082bb3adc0d8815d19ce2b5c57a8b01156228b45328ae71642163c7754ce78ea23adc6738b0313e228c45748ad915ee3bb45594ce79d6e339c5648a4914222b6c5518add0b223bae32f85c30c7a22e4071815b1dd5339e75b8f2b1e76339c55688b5105220ac79f8aaa99cf3adc7958f3b06463d042cb8f3d15fa2eb46738afa9e830c8c5658af10b1e2eb45778ce78e7a17b445a84b119cd3cf619188b510523cf479fc73d103221cc3cd8775063a099411e4f3d9e7a197c40c88710ae61c02795cf3f154e2a947958d3d155a20a479c4f3f86463d042cb8f3f110617b445a877f0f462bea7a0cacb0b1e220c2f688b50efe1e8c5774f3f8646165c45c88b51e82108420f88290efa2eb479c8f3d144a297479f4f41864622e445a8421083e20a479c87a30b2e3cf452c8a211e7f197c668817e9e731cfc40787e7114a229c5bc8f3885230a441e24f3d95962b44569859717593cee39f880f114a229c3b985411e7306943524f3781c63cd632f85c282bb06c40ae8f338f662f32798c9e31e5f296c601466593c6296c75e8b0e82bb16dc0d887511d6e057457a8b0115622c745738a9b1642165c1918665110505760ae8f2d938e28fc6014f2b9a7a20ac3d18aaa82bb05747094f2790321dd2709ca6b13e6300a0aeceb702ba292c4e988b51d7a2b8c4158f0915c1057675b8f2b02ba270c51d87271d7a2a5c3988a950f46206462d415d9d6e05747954d7794c627ac6014bc78b4e1294245415d90fa1c9c3a888b510523c9c0ae89d7149e3af4578873115de17b43d18e1282bb0e345e388b9083e108445a887d0b6e199450c8a5113b6294c75e8afd0e6e1ce43e8882f0c8635140ae88d08ccb0e345e388b9083e108445a887d0bda17bc781803f08e61dfc2ad86651a8a08546bb89389e570c8c7958dc1151d3cae19188830b2e16642cd89d5142a29344eb8a4f117222d4210841f10523af4578882b105e2bbc6a287a30e7a23443cd8215052a3ca612381fc9e4f22d477e882b16223c2640c8d298f461cf462d41b19d6e1bc41da81b11a522c2c5548b0d1e122bb278ccb0913be295c45a83a31d7a2244583882b0f522c12784cadf0b2e0c8c57c8a55143a277c54989dd14ae16dc44185ed0bde22e445a855b08e606dc20f8d450cca3af410a8b071aef23443e88f089a531bc41da81b10b6e3adc6bb8d2915ea2c0455889ed15ce2a6c5908597043e3c62694ceb71a522b944e98ae9151a27445258a4914222a8c1c6821f06463af41a988b9116a2b8c1f583e90842107c395882f1e2f1d7459887f5169934a675b8d2915662a9c4e28a05147a2a942cb8f171a7a220c194832b0bda17bc45c855b036e107c1e18d450c8611bc4684d299d6e0c8c6948f1f15ee275450a8a4d13ae2a3c5278af3043e0e3475e8af10eba0d4c792c8b9116a) (ReplayFast.packedGroup 6 0x18c45328a2d06463dec150835306aa085406a8f7d1ee22c6439f8f7f1662319479d8b129eff30b44958299079602cc0b04f7195ae16947b886911ed13df645c841f084222d45328a2d02fa063c0c081871ee20f2c383829917da24ac59842a19172107c21083e707d60a827bdc8290b4a2a6c53389ef04260d5c06a8f7b16321cfc50787ef0fd21434409877100ea1a442f14f7b90522994516882b105e2c4c47687a30e7a24cc3cd830d1ef3091c13742a1916a0a84632882f16262c647bac73d1e77201c79d42a195ae27b45328a2d16622d341508f7316321cfc7ba8f77900e1de27bac4ab15ad3dce41489ef10563dc458980f50e7a1e8c3cd877704ca129402242a18a362b5c2d282a11ed312ac2f142a19052169453389ef0d2201d47b88b190e7e204c3f482cb05420a945098a670c9a144c28a89fb06763da27b8ca6713de20ac5898c5f1ebb1cf479dc7a30ee93c9658e85a5071a22d44148ce713da29945168323076a087c7b583571e4a0fac06a8b191eba2c4c3a2888b06720cec4fd85150fce284c3f787f105621d8c133848d0f361e8426d85e09e273cec7894f6f8e561fd43ea4f65843e1ca46a488351ec93c5e39588311e2d3da600b8c9d01a53cee2d2868f1b463cec7b6838d1ed13db679d868f11520f9c4528f6b103216943478da314ae329a7b5c21f1b593da65318ca69ea31fc424687629e7f087c3b14ec5882a2f7c5bc85430cb23b142f14f3b8d1e16946d18f399476329a0d8c00703623ce26fac7291be93ce656b83a30c46224a6fac7a9162506c61da81b114d637d456c41b183623c4a617c2ed185d37ce45488a51be61952790cd0f15a53c4e4e78a47194d35be59f88a683630c8c1da868f115237d40d88d6e9c03159c6dc4d6f9ade292a6fac68f1152229416e85a51b4637d470081a100ea2de432c8ec5818e3a2a700c5a50d1e188c2ef41b187ce18446e5889301aa0e241aa40078362001c5598aa1154e27145028a3d15622a947008aa915422a9c552865f0b221acc31e863b117222d41e1882911063ce43e88aac9c03197c2c886b30c7a22e40ad841f07863b126c4cf33155132b61e1863c82bb25d42bb40078362001c580815d15fe2b3457585911606362478985c315d61b1c3628acd152232b457c838d0b22037452889d914320c8c44185c10e4e12342368ed115fa203c5dd8e010ef13b4639c88cd1da22cc2789cacd15d62a446c48ce7071a29444ec8a1916060c8c789835507d63bd2789cacd15d62a446c48ce714a2276450c8b0301ca3bd62c885c10c7a18ec45c88b502b6147c2ab8f209b132a446738a5113b22864581865d0cce19ac5a68d890d8a1b1c7808b3115fa3b4620f8ecd906222da6c4ca5114322c0c45c88b51e02108420f8afd105e2cc2656c38d0b2229444ec8a190646087c4418ce706ae1cb439780e501ba232c66d896f8cce3b0228ec83b0f310576003851d02b91ad67998af88a9712342e2451d8bce0e8c6568892800f0c8c0d8815d000e27c45188a69153a2c8456c8af70b22197c28e8b1f071a220c66885c30b82339c39380e501ba11b42a586b512de2c346c48dad07ce2eec58d873911a6232c48a8ecd19b53626246821310321de24b7c21f1d9d152e236863b0e02147c2a58cdb198a232c39c84fc8a3b2b6432f85910a3918766688a848a3b33441288a84800f06c40ae8d890c3a001c35986bd0d762b2c4ea8a15149a2bd44b78aed1ed22cc46a288ed121e24cc28e8ce719de33442e085c301ca2d34766c5251e9133be33a86711699339e1c6888f8646339a28ec8df1596293450a89d5071a0c8c43e85930b2a234410a83571b5a039407185bb07d207645a6870b0ae61474025830d0f6a09b479d8f2f03ea2bc441487da800f362444788b5000e25bc5768af510523ce4578882b1e262bba4b7c38d111a0c8c10f8ef502ff0d5c03fc87d0b7a1d7a003c8b9083e108478188b50646164432f8f2d02fe220c31d85c10b861c14003807f0fa2147c072896e911f36245658ad7117222d4677888f159d22ae3f38f51115533be4148f3915a620ac56887a31e7d223e5068a45139a273c523838d043e36b479283e707762b4c77788a70cba1fc431e887d0eb9187630e8ad715ea2c7479682511505187667786b30d7a1aec56589d5142a29345798ed115da3da459888ed0c3a29dc4478cd101c60e2c33a867119b60fa410d835a911f1acc2c985951d99187630e888e9d9b28544ea88cd042a0c8c7664f69883e22dc41488311e722bc27b0c215043633e2768c6b306463b447b04ecd8716353a677c323116a20a47668acb15e60e8c677889315e2187479c8a7715da3b461c580e31b553b3645c841f08423b3456a8a2914c23cb40bf4ecd9172107c2108ecd1e5a2f0c30e8ed09e5b197c6ee4ecd916a20a452389cf179a0e8c449861d14e60e2c7968ad31dde19747668f39159d3b3645c841d043e3b32796c82b1e593d8e2c9859511953d861288a769ea71ecc53d4f2d8f522b426c4c32315362a2c54785910d6622d44148d8915263ce454b8bad152a3c4e39e8ec78f4631226c4c6b30b223b1a1d3c11b029d094630e83a6836305742d181b104a22c044ed8a5315222be4553821f0646359457f838d1d7a2bf43958f0684a309447968ab0949f3d2c44182b58b3e2342128cd890362)))) (q (q (ReplayFast.packedGroup 6 0xec2f94fb39ac219dc71e8fb29f7f12ac2ed4fbd9b5a223c7dcc21516893ece35b841f08423ee25e8cd610cee38f420f842117a227445088e6d911e2d3459886bb03b12f466b0865d083a0fb42d58bd11f6628347b583a10c26046c50e838106720cec73685da97a327347b586130742046c4ee838117a212942ed4fbb8646223c1aa88d7016624340b04fb38842107c71e8d610cee3ecc7dcc1d91f6f223c5a64fb5801200342d041d9922207645984fb3883e108435686bb1e9e2cc456a8ce716993ec6486890711ce243c35d81d997da076438446b5800e1ad47c58b029f5706b438246b5800e3eac7c586b511720c8c1f681b5078d1ad635a8f7d916e0c8c1f682ed07891ad67be8a1913b229441f68c3511da358444e867b0cfa336c3ff86b49efb2a4419183ed15fe0e347b58af9113a0f1445b87f10f960a3c4148f7d0fd22bf27d7c0e506b13eae0038421083e3eac7c58a911f5e0e2c53c825107da3ccc57c8d610cf619f456e8a5113b2286444e87ff19b623b45e687a91f5a2bea7d7ca911e66289c57c4c238d92308a7d6c6c918c93eae7d58f8b15213eae20f84210c623e2c50c89d914a22bfc7c7c38d06460fb46b0889d19ce36b471283550a5e085406e85bb19b623944688883120e24a439b816105320f2a7c5c6731ac13dee35d8f7a836323b47c78b30800f001c0d88f8a9d8b1a3c45288a90b4a3b146f94cef8e562ab2412c8a9114e20945ab40db91da2cc46778edb0b861704249849119b6036c4664fa98f5631227d3cedb0b813e9630d8f4c9f173e2c5584f9f91da2cc46778f9f1db6170a7cfc0e101b23e3e66d848f11993e2e51f89c7194d3e164a58b30919f3e0c441875f0652233a7c1c72f0e5a23320fcc6b71a7506c600381b103f22c027bec73d0e7e2bec794c82b15f93aee29585c483f3294c4ed8ca68363001c0d88f8f15362c840fc8ebb15053b6e2c98595119902e605c81109d9f1cfc3ba4bfb81c62fea75dc0e3071627b45328a2d064618c41da8ecf1c4a223c1aa835716160f9c10a8f8b1f0a1074210841f105222cc7c18ebb18ca20bc0e98b131632117c39e831d062e201c3d187e90f3609b610382b083f32a6c0fc838d163a0c8c1288bcd15ce163c3d9826d161537d62108eda84db37d444141f98c622a6c09389ed14ca28b47d28dad13da29944478a2d024e3e947cf841f084238947be86bb11da236c7c183a1083a0c8c1f38f291106116c0fc830b009609b27d2c88f1c4a08547c58f850842107c4598f7c9e53163c573887d111e389409389ed14ca28b41918f9f083a108420f83b91efa1aec1d0811b1f063ca41c24f8f83623e3c0034fa181ca037466d88e51196237c124804b04e53e3e7c78fa09f47163c5744fa194d627cc6534f9986720cec4d54f8f9f1e0a827c9c11b1f253e3e7c78bcf071a3e627cec5ab1f22099430586e309e53e4e30d84c70c0d3e4613284cf09e53e3e191863105423e4c5e28e25111e0d5c0718f9d1f1e3e447cf8421083e3df435d88ed11b624cc025830d04ed3df67be81d91d753e7e191835701c603744478e25178a22dc45c86bd0d763e5c7c188ed1662236c4998c2d02c20f340fa804b061a09b27cec323178a3e6c7678039007a09ca7cdc09f014609da7ccca6313d6329a7cbc2e705e209ba7cac2ed169d3e4e19186310056087c10a821b1c4a3e3c7c88f851f1622cc210841f1d763df40ec80e31f062fb4632882f0e0219c47b088e91106171423688f49f2326c44fb8ca114393e2e45c86bb0d7a22dc712821500560c8c7c5821b042a087c01583230ce233bc7b088e91662220c418883505da23d423683c506a217127c7c9b9013a328452a4f8b9f023e2c2c985c11f1b11b44414f8b91a623444868d4502c20bb41e64f898b8617247b1849319b53e1e4768b3119b633bc24985c89f0b389445a88b70d7a1aec20f8f8391da35145988cdb19de123c7c088d09d9f0c8c10f817f1d9d3e062ca80dd0b85123e2c9848f0b813dfe24687789efb243c48888ed19de3dee5f687009e733b8c4df4b9f8c322e7a792c5ab1be53c4e40c89de9da31d3415287e89c4b0c8c1f580e506a90a864e18f388363001c0d88f1305422c82479c1c308bd13ce00d801700890a861508ad71c4a1adc35d86bd0d5a13cc4148ad70b4a23cc58c873f11160ce419d89fb0a2a201c3f348f395ce2b5c4158f2489e72b9c54d8b1d15ae0e34673863113da29945168323116e107c59888ed010e3d3c4998927150623cc1a98355042a035c06f8f7f119a2d34279873711061f4c238852f0a521e14186870b04a62f1e097827491e72b9c56b8f4f1506299451688b7083e2cc420e8a9b163a339c1c685a513da0c8c31883eb07760ee45a68f7b06ae035c7688b190e7e222c19c833b13f6119428a8bc7119a23cc26688830e6a2c4a768cf710e6e3b427bdc5a50646084c1a88f7b16321cfc4458339067627ec2528f769ef727b44f78a65145a3dc443e87370e623b4458980af018604243058df7099a011a7b8c7d50a461f6a712c6b715ce1aec35e86ad15362c741c68ce713da2994516832316163dac1f58e251e7b3d947924e2595ce299451688b7083e23644b38e251e4b2dfc58942a195ae2a6c58e8f2505422c2a79dc79b0eee1dcc0ff8f3c85432b5c54d838d1172107c21088b519ce) (q (ReplayFast.packedGroup 6 0x1ab435b8f4f154509461288aa50b222a9c35986731172227c1dd863c84a32a9c1288aaf0d6a24cc45c425184a22a9c5438391188629bc5538c2911722a8c3568c498b563e92621c41f084219cc51e8a05138a227c44d83ef07e2123a5e3ca3f002e006c00c89a684a309445434933954e1adc55186bb0d7a19cc44d889f07e20fbc51e8a05138a189c5a68b31116e20a441a883115562ab43a287a918911ad61d1841f084210743398a3d140a271444f889b07ce0fbc1f8845d03a6189c5a68b310d761c12313c7fd1b1109465538673147a28144e2889f11363dec1f383ef07e2094461488b711722a8c41486bd0c4e1ad4499883510622aac55687451d8d24ce3398b3111da021c7cf8b4d1266268c004800d0ff214a4296830d106e1c2c2e48e13178d1ad64148a3d140a271455487fd0fe62d345568b31106a2aac3a28fa88c4f19cc44d8f7b113e0f9c1f783f104a230a455185ab11721ab47d28a6e891f3dec4768ee5121e14a47a442518fe219cc51e8a05138a0ed420e8421083e2cc45a6848f0ffa1fe4294852d15522ab4380870b0b821cfc45981d310fa165476d845f03da0c7418b82b10fd220ec5558e130f0d02e600380b904a23a9c6b042518172001c62187cb0172001c1c6838b0c4e1ad457f8a7904a222e235ac6b515e63f6c7ca46278f960e2c1c680b9000e189c5758aff14f23c447368acc8c4f1f2c1c583890172001c7ca8fd90b6e189a7edcf1114ed3f663e5838d000e02e47ec425184a23ada716c6731c593f667588d608f9702e400387cb18872a4435a8a8e8f9702e400387cb18862bac7eac3ed0646358431ac3c70c6a22e2736c6691ac1310e1f68dad042a0c8c1aa888f1ed62bac52889d914320ed45058d610a5e19bc47489311332310c7de8f4b10051f2e05c80071cda1ad44ea8a4d0f9539b635a8e6c9f9b168c2f04e6d949a28544ea8e6c9f2b3e2c56586b58cc6358205cc6b501722a7456c8f95071a0e2c58f8f1115093e5635a80b9000e2b6454e85a51f293f2e17282749f8b06dc0d681369f2b358432e83ed15b23dac58683231f65310e05980b70796220c1758fc881731ad4318800701722a445668c43071a0e2c57f8f1114f1310e5668a5113b2310c57f8f1114f20c8c1f68d61113a14bc4478e351efb19fc46b898298870fb452889d90646358444e8e3317ff14bc33f898719ce018205cc6b5000e02e46218a8b1efa2ffc45c4e718032263a5ffc3890d6e2a347388bff153139c61c78e7114d93df645c86bb0d7a38f450089c114720fb46b0889d0cee0c8c6d683c5116e0b1c7ca4c439efa310c1c6838b17a222e27e0c019135d2f4635b8fcd17a22a02621cc431ef93eee51a8109026d310e3188d610cba3f0445c8d610d5a1adc37f87cb188627447a789bc9efb3eec7be838b1f893df65068a45139a38f445c86bb0d7a358433b888f169a3df45984fc598523f145394fbb948a27343188ad5071a1f2e19183ed1ac238f41e388b90cee1af47dd40b98d6a001c210841f0f962a2c05c8a9907462f344498611151a38f45008a391f962cc44e08a3907da358444e86771faa2d327e5c6b71f9622d27eac7ff0f662a4a7e5c8330f522a5205cc63101720e3c20f8421151629b473883ed1ac2227433b8fcb11693f4e3098bf89f971fc471e8a6d1ce228044e08a391052238c54b81d9169a1ffc5498fc78e7e1fa450787b50ee93d4e2f985ed017a043a738c6ad0d6e3d3c54640b99402270451c841f08420c8c1f68e711ac238f444e8dad06aa19dc16380d70172235c66d88e9116a2434494899911c6058440183cb04320a62738ca01138228e41f68d611c7a22746d68677058e3b923e5c6b5000e1f2c7388fd307160e24313cfc7178622443138fcb0d6e26f451a841f08420fb46b08e3d113a19dc7ea87ff1ea53f4e3e5838b14e609447e98ac89faf02c42cd85ee9dcb2d347728b309fa71adc52289cd1f8e107c21083ed1ac238f444e86771fa63f565a681d89fa71ffc7998ace9fa30c7443d4fcf90562c42738c0070d6a1f2c1c68ad507160e247384fb181aa177a5fcc11b07022fe41c283390676176c23d80449ce32a045e885a514c228a453189e9083e108420e863106460fb41da88f103b2358444e88b51f62197433b87f11052238c5a68b17057a1ffc1e58b0902ae058439f8e71197e196405787e90ace26bc10382ab070a045c00c4bd18d5a1adc7a78ae48f972f443e58a450746224c3088a490d6e3c0a7e6cbc31f9718443138a749dcb1aec7bd8bed0cee3b943844fc98f9e0a623e5c6310f95391e014802700b204d205cc41f08420c8c35d86b70dfe239c5988c43121a24145a682bd0796058405c8e469f8f283478889fc9f8b094456447cb9ac219dc32e83ed113a38f420f842106462f146d6888f06aa39b47dd821519b6035450683cb1252372c14c8a110f96341a7e1c4ab0ef52f466b0865d17a23f0619183ed148a3dac2d28a551f670d5406a8f6897a30c8c5e28bd11ac219dc1f6889d1c7a107c210863106463ecc01d80050072223c7dd813711d20f2c37f8931116a1f2c14c4fb38c6239b66b086771c7a107c210832307da36b44478fbb042a2d3447483cb166224c435d829911c622d25e8cd610cee38f47d98bd113fa26f420f84211cd93ece19186b71f822f147d94fc1807e) (ReplayFast.packedGroup 6 0x252c4b5897b12f2241448a868103b625f445a83e9071a108419186fd093115e62808531915e3db440c8aec8a032bd47f98b0a89330d5c10f81330af2044400580bd0932220c28087c70fa214c2280c8010a0214c22a8c95b07ce15444bec0d52051256e56b8a47139e2b2c56486d11e4924e61298901861a09ba2a8c82f071a0c8c1ab821f0aa2240247acb131e762c2a39dd0031a1515462ab8551105e20cc1c6842106461bf447a873b1105240656b8a4720122b3a47ac6fd2056409a39dc32306ae087c10a83e907d61cec00588f51272256c4be88e9132e12644bf473b86460d5c10f821507d6245c39d8900a04f0c8c1ab821f07d20fac2c685db091a240405e813303b624444b5897b1f2a25fe340897e92030c8c1ab821f07d20fac4808681122e25ec7ca897f900214c248bc9031222409a480c97f130e240448b90278222076c0994c7b87d20fac1f3838d083e108419186fd18f60944473891503b6409c06a902915ae291c4e78ca7159540a6815901711522bd2813c357026608546174c7b916a20bc2a885570ab617cc2f6810b0b1a16648138ad7159631ec5695027871a1bf4813902906ae03542ef902b8d321a1457a5029842a087c46888cb132e23944a98801093214c2813c65d0d0225fc46582151f633ec41ab42b983de0ae414c502583e608925fcc5a317f1408e0718134a04335841f6889d0a5e0e344998421083e3c8c3628f8f17fd0e9e0f483a6a03f107c2108ce701723e3c3348ef48e7711b439d501d8cfa19ec79143a787420e9a80dc1e90e3d40662c78a8aa02f169434285de91ef062c0ed46cd91ee1b32685d0171a162bc280bcd6f11521a244eb4eef93be35bc58346298c522f0a6b7ceef0d3e35ba80ac6dd0db213ca5d8c4211761404e01c803d143a087c13950119f36087c52a500f94e640360f483a108b940267fd8af113ce32827fdcffb0e7e203c01980350ef1400e8049002a01700c401a89cf0d321792804c0a9015a050439250078d3240162d185de9e4b1a247924d6f9dde35bc2098de6a00702a40568722a0031a644544fff807e00ec2f842e384ee09cc171830c9ffb01844bc4faf86460fac7d74ffb97763fe620a8c0a9e7712ac39e87a51e753fde48a81da9feb187c7f9c6850b4a3efa59bc615166d3fc63c2887d0bd93fbe33c8fed87e2227a5e6c33917993fae4ab88e49fd30b1c44e4fe787de22727f2c7fb11393f8e39a82490f0d3dfe1ab85c904263dfa7f0c73711a13f262d1860f0bb507ee0fd8fc89b3b163c6ce4fdf871633227eec5a30b4a3ada7edc4ab0bc13f662cc85ec9f8f00a401583589f6f0fb46b08e3d113a19dc3ff8cda8f5f163c2f6462d8c5a1eba7cac38b0d6a3eda671cce30ca53dce40387729e931de450787ec9e4f16cc19d888a9e2f1e8c39e8f269d8f2c5c3958b089d4f0ce46fac74d1115372e19c8b729b1318f42908642944720bc5114d6581aa0d5c109821f1ee62c2a671c1c90cb1149e38485270e09310e0848134985f042c4668599110611cc2f64bcd84c20dfa5c7c195018e04025c2cf4f149128ae10a80e906ad24ce19189329447087c78b41b586460d541e383c501ba06d4617493387d638ca449c21506ad1ad619183eb19c518466fa85ee83b30294050870a81730e347124007800e02e455981d9154e2a943598663147a28144e2889f07e2123a1e4c3ef113a0af41e242518842107c59841d98172001c55982511542076451e8a05138a2a9c1e4865d0cee19e449988b9179a1074210841f1e220e8c799889315521844511889d147a28144e287ff0d69288e1f383ef08ba2d3461d8b31197e15240e186f89267197435686b70dfe2a8c3088b8f1b96224c08480d5071204f40998a6e8c4f1ffc50343c984a22a8451e8a05138a227c44d83ef07e20f2445c8bcd0842107c31386b5969a2cc43d48c6515550f2655386b71aca2a8a0ecc0b9155e001c1da8ab304a22a8451e8a05138a2a9c0ec83c9117222d44788421083e20a4247865d0cee1ad45988b4d07de22743f887ff0ff624ca35acab3116a20a445c841d154e225c2a48c4118ca156c41781d315562ab43a286b507ce22743f887e9059e106c0d08197197e288c37c8095039a37dc1584a238e8a28fc4e386e7178e099c3d085f914451ad63a28a3f138e117c18b831d178e1ad455185f3021237dc15887e9170a391428a8169011e03d40d346b58b4a1b9c0918653197e37dc28a8173011d123e45c841f0842227c44d87011ef60fbc2948b4e87932a1c3188a3d140a271435686bd0d761adc551848f0cba19dc33c8a2b116e1ad45988c2d169a0fbc44e82bd078a0f24195816094570e442d28a3d140a271420f8b31169a0fbc44e87ff0ff62aa4556873f0c1e28aa247c6b715461aec35e86ad147a28144e2889f11360f9c1f783f10fe2123c45b88290d6a2cc45a687fd0ff224ce5548fc715591ad641a8b7f1555123e3f886bb0d7a169451e8a05138a0ed420e841f16622d3429487fd0ff21c2c5548aad03a61cfc22f888b062e0c7419c833b05622d244d341d994de09445508a3d140a2714553848f0cee19e435a88b9116a108420f882903b22d341f7889d0fe21ffc3fd8aa9155a1cfc3f48a0f09561de2247c251154228f450289c5154e227c44d83ef07e224cc45c8421083e123a499ca6f0d6b))) (q (q (ReplayFast.packedGroup 6 0x275c7b548cf800e12641f6841d071628ac47a88ce94573dac56748cf8b16400c38d872503ce078c4d2838b024e0fb41918a2706aa035480b85e50bbe1274442858d0b4616a437d8e7b132215bc2b38df71d362c145d68b068a03001c20e88cf0a02403a511d00d1501275e1c4838d08ba07a454049a5806200d42f245018f6a162c8018611005e014428081e910f61c9418e869b0d2e01d248bc58319212006801858b0f6a13b4392887b10e220042b681e3062e0c7400c823c919f001c801812700a20e2c24c83ed1736084c4674501a006317c34d850091eb19746b048cf8b161ed4276873b10033d7443d88710eea0c5c2b6873f10b51cee3f8889c8933001c31480b8882b12342ed40b98646001c24c873b07ce02e458e838d0c3e2b5c664862b150502e619180b9082a35dc56a88011612298c4f58ca71ade2bcc7328b169003298c4f58c0a8a6312b44b440b987ce0c8c1c68f6b06aa14c407180b90c5629ea05cc53110320e3419183e706aa037405c8353042a2f14673841f0842104c452865d0d121afc6f389b11372275c77a86c5036114c61f3838d06460d4c10a8bc51ed60ed44008acf143a277c52a8a570c1a18847628adf14f62bb429885791169200647d86990d3a1a2435f89cf17bd1cee20f8421083a0c8c37e8917145a29944f68b1d0e760e3467386b50c3e2b5c0718cc910020d5c1dc8b0b042a233c47a89a504263d745898c650d92185457349a58fe2201c5158b18922f107419183b5134a288c48b8ad49447298c4f5860d0d323bf47628ae5115e2bcc2cb88191df62c224d2ca23134928ae41788b50aaa1f5a511c41f19ce200420e88a90e2e1a2435f845f063a379c5ed89de93df1fc44048f20934b107445486990e2e1a2435f89cf08be25fe18e8de68a632b3c576860d0d822b7a24cc41d0646001c24c853113d6298c58e891707ce2f7c34e85890e4a07a47ef8a80922f403454080e307162f6c6d58b088a63107419183b5071a14c41f38cc9122e2a0c4bec1e90742118416a841b034a24e62c58724922f0c8c1c683e719923dac49c900313be29ec209891703d2379c4adc5890e4924e68018323071a0f9c66488fb0d3a245e5ef802f006226fc0f483a102a923ee40c88a48a630e3420e83230a623dac664873b17b622ae8068a7a8a630e3420f8421083a0c8c37e83eb07d220042988a2d13da2c2c39d80e306ae0854467865d115523d679182510a563b6c2e248cf81c63e0466985c31db6245a455c41d0e76038c1918357042a084c53389ef0a023d7458988ab116a1ab42c5871a915727b45328a2d064620ac4198b191e46094439f8edb1d763dfa280c50118bd14c620f83e9100214c2280c1e70a0120061c683230ea2087c5e283572026037403f88cf1106248c49a872f0e5224e2298d00307760fa41f585310d5a2f6c4ee8a1d13be29547778ca7196a311457688af0b221b1432e8f2309ea1902340c31d08bd14c61dd841d11521974344855115da206429845518b2218f2298c9d71001126624c89eb14c62c746018ad48933001c1c684990d5a14c456b8a47139e32d462285511ed6302c56746658b121c6a2a8cad707ce0fac1f483b90aa22b3c4e78a47139a283452288b3194e35bc5658ad30d8a3dbc7914551939e291c4e68a0d148a108420e8ffb19422b4c56588af0d8a379c18e845f0e3221ec3d18f4715a114c61c685311ed61f44585838d06460d5406a901715ea1b0457385a31fb514c61c6841d06460f9c29885510cca087c1ab8f9b20021cec06b832306ae035480b8af50d8a1b041288ae71f06168c6ac466587ce40045338b0b0cca1cea24cc499137202745328c03148912661c6841d000e12647b5868115ae291c4e78acf10323fe4400c8af1bce0c7422f87191a451a0620e8007076a1a043e889ef10022a0c0f483a108c20b5420d869b01f61c9438f8bf9202e053c2c181170df520061c68f6b1616299c332c1270cc91f46805900318051a0620e868120021cee8068a828d03049c1c68f6b2002299c585866580a218462c58bbe8af3165c2f785ed185e156c128449986460f9c29884990aa30e345e24531945a4004506450188be21b43924499883a0f9c24c900f116a0eec1f483eb071a0c8c280853104a23c8c47d8d890b3e16740748893119914c6414838d106620bc2ab86430c7e163432e8579043e3ec2280c41d07ce126480788b507d20fac1c684210646199481585010aa2288c81485311ac9154620f842111b2269445a83e907d60f9c1c688371ece1542280c3e9083e10841f583e70a0222d4415841f0842239c4828f531762002c2cc86108a0323644d288b5106e1cec7b385008ccb22d41f3838d08420c8c417855b0cca154410f835701aa1cec57383a7150519961f5838d06463d4c2f68903120a166c2cc88fb1456234a2bcc8f50cca3cec78e455192b640ac2bc4499916a0ee41dd83e907d6107c21083230932154434082511e4623644d28d8910fa167c2ce88cd042a07f4709883709ea1f64297863e8d0322d441483bb07ce1084419882f0aae190c31f858d0b3e167432e868101aa177c56b8ad115a620243a288aa8d030fac1c683230dfa0d5c10a88cd122d15462cb85ed0c8618f42ad85211e45126645a83e907d60f9c20f84210dfa31ec4ad855104a23c8c46c88e712aa) (ReplayFast.packedGroup 6 0x16444c4868913b6005400980111ef60c8445189df13ce1cac44185930b2a3a143ae8cf10b7a37841cf89c29bc326e44d88015002600940088dbd042e08744e38f89119a0eac4bb89a103af15dc0eb870a9147221c01a80150026004401987790fe2206444d89fa8f97197400a8013002201ac19089b9136200946f08e2b13f61a3c7b78699131222e445a89db05e61f2c3f888a31e2620244f3872b105e220c7a5859f0e0a074c0d6845f16620c7c466898f042e1d723e5c015002600444588389114e387c1ae89cb134e0e7c3e54e2b9112373c32e80150026004444380350066226c44f87f105921de44ef87f30ffa26a47928f8f1c5622d27c7c8891b9e197444389b91362009441488b305e61f9c2788f8f13b61c147bd88f1035a2d3a7c7c65d002a004c008860d0d0a274c4c485970c753c964448dcf002a004c00888b91c5738ac306868513a61b044c44e2b9112373c00a80130022276c35b860f004537864448dcf0cba0054009801100d6107422588b9116e3dbc41489fb11361fc443b84e310e501ae00a80130022222401a8031065e269c03589ff0bc619746f089fb1ac23c926f0c013002a0044197806b13fe37844f98035006222242f1865d1ede1a644ed88b90e0a10740e9846108ba0c7c2008007139537862188011002a004c19088c11186210c4258849107a265404d89e70e6201b637786eb13a637044c4406b9bc227cc03584311182230c425884910c238ac04d406b9bc227cc2db806d00d530662188c0480db01a403688a5183210c464d88c11f1e212c35286eb013501ae7fc8887006a00cc3bc89df1bc227cc0098011002a0cbc4d38bcf135e01ac0348ff3071a270c18f83370862106c22d4ff386420d4c10f8ff29ff337844f980130022005419789a707ce229c4fd83ed131a10ac6ec88c11186117442481c30135343e10f8d0e9bc300540098011179e26bc19789a71bc20e347f9c9c31f8f1f047a94de19bc21f040098011002a0cbc4d38321110e00d4019898f1f8e0f9c1a9821f13be1de43f88819113a27ea7e3c0130022005419789a71bc2263c1908fc71342038c1ab821f0f6a277a7e3c0130022005419789a71bc2263c7e3846311623fca7e3c321110e26c401a802500660c2c435877913be087c1ab827701c6037403f88831f0623740254de18026004400a832f134e0c844438031005e37844ef8f53131e087c1a9835707ce038c4df8fc703d211741bc814a9f8f0054009801111623f1c4d34ff383d23f1e3e58f249ea700bc0198f529f63073c0e483e0983301a40368b7118321ba43524f8f9182230c42588490dc2026a7bfccc913413dbe44480350062005400980110bc61a3c34c89890d66276a7b6c72d0e5e232a7b3cc9b13e53d4e18f828c9e8f1ca43ad4f3d865e271a79dc42b11853c9619b898c9e431e240868e129e3b039478cc4931dfb12445a24ef589e218ea777c5670cb13b76018802f03be045c0a54ec58c1a401275dc2211a1d399644185f10bde0c9c19284670ab23b72409c813102201d26bbc0fd06d93596038806f104d1216242855f09a1356625a84b71665105e20b841900e92e6645388a5082e10645cc4bfd914e22943ba81a517f9342e07185c4996b11ec2684ca1843e2a72648c3df059e0f92174c2e903ea0a5a63dc2390ee9313e3ae8c2f90fe0d4a60bc43b07b9302e28f849497ff294c00c801713f12d0e10c8b428a3b1d1428e4bf987e61ffc44e4b938e5e0c94441439d873a0dfa515c03f169a233a4f7c3ed06a925fe1d58c7692fb1d1c3a489a8919f15640dd8b309003035c19383548fa3177c2f081a5182d1db67558b928c231db43b785468a030e2c191858b0a0218440718dab20062c2c4ef88b9116e1ab4414871b196a3c646f346118b16400c3088ad7139e2b3c10f89ef117222dc35688290e3625fc43b46118b160e2c191888f0d6a1f444008611200228b2400d0031616277c34c88af189e1c923e8c3e71b5a087c3e88b0a8c23162c5e2900114ca22e445b8c350d5a1c6c81586c10d8e3cf457345018b16400c3da861109de123401a84a90a022b5c07185c911721974356871a8a0320645ef88af12fe21ea24cc49907da001c2808801119e18ac5fc48cf919e2c241c58a26919f0fb437e8bbf19ce277450e8a552042407c51588ce900320044be862b1501275e00c801b008525f61f683231fbe2b5430689d69003107c21088011816233e315861f14e520061f6889d0fe20c8c7e38ce7071a1bf4664858b0c3e1ed44388a45141a20a481088b48a03200400383b50932225c28083ed083a233c4be8bf8919f200424c8bff119d288e0f4815491571b14632450189320fb419180070a0222ac7ef841d1446107c2108c0b8c563584334832307da3f1c4fe8a351f1d22ae280849907da1074003880117fe22aa400c499000e400c2c583ed1ac2227432e87f10e4a07a4028880097ff0fb42bcc3231fbd140624c80070af214025fcca8114f62efe1c68f6a94570fb41c5861f145515e620e85790c3e403a2bcc3ed06461bf41c5861f15aa291450689cd19ce408430a8d61113a1ad45cd88b515922ffc10a857893af275c5724bb190761e6a4ebc38b0d6a35841f68b9b042622744478a61145227a43f8852f1eba3c8c7d68b108a03001c24c83ed083a140446788ab9156)) (q (ReplayFast.packedGroup 6 0xdfc09286010db2139c04d871505ee11824f3cedd1822288c4f34c1180d610c464d837f11820c1460849e793b6004c00880151f1201ac4f989e70702042408d89d31e7207e44c4904fa05a27fa619c43118654026182904e9b47004400980151e72262481689fb00d641cc6d1898d0cba10948045073802a004c0088f39131240b46d188f513f53ce62cb8f38a0830dfc1c1903b885e0492819c82b116d3eae4d88025064e0c944654f398d8217ba5a8c58310e1270e36088b8934b165c35785ee8f7f005400980110f7e27fc79c89af07123a044d3838f137e189417489df002a004c00887bf13fe3ce44d78fab132a0e2474089a7071a270c394802f00660e3c4df831f0506091c3c484b12066276c01a803102aa26940e9865d16a21c2a7d5c389002a004c00887bf13fe3ce44d78e81134e0e344e1838f137e40cc0358fab1bf140ce31090329e730e2400a801300223a044d38f111e713eae21889e69e7326841c590411385279e21289cb13b6279c00347cb9182004c3e5903a982315bc04d49eb8ce6349a3dfc013002200541c48c1113d63a044d387bf131e0e2c79c47bf982227ac3df83891ea53a060358e80982341cc4ed9079137e3eac1c4801300220054019806b00620da44d3838d138632344f3cedd00d601a400a8013002210742188425085a27cc0bc809b117230a445b86b30046262408d8c110706279c12f882b13293eae83c89bf07120054009801120f6269c1c689c320ee27ec20089cb064641fc0178033088e3eac1be8282a0ff0ba44ef806b002a004c0088df90702265408d872913a641f62c78882a0f70f9c00a801300223e2483a89faa0f30e240358031002a004c0088033071e271c7c4836913f641de1f390758ce6227a839c38900d600c400a8013002200cc51189a1071e0dbc4e350718b1e17c2511c62b144541be329906d8ade1f9a835c1ad035e22e2834c0e320a9419e1d090658236307261ec11b0c2e30f2831c30304d140ee182826885d300d401982e92075417e12383869eef0c9c4414a4f84d20e1a174c01500260044527898f006a00cc82f89a71eee3f8c83187270e7e1e143c389e705d21ed43bd42e9802a004c00887f1103227ec44d889d07da1f4c1f983f50aa611bc1745063806a00cc3da877685d314841744f77905241947bb9062a0cb20a439f906393ce20ac66f89f2a0c30f9c2008dad1395417e035803100660e5c1b7505d8cba226a527c39f0f6e3d4a174c9b9136200944728cdb1252331417487db09f623441938a4e8a9f1c2c2a785769eef00d40198f76a0b71b7c45f4cd983a6336282cc6510fd5415e334889e9e1b3c3407350558b2219a42e150538f0617b2061c0dd01853f363098fcca0a30ab41f248578ab21e123e5c8570f95413e17e87e8a09b0acc1f14fb984363ee2825c72d11a1412601a80310c1a168c2ee5047919a233a822c30107c9410e09981d30e3d41063df8f52a07f0f9c32e889ea07b20bc476503b93c61e8c65450398022004c00a8f5f13f540de3fe8f3f206b14ac44d50338762288a818c035005e162c30a84eea05f273c0088015002626242c8865d19a140b601a80310d1e40ae2d285e2a0531acc45c863d083a055c1ef502781c626e40128cd10b8a0644295902187f2235c4a3501f8eae220a6e7c5a31b9d288e018802f144511161b7844506e1403e2ab900b88d213ea804cd7507bd3eae018802f089211140a546b98d723eaa6d1c5a51b45401646b894707ed400637588c29ff31b844614ff381c627ba7c7c40107b93e26035803100663dfe20883709edf0fec1ee4e37884238da79ec0150026004432e8689131216442e14d0f8322063468c47cb90b2026a2dec3ed11390dd612d842d07090d76289809a80db0ab43f4406b80d60054009801106420d744f983751086212c424883d132a026c4f38731086a01b4461437586ea23021aec06b0712005400980110642222444389b9136200d4012803306ba368c4e787cb13f63dbc3bc89df0b7a270c1d483b1134e26845fc80e31c6a0d5c79e82190cf63e222dec9df07120c842de88831e26343c33e867b0e5e1cb41c48321137226c401288990ffe1d543a98cdb06a6171446589c701b20eac4df4f139c56226a2dec3211f1e226c44f87ff0ffa3dfc3ac85bd1e253dfe43e89b9136200942e4875f031a3dfa7c7c87d137226c4012867b0cfa16e43ad875f0ffe3dfe10b8cf89edf005400980110642221c4dc89b1006a00940198f6f13be1ddc40387b70f46279c4c789951a0a1cc441587850496092444188b7116a3b6c4674f6f802a004c00889fb07121fc444e889b032219ec1908f3d1a1e263a79ec389137226c400a8013004a00441d483b1134e26845fc80e319b60d5c10c8f6311063c963ab85c49a1f0c8479e8f3f043e228e2df83568f970d7400a8013002201ac62e88a5134e1fc440c880913be279c1cf8d0f131d0d7632e8015002600440358321137226c401287cb139e228c4ef835d13f6226c44f82c90ffa38ac79287590b9206341a88cdb138e3d8c1d48217131d3c960358389064201fc789c3571e793a1641d8fa89c57220c3a985c09bc30d5c3ac85c886bb0054009801100d60e243e589cf0642378445383e706ba269c1d08f7e9bc3197400a80130022228c4ef83210fe220244f3872b1106) (ReplayFast.packedGroup 6 0x54009801106ee27fc01282e913be088401787bf002a004c00883a3073e26bc4c78ce7131a01a45fc89fa80d310940358069002240b420089bb02f607140de8387048e2f9413743bb838a04921aec1c502f5026e42f872080631eb462640258022005400982e913be00c44f1802f0f7e26c4012839f131e087c04d835b06a636b443f8881131a1d743af87f106ba33ec4d4874510761eac7d4879b13a6091c732812b04e50d760098015002227ec20084d681371efc00a8013002200bc17489df073e263c10f837713fe26e4012809b06ae037c06b835d10fa1d743af852d08d6388a1aec01500260044017839f131e0d744f38011002a004c4fd902d13120ba44ef821f00d626e44d880251e7e1d74393872f0e5a2354468894911ca0fe4295851f1116190431d85a307761ab44e989c31ecd0d763df80150026004401782e913be0e7c4c7821f0062278c4dc89b1004a289c4c6842506ba1d74397872d206e2d121aec011002a004c17489df144e26341f3806b0fe222643f989a907be0f7441d874502ae0ab43f384f10c8226240ba835c81370f9c00a8013002200bc17489df073e263c10f803113c601ac4dc802510fe2204191875d0ebe26343f8852d084a135c44c87f307ea26a41ef83dd19b620ec3a28157055a3eac23486411d2e262426281750135135e00980150022229c4fd437785d2277c01787bf002a004c00880e3073e263c10f835706b621fc44083230eba170c1648899204d0b9e2cb8db4806b162c273403185d2277c394877d005e1efc0358069002a004c00883a3072e0e841cf89a71342263c6de8501004600c41738989006a2634212837702f626ec1ef89fb07ce227c32e8caf0cd241244ff437780d6004c04a8123149d00d64f988ab002a004c008898f134e126401a83698d8e22e2173c015002600440178397134e0e844d082e913be0e7c4c7821f0e521efc6de836905ce0054009801113f640b44e780e306ae0d6c4408323204d0b9e00880150026140401185ab0f7e00bc1cb89a7073e263c17489df0e5236f43f8806b144e1fcc4c689a9084a0b9c156884106ee41641f242e780220054009802f072e269c1cf898f05d2277c3df8a27131a109428080230efa01ac13482e702460e1a1bbc425055a210418b830910ee0ddc26b42e780220054009802f072e269c1cf898f05d2277c1d187bf144e263421287291b7a1404011803113e60e844d0877d00d609a404d83870a920424173906b0266038c6e7403188620ba44ef80150026004401889fb0fe62d744d44501802a004c008802f072e269c1cf83a11342179c28089f30f96272c4c449e787ce40e23e5c431200210c4008806b024a1f2c1c349cb88620ba44ef87290b2e2e4c441832713b617bc08689ca93b710c435688c293971df403589b91362004c01285ef0bda04246ac838705c209a2280c2e913be00540098011005e0e5c4d383a1134226e44d880250a0222e445a82f3139626242cb8f39172617b4086810b1ab1272e17489df002a004c008802f07460e5c4d383a113420e7c4c7821f0e521efc6de8fad0a022f5429689b9004a0b9c1b4810d20d617cc69d8133096a224624a80df1fd5140600a8013002200bc1d183970f7e0e7c1d089a10d921b04365898905cf0ba44ef80150026004439489a7131e36f410f89b9136200d41b482e70f0e22dc125894c86d30ba44ef8015002600441648bf906b627ec071904e85cf26e44d88835166225ec41582e913be087c5ea852d004a3d94402827d87ea037c1ad4035916200540098011135e0ba44ef898f134e26e44d8802509321ad46738f65116d00c617489df043e35243f89061114d00be035802f182227ca017cfc7002a004c008898f005e1efc17489df00d600c43d589950e523a044d38a271b7a26343f8842506fe091c134827d060a0bdc4ed858b10ed00ce8048268806300bc3df806b002a004c0088033006a2634212803106fe269c123827d1446276a019c02f0f7e0ba44ef806b002a004c0088035131a109460e837f048e00c44d3821f04fa09bc4ed830b206204940f18460806301ac018803307f60da213ec2e913be26e4012821f206e2fe471e826f11d224dc18682e705ca22da05cc67319a500d601782e913be1efc5138e81138d00be3df82e913be00bc00a8013002227ec7c489a71e7a27cc13e889113ce268401a89cb06463d4c4c78007043e02e428083570c3e038c4e740359e7a27cc4f38425183a26ec20081c5006a30ec22e427d9e7a27cc7c487bf13ce3b744ed8da304fa10944e587c1000d09f603481eb1e7a0054008801313423e244d3806b07020dfc0928d71139609f46e7c9ff0c1e373a6b8c40108b909f61918007199209f46b84da39e7a27cc0098011002a3e244d3806b085e0e040848123038a274c6d181f9139d3cf60358c118862326c60881cd07013b763df89e705d2277c0098011002a3e244d3806b006a10bc0f1837f08ba11841f3840104fa272c7b5898e806b0054008801313420ba44ef8f89134e1efc01a861f0c2a273c4e981250b1e038c60e85c513960c8c80f8356806b0054008801313423e244d387bf00d600c401a8edd070204240929007139e038c79e90429dbb004c00880151f12269c216809b0afe1c6c34c8689205d00d63568c2500d600d401780110702))))) (q (q (q (ReplayFast.packedGroup 6 0x1d344c28a570fe21ab4393875b113612346998d4b1496291c75e861f1786294a2fcc0ad014e1d043da876b09d213bc2fc8e908f67019403387450e7a209a083c7b31aae221405680ab0f6a35e46a581069af3355c3da905914ad041e52385db0bc635e408350599ac6226a7fec1871b573ff42bb4d4b8116022404686730cd2294c36a8ef69a67022c044808d0dca1b6c77b866314a52f0e2958885013a022c04489b7011a19cc33c8a47092a178c07b895d178e2fe403047b389021234442872700ce1ecc52b8da91aae1f042708a3b0bbe1d6c3af87f3043e297c51f874d01ee26123d9c7671aad1866334889a8baf175c52b87b3015a02ac43c85d714ae1cf439f808b011a352c42d45d79786188c2eb8751178602b405380671b5218643de8d328baf1c9c3a287a919c2175a699cd33090e13a26d4c481095d35ee0bb86589ac702b405587f10fe635ea6aac0ab0152335266cc3231ac52ef632a8ef691270c944494b99917210740848bf08ba712343b9447f891a320444d4415871a36aa203c40714b61eac20384151a9a11fc52b80ad0156029c27684ef096212342f6887d116a20a43ad87f110e911fe05680a90d5a1adc38e8a52882b101c52d80ad014e1e945de84ed09de291c258848d0b1e02b405485ed0d5a1adc529871d0cba1702203c0ad014e1054203847f148e163c2f684b10f6a13b2203ca57080e400c32e837b14a61ae4533447f8efa179c3da8da8882b1adc5298089011602343608ef701521ab4056871d0d0a291c2c7868914ce197436486cb13ee02744db85c1091a35542e1889b113e063429682c9169a2cc441a878b05de22da203d00314a61adc52b900314a6179c458808d01121be42038a3708fe105405480a70b1a2e642f78d550212174c66c44158e5210543af90590efa179c830c21f14761f046d4440794ae22c42f38089011a294c37c847f20c241cc20a81270e5227dc04e808b011226dc046875b0ebe1fc4163907b1dee101c5338d0711e21ff47d68835210301845a68979166241fe8358b238aee1c22203c06500ce22b465f8b23080e2e3a83dc72913ee02744db859713863ce469e88830bda0bcc086810b03e2356223fc08b011202340338a470b1e17b46aa848d095e330c2e0847f0cbe41e63298ef6a0e7177c830c9f7013a022c04489b7011a16342d485a50b4e2e642f789851dee043408581ed138634f41798d588d731adc4fb809d136e23c444d8d071f5a30a43ff87fd106a1ae45a75059947e413e07e85dea0931d7c43f8356996b13b465a84eea08f12346aa48119022128c3f3856d0915410e2129041032a2cea820c39706d940e618f8872a0630e0c8318380a05f007c081502d855e1fb280ac36f06d6068480a50278806101403a501f86661d0c1b7836b0eea1ddc0d08543202b0b7403a4f0f85e61adc0fc858f036e3c3c2f650098d6e22d42f6855b09753c867f885ed0be620cc43e85990b363c820f9c2c70696018466d888313361d540f988030e6e232a800c7430ef13fae2a281a500e90ad62ce82b49fb3064c0bd4fd38d6634f42e084930aa222e47bd870103660bcc5a04fc79f8e1a7c6f28c450812229a761c6430c7606cc0c28ec29f8f22a4452840b18893eae2c5861f0e353e763d6825d0f353e461f683f31277108c49d8cda9f1321646e84f6b805a00ac3b14f6780c2266c4014f538eaa30ba777c5a51dde32fa79ec0cf1cf5268651b80190036005c4d04edd91124102242c4ef090a13aa065c36f019636d275ec4671fb12e660458089011a16342d285ed0d5e3bda008c01117311db6008876c882f004420b4ead802240524ebc01113ad204e00888129d47004475e4bfd80222ff23e8c0110fa137ce0088df2904b00444124e9d80223f4a74dc0111f2113ce00884f29d2700447ce4e8180223a8a73fc0111d3939960088eac812300440484e63802239fa722c0111d35023e008808e808700440214c0f8022303a049c0110125011600880449bd3004474940478022011a517c011145d30e60088c389bcf00446f44c5f8022317a6f2c0111bcd2d560088b549b9f00447224db58022379265ec011197931160088c44980700446014bdf80222f7a653c011194d2d5e0088b56971700445c54075802201d259fc011167d368e0d2819907c135c636088b49adf18940804cd98c4a0532657c5350a2d3046008898518052f960cb817897971a644524b43859a0ac2527c411033e22a24f1c41113c6208445349e38822278c4544a238336117a4f1c01113c60ea44c28ca7131210446f489ff0b22229c4048c45103226a40d18991047e1cac5e5837093e7067c0f549e7833205ea4f1c9850822278c18f831d114e004462288191ce6068c45449e38022104461c846293bf1d143d049d3802235ba4e7c49309222d0a4e5c87f016a22d445b87850f0e119c0fb82ef208d271e5db84ff896a11e627f847893631ca426b83770f9626c24dfc58b0f5613a24dcc5f10ab217ba1bbcb97140e0dda4d8ce13166209bc1618b4c8f97092c7cb87868f7f04342f781af026514062f78cd90265135e10e8377842e2d12174c39f084a398a035c011008a010c19083231b662632034c219064a0d5a017c431004b0e7c1c2401582460e02008c02f00220e844df40138e8a21440364011805e00441cb89c68023) (q (ReplayFast.packedGroup 6 0x16cc5b34985891a3202470ca4b0c2a400a3eec10306e11ece28a86528d7f400c3ee8a630d7e23843158a368d7f261435f88a919ee295c35f88a907ce1ecc3f88c4f101233824c2c8190f651f863d38b268fbb1ecc6cc88091a5a295a3d9c8a50d7f1a2435f44878fd2297a083c21f178d019e2438a5b0e8a041c52b8ce10e4e1d740338a67020e0dec6794487820e295c0338a6706f6121a35cc36f018a36d22fcc38f1992038c63345d78b223cd2243c8a50fe2202413fcce1172d07ce24384d082830e1c13f8380820f019c53387b5015a02ac40c887a80cf07cc3a18741130a041c0a086bf110a019c046873f0a32196c0638d831486197444380ad0156227c44d8d6107ce1fc451f83710ed221ea0f9c10706be175c0f98a470cba163c52d8a5700ce018c44b86ab0b8236a405680a70bce02346c28a5f0e961344273862b146e334451f85c301aa1f844438065113e226c1f3875906e21ecc11f45d78efa1cf46a641f3820e0d7c2f3808d0d7e1a145298a5b03e6295c3a084d1015a029c25587b509d107ce083835f0cba1ae482c8a6a829b05dc1f14107910a07cc2eb8a470bb6041c2fc8a57090212340a6872701160224046875f0eb61fcc52f87450e9a261406280f70c0a41845e345f9910a3efa2ebc14d01aa041c442808b0112023403385d70e7e1d0428c86531779175e08380a9015a07cc38e8a530ce6053406a85c3029a041c05480ad03e61c7452986730b6e295c442808b011202342c8889b1dee1fcc32a8a5f0fba386a0a6c14d146e041c05480ad03e61c7452988850bbe291c339808b0112023403385f91496163c2e180e3147e17043f08bc319ba1cfc2eb851920f133760f98bc3091a02b405387dd1a7e1d3a5e1c48d015a029c24384e68bf3041c0f988850c06121c302814d146e02a4056871d14a6177c52386730116022404687e1130a033432a8ef70b22175c44d8cd114ae1fcc51f87dd14bd053608380a9015a07cc38e8a53110a177c5238673014e053408481130bf2292c3018487130a1f863a1874d1b3e295a2fcc58f0be2411c69341f3820e22140458089011a019c0f9873f0e821d0c28c89850ca63bdc2fc8a4b0fc228dc5e18a4701e23da25e1c5970e821d0c4c280af0e7e297c39e8a5b013a26dc33485c3175a349c82b889b0a5a343c1a487fb1e1927be06a90548fc30224045808d110a041c03381f30e7e1d0428c86531dee17e452585970e7a296c3a1898500ca0acc52f88870bae291c5d684ab0bc6031c07b8bc70646290c21283e48bf30224045808d110a041c03381f30e7e1d0428c86531dee186c51b85d70c1e291a2ebc5910cd21cf452d88870e4e02b405585c301aa038c51f85c120ae226c29683e705921fc41b88769047221d451d88291fc61e142338cec83e7041c045808900ca023452b85f90e8a1d343a58a5b130a02bc2eb83890fc22f1c1218bc319ba291c6bc81f31496186c51b80e320aa3bdc6998a43064627ba0f9cbf91a12038c0f94d798cf6355e3fe889a83e72fe468480e50b1e27dc04e89b703e612444e787b31f4228ea0f9c0e50e4e27dc04e89b70eb607cc3af4d098b1e27dc04e89b700d234642e2867d0cf63bf266ec08d011602243f08bc700ca17e43a682431786295c3a28a5b0bae0e245fc874b130a02bc08388850e4e178c06a80c7018a01a465f8ef70c1e292c2cb88830646290c66e87fd0cda226a66ec8870e4e165c66e87890bda091c3608387087629aa66ec9f7013a26dc25a88cb0c3e336c71e8a529787295c2fc874514b61c9c05680ab014e12343ad875f09c21fc410f8a3b19ba21d23f0ca570bf21d2c3a68985110a1c9c05680ab17861f742f1848d0eb6138430f860f0fe2294c5258875105220f468447dd8e961d344c28bc30bae041c4438885015a02ac045808900ca023452383a9047e0dc41f390571dee194c3ee87e110ed34ce4428b668f671c9c05680ab014e1d743f88d328baf295c3a28a5b0e961d344c288870e4e02b405580a70bae1ecc5e1836f04261d743af87f1091a34ce3e084e91aba21d25e1c107110a022c044808d01aa031c07b8655148e2ef682a8ef68f67041c4438885011602240468a1f1436291c06a80c720aa2ef22ebca570bae298c3a28a5b0e961d344c280af0f8a221c442872701160224032808d178e090c3d987fd0ffe2f0c51d8269071a289c10f875f0f96123468e89290922291c2f180c5070524a64db809d11ca27dc494824911a134761fa8e4106b524a64fb809d136e239466d88d112520c9414d81fc978702ac05387c105191ece3a28a5b0e961d344c280af020e221439389f70156029c04e808b011226dc046889b0eba1d6c6a48221043212342958a3b0506091c3c484671196336c33e866f148e3bdc2f180c70ca917e652b87271785041e39381070bf2295c3d987451787297c6708d1c8f67041c53585f914ae1ab405680ab14b622d445c8c65105220ac52f87b310ed1f7e443839f07011ece20e88870e4e27dc04e89b70fe21f7c44d889d0eb61d741f38191058a14ac1ee8f23148517e653586ad116a1cf439f8da4820f225c0328067020e1fc43d985f9104e1d343a587dd130a2f0c8018d571a66226a6abc885015a029c044808d00ce134437984e70cb236a406385de9787041c44b806700ca1ecc2fc88270e96) (ReplayFast.packedGroup 6 0xc8c7f94d838142364a6b6c5a71d65358e4f08f548a63206c2984d558b463a7223bc4771dc135362b78e989a1b1cc46864d33908e3e72467c03f119d34c63a48e9e9a5f1d3481649df909a277a1bac39f06e933f63069006981711a46054c17866e305a0fdc2bd03f509b617e826c968708045a1497d8e8a25f2679c4eb0abe13ba66cc0630032005c00d89949927324c66b43bb819a0eea66bc063002e006c00c8a2e988f2a6412f8b109697018c62344f3803213ca535cad7164207e457340ad847a1de2055c4011151019e3398cd080c7018c05680ab00ce21ea533c39708620dfa52bc0d506d9018e03187b514ad298e00e82331b69296e19e888a94a71acc3318700949707fc3ce4a47866e10ec1bf4a438d6e17ca51dc32f02360e6c1c14a3782360e8447549f7803a0402033c06314ae1fc440c8066936f0cbc6da86b9003a40c2033c06714cd26760ff877681531aec632408d81fa0ebc1b7408b87520daa044c2c5058209ba033c0a900ce222c0458089011a0cdc1978a43127716f45e340a98152226a494c33718f92246100823e8d7f0abc3f4427f84ae0dfa06fc01d020902a635f8a530116022404686730cc634cc523406381be299c0318a6b011602240468d63015209fc5e340a981be299c0318a6b1ac602ac054889d07ce340a1bdc83d1af909fe2de88911139037e06f875106f6018c5358a5b1a5e33cc13f489194860f9c6aa4407803a101a243c01d0412101e0ff8db486bf008425740df80c63064535409d886232da042c843191d018e046808b01120d7c5e38d8314c602744db8407146e0e3c0318a3b043e021443e88811b7a1d7c1a983571a9e0b24296846b112102160428a5b011a022c044835f178e018c51d80df14ce121c43f899d1b79121e4db809d1b06298c046808b01120d7c5e386bf14a6101c51b838f01be299c5fc8e3d00c628ec81b88e51726087c4fb83571106035c82540df8ea202146a68d8314c60234045808906be2f1c35f8a531162018c0038a431476087c2038a37071e27dc4db840101be0d5c6a780d501ae291c67e88ad1b7a3d442f1872d1f06168c4b090091495037e046808b01120d7c5e386bf1162018c0038a43080202ac0548cd908bd0216046808b01120d7c5e386bf1162018c0038a4314761d446a487f1010a299c1bd80a7880222ba042c085011a022c044835f178e018c51d8d49043e2f542968729080e28dc35f8a5313ee02744db8e3d17f22e4c4418cdb00c20c9c465897908ce1e144198cd71ec90216046808b01120d7c5e380631476352410f8d8314c62f542968407146e0e3c39487cb0d7e22c4003888108d60d4c1ab83e70592037c06b892919fa1fcc5334063811a022c044835f178e1afc529875113ee02744db8085076a0c8c71b893b090e1ca4441858d00c6299c7db806598ce23b2031c39f015602a46b6837b0d7e294c05580a7011602240328063011a1ab435b86b314963bdc32a8179003a048412186050c16136c146448794b602ac053848692771afc52980ab014e1aec6328a5b090f1eb465d4085811a022c044835f178e1afc529809d136e290c5a58a671c7a2fe42438083010a30d47bd86771275121e046808b01120d7c5e386bf14a6101c51b8b4b14ce2fe471e89f7013a26dc24387fd00c22d344bc839f084a0cdc6fc8a5b18ce2cc466bc1d50d7a2c8a633c835116e0bbc69f4487913a0f9c2434b4b8802121e05580a9073e335a203c407090e292c30d8d30890f291c046808b01120d7c5e386bf14a61adc2c78d3b185222d46118487036e0bcc1918c66890f163c35f8a530d6e27dc04e8c29116a220c394872b1e1d101e31280a9014e101c5d18a4a86bf2d2c5238da514ce1afc529806701160224046835f0cc63bdc2d28d8c86bf3694533889f07ce0e5c5a58a471b4a299c35f8a53116202ac054808b0112018c0468459083a0cbc61488b906da0d7c35686b31fba03dc2438ef702f21952243c6bf14a6022c044808d083a22dc61488b91052292c35686b31dee16ac32a83db00ce226c6c287f1090d2d2e35f8da514ce294c3398b4a9b4b1d441bd8c5c99fb1d441bd8cfc9b3f007c0804d999c5e17026c1cd83074602ac05489cb08c1360e05680ab10521ef443c4d798a5e14a43854d4b87360daa6a0c23f06d534fe39487869a67169477b439d865e0e72696c7f30e5633ec684c75d07ce084c1b54cf78cc63612676c1ff047d338619b8c9e99bb0a3414581ff048532060bb8cbe98cf27dc04e894c8d7f1afc523861f20052f0e45c81b70bdd2d2e05680ab01522d2a5dec8291397107445b49858cfa227a475c3811dce0e1235fc6bf0c56400a386c6ad0862231235fc70d14d6276c35f48e19e26125a35fc70d14d623842c78a37015a02a42f781090d7e1c8432e8d408d7f1c345358a3711c21afc5338d4b1a811c36470858f146e1afc53389f7015a02ac054809d136e261439086ad117222d441482f310ee21e43f887ab0e1a1f043da8a5b1476295c4418c230eba189c6a4889b164e17bc10b901d010e042c475498591c2163c35f8a670cba27dc05680ab013a26dc2e185c1113626143f88a5b10f621dc38688291396220a4c2c77d00ce19746a6889b0b821e944c24b67840e0f924c5c5b111151b3e46c898b0d9d2c9e08686cb0bdd297e1cf8df8947f))) (q (q (ReplayFast.packedGroup 6 0x2b6c2d485a70046222442983e520b605ec7548ae7038a06f444f865d0cc62b742e581ff070d172e62f88850ef2172c38f4853910a323a1aec5a315d216a42d380230b4a2224442835d10a60f74647c20105463a02429c41d116e20a442983e3038e05ea1aec5a315d216a42d3802311122214037835d083a22dc45c88290d5a3f7484e885307c6071c0c98bd310c710dc00c4853855e081c571903310a50d762d185a515b616a42d38023111222141ee83df1c2a0aa415782010332059c0c98ae30032323c573835d15ba2f4c2b78862991f206464748638d5a15ac45a87a110562b821aec8890b1a198c81442318b461b1456f85a90b4e008c2d28adb111216341ae8231217601d421d83dd07be0aa40ab819902ce02ac00c8ae71092231c35686df1cce18f2429d08915c108c621d83e70b461b1456f835d0b52169c01185a515b622244428231081606940cb819d15ce0f9444e889f04021fc433187790eea2b742e588c110c61c92118c02318be01d44298231059e2b8c7ae821107ca2b841238ea90e62382c3c3435d8b4616a42d380230b4a2224442807100e63a040ff820108760e1c1ae83e4a17701bc15183dd07c610fc0bd4853855e1fa469788530a2d3f661ff83fd00e938863d28c92991f22143bc84ad0b9e22b44f3c40b081201d2362c5a31c422ba42d28adb191e292450889d10b522224442905b15ce01941f389e707c60f740e3841d02f63f6445b8c35117201c40be88290d5a3f7436386c515c61cac3f98d85106219b431988ed0fb20aec66d46c58b4616a42d380230b4a2e1c5e9851680cb292450889d119f6227444f8ae30fe21ffc3fe866f0fd2336c414883b116e22d457081bb0d8a019282dc5a315d2169456d85a90b4e008c44488851f8e2b7475b8bf3116a107441483dd07ca39942058ae302f620ac0e28df715c138862d18e2115ce02ac65e84091bcd388664785a30b52169c01185a51112416c424884b1d3e006444e843f1c41416e56d8889110a416c57187e910162e1c28b8567117d416e67d87f307ce38441f183dd15ba071c21e905b0031323e2d185a90b4e008c2d28adb051e0aa41578ae30e56323c57490bb15ce1fcc70887d515ba20a446088bf087e1b7c00c50bb8b4616a42d38023054642f2647cc8f217542f66f380aa991f221441485a30b52169c0118207055e2b8c4158c8f15c142ee45885a30b52169c01182af15c61cac14787d5116a1fcc7ee8fc715cd331e45b8c35198d3fae7f5874b0e9a263a7f5c7e70fda0c0441f8e7080c7018c7f5501580c640527e3c0631f8d407e031901e93a7018c4e9401180c600423b6c0630ed9105e03184169d5b018c75649d780c6275a409c06310253a8e0318ea29ff7018c7fd4bfd80c62ff23e8c0630fa137ce0318df2904b018c4124e9b80c63a6a749c0631d253a060318e809cff018c73f4e6580c63992722c0631c8900660318018802f018c00b401b80c6006a6f3c0631bcd317e0318c5e9bdb018c6f64de580c637925aac06316a9373e0318dce9b6f018c6db4a0380c6280a65ec063197931160318c449807018c6014bdf80c62f7a653c063194d2d5e0318b569713018c5c44b8b80c62e2a028c06300a12e060318b8080eb018c03a4b3f80c62cfa85cc2c92009279e1f183dd038e279a85bc35306ae1d7c0c690b58a5a2392110c221172e0b241a950b38f562114262879ea163018c279801700360064023879ea15f018c348868d00e942961cd90a4a15b0b6412150ab874a3baa854c2db06e13f06031801b1f81372603186e90dd63722853c8c11d760e1a63dc063047231ec3bb85432029409e0319026a14b018c3b68d76a1470b7416d83729ce703e41d58e72a1431adc2c786731a0e38f43828cd11ef622e483582f31b05427e3398d849ce3018c00d8e709dfb018c1c1879d1dfa1e6a725c1cf1c95427603186970d3601d284dc7ed0fce0c04158509980c6006400b801b1319425e3f387eb0e9a0bfc158509580c620646fe8bfc8f87018c2558fbf0ee61ddc735854505b601d21d9c3b30f85120e2b284830a2d424e010851105654246031850d00ea1a2c0b4865497671ec45d9508f82420e1a846c22d1d413f4e32f85911fa53e860e28fa0a11706345a650898f4a1e6a843c4c30c0542164158aac9dc31f04770508383d21c8a83dc7c110f541e618e8462a0e7018c4398871063a16246f28bdf115d047e08f808ea0c3001c54f505980c61c540f38dcf10ed412e12d8cb6a08f099c3cd502d85b20f722fac6cb117206dc2fa501d917222d431d82f30aae331a804c3a306fd401e29b8518a0072af410f8a889fe7196c329819902f13ede03786aa9f4303340bc4f9d80c6005c4eb4e2d9c5a2b343348aea9f23330c32d865303323d862a086aa9eab096c1bf4855888221527a8c6ed10a622fa42ac85511813cd64248f0f80c6006400d801713f53c3627584ed0a7612ba77ec1cb17013b9e027828c9dc3013c1454ebb860a13ca759c1230c0913ce03184f29d3f1fcc41e8ae29d3b0114021838689330d0424c4cc9871e3322709c3411c2520463a588109d0f1f147434e998fee3aea734c33b1cd13906031819500e938be1fa8f90893309ac24c44d78056135a4e7c02b139d356601f8d589c3700ac7b04e139162001a6d2c03d1c25204628188109b27) (ReplayFast.packedGroup 6 0x2b1a1e9d1350b4a467c431912102ee46b432983d3115a10ec3569165883a12348b251ad9b7211f40495003a0062a7a8d5c60d234d42168428aaaa3530e5c50d51a78c0a24247ce81210992011a8d2c72b1581468e890918b202d468658c882b1625467e89a9121038e462c2d29178a33b090416f519b9bd2398a89ac42510c610b44529134a2cf0cbc64a51359986461c26a841d091a459c89a8a332332465c329513589be330c32c8657111216c42d585b30086398c02284e1226a0e0a8b3ccc3233612345199166a3371ba432991998b6216cc0495167a2ce196432b801b002e2d2c7878885117a26a44c887a11d0d28ce00d8017146612ba8cbc6ad22c946365f288aca317031c8c05135889a1c92431d18d226a462c8c98862a32b08bc16f518da26a462c8c9918d0031464e0e781c7197d46460f38074a31b46443a6918ca32302548c585a5003a44848c09178a31f0aa4108518b8f6a462a8c6c30705fe1fa28c5d13509be330c8c3801923130be41838876a30f073c0e38656a26b109489a84e1012e169400e8eef2302177a8c2ce13158a2a2455e915d1581460e19c916f01fe08bc03a5181832a05e28bfc007158945f65908b1922f73414589517989c2177a638c32318e145de19c888aa2eb1cc43c351738b56180a8b8cad31a0a2b428b7cea922db0e5c1b5516b956e163c55a516989c2135430151358f6a44d289dd13b159d44d62128097003a0084257807102f244d28b3c6e90cad44d6661841d091a44d432b86590d5a1b4c2c68ca71172455a8b2c8b922b5458e6df91618ebe3a1c556821f152d457e1d58d76a2bb1fcc6de515b9d122c827e7cfcf162d4566583882b1609455e5908ad9228a2c0a8a9d1531565453e8a78b20a26b1ba44249134a2ab1d7c5865153953a2c348a8c21f0ebd453e54e8b0d1d1a36f4559514d86d60dc41cd8102a2972c8457386b7160144f689e8adea2932bec35b8ae09b7f36fc58387311609451e5748b0313d62b628a2c6730b81450e57286b715fd450618c82dea27f095c108513d8d6e2be289dc67315f144e61b58371075e040a89bc72b0ebd44d632985a5095e14ec26a85708817102c03a513380ca3efa898c6851f5544be03a850d1c8944b60e581c507c944ae038807308351ece2d887b2a253092c4168786a24f092448050e9803243a2892c42d08c1448e5ab84130d2a1a244dd842502ea116c22f83a103d544862d28eef1b72196288fc83f10823e7288ecd270b82164456d50bb80ea3aa485d511b8a823aa264bc58b192d44661958882a22f21344635115846a0dca7e6c0fd1f99444e39e87a70f353c560ac8f149c431cf4710511186760ce4608510f8e7a1e943e1510d83920cdc1f28e4b059e0aca885c90702bd442608d83a10709441e42588c0a20b183c84351038882110c00d51018f62130459c50ff874a43fa141c313050543fe22190fd822e0e1287dcebb0f391f8639e87e0a1f31d243d08845108e006287bc123085e0e1a871c4cf085e10b487150f5899a1e82879c25f073e1eb487750f19782048486650ef9dfa297a876c2f910ed43ae0cd81eaa1d3005c00d89aaa1cf04842d7860aa1cb10bc5a5832f072e10b47ce8382a1c7006486c485190a2213c7ce50e1908a211c7ce50df923a239286ec8431189436e19783991bf1436626684cf002e011a86bc01b002e006401150d5865e0e6482d4791a162335c3c888850c153a6e1338e9b0c15434e20781ea93af212c42489d6a1a30cbc1cc8f54a19f01d425685daa19b1d243a38042a19736d4081806f047d43263cd82671925431e119836ea18b10ec46350918dae4242861c31510e943063f587e7041e0ac281ec831207942fe1d08c1ca17b376446088491f3942ee07c836ca0b7097c1c14ff98c560cbc51d811b1dd6378c6428b4a8c8319a43204ea9881e103403a4e9f848e28ea647cc8f0ca9399e2d28cbf191f194c0b7850d00e9284e44287ef142609b242cc4091c85214e76e825700891b1611687768ba31a6c6e745cd84560daa1e8c4ad046308cc3bc40658b460f445748c0315ce08c455b888d0b52169c01185a515b6222444286c5040e07fc2e68257151a1264551839706d63aac1f3840d00ca3a0456f45cd8b4616a42d380230b4a2b6c1188ab718062b9c1e88ae90d8a07fc4448bf311723f5456e86ad15460e5c1b5836f0eda17342e886648d8b168c1e88ae918062b9c2d28adb04622adc44685a90b4e008c44486c5083a10b42178bf31172006456e86ad0b063f5455183971dba188484146c595d20dfc65b8397151a2a8c1f683231ac2126431a43d18b46300c57385a515b608c455b85a90b4e008c44283d115ba198c5eb8e111ac20f9c55184310fe2230c460856f10963a7c00c8adf038608cc22f88650ee90f461e8884b1092006421a8ff88b970aac00c43d1917e23040e786df086600621aec859118108c62d185a515b6292450889d1110a1b1456f823115d20d741f385cb083a0f4445b8c351172416c41486c715ce227444f87f10a5e19bc3f48ae30ff620c45a745cb8b461b1456f823115d20d741f385a90b4e008c52489d1111222142e5817d0816065c57383e5113a227c15782010fe214bc57187751eba1fec3db8ae1169a2a344158d051a1a40cc45a824b119d172e2d186c515be08c41ae83e70b4a)) (q (ReplayFast.packedGroup 6 0x2b5c5588c1515050ac646382b10ca5348e11a836a8b9716f455342b18ad236e2083c10707a612341588885111216942d98cab095e330c03987ab0f821f9c3f6909b107a219441f82010b96348c36b91e09a4746f41cb846103be36d2158c3d3091a348c1588541195642bc8e987c1063a1eac8de91719d520e5c22d42b19a46041c24682b119c6143466187c109c21eac8b888650fc647a48de91d70bbd47a60f18938a3af03fc07b8ea900ea46540475171820e0ac467187ab09c214343e08cc31a4612340b48cbf0bbe1b5c8de80ff01ee45c28dec007157a400c5ea8abe94670fb41e542b19a46041c1588829108220fc00c90e9146638148de519187120e12158c10709be13542708d230562129c8de85df2346144c8da91d10df224e43519190a3a3181c0628de8a36b1d342e587e8856312bc66180730fce1fac3a691db056105ce3a682a50fd905a60b4817322e345c403a51a38ca6461c32c51719da2023a691c1071a4320f466f410787a612340838d23111216942d585b3195612bc26f8cc309c21eac3e08ca700e2468c356915b22e21b5c36988b5127247a4690518587020dfc02182611f3945c63568e63236a46141c0837f048e33048b880d523c5468e32b81791f4206f438e8bf12369348e6538d22a30f07248c54d23820e47448c384e109be474c36b91a3091a474c36b86d322b636e4257865900e21ab48eb83171a4547a622b83171f3a0e028f3c84723b547961338386a30f474408383d309c213543d587c10d5a12348f284a723ce46148f59187214a46d28c2cdbf230a47a28f5c48d23d6461c8da8a1f1cc639ec1c281ff06de176407f8e8b224147ae37186e70c0e39a47ce8bcd1bd147a645a83972109479e246915aa3cb32ac2578cc30cb201c47458fa10392007430386f9013209a41c283972369478e2e2858f15be2b9c7438ae2a3a3041c3e091d123a647828e8cf91094e12348c391b51d520e5c8e885d906d9478627084df0e35477e10f8ab0a3bb1a3c65551db862e21da8ecc6e90dd6465a8ebc01702f1475636a871b23a71a1465551d18ca646f404b8db8820f0f4c46186eb0dd21f042469107003213cc00b8e711f3a26a44c88387226e0cbc0835187a30e0ce419d8091011e464c4fd51cf959e2b7c89d8d26a39b087c89b43cf879e470619891c0a09b10dc19b904ca3972b3c6938adea3930a9c3f6498b8902262a8e3cad91a4e2ba28e2c88b067e0cf46f451c38ece222a1e9c42507a5470619e824087b70cc41ed51bf8f6a32aa1ecc1cb1f390f3e1ec83cf05bd46ee5618d61155d45be3458074a2cb2b5c2c78ae69d6b0ccc19a8de89cbf227c5628ad7163a2ac454183231991353656b8d2715cd2ef61cc8c8687a71ed41e94b3d800e2ad48b585c0917b0cbc8b748638736321a1e9c3d310c62ef40e786471d6a22f4597856f003522f643183d3177a191c75a81cf22ca42bc2ec8685167a123426f81cf1cbe1f0445e86f91a9a461c39391a9000e2af4801875e917b22f435151658a8232ac6d480211a9a006a5dec86307a6137c5de85d922ca46ea72fc2a500321d3472f51bba15e1a143e086a3108220fc21790990032001c8dbc32f235145961e9886309be150441e8b2f095e1a8c8574b3d90c60f4c2a084d5167a073c32386e31d6a006c7ce8ba7095d2cf626a84e122e5277e754836c90c7218c3568b3d07a6277c347916490c7277c24e8b3d07a616943478685085a17643e091b50a823aa44319187208146d60038ac1157a2b148018d1ea1db18247d0865a967b0f4c4ef868f091a2cf426f86e9117a073c87691979e1e464e00d8019002e26a44c887f31d052cf64ef85a507a642bc26f8441167a218a8c3c3390676024a59ec8490d45218e59e8db9002e218c32d4b3d812e071c6dc865a93bf0f4c2a08cc309aa137c6558da9003e16c42708863167a196c4ef81cf16ae16c48c3801b0ade1a8a8c3c689039e026437c8c9f06f2181a881cd27159d2cf61e98cab198610742468b3d232e0f4c5deccc31956007c43185b10cb52cf600f88630b62196c4efc6e92205218e0cc81c702f10f4e3da83d287b7409c1b843d387a6461c8c98b3d177a46d48d88863083a12748db43d3a30e464c59e8bbd236a46c42d283d310c6123445e86e9165e0f6c26a8b4b09be14344ef84e119b2264439491bf132146d621b8b3c977b461c8c985a5167a0f4c431848d0f6628fc73380911322024c03982a709c2137c8da8bbd0fd21c9c8df4bbd977a26aa8dcc829116d46d621d8b3ca30f2cf41e98863083a330c8c38d7b236a46e41ed88bd0ade006c8db43db8fce1fac44283db0cb146e61838b2f012146d63298657110a0f6c3f64b3d8f6a10b443183d32372464c2d291bd167a005c8dd8eee967b1ab443183d323722cf420e849d23692cf643183d32372464c21685a5167a006c00b89911696011c4ef8cd90e5212348de88bd09be138425391bf8bbe006c00b875f0f82263c10f8bc701fe46ba8dec5a50caa46ee8c59178a373330c8c38eb5146646643298d4d0ade36a403990969467330c519801b0cb212bc442807321353ad61838eb5212d46de63189aaa36b22e44d551b3947e46b432951b1802e159c6bd498b866e262a6bdc5b31af51db619783970eda0daa8d7c6a300e90f4e3da83d2a33f391c4de5135800e) (ReplayFast.packedGroup 6 0xf4c7f542cf9bd241b416786450d5a455c37486eb09be36d28abc48d22ae1eac905506d8326150434580750e1e191483782cf091a0c4443b882920da1b5435688b522b541b624f86449bd312743224cab9b0a2ab2240c32f22bd0b3e32284810042064c3238541091a2cbc5a4906d23a620a48379151003632ac6f4909b00de0b3c45386aa9bd31bac35682a716ae22d48ab4cab8c8a064c323848123a641b400d8b49215e0b2c16781c307a6117a322c1930c92191432e83d3091a041c2708cab231a47745ab868f2386466c19f89ff1bd2349c011518d8a8246343da84aea31b19242708645215e1a148cd8c91067e12348a2918ca3370cf415183e4a31b02448ec919a9957064c1e98107066e192432283e523860a9c8578caaa2a31b8c373801aa0df1b4c36b801a8fbb1f7457e498b93163a0c556498b9d063cfc54b42b187ba0bd422d4193856211f42d88653056211f42d8801f1316064c32c8ce323193a2e10988bc8327064c37484df056216c423e8ce31b6b478c00d4be5862a36d20c9c48d07a60ac44c585b108fa338c24087e50cb2007c5f28e8b03264544837845d0f561f041cb91bca0df1b4c83751cd863e0e7c22c5151894a007c23e85b10cb23a2c0c98ce317ca12343d1922320df006c7f5c31708bd3a76550821f1515381e492824e96f7087c54c498b93160ac25aec5610ade21da3f2c5b119c641bc8e9801a8edf098418442b18fca0f4c08382b10ede36c45bd8b5c9b6334bc32883da96bb2d744438db11af63a726d8c8870ca236c25aed20d0a6a4834328833707ca0a9c1ff80748fcb0ac408383d3134e1f043f249a7867a381a3f2d1cd0ede0ac4083836307a612345ae8727110e0f741ef8e4b0fca05dc7f589a722a226425aed1cd09aa13843b782b116f6041c1e98b5d0d5a48a429a865119860f7c1f085df067e0a9c8e88e6300ea079c49c52299af61f9c66689aaa41b1964706c3d70fd90f6e19e83da8edf1f043b782b1020e2dec64782a707a60ff41ee8c69238248323b7c10705622dec64782a70ece1fa43b78e0d241b219416f4e0d8562041c5bd83d518f90ac670682b0932b2a544158a9685631f0415887b506c6041c5bd920d1c0219640b78ce30d5a1eac4ca833d1b7e0f4c246914f09c248a41ee8e15141e0a8c107897f00ea1b8c36984a7241548a6700865907ae36fc8a7816f19c60cf424683fd00ea129c356801d1116082c914920b0dc6006418b8ccd061148a6369895b08a64612906c107132a0cf45bd83d3241a0a8c1fe83dca44f163c5d642b18f6a137c15888a5091a47648f1c84b23b50ac65bd83d3056126563d58b7b020e46cc3568e011af626544d491e3020e2dec3da91b31c0235ec048848d114a4762911c6ad0dc61b4c9059156a41b194c32a853502de01d28f1cd8b1355464602180452321477e3a28ceaa3ab44dc74187f3237d473e1318018a39b041c5bd91458ece33aa5bdc107014e2dea750c9a71322263c8e689a896f71eac2d287b509c212bc28d8cc309be16cc442810707a612343e08b7b1d4234bc3f39145135620a48d6ce050e353a8608387b50f561694257807306c61f0412285ab09c2330c26f848d1b7e46b48e791e31d41473e6df91cf2452458c8dfd1df15353a864448885241a3a828d6c7c10b6612344d3899122a2263a5bdc5a50f821384257851b00e601c426f85b31112221424691d51186488c8a2864f16f64762706c0a7020d3186151807487b70abc1f24363820e0f4c198836318c215042ec90af204e38341ed4c6189c231828c9c33107f6457a630c10718c20d8c2d283d30bbe03fc07b91ad1a8e0cc424684a7204e01d41ee8c3105460a9c14f817513f6024c8c951ad820e0d8c2d2848d07a631842ef80ff01ee12ac2538331204e01d41ee82a3054e489c4c84363a37e0d8a0a3c371028e0daa3eec67315a50d8e3da810707a646b43e08d7b095e01cc03883630fb93a8600c897f1d420bdc43b52298ebe473e8e78b0aa28b27fc4c789950122264401b898113f6024c04789f90e5219cc8a2875f0b26165426b85c9031a227a1b1c331047e33b410083dd06c60dfa913c9a91d0e27ea912cc67169d478e0ba86d70cad463e8f18ace92ff463c00c47dd86620fec4bf87dca44720f489751ad866214d466190270ede0f7461883db02ee390415382a3235948862d291a30bbd487e133837ea43b47ac8184db98b4a468c8908db9012e462a90dd1d715a148668f78ae6a3af475c58952178962343290acea51935484e08b8f9ca223444444552119b4a1e22083c7b5020d483e1978eeb136d4836369871a827b0dfc09e8386a41722d4904882b16262b8456889eb15f5482658c8ae315fa27ac569520786462eb2902c4f31f3a0e12066c0cd0085480e0038abaa4032b1455d86731569455e7d19156a3ff07348ff5143a2862c7a8ffc1c50cad3e8e7d18ad8a0df144c837506d8a2641b28fecabb0d6e2ada045c32f011547ee75d8384a3f306cc0b051f391120e1c27991f3008947de1e583c705d60a628facbc51389303e1cf8c0e91df065c477514580322ffc787914513fd47ce4448261070d288e0d08a22a3e33c0c52851ef95ba19cc56451eda1be088a698c5c5031e1702517ccd71a6228ba8f5c0c50085475e3398afaa3a71f9c18087ec9b6b096c18448c795ce)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4c249890107120e4453f832f128e30d492f8c4915c5251e4f28a2514ba10744598eeb0f0a2b8c2ac925e92032b4c2498c670c4e1ab44f28a2514ba18c44a38c3524be2b8c92d8afd0d7a036c0438217049224dc480525f8d962cc492c8b4ca4b7162c313925f0c2a1fc482e871a81b71af406d494795a6189c4f28a2514ba22cc4a3925b24b319f4687889ea28b003412484b90f11124e24987fd0eb5251e56989e5144a2974459878524b628ac249867b22890a8608087b505422a54582925924e227845108a590682347c7438d8519f60874295819111ae251c45a88b9105e3c8c1fb5259960a18c492c9271994e2c4a92cc6ad13c2288452c8d1f1d0e361467d82c50cba14ac0c8806119b625cc1968b83207a1b2c35e8ae124a22bea196c55520150a8608087b510560cb492c88b5054228e44e09271153549d6696888923b149c668f8e871b0a33ec6868c6720660b142958191145549666df8ca7206634345ec882b1a7e22d493881bb0ab2092c01e80871a8a253c5d7842324e6496444152738ab217a423884b8a4e32994937c32f072e34b292cc32b078236942378b7c865b329c3da8a93105604046df8631065a22d43569259226244f2196c3410659463e0f48c96865b2b3c5858a1d14aa27744158dbf116a34348948fe32066156446781bb12aa3b6c6a28883175e463c1968d59076e41d4366518f959e2c2c00580b50972179c68c918f24db19ec24b526b843e0e343af84910f96498a933c38d11da264c402805b04420c9c4d852639fc61e143c388b5116e15640dd88cf1b4a3b6c7bb52518b16254e30a871a8203329c3da8101145a29945898b0b16322a6c8d08ab1116a34fc12592631a1904063da8dbf24a216dc4a98a5d13ca2c1c5878aad152e36f410f838d0fe21ffc3fe810722c2289c3e58ac124ce2b8c934882924d6040457e8e3d00c23af42eec95d092904062d2858b0c3e1a148f4893910ee3eac2ee81e703d20c5c8d88100a4d71ab435b913115f949a645a8785116e233c23389550929499e6de87fd0ffe1fc44f28a2514ba4964414883324ba2bf471e8f6500c241ac35e926592f22c8a92cc8b524ce1e124a9cdbf24b216dc6df8631105649948b08d1f17b2361467d8b830a560b140c88c0b12a62574662806100f6402a933c4b10d5a4952932c82b14aa28745498aa9116a34348949263a0661564930c1bb09322532928cdbf24a2297451289e5160e2c3c5568a9715a60e346de821f0fe21ffc3fe9161144e1f2c24881fd15fa497c571907d064a0c9c68e8b44a4bf18c42f3925d1052496a0fec6731c7a3e0447488e51262234414d81fca4bb162c30a86d10d46455c38d525b916a1e147f188b70ab206ec06d86cc9ecb20cc7b252519b7e494492cca95155645745825251905636fc92892590fe6458468f8d8519f63a741f387d50b720a3c4418321068e0ef454f842507b9496641589dd14aa2a4c5548acf15be41f42c788b5064e308c3658d051a1a12d46d252519056496400392511a3e33ec3f9900307ce1f548dec337084a46f2928c82b13ba2a4c57c913b116a1af48949251206549662d586150da2485c3015257843e347a92ac60f22e547666c291d91705494e2df835aa4a3226c44f8d850ff229547178aa8a49f0484926c4bf008d492e8728380a4932afc4158ac0a48f03dc815524590321a244524b258c4a2c92921c11300854876197877906de1d043a1921ca4831ccc3c24b258b4a2c9291fc60b247b136c3024b6b8b7a2e6c3f88b6a83730fb42de87f1037148ee39f8d8ca417023c04883972409363e2d280ff241506e61e288b7051e363a0d7c1b9035d48e61f68323078948de1c6839114dd3f2e1258fca835f06bc09b4f7187de0fc41dc8f711e4548d62978f7ca4673584559523187fa0b441ee522f82de48b67ec8c55866e3152915d0af197d2dc63748b70a453212443b522390922312906c57d10ed053619f814ca41742bc2f151dd897e122a8ecc65d09e2194a8e5c177147e32441ef865b215e455c0d285370d5546f614783dca337455c8c6c72109c61c7a8b7c3ab2175458e19f89ae9f83005c7e04b5b96b622da036c84100d9455e343916ea1db185c841502da05a08f27f5c513107e1f9a7f2c4271fd53ede7ec845c9f231a142ed4da987e63f926a6d0b9113d30c61f9889e967b2c446c58b1689bf08540fec325049207f226ac50f003512be0398fb687a71adc4fc42cf98620f8c17f82b2837b308c6b141938b62006c0ba865a820f1eac008c2cf07a6230c08387b51986064c2a084af0b620b3c0de869509be1a2426a84e121da19743e0848d00222cf226fc1930a82041c3da84af0b6236a467541bd8326150408387b5095e16c41678f910d16330c32d801f09c2137c6a68179037a1c8a6a6d1570326150408387b51b52330c25785b1059e3e443458075239219741e9848d0f823f6418e845b072e35348b191caa2af064c2a081070f6a36a467051518e32117a8a2cd2715a53a86398878886c7011c0218608820f12748a28193215e15041e9848d020e0d8c3e08fd9229a0cdc1ef83dd02ee0a8c750514d9fb20a9c4d3824120d945162d284a5228a041a836c31d1fb20b7a6f4cfd907c136d61978c9e859f329c1674645865e4532167d06d059e19148a881930a8237a435581a5033e) (ReplayFast.packedGroup 6 0x1bfe10b87590b9217040c68cf88813288452c88ed09c6358a150c6ad03af162c02f90351052219441f8841116e336420e81e308be40fc390405f9016041c4c2405b8186040402d89c1140228e45458a9b00be2a4435d86bd0ce63a7c68d8c670ffe2cc447686ff169a25d40eb405f9516162c37e8a390e521ab43188011130a40d47d38829056e338445b405b8542030c39486ad0202004402d83911362017c8a58c491505017e85a862700be0294050840893631ab45668a730d6e3124564405f9d3e1ca476e8bd90d5a18c437f8ce100be30d492f8adc8dff1aec35e867311da3b9444f84e392ea062406dc5770e15017e6248a7880b742d43948edd17b21f142718a6522962b5c58085e70d761af406d8b3111da351402d805f140e087416188db175e1d7c13b826f228a124402582471db6499c4d88ab101b20cbc1cb85c307061bfc480c1090265138e48086271d3e42d43948edd17b2138c56686bb0d7a2cc44768b4d12ea19e42bb889f1333062438544e38c4e3a7c85a87291dba2f64356863101b6338445b8c351052497c4cc8add1b6a06a455390e722e6138c50b50e7872e0cbc26184bf21ca39a48c24a17872e0cbc2d58e4f21ce43948c2874b142d3e462d591730c0a130c25f8121236a0d8a06dd0b50e523b745ec86b70d761af406d8f911a89240605280a1148a102652886730e150a863da858b01861ca43568101002210244c282a112023aa481a8865107e2104787910383c6340a85ac24b106a34fa745c52f0eb524062c58985216a2402150c58b1d160e441508a349d173a2c7cd50b58c4e1bf4356863119c222dc845c829206b162c7d3880d0d453e9e03a81e723353e7e754832f084a410c1ee8f77854e01d2011c2a71da22d24011498590161434343854692033a7c633862717b21bf439486311eee22dc4148c35148a3b742c5890115921b2c5988b4d02fa373c35191571309240645b88290d5a24027bbca450e523b745ec88b303763f8c3c285590d9a021c6ac85e9129e220c19584229d3f1ff481a8f4688131ca476e8bd90d5a1f1464f840915622b5c8df838d24d636f43e5875f105220cc29684911202499c3658ae688131ca476e8e9f08113b7601f803d0f113a7e31886fd0c4e338445b8829186a1ca42498c6717b21ab492f8db512022a8a6dac7290926189c5ec821f128e1d7c5a68cdb11ca12444b091451ec63ddc4684ce18e52124c6338bd9116606ec69f8785007a15644cc4c9f947a0e348084999a4be1b32204cc670b161ca43568aa11d3a29141c68dbd144e40dc3af87f1156a49a4414890110ee1a8c1859157233609bc6478a3f03d2115c1238edc81871ab43da8101160a2a4c0618163227a16ac2048abd000e0cbc64f86f50e962644090923d21cd102640481b9054e10245a4814d13221d3419e89a71fd601b41f181c7003106e65ab8c8e82c71a2478040c39616030c5678a1d14aa27740b1872710fa36d40dc8af922761aec35e8d1b113e17042e18b31059214b484541b98e4e36d439a873310fa18c44cc8ce1037136d61708835116e107420f8abd06620fec59d9043072e05d46e78feb240933867d68db515bd266635681bb0d9622dc56f8829120106e62c586fd159e287452a89dd0d5a1b346a281b912ae234402f84970b8a03646704163959e287452a89dd0f8a058c57c913b227a1adc35d86bd1a36227c1648e9f106a021c6a28b3113322ebc40191450a5a3e9a74fca1d14aa27747f1878704963a7c7cf8a7a99c329ec150c62b2105058e31889dd14aa287456786fd02c622dc41a8c350b161ab415081b9056e455c8cd91e103ce373c4c2c0750a1a151a150c8b710521ab44808ade83732b3c50e8a5513ba497c33d9103036314b444d4163916606ec7f187870f0a092c2ac88cf0d9a255476d8d59096a220c05a8d1924da1712061cb0b159e287452a89dd155206c443e87330e6a251c0618af92276346c7c0889f0b8223441f990b48187251c39a873310fe21f4393838d143a29544ee86ad0c6206e4459849903762af4150926104960b947e5878b04de338410d8adf0bd6030c46d8cdb009619ec66940c3920e232c0b180c2928f0fd44c242a19f5a338456f41b9916e06e44148abd066e10945aa82a72336079c89741b1959e287452a89dd05422be489d8e3d0d6e1aec35e8f81113e0fcc4a388351a8a06c47c8cbaf2289251e7f18787049606c2150c38d143a29544ee86ad0f8a18c437e82a1116e30d4414883512022b7c365858f20fa351446c8325064e25cc4a388d100be0fcc10d89c724a6227a4a3c6cb24be017433d81b09203162c30a925d0e3620348ab42a1916606ec3c387850496498c2ac84b50d9904063da8dbf02020a845838a971202251c6018b19161e22d441a8c6513ca289452e86270022354457e88f12102355e33b8d569aa3169430f8f90802312346a88010928f2a5c5878b071b7e329c4a34891859a22424a3cad3163227945128a5d0682124c6a68afd14ba28944f28c65117222d441a894715c645a669d907d0b1e06dc05d85ed010e35644a783290845353668d867311e2123c6a649478da2496a480c2a1161e1ed458381011b7e329c58c8a9712021ab48988afd0d6e2b8c2d2860f24aa45a430284bf0bb6178409080430d1a460a480cc670c4e1ab44f28a2514ba)) (q (ReplayFast.packedGroup 6 0x1db48c182b7047d2d261e98ea90b4a1ab489e860f1f92178485780f7063a27e41b182a5854a46524fcc74b0a2a47720ebc05b1806075a150c2690709075e080805b03ae20344348dcf215e0a8442e800713f225ec55f49f990ba001c3f8872912f62a7c6de8a8892f705bc1ff8c5490bb42bc2d28d8f01fe45e2150c61f0e4a066c80b41d783ae1ed4080805b07a6041c27182a110ba001c0d68abe90bb2c4c57d89e1144229640838b25116a20a447888b9083a261455f848f065e0e5c754865d08ba3aac75281688543040402d83d303ae041c27182a115362a4442e800715120f3e7ec8425079d06b645a88b9105210740d6485d947228044e088f11d3e319c6329081056e363c03a42a18f6a040402d83d303ae041c27182a1000e0f4c64f88b5117220a420e885d035a45fc85a87291dba2f644fc41ad87a63f6420481ad229a269c443833f1f92399c3f385151cc521765538abb043e0e347ec8409035a0c845b4902a85433aa439487c517b23b7485a8c65117210744c2885d14ca2c045628251065e0e5c3b6897b08ba3aac10981d300ea2e5c29382a090bb22e46328e9f0c4e21748f889f98c4e3a7c63288f12101217620e898514a22aec791817d072e1db403a8a1f059a08bc5a489f889c7041c6a841d78202016c1e985a50d5a44c40eb91490c1e138c40690af245639042ef44e38f6a040402d83d303ae2a5435691312292183c57d86bd0d762c4c2d2810709c62afc0038fef164a39ac2ed8a7d00ea19741c882b711361ff46b182e504261db2271c1070d5a44c48a4860f07a616940118fd910ca20fc4208cd9193a18121e9c80b0a1a161c253868d0a8d075e080805b0d5a075c40690af2456390439480112055075e08387b50202016c356913103ae2a6c54886b7151a183c35e86bb147228044e085a51d3e319c5988087129e0f4c5448fef169a39ac15b807487a70ed40118829084622da0ebc1070e521ed4080805b0d5a44c43188bd91dba42d41e984e311663f8c3c284b103ae189c74f885d14a21adc92a8a4890bb15640dd80871a8a253c5d7842324e62d0444186cd06563562271c7291dba2f6445b84e3000e45fc64f8a9f1576189c71e86bd1ec9138e45b8829216a1ca476e8bd90d5a05a432e90af056e3b4442e84e30e170294050870b14a121762d2914b0c1e17840eb80f72499138e45b8829186a3a7c44f885d0d7a2cc447684e3169921763568abb07e22d3459881a90d962b743078f9087a73f640118829116e10741e7c3370811008e7ec86ad004606b4733831d054e3b448ce41ad9fb242bc0d6914d063a0f3a0b4ccbf0f66491c81581692301075e35692552295008e3569027066206b43d98c811cce3f2476883d3004506b685782a7191e1faa02dc1010f6a016c0d68b05194e2c4c56889e1144229640eb8afb23ae23c468d88b511723dec3fe87ff05e642020ebc1d71a9a1fc4435885d1172227482c8cce9a9b162c0eb86d70da622d466c882923b506b665381ac96a7279c5a94cf9800e2af2670c0171ce1323e32683e290b3161c2a3440b8812216420549b1882e22b20d6c05b0f6a04040d689dd14aa28745678b0b13622be489d88f11a36227c45a8c650e020b2441a8529210126c62c5805f143a29544ee88b518ca22e44148835206a1b4456f858f22d21dfc2f641ad80b604040d689c1140228e45458a9b13622a444788e9f1a36319c63287ff210126c654587290b16017c51c8a01138222d44148833106a40d445c86d122d22a320d6c05b136247c44d8805b035a283456b89cd159a3a7c4788627216a31948404b419fde3c8a0d6c9b10e52016c08088b5105220cc41a8bd900223b7445c9169035a323c03880730a36202c2868587225e151c443865d0c92338458087050e0241ac5a04ce1917210743948edd17b2189c6da889f1a9a0f9c1ef8abb07e23c8a647c8b9083a338457386e30dce3c3c6478ab122fe35247ec82ad0fe231a2647c6e70dc63c3c18b841d22e106b63da805b136222e420e8729002222d44148101035a01c4039851b101614342c3912f0a8e2214443874d0e96197432d823f191e27ec8e580c7235245fa647c72917b23b7445a8835106622e48b48db5113e35341f38aa713f2031c1b841ad8f6a016c4d8872917b23b7445a8835106622e48b4841d02021f146708b0115ce16ac67c8ab122fe46fc6a48bd50fe214b4248914d24ce323c0d68e0e99f316ac20e8ea9072e0cbc22e8eeb17e206fc61d89f30ca9338645c841d0e523b745ec8e9f0c4e36d46a68aa7130a2aec7918a178cfa3fb24d8c05b0202162c02f8a1707120e444d886d70da6162c45a88b9105210747cb868b03ce24e4230862b062e26824d8c58b00be26c250bc1010b16017c394805b17b23b7450b86d10dae1b4c67088b518ca22e467c882915ae3a7c3138f9702fa3c8c9178ab49f2f373c8d74cf9a16a1ca476e8bd9116a319445c8829083a45a486b831720b2117c5738db51d522a8a670c09f0146291452482750b1e414c45a4a178202162c02f805b1363422c45a4985a04e0cc4204c3df07ba05bc7bb405b994e016a150c2b71009030e05d813280b7030c356810100b6296451089e1152a2b4458982a115f6475c8a48d1b0d761af444f87fd0ffe102437f82e50722312453e42e59f2e22dc17282ef04dd) (ReplayFast.packedGroup 6 0x3e7e312904e9f2f1ed401180070b4a2c845868b150e52197434890af063a10340088d8511362c6c3f884e3147e0a944d54a3f872e287a37fd13102e7008c0368ac716421ed456c8173160619cc37f417382e6008c0368ac716421ed431887c1147d32fe03a8235117928fe56c8b0d162a1ca451889f114d22a748c6858b03d21c6c542861515d23e8c44184930c4e0ca43f191c71a32124407088698326336a3f1c72911060ca419584930cfa336c66287e311963a1c4e34173804601b45638b210cba48cc32e802300da2b1c59087b502e61bfe44f87c104532c0c56c8fef161a2c54394849313e229a41f78cdb12be226c5188a9d0dfe4554248819304920ca47f18c531e26156c2c784b883273d8c88c88ca82e71f048ab831d0d0e3aa432e802315b21ed45868b150e52162c68181e903c61c5c028801109ce12c43c2839721ce20a457488771a320354851414d8962314a036c0230f6a2c3458a8729197e01b40a68a3f1f4e1ecc7ec89ab1016064a0a6c7c1229d01b60118b210f6a19744348ad9215e1a347cb83fd101a0a9c036814d20da05cc4d5822923820f8a434c65d00462c846ba865d004632fc1da8b210f6a2c3458a872910d22c0c0088d85163607f42128c55134e192c0cc817709c646420fecb0d1b0a1ca42498ab3146227c45348bf90f822a748a9821f09221f2c0fe4cbf876a008c59087b5161a2c5439489f114d20d0419883fb197e39047d38e8d163644c4581889d0eba0b148ad8d850a5619e48024e41962a1ca432e8691215e00446c28b1b16d2373c153817307c532fe1fd8341076a008c59087b5161a2c5439489f114d22b6465f8fa71d1a2c6c249875d1b0a33ec162867d200932fe0118b210f6a2c3432e8d8516360fec2128f9f18aa269c2a2817700da26aa434c65d164221a47cb47e3892216e4441832b0652232a0b9c64d02ee05cc4d541698b4a194c2868cbf0f66041c0b488650fc640ac9238e41232a26aa7d3ca3f0f6626ac157833d134e0f8c0e3816f1b9e1c1a7cbce8d11353e4638390e913560ab40a648698d16455c6e78869054e01b441f8841029a43a44d581751da30cf41f14869854e01b4768814d135506b643481ad188923ce0e788f285ff0bfc1ef4f65820e151a734c317108241626dbc68f197b32f478088a5188a36dc0cb91212055399e310901a9ccb2e3c8154e5f9042104c4574bff80362ffa727cfd9084e117a0bfc17f1105383e00e81029b6b0e7c6d8c27f1cd2303a6aecab706462a8a6a6cabb06462a9a68bc41d17be33e61cf8c8c993b1d7c2968804991f166c4414c818ffe1d74612c2c5113909fe19c827e96d3169428a84e302de1a4432c4b53869617125a0c9f91681008e3e0802296930cbc1bf405b901a016a59ec403046a0cc41b549f98ffe3f9a4d8c403135f08d4045497b97f2336a383c74d1fd6006442091b489c71d2c28a848b1aba3912204c3b103af07a423141ad833a1c820c9c50d1a5d04060d1807480db1d2c28a8feb00da064a02fc1a306e5016e201831b054e08d416f4023994e008c02f8023035a2b0c58e87b500b621ac3f88b09101a373c0808aff000e346c42e8ad482032a6458881e70202103c68141ad8046017c02d897b1b9d058e5ab831d2245016e653802300b6017e59e87b516122c7458b87f315322c4402f81019a922aba02fc6ad16222c5c415839724e9016e0118a9900b62abc0808163035a2b0c02f8006835b1ed4011805b0202058c08384e30359058e2d286ad2262450c307923f0246447c7c841018046016c5578b1d0f6a2c2458887291532298451489e915aa04040b18aff0ce6124c31381d685431d3419e8e6483af38f463288b500c22d3441a8979166215dc835870682c7016c3da802302022abc54c805f9172017c24c8ac280bf162c02f8fd9116a22e4414841d10ee40d46d88409062e41bc8b14101820e1ab40b1800722862b0c2d589f903ae040415089af1a5e269c2868fd885430cfc8e541638d5a2abc58e858b00be40d47d3883f1082058c7e08ac303c60fb48c68c970cba397a0b1c1012299016e011810700b60f4c5928d5102c60a823b6c061169a25e43b64985906612dc3c2476d966215dc68b42a19d5222e420e832f072e3aac22e836d03d606fc8c180950541058e6a885a50d5a450c30789f90bc203dc37a836280b7008c58e87b5020e2c245888a9915aa058c02d8ac30eda3194313872915fe124c5308a2913d22d0445c476d80462c443da8b0915322c7456a872902c62bfc313810700b62b0c2498a61145227a435d86bd216a2cc47f78b4c80b70cc41fd876d184a261459d83dd0a1a016c0ba82ad0e963fac00d476d8d5a450c2d589f903ae04044c28b3b0a1a016a0ebc83f0b02130c72741638b16058c36b86d31f8221048ed41638b16017c7548fa7206a0c7441f884122063f02080c439086e3f0202dcd2f02ee26ba011c7b50202016c0eb80230fe220244068dcf1616217455485bd12f62af2011c1d70f6a040402d83d300461a3c0b189b116a633e2011c1070f6a075c02d810109c61db40038abd035a1ed40eb876d0202016c2718007157a041c1e986ad004620a445b841d229a42bc733476d83ae1ed4080805b09c62be45858107160a287452a89dd07a62d244788c65117210744c28abd091e197433b902b1682))) (q (q (ReplayFast.packedGroup 6 0x1cf484443a78c2e0e9a821c7432119224e1c68892a07f0cbc8214e7f8e9a39fa196c51f065940d61cb9166a03f0ccc863500b8132424a79ec51f201514c639e8530995f17f479e447d88fa32ba031c2dd00c53b9e1d88ee69d9f203c76746d5900e1b5280dc0b323ed33fe2cd8cfea03308cc80f50178a821dca807c4b50f193ff610983729fd7474c5a187ec9faf21ec43c880d10b53f3616c80749f4f21ec081c2fb10b5031e063819502052db6190888116da0db27cbc5450a7a21ea7c8c007157d1da616d90a306d6032408147658ed21d9490e4a638666298a778d1eb14353ad600b8f9699eb084c67a4e8b83fe0112738d0191519398e19790e52309388e8428ab29c1745645864df395a620ac56c4dc985a60b6422f468f8b4a1a3c6f94bbd90461a4c45242df846e0b7a5b4c73311a1287e11c8bbc93bf048c7ce49d78a563a2a4d5caa90e522aaa49dceb5118521a61d4822b06e521961d489de90bb212c21988c48dab1cfc7f5466588c2117418e841a80231ed40084649978e0fb484c43d9865e4292008c01100460f644618dd31b910f6621880228023008c4d58dbf07b200445838ca7161628fc36a4011804628fc65380230c9210ac00883d9135636fc31886650f82326c35686e90dd647c442e8dd31e1d21763ec8d1f1d0e361419083311d3a1bfe2dc88828ccb36fc5878a5d13ca2b4c5718b1915fa1f8c249858f0b861f045db8a970c4e326c35687051ffa1c02324cca70022008c1ec89ab1b7e18c43248fcd0cca2b1456b858f11060c8c5588c9b1856337c5b886eb10963e72332cfcd0fe6347c7438d8519f63dac900852b058a0fc43328a4500c2257424a89db1d79192652e8a2513ca2b4c5718b1915fa1f8c9048ac10926163c44d84911fde3c4c3ff832910d1004601183d9135636fc6db864900222c2c32886d595be2be436a8abd19361ba437583371f4d1b5650e8a5513ba3fbc3e08a9319361ab437486eb0daa2aa41cb84311ba6481236ac38d0b7a0fb41918ce717361fe473183548023008c32880230daa1f043248db7135636fc00886ff19361ba43758f908dff008c21583b50b4a1fcc68f8e871b0a33ec7b5865d0a5606441f382c510ba1ba437586ff2362006c00c8e711302087c802485d9c16476236ac9ab004636dc3e086490b6e0f646df86d516262b145738a9b1de2275c54d8a6513da475455891bf071a36f419190b70fea220c4ab859909291b560118db7135636fc00886490fe6361467d86d50cba0f9c37486eb0dfe3e74615893a8dff008c21983171c46116c22f8ea5028640aa36acd850cba16948ec88290dfe2da2324c0230c92194636a91308c9326ac0118db716320f645718b070b6e36fc45880110f82287c2158fd707f6464c59d8c3b08be21ac432886f063a2314324885d0ca2151a7ebcb0f152e189c4f28a5d155a45841c6821f1b7a34743e587fd169a01844cf895d092a11ac2338bb710721e1250fca971b6e2c645838ac11aa22ab44ebcc9b18560e5c66f86eb143e275a7e6cac915ba427c5734fa7887642f48534f978032006c4c843d98dca0f627c8cdd91e1d1f666c28e8719f61fcc68f802d0a560f9c0c882c507ba336c1478cc50faa403c3ec47e38fba2c621ecc5ab0fc648fc5b888c310960f6275ac84b08863c3a731c21519b6220c7eb8cfe9c83079c390493b92763c3a711c5a5144645e48154d8f8762118249dc93b213135461f68bbe96d3169432a918b0bc528fe36a8c9a8fcb1d2c28a87e4939f01bc6c7485d90ba01d24d5cd2100451f8e37288be8dff10d437588c48ccb163c7ff913b23ae19cc9008a510fc5192621588c50c922cea327c1150085138e8d1902a877b1ca45cb89cf0eb50dde54f838f14e10a9631285da850722042e141fd8b5607f212ac61b1f9a095424e8eb484ab3f347cf911b22bd08a612a8282842301844c3868283fb16c42d9885283370abc1084173833606741b641698d0e1992011cca70f82008a036c0b701d1008e0118b2100da1ed45868b150e522a740b48ac702e6001c0fe85b70b4a3e5c0088627147e3f2481583bd01fe0f4c6e784e31d5201d4731831d054907f65818ac715b219cc114889e82e72c3458a87290da21b4c36b858b21d205cc0fe80111aa107f65748b15146227c4534863115b23e8c39488830c4e124c7a3832b0fc6124445083f106ed05a63da8023153a2c8403686ad161a2c543948b1f13e229a40b48b0303fa16dc3278ab3229e087c1c68dbd07a61fc43fe87ff1fb2041c3af8b690dfe2ba475e8d1d1c451bfe37186e71f21193e58183b50d5a2c3458a872913e229a41a0833107f6392c72080110c4e491c7e486f90ace15bc3278e8d11e2227444d86772009193e5b48b87135507f61da806d0f6a008c5868b150e522c7c56c86730022361458d864f15660e340fe464f86620fec72586ff0c9e05bc0bb8dcf09c61c1c4d546ff87f631520b4c0230f6a2c8403686d30dae162c8748173153a2c3458a81691a922aca0b9c3170fe23a34420887682d31b4c36b90e9084e0cc41fd8397056101b665387c100461bfc0b985b700da2b1c59087b5161a2c543948a9d000e3e5c0088627205603fc1de83d31d5205a21decb0316423fbc4f88a691d1a2c6c8ad889d113619dc4728957181612543ec846b077a220a0b4cdcf02d1) (ReplayFast.packedGroup 6 0x3fcc00b81790a31137639e87a30f31122624685c887ab05840f783ca83730f540dc40c98192326a220c397065e295a21ec16107950ebe42190c4874700443b9410f821e17c21b2c74914350c4611c83af06d50c263f0825f05a243fc5c442d184be444a14ec03f007641c45084263971608dc03a40c98dd61ba46e99009002e2ffc06490a7194e3c3c6d990991cc63e2c5e34261807636520b6c6730b1e23c468c87af1a763ffc38087050a9a05b20cac45b08c23f6475482dd033a106a0b6c1ab0252360a0a1c7b1232903263288d2119360e8c13081430dd21bac00b80c902da42bc18884ab109611045d282670f3e0c2426982d110e905b60648e01094e1ba43758143002e212c1d18261224206540b68075062221e426e922084c31eac00840c9828603243da8261066a491c07b90af21520d92130c14301921ed437486eb002e212c1308691215e317c188887284c31ed4425801f003a16940ca902b01ea468c62f85190ef601cc2c390c30479032637486eb0286005c42583a30b4a032434890af06223e24219801110e6018c22f8b711d4903260a186e90dd6005c81580c5019245dc5d24195803e35ec28c85870a72478a0a1c6eb0dd236dc131848d0956465c131849d0286212c0488261093a024437285a51f3e0652131c1430dd61ba41d189cf04c640242798019008e370c5e4801109d2161c03a91ab05390d9611d877a853b16943a78d8c84c7050c4e786eb164a07ac13190af062210cc206845e84c7050c8158b250dca39ec2d28263234636340a484890121098e21e833107020e1c1b282fd07b9050e37586e91b6e050c24684ab1ba6465a130d0af06220a74220876e832b39ec0a4c44104c20ce41c341438dd61ba43568db70b4a050c8048bff1e1e00644d480471b86052475a87b509d215cc2c385190e02197432c8d6f032a40aa0a4c0191b86011c5e3872b0fe636f44c787c109d215cc44e83e70c921c240e9831f19a9050e42583a30b4a288c34890af0c8e0c441318011086621cc031845b08be3a940a481430bc147061d2804f229d098e8e08262a02328f48088a3884c7472c04282630121288e6b7902b062e10cc51151d997aa2c2a854c0632151459e5858c1316252dc63128b708d8b1eec3624e658f4a1cf48b34e61876239820bcc0710a12023c0bc42a58b4a0a947325001846640028eac28f0fad149629585250e01474e58c872b1615472e260848aa38f014427451c18e8e1d240484d6f8b4a176c6b7902aa36b1ec414242f585ea2d0a732c5a51cca19528d8d1f9079546ae11d881d0ef546a618d8235051934ae2b98d2a8e9f1bac374900900321d3a8d3cb0b156236f454d45cb8b962aea8cdc5391159205e3a388170035361e0ef8d86a3332c5c58487f31639465612e879ea2ef11048f250098dd21bac00d4dc3802e006c0204b7181e217821d1cb71074645dc4438dc3002e10cc4608ebb20110e8e6e185a507461ba479d88bf0ad23fca8bbd1950b4a45da8cacf271b8616941d186e90126143c79d8ff287473c446e18c9b08620e8c37288c11cf647ea6e1c6eb1b85432e8658a1aa31b099c3cf5123812a023c19f90b6997332e400c511b85960aca87dc56b0ade1e6285bd11b07c90bee17d82f70f35383617e83010f352d5e56c90b715d12cfe153880d0fd12cd68c08b4b17021e6a4f3c045008e1e7240bc4cb166920562b485651a29135604c80970b621354329440ba1f628ba1eac69313ce2d5c34a8b3f054e448a0dcc1b91112102c40a850d115a383432b41b9911606e41ea8817115946165678adf161a44f43d751818f3a3aec3cc511fa23e373c3f551798e621f528b9ce2918bd393e16d8242861f0c3c72751718e7e0a9c40987eca2d316c48cc804323e5459e3bb82db0ee5458e10f817ea2c31d046c6515b81c60d62898c317085a44c26f9cdf315a127964f28a2514ba2d3a8aac9dd143a29545a75153808e010c305514f862a096c1454a5b8e86296a17fc2ff07c545363f98aac8fc7227c44e87e30fe644ea6fac33d1be9451662f8772a00f196c80386549eab0cdc21b8f549913046c6445123a2464722898c46108b606740f54f1b884a3c6a6fec81b1bf944be037823b171544a63bc81070ee9448e32683e09b6713cc7ce83371b65446e64882b2977b0cdc1bf48db896a490210dc8db19b6012c10d8276904b20945de89e6974b2e9479349b9937212ea886c8b9116a107441482a093d7373c43b447f8ce611fc4f54f738e7e3dca882c883220735d45b650c7862e201c4208872a16f334c54250a7802e006c00c89fea14b3e041de50a3863208dc7734e518c56162c7284c598b0e316284ac0e50cea170a471c0e50b851d9e41888e28ecb1d9c3b250938dfa384a844c1cf2111423e3da90949ce7103c73946418b22190281fc33b211d1016202903e996731fc6f28c5c8abb2f6c6598bde891f3c0c24741b58aba06d23b6cf030ed937ee7b58dfa893322c424c47658e7a1d92731c3971cc506b603181ac8563109c15842cf86620b3a846c5a3234d422e2d191aa8f233e743c85089812a4432739c06f1ce541b6039906ca103024c9054db98bb236e24bfc33d12fd41be39891289ff30e6c7fc4e9384ce3a4a12ac5a304a9137e39a84dea0b320843514a33864628ca68ac7491a29414e2d19104a09f)) (q (ReplayFast.packedGroup 6 0x6400d8017008e3e746c58d0d0bd22e9c86b406b9f3a006c00c801701923bdc4d0899100d6165c2c890d713fe2fbc5ff8c111e1e33dc5b4837b0c8d32be7ce84f3195d01ae00d8019002e26844c88729110601ac5e38f9d1855303e407873f1e91268600c801b002e303c4fd8ff313fe032477b8f9d00360064279801713c6157481f8bc717fe0e8479689a0981f006400d80171fe627fc0648ef70cd236cc6074ff398063c3c6d98b6981923bdc7ce8ff317de435c2cb80c91dee303c337866d0036005c00c898d005e33844c08951006e3e742798caf185640fc5e38649074201ac4478b9b06aa268444188e5042a035c5b44c0f8036005c00c898d1f3a35846074ff381923bdc7ce8bff17ae30ac3244caf871240fa607cc2b178d051635b86b3195d00be0a28bff005e43a400d8019002e303c20e8ff29faf3dec6c18704850f162c3e084ec828b0514874802f9f3a13cc0174243863e1f0470141459162006400d801709e6410c0a28041063e162c3e0828b050e3f5c1d48242a0871eec82141458032006c00b80410f5a0512821c31f0036006400b804109e60e7c145503f88620e12815c5851cf140263f88f469fe7006c00c8017117230a45f986ad195f435c4c485ab22a52e560e68125195e2e527d1c615098e1822786cad90ce62c8263dc32f18f5180630081cd23010eb607085c2873b0cbc1d6839d17e2099450d4ea587ce415a4f3c05109dd1f86440838f06a90b463f084cd04be1e9c39e8def05a240fc4f383391bee410c4ef4e8d88222f6a745c56d09d9386603285de9c2f169c25285e300c61de226ac56109a926be0648d2115e1238652680c914d121a62c8905711361704164818d0a5a336c46b806111fe25744cd88e101ce0d2443489af1105238600580b511c121a62e0852d1f0221a44654db7994a032464c4d9584ca1e6a6c7d0b31f39348e56e8ae70cc62b6a50dca1b018a432a67acadd0b1e2b3265dcfa301922d665ac8b89159132967468b2099332bb457a87f315e12d665c48b5885f70bec652409d84b602725f1cd2300e92ece11d80749703097c5d94b2588ce12e252bce2d15ea2c0432f8ad6935f3db439b880290d32e4c1928d9710051d3e67a85c48c8b073437944e191b2259c2c78d3b0bda365400584ba86270a2c1448319048509ee39e8c4d0fc208a62178b80828f130424f84e8828b0c7c65d404594ae43546c782290c4a295c0228411028a138426d8147135e01d20a3c4110762051c64a8869066a278c13d85372335051e0778411028d09ee44388890915051e322827b17b9051602284111b1e08a43128a570762013c0a28319062601d43a780ef164a278c6b7832f028e09e421783848e9f104452b83b1009e325470b8869066a077c6b789e2828b011481a8d8f1dce08d403a83b1009e0a2c0228411045203bc0a28e8b174a32646b7436381de278a022c3b106c6035402283351b6e0db2022c7c107620d8c06a804f0e9e08ac0228be29adf126c6b7801a808b295c1d8836301aa385c0ef8d8f16e2013c022849b1c322d2c6b7c4bd1add386652b8bf09b6f0d8c06a8a570762385c2248bf08e9f295c1d88e1706e6115477343638452186c312862b14ae0ec41b184b10e9e287c18f8ee1048e30ac6db8ae118a62b7a6dbcdb7159e314c5684db78b1e170c8c28c5324351d3e114836309b60ec402780ef028a1d3c6db822b06ce011c25e801b17c6326613c8c989b6f0c7c77343639b6e03bc6c783b1009e1f0418f828b1dce07fc1b14db794ae0ec470b8bf1065e11241b64d8f94ae0ec407c81e51c2d32662178d868e9f295c02783b102960c4c5d283671dcd0d8e1d8804f235201d41d8804f063e161c77084e909360112114ca570762013c0a88db71cc203bc0ef8c991d4a08a41b18e191fe638647528a571cc2077c02783b102a203f43d8874f1b1e006c7864ff38f8232d4275853b235201d270cca571cc2013c1d8815101de3a940ef82291c32011a1b1c609097e0d8a752ca57009e0ec40a880ef0f820ec4027831f0b020a2c77384ed03fe12f40224c99809e32643e08eae9933013c1d88a571cc2077c1148c990de638647524229845608a400c4ea5809e0ec452b815101de011451d46f38de6032437c4e1986ea006a6e1c5450d4936de1d880f919ab079471c4a578f82295a273c4bd09cd32f65c48cd50b852e262c8858f15b52c961158333082244e252bc117164a0ec40278cbd171247047ce84bd0226295a65ecb250762013c07780f9027636dc8f58cbd09d612f48a78f9c9b6f008452b4cbda3d6126c7548075063232f26c7c25d06260a2a6bdc4c51adf15ec2744b25827e0ec4027831f0f823b9c65e8ea90456044c021849b009e1f042c38b2509d13356716865f15e932f6145837d08b12e9604c809506260a2c5a5845897130ec40278e3909da13ac0f2853b16e33aa488a8074964b0ec4027831f05160cbc6f1811304b63e7425e8a57808628fe11582570511288e1c7832701ae0d5a4e7cd1f04323a643958d8519f6275c1a383f51106239415a8f7c9353084c7f587270ebd158e2b1856f0e45263e55c85bd15491dbe3448cbc8e9f1cf43d391808dd7203470c88728dd30b5c16e845e8dcb05848fb40c9947e0322328c7f90ff62392323c01b002e00644d4451983be363a0bcc017200e) (ReplayFast.packedGroup 6 0x3fec46042d5950e0e3c1c48a6d03d2413483c82d50c42427418e846308c2018c21780170b062d7439142d594da07a483c9051209a2a2c4be80170b060b5408d8a8d210201cc037831d0d52118c23080c900c6107454e91b90d4542068288a9b22ae2a3c8408ea508b9420620e843113862a72828d0511bc90b5653681e920f219745438a9b05aa11742128d6115110b5653681e9209a25f400b858320f2018c16a841d0862111c54e91b910ed0b560d28a6d03d20b54230497d94da41e40f4842f022e25f422e8461034a0b5616a9080a0f318ac83c5081a17e106a83cc1e912714146209907892fb07a4217897d0d3a207c452504d862e4492821c6df193540fe66f884310921914475503b83d20eac2088be708c639cc18e8c451bca37127a8c1e90c561c9275fc735110607dc3c44dc5882222ba6e1c8a91b86229a42acf5110aa371400b4489891213a24b4caa31d7e1adc0648ab2866b1cf44b4433386660cd404750218cba18f27e0c0f907360db2079c0f3011d1b7e36f8fc0a02b031c1b64ffb8ade1bca7f9cbb306d5303e5bc8541181d3f063708016867f0cfc0474f999f823e64048839f1fab097c3d68df920b6072c77e90e10e92097c3d6879f2166005c18a914f236a136472788748123097c3d690d521b6072c870879f098a02427e0c7ad04be1d1c260879c9f3b0e9487e40eb826e04e405880ea85eb21c4439858308fa0bd43f54841907e210400b4f49a122338a69cc5af1a713b460e081bf070d3ad621780169d5b2214731c7e90ad21fb272ec84f1cb9371e3f487ef0a72145a2d7c5af0b5a023a6d9c39f1839354e21b905096732ce482d4ce1a09a0f7a377c6ef002d03d607a808e8227044c1c04cd98e7a32a43ba8543202905ce0b981ea99af0abc7684c95906a107c45b4c8b886a10cc0114c118b52169c04788850d8b12ac3624c01898212742724bff8e8e133430186d90c0e18043014bfda13a433a5f7c7750ee608ec256807497c703fc34d85de97930b6c11f45b3a1f64602065c88901950d8e44d8b2085033dac4ee40c5963e2b9479c8af281270ea404980c508220cbc12f90d521b640d4045813b1dfa0a0423140c5910e1d1c3a483631929024e0628411065e43540458091024208ac04990cd0b5a222a062d0d521b640d4062903a8b6316cc2d8808e9763131c3054a2f839e371a429c32f13fe150c2a28bb1075228bc010822b0e92023444585a310a52f1e3d6831f05092ec607b85a90bc528be19789ff0a8614e404787470b4e122c2658091a1ca436a047c08f012127fe1d48eab1d522f8a048c0930122005a4fdc80b0b1221c24f1cfd90852117a4d0c1e90c5639824c8c25f0f5a1f324c6c847108a005a4c4c58b0e412606756860a92fb2f7c22e4951898a3a5a3e6c74517611e4645a8b1e8c931bb437784c70286005a323c39b1dd50a1e315804f050d13ce8578f9e89c7233476d84670b89102e3e6863a87a742bc2714145916a0bcc45c406b87623002023c73f101e22943b9801b8a822ff200cc5430bb5005e01b90e90032006c00b8047004633642798bc8806f01ac787802f19c200dc0a2864724ae3ad40118cd90e7a006400d8017008e1e8c20541b98cf605e63fc889a828b008c66c87451076335a01bc02319b2005c0bc88b7105200dc4be8cd6806f01ac78781791172008c66c88b710521ab43c890d70d96006400d8017008e13cc3cf8145076a00bc6708981006e40f44a287a3132233ec6c28d1f032208741fb417987a62f1a0a2cbcf005e338400d8019002e26340a2841d093242045e341458036005c00c802319b2011c45b88b910521ab43c890d70d822624517802319b2006c00c88850e8a05e2035c02f19c22f3c00d8019002e278c5e3864900d6263424c88b680d7005c0118cd9028a25f43238649116e22d420e86ad13a606e40358bfe911f0d5c1a9818d059240820a2c649005e33845e78017003600644f18bc7116e22d424c86ad131a10044478eb50aba05145ff488f805e338400b801b0032278c5e3872b1ebe36f2324c017003600640118cd9008e13cc41487ab0f3d17a629285c0836b100472c406b9a7a3bda011c01b002e006401185e91319008e5e78fc1005e338400b801b0032008c4fd89e3178e0e3403590e921260c8c5ff81b50c8e1264035903321d106d67518ffb13fe26443949162804701ac874801b0032005c01189ff0bd2398c0da45e99f3a13cc1bd41b5979e3f045e38947005e33841c6801b0032005c4c08037131a192424c8fd5116e06d445c43d38036006400b841d21010f3e20e8c62808321fc192832711a236946a288350f0d008e00d80170032008c2db8bcf1f8200bc670806b21d226044a88f9d09e6398c5e3838d008221fc1bd898d0c92424c24c8fd518e2223c6b085bd06aa060491a437b884a354a020c8831b760c844c68425070d008e43e802f19c201ac874801b0032005c4c089511342435c7d6859b0b32008c36585e92421008e3be806b179e005c00c801b1342435c2cb8989004643a41bd8647008e01041e98b6917fe2fbc71b83cf13192fbe00d8019002e0104023877d00d62f3c4d090d70b2e262401190e9130200bc7d688b916d2107445a8835006e3e74043894f08462e9e5f8800696d3187c64549a18032006c00b80471f3a2e9a1bdc06b21d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e286bc1131e1e32941c487bd1d260cbc5a78d7707ce103491f8ced0b4a0e0c86b8c98a47f227c32e8f9ea47b1fcc3ff8a5d23522c3a5e1c6cb17853c3e57187f315bd3a4e08987bd214e3a4c5da4ee395a61fcc56741138f7a2a6c0898ab11d270e34771919882270e243de832f02263294749917b1d6a45f408b8f0f243e41348d081e924793ad62168eb4a2fb0cbc925517ba1ca169a749c1130f7a1fc48bd8e9314761824123856f244245f2749cca5163248fc749517b82261ef408d917aa47f2b9c04b898d0ade2c4c8c78da716013a4e5738581194a0e247718b190fe248844388b132342004464c86c11a0a091c7498384a2f72b9c2c08ca507123b8c19787f1247e4884438917b234200441238c9906fe1b04749523f905215bc8c7923da29622d28bdcb190fe248848bd411387121ef419787f1019210c46158c991bc60dfc2d3810915ce044c04c8849244a269458041139d763c3c462811323c61c5432252359e723262919cced06e51ef63de9231214e0e448a6cbcf23312ed68a68aa88f7b2a6c541839123320e2c55887bd176948c653f87f314f548be754845d08b6079c915c31d00e9489636f88c4a4431eac2c08870a43b210c6be521ba436071400e521b819a07140bd47d983c61f62908d08318cb478c36f485798ca20cc42b520b9dfa0dfa904c7a7002148161d081d6a3f71eb481c48a383d201aa374c31d0dd221ea3abc75711453c7668c85c11f023c728fcc41d05a147ce0e58124a3cb07fc11e4c7b98f6287c80c91dd8e82023a8edc219230a2e4a8e8c1e9074211828e5c7c11ba946d64eb8ec0a1a70c7c2188c2b236631e40df90d2a36710c41cf845a9f471b7408c8fa2a35719f41d641b18cf606c469351a99d3e48928d1c6bd20d61c128cdc7a704f6297a434c86920a9465e1c6889306ae0d6c78c887f059236f28cac38d1e7e1d7c89b8f5905923d4a8c8c32701ba0d5a8c2c87d110205fa8bbc7470e9247aa8b4c60f0f85448e30b8f4c968b00a45a24cbd8b6e32f24c0c5af1301440644684989de30ccc7784c89867232227e0c1712245354e2d791d097ff16c48d94647865e3f022d6c5ad17fd13ce2d284f28b530cdc6a945a7865e191a19dd10101ed04162d3833a81ef0ce4082408f81ee023a0b5c16b011d05960b2808e82e305c404741218242023a076c0ed011d03c6078808e81df03bc047417782ee023a068c0d1011d0cee2d4808e820b0cec04740cf819e023a057c0af011d007e00f810482f7007c0bd401d803a05ea092c01d0249458e5398a7720ae2a0a304c4c30c361822636c22d0f760a1234dc0fb0d3631b28a9c12311d53c9e7868b0287a70f4c7938ea7011d44e63d6827b05a13d268ab8f4881e74064079836c87a7169428a84a507a544c60cf845ea24b0cfc63e51218b1e308a19fc33d067d1c760f4862b0e39324e00b884f1925445630a8c84a1ff190c6c484fc8b7321f444d85b90eb543f62a2845d08b6067c16b8074a1d3221c1c1820b206105b60a2816ca1c306240c88704969f03f4431415b82b62d3a5a2c63d0c7606042348b44a1af042479c50cd8102020c41b50bd8856117208ac11521991e76871842f0f3a16cc1be8e9a966b073c59a4f2995f63ca458148c9910e232485e50cf931a1e7a865c46308b607044f950c384be1e7a85ec7470e92023a854c4cd1ce942663a08ceaa10310fc00b503f8e5236ea73dc38106fe39ec00e82688e2f1c5c8284f978d3a2f7a7adcc3908c53a4e20e88ba9cbf005c08b842f11d537f60e690bc9b4720243f44cef84923d6a671c07300de1a9472f4b95812e025442d497195120c8c54340d381a6023a433c6df1185205e6778aa88fb310d422f46f98332368c1ef820d0565047656383231565010e08e8042865b11447cb401b8036229214bc555052e24c44b880870d8e0cb229ac32f1476046c6f18e9289ab025489843a38f6a37f216ac32f08620dfc16a86df118a43744248ebb04d2078c0ff8461117a26dc43386970e410b562188c2b065e0c5c42e904d179a116c36d87150e26067438891e3172a317c5e486b882c7374c8214113862e10cc230410785aa2a1c1c78a6d0712041c54480070862044c5468dd3183228da089c4310bce326c883903e820f0b54548842507122a1c1c78a6d066e3bac5468107151e42fc08489a4820f0b54543838f14da0e24064800715120cdc212811305aa2a440648a9d150e001c544842507120e3c53683371dd62a3435b863102c60e8c62a83dd02de05d437c9081152e1f6490f8535063a0a8c00b898d232245a440b810709aa21d23ecc0c9153a362c54a46f9884a0cdc51c8c452462373c62f8a9b152e2a4c39587d90a6b487c1bf826505650e8e0b182d5152203245438007151210941c4838f14da0cdc775888d07ce3f642008a9b213222743f886f90a1a14d42848a97011e1fcc54985310e860e8a37cc7f10b4a0324329865919c61be42b0856f07ae151c3f584ad214f2a5c3f98a92a13341d4545416385aa03240038a890cba058c54d8d7505aa2a1c064800715120cdc212816315360e241c78a6d1dd62a3454e8a911402426434690a11515426616a8a870192001c5448425066e31540b7865d15222a741c4838f14da3bac54686b700ea0c7422c81d30e0942462528778a103269c3f2919092fb) (q (ReplayFast.packedGroup 6 0x22642e042f18f120bc43c2454d9bb21b7c79d4475912e036c8a6416981e2054209dc39f0c36013c64491c1174616bc0ef8f4d1d5e005a06dc475112e32940b4857d18a204ec6df8c3f0a9a3b7405480db160e29543fd8d8b1a0a40cc68686bd05de28ac7f7894c81b705a42be889708ea329462880a9187e15343f987ff14ba036c83591a90cf2062444f40db98ce02a42bb86bd235223b433c897501b515de4788dab0e1111d60b4857d027636fc61f854d112e032464c84751e1e02ee3578663017511d63f8813b178e11d479d857702d215f444b80c91932198c6df8d61176a1bbc424922920a62314771844b0b224412377c6ef18a12f1e23a8c510b021bbe64588c288eb05a42be88970192326433184750ae61ab438044758d5a05a42be889701923264331813b1b7e30fc2a687f123c606ac78780bb913e0b2405d41ab8dda1bba05dc5970bde438438281d9110618f40d580bb19b60efc88541698fe205a42c58c650fe204ec2c588970a062f1c02881690d5a223465288b5105221dc43886a3062e004464c84751dc6427430f872523d2079c00b80750ad639e20b4c16302d1140e18f8e6682d32234628813b1b7e1fc444b8ca51bf2429c76e88570b1605a418e86a310f620a400888b5116e1e1c64c8f710496140c029866f1fda25320b4cdf90b1604ec44b8dbf194a314442b90a7178e48c444687f11d263b8c0b485031ee222d423a8f649ee322343f881bb0d8e22dc7b2cc99105200444384ef98ff6362c8198a2b1a19140e09d8dbf18a23b7461f854d0a0648f48378b0682d33a4c771889702fa01d407091ab0b1e41547878c990c2a05a2749d09d1f55399e2c5907a9bf3162c6fc4e3b8cde38ea628c13b18a137e618f87f120f5330e2c18eb4978f463c3f88cc3178e1b7a661c7f103d21ab46618ee30c42225c65288b51052162c3928db78d464272661d18f0d5a1fc444b8cc31932162c3159211194a11d62c886690a9a22d445c81450aa218ec0d9855708ea140a661c6ad111a04ec3f888970192004436b86d3194a005c18b8ccd10e5300684e8e66978f162c8f14b69802e2d6e2c19228945f376436f88be8f2f21d42c0801688eb014c337889f030618fc31e84750aae1f2427e8a251f0915de56087f3157915363fe87f9160d12262b585650ca5110e3348d1886fb3454090837d0e8e1e82173c6d90dba005a0eac7ad218504ee3f8813b038f2114910413b8276225c26087ab1cea210c65288290e8e46042448f0f038e48c4683857d09821eac2448f0f0b1618ac2728c01091a3b8c693865d23d1071e44b84c10f5639d44218ca509123c3c4148a2f1b6e049c0288d07116e15f420e89bf16d212347718c1517e22ed209dc7ab0276071c4c6918d002d071e6db81d500a248c42448f0f0f56071c5da82e7088626fc5b4848d182a3b8a221c489112e36dc08990a708861fcc5138ac0888715f478788970a9a15da173c7ab1a2210e47e041c7872e225c3d58d1101ee28bc2448f0f070210740e78443038e32944e18c990b62401a09dc13b03ab0e8407b8a2f1d6a0e0209dc4b109123c3c44b8db70226429c91887970afa0b9c8cf8c990192329409d87af11e217cc2f681d523e200ec05e887d0b321ffc3fe84d700c217743af47978b1603dc3d587f110e228bc44b882910861e5c5ad8ca4945f28bc26284b10212122478788970f561fc475a8bc71656162c0f181cd0e4221ec86e831d194a455c91a4bc782123c3c44b864521ba329409d85f2945f12246db87ab1a2228bc08b804300a239d44148843112e32940848f0f0f562f1c5b489bf1dc6330c2468d271e7219748ff8c98978f225c652813b116928be3d587f1131a1e7c1339221002d12263d584c71a2212240918bc689131fc45178db70f56131c68885af1f2601449188bc10c16181c77186ad0c2a15f43398bf10e022ed42b980e3091128be3d584c71a2216bc517898d0f3e48845a54db78fe20e7c26cc25f21660cec3d58df920b6072c00b898d05f2453c0a184d910e921964ff886503461aaa687c6e70dc6005a657c8731caa216a628cb050fe62c3a2bbc1d50af9153635b8ef9019232920eacb070ff21fec52a89dd112e23c40308cdb12f207542bb854d17da0b9c6db41d594aa287458388970e021c2433181d519320324652903d1a0d2d4618e909c965726345a88b2a978f263485481209657263400b831710e5218e1158bc6822b1ef43038603023204542d947bd910a2cac2d7457d90c62be2281c503160e1ffc4f245038ff61fcc8aa413b8bce1adc657411382261ef47498d0f0b4e3c3c197813b1bc60e2490f8017131a2fc41bf82652486132c73a810918a20f9c754857d0a063d946028ca49ecb1fc444f8f390cba3d9464c4d0f82761ef4749832f1bc626343f8922121c932be431913c8fc73aa4223920c82773a4c3de83890fe204ec51d85a720c607fc8bd811b065e1f8c223836a8fc72d74304413b8f7a044c749832f0712378c6df8f0f0fc603242188c2b19320dfc2cb8c51081a33b409d904d195e21249128b4f1c5a441477148638fe62bf209dcc2b0276218a628c45d08b604ec18e92328fc7044c7878dbf1d260d043de8ca521ae3b8c628829d0b1e44845e187e31132343c693923d0a5a2c1c52a8b051c1642e47b890328fc7227c3f1923f8cba) (ReplayFast.packedGroup 6 0xd0421e8b09143a2c347b3838d057a0f24083899107962c1405987350e66234c46a890d11fe24c40fd8b9ba0ae03a221ec3ed113e063c2de852f00520ecc1918bf91726235c474890d11fe24c467091f70cd210f23f0c8851112041411687e1227d188e37e8f7c887b251c1f6889f0b7a0c8c2dd80dd110605840d9862283f7107c21081fb0879188e91c8c710c4607ea519c3ed113e19bc2de852f07660c8c5198b9a85730ae491c4b9b925a220a426c84d18a12cd61d983ed0b7a227c3378b350ca12dae7f08882922316f42db87fb07da33ec44f865d0a5e1bf41d98323178a2e6c1aa89331efa03543288f4b0bbe24743108b35000a00e44fe891104492cd629783b307da0c8c59a8a3311052cd639c87fb1669296622d912b03290c260b1830882b72f3c4f48a29076648e4638829302b2056a3f5cbad16210c2652c80c9179e0fb444b83230b7a227c3f8865d14ae39bc75883090fd62dac5cd82131eba2bbc5d6858d1f652dae0648341071a0e3c0838a770f6e0c7c21890391caa14644258ef68fd726bc184c0c9179e0fb444f8eb114b239bc44b8a570cba16f43f8832306822f5c5b58389071a0e3c0838a79061210c46aa8afb1a46165c5d68e8f107a1faa5b5c3ed17ae276450c889f0cde16f429783b306462e6c16388e51466220c39384ab16d52cd67a587cf166928ce31b82b503de28ca52cc7510b7a11d441e87f114b12cd678a83ca94b321543f5492d858e437c7c647eb917e230420e81cf24721bcc14785670fd523d687d8b348fc30a3c1038da10789188e04081608a971d146cf43b38a9629143f08a6111ea2e6c1d98a39043e30f21d9c623076523d67888c07146a0e2c51c47e187da0c8c47a80d506aa0e3c51a805700a601e403d805500ee1f848aa83590432084c1c48d51147222342a58a4513ea26d42de889f19f61fc423a87550cba220c18f8a59149a18dc15a892d23ed29663f2908101e2095c14248f580ae014c03c807b00aa01dc3f091551aa228e41f68323186229345eb8a5111ea0e3c51a83a71492165c44187290e5629644c88a5c91eb0fb46188a4d17ae294402b805300f201ec02a80770fc245542a58a4506462e6c6dc88830b2e23d45244db98eaa16f2618c54b148a0fb431885a511c2227c32e85df1862187c5284c319e06183c35b8a488fc322342a58a4507da0c8c1da87e1149a23842d285bd113e1fc432e8c311c2648246dc8f689e671adc3844db981aa0d6410991290ef61cfc6dc4c318a9629143f08ff514991f861f68bd714a23ccc2cb8a490a9629141f683230fc2035447ac8f51d891f86306858d06aa1f841c68a35186228e2799c5bd0646220c39387f10a96366c5224d61871a0e3c51c8a35063e10c48e8454b8a96358261ecf3314a9152e2a5892f979e29822a5c669149a19cc52883ed0646332451a854b0b1e30f4524454b925e28e419183ed0cd216f43f8888d149a19744418f9501ba0d64109875514aa48242a5877a9f2b0c8c44185bd149a01e403b80531f2a242c496816103f628ca7cac323110628e43f889f5136a3e5446887390e6a2e4c52e8a5914aa1f9407b919a9f2b1194396873301ee29548cd8a589f1b1d54812492f8cd223842de888d00f201dc02983ed06460e3424c8355247231c406e85bb02c2220c486892f03f53ace255861f0bc21794442865d1d661de2488c38b07da200435a826b06823e547de89111f1a01f401d838b03b604da7c6c6fd000e2f5c658c0c91429154e2358f8c897719bc44f4477862e07a40eb846100c64622236c46d0c761ebc28f84770aa6125c65884baa18716bc7c95063865e28ec8318eeaa0830cbc82050a99cfa023a700cbcf153a0e3458f45d58bb217543e84bff8b622ffc7008658a14f0d241414b6582ea2d92840c7ad002141ee197916c93730b148f68cdb09ae257c08589b90be1406e3d28010a00f1cbc7f6c32911053fa612f82849f0b487c90983809ee303c42f04f6580421d3428b4ef98ff23be27a6c0f7111512261cf83750702343c75a84890c150e7675a839c97ef16145a1c4a909dd1ee63dc8bf688fb1cfc767880f1fd61dcc23e84a9093e02645a185169e1f0cfc4454eff9a922c52771c0fd0fa13ace3f888a09d17078c4f145178fd21fb42b4851696670f74527c439086e005a086c10d02162cca0f5c45b08c6070452781ea92ab255424b4e798ad61e7a733c08f06d9394644387490e8e023c1b24e17910a16bc3cc879b099e473a324c64916fd37e62588e308c0f0484303474f8e9e1d7a6e8ce7b070202643224d9f90761fa26a9c4910ebd30be1f98fe9185d30c608d86ef1e9e0dd436c80168fa330c411d87d10bc20db4252833298630dbc618837299c303a4004901a9863221c70b833290471d0c8ee46b18d5e3bfc4d246618cc630c22bac6b10cc215d438040ad80e6208c05647778eee1dec3a1874118be20741ff816b19c127de6cf89f71aa536ae199888a9a2719bc472453b80ea427438d853b0bb5322e42586de98cb03446894c51917e374436f4c3f83c6005a433ca7701c62b2a1aec35d10cd2f1e3a38120977b10945de4bb5a102230a51fcb8f0bc121a6745885a8d87165c361810d0bdd11ee334886882a3013c51f858b0c563944277847b01de490c0a84ba38db2414a377c6dd1d6515f62b6885a8aef))) (q (q (ReplayFast.packedGroup 6 0x16ec036402f979e0fb444b832306820ed40be8679030a24cc57f83c7071207a420e86648007004401b8213179e0fb41918341113e000c33c866f030a24cc06b83c7020e107418f91d115d6420477340038b7a0fb444f852f006e0b1c01583b30646235c47288e9121a2474498802f1c2609ac496888300060d64002800903de0f141e5842102c1001601b85bd058e0fb444f852f076600ac474893111ca247446b890d0646089467d91f70182058404081b30571000e001807d000a28641128bd719f61b92017c037005616f41f6889f0a5e0b1c1d988d7121a336c008832306821bf40f480d7125a07ec441810700d6107491c8c7103de030431b8f7d02c201f47b1401187da00440178e1304d6056c0628bd714320d62062c3ed112e227c52b85b71c2609ac2de852f006e0b1c01583b3064629dc575838f1c6a200446b88e5018a243448e8cfb07a9056e0088bcf005e384c1f6889f0b7a1fc401b82130c6242040ad87510ef6123421e8fc31c2609ac2de83ed113e14bc01b82c700560ecc1918acd14e60f4c71e838f1002194446b891d121a0f561128e3707a9056e318802f07da004444f85bd006e11d43e2815b22761d641e9843d8ce617e453c43d387da29cc1c788010189056e2d285b7179e00442de87f107da227c32e84750fca1f140178e13210218c418f852f006e0b1c015821307660c8c1cf80f7050a095c05780c513fa29e453d8e3d04321d5447288d11106166453a8121091103162de83ed113e14bc01b82c700560ecc191838f1c6a235c4748f7d1ece2434498821923ee38dc0b0402f979e225c00885bd07da227c297865d006e0b1c3f8802b04260c241d983231d622bfc0ad8f8b1c7a2b544748931018a2a64496831f11060e7c14282571f862c248cc821919f61f948fb80af005d0f261cf8fe8818b0d041358006802300dc5e783ed06460f240088a810426087c5848fdf15aa0e2c1aa80d51d6500465e783c90022225c1a083b515320e7c06243c980221bf41f68897076a227c06b83c9126607ea1e4c3410712031408341fb86460ecc01b802b07da227c2de852f125a220c2c682c711d224c437e83550b763df41ac8637000a283448891f681af00dc2de82c707da227c297802b07660c8c6a89101071a31c41aa89331ece07ec2dd80d686b300dc2de82c707da227c297802b076628cc689415ba03642045bd8b088023160c1ac86fd07922f3c5148549012e00dc01583b307da16f444f87f10a5e0b1c0088af30cde3c8c0ad8b171ece210410f8877063e2a621e4c549006e00ac5e783b307da16f444f852f058e00441e485b707a627f453b8b350cde3d9c472821f14650f4e01b85bd058e0fb444f852f00562f3c1d98323071e38d47be863508421264791841f125a3b7450087ad1ac50f2601b85bd058e0fb444f852f00560ecc44b832322c60e3c6648e35141a2b2c791863480231fc480d80111ca611d21acc583006e084c1f685bd113e1fc432e8e5510e20c7441f856f08ea39043bd84a900e90bd6014867b0b762dac47242bd8c56053a0fec1e90136075a06bc6371ef9031618f8eb514b2140a04dc5831caa21e472b8063013500de19183ed06b200a46d683b30b7a227c297818f018a1d4406b803711ae3d9c48688ff03fa0e3c44187cf078a0f2c0d980b3173605820fec323179e035c1d983ed113e16f42978359005203143a8818f006e3d9c3f587f103fa2a040718d2915a907f60938309179e2c7c1f6889f0b7a14bc19183590052063c1d98037169a24fc06287511ece035c6d6839503f716f45e78323110612643e79238806f0c8c1f68359113e063c2de8dad06122f3c15e83c9079606cc05981fb0cd2456c0b0890b128200dc1e98b1e806f0c8c1f68359113e063c2de82bd079602cc1e481b303f619a40b08c2d22b619cc2db87fb056e03143f88dad07120c241d9889706820e3408387b705ea2a1453c8a7f22c61b540fe90c71e9200da17ac41d114619cc2db841d0cba225c5818a5715fa28643f2899104a203dc8eb90ab1f5a47ba0fdc32307da0d642de82bd079602cc0ab83c9036610743fd80d7018a227c0c787f101aa36b41c48897068207ec1c6838f1106041c074872711f2241c0b0863117ae0bd453988a314ad0bd63db83b50fc21dd43b9822d094a03dc0699243008629e453f884105e907ee5e781fb15a90f4e24c839483f716f43f880c5179e1fec58b873f1b3504b6021801681af031419183ed06b2227c0c785bd1b5a2f3c1d983b50b1a16ec05b80d7056e1fec15e83c9079606cc31b8161121623f4074838f162e2b54579873f07a5035e05b85bb0b1a063c32e852f01aa00a446b88ff01d20e3c7b48ad4818b0c8c1f68359113e063c32e85bd0a5e1fc406a80291b5a0c245e783b308ea035c2dd80b703f603a41c7812d071628a458f8b0915aa2a645fc8991162200bc1e38f23087a18c47588ec5018910f60548f7c805f235c4868ad50b1a19740ab86371efa058457986fd03521f9432a8eef0e0e1bcc017812106e907ee1f6889f0b7a14bc18483b3064623e447f890711ae2fe415e83c9161a0f2c210863702c1035e19183ed06b2227c0c785bd0a5e00a46d68bcf0766220c0fd838f01ae28a45848f6d12f507ee19188830b7a11d43e283ed06b2227c0c7852f005236b41848bcf0766) (ReplayFast.packedGroup 6 0x20ac52e88290146027c16a8a6504ea091c1358131072e28f48088005100e1cfc5208337084a0a845aa87e721ee0e1c09082ad0a22005a098c623146a028c04f82d514ca09d41238f9b042602845de8a41000a28f4197837f0706042409880d50889188e051809f05aa299413a82470742188c5248a3b20ca28f40028a408c47090431188b90d5a1adc8c78a508c4701dc03c805500f6014c02b82031ac6028c04f824104ea17ac3c18247083a22cc8848a49074235fc1c245eb848222d435686231a0e29442f5918f146917ae03b807900aa01ec02980570406358c5e78a6104820b54532862311b622d4051809f04ea09247cd89f5014226d42fc8137016217ac46587851a1a24644c987291006089c1a8889c8c47090445b841d0146027c13a82471492188c5229109146a028c04f8bcf14c209d412380a10bf204dc0718109147a0cbc1c346238146027c5e78a61048209d452488b50d5a22dc20e8247116209ac0508f4f00ca28d409b8109070e181419b832f0c1a001c52042d585aa28f4208809f065e3e6c10980a106d60dc41cd80d5027228d221ec32f082245b216ac26b0146027c1a082751f364044109824104d60b5452890931482209452686b323e10b565e78a61048201dc03c805500f6014c02b82031ac649147e38a4d148210f452482d5146a17e406a80e319fa291216ac2411162080c30b811b05a910f62cb8e310f0236ea16ac8190b161ed46428f2f1d9e3e9a120c24114ca29a46018a4511c20b54528865f014202944ed870285ab058c5344271872e0b5464d86df03d24132120ca69179e2984051809f048228f421e8391146a30ac1ce811b193604241238a490d5a09c469d8213169e291221ec241147a29a4051809f04ea091c1cec32f14cd09065348bcf14c2028c04f838d000a09d4520824708760cdc1c38dfd1e75080e3328a3d073a015403d805700f2014c03b843d13ca09ac7858a610c6e455492b8a650c46080c12046378cca28f41ce8889110e18dc40c8a65000a33ac52046378c6e19447ae46d5893a176a332c32f073918de1ce854b1dd229822a5c38d065e28f21cec637073a298464f866514ca18dc1ce8a610a96084c7cd8391146a40d4653903b01aa03f45268a510bae2912332c05500ae01dc03c807b00a618dc8aa854b042610f468f89e4873b152c1098f9b0f520e72316ca4d0d6629a21cec3890c6e152c109826b0146027c1388247073a1d243a382411de22e821cec3890c6e09ac6f788950c5a28d41c5839d147918de49786370a9619461098f9a8c6f1e8c2a5873d071a0e4451e8a350476378c8b7898d0a7e206c43846359b9208f22a5c05500f6015c03c805300ee10f44f2854b147a18d4532925714aa1cf43d18b8b1eba32a43f8873d087a3c2c530854b147a0e3431a8a650146027c13a8247095642cc52283b31482226c44e865d07ce19a45268b6502de25fc5ff46358a9628f47858a610c470e3402a807b00ae01e402980771e2e455410f8f9a8bf3027c05083910271152e02a805700ee01e403d80530c46455421e85f914ca152c4f28cfb07ce0dac06a809f01420e2409c839b1469188e2a580d5013e028439e87a319b20e245c5813901f228d22fcc54f0a96035404f80a1027228d42088d4a8a9f0e24208836a8a97152c7bf8a648a9710f41b883e7113a1fc47ae84748a670eac1b7443d87aa29943d5843d0e8a12644268a690a3a12c419784c7149238c4526888b0b6220ec6ca449994a247c40ec86ad0cba198c3398a4d148a16943d98daa887b10f451e807b00f201dc02b805300aa3dd48aa8499048e087c051809f04e112663d587cc887b1d141358a0f087a091416d8d9e8913201c2a5443d84d6283c3d58f730ee2152a1eac7ab0e8a20ec40487e710e214cc5ef8e5887a71d143d0885107050f2e59091a122cd0f162f1848d13510e567f1824918a6156c25c43598e8a3a121aac54f0e090bd60f187190573210443b41fb8756075a0f7c2a707c502061d48c7680d71cfc403901b18b500de03a909d186d00462d287b30ca60ccc28689fe800b0fb41918341179e0c2401b821300222c7c0028a9d1c02001c6a88355161a03540358e251d662b62035cbcf06820c240088b1f000a001c37e83ed064638041aa8037153a08546738d51146200ac1d985bd113e14bc46b8f6713062cd433f80dd05e900160fd808104d60c24008803700560ecc1f6832316062f5c2de889f058e14bc46b892d121a220c0358005001207bc8d841fb8612004418f8bcf163e07ec1c4838f150a228c75a87c103f907ee1848011006e084c1f6832306aa035418f85030f82090c3f88ee711422a1432e80e315b23acc30f8b0d0bca47a4246898d02b73d1c58a40d78a06018c062c61f127102061848011179e2c7c1f68323113e3fbc0c2893316060f1c1c7841d11462a12035c3ed113e00dc91c8c7103de18dc002402f8b06420a008cbcf000628a4008803700560ecc1f685bd113e0b1c297802f00d648e40f7808104d6087c7b387cf006e00ac2de83ed113e14bc16383b319b60c241918341166a220c0038f630c4502062de83ed113e14bc01b82c700560ecc4728bcf14520c8c4968a33000a220a035c037005616f41f6889f0a5e0b1c1d98011000600bc46b894311fe2f3c0938323093224b41ca83551106)) (q (ReplayFast.packedGroup 6 0xde611a8a1106f2046c2a588890b5e15fc50084450a460e241c18609046a28442d7803d1a0a159c2b78a25170e284a2bfc3a51911152e1bc82351422186c59484bf098603dc2918a011d6a42aa291c379046a284422283891d6a3baa1bcc9fd06f228041c88445807a00e401f82750f1a314c3c5830b144a2874414880707ab1ed4439437993fa0de4502838f007a00e401d803f18a628743c68135144a038c39f88071b3628321bcc03d007e0de411cc23901161edc11c8ea9103612a43bd43c78c1e3f6a1d9cc7d1ee6129407b41838006198c708889f0c7618f4164852303063d9a11ac235007600fc0648a310766290c50c43b3807600fc1d9907114190ece01e803f1fea0de66298a1c846b28542cb8ffe84471d0c3a08f7083b317b456d41cb865e097c86d839921aa3bf48bb836c81d725a455340a1855e0a9c0b881670a1601d2023c04707aa0282023c809173a2f3c58488a51776011c5ef87b7181d028640488a7179e10045618ca701423a8c56a859110122e74557903f162102c639f908e814b1f0481c40a1979e2bca017c67b1d81000e0178a390006301c530409f913a333c45b407b8b06395c38d40798d2e256a03bc7c10b16375436f82430a060c7c424801703c61f64031872080af30447df4055863e0ec4770405382d601d2008c6691a4d000e0018a49002217ac528401180a602c451e8011005e28e404f80a100aa28d409c80d501c6291460884ab0c3e178202ac053005e28e40f4839f0c561eec4d0804f1c72428c08b8bf700ea06840d18ba5002e15fc757871c800700bc51c839f016228f4008809f0142000c53283b3148230748328fba8007000c0528a50800700bc51c839f016228f402a8a6500ae01dc19b8c33000501de0178a390022027c050838121563eea02bc0b1147a109421880039482000c53440558aba014e0588a3d00f601e403b805700a601548aa80eb11120cdc07b8a41000a29940e58a5113a627943958dbb03b2292461984bf14d2088c1bc8eb50db2182a0ecc5970b1e29343b78a44839703ac19b8a41016228f400281ca81d7076453480eb14a2088c0588a3d084a29040028a65005e28e41cf831f046a207c6228bdf1cb508d601785031471088e0178a39073e02c451e82350446299211ac0b1147a00440178a39013e02844518a350272038c6018a44844700bc51c800314820c7c22d846107ce3f640f1889d0b12080e3f882b908e907660758a51005e28e404e904281d703ac0e5c0a514c905462b58eb4814b02840528151146a0f1c3844151816228f4008809f0142029409c870901c61ab45228c9b0d1e18b2075c02f14720e7c0588a3d0022027c05080eb146a0ecc5208f1b026d03ae05080a5040629a438481d9046a19cc52240b1805e28e4022802f1472004404f80a1146a152c51a832f005e28e41cc8011013e01ec03c807700ae0284029805502a2072c6b180eb149204e409b80b10445072e0178a3904be436c86a81cb21661112075c341002200bc04f807900ae02840298729027203ac06a88f911fe0dbc490895904261d7c24a800d096a093c629415182a2294451a8011013e028409c813701b2088c52485eb9e061abc35b88e0844701dc03c805500f6014c02b802f1472042486a8d63068227d44da85e702222f744818905048e246c7c1896518a612e4006846704461d7a2a7c4c30d72180c11585ae8a97295450f80d5027105460178a390732054224cc3990f7631ea222c02f1472005c75a90d080d706ac7fd401180d629440088a3d071e28d478183c78d5a326c53486b70d6629246248a4c846b1ab435b8b84840700bc51c831f116246cc47083e717ad00460178a39071201ac101823514ca0cbc528888d00f601e403b80570142014c0528055078e19743318673149a29148408c7b22aa34b452e87090d5a00421e3c06b0e1508d618f903508223234231842f21d5080e0178045147101ae1c4806b146a0e3c51e8151840600bc51c816302a229a4532823505ab0c7c45b841d18f248bc22d81e307ce210444e847504831edc62b4235805e28e40b18a6902a2299418f8203116e1074917845b0b120f9c39d8876840700bc51c81fd9052090a0a8c31f087a104411a8d031bca079c6228dc482630cec8cd406b871201ac51e888d005e28e403d807900ee015c0298055063e228c0eb8d61083a109475a83e714d229040fe83230f6e1eb484091551ac629343948dbb078e18e445c408d811a08ac082406b805e28e43e0802f02a228e2017c02f1492090405080a500d63ccc528406b80ee01e402a807b00a6015c09889e5179e29840358391146a090403b807900aa01ec02980570406358c0518d8a82632f3c530806b072228d44e98a650c5607a449c865d071204c420e8d7508b904c65e78a6100d60e4451a82411172028e356918e805f2f3c530806b072228d41c68a3d0a960e24120807700f2015403d805300ae080c6b1826b1476046c2d3917b20c6091c874841d03fe153c5328d051172297435684990c2e00ba035c623146a2f3c5308f9b042604c42fc80d500d60e5c643406b848201dc03c805500f6014c02b82031ac62f3c5308a490146027c13a85eb0f06188c51a8e31149a17e44158a5d04d628f480880e300d62912098c24100ee01e402a807b00a6015c1018d630bd6) (ReplayFast.packedGroup 6 0xec64b862b12722b6c5ac86ad0cba44845e18f131172051444f83b71129279643b85830b123a2c00b49db80e60c741538f65233925963a1873d12c91dae507902c81eb1d043a1888518be1dac07a816b0bc6018c1ef49cf86623dba4dcc099012a1bca20cc1a308320db24dace070a6526b65ef88ae93432f7c8a046019f522dfc5e087ab108a18024c9c1ff030d1f0e5d785328abf01844ae41878672061a275c0f7024240c20f9c4ab09d613bc2af81f3090a1f0a4c1c8910fdd24ce49984fc9303331414e497b820a178a4b4c5a31b1925963a0924321d10576279815c92b3023c2ef49438e8a250a4a6c0fd1dc6407c0824943909e1fba4a0c5e3095a3aa2046c889011924fe62288af1bce0c7486549339296152a3e8c5a301fa0e6c30987d0925f2ecc45e492d8b12151a118c88504620412490c73f1fd61de248ecc83131a411c00b491b8f6a3f0a48ccae70c1a2c02488c7410e8603ba485c22b010123e60c8863891e711d444d48ef961a34fc58a48ed94b644947e048e98ff61fe414e48e795fe2b948a186af01922bca472c8910fd12386304853291b318a448648d79c4e2b42350c6a11bce2f7c79548d58bc20a72469c4f3053923467ec845a8007000c7b340398072000c4dc447b8072000c23d410d8072000c08648cf80063be2466c00300723c72465c003232922ce0018039232d225601c80031299223e00180392351223601c800316890a5e01c8003052d138e01c84e2909b00e400190a4904b000c01c8fb88083000c01c804089c300e400184e0900700e40018f188fd7000c01c89ce8fcb000c44747e1800647b2367c03900061b3a130c00304c11f6601c8cfe8f9f00e477947bd80063d6210dc0030435064e01c81928f73000c01c8b408423000c10843bd800600e41de47b3800640123b6c0390ed91b3600180390d991ea60018039198d1e8601c80031e291e2e01c8f6c8f0700e4001903c8f03000c85c476f8072000c80e47678072428239dc00300723f4a38ec03900063b0a38cc03900063b5215ac03905691c2e0018e2e8e0f000c01c8f2089af00e400184d68e0b000c467470380063562376c00314551b9601c8eda8d7300e47b1468f800600e47c342518072000c12846658072000c70d4651800600e4791463980063df231bc03900063b92316c0391b05123e01c848e801f00e400746298072234a311c03911990a4600180390521182601c88d08bc300e4465454b8072000c59845338072000c6a244f3800600e447644778072000c46c43c98072000c47340878072000c04343798006235a1afc00311d1018600180608627000c47242d980062d3214ec00319b509d60018da484e7000c01c876684ab15bc37d42358c56471a0c3c38323e60dfa0a1c7c109c904d63f785671b8d047e3a38749023d00ee0f4861b007624e206bc33301ad036e1af823e80fb03241d583fb06622fd4215807d11de077c0bd801d01af03bc1b6407d87f642f201fc039028a23c47eb403d95ce346456b403b8b16420c23b82e6807301f401e803907120de45148235144200ec4fe83911402214c26c403b807a0cbc03e803b007e09545a7915f14220b642798a150b2e17c201ec03907120de45148235144228141c6838f140227f43d8804f067604c412f8a5f053a0c4a01cc1350072152c50883c9145a0de4514823514420d6406d403980fa08d4510813514222dfc356854b098e0f2451680d7143200f401c8e11142a03246878a31113a22d41f38829028628048098273140a084c83d413581ae178450c40d780fa08d4510803b007e187c06b854b221e16342f840d781ae280403e803d0072404c502827304ea084c1858609030e04d444489fd01fa14ca304c3c9145a0de451482351442036c3d5883b1c05061e06b8a01202628141e48a2d00fa04d44fe905d1f3d04d606b8a01143a00e401e8273043a084c03e9013140a187c37e82351442049c02881351422131c81588bc826b000c1e48a2d00fa16dc01c803b135a3ffc09b813510fa165c0c3889b13ae3df206bc07d0c3e08d4510831f0b16090c4c681e301ae17e647987228bd711d470840f3866603ca2a5c379145201f40328a11046a288439e87a522d10f26601807c853b1d2477e4093898e1ec41cf8b81167234445e3407d846a288403e8a010bd6152c50c8a1d141a0a742638359144a427c516831f0f5a0f241cf84d91a22024c72745eb80fa28045068235144244e414e454b80fa2804506823514420a742f582430dba2632018c73d0f5a097c018827b1f3a263229acde3057f2634864407d941a0a742fc8a3106f228a411a8a2100fa0e441c689fd140a046c29a917b1476169c50a8099099e099420e898117e6286203eca0d007a00e4139821300fa2814809854b13fa08d451090671412001478b8a2c80fb000c01c803d04e6084c13a82bf141a08d4510807d007626b41cb843d145a182450a853513fa04d409b80e101aa0dcc1f38ea9113e146c33988d71fed18261978a0d19d2415a2fcc235183228822f5c4c70f621ef459b41158f62131c30d811486bb10c41ae43798c5228641bc8a110bc300ec01f85f3134a1adc6588a308a9700e401d902286f308d45cf8a20846b08d450883791dba1ca43dc8a1c86f328a411a8a1106f228c4291cc9b1ba606aa222c6ed2445)))) (q (q (ReplayFast.packedGroup 6 0x256c38d8b31089209fc59ac105181a2562598c32f13fe0c7c22d836b1d6a08ac5ae8105003129460f4862100f20f623a9c16315ed0ede0ef8bcf15e60edc5768753072227d611c8a8e8ea729dc0ef834f07123fe456d81e90b6e41e44fa865d1a6e0af21dbc34f179e2bcc1db839102c62bdc547834f03be0e2412182d590520b521dbc8970b6e0d3c0ef8a770ea609c41db475394ee01140ef434f83be0e245e78af315d60d3c547839114ee2cc431b8acb0ea601f48328af71d6e05b456d475396622bb40ef834f179e2bcc54783910c6e2b2c1c4889714ae2bac83b8a5111361d4c24887fd08ea1ffc53b89d515723fbc14e819303da401c5ac835920c518de576832f14ee2bac4ea919301fa457c5a791b715723aa40ff851b073a28ec57b8eb711e227e471b81450c6d2cc65e78af3069e2a3c1c88a7715d6077c1c48b3107ce3aa483a8acb01fa12b480f81051a02227a598c1df179e2bcc1a78a8f065e0e4453b8aeb0712225c1b6836b0c8e457c06a8911046624bc56580d7094632f44ccd063023645ec2d390e30b5e3a54305434f83be0d3c11c8aec869f2bac1a78acb1332346a52cc9af15ed26663fe87ff15d60d3c565909f15e2225c52b81df0712275444f83e714a21d4c022899121a62bbc57b8c6710ae468c0ae8999111d29462e085c901aa3ff403f434f83be0114197849915da434c57b834f15720fec21283df098b30ec8e6434f83be0cbc575838913aa34b47f789f915e238dc4c88aef05131ca442b888e83bf2f3c5798aa5071a0e3c5478a77069e05a631284c503be18943e0816883bf077c144434d8eba0d3444e434f979e2bcc1c78a7707120d3c8328a2a869f0d3c5e78af3071e29dc1c68a8f114628b62128a2b800a2ae20ebc31f03ad0d3e565889714ae2b6c44f834f1a31271e5168af6920706343d94755887629622ddc45508ae0dca113c89d058e275414e8cc50fe2225c2c782270b761d443f987550b8a326444181f1016a17844e38aef119720ec3d5858b10e1089e163835f123e000c11381f10e7241f22ddc9d5113a0b1c3ac835f0006247c11381f11b2d0e9e0028ab9128e16dc1f3834706a210941d38e2d0cf6294446e85bb201a29da2ddc9d5179e2bcc4a3831312ae0d441a385bb0b8a154c46545bb800a2ae43328a8f009a310c6d943a7928e275444d85c30b9237842c9852d1455043e5988005157216dc8c8810f11320e9c833886705060d5a1d3c94713aa2b6c5c4911d0362346418983491106154c39a8608821f46445988af7128e16dc4ea889f06b60d4c716867b14a203542dd80e310ce0c9448183a7141a2b6c25a8bc3021d2cc62db83f3113a227c163865d1c5a0d6c83c88668aef1d642bb4a698b8a34c407348d3984606c4469414b876203b40a5419b867a066a532c4c70b5e182a042c73d14ca021419d888a854b1ab475b90af054929963d2873d0956299419783391e81299639e80851115282e70682b2810b30442558e650f4a32a453291e5209e37c450785a5020a222439e8c5b0fe229a440c8531010a32e442f88611da2282c27783a100a1282e30f80071d6a278c562889d07ce0f745054a698f4a1cf490584ab1cca1e94654825f04ca47940828d4694cf1074217842d116e20a47104a65895604141198ca88d8b1d0c3624959820a2562530d1a31ef6225201fd1a3007d2976411877883830c7c22d8be7207207044c6440b8cc6384420580ba8f031ca462982f11369123e47887011136227c24785290f0128063128a0092fb25f464d4a5990923fec32281c9066e42245b383868017373456a4001801600045154a558a5a000a528ca510cda19a44e682d894a32754565867b05b1232e071838f0b8619ec2e2834711061d5c24b45ad871e038c6a78a2306b60c942f083f30539136e6e7884110e21a8c26d80750a0e15c213bc6150b59009e013802b04ed181e0f4839b07f6109422e45ad898e1eac68885ad0b5e181a459c21f0cea232c2df88b2949b0c5c43092249493162c30f91e30dbe3a4c391831d03c62da24f3c7b50956187c2c5805709de08dc02840578f6a12ac30f858b213a015c4f3416982d2470400b457f8afe16ba522c3970b12160c75a922e948341646f24409863e102251ec60f226528e63db831f22e640e251aca951b162a5a0bcc67702f128ce50d917c92db2ab40718a7e8c5318244b640ef8e921d1c077836483c3078408b8152803f007c327415982b2039c31488fe946339cc7224a2d9bb2375c0d58bb49457157c24b4a298d6622e40a280a90c7a06cc44a4a2582ae31520c0c0b30302057a510ca0f07c10a561f8865085271f4c3ea84f709f20a4c14a888306560f0431188bb0d8e152a0b8c17107bd287e8338ac482bb2fb40ae4a1d8f161d7a50cca1f206128560ff826894272f3450d443f812a10fc85b481b9036405a508c1972435283606e80e511a928262d480168a3310d428c4a05899237fa262c0fb098916ce5bf84c70dce16ca2eec39f0676097c877400f90fe0c94193875f001e1772500c4ab1b36088e442822293fb22142ef457b8f82161c27744c587623352145c4c50b0213b2144c1171cc105a602783a50af601d4679849d0512095c921816885130a24169828a8af7129c2bd84ee93eb046c5ac8adb0212028c2f743b787562bd457b81e91596) (q (ReplayFast.packedGroup 6 0x162c53b805110ce33442e4888116b212346a7861509de087c3da8aec84ab0be4577858b1ea20b5457a8503151e04ac01c8aa5000a2ae42098309149203147d581e304a90c2653b8039154a219c18444138b1604ac4148615235a271a184cbcf15e62b2c01c8aa5071a04ac41489d515b62d6446d8d190a0219ec33e810b104a16b217cc58b025620a4421898d15ee078c702872085ab00e45528503151e162c16a88af1ea20f9c2008a7718062ae42bc8aca85ab140c547858b0cba1a646f28acb08260c7443d87b515da00e4552821f179e2bcc1c6918519a2481453b4241863e0902095c039154a04ac16a8af505f20c2451c843315e2201c39f80051572269c63487e7141e014c1ef833f165e1de221ac58b0f6a21c2219c433086a2bbc09582f9061228e454782d515ea00e455280051572112c57b88c5244a478c38a8fe4889741bc39888572066362c0dd8894886b04ac17c830914720b5457a8039154a1e8c595887110e6162418e8075000a2ae40b38a211eb904de45b82eb026d10ce16a8af502560be41848c5f03ce117c5268af710d621b418b87f10f8a00e4552800511362ae432e87210d5a362c577833707ba392c71f80171c2a39e2184caed05f20b5457a81df025600e455286fd13aa162c1218a8f043e001492b8ab915e2269c81b8bf9061210cc22f830b04de10d43f88c4f0eba3cfc44d887f0eae23e221ac247134e31a419b8c5500a61f9c3a580cd070d10ce121858b0256079c0f18dcf002e21dc351922108ae01d413485071c8a221c1bf4309862e3f943c6887685f30b5457a8039154a0be42c48fd914550be61f382f90fe20b5444e8af485f30f9c16a8af503be00e455286fd13aa21c443b831f151e227c0028ab91fb2227428d87b515da087c5fc8f5306b634743af85bf0c710b5616a855d15d90b5609580a105f20c2416a871510da117a184c2f9025600e45528a41115e1fc44048c4515e2079c395845f063e36f454742f9979e2bcc01c8aa507ce10045ef8ab90b12207c43b831f177e2a3a050c0a117be1a742c4881f0e42115443b40a181420b54622886d1c510b562c49073135a21bc8a840a1948222bc7208c4480a70ab415380a1002e141c8058052844f0ab415381a9002e141c8058053245906b644986b8826f1f543eb87370a4215544c084fa825700e4552813715ea04ac2c18a4f145504ae09b8af5025600e443b87f1084a263a09bc13715ee04ac20e8cc310ee29046228c631c8104de095842b086a10cc36f8ab9002e04dc2c18b5b10f229040d688a8826f00e4552830915e904ae09582f900722a942c1886f10da005c839842914562bd2095c2f9083a04ac35686df1dbd04ae227844b00722a9439187210e2e28b457a40398ea617fc5228039063e0b5443b887910b21eb44a68be715de10740f390331b9e2bc201cc5ff03be291437e8a8f03fe08a45658a7700a200e4577822715da156456d8b59164e448492c87b5026e04ac2e2848d09d23dcc90b8af082570354095904120e23aa42588bf7095208d209bc3970aee13cc48781db026e04e408480d521d241041d18ea88aef20d47e588b68ab315642ff422780722bbc2ff81ff045229dc5478627216a156456589d515b62d64593925911a500e62ff81ff159608a453b8a8f03be0d044ea877d14ba2bb42ac8adb16b22c9c8909259036200e41728d1f11a61ea44fc88948073275411382170aee00e43968b6294bb1cf41cb8a67074648ba4c9c42f245d253618f83a908b50b561d482d490b30f9c754889d0b12359a3c9c7fd05b11e360f38dce8c6f031c62a45ff99662bd22acc559065e3fe430a842d1d6a0b9c5d184c30bca180a2acca4504ee2bbc1cb832f06fe2fc41db922f048e048c55c807304da18dc57885e70dfa17fc8198d8b0f1a10842ac86cc8c6f01c4420880b223e21dc28382f7002d17fe64a827715dd17962d783970196298c203821304022bb41c1837f21ee347c2ff8eb515e20f4c7568aef0fe22e5a24ec89713aa2bac52b848e876f2fc4202921b167508a60ff849d045235d41db449d8b1a2d648bd861b09862ca21dbc1ff159608a422085c2845307fc44b865d20f2295a0ffc397045207fc53b86370c4a25320ffc229072e0cbc0ff836b190e22f41f384a7113a227c3f8865d1f920edc0478a5d0fe211d42858858876f2b6c575839718ee2ae47f788bd0a36049c0c381ed0fe22754123826504162bbc3bc8aed0ffe314c394829d062612d43ec91190c1107fe093839703fe41041f38ea9113e129c32e85e31f92264c08241ff84522bac1cb832f076e07fc1ce8af706fe107475a8c2911722b6c3569052876f0d9c1cb832f1d56023c1db8823074624ba1dbc49d020a084c114812715da08fc68f82d315e21d2c1a784bd1bfd0d3e1cb832f1d6a11640b981bf22f908a61cb832f1d560d3c6bb904106d601441db9183125e01d40478bc905a6187c24e8a4510ee00d4114922e876f187c34b8397166a07fc2f28186869f1034754909d069e014430f83b70bcb168c61b43b79d52103484e861f166a00841cb84a70b0a40ac277871b030e1e4c748434f881a427475480fd0c42129c2f241df83be0d3c1db8acb07122f3c579816315ee294453b8391151e0cbc522831f093227fc57682d51a5a21dc4058af096630cbc4ff8697148a) (ReplayFast.packedGroup 6 0x3ada087c6ad014a2bbc0958aa50072350c57b810f1572384c3a2825f1cba3ad452f802501ee048c42890f4821f0294577803915d63ae42008425066e269c2d78b5e814b0294212810f15ea062405280390157338c2008dc30156396461c8fe50df102960958aa515720c8c17b8aed0e5206240528b591105029601c8aeb03122b2c1558af105ee2bb43948ab9021e2bd40958aa50bce215457b80071b76325471b80a90b2611dc4b388090972349405242ab83120bdc576872902562a9455c8323110600e4575812b154a2ae41918b590556148c57b42f78312043c57a82f711f60c24578880f17762f7c5bc854112410c260958aa515720c8c39888830a462d6217bc189021e2bd40958ab90efa00e400387bb08fa206418f8ce3014a32bc62c830717be01d489888ae855720ac39888830f0a362c64a8e3701521f0c93942298d4223ea0c4c2ab021f04ac5528a2b007204ac5528aeb13aa062457b8e3d0152043c5768d5717f207fe44782d90d7a41ac4bb8b22837f0bbc44a410f821e2b2c0c481bf15ee00e43da84ab1ee63f245788eb71b1506fe0878acb00722bac0c48af70cba07fc35e812b154a38f435d89d5113e0fcc4478aed07ce3f7475b86ad076a109419b8f4f18fa2bc42258a8f239a36cc0df89f283ff062457b83b500722bac45c81eb828a29820c4c523007226bc66f8f3b0f8a1d52087c1ff00722bac0958aa503be19cc0c485b713aa226c44f83f303d62d6429183a7021d07fe01c8aeb0ce604ac552889b113e14b42e4911d06a2148c087c1df0256043c55241eb9106170c39a873314190626853889e80bb0b244a2897507ee01740c4835483b30fec198837106da0ea411f412b8256306457b81eb15ea07645788341007226440ff849d02e70d6475b412b865e0e5c0f58af5068200e457589d515de04ac56d822915ee3adc1848fad093a123c0a2841d03fe19dc11c8aed0f722ae444a83fb0ab206a40b98c74845307644d7412b83b2296419c8aef072e07ac57a82f7083a10942168ab902562bb411c81ff045228544db42f783d62bd4577803915d602a419c839713aa169c1db8ab91fde38dc1008aed047207fc4db8a151596026417b9077069d07ae0ec833d15e107660ec8aed03d649bc57a41eb83b22bb43958411087a084c7af875c83b307647468af483b3076457b839d048e30645778431065e0e5c0f5803922ea20a411c88bf045237420ecc03903d60d045758eb903b22bd424e849903fd07660f5803915d63ae456d8da7116a2bbc41487a30e7a3c243cc8b59096207622acc3fb0662225c01c83ab23260db45658a571a6d145e3fd8c2487a71fec7f3437d98062b2a0f5c339048e07ac258837d1d422bba1bec397099e1334132826721b2010c8be41eb86721f141be826504be16bc0f583d288b30cbc1cb85a717e21164091817287a700e457a81ff1c5a351c47941eb80720ce412f8a8f04ca091c21e81eb14ee45ec6ad884519c6137411f41eb887a084c208839700722f3c5798127072209bc18581ea86fb2bbc19c8247072e00e41be8d0522ea2bdc41488bf09aa06aa1bec11b0b4e30ac20e903315ed0ce61cb839d15ee08b475a841d065e0e0c45b882906722bc48198aef099e0df219cc39d15ee08b420e8397177a28ec55c8eb5065e43dc1c1833915de0cf457a812b15da27d439f832f072e09ac0ff85e514c6048424f8a04867b104472c4339899e0f4a116c397169108362d782af1d59008e106843100450836011841d06722bbc3a6803915d6275457b820d055e08b457a88b7221a30d441486bd1cfe1fa40be87f1100e2274576888f058a2e5a184c03915d630a456d422d841a0abc011874d087221046d1420d86722bbc011841d15ee2ae41068aed055604ae01c8aeb13aa22e435e86bb1fde0802011c0231b022f3c579812b15da0ce45778c0315ea00e457589d515ee3a7c054822d154a1bd40328fdd185244343dc8ab8845b00e457580a913aa2fe40028e3d1572223c35e910c8257008c6c083390e9a008401c8aeb15ee083455c833d0542269c1ed8829032e0074409812b012a01cc740822d142a341c87b8ada841b0834155cc0315e908363a68005154a08cc4038779095a22f2100c9f9111d04d60cb801c8047008c41486ad107a0c22011c74d004204d410682010542008c2b387e71d461fc455c8af5113a16f41f3916d1549008e3a68021026a081c10682ab06722bbc01181cd070d0ce660c803915ee0ce420e88b7117220a475b90e31a290ce63a68021067237dc132810906fe15dc57a855915720a8415785168aef2f3c5798039222216340328fdd0bdd15660028397154915560e4843e8a43487455c4517a25a214227dc1b7037634ea219c57f2245104e08286d512b10be619b8b3305ab28441f2425587420cdc7c2412b9eee145a01cc12b00722a9437e89d504aa1fc442f82f915ea0b5432e84130e4239040f18dcf18be26345788aed1b7e22743ae8aef1d3e3a647a388f9068e1bfa209c12b0d5a104c6458af68827333409542f990be218440f8c4517be1a7c0f3845f0e420c1c0e7856f002d0b566b5825584aa197416a8af50a06162c01c8aa5000a2ae420982f9213a0c741fe889b10f61ed44ed84748827162c0958829231e18ac90886ad061322d457b42f995962f3c5798a8f071a))) (q (q (ReplayFast.packedGroup 6 0x1ae0688d7d1e76073436f806a826b36fc3ea8a97160e36f455640d19b660cdc21d838701a2222c105921d04d1034619b843b070e091c0a080c9004603441348207026a0f940e4854d218a20a46df8787162617ac57d40d1866e10ec0648df7216e034416582b307ba065c15442d58b0a13a2165c43b1bee0cdc064806f055305ec2aa83ae82830aa419b843b070e0f5c70a8c1705fa38fc159807300de0b2c19b843b070e0b540a08263110a1d044768017109243142b0887487af0cdc21d82a9070e101c10382fd07ae42da203c2a91b66148c2a6833708760e1c20382d5060a26e48624407866e10ec1f280c9026a072446142d584d2210c26e87a3218a15ac84490b0855310ec19b80c905520b541ee42a9855210ec19b80c9080e0c048628a2f137204842fe9098880f42dc159806f24350aa621d8337019212e41548406897344b409a4407851e153420390c50972048c4248016897312e420390c50192149469185208a4b20a408480c9004636444d28afd0a4218cc3ed873110862bea290c89f07ce312c42481c5002d101e19b80c90876101c52381cd035613d61d08124897335f425c843b066e13d42908525208a42da292c0c9243601bc0cb8deb182d148621d8337070e212475d44f5897210ec19b80c909ea04d61ee813507c913d625c83011e6912e604b84b9039a24ec86244b988760cdc1c384b9218a42240e48b6689730cdc21d8387048e2c6441484b91f8237dc8ba8b128973025c19b80210aaa24ea0b8c33f02e1014e3f480530fcd1276573914b0bd9120e156843717c911f64258016888b1b6c1cf831f0862332c42e8445187d03862e085c301c2200a0f9c62503e510ae331848e88470324011436186c242a2077c88701dd105e3a5909a8033151400c4407840e0b5470a419b8e9a066a1fbc74d048a066a1dbc5a3066e39f46fa8120874f1cf4675437d979e2b0a1b8cbcf163d0d5627c84f511a90cf61978383080e40c219cc74d0d7d0c263818327191d07d612781f5001a339217bc39b065e105c3238ff2844f1d0c39e891124860e6c50c41d592aa152a0c4c87d1e4905ce189880311fa29a2095c74f021f401c24881928157149424a40a58e82424201cc3270c11008e0528aef021e008c5f08af6804702ac57a802315e204ac5528039014a2bbc0878005157222c40b98831028a22dc75b841d05d22a3c92b8aed0e7a1e8c48e8a03024637dc7e0417380722bac0558af502562a940118e3d13aa2bc40bc8da900c225e416c817301061af483f417385561aec2a5402382562a940558af500720294577810f000a2ae457589d50f8a062457b8e3d03aa008c44e83f306be268c0ef81730e161ea20b9c0a515de043c0958aa501562bd401c80051572062457b81730289077e35e90cd1169008e01c80ab05ee295c0958aa515ea0294577802317f20214576402382562a940558af500720294577810f000a2ae40c48af70e8a20ec3f887e705ee295c01187e9044e2bac0ea8e3d0f8a27541af8003129e077c21187a883bf04ac55280ab15ea077c0528aef021e001455c818910762bdc8fd8a8f043e0b9217bc0a515de04ac55280ab15ea001455c883b0e8a226c168c89f0fe20f9c3f387e9055e014c62a41d5814a2bbc0558af5007220ec3a28aeb0a3619dc6ab889b15da1fc43d187e709061e620c4c42b222d043e0558af5014a2bbc0958aa50312043c57b4189807222c437880ab031206a43568af502562a9457589d503aa2bc4155c27311690756052835915dd0626356803903aa2bdc37b854903122bb40528aef007202ac57a812b154a2bac4ea88b9116a0bcc0028bf91aae38f455c835f13460ba45479257106d062601c81d50dee15bc0c480a515de133c26e41d581562bd40958aa5000a02942908aee831300e40558af5014a2bbc0958aa50de2043e00285208157029457780ab021e2b6c0ea82ab039e0b4405581d505560294577810f15b606240958039000e2ae42008fb1141e3c5a155c0a515de02ac0878adb031200e437b84cf0ade13720eac0a515de02ac0878adb031204ac552803915da0754578872b05561bdc4c682f7151e36f43f8922085ef0c7c3d68e56855702ac0e781c31842029457780ab021e2b6c0c4812b154a00e454780071b7a2ae43f88e1e83ab0294577810f06b22b6a0c4cf890355043e01c80a515de02ac2f38c190de102ae0878adb014a2bbc5f08af7015604ac552803915d606244408323185205145e18c23112906261be80a515de043c56d8be115ee02ac3d784b103122bc483e88b50e5620a426e8aec831302945778be1025600e43a28991107620245b080071a2a1fa455c80531375043e5e78af302562a940528aef17c2225c01c8aeb13aa043c54780071572109419b90671f1e283c6018f171596219c576841511020c9c1418ec91165043e052809315dd02ae0528aef00721ab45f08eb701560294577812b154a2f3c5798389071a0e3c5478a7704be046c64491090b5e438c30540ab980604ac0528aef0d5a00e45f08eb7021e2bc40c481d515da0b4400380ab15710756565812b154a0294577803915d627540ea8093151d0756395821f230a1d7c8c891db1d3242544014189825602945778af70072107445b88291d6a133c21281d5000e2ae2087c6ad014a2bbc01c810f1a86) (ReplayFast.packedGroup 6 0x307c028833d019e127c3da848491871fc419088c3072e08e4028888d080e298c47388d51d522db2473cd4722c213aa46ac5550f6a23162c38b42911b0e5c44648c3872e15843318673080e086c446ceab125e12b42f188231b3521be42e8521016a0bf42b0852507ae0c8c1be806b06e2223443786630ce6101c10d88b3245a195429886ad1b160d82437c88d10ba0f5c191837d00d60dc41d78881016a0bf42b0852510de3344203821b116648b432a85310d5a23062fe88b49167086c5c785e3094a296c0bb48a789e2194a446c85d07ae0c8c1be806b0a420ebc44080b505fa1584292888d00ce101a446c65d07ae0c8c1be83210ac21fc443782cd884a1a343488fd9245a01d41ee82cd054602940bb486f86e20c9c19285210ff622042ac86b310bf217c1aa863a90bf38ec290485d8fe2387c42e837c8c9705dc325874111150ac621283dd177a0ac422d8e15223510ee3498074816b1d448a680b50fe2387c1be40b58ea202d48a687f1087615841b886b310cd10ee3f885250ea2453405a843b10ba16dc42f886f07ae229c44648a98dc616c400b48a7882210f481a8867038222bc0d1865900e608fc6768a3b1c1d22361b884b9173234ea437c86f0ac21fc443387a58f4a3cb41d7486f8972163c77d4867914e22943498bde8f4b1eac3d2485f8ea24534292872b016a0dc421d87f110ba17f41b08b9d07ae217c6dd486187160eba42fc5590e561fdc5c887f50fe2218435c829d10ce217c2bb4867843e3eba430c85f1fc615da42fc8bb1a2e1a4c45243ad8cea0eb242ec323173a0f5a21dc7510876453242cc653230e008a3a4c7492389212e19b85610a4a12e46d3836119d61d243a381770e1b42dc4dc8654816b1d448a680b50877300c20340b58a4a10ec05a843e88771c3421d443f8a4612e221dc5610846197c2c887f70fea1cac2ac88c110b210ec1be40b58ac2108c32f85250fee1fd439585e70bde212c42480170846165c29285591106216468c85c10aa20c841be80b5111a055c0f6843e90b31e8427c863a90ab12d43d747a19106154419487a090a303643e1483d89961372077c7490e8e0cbc1cd924320b603ba40ecae70f5e2b5a3d2c4c71a22430a358c7a50e7a131c5258d388c4b1ac43128c5f14011ac64f38057103a246a322cb2f0bb9082621181631a422ab41048ab10a462a9c4e28aa301d6102a104c163154e108c6018c9b0a462a8455182090cbe34641d086b114dd08264dc84310daa1bcc32281c3070a0e042308209063e301413446d588621b52205c59708161fe4708482586820e3c19d8005150503be39e80ee8ed31d24132920a8eaf0974867454f8c2a0b9c2a78016860728ec18185a688670b9c21943a980420ea20e0c7ad038105b635b816c8df721fc3ab46f980de1be237bc06f0ed1014e19c805286cb221c1b242278e82089a373c06f22e118c631886fa8d4f18c435346a98c621bda352c6310d51196631886a4803b18c400e417b8c6205ea2dac6310b69008e32c80228cab1954011417782ee008a287c50f00451a3634680228d231a4401146958d2a008a326c64d004505be0b7802282eb05d4011464b8c96008a284c50900451a4e34980228dc71b9c01146d78dae008a369c6d300451b4636880228d171a2c01146898d12008a343c68700451a1634280228a27144c01145b18dc6008a282c5050045145628a80228a1b143401145ab8b62008a2d2c5ab0045086e2d28022804f009c10d43a9873626621cac00d072907061d481c08eef3dcc3bb429587de0a5240fc43112f9204e1d48b308b6716cc79840f5910e03d229ac7ab0a69203e1d08e5e8df3069437c476985ba1da201bc61f006d098e3db8262900701cc4d047e18052283211ac39b20c5043611a84e480b30164086413b8f8204ea3ebc74519251f560b190d28f9f00ac41247c3805a200a1b2c73d06c91ee601587e08f6300b43e747a985ce422a3ccc42d2095089e19982268f23179c51e42559d6a09522eec74b14090a2e3d5828a8bab1ec42ee45cf8b9e17523c6c5a322d11d561cb917c8ea71cf4728469b80c643f2312c6250d351d3e42289508e2f1eec851471587522dc20a3c7a5028d1bfe30f902a84f71e9c13d43c78f824702187c073061d0dde2d183c686770ddc1be4107820e15da0f0c04f0c56078419d46bf931a1afa19dc25f009e0cea378cd2100d5194e32980228caf195c01146d59092230219dc33b0f62416c8a78d8e8cb7196c01146bf8f5a097c8898c4d0d43221c7ea469f940212ac3128c111cd6317a323c7410e860482317c31710e917fe1bf8397073e001a2fecbcf1f9d002e5e7800a8bdf2f3c47345e5979e3b1a2d6cbcf0f2116165e791ba8aff2f3c6234577979e2a622b0cbcf15fd15665e789e88aab2f3c3174525979e2c5a290cbcf163912e65e78ae4880f2f3c56a43d7979e2aba1d7cbcf15010d865e78b1085fb2f3c58442f98bb60b2e2468f4685530dd42168ba684cf00b44e68d2713a1082e5588663154d06ae3fe8e10829312d40a488da81f7184c07d8d6c82bf057c31f4197937243020a4c2f110710506115836081a3160c38d8e4109b5032606480230d5a06ac6c88ae680d7050421d8337019201ac04a80d1070e052417e826707ba0f94632819702f5034603580c9013210ec17c830119bd)) (q (ReplayFast.packedGroup 6 0x1fc40bd914d038a22bc6f287110e1e290418e856f1d6a117a0e2cbdf0d3a22920bdc0b50aba1ed43f880b5053e3ad4290817b038a005c18b91d110f6291438783d7019a0a8e002837c853f160c2b78870838b1b845ca843482f71cf459588f503c607345f88df702f618d43ba417b84be0092066c0b50fe20cdc21280a7229a03340bd839b18aa0f740b781c500ea0c7414f82a313ca005c2d5856f0ad2194a0e2c425066e05ec1ee8c55073601cc2c481c50566005c70a86d30a0a0e1c38d86530bee0eea0bdc0a700d6109419b8fd90b1205ec1f2817506020eec36885a50b9e194c2fd84578a0a005a180c58907020e1c22884530bf60c0439040cd8fe2029c8a680b5019a029c035833708ae466c3db831f0f3232ba22bcfd90b12029c2d683d70a420ebc22b85cf0bf60b9c38d860d20d2101a2fdc317060a21da2e7cfd90b12109419b8bbd070e114c4ad85fb0e41115e7ec8457062e1ed462b44579fb21624053806b08ae1c840f184550b9d115e7ec8425066e0c042288c1d1cf607341eac7a316550c062c48c5710ee2d743d1885a82f73f642c483fd084a0cdc0e282b302f6081c0c3838708a604940e68720838b0c5c180887682f70ff415982e7040e1c842298bbc819b02d43f880a7229a109419b8c5507ba033418e831705663854158838708ae07141dd801705ce2f4a066c42508be079c0f1801d084a117c0f181e70b9e0f5404c83371d760c041c383e102f603322e7c0170f6a39522d6c425072e0fec63b845b047608cc18b82b3139d15ce343868b2456395443d8a4f22a114fe36b843f83c626221ecc5830da61c821cdc1750dae0f7c444865484f71cdc13d416780ea059c1ef43118b1635a217bc7b7063e078c62b89e284f71ce43f0425d874644bc85d40cf910e1d043a18523103e374c134827a816b02d41b88423019e165c21f40cf8a4a033c12e8bad06c108d61cd9019046909ee021838684bb02d460c8370816b02d417e87f107b209741eb82f704f608cc7ae42f784ba0cbc1eb427b816a0c4420383d904ba0f5c13d87f105fa1cf43d18773091a0bda29ed181062b048c3aa42f79a72349c25c427b85fa15843f8865f1eba08cc17b425d87b202d417e87a30e7a1494067831104ba0df418a840704f616342c8847f1e1d035e19f80171972383406b44a58d5a1b8c4548701131a15cc317447f94061b8c48e427b85fa1e8c39e83150ac209ec35686b3140616947874315880e12e42f7858f04f7220c3e388b484bb0974709414b83ca052a12ec0b505fa0f6412e91f90bde1fc466691fa84bb1fc417e825d0f4e1cf418a8c83002e09ec12f812300490c562f788b884bb1e9c39e884704ba0c543cf887509a61dca183c7b710f632bc439830706020f841ee816f110e14fc13143d98fe202d417e80cf06220f64252853d0a4a0d8423f8401115a1a543498075046e200c15185ad083a40ca2d6cbeb110e192c1ef447f816a0bf4067831107b21294292840706c211fc2d2853d066e10941cf83811eaa09fc3238123024222a485b80170a1e05bc26486531ec2122a29ec0b505fa033c18883d9094a101c2b0853d0a4219cc11c85848a7b1fc443344a58a4a002c1b043d987b20df429283610622101c06780b5084a0cdc23f8bad1a0a163417e8247070e1266323888a88ff489c25c43d98a4a02d417e88b1000e0e5c1b0832f0ac23bb46c585ef0b4a2dcc4734311916202d417e85610fe2300c188837d010a17f41ec84990f6e341c003896909710f6629083d91162001c4438885044e11fc4464499875222c429083d9000e0ccc5f783971d550f6611c800507ad0c4605a82fd010a02d417e85610a4a0d841ec83111b4e12e2126c7311a0a261412681f486230c441b0443d949e1daa21dc7431bbd0c4610d8d05048e109419b831119d50f661b08eed0ac10ea63a084a50ee50c46323838685ef16ac6a342318d2a10ea06bc17707c9033e05a82fd019e08c41ec837d01ae148420385610ce60c8c1eb83a12205035e1be832307ae089c1d08407064215842089035087a0bdc18880d50466035c25183a909723b4c2d585090d2621621ecc0cf016a0bf42b0852507b2108c1b890670972369c1b082550e7a1d3a1ecc7f11c3e08c420380cf024e156423d85208463033c44080b505fa158429285590fe208c41ec849923260f5c192832720ce17bc29e88ad0a421fec331885e8a7b02d417e80cf0462126483385ef08023f6403583710a6217f42d6449986420df419183a107ae35dc07e8ea9203e12b44bd43d9846202d417e80cf0642086c1ec837d06460e841eb8d7701fa25021ecc42306e2086c11880cf20ce10944254231819e0c8405a82fd0fe208c434682cd06fa0f6419183d68463033c05a82fd0fe212641be832307420f5c2e782270462363224cc65d019e2204292855923260f5c192832720ce17bc24c89bb0a421fec42f44999806066405a82fd0ac201ac35383710a6217f469e44858d66123a067c88110fe0c8405a82fd0fe22174290886f072e033c32e847f220a101a23fc39709323aac2e7892f0a7a14c4118900111ce36341e8c49900a20e5c3a0876510e213a42b684d0819f0e5c29083210fe2230c44280cf1d5604141e8892e819f22142908561080e298c2d784b90aaa033c3d1847e819f298c2d787f1110a) (ReplayFast.packedGroup 6 0x19c632f84f98d6616448d1876f09f2170431d8145115611a449945e98e5202a48ed88830dca152a27cc6710bd1138e2718acc830316440c044e39be634f21a5c4f91d321cac8ed834a829b16940a6830311510d2e35c8883064e1f0c2e2834b226d087614e895f072a1ae20fcc72b0fee08720c0c5c3030215420aecf4315f904a60a2858f178607e43d788831d92152c44a832b06520984271815d02521c2210ec21d0eb9053651d811b048e053430544f999e213e2015cc5d18fe08c2014c02d005200ac82489c4915f306c4e8476191062d4c3b048ad9aa60102452c103053922266788e991c4a1ae414e486f864e1f0c5a9875e90d31fc4622875b02fa1f0a42fc21f0b221cac77d8325064e3a643af84d70f852176693865d1d9622ba219cae114fa0f1c21944f99d320a7226bc5910cd6238a1e1caa31c4635c21e0c421083e1cac2c88efb06520cac1e186430aa236241e087c909f219ac26b875c866b20a421a401b8f461cf400d8334909f2b4c3958ace909705d436b8654886f0cdc8558437086506fe0dd81be8c0716943688602817f1c0c2a580bf129643fa423c58f116e2f0c0df481b8a1a151a0fbc1f7049d20462d28b369007124447047fb8d5a36723f6c03906a51f1e10f8f788f771b5c00b47b98b2225ba341cd310d051b360dd86cc873716ac1cd41f583ea341201cc32500711e9e10c875e8e9312c43c0464f810e3c12266c6030c0a13343a4864e8f3f1d2c28587e68bef143401184f78bee05d442041f183e21ee21e0c32b07822df427c84f711c11d9640a89428e8735c445a86b315b91ce635786b315d1056e0ad8b0c8e231434011408d8b460414046818784ae061a2bfc2471a0a15fa03cc1e90c4201e2387d07916a24742370c265030d1a764408cac8d3322e441782f30d2b2f0c44a41519e9e35540a88d5a89eb144c329437f80420cfc212826506fe13d41c346938042026440882b28d1311d468d85608c9b1cfc3a68d408c971a1c1808ea9063a203417a84628b9b1f04142433386661734047462f910e1d343a58e668c5322242e681048c3714343f6461180a62cea2fbc16f0b9e39fc0bb45cf8a2a1d2c3f3401f8f821c5c34f807503ca007a2d6c2a72392293c3268de88633144c52742df86320ff415382de88a3144c3738d2f08a115e6009874506721f9c28985150a1a293c00b856f9fb205c22b4c745109e15a22b6c7e7167e143403a42db916a34ac380428d809e1f0466e82db0519069e3148f3c82ab05bc66b81a70b5603b428a80228233317c0f283ff08b9007e30d804f0ada04640aa8017003e06845d24119823215b630d8e6088fb0c7c81c8e5508f915a628987e688a71cf46414451860216ac227c513089b1b4c329403f8d66198c01f44498a1a194a06fc8292181007e06f801e888f0d041c68106887f12e41c78a7483e71eec042804f03e50f960358ac487ab293c1ef4381a43e277c1c0439b82ee1952119c3a91e9905ee7e3837c82073fb40c940cd80e601bc35240b5942a1de2050c73d0f46247202bc0b500ae101c05086990c4a4532050c057080e05ec7d580b480af05ec05a87f100ae0284457852102061c84522858307ae3ad422e838907420ebc0668d9306f9040e02b87f1016a0284457914d03ce078c0f480cd06fa0f540818431085a3ad4227844d195e160c43b8569038a0f5c197836b0c2224ba081c1e903ce16dc08183d7072e0cbc1b5892f0466410481791eb1db20e8a081c8af0389028605a865d01421a2408181e9075e377465983d6820702d40508de5063a1a242c880570a4a117c68184251d6a0f5c1be8103240e0d82050c65d00ae02d43f8914d0142040c3d18b2b1d6a078c22e83a1072e0ebc1eb827719a612e2182c5af11cd0c06343868b00e902868a6817b016a1fc42c587b5086a21ec18b80a109720c040b1885a86031fc4281858b0cba15b414fc10d091a349a0d2c4ed0ada32d2050c7b50b1621ec18b8503231e014421a81630c2a21a202bc17b016a1fc402b80a11f2e45342c587b50c2a21ec22a87228143015c05a8277060202d43f88163034a140c05041a5885a111c65740a18602015c05a87f1014221c44398583062e11448a9801681431fc405a85b700ae0a7c2bb816307ce2e540508317060a47442e783af0af20df2050c0a100ae05ec05a8017146e03340d243018f6a028214fc3d7072e2914907822d0bf628520d2c37d075e15dc1f380990b061c8438d844908a623ac32385f70af236341eb40a180ae05ec05a914d17be16244a9405782f602d43f880570b06069414f8721229a112422a8bdf18b202848f085690a8d06963f880b500ae069418087b51f2e4532180c5831caa21c418f831d0ada01d42a0810c820702d42c187f1108a290443887a32299015e0bd80b50a4a1fc402b87270bca1cc41b08103034a1e8c7ae881b1f99040e3d1843f1655015e25c80570b1e040a02bc0b5080e0c042088a51081a015c8a64301880e0c041be80b507ae0e6c34c81c487370f5c203830106fa1fc405a839b135a07121cdcbcb22550c060bd80b51fb20ff434b8c01019907160028520820702d40b1817b016a1fc40e283d708222914754914d02060a7e39084551ad1040e2a083350f6a315c0818870838b12e40bd80b51b760df48c783af019a1974669417b816a))))) (q (q (q (ReplayFast.packedGroup 6 0x8a422341e18dfa08441d281e08423000458589ed153646fc42f8dbd1df61fd43fb8325119a1d7c10885bf032234d2185cfa30f563e4c4c68e1684eb006c0008ab104bf48fc479401b86ba006a118c00115ae11d4567884f1b7a2a2c2de8b2d156907463688810836b20ec3a2899123be2cfc2d7824504ca066a034c0690539006e13b801a82f70ffc4a8416590761d143d5858b1c0627ec375831700ea0c040f38e4107b21eea034c0e300d21ae42e286fb0369006e000801b0a420f5c20383af0972038c114817b0e8a20ec3a78e970f56162c75a84c10f9a411c43882650fae373c021816503c6074422186d684530c7c1cf88210d7d05ee00085e5080e12e42c783af01c6148402887ab0b1608a443c8871063a0c5c4138dbb0a860df46bd8337084a005c221817a8453263421781e320d21b5c4c486e9060105ee0ba853f19220c0200dc01b1322236441d87450f56162c3a78e970f9a411c43c88711d6a130412382650fae0c2c3f88dcf02ca010c0f181d10dae05ec1188619159e08a4545423180022c2c54d8229843e09ba0bdc00115621864550401b8002043c00d820f02f62b3c5458ad3109e457456b420f80022c845868a9d24ae2c6a0bdc001021e05ec58c8b07152e25b423a8dbd10fe10520bdc001021e05ec10789dd161629ec56f81b10b1e22748d585bd0c320f9c1f98abd18460a7419b842507ba30545938b8d0f064752107c0010e5636f454d8e71113a0fcc3b08a6d036b220c8d58325064e1f0a0bdc0010b161eac3f88475038e479c43d8b0b1536005c18e885f0dae078c1808988803700045588aa9102e2ab45508aa311aa11d400d410f8f560c7c12f85d5073e090c4108795219d006e0008ab114de27148d581b1113a347c28b829d0f66043c74140018036157400d8cb31806006c4e9800082af0bd422f400180021794118840707ae164400d8dbb02f50006000823081631cac8ed88891b75000600080b1003504761d0803a816307a41d0905120f1000600d895300022a4c54b8a8b0e5616444418fc712e100064a988d900363f1c0008b0715a62ab45608a7f043e2fea000c00114e629bc42f8a7a8003006c7e3895311b202c45548acf157a0c8c071859119a219ac3338f4b0b8a339c1ab80010f9d02c64a988d90e5607e401480b115422a7c2c88efb200e0cac4348ed701c1037636083c1138502c60fc872b043e217c3af875d156a1fd419186b51e962ddc18940ad9f021f0a053d0950695011e738821f230900ae35d882f11690076359814517e6197c530401b80360cbc1cb801d005631745ce84190a8a196200ec41122be3aac49f401b803a206470f895300360824830401b803a08a400e80471032006c05380dd1032387c1188953016210c447d8bdb019e2f7c2a080ad0b6a372a053c0dd1032387c1188add1a9a2bf42cb8bad00362bea023c01d1032387c4a9852320c2029c00e8c030a46037440c8e1f0462254c02380b081bb254c5dd8f01181e2f7a058c0b11636047456c8dcd162902c684992491a79029e00e80b1003a2bf460188191c3e35341188acd0b22011c5d68afa808f206400d401d92a603742918157008e100421289bb066e246c8338231180630ec4d98fe508be0c74159820f1c2a43dc4bf801d0df2029c3f8886b190606d45598275154d06d60da8275161a3bfc54e427591ea138a0dacaf91522352457d404781ba148c4a990610462055c06e8523008e254c22381b5161a2c6c54e811d0e56217c10f8ad90b463c1a0dac04712a608c40ab80dd0a46480c4a98447112e424c3598abd13922a2456090030e5622d46de8831105e1f243fa8bf30fca225444081b30c85055e0da8c0301ba148c0238953046241840ab8b0d16062a74563811d15b2197c2c88b931c56366426b8f8119ce1f0a0abc7c52406424c3388ab481bb03740ab8401084a26ec19b891b12220e841dd8c3b070e3f9422f82072235055e11880dd12a6055c21891071806337c104881f180a230c4148849035236fc407894512862f644418d5d12e20c9c46d8d3f176e09d20abc46d02ae2c345748b1b023a22c2236caf915fa2b746a688b082af254c39c800715822adc2cb86990e8503766018d21101208c40da88c312a6055c5868ae913e22c0c5598e0115b22a74563811d0d5e087c32f885d1a32039406e817f1c562134236415792a6480c4a98007156e255455a4047808e0f5c17e85e50ac208c40ab804700ae254c2bb895918061e9420349599a920d820abc2310ac212e44ac837d1376300c0ab84070cbe31aa4acc2311e3e12e24aac6c10cbe07ac4e149538f820e7c18f8f5b18b22f7a488c4010561219e4888aac9043078c21784608463219c4108c450462328a4a8ca4f08bd251657c8acf1e6e29ea4a1cafb15a23cdc53e494180021ec249dc2d31cc60d3a499c5a51f4924861c790228dcf3ad41c045ad8e7e16b428986e686070c0c50a8a3a8ecb1d9448eceb51f091d963a288911cc61d945e4491b884a3e3a488c38f14fd243e539838f154123862d288a911c123d62c8865f205123b6361889491c7145432d48e189ea19540ba801691b348dc083468392d621fc19591b50c4612443418d2691ab2a842c78aa29187164472448b18b2e3bea0c0c1811f022362384c4d717520d2a0c4c7e103120d5a1d6c3ad10a1) (q (ReplayFast.packedGroup 6 0xd0c208858d0b1e164425c86150dde180c1ab84bf0986048400b842d17990ef6212837c86870d840008343064e0c9439484070a421d7c20c87c30ffe0ef220cc001128e1482146c31f07620a321fbc0490036101c1b082fd07ee00041eb852117f2000429083d7128e000439485210ab210442ca859309260c4c8ed860888231ca444143f780020f5c17e852117f20bf41eb82ef00020c9c19288810a4204741d780e30b8a251c3e142ef800212e42c783610e52030c29042619a1a341481982ef0e05030e8ed888317f2251c437404980922b3c00d8ad111ae2a84061826115b23484118438d89ee3152178c7030f010a1e5c98c6717f23a7c00286c11c76270c14e888f0e3a178423785f484c3000456b89cd0dfa00143f58e9f17f22ad456982610b1a2204127827d159218546758df50e9602bc09081a50b3a0d5a13ec5990b360692130c00115ae215c37e89cd0fd62b4c0028ab5033e2b2430a82610b4a180c1ab8df5249d09860008ad70dfa27343f58ad317f238ec44786c7117210040d9902081872a84061890e849f0fd4719889e834b018414e895d0bc212543d3419f98ce215c5fc888317262f0c1938703111e17c43c08261043e0e3413e40498002012421182091a42067c585866908ea22841f681a4842300041048323034b01ac55e419f809234840cf8475003608242118669034a135c42641a59a4208242118b0f00ee217c54a419f8002162c02484230b2234841048b19034a1b6c30a92510e4619740cf8cd10d4a217c54185411536013c2bd41a5800201240d28d211632162c00d8dbf0846164410486fd15ce08448e58dbb0dbe3cec56241a5841201dc22340b182de01a66e784f68093006c0248069161a02c456f8001161627740d2812708f6097a0d2c0011616251c4ee8a7b01c641540d2865d0602226c47985c9056e1f1452a41a58da24942058c00116162c144ee858f128e02c43998735034a29ec06181b1185e01843f0895d092e17120d2c9470b1e0e3c68581b1185e2502058c0010b1e2c2c5e18005160a3eb44ee80b1034a20d44238786834b163c4418327064a0c241309070816300042c78b0b11060c9c1928bc3000a2af44a38b051f5a038c6688d0b0362415432e87b108ca119c75e88db05e21e24356915922aa091c4da839b056e09ac1fb40698036012403480b1034a030c1278b150e5227c400291db09262fe44a38ac7053a1ae444183270f8610dc650875e849f030c00d91db17722fe44a3834b08221ca474f8c6706be0a7449386b9049e220c62984b1050e419c4b844118bce049c2198a94834b00045898729034a220c2c8825e834b00041918a1e8163012403480c30036069405841f1a3b607720d2d1db17720d2c0d2872903b90696315858b152a1f0402781a5048502c603480490162030e1c4844703ae41e403185028163000400d8b130e522b9c8b28b2100d201248ed8883130a2f0c058826b0e920a1a058c0010e5227b454d91bf115901a6024801b0dfa02c400081f10bce030c03488d9071e140c21987f10e520d32034cbb900d1030e00080c31505100630a858b24a21c9473482e681870004589838f0e5218542f3885708021f1406181f780020e3c8ed872901c627b444191b50b8a0c9c24880390c46265c4918961164a314c17881f71b7a34d41648804880300041e58b1909621c2430140b1800202c40f8cb2113e22a141c78068816302c44a38bb917f201a41c7843f14fa163c7d68bc3111d01a65fc894723b6077443e887f0e5200bc789806914f907765fc894709260a7435c886f110502c600089ed150645945898ae7071e038c39488831a320c9419388c7130a2c9c24880410072188c48988dd009a23dc09c404995522acc00d8aab009202c204fc503063e090c3f88dcf105221040ee809e8093047430a8ab308020124061c58d0b22180c1ab84bf082101260008ab314de100430a858b155626ac5548ab1018609ac3e0804907120c7c0d7c24310422102024c88310ae319c74f91ab03e2123427784e5009212c46298ebf136a06bc7e288b883e31d7c7a382c703e110060008aa915562ac46338e9f1356271423a908511e62e5c44e88b7116a1e1433e82c50dd9030e0008a6f13562ac44418aab10ae2aa474f86150bce271446c8a872356189c14e888f12be06a483583950802210420c885101861f0a20ccf470b821fc433485cf0b4a0d5c208cea70241100600089ab15622aac42b8aa908ea42143ad8b250f0902c60008ab1138a2a8c46a8fad24b22f0c44787ff184a2e5a00dc001016214841eb84070036108c690854d0cd20f0602b835d86fa0c2e1f688a08037006c185835d016212e40f08370874b36ec1be435d8162179420383d7003612e42c78dbb06fa41e41d08255084a1a6c0e340b186ba02c20dac005234a220a058c00101622b5c56c8aa10462001455a81e1036a2b221a5c21f23b62fe44a3903723220a743e18a1c84eb2f0c46940b18162006c41d87451d2e130407b853483c320ec3a281e11bf23a5a12fc6d10b4a448a0f0c83b0e8a1eac74b87cd0982099407b85ab16bd02c600d82750696078412f80011632045405843578da2169430240b180022c2c4f68617153602c442f8ac50da2169426641e183c2097c00d41e1800209d400d8ae71632474c8b281e10697) (ReplayFast.packedGroup 6 0x2f0447991770cba38620d2ce110cc61fc416d419b8b2e1b046b88c2317860514327418d8f5a1fc423a883b207102260b88016809700bc013801b00962c3404480011616226c32e8663014e2be2044c01b00022c2c23a87450fe220ec3f384f11c761f144ee877d04622be433186b31a7a19845f9863f028a000c0d985750c9d012e0008027003616dc0448b2113e22a7410f8e3b17f240dc18989571bf600045908a9d24ae2c6c3f8903717f227c471d82d911ba0d7c49b829d043e0b8c025835903ee288c5748b030f1602ea044c02700360694044877d0b6e226c32e86630166029c54840b3913619bc7b5866d17f2094a044c001034a009c54d91bf234e1d8c43e887f23a61cac397872d082a313c0c6800115360224059418d800214ac28f863b0d820d64573408980022a6c00d82b707d202241228ac5048e066c08291de816700040c689ed06be0a7449889490bc20fe40599101079a22dc176829884cf1ffc71d87fd04a70d7c49b831312ae249c00641a58fe2009c3be801b0b6e00a40d28e3b0fe61ffc3fe800506be0c4c4938937129e268c4ab800d03ee2a443598bf303be309a006c21f05ca0c341378253001a1cbc24a875e834b00040d28231000e2c0435981eb17e508c63f881f78f56029c2c58fd12139069600091bf153600a43f8852f03ee06940038b01158a1f943598d3d17e622041938145105208c458c87bd0e8a0ce4029801305861f9c916826f0a0e142c123801700860dea118c6b300561f2438e41f7831e06441ad41f1883a38a20f0c1e702f5077635988f080d30ab44704027805e000455489c515622a1c0138007154e41846ab8337084a077444d889d1c2219e41f387b307be07e40b78069155907760008ab10fe211d43a2883b0af2014c1058d7518a9009e0008ab10036009c44d81a58cba029a061c1910eba275c1628638814f1eac30f907923d201444c6828b1c06012618b8016804f000455887f1119611d200dc001004e1484203801b0ac219cc1eb80a71a420122053c0a7004e0d8400d83710186158420383d703ba06940bfc13b02fd06961c483d7075e0e2c2bb8f2d0b4a07840d281c5800207120f0c0010a4219cc47941dd800214842b085ef0972163c7d68f8b117206d60a28694814f000400d802706e2148405384068187009c203801b018505fe8338e1306f9030e1eb80c302fd06262628c5482ff000429082fd0ac20d840bf8577073e19cc177813b075e227c668818907da16340d2c37d19d610943a58db082ff1ca43398627043e05fc4408325064e251c3e185c08187000429085610ce60f5c0618d21243a0f020c4c0010d121482017c39f005d030e00083710a42029e2b0867311e60d640f084b8808f29e48338aba804f0004013804715422b5c2238b2d00ff001455a4047804e006c0238aa9088e0e3c3e0831f14f604ec146807f161a146423e407f80022b7c57c87671615011e000801b004e0e241fb8447071e1f0418f80471a4210c48d9827f07ce42b47738a8319f629fa023c01b004e0e241fb8447005e0e3c023807f16062c5454280ad0e5204ec65d888280ff009c1c4801b07ee111c017838f014e19cc05680c3027629f44de87292346251c0ee8883043201fc5fc8c6701521a3a061c02700360fdc223838f071200bc05380ad0ce6099c0618947234621343ff80a9111d030e3398ae10b1e3c4a056c673068a0a0a053c9d914f22bec09d872919ea067c56e404780022c845898a830e5204ec8a5916515ce448445c8dbb18ce1a52017c6a10ba9009e013801b159a2b3c55082311a422b640008ad7154238f46ab89cd17f20b6449a8313124a237c14e8005156a2cb45458e9d05ca0b8c186804b04de288c3c581a5001a094c054888f0d7a1db2013c00100360fdc01389dd161644ec57c8f8b157a251c44f88f311360f9c1f987c51a421fc40018529161a294c1c6402780360fdc013802f0846348402384750c31011e000859116022c6432f8b931d32135c05685c0805f011c5fc80a723ea00bc0f840a790fe22040614047800227b45908b1316021ca48ed8c67008e17a444182210d7a41ac8d186b90a4e19d414e404780022c8458080a911020c8c0538419158a1f142f3906703ee2a0a013c01b07ee009c2118d21243a164402381b500023bec58c404780020c8c6a68ac50bae11d41a4889c804f006c1fb8437004e011c0028bf9005e024c0c4402f90fa1cbc0174189800241f44419219156e164444d88f30fe2039641d8578808f10dc013801b0efa0fdc049800116022c848a5916515ce29ac40e81451726220c8908bc308e601642704027803647d41fb8027008e0d6423a834b0865011e5fc91db03ba011c017c72d005e0622013c00123ea2c0454d91bf23b610541a9817f1a9e46148c880e50e5a3b243c5802705821f8221bc01b07ee10641ac80a68867346c54840a78002220443f802901862c040538b1888330004457888110fe030c590914b16022b9c208c8b9224204a21fbc00115622a9c68d8001156219cc1048ab31ef6227c55487ff08ea468c4e2816d15460d645558c67111e13cc7f7805c86bb0c7c121839f104217341abc25b04ae3aec17385af210d0d0e212850304860c7c1cf8cb70d36208403d8eba8093015c035835c8037006c0248361080e0f5c17e83f70712))) (q (q (ReplayFast.packedGroup 6 0x12c032419f80022c4c00286f1157d029e053824f1102067a053ce9f17f207da032c0a700ca0c7c1cf81ae849b21dc4f28589055a3f646344249842a085e1f884ba842b27e439488571d3e223c3288368804f183419b8799004d029e05384750036085c2d1860d042a226c32e82f8842f029c23a80131b7e1bf400d85b7042a226c5dc8b9713ae227416288f9042e2acc3f58b1a842f215c1e182490fd62b8a10ac0a70026006c2db89e115562c3c37e87ea83fb000439489ed08ee14cc4cd80391106088415a8219193a2e5a055c58b0a06050c3f882ca814f00040098ab100ca006c00086fd04d62c4c3948b2118ce029c0fe80aa826b00044f684770a66266c01c813483fb10042e885028157000437e826b16261ca45908c67014e02ac34280b2826b088440240b38c3e090c8f488408157000457381fd1ae1029e0008b13164227b48d08b19079622d445b84b10d5a06ec382894b014e2b9c48c8908814f215c29989251ae209341844065842e04d40538013003602cc58a8a9d1a921fc40028ac717721f142db828301562ba4032860d042902ae10f87290f9640dc5fc85971c76220c14e80ab12c62eac41c40b3814e085c09a80130166006a0fbc72904fa067a059cbb90166099c394885703ee18345fc81a903c61b74447871f1c761a12024c84110e221cc2c1804884cf02cc00281e5157d02ce5dc800501661ca442b826715122a34124828284cf2ee4059872910ae0a1c10f8bd5091a3a7c5fc85b704ce38ec144829d06261b1c4af895711720e5460581b3056a190a143c21f17aa12345dc824904cf1a1410d861f0bb50926394859711060c9c14340b3800a16dc54a8abf0506099c0594217826a004c00d89ab1556085c146824915450a365598c6710ae2a7c14189c3083a1c3c44a86c314dd0a0e10d868510963eac06286d31cd2005a125c8ed1385085e09a82170493006c30685a30dde07de42081f6842f029c0098aab156626ac09a87c500362a8c543821717aa123454389c50c3e09245378051006a12c471887070d0a09163568faa842f215c313821718ce3a7c4e28245110609245378b270462223c3ac83f1113909268c783cf0e1d09162cb85990b361a143118fab04a2318a118c88106562f0c38184770a9638c44b984790c4504d605380130dfa006c2db813508ea36fc6de89c10fd62a5a09ac47500262acc5558aad150e421469f88b5026a092c1248f47140e22745c188b707720a5a0f2c401213a1a5c406831d03ca0bd44f18840842b1bbc42081e483ef10042e881e58b1636dc2004155a31e41e4387909d1d6a203418e8b5c826f000458c8b131a921fd45ea89ed0796119c00740ab91b6003a053c00100262c4c3948b2115362ac400d91a7014e00045588a9b162646fc5ea852d0f8a02ac562848d0fe227b43f28425026e168c30690670dde210419c87a9147e16a209bc00116262f540008ae7091a27b42db861f0e1e003c028846508ce00d471884d11d22086c34284f4815700044f680ab19ce1ef2053c00116261ca4590885718ce468445a88b70376440444a40298c3e1eac2c580a703ee427416e82d710f226340f185f88027004c69080010026108c0148b0b026e17ac57c41378026348400080291616004c104847500022c2c2a685bd1579047e00081548053047c0148137002500a600d8013023e1bf40148208826f108c69084751c2248742e540298b6e001401487eb1a421534560411f8002004c104801b1a42474c09b811e82ab36ec1f24137800234841f280011086108c6dd85970c922b9a08fc0010026012e69082091536012c1f280ab87d62efa025c0011a4201ac00089ed1a422c648e991a70fea1fdc1898957041246fc3af8423003616dc56283231e961252013c2e71211004e0558f99000202ac0098b0313e22c34590804b004e006c2db8a9d226a087c5fc8e3d206e0c4c4ab826f1bf5004e00080ab13e22c34590804b004e006c2db86fd0d0a00143f58bf9158e2c6c00989910fe22a7444e889b206e23e2009c83b0ad2173c00983390f760e6a055c02f015503a63d6860116fe131c5e0811f0eae22a2072c0e51016373c7ec869103ca0552055c01b0096009c0558a93048a001c0748abc825f43c430040e980022c2c1378af90b6e226c33b8679113a0fcc11880e880570004585889d07e6226c33c867713ba00ac1558273026e4552074c9dd06f223fc1af8937053a2be456f913d028a0a0c3ec859b042a224c07482e3025e31043b642839786308c8aa426f8fe2039423a40ab84de02ac141823100350a0e00080070036012c10d802715362b1414191a71e7e21fc8e9848d082a039406a8dcf0d22178a141c00116021fc43d5860f0b662dfc5e09177094a19744fe40ab84de001c0258027003616dc141828d01550b061a387d9110502ae44e889b03222fe401480ab151a087c81b855f1bf502ae44e889b17f202ac79f875b152221f46ab8c291a0e2f0c179870a8157064429588f906261adc4ab8ebd01550a365fc877d003616dc3f884750ffa20ec2bc8abb23fa2a2463788f104a50a0e000826f000e012c013877d237e2b9c8a588b5028a22e414191a710fa1cac5e18c230c9d0a0e0008829158a27b43f8857916321fd441787e511021a52137c01b0096091634280a68463179c1ac86010c1e) (ReplayFast.packedGroup 6 0xa1e000912a84fb00046b24267800227b2129c0011631093e0008520848b0004558422180022a0a10cc00115ad08460008b12841f000458041ff80022c820fec00115cd07de00086aa83eb000420d41df80022c2a0dec001153506ce0008ac4830700042d183710ac214843be818300ae14942fe8e110e52361432e8d8b0d5a194c27887d2830700042d185610a42004c05b81831c21003e35988b90ffa1ffc3318061001e25cc2a581b3037a28a20c1c0010a421fc42b086630efa227c1f38425066e419c62a89a707ba30ec15691cd04d20e1c87b81211082191400b40b78b46012c0588a4f0b6202da009c00107ae0a8c290400f8ffe1e4a006c00d001e34840098dbf0422060c2118dc115bd06960008b0b1c222be20c1c523001d052610d86850ca502ce28185d10165003e000800d16162aa40028149001e2b7c2cb8b0d0d82004c58288b5106620d44e1869515bd003e0008149001a2c2c5868013001e382c6df8b0708ea22d444d86330fa5003e000800f001a2c2c554801b000a079455e4149801e00340098aa9003600043428b0b161a001455e80a71c1602be12288b4814f086c058804b0632008a03bc6850da23eaa007c001001a2be45858b0d00262c1455489dd0036003c89e8adf1a0e45644158005157a22e4886841d020a012c2cb8182809707740588fd91bd20f7c153833f00ea14543488022801f00340078af880571acc0d2400f800200345858b0d00262c1455489dd1c7a003c70886611dda000c2948a52801f00040068b0b00262aa40028abd0036168c041800116162c347058b0708ea22d435e802a801b0004009804b001a108c0078b1315f601b63318d2111e5003e000801b0b6e012c0068423041234840098bb9001e1ca408f85970a462b9a007c4751c221fac57e400d8002012c009801b001e00343948bb9190202bc00280a716062b1c71e8d57053a01b45748077194a1d7444e8219058101de1af89a306261ca43e280770b1a165c041c0b103ba48b203bc883176e052401c406d9aae38f40028ac70e5232045dc85a3010601b40ef8a9d084a0cdc03b8cb71636091c4168d3e83bf1ca410f87ca80db1ca44418c811c7a355c1af89310626255c14e80050b6e01b4744846b092901b639488830b4623f456385b70f8a0a6c0368a9d00ef10946d98123108201da041c42506422ee4394831306be0b6401c89a308ca36d454e820f043e1f2c23280830a9612cc6298c13048e20a41c382a10241020e3e281a90106210441c82a111de048482f41bd8b3a198c27e863e80db220420a81bd00d9029e00d804b00262ee43948c811d3e215c0538e3d03fd0776346880b0bed067e3318a28814f319c74f80050e5232042db87eb15762bf405385a3033e093c441828906be0a740d4893110820a6c0238425037a2a4403bc39f090636c403b8016837b087c26f8bd5144611ac2f0419f800a2aec3948c81033e0fd471d889f016219742d488e0833f001455d84250642319c74f828906260d7c0d48039126e2104232830d054204846d983870f8e2a42053c729014e2b72057c00f001a012c0098bb915662a9c07580af1fde19e454f88f3113e0f9c0ee815f8162315209ac6ad0cb503ae39488571d3e2a9c64080eb11e20a24060c06120d6499205ec0b107be0bfc52788a9016f144c32d40af954e2acc3948c8105121af471b88b5153e388c0008e9f0f66227c32e820b11c202c42d4400d801e004c58a801b0b6e004c0258aab017a2bec05789e11aae2fe471e831312ae0a7448382d9133e24d44918379000a2afc2f3800d152a03041cf842520ce36c453e8db308ca04242d080b7100204cc1f381d3239903063598d3d19ee167c3318145106e155c866815e815f006c2db801300962aac05e8afb0b6e168c4f080051aae38f45fc8abf05b20a74189899f01822a5409a819f11061c9c6df878b016202bc0d7c6ad0cb6143491640af916a443441480af0a2a1fbc32d82ad1151067e4f0803908ca0e7c2128db0826b1acc67b866303be1dba060cd5717f238f412940bd93c22bec8a48ae111e2355c5fc814500ca23c45fc8d5710fa09f2032cbc30379003e000804b0026006c5588b131642003c03280bd00022c4c1cf8bbd183a091c69f83b7234102f60008ac500022c4c394885718ce2c0471b808712620f242d18135110208842f3826b0b6e04dc3e2819f1f6a1e0414c84b108e2356c2d08a83016e030405e880102660f341f381d3083a47320cfc59d03f904de0008b1310ae14cc492847712e62c648d08eed03e904d60008b130e5236ec562839f084a36c47aa8bbd183a091c0918d3f002e20a48d080778bba12348048b2e80cb00045908c6716022b9c6d38c29163201942c685970b32166c03b8ac50162298432e8711245901de0008c670e52215c4f68e3704a2188c10c8b970ebe14b409a40658e52220c5c9832700c9003e0008b2100262c4c0258c670e52215c5808ab113da006c2db8a9b237e469c003917f23b21fc429687e511020c9419380650b4604dc00780b1245a1a342fb400f800227b429687e5064e22043598bf30e3a11a4007406580022c844f68ae7093a2f0c381404b80ca004c104804b00ee348423a819f000200146a486f11511012e03280130412067c394804b00023484211811f0b2e1114573404b8002)) (q (ReplayFast.packedGroup 6 0xc7c00687b701ea084403482531dda40cc20e81118b4a36cc0c180bb1b6a191c7ec850f0992128c24540698f8a1cfc40386710b4a02c40d788b505b620a432e80690fd103d6339889f07ce02ee21290670311007e058865b0a2a144c19f83d48013014c00f8009014a02ec078caa1048a034e0b68aa281770c8c002821103fa0a9c10c87af116a1dfc83e40a5956a06cc0b68ab6803f2a9c1078005157500260298009003e2714550824515562a7c55686731a36123c1e987f90d763fbc043c6512065007e135801f000a06fc108401f852e06cc4e48abf1582468c15586bb0025002618f800d0f6e014c3a887c50e7e201c00489c5154209145558a9f0ce6346c01591a31fde227c0548c9507ce0fbc1e48003121a14b46bc85c103a622042ca91cd02c2107475a83cd051e398a004c00d0ea2007c0028211043202a471b8c95010e0f24299891f120a237c135804d0646179c135813b044233244908d4f07d204440048224803f0034403873f0f8a1edc55a82971ee61dd421d8671091a08dc2e4909b01c6144c2868a710762007a029c0d3001a02940298b1503fe2c0c4f88ae9226a3d1458d873102f205ac053c0bb1c21014e05280d3000e003407a80f1041e088c40380530436029c0ee85ad0d2201d2078c00d01a6001c05280f509561ed47b980f1054905ae3da84ab0436296c7a088870e821ddc0bb8a0f047a0ff41f140f18f6a12ac19b842503d61ddc07882050ed503d68fe88b51e8a4922052c0d3001a02940b59134814b034c00380f50542083c10880a9014a08ce0098252814b029405b40f5801a08cc14180f5054b2bec57e844b152103d600682330b46003421281eb054a03d467542a5a0ce109419b85a319d6372c16687410c8e0e6c459837b1c1222a2141c00d04c7168c49440a5801a014e35988070e7e2fcc45a910d083a20a459f8053047a0294740833f07fe0f7a0b5c5a309561ed4307837702d61e347358a5b13ee221c261843d0eed08ce55d8a89157e112c56088070e7e168c11982630ef2029407b91c284c7084c172826311163fac28a80f684c7198c5308bf28467201c39f85a30465088e10882a71b16094a0f5cbf30d66198c0f540d3801a034c5598aa704462a8c6838f452109088e0698aab1566168c5538245138a00343db827f153e3fbc0548e37192a152c11183b31559088e1e9817905b1034e00680d303fe084411182a71b163d14129422381a607fc006820f04fe06cc25582110f6e09ac7b981bf84a61cc471b8c95026d05ae2d18613044639ac8a240d3863e00343db839f000a06fc212833704fe0bfc06984ab18221b143bb8237054a467c1418b0316362ba420580f10e823d540bb90b681e3316c1d18c5f02de48b2069c337084a0e7c3db811908760ea4082924301e21f7c069877302d612b413142ff8f6e1cfc4038f7308760ea4256826302d648b213fc337084a0e7c3db85a320ce36c47aa827f18fa0ea471f8c5f07fe473461d83e085070cdc45c814502ba2984015865d11661c320dfc7b7000a2afc55d8ac70152004c560873f100e316a009d0331b1606fc682400d801a058c00941259d7604920f2c3370c3e0d0a0c6c84b0162113c5044079884a07a403c83a11f6d009e0138425030613246da40c58c3e162c06291e920f23eac0f380510c6215ac6e78e770619055e03b801a824b0c7c1cf8eb523a217341c2845b10420494856400d801a0792074c4251abd003600680e906e21f140068157031a1df40cd84b8831b004c00683d7049e006c141837d07da227417e824f031a289c2bb4157801a0bf41eb836102ae0bfc6a4857685ff003400983d7038a0df418f83391b9e079c1ff8dae82af003417e83610972004c1eb824f00361fc43ff87fd05fe1b042cb830906420ce42bb821f02ae0d4c1f38a250c79055e1278559084a055c18c80391c760c4a0abd09d063a0ff40ab43398a06004a190c24f0ffa1ffc3f885590cba226433783130a0615dc10f87ed06331194186c61f1f56162c06291e920f23a440f3884100a21bfc8d743098b2e1ca41d283d685ff0034127801307ae006c34280a7054503a607481e5803616dc00683d70ab2004c37e82fd049e1fac29240e98036004c00683d7049e00140f2837c802700342b0824f0026108c3318d2100ae226a009c00d01d212e42f783710ac20bf400d8013019a0df412782fd07ae006c25c808305a2149401792570aed020e12787f100ae09bc3a2883b0cc6165c77a87e680270f5c12783610026020c16882f99b4e1492168c89b1c2219740534083849e015c2ac8e3d084a003a025c21b0105003e3f983b5221a0414007804a83070cdc6d9879913bd003e35980a9028a003a074c00d0ac20bf400d818306c20b4402b8525001a0bf41eb824f0036384468f821f01d215da168c00d00360bf40c183610ac2093c17c80b71c221584127866310761d1416842f9801a006c17e818306c20df4066c02f000d000600080cc85eb000435342f380021a92177c0010de10bb600088248417000410540c980020322035c00100d500f6000803c85c7000443241138002044a16ec0011e4d0b5e0008362859700048b242c380023c320cac00103290b0600091d2856b000425742a78002452a150c00122fd0a6e00091a08533000490c429780024802146c001118d) (ReplayFast.packedGroup 6 0x1cf4864406184823f642044031801200c400687a30e7a162c3a782fb002e078c36b87210d160c0462f8fd08063014c018836106e20f5c0d68009001a02242fe840700c212e4044852500ae1d440ed8069075d05ae254849f1fb248b4074816f18c205da034c58f0e622eb460a8cd30fa60c94193852b08d21ec2030c08900ae149420386d10b4a06ec1d780e30e6245e43e9828f09e2194c32e868b0602170c62f906d110205aa01ec73111361f4c32e88a6806306b40298009001a00f45598b150ea2022458d80310e622a740348ae919762eb4192832720de2edc65d8ae903fe2b6437e81db150a2d5c0718c150cf61efc3d886cf1d7900f60d68009001a00f455583b501122ab4018844b150d00f60d68053001200343a88089007a27841088b0f15a201a4570858f036244844a38da917860a7403088d30f06257445b82eb03b629f460a8b8d092e1cdc3ed403d80a606b41da800d0012022401881d302f21d440ed81bf044207f416581bd0536094c0718731007a220c1468893064e236c29587b0837f003400481ad011200c40ed805100a605e43da858b076a074c3a881bf040a224c2258ae314fe163c0d88d19182a1974246850109d2042c25887b10f5e236c35683351c82317a102c1d3146a26545468e71152e1b2c36488b70b8a1cc444a8b8d05d61f6a0edd18f03d241e436986d706020c3c00b41d39516112c56940898e7e201c0588451149e02241ed88410b56212c34385ad060100c612087b700623f643458c5f0ae506ee36881e921da185c38f85890b060c047ec8a4f0d0106b60d681b983fe012455941b58f6e0c7c410801c835b05e40298009001a06b41228211059606cc0bd81afa40e094a0d6c00d0f6a162c0d689c515422aac54f8aa311aa49645e18c9511a60adc1e98301155a00740f186d70e4106b6002817b2492058445b8241063e140c1cf841d032905ee3da858b0e7e201c00e877503c61b5c2178dc906021c820bcc00900d200320b5c2131a9d05860028abf1512035e2258ac080d31b4492880690d16317a034c6d124a20c4418e830080a700343128008809300145634031863e09047ec830718be079c1ec817a803f0f6475a8460803b201c02440098012007400f89d9041e2a9c06980671599007e00e820f154e003400487a30e7a007c0028abb0062058402980d68063083c00282e915750076004800d00d207fc122816b003e08642eb80e3044200740188e1282d701a40ff800d00121e8c39e801f043204c400381b302c2014c0fe82a7059644840da8c2881a70214006406980121df400f806902f22b644f8816b156501a6006800900d206b40b0801f0f461cf402980d315b20b0c5598b1b1976170c44f889b0ff20d24164827b1105034e0d780d3154106be00687a30e7a0cdc21281af113e0f9c62a83dd02ea38344c6837f002e13742658176835f19cc3ee8299139a341c35b8c29105209cc26e81b71c39035e21283370f461cf41d385ab0ed237dc1d083bb074648b2029cc8308fe293c06b80950dc6014a0d6c01f00d2001c00680090f461df489a8ab5052e346c05281790fe2169425280a102462ec20bcc6630d6600fc45a814523463dec723864f0556123a0b0c489141e3dd2034c00902620032029cc830b4a293c00b81750cb6195437c853703ed007e0068085001300340298009000e007c1b884070ac2093c0d7837d0ac2093c3398361008f01a42c88a28803f0024029800d0ea2007c58a8ad903fe2c0c4f882c315662a7489a89471136227c16483e7214e011c58d8179175a41bc47482d90d72199449a9126803f00240038053001a06e400f8aa7041e276455d82a500d2019e334859119a211ea00fc0530012001c0dc800d003e0a8410880a902c208ca00fc0530012001c0dc800d0ea219cc68d8c0902da227c1f381bb00ce2aac543848f1546112c35686b3155a169400f40678ce6227c1f382c902da30243a88e3d008e074c5708b0f152a419c4748a7d01c606b403341d39c7a19cc44f82c91ef605b460481d30b8217240df90671ce2112c57141d38ea214b40098002837f038c4b6844b14d906ee339889f1a360b247bd91a31812001c5448f91153e112c71e80030a5a35e42e085c910fa038c1a887cb0c5906e60068219159a2b4455a8a8b08962b4c03fc1eb00d10026029800906e2101c2b0824f001a01fc07a81af80ae346a0b5cf2d08f503d6403831f0ac2093c33987b701ea17bc16d407f8ac2093c33985848013014c006875100122c5456c81ff160627c41618ab31f162b1c4a382d7113e0b241f390a7008e2c6c5d680bb1975011e3e280030a5214b438085c10d5a16342c8801e807301fc10c400980a6003400483b5165a011c457816b15f62a9c1078add19ea251c0d89121031201a47948afd1b522eb44238313201e00e2034c73f100e01a20c4c66919a611ea034c42500d105ae0298009165a011c1da800d02c2088c339816d1ef62b840098ae282c310943e2873f100e19c4034c089016220a491683db116a14342d58134808f00240298b2d00d2058457e8f2913b2083c553815d116e06ec4a381b91b520de448a81db076a419c6d9804716de24020b0c0f50019022605883db0fd21f9c2b685cf055a144c1ff808881eb201c16f873f084a060c05d8db5041a398c3498fd880d3)))) (q (q (q (ReplayFast.packedGroup 6 0x93c00483890076006c0138005067500ae00a8009071200ec46c802b155601045598245138a00241c4803b11b2006c0ab8aa9004e092419d402b80120e2400a803b11b200ac020c58b0c2a140c086835d0ee2050a015c009002a0e2401d88d90036009c1764015801200ac1eb801500820ebc1c5857700a6025413f8b2d01c6012204ac02b0ac2005402080bb00a700241eb83af071615dc08881c50675010601583d702fe0dc200ac02b0ac20dc41eb80090712006c02083af071615dc029809501760cdc0c18bbd002a15fc05b85248177093c3318584812b36d40e283bc80a70f5c00483af071615dc2d1824f000a0df42128183017636d42d8850f1fb21a3432940418712046c7a786131ab615ac02086a9012a070c0e78153009e23aa020cf4f1152046c83382a906f900ae004805301f623643db831f008203dc559824500562a9a07bc00901f603da020c05301f6002446c81110b4a0e2418f811f021a01043238123024200e428784d5002d047e12b8c6c8083169402088a90c1504462128110821b12fc2618eb51b6903ee83380fb0276418207dc0090276111a030cd3d105619c2029c06100a627145598245154e082c24240538012006c02980f791b20e241c78a8514fa0bb419b8015084a060c5de8db5048e341453f80b78e9621042888e4507fe02ea030c01b00c227145598aa9048a26ac5538aab190202a40698a9f002602dc55640d39fde38dc14440618036014c004838f14f6088453e8729069a0bb405b847480a700241c4811b1e9e419c0a88d5b0ad63ad477580f701f60104454880f002e0bd418f82871b0d01061ba82a9088e2a7a018c663159900463da860f06ee12ac3c881a309de161c17a4009801210c46028009084600c402088c31a4201ac1048011042206bc0d9401182c60042020c523001100e625f8e4c80630024104852301a634842118031042207f412985970e62047a018c00902c600241048523002334840358423000a31bc55d8ac1156e1abc205400d80722a82004c00d00120104076806903c608a4028858b028e03dc008842f0e7a0e8c4f18fd9063a059a008c0090b160034020822901da01440a380f700c2014c018800d0f461cf444585b51e82123414682051542004455140ed83d20e8482680ed012e10bc08b882108ba0af418e81a104aa07d2076c7a30e7a263400b879b09ba160c13284cb10e2490c62f80ed0579005621c801480c30024020800d02f21e8c229873d002e460465c82fb1a66134c7a0400b849e101c33484b907ae002c66983ae80171ed42c583d720f2463c0f48061001610a40e48161172a0434438416188521ed440383db0c6a1dec254849f0add002e8c7862b0f6a162c25c859706c20074318852500ae15ac272848d001504361d0869a8017093c20386690016171c1a488a0809341541274041809200c4004800d00822acc0b08ae902de0bdc2cb81ff0b161ed43128ad90cd2349c668848d150a04343fd918e82df2ba42cb81ff0c4a2b64334861d03fe189456c86690f6a162c574918f00c218c42b5829e82c30034004803102de0122020c049006200240068041048a2aac0b881608083002402483b5006200342c587b50c4a06241338211043205bc0fe86c10082201c00e8503086a06a40de88291fe23f8c46d84b10302043432e848d20f20a32020c00d02de07f436086250432164410882670536094c0d681bd175a38c425b84b5008213ec45d41ad8482140c18f8fd9046e317a0b7c17902dd0626004800d0c4a012401881ad02f206240b8c00902f210a400682f703c61ed41da81b920ae18641f387f108be10d418e8b95134e05c411e849f0ef506e63128ac903a61b044038ccd086906b6312816f02c206264f08ad103122b820b0c16f0f6a007431283b502c206b430c87f1066a35c4571844b151906b61208503063e090c7ec8c5f105207c445b416f8f6a05bc0d681bf00a200ec0dc832d1fb106fe0b786150c4a1ed42c584ed17ee130c1798017062e07820dcd18f03d23f9417341ad82de18543128241063e090c17981e70ac607820b0c3b5165a074a024c1b9009200c400481ad138a09145558a9f02c22a840dd8aa302f3078c2c58178837719a40d889c31f5a0a5444f41ad80920024018800d0376189400281e30b1605e40fe8219035a197468c8cd301aa0884315918f039a0e840a741ad83c6162c0bc81fd0f6a086483c81ad04421cfc40385d3182906ee0d98161037d05e636e878e82c318940064049801200343da8625044a0124122801d03660c8c0dd4049806200240068625044a05e432e875100922acc5558a9f15462a8436081b11386349c3d7841f08423eb425a81d480930124004800d02f219740b04225801200343128031044a07fc5598ac71cda2b62112c009001a05e432e8031044a091431282190b22334408e8220844b00240bc865d044a2aac0068a9f138a1ed432e801d04662ab211bc1e71b5d08ce44d889f07e232544674225801a05863da801d02c235ac2814205800a06fe4e480671569012602481fe82f305e4004800d0c4a1ed4018801d20f206b41e18ab2835b06b40ff8ac7150a364c56c41ad835a0c8c00281bb842207f410c922704a506b655b92491ae105e6004800d02df18542c589390e36079c1738c5f062e0c42034c98d0f46) (ReplayFast.packedGroup 6 0x3ad427a8513056a425a04ac00513f20cbc3cc80830492034c4148f290b4a22a4086860b0246005c2c0808b8a2615c202ec02f157e2ad455d8297157a319c68d80a9113e01748d184f2800f001c043c0050b4618345f186ef010e3ad421686d9122e423429d8697045e22f2043c005148a0e5c2d1860d17c608b49178073003214ec2fd82e68013204c00240078b46001c10881b303fe077c107872918ce00240ff821103be020c023829a810700141978d3f116e01ee1238079883a17fa004c1ff036638dc1358137000a0e640ff832f13fe3aac3cc80091a7a2fcc414841d1b9e1e7c6da40098d1a22a40044007800e168c0274067805e2c3457c80558cc61212027c04b009d014e0028303169d012e0028bb9065e0e5c02384751b7e23cc025889d160a2c3457c8b0707e20fbc42b8677010d011e002832f008d013e002832f157e2b1c544844b1582011e7538e7d011e46da003c00517720e64197804f000e011c1f3808b06da014c23a8dbf00960692029c1410009001e0038ac6809f01240028bb907320cbc4ff87990a361a34454800908ea36fc025889d160a2c3458383f107de215c043404b800a34b45878b1b15fa32040694049800a0e641978abd13fe1e64696868d115200245604047913e198c3378afb13b22c0c10a8af8808327e4069403f800a183c1978799021a22a4484402f86820012015c3fd1c85007621083688037496413a40159c22226c3348acc801f18540868602801b1b2c7ab40098b4a1122003c1eb157500160038005001208a4083800d246e21841eb400d800a001c11480ed0052006a003c0051832001c0048005001a041c1eb838b075e0e2400787a3002a0df419b8255217e1da4422883d248500560038005001a0f5c7098370801f001c1b88009000a003408383d707160ebc2b0824f00360bf45e8821f019a0df483384b901060b4468f8524800f0014004800d088e08240048005001a111c5538245020e0e4446c8389000e2a7c5598255177a42fc422826524861d1c26584dd00362aa4082803f01ca143c1378b7513150036098802e800b00340b18004801b00240028d2100d60824211800d088e093c2b0805706fa198c185400d80120e242188d2100d60c7c8d98461050e06740ca921500170c7c2918c9b0a322d74379400580120e24002800f07ae002c1d7838b0aee0c7c00682410f6e140c62f819503ce3ad404d8462801b0014007800b002a0dc400d83d700120ebc1c58577063e12e42ac824f071202cc12185030c3e1f040f2852506760c8c1f6800d00f61974342869b0b2e1b0420e8290801b00241c4831f10420492005c00907120014006802b12ca005400784b906c20f5c31284070b1e002c1be801d240e149200ec7b50c5641e431281e9003a05ec08b8001029e0e8c080400b800a00ac312800f002a002c0ed402b800a003c1eb824f003601e4151400f800a00241c4800f15662aac01588d9063e01040da824110ce40cc20e81950a05010600480050056236400a800f15462acc555801b00821ab436086851f5501066c580b3155900ae093800f048a2714002802b0c4a2a8423d80a3001e2acc00288b502f64212015c00f1552006c002824520f2055432e8caa801f0014004838f088e003453e8009088e003418f8389001e0904176842511a1003e004838f088e003400d8a7b0b6e1ca41c789bd04420e24223831f10421bf417687eb069a109453f87f110820932006c31f114610240f48eb50136160c3db801b0c42158c392806310ed001600a8009001a093c1eb83710ac212e401583af071615dc00780050172101a002c36106e2093c002837d05fe149402b85fd113a45e41f391bc801f0f5c1b0801b049e00141be800f05f100ae0158015001a17bc2b0836106e20f5c127800907120104003837d084a04645008407118219cc023404186e2093c0f98055080e091c682852501ea0a8a015c015001a0d8425c82fd0e52006c2b0837107ae093c0048169000e0df400781130699003e0258597033d00360048015001a2aac0158ab3001e2aa446c87b715462a9c02484ab1ee60102024caa3154e09140b6890e80572acc0078aa9154e00241c487b501e21a7c25589651e8241844ce8bbc801f09144e280ea801b0054004838f001e003453a8a79150a29f4004802b0083369c433402b8d6e00241c78221088e1edc18f873f100e366c487867305b500360048015088e003c34f802b001a07fc58a8b0315b232ec0208b1a801b002400a800f0056088c0048447078e015412b800f0e2e005401582b3009e1a7c3db800d066e1094596805307ba42dc7ec81751ade05da006c015001a001455f400d801200340028abb158245ac020c0ad175900ae22380550f6e0c7c773804f0e2e0e3c34f873f100e00ac0ff8ad900ce27c40ff825704da11ec020402b900e1cfc22387b7063e3b9c02780550e2e1a7c015820f0422086404a83b50092197c023409584321f1412b826d0ce20102015c4470d3e111c3db802b165a019e0248053915e019a024c16b1ee5010630d8feb00ea1454921814a805700140528aba801f0024223838f002a006c0b48a7514f22a141108a7d137a29ec35b872911720d3420e82ed11e2003c23a4015802a00ac1eb8009071200ec1d7838b0aee0104004838900760f5c1d7838b0aee)) (q (ReplayFast.packedGroup 6 0x1c0fe81ff0366099c02e82190596220c8038729130a0cac5e191b5192a0984401823080bb001400481df04221ca400381fd03fe06cc42b804d00ba165c36089c31ae2187c441829b10261a7432e80c480bb001c00481df042207fc3948857009a1a1405b829b015d013600281fd036607fc0068211192a0cbc1cb8eab03be1ca4133820f054e088c6d388b51b9e20a402685971c62220c80384b5017d01360028397065e013475489ff117a18bc472401b800a187c2094009800a001c1cb801b160a2c3455e8adf13ba0024567816d0376163c57c8a17192a09d415b83ef07a60c0444e8b07148a1fc4056831700ba48bc03a8eb50da6390202ec3010a1a430429f88408013001c00d805d000a2c3456f80650c3e1b041cb832f1d5622d4004882922b2373c52286a3017501960178adf0d8227742158af880bb00141cb832f1d56001c00d8adf157a2c34582821b00ba1a1464a8fad001a11dc4c3808300c9026e30f88128107107405580b280cb001437e85b7072e026c917889b113a146c1f8867e80bb00bc4ee800715be2af45868b0515f244f46838829106620d48ac8dcf11e2123c006865d0cee455415b80750a1a065c329401b800a0e5c003805d0036278458a8ae100ca2b440d8816d0b1e2bec61189f9142e194413a89c3117222dc17088310d5a2c3c522864b0e361c8472081e309b6005a032c065000a2b841cb832f1a5a066a032c005072e0cbc6968b0f016e001419783971a5a2c3c570800d13f23aac4f08afb2292341c7f78d571852051414e8d63083a01942ad87d90be6373c0f68109009a0e1476c89ff0065006e017805d000e1ca45dc8c8100362ba40418cbb15b2401c4418493142e0cac14e87c3176e05cc66281031d0e004c27f4083800a001c00d8ae917721ca41cb832f1a5a2c6c04180b9000a0e5c1978eab148a373c06088210571030618f831d0177427406240b9800a0cbc1cb8d2d163602de002821b0d0a113c75a8397065e3aac6e7804d245d020e002832f072e34b458d8eab1606373c6ab80a7009a3aa44ff88bd00ea1204317889112750136002821b0d1a143442c83c506dd006e5dc805d000e013400287291902319c069801b1d3e09240418475072e02b4522831f062e0c7432580b7142e0a240068a8d000a1ca474f8c81053a087409540b784923a7c3948c8101a6020c3f987f110ae319c5648a8b001a223c2a5817d07e224ac03a889f0a1a06142a390c1091a20a47f1823123ed006e56e8acd19ea006a026cbb904923a7c3948c8101a6020c23a87f10436013434280ab0137001423a821b0d0a113c1cb80ad245e0c5c28680170dae0522026c0050492086c394885718ce0e5c56e800d111e14cc1f888df113e19740c7818b015600147cf8a79026604e4084810b009a0e1476c826b013502ae20e8eb511721ab427a409b848e00cc62981ed0e0501760028397065e001c55f89c9156e2b1c3948e9f1a5a32045608c67130a017404d916b00362ad204dc005148a0e5c1978eab1b9e2944538824b04361a142278eb5245e14342a38859091a26a41b7405d956e272455d91fd185223c40608894803b1bdc180400f805e415c4819054800f003c0038219036601740ff8005072e08440ef872910ae3254133803b0c2a05e404f90e70b2200743dc80ab0a96014401a848d0ebe3d1c69882c705b1003e02e8007001e2c3455e8acf160a325404d8619013d026e582809b20ae22ac2c8801d0cd20fc41f785c10a5a4552059d033160d003e003805d001e2afc56889f9000a27841cb803b14fa027c009c5910cd2415480380d901c1003e002839700ba1bf40038729177232040078ad9158e004c04d803b0b2219a4542900711060cac07040ad800a29141cb88210405004e3948493113619a4041400f80ba001c0078012813f00142d286150dde439c301409b800a11d41cb864b0801004e002839700760cf44db80510246084c5ea848d0c2a439c01a400f977201740098249001d020e3948c81113622747a383f111f2124414e85b90205004e39488570026027c560405d800e01740d9821103fe077c1078219192a02a471b8533175e152c39d82670bce020c414829b012a06f405183950fe2373c3728a0702fa3b2416c4095800a0e5c10881df0e520cbc2f38799063e043404d87f10eba3d1c3e08213164a35cc142405d805e001404a8bb9000e01745868af9157a2b3c89d8d1b091e23cc3f886b30146210441f831480bb00bc04a8bb9000e179c02e8b1515b22c0c5638a9d05ba189c39484931fde0de410e88ff200e220c2e185c106560eb4073405d812a2ee4003805d13f202b457d8ad11a3619cc7f78f7b1aae427c33887f108ea19448dc80a2815b27e474f87290106034c12488291e522b3405187f11b9e3d1c2dc817d09222292051c005072e0cbc2e784eb0e9a1f9c3f48513040e3ad42ff4095800a0cbc3cc80071772025458a8ad916062b1c58682dd063e1ca444d88f319021fc4086809b0b22175c23d9007075a170204dc5a51152182c09187c110821e5a04ac005000e01745dc8095160a2be4567913b192a346c7f78e370152227c2a583e707de0b6429684410b910256002800700ba2ee41978799073227e404a8afb15a2346c3398d571fde427c3f884750ce23dec32885a5115222dc41485cf1b62) (ReplayFast.packedGroup 6 0x12c0598038809700142d2832f009603742d285490b6202e441f8513014613d432d81991b9d041e548839114f103763aa8eb51426047a03dc005020e45ea009c0290026000a01fcafb042a2c0a009c005065e1e6408f854904720c7c13587c1021a04ec01f80d7006201ec06e8acd15f227644fc801281bb23cc06e810e823f00144ef8754821f160441f887481bb1fc470840d7800a183c4ff8587094e050a01fc005027604343e08239065e1e642d2803f1152182c09180170a92160404580d71052179c05c8afb15f22c0c0ae8c670d9a22da06bc00501160c7c43a857104fa14e428787151c1e47aa05cc4751fde23cc44e82c30ce61f7433b83ef1c6e273405c408b907e022a03dc02f14fa2a1453d8a79072629cc49e86732346319c2794049937a29f45428a791fde0852014cac7000a2aec55f802904722a240f580af01ad00a6002832f1576000c1c481eb0b4a01ec44586f50e9613ac0908db10f3201243aa80ab107e144c15a82e310164302001c003183200a4001800502620cbc042873d074601a445e86b1017500a601481250432077c0ff81b30006047c09c821904ce03dc13b810f04a607f406e81bc827316440ef820f0d66197c27c8bf30e561a74441411f8432077c0ff8267023e1bf40b281d104a60b040fe82cb20fa0ca4890800d0d060944766854a823f086410781df03fe099c07b82c1023e07f41538410823f00143d5832f072e1da42d5811f012604cc8bb836481730a7432880b882670aa44548bb0824b0014001812510a60e5c064812b825e041609586e1020904ae0028397025504960018005072e032409784d90ea61b84092412b8ea6020a092c1050105047e0028397065e320c3ce838081cf19bc073411994362ec203dc475050223cc44e819115822af439589d700f500c63348030822f00141cb832f021615a448e4111a00e0cac3e140cb800a16ac11580ca821700141cb832f0ad23ad43aa822d243e0e041dd8265002e16ac02181cd11c5011e10d8046820f16c44994103800a1cf489740f38f5626345958e0304fa0c5c18e8075002e150c6bd402981e6000c0148069800a0e5c39e80690746264a014c10f005203dc23a889d07ce00143d5832f072e1da40648a1b06d61d545e481c6820300145608d2d157903ce00180f3000a0cbc07a80fb233602ea07dc00501ee032407a85550f560cbc1cb876908ea22741f380fb00a20a2c51940fb8396001207bc0050f560cbc1cb87690e8a14743a782bf0982010c3aa40f5800a1eac19783970ed203242638359012603d423a8015143629942d8875481eb001439e84530a7903ce0018005010a1eac07983e71d5222742c387f108ea20ec43840f3800a03243d5832f072e1da404281cb119241ec3a7823f05a60d3a064c005065e03bc29a4019873a30ac00280fd198246da001c00302c60064064800281e3001411c852301cb039405d40d5800a0e5c1ce84d504d2285406a8486819300146158523193604244dc80c88033000c0b1801881db11ec539401981da0064001800504720e5c1ce84d504d21ed480c40ed817e0062073c3f111410356002832f072e10c41ce8b4f048e13548ba8829117e148c73d40198032000a03dc02f157a018664087b280330014690847508460cbc1cb81631136198c57c8d2d15f9002e0028c2b0862058c1cb832f0faa31e400589ff011a04fc00c40099a7a083a001c003042201ec00480d500e208640ff8061041d01ee0048003036602cc0388005047202ec002832f03fe0844057829b04a622dc03d8d04815f169439f80828007001405780d5162a002411c8a9d158e1d44038800281ab002405b80e48007001456c8397065e27c416e889f11360f9c1f883ef20820dac5b680d5042617242e1852d0aa621f414e800319de064a057c0af001201c407340eb915e2732038c005148a0e5c11c87b5017e01440758071081e03cc917849f1d6a12f427440eb800a08e405f80510f6a291462f892f086a0c44254831709d23dcc2be40e781ca001411c80ba81cb001419783971d5624bc2568c5f017e366c2c383d081a7034c071c005072e01c40f3868b245e0f6475a40d3800a08e405f805101a61ed45228c5f125e0c4421a868709520c5c16a85470aca216a070c0b3017503666f1884081771ed405f855500a2231400280bf00a21ed41cb8ea9125e03cc3a0849f09de33cc05d877281a700141cb87b5203203362d5923a817f00141cb87b5065e089c12e40b3800a0e5c197821b016502e63c188b6815f02fc05c8009015e03160028239065e0e5c01d8a63067a16bc24c40af800a0314271905707ce02ba062c005072e00543f88239018a298c27580cd233e103c02a904113de2b32066c005233e01548178acd1d4a4102062c005072e0cbc2d3917b060620fc3f1836a817f02fc05c80090183001411c86d1072e097c522833d136e298c275823b060239044978fa10a12195a05fc0b9001200e60028397047216943da82352032014419e84eb0c8e127c25f803907461dcc274850f1d5202ee436834e80cb00142d18064817302dc0044055805e015205bc0050472168c19783971d5624bc62f84ad2002239a059ceab18be24bc346888c815f27bc82040839b1a0012032c60d17c62ff40028073125d01763e88004801300240ef82110e52))) (q (q (ReplayFast.packedGroup 6 0xc1c48093006e0114010404d800a0cbc3734045801a04bc07a4037800a0cbc7758de31476046c20e8265117216bc3568e9a804306f41c88220803b0014046861f08262f8c12b822b006e0c6c2e64013908227aa006c005001a0844001801304420e440de823903be1ca418f81ff0366099c1c4801d1042140c12187f110522104129801f043200840fe82cb05261ca401ac0450d922d8c01a40458e5217b425b84b5006b220c3ad87d306560ca40d34021800a0cbc30a83570f32153c5ee401d800a00341088003002608841c881bd0472077c39481ff0366099c1078c67015238dc23b813712ce008410c873b012a0072010c005001a084410781ff0006004c1108391037a08e4054832f009a043406b4013801a000c1c481b3000a049c1088267017e077c394801314a23fe48c79079007e08640fe82cb0d5a197442a802f110634642a8832b06520562009c0050422077c39481ff04ce083c00982190e760534054801d83fa0a9c0948c2880270014022832f03fe014c2408b4f054e1034676807911710036001801d0026019c028804f006a00341c4807100362ee40768391152a2a4c1248a8880370014522861f0036427434b840d245e22f48208eb5045e1764273808e803700147d5801b00423a4437f8ea923064102009c005009e00d40068a51118607a400e80030712325c05f90790d5a19740098b1513e22b1c5748b0d15b21ca442a807300f6146c45083ef0f4101ee00281e905e603e415e81091b2101ce83c865d03d2325c35687ff0ffa1e82009c00514a241e405f81e9192e1ab40018013000a2944000838903d241343f8811300be14dc06f88b480bf00145288001065e3aa491782f30c9a3ad407c8e6311220dca027c003003a0e24006803f00ce01c40248031009e2a4c1c88a7a8063001401f80e3065e0c5c18e8031060201d44c4853f08aa005c28290150cad013e002802f00922ee419786fd00060e2405688211136227432e819107ce013c22d85b90cf610742168eb5116e00c40688dbf020226546408883200e0e44195817280930014342821b0c3e006c2ed85df094e460a01fc005148a07a482680310e421a1c1808ea9063a07ea018c6d30f7500760028239063e0034056801d0062007c30c8ad88063001411c831f015a004c00fc09b0009007600280030712003401f8239063e02b402f8b15161a007c281801d000a003402f831f047202b40718a45065e00c400183890091007e002800307120c7c410832f0d0a204c4ff801f0e2600140018389011a3d1c5cb848d0426178c2e6918b04b6115c32b4049800a2c340ad848d009234b458d405f800a000c1c48239063e02b402f82430a0620a403989cb0d3501ce0028503007e032c0188539168e25342268eb48063038c018405f800a08e418f80ad065e1bf42db89ff0a362ee444d889d11f20fbc1628abf172e2af201fc005063e07a40eb801f0d0e3aa201ac03f001a000c1c48087013e0314002811d00a2021c30a817921ce00d403980010a823aa417980db00bd01ce002861502f2439c08e8051006a494448b82e71d6a2f34917849b09d5019e54e83911509013e5dc88d7018500fe002831f001a000c1c4832f010e008e08e88210f32008c08f4031997e0012011c0050a9e4452009cbb9113618643378ab5159e0854568400d8026003401180e5177200c439c86631c2201543808b1515d22c342948729014d00c657c8abb042e00fa011c005001a004c11c8023162a27c45818ae9161a1ca40d580a680470014009800d047209ac0118afb15f22aec4ec8add0e52165c360888311723eb4803832b0842107c178402397720152006c013000600340188a9d07222a1405f8b03158e2c5454e8fef161a008c394862719762b648a381111105010606680048063004c00680e1001a004c0018bb9009e041c03380a500620e4454a80411525019e0068022809f00340098bb90046013c67a8acd15f62be455d8add1786285c4fc8288809f003400980231772000c1c480a500f6013c2868005101601cc1978de310821e7c860809900cd013e02785150a26019e0028eb5101e1d545e69242809f00141978de31082013c4428a30809f0014754806710b202ac3298373045a26e450a40238436013a006c0050026000c1c4823900462bec57c8b031576276456e89f9001a0a2450b804b1599008e00282390026000c1c48023162a2c345638ae90e523fbc640803900962a1465d82dd15b2451c80388511a31008e00282390026000c1c480390096029403d802300e6202c2868005065e1e64051883f2181008e06580b70045028e0c38417014502de28a8513014700141978799030e04b43aa407b88ea02e468d80a915a1008e075802300cf00bc32e81f7033204d42474023800a02ac01183bb17e1012e002832f13fe1a34046831f094e178c03383670b9a095c025808e80cf0014046832f13fe1a3425385e30666012e28488588093373c40d4039808a0012018ce371fde29f44de8a7b01520802014c5a5013216c4289865b09ea0ad40cc8dcf2181004e002802900060e240098039009202dc018804b14c60c12025c005065e000c1c483031aea0daa024c0051772012409380530b4e11ec20e8ad917e62b32024cbb900ce041c024805507222a7201cc0130052000c1c4807b020e) (ReplayFast.packedGroup 6 0x26403e8047016a1492008c0990095003e00185588013093c001c067002e000c042800e80070084008800f000601840ff8425013a18940688c5f0012033441480ff05350086059800e8023005c007801100061e8c2988103013a01d2008c0110b6e005e0018061002e18dc06840118006003c04d802100b6004431280e48023003c001809b0042016c03280030136005c028801101650086007800301360ed40128ad115b2009c0108acd03720222013c00f0006201c013873f0106083408f4025801e0094001809b0006009c0308017019e02642128c55142a0eec1c24025801e098c001402180060ed403f401d804201b4012400f801e000c03080bb0039009603780b103de0082007c07b0056000c0358025001e00ac0ff829b006e005c0398051010e006e04c801a80e7000c027c061017500de0078008804b000c016800300c200ac037803901b601cc0478077004900ae001802d020e0092007c067001d007600b800318aa03a404c80c7112201e2007c003076a0204015847511e622741408191006e0074007866d159e2b4c04a8a8a803b005c040802b006e014400e88f30cba013c29f80f2809f020407d801c806f007423a889d11e60644140800300c20ed43d68039165a00dc007867b016e0adc054817502ee26343a38e7514161e6c2658b4b01ad00ae00e80810efa000c3e2874510762cfc050802b0042003c56c819b159100ae05080170056014400e80810006013c2aa80b1011a0a2c52740a186b20072015c0810056000a040c01d00f7020403d409583f202da040c00300c202fc075407b805a000a033c2ef0005016e00183b515b2074c568404f801e27340338ad8803b000c00e802d80c203a444880ce803b000c00e804f00d5007600e8003165a013c6df847500060ed444e8bb911e619f433d802c809f000c00e802b965a00ac007c669001e226a016c0b719020aec5828b0d160e45648bc4027884e0ab406b400f8b2219a400183b5113e1704164802d0a5a003a00ec01d0006016c035401d80b6009c0768003007202ac00e8dbf000601bc0278b05161a2c1c89e8d8a80b70284001805b01da01bc01c807b213a22741f38073012a03e46e780750942142c496407b800601bc040889d04260f9c03d40bb884a33e2040ce11034a2e5c57d4025800600e40408061002e109462a83bb004a09e422d402780060c7c0134077800602ec03780bd01b601842d1801700ee1a3428480a91876194c8e685b1149d009e0308425004e039a00ed09d003903b623a800300b61fc400b806f00c200e418f80db017a03b408280fd01f21284285879f091637b462a80ad0989041e2d1800300c200e407e8cea8143086c001806f03ba02f202ec0c300ba028408a8265047d00163268004820b18a400241018c96001207fc611000903f6317800481f30ccc00240ef81de001207ac5bb000903b60ec800481d70704002402f805e123a073c45900090386522800481bf181c00240dd94a2001206dc90b0009035e4e7800481a34104002408181020012067d07b000903364118004819745ec00240c989020012062c7550009023e047800481872d3c00240bf90a6001205ec9ff000902ee4d880048173286c00240b7805e1eca05acd2d0009016e02d800481572cf400240a9859e0012053d193000902968db80048147298c00240a19476001204ec4050009026e5f4800481330e5c0024097881e001204ac0ff0009024e07e8004812303e4002408d9676001203ec32f000901ee1b5800480f30dcc002407386da0012037c331000901b6201800480c30fec0024053881a001201cc399000900ce1d5800480430c0401085ab0319008600280b1055e335c3a690271016186a00bc0bf002e0082015c00500060fec0af4021800a000c8c9821900fa07fc1da90670192181c0fe82a704223eb469d88b5117206dc41a8894802f001400180390756464c1fd8331084a10140648607002e00ac4d38dcf0c9a0db4019813c802f00bc5dc8003076a11d44798dbf113a44ec4eb819100c1005600285a507f60cc405e400d8cd2164407388a111060fbc1958329077e0d543204003801a058c0018015002e0e240068021000a0e7426a805314c630641344053800a0e74218832f1d5624bc62f8531095a033c05a4021801a058c0018017002a0034010810700da108a00ac0bf000a005c0068423002a30ac13881090236083c4d281fc802b001400b800d04e20034029801700063484089800d002a108a029c017001a006600c8004809f0014684889c802f001400687d5001a0014197809d1bc61b5400b404d800a0cbc497806f22dd00de002825910c50036006803700d200340018389006e00ec022807300871b84028800501ee03cc04b842f0eaa48bc021849b098226fa01dc005065e00ec0438093009a025c42284cf0db2028468a85af023100de0068037008a013c05d800d008a000c029804f01f60032039c0c90019019e02a8acc809f0014197800d00060e24755804f0a6224ba027c00d008a00dc001804f00a70324010404f808a0e240828005008a0cbc1c48eab123a378c07e8481169e46dc1f3889104ca20541c1911f02262272022c091000900de0068003071204bc049804d108a133c68a85af006e07fc4f88ac7153a019c56c8391023611ec0994037801a)) (q (ReplayFast.packedGroup 5 0x15840058d1a800f0024001800b000a101c30c80068017000c00080f700ad001e0008099000e00ec01f80450085001e001800905fa001420380010ac2001c84f852502161fc468d40078012000c0028561013201f417e8407000203bc879909f0a4a045c6e787650122025c03c4005800202140038005000202640954007808a0002002c00301ba15840198093000201f406480c3008a02946f1805319da006402e90f907060dc425c84b10212290a000c00102c60004078800102c6000c1b080011a4214943988005080e01ac0018009001e015c2928423001a0df2002c00306c200140008d210a4a006406a4005801600060048003000a000400380571c2201c42b040078002001400380030012101c33487b51ee612346ed40078012000c0028001000e015c70886250ac1001e7a28000800b000c002800700ae00442b080d30001001e00180151052001400383710026000c25c8d070ac100560028001100e1cfc3f3850d0132010402680a2800f002400180050b4a0dc41b08007002a149402b85fd00221584368803c800f000c0028001000e015c00880c10ac1004600180091a36101a003c0af000100160598001802e0004027801b00c2026421280df01d2315422d845d1122031c07a40018006005c008837106fa006c00e8577000e12e4360801f0002000c1b884b90d820d8417e84070b220ebc42a80050bda12dc85a8f391fc60162002c00306c212e41b886c105fa21542c88729106620d4441832900b23ce2000c58b1ea2463c0008004803f000c007800906c20bf420385910cd21ca41b8852500ae17f438c400580fa036404c807d003e373c34d806301223ad400280790ace260a00fc09903d2413402f853721810076001800f0012004400d84070b2219a41be801706c20bf4394837100720c7c00e84b90d8202b441082431052210438c8524803b0c7c01c807d0045006e00b801d003e0374028801a803f007c00b401d810e005e00880030012003c1b880550ac100460088017003a018403780990561005e007800306fa005c203801106c20bf439483710026149402b85fd013e12e42c780348027026407080e3020214fc0188012802f0124008c00300120dc42b08011002e101c3398003004202c400a808d18e612e2010c8f30011005e00880a700c2109462a84c500590046004800f000615841b88011080e19cc01080030012005c2b08011080e19cc479809900fa0094065811f1d6a03145e680b8802f004400b4025907e00a200bc003001e00242b084070ce60dc400b80218bde00ba00bc00900fa04343cc88a9023e160404588f280230044001800905fa) (ReplayFast.packedGroup 0 0x6000403480068007000c0048005080e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457881 : (runProg 6 (evenMask 217) (s2457881,get4 s2457881 0) p2457881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h64 h91 h96 h100 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2775 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),Z2214⟩,⟨⟨(R u7 Z295 7),(R u57 Z2928 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4029,Z990,Z990⟩,(R u65 Z1676 65),Z2352⟩,⟨⟨Z468,Z3422,Z468,Z468⟩,⟨(R u71 Z1152 71),Z4145,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1878 u5 5),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3743,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1371 91) u123 123),(R u120 (R u100 Z2043 100) 120),Z2610⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2794 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3967,Z863,Z863⟩,Z1550,Z2262⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,Z1724,Z2372⟩,⟨⟨(R u91 Z516 91),Z3498,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1216,Z4167,Z1216,Z1216⟩,(R u6 Z1914 6),(R Z2485 u128 128)⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 (R u91 Z1407 91) 96),Z2086,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2836 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z3987,Z895,Z895⟩,(R u91 Z1578 91),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4085,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1775 100),Z2394⟩,⟨⟨Z563,Z3583,Z563,Z563⟩,Z1269,(R u70 Z1949 70),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z720 71),Z3905,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2889 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z935 91),Z4009,(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R u96 Z1638 96) u128 128),Z2331⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨Z1110,Z4126,Z1110,Z1110⟩,(R u100 Z1839 100),Z2418⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u71 Z1993 71),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z772,Z3927,Z772,Z772⟩,(R Z1478 u125 125),(R Z2167 u122 122),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2781 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3951,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z301 71),(R u121 Z2944 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4034,Z1001,Z1001⟩,(R u65 Z1685 65),Z2358⟩,⟨⟨Z474,Z3443,Z474,Z474⟩,⟨Z1158,Z4150,Z1158,Z1158⟩,Z1883,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u120 Z2051 120),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2806,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3973,Z872,Z872⟩,(R u96 Z1563 96),(R u100 Z2266 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,(R u100 Z1731 100),Z2380⟩,⟨⟨Z528,Z3517,Z528,Z528⟩,(R u57 Z1234 57),(R u6 Z1921 6),(R u57 Z2490 57)⟩,⟨⟨Z686,Z3866,Z686,Z686⟩,(R u96 Z1412 96),(R u121 Z2100 121),(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z141,(R u120 Z2840 120),Z141,Z141⟩,⟨Z902,Z3995,Z902,Z902⟩,(R u96 Z1616 96),Z2306⟩,⟨⟨(R u65 Z402 65),Z3317,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z4113,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,Z2399⟩,⟨⟨Z572,Z3603,Z572,Z572⟩,Z1275,Z1958,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2703⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2897 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z947,Z4013,Z947,Z947⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4131,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1848 100),Z2422⟩,⟨⟨Z610,Z3661,Z610,Z610⟩,Z1316,(R u71 Z2000 71),Z2571⟩,⟨⟨(R u96 Z784 96),Z3933,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1486,Z2181,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2785,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3959,Z840,Z840⟩,(R u96 Z1520 96),Z2252⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z4040,Z1013,Z1013⟩,Z1701,Z2362⟩,⟨⟨(R Z500 u27 27),Z3470,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u120 Z1193 120),Z4155,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1890,Z2465⟩,⟨⟨(R u6 Z653 6),Z3773,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R u57 Z2070 57),Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2821,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3977,Z878,Z878⟩,(R u96 (R u91 Z1567 91) 96),Z2276⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4061,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2384⟩,⟨⟨(R Z548 u140 140),Z3524,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u121 Z1249 121),(R Z1926 u166 166),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1418 96),(R u121 Z2107 121),(R u100 Z2683 100)⟩⟩,⟨⟨⟨Z188,Z2845,Z188,Z188⟩,⟨(R Z923 u27 27),Z3999,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u96 Z1624 96),Z2317⟩,⟨⟨(R u65 Z412 65),Z3321,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1093 70),Z4117,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1798,Z2409⟩,⟨⟨Z577,Z3613,Z577,Z577⟩,Z1286,(R u7 Z1968 7),Z2541⟩,⟨⟨Z735,Z3919,Z735,Z735⟩,Z1456,Z2150,Z2712⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R u120 Z2906 120) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z974 u52 52) u148 148),Z4018,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u1 Z1655 1),Z2340⟩,⟨⟨Z451,Z3385,Z451,Z451⟩,⟨(R u7 Z1129 7),Z4135,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2429⟩,⟨⟨Z618,Z3668,Z618,Z618⟩,(R Z1320 u122 122),Z2005,Z2586⟩,⟨⟨(R u1 Z800 1),Z3937,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2790 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3963,Z854,Z854⟩,Z1526,(R u100 Z2257 100)⟩,⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1717 u36 36),Z2367⟩,⟨⟨Z507,Z3488,Z507,Z507⟩,⟨(R u96 Z1200 96),Z4160,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1901 u69 69),Z2476⟩,⟨⟨(R u70 Z668 70),Z3816,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1403 91),(R u57 Z2078 57),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2830 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3981,Z886,Z886⟩,(R u91 Z1572 91),Z2289⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1768 u36 36),Z2389⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3555,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1941 70),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,Z2122,(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2850,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z4003,Z928,Z928⟩,(R u96 Z1634 96),(R Z2327 u125 125)⟩,⟨⟨Z425,Z3328,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1832 100),Z2413⟩,⟨⟨Z590,Z3637,Z590,Z590⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1976 7),Z2560⟩,⟨⟨(R Z760 u32 32),Z3923,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1465,Z2161,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u120 Z2910 120) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z4024,Z978,Z978⟩,(R Z1661 u161 161),Z2345⟩,⟨⟨Z459,Z3412,Z459,Z459⟩,⟨(R u71 Z1144 71),Z4140,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2433⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1360 91),(R (R Z2036 u36 36) u56 56),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z808 1),Z3941,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1505 u32 32),Z2201,Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2776 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z826 65),Z3946,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R Z2217 u123 123)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4030,Z998,Z998⟩,(R u65 Z1679 65),Z2353⟩,⟨⟨Z469,Z3424,Z469,Z469⟩,⟨(R u71 Z1153 71),Z4146,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3746,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u91 Z1372 91) u123 123),(R u120 Z2045 120),Z2613⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2796,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3968,Z866,Z866⟩,(R (R Z1555 u27 27) u32 32),(R u100 Z2263 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3204,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4053,Z1035,Z1035⟩,Z1725,Z2374⟩,⟨⟨(R u91 Z519 91),Z3500,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1223 57),(R u6 Z1915 6),(R Z2486 u128 128)⟩,⟨⟨(R u70 Z677 70),Z3824,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 (R u91 Z1408 91) 96),(R u121 Z2093 121),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2837 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z3988,Z896,Z896⟩,(R u91 Z1579 91),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1777 100),Z2395⟩,⟨⟨Z565,Z3585,Z565,Z565⟩,Z1271,(R u70 Z1950 70),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z721 71),Z3906,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2891 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z4010,Z937,Z937⟩,(R (R u96 Z1639 96) u128 128),Z2332⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨(R u7 Z1116 7),Z4127,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1842 100),Z2419⟩,⟨⟨(R Z604 u5 5),Z3645,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1306,(R u71 Z1994 71),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u96 Z775 96),Z3928,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1479 u125 125),(R Z2168 u122 122),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2782 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3952,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z302 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,Z1687,Z2359⟩,⟨⟨Z478,Z3445,Z478,Z478⟩,⟨Z1163,Z4151,Z1163,Z1163⟩,Z1884,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R u120 (R u100 Z2054 100) 120),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2817,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3974,Z873,Z873⟩,(R u96 Z1564 96),(R u100 Z2267 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3208 u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,(R u100 Z1733 100),Z2381⟩,⟨⟨Z529,Z3519,Z529,Z529⟩,(R u57 Z1235 57),(R u6 Z1923 6),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z691 7),Z3868,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1413 96),(R u121 Z2102 121),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u120 Z2841 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z905,Z3996,Z905,Z905⟩,(R u96 Z1618 96),Z2309⟩,⟨⟨(R u65 Z403 65),Z3318,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2401⟩,⟨⟨Z574,Z3606,Z574,Z574⟩,Z1277,(R u7 Z1962 7),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z729 71),Z3912,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1453 u61 61) u157 157),Z2145,Z2704⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2898 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z4014,Z951,Z951⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨Z446,Z3380,Z446,Z446⟩,⟨(R u7 Z1124 7),Z4132,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1849 100),Z2424⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,(R Z1317 u122 122),(R u71 Z2002 71),Z2573⟩,⟨⟨Z787,Z3934,Z787,Z787⟩,Z1487,Z2188,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3960,Z845,Z845⟩,(R u96 Z1522 96),Z2253⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4041,Z1019,Z1019⟩,Z1710,Z2363⟩,⟨⟨(R u91 Z503 91),Z3471,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u96 Z1194 96),Z4156,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1892,Z2468⟩,⟨⟨(R u70 Z661 70),Z3810,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1396 u27 27) u32 32),(R u57 Z2072 57),Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3978,Z880,Z880⟩,(R u96 Z1569 96),Z2278⟩,⟨⟨(R u1 Z373 1),Z3231,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4062,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1758,Z2385⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3545,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1251 121),(R u70 Z1935 70),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1419 96),(R u121 Z2109 121),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2846,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z924 u27 27),Z4000,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1625 96),(R Z2323 u125 125)⟩,⟨⟨Z417,Z3323,Z417,Z417⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1826 100),Z2410⟩,⟨⟨Z578,Z3632,Z578,Z578⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1971 7),Z2547⟩,⟨⟨Z739,Z3920,Z739,Z739⟩,Z1457,Z2152,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R u120 Z2907 120) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4021,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1656 1),Z2341⟩,⟨⟨Z453,Z3386,Z453,Z453⟩,⟨(R u7 Z1130 7),Z4137,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1858,Z2430⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,(R Z1321 u122 122),Z2011,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3938,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2791 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3964,Z856,Z856⟩,Z1532,(R u100 Z2258 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4046,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1720 100),Z2368⟩,⟨⟨(R u91 Z510 91),Z3489,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u120 Z1202 120),Z4161,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1905,(R Z2482 u128 128)⟩,⟨⟨(R u70 Z670 70),Z3817,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1404 91),(R u57 Z2080 57),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2833 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3982,Z889,Z889⟩,(R u91 Z1573 91),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4082,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1769 u36 36),Z2390⟩,⟨⟨Z554,Z3560,Z554,Z554⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1944 70),Z2511⟩,⟨⟨(R u7 Z706 7),Z3902,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,Z2124,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2858,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z929 91),Z4004,(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u96 Z1635 96) u128 128),(R Z2328 u125 125)⟩,⟨⟨Z428,Z3351,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4123,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1833 100),Z2414⟩,⟨⟨Z596,Z3639,Z596,Z596⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1977 7),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z763 u32 32),Z3924,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1468,(R Z2164 u122 122),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R u120 Z2911 120) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4025,Z981,Z981⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨Z460,Z3413,Z460,Z460⟩,⟨(R u71 Z1146 71),Z4141,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),Z2434⟩,⟨⟨(R Z628 u69 69),Z3699,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1362 91),(R u100 Z2038 100),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3942,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1508 96),Z2203,Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2777 u56 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z828 65),Z3947,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R Z2219 u123 123)⟩,⟨⟨(R u7 Z297 7),(R u121 Z2942 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4031,Z999,Z999⟩,(R u65 Z1681 65),Z2356⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4147,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3747,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1373 91) u123 123),(R u100 Z2048 100),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z35,Z2797,Z35,Z35⟩,⟨Z868,Z3969,Z868,Z868⟩,(R u96 (R u91 Z1561 91) 96),(R u100 Z2264 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,Z1727,Z2377⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,(R u57 Z1225 57),(R u6 Z1918 6),(R Z2487 u128 128)⟩,⟨⟨(R u70 Z679 70),Z3825,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1409 91),(R u121 Z2096 121),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2838 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z3993,Z897,Z897⟩,(R u96 Z1614 96),Z2303⟩,⟨⟨(R u65 Z396 65),(R (R Z3261 u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1778 100),Z2396⟩,⟨⟨Z566,Z3598,Z566,Z566⟩,Z1272,(R u70 Z1951 70),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z723 71),Z3907,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2700⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2892 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u91 Z939 91),Z4011,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1640,Z2333⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4129,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1846 100),Z2420⟩,⟨⟨Z607,Z3647,Z607,Z607⟩,Z1307,(R u71 Z1997 71),Z2568⟩,⟨⟨(R u96 Z777 96),Z3929,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1480 u125 125),(R Z2169 u122 122),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2783 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3957,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1518 96),Z2250⟩,⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4038,Z1003,Z1003⟩,Z1693,Z2360⟩,⟨⟨Z481,Z3446,Z481,Z481⟩,⟨(R (R Z1187 u32 32) u56 56),Z4152,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1886,Z2462⟩,⟨⟨(R u6 Z650 6),Z3767,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2064,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2819,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3975,Z875,Z875⟩,(R u96 (R u91 Z1565 91) 96),(R u100 Z2269 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4058,Z1045,Z1045⟩,Z1736,Z2382⟩,⟨⟨Z530,Z3521,Z530,Z530⟩,(R Z1237 u27 27),(R u6 Z1924 6),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z694 7),Z3895,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1414 96),(R u121 Z2104 121),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2843,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z911,Z3997,Z911,Z911⟩,(R u96 Z1619 96),Z2311⟩,⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4115,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,Z2404⟩,⟨⟨Z575,Z3610,Z575,Z575⟩,Z1280,(R u7 Z1965 7),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1454 u61 61) u157 157),Z2147,Z2706⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2901 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),Z4015,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨(R u7 Z1126 7),Z4133,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1850 100),Z2425⟩,⟨⟨Z613,Z3665,Z613,Z613⟩,(R Z1318 u122 122),(R u71 Z2003 71),Z2580⟩,⟨⟨Z792,Z3935,Z792,Z792⟩,Z1488,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3961,Z847,Z847⟩,(R u96 Z1523 96),(R u100 Z2254 100)⟩,⟨⟨(R u71 Z311 71),(R (R Z3102 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4042,Z1022,Z1022⟩,(R Z1715 u36 36),Z2365⟩,⟨⟨Z504,Z3472,Z504,Z504⟩,⟨(R u120 Z1196 120),Z4157,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1895,Z2470⟩,⟨⟨(R u70 Z664 70),Z3811,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1400 u27 27) u32 32),(R u57 Z2074 57),Z2632⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2824,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3979,Z882,Z882⟩,(R u96 Z1570 96),Z2280⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z4079,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,Z2386⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3546,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 Z1252 121),(R u70 Z1938 70),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z701 7),Z3899,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,Z2112,(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2847,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z4001,Z925,Z925⟩,(R u96 Z1627 96),(R Z2325 u125 125)⟩,⟨⟨Z421,Z3325,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1828 100),Z2411⟩,⟨⟨Z579,Z3633,Z579,Z579⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1973 7),Z2548⟩,⟨⟨Z746,Z3921,Z746,Z746⟩,Z1460,Z2154,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z2908 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4022,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1658 1),Z2342⟩,⟨⟨Z454,Z3388,Z454,Z454⟩,⟨(R u71 Z1139 71),Z4138,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,Z2431⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,(R u91 Z1349 91),Z2013,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3939,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R (R Z2196 u59 59) u171 171),Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2792 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3965,Z858,Z858⟩,Z1534,Z2259⟩,⟨⟨Z315,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z315,Z315⟩,⟨Z1031,Z4047,Z1031,Z1031⟩,(R u100 Z1721 100),Z2369⟩,⟨⟨(R u91 Z512 91),Z3491,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4165,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1909 6),Z2483⟩,⟨⟨(R u70 Z673 70),Z3818,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1405 91),(R u57 Z2081 57),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2834 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3983,Z892,Z892⟩,Z1575,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),Z3257,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1773 100),Z2392⟩,⟨⟨Z556,Z3581,Z556,Z556⟩,(R u121 Z1260 121),(R u70 Z1946 70),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z714 71),Z3903,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,Z2126,(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2886 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z4005,Z931,Z931⟩,(R (R u96 Z1636 96) u128 128),Z2329⟩,⟨⟨Z431,Z3352,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4124,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1836 100),Z2415⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,Z1296,(R u7 Z1978 7),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u96 Z768 96),Z3925,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1476 u125 125),Z2165,Z2732⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2926 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,Z4026,Z984,Z984⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨Z463,Z3415,Z463,Z463⟩,⟨(R u71 Z1148 71),Z4142,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),Z2435⟩,⟨⟨Z633,Z3703,Z633,Z633⟩,(R u91 Z1365 91),(R u120 Z2040 120),Z2594⟩,⟨⟨(R Z814 u145 145),Z3943,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1509 96),Z2209,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2780 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2943 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,(R u65 Z1682 65),Z2357⟩,⟨⟨Z473,Z3441,Z473,Z473⟩,⟨(R u71 Z1156 71),Z4148,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1374 91) u123 123),(R u120 (R u100 Z2049 100) 120),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2804,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3970,Z870,Z870⟩,(R u96 Z1562 96),Z2265⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z4055,Z1039,Z1039⟩,(R u100 Z1730 100),Z2379⟩,⟨⟨Z527,Z3505,Z527,Z527⟩,(R u57 Z1226 57),(R u6 Z1920 6),Z2488⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,(R u91 Z1411 91),(R u121 Z2098 121),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2839 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3994,Z898,Z898⟩,(R u96 Z1615 96),Z2304⟩,⟨⟨(R u65 Z399 65),(R (R Z3263 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1780 100),Z2398⟩,⟨⟨Z569,Z3602,Z569,Z569⟩,Z1274,Z1952,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z726 71),Z3908,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2701⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2895 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u91 Z942 91),Z4012,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1644 1),Z2334⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4130,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1847 100),Z2421⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,Z1312,(R u71 Z1999 71),Z2570⟩,⟨⟨(R u96 Z781 96),Z3930,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1481,Z2170,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3958,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1519 96),(R u100 Z2251 100)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,Z1698,Z2361⟩,⟨⟨(R Z495 u27 27),Z3469,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u96 Z1191 96),Z4153,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1889,Z2463⟩,⟨⟨(R u6 Z651 6),Z3769,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u57 Z2067 57),Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2820,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3976,Z876,Z876⟩,(R u96 (R u91 Z1566 91) 96),Z2272⟩,⟨⟨Z368,(R (R Z3210 u122 122) u128 128),Z368,Z368⟩,⟨Z1048,Z4060,Z1048,Z1048⟩,Z1744,Z2383⟩,⟨⟨Z538,Z3522,Z538,Z538⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1925 6),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u121 Z2106 121),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2844,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z919 u27 27),Z3998,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1621 96),Z2315⟩,⟨⟨(R u65 Z409 65),Z3320,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z4116,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,Z2406⟩,⟨⟨Z576,Z3611,Z576,Z576⟩,Z1281,(R u7 Z1967 7),Z2537⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,Z2148,Z2707⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2904 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4016,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R u7 Z1127 7),Z4134,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1851 100),Z2427⟩,⟨⟨Z616,Z3666,Z616,Z616⟩,(R Z1319 u122 122),(R u71 Z2004 71),Z2583⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2788,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3962,Z849,Z849⟩,Z1525,Z2256⟩,⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4043,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1716 u36 36),Z2366⟩,⟨⟨(R u91 Z506 91),Z3475,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4159,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R Z1900 u69 69),Z2474⟩,⟨⟨(R u70 Z667 70),Z3813,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2076 57),Z2639⟩⟩,⟨⟨⟨Z88,(R Z2829 u56 56),Z88,Z88⟩,⟨Z884,Z3980,Z884,Z884⟩,(R u91 Z1571 91),Z2283⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,Z1763,Z2388⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3550,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1940 70),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1429,Z2117,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2849,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z926 91),Z4002,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1630 96),(R Z2326 u125 125)⟩,⟨⟨Z424,Z3327,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1830 100),Z2412⟩,⟨⟨Z580,Z3635,Z580,Z580⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1974 7),Z2551⟩,⟨⟨Z752,Z3922,Z752,Z752⟩,Z1462,Z2156,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R u120 Z2909 120) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4023,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1659 1),Z2343⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨(R u71 Z1142 71),Z4139,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2432⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,(R u91 Z1356 91),(R (R Z2034 u36 36) u56 56),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3940,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1502 u32 32),Z2200,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2793 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3966,Z860,Z860⟩,Z1549,(R u100 Z2260 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,(R u100 Z1722 100),Z2371⟩,⟨⟨Z513,Z3495,Z513,Z513⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4166,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u6 Z1912 6),(R Z2484 u128 128)⟩,⟨⟨(R u70 Z674 70),Z3820,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 (R u91 Z1406 91) 96),(R u57 Z2083 57),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2835 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3984,Z894,Z894⟩,Z1576,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z385 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1774 100),Z2393⟩,⟨⟨Z560,Z3582,Z560,Z560⟩,(R u121 Z1261 121),(R u70 Z1947 70),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,Z2135,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2888 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u91 Z933 91),Z4006,(R u91 Z933 91),(R u91 Z933 91)⟩,(R (R u96 Z1637 96) u128 128),Z2330⟩,⟨⟨Z433,Z3353,Z433,Z433⟩,⟨Z1105,Z4125,Z1105,Z1105⟩,(R u100 Z1837 100),Z2416⟩,⟨⟨(R Z601 u5 5),Z3642,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1301,(R u71 Z1991 71),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u96 Z771 96),Z3926,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1477 u125 125),(R Z2166 u122 122),Z2733⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u57 Z2927 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,Z4027,Z986,Z986⟩,(R u65 Z1675 65),Z2351⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,⟨(R u71 Z1150 71),Z4144,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1876 u5 5),Z2439⟩,⟨⟨(R u6 Z635 6),Z3742,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u91 Z1370 91) u123 123),(R u100 Z2042 100),Z2606⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),Z2211,Z2771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457881 ok2457881)
