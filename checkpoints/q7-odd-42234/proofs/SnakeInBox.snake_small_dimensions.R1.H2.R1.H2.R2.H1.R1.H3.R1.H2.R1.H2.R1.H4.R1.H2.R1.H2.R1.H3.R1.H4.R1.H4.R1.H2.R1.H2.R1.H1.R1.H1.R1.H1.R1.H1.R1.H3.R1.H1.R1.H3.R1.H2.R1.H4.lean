import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (lf 8486285992611741450374) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 5839151123) (lf 1657386792662171696)) (node (node (lf 10330320810210796666888) (lf 15301640199) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638710399027) (lf 6241869909) (lf 69827243532351)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 5570601027) (lf 193520221159456) (lf 3408153))) (node (node (node (lf 172037) (lf 3211615) (lf 172037) (lf 172037)) (lf 101716705222793) (lf 7315628109) (lf 139104127639725)) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (lf 7583703087) (lf 120960776315028) (lf 9445818464107209818288)) (node (node (lf 50031738740763) (lf 11274616849) (lf 50031738740763) (lf 50031738740763)) (lf 104466155389082) (lf 121510733455565) (lf 141304359002353)) (node (node (lf 2214830105) (lf 139652204838996) (lf 2214830105) (lf 2214830105)) (lf 14295802051) (lf 1603340847750348836) (lf 3211559))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 7449747535) (lf 62129856897103)) (node (node (lf 10182728842672787832836) (lf 14630469637) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12685090965) (lf 122060287959190) (lf 136904835801273)) (node (node (lf 981886983952629915) (lf 16107044881) (lf 981886983952629915) (lf 981886983952629915)) (lf 1135011022429847708) (lf 8523604055) (lf 3449251)) (node (node (lf 1351843) (lf 126459138850916) (lf 1351843) (lf 1351843)) (lf 14430101703) (lf 196819494158374) (lf 3178813))) (node (node (node (lf 1286277) (lf 3457393) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 16040845519) (lf 140203907735727)) (node (node (lf 10256777031044682629126) (lf 139271) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1515577) (lf 104576584825608357357961290) (lf 1711436586065690684)) (node (node (lf 14832345243) (lf 131951596797976) (lf 14832345243) (lf 14832345243)) (lf 17114325151) (lf 140202699612319) (lf 3211535)) (node (node (lf 15369314469) (lf 138554572243056) (lf 15369314469) (lf 15369314469)) (lf 14564335813) (lf 132506789388457) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 129207314800843) (lf 62129722662957)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 51132995625029) (lf 141303419363565)) (node (node (lf 84122774184073) (lf 1916935) (lf 84122774184073) (lf 84122774184073)) (lf 94905178124558541550665754) (lf 51133398294605) (lf 1720444884831944766)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 13356277955) (lf 1876131) (lf 3162395))) (node (node (node (lf 1220741) (lf 3375457) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 15906480331) (lf 139104396091597)) (node (node (lf 3422740499) (lf 1089553) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 1761367) (lf 1007667)) (node (node (lf 87421711769747) (lf 14227767313) (lf 87421711769747) (lf 87421711769747)) (lf 8389107771) (lf 139103053766813) (lf 141304291885296)) (node (node (lf 88521290514576) (lf 15705227350) (lf 88521290514576) (lf 88521290514576)) (lf 14295867589) (lf 15638241445) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 6375989319) (lf 69826438291535)) (node (node (lf 10537312403) (lf 15435874309) (lf 10537312403) (lf 10537312403)) (lf 12349374612) (lf 14564384981) (lf 136904768684216)) (node (node (lf 1946378261) (lf 16912449553) (lf 1946378261) (lf 1946378261)) (lf 8523341883) (lf 52232909938767) (lf 3383707)) (node (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (lf 127008023044291) (lf 16040911015) (lf 3350935))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 7583965261) (lf 140203773452495)) (node (node (lf 10671562903) (lf 10200743943) (lf 10671562903) (lf 10671562903)) (lf 66524279021593) (lf 104576584816600607743361050) (lf 1711436585126035516)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 4228325409) (lf 1004422578034032798) (lf 3326223)) (node (node (lf 56627600613411) (lf 139654889193596) (lf 56627600613411) (lf 56627600613411)) (lf 1044953874766020804) (lf 16712081641) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (lf 10920724719606218145800) (lf 1679437) (lf 68726792429613)) (node (node (lf 270353) (lf 3539325) (lf 270353) (lf 270353)) (lf 12819226795) (lf 1531274456545771540) (lf 141303419347177)) (node (node (lf 7969714099905612644488) (lf 16643981319) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559979) (lf 68725718605853) (lf 141304358887615)) (node (node (lf 12819095707) (lf 117661971955796) (lf 12819095707) (lf 12819095707)) (lf 1630403) (lf 1925315) (lf 3522845))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (lf 1400875) (lf 14832738501) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 11274616837) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 1540282755446358038) (lf 3080313)) (node (node (lf 120407060603027) (lf 14630469649) (lf 120407060603027) (lf 120407060603027)) (lf 11658900734477227884572) (lf 1135028616763637916) (lf 3187075)) (node (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (lf 8412670172895966150788) (lf 130307766132901) (lf 3457327))) (node (node (node (lf 368645) (lf 3162479) (lf 368645) (lf 368645)) (lf 3288703019) (lf 14027448519) (lf 132507192090855)) (node (node (lf 14295441557) (lf 16107044869) (lf 14295441557) (lf 14295441557)) (lf 12819308695) (lf 14564384921) (lf 8389615675)) (node (node (lf 4093911069) (lf 92369177608216) (lf 4093911069) (lf 4093911069)) (lf 69823216705567) (lf 69825364451359) (lf 3326217)) (node (node (lf 10773096719422698307588) (lf 136354877866086) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14564253893) (lf 136905372803303) (lf 3473729))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 15906218149) (lf 16174948557) (lf 9372026984762097385646)) (node (node (lf 118208171532435) (lf 12482723847) (lf 118208171532435) (lf 118208171532435)) (lf 12416524441) (lf 121510733373595) (lf 139104127525053)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 1441185969646010416) (lf 6376104017) (lf 3227925)) (node (lf 10847144907794593103878) (lf 1044953874766020744) (lf 9150666052579048063144) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 6241787981) (lf 132507057873101)) (node (node (lf 1319057) (lf 3441023) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 121510599237829) (lf 141303419314385)) (node (node (lf 7969822190145161560200) (lf 17046683655) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466222637226) (lf 8389369933) (lf 140754603065534)) (node (node (lf 14966841503) (lf 15705210964) (lf 14966841503) (lf 14966841503)) (lf 55531042021443) (lf 59930162274341) (lf 3195173))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 1220629) (lf 14227767301) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 122610110881943) (lf 25233924152)) (node (node (lf 120409073901723) (lf 15435874321) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021037) (lf 6376087631) (lf 3260675)) (node (node (lf 3422904355) (lf 131956025983066) (lf 3422904355) (lf 3422904355)) (lf 12027664488512300269574) (lf 1892455) (lf 3277107))) (node (node (node (lf 9887797121271134814212) (lf 3342703) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009381) (lf 14966972619) (lf 140203907735783)) (node (node (lf 47830433718291) (lf 16912449541) (lf 47830433718291) (lf 47830433718291)) (lf 12752191638) (lf 136903762026649) (lf 2072701)) (node (node (lf 6241624093) (lf 119856968712216) (lf 6241624093) (lf 6241624093)) (lf 17114325179) (lf 122610245099727) (lf 3260685)) (node (node (lf 11611185315) (lf 16644915320) (lf 11611185315) (lf 11611185315)) (lf 14027382921) (lf 136904835915945) (lf 3490115))) (node (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 5704933443) (lf 62129856946225)) (node (node (lf 1253401) (lf 14362001415) (lf 1253401) (lf 1253401)) (lf 16711622825) (lf 999920078253801626) (lf 139104060407996)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 1441184869865881632) (lf 193520355475536) (lf 3227927)) (node (lf 15503532199) (lf 1486237360290627659) (lf 130307900137643) (lf 3178833))))) (node (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (lf 1384489) (lf 129207314784459) (lf 1941613)) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (lf 7449468967) (lf 6107586627) (lf 13577312605488510795824)) (node (node (lf 10330428900450345598996) (lf 15301927012) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33539064487963) (lf 6241869901) (lf 69826438225983)) (node (node (lf 6375596055) (lf 125356808634426) (lf 6375596055) (lf 6375596055)) (lf 5033746499) (lf 1892581) (lf 3424537))) (node (node (node (lf 303109) (lf 3277151) (lf 303109) (lf 303109)) (lf 128105521225897) (lf 14027432139) (lf 139104396091621)) (node (node (lf 1812111379) (lf 1089543) (lf 1812111379) (lf 1812111379)) (lf 3288703017) (lf 118761551593620) (lf 9445818464106941382832)) (node (node (lf 50031738707987) (lf 11275477032) (lf 50031738707987) (lf 50031738707987)) (lf 1548349) (lf 139103053766869) (lf 141304358969585)) (node (node (lf 2214830105) (lf 119861129461846) (lf 2214830105) (lf 2214830105)) (lf 15369543875) (lf 1603340847750348836) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3408231) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167055019) (lf 5302214727) (lf 62129856897071)) (node (node (lf 10182981046450943836164) (lf 14630821978) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12684927125) (lf 118761685827734) (lf 140754200363224)) (node (node (lf 981886983818403986) (lf 16107315312) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564735) (lf 6376054815) (lf 3482023)) (node (node (lf 11476983971) (lf 15705342052) (lf 11476983971) (lf 11476983971)) (lf 15503843527) (lf 15638257863) (lf 3277117))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 87421443301523) (lf 1187847) (lf 87421443301523) (lf 87421443301523)) (lf 3825541145) (lf 104575551798932480008470554) (lf 1711436586065559612)) (node (node (lf 10805813397) (lf 136349643374616) (lf 10805813397) (lf 10805813397)) (lf 1144019321196232862) (lf 140202699579599) (lf 3244303)) (node (node (lf 15369347237) (lf 139654083887216) (lf 15369347237) (lf 15369347237)) (lf 15638077637) (lf 16712016101) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (lf 10920724719606218145828) (lf 129207314768067) (lf 68727060930637)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 46734814781461) (lf 141303419363561)) (node (node (lf 119307280507029) (lf 1917063) (lf 119307280507029) (lf 119307280507029)) (lf 94905178124558541550600218) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (lf 13624713411) (lf 1925351) (lf 3195163))) (node (node (node (lf 1351813) (lf 3408225) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 14027432133) (lf 139104396091565)) (node (node (lf 5570224147) (lf 1187973) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 52232641470535) (lf 679987)) (node (node (lf 102815008792731) (lf 14228267092) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 139103053717709) (lf 141304291852528)) (node (node (lf 88521290481808) (lf 131955757547606) (lf 88521290481808) (lf 88521290481808)) (lf 15369609413) (lf 15906676933) (lf 3457321))) (node (node (node (lf 237585) (lf 3195245) (lf 237585) (lf 237585)) (lf 1053944578930204834) (lf 7449731143) (lf 69826438291503)) (node (node (lf 117108525670547) (lf 15436128358) (lf 117108525670547) (lf 117108525670547)) (lf 12617810068) (lf 136903762043093) (lf 1153058409375531192)) (node (node (lf 4093878299) (lf 16912621692) (lf 4093878299) (lf 4093878299)) (lf 8523341871) (lf 69825364451415) (lf 3178761)) (node (node (lf 55528088969251) (lf 139653278580836) (lf 55528088969251) (lf 55528088969251)) (lf 127008023109831) (lf 15503777959) (lf 3375425))) (node (node (node (lf 918828892453732484) (lf 3391859) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 12396716465226540220432) (lf 140203773452463)) (node (node (lf 118208171548823) (lf 10201653272) (lf 118208171548823) (lf 118208171548823)) (lf 1515689) (lf 104576584825607806998102042) (lf 141304224653533)) (node (node (lf 14832345237) (lf 116559507521576) (lf 14832345237) (lf 14832345237)) (lf 4228259873) (lf 1144036915530088606) (lf 3522835)) (node (lf 56628003282983) (lf 972891882010476680) (lf 136905372803241) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (lf 10920724719606218129416) (lf 5436448843) (lf 13429734148748914294828)) (node (node (lf 401425) (lf 3359103) (lf 401425) (lf 401425)) (lf 16040452267) (lf 1531270608053633044) (lf 132507057856721)) (node (node (lf 7969822190145161576596) (lf 16644104312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559963) (lf 6241820749) (lf 141304358756543)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (lf 1663171) (lf 1925283) (lf 3359011))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (lf 32438747504683) (lf 15906480325) (lf 9298240007368016167084)) (node (node (lf 10403094675) (lf 11275378728) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 1540278906820018198) (lf 25233924152)) (node (node (lf 120409073885339) (lf 14630920282) (lf 120409073885339) (lf 120409073885339)) (lf 12685107373) (lf 1135028616360984732) (lf 3195139)) (node (node (lf 3422855203) (lf 125358956118106) (lf 3422855203) (lf 3422855203)) (lf 1630279) (lf 128108474179749) (lf 3178801))) (node (node (node (lf 368669) (lf 3211631) (lf 368669) (lf 368669)) (lf 3288703013) (lf 14966989007) (lf 140203907735787)) (node (node (lf 14295474325) (lf 16107217008) (lf 14295474325) (lf 14295474325)) (lf 12416508055) (lf 136903762043033) (lf 8523833435)) (node (node (lf 6241394717) (lf 102264782405656) (lf 6241394717) (lf 6241394717)) (lf 11732696719070832476190) (lf 69825364418639) (lf 3178765)) (node (node (lf 10773348923200854310916) (lf 138553901154406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15637995717) (lf 16175145191) (lf 3506497))) (node (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (lf 15906349229) (lf 1080978823360118928) (lf 9372022478413690945710)) (node (node (lf 14429642899) (lf 12483354682) (lf 14429642899) (lf 14429642899)) (lf 16711622825) (lf 122610245001371) (lf 140754468831452)) (node (node (lf 2214846491) (lf 126455112319016) (lf 2214846491) (lf 2214846491)) (lf 1441185969646010400) (lf 6376103969) (lf 3277077)) (node (lf 11342766243) (lf 1044953874766004360) (lf 16040960235) (lf 3244363)))) (node (node (node (node (lf 873787397950718084) (lf 3440987) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 7315529805) (lf 132507057873069)) (node (node (lf 1450129) (lf 3473791) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 121510599237781) (lf 141303419314353)) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (lf 104466222637210) (lf 8389369885) (lf 140754602934462)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 55531042086981) (lf 195720318328900) (lf 3227941))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 5436465227) (lf 9298240007367613317292)) (node (node (lf 46730922074131) (lf 14228168788) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 119311441649815) (lf 141303956185305)) (node (node (lf 120409073868947) (lf 15436226662) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 8523604059) (lf 3326211)) (node (node (lf 10699336765825203077155) (lf 136354072559706) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 12027736546106338197510) (lf 196819964190790) (lf 3309875))) (node (node (node (lf 1286289) (lf 3375473) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 16040714443) (lf 132507192058063)) (node (node (lf 47830836387863) (lf 16912523388) (lf 47830836387863) (lf 47830836387863)) (lf 12349390998) (lf 16711884953) (lf 68727732019293)) (node (node (lf 85837127663781805736280084) (lf 125354526933016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866543) (lf 140202699612375) (lf 3293453)) (node (node (lf 15369281699) (lf 16913350780) (lf 15369281699) (lf 15369281699)) (lf 15638143175) (lf 15638257833) (lf 3178821))) (node (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 5704933395) (lf 62129856716849)) (node (node (lf 18143619768341) (lf 14362402902) (lf 18143619768341) (lf 18143619768341)) (lf 16711622809) (lf 120960977551514) (lf 2089087)) (node (node (lf 2080595991) (lf 139649252048936) (lf 2080595991) (lf 2080595991)) (lf 1597507) (lf 193520355475488) (lf 3277079)) (node (lf 11745419427) (lf 120410416455883) (lf 16040943819) (lf 3211601))))) (node (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (lf 26940786663461) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 6107586579) (lf 1657386792661942320)) (node (node (lf 10330428900450345598984) (lf 15435874311) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 67624193450027) (lf 8389369947) (lf 1720444884832075870)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 5570617411) (lf 1925349) (lf 3473689))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (lf 6789194545579406164104) (lf 13758980293) (lf 132507057823949)) (node (node (lf 3422724115) (lf 1106053) (lf 3422724115) (lf 3422724115)) (lf 7583703085) (lf 120960574849172) (lf 9445818463007429755056)) (node (node (lf 10404224882845128286226) (lf 12482723857) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124077) (lf 121510733455517) (lf 141304224751857)) (node (node (lf 270365) (lf 125358687682646) (lf 270365) (lf 270365)) (lf 117111747289283) (lf 15906709733) (lf 3309863))) (node (node (node (lf 9740061023700435124228) (lf 3424615) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 129205167022243) (lf 6375989323) (lf 69826572574799)) (node (node (lf 10268876947) (lf 15301640197) (lf 10268876947) (lf 10268876947)) (lf 12617973924) (lf 999917878962077846) (lf 140754200363192)) (node (node (lf 981886983952621714) (lf 16643981329) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341807) (lf 8523604047) (lf 3514795)) (node (node (lf 1368227) (lf 131956697071716) (lf 1368227) (lf 1368227)) (lf 15503909063) (lf 15638257831) (lf 3277119))) (node (node (node (lf 1417373) (lf 3506545) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 1712209) (lf 140203773485263)) (node (node (lf 10268893331) (lf 1105937) (lf 10268893331) (lf 10268893331)) (lf 8120639529) (lf 104576584825608357357961242) (lf 14020088513050138345532)) (node (node (lf 12684894365) (lf 138548666662936) (lf 12684894365) (lf 12684894365)) (lf 4228358201) (lf 140202699579551) (lf 3260687)) (node (node (lf 8412490009117514285188) (lf 138555109113976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15638143173) (lf 136904835899561) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (lf 10920688686960707141640) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 51132995510293) (lf 132507192074449)) (node (node (lf 101715094462601) (lf 16107044871) (lf 101715094462601) (lf 101715094462601)) (lf 94905178115550791936065562) (lf 51133398294557) (lf 14093884496544365527102)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 1614019) (lf 1892547) (lf 3244315))) (node (node (node (lf 1613957) (lf 3440993) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 14832771277) (lf 139104127590605)) (node (node (lf 3422773267) (lf 10200743941) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 52232641372183) (lf 203417839091762)) (node (node (lf 120407194837147) (lf 14362001425) (lf 120407194837147) (lf 120407194837147)) (lf 8389107757) (lf 139103053717661) (lf 141304157634800)) (node (node (lf 1335331) (lf 136353804124246) (lf 1335331) (lf 1335331)) (lf 15369674949) (lf 15906676901) (lf 3195179))) (node (node (node (lf 368657) (lf 3309933) (lf 368657) (lf 368657)) (lf 1053944579064422562) (lf 7449862223) (lf 13503521126143398363182)) (node (node (lf 14295408787) (lf 1916933) (lf 14295408787) (lf 14295408787)) (lf 103366442385556) (lf 119311441764505) (lf 8523849851)) (node (node (lf 6241361947) (lf 17046683665) (lf 6241361947) (lf 6241361947)) (lf 8523341855) (lf 52232909938719) (lf 3211529)) (node (node (lf 55528357404707) (lf 15705358438) (lf 55528357404707) (lf 55528357404707)) (lf 8486466157489704943750) (lf 131407143297191) (lf 3408193))) (node (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (lf 15906250925) (lf 14027448525) (lf 8855513644349823500462)) (node (node (lf 14429659287) (lf 11274616839) (lf 14429659287) (lf 14429659287)) (lf 1515673) (lf 122610379350219) (lf 141304224653501)) (node (node (lf 14832607389) (lf 117659019165736) (lf 14832607389) (lf 14832607389)) (lf 4094107681) (lf 1144036915530023070) (lf 3178773)) (node (lf 56628003266595) (lf 1044949476048404616) (lf 16175145129) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 7315497035) (lf 13429788193594314162220)) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (lf 12819226791) (lf 12544200348022960848916) (lf 141303419347153)) (node (node (lf 7969822186296669536392) (lf 16912449543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399583387) (lf 8389369941) (lf 140203773386943)) (node (node (lf 12819095703) (lf 125358553464916) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 1053968771944300706) (lf 3391779))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (lf 1342097980676988962) (lf 15906611405) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 12482723845) (lf 10403111059) (lf 10403111059)) (lf 1080961229026295952) (lf 1540282755446259734) (lf 25233924152)) (node (node (lf 102815008776339) (lf 15301640209) (lf 102815008776339) (lf 102815008776339)) (lf 12685107357) (lf 1826911) (lf 3219847)) (node (node (lf 2886000675) (lf 126458467762266) (lf 2886000675) (lf 2886000675)) (lf 56630687883331) (lf 130307497435301) (lf 3211569))) (node (node (node (lf 630813) (lf 3285391) (lf 630813) (lf 630813)) (lf 4094042157) (lf 16040730831) (lf 132507192090831)) (node (node (lf 7822122132367603810436) (lf 16643981317) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819161239) (lf 16711885013) (lf 8523833403)) (node (node (lf 4093878293) (lf 116558433779736) (lf 4093878293) (lf 4093878293)) (lf 12819325103) (lf 69825364418591) (lf 3195149)) (node (node (lf 95119098552483) (lf 139653412798566) (lf 95119098552483) (lf 95119098552483)) (lf 13356277897) (lf 132506789404841) (lf 3522881))) (node (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 5839167571) (lf 1974385)) (node (node (lf 14429708439) (lf 14227767303) (lf 14429708439) (lf 14429708439)) (lf 16711622809) (lf 122060556427466) (lf 140754468831420)) (node (node (lf 2214846487) (lf 15704850472) (lf 2214846487) (lf 2214846487)) (lf 1441185969645944864) (lf 6376005665) (lf 3326229)) (node (lf 11745435815) (lf 1663051) (lf 15906726091) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 6241755205) (lf 139104127639781)) (node (node (lf 1712273) (lf 3506559) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 32437539397651) (lf 10200743953) (lf 32437539397651) (lf 32437539397651)) (lf 855787295844155546) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 2214846489) (lf 136353669906516) (lf 2214846489) (lf 2214846489)) (lf 11953868503918561476612) (lf 195720318328868) (lf 3309861))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 5436465223) (lf 1957999)) (node (node (lf 46731190509587) (lf 14362001413) (lf 46731190509587) (lf 46731190509587)) (lf 1378133375235407890) (lf 122609976533143) (lf 141303956185273)) (node (node (lf 837756402579759250) (lf 1916945) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980091053) (lf 6376087583) (lf 3350935)) (node (node (lf 11208532131) (lf 138553095848026) (lf 11208532131) (lf 11208532131)) (lf 13893165251) (lf 196819964190758) (lf 3359035))) (node (node (node (lf 1417361) (lf 3408241) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 14966972615) (lf 132507192058031)) (node (node (lf 47830836371475) (lf 17046683653) (lf 47830836371475) (lf 47830836371475)) (lf 104465954029718) (lf 1117012018962530456) (lf 68726792364093)) (node (node (lf 10537361557) (lf 126454038577176) (lf 10537361557) (lf 10537361557)) (lf 140200551866527) (lf 122610245099679) (lf 3326221)) (node (node (lf 11611218085) (lf 17047568510) (lf 11611218085) (lf 11611218085)) (lf 14564253833) (lf 136905372803301) (lf 3195205))) (node (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 6107619411) (lf 62129722499121)) (node (node (lf 31337759301653) (lf 14630469639) (lf 31337759301653) (lf 31337759301653)) (lf 136901614182553) (lf 122060489179290) (lf 69827243663455)) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (lf 4765294659) (lf 1585318752055590944) (lf 3326231)) (node (lf 15503515811) (lf 129206509478091) (lf 16040943787) (lf 3260753))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473749) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 129206509461699) (lf 62129722662989)) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (lf 91277957943850287122169894) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 10330428900450345582600) (lf 15436144742) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 94905178124558541550665770) (lf 6241869853) (lf 1720444884832075838)) (node (node (lf 10805829787) (lf 15704997946) (lf 10805829787) (lf 10805829787)) (lf 11880072519325024026691) (lf 1876163) (lf 3490073))) (node (node (node (lf 1122437) (lf 3342687) (lf 1122437) (lf 1122437)) (lf 8560118009301034123428) (lf 14832738507) (lf 132507057823917)) (node (node (lf 1812127763) (lf 1187845) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 990910679573102740) (lf 1007699)) (node (node (lf 10404368998033204142098) (lf 12483436602) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094124061) (lf 139103053766861) (lf 141304291885304)) (node (node (lf 270361) (lf 126458199326806) (lf 270361) (lf 270361)) (lf 125908377182403) (lf 15638241477) (lf 3408169))) (node (node (node (lf 11342651529) (lf 3457383) (lf 11342651529) (lf 11342651529)) (lf 837765199746654370) (lf 7449731147) (lf 69826572574767)) (node (node (lf 117108257235091) (lf 15301910628) (lf 117108257235091) (lf 117108257235091)) (lf 12617973908) (lf 122060220711062) (lf 140754200232120)) (node (node (lf 1286173) (lf 16644186232) (lf 1286173) (lf 1286173)) (lf 4228341791) (lf 8523603999) (lf 3547567)) (node (node (lf 1400995) (lf 136354743648356) (lf 1400995) (lf 1400995)) (lf 118211393151171) (lf 16040911047) (lf 3309887))) (node (node (node (lf 1679517) (lf 3539313) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 7583965263) (lf 140203773485231)) (node (node (lf 118207768879251) (lf 1187975) (lf 118207768879251) (lf 118207768879251)) (lf 8120639513) (lf 104576584825608357357895706) (lf 14020088513050138345532)) (node (node (lf 14832378013) (lf 139648178307096) (lf 14832378013) (lf 14832378013)) (lf 4228358177) (lf 1144036915530088654) (lf 3293455)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 15637979273) (lf 15638241449) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (lf 10920724715757726105608) (lf 1053955576194228418) (lf 68726792429645)) (node (node (lf 139273) (lf 3506557) (lf 139273) (lf 139273)) (lf 11745452199) (lf 1531274456545771588) (lf 141303419363537)) (node (node (lf 6789122479188201341064) (lf 16107233392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124557991190806554) (lf 68725718605901) (lf 141304358887647)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 13624729795) (lf 1892515) (lf 3277083))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 15906513101) (lf 139104127590573)) (node (node (lf 82814444134824463330082835) (lf 10201636888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833321) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 102814874558611) (lf 14362484822) (lf 102814874558611) (lf 102814874558611)) (lf 8389107741) (lf 995415378645057692) (lf 3162371)) (node (node (lf 2617548835) (lf 138552827412566) (lf 2617548835) (lf 2617548835)) (lf 125908377247941) (lf 15369543845) (lf 3391789))) (node (node (node (lf 630801) (lf 3342701) (lf 630801) (lf 630801)) (lf 1417261) (lf 14027448523) (lf 13503584177088541343790)) (node (node (lf 10537345173) (lf 1917061) (lf 10537345173) (lf 10537345173)) (lf 12819308711) (lf 16711885015) (lf 8389615707)) (node (node (lf 2214830101) (lf 17046839422) (lf 2214830101) (lf 2214830101)) (lf 69823216705583) (lf 69825364451407) (lf 3227913)) (node (node (lf 55528357437477) (lf 131956831289446) (lf 55528357437477) (lf 55528357437477)) (lf 14027382981) (lf 1071984270166769830) (lf 3440961))) (node (node (node (lf 385041) (lf 3506547) (lf 385041) (lf 385041)) (lf 12684992677) (lf 16174948559) (lf 9372026984762365821102)) (node (node (lf 10671546515) (lf 11275395112) (lf 10671546515) (lf 10671546515)) (lf 2039993) (lf 122610379350171) (lf 141304224522429)) (node (node (lf 8117414157133615939732) (lf 119858042454056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094042145) (lf 1144036915261587614) (lf 3195157)) (node (lf 10846892702916925472774) (lf 1044953874094915720) (lf 16712016041) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 5436448837) (lf 139104396091627)) (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 1531274456545656852) (lf 141303419347121)) (node (node (lf 7969822190145161576584) (lf 16912539772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 6241820701) (lf 140754603065566)) (node (node (lf 14966579351) (lf 126458065109076) (lf 14966579351) (lf 14966579351)) (lf 46734412128323) (lf 1876069) (lf 3178789))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (lf 96218878664867) (lf 8707854109071898132676) (lf 9298240007368015970476)) (node (node (lf 84672462880915) (lf 12483338298) (lf 84672462880915) (lf 84672462880915)) (lf 1080961228892078224) (lf 122610110881991) (lf 25233924152)) (node (node (lf 120407194820755) (lf 15302008932) (lf 120407194820755) (lf 120407194820755)) (lf 16980091067) (lf 6376087639) (lf 3227907)) (node (node (lf 3422871587) (lf 15705260122) (lf 3422871587) (lf 3422871587)) (lf 56630687948871) (lf 1062977070777794724) (lf 3309873))) (node (node (node (lf 630829) (lf 3309935) (lf 630829) (lf 630829)) (lf 7315267629) (lf 13893198023) (lf 132507192090799)) (node (node (lf 1237015) (lf 16644087928) (lf 1237015) (lf 1237015)) (lf 12752191654) (lf 14564368537) (lf 8255135803)) (node (node (lf 6241361941) (lf 117657945423896) (lf 6241361941) (lf 6241361941)) (lf 12819325087) (lf 105785658223678075989245982) (lf 3244301)) (node (node (lf 11342749859) (lf 16108044400) (lf 11342749859) (lf 11342749859)) (lf 14564335815) (lf 16712016103) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3424633) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 6107603027) (lf 62129856946257)) (node (node (lf 7895918115861830975622) (lf 14228185172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416524441) (lf 122060556427418) (lf 140754468700348)) (node (node (lf 4228128799) (lf 136350717116456) (lf 4228128799) (lf 4228128799)) (lf 1441185969377509408) (lf 6241787937) (lf 3211543)) (node (lf 127005338443943) (lf 1486230763086635074) (lf 15906726059) (lf 3342667)))) (node (node (node (node (lf 73733) (lf 3162463) (lf 73733) (lf 73733)) (lf 97318121808009) (lf 7315497029) (lf 139104127639757)) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 120960776315076) (lf 8892402629997261095088)) (node (node (lf 50031738724379) (lf 10201735192) (lf 50031738724379) (lf 50031738724379)) (lf 103366643761306) (lf 68725718556701) (lf 141304359002361)) (node (node (lf 270367) (lf 138552693194836) (lf 270367) (lf 270367)) (lf 11953940561512599404548) (lf 195719848296484) (lf 3162407))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 6376005711) (lf 69826572574823)) (node (node (lf 46731190542357) (lf 14362386518) (lf 46731190542357) (lf 46731190542357)) (lf 12685090981) (lf 122060287959238) (lf 141303956054201)) (node (node (lf 981871590655615122) (lf 1917073) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091037) (lf 6376054863) (lf 3416479)) (node (node (lf 11476967587) (lf 139652607492186) (lf 11476967587) (lf 11476967587)) (lf 14430036163) (lf 1612349146650951718) (lf 3391803))) (node (node (node (lf 1679505) (lf 3441009) (lf 1679505) (lf 1679505)) (lf 90673421238059478307651620) (lf 16040714439) (lf 140203907735759)) (node (node (lf 10256524826167014998022) (lf 17046741118) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12752044182) (lf 1794139) (lf 1711436586065690716)) (node (node (lf 12684861595) (lf 15704719384) (lf 12684861595) (lf 12684861595)) (lf 17114325167) (lf 140202699612367) (lf 3162383)) (node (node (lf 125905692598437) (lf 136355548954736) (lf 125905692598437) (lf 125905692598437)) (lf 15637995657) (lf 16175145189) (lf 3227973))) (node (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 5839151171) (lf 1657386792662171728)) (node (node (lf 84626873552489231146975240) (lf 14630838362) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1531963) (lf 1810525) (lf 69827243663423)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 5033730115) (lf 193520355377184) (lf 3375385)) (node (lf 15503581351) (lf 120410282221763) (lf 15772246187) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34408982c703360c8c1b943d581ae0b6c16c8295041a0f5445c8a81114e228452488c1098613042ae845d01150f563a188ad01ae034408a84a307aa130a57ec74305da22b2107c2fb0d8d083646a820f041a2bf2580ca75092d2bf63a188ad09b62c6240fca6d11091e9e26986c8841b235440f80d70046007c52281e70bd223443d3820d11611e9e35d8ab8841b0a9c10687a70e7e20e457cc5e316492bce17a84db0d8d2b9e3298a388d07180c3414acf831a06a2107c20f11a92ab652584ae953321e44074a19943212ba52fc8951015083e06b820f103d28361f384a6903f1d0c45687c585f6136c364420f948a079c2f1820f15e623123c3c76510aa1f123a1c74311aa0b9c010801f0d6a21f43a28787162d1e1621f8ace8f03220440f4769804a008454c473d80ee1cf43b4474381ae1e043c28a0d16021d0a506c8a71142007455182ef155a2364392871f11a2237436a86d3116a2304466833714be102416382c515ce0b8c50388b1027603240ee8a0c95cf2a8c1a18021003e069c2a081070efe1e0c3a4874111261f3c416870b0f570ddc33d857e8f0b1e0406b87850f562c02404c34315ed1eae3d58aa30686202446c871f15cd202657c88b50652202257cc34306b22b9e46e8af711261d244008aa515f91eae55c82e311611e1606b878115ce1d0e0d38021003e041c3c287430f562be257ac47d0a6e1392573c1a7003e008408387830e821f3c3bf874911262a8c1a1837315ee237438f835911b20ca445a478181ae22f45738af50f012ca62048b27827613f23c0c6a711420094010801f003a069c08387810f061cfc3a08803107220b424988b9099628fc26185350af613fc24f84a10712033400d8589164b2c1c4624ae7917a035c57a8ae696330b843634af5899e229c45082e311622a8c52281f50986130422e819901152b9e45e80d716322bd457384cb16492bd658c8af4964b22e40128021003e069c08387810f061cfc3a088030f9e125c1b984ff0a2a0c8c37b88d896470d0c16c4b1996322c861a18b1f81ae2a8a58cc8bd099e2c6258ec3b3098d2c66010801f1632237439188d1034e041c3c187410f9e0ddc1538ab911612c6645e80d716312c6e17786c89633008400f81a7020e1dfc3a488931512130258bc1a7020d2c5619b86f895e72bcc5834b1382760c82588c62500d52c3e32487048f5321e43d44b0d83322c2e14a8362961315143854b07804a008c2cf4ac98c522b22404cafd0a2a20245524b0593e62012581c63f0b752c0617082e311622bfe2f786c495fb135445c4afb8c7e16f257cca4505de079c10786c495ef15043844af5804a008c00f86c70d860bcc2f485e31162234446282a70426167c579cacb0f4d2bc63838aef91262bb63a488730d612bae334871695d307e453d4ae786862a8a572ca6d10512b8e21d83f695c30a540454adf899e2b5a56ec7411059202640486e30e8a223a509ca1311252b6e2e886c295b30ecc2dd4ad785de1b1a56ac78715a71d1443e86b495a315142bf8acf88821c12107c023003e17bc1074acd94fa1c12565c88910712b26315806a958f1ad4083887d158b20cc3c34ac389962ae2538c6b30c7e29c2560cabb0d652afe3598abd8e8221da3c4c8810f112aee43b88790f9d2ae62f78a72956f1c2422687068f17220c3c54ab58c0a1672559c6b514de1c22558c4af08961c12557c74911261c22556c6d10d9a22d41ac88dc95570cdc18d420f841e22c2552c02500422a92554ca2b0b792a9e1d7806a954b11d42494aa385de0b62550c3290dc52a7e3a187aa953b156420484fc953718bc0354a998a2a125a54bc6590e312a561e484c695271adc548c6e3151f21d4546c889110d2a2e26586c8949300940108a48951314d43844a87899e1b0a542c53b0e112a0e20584fc9503200c39f8a7f90ea1ad253eca6f0d6929ee17582da94f31d144044a77907a218c4034a759112200a539c2f90d9129c63838a6f90e629b644a889294d716ec534ca4310e5299e01280230b3e28b435b4a6590ee21e442f4a638ab6131a530c5050dc51e8e43887a28f7b1d243de4a5f914e22841ab8355011529763a48a5b90e61ada52cc5d30cb2173a52bc3c5148d294e52987aa94ab0eb41f94a538e8621ec35b4a518c3a1bd2527c4d50d8529361db84af089a16ea525c80f10f222623f4c8710fd1152623e8549076e12ba524c4770925291e26484c2948b0bbc16d4a43912a2102520c43100d528ce2138a32947f132c2604a3b88be28ea51ec1c9059528ee14c808a94731c8c38b4a378b1e006a51ac42904ce01aa519c4290de50c7611c831c9463197c517c7210e2d28b641c888910e928ae4318846945302e42484a2786ba159438e4a258636066427b4a23827613da510c3590635287e43d859b143b1d0c41e4a1b8962124450cca131015285e1ac871c942b1cfc401849094271d244004a118e92283e40584ae941b01ac29384fa9417149c0354a09867628023b0c35906311d563b0873580b21cd43aa472f8e5e001a503c5910b26006a502c00700b21cbc440875294071d7c44087f89403188430f806a93ff10244fec55f09e927ee1e284be93f3001c03b873311061d824fbc76100ed27d636f89f38e82222a4f8c6ad0d6621a444a887293df0ecc2e049ed81da130a4f5c0d10945) (ReplayFast.packedGroup 6 0x221c38286df0c7a180c606c7270d41302e4fa86b2957f2afc4454bf797922fa44a58c05128e253c36687450a6a2fdc49d8c098c7e301e5778704980b2f245f4874509960bbc601c6c90d8e17a43944bab81e62eaa600c63f17ff24fc2c5893a97fb15ec5fdc6e317e32a344154be98e8a01f403c85230ad92f2602d805f0ab614c43a2853509fe2fc44a384c917d22f225fcc49d07d52f2604c809717662f225fbca5717e703cc51b4be98e8a13fc29a8be900b6017c2ad853117e2251c264809d012e0b845f98bf717f2291c1f580f3075a28dc2f84bf9878a2f0c2f84bf785e22fd65d9891e97e72fa44a184ff0e8a016c02f855b0a622fc44a38535013a025c26483f307e20e541d683b3078a24dc49d86b310e621d443b87490e7e1d044208839105a16ec2cd86770af12fc62658ba8971f0ecc5c74bef819a0b2a5f6c099012e0b84173891f01da133408b4be980b6017c2ad853117cf1c845db4be586ce15ea5eec1a7123d1d1602f805b0e8a2f742ad852e97bb2d443a2892b0a6a017c02d894f0a5e13b42778bdd128624fc5f3809b013a185c350863d17ca2fa43a488930e160d0c1a4892717d717f41904be990e61ac42f4894697cf2f9430b84ff00f6239c02e88ab0dde1a2c3928601128e071c50386b11766091c4398875123e0c6c3a4873f01ce0d0c4498803016e1c2405c86a709212f9630b809d01362f7c31e86a50dde1c944a38aef17c71c1438586d506862f825efc09d01361a8c375869e97bb2f0c3a28bdd128e1ac443987491082224c5ef893e97c30c6c4934bdf8b16253c29a809d012e017c455893b0c7e16f42c8870b0b76079c1d8834307660fac25c82de97bb253c29a809d012e01ec473805f1156133c5eb893b0c7e24fc2c2859107620fac1d984bd0b7621143a088990e160d0c16c82df0b260bcc1004bdb840a1a025ecc6030b352b7656e86b097af027404b83c50bae133c1f84bd5899e1b225e9c2fb1742247a5e8c899179f21e44224bcd8c2e19ca5e5cb4f0d6d21a643486ac9793247c5e3c0ed022d2f1617386b496a3017c02d85328e8b01e403e856909de2d4429a84ff0e892f0e2c2893e9783005400b8594976b2034444886a8e8b2ed44a38745177b162c49f4745925624bc23a807d11ce1d142c383cd17792efe07280b6977b027404b84db0bc6247c1f681a7072a123c1eac3d510051d16495892f09b62ef448f86c10bde17a40d3892312860b8c153857b105620c439f874510061f4c5c4837917370c8c5cd4bbd813a025c5dc8bbb87220e341f64bb9813a025c03e88e700be22ac1e683b107d92ede5ca893e976b24ac49786b108ea239c455887310ea1d2439f880b100612c45c480d7017202dc5d5ca07127d28de47388ab0b1a28da5cec099012e0b841738117123d2d46495892f1756251c5a8853509fe026404b8bb3123e045c08882e101722e725d9c2e71763069c35a857b15bb2b7443b4baf86461b8a50cca1917112eb61538210975701f403c805f00b615bc2998ba98e3e2b5a5d3c8030e7e2e964158ba1834e15ea5a8c92b0a6a13fc03e807900be016c2b7853316a2251c38f8ba096a324bc06b8a1b01722d425d0cba116a22b5c4a34b5181ae24bc23a84b110161d244008873091e0e545cc801701ca2d4448f4ba385d21ada5a8c09d012e01f447383f307d60f345a886b69733026404b807911ce2e6407b4ba181ae24bc05c8a1b88ea286a5cfca5f10e52e765408b88973702e41634ad389622b4c4094b9985da04625cbc11105a204625cac09d0136194c30b86a097270a9c3404b9188ea123a5c7c63d0b752e361d983ec97170be43624b8988ea12425c3c19d0afd2e16596859c970728b42ce4b81881e13f25bfc7210de92df61738b7b86922de60d383728fab1c8437947478e8e1f525bbc5410e091b9e23a851509222c143734b75834e040a4f9c9f310752dce17782c496e318f42de4b6f89fe12925b6c47f0e5d2dae1ca84a496d3180c37c4b6788f211ec5024b658ba21c943624b6391c6229c04680bb017e28125b0c32305892d7e1a182de8e67220c3994b5d834e0de25adc1a50eab1d5403b4b5984b2094c1bc4b578136025c2f782f3045d2d5631e81e70b792d4e3a980588e6314d429d8730845308a449149f593ea21da5a8c5db05d2248a398c4f512651cbe398872e969f21f453c8490969b01dc3268767104a215a5a5c8810fdd2d261c5842507612d1e37b86f50a5a2b225a2c1f904592d0e21883b0968319743514b3f8a7626ea59ec4fd09ea131c05a852902792cc626083d7098d282e2948a0a965b28b43584acf82c62b3c26043d58e7e20ac2bd420d841a0f545988b2c966f07cc16d4b31841a2cdc45e8b3111722a9459dc8030e7e2ce643a86b0966f1d0c45684d107aa0b843a188ad01ae229c0238117022a058c0628b37159e131259bc0d7114200741df801b03e629ea598c3d5041a2cc45964b3595de1c22599cabd0d612cc63a188ad09ae0f541708743115a035c453801d01a2044c25184a102ce10c403581dd05912cbe43d86b0965b0b944584b2b83fa0b6a58cc5370af50f561ea820d0e8622b458c86b510ea1cfc4018aa509ae22e258cc743115a134445e4afd94ea21d21eacafd041a1d0c45680d705b20d0c1ea88bd0d6a21d443b873f0e82200c3e78aa51172)) (q (ReplayFast.packedGroup 6 0x2ef44a58b5118de12a46338c4b0bde24dc491860518e631c41ca859b1072222442e8b9298e72ef449d85bb108622244438a5498e3027404b83b307d52fe61ca83ad146e24da52ac4ff12962d446378bf90dbe181452a893697f3252c5cc86d117f2249a637c4d516a131b61a182dc98d718f431f8717129d0e8e2f183f307e20e8c1e64c69813a025c44c8879101e2e342574c6789aa2952632c8791009306653b859a981f27cc2ce4b9d90f220ea25dc92f0976251c2678b9d125d2fb643c878297bf319444d49fb8d561242339c6cd0c0a2c0c60786de897724bc5ef84ba8ca313244fd44bb8976016c02f8bed0a6512ee60c84bb0d5e1c9a25dcc19129e252c36684bb1286027404d807b00fa13fc35a887510ee222443c888711321b7c37186030ca20c8c35086730c7a1c1c1a18749124e17f418c4651813a026c301865098c305442bd4bdf925e12ec4a1873f18c2131c2608c670b86171c5ef4651927e19443504c6789a212ec4a1893b0766247c5e283db10f62f7c431863d108e16ea632ca2b0b75318660f892e983312ec4a18be70976250c60c8c6098c7005c05a8b8098c31cfc4a586b110ea222444384ff0e2e30c63a48c30986b1cb461a4bf38bfe0c7a5d5c5ff064112ee5ce873f09fe2fcc358887b10ee218c43c88470f9e20b445588e709762eac26344bb92760ecc25d85c10b76079c26882db05be247c1708343034e160462fc67b06ed2fce39f83c517e6131a61ac6630e2d30c63a08926973b1cfc62e4b9980b6017c2978c351266027404c809709fe2e744a38c5f125e11f429b86b1186221cc48f8895101612bc25883b301ae2e6262fc73f186a317660f84c098b71c8432c871698b312bc2dd8c5794562042625c09d012e239c03e83f107e60e841e64a5d94ba2102537ca6f0e092e7661a8b9d15ad1f4662287d0979b027404d807b00fa2f7c5e686a497c30b841b98371034e0a9c48f82fd12452f762fb831897af175c3614b9d973a30d4499873f0dde1c7c392894f12861b4c29d8bdd125e312c25f83b317c22f5c49d4be196062f443844bdd98ae2e74499871f129e14ec369872512861bbc61a84ff08fa316444c8897112621e44448895101e20643e584e502362f84623809d0132025c1f583f1093a17bc49182a706ee1af408c8bdc98b324cc29d86d318021c1262bcb9d12661c7c4a7853b0da61c944a18c3518ae0b8404e8099012e0fac1f8849d0bde046449182e3123d315e1d98c57127618fc5818bd10e09315e1708c558bae1b2261dc6051875314e55f874898a30c8c5484c4f8c7a1c1a626c34305ad29562f18a5497c30d0c1a48be098970d0c03c805b0692249c18d813f016a130252ac09d012e2952624c2e50d71311e1d984ae988b218c4304c4385c2046448f4c418d622bf42474c3f8a761b4c6034c3d86921c1a3b1c76300ed30ee4fa86b094d729ac3584c39951e1ac23f7c8810fde0fda61ac93300b6017c29784d7186930de03b876510aa1dec06f4c35986a13544a34c35923e13fc2648c15125d30ce0d38580986321dc43c882d185f14dc5d04c2d985e21e44168c2c985f21dc3584c2d8a762e82615c38307ed30a62bd8af7184f0da435c4c2589fe2eca611cae50af5307e45588e71755305e4198830982b14dc5d9474186b21d025fcc73f09fe239c455893f140e161409d893709fa18142ff86e906460c7a5e4c01702762e023a0c73f0e8224fc3a2c6530e391d063a0873f00f601e402e805b0e3a0c6418d8745027e0054611474582761d12550ca8f0dd128de302859a8e8b01f403d88e7115628dc503866c8e831bbc39f871d0e823064396474180fa01ec47388ab0e462a8c17782d70b9219b42fe8a07016a0c8239fc4ff00f2239c29a874517923054550894705de2fe460b87131546307c07b882b019a1cfc16388870e81305e550894705de30543a28c17179201f403d807900ba016c56b849b0ad20b1c16484ef06820d6438c81c10642308e2fe824897f3026404b8bf8983f026404b857b034e247c5fcc4d505f62fda3a0c3230e82250c60b894b09fe307c3744b9997f20442550caa1110e1cfc43a8bc90e8a14d427f8bb30d6a247c26b8b98973b017c02d853097330b9c5ce891f01ca03445cc4aa1982e252c3a0894309fe2a8436f8c1f8c0a306e5e18936954313fc60b894b0e92249c3a089430e8a14d404c809700ba22ac367893f126613bc5d9891f09ae2a84374832301a2046425182cb063e0bdc1d681bf03c92a863028585126d1d263688aa08e8314d460b8c150e821c8c4a384ff17922ecc48f87450e260bb44a5892f1766247c358887310ea1d2439f880b110e034416c82c701ae0c8c25886a70dc51d0660b894b182a13fc04e809b00ba016c61189471836177449b8c25183e222c3a0883b127e194c38c86a106b2180c1a0859d03922dca612c74506460bbc56b849b058d306e04e809b1835308e4a58c190d6221d439f8887183e0ca44938c2186b21c6260fc09d01361ba460ec60318321a8260dc6a31833194c49f4c1797921d1403e80790a4615a260acbc900fa01e42b74c138c7e1c12608c6b30c0a27d2607ca431109301644a885a97ef034408c4bc9980a251c5e486b097d3207c3714bc997ee250c5e48be9129630144a786cd0a6a13fc04e809b10e621d43a4873f1126) (q (ReplayFast.packedGroup 6 0x32d636687069967178c5ea4b958e422e525a1c02d16850f3601f83cc88e7027423940d580520352158c09b05610ad604d82b4856f026c15b41ab813206aa024c039009128ee01f8a3a81ef00ec07b42b381360aca0d4c0990351080601e8200876300b41d841e58056079241dc42510752d260168b489963102427a4caf8812118a654cca90d6932b602381188bf317e427d4cab875616da654c88710e9329e0c9831a994b11f44c84ca38c32186c0354ca194021bd264fc23f06311d7e3af8076993b099c1244c9b8a8e1c223adc059104a1d6a64cc54b192f11f42574c958a0a264a430c86110c620ba649c6cd0dc11e1e3c380768e671ccc0034c9189fe13d2588cb110afd1f7e43887de991f090c18c4c8d8ff61f7644187dc8d9717bc26d86ca9917011c0874c8983860c62643c04709b6045a642c6cf0a0a1b7a443c889110e1b82641c26306313206331871c940711ac501807698ff091418c4c7d8ab61c7263dc3b308ca0faa63cc5e50d8930163028632908330144204c778bde2f5263ac47d13252c4623283f08c671a043708a8d10b9189e3138b108c6318c403486328fcb22043f24c6f83f20b5a635c1fd05bd31a603380650c69319e29186f718c313dc27a827302be28cc0354c4b8d622e7c25a4c35911620b428d8c610dc530b62aa870897cf1aa45efcbdf0e0d2f8e149824897c314b4295806a97bb14046164bb58a7e15fc21e84ae959f0bd40768acf022e0f7e1ef84c2975306641b14b638d6629a653485c096af0b24162816901a92d46194898690d721ac3564ae1807a2b82576c66106b61c62543c5eb171529563308a0f86be1c62503c029005a128a449c5dd0b6d21de1b0871a90a31c8c423c5e9150d21161b085650e3520f6489808a8ebf22043af483b8716103a41cc02902d22b22405c6ad176a12ba401c029005a12923a9c93b0ea6253c1d182070e7e200c61a893e900b1cb438b480392761d4c4a783a31296081c4a3873f09fe196438b86b110ea22244438c308ea70e8c4a586cd040e251c49b84bb011a229c27f85410d6221d443b888910f2221c41688990dc61b7c2bc857b16ee2bdc0a8825d0c0a183c3c2828500b219343a9888110a10e8e5ff84bb1732148c49584750952081c4a3873f11c6023427f83a309ba03e440286b110ea21ec439888910c622544018847101612442dd8a4d0b8212cc25782830142150c61b4805840e251c402880f95da202a402c4bb07662e642918207095213fc39f89470746137449b892b08ea027404b86b1188221d41ca839b11120fb44018491100a253c5f384ff0976081c5cc8523095224ac23a873f128e0e8c26e83b31882025c04e839507da1ac443a8889100612442dc85f1101e24fa418c323058d203e05c8099012e22ac47382f7021e0394503480786861c72402c0b9128e1ac443b8879105a0edc07c85b90132025c2a084b10af215ec06b80a1034a043c40282f10be1201604688a70cea11ac3fd88830ede03023e5c48f14ee167a1d1c92b0746253c2dc84750952027404b807900b6239c03e86b1188221ec439839510c62254638884710160fac2e084b3079a079c06b8017071e13f409e878386b20b7a1d1c4750a821ac46208873072a22546388a0e840f2d444a18bbd12760e8c10384bb17322954291892b08ea22ac02f8ba9129e150431f8c5918e20e341d843a3840e12ec5de84a9013a025c473807d0745081e52a880f0e3e1cfc38d8343177a24ec5a8894318d624fc103884310822114444889510f220e442d87cb0f0620c2103cb5112862954407871f0e7e1c6c1a18bbd127631ac49f820710062014403888910f2218c3e6885d0f0620f4418c93709b6247c44983230dea180c2ce868103920a9c5ab8922840f2d444a18b9914aa203c38f873f0e360d0c5de893b18d613fc25d8523125624fc5b188791076081c26d891f034e15ec41888330fa6224c19186f50c06187417782c5126e2f360e4859c96c71c7c23a809d012e1f3c2dd848f09220ecc1ca84db07da247c3608b9b11251e0e3e7871f0c3a1bd41918be10bc61b12103cb9914aa12ec27f8523125611d424783951732295439f84bb177a24ec291892b16a2250c407871f18d6136c48f81a70f0620ec04e8097179a0ecc1da84ad07da178c2f7893712460e6c1718b750b7a04140f4820716c62f4e304859c979b1cfc5de893b16a2250c52a871f18d616ea449c1a717c20dcc36282e30bde248a407c4ff097629545cc8523125624fc23a894f0a822f3437786bb17a622644498c6910f222541ca8805101e20a424b84db096215ec07d891e97a72ef449d8b51128618fc5cc84bb0a8222ac473870517c61b54493813b140d2f3649f84bb177a24ec52a8b990a4624ac4a78b510a82250c31f84ff179a1c1438586d50686249c19b8bdd0de92f3623a8099012e22644498879112a20144078829092212c42bd8bd3017203ec06b810f123d2ede38f871696a329543928bb714aa1c945de85e9179929565a884d514a91b0e39186c294ab29544a184bb177a2d4425485e918952dde3668b7697f31b3436f4a5596a2252c5de893b0e7e22ac4738c6f18ce18f431f8c6b127e253c3a0871d124e0d0c1948a551116221c43c8889107621143e68be117f2281c25180b105b631c40f385c098e70a9c3434c678976) (ReplayFast.packedGroup 6 0x1a12489c0951225184e42686129b27183c30887349b23035c6904d8f88ea12ba6c6c4db0bae0bd43644cbd8daa32f26c5c6eb09e936263c988289b0f11442394d8591ee13ea6c1c59f1391353e26a8d4e9af735ec27a4d7f8a0e35fa6c0c32316d135fe08f84e49afb064c05b4d7b832613ea6bcc57f083215ea6bbc1fb05ad35d6682892c9ae734144ac4d718c3a1be26b7c61110d935b61a48d688197032c0b74d6b860e0c2c15d81269ad30ca45bc4d678a2a1d226b2c875151a1d2264ac5151929358e0b38118967f222c4428abd14da1ad459f87089ac3265c31f899a91c30fdc3fb805911c2001a6afc4130af105ee0bd80a7024d35761d684a29ab7061429f89f69ab3004440b4d5787a612fa6aac01110a9354e4478c170af53546050848109612c5e010801f162d353e1d6849e9a9b120405384b09a9705dc2bd4ab18aa62ac2556c553155a2c3a692c5451a490e5e3af839713ed352637b86f50c5e282a6a3c75f13ee343c6a18bcb091e0e6c1cc8b53017a1cca1cbcb53072e1cca6a2c5411a41350e23c847b0e6535062a08c129a7f070c1234d3d89a6340a69dc475136134e60768d349a6f34cc0fe84c70ab2346269ac4d1078a130a699c1fd07963462698c08f0126084a697cd2912c534b613e8283041534ae3af89f716a6343c1cd8496872f11e41cb848e9a5303b4693c4d1098134963c2857897af133c5eb4d238b0a233a690c4750961347e0cf83729a37145c68d4d1d88ea1d9a68dc1a50af53466009800f0079345e30384690cfd318637b8c610de5345622c883a98cf148c37b86f304e6200c6338d1302d201ac51984fb016623da689c52309aa1282688c5091991343e28b85130e69343623c847b0e5d121624287369a170d241728ab29a13185402c884e9a0f24e448287549a0b1334681c0ed098134060f581e913f133fe153837099fb03b416c41f1842608440d781f099f70a9c4374cf9854e1a12508ca1110e533de43e8cf5982e15e2679c16d0a5d33c6525870499df1d1c44f4a4f8bc6293a676c7b9112e1c12675caef197933a63dc8b3899cf0d441a7875499cb03ec2bd4ce38ba21b12670c41307ed083e26c820e99bf035c16c4cdd8246281266dc7330eee037a66cc4d517ad335e04a80910afd1f863c787e107ed33564d285371365334e14c866506c224ce4998013001e00443fe4cd1873e1fbc3ed4cc199820492667c7f307ed333636a86d7137d332e2898cc98736123a663c3f70e6e1fca662c53712fd330e4c98537132133063c589f6997f11f42584cbd86921c2265dc6d50da6260265bccb7197314ec2a089a2996f26c429b89be847708ec3004c558a0a26ea48dc5630aca004a48bc45308ba0fc2489c46908ce1d52487c3e107ca1a7a485c6d1130d241e01f803b0985240e22e83cc91ff1b3c4db48fb8a0a26da47bc1930279235e46b89d691e7118433888ef810a15ba2b5c02b00520b222b3c56b010e159a475c08300fe15ba473c6d10d9a263a472c19701ed236e0e082c491af18144e148c38a0a268a459c8b30a62127a459c4a302d6127a457c0f305b122ae36786d11301229628287fc912b005444a48a180ce04f244ac0cd11130b24163888384de0792440c4d518a921e626a88718bc61b22437c1a705c60de2436c1cf0b3921862be88610d0d006e469801a90d722fc4354869917621a2431c8db10c5215646b88549097237c4254833919e20ca412c8af10492076465881c9033231c40c48179166205a409c8b710251ff646187fc811722ac04547f591561fd23f8c8a90fe100e60138038805f228c01747c9803a1f22024c0270091010e0478042808b023c02240438062010a022c0310089022e452808a8027004c04540118022022a007c00f0115006e487801a90d723ec00d486991ee006a431c91700352156489801a9097246c00d48339216006a412c8eb00352076483801a9033240c00d481791de006a409c8f300351ff647f801a8feb239c00d47f191ca006a040c081003501fe03f801a807f00fc00d403d807a006a01cc039003500be017801a8f93228400d40838106006a01dc03b003501663e48058800f1f24003477d8f921df23a8c7c90ea11dd63e4877480ef209403b475990aa1d6239dc8550e751ce642a87388fd721543fe47e190aa1fd23ecc8550fd51f5e42a87e08e6f21c439b479b90e21e6a3bcc8710ef11dc643887708e9f21c43a747bf9106212a3ddc8830fe11eb644187ac8f33220c3cc476f91061dba3cfc8810f3d1d9e43c87668f732224435425f9112097a0ddc88903751ec644488188f5f22243df4795912a21a23aec8950eb91e4e44a881682b71f5c0ad40af8fae02ba1c3c833070d1e46419881c8ed720cc409428790c60a1a356c86f0d591d9e43686ac870f1f641c342bd8f720af23b2c7bb05790a1e3d8828684bf1ebc12f41bb8f2a06ea3aec7930375056e3c8815a815f1dac05740778ece01da3acc76500ed01663ae80588eaf1d5c02c473b8eb20162003c73b000d1ce639c80068e6f1cdc00346cb85fa1b2a643c2fd190d0aa604982a88187008406141d38046074a0e8c02303a1038601980e081bf00cc06f41ef806a07ba0f8c03503e10ee601b83b8877700dc1dd439f804a0e7a1cec0250739010e00f804288d702542354045803e0112060c0210181)))) (q (q (ReplayFast.packedGroup 6 0x16ec65a8705020a07ac6ec82091d22378c6c9408b8b72398403088df00c6348c463800d0016002440b856b1cbe22a4451801d011609dc6948825034e0bbc728885510c61ac4366887b10e621f443f8a2b14da2b143a385bd0b7632d438281e71bb20b7c74880d70c22183c08287350412378a031c00d001600242b58e5f116e0bbc1768855104a1ac443f874700c6018446f40639cae2dea030ce5f1cae003400580090ad60184177885505da2094358887f0e8e16e42ad800d0016002440b81a710de0dcc153834311a63984709871c80c3395c006800b0012205c3fe8e8f116e36c42b582ef05da018442a882504ae1ac46d5887e80c3003400580090ffa3a3c0ad856b1cbe0bbc1768855104a1ac443f874700c222ec23b85011881018645b806300c200b4014802b0341056e45b86d70ad60034005800905de056c42a82b90d6221d43dc84771cf9056e45b856b1cbe018c030802d00520034005800900560bbc1768855104a1ac4439887f0e8e056c43481a1894a0b2c27f83410dde2ecc0d38b7b0a6a0dcc0d088de9b63348c463856b001a002c00482ef10aa1ac443a8acb0b3a21b42cd81cb1cae3a4c6d888de9d27003400580090ad60bbc42a86b110fe1d1c43982ed104a1b5c72f802d005200ac65488630596056c43484a509fe1bbc5d981a70a6a0dcc0d0c3430e35056e36b8d23118e22a4451801d08ee0e6c1cc879505761cdc3ab850d023e068405f815a9b63003400580090ad60bbc42a86d71b613a3e004800d00161ff440b8e8f06860d6474288df08721b4c2b58d23118e22a4451800d0016007400482ef1ca2215443186b110ea21cc5468a6d0e121c1c2a8864b13ee1d7c74886110c1e2d4c19785110dc53a4669188c70d6221d45468acb1cbe22a400e8ca910da166c36f832f083a1cd2747c00900c216e4730813f0012003400587fd0ad60bbc728885510c61ac43678875151a0c6c19188a50dc53986005808501ea3982746c0f505bd39f673e88689d17154c5874e898ce6006a741c47d1d053a1e23283ec9d0b0d5c1aa808a9d07152c25848cb8b16232a591c0d716453a061a687549cff1b4c2a587089cfb13245034e7b8e421c6a73cc47d1cef14dc2584e758a2a2e42739c475096539c6332855f0e3939be0bb81790e1139b614682b29cd71c74345871a9cd30a541004e67805200ac17782c89ccb0dc43708e63951a1f32730c20105bd397e170856a9cbb0bac16447a18f4207ba72dc28104f20dc272cc2eb05ad395e014802b1bf139562c0843f08d5394e33e83789ca300a40158e4f866e0b2a726c50b0d9e1b8a725c4770a161242724c35b0631391e12983709c8b194c3964e43899a128a720c243064138fe22485ba9c7b090c1ad83209c77092418f4e398d6a2aec1b94e378bb21b2271ac6050dd138ce05181249c630a3c1244e2f8d6a2e7e5cf84b29c5b00b40148e2b8a461292714c53b0da61c24713c4e51c4b0d0c08d831a8f871cec3e14e23975e0c6a6a5c5431a95388629a871c86a31b541a88c9a961319145844e1f86ee05441b84419882e10645c84e1d9c360dcc0a9814f1711386e0ac81551711386632285450e09200e006800b001213fc28a880310d130f636a8c3c9c2f068c2c04b8397061aca70ac1a706e61f3c55e8bc49c27198432f808a8f2f34343cb81d08313046408a81890351361e1f78d8707e5384626a8a069c1f170406d8d009c1b14d438d4e0b8c0a006a704c39b07322812703c7951109381622c84fa9c0706340d44e018c220cb43744dff85f637f606882c69bf7019c03286389bf30c8c1654df78966315e62b85c09beb17a41f94df388a20f326f8c3b5076e27e26f7c33d067e01aa520c6f50de60cf419f8a4087130e241e64ded908616f26f5c161063d37a618d82650641379e18d831f052232726e8cdd10b35378e19781a106f12f6e1778a4505ae02c41ab80f690830d8407b46738d9a181431f8bdb0e0a21042dd8673179e217c2b8867e908318fc3668bdb0e0e21041a187050c0a378c42f885d173a2f3c55e8a8d0b3a166c5838afb0dbe1b840f3841d02b209646ef86b1128a379617782d69bbf00dc6ef4de38d9a18fc5ed8705089200dc3838841030a18146ca867f0e7a1fb46f1859b143a22342b886de9bc711241be854107712f6e31f86cd0c0a226444b889b173a2f3c5468c450b3a166c5838afb17b61b7c3708d9504b206bc20e81590f3b1d6c3ce81d09bc3132c25f4ddf8e6a3762420c63f0c0a0a0413d8afb10821a026eec5630cd21c726edc58d0b1e20ca6ecc449030a27da553c4a1094605b45534dd78752368a6eac011002600ea6e9c54f161d37461ca849e9b9f185c4ec4dcd88ee1392569c47515a5184e3ad86129b9722143c984e094231acc23a8a109b931c1431f89cc9b2b02546ca4a9b8c5a2a6a6e3c037006612ca6e2c0590ffd370e2e886c89b830b8c6b64dbf8a360cac3714dbd9532319469080fb17112f6e57d860517b616726ddc899113a319454c8c1717123394690464d90b219326dcc2e31b6f069c1bb4db58c121a026d9c1e90b7936c629d8d0a9b5f1d3c3ab4dad8a46127a6d5c74710dd36a623b848e9b4f06940ab857a9b4b0eb46d1c4c9093d368626684a09b3f148c2504d9d89b621c26cdc42509f536662f486c89b2f11fc2574d958126) (q (ReplayFast.packedGroup 6 0x1c5c499866d180317ec27a45f3977a3ae433a8597040e01e402e807d00be3aec37986350bea17cc2c98591116e30044a78bb705de15a436284fb016a17bc74b4c01840e3aec37b8337124e1bcc3018bbd1276026c04b8c01187a226444d8bcf188a2bec5c981e7124617bc17c822c9d773ae44978bbd1276165c2e18207013a025c02f86bb0e3e253c2a08eb111322f3c58183b309aa3acc1f64eb9899e170e10385c31256127c1c68df5894231c649f859316c303343fa485d9cc60dca2e1c09d012e017c2438bc31d66170c6fa89428b8731c402f848717863acc49b8ad7040e027404b805d07e60fac35e85ef0722248c2e1894f0e3e252c28a8eb70f9a21746398469127e164c3fa81e51d7228744468b610dd13ae604f8923126e238c04688a70b360e640168889065e031467d891e9d6f2b2c546859d0dd23ad60e48b608b871cc42e18a2b11363ac2759c38d0761170e04e809707e60fac2e183b3160624ea758cc010e0a24fc36a8eb1124d1cc603d807900fa017c29a8541125e12fc260853b0e620e44499840f09ee164c05a87f498e32f0c49b848715ae081c03d807900fa017c302894b127e1c7c2c585930b22253c49d87f5076230046388b031456226c61e89271d6214d429d8a2312653ac62c985910fea01ec03c807d0e0a1c2c3698343126604ec5d584fa9d5f04ec27d4ead97a21c1a60ec09d01363072755ca1d111a1b7a754cacb10190af639c82bc9d4f0c5437c4ea58c061a7a751c80f09613a8602c87350ffe27dc7378e9f88d615fa745c6b110e6297c536887511c6023445386d308fa39fc7418c3f0f7212bc14280db01b206cc6f84d4b8a821b34471808d114e1ac443a887310fa2af45468a6d182e30d45fc8b771d162bdc308860f0c96352c3aa4e9d81a2128274dc3f107120fca74cc33706313a5e16d8e6905b13a5600b80d49d1f0b2416281691d1d3a4e1628e9186660cd40354e8f84e601aa707ca4314be3a3c25784b50c9211fc2408e0e9d1f290c2dd4e8585f20bec0244e7d80920fb2733c7911139299615386b314ca1a02730c4cb093d121621a816d00d5120e24184849cbf1ec436984e11b9a1c24223817d0146052414287590ec61e3c39b812505721ee272bc6d30a761ac443a887310fa30fc62087b114da305c1cd8dcd0e1234942bc817d050a280a660c3390de9053627584e102fa05346604e518dee1bcc19d8ac89c5b280419f86f69c2b2afc3718e138ae638e2708c707156e39bc13e89f68b47009401185a29c0b0334069813e9bdf381427b4dd9923e0044009800f1049375623485130d1936c638d88e505bd36ae15287549b2f0df46cb4d938c0619e46a4c6f914830c8c1bc40098012290269bc0091bdd34ce0048dd49537002454d4ca180123282553c009154d31860048c609a4700246a44d19801234ca680c0091a31328e0048d368103002404048eb801223aa03fc00900fd00ee004803a81070024041403d801200f2483c009120d00fe004803e97c300245f046278012189a63dc00919452d5e0048b56968f00245a34ac980122b22505c009141528d60048a3480d700240354a0180122802504c00914112dbe369854b0e0929be26b811091a700244694a07884a103246fc26b0565234e2658906919f0b9c70a48cb82be04f2463c263048d22fe0b0813e916f002445488550fea280419f88b70d6621fc3a386170036002401e803b14f60b7c16d881706860bb415388bb9b72209245bc2e105ce0b1c06788249153002401e803b1489228e16382cb05f20792401c2eb03c91e1e2aa834d0e151a362a085788ad7018401684b30ad500b62ce886d005915ae68089f70416095c39a44b383d634b42de408b81b612c40bc810280c3073c016c1cb140900ae57e8492805303d416c40278e421c62004c8cf0012232a00ec18f01ed00262b582eb0011003623e8537095d002e0f380d705bd002603088bf001a002c004802d004e00a424384751cce2154358887310fa297c60b808b104a13740d3801d095e31ec2bf401d801a00240058d2300c222fc0148e6710aa022c412848709ba16e401680270a6a150429b88df003a0ecc1f583ef0be21a64346871680530034005800910d23844004800d001621a403088bf0ad62154358887510fa21fc5468c170e8e12cc3fe8e2d10c60bb4006800b0012215440b8e5f1152228c014802b104a069c401858105962ecc3a4843f064615042a1886f06e60a7c3c3835289670034005800910aa00b40148537140e135c4128b6f1765082606d854d1a41022e176856a80c70a8c0e7820a803b018445f84751a46231c006800b0012205c358887b145621cc52f8a4d10ea2b2c43e8e5f1152228c00e84b316c6036c06c81eb1a0227dc1cc83870f76166c20a83f880c3018446f80630116192c324856b1a46231c45488a3001a002c00e800905de0bb47288855104a218c35881a70d9a21d443e8a8d182e200c5d985810dbe3804371854708360cbc3aa408b80c2237c031856b001a002c004808b0a6a0bbc728885510c6068635886cd14dd022e031856b01163a14168815b8782131a045c06111be018c69188c7001a002c00488170b7215ac72f88a911460074045808904020b7c06b80ed104a069c1778e5110aa218c35886cd10f621cc43e887f145629b456287470b7a) (ReplayFast.packedGroup 6 0xb9c1b948238506208c0c28179125e151c4a7492f80ba252c5e183a30c061be419187d5128619e41ba4823889a18f402e894b17860e8c30186f9064614d425482291256238c04c8097011a27dc3ac882312761cc44a785570faa1c7423b850112860d0c2488679125e0dc405c8c42927701744a58bc30746180c37c8323040e251c268891f125e250c3ea894f0e060b9c5bc492f845224ac5e18937011a229c33b86091a1e385c39a4753840e251c358887b145614d402d84a911c6023406b8183098e0ecc1c885bb0b82113414187630ef2038404f8eb880b701f42dc82191786081c4a38229125624bc358887314be11d402f8eb300ba252c1d1809d012e01ec03c83ed07d6016c06b84b10a6a24fc2c987530b221fd4499884f816a13da3a9c229125611d473b421d8b7201ec0f381c50b7a080431e85ed05aa250c38e8afb129d08661c883cc80b7081c4a38099012e016c17082db038a24fc2c887f505ce1d4c48f405b978624dc1038947045224ac49786b110fe1d1c43d8a2b10ea29d402e894b074602344538219043a180c37c832316be38741b8825700b62e442d584210eae01643cd884f0c2a12ec15385bd035e074202dc21d00ba252c5e183a30c061be41918207128e08a4495892f0d6221fc3a38337124e2d7c1b8825710ea29d470e86f308ea01ec03c805b00fa24ec04f82bb027a1ee436a86d7129e24cc16f871309ed24ee114892b178624dc1cc839b00ba081c2dc88e30132025c04688a70eae016439b884f035a24fc30a85910cea1fd42f884dd05ee1d4e062810e8e83095c1b8421d978624dc10389470d6221fc3a3887514ea2b2c2cd859d05be2f0c49b893f0b2616443fa809f039208a44958399073624bc471808d114e0d0c10e89231c3a018210ec09b012e0bac1124219840e251c114892b0d6221ec515847510e6297c526887f0e8e21f4562887514ea16e403d81e7038a16f410085ed043208744a182d9127e190c1a185910fea0b24114892b1c3a11d4471808d114e02e45c48493083a0314162891f0646022c6d583708977180c33c86f906460dc2114cbc300ba252c1d184bb071a08a46fa473f85be087416c4229845224fa2d5c6b1145a167a114c207128e2f0c25d84c9125e135c48f83e5072a24dc02e894b0746027404d807b00f201f42c5893b0d6221d44398acb14da166c2cf86030452253c2b785411d623a2c4a1893318021a7a114c05d12962f0c1d18937040e251c2c5893b09760e5435888751596166c30186f90646167c0e4887f0e8e21ec51584d7123e0f9404d8097172a250c17381a71b260de42de82a703ce08a225dc05d12962f0c1d18b6080bb017425d85b90b061d4a25dc93b1836081c4a3805d17321cfc25d84ff1a961ac44a78875151a3adc2d586df0dd21b441918927127e1d042c887170fea17f431bc13b063d16ae02e84ff0c0a250c6188c1c80bb18dc02e892b093e0e346388bb880bb2ee405c85ab040e251c03d807900fa017c02e85850b0e103c27a89331676392a02ec48700b92ee631b84a11786017602e893e971f1dc40604637978624dc1038947127e1ac44398a6d10ea29d456585910b261fd404e809b0c6e017425283950b360f9426486030c0a24bc4a1869f0c7a194c5bb894e80bb16442c987f5126e081c4a3858b12761ac443a8a750c6e2a342d586d900f601e402e805b00fa017c4958eb3171e07945dc4b8f840e251c358887514ea18dc54685ab0db201ec03c805d00b601f45c781c917730b2c1918341144639344994b8f840e251c358887b145621d4565809d0136025c55a8b851286180c2f683ed171e1a7a31bc5ab00f601e403e80b90166033427b892b1c9624ca2e1c0f3098d16ae5de8207128e16ac4a786cd178624dc29a86d9013a026c49d86730d62250c43a887315962a3453687050e122c3c31e893f181a0d0c36688e3011a229c30185f717f21b842cd859d0646056412c841d0632339c49345ab8b861b6402f805d177218dc2d586390b22164c3fa8207128e24dc30186b110ea2b2c546859b17e60e5475e45ab813a025c2c385df0b560fb41f984b7120518de02e805f0c6e161431d4bb980ba017c2c585830c71170e5dc85c30a2a24ac5b0c4a5127e164c2c88b608b87081c4a38bb91d7e250c2e185d3127617b449185df126e14d4761892b093e135c5fa4ec3840e251c29a808d00f601e4453807d0d6221d443d887310fa2b2c53a8a2b14be305c6b785790af63b0c499855b125e11d45c48419149a3b160a78dc59b8a11aa761c207128e1ac443e8c170af221d43d88a8d157a023445386cf08ee1b7c61a8c4109c2107c39a843b1d831fec2354ebf9836081c4a386050d6221d4546893f0b2616443fa8bf31d7b14544958ebb819a12925f9c5910b261fd403d807900fa1b7c37486cf0da20c8c499892702762fcc27d4eab8c0a3aac2cd4eb98fea3ade2c9893e97730e3402f8bc3126e3acc5dc89430b860f946fa4bb9840e251c1ca86050be72cb42cd45c3813a026c34f870f0d49081e60d85c309aa2ef410389430b2e170c04e809700be3acc26785e91771081e33a8eb9177a24ec2f9894b0c0a19cc4a7892f0b2e170c04e809700be1354759820717732ee41c883ec840f170c26a892b0a2a136c48f820700f601e403e86c10d763adc5d285350a6e))) (q (ReplayFast.packedGroup 6 0x3c26099831e9e0f0f0425f4f05832213da719c4e909c205fc7194f038cbe1c5a780c0f100fd3bfe0ca80b69dfb14542a084750d9a226444b889d18ca2a645468c1717222e242578bf90dc61a341cd8155076e18446e24efb80b608840244ef9826e31ac03f4ef7815a049277ac14911c13bce3dc88970e193bc60468eef903e32f2776ca6d0f261c2438284e1050a111c5a64eeb884e103a774c5370af1381e23a8e070dbd3b9e27e84f502c204f2772c0650a653b8e4c4860513053b8605a813c9477016c38d8a3b0e2d3b7e02d800f1a653b7621184fd09ea058421685328847113c21184729db72d2427e84f502c210c42994ed983ea0b5a76bc1a90356058c02381149dab0bcc19081c304013b461af8ed09da7158c33287169da3199c38c4ecf853219b2766c66513b53b2e02d80110026003c4314ec987de0fc421583b09477065451d4ec78cca26a2761c2971a013afe07a84c09a03016c6804ebd80b6159448d8011001e00f401d82de97630b945d84eb980b605740354061804601826f8c0371be1341e4648d069b7f1b446df4d7f8dae35fa6e9c6d31ba534fe1478d3e918f06fc4634ddb8b16376a75bc3ef08a20fca758c05b0022003c009881c803b02d400e4ae180b62b82680c0111a0139de28a86b910ea29d45468e769d17267c4f48d45135d39de37186a7091d394e1ca85b69c2f0d0c3834df5802a076c5ab4b5b833e2d6a6d5ca75172136761ac82d69b27292c57b4d4b81da0bb416d4c7196ae01ec00a8e9698bb145455f8bf898a30bd46ce4c438a8a2c3a618c0d105ee0b2260fc2eb05890bf617e86c8983b096412a820a9837035c73c4bff837e07923e1c7c306612fd626b84a097e703442524bc381a20b2a5dec1f305ad2ee617b84d701a232b25ccc2ef0d892e561b9837904f60aa25bec2e7017e0e8c3538bca96c31d1c6dc4aff85e62bfa558c015037a2d5a516cb590b39253e0d7859c9297192c65a82810b79251e62886b0928707245c2493f9596166a49dcbd10e1524de5f48706925f14545fc492b8ffe11aa493c39b1881248e12b825d06f1247e210841b0b01238e12a82a8914f14ec3824823837a0792410c60916a51fd630b86f88f43185c379475382a60dca398c709091b060425843a3865e147c371422995de32d210ec2a11b55081e30682a50d0105e623a8c40822f2a6458f84b082030cb43068ca8813b036c2aa84b08137297c5368ab08133076c165408d8da20ca4370407d865a0dc203cc43f089a19fa02fc40b09e90176153837880b72ffc02e894b17860e8c103894700f21ac443e887f182e1d1c03e894f011a180c37c87d50646250c02d891f034e0b9c04b405b80be134402d40979ca615fa046cbc3126e081c4a382291256017c358887f0e8e21f460b8ac510ea2b2c03c805b11c60234453859b0b3a0e6c1cc893f09a2164c2c8891f0fea027c68d81a705ce2ecc0168b59091a1d5c083874f008901f65e18937040e251c114892b00be1ac403c887f0e8e21f460b8ac510ea2b2c02d88e3011a229c68d84d1123e069c1738bb30a2601f42cd859d0732123449f8b59020e164c2c887570fea1d3c04f802d008901f6103894700be016c02e894b17860e8c35884d1123e21fc3a386030df20c8c5be8337124d01ee16480b116ad017e103894704522f0c358887f0e8e21ec515807b00b6017c759805d12960e8c04e809707d60ecc25e85c103ce01f437c809905b6247c19182e1034e2d7c1b940998132025c08b82c1022101f65e18207128e08a4358887b1456017c759809d012e0fac1d985c10b760e441f98eb7178624dc1038947045224ac35888751596180c2ce81af0b360e6414185b900ba252c47188a70b2a1fd430b809f0be21ccc10187a080f7317402d4079978624dc1038947045224ac358887b145621d4565853500b604040e487530b360e64410807b127e01e42c98591035e1fd42e083b30b8501ee31e8229178614d402d82070b72017c759805d12960e8c04e809b012e0fcc39884c1129e087438b871d0e4217c4168822480f321ec5158821089a21fc3a3853500b612a45e1805d12960e8c471808d00f601e4453807d09a224fc48f85930b221fd404f87330e6e1f9c1dc85c105061d8c29e8179126617d427a482180b612a447188a70b7616f422483b9035e1f9c49f87330b26164404f87f48ea7081c4a386b110f628ac29a805b0ea616ec1d98c1f098d1d4e02e894b17860e8c301810104b624dc2cc8207128e08a449586b110ea29d4471809d01360234453863d089a1d4c02a86070842250c247869f0faa17b423d894f1246151c32581cb072d1d4e2268101178624dc2cc8603040e251c114892b0d6221fc3a3887d182e21ec515887514ea14d402d84a911c6023441185c1076612fc268893b123e1f9c4108179077227dc1c2864b091e14042ab4101978624dc1038947045224ac358887f0e8e21f460b887b145614d402d84a90b562e141cd8399020217042de83b308920ee425f893b0fcd04065e18207128e24dc5c28603045224ac2d5839907361d4c358887f0e8e21f460b8ac510f628ac43a8a750a6a016c25488e3011a229c41185bb076611241dc84bf0fda1fa42688751123e05e43b181ed03d6001c02280bb034e04020bcc05d12962f0c1d186f90646081c4a3818502f2) (q (ReplayFast.packedGroup 6 0x276c4eb86b11fe627747fcc54113513fde2a089ac9feb37bc18986f906b2164c27a8ff19fe2276a7f9c87314da27743668dc89fe314d41a189dd0d9a3fbe3848fed91322af435889d89fd71cac3794fe98a8227727f3cf69107f1d1c41f4fe58b36270a7f1c33b00d53f867658e899d122062784ce911e113f7e0ca818f0641297652e85bc833b06742bd818302093ea60088fa89fbb18145c24fdb867a18ac37a4fd99bde20ec27d4fd79bde13ec41d84a49fab195432b8ede9fa72e44247847713453f4615d87949f9f133466e80d1094210c45f08d3703ba0b32721c4cd1d391f1e3c9887286a71f1c1a94cdd81a2390a08fc11f19b933fe1728cfe9f9b057c0a04fcb96920fb27e2c5651f893f267c98a629f8f1c847b84fc58ac634027e1c1930642329c13282489f5707fc7d54fc1801e07fc7894fbf807a0b7a7dec78902493eee14782de804f19840134f0789923c1a7dcc1f505bd3ede1af836100253ec6252810b093d246e2e185651f610f1e00983c712353ed61b080ef05bd3d363348f4c87930f2401f4f8781ea3e1a7d9c01310653ec62e18563001d3eae16f8f131f253a361b08e8c9f4f3e9c7d54faf81e63e4a7d6c28d0d410f561ea84909f57066423082991f53003c009884a9f4f11840cc829900211a8e351869d04da0ac22e6c56501ea17342634fa585d631ba319c2a70c653e8e1e483cb001e00fa7d0c013001e00444354f9f83fe34642634f9d864e244a5b4c4ff16d13e6e396871a95832b047b44f9986460b327cbcedf06be3b0c38e42b3845a08ac13482b29f2b0bac76c4f938b1e163401d4b5796ae3e4606a806503c93e3e5468c849f1b162c4d44f8b83fe3e261af82d69f0f19a43358ede9237246c2634f858cae0ab434f4f838c02071c1234b9f88ea2e7c3584f7f95da1c6432f8ede8de31bc47bf4f81866e2c547bfc2c7019e2b22614c1f905b50d962a086cd0a2a30a437183650d6a21cc43e8a6d182e2f9457b43658a820d941b68c2315ed30a628a86cd0a82222c442888f157a29b460b8c289efb142c2744f7b8d361a4413a4f7988ee14045e54f7789ee13d4099840300d5327e19c8c9e9eeb17bc26a8a729d1f0bac7474f7385ce257a7b8cb471ec63db27b7c5e90d853db637a86f30a5634da7b5c35f1e1d3da61538db89ecf075c1624f658dee1bcc7b1c6291a6d3d861af80109ebf0c7c0c8813e9ebb0d540084f5b86760ce40354f598dee1bcc19d8a9a9eaf1c847284f5585ca25b25a6c707156e2d323a0c25d0e81391e12c8e469ea704fc0358191067208f418c4f1d862e3c727a8c6550cae003a530c4df115629825fac0c717e9121628089ba80b7016c2424e8580b63a12747c05b1d1d3a4e02d8e929cfb016c73e4e5180b63942004c05b001134de02d8d369a67016c6994a9b80b62a6a650c05b19412a9e02d8aa698c3016c6304d2380b6348a633c05b18cd346602d8d189947016c651401180b60042007c05b001d004e02d80129237016c48d4acf80b62b3a5f0c05b17c1189e02d862698f7016c63d483980b620e25a3c05b168d2b2602d8ac89417016c5054a3580b628d2024c05b009101ae02d806a9403016c5004a0980b6282245fc31f0632064445f49f188ea27c27a7c5d30cb63d361e185ce9e97016c680800f0026004401f85ce978f0bc45e34f498c2e18027a3c05b0a4a14840354f4581a2059e0b384a09e770bb40688f3a9e87016c69b86f51e8309c41654d5580b6004c6aa483d80b6157c2b0883c9e7f1c6476182de9e7b29f473f4e9180b63a4279dcdfd05923ce61378f3782da0d0279ac27304e20b32799c5791b4e3712798c05b0bae0fb41f484db00913cbe02d833b06720c4c0358a0b080613e26acc05b00263562796c45b1e5713f453184f51e5305847704f2786b60c64149871c994f06646534f15802a291417780b1111124ee31f893b15f524ce29084fa9007200c4f486cf137d200e36686d31379101e02d8e2d080e18743788a010c4205840b589331e2a0c7c165824510052f764ca89c71366272c5ee895a982b30544d24f1b80b6003c00988b69267164c02d89331c5a101c500861d130605ac31086f10c06228c16589431315101e02d89331c5a3c5c37a83371976263c78d85930b221c6c38c881308c2199c0078407032e3c8e16082d89e37016c49986f5066e38b478b8cbb131e0cf469b84271e3e0a64332836119a536d61528db499a7016c008800f0026204a499c05b1c5a3c5c27f82ff199a1b5c78d833d1a6e1bc45f0842713263c8c4dd893319a63c7e78f86009267333438c86d7199a1a9c333866512661ac443a887310fa29d452f8c1709221c6c0b886a70a6a15945d98da7134612c4792cd5101be03043b787769e47016c7168f17199a1b5c78d833d0de234dc2138f230e361c6423086671266065c5514f2380b60bfc2c985910ffa3c7430082990cca0d840074f218ca6180438c8f1f8b263c7614882469e37016c36b8e2d1e2e328437a816b14a226cc30182cb058e07241778f19970a26ea78bc05b0a4e14a469b8ca09c5b016c71686f29e2b016c19b8ca10dee35f60b582c6880f065c6be411d8032101c12440af8e6a1ccc05e811d015d3c4e07982de9e23005c07b4f0f8cd61c7272bcc3f0a0211dc31f8e569dc3063c7704f0d8a8e27da785c1991e09) (ReplayFast.packedGroup 6 0x291c1d848cf919e41340cc900d1b9241340cc8229119e4044291849907a615642618edf207a17a46e4d04d0a6a233c11490110a463722840c3630e4e3eb614c8faca09b4134467903306c53fb68208fed20ff1a8483ec26904d60b2a7f6c63d1fd94136114901107c61264467852309fe0e5482685e920eb1ca456b504da0820a3414c87272099233e11490110a46410427f8395119e06642af83e320ea0d7c009800f1d96004440c85e91d56006a83ac55f0e2a1c4c0cc907520f7004c83cc011209141d6146904d8d4241c2467c229119e005c1c58dd0919f404481982291e8e148c24c849d0a4a0f9c1e984bf06be413446785d720e941de5e0813ca0eb06a45cb85951782071407b8a44a0e3409c834cb3911a740ac46948cf89fe0d0c0d48b97119e2014334845b17823742467c5d30cbe165438b81c703821a6c13a8323208227643588875151a1b8c4678964a09b40cc41d800f1ba140ce0438191107613f2813c9c713ca3aac4ef501184523ace2188eb2a01b15bc7f2c08906c53e9e5a886e29ef72d0c5a480171ba322ec27e4d9b8dbe36167f2888a97470b944ba48d3951a1b7c4ed48bb82c2064409e42298b4e08a219dce91059508a680682290df20ce419d83131b3601aa114cf7b1f4e3c2c8068229117641946c2834307422064041884b10c6234c2f485d7003619cc75848d39096218c36680830a6a41d245dc355201908a67d38f0b201a234c6c28343072a017c5118f7709ee020440c8083047e0c4c37c83e507c63b2c7bd884b0452162c7588673003617a42f68d55102e22ec6e88a1d10f640cc5d188248453212c04080831d960d0c31e906f045235527bdc359201937466e8859f0c0a07247bd801a9f4f40344698d8506862d248088eaf09ea413482c87151f4e118400990270a6a020c43186cd20d241be2f485d70ce14166300831709f540362d3900c996332c4007500d91a641bc7859071201a1bcc839871306c5403683888d320de3c2c8399059001e40346f75059a0e23614469906f1e1641641f283a120b623aa83acb351aa9416683888d31e1627fc7658d8511a641bc785907113fe004c007881915c200fc76f8a6306860e5483987150e260f8c1f288bb20b2215245dc013001e1ac443a887f15961d1c2cd860500361a842f6829d102e3a7445d5073a01a13da838cd8511a641bc7858089071a02041f283d30942411405884f7148e0d7c2b7503b938e279c4f2903b13a141be5a4901120d641b427a84611d6601a478f506d9692228427d506b853208ec78f506990aa2cd442550679446417c27a5065801e11647575063939a18fc4eb50618dc6413e28a89989b9341046e44ff1930a18fc4c448d38b4e234a7f7c07b05b52c5e58b88ac91a73fbc8278d851fb204ec82f84f506261be41ac8ff1071a234c475505f90760e2c041505d87ca367a7f6cfed0e0d416e2ac8013001e241a82cc4a1148a3a7406680f6a0af0bcc363505587a60e8452380f3010140be8178cbca0a702d407b505185ee0b1a827cfef1fb20644806d045202d3fbe8068b49204e413c6c28feea097003c00d4fef9fde0e342eb85949fdf412c80e8b4906863fbc27a504b969240444fe904aa09f40345a48d8509f604ec826c38d0101410e80e89dd0e12226455e86b313b140366c29043169240441b18b4913fa2284806904a9143004c00788a10761412e0099049801e20ca6e4c3431b91411e4ee86d5130d410e6c29042a08b02cc80c504386be02140448b4909ea15bc1f28b4909f60f4c26180b5071a00ea820c90b13b540fe46b86e0a07b02140449031097215ba81dc67313bd40e6577901ea05b14d459a4db780ce01a41a04d858b2640b46db8d851e1600447ec831302660a3414883a900d640de0ec8274a06b1af446d503387ca3a72816cdb71e1640b4008503185a21ca4363502f99de3702816c593010a361400a8fd92032405a6c2c5891b0940a61ad835d002136166c28db7169240a427a502b91ae276a814c1991eb9409e37c831309f5409633989d6a03b3fec80e5023989225ea6c2c019002a169c1d88b4900ce361427a502191ce1b544c6501f8e121c1c800863f200540767fe89e8a0371d1c7b450118332064427c4f6186c23d826dbcdb720220f9404380151bde128480cc15d0279405e1f284a0a0231624808402b80561ac280ac4751351404e4bf847512f9355e1f28d56a02336dc0448087003200541d88b4900ce04f48068362a01f14544ca500d8abe13e27f7c5351b933fbc4ee4db79b9217a46f783130df20d0c1ac8db70a6a164c4ee8fef1ffb1b344ed4db79b923ff46f7831306b204cc27a83fb0812116c22783e500d61be41a184a10e4e1a8414e826913b2034474982e10d7221fc3a38db712bd3ff66e485e90b12372400c83b1169201a421585ed09f613d4189855f08c23ff2805c9e7201316ac4e54ffd81121be4606c2b118193fce16282cb05da03526e4c5890b1e37bc18986f906b20e547f985350b26276c46b8ffb13ae27747fe8dc89fff0be41624ff39fe637bc1898133062e13d41fd806b0bde07047ff500793d215044d750058a822692801c541134d40064f1854113553ffe04482b504e93ff644c8fe5973a3f927fdc6cd13b93fd628a8c409fe70d646f783131fea115c27983e5097e102437c858f13b2))))) (q (q (q (ReplayFast.packedGroup 6 0x416c84b89070452157c41d84fb215641741d888a100d2176c33582b70b1e092a132c229216a42a413281970e7d09964838d85216a176c1f283d321520f8c73b8eab11e615bc04484090c02164c463824704ca0b2c24e90aa9d57241c6c290b521520f8c2ed85591d120f941e98e770b264152744c00f1d963ac40088e891f5139de5a183b11692019c03484fb1af63b8447b8015098623cc2b786010112091a1f1cd85216a241c1f283d3207a42a41f18caf04520e5473b90bf1d5543165968a369d573aac27f85930942033442a50bf920e361485a822907ca42a41e983e3195e40f473b8561217d430e333823a946f003c51b50bf872a42fc25080cd0d6221d45658a372183164c0404a379d96004440c8a37003539de2b08b43169239dc27d50a99b0a42d476d83e5215242fe24e8f47217b077472e50a9a1521282338c0850ce142de09b807e9d57262c4e389e51d56277a85acd85120e162c2f85053a05642da73bce7703ea0b5c16f82f120a541c638e90b109e94086815839513b242d48474d85920e40ac1ca902120e213fc4ee89db1b0a2fe2838d07107ca3f8285cc1dd058941c61ca899913b6410428a9070a04341041ca9021208242e469fc3e51a7d42ee3968718a17340ac1ca90b793b241c485ac6b110ea2b2c4ed859b201d3f867f08fd921361282858c45b1075428613282caa04313fc8384d3f9fc23f6425085612089241e48383d307ca34fc82d87d50f421be4345902120ff0ea469b5021a0b60ec45a4806700d213d427d8d7b0c0223dc05a8593048e130c044856e9a7f42844838d3f168612747a385ed07c64084859859300fe03bc84150218e4e41fc32b8f510caa00444258863102e204c42a90b120420ca417283491c2934fe2f68d3ea16704dc8534d3fa142241c1f282291a7e12848548535216542c632b8f511f52356466990b11aa942ce06685931096205c40988552163408468550af898642b60798593007542ae27a909b09f534fe1d88b4900ce01a427a84fb032623dc7708f510c0234fc16f50a1920e42841e983e3195e08a45a18f470ca639ac2b084ed047639da854c4f720e602cc853c59300fd429682282caa14308a44838e6b0ac2194c1f283d3207a27fc2c990a12146128474e80cd11ca3efa851cb4920da180427d828f2139428603383b1213f034c250509d9dc20b7a821c9a920de2bda483c90720b6425c2e9905b2085367e7ec8d9f2137064c82250438df234dc19f84251fdb13ec5e088f68e1b2f443864f3b83fe0b7a73bc00f1a66340416f49079fda39dc11483e507a60f8c2f685352136277482189071e763a72483c907112a23ac47282dd037a0b2424e80d311ee3f62483c5590aba130c4578edf1aee241a84dcb4307622d2427d806700d23b840c984c30ade02242308c0ca13341bc384504385c241bc821509789ea3f845a450958692260a7f6cedb07c639dc393904713ba27647f084ff093a3d1c3588fed10ea2a347d3909386922632837c349130d416e2918b42a073158483d4fe7801e04f27f0c4f520e6021c41d4e778452174c73585610abe1a6e2ca81c70022071433087190d360a6a6cdce77133129be15681f50535092e12585c50535233e29a84fc84530e342d38d9b045210c481c85e9119e0e541e983b10a4a12742918f4707ce0f8c2f785d7047e29bc2c98fe708120d5c1aa8fa91d62003c7f04fe78c020a648378461164e020a537c34306b60d7465781a90b26003c76f8ecb1ab2006c40c8a6f0c0a166c7f38dd89b37169c1148431207217a41f288cf09fe0e541e983b10a46175c1ac901d20560d0c469889706aa416c80f8d9b13d14246148828d04e938ee1aa8e3aa11f26644d4817913b140e61c69038a11b1ac44398a6d13321c24845c6a7188142266248974a10b1b3461d5033833240ca81cc5a7045210c481c849d119e0e5484250838b26420a7eacedf1faa1024300505b86ae12fc2ac801120b542167a38e910676072413181d9063e04ec40c85ab10a932be2af8665195d420643a893f138540f62ad84bea07308a42d38b42a06308f4419502794160ce43958d22a0230c5c27e500b832a3b7a467c5a7119d3dee5bb897e95232a443584dd1802e102c6e84eb3933e11d44d74dc982d605b41654a8195022e42560c2e715812e5e17682c8919f0e3446782291b9213b483581991d66164c2918499093a149427f839507ce2e5c1b18523033213fc2af903c972f06642f485ed06c6157c5cb4dc99b92233c11483d3072a0f941f383e31ef6127429183a120224204845900b0b260d8c835808120624212805d00b05320d8a805c4ff068632bc2c9908915c20a3483580810b1613c42f880b705a208940e4900b204240e481350818a4617a4840908b8b2641360ca81912105404611488cf1ef60e841f183d3072a40448265089995e164c765800f19a6215440c908780361b4461d504d8a464132842c4f1016d420e05b807ea09b13fc1b0835f209a19947b0903ca09b32bc2c9903d9d96003c669801b10323aae3688eaaa02308a446783e307ce0f9421883d309fe194c1c683b10a4a12742918caf0ca628e42f68b96a01b1d244c14b9786860d841af8f6103523b2c0078cd31aaa35645cb86d1104a0ca41728e1517613726467822908620f4c6ab819909da156483580131dbe) (q (ReplayFast.packedGroup 6 0x35bc8968d3387463a0253cc975139a2eac4e188cd121224f4358887b10e621f443f8a9f145629b46998a1d14f21d1c2a085450a8e0b944d491351332355c89986fd0b7a36cc0f59102a26b148c7b88da30d2208a2899c2e50a8e15142a08d570e0e192c3b187e9225e440e6a38f0d8e8221b26abc2e50a8e1514381834b1b6644c43b1886d039e095c12e874f042621bc0214d338d6221d44398a6d203a276c29a89751e1a15044d48d3305d234144af4d338a6a15044d4887b145644cc383863d10fe1d1c2648d052246355c78384c107660efc24f80f301ea2d8c01d8f471a66079c1559097047a0d5488151338e06449c7fc4f0d90f628ac4a58acb1ade2a3453a8535119a242449e8999225a3c3417082e912be44d455b91331a5226a289ac8cd121224f41a1870319fa16ec4d48449226715544fb91250e6944c62a38d46a24b147c70d86e29e1b2b2c4cc912d10f628ac4a58d6f224a3c32897c00503d20ee42e0512d8736183c2cd4f0d956e2a341d188cd121224f439a8f0ca24b26644668909127a1c0c89244ab86863fdc19b8e99155604ec0998ac9162a282c291826321d90e1622484ab070a0ee2895cd9722531f8c1ce5127959a16ec1d9853522454496359887314da21ec515887514ea2b342dd8db3196a11240c28d46a247132425f512181e60efc01f4e8f9d1e36dc60f511f85ca0b9c4a84bab8b0a27742c289d9166622645d585df208e41bc885511d81ae0b6a88dc58513b9446606c8df08c670ca4319511789ae27aa88ac0e50075444e263911187b6130287fc0d321fd443e09884f6a21b164442a50db8b0e16242d490db0591442e8318706975716945d551099e8e13da883c0651bd20ccc09d8ff2a0cb419451150f386b20c82813d0f313f93fae2af8f029757177c5d590271fd53d761ab8f5ca20b275c67f8974a2070c8414d81390021440658a81e314152eae2c28bab13b943fe7a384a4a1d304ec8748a22a1cb13dc27a813321c92eae2ef8bab13b2418c80e90ef21f60d0c5784baba03a14d45d550fd89ee13d409983ff00d543ee09d8a231bd20c6c27e8f4702da43e621385329f7f16242c390e31f7d35560078d54a1ef005409d8a23019a43a429081e3067543d6290833aa1d7170c87550f3880a020a878c40500253b960348ee4a1df161c2c48832a1db37247f950eba1c6131a874c4fd084e3a44873ce3b0635439603583ff1065438e2c3858900754386009813909f9437e2a08990a1a334dc7f950c7a18e279a852d06313b9422674890caa0a700fc01d84c499071c8c641431d86720c7281ed0410d6221d45468fa720432ecc4b24fe189de37a47a34229871a08a26cdcb9312f135ee230866e9907157c2b087190cc2004a60cc8cb21492eae4ec8aef07c5241e28a8eee8b67114c23086a08b4f1c8c57644f389e62eaa212c2b10d410f8e831870487a70ce437c405d93ae01744ba424b848a0c82114c24b04520f4c1f18431093a3d1c1f2ce9119060cea1f1c3e507a6128406680d3049608a41d48e9100d63f8418c43d3849608a41e9843116863a4418d813b0b650f4e1f2824b045210947578b15072a169c1d883d300ce0f8c2f485d718323a2481e89069833164c6bd83232056270c2cd8a1d111a30644ed4d7b863206fc8654c19a09e1ba2483c8691032006c431886b0c0a306473a447983f60a6a1f1c5a7076210441258b15045210947578395204217b423c859307c613d46bd85590022090418c832313b225d41728d9a87c72c541ca8eaf0762104423c859307c511e642a8869102e020440c802f0fe2218c041807f0d62145448388750b561a9c23c847b14ea2a34030849702aa1b8a810c5a704962c541e98229084a3abc1ca90890b26408480e9052a04340f4810508990aa0204041807f2189416e84489d8a063252c3aa45b38b660eac748833b06320c6c75c8fe1847e40c2212c42516923a442d9831906360cec09d8eb9047e08f482f424b9fc2434482d824b0df20cfc69b842504522a8c77084fa91df022447750dda1561282744c081010601fc74450db91423a5a86cd0ab1fb220ec869c08720893f8686882290496434c2f78fe1093a435e17782c921ab07044444fe187ca3f84250859311422a8a869c24b21a22d0c1d88b4921a51f2e23a87caa1a736dc03490ab0596070445150d18bc6092a867d0cd132d055e0ab89aea19b14544e950cb85960b1417d80d48497169c1254eef9dde1d22864c8e70dc5431e4c5881f8e92207c61e50bf8c7e30f26b2cd650d6142d67d389daa15303a476f50a398723e9a84bc98713b625d46e0895e9b37366c4ed50779a023b7c16e506d81720b2a82ec0b5007541564c6851512f93fde1a489849feb3fdc4f34d3b9a7626827bdcc3d1ef62632755c54112fd05f6186830702fa049a73bc95519f625aa6cfc96d00ba26aa096c12d00d5361676f82de920f35540088ecb1fea21a21f1c9d90d6221d453a89db135239d44cc41578a2a2642015c02b02ae3102132c2a712e1092e132905b049635ec043883b08060ade69b86f88497092c132905b120e08a415b83e507a60f8c479d07f0df12286058803a87c7416c1d88b4900ce13d473b855f20da199c85142b78b16092e132905b212e092c1f28d9f07622d24033907709f5092e125826520b6241c7f5424b84ca) (ReplayFast.packedGroup 6 0x183c30882851d410dae12b8bab14f219d440b861704523f8c1b588c5126a2654358887314da355c35386d513063a047ad87f49d031ac443e8c1710f628ac43a8a7509fe31042bc841722623b126abc7090686351c84a436b8c2e08a47f1867506d625ac358887510e621f45658a6d182e355c36a913912d135660078d589aaf24844768705161e192c74084ff056d0dae30b82291fc6355c36a836b12fa44e630b8d37056e101c505868b047e13c47a4436b8c2e1ac443e8c1719ae0daa898c649211b10f42dd4ec589fe282c248857b0af2093c762436b8d6221ec515913f22221a9c43a8a7519962b2c583887d182e2a7c36c82e51a36347c37f834d056e16ec27f836b200b10f42bc4d579fc6355c80244f189e20c7a802cc491a1621cc4be8a6d0e120d0c6a34d5785ca3124566887510f621cc43e864b159629d454f8a2b14da305c583911119ae355a7f1c617080611c429384369d0315ec2bc8e6f0ebe1fe4235839b0836166a6abc709161e185c1a6836b056e100c23884369a8f2d3464f8fe286d71d7c3a582e509fe282c2bd8bb1049e0dac0218d470396084a40bc257175619d440b88c5126a24044ca89c90d9a403c358887510e621f455e8c35151a29b460b892f0dc61c14587857904ba192c20d8ea0902f095c33a8817116223b4490896b12f21b34358887510f621cc43e8abd186a2a3489b8a2b14da305c497894b161e18447504d2d8ff211aa40bc257175629e433a8c4910ea21ec439887d15962a345158a6d182e2c1c5ec9111227e335c40b899f0d9a452489b8b0f0e120d344fb875f0ff2423240bcc4910f628ac89f911110ea2b2c583887d182e29d41728675102e1a9c3668d1b1996347c1a686ff227a16ec30c840308e210dc27f8579087a280a68fc87314da32f443f87470e163c343248d1e902f1c9c62482e5159a205c31e80690c32100c2388c0d981a1a841448600902f21d4565887314da1c2440b8d6f22792d9e7488b4d86360c640999138902f21ec515913f222221d45658b0710e629b45878709227a1ece54691371a65095e53c86750a6a40145b3825712e6265c35882e510f621cc43f8a9f14da1d1c6ab89850daa151c4648905127214d440b8c3d0f662d340e78d2c9aaf44d411f83390b2218dc2c9881c902f0d0c7408ff68f67151c5a68707053e34b41418e1f06ee36e40e582110ae6010c3a5874d1a1a249c39a42578a6a19d412b88b111da24844b585410d6225b44398a6d102e25a436a8d57187a192c3d982e71a5225423d9c6b110fe1d1c43a8acb0f66391c3a0859c8f67151c2a289f70ede21fc3a3887314da21d453a87b32262343c02a80011a9203046954817a26a08fc19c85910c6e164c40b4d5786860d2474089688f671c1c32589f70ebe1cd43d982a91c3d095e17286b304ae24a430b86d90a6a19d48a28f0d1aae1efa8a2c343069225f4740cc9f2269355e2088d370df213fc8a38d4990fa305c43a8acb034e247c2c084170b351efe2a3887b145644fc888854513ee1efc3ee887515962c1c43f87470c2a1cd42cd859d034a0e741be85bb0b821c0c102837684af21fc3a3887d182e185c12b80950122024c2c084ff1a91095e43d8a2b227e444443a8acb160e21f45628a9f14ea3a04029805710da073c12b859f04260e642a085450a8e15ac3af876308f61d2c3f48043077202ec2dd84910dfa15cc3dc80a902052d9e80285350cea355c49c8905119225cc4cb89d30d9a1ac443a887b10e621f453a8a8d153e29b460b90cd200624bc2a285470dc6183c308914516ce452c1748d2912b9452e6968cb504f60a041054b678396166424b8c4102aa2d9a8a2c90512721d7c8a28d069aaf40146ab88b111da24844b589790d6221d443d8873151a44dc5158a6d125e252c3089142a29318441968c929aaf1ac480282e51aad451e29a89550a8234a44c851458ff205442358580a26712fc26083bf01e6414e2c990529d0321ec515913f222221d45658b0714ea15042a2854722623a043b14d5790f628ac89f911110ea2b2c583887f0e8e21cc5368a9f14ea45144a4899f0a8a44cc6ab86fd1e1a36cc898514590fa305c8a28095012224a428a8580a28b21d45658d6f226e21ec515913f22222c1c54691438d9a15142a389f70e6a450628d832f0dc544fe0f5864b0b7944f61a190931d220c6463f831b047e079475c82ca9e1b21fc3a3887515963c3289dc4210b3544e611f806a90d7164c2c8886a8ea721fc3a38875151a0cbc3a986e2a26f2a34565860f0b3610745fc5111806e00d42e050058a6a2eac53c90050b26164440c80f32222170a89aca0b1eed440e3258f7186961c1a151c403086d01f6151807c9d031fa48974a79975619d44e1897514f23a0482d887314da440c2918f710d2232f458a8986a20721cc536901d13b62734382864b161e2334484893d10ea21f455e8acb151a305c6b78c351d42146430786de97b30e545ec8228a11b1cd4235851b034a15f2740c975139a270c4668909127a2664358887510e621f443f8acb14da305c3a38e810db20b9465e8d1b130e440c38586490c9642347868d1ea11b0e6c289908c9a3f1cd43e18d1f13ed440e19b83431d322aac099813b1fe62ffe1318bfe9d031ac44398a6d133240744ed87090e0a192c58788cd121224f443a8acb151a))) (q (ReplayFast.packedGroup 6 0x405c2c991311652212a80bc13921f2405c88450f982720c6c18f8195048a212c05b84fd02d643e2898c5931f52212c1218636a25f08fc2c885930c6e212a895c29106353f5e05c8b88968f08e418c48398a462d1c3d086f3159220e40af8fd6847731ec32b823aa24f005406a4b01960221d2891c61704520adc71686990545414e50584ef206f0ce480bc23f063d40460d380c09fc7282c2938d371c45054e0a98b94992718445c2825919253dee358887314da32f27bbc5190c1e2fe2784c5bd05021c1a12bc61b04ad34be69784fc9dff0ccc85c4ea18666388e0ee8c1e9c2f020c20742358bda08d26e7d00f201934ce1918b789a3f1d244c24ce78e92204a53cc40302d601aa3d6c51510d10dae87d8eff001d0cae784806a84af0ccc157823f03ba09d211ac25706d6373c12b89d904ae1eb44c589e517560dac30189c713a2186c63d86191de2051c4bb88b10a6a262c4f28945122223544ce85410a8a151c53c832b19ce08d23d6c25713b2095c1b586750c3631ec4588bab13a2271c4bb89e51a3e051c3668603128a244446a899d125e145453c832b111622144478735179e29b460b87fb227e2c3c3d64d1f8266051c30189451222235429a9109133a15142a3892f14f20cac4458735179e44fc4fb436b84ae0dac4ec4c0d9a362e1e2bc8735087a1fec68f436b84ae0dac60682291fc62e1c4c58cbd113a34dc15b8c1709fe164c6998ba112c534ce17682c7018a44325c3c25706d608a47f18b871a8e06641aa8d55081219547a49059047e282a5c3c25706d608a47f18b871a8d303629a8ff50b22164c42a913301e60f6c263436b84ae0dac4ec4b8786ae0d546aa84090caa404430047ad93ee11ac737857c89e30d2c699436b84ae27945d58229138e25dc278911712c60dac4c587ad205d207e02c87350ffe207a483c649076e16ea40fc9f708d62e1a3d6c5351fea13242c884a3019a414a1b5c7bf0d9a3a445b3834306d61c2444c889d113e2e7454c8c170e8e35bc88b8963090e251446a82e3034e36e41b9829d065e1eb44d6857b1af21b7402c912b0b351eb626485911b46128c7a380cd047e40dc42a436b8f7e2d9c1b586550cae0d5c6aa44f184ae2eac4e3881f13a108d636682350c963ab489f423593ee1d8c3f48234865735bc30884f0846b1eb439a81471b7e0cac299888b110a13dc5e787bd023644bc11a830a903f26744f28977103e3034483898a981b25dc4f282e90d9a19d428a8a791c2e2d9c034840308e2303431e86550cae1c146aa889702722a347114c0d8e4e303270bc5150d9a251448888d506861c2444c8897113a2f3c5468c17227e0e8c02c87350ffe347c21c835706aa355268fc9f708d6067c2be481f93ca1b3411485351a3e100c238843709fe164427e811b1a5e262c1a483290e92207c442863d0f7a1804118830a9a5f164c09d88549a3f14d44f282e9133a251448888d51fea14542a285470b2229e47508d1f13161d2444887471b8234ba68fc9e50d9a2d9c68f8e169d430ba444c8897179e2a3489f91429a3f251448888d50c9627dc39a81470a66164c511885494f3183c89684f193e624ba174cd6f13e6452212bca7904ae342c53c82570f7e0ba429182b689573d1c7bb42e9975613c453c82570452445c358887f0e8e21cc536897112b60ba44e486cd0f7e35b44c18b67068612ac38444f194f2095c3df84f10a46185c15b44f194f2095c2788d0b8c3631ec458cf4721fe034c80b44f189e229e412b87bf116225cc4e986cd0452445c4ae82e90d6621cc536870906862d9c7fb48b194f2095c11484f117561efc33a88b095b3010c10948b195b2342c45888ed124225e4435911712a1342e56c91170d6221d443d8873159628ac5368b0722221c241a1913d16ce342c492886b12a52b663668979189221ec515913f12f2312443f874710fa305c1728949122a236489e911712ca2ecc0d38d7906e6056468f486b8d620b9c5d9887510e621f4566851b0a322a345368c170c92192c8a48ea089e329e412b87bf0a6a13c480184c910d6186c7a391091d721282435ca7904ae1efc27889d30d9a25cc172886b130a3fdc1948e1490d729e412b87bf09e2274c358887314da1b3443584aa8f7f186420184710752148421b44f194f2095c29a84f10c363d1c8848eb9165a2f6425244f184ae1efc36686fd12f2312443d84f114562b623dfc7bf1ef625e280cc24f00d53dee49088ed11621ac4786c87510f621cc5469137145629b48a4894b22851efe57787bf0d61205e04a80910b011efe43d8a2b045229e412b867505ca205c3df8703224e3dea3dfc2e510fe1d1c7868e810a6a121c88b87f509fe1efa740c09101260dda3fac4f700be3aec25290b320311efe172887b145644fc888887515962c1c3fa89651a921efa3faca8d0fe9205e172887f0e8e29e440b80910126355e1bb886b9d220d0c5a6481790f628ac89f911110ea2b2c5838a8d04ae12ac38185bb076613c46b787f5a26e450a278c5352246401a255c22914f2095c383863d06d714d4748836b1446368c2a0886a86d73d1c11f84f10c01095e53c8bab04ae0dac4e087f50c2e08a47f186b110e629b425587090daa44e44c247f593a61b344cb88c9120a24e433a86b1219a21d4439887d157a2a345368c17186a24bc38287091a4a) (q (ReplayFast.packedGroup 6 0x22c735871918fa240c34c8d849e0b15847824f999d42091c04584251f321ac443a8a8d201201ac1a0840321564142804c4250b26077417b8591059203147f64f998b263a847cc4fed90c61eb46734f99811610942c88f21018a0bb44444f2190c6204c3d68d649d43022c7508335866a04cc5104ea1848e022c750823f06661d82750c2290ca601ac20182a320b21a6438c42478116091c212c7210339039e073803a848f3b942f68247084a3c5c772808b0a663a842018f20884b17b4772808b16521094750816102da2882750c6990bda012477282290116194c29985930b22100c3008ea11cd631f44818d8589ba0faa123c5ed01163614123816b02da3c7617682c69e2f164c0f28dc8848f3b942c886530a660d042c9840303ca18041658247018a02026c2c08b0bda3b945948d85084b372477286530a6611c457684249b0b17b47728b290116194c6e485330b26100c300824304023a847388e6b0ac23612786ccd714ce35bc5268f329d431c4c78e84fc84f328ac62286430b7a09e43404e898e5606744ee4e598a461bdc37983371a6e10cc21490ab0949324e500852918db282437b4c07847e18da5d5c5271eb61bd2584c13b010521ae29386f28bf3280437c432b826617e4195478187f60ffc1e64235819e2802045c08b046a1cac5d585f1033a3f8c63086f30dee31a419b8d3714663fb23a5c47307d506866818d4b19fa15642ae8ae0833b3c5c716408b834208d44f18bab139627a430289d5207617c41018b0912ce069c35882e71fba21d443d887310fa21fc0e48acb151a28ac52f8ac50e8e2f64046898f033a26c43c089a110d61a9c526808b017243d4252408b923225341018107011601143a58c1f0ebe0c8c150837890d718146548323183d1e063588875151a29d47ee81c908ea14542488e3501720c8c17582cc833b1ac443a8acb151a069c30282e710fe1d1c516887d182e2b1443d8c4511ba253426f84a9033a268426484a31b4602e427f81071c6a3524022832f1b5d067617386050a2a21ac8968bb316a61d5c03c87810e9e155c022819c961306845d589cb13d208d44f1903b0be20bdc58486b11fba21d40e48acb14ea2a345ec9117134234ec28a84911c6a02e47cc4b0996122ce25becf351e8d2c263028acb14ea2a3455a8bd9039233744d085151c6a1b7c19186a7160f28a4166486b8a3e2df23d2ceff1e8d068611a8bab207617c40d087a5138a27044e4863f0d9a301c31f89c9120224d446286b110ea21ec4398a8d188a29b41038cb50696450c30587b38a322fe23d2c7a5139e274c3d986b10d9a181443a8873151a29b48a48bf90e0a386438485190a36191c1a68d068f67274c464890512721ac4302887510f62a34622914917f215c428c867f0c8e450a3d2c6b10f66278431f820310ea21ec4398acb145629b45ec8afb2012445c0f3896505ce1e947fe886b0a6a2c1c385486b9d4212aa3d2c9e10c7e1e923d9c6b10ce6243446889410d9a21d47868acb10d62f6488b8960834308d45d5903b034217c23d2c7050a6a278431f8a5d129224543828a711c32151c1a1834b00ee276c87d87a50b223a240d681ee834331b458485350f6627144e4863f03411ece59387b313c21ac431f887b10e628ac5368afb0e16079c5834c6d939e27044e98997219a4212584cb09118a24d448089c51392403c31f86cd0d6221d443d8873151a31145368bf9040e32d4382860b0696450a584cb270f662784358863f10ea21ec4398a75188a28ac5368a5f16062bec80481e716123a2c80380d70e160bac6364b0983ce278431f8d171292245446c84a9160e1c2c3838b090a8e1a9c7fe8591192613fc51185931d11324e2488c4107320ee43f387ed0fca1cf415081ed0d021ccc30480bd16a52c1e1a18e588f6719cc366894111a22434358887510e63c345368b0f15962c1c54687050e1218fc325894113c2324c3d9500993c242fc4c64b3392a61d244b24b27933619cc4cf484d935619cc4d74235846a2ccc59390ed166640244264b2796662c9c87c8a0b09de40dc80b4b338bda2cca898c47b01812cce5d5823512f627a45938535139627544f388dd129a19d45999023105a21d443d8acb14562f646b79131225e445c4b3512f9766069c28c851b225e15fa898c53511ba25344d0912d0a2a346c2bc912f8e6a1fec23584412119448e26b8e9c9fa334347e8872e965307040f24b2796522c9c11a900921db448c4ee50098a4e34da594cb2716522134501c6f70d221be2426c2351756148c50589e7049e263c36c89a10d6221fc3a3887d182e21d453a84ff1396246446e894d0cea17b44bd82e5109a0e6c6a49009092e259c0e480b9172d213627f884d1a360694193858106e610fc1a2834714052136565875b109a185449f859d07320724030809f21d92ca659382351652277287ccb150d22394280bc23513b92ca680b912f14152c9e11a89e91666222c594832313ba2c9c473913921921b8427f860322792c9e87c89dd0b223a442138593164e212a594cb33111608d44f48b292262263c046860313ba44e489ec2290fe944e611a89e91666222c899c98f0e9214544d0417d80020ae40d8817ca26308d4599888b165243e64ee90179446017c2c9884a965327a427f89dd0e922ca44c74b33846a2ccc4f34b298b22) (ReplayFast.packedGroup 6 0x2f04465813d202f31a437c500986be1c727dfc3610e393dfe0438017080a04f427e4f2d84de3c860af806a9803091c60085850be13c3620184f498033c3460087ad1dc6067278bc41d22753c3604587ad1e0b0674771871d13fe0d7c1b08ae11dbe29ea771ca0b0dde388a766c9d719f225d2750c2ed01ed382e6db840e9bf30c8c8824d2f810e02143364c63a16613f2412c45f1e591eb6412881d0f5a091c6978ecf0cda0a5c7df82df016a318c27e842709ed34be412881d0f5a1ac443a89db151a116c04390410b5213f427a904509fe37e43714cc1848e0d847cd48bb801e3c82412c5850f591fd62d482c4849b161412682748f5b1eb43fa808b103a3b3438d82991e2d2076123880501151eb63fa824701161c6c38b8299103a1ac443a8a8d104a19947db83610f59209654690412056209240ec08b048e1fd438d8717053222ec1b0881c9177199422d84fd09ea2f0445d4a0399a6280c0464bbf8dbe1b8c1948ee2904b34fc36f47ad801e00446698a030f5a2092501c00f0022382c40c4855939e27044c290cf0c0a209636886de903b004c0078cd30022206400d86d1187613fc78247f58e5a091e2ef82468f430d7487d807e8d37265c8668d1e8d3314544cb468b884e13f2315cd3f2082428a212c4f7094a0644822424d8b12093219aca0b0c563302123c425048e022c345883d13b20cd43488aec866b090c330835b066a1802345c08b1cd6022c123842506b60d746aa89d9081216446974425848e022c21286990d16009c41e4699848e022c21287210d3220f438a89d905230a447a484ed0f411a66045868b93b212b63908824884b091c4c589e506521b444e889c71222235433a808b084a267428a86e3111622144478b9d18ca2a645e78c17225a1a2c75089ad1cea11d45c483990f2a293405282b90e661fec256869a8d1727944ce898b0da20ca428a86e311162e74896888f182e2f3c54c8c65110a244446a86750d161a6463e89ad1cea11d45c483990f2a293405282b90e661fec34dc46b1cd614d42bc46998d161a444f2899d13161b4419485150dc6222c55e87130bda0d841af8d5520b6102478f8ee509e912b61b0835f1fd63552212c247011627643298425104a1c64123808b06be20f2212c08b048e27643488229095a20f42c987bf084a1644861808109da3aea256c08b1cd6091c4ec8691011608a434c87f51ba2164c42a8bbf06c20d7c6aa42478bda12b4045869b0d6221f460b887314be21ec515887514ea3a8450182470cea270c4e6893d119a26644d48475149a332c40e85351e1a3b1487c4bd986b23dfc79f44ad81161a6c41c8ea1048e19d44e189cd127a242446689a913b61ac443a887b10fa2b2c5158ac5182e2f642f6911712ea40247b9895f1ade150c29f81a7202e13fc28c851b094a1cd405c89f7020607ac25685c0a02f069c43a8acb1ade21fc3a3887d182e35242c0846b0ff21fec3af8735053e378a807c01100262062750c55b1d412076045881d1405402e31e8a168d37280c123867501161c8480585350ab61a6c2f68f0d8d6221f460b887314be21ec515887514ea2b2c4e189cd13b626644ba89a91a7e44b423a82e51e1a2e2234dc08b0e2615842af869104521a6434d839300263f8421b84251d222d1a805c08b0d16285c5014f99894a222416481d91e8d34fe82789da9407022c7cc8d3f14063f6c5054ea19d42444c7f58e6b0cc2402a501c7d51ec6280a5c0cfe700262e027f6d0f1081d34fe1238d3f1fd93c5e1b08eca9a7f091c4ed86b10bda34fc29a8247208219d443a887b10fa2b2c5468a2b182e3e9c27f9123201d34fe045824720821ac443a8a8d1f4e13fc69f8f169f33091c04587211fda022c123872113b63e6429a82470d2208a433a85ed222e1ac443a887b10fa2b2c5158c17201f270c66b9009939a23344ba895f1ade44ba7ccc24701161c847cc8fed8d6221d454689db1f6b41048278fa69f333e64045869104523c5a7ccc24701161c8482084ff0d6221d454690b49e2f13dc2529045032239aa782d0731a17342c27b43b1801e004c1d8474586be1d12685d04509492efe1148caf08120f6c27e80b3094522c61ac8744904b194c38b481d86b239aa19ac4f31cd5091e1238d0b0bda0cd2349c06521fd0cd612387bf066a1096458806a866b022c212824704521ac443e8c1710f628ac43a8a8d0f7e194c1278593066a207427f86930e2e3fac5df481da22e109433a84a51d761fd485585350816335c41288630f9244bc40e469389fe1a640458593045210943498e711cd62efe2b084ed0b22430c00783b08d2713fc04587131cd237441d880cd09463ed41af83db195e003a1d8cce710c50cd61ac8b66848f17b404584250ca6091c34886190c3631ec34983351e2e0ec438c8feb1ec10ec675086b1177e012426e859107620fac4ff83cc977f16445df4ea18ab61c5a5dfc0cf10ea2a347f68131177d0cd619a8c7a9b0b26bc0ab874912fd091e7508f050b22091c114808b084a194c2c989ff0bda022c7cc86b10092361443a4f9980ca07940678b969e0b022c2128f990d6221d45468ea1048e164c2c8900913fe3fb47828e6b0ac23e540074f058d623c1443a50098092022c3298593084a1ac443a8ea1048e08a42c889ff1b0b3614782cf05151a3fb41af800e9b0b)))) (q (q (ReplayFast.packedGroup 6 0x29961728a649a4700546914fcf86be3eaa7e1c1991f853e9e2c890829efb0bdc7e74f5388ee3df26e8c6751ba1303666b8c0c9cbf008472f481f99ae207a799ccd71e653bb63698eec89e31b3427840af9a8602ba016c5a3005928b63088a2c946f004c51b432b865601aa1b5c13b06d538460498e10959f136c567474b80721d2a319c6d10c65242e4858fa682873d4c0a14aad876e2ab23cbc0230f2d3f0e0428fc29e8701a47a14ebd8ac63af21f2c06907c9429624e90d8950b1b4c5424f7d8d9e3df278dc0111e353ba62808ee89e57156c7954ca383fe328a0d0c2ed034108ee032823a9ba316e48524d199ba2017a503c1ff1a310476044811c87170e2c503405b84e6016a8abc73516a627dc8a3872ea2ab0d1c0cf8e38a2a702440498378a21f16dc54d85870b1214a48878832a2a32ef40f9835f0565453e2a1914b833e15ea8a3c64303da16f289cc6431cb616f21fcc64113ed0e1e3b58387095e14fc1fc4d658a2a3592854c34b0c961c2a7bdc5411ef51e0638e82d90cc2197c85442a3a2721e042c2819d228e3ca477184f508462d242fa82a28f031e0412687c48f03452c8a8878109ee453c05a90e28f0345448a59139228e09343c04e8787663a1a3c0c2ef09ee13d4889842305920b1c0f085af1a6e1e0473e4cab8dda32ac69b5151a2960bbc27b84f522260e4c2ca81c10591453e26784c0a29b10a431a514ba2723f8c126914b05f61bbc5058ee30d920b1416381d902163a5a8a5cfe322721bac3778a0b228e09348a581e30b6e3ffc16282cb00921afc88984fd084620ec22b83f0a2973f8c89c86ef0a520bbc1638bc101a9448626784c1224212fa8a3d0cd2271451638f8b989cc71e240934d6d8e92398c6b650c9a1fe0c8c8644b6d83c2307a240c48116d944f63948b98a27716144cc5139849a1f1417786bd1afb35f427b418b82de062c0d5512f876611941f44f2d95ce26a26bec4fd1dca109c79b8d7d0a65319e1378f3709ed2c9e5938994855325f44ca899118ce0ca42a0851b0a323bc430882a88d7b444c16382c91b6e3cb2154c8b9125201643ff875b0f6e26840ab8541197a227c3a3889d182e0d2426d86bd12aa080c0d380758afe0dd423580750551444e059815d01a9441626982fca1ff1aac514ca29058d319e633897c9fc709345cc4c67933e26844c885411ddd1af64cf89a112d626447f18954849b093435e8e0718ce148c35d84a109ee127c0ae82291402436287cc0170b6213f2703ce070d7a093438f871b176e43340ce8ecf08b613d429390911a6e307c35e824d1c0e1c7c866819d176e1c6c767845b09ea424457982ef18e142462938a0b1a6e09c437a4e07849a178c7034d2381e63a5a40ecd23103a34da703c24d0bde424412685ef1c0d43d67868d3685470a8c15b508584e20b12703d085049a1af487a824d05de381c8898c0103820e4c85a50f5a19a42944c389dd187a226454c8bcf0b7a079c52280d721db266486dcd45135143363928fdb14163d927b1cf630ded42461268f2913991af635e89cd0b0a424285fc4c70b8600ea85bc9e10c7e27a2851c9c50c7e272a338c0870ce141d621a863aa097078c1644a3b80fe020c0408b808e9700fc041874a8d7b093417786bd0bca436a35ec24d05de28ec68e904b0d7a41d43188bc104521a4c84e8595038a07045228de505920d8406880f6a13b3dfc1c98fb718022a8a83ac5ef1e51412e26a9074a06b16144ed50258022412a51dc24d1476382e2f282ef21b528ee8518a3b139234744f0909d0d7a27a431f824d210a133c81584bf076616ec4218acb0b3a0724703c2ef1c0d28ee84e86bd204a428c84289c28d7b09342f7824d099e444c25f8c0107820efc51d86bd216a164c7059034a16b22844445025849a17bc81250a38bde0932812cd1d210a40944ee509d849a42742f7908513b5427684889c31a3a0934848902b20823ed44458b9d0b3a41ce0e482ef05920b1405c8323213a266483989a8a13b26ac373899aa12309342f79084a01f003c80750859e520932839c515177e222c5ce8c65156a2e24824c1c901720b227f1c541205d3ca6177859321ae3c1674b85911141381e69e8c709a3b17a41264cc186c23d847db904890d71c5c660871a903b18b4435424d849a20744ec4cc1904a3b3a600c4f51e5213f240ec585049a2764600824d103a022c33386651aaa091c2f8819d0b263b8c630c05f216e13da600c24d103a022c33386651982355240ec24d13b2207404582471e0a17c23fac5151c0d1eb668e89ac8b4b0a843218c04849b1eb4045824718023f8c1268d2f0fea318427b84f50e22116c76185a502be42726fcc989172625a23fac7ad0a4e282c1238c01049a34bc7f181e3067a161c16585b1208a13f22d8c45b081d169637c8a9b0b6241ca126c7f50f5a093427b808b048e30047f18fbf0e3a0d0c2c485a50df2232c05a8e9705c21ae443f87470b4a37e437c47f58116093427b87f51fc541ce0ae82caa0b7069c4af47f59f7e41142d4c1e11cb9093612387ad01163f8c3fa8a0b0c5e402438b82b50dde16a412647f5941618bc0ef87170e3a1bbc848824d04461fd281bc5231a153f8e1238c01206e17c47f184f508b63b3c7ca866ca06f091c60087ad011640dc7f1c2470be23f8c3d65059867a388a81bc4f71f7e) (q (ReplayFast.packedGroup 6 0x18942c48b971126031421888eb20cd3c3635782a31e1a412e394913aa0230bec7b1ce911d260b1c0f180cf00d53c362c2833705de16241629101153604cc6f34f0598a2255a341c4ff06e20ddc19185770d061be23c1cd011dbe1e0a76ac535142d39466f48248812f180c41687cf09fe15dc37c8323012d381e1da85ba9bef305c34640e581ca438a6f9c5611be30d7438d47d18d021f441bc41a3834615ea6eac19f0afd36d630489128f0f20b466b8786903f069c6bc881e9b3331cc4ba42a185421a026bec037006600d46fb4bab97561bca6bbc35d195d2c9e593813b1c7932be09c824b0f4302142b08c470f410bf626d85ef05f9311e20590e0964f16448604b1f8abe39c4204866513fa13f47729075062e18023c3c47518b20edc416885f1132375485487870ebe36d45a943358e4a0cd47284b118b22164c0414aa985b23b5416f480b85ea202626d8d988f973b2c0078eb122b6340476f801300223e8436682df10321f243f88efd10111dae42689a48b4b2c9c4d042a98da21b544f442a38546262c15489ad13ce022c7fa89d1133a11d436a8349197a225c44c8a99095e0ecc6a280d7113a305c68d889f0e8e319426f908313ca169440e872b0c461dac2c487cb05da3a5a3e5c96309ba01240d38b108ed7207477181e119561be22d2c3b50f5e267423a8911128a23544e38ccb0f720aec15c872f0e6e2d4c3c6832502f60c2c128823306ea067c6f842a985460aa42c289d885530a8c15489e50ed6276420385a515520a8c4058c4705da137402487ca90170bac58f476b85460aa44f2876b0a6a32bc17682eb09ba01244ec87cb8f9613fc02f8e0710151f2e02482a309ba381c4e389ad133a1f2c02f880b9d920f3422b84f48f97067402486ef0f960b2c88984fd0812202a3e5c1c90f9616441ca8ec91be60fca657c2a30a6a2764623cb1f16c2311c66d8d7c988f067450586ef058a07647824b618b26222258fc19d1dc632ba3b5c2a3055227942d289d9033a1dac554c7130abe20f440acf950be2201c17684dd0092202e2c882191d91201e7ca82d91aee164485a476b854627444c5899d055227942d289ad11aa24444ef89d908ea381c3b582ed05d6258c26e804912ee069c153880b05760ae455484ff00be3b241d983cd095e117c40a880716c12aa623a8aa90af62e4441683951532311c1f7480b8d5a202c60b83b316211dae4ce876b163e13fc65790f50df20b143108d938b26079266dc59318c132be6578cdb1afb411427b4cdb98c20d845de4cafa1ea0b1a58fc98b05720aec0ce891111aa267455490ff1a6e1bbc7864aa988ea200453a8a5f10563484257914f0af60ed40d38cda8ed711d4356880b0ed6305c1d98d2101ae0b6c16c829506c23404657844f08ca32442bc48119a3640442bd45a58e423f6c5058f630fa90aa6151899d131626b423a89d11222251446a86d90da2420c28a87490a6a14fc2a1888b111e381c63287ad182e39d45c482bb057202e415489c70b4a0e5417682eb12c6137402481a707e611942c045a5a1fe412c1a0815f1af90aa628a8749111e305c4458c65110a0ca43688ccb07323f44399876d0ff227dc2d2846b0b02069c0d280c085470a8c29a82a9132e269c4c2881111de27545d48cbd11322a6458f8d449023265c4c282a30a6a269c84189d30e3e06744e642a985460aa44bf901312fa364c4c4907311de263c5d4863f1bca2a8c0f380d71a8a2aa44085073854614d42af856119a60d7c7ca8de515460a5c06b871909621c7c406898d20aa2a348b2890a9b270bbc4bf897d202643344c6905521b223bc4c788e717522a8c06b8d45101a29d454690c90f710aa615185350552364c83988ef175245bc4d889ab1bca32f431f81e711322f3c2de516f854641cc4778ba922de37940e28200a2df41cc15188ef17522a8c06b84750a6a12c454c8899197a420c4f4819711de3b7c22c8aff190e3b8c00e84faa0e741cc38f916d103a06741778af318e2424486b86f7178205a406a516d8e3e2bfa839c2a30ac2157c8398ecb06be3e548b5d16513b541ce1518d930abe1584368916b1f4226ac6c2832906be222c4488f95173a1d1c4b682a710de255c62889a5052218148398ab4a2d70a8c29a9082a2cb16147944baf94ea2a343dc8baf21fd420e28a84750da21d24445888f18ca2a643b38c17154a39d45c48dc71b2e0aec15c8d1b0af61cbc0d38ea58eda03026c9c2a322d643344778ba90a6a2a8c06b81971dbe114c2308ea5135e27a48498e8b0daa364a752caa31bca0bbc841847501ae17a436484db096201ec40681bd151a08048b282151d4945ae15185610abe45848b4cedf1a0229128b2c6d10a2a1b7a154c2a322ca0aa486688ef1752266c4d083490a6a24ec0f38de4855326841548729164e44ee2f18b98855344ec33a899f1342165c154916785de36628b2d165227744ec4ca5165854615842af915b0b2e26641af82919f2a3ca2013c291004d458e098816ea2c30d7c8ae515f8cce26628adc00f0026456a8aec7230cc21c62643c4db008e17bc48b856f032e0634643515b802221a28acc35f004d2a1e3918a868d8717a426d86c2a1b3157c2b0872314aa334a841c6d902ae3bbc4d84c0d806e303272fc4771cbd3cce0108f32a03f1bec80f4f9781ea3e5a0a1c0150285) (ReplayFast.packedGroup 6 0x2f026bdc55f15d52d5e5ab88889903102c7734b4389fa13d40b08f7e8c6f039419a86370ac20d7409c8c81142643241904a13827223ae1ae90f48c6f0cd407290cf0c6e157c3c1866f85de3e2a1eec2f907b918de07283350c6e005409d8a23001e13f4334840907f62edc874463786b63c3a25bce7713350cd607286370b1e162c19a8139033243d219ac4b7066a03942e8858b0b1e163431b866f0ab223ac00783551f8123ae2c7858d1f2600f4522466f8ade23bc475845d08a6118409d90650b9e394477281f9056238ec02d869e8b8f07fc2e7410d8b060f142678a1309861b240868048896f4384072858f0b1a18dc33785c708ba00fc7a5856f027612f425b8c87016e0b04364466f81ca160c2c5858f0b1a18dc337808908a61184041906516864392337cd7b15c219bc2e74d7b9af63d2c2e78081051e2c4a6bdcd7b05263e4287ac0851ca12fa63668be90e093946728832097931a2c6ed463781ca2f2419a858f0b16376c09d8a230d1613f4772808907f618da345c13b0d16288a874cee50c6f14cc124816d0c6d2f265e480e50b1e1634041813b09fa115c22d84230b06288c5a185d721cb173c0fc8f30a11308f418f4bc981ca162c867908902761a2e3458bc8a1c3175c072466f853219ba86cc3c31e61433e6ed80e4a19b004c0088caea193070c6f250918112021c87884f4a11303945118dda87bb1b241ee822ca0eb0bcc6374c0fa056303c374507386ba0d6c3c14c0f981e270a833c2f3125d404622b83e89fd7444c18f4ed99db225927eac5870b1202027c8cb1301013d462c38589010524de36689369e1b0ac4130826b063108e65118241047243f40404eeb930626144c789890ce626323b5c76b134d3b664ae89610ce6256a764cc47027243ec125807e988f02140438c469c631c7c705c3590e3537ce4f186051395366e4668909127a1d52691c8c5120224d43aa4caf807e00ec26347f581da0bd43fa8cfc855b0ab40fa822c8d371a6c4e94c938a2a2e845994c87a2560c7a63ccd3f0dc510ae1f883ef085611ca606c2fb0f4d215642a89d283431ca456f40e581ca303426781a105de31c463c8d2321ae07047c841a1899e06825d5cbab148931e61778e0b0d9130360728bcd899e2ae25d5cae115452cde2678ab922c92c861798c78963f13f477584f6960b071416f4a1387de0e34764492f86aa3b62449c0ed166d21366498baa8feb2b8416d47cb807600f416d47a18b4a27044e789d513a6433c3028b89160a24ba161c9cb21462dda148c6cd0a2a15043848a131711085620484fa81cb1abc1518291042a03944d482c3164e224c58f8c070f423e82161c5a70e463fac6f98fa0842b0a4410a89a8857b07847ff4215852226c44d386af05460af42c289a5109a164c10a8f28857b164c2c8832a85230a444cc82c305221abc15182bd0b4e1c8c7f58df320f50af616190cd0522407423a8bcd01ca19d435782a305fe0bbc15e89d513a6433c59042bd85de270c80e84750f96276c28a87f50dbe2ebc445880d18ca371c5528e7517120e6405c80a5111206b415e4bcd85860a4454389990522273416190cd05220be40728675203a270c3e589db0a2a1b7c4458b9d18ca2e2405c8bcd05912c865d7880d112e351450dcb2115ed1f2e4e1901d08ea276c4ee860f0c2214542a088cd127a2ebc77e880d105642a460684ae85870a4416189988bd7416c02e42c38d5e0a8c16182ef1b3a071435782a305860d6455180d705de36743e5829101ca17ac444820101720a5c50b85351a7e286a3e5c2c30d5e0a8c17c87cb06b22ef23e5c2910f960b0a588ca2321c91f2e35782a306b23e543e5824904c6441a3e5c6af05460d64551832105fa00722f5c3370e3e1bd437b8c6914164244133863721950b0e14880e50586169480e85eb13ba40ac83185410e0a225c44d8a8d188a24bc2eecd9b13c10b0e16186af05460cdc17788da8587039435782a30bba1ca42f582ef1d2e2224579807b003a2ffc161831e8bd71ca457f45dd81ca0a442f586af05462f0419b85dd0266432c4cc81e504e22c5427f82ef1d2e435c06b80b9171220044ee8a5f21d917ae14880e50b2a1abc151833705f23ffc16381dd1416439c87e8c8722251776873831f00d201945ff908885231abc15185dd0b260a44593872315ce3fac2b087828523039479485dd01ca08562c890cd0d5e0a8c3e5821506aa0a4210ac84b1ea20be42c8800f20ca102410a8fff0592016c450860106222a8a10ac84b001e04ec20484fd08a63d442f582f90b222c4431b82c70bee228434f821514892c46425800f0276102427e845320ca3d442f582c300b602dc7ea869f062208546f2484b86ae03bc55147cb8cea2c44425808100fe1f2a50cc4751431038e06280e3016d177607286af054617745938893163e301c3d08782980f2c9c0089029195d224e38f819c8bbb039435782a30b22164c195872915fe3ca2195c3370656301c454432b94162c5430f832a8b4b16944cb40e58d5e0a8c072858505de0d646ce8aa30b0e162487188a102760f94718832081cb16140728f0c87572ebc44b40e58bba1abc15182ef0b12161c07283ab03c2078c2d780491d2e007487190e721d23a44481862588e20fb21d5ce930c4a0eac44940e585de16242c3901103c2039474b5011a022))) (q (ReplayFast.packedGroup 6 0xf410788b71406431441e4a03807a006c47bc3a1218122de29182b70b2622da3a5cb270e952066333900886672c244e2423d96ba254a111cb5d12b9059e0b385c2825b04b4884401b807a083c11183331e8e1484291909d222e006c00b80cd0946132411e858506d61a4c40c86651685206623983cd1cf91a4e06690bc86d7016c7a0423d964e059c1b5401b807a088c199852309fe083c00d85c30b0a08f43498591214d16c62dd89d2847b021464090c08037148c290803d041e2c9c0b38c071aee16c411e8013201e3554765849b00363f740e4833a8e97059c6bb800e8d2735540088ecb19a6004c843900e8b87021c2048ee68b6300f40b38c071aee3962205c20f0cce2012199c223007a27fc02f84f70d263aec19990e1214e342a199c085164e04f2111c03d0abe15841118333081616142e18b7d001e16c22e1c03d09da16147a390c300b609c42c88bef0b61102e1998223007a3aec25290ab081616142d8c5610abe00f410790c1107a3b2c3588875151a280a22ac35f1f710ffe2c5803c866715842af91010079088e01e85231c56088c85584030d26280415b42239d4e213201ec20f13b200f41d6822307520ccc1ca88f68667429429185c2807b088c01e820f0d260ccc22a88050e960ffc5e08d2f0a423b9c1c985b08e97083c40290390cd216342e48b1f081e0b7c0c88fe688ab160c12686930b1242047a3852103c616dc2c3805b21d10ffe111803d21010cce111803d0a4613dc81b82750a463aec82b903683bf077c11342b588ae0e3c58f42759a5e448211cc06707fe01fc09e4223807a088c87b8239047b0eb47a3852103c60ccc60c8b471ea20cec80b801309361d2a11cc03d044643dc27a84f7027208e40348333168e3d447f642398b122c42111c20f13b200f411183a1075228d481582391e8e12746a7833b027607240ec8b85103108e61d483a1041e392427a4223a22e28d431882391e8e148460c822308aa04ec7e0422386662d1c11e81d9002209d4749833b056a3bec24d82231d6d115611c8f4706662d1c60c820f146a00f45e491171f66020c1c8880508aa388c73e4b4786b62d1a11cca35041e00f427a84f702723ae40348333047243c4724c5b1100908e611c8e489d7313dc27a84a5041e3ae41fd8b1120523e6a51ac03d14692f26107858f0b1a3e2c402866917913e2e2918b1509ea3aec2148e169cb3004c3a54c1986ba04e46f448f7a05641e2469d0b1142d00f610789d9007a0eb429a88d309fe148c88b903d09de14847a38d4f1f820ccc643849b0ac2157c5be80110e95234e01e83ad1d7643ba01ec20f007a27622e1c2b71f7618d201ec5610abe170c01e870f1cb21c542b0855f0cd6234c1d083a91a2a23dc27d84ff1fc23e2a47bcbc10102070460c8e91202d234e01e870f1cb21c54358887511ee13fc7f0904111a523de2ad820f007a1c3c72c8561222e1c542af8ebb11ca3cfa01ec03d0a46157c27f856111ee003c7cb8f8a91ef15842af8f91007a148c47b84ff1f17410483448f7841e0d6c7c58718807b15842af85c30ac2157c107803d1d7603341d48fd9026202d403588f71f770adc69b8f40807b448c2b0855f0ab6083c472803d11ef0d7c79f403d9f76158401e83a11fb202042c788f6807b396438991231f76156c47284a521560b7c0fd8393007944ee20e84170af144ae1af90ba9cfb17c473e4fbb8ac2157c7dd85c29e7f1cb479f4f3b8b1a3cea7ddc20f1f760d6c85d4fbb962a0d6c2ad863122463a64555801d1f7542866bb8d549687164c04484091686020c30080cd118e4282890c1910e39441e09b84fc82cf164c0b343d38a4618841e95101964e1e0a87ec60104c21a7a87dc72d1da1439617682d89d4f1c3c38985231a8e13cc30f86011d4e13ea51ac52309ea13dc0998a3506b23a62157c35921c908be15781dd045d43a65f78a3a9ca7078c72950e5942e37a4330865f21c304e43c150819a1634bc7f14a35862a28d437c50178022090481483189f2300447c848f79782232c80b88f6a0f3420435845c396fa41e2114c55b01120f2c2e18228a1930d84570509d8cc61c5c1078f8aa0cb1c6c32c872ca0af16342c7807ea07319ac4024fe3884a1c7241cc72110713f060668d4e9f2f0d6c7f04f9196fa20ca7c5c5230e59083e74e820e9e77163c0404e9d89aa38ee2eb8b1a881f30042078b1f00ce3b820fbc1f70b9d36c60668dda9a9f0cec1998263063d338e0d3895a947f1c8c6714895912a376a420c35f1e7508a677390f10b1e385a107c20f0ab628fc78391211ec23e5c6f2420f841e1c8c7ba88411e5208a21c4c38908552c26132887192b621bc4b8484189aa21c42f183ad1d0a3adc6a747a5803a0b7a114c22905de2f0442081c5007a0e4c58481f5071a1a4c5be909d0f4a13d25bec55f0ac2004a584c201052e39a474b88e50e3921061778a4510820b5a55acb9d1569059e2af840909fa16445844039801e004c01c41638352058c0b349eb97823b9a114c4d91d3a034417d8b7d09b20bec4f582290d91353e26a8d4f075a148410c847307d1083e73b9165041d320e2c88ebb0101083e107855f0e360d64107855f1fc5083e1078c830cda40e438b4c83841e330438d8c830ac241e2107ca0f041e021414c8ec31c761c6c2ad8db09cef135482b4e3b949e) (q (ReplayFast.packedGroup 6 0xed45658a8d153e28ac61a87490a3216442c98869013e3e542c2896b132a0b948aa856a8017006c2ad899106be14d4358887b10e628ac52f800a804f00bc01380f083f7027c2c8808082af354461b40f1805e156c00d80cb0abe0d7c2c28814801712d400585c0804f199c39080268197162c017c01b01e2198401780e522ba1c8c2e88295051a2b6c2e783d7168100be078855b0a6a006c0658247005e0a8c0fd915902ae36145d9888b12ae2af435a82e5007a25b20fdc01b005e14d40fd822f133108e65e282e512ba00f44b9422f930e420c4ed41fba2b203c2017c9d90ab626a400d80f1005e032c12386750a6a07ec358899908ea09dc43a887310fa2b2c53a8a8d14be305c5528d8f1b8e335c4ed89c31a7e346c8968e01170d07ee0fd8fd4844730e46c2402f86b600bc7ab420f90ea21cc5468a5f1b1e36120fdc66106b604ec589831b05123a44238869f00b610a475741f78a2a2eca0b3c58301c903c600d80f102c719bc072411180362662078c9d90ab626a407880cb003614d44cc86b1119a242449e89d7139a11d443d887310fa21fc54f8a2b14be305c3a384b11b1e346c06b83b7076a0d7c16c82df08aa3f5417082ed03ce25d404f85eb12be416c60e80db1af2455a078c55b1352006c29a80cb0ab61ac44398a5f0abe26646c78d210766035c1af82d91f2a0bb42f884dd009210aa065c9d90036156c29a86b110e6297c4cc89a91a42035c420403f8bb607da017ca0b09de0c7200dc01b01e2194c2c98591019600bc03f90b3019a02dc0ca871c805f058c00d80f10ca6083c09b802f1e8e149463d803f0b2613fc08888391aaa3b2c01c8cd30e92222c55e86b505c20b941178d58807f11bc20490fc805f03c4065801b0ca6336c08889ff22463764658801100be083c6aa8edf007e298c7d088391d961fc401787c9026e0b9c0b381a70d6a21d443f8a8d0e8e07ec66983b1011a36fc6b4851912461cd41a28d5a83f703c4065811113fe438427b416381e2032c00d82af09550446065801b0e8a03c2065c5610abe156c29a820f003604dc07886531072032c41e8b7d1e963b7c76580110072240c0b38dd901a2135c0b1811082cf004401c8f4b05ce2ecc0d386b510ea21f443f8acb182e1d1c2bf846507da3a6c1ca83ad201e166c30186dd121e0a741bc40cb81e2006c0fd80f11da2158489181ab041e156c0788b2704ee14d400d81370f7e194c41c867509be1c4c2c98239072a0eb41d08081013e03342c584a107c208ec0a380cb02620c8c27d80b70bea035c7c2890f100e0a74170816711aa24444e389e5135a258c4e8897710de1f3c3e98b9d1532305c6b784b5076e207a0b3c6b510ea21ec43e887f15962a343d78a2b182e1d1c66b823d0446444415582b510e21b445628b170b56096c3078b530eae1e245a58ac5162e0de40be81a70e6e255c23f8166856b259443789788557166c04689c8847731ec03582ab121d08e62c98c8283f73d1c276823a82cf0ed41c340cb8262032a078c0f1041e006c09b82390a4a3d1c2908167075a0e8424e840b06d641f40fd86592162197c2ca8c011ec22c120fdc01b20121c7434f903308de2e020b3c2391e8e1494107801b026e07ec313816683f7109488b82390a423d1c29280f1041e006c09b81fb0cb2198432f8b8106c21c6c34782b507fe086215ac3e907da126c85e804883f71484292801b20121c741b08b8103f62f040668f4d07120b3c7cc41fb8a4a3dfc23791170a423d1c773813d14760ad40fd81d907da126c72e8048884b08e47a380f108170abc00d423981e2083c00d813709ea13dc11c83ad1076021c20590a5084a2f0482f88cb03820b2a212d0a509ee448c27a883b1e0e00741d6858f15d23d3483882cf1111102e07884f511a608e689180f109ee13d400d8ebb1b46007420586590cc2197c870842508f216242c382391c2d11e616f8393038a1652205c0f11fc603c450b43ff89923afa1c4c1f91e9908de15a84fc83f711bc808412d8cc24022078c20f003604dc078855f0ac2003c09686611a2a07ec1d48fd91d5e4374098806b05562c2448741fb80363d1c15583ad0cc20d7c5e081ff0b9e0a6c1e782670d3d04de2e98246825b03c400d812d0bbe3aec0668f4706d6059a096c01b0abe1584078800f0cc23aec0668f4709460dac1558bc10ba607fc52c83d70d3d03c62b0855f20f604dc1d0801b0cc2020409683a10102156c89180f0826f15842af81371f21059e0f185b6826f445c2ad88e5041e157c29a801b107204dc27f8f3b048e3e5c1af82d908aa0864170804907da119467b86b513ca15e45f8890a826f129488b855b11ca04dc85580e30726020209bc35b05b20b7c160828f063104b67a382ab046e0d7c23c40f191ca038e1af81fb05bd00f617880470559006e01e801b075a0ea450183ff02ce033445b874b049a18ec20588f7010e04dc09684f701c602dc24c80f107121a4c02448f7801e32c43328b431e8d102e00d83a902ce00f450188b7081518ee584863a916f00542918c611469059e00d8a0311ee00f41d083a9116e059c1d68395041e429c6aa8b2d146d23de47b803c9407006c1d4803d041e157c2b08a03001e199c51a912a961309cc1388bee946b033429182b71a6e2fd40d591631401280e2b0855f00360ea41d083ad072a) (ReplayFast.packedGroup 6 0x298c6358f130791017600790cc803300e4020800b0d16006486640398036017411e80390b160a8a01cc23d00ba002c01c824b0cca39c438b872d05671024332801b0b8627fc27e8ee5026231ec78f42af8172322a125c00b0082017400d8039047a08ec68c8f6106c222ea11dc71d1c8a1c6a01cc00b0082017411e80390cca102438b8087047627fc27e86010dde411446382ca807301742c2805d001612b42c5823d049609342c883cd055e0104005801b001e004401c82231dcd0abe2fd8c628497002c020858b049a12b400d871d1a323d841b083cd001e3b9c2c28039044504b611c8d55188e0d74125812c847b0174020800b047a0d647388ec90f0508f602e8041001608f211cc66504721c5a125c139049601fc2fe8b12847b0d647388c9f1a8e1e0c5058403027213e211cc40913fa44d4375823f0c01017602e89d8844f419438e4163818a16a2088c3611f6e003c3e5405d80ba04440b1801b0c5507ee2c7888882c701744ed411180ba01040058a1706b21c6c396865f0f060066509813900322c7a084c1e10b6d01764ec8041001601744eb8e7b1462330204bc2eb1dc6409c0eb81f3183e237c113405d9352017415789cd0016010412683b108720444358887f0e8e21ec6228163127a261c04b8387063a1c741a181fb021208e44ba8b931b0233fa11cc38f103907ee17082e51ee616244ba902703c2031416441098c861ac443f874710f6311415a84bb082211a46cc8d3716d9025e005805d055e09344e68041076210e408889870d6221ec515887514ea058c23a80870cea270c5e08ccb04720d0c1eb85bd03ce025c17082e51ee625d402382b2812f1ac443d8a2b1c0e11d443a8a75199624f4552887f0e8e311470e8097043a07ec1bb868306e207ac82d8b89064625d405c9050812f11d443a8a7519962a9443e8c1710e6297c5658abd0a8645548a781091a4208f404b80dd129e1cba1ebc93d0d6210e433a863d0c861c5c15a82e105ca3dcc4ba80471dc6454481342398e3a2d5411c431d903a006c18e8a0b0a52149c37781e321a20b2c05990f8876319d43368cc10e390e3e0f08cab183d0e1e40e84ff14161bac7298178863b116c27a42b590fe1d1c43a8a7503f621fc3a3819f18be0422157c01b00ba01041ac86750016285c69782ae85130a2427e42af866e3a645558133027608e47f981c30557098c12440978ae2025a144c13b1ea1083e1db820e844b365455286810cfe106410e412d86ba1c7202ec00b18b6275c02e89d8821321f460b887314be150c69081750afd01762c180410016017417382e5025a0d844ba8ae902123b7a096c2e10e3a19a483b8fa505b203a44a8405d803604b40058c5b0082089483d8361130e266402e8fa512ea2b044af822f81d2439202ec6b510e6297c11783610e3a18f40b8887f0e8e21ec622887514ea0d1446689a913863e944ba8ecd14ca182448981a51c360172117c037006639cc47c422580361ad443f874710f62a7c43a8a75025a002c02086690e3a0d0c7408987133204244ba88cd1352270c1538cff158211d470e8ccb06460c944af875705da1d3c16281c915b104266bd8c5b00362ba477181092122075c427808282132ba40fc8e5d183e0bac03d810911be0892107c53f1b1d058e01b8033173e23e2096c00b0082285c1ac86690f0604e455540f18cd241ea020c01b02c60104005835f0e361c74330872c808303c4117800b041e01044d68085011240241af86670cd63b0c1268f131dce0a24211883b071e298c07683ed1f2a0122078c00b1032002c09680f08513022420780e30101091e27f8490847717d46c540f181120214005822f04760d7c8048ec31e263b9c41d842301e21ac443d8a2b1faa2734804863d06be16ec1d98a6301da3e5473e423b808226a2117c041164e0d6c117866118fa26a2117c22f04750106005812d00162064005804101e202248048ecf1f3508f6358887514ea2a9470d8b5304ba09645c2423b80160d6c7cd404180160104107c661145d010611d858513ae006c25480f1045e0a8c11d800b049a0224358887b153e083c0e481e103c625d4505835f05ca0a9c10984f520e2010410c842307d9083e10780890016443c1ca883b192205e211dc00b103208ea0fdcaa503f627da11dc0f109520214044800b20122f04761835f04730b5c75082de845f0d6c11782931d3108be00590088447108c7e5420f8036002c8af900883f738740cece81043a1cd4192837082af0c9439a40f19ed6002e2b0855f0016156c7d0801b22b614d40788ecb0f06420c66940f18016157c2b0801116fa003c76f8d011066067438982de819729ec6ac402f8b1641ea005c02f0016006c031c58b01c9009e0198c368017006c2ad80cb004e00bc59382a30446006c2ad80cb005e2c9c15186b1003614d42ad8277005e2c9c06582a3004e43ec123800b01e2055c33a887510f621cc43e820f159629d45468a9f14be305c01b83b51a42035c0718cd7154a11d41af81fb1a36359c06b8f950b0a25e416f89c905ca079c66580631a1200b20abc6b120aa2ecc49288f110ea21cc43e820f14ea297c60b83b7171234848a7815681e31a6c4458abd04721ad2005c01b0a6a156c0178b2705460d7c45c892911ea26444cb899f12fa0ca436886b1001621d443d8abd076e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21cc536876a8f071e0c3e980391ab245a46aa8c4910fe1d1c2dc801100723b7c74b82ed1bb2340416f834322d235546ac82e5100a01046998b7e900b00e46ac91691aaa3b7c0088d0105be3a5c1a182ed158237623c1cecb0f0645a46aa86b110ea2a3400580130022003c4528ce68fa73c6c83d47cb88fa152c0a68c2b095d00e610180388f7f3a0c2a58cf0805f00bc758476b80260044007870915ee14d46578fa08e970be40854745934214544f446d1817e124235ec6d31cbe1c1234dc58b136d1a4e7d78ae88d1f16144db468b95421ac2341c93100162532337ca8d14ea1b3c23b8e4d0dbe123c12e8155083e1cec3b980c1014a1ee2331c6cf0006028c7a98dcd088b11141fb463b99ea22722e6c2ef0215103e03285308523416c2bd410b9b8628fc148810b099e32da0abc32702ad042e31d8a3f11020a4408590df1341042e6c68b65147e0a44803810b0b9a103c2a0898f0e92222c6328662881f2d9451f8291200e042c2e68535136225fc4ab8d6d05c625b40fc8c290b1616347a7840e8cc7042c5b288810522173429a8b8901720b2435e8c67058d17361488881147e18dc2c585cc8ba327a429d89bc8b9b277429d89b685232204148858b13310a466e18a3f0522173426789b08b9b042c3318a75105615ec2e8810b1b862d9414885cd0d9a319444586e306460b1c3378c0d0b16416a337ca75105613e40628dda8cc7042c6e18b6511020a442e686cd0c76198c31b82a301720b1c6c6832317f613e2331ceef12fd18ee2678dc28b9b133c4d742919b1a0a422b7cdab10190a462c1810b147e2d94440856f0b9a15ec0d3896712aa3bbc4a9858f05223e940fc8c2920ce0d5c7a78ede852315844448aa301720d0c14845cd9102160c51f810b0b9a18ae2c589dc8b9b20a4536882b151a1b343718af706460d0c1628c6f1bca2a8c0de85608adf12a44b2899f034e15ec4168c6515322e2474580b901ae0b241638ae90b1e220a2b4c8c3135d042e177888105de2d9451f85d1163613fc2c184850ad2042c614855b016a3e4a085c4850c6e0bbc58d90d702160b6c551856f03fe170e0c883628adf121431b82ef09fe0b6c55181ff175213da2b4c2ef16ca121431b8a3f0ba22c6c27f85830d7a156c2b4855f0972157465182da8ad313fc1778b65090a18dc35e84f68ac322240588b568abf0bbc4778ba91bca2a8c0fe90b5002e23922adcc2909ee13ec25c8459081514fe2a08af71496363a299cd3b00160ec629983b1132114ce1d88c7489f32e844ab44ef900627a485b8704830f05940c381a889db1b4c4db44dda17201aa25dc607104112b60f1806a8347141c0d142058b3a1a044a78253040a1e72242cc95137a14044cf447980b63db222dc5d90d8911564eb8597089f0bf46c68f28885337fc06886ef1a6e10961d484a688334124249440b832e0f5a1fdc99d090a0ec4248438788e20e1c32d84330d3d0fa64cf89af137a140458c43e194d21ac21ebc569001615ba1e6c4350a5d022e005808a85470ec41518490876311dc23a89a2870f0f0c23683ec863b1ac44f242b5937239e44d542b38a0208de29b82368547325428089bc85131dac4d8424b83ae07cc115423d853e0d146dc423790ea21cc43e8a7514be305c5c8800d0af20e547434229814a0554502411981a60bec26c8f450231089e23b89be825b02e43e78bed0205032e1638e9301a609c403540418026409201ccedf1a02032a00dcc4508ca31ca00cc35f0e35002e00c801b01ca162c00c801b01ca160c01c800b008221da078c5d9171501060208711003200e400d863701ca002c043858d081e3be458f40979b92432a020c03900163efa01cc0390032006c072804100162bac83d4039812e00e400c801b01ca010400587230e22175c7a583891db63b7486c40978032006c0728041001603c438e40398016006438f871b06c2006c00c80e500162edc331871f15d6010483d4019812e00e40968019081208da00cc12d003200e4020800b1aaa0d841138c7c843f17347464097812e006401c8041025a428454e859302764432096c01913b1025e00c8041001604b44ec40198072002c00c8097027b0f048754097847a002c01c8019104a31f404b8805056608a4126801b010e010476d824b14c63cac48d80ed05a20fec22783ed009204f427b8ee51e6e14cc31c816b043d04f60249045119604f46fd821f8d3e087c166424b904a31f440282b30452021c22b89ea8453021c1e5822907f63caa11ec0970032002c1ac8a170e3608e632f872c812f025c2c2800b0072006404b82390b12021c020823d167a246c1fd84051c2d08f601c83c1003108e650b845b0511025e00c80390016025c2048239046f0f0479540978036006401c800b1462021c0208237047a093443589eb08ae113c5a48a63123603b404b8e7c847b002c00c8039003601041ac8a1708b6117c27a8a631236282c29480ed01aa0f9211bc019007201041e5891b1f9100660058039008201741b0803918fa002c00c804100ba089e07a8a63077e164c2fd9107195d03ae0758d26803300e4005804100ba03d453183b3046e31f4113801b047a18f400c82d905c21ad443a8a6b151a1a6a113c00b0072010402e8237047a089a11bc195032208dc531423d8016010401c805d18fa39ec3368f870b9a) (ReplayFast.packedGroup 6 0x240e2b18f0291ef1994333800e91eb0d0c70641119ec20442477c53b13251c962f4872491cb0d244c040b7816e01fa330c71903321c5a077c00f07ae198451c403b81de00ea392c7251731237e4c386d7136d089e11389a091a70be416348cb866e393c18f80b302ba10aa463c3bf09a227b2461c7b9036e170245fc54b197922ee1a28347064a3e7245bc349002633bc6dc43cd8dee0f3437a4839867e20e231dc63b197921167698ed1108a003a454c0cf1ac5229673384e491471bcc67986f49107033c78e4877801614ba064c0c900fd21c623083d6895b12b416246578b5e1292061c105020e028406146558caa195c007486b85ea33f46a58b0d1a7919fe320908d0cfd21a62c58f2890c7079c5d6484f9d220b04250843109451e361aa8e4087bb021c7f2438f95fe0e3c7ba89a0871f0be463b8097090e0e3c65b810b01c90e3e17c8c77136211d424385ef07ba03944ea89bf0a020bf44b381a7071e15ec4e5882d18ca1e3424743dd812e042e0858d8d0bde2ba47d281f900f606540ee83631cda0a641ee85ce8f1b2a64392871f109e0bcc4f184df18ee26ac6a282fd01ae258416c81a7068615ec572878c909f1c7c42582f318ca11dc2488399004a137c4278869199a218a434c9190ece029439b82b910c7025c4c7484f98ca11dc24880b9129a0e6c0128b9d1572136c4b382c9017e07245e9875690970e641cd8025179e11dc3698afb0c7e2c0c3b391110e0a06dc44b87b11b9a13840568443198d0816304820490834214008483d8c7e2dba3f0c43b0fc120e663486f49067159400748258c2e26da02fc05f144601fa410d01d07c513be27789d2903f0bbc74b8085032a08046f2481d848a0c7a1a7c64b069e1c1a40ac5051027372c6424807a18e2792138c27103c91efe4b389590f7e255a2d1c6df13d1020e2d188c481030f14263407f80fe020c040800e900b142c4d0465d8cba196c00747c98a9626f23c1c00b134518be4f28be913cd17f61768cfc8acf0bac77f8be116290e261af83610712003a219c793110906360238d0301da2f1c0c68ed683571c14142870882df0bcc4ba40d586c2003a058c1ab02dd025e19b809708660cdc3c187c90e3e025c19580d5100a18bc1a188150162005488983d50192280458a831f103a01ac213842d0b7217f42b382ef18ee3ca23c6c70b100e1c222b3ccb70ace0ec43c6884b148a2eac0f384630766315c25748058656025c00a8805102616141ea4813866e025c05987f087ab0cdc18f90e700ca207206ac32b0f921c9438f8783066e035440285830b0a25744ea8997136a418c0d385010a761b4c2bd882b10521ec45368dcd1c4a1c2a06ac0d5012e0cac00a87c90e3e1e0c19b8813102a02e488980c9063e20748738a010b162c544ae89d5132e26d427f81a708ee14ec1ea481d80d2099c2978b14902b0cac04b8015066e228c03480650a5e3eea409c097019a2b0c86b40d581aa3e344d3478d9362268c3698cb71322140427c8aaf1051035606a878d100b025c3e48337019a2fbc16381e30d7e2f84250478d866e1e0c04b80d5002a0bbc16282c703c6444c2c290e681ab1f2438f832b196e025c3928783066e18bc1a180d5137e259c23e81a708662684280857b105a0bbc6328a288657025c00b80150f921c7c19a880514463abc75d832b1a2918be04b8015066e2aac05983e51145035665b809f08660bbc16380d517b510ce06687f085ab0a9c171820a81ab0ec417f80d5136a0bbc16a8ae9058a0b1c5ff8fea81ab1b4c73f8899112e227444f8a990f62305c3a384af0962035c06a89551336265c7b48ae912d5035668d85011dd2453c27284e1087a04941c1878d0fd20eea04bc7c90e4a1e0c19b8097162a10cc31782ef058e03548898c690bee0c7a403c6d30c7e26e2317c807012e2c54317861d066e10cc3c1911321ce0bbc6fa4807866e1fc617782c68867025c58a87c9066e10cc54d862d01a6032c72786bf0b6a129a219c7f1012e13543e48b150e4a201c31a8433093d201e84f8a008ffb13546d647f1812e2c5419b806905de032a04bc7c90e3e1e0c19b8805117e025c5f0826316e5025e04b81bf04c622a43fe85870fe11ff645480d50b0e228a3e4c3370dee1ff43e4800b100b148c19a47fd866e1bd437b8435007200543f88ca100d6379c0598f428fe301940b588a28f930cdc37a86f7086a00e445f826717c201ac04b816b037e228a3c1c33705f60b1c06280cf1bfa18dc162842b05fa31445ff442b866e10aa22ac45513891dae4c98b89134510ae7af8e9887a7132c1e285d70ca2017648b842a808329b43c98e2880730cdc37a86f714a22a6c31781611b92076c873402f8c0a3212009c53b1979004619e86f4801f00bc76f8d0116be004c007801122d2355401c8d5905ca1e0c7d486b910e629b483d876b0d9a1b4c36a88630ffa204c1e98fa100ba14d4385863f0082185c8298b1487a70044009800f09520f4c43480391ab245a46aa87831f521dac17286b910f628ac48386d510261b4c3fe86cd10c61a9c4398a6d20f621f460b887514ea1fc43e48edf1a020f5c2a0870b0c7e010416f86171e5e1be427f8ec50fa744ec24743d38026003c00887831f521dac36a88130da61ff4366886320f60f4c1eb91348ed745a46aa80391ab20b943c18fa90d72)) (q (ReplayFast.packedGroup 6 0x11fc0554a5789fe2a4a23fc2d303ee26a436c82ad167a36344ec86b510e629b452f800d136e002c4ee8ffb15ee0d0c87240ab876607dc4d486d9055a2cf44ba83d913b21ad4439887d157a297c5628c17001a2c5c4db800b13ba3fec2a08a11186a12d425789c319ae00cc055847f0c22183c0308059225216aa1ecc5cd11ad0b4e0fb89a90db20ab459e88d705a60ecc1ec85cd13b10f6606b86b51c5e21cc23e8a5f136e12d40058fe885a7163c169858d00750b4e46b85d3055a19742e78a5905a607ea0fbc58f16920f1469c895f14ae131c26189990a6a133c0fb89d8855b180c46b82eb007f07e47a785d318de30a40ca800f0cba0a34156803f07b21a7a5abc55d0ab2003a5aac6d9167a2a4a5a4c58d01e52d0e4e186111b351cc64e183950b5515562aa8730967b25d459e82e120560b9440489d881d3034426c80e8967b25d4171895e965b174c237869c964f2c9c0c78014964f41740c78016962707641654b0f8af215ec20d8b5a94c72c3c3248e3e8aa315441a68708840b0ecc00641a994c6081208cc5cd040903a608a811917ee03a40d44b1185de07f416b8a45161b065407b4b0b8b2601fa584c5471ba92c162c580b495d714ec6118aea840b08142c2898695e316a43f1c5890b0e01fa102c2051eea1f8a25ec4d515ad11e625e84791c5923d617783348fc73ca44c3420592fa03944c087e3131e32ec47a89530a0214ec0d3857b105229b41028a2e931314ec2808477107a2264632884b091d23d647a87e310d523d63f1898f130a03944be8cbb1302260c45a88f112fe152c26d82f5157220244b48989145e18fc1538899113622745e78c45182e44fc6fc86851476346c6da47e381ca26044be88f5131a142c572898505de2bc43918bbf111e305c5828ab90fc625a2582c4db099e254c617897e95e31b1c36284db099e17a44a9897f177e069c29b8d5291eb25f40728981130a260c23b85010e4a262438f88b5124a23c457f8af312d2254c0d382e3054e23d45ce8c650f52332c248848f017e02ec1cc8061005a0b5430481e91c1123d63e7882d06ee23d42bd4aeb997614ec5174a638b16261a46fca6311bd2b964c682a9001622aa493c6a710a33c5c49347eb889a09f43af47e3930e080c2dc8f288d87133c71d466396961e24270837f00e5081623b8725131a14143678675116a24942e68985040a200453a8c650f2620ac4458c3509c215e437186df082a10ec12e8dc4840b1c944c684770a0a123c36786750cc60814442888f0f26305c270857922760dfc21d839f873e323423542059306263423b8505091e392c36788b5124a23c437186df04ba055420f80590fc616242c3839f18a2027c0028c931b120812331c725131a11dc282848f1c96121c3678675116a249466583990fd60e8c7008b530f122d2c03987b11056225c6498f330d86374c4c7407388ee1b3c27284e10cc6049403983f68fd725f428584770cea222c442888f18ca1e4c60b8e4b091e0e6c42884e509c2028c0a48a3b0af2049421d846b0fd61e3a428c53b0a6e263c428897e95b7147c05f8bca958702e405b4a818d6a21d4546851d1502107c5fc4aafa26e40c2550c34d185929a63238f7094cb151c737857a8cdf29d43378e4a94c7002c823418d85e213440c64a598b1a163c4504a5180fe1292527c71f0e311aee8889156840b008435d405780ae081251fc6d9181d282636c8a0882173dd408542a3890e0a8a457cffd18f1208636c8fb48d1719cc77e45658df62082114c02104510d3e28a868a84eb064c13a413f8daa0d3a066c13521e901fe066807e825f04bc03f4129825201fa09ac13500fd03ce079807e818f031c03f40c5818a01fa09dc13b00fd02ce059807e813f027c03f4017802e04fa00ac015027d051600a814481ef005407b43c7915e15942b18ae1078d22be09e90c9078f0b6445790e282c717f40768d4b06c20d7c1e38fc51f3e1624100816300fd13161e084d1098928ee280914a947311dc284841718812066044808507ae206251bc53712b128d64de8537135d13be2e884ee945f1c1465e8ff094531ca4527445588aa2582511c0b91c95284e0d38964916f0a9c45b4a0b9812274a504c08d20a9239e4f490b715e104c6098807e85530aa4473898c940b11d404d442b82d62f8429180cd04c610aa4f6c6a70dbe2106244859a8e9712a429b874b20011ff66bc8e9e8feb0b6c0e28e9682a305440ac857a8e97002c4dc46c981a22e5a360c4d90d911aee27284e102920dfc502445598a211522adc4bd067228245f086f2897b1bdc2968ca087930bd42698d0313da0f2c1e481990fe90f2645783c9097a31aa0c4c0d103110cd626a8c02865706942bf41678e9617643948b8a816b02d4505833d02ce07747ff41678656059c3fe80e50ab60cd22afc33d0d821aec420455b85de163c5ab85c51e290cd63fe80490656059c39280e500160cd42ad8ddb21ae157c78a91130b96088c27e40b5816a1ff61958d8d01c9156e19580e50bae043205ac32b01ca1ff40b3801500160cd41778a130ac202d42ec855b14e5284e0058aa3148a3c2c5854a0385e638da4ffc1f90b9d059e19581668ffb433c195c7fd0656429468949fd93fa002c80e8097208d27f646f809712a127ae1ae800e92a323fc4ed491b89da277248bced912cd) (q (ReplayFast.packedGroup 6 0x31442f185850d26160c2c3858916360bbc74b84cf01ae22841d88cb70f7e0b1c51783231132227c54c874709620ad467d896c8b9f446c2e7484f909e00ba2e7c62b0b9d22060688dfd09460ea4748423d905a20d454c8747001a092c73c823d2231213e55a888a82331c944f489a114ea2a343a481190c6e26fc7268a611c95208605c87f08cc3069c17181048b9f3ca44ee45cb944a1b8a265c593109e01fc16543c3a14627021b0c31906ae0d54007416f81b603644fc401b8996006c0b7866100bb0e2483a401b92ea173c36c8661227a173c4eb86d902de198431e8d8d009201741ac835f06c2003c2c183c31e9a40ac16788810d8a20841118713111a006c231405d82de18f43308d8d00921c6438e858300ba296486b405d85be0b642e586bf00b9173e0b786610c7a132c2e789da8cf336344b2899f090a0fa4416883518ca1d1c5c480b90fe20c8c67d89790cc70e247d2456f8ade363a306c0c5016d173e5db8a4f0e3e0d7c0cc86c5001e0b3c22e85ce8b5f0bbc5ea44cb8d2627720b7c9d70d262cb40b789db0cc245120b7c9cd099619843e2816e8997198426587c512bd132e34989d7165a002c47d80f90996069c31e8ed50af505be4eb895f0d262cb400588fb0996416c4db866113fa2d441309061112216042bd87470cf614dc43789a902de31dc4ba44cb93ae1a4c596800b136e20ac546802f138620d43a3895f11f627f42d7867909962d44830886f15e225d2265c9d70cc21a4c596800b11f6190c4168a9910562a344db802f138627f42d7860d0c161ec4632893d119a190417f8a4b1352132c4cc84770746392c2478d9b16a614f43314a4b801626dc73c82ef06b2337a2d7c9fd0dbd132e54584cb109e132c3f184a30b5e0b2a349c69313ad283e5508a4b01391a4e34986fb0cc244f2349c66104c21a4a373c2f50d811a4e8318d8d016a26dc4cc906313fa257c82d853b0a0215ec414883514da1d1c04b906f20861a4c7b4897488332b2c53a84190b3d19862af85d720c5157e4ee86e70e3e2bcc373871f15fe157c2f189c28abf1b9c31e8bb70e3e283c0ba86610b2e175c1778ad709aa157c63881e5104603dc52240e985f603a2596cdd113a91b9e4eb85e32056175c4ed906313ba270c00589b7005e222c4488b9d0e8e16740e482ef059202e45b983230bde25d44fe82a710de257c36489990dce2b3c4d44b1f93e62fe2279c59109e52a2685b89d2906720cc2c983431512017a279c59300be04ec3c684fb1bde003c78584f2954f03b43fa4a6181722892031c4cb209e132c0318c94944b0c8c3f849ff93fe321c27b84fb08b2003a4ffc139144927ae2ed8b4491af0b240f18aa7058d20f641e8bd115f521761fb84e08c8b1b4c322854f159920ce5b385930806148427d880b8b2204ea32bc80b067b2f8419e86569017202c54d80d3067e12942da82ca90171f8c25283af056d18b6316865797c2078c3f182ca8c5b2c5454d862d01a6195c19d465d8a6e339473c465b8e2e1c641ad81748bab161c079455382ba2c9a1fcc64307f11536302808c853f142c3a441118cbe27ac38d40ab91ae04444ec80ab1016257a130c4d5163502ae08889d911ae02ac4cc84d522cd02ae08889d90156133c8b388d6815709844ee811113b202ac24380e5136e11dc28589fd1352152c0d3857b10560bbc5d742618222276446b87230bd22e62088c65b0221092e23e854d01b612c2088c55304c2044436c85d510ea0a7c4ee800b136e23344af83bd049626621dec50b0cdd0986130806d00de01c45a1424b8db204442ea8875151a0a7c4ee800b136e254446682610a0a05445aa890b13520c8c1258e4319ba321c21881610a61092e0ba8f0701d6003a088c8d70cb6257c32e824b0cba0a7c4ee800b136e141432d895f05ee011c46b85ed007a0d64088890b08de222c1f88a9907660f0400689a884970bdc02385ed007a092c117800f05b211bc88a83bd07e1197614f89dd001626dc282865b12be011c46b85ed09ae13444cc89a9046e1ac232dc29f13ba002c4db8505176614f414f89dd001626dc2828553119a098446b867505ce069c5d986b50a7221f443f8b43182e1d1c0378581124637120c4c2f70311154e36c829f13ba002c4a8832f136e1444548429f853e1b34358887314da440c43a8a8d04c2310c2e385528bab2cf435945c7869a326a2a9d14116850a0e2e082830b7511fe1768dfc87b32174371430383262aa20a8c5370a0a0542169c477175d054643a887310fa2a3452f8c170dc609740a841758ac620ca0a8c7b108fa12c40a8857b102e1ee4272817501522d4c1818fbc855b022c34e429f81562732130c60f138507de2ea89fe8157235c30185d3055a02ac044865b165a11bc34f83d90db2276459e86b510ea2a340fb89dd001626dc158850504c209ac3b0890a83ef1b6437d87268157163446b85d3015607dc32e85c7001d07de46b85d30b1e1b641568b3d0b9a276416986b510e629b423f80cd10ea2a340b881f713521b641568b3d12ea242c36e829f13ba002c53089b6853f21d4546890b08421b7446f887f0e8e21cc5368987197a0d242a9875306e20a7c5a1447f86860d5c1b082cf11be277462785ce85a71b6446b85cd13b20b4c0fb89a9055a2cf416c834303320d840c889dd1e7a2c7c4db40ab8766) (ReplayFast.packedGroup 6 0x3fc49082f301fe24840258c77128901c62ec805c80df0cf425283af1a6e0b2a036c1e10589013e097806a809b0f44263404b8096084440b80930122025443e887f182e1d1c2bf915306ee0c8c1a1847f0bfa24a44968ee90d05012e07f89210422023c048891d0b86247407f892105d60844047807100de01b40278091009601343cc8b811a0e1adc3cf887510f621f44968acb14562b14083810501420df23cfc21101fe023c037804f0122012c35b887510f621f45658a2b158a041c06180b90eda1dcc164879f0fae07242cf839d000a0ed40f785c08f332474108808f0122205c43a887b10fa2b2c5158ac5182e041c08280bb06fa24b466b87778a6e1a0e2a0868286fb01b4037804d00e2012c02780ff1242035c5748d070952038453d87770ef6079c3cc87d90b820ee4002837d03a2167a40bc2110d69170e49a85a901722b1a25ecad5020908462e1894d001612f44a082e7123a205c49685fd1a960d7c8648fc5146234142428210902f170c3418091012a14dc43045c3812202542e188651259170e07f892105ce24746a582e1112607d42fe83430df6024404a893d0d6221cc43e8a6d182e2a142bf8817126214d427f805f0b8613da25ec6b105ce2474048809510fa305c2bf88170a6a228c34185010a6e12f2451c87b188a365431f893d0b1624e2432c54110c32b742bf44bd9aea24a2108cadd102d03fe10880ff128a0b94529421181fe25141728d31039203fc4a282e5011e02443598abb10fa0c8c56282cb058a02e41768b6481ff03fc4a48211129a1c7c00586830e4a25040498091012a12f431e801b149e2edc29a88651252140443086030dea228c0348a330c020c4478f486581fe2524108894d097a1c9400d871f08f112f607f89490422253438f86830e4a25046ca8865182e249425e8928924b024404a85010b01216e29d83e2842301b4037804d00e2012c0278b811a0e03fc4a48725128218fc6ca885b14da217c5e78afb03ce025c6f2892506861b5438340ff970203fc108892d12821b64036806f009a01c4025804f1a0e2e1c4988683001603943398a2912692e1e0498091012a141429b88610c0a24f42c2893484230bbc07f894100da01bc02680710096013c5c08d07042225343398cb31269084637d868301fe25045c3882b105e2a34622802f126a03fc1084b878df61a0c28288168423250404980950d0a161400d40ff81fe0b841718b8681ff2e0410180ff22a63a041918329068624945b98de5037a0804044828f06c103fe3e787a917da024c04780911a6208440e481e705de291416480d7017203fc5c3c80912392e06038806f00da013c025804d0b16366a5bec3a1093d0ad638f82b496cb041c48e4abb8d662aec8a94b5f937a32644d74b5da22a02da539c119044d07a66d981e90b82112c1dc45cf9caa15ea1c7c38f0a22143c3ad438f8dc61b7c197860f0eb504661c7811914e6173a1c7c5ef0b9d046626a85cf0bde133c26d838f12ce1d140b380e5196e44f45d0811910552d6e82e84c696ab266c302899493f3244446a89f89693002c47e438187021ee25a2c51115252d0e6a58e6919f92cb60ee82c9163f164403f4b0186522a4a55ac00b223528b606289e385ce259a426cd37058a0b2c17080b916021ad2233c4670a7215e21f5c1a301b21aea1e2c4d107d60fcc1e2808a895730e4642422793ce089c42684ab139628b44f183ad0e8a30e44d0908b0b45278e4e589e913c6279a516c9cb13d2279c1ca89e38d6221d454689e309fe1d143f1c7e30949278e36f85851ff512ae4f18227109a27a44f386b110ea21ec43e887f14ea2a346228ac5182e1d1c0468c85131e26fc55a8a2d18762e1437486a71ff60724191832f09562684836849089570e544a688dd1232445c162896705960b840d38bb30172160429a80790206105c255818300d208746ab4a2d8d6221fc3a3887d158a21cc52f887b188a21d456589e90e8a146428d851509fe0e544a688dd222e259c6d184a505ce069c4d880b9145a041c3ab874f0fbe01141ce8c730ae2365a55ac5f313cd213611389e313ba27a430285851395204619e8bf2844f089c88d89ca844f1cac11389a108f22772113c9e7044e263c7448ccd137e253446e89190d62140423b887510f621cc43e8c4114ea1ec45158c17073212444ee87a1109a0aec7e880070e661db43f68a3b102214dc29c8a4b13ee162c14189d4947714f451d4a4b8772110c22484e0909b279c113898f1d1233344df847719d11e8615c8794844f1cac4ee884d0ab61e844f3911b044e0b841738337058e259c06783cc844f21342ad89cb044e26845e580b90d6621d456583371c9e1bd40e486030b391e8627f89dd18da1bca2e5c73b0eae1e3c39b837f1c6513be3948adf1516121439488fb056a173c65b913d15e6175c48b85a514961e840d380b91aa6172c2774a8b81ca175c89e4a4b90d2275a512d13f0c960d2c75645b18c1e2c7c89644ef91b225e44e489e1137a274c54484ef08ee226444b889b173a31945e7876710961ec46228d830b6236cc24a84e509c2345c0e783830886029477a47a1851232dc3d08c13090a0ec444b8a8d11323194248899f132600bc4ca48fb900618dc15442b5856a412a3dfcb91072a15e48978d8e856b0ad42c280b4856b173c04b81a90daa)))) (q (q (ReplayFast.packedGroup 6 0x7245e94117890e1a3c4d98ab9099e268c1d88925150e26e434d89b512522e84841882d03520d6408b49298c0a069c4608543125220b442f888b0b020a8471a8e01065e1ce2494c605173a31942ce8b89039202e472e49259572133c65b86d91006121c1d882f9175e2e92490c63d1c41169e0d38bfc822306a42d381110e2d0c0e1ac871908c245845ec8197060519c67058ae71da21c5c338871a850f022404283d682d705ac19f82c6837306dc0dc8286923b164c58f46718ce2199406a491981e63a5a228c07f103e3c421d6c3ad07de0fcc2288218922b0354388871308c5235e46b83f68ce319c41b1442989aa10a457949138ac63c1a207c069081d24460eb8e5c8f4b0d643d28a20921b01fc250474b8e9626aa00cc3d70032003a46bc7bb0d8d133606882ed099a235a06ac35f01a924265d0895a920b09543bb4901843a0ddc3eb837891fb067c10e40dd8d06037437348f989ae129a478cd71136d23b674c898091d3161c2c480c49177160c83148a3801e0d5c7284893957e219605586de90c3279c52e89d486f70dec03f438f85b60b640f3838e8543190c1504843827613ea419c1d903ba0bb488a8e9689d726b47fa8537001626ea241c4eb09ce120c28385c2902f06940cf8e6309d91efe60b87be8127016404948138e5e1a821c7c343071d1c3634184ec871f1c342de404b80960e3a309c04b13f1172e025861287d7012c1f540318062012c2e543bd80960ef211ec04b047905be018804b02dd203e018804b161d0fe6018804b07f11fae02580310fd51f660258031155d19be025866e80af012c02b41578096055a3ebc031117512ee02584ba845300c402582288d7b00c402586bc8f97012c01887ca8f9300c40258e088f3b012c3ce419d80620672112c0310449009e0258026890300c424046bb80961aea3e1c04b1a111e1e0188786843b00c4025821c8f3f00c47e8479780621e5a278c031009613c23ccc04b0062450a08fc0310096047a345c04b0d1502be018804b015d1dfe018804b1dd91dde02587c28ec7012c0188e56829b00c4025814c890700c4241475f809600c4707475b80623842030c031009601822b5c04b006215aa016c04b006200b23acc04b1bbd1d5e0188d428eab00c4686473d8096343a39dc04b006234aa1cbc03100960e5a39cc03112251cde018804b1ab5001e01880068e6b00c439c473380621cca397c0310e6d1b9e018872e8d8f00c402589f68d4300c402587628d07012c018875e8ce700c4025873c8cc300c4025875880ef00c402580768bcb012c39d45d980961d6a02cc04b00b1170e02587568b63012c39a44ed80962d4a25ec04b00621b34556854b0a161c240d585510e7a1fdc25e8a191b1e15bc40683990d7912f602580310a96142c36683b50b620fdc40984e10c221e4444784f0882b282436f4401973a167a1f0c6a11f5a0ac21e9c2db161a0b5a1e4c3371bd60f32108c4cf0d8d044e1088ae4821b0314073811281170704062858703c9018e06282c6806b1fb41dd4033880e13b2018c031122200d447682e5006612f44744033806623e40318d39120900de0e486c8806700c40198910806b018c4828ae90062244401a8031122203b447c80338d6221cc52f8032806b23a417384bc806300c452f803511f200ce0198037096a39e42a0808a80631dfc03189050bae00c40198d8d05de23a433088ed00ba059c04b810a81172d2448c403580c624145eb80350e4a018c48284cf0bae2f545018e8507a6043201ac035121a018c2e68904806b10542008901122a181433a8063120a00d40188729001623f4642888b0f522eb417183c911d1018e1f0806301162b7c47c457d94aa05d225ec0310066069c25e406380c60f864888035006e0f8220acbcd11d9018e20a8035006e15f448689090b821c9448a8919011623e42dc884314562a3444d85c311e232f400987490a6a23f40318d1d1635170e39289150d9a022c47c85b90b2616442e188fd0a761c241a180f31545170e0728833027601fc2908d4f1e8d15f620a89190802240401a86730c7e2bec48a8a2b012e226c61e88f0882b10044808035006e002c38f872311fa2454486802f11162f3c2e044018b0a24221e3c5e5220a0be40f08af1078e3fba004c1e1001216da0a5c04b0d9e141464286e309c2139412e84150296184a045c08b11fa11f46be408b806600dc0058919011624442a08c4a811716e4072800b1232022c2a08401153220b444c89090dce23a465e81a7035215ec27f84f28803002c48c8541006600dc25a408b8116244420085e91219100601b80350b8228ac44d8d7d0d4e11f447e800b1a822462045c5b90d5e022c47e847d101e371a146c5d316820a3454b437d8a022642098c131016d09161758ae914b20b1a108c8ab0dae26f2095c35d063631fc2c88134820b091411f81350256100403540ff810e0d82050c9b90e4a26ea04ac7c9135d024e3fb83f681231474664401f8096007c6d78044811f012c00f80310ea9012e02589451702023c49880a101c9023e0498949011e24b4025894501fe2484048809509be1b3c3bb85050afa20b44158c65151a3dd449486e314c20a8a049c09300962514050c0ff1eea2482049c9290096251404b8b8101ca24c439280ff124202442808aeb22da2532047c04b128a) (q (ReplayFast.packedGroup 6 0x36c0d086d9090e23ec28a838f1132225c6328a8d0dc60c8c3f880b90922162c80a438f8342121c36c80db0032046447d80fb8e0a162c34940db8db2121c2778487034203941d8811905de006436c88fb01b6068400c85150db20a2417e89171b761b64144848701ca0ec40508019023223ec28a901f16ee0d0c55180d71a8a03ec1e141a18db2068208bc0a302920492077c57b034e0ef206dc5150db216141d58564812b02542e68117133e03bc07280a108ee02542f488fb206a27244f484850ba219e44d780fb01b6286c7454095822e03bc2778bcd022e02540778a8a81b7227460b8899022e267c06d857b09b636f44b240fb901a2a6453a8899172212441cc86bc81b7226406d889c812b26bc04a80ef014227a45b78493151102564d780ef13d2226454c8b5f012a0edc4e9858b13b5025681a89c9022e267c4d780ef0142226463281b911f63acc4f4809501fa227460b889b188a2e744f088d901f616c4304838f13a6124c5c989790a0215ec39486cb1425124e2c5801a81f740d44e48117133e26bc07780a1113231940dc88fb1d6627a404a80fd15322d7c44d8c45173a27843f380fb0c120e3c1dd83990b350e3e4f089e911b242dc02b883c83730e6c2848b9081fb225c3d8889918ca1434248814909c903ee4d780ef014227a444c8a991d06035c44f87471136025408b8eb313c223ec4cf90351392236407d838f12c903ee6328a0f01b20874363864706961d9c0dc87c9092603f407d8376871f03bc08b88fb05ea0e3c6c689d2871f27a485b838e87d315440d586c6875b3a542ca411789aa459c08b42618f0a08963418d2c822f03bc08b80ef22d61ca473b40ef8abe16bc0778c510c66157c11284d51eea01241d6422581de31444d78633001628d4509899f07d220b46328a9905de0a8c6908df50172035c104c5a91d2d03be2af89db04121c8c4238ae70ca61c64143819901de11bc54386a28413157c2d7855f04c2157c31987c512ca26bc4e9800b014211f44ed8a35142627841128641139223644cf83e9105a20d46328a990e8e0a8c6658d2104123ca405c80bf043a03f452088d2844b272431989d313c2157c00580a1044a182430386710cf21f144b28261135e28d446c8485133e31641db83b5174220b46328a99179e0a8c10480bf01761aea33cc55f0b5d19c62af800b014211f42d789ae844b278437d8671099e135429982248ce3157c58d42258c66274c4d7800b146a028426a84db18b212144cf8965076e2e84416882f18ca2a6462282a3041202fc11246339b1a157c130855f0c661c8c36189af1426278400586788c67157c5cc45bf88160b622bac1bd0401157e4ed85d70bde178c794423d90521e8411e45538e462a5a0d8c2870e3900662af8585126232dc0d8863300321c8c3a582a701421b3c29a8cd50c0a154c36f888d112231143a38b9318e618f438e83430aea08b41ba4553836218cc49880a10d9e006465b87230e96335436c853509fe32542b485530c7a1c741a185bf0f7e0b841718a3701a21b0407484d9141916fe498822d196d154e49880a1036218cc3678019196e1c8c3a582a7045a3012183c15f164d06c649881b119aa16142af41b19262028400c8cb70e4606c40e48537109e26aa0e8c1d10fe108b619183290fe206a40e8c3591442154c55141b19262028429b892d0ce2165c101893101421b3c00c8cb70e461b6429a89ab0ad214f429c822d0c0a213c445888d110a2e745e78c450f7a1e4c15086a10f361fa45b98e5d064605a449a81d1000a06cc4a781b1060e18f42df838514950c1e50b871d03520d0c18349358db2093c103900b068124c600580190db21ca4498855f0b9a4592498cf7501ca24b62c5855e8fb73c4445047178f1a003a00cc019173119c612689a68c6709344b6455f935209362a085370232002c0504019803217a465b85350abe175c126455f8232150465b86d90c6e18cc2c5855f051118ce7fc81188abf1b6451440198a6a002c05085371e5a006400580a10a6e14d43a581a90df6175c2f185ef134a25b430286710abe18ca00cc00b014214dc29a871b0e2e0d74763801881bb1ac443e8c1710f617cc13c913b073a03743ed4929999a32ec4c741438a562f842918f5b02864222454c2f10f07445416d4189808e0bdc454818884d317643db422d935e26944d58289005e1e0a115c22b04d208b2472c53b0a6a32e46b989928ba70cb44918ca8851b174c32c828d0d4520de05086b113750c0e5ff876082231c8c17f830302211efe30282a71cc903fe16382c517fe0c7c07f911302ba005400b80c4822f1ca466c40f18b2626da06dcc6515321efa050c0a10d1e1a6c79489b681431a6c4da80f122da03c435780a1023218fc06d883714da30f404b81a881b71abc07880a1023218fc7ba899301b6145c34789b311820be404b8c770352239465d83b1196e30f449d8ef3112e226c15c82bb188a106402b87c881e33dd424280db81b63dd44c940db81b60bf44ac40db822e26f404b82f901b603c4492c71f0215036e17c892501b6045c4de84a922da32da06dc9b5022e26f404b81a901b6226457f871f197a046206dc6af022e26f4050868f13660be406d892598ee268a06dcbcf153231945ce88c108ea2e445c48d21199629341cc80b9017602fc06d82c90d76) (ReplayFast.packedGroup 6 0x7c359887515960dec06887f106460b2c0e481e50b3e103c5b547f186f602844dd8693137a1afc54986dd89fe448a1bdc0a113761a4c4de86bf003e25bc359887f0e8e03c44df895906f62a446548cfb10de13fc30189b713720a74329872f121e1fca1bdc693137a02844dd86bf003e25bc359887f0e8e069c2e98875159603c424388c106460cbc3f885190dba170c5c2859b0fbe0724165837b07391fc6359887f0e8e069c2e9887d182e30445d88d49087f160402c843f1255007e34989bd0d7e02844dd88c10c6621d443e8a8d182e007c60886df0dc638043078323065e01643ff87db12b21fbe0d385ce8fb70344828401f8d2626f405089bb0c6621fc3a3887d158a080c35f84ff0a3614643ed8395094a02e40688959034e041c2e9801e8fb718cc43a8acb0b36181430888c10a3614642d887b50c6621fc3a388751596080c35f859b0b3e1b740e48b95186219aa349c0a113761f6c17282e712de256434987f08fb702844dd8597137e3f1c4dc86b310ea21ec43e887f159631145628c170e8e032c4c087ef05d61fc44ac81a710220b1472e83230fb62c8c1b94811839207040ee859f136e2f841ca87f38b2229423f8c6c901a207240ee859f17c22daa3f7c0a1137623044b7856712b21b2406882ed21a9159e15381a7158233ec19187d70d0e2da42c0430195820c0467d40cb8d363f1c19b87611442032c5ff8e4f1c0a04ac13a40cb8196159a3edc0b901a22dd44ac47c5a2760e72188c6530e420c4438c45ff8b2616442ff845908ae2d6c18f449f89fe127c24247bf8ec2285c1218174828714b40a147a782be00523c2c19311d51e0e3908a968f03160c44a47698b1a1e0a3afc181030a3482065c33705d6032c30f89b68e5f2df4486464d8ce619321fec2ed1556444c727436186c20c1e1838320823b0a64082c19908c2003a027c243047e041400783fd023a013a319c6bf0c651c8e30785b08e2b0f0423146f1918e0ec2349ca1d0d251afe05089bb0d7e0b944b746cb95fa20da35fc6cb1366078405089bb0d7e264c36c84850b52307c05c83230d622a4443a86a714291b2e05089bb0d7e264c36c848505c22304358887510e621f45468a5f182e0b9c3a48e0112b2260436586050c1e26e437886e310060d643c085fd05b214d46c889a28de30cbc1b680590ffe173a365c6b110ea2a3453a8acb069e2e144f6832303922c1a35fc0a11376062417389588d7b298c3ec418989ae062489146bb96762e2226dc1e109b51a8e11789588d27028459789ba8cf30c1c18c45b39182369c2d943e18e420f8438c8653136d0f8605089bb0e4219c406a871508a63f6c7b284ff1766256417686f10d3a17b41f046719cf628c406a466b834e2562334c8c104b613b405089bb0b32121c35a887514ea1d5464a848e8c67028435a89ba8ba31ad443986cd01362a04386435380ee0d4a2d9c7390afd16be1d788108acb16cc518431186ba0d6c007865f0c2e28c422c860106221bd222ec78b022d0f564818aed001e05d46f841f798b6196454b81f708ba03521e4c337079a0f246e48161037e0f5201ccf65001600e419b8b7f079a1bc41e48dc905ee2ffa2afc6df0dc60e8c12e841f0b9505de1b8817706f114262fe899089b723a416444d38cce05d202fc59300bd133e43e8c1710e629b453244558e82391c5c243df834a2ff21e5c5511ba61a0a1e1c72f0fe502762a58a4314be1e4c3af913f120e027427083b511ad07ee2c7858d018a07ea0e8c54b14da1e4c04d83e909ca1e2c09241158e5e333a06dc57909f211945c68d8e80bb04546c6811501b601740e883ab9f9e05d20e8c0db022a01741d581d10e390eae334866b071f087c00741d181aa05ce1e58faf098d017608a80db0016028428a805d1c9a0c8c0e8858b1215017628a888f182e006427c857908ca036c44581150016028423b8c65091e0e5454c8d8f0766175c02e8f30822b036c00580a10d9e11dc28a8115003211541d58723071e0f0c445888d110a223c6328a990f26305c24884e50af613e41e38467014605cc6de8d21004e25744ad860504f10f0e1c783ab01b61c8c00580a10d9e14545df8e4d064607421c7c38f07561afc22a811501b6002c05084871bea0f0c7268323058e0af474b881f0fb50f0e2cb83ab01b61c8c08a80190016028428a888b111e319460b83c707860f7a1d5c2ef01b61154243851515fe1b142f185e918e208b40e483aa88ab136c1c743df8d9e11dc28a8e4d111622144478c650f26305c24784e108ce44ec1bf8cd0871f0e3c06d822d801608b21e1c323003214545d08f0510422e221c7c515022a00641c780db00160284726888f182e0f0c1e3cba108a90f0e06d800b0142045400c86cf08ee145472688850f2613844478c1711163194247846722760dfc0d087ef0ed90e3e7b780da822b036c2678f6f01b6133c08a838f001614542438ab905de31c40e4822d07573ca451f411585ea1e9c26980ed159e0f7c08a438f98a2036c24383c705de37d41b3c5871231036e36c848711f6046406d80a105de14ec28a80ef0e1206ac2a8838f105615ec69283670d4239343b881a0871f11dc28a8bae81df145444c8897113a319460b876901dd068623b888b110a223c6328793182e12442728ba11a36028c06040db81b6121c2e680e481b7))) (q (ReplayFast.packedGroup 6 0x3b42dc87f4846b352c0f380ed014226ec57489b5163a2d8a118c209030626f405089bb003e1bec24386b510e6133c5368cbd196e08c44d988e510e629b465e8c3d10fe1d1c1a488c1034e2dec1bb8325064e1fac6a484ec84630cf46d24209830626f405089bb003e0d2455980a11376073c1938325064613fc1a488c10a8e15cc35a887510e621fc5658a6d0e8e30f41bb87eb09da108420e88f10b3626ca0e7c34914fa384c65e4183803e0d2405089bb0d7e0ca470a8ab282fb0cf41d787e282ef16242c188e9222a0bb4104401f803e1a3c4d9412b8bfa035407685630989039e05089bb05ce1ae443f874710fa305c43d8c45034e02844dd88c1158233ec1a187d70afe248467c407983ce013e16f858720b900e619b88e90595007e027801f014226ec01c8959178a21f460b8875151a0b9c2cb89bf137a12143a48c11174221944c089b90a6a22c2027c01f132602844dd803912b22f1443f874710fa305c562887b1456069c17389bf1182013c19183371a6e0de41b98981082209ec1a183470d3626d403c89b919f60a944b782eb05b20b5c06b81e7020617042d980bf0eb101e61f085351cf5013e36c801f014226ec01c8959178a21fc3a3887d182e21d453a81a705ce26fc46080790c0611ec4918b7f0df226e427f8bb30b0226dc29a84650cfa0de41bb87d7068626043bb88ed063604ac1218c7f02aa23dc007804f0e2a1daa03cc01f132602844dd803912b22f1443f874710fa2b1443d8c4510ea2b2c0d382e7137e230407389b902ee07245ac82cb0172040c06b859b07360e640be83b108ea12245d9853500f2060c0408557136a209c150867282fb1ee45e581b30152145c030879c82ef028478c40e7904a2dfa01cc0a11376007c4c989bf01ce05f4358834f10ea21ec43f89bd188a1d1c11a8981066e168424582f712de05dc4dc8721007105de05089bb11820a9c5c98c7319fe0de40bb82850686069447687390462073c12f448b8142122c4dd466985da0d644418a21164e0b622d0c0a113760b84245c943058908d6073801f132602844dd817d069e26f4358887f0e8e21cc52f887b1456311443a8a75159626fc460869b048e26d44dc859b170a19fc150839b073207245cb80b909160b944b7818d046a268c3b587a10f72145c3ce82bb054a1ccc34386c70aee1d7c1ba448b918202844dd801f1326039c0be86b110ea2b2c439887f0e8e0d3c4de89bf0d3626d45c281c9172e02e42cd8399073621ec622824713720a84515867f05da29d424586ab05720aec4fd80eb0e66145c27686c7054a05da245c9bf0d3626d4176801f132602844dd86b110f628ac43a89f10f72268c11a8aa682fb26fc0be847b8c0610443078607137a26e469b8b7e82fb26fc00f899301ce02844dd86b110ea21fc3a3817d09160ec423d86ab0f5e23042d083730e82205c184898106b217f22d0c3430bf9122e0be801f014226ec4c986b110fe1d1c4398a5f10f628ac43a8a7501ce26fc1f7c0a11376332c460869b05da26d41f789a31a9617f40f3834301aa29741b983710e8210e40cf81a504fa1c321f7c69b136a02844dd8ccb1182293415183ef06860b6416b80d703ce34844908a5c87df0dc43a08e1d09da1a0c72d827d14b90a8e0cf875f06e5091e338853507c105f600f80a11376264c358887f0e8e21f460b887314be21ec515887514ea039c07c89bf11820b8435f82e5137a25bc34d89b502fa08d4665848f09221ee41cc90ff014a0cdc0c6898113461e84075914f149a1ccc3b687f90d8e03041a281a50b020dd433e85ce846b0ec46a580ed03ce07d47e2822993de131a0bec9bf014226ec35f89bd05c2007c4c986b110ea1ebc56588730c06230427f8517162a1f544c089b909761e2407584890eaa05f42cf40eb88321e8407540e7814226ec00f8993064600044de80e705ca25bc60f90510392075c05c86b1170a031443a86030de229d412386f881cf007c00089bd0646039c27f86f905460c941148235136d0a8e05089bb137a0c8c27f86f90c06007c4c985130a2e1ad443a8acb10e623043bb84ed054621043d042a3814226ec35a887310ea2b2c460859b01d70e643cf40e7803e264c05089bb0d6a00044de89bf01d6039c208839b132602844dd86b510ea2b2c42681c90b3d03ae43e8c1710ea29d41918993064e055468d89810ed614d479384d101d612fc1e0800e81cf007c4c980a113761ad4439887500020c8c07c88c1021a0e6415187770b8613b43f480e709160dee3d0879e81cf264c05089bb0d6a21ec515887514ea23042488b890ed61d540d686f1018a039c8288d3512de07a44da42a3814226ec12c825d170508a64c0824f0b2e393c8288b28821b29d4565848f092e11ec06087730bca096412e85a0800303e405089bb1326230435f8c950d6a0cb4197887514ea2a3436f860f0b861dc4000848f2262125a000c0f90d7e02844dd8c110d6a21d454686df06f625bc17b832d11820cbc30780590ffe170c3b884ed10fa305c53a89b90db20e541cc85cf008e17b40cd8229035a000406082a309a204341df83ee84532a3436f860f0eaa1ee41148bca86f70cb4460832f0c1e01643ff85c30e9e02844dd86bf0d6a21f460b887b153e084c0e586688427173c021836f0425007e05089bb0b2e1a4c4de86bf01e2) (q (ReplayFast.packedGroup 6 0x2fc5d985810e02105c6dc890506e500e605080371326022c4de80010d4e02e401c89bf1252246c019872b0c2e2c5427f86cb0921032e16d8ab11d2d00e605c80a11376032c4ac82e7034e2f1443e8ac50206035c43f8747007213fc04589bd000203c41758a7b05b207cc1a1835906e6237c19185f90b220322078c0b9014226ec065895905ce069c01b8bc510fa2b1408180d722261a6c01c84ff011626f44b787f505821bdc51087211302039c4dc40cb8d3626d405c8039014226ec01b8993011626f400086a71182091c17689b90d6221ec4398c451456297c06588e90fea26cc06b80ed134629340378d20819702844dd80010d3626d401b8993011626f412389b90d6221cc52f887b1456311405c86a705da00e446088e9136606344d18a4d00de12c406b8a7b05b207cc1ac80c50b22237a037c5170a2615c42a1821d0d0e1a14304873d07f100e605089bb006e264c00086a71676124201bc08b137a0004037833d006e00e406580f0807300dc04589bd00de2f840008929123610ac11f88ca806f022c4de806f17c2093c2958d37067a26cc29684ff00021a9c05089bb118200dc4df8929123600cc72783e51a9e08fc39582c7039207740c8801705c225bc32a858b0d663d244da887510f621cc43e840d15962a7c5158a5f182e17fc2ce84b3134632dc01c4037811626f4037833d006e032c4c04037811626f47e389b900de14ac69b8be1006e25640738e2312dd00de01b839509ae128a01bc08b137a01bc05089bb067a26cc01b85aa80df022c4de800100de034c07883370bf2246c31680ca81e3247446f406f811626f4252839500de23cc4d98603143e20da037c4a500de0ebc2da82b681171a6c4da800111561b6440188ff0d7e1a9c05089bb118203c4045863d0ca623dc4dc872d06ba1acc38d887510f621cc43e887f0a6a134c6538a8d188a28ac52f8c170e8e268c19186e9040e44e401c408b81e2000445586d9100623fc05089bb01160d7411d853517661a8a078c00111fe1b6427f84850db618cc43a85910b0a2b2c58589b316d6166a045c0010db2200c45580a101161cb4610408b81e2264c00088ff0b2216140458535000202844dd8bb312b218cc43e8c1711fe164c45586d90af6066c26b91231772220420781e50995063e2d88ec08307285c40140f1830603c400741838d7e02844dd86b510fa305c43a8a8d14ea00043538bcb11561b6440188ff11820d6c2c2871d0b2626cc2c885351c02332c04f8da717662e3c2e140f180021a9c05089bb0d7e1ad443a8a75091e21f460b887314be2a345e586750db2200c455843901e2268c50b85350af244ec6cb8f331c020e7a078c0010db2200c4558563142d022e00086d91006285c45540398af212bc21e880e803f162c2c7858d019a03cc7cf82de800302844dd800112b20b9c52d800112b2069c05089bb05ce007c4608a6d0b8e00e41a580f1137a1ad443a887d10fe2af45468c170e8e2b442e98683011603fe61a8d7909d903c65368039068600040c18981155603fc00e83430306260455588ed066e000407882df05d632241478201031e36c4889418f9c9e160c5ff40ff80720d0c0c18981155623b419b800101e20bac07f818f1c9d03fe19b91131c0a329c07f418f8d1e2ffa07fd11307fe3812078c2c705b2444c0c78e048073007c2e3800112b2060c3848707156e03c401c89bc81e3069c05089bb05ce007c46086b51c2a2cfc43e887f065a305c3a3837704fa022e3cc807d923e1eca01cc1a7014226ec17386d90d6a21f443f8c170e8e0ddc1b987eb04aa1f043fc833100aa05642c0867b08d500060c18981014226ec176823112de0b940008f63007226f403e847f01a20ebc1918a57094901f605089bb007226f41768183130200047b184110b2e08c44b782e5003e23044c9836518ba1ad44d1887510e621fc2fe8a8d14da1d1c1a183a300fa1c243cc8a690b9500e61768183130200047b1806904620cdc01c808b058d000611882ed03062604000833708fe03fa000c23112de02844dd89b3189221d454682ed000203440788888846302844dd823103c226cc11a89bd0d7e1ad443a8a8d0312000600089bc846b0bb40c18981003e1bec050833711060b1c23f80b9079a1cac7c084ff106e21d453a818d0ed508c61768183130208c44458abd0c6626f419b8c1e846330c411882c48003121400086e28463060c4c08323066e26f424286e28307007c05089bb03060b94173896f12b220dc37d887b10e628ac5368cbd0a6a32dc0768d4b098e2ba40f383b30b8226d2104cd37110613720c1c209014226ec0c189bd003e0d24460823113261ad443a887310fa21fc2678a750f5e29b460b8747187a32f411a825f12b20bb415281a505ee10441288371064623a4163425186921d6c1b7878b0b6209446b542f785da34dc44184ac854b0dcc1bb858106460c9419387eb058e13b405c8417092d097e31e83491182069c5bd83770b020c94193829d04fa119439c89b90c46177c34f4235814226ec00f82310d6a21cc5368cbd187a21fc3a3887d182e0824267887513260d2446089b3046a069c5bd8377064a0c9c3f584ed0736247c49f4235803e1bec05089bb0d6a21cc5368cbd196e14d44ac80ed1a9608d4176825f136a07f44448a950189097e17686fb196e) (ReplayFast.packedGroup 6 0x200cc0710036178c03682ef173221e407280190e4a0ad2036c01b0bc601c417c8f7515fe01b40f080e51956006200dc07101ce273403880e713fa00540d480b5000203ec243805d0a0211dc04a872500360bbc06d80cb0ac206b45588de507a60d0c0ca80af17aa0d8c08c82770a7628bc7798899112e0aec5f38b9d0f622be46e684e102420e0c221881281b70bbc02e80950e4a000428080e713fa01c400a8aff18ee1c7c65b8119145e226444e8c1701b60f1a05ac0e700e2002c07280b511e903ee07389fd002a137c07d816709aa2b5c58d85e902221c7c04a902b0a0a08b4372888b11222e743a383330b3a166c0e4839516e636dc459411181ce006c17784df00e227f400a81190a7628bc44c8bcf0b7a16ec0f383b3148a37941ee81950ada378407b811082cf039c4cc40fb81ce3dd44cc40e785de00540d4807102ce039400086d701f6006439281b1076216147948aff0e3e046465b8a2f113222746328bcf182e039c06b8a7b1546079c0fa836303223e9c05c81bf09f212444cb883d133506fe0008501132e2bec4cd40e791322a64741837d01cd06c60388b36803300540d48095090a0174194874911221d1c00c8c7717aa17a425b401980ba00540d48749111e305c4aa81a7003215ea0b3c5851eea21a2074c0d109b20bec36080e9002a0f9c6fe82c91e72129a085c1a511f903ee2c2844e8143120c28184e680e31b0c7c6801503523a740d880a1012a121402e85cd06521d2444887471b1a059c03884b68143160c2548e9d1b1a1c940d88001049a0054050899b0a020f1c1778b11105a31945c480b90bae2224331810a81433a746c681b1000200540d485d7014225541778b990e3e046408588b712d502862eb8d8d002a02847428049124a1b12050c1b10002175c6c686af0142451401c40a18bae1c9412684a901f6124c05041b180162c140b3ce9d0b9a059c27741119112114474b40af85de1c7c1084097837e0aaa00ec40d0716109c2524015812e005400e859109e6164c2908f47027608fc748831e803b0bbc00a80b5012e002c19a4015802a3dd404b4015815e0d6404b8015003a044438f8a4f1c622f842ad84610f0a0ce45a391688223007400a80af06b2103c088816d1bca2a8c5938321051e08042c58e5082230d643b08a2102c22c9c16f828f0402162c124401d815e0d646f282071545005600a858b22c900560578359012e0054088801d01e60e34730401d8362417400e838d1f6106c61908de91ca22f8c0d84111815e0d645514015815e04441ac858f048e0b7c0718c891552057c13a8014848f02bc1ac8de5040f070c1838c88815f081c0574235812a1c9408c89d7135220f44e6420b8b2242b2103c6d911ea025a0ddc313016d039e44c889d1532305c73c84f8812f081c0dd80970b26039c17780cb0b0a1582103c58b012d06ee04b858b05ea025c2c980e7040e3a5a088c3590aa6044204bc097012a01744cc40a18142140427c40fb8da61c944148a6d01f503c62c8891881cf025c0dd85cd012a01740dd8637090a039c4ca88b900021b3c1798111132e0464477820b1eee1b8c700832f0b6208c444e8c1701e215ea118cdd307d1082e4458885111e2a645368c170e1215ec1a181a705b2255406b8e830a1106ee04a805d01ce26544cd86050c6e000436782f3090a1b7c4458a99179e06ec394845b0b4906ee04a805d05e60d6416c80d720ea265c6ce81e720ce18dc00085bd0c7a285c0ba8e791321039e04a805d0c6e000436782f30d5e039c24286e311162a640dd803906b22f3416c8c1b132106ee04a805d0c6e23bc37d8b21012a0174073863700021b3c17984850e522ff4078c1a710122552073c3230579036e08c85010a760bcc17e85ef17aa15ec27c8dbd1312256a057c097012902862808b6f113222746328a99182e2e441ca80da8117067c1a6837280f30e5421b406f8352262a01cc11913cd00de8378a84806715e41958f1709d90006037896f006e26e415380a113760b9435a887b153e00cc01c808b137a000405789b300f2161446f4079866e393c1ac8a210132072403c820a806f00cc01b808b137a000439084071eca0f2446f40af815e25642cb80a1137601bc4b782e50d6a21fc3a380330072022c4de80e719f6260419183031c9d02be05089bb00de25bc019803713260b9435a887f0e8e21cc52f887b145621d453a803900021a9c1768b97058e072419183ef170901be0198039014226ec01b8993011626f400086a911821a6c72e82eb0b5226d40e482c713660cdc35885ab0736260446f887510f621fc1cc8407159628ac39089b917a601bc1a18305068e0b6416b80d703ce16f40dd80af07f101be05089bb00661a6c4da8037132600e42d489b30d62000404589bd1cba072417582c7066e237c2038721137221fc3a3887d182e21cc52f887b188a0c8c5c28911118203c41738959031a268c107823106ea19f42bf806f0b0108c60cd8c8b040f164488a40f1814226ec0198037132600e42d489b30d6221fc3a3887314be21ec515887514ea0bac16383231cba07245c280010d4e0fbc33583728067000435380a1137600dc4c9808b137a24a448d89bf00661cac30b8b1509fe00e419b82c705c21ad443a8a75091e21fc3a3887d182e2f2c66688c105d60bb44b78959034e))))) (q (q (q (ReplayFast.packedGroup 6 0x79400e82c9090a0b84273881b0f222af444786b30dc62792082c01501f6194c074871d0a6a04142fe803b023227944c5811312c5046601d8bb3223e25945808952820b03a4005848509fe164c2c884c9121903ee1af80f18ca605d438e80f107820352078c1750ca61c742c584c705a2164c07840cf8b1603ec63d81470c0603a42c2803b0016000408280cf023204744c689c9135e28d44b2804508fa1ac42f98bb312f22e1467488730a060aec52f8d9700c104762558119802a00ec4f2898b18aa258c27581138652169a067c015001600042c280e90c0603ec0828c7b007603e406788d513ca262c4e88c55135a13ac642832908fa3e3c5fe888b110a1d9c3d0880d033e0aec64b8cbf0223037c1da87350ef5033e2558147007626344e489af146a1ac42f9847d10e621f45c28ce914be305c0e482bb1cf2365c89d80d700c20bb40678979191605941664105908a194c63d85930b2204442fa8695020a158c38a41119e0204a406480b6820b003c34b85f70b22164c30d8c7b0b0a194c1af80f314de0a6c41180c90596057c05b40fb98f6164c2c885f7025e43ca07bc1750e26323a074c6170e420c443298fdb0dea38b469b8719084e3c7a038c0711c85039e0c7857881c70a0c32740cd8e923312063c55f1fa5021e00a800b000226b423e84eb0076279462a84e0809b01341ac800b010e021406382df01c60a3c0ff8319064216540af8016818f021c044804d06b2002c01d8361051e0a4c1208d9d142e0b8429a80c701e603b425c838d012a127c4499020818f021c005808906b20d841498110810f002c1ac8087018e071c07440c79ca203dc33c408781f60d6416f804d0016021c31880cd0386031c1908193142e1a2470540cd809a021c318835905b20b7c1008c9d0cb22a5c18c8a170d221a5c7e1817507ae0bb47488049070d021e1ac82df038a08042e2858d0b92033450b8f4b08a6036c786869e809b0d6407382df009a32243b0828f020a039c07d404d86b2039c16f804d03860a3c18a8e50809b0d6407382d905d601341ac832101ce0b7c08980870b0609d476183d7142d021e1ac800b010e0224063810482270d6419082df00160464063811301123774100411984ea087c5134113802a0d6479f404d86b20c840af80e705be189c07d8113023204140ba81bd1cd601342db411981ce057c313835905b20b7c14b828b057e177c34f85b7121e0f3c261411386b20b7c2c48105052e04461438a16820b160c10040fb86b20bac16c404d809a1302073c3590016039c183831881cf039c1ac800b01ee0a4c50b85d5050d03de728824900ca2c9a073c359001603a412080e681d33f7c06340999442444c04c40e7802a039c50b8e0b01d203d411c800e81d3002c1ac82071b3a0b8404a86b510e6297c4d480d7001639e400040e780160d641038d9d032e05d417680f681cb002c000803b133e12146e640c786321e9c190403b80762544005901c807700ec4018113018e23dc1ae85930b2204d45f540c78b22005406380e50a6a00ec00086cf0b26279408988030d4e38f40ba89af0d6221cc52f84b101ae02dc1ac8f231441031e00a80e50a6a00ec00086cf018e164c4f2811310061a9c08d85910166039c2b18175048618041fa801d090a1ac43e384e281cf005401d80010d9e279407289af01ce14d43538ea281cf03940c983d70b2600ec08980d701ca031c401808908b2114c2c58601062e1c6400a82d905be080439f821b0d3e1cb2072c03b0306044a063c03b0226200c063835901b7005485d40c7802a186463d803b00021b3c2c989e50226200c1ac8a170b16036c0578ebd008a1ac4178887305b2297c06b80c681b73a4451087610f7e057412182c704020bb43d240cb8c9e19cc42c40c79cf226ba01dc00b055200ec2c880ca80b7005418e403b8b22002c154803b06360c7c40e823f13fe030c02d80c6818706640ca84fd14f202da02dc01500160aa401d831f047e20744ff8f4709fe0c6c64386a70d9a00e455a82271342272c33a86b1188221d443e839b14ea2a3460b84911c0202e405b8195001e10e420488cf1e6500ee00a80c300160aa401d86cd1d22100c2c9884300b610b439382270b160ab201dc01513ca036c17389650b2600ec30640db802a002c4f282a90d4e3a4420189330b26210c4cf84ff09fa031c5e58197158500ee00582a90b261e3401d800f018e0852061c5fb09fa005400582a901b618f4353853508c2164c42184ff1e8e0474190831b04860c8c5ab862f081602dc05c80c30d9a26845168bca81b737a414c810509f9031e2c8800b0552031c065c5930275031e2c980150b2213fc4f280cb08122a7427e8535176625945ae80c70185032e00587170551030e00a899f13ca26bc05c86ba816b202c54e40af84860d5453740a194261ff2022c01513ca080c33a896505ce26bc005800108fa284c51a86b5176621cc43e85070a06140452f8ac5182e2ed42bf846b0ff61ffc3b78751008a030a04ac01513b101c666e84310fb630c47be8e911e7101b603680b7027604d42b684c9098101b60e28f5d05bd017619b862c8033047c050401580320bec4048019002a10a40744015803201c457980e713fa0054072800102ce017404a871f023214ec435823507c6079c44c8a451532035c86d401b8016) (q (ReplayFast.packedGroup 6 0x1d1c02f898b100e0d2419480c302362a7427e84f7016a100c77281ad00d6051c06386c704ee192c13e800f13a20dc417080f51655031e3c58757024e028c24840c3802a262c184830b0d560aec15c827f091e16143098399138d02d627e8a8309ee100c772806b019203cc098405f80be164c772880b09fa100c5b38e91153a321c54180c3001d021e00a801d007214ec0008535008a27944ce851511aa00ec3a486e300de0cb402f85930b0a3b944e38f770f3209dc05a800f1d9204e462380c280c300544ce8515003a00e4777806f00c21c241a180870126033c20880c706462d342fe858500022f7423b8118818f005428a80c6819f00543848343023a2354276832d018f2ff40d385fd12c5021e00a8c430b162742030c015133a145408e88d50cea226444b889d01de1ea45468c1700021b7c3718ba10af615e4301832d12c6066c1b684650836164c2d885cb021a1d343fd8599072a084c09b859109a20f144bb86a5018a08846564045802a27944ce8515003a00e446a803b0cea26b42758475023a3bbc03780450002021c1968061082213b42c589d1155a024c44c88970d163194546855f1ce9024e2e381ab0d05021e23a85150dc62ff44458885034e067c6328a9914da026c24884b11aa206ac0134061802a145446a832d16ce0d0c384853f113222746328c171cea44ec2bc843d031d011623a8515003a00e433a80ef0b8e1c24022877f110a20a45f286e2808b005400e803901de11d446a84bd0b0a271a00ec0150cea1bec00580010ca61614074803b019e162c00e8061090a14cc063804511aa27944e389d1135a13ac4ce8087023a04641ca80e51721011637d85330016121401d80010cea02bc04989af133e011435885ed008e08da057c025117205e445e40938126330c4c880af1329024e0498cd50a721ac45488c4110ea21f4197832d073619bc60b80e7831e30ca049cbb3077a20ac43a857b0af21ad41b686e3111622140d08c650f261db47e984e1169644ec1bf8ae2810f005437d85330016121401d80010cea23544f289c713a226b4275899d023204742f680e51fa60e64073882d10562a6454687b10a923804049808681cf005446a8579174211944b183bd008e203410283ec81cb200453a8c6514be20ac44585490af238040c740c7802a1bec299800b090a00ec00080c711aa27944e389d1135a13ac2c8899d12ee046408e810509da170c841878916961dc42c9809f01ca200453a8a4314be20ac52680e681cb00544ce84eb07f63f4c06083991742362403940c78016000437d86b110ea21ec439887d159629d43d88a9f1456297c60b8b25018e27244d78a3513a6267c0728979147600342a481b91a36353417283b50ad5031e358887515962c945468a75090a00ec08980c71329044e242803b15220cb419783230d6221d45658b25151a1d2436f87b10a66183c2768ce90f12029c1fa86010b2616445ff82cb018a044a053c4e109d205fc77b40618b221614074858b003a19d40308189001600040748585003a162c33a8061014e044c2828044822700ec0898a352041044e08988bd134a255c35881a717662a4443e8d490a720cbc1968c17031e1602089c47d0a6e2ecc456895b015f1ac408c887502a23e3a053c015007627942758c550312258c0d3859317fa01fc175883080c300540058001015e121c01d80a713ca271c4d684eb12ee315400a88d500c2164c04f406188fa0464082811d09da1e2403083b5001a203454c8a8d0f6220b43a484e5229e0492030c5c30fbe01841ce81130b3e3aa42a4411d865e0f7a08cc60f1f1e20544158d5e822701842e1818f0fbe15e41ce84011059041670089f31add03ee65f847d01523534356879109c9029e0058001015e1ac443a8acb164a029c2b4850501f5038e1da80e31c0d03ee358887314be152423e887f0e8e21ec5158a9f10ea2b2c01d89c912f2141c281800d1cf20b941da8ce9015215ac016818101e31d043e140a78d6221d45658b2510fa305c4398a5f10f628ac54f87b100160004057803b01e227244d78a3512f215ec23e800d149a39e48a7857905ca069427084e5076a029c209856a81e300ec005800115220c8c23f80f10b2601fc18182ca81e31ac443a8a8d019a0462057c0150076274446489d31382269c282853717662574057897305ca3124605860f02a102be00a89d1128e1f6a00ec0af003902ce6718580803b02cc00e80e90b0a19d4005800101f6121407882eb1672121401d8a8d0e920b4c4be40f1807623644c689c9133e11dc62086b119d20e641cd887d05760ae40c68c170dce284c3fc85ce815f00743298a17015e05d2059c015001603a42c289c7003a162c0008675016603c207dc59300160bac2c880f3161602dc16c82c703223f32078c01513ca315407884c90b261cbc2078f3705d603de58f82c681e300544c58749111e305c4458c65110a274446a899d08ee06344b18a3b0122123c72581a717420e6405f80bb0b9e160429c87f9031e1a0c3738233057207340f6875c8167194c76a80150ca6033c1ea800b01d2279462a803b142e002c000817501ee090c71e83230c02046c37183f50866139a00ec015019e03a42c2803b0ca6002c00080f10112164c07d871d0a6a041412183190c020c8c2c883f5081a38f4034811b0166) (ReplayFast.packedGroup 6 0x36242bd417382e60b2209ec5890516321c451822302790a5e7ac86f504723d6a128cba7091d08de120825080bb017419b82c7058a444c11b409394da026c04942938b060d9a148c6ab0d5214ec45287048517161c09d4251847201aa11bc31f190e025a119c3371d322aac88982c705960bac5ff4223846e08cc00742158a2e1b42106c0d701da0832040c58d01e60202106cd45018d08060c9814083ef064484d8000835b345441d90d30499068e1b9816d834a067c3864125935202ac09289db1f8e266430187d516fe19c40b68e030e4213fc29a8a55003611f40ad86b083030ed41cc856e823f1ec43dc8dcd0572047a0adc2ed10ea21cc53a8a5f171212c405c80d7172e0b6c08782170ae90496055895f0c06006c29b89db184a1f5200cc125017a006c04a89d7135211f429b81a3035a21ec439887d003228ac52f8ac5182e0b841758e79001a2c5c4e186090c0e056c82d89cd12be06045da83b507d506b604a81a90d71068e04a82ed0d62006600d887510e6297c73c80d7041a0b6406a83590872270c46f8a5f001a39e43d8853708fa182430387b9139a261c05483b50f4235fc4708018817b04940d18603017a0d7c0a88f95035a02140fb863d052e0a4c7c48e9905c208044eb41ff817607fa100c09520b6056c35988cd12ea261c43d887f054e31143a383790fae1a120fbc603035a02141af8f950e3a14d40a88095223e180c35c887d10fe305c3a380890df213fc148408986460a2a042c35f1f2a0214044801b0cce164c2c880f312320b7c1478e990c020944033842702821be416080b6817b068c09280bd035b40ac0678844817b05d4254801b01ea06b431e866d087207dc7838999012a1ac443a8acb164a270c0d489d708ee273405e8a6a83ef117c07684c6835b05d438e80d5035a03b426241ad82ea1c7406a860301ea06b40fb8d37067e3c1c0ba871d01aa08048938910840305d42ca8391072611b423141f785d61be460f82c702d6075c0ee8be1075906b638e80d5142e237c1a180950c06006c02f8049223e3c1c1e089990d62088c23b887d10fe118c6748c170e8e11942368741056e13fc43b80b318822f2c0a380651b9202940f281ad03fd056e4af8ac112e903d6422815b11ee1c4474680f505b20bac2c9820082b705d438e80d50b261644079815a8347007415482bc811f14f404741258b16180c167812501aa0d7c0d189d7024a162c2c18359130e233404a81730686006c4e186090c0e26a4358847d0a6e21d443d88730f622a7c52f8d7f1cf216c406b874d15d2163c4ba82e51582257c02182ed10c61da20b9c0d5075605ca0d1c1f70e42085400882b0824b162c04a82cf0b1604941648fa50f06006c0ca878105c2275c4d486b910fa2b1458b887f0e8e305c43d8c450db214dc82d897512be0a2c6bc89230ace068c3bb4125859216e44cc86fb0a66006c28089990d6221f460b887314be21d43d88a75024a12444d485370cba32fc0068b191dd2365c0cf80de832b163c2c682ed222a30a40ca42cf8b16160c15e42c98756377438e8f0f071d0af605589da856b0b3c16240df887a11f41dd87e70fda1eec3be80df1a9a338427141fb8a0607ea019c6430c820fe434187dd0f8a166c3048677006502f6359887d182e21ec5158f790a0231041cc8a3b07720ab43f687e5017a19cc25d8278855b0ee43f387ed0e66451c33942ab834e009a154c7210afa19c2152c5e70b6d0a56358850b13e907ee283821c832b160c0fd403f8b1e0b6c16b8f4f032a160c2c68a59001e42d41638355007e0a543148db6852b0bac2c58583007e3cd40358639067e09120a8cd4b052a17f2029c54102a10146029805085330bac596404b8d9e012a115c03b04550a2e0d485ea814f1aac053411d8a36047213fc8df208507de39081f682ef161c0bb427789be14c212fc4df0ad9095626f852e828b137c0a2401789be005a128c4df0819050626f8140800313ec000424d89ee000209dc13b000109262028000848f148400042438a4a0002120c529000104ce0998000827304e4000423b8a46000211cc527000108de2ae8000846b102400042338ab20002118c403000108b636c803b182100c636987ca8043008401840738a1601ca0a8c63f0f0d046628c811880af1b3c0a8405180a2015a0f4c00503d108ae47380e4814f1aa405342278da60fa2110c6d9115d087e46f909884371b4c11840fd88ee03f210ac7210ac9084636983ca841300ec2d140af815e0432005c00b0cd1081e1768b4282df1d0c0b742058da615420ffc0250f91008e011879c839b01a46a741c7a04600e20e1c2ed041106fe2ed86628373176c1c4403d8bda00f20d8c52b1bad06a67b980948343299c0864199880e00ea0bfc0470bb605fa0c8c4f50001060e27e800082ff07e44f5822b1cda31ba0bcc5870b1203ca0b3c6d50e11059601d89e1141603920aec0f305bd005600a8860826f00542754135802a08ea098c0151cf904a600a87ac824b00548474121802a40ea089c01512ed043600a88d481df005439540e9802a277a072c01513c9033e00a872c818f00544d640c3802a267205ac01512c5021e00a89d080c300544e3405f802a17c2022c0150076007439389e5133a011403080390a7600042a385450a6a145446a8087111622144488c650f7a))) (q (ReplayFast.packedGroup 6 0x153c22184e083830ddc47183728373107c2108b90826306dc0f740358ce604c401a41b1802e0d0c0bf419f9d323e945ff83fd0589067610e84bb0d01053e23b86b310fe1d1c43a8a75032e055c0ce83730a1a053c5e5419788ee34420bfc5fd046505f689391131bcd05be3c181b901aa11bc146416d854205ba0a6c57b0af2119c234816c80671ad44398a5f095e0ed443f874710fa305c43a8acb006606140cf87aa828706942838b188263000c1c1814c821f0a0400a40f58a06352200fc58f003e16341aa835701e63e8c263409d84620bbc000408385e205fa024c58b012900c611e84a4802f005c69b852b03a2005c69b81b1002e34dc29583a90402416c087809d002e34dc0be803100363f1c35c804910fa2b1458b834310fe1d1c60b887314be104419183790106367c17581bf177a065c2ca408384f611f40c2853716322ed42bf81fb0449012600b83231a6e14ac1d4810f0402012202fc1b3004500c607a80171a6e06c420883370646027408786b510ea21cc43e80830f6229b452f8c1700be04c423c803101de263c4d88675068a455423e829b034e2ed4112857e826329b40d8826681eb005c69b81b1075214ac19b8323013a043c25281f704621ad4439804914da27741a48eab043d00c636988a7069200c42258c9912fd020e439887f14da1d1c5bc805f92ae254c45f896680630d341a583490d8e25fc3dd8e8301b200c2024c87f0e8e416c1b9401788fe005c23c808317c214ac19e86eb1c46162c02481431f8e03d402f81f304c607140e0813109320fc20e0c21908ae07020e2c47308460706332860082eb25843a58bb28287043c04e8083002e2f8471186b310fa305c4398a6d10ea1ec423c86eb0b2614b411d84ff00da0b4417d847d0da6152c45384e10c7a0fd4300826303e5020e00b809d021e1be42fc8d710c06185c069814305960b1c0e482eb17fe1ae43b0887510f621f443f8acb188a305c3a38083170a256c4e289710ace260a0a1c26f002f027432b801701a2135c5e181c90e62128a00bc0170cae3f1c00d809d0286006416581c902ea13fc5f0852b03aa2e1460a895a82eb195c0e08143802e195c0a18be10a56127424d8fc71c4601246d883048287005c32b8fc70dee1be40ba80170df2195c0a18603013a005c32b81c51f8e043c35c8875159621ec622808310fe1d1c43e8c1712be275c4ba8567130d050e37c8db10dee3f1c175905905e618d48a68391032e10bc48a40378a0e008c1298b590aee069c3438960802f11fc00b82fd04762f8401b84c909460e8416581d901e6291c26080b70782064c12f403785fa2f8411d84ff002e02740878e2305f61ad44398a6d028600da17ec0170cae070637c82cb058e0bac0e08270847b000468a824c802f043c04e823d05fa1acc4398a6d002e08ea182c05f1b0d08f604e810f05fa13fc11d8be11c460bec18286b510e629b411e4305813a0bf427f823b17c2388c17d810f0d7221d4439887d0f6229b460b82f905a10bee4b3897b05362ec217cc47d0da62a142a58e2685a30a6c27c4217853615e20c3c1871629050e1f28343042d005e00b803713b9005e24d852d0476050c215807f058a0e4425f84c31f860b4400b831a853714dc29d89b084df1be430b80ef08f109b64398a6d006d099e4ee823d935241bc73f4217950a277204ec09508f2027469b86ef075208062c88b0b09490746068830881eb162c042409d88fe02d404a8479021a069c04e801b0cae074427f8be10dd6388c2c581f302262ffc043876100de1b5c04280c7026e11f411e857a810b021407a41d18df217e431080d305960b1c1758d92813b11fc05a81a7012a11e4086803901de185c37c859309fe08ec5f0852d0da614ec711858b0226021c03680c708fa283c2bd882d10522a64536809d01f6004c02a81d080db13242c88b0b215e03cc1e0806d016e080426041d588fe388c02484c9122605cc239805f1b0e2eec24e8b130b2905f60be8d36838b1e943b0835919120a3c64e41758362244c264863501aa1284397826704da07540e2870f053605d20f9c59116160b2a087c2e104de0be4295810f223e085c18281f305f601fa0cbc2d91e2234bc0cb871c85f716440d4421783620be20c3c2fb0ded043e17c852b05c21b24068847f060e075c25283a5222a02dc0c3810f042e22a2188c2e512da3dec4b4430b85ca25ea184c3a911f10c1e17c85af0d92034417090d485f309bc1708d3708fe0b1c16280d300d6077488f426f85f2044c17180b50d92034423f84d704de34dc5f0842485f30b8482c8be1060a034c03581b120b22f84182912303e60be2182c2c720fe12920f9c1f307a50bf637b86f901a60bee56480ee85f301fc2c88094830b061424640f1919a19d407841d58362132426084bf077e228417c81d51a6e307a17cc0950ca21c8402f84c9098212fc1df88a1076606c4489847301a234dc46d804905c20b441f980bd0e3a0e5431e86b310ea21ec5658a2b0b3616ec4e042738de61bdc1398191049a28cc79042f7846a0642084c5e102110bd616780e485e73d9c03f40f78b2603da177c5910b2604ea16bc01d01290abe23e85011a42124406b82ae85a718fc67642cf88ee1ac42808b4e859308c40c842c18dce12ea15ec63d1f0504ce099800085630bb47b1428b89c2) (q (ReplayFast.packedGroup 6 0x1b6435a887510f621cc43f8a750f5e28ac536874702061b5465e8351030a04fc55b8af70a6a1b1c0c385910f1613fc120823900d6093c0d088c5134a164c079809f098e049c1cb83b305720c3c0da85c083431a0c3b686b510ea29d456581a10e7613b44288d492261040e43f874710fa305c4398a6d10f628ac43a8acb130622d422a8103124e06dc854870b1a3619243bb81a2836f14d437e8eab0b760ecc2c984c702ab1644079410390fe1d1c22a88b510fa2b144398a6d10f628ac3848ab70b8e2bdc8818eab0d061b1c350859101e21cf43bc859312a6027c0d38d4901c20dcc081815509d9067e00880090266185c33a858b130a1b540cf82e505ce25cc4ae81c3205a06c611c81ad8c2e061a0cfc6d50d6a21cc43f8a6d0e8e32f461e8ab706a214d4801864d030e09f411c859306ee069c4ae81c3040d061e0cc82b6827b004400481330c2e005c4ca897d0b16265c36a88b90d6221ec439887f166a28ac53687470a6a15142a08547220626443638199056e03c427f895505ce2dec6a4815682670bbc0998239013904ce3c68f5b06360c7c1ab823f001e01ac11a8241026504260848ccb027906160d2832706e504f601187c3170904263aa879710922e142d5839b0c290026004809480a3144c3e9400993ba0144004826d0d61014e4be853b19d501464ee82ff00120044029862303aa11dc0288501139a020444c8c65157a123c6248395021225d2040c5010a761b4c542821b040a1e2c040882b10ea309c2bd408188ee29d404040518b06014a004c0530022277409e8051001209fa028c899157a1ad40288ba2827b014c09e89dd0022014c31189a90a822c5427f823917660ac44af405180a2188c5b685a902121bbc0c240098022014c0bb8179027a002429a8223043e226455e86b505c2447c0fa82da801305e42c48623098e13042ef800907a20a4c2db82bf03c608dc37c413d866e04f20c2c1ad03ed014e04a805313b905fe0d281550b9e0de41b987f904f61a0a0a4c87314be21ec5158875002e26844e5801105c20c2c17389670c56070c4ea80f10a6626c420c8d8f072a0ecc2f680470c4903c605680ef82a2088a06bc6d905fe05fc1a180f080a7014c35840818f62124408b8dcc80a7270c4398a6d0102081402980110cea005c4cc84770a021d8c3bf40818d62270c43a8acb002e014c040899910e629b410f89cd01de249c06b88cd10fa305c68d8cbd10fe1d1c43d8a2b0db206c40bf8355044602b40d4905b01e311543bb837281df035c4398a6d00a6087c0d8870881af005c008867500a6020443a887314da21f460b8999043e27348548a5f21da26a423a820f14ea332c05f80d71a3632f443f874710f628ac077870b0b7a0d0c0f3823305da0b72077c9cd00221b6437f80ef05c20b940d48f8112ea08e40e140ef841e233422a8d9b0eee0a8a05fc5c70f72098405482ab0afd02064e186b100a607544398a6d197a02044c3801f04460d547d5408190ea29d402989a908ea332c4398a5f002e43b406b8a6d04fe21f460b8d1b10fe1d1c56580110db22ba4040833712ea0d0c1aa835705ca03c4007859d03920ad47a74081866e067a029c9c300a6005c29a8ff913321b640088675010202fc1a1834902fe261a05fc8cd139a1ac4535887510f621cc43e887f07662b2c5158a6d158a1d1c26380ad187a1c1c06b81a912be416c493810308aa0dcc05f87768103151c2a28535119a270c38189cd0c961ac4363887b10fe28ac3a380ad0352020422a873c815b352c07681e704510206358887d182e19cc3ff895f20b635242e740539ff214d42c7808080a33d947ed8236802300442c2818500a6021c0c38017018603a40868a7300c207ec07786d30a0211dc38282d31132225c44d8291015a2e746328bcf10961ec46228afb160612542708d1700a206dc0e2814907062382077c01101de053a0fdc01101de29cc29d814e833308e41644187830a03a40088a730c7e162c043418580a600440778a73002e053c0c28d61187d061671684ff03321ac4439887d14da305c69286b110ea1ec47168199029e13fc2e380130a760b3c6e6845d044d05f655288bc829f38b412082391a6e3282029c58b00230254358887314da014c539801120c603bc61e814f03f6261a0a7c6d310b5014e358887314da29cc0089063187a261c539801100a6418c43d8a2b139a16f40f3814f1a9606a20a7c14f0d4e07540778337040220e40c3843509fe01ac5e580b906d5053e539801100a621cc53681b12215014e539801113ae21d45658b2510fa305c55e81d51352270c4e685411a36014a008c6b110e629b40a7817d11be03bc539906f150a1c2429a8273047209040358a9b0021053e577817d029e29cc077906f150a1bd437982391a6d053e577801702fa275c5398999030a03bc358814f1a7206a20a7c87f0e8e21d446f8e190b8e29a43638c690c0623344e1906f130e053c384853504e610d449f806b0736093c0ab81a2830b2bbc13f8a7282fb160c0778201002e31a419b8185086a01ac1b5858f02fa16340624201866e1bd20fdcf59052e090454d4185866e061a087c18506a60a1408740098bce16a40f08b6d02d232ac54d800883ab005c4cc403588ee1b4c35a854b181221d44398a110f6229b45028aa10e1229a401a41c58da6) (ReplayFast.packedGroup 6 0x15ec01bc19b02b5006600a80110002004c00e801b0df6005c4cd897d0d6221d443d887310fa21fc3d88c45158a305c3a38467003221142c580bd010a265c5c282a10dda28040e481471106307c1658955096e447c05c81a7176603d4192808f020d00662338a5f0dae22e429989910f4214dc0068af50af2138409184690706045200ac0010036140400984ff1c5a000437d8017002a14cc2c58593017a02142c88b850dda28040648a3c802b005c0008013003a1ac443f874710f631144398875003600444be86d70a06141c4cd84ff1c5a1e8400a858b017a02145c286ed14021ee40e482c511060b844aa8301006d0056008801712fa0004009801d0d6221cc00d86d70f42297c43d8a2b10ea266c45c89910a6e003473c858b132e29341da87b901ba0aec1604013802e000400987211eca13fc0ea86fb055214cc338853514aa26a45d9895f02de0bb4358816b1c06056a009c9c30032006c4cc86b110fe1d1c16780b912862e5c72e8089059500460008017066e0d640058232801308540ff40078a020052000c0090b0a001c0308001002e001c061847700721b4c280853b002201bc009863b1132225c44e80fd18ca1ec460b8491091e332c6e684e117420e64051843b07ee03043ba87f68023000400b8007018611dc28080390a760cdc0208801105212445d080b91e3a02d2003c0010022005c00389a100ce0c2c17389670d62011c2f6818d056626c2033c0090b0a000400b80071342140423b86b510ea29d4247887d182e1ec44398f7911ba00444e58ccb0732019c4c786d70f4201e42708dcd0af210ec1fb80a3078501e636b850108ee1ad443a8a75091e0e64665887d182e28ec43f874710e63de446e86750a7205fc674837b014a1db43fc87ef0181019e00b80070002268423b86b510ea29d44e58ccb10fe1d1c7bc80b90a02237419b82c705da0bac17d8967034e085406b40558d62005629d84770da621d4439887d099e29d43d88a6d0efe305c028848f09c206ac6e9837f11ad001e00380010012004433a8017002a1b4c29d8ceb0a0214ec23b86d300aa226444b889d18ca1ec460b80510922123c2708dcd147615e41bf87e1022d0156280853b08ee1b4c1028a8503561c1404083690c9a111c14540158c2e005435840078002004400486170cea005c35a887314da081400a8477000d00564398a6d10ea1ec4369853b150a004c1a1897d162a2aac27f811b17662bd42848954800f14ec280877f00260202000c0090b0a00540088009026601bc01c86170cea005c2c5807905c2015404f8067082208e41188007033200041118ee120d60b62003c34902ce227460b8899010e1b54061810d018e04a423a853f155a0aec15c83b5000e1ffc2358b090afe069c0654055826e015469b82b70b2609042c8806b1c46246203cc015002200242c58039026601bc1a48617002e01e40b3889f0e8e027c11c86f906462dec04580b5036203bc065c16711322a6404386d501860434063812908ea14fc25882bb0572044204fc01500720044004858b026601bc1a48167113a305c44c8a99002e030c30b8d37056e13fc1208ba100d602d4711820d05da1fd203cc58b010e04cc03783490daa185c29a81370a8a15042a380551a6e0adc2c982410b2203cc035809f0982131c59883b31c46081c05a81a707b62f7c31e864b0cc21dec070869f053a41f4096837680ab14d40cc40158206005c4d0800913961ac443e8c1710f628ac0088133131e162c4ea8079002a0d0c1a3834500aa346c06584ff034605542bc84410b75032e30b82b7035a08c40c98617056e08c4034813302ba3e0c1478f4880ab04cc4c78345068e272c358887d182e21ec51589d50cea14d40d684ff019616ec224868302aa1fe402a81a50b9d032e22680ca80f3040c00880090d620c2c173814912ce14d40d881c2802b053c4d089cb0d6221fc3a3887d182e21ec515887514ea2b2c4ea8133131e061422a801500f213fc3778ba112ce0bb407882c71fae26c203cc9cb11ba185c33a86d9056e104411887c300f2166a00ac9cb0d6221fc3a389d508aa04cc4c7818510f628ac43a8a7511ba185c33a86d90a6a04f400a85bb076611240d6818702aa07ac0f68108830f14d42a185911362164c85f413d8a6a053c358887f0e8e27542c8818709fe090411c86ef00d604f413e8377034e259c1768833058904f622686b110f628ac46e81a10c9e150c42989b10b6203c46a48966820700440048133002e040c84a8133069225f430b858b130a1ac443a887b145604f417082e505ce25a44a981c301e208e41189013083201e62388078827b0d24099858b130a1ac443e8c1710e629b443d8a2b069a0d2c1a18617027a346c0cf86ff14ba16ec0f381a3056e06b4118815d032719540c9800082bb0adc11880690b223e0c2c9815d050d068e358887d182e346c27f900502a9067e099861714c62b3431e859102aa0adc0c3806904623e0c7a48593050e0a3c0ae415589fe090411c9019034104f61a187031d5629740f381278b26055416f4103833e04f4008800902060b9417381270daa0b84004814f0b72004430b8b350a6a16440c3824104721bbc03582c503ba20cc88f41278266185c4b489530d62070c43d887300d208c40d88a2b14da14d4078870b050e0af2081c1330c2e)))) (q (q (ReplayFast.packedGroup 6 0x3dc0798299016e057c05c423386521324359817510ea13fc54684a11b4602341d08b0b015508c61038985116a263c4c1867500ed014e06780528457211404a42298a0a05d2113c0cf108a005a112c44500e508761a182088027032400980d6823f2a346df835100a900a61ab8028803f088c00f40bf808a0252028c1c114ea051c0b9811f00a202fa10dc875151a015c6424219848601aa09ac585002d014e769865b20e6134c09a4015802a014a05fc015017d024e00a80928003000417a420f802a0a52106c00104ed059600081648413005459a420780023baa022c0010089047600a811c8233005408c40fb802a03ea026c0010099036e00080da8143000405040ff802a03fa100c01504c107fe00a85d283f7005443241f7802a1e820f6c0151815078e00a83808043005401041dd802a10520eac0152249072600a83d8838b000459e41c3802a298a0e0c015188506de00a8a248363000479c41ad802a171a0d5c015220506960008a8883470054548419f802a2a820cdc01514d1066600a8a04832f000448b4193800208aa0c3c0011425060600a88c282ff00041044179802a33a20bac015152505ce0008eb282df00043a2416d80020a2209ac001026905ae00085dc82cf000485b415d800216920adc0011665055600a879e82a700545df414f800221520a6c0150ea505260008e8e828f0004803405b8002016a090c00102410516000905482830004815413d802a407a09cc015207d04ce0009096825b00048494129802a38ca091c0151c31047e0008e8a823700541d14101802a040204dc0150135045e00a8e14822b00543ad4111802a1ee2085c0151559042600a8794820f005457b4103802a2b4207ec01514e103be00088d881d7005438240e5802a1c1a070c01509c1037e00080e4819f000406740dd8002259206bc001133d035600089e0819700044e940c9800227a2061c001135d030600a830c817300041a040b380022722058c0150dbd02be00a86e0814700044bc409f8002263204cc6110e45025e00a860f0a32302a047c2470139022e1118089846a060a042ca7f002a221a03bc0150d6621cc536887b1456013c43a913715962a34040887f0e8e01dc737834d0ea609a40e04077802a298c027805500ee0cbc3db81531525020600a86110dc209642ce4079802a1acc4398a6d042213b41978b4480d30054305850f1815017600a8a5f14da11f42a58b6f013615540d5864c80ab005435e404f802a192c78440418a1602bc016c02d0d6100ee2d5859b04b6017a01bc0150d6a21cc52f8a6d0aaa1742016c3bd10e9005e00089da802b000401d40138a020152008c1510aea352a005c22305ee093409c800e801311dc6524001800200b40048173002618740424009805a000400d80170016030c23b810d00c214041548173017a0044074808700de0254422808514021bb40a38883002a02d40898037105a20ac5ce8c65127e21b42ce84910396002201bc2e3054e069c2808a3b0b0200dc5c987d110ce1f5c80d403788d2190c1fc873902ae21b441f8cfa802b0bac1638015183d00b60168585002500b6000801b002e002c0618501026e031c23b810d00c2004403786d7006e021c0c080410226004c00e80e9009e02d4176808114763ba468d846708d200b43048677029a047c0f58dec805b01745ce8a9901f600b202ec81b10be13845c983f70f760fe2020c00b002e030c03080c70002006c2808137006e021c0c0801100de1b5c23b810d05d6010407480951032013c05a81c300d2104430f80811a3615ec2338079033612ec02e8b4b10362172040c6d70a0211dc416882b1052319454c87b101d6124407d8d7f1d4901e6000801b00de1b5c00b80c30a0211dc086857b08ce066c085805d1036217c270868107ea0af202ecc6515320aba027c50103021b5c23b825117420e6c416882b105e20a454c811f188a1e8473c820f0c1205b2020c2eb0002006c00b87210ce217b47b2816b04aa2b24238869d0cbe03542df40378016012200ac0b90392124453b859c80270254005c0130b0a1ac40008013006e0aa40058015003621d453a81d508ee140424880b90b12161c0bc80b704ea050419f8161059616b437c40378d62005c000801b0df614cc0ea887514ea1404248887d182e28ec4d4801990fa305c4398a5f0a6e39e40a1865d1e49002e0008017066e0d6400587611442026402e83fd012e0a3c02740158b06004e000801b002e004c00e8011002a23144e28995130611dc358850110ea21ec43e887f14ea311460b8747092228ec05c8019108a162c05e808513820a843768a01058e051c44182eb01660ccc19287388033005c0008013002a2654358887d182e006c2808477103226942c58537163200dc484401580220004009801b002a006423b86b110ea29d424880b9008221142c580850dda1bac3108a01058e0b2c44182eb104609c474681450161010600c8001003611dc00a8013003a1ac443a887d182e21cc43d8a2b188a004440c858b008201e4033c4770dae1e842338a75091e0e642488a49032e297c3d88a3b00ce1e7c3dc82bb0e661b1c1fc8283033a050c156407988ee21d453a849110fa305c4398a5f12fe14dc58c865d0336056c4a94067934e14dc0068e791dd2197406f404190fa305c3a589ab02ea) (q (ReplayFast.packedGroup 6 0x1e6408e403d8312080c33a818d011a00f400c80f90d6221d45658a75151a2c9403389b1139605bc299817f03aa18440888b890122170c0528b8e80cf1ac443a8a8d007e0334031c01505de0c6c1a183570412003c29a8088807f1ac443a8a8d002a0c8c74881a3044213fc04e4019917226844ca8991132e1ac42a0807710ea21cc43e8209226e29b460b8369069a0d2c100857e802b006401f8015008f16140d44015808e00540334047807e006417380dc802b005400e8019035200fe00c807b015a0b8400a803f003604b40aa850b0346011c19181db0b0e018a056c07b007e160c08f407b807e006417084da808f005400d850b00320b840d186b1064621d41668a75144500fe023803f003204b4033c015003630e40a9403f8032011c01f8155002a00740e2812d041e006a01fc019008e005400e81c5025a00fc23f4047802a006c0df80470d6221d443d887310fa2a346228a2b182e054c03380d4808f005400d807b008e016a03dc015025606fc00e812500f500b66208025005901ee255801a80e3030475a8b84807f0c8c06040158032036400c80ad027a2db42d48169017209ac2c1813f00e2444c17081e100f605244f1803f0bce04542c282d903be22ec1a183dd03ea039441d8ba9112e060c0c98a8d130e0a7c00a413d803202b401f81330b1606a2099c2e7032d02b601f808302ee062401f820714e61ac41a4887510f621cc1048a8d145629b429a813d007e02b40a740c58a6a0822060c6b1151e02ba01fc0c10b06031400c82e1018202340968f550616447c09980d1111207f401f413385ca04ca062c0c100320b84046911f19fa05441ee8ba901da2a54062415585ca25aa0a2c2e712b504fe173895c825b0b9405140c18032030406cc30b01b204b2099c36512d504b6188801881b3006488f81510bfa2ea469440c181820324096813f01820064173818d01b9030603880d90d6221d44398a8d14da057c89980c10266373a060c6b110ea2a340ee8a750182051206cc0710032063417389531aca2552038c01900e20624173896712a63dec4ab4071803203cc03881a8810b30e40664019810a036400c413f828e082206cc58b002d021600c8583010900de23a8036810b0364042413986460912062c5fd1a9607f457080c5209903662c58018819b413c0fd409f8156413c0f6408581562d44042408d83f20bac01f40338d662a3c09c4019827e023400d8019019a03bc04f80d501ba1ae443a887d10fe29d460b8747030e00cc06b84770a0228ec10a84670b0228e44804033819a04d4066808d027e027c00c80dd0196035435c801b016603d4243887d182e21cc52f887b188a03bc11380c308fa39e429b800d028615241da824b03ee036401986e70339033609f808d0036141400c86b510ea2a3448580cf108a141435a8875151a056c0668bb2803302340aa817b0036055c06b805b0a02000443e8163182e030c51d801882f7055409f80d5011a1acc43a887b10e621f46228a2b182e019e52f80b3013e006c0bd80d70a0204ac033417b803603440c482ed02561b2444480c3037a447473c415582ee05520abc0d109ae35720aac13f011a006c3598875151a054e2828152827f023400e813f002d011e2f68189008e035c159818d018504fe046801d011a006c2828b510345047e17686c908fe03440ed81b11d2e12941d39114822f00b44aa408d822e04d40464117823e08c4046813f011a161408b85970d6621cc536821f0a6a34a4359887d158a2c5c4c3834902ad047e046811f2235045e4c28ff70652073c08b8eee823f0234578811f027f1ad44398a6d0267161413f411f811a13342c286b310fe1d1c099411583c20a92060c17d1171023609f808d013e0324359887314da051c65e408d827e04544ea88dd1362263c4e586b318a621d443d887315962a345158a5f1e2e15340468081018214cc4d081f70a3e293404c84ed10a6038c0aa40c1822a263c09f89cb13aa1acc43a8acb151a02040468c531e2e21fc3a3887314be21ec51587af09fe0ca44d888dd045236fc8aa809909da03046b4912312cd03063c483450e6e1b1c1db8a4d0b8212d4355848102f6030208ac1151382425407e86b5212a23144c1887510fe06145468747023e40320abc0fd0d66314c43a887f030a2a343a3811f811a1d0421085ca822b047c46489851fee0ca435a8e39010a21cc43f8185013229b43a3811506e1047e359887314da21ec515887515962a340408b25023e055a0c2c3490299055e359887314da21ec515887515962a340408b25027e25fc0cf8055065e146c0ba40c1836a030209fc157046603bc065809f019202cc06b86b110e621fc5368747027e0d440e086c7025a061422a873d034108ce0ab86b310ea2b2c5468b2502be373c1188875151a07740a2c60f0c2221f460b887314da21ec515894b0386047c0ee81450f32203a118c98f02de314a0afc6991a3d055e0af80ef0196027c06480b30d6621d443d887310fe2b2c5158a6d0e8e070c02783510d8e08c400880dd16f6055c78b8d48846303cc00b415f82be1acc43a8abd10f628ac4398a6d10fa305c008823315962c945468985131e260c4a9804f226e45240e081ad034e03fe3cc868301fd004600886c882bf080c3598875151a08c404680ab01e70bac2c885931616) (ReplayFast.packedGroup 6 0x392c058841f00b217943fb878f02520dfc1124009803e001400e801b0406004c00a88b912aa266c5aa8995132e2f141738069045a2e0c43a887b10e614445658a8d188a28ac13c80af010219fc19184ed00461a0c0d98171021223dc3df8008800b007c1018013000a02ac0078675133204cc4e186b3006607b45c1832f065a21d4439851d00462b2c54681b313da0422007c0050156007c1018013001e1ac4060887515962a3459281fb0056056428e832d004206a401440218a6600844e54029800a080c358887515962c944e18077139900865c2805f02f1003e00280ab003e080c009801505d600a4497800f0d62030443a832315962a3459281fb005613fc28582230322093412491130276075c1664005803e004c02a800502da04cc0ae851502ba1ac443a8a8d14ea075423a8acb164a21cc536887b145602c40d18df3037209740cf809b09e200dc03186471969001600f80550d6221d45658b25040619d4015805d00261ac443a8acb164a21ec51587b1151a29d4439801505fe00242858e4b1c9a00ec08b811b065a123c05880bb083e008402c85e5000a060408887f70f1e01cc224806480bb080c00f801300aa1ac443a8acb164a19d4015887d182e21cc52f887b14562a3453a803f0a66272c4ea89671362278c0b78adb1c02024452680e680ab004c02e81330d6621d45658b2510e629b443d8a2b151a29d40cb801f02ba00541758029125e003c21c80550a1611dc72680b11b522b6c12e8df3083e0814276806303361a0a015c0130056255202ec05d0cea007c101801305d61ac443a8acb14ea2a3459281170056392c5cd8e4c805726844ca802b132d01961fb80a680bb005402ac2ef005b0bac014878d0116003a00fc01f00aa00b202dc1ed015e056424380810b3616742e180230fbe00141ce4055803e0304191805385d603da021c04d002900b617580711385007e00f8605138200b44d286b110f621cc5158a6d0086012e33a801505d636741ac81e716e2036a021c605138219d4161401f8156007c00d801d11a2271430780bd1356086c3584035803a014a015c2e700ed007e00f80ab002600d401581450c1e0b9c456895700ae1ac201ac01f0d6621cc01680350077269c02e89d4806b007c359887b145621cc52f802d10ea2b2c59287b1151a0054243820305fe00d44d889cb08fa1844307804b0a92042442b810f01c605342e1803b0fbe0e7201ac20300ee269423e854b029500b6055802b802a0bac2c9820b0b2203dc16c8b0b0375007e0558203002600644e789c51be604cc4688076803300540098257011e0bbc748806b0636034c121818a802705dc176801f0026005400c8065019200b4061854b006a035c0158209025a0d0c66f8ad2806b007c03c8016805b007c00a80130032019406482ed01aa33f41a1802b025a03f401680ca8033007c05980190026035407c801b019201ec061803502e6016c43d88730136311454f8a2b14da005c0cd819f0d421d3c3d18055025a028c0b582a702ce010c0f840558406162c00c801f0026069406585bd170a06bc0f740358036007c0c48054803305dc009801f01aa03bc00a82ff028202cc03c80d700320194064802b025a028c3598645054e21cc43f8a6d0e8e066c10286830976387c1a180350bfa030a015c01f002a004c03280c9031a030c2a5806702c9006600f8013028201e406b80b301aa03bc07c801b0192020c09680a30d660a9c43d8873153e29b40cd8019018605cc0cc819f0d421a0c3a784bb0056166456c401985da005400c8aa68107007c00d80c90026050403c80d701aa080c03d80c302e6016c43d8873145629b40cc819f03361a843d180830212069406581310b7901ee00d82ed003e004c00a801919fa032c1a1819280f30bb4068818916c1019e10e8fa480cb01341ac822f11ee036a031c9c5139e18443ec402d85da004c00a8d4b19fa03b40148a0706860d6426380c514e5007e0ca801f00260054067806302ee00b2031c3591c1630841178870805b004c5398067003e05741b2816c803f0bb4076818d0fe9004e00a8013003a0132009c177002500660a8801e802700b403180d7003204b4359887d182e21cc52f8a6d10f628ac43a80c90cea0654065801301e206ac0284063805a006402ac0d1025a1acc4398a6d01920bb43648889037a352c0618c4d020d01064cb820500a900f6285850f117225ac4ca8155132e0ba40db8078805b006433a80f9002a00b446e89cb12f6071c185887510f621f404b8a8d0f622a7c60b8063007a010428289b10536380410b847d0286038421d818e80c7025c46e816f134205fc700817502360264276874d0ff6084c2cc81cb0eaa3102016c019005a018a02ac32f00a901060688da119ba13fc1d481fb1d22083419d806502c220740f2402d80ce065428280f9005a0102033c01508fe0c8c74881d109fe068a031c015007a018a020c6b110ea2b2c592887314da21ec5158a8d12d626540aa8997035a06dc174809700ce015201ec0d109ae448c2518243048e0e84035833b03b204ec0e64019803201ea016c4770059006601e8189040619d407c8195031a010400c403d807a01ee0c480d7019219d40ca818d0196051c358820910ea21cc43e834b14da297c60b805080c7021401fc01505de1e3401f806280cf))) (q (ReplayFast.packedGroup 5 0xd400085010cba030a003c003002e000c064800501ae004c06e8bc510e629b400380d5033621ec5158c4510ea29d405981ad02461a0c33987ed0b16035406480ef019605940d28b031a2e06741c28214800f19d400a8003000a035c00980dd178a032400382ef001a162c065400d8006032400280d7002603745e2887d182e21cc5368187020606b4003887f0e8e297c43d8a2b10ea29d456582e7016603bc00a804f00a21a0c33986c709521fb401680a303d21d5c10a8ccb09da248c43640058006005c2c5800301660014007801b0196035400980dd05ce1acc43e8c1710e6297c43d8a2b153e21d456580ef002a03d400c80350096030c051847d001a050c73c824b0a920ed40bc80a90ad500660018016801f032c06a801301ba0b9c359887314da21ec51580c9034a03f457d80eb0686079c00b8127028d001600180170b160014001801d019219d400980dd01960b9c359887b10e621f45158a6d182e013c0e182110ff214ec0504003801e021400780ab0026006488f81ed0a0a003c05580130032447c0f684ff000600542c78db10b1a04ec01840198006003c05581390181003e2c58002800b005400c80208007000c00a804d003e000c00d80050026009488f86b310ea2a34642800f16a9009600a8003000a1ac443a8a8d004a02bc191830303e500960028013223e1ac443a8acb164a21fc3a3887314be21ec5158a9f003e000c00d80bd004a256c4b889c1138a2694132810100d2092c2a48de31a46170c8a381eb0f36074c16a4025800602f4358887515962c9400f801b0c1e181410d89aa803f000c00e80428007007c00180050026447c04f4003802a007c055800500260bfc243911f0d6e07b4060887502b22b2c5468b25065a270c2cd859d1e2e170c2ec87df00b6072c1ce80030eca078a00fc01f000a004c358887515962c9443f874710fa305c4398a6d151a2af488f8013032e29cc0d381ad03fe040c01181ab0336273a011c07d01fd007e00f80050026447c359887510f621cc5658a2b14da2c94011802503da05d412e800f134201044ca4025807a2012011c0050026447c359887515962c9443e8c17151a007c33a8023134225ec4e5896702de04145d881a71a92046c21f4023807e007e00a801f000a00840028013223e1acc43a8acb164a21f460b887314da1ec400a850503da05d4168832305f2272c30780568043023c1778e91063e2ffc0f9401f802a0024005c5930416164403f80b7025e01b2004c08f05de3a44643831f001608fc10c4005802a0014026800500360024007c4770a16005417f86b10346310443a832f065a009453a8a8d0f62) (q (ReplayFast.packedGroup 4 0x2f3c6228c170542003c0638137001219fc73c914f01f603e4013400f800a0004067822b024100362c280948017001400080e8800b0004024800105ae0012004c001026e2e8405a4005800202542c280010012002c043800100c2000401c86750002000c00280c70a9611f408c850502160474006834b0c9642a449b889d065a063c6fb400d800611f408585050a9604640068f8f1056225c8a782010d19003600180050c22203c27680931051002e00080bf0002003400580210129002e0068007011e3a44029400980020024003804500160032004c001001a02fc0008009012900360008005000601bc003803906920ca40438061008a003408982e9036e003c05a8dc1205e069c17187cf0f9a07245ce8a8d1e2e1e62007c003000201bc01c8011026e1b74777400d80020014001820300de00e41a4832900c219d40c480b5034e03cc0638137020e3bc4777811d113a227c21086110b62305c3a387b50ff601d2003c00101290016000810c8007037c000c001002a000c0264001800204d400280010026011a002c0010b06001400189dc800b000c4e680130d6621f45628b1710fe1d1c60b887314da21d45468abd12be06ac0e081a7035a07fc01140038b0a000600180170026000c06e800501ae1ac443e8c1710e6297c003801b002a) (ReplayFast.packedGroup 1 0x3858b0002003400280030002002c090801b010e01843028505005e222c446888f1532)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h53 h58 h59 h64 h90 h91 h96 h100 h105 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,Z947,Z1884,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3866,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1127 7),(R u57 Z2080 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z549 u44 44),Z3965,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1429,(R u48 Z2330 48),Z3227⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1649 1),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3433⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3752,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z994,(R u6 Z1925 6),Z2788⟩,⟨⟨(R u1 Z370 1),Z3896,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1172 32),(R (R Z2166 u105 105) u122 122),Z2909⟩,⟨⟨Z596,Z3981,Z596,Z596⟩,(R (R Z1480 u89 89) u125 125),Z2360,Z3292⟩,⟨⟨(R u32 Z751 32),Z4122,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u100 Z1721 100),(R (R Z2566 u49 49) u58 58),Z3500⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,Z1041,(R u7 Z1968 7),Z2812⟩,⟨⟨(R Z442 u26 26),Z3921,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u90 Z1307 90),(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨⟨(R Z630 u69 69),Z4007,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1531 u96 96),(R u48 Z2388 48),Z3333⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4147,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u100 Z1777 100),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3598⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3829,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),(R u71 Z2004 71),Z2841⟩,⟨⟨(R Z500 u27 27),Z3939,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1375,Z2297,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4028,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1579 91),Z2424,Z3384⟩,⟨⟨(R u90 Z886 90),Z4163,(R u90 Z886 90),(R u90 Z886 90)⟩,(R u100 Z1836 100),Z2686,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,Z1892,Z2766⟩,⟨⟨(R u71 Z313 71),Z3875,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),Z2122,Z2887⟩,⟨⟨Z555,(R Z3969 u53 53),Z555,Z555⟩,Z1451,Z2334,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1670 65),(R u121 (R u113 Z2523 113) 121),Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3758,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,(R u70 Z1941 70),Z2793⟩,⟨⟨(R u1 Z382 1),Z3901,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1186,Z2170,(R u57 Z2925 57)⟩,⟨⟨Z607,Z3993,Z607,Z607⟩,(R u32 Z1485 32),Z2365,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4127 u53 53),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u100 Z1730 100),(R u113 Z2571 113),Z3510⟩⟩,⟨⟨⟨Z188,Z3810,Z188,Z188⟩,(R Z1053 u69 69),(R u7 Z1976 7),Z2823⟩,⟨⟨(R u90 Z453 90),Z3927,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u100 Z2251 100),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),Z4011,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1538 32),Z2393,Z3341⟩,⟨⟨Z845,Z4151,Z845,Z845⟩,Z1786,(R u113 Z2633 113),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R u48 Z2025 48),Z2849⟩,⟨⟨(R u91 Z506 91),Z3943,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1395,Z2301,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1593 32),(R Z2430 u112 112),Z3390⟩,⟨⟨Z902,Z4167,Z902,Z902⟩,(R u100 Z1846 100),(R u100 Z2690 100),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z976 u52 52),Z1905,Z2771⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3879,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),(R (R Z2140 u44 44) u58 58),Z2896⟩,⟨⟨Z575,Z3973,Z575,Z575⟩,Z1456,Z2339,Z3246⟩,⟨⟨(R u71 Z726 71),Z4113,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u113 (R u65 Z1682 65) 113),(R u121 (R u113 Z2531 113) 121),Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R u70 Z1949 70),Z2800⟩,⟨⟨(R u65 Z396 65),Z3905,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u96 96),(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z613,Z3997,Z613,Z613⟩,(R Z1506 u26 26),(R Z2379 u112 112),Z3318⟩,⟨⟨(R u1 Z798 1),Z4131,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1744,Z2580,Z3540⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3818,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1060 6),(R u71 Z1991 71),Z2833⟩,⟨⟨(R u90 Z463 90),Z3931,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u91 Z1354 91),(R u100 Z2258 100),(R u57 Z3112 57)⟩,⟨⟨(R u6 Z647 6),Z4015,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1550,Z2398,Z3359⟩,⟨⟨(R Z866 u26 26),Z4155,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u100 Z1827 100),Z2678,Z3617⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3854,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1102 70),(R u100 Z2049 100),Z2857⟩,⟨⟨Z513,Z3951,Z513,Z513⟩,(R u91 Z1409 91),Z2311,Z3204⟩,⟨⟨Z686,Z4041,Z686,Z686⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2437 48),Z3415⟩,⟨(R Z924 u27 27),(R u100 Z1850 100),Z2695,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,(R u6 Z1920 6),Z2782⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3883,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),Z2154,Z2902⟩,⟨⟨Z579,Z3977,Z579,Z579⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2343 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),(R Z4118 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1701,Z2560,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1958,Z2804⟩,⟨⟨Z421,Z3917,Z421,Z421⟩,(R u57 Z1234 57),Z2203,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z622,Z4003,Z622,Z622⟩,Z1516,(R u48 Z2384 48),Z3323⟩,⟨⟨(R u1 Z809 1),Z4136,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1768 u36 36),Z2594,Z3559⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3825,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1074 6),(R u71 Z1999 71),Z2837⟩,⟨⟨Z478,Z3935,Z478,Z478⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2265,Z3158⟩,⟨⟨(R u6 Z653 6),Z4023,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1573 91),Z2419,Z3376⟩,⟨⟨(R u90 Z876 90),(R Z4159 u53 53),(R u90 Z876 90),(R u90 Z876 90)⟩,(R u100 Z1832 100),Z2682,Z3629⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3861,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),(R u57 Z2072 57),Z2863⟩,⟨⟨Z527,Z3959,Z527,Z527⟩,(R u90 Z1416 90),(R Z2326 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4046,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R u32 Z1613 32) u64 64),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3425⟩,⟨(R u91 Z933 91),(R (R Z1876 u5 5) u53 53),Z2736,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,Z951,Z1886,Z2753⟩,⟨⟨(R u71 Z310 71),Z3868,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1129 7),(R u57 Z2081 57),(R Z2883 u64 64)⟩,⟨⟨(R Z550 u44 44),Z3966,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1434,(R u48 Z2331 48),Z3231⟩,⟨⟨(R u7 Z704 7),Z4083,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1653 1),(R u121 (R u113 Z2516 113) 121),Z3434⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3754,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z995,(R u70 Z1935 70),Z2790⟩,⟨⟨(R u1 Z373 1),Z3897,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1174 32),(R (R Z2167 u105 105) u122 122),Z2910⟩,⟨⟨Z599,Z3982,Z599,Z599⟩,Z1481,Z2361,Z3295⟩,⟨⟨(R u48 Z752 48),Z4123,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u100 Z1722 100),(R (R Z2567 u52 52) u58 58),Z3501⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3786,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1045,(R u7 Z1971 7),Z2813⟩,⟨⟨(R Z446 u26 26),Z3922,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u90 Z1312 90),(R (R Z2220 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z631 u69 69),Z4008,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1534,(R u48 Z2389 48),Z3335⟩,⟨⟨(R u65 Z830 65),(R Z4148 u53 53),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u100 Z1778 100),(R u113 Z2623 113),Z3602⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3830,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),Z2005,Z2843⟩,⟨⟨Z501,Z3940,Z501,Z501⟩,(R u32 Z1392 32),Z2298,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4029,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1584 u96 96),Z2425,Z3385⟩,⟨⟨(R u90 Z889 90),Z4164,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u100 Z1837 100),(R u100 Z2687 100),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z973 u52 52),Z1895,Z2767⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3876,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),Z2126,Z2890⟩,⟨⟨Z557,(R Z3970 u53 53),Z557,Z557⟩,Z1452,Z2335,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4087,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1673 65),(R u121 (R u113 Z2525 113) 121),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3759,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,(R u70 Z1944 70),Z2794⟩,⟨⟨(R u1 Z383 1),Z3902,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1193,Z2181,(R u57 Z2928 57)⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,Z1491,Z2372,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4128,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u100 Z1731 100),(R u113 Z2573 113),Z3512⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3811,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1055 u69 69),(R u7 Z1977 7),Z2824⟩,⟨⟨Z454,Z3928,Z454,Z454⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2252,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z641 6),Z4012,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1543 32),Z2394,Z3351⟩,⟨⟨Z849,Z4152,Z849,Z849⟩,Z1789,(R u113 Z2636 113),Z3614⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3835,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R Z2034 u36 36),Z2850⟩,⟨⟨Z507,Z3944,Z507,Z507⟩,(R u91 (R u90 Z1403 90) 91),Z2302,Z3198⟩,⟨⟨(R u70 Z677 70),Z4037,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1595 32),(R Z2431 u112 112),Z3410⟩,⟨Z905,(R u100 Z1847 100),Z2691,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z977 u52 52),(R u6 Z1909 6),(R Z2776 u53 53)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3880,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),(R (R Z2141 u44 44) u58 58),Z2897⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,Z1457,(R u48 Z2340 48),Z3247⟩,⟨⟨(R u71 Z727 71),Z4114,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u113 (R u65 Z1685 65) 113),(R u121 (R u113 Z2532 113) 121),Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1006,(R u70 Z1950 70),Z2801⟩,⟨⟨(R u65 Z399 65),Z3906,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u96 96),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z616,Z3998,Z616,Z616⟩,(R u90 Z1512 90),(R Z2381 u112 112),Z3319⟩,⟨⟨(R u1 Z800 1),Z4133,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1746,Z2583,Z3545⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3820,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),(R u71 Z1993 71),Z2834⟩,⟨⟨(R u90 Z466 90),Z3932,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u91 Z1356 91),Z2259,(R u57 Z3117 57)⟩,⟨⟨(R u6 Z648 6),Z4018,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1560 u27 27),Z2399,Z3372⟩,⟨⟨(R Z870 u26 26),Z4156,(R Z870 u26 26),(R Z870 u26 26)⟩,(R u100 Z1828 100),(R u100 Z2679 100),Z3618⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3858,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),(R Z2061 u112 112),Z2858⟩,⟨⟨(R u91 Z516 91),Z3952,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1410 91),Z2317,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z688 7),Z4042,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2439 48),Z3417⟩,⟨(R u91 Z926 91),(R u100 Z1851 100),(R u113 Z2727 113),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3737,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R u6 Z1921 6),Z2783⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3884,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,Z2156,Z2903⟩,⟨⟨Z580,Z3978,Z580,Z580⟩,(R (R Z1477 u89 89) u125 125),(R u48 Z2345 48),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z739,Z4119,Z739,Z739⟩,Z1710,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,(R u7 Z1962 7),Z2805⟩,⟨⟨Z425,Z3918,Z425,Z425⟩,(R u57 Z1235 57),Z2205,Z3095⟩,⟨⟨Z625,Z4004,Z625,Z625⟩,Z1517,(R u48 Z2385 48),Z3327⟩,⟨⟨(R Z814 u49 49),Z4137,(R Z814 u49 49),(R Z814 u49 49)⟩,(R Z1769 u36 36),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3560⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3826,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),(R u71 Z2000 71),Z2838⟩,⟨⟨Z481,Z3936,Z481,Z481⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u100 Z2269 100),Z3166⟩,⟨⟨Z656,Z4025,Z656,Z656⟩,Z1575,Z2420,Z3378⟩,⟨⟨(R u90 Z880 90),(R Z4160 u53 53),(R u90 Z880 90),(R u90 Z880 90)⟩,(R u100 Z1833 100),(R u100 Z2683 100),Z3632⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3862,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),(R u57 Z2074 57),Z2869⟩,⟨⟨Z528,Z3960,Z528,Z528⟩,(R u90 Z1417 90),(R (R Z2327 u105 105) u125 125),Z3211⟩,⟨⟨(R u7 Z697 7),Z4047,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1640,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3427⟩,⟨(R u91 Z935 91),Z1880,(R u113 Z2738 113),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,Z952,Z1889,Z2764⟩,⟨⟨(R u71 Z311 71),Z3873,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),(R u57 Z2083 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3967,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1443,(R u48 Z2332 48),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4084,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1655 1),(R u121 (R u113 Z2519 113) 121),Z3436⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3756,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z998,(R u70 Z1938 70),Z2791⟩,⟨⟨(R u1 Z376 1),Z3898,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1178 32),(R (R Z2168 u105 105) u122 122),Z2911⟩,⟨⟨(R Z601 u5 5),Z3987,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1483 32),Z2362,Z3301⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4125,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1724,(R u113 Z2568 113),Z3505⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3787,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1048,(R u7 Z1973 7),Z2814⟩,⟨⟨(R u90 Z450 90),Z3925,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2221 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z632 u69 69),Z4009,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1536 32),(R u48 Z2390 48),Z3337⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4149,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u100 Z1780 100),(R u113 Z2624 113),Z3610⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3831,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z2011,Z2846⟩,⟨⟨(R u91 Z503 91),Z3941,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u32 Z1393 32),Z2299,(R Z3182 u64 64)⟩,⟨⟨(R u70 Z673 70),Z4030,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1588 32),Z2427,Z3386⟩,⟨⟨Z894,Z4165,Z894,Z894⟩,(R u100 Z1839 100),Z2688,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z974 u52 52),(R Z1900 u69 69),Z2768⟩,⟨⟨Z315,Z3877,Z315,Z315⟩,(R u71 Z1144 71),Z2135,Z2891⟩,⟨⟨Z561,Z3971,Z561,Z561⟩,Z1453,Z2336,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u113 (R u65 Z1676 65) 113),(R u121 (R u113 Z2528 113) 121),Z3445⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3760,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,(R u70 Z1946 70),Z2796⟩,⟨⟨(R u1 Z385 1),Z3903,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1196,Z2188,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨Z610,Z3995,Z610,Z610⟩,(R u32 Z1496 32),Z2374,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z792,Z4129,Z792,Z792⟩,(R u100 Z1733 100),(R u113 Z2574 113),Z3519⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3816,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1056 u69 69),(R u7 Z1978 7),(R Z2829 u53 53)⟩,⟨⟨(R u90 Z457 90),(R Z3929 u53 53),(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R u90 Z1321 90) u122 122),Z2253,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z642 6),Z4013,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1544 32),Z2395,Z3352⟩,⟨⟨Z852,(R Z4153 u53 53),Z852,Z852⟩,Z1798,Z2639,Z3615⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3837,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1099 70),(R u100 Z2038 100),Z2855⟩,⟨⟨(R u91 Z510 91),Z3945,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 (R u90 Z1404 90) 91),Z2304,Z3199⟩,⟨⟨(R u70 Z679 70),Z4038,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1599 32),(R Z2432 u112 112),Z3412⟩,⟨Z911,(R u100 Z1848 100),(R u100 Z2692 100),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,Z978,(R u6 Z1915 6),(R Z2777 u53 53)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3881,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R Z2142 u58 58),Z2899⟩,⟨⟨Z577,Z3975,Z577,Z577⟩,Z1462,(R u48 Z2341 48),Z3257⟩,⟨⟨(R u71 Z729 71),Z4116,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1693,(R u113 Z2537 113),Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1027 u5 5) u53 53),(R u70 Z1951 70),Z2802⟩,⟨⟨(R u65 Z405 65),Z3911,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1214 u96 96),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z618,Z4001,Z618,Z618⟩,(R u90 Z1513 90),Z2382,Z3320⟩,⟨⟨(R u1 Z804 1),Z4134,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1760,Z2586,Z3546⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3823,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),(R u71 Z1994 71),Z2835⟩,⟨⟨Z469,Z3933,Z469,Z469⟩,(R u91 Z1365 91),(R u100 Z2263 100),(R u57 Z3118 57)⟩,⟨⟨(R u6 Z650 6),Z4021,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1571 91),Z2401,Z3373⟩,⟨⟨Z872,Z4157,Z872,Z872⟩,(R u100 Z1829 100),Z2680,Z3619⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3859,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,(R u57 Z2067 57),Z2859⟩,⟨⟨(R u91 Z519 91),Z3957,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1411 91),(R (R Z2323 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z691 7),(R Z4043 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2444 48),Z3420⟩,⟨(R u91 Z929 91),Z1852,(R u113 Z2732 113),Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,Z986,(R u6 Z1923 6),Z2784⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3885,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,Z2161,Z2906⟩,⟨⟨Z586,Z3979,Z586,Z586⟩,(R Z1478 u125 125),Z2346,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4120,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1715 u36 36),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,(R u7 Z1965 7),Z2806⟩,⟨⟨Z428,Z3919,Z428,Z428⟩,(R (R Z1237 u26 26) u27 27),Z2214,Z3096⟩,⟨⟨(R Z627 u69 69),(R Z4005 u53 53),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1525 90),(R u48 Z2386 48),Z3328⟩,⟨⟨(R u65 Z821 65),Z4138,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u100 Z1773 100),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3827,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),(R u71 Z2002 71),Z2839⟩,⟨⟨Z487,Z3937,Z487,Z487⟩,(R (R u91 Z1373 91) u123 123),(R Z2272 u112 112),Z3178⟩,⟨⟨(R u70 Z664 70),Z4026,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1576,Z2421,Z3380⟩,⟨⟨(R u90 Z882 90),(R Z4161 u53 53),(R u90 Z882 90),(R u90 Z882 90)⟩,(R u100 Z1834 100),Z2684,Z3633⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3863,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R u57 Z2076 57),Z2875⟩,⟨⟨Z530,Z3961,Z530,Z530⟩,Z1421,(R (R Z2328 u105 105) u125 125),Z3225⟩,⟨⟨(R u7 Z700 7),Z4079,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1644 1),(R (R u48 Z2459 48) u64 64),Z3430⟩,⟨(R u91 Z939 91),Z1881,(R u113 Z2739 113),Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1890,Z2765⟩,⟨⟨(R u71 Z312 71),Z3874,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1132,Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3968,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1450,(R u48 Z2333 48),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),(R Z4085 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1661 u49 49),(R u121 (R u113 Z2522 113) 121),Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3757,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z999,(R u70 Z1940 70),Z2792⟩,⟨⟨(R u1 Z379 1),Z3900,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1181 32),(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z602 u5 5),Z3988,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1484 32),Z2363,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4126,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1727,(R u113 Z2570 113),Z3509⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3789,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1051 u69 69),(R u7 Z1974 7),Z2815⟩,⟨⟨Z451,Z3926,Z451,Z451⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2222 u105 105) u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z633,Z4010,Z633,Z633⟩,(R u32 Z1537 32),(R u48 Z2392 48),Z3339⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4150,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1783,(R u113 Z2632 113),Z3611⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3832,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R u48 Z2019 48),Z2847⟩,⟨⟨Z504,Z3942,Z504,Z504⟩,(R u32 Z1394 32),Z2300,(R Z3183 u58 58)⟩,⟨⟨(R u70 Z674 70),Z4031,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1590 32),(R Z2429 u112 112),Z3388⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,(R u100 Z1841 100),(R u100 Z2689 100),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z975 u52 52),(R Z1901 u69 69),Z2770⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3878,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),(R (R Z2138 u44 44) u58 58),Z2893⟩,⟨⟨Z574,Z3972,Z574,Z574⟩,Z1454,Z2337,Z3245⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1679 65),(R u121 (R u113 Z2529 113) 121),Z3446⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,Z1003,(R u70 Z1947 70),Z2797⟩,⟨⟨Z391,Z3904,Z391,Z391⟩,Z1202,(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨Z612,Z3996,Z612,Z612⟩,(R u32 Z1497 32),(R Z2377 u112 112),Z3317⟩,⟨⟨(R u1 Z795 1),Z4130,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1736,(R u113 Z2577 113),Z3528⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3817,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,(R u71 Z1988 71),(R Z2830 u53 53)⟩,⟨⟨(R u90 Z459 90),(R Z3930 u53 53),(R u90 Z459 90),(R u90 Z459 90)⟩,(R u91 Z1353 91),(R u100 Z2257 100),(R u57 Z3111 57)⟩,⟨⟨(R u6 Z644 6),Z4014,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1549,Z2396,Z3353⟩,⟨⟨Z858,Z4154,Z858,Z858⟩,(R u100 Z1826 100),(R Z2645 u123 123),Z3616⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3840,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1100 70),(R u100 Z2043 100),Z2856⟩,⟨⟨(R u91 Z512 91),Z3946,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 (R u90 Z1405 90) 91),Z2306,Z3200⟩,⟨⟨Z682,Z4039,Z682,Z682⟩,(R u32 Z1601 32),(R Z2433 u112 112),Z3413⟩,⟨(R Z919 u27 27),(R u100 Z1849 100),(R u100 Z2693 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u6 Z1918 6),Z2781⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3882,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),(R (R Z2143 u44 44) u58 58),Z2900⟩,⟨⟨Z578,Z3976,Z578,Z578⟩,Z1468,(R u48 Z2342 48),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4117,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1698,Z2541,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1031,Z1952,Z2803⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3912,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1215 u96 96),Z2201,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z619,Z4002,Z619,Z619⟩,(R u90 Z1514 90),(R u48 Z2383 48),Z3321⟩,⟨⟨(R u1 Z806 1),(R Z4135 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1763,(R Z2593 u122 122),Z3550⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3824,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),(R u71 Z1997 71),Z2836⟩,⟨⟨Z474,Z3934,Z474,Z474⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u100 Z2264 100),(R u57 Z3124 57)⟩,⟨⟨(R u6 Z651 6),Z4022,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1572 91),Z2408,Z3375⟩,⟨⟨(R u90 Z873 90),(R Z4158 u53 53),(R u90 Z873 90),(R u90 Z873 90)⟩,(R u100 Z1830 100),(R u100 Z2681 100),Z3620⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3860,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R u57 Z2070 57),Z2862⟩,⟨⟨Z522,Z3958,Z522,Z522⟩,(R u90 Z1415 90),(R (R Z2325 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4045,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2450 48),Z3424⟩,⟨Z931,(R (R Z1875 u5 5) u53 53),(R u113 Z2733 113),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3750,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z989,(R u6 Z1924 6),Z2787⟩,⟨⟨Z368,Z3886,Z368,Z368⟩,(R u32 Z1168 32),(R (R Z2164 u105 105) u122 122),Z2908⟩,⟨⟨Z590,Z3980,Z590,Z590⟩,(R (R Z1479 u89 89) u125 125),Z2348,Z3291⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4121,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1716 u36 36),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,(R u7 Z1967 7),Z2811⟩,⟨⟨Z434,Z3920,Z434,Z434⟩,(R u90 Z1306 90),(R (R Z2217 u105 105) u123 123),Z3097⟩,⟨⟨(R Z628 u69 69),(R Z4006 u53 53),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1526 90),(R u48 Z2387 48),Z3331⟩,⟨⟨(R u65 Z824 65),Z4139,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u100 Z1774 100),(R (R Z2617 u49 49) u52 52),Z3591⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3828,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1079,(R u71 Z2003 71),Z2840⟩,⟨⟨(R Z495 u27 27),Z3938,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2276,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4027 u53 53),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1578 91),Z2422,Z3382⟩,⟨⟨Z884,Z4162,Z884,Z884⟩,(R u100 Z1835 100),(R u100 Z2685 100),Z3635⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3864,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1126 7),(R u57 Z2078 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z548,Z3962,Z548,Z548⟩,Z1428,Z2329,Z3226⟩,⟨⟨(R u7 Z701 7),Z4080,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1647 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3432⟩,⟨(R u91 Z942 91),Z1883,(R u113 Z2745 113),Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
