import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136353804124246) (lf 548883) (lf 548883)) (lf 7449468971) (lf 14027432139) (lf 1144045712428351662)) (node (lf 47832446984211) (lf 105015642742935) (lf 118761685827734) (lf 3195157)) (node (lf 12684861589) (lf 4228341791) (lf 778273) (lf 3375445)) (node (lf 125356406571173) (lf 47834058006599) (lf 136904835915977) (lf 116558433779736))) (node (node (node (lf 647199) (lf 136354877866086) (lf 647199) (lf 647199)) (lf 1450158) (lf 16040730831) (lf 136904835801273)) (node (lf 963870386419851410) (lf 34638710399019) (lf 1117012018962432152) (lf 3309863)) (node (lf 10671579287) (lf 860289795624386718) (lf 15369789603) (lf 3514795)) (node (lf 126456052433063) (lf 1035941177416278210) (lf 131407546245291) (lf 126455917625396))) (node (node (lf 12013723795) (lf 12550856883) (lf 5704933443) (lf 17047716088)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 696397) (lf 3522869)) (node (lf 10805805208) (lf 13356277955) (lf 130307497681093) (lf 3482023)) (node (lf 129204227498147) (lf 128107668906181) (lf 13429720636300764741676) (lf 138550679928886))) (node (node (lf 117110136283283) (lf 846777897163571364) (lf 118761551593620) (lf 3211529)) (node (lf 120409073868947) (lf 4094074909) (lf 69825364451415) (lf 3473729)) (node (lf 3020202019) (lf 117111478853827) (lf 1612345298024710182) (lf 3375485)) (node (lf 7315365933) (lf 129206375243971) (lf 61030076833839) (lf 138551887888456)))) (node (node (node (node (lf 1597603) (lf 126458467762266) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 15906513101) (lf 203416228479026)) (node (lf 118207768879251) (lf 855785096552431766) (lf 136903762043093) (lf 3277079)) (node (lf 2214846487) (lf 8523341879) (lf 6913040483) (lf 3490133)) (node (lf 6912598055) (lf 56630687883331) (lf 128108541542600) (lf 126454038577176))) (node (node (node (lf 1695919) (lf 136355146301546) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 14966972615) (lf 16980484285)) (node (lf 1261021641035644936) (lf 11584834534455804051498) (lf 6107586587) (lf 3457321)) (node (lf 14966579351) (lf 1144019320927797406) (lf 15772442819) (lf 3457381)) (node (lf 162730271342600) (lf 1646665) (lf 131407411962059) (lf 138550545711156))) (node (node (lf 29138736029715) (lf 12550824083) (lf 5839151123) (lf 3162371)) (node (lf 50029859659795) (lf 855787295844155546) (lf 1024029) (lf 3473719)) (node (lf 87650737709102135901454371) (lf 15235342531) (lf 130307766132901) (lf 3473779)) (node (lf 129205167055019) (lf 8560262138234951729288) (lf 139104127639757) (lf 117660227125306))) (node (node (lf 117110136348821) (lf 846777897163456660) (lf 52232641470487) (lf 3244301)) (node (lf 981886983818403986) (lf 103916399665309) (lf 122610245099727) (lf 3178821)) (node (lf 55528894275619) (lf 125908377182403) (lf 131407277777095) (lf 3473789)) (node (lf 15906218155) (lf 129207314800843) (lf 13503584176538449985582) (lf 125358553464916)))) (node (node (node (node (lf 145140366901257) (lf 126459138850916) (lf 145140366901257) (lf 145140366901257)) (lf 16040452267) (lf 5436465223) (lf 3080313)) (node (lf 100615985488019) (lf 136901614297241) (lf 136903762043033) (lf 3490073)) (node (lf 6375596059) (lf 69823216672799) (lf 7181492323) (lf 3473751)) (node (lf 10847144912193109418018) (lf 127007083520195) (lf 61030211084363) (lf 138548666662936))) (node (node (node (lf 1812111379) (lf 2064508) (lf 1812111379) (lf 1812111379)) (lf 3691405347) (lf 1712209) (lf 210015244632126)) (node (lf 119307280507029) (lf 105016045559987) (lf 14899962010) (lf 3260715)) (node (lf 2214846489) (lf 175926021685280) (lf 1603340847750594628) (lf 3408231)) (node (lf 58826892337187) (lf 1477220814650114056) (lf 1071986469458690218) (lf 116560447045686))) (node (node (lf 46732801187861) (lf 1387141674136125460) (lf 1744981) (lf 3227907)) (node (lf 102815008792731) (lf 4094124085) (lf 6376087631) (lf 3391803)) (node (lf 15235063971) (lf 55530236715075) (lf 1062977070778040484) (lf 3408249)) (node (lf 1053944579064430763) (lf 58829979623499) (lf 1135037413930598604) (lf 1523770))) (node (node (lf 954862087519248530) (lf 1396149973036711958) (lf 1540282755446358038) (lf 3162383)) (node (lf 270365) (lf 139100905971885) (lf 140202699612319) (lf 3375433)) (node (lf 55528894341157) (lf 125908377247941) (lf 131407143297191) (lf 3408255)) (node (lf 12684992677) (lf 1053962173398221003) (lf 140203773485263) (lf 136353669906516)))) (node (node (node (node (lf 1417373) (lf 138553766936676) (lf 1417373) (lf 1417373)) (lf 8781505959783715651750) (lf 7449731143) (lf 3080313)) (node (lf 819742003801809042) (lf 136351858475160) (lf 136903761928345) (lf 3277083)) (node (lf 10805829787) (lf 140200551866543) (lf 7181459491) (lf 3342685)) (node (lf 127005875364007) (lf 127007486173379) (lf 13355929156955920744490) (lf 109963242962996))) (node (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14027440328) (lf 17114718399)) (node (lf 119309428007061) (lf 103916399648923) (lf 745557) (lf 3391797)) (node (lf 270365) (lf 4765294659) (lf 1603340847750348836) (lf 3391851)) (node (lf 10994736874783114616866) (lf 128106595147973) (lf 1941613) (lf 126456051843126))) (node (node (lf 99516071190675) (lf 101716973740181) (lf 119311307415701) (lf 3482023)) (node (lf 120409073885339) (lf 33539064504365) (lf 8523604055) (lf 3350935)) (node (lf 12013887651) (lf 55531042086981) (lf 1892455) (lf 3506553)) (node (lf 3288703013) (lf 12175328519692063703115) (lf 1135037413527748780) (lf 125357748158536))) (node (node (lf 47830433718291) (lf 105015777091751) (lf 122610110881943) (lf 3293455)) (node (lf 10537361557) (lf 1135011022027194524) (lf 1004422578034032798) (lf 3178833)) (node (lf 125906229502117) (lf 1026937276964839618) (lf 1071984270166769830) (lf 3539327)) (node (lf 1433647) (lf 663629) (lf 1144045712696983758) (lf 125358687682646))))) (node (node (node (node (node (lf 141841429446674) (lf 138552827412566) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 13758980293) (lf 811091)) (node (lf 47832447049751) (lf 855785096552530086) (lf 999917878962077846) (lf 3227925)) (node (lf 846764701413228692) (lf 8523341883) (lf 663585) (lf 3391829)) (node (lf 1368103) (lf 56630151028807) (lf 136904835899593) (lf 117657945423896))) (node (node (node (lf 148439304618014) (lf 138553901154406) (lf 148439304618014) (lf 148439304618014)) (lf 1450156) (lf 13893198023) (lf 136904768684216)) (node (lf 1253401) (lf 33539064487963) (lf 1117012018828214424) (lf 3375401)) (node (lf 12819095707) (lf 1144019321196298414) (lf 15772475619) (lf 3375461)) (node (lf 3288653861) (lf 1035945575462789314) (lf 130307900334283) (lf 128654940913716))) (node (node (lf 12013756563) (lf 12282388643) (lf 5704933395) (lf 2081020)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 1024085) (lf 3359031)) (node (lf 2617548835) (lf 13624713411) (lf 130307497681061) (lf 3359091)) (node (lf 129205167038635) (lf 128106595131529) (lf 139104127639781) (lf 139650191573046))) (node (node (lf 99516339658901) (lf 846777897163571348) (lf 14295793812) (lf 3227913)) (node (lf 837756402579759250) (lf 8389107765) (lf 69825364451407) (lf 3522881)) (node (lf 3557072931) (lf 125907571876035) (lf 131407277777123) (lf 3391869)) (node (lf 90673421238059478307651620) (lf 129207314784459) (lf 69826438324303) (lf 139651399532616)))) (node (node (node (node (lf 13020446866) (lf 1785946) (lf 13020446866) (lf 13020446866)) (lf 16040468655) (lf 15906480325) (lf 1859763)) (node (lf 100615985504407) (lf 855784546461073558) (lf 119311441764505) (lf 3375385)) (node (lf 4228128799) (lf 8523341871) (lf 7181475939) (lf 3359063)) (node (lf 6912663591) (lf 56630687948871) (lf 136355080093896) (lf 128653061865496))) (node (node (node (lf 13825851550) (lf 138554169589866) (lf 13825851550) (lf 13825851550)) (lf 3557187619) (lf 16040714439) (lf 16980476092)) (node (lf 1261025489527685128) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 3506473)) (node (lf 14966841503) (lf 4228358193) (lf 15772442787) (lf 3506533)) (node (lf 162730942447624) (lf 44535120453641) (lf 131407411962027) (lf 139650057355316))) (node (node (lf 46732801122323) (lf 6863008549520194945170) (lf 6107586627) (lf 3187075)) (node (lf 50031738707987) (lf 846779546229620890) (lf 12839492371139302883356) (lf 3506487)) (node (lf 11208532131) (lf 15235375299) (lf 128108474179749) (lf 3539315)) (node (lf 129205167022243) (lf 8560262142083443769480) (lf 139104127639725) (lf 125356808634426))) (node (node (lf 810733705035423890) (lf 1499191) (lf 47834326425623) (lf 3260685)) (node (lf 981886983952621714) (lf 139100906021045) (lf 140202699612375) (lf 3195205)) (node (lf 3557138469) (lf 117111747322053) (lf 131407277777063) (lf 3539325)) (node (lf 11879686309) (lf 129207314768067) (lf 140203773485287) (lf 126458065109076)))) (node (node (node (node (lf 1245321) (lf 128658162139236) (lf 1245321) (lf 1245321)) (lf 12819226791) (lf 7449747535) (lf 3080313)) (node (lf 118208171532435) (lf 136901614280857) (lf 136903762026697) (lf 3522841)) (node (lf 4228112407) (lf 105015911309487) (lf 6913024067) (lf 3490135)) (node (lf 100617059360931) (lf 118211393167559) (lf 13355938164705535475786) (lf 139648178307096))) (node (node (node (lf 1812127763) (lf 2080894) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 5436465225) (lf 210015244501054)) (node (lf 101715094462601) (lf 105016045559979) (lf 122060489179290) (lf 3391789)) (node (lf 2214846489) (lf 175926021586976) (lf 1603340847750594596) (lf 3424615)) (node (lf 58827831877675) (lf 1477224663142154248) (lf 1071986469458493610) (lf 117659958689846))) (node (node (lf 10182836931263069331474) (lf 1387137825643986964) (lf 46734814781461) (lf 3326211)) (node (lf 120407194837147) (lf 4094124077) (lf 8523604059) (lf 3440955)) (node (lf 11476983971) (lf 55531042021443) (lf 1044961022799544484) (lf 3424633)) (node (lf 1053944578930204834) (lf 58829979639883) (lf 1135037413930598572) (lf 136351925076026))) (node (node (lf 954862087519273109) (lf 1396146124410372118) (lf 1540278906820018198) (lf 3211535)) (node (lf 237589) (lf 139100905971869) (lf 140202699579599) (lf 3424585)) (node (lf 99517413499043) (lf 954875284611965122) (lf 1071984270166999238) (lf 3441023)) (node (lf 15906218149) (lf 1679437) (lf 140203773485231) (lf 138552693194836)))) (node (node (node (node (lf 1679517) (lf 139653278580836) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 7449862223) (lf 16712016089)) (node (lf 963857191877664914) (lf 136351858458776) (lf 1117012018962530504) (lf 3522847)) (node (lf 10805829783) (lf 140200551866527) (lf 15504023779) (lf 3318163)) (node (lf 100067236438178) (lf 127008023044291) (lf 13355938164155175485482) (lf 116560312827956))) (node (node (lf 10403094675) (lf 12550840499) (lf 14027423944) (lf 17114587327)) (node (lf 6789122479188201341064) (lf 103916399583387) (lf 745549) (lf 3424565)) (node (lf 270361) (lf 5033730115) (lf 130307766132963) (lf 3309933)) (node (lf 102816082665643) (lf 110514274869385) (lf 68726792478821) (lf 128655075131446))) (node (node (lf 117108257235091) (lf 103915996995733) (lf 14497259716) (lf 3514795)) (node (lf 102815008776339) (lf 33539064504349) (lf 6376054815) (lf 3375425)) (node (lf 15235113123) (lf 11953868503918762827842) (lf 61029808136231) (lf 3539321)) (node (lf 4094042157) (lf 120410416455883) (lf 1957999) (lf 126457259802696))) (node (node (lf 30238650343447) (lf 105015777091735) (lf 122609976533143) (lf 3326223)) (node (lf 12684861595) (lf 1564735) (lf 1144036915530088606) (lf 3211601)) (node (lf 98967590576290) (lf 1026937276964864197) (lf 1071983720075411622) (lf 98966247473176)) (node (lf 3288719403) (lf 630853) (lf 1144045712696983726) (lf 126458199326806))))) (node (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 15906480331) (lf 811059)) (node (lf 10256632915856673923090) (lf 855785096552530070) (lf 122060220711062) (lf 3277077)) (node (lf 1302559) (lf 4228309039) (lf 193520355377184) (lf 3424597)) (node (lf 3691307043) (lf 56630687899719) (lf 1117020816129425608) (lf 119856968712216))) (node (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 14966972619) (lf 2072701)) (node (lf 13745439023113) (lf 34638576115755) (lf 1794139) (lf 3408169)) (node (lf 14966579355) (lf 1144019321196298398) (lf 15504007363) (lf 3391845)) (node (lf 3288653833) (lf 1035945575865450695) (lf 130307900334251) (lf 1474612))) (node (node (lf 801725406134829203) (lf 12282388627) (lf 6107619411) (lf 2081016)) (node (lf 1269787) (lf 855787295844221098) (lf 696349) (lf 3408183)) (node (lf 2885984291) (lf 15235326147) (lf 125909316706469) (lf 3391859)) (node (lf 102816082649251) (lf 7969930299079227113608) (lf 130307900350669) (lf 109963645616186))) (node (node (lf 117108525703317) (lf 828761849185206420) (lf 118761551593620) (lf 3178765)) (node (lf 981871590655615122) (lf 95509714816837451367415836) (lf 69825364451359) (lf 3547567)) (node (lf 6778298403) (lf 117111747289283) (lf 128108608643271) (lf 3416479)) (node (lf 11611234469) (lf 120410416439491) (lf 69826438324271) (lf 117661971955796)))) (node (node (node (node (lf 1122313) (lf 138553095848026) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 1062963875027697860) (lf 1851570)) (node (lf 118208171548823) (lf 101717107974297) (lf 136903762043081) (lf 3408153)) (node (lf 6375612447) (lf 8523341855) (lf 6778806339) (lf 3408215)) (node (lf 56628540137507) (lf 12027736546106405347394) (lf 136355080077512) (lf 1245208))) (node (node (node (lf 1204243) (lf 139653681234026) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 16040845519) (lf 2089087)) (node (lf 1261025489527668744) (lf 11584825526706189451290) (lf 122610245001371) (lf 3522857)) (node (lf 8191210140627843104918) (lf 4228259873) (lf 8634112179769926238370) (lf 3539301)) (node (lf 162730942431240) (lf 44535120437257) (lf 129207851638955) (lf 102266795671606))) (node (node (lf 29139004497941) (lf 1482805) (lf 6107586579) (lf 3195139)) (node (lf 10404368998033204142098) (lf 855786745484361882) (lf 1826911) (lf 3522871)) (node (lf 11476967587) (lf 1017924579749298371) (lf 130307497435301) (lf 3252619)) (node (lf 837765199746654370) (lf 8560262142083443753096) (lf 139104127590605) (lf 126456320278586))) (node (node (lf 954848893111279762) (lf 30239992635415) (lf 52232641372183) (lf 3293453)) (node (lf 1286173) (lf 139100906021037) (lf 122610245099679) (lf 3342661)) (node (lf 6778363941) (lf 125907840344261) (lf 131407143526599) (lf 3359103)) (node (lf 12685025453) (lf 981897982156300482) (lf 131407411994831) (lf 128657088397396)))) (node (node (node (node (lf 1638537) (lf 1867876) (lf 1638537) (lf 1638537)) (lf 16040452263) (lf 5302214727) (lf 3080313)) (node (lf 118209782145171) (lf 101717040857240) (lf 119311307448473) (lf 3195163)) (node (lf 6375858207) (lf 105015911309471) (lf 6913024035) (lf 3539287)) (node (lf 127005338427555) (lf 127007486189767) (lf 13355938164705535475754) (lf 100067638165556))) (node (node (node (lf 5570224147) (lf 138555109113976) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 1513254010252525640) (lf 1720444884026638398)) (node (lf 119309428007063) (lf 105016045559963) (lf 14698496154) (lf 3457325)) (node (lf 270367) (lf 175925887369248) (lf 1603336999258325028) (lf 3457383)) (node (lf 58827831894059) (lf 1477224663142137864) (lf 1062978719843958954) (lf 119858981978166))) (node (node (lf 10182981046451145187346) (lf 1387141674136010772) (lf 5704818709) (lf 3350935)) (node (lf 102814874558611) (lf 4094124061) (lf 6376087583) (lf 3522875)) (node (lf 12013854883) (lf 55530505183301) (lf 1062975421309026468) (lf 3449251)) (node (lf 3288703019) (lf 58829979607107) (lf 1067481769849749676) (lf 138550948364346))) (node (node (lf 1237015) (lf 1396149973036613654) (lf 1540282755446259734) (lf 3244303)) (node (lf 499741) (lf 851282596235411612) (lf 140202699579551) (lf 3457353)) (node (lf 125905692565667) (lf 1026932878649893058) (lf 1071984270166999206) (lf 3473791)) (node (lf 15906349229) (lf 5167996997) (lf 140203773452495) (lf 139652204838996)))) (node (node (node (node (lf 1679533) (lf 128658296356966) (lf 1679533) (lf 1679533)) (lf 401455) (lf 14027448523) (lf 16712016057)) (node (lf 963870386017198226) (lf 1531963) (lf 977398781112287384) (lf 3391779)) (node (lf 12819112095) (lf 140200551833775) (lf 15772459235) (lf 3375457)) (node (lf 126455515504802) (lf 127008023109831) (lf 131407546245347) (lf 117659824472116))) (node (node (lf 12013707411) (lf 12148170915) (lf 5839167571) (lf 140203706269886)) (node (lf 7969714099905612644488) (lf 105015911276715) (lf 1024091) (lf 3473717)) (node (lf 10805821596) (lf 5033746499) (lf 128108474425541) (lf 3285391)) (node (lf 129204361732267) (lf 128107668906183) (lf 59930565189709) (lf 1490998))) (node (node (lf 99516339626131) (lf 103916265447573) (lf 118761551593620) (lf 3547567)) (node (lf 120407194820755) (lf 68723570860085) (lf 8523604047) (lf 3408193)) (node (lf 8338730055520019054755) (lf 11953940561512800755778) (lf 1612349146651181126) (lf 3187075)) (node (lf 7315267629) (lf 129206509478091) (lf 69826438324327) (lf 128656283091016))) (node (node (lf 47830836387863) (lf 101717107859607) (lf 122060287959238) (lf 3522835)) (node (lf 10805813397) (lf 4228341815) (lf 1144036915530023070) (lf 3342673)) (node (lf 125355869642914) (lf 1630279) (lf 136904835916005) (lf 100065759117336)) (node (lf 4228259887) (lf 7315497029) (lf 1076488969238724782) (lf 128657222615126))))) (node (node (node (node (node (lf 1597587) (lf 125358956118106) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 14027432133) (lf 679987)) (node (lf 100615582834835) (lf 828762948696850582) (lf 119311441764553) (lf 3162391)) (node (lf 2214846491) (lf 4228309023) (lf 1859683) (lf 3473749)) (node (lf 6912532515) (lf 47834057990211) (lf 136355080093924) (lf 125354526933016))) (node (node (node (lf 1695903) (lf 1917034) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 16040714443) (lf 208915598770236)) (node (lf 1261025489527685140) (lf 94902964506261946789871642) (lf 6376087635) (lf 3424553)) (node (lf 12819095703) (lf 1144019321196232862) (lf 15504007331) (lf 3424613)) (node (lf 162730942447652) (lf 1035945575865442498) (lf 130307900137643) (lf 136351522422836))) (node (node (lf 1220629) (lf 12550824099) (lf 5839151171) (lf 2064632)) (node (lf 50031738724379) (lf 855787295844221082) (lf 1024077) (lf 3424567)) (node (lf 3422871587) (lf 13624729795) (lf 130307766132933) (lf 3424627)) (node (lf 129204361715875) (lf 8560226109437932765320) (lf 130307900350637) (lf 116560715481146))) (node (node (lf 117110136316053) (lf 846776247694688404) (lf 1761367) (lf 3195149)) (node (lf 981886983952629915) (lf 103916399665325) (lf 69825364418591) (lf 3490115)) (node (lf 29140078338083) (lf 125907840311491) (lf 128108608643239) (lf 3441021)) (node (lf 12684992683) (lf 129206509461699) (lf 69826438291535) (lf 119860995244116)))) (node (node (node (node (lf 4899151881) (lf 139652607492186) (lf 4899151881) (lf 4899151881)) (lf 12819226795) (lf 1695823) (lf 2039929)) (node (lf 118209782161559) (lf 136901614297269) (lf 119311441666201) (lf 3424537)) (node (lf 2080595991) (lf 69823216705591) (lf 6778806307) (lf 3424599)) (node (lf 56628540203047) (lf 118210990497987) (lf 1925227) (lf 136349643374616))) (node (node (node (lf 1543675923) (lf 2031736) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 8781650092566125297862) (lf 210015244632158)) (node (lf 101715094462613) (lf 11584834533905444192282) (lf 14899962058) (lf 3162411)) (node (lf 1318945) (lf 175926021685296) (lf 1876069) (lf 3359079)) (node (lf 1400875) (lf 1477224663142154308) (lf 1071986469458690250) (lf 109963377180726))) (node (node (lf 46732801155093) (lf 1387141674136125476) (lf 102157552558725185994768402) (lf 3219847)) (node (lf 10404369013426501156891) (lf 1548349) (lf 6376087639) (lf 3359035)) (node (lf 12013838499) (lf 1613893) (lf 1062977070778040516) (lf 3375481)) (node (lf 1053937981860438178) (lf 1663051) (lf 139104127590573) (lf 128655343566906))) (node (node (lf 954862087250813074) (lf 1396149973036711974) (lf 1540282755446358086) (lf 3326221)) (node (lf 2214830107) (lf 139100906021021) (lf 140202699612367) (lf 3342663)) (node (lf 6778429477) (lf 125908377215173) (lf 131407143526567) (lf 3383707)) (node (lf 15906250925) (lf 1053955576194228418) (lf 131407411994799) (lf 1736788)))) (node (node (node (node (lf 147339658756124) (lf 136354743648356) (lf 147339658756124) (lf 147339658756124)) (lf 16040583343) (lf 6375989319) (lf 3080313)) (node (lf 118209782210711) (lf 136351858475188) (lf 136903762026649) (lf 3244315)) (node (lf 86441664369572614550798358) (lf 140200551866551) (lf 7181459523) (lf 3391835)) (node (lf 127005875298467) (lf 127008023060679) (lf 13355938164705535279146) (lf 102266661453876))) (node (node (node (lf 82814444134824463330082835) (lf 139654620758136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 14027440332) (lf 17114718431)) (node (lf 101715094446217) (lf 103916399648939) (lf 122060489179290) (lf 3375413)) (node (lf 2214830105) (lf 1597507) (lf 13134568224772871192612) (lf 3539303)) (node (lf 58827831861283) (lf 119310502125765) (lf 1071985919098699946) (lf 125356540198966))) (node (node (lf 10182981059645553156114) (lf 101716973740197) (lf 1531270608053633044) (lf 3449251)) (node (lf 120407060603027) (lf 8389107771) (lf 6376054863) (lf 3277117)) (node (lf 15235080355) (lf 55531042054213) (lf 1062977070777794724) (lf 3473785)) (node (lf 7315234859) (lf 12175256455500821782594) (lf 1135037413930401964) (lf 139650460008506))) (node (node (lf 30238247673875) (lf 101717107957911) (lf 122610110881991) (lf 3260687)) (node (lf 10805813403) (lf 1135011022429847708) (lf 1144036915530088654) (lf 3195211)) (node (lf 125906229436579) (lf 1026937276696404162) (lf 1044962122311188646) (lf 3506559)) (node (lf 8707709976289488486564) (lf 630859) (lf 140203773452463) (lf 119861129461846)))) (node (node (node (node (lf 13691617436) (lf 1884262) (lf 13691617436) (lf 13691617436)) (lf 401453) (lf 14966989007) (lf 16711884985)) (node (lf 963870386419859607) (lf 34638710399027) (lf 1117012018962530456) (lf 3522851)) (node (lf 14966595743) (lf 140200551833759) (lf 15369789635) (lf 3490145)) (node (lf 126456052375714) (lf 963883583378350274) (lf 131407546245323) (lf 125356405981236))) (node (node (lf 10403111059) (lf 12148170899) (lf 6107603027) (lf 17114833145)) (node (lf 7969822186296669536392) (lf 105015911276699) (lf 745501) (lf 3506485)) (node (lf 10805821592) (lf 97322144410151951708749891) (lf 128108474425509) (lf 3342703)) (node (lf 102815948431523) (lf 128106595147913) (lf 59930565189677) (lf 136351656640566))) (node (node (lf 117108525670547) (lf 103915996881045) (lf 14497259668) (lf 3383707)) (node (lf 120409073901723) (lf 4094074925) (lf 8523603999) (lf 3440961)) (node (lf 1351717) (lf 112713432342723) (lf 1612349146651181094) (lf 3219847)) (node (lf 4094009381) (lf 120410282221763) (lf 61030076833871) (lf 1638472))) (node (node (lf 47832447000599) (lf 105015642841239) (lf 122060287959190) (lf 3178773)) (node (lf 12684894365) (lf 4228341807) (lf 1144036915261587614) (lf 3162451)) (node (lf 125356406513826) (lf 47833655337027) (lf 128108608659657) (lf 102264782405656)) (node (lf 7449485359) (lf 893005) (lf 1144045712696787118) (lf 1753174))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ac31e48bd917a1842504c4450fcd21961b6854e8ba70b3416280fb10c917462e8801d0ba5281e117830f0555065e0cb828a940b006c00c85d4864b049c095889a86470c94012832293a30e14308897f08e91cce4e88732940708440e7441189ae1414208846e9403006c00e82f493ff0efc24049fd82560c9a4fdc613117a15824fcc26504c2040403649f7845e27d617e826e8e8b1d1430449f38452089c3d649f18912117a4f4c16f13d226724f7c127090927b600389c38012270a4f5c5090a162072338c75d0ce127a6461824e93cf0d0c1f749178aba245c29849858c12261423749e582d60b7c115824e8d13008c04286770e7a1a224f1c2fb0c792786114824e93bf089c43749dd84820a2a382c7550e09273e120860c8e4f1d54393468f8eaa1a3a3bac9cf0ee9276e14a862293b316b425b46f38eaa1bca4ebc4871099275628885dd1329274e36382708d9b1b9436649d18eaa1dcc31849cf8e6a15724e6c5ad0599272e02180e29393146c4e3c2390c192716237855d0e6a1c424e1c24b0c1927062c5854e937f08fc30649bd860618c24ddc07f12fa0c243658270937309c443e826e8ceb19d4011471f8e421c7a4dbc34f0a6126d60238250936701d423849b18476243a4d7c23b0c1926b630085ae93570a4406048958a562252394c0750e5126a6113824e9343011c4d049a780c2099a4d2c08f1261268e14b8067053126861a78460933f261c306499d82de22724cdc5ab0599195e39986570ee618ba3b6c5b90a61197e32f876d123926661cb8581091a0f2a4cbc48d0c4526560c5855e93270c2448e826f13231dcc363c7550d8d263e3b9898d8eaa1cca4c5c5230b5d262616882aa8d971c4c39086ca930f0014003852c930b1c343b28744930705bc12a498182de22ca4bfc70b0e9d25f603f847092f722e444f4979859e18aa099c1330a0925de0cb857a92eb142c29948cd860623324b9c30312e304ec198496f90fe0952371c8b90a65197632e86e292db0fbc25a496b8eda197c391853292d317742ae496789b218ba4b2c13b1269210e421872692c70a3c11c826092c317742af43b186a20dfc1d8495f888e19224aec13b014d256e03f895985fa09c24abc5bb0c4d25560c5856086b3142c2de83590a611b0e361876f0d1519363af864c92a704ec19a4137809a04dc05346678cce008a0ecc1df03b20cba4a8c37d08e5253e03f8472929b077c0ec83349297089c1384949826a0c1c19948dd809e23724a3c2d10661251609d80aa928708a4168824e8ccb199400b464b86ae14c2324c64b0c9125061c2846e927f0d0c2018378927b010404c493b832a15da49cc1950ae924de28d8552926b003c0564933900a12243fa4395872a15ca498c48b090124be17e8330925b1d4c30846f58e821bd2495c507030615ea494c7030ea1249e1848630924b0dbc230492383060a1a490c4910c45247e26c891d861218ca48dc38509b2246647988ad08dd1c3e3aa870e8e171dbc38549178e5e1c8a48ac06708bd244e2888911870a1572487c51d0c1919ee03080e10089195601186550cf5243616e82aa92170d041d049098bce18ba483c22704a5241614786229207038416646ad8cba1ab2353c7550d4d240645f872291ff04ac47ec213064d23ee1b7854e91f3210c35d48f78a12157247ac241062e0b1a479c4d90c6523c61cb857291df084c01548ed8d721b72475c183114d1ae63b286b88e4b1d9439246918e421a42474c6c30ede1b6a3a9c6570ea5239e319841b0c611a5611d82c68ce7008c06686730ebe1a52472c3eb0969230630a88c10c65238e32f876d0c65238617582c691bf097c2aa48dd887a115a354c239051e0a1232cc6590d51236e27488d987d212da46bc36508b523562e7801e91a71d943b148d18912188a444c1a911121db2467c85b0d6d233626986329197133423f48c989da1212384c87f049d1b0632e86c08cb7196c384472986fa1202383c4570e521d0438348c78e121c8435f47038eca1c0a462c535118721c435e48c18e9e22fe3b7876c917b1cbc3a748bb8a6a22e64408616916f13ac24248b587061572459c5090a6922c615486cf8cbe1b3a457c38b08de106c2ae48ad8e1e1d543b948ab86fa1572454c487090121fe30b887f0d71229e11c828f050d229634c86b18e7a1ac2451c22905ba093a450c2270316094c2b086b70e5f1dbc397489f86ae14d244ec5090a65226e244847e9133154c2a8840b06e5225e2158890912b072c2db48938a1616ec2c94891842e00aa447c50b0b35223620281e9003d222e0e282cc91131dbc3514887857212c2442c1bb0591220e290860c91031c9443fc7650ea121f60418081109121ee36487358e821cd243cc31b09ea18f243bc2c710eb04ac258487381c212c2438c6590e5121be03f827090db062c137486b8a461832434c17b0aa9219e177885690cb16c42db81f510c7101400f46678ce6193e00b864f0ccd1926324800290c314a41f585b490bf000c00b86490eba199242ec61704de1d3c42dc76f0d8521663a7861090af172c2e4801e90ab0fa4429c4ef095d21461878630909f0b8c313484d872e11f2425c3e5069921260c6818f108f000c011864d0ebe19ca422c6730045210e32b876690830d141a185ae907f023c240483d80ce118241dc0f9003d) (q (ReplayFast.packedGroup 6 0x75e43f82508043132411482dd0c4e131c0eb82010c661dcc3b887770d1e1aec359871f04a20aac018864f004219a2100c4c9040100864da86fb0d060084087810700aa1414055800f08690126252822905ba012431987730ee21aec36386b304e20aac08784c713690126252822909b2080402487e511a61e0424888ca8093137426f822905ba08043b387610d761b3c45f825105560aa431880490ce5080626e84df04520b7431384c703ae193c33688450e76080431887730ee21aec35989b50555080611482dd0bca080415485c10da61aec3a341d78452075a498c48b12612b6e017844908e124c604782851262090c122845b0682002a56cc04713e12b5e24484970f052b56305857495a71ec43c086bf0fc92b461b7845a959f278416c8acd82c6217a565c36908b526d611482d904a2194c0188699019922c64da845e83af0b640eb88b10d6d1afe2488aa08d7b08a402882510096033220cc41908dd140e26c8ab6876b1afc34886bd0dea013c0078357126a140c1da4ac98a3a1542563c15303992b1635b86b9117e23cc3198803099a124423f88cb011e1f02465c6c50ee209c43198075119523b616888ec958710f44024ac185fa1f0a55fc48f072e120255dcaad10891ac634b86990ca21ac455d81b8914b033445281b8957b12341e64abb8882145c34d48ed809e25c447682509573215c0e0c52b038216c255bc43d08e12ad616882db826a0cc2028c22905b6014412840ef84520c0c16880ee956705bc43f89e0951705bc29c47198ef219743b886b30ee61aec114830305a22a2a265c0170e32132a339c2010ce503be12882ab065e25c4198803101de087402a86830ce92a260188a88956310944f349938316264a557c69f0ef12ab626284c10c9d0b6611482d888a7094c30184530a692aae22084430c912aa62268650954f05bc5524945801e2512552c7250d7214d44d082529547122c550c08f08fd2a7e28b8a9d88961b4254dc189030e211a54cc48b08b52a5e25d8664952b154c2a781f302f52a4e047828485b30b64548c16b049d06460d681ab02860642547c8ad0c5d2a3610e8666951709441558971066203bc01881071513033402a86830d2d0c3e1878270950f14442ee86d10ee218ba542c67f00a92a0e215839e950325f43de4a7f8a3615f42b94a7d86d20d3253dc51b0a9d29e6305828483c705b4169821f0366078a065c0cb10bd29de1ae80030dd929d6284850b0fd617ac3f64a7384521b420f1c5bf03c51bbe52384158da21dc21c6c415071a000c3774a718982199238dc2d10e3529be53784d309b21fda537c805099e203a536c22f04dd29ae0de85b294d313cc533c4f50055107e20f84290795299600583490901174e0e585d294c70bf41554a618f7616ec3db4a5f832a15ea52ec029084a16dc37381cc94b704a404f4439883e10e252cc429074d25862888960949b293452bc3030c6529465288a55905a16ec40d4a53824a038a528c82d1496206a527c9eb0b7614c2526c91d0f59292e28585309493209c2dd8814948f0c3c3194a4589ee10b427e8025025218042b48480948710b43008a41804a13fa51fc52b09f708f430644f789f6009c27b4a3d8a52183251dc129013528e62928572925f08f4306815104c123e61318269047a05f2451c0e309691dbe28e836907d6118c2d786e7096a171441d47658a521d7e295800a8ebb0254142474b86860d943a54745800a08fc3a2475591f2189a3a6c01b01c511ae368856108d609ca3a5c5af0dce1762372c14d0dc91d26149828f0f1a1ef409d892e8e8f05bc451474580c21d0e132826303e205f23a0c3eb07c60dd422d473d89261c862c086228e3708a40b7824e8e2f090c122800a8e2714741b486ff87d60d3237bc5830c451b9e2d781e90b6d1b960f2817a8db308bc17e818b04de23a419740178db2005a001c6d90005008e38d80228cd71cf433546538e7a194a328c74d0ca11a0e3a686828cc71d3433146d58ebe1bda340c75f0d01113e3ae844e8d5f1d7435746878eba1a1a34dc7550d351b463b287448cef1d9433b41498eca052235ac7650e2d1ace3b286d08cfb1dbc33e466f8dca19ba08bc6e5022d00de37280368d3f1b9436a46938dca1a4a19fc721067d1a76390871283c71d040f146098e96182234dc7470c1119f63a186088cf31d24304444f8dfe113a19fc6e7067d078e35a81e28cef1acc0f141498d3a0522337c69f0291045e34d8116806f19f401b40238cf2008a335c6770045005e33780168cd319a400b46538cd6005a001c653000519463288002922f142448b499f8086267a514c51d1451065e121819691c308ec470493b8a4e24ea4cbc583132d279e20189e692a309d413881830c0e25442bc4a37803a0be251ac3e9095d28ce4c8863094630fa429185ed0b5d28be2d384b4945b093c35dc7550d7528ae12482c68e731d9439c4a298b8a16bc201854e8ec718543b18750944f04941634a2583860b12338c6710045288e0f481ce886310c42824a2181e60942336c0170e3619b250fc4e1088a11ba50ec4bd0fcd286e113807f04e61b2c23a464d8c9a000a50cc60712f91bae3af86ea942f00ec07c8070942b05540a982c48ec71d943b18626831b063428a855e942717743174a1183960b12507c34f0a6928361c7847c9417) (ReplayFast.packedGroup 6 0x12745ddc013078d2ee62768bb781ba12c25dac48908b52aa62258aa8976708ec19648e78a3e148400541ff82520262085c63111ce042c0ff884497632dc41188650975f018403480e48e231c442584bad844e09ba5d5c12701352ea6080806a974f2e941378271031601fc3c44ba58ff62b5c3e449798276184c3ad865d12f20cc235ec3390d792e8e2058374974313843174b9f892a01aa5cec40307d92e6e07d80e2973307940e64709844e1c225cbc5230bd615ea5cac17d04cd2e4e0be8260882f11cc20b8470972305b40b2885e971f10f422b816f171a0d4c12982550c0a08b407a85330ca207843344b8d82d208ac1294b8b80fe029a494c92908ad1c1e0278706967b148c2f78b3c918f048404d470786ae1c1c4634b89870a2e1e22284cf08dd27a6168822913d12e1604b828a97071c3c2814b7f888a2dfa463c16f118e181444f4b818bba18c2491c07512452dfe270847096fb13843194b7b888a133c2384b79895e10b42d7410d8be213bc31e410b821604343194b7781160a6a5bac21303392dce09d804f014d051e047829a8287051c0a1824e8b8314742e04b718466110c36849518d8e1c3c4a84b6f85d6099a5b6c5070c192dae3638b698ee6247a548c2df15212d9e18c82c4806f012c01b4a2185c228825b2c48b08c12d8e31f82f896c3072416640bb852e02ea5afc21706512d760e4831905992d6e1718309044e1dcc3bc86bb0d8e1974127826f03462d66171832e96af073c1654b55844e0c1c0418270928f0bf44a34b53899e25f21dac04f076902a605486c304e52d460c58a1b870a286a5a7c19b0af525fe2f1867086230c4403d82708daf18544bf847287af194c36b433b86760f5a5a6c6cd04e52d2e04184709693184c33e874e956b0c0455a4b4781ea2d1607883309687123c23f4b4185ae189a3b1c2dd0ec52cfe0b882df049d2cf60e485b096770c241374b3982de1b8a59bc12b024a0b2259ac13b16670cc449686de966314342878648876b05bc1da8252918f05bc1ab889f04a6180c46347558eaa0942597c0c3017e046c09e4b2d8b020e7a4e2c56100fa2a6a4bac1210961047e09e8119023e12c24a7c51113891c4621284b4823f047c09e45c782e225d22e2c5c70b8a007a349c293065b019c13141ab831601fc1c2800f129e1c4438a86590d261b340d580ab065a09d2595c3890716211a594c2f105e6007a593c6cd0c112c9606c84b496470d041d34b21858e079c1664b1f844e0b8c4f44b1d8d2a0b2c1078a2296330b8c0b78b188eeb141c3ba8530963709c410183070ce12c6639386bb0a6618141274b17851e229c1418039062a026a58ac317058919e633c85309627143c115869a96230c7c04d4b0f8a1e08ac3684b0d851e0a0a585c48908f92c2627985f50c792c1e0908098960b1494581c5270015080e138820304e52c061b586ce95ff1204214890a95fb10ac48544e389c618ba57dc03900d52be602781d68ed702ac34987148d3f1a7c3b54af787720d041ba48c7918e115a33cc8710cf12bd60b781a891ab173446a4af38a221b42577c55d0c0611ba16dc2db10891e061218780909b21343d24ae582760cca56bc18b14d92b4e28a81870abd2b161a18ab988060dd2544c4b113571d1c23149098c4a190a426c02110651dd61a7845a8e43011c0eb437f86fe1af238cc36f0d9f121c22d40518916117a024c4990ded0086028864500420c0c26186cf097a1f9c38c84c90c6623cc02484cd15a51b3e26184bd0ee9137e2a885550b060dca010c05105ba08a4228872109a6137c181884d099200843b387610d761b3c1288a890555213626984510eeb00843b5865d07010e0e2f383830eea2422390c451060612f438c86328d7b111c23740558afa188a028c64500aa0142358c43d08dd014602881118fde03be25c880a80a3129407780510ee61dc43bc86b30cba0442357c4990e41137616782aa85b3023c24889aa82231aec11487ef06060b4455a832f04a2278415582a905b2087401881630d621af2028c4a504521fbc3c6830305a218cc479863111ce13343ff86bf09221ef446586b90d66014408841b9891a2132077c4dd0fdd01560778451158a2ae43b987710ef21aec32e86b30452202c18182d106620cbc12889e105560aa416c8139043a00c40b180550cfe1abc3248a9f03712b165728ab9860618cc36ec4d3101503be3228451094a0c0c55c871908a208a431988f311ce133426f88030912226c03a86dd0f222a8c3e0827111962b1442d86b30db603ba55cc303094a114455c87190c612ae632284a508a20a742ed8aef0e3218cc47984cd15ae12bc258845f08b6100c1a1874700ca016c41d80e3004e002c55c89e695e3294c25a4aef894a114438c86dd8dba18cc06284cd09612bb62498ad091db23b42574aeb8aaa2ba637285b495cf09143064ae58ef219741818ae385a225c2570c42909f92b7e1218add8a56183250ec24311050fde1fb84aa936b1d1c25a48ed824a12d21fcc3f90a0921fe0cc857a8f03064c141474781f200ec035473b81f2118a36ec22905a225c415586738d661b72088c22904a20aac154804b022219ca341c5c30c5519b61ff864e8b83170c2aa44dd86060ece11488ec861f08bc187438185ae25c2087c4c3143900ce08780330199080621983810765))) (q (ReplayFast.packedGroup 6 0x13643fc4ce989b21fea673c83309b21ffa672c029044207da66dcc2919b5338e3ff894f9066207c4138cdd0bba253a670c83319bf207c32b882699bb207c1c287de834306840ae4cdb8cda24fc66d49eb93d6204c288881099b712d415a862b0c851fc626187f0985314846144b39904e205441787a50a162ce266cc5270c1922ee28588ba8cdb091c44184ef19b2091c002871105820ad406c84af0c1a0f6c0a8866c99b333641ed8c8499b312cc15a862a99af1b143a886110f7e1e3c4ef880099ab0bbc00f4cd384761d1a625c2e91895334609381210599333e090803f014119e62858678917b22f46044ccd84920b32665c51b090211fc2148bf4999306242f0855e96df08ec5b74cc78e22279c25a47218e42118a662c2370cf9330e2f5863c9983323c3064cbf847e002a65ec60b04c932ee28d8b4e9973024c2424cb789162452065c57b0af2146c2c640c7818e032a65aca6913ad32a6582857a94cf022402243958a360e5227ac12504820b3419581e7039d132e279863b0c6e299c27a84f3196a0664654860b0486132a654c199051632a423d8a5e996b0914015819918b11a7e34f82aa9893121c6244cb3863a32c618f802a995f118c058845a9957056c5114ca3994613d46554289863e022c1444cad8736002a64bc097192d32ae65184f3005532a65c28c59192e2c14265c4cb00152e1618f8b84994f0b8c19844cb873615ea1c0c81b099a1e4c30787e3001e18643ab87590eb6078c348871f0cba13f4251813b0702129422880ad07f203cc2654891885a04ac4484ca583b2087c0d64ca3812a1212650c5ef0bda00aa2b8c4f5012e15c42424c9f87d60732622cc4505893276015831d149e18f24fcc9f9193701b400c817c9933066418e8282992f17d42fb802a992b29a42424c93802a126c05f4c91862e18f2647c23f16b308f4005497f8bca25fa36bc43d0dad19b60148027003e03941f482210ba207da0eec9f1176a0404205801e821712c425780d907c6007a078c2e30dbe1d9c3b98b590662213c0ee810b01e219b2646c291002528961768a2483a3079c0e84c8b863a314a32bc5dd0cae2582541c575150615da0e3c1c7005532262bd85750afe0e7a643c2cb024603921cac57f072932163158c8385de3206176801e98ff0bbc46a4c7d87a2199a63dc3090f65268e13089a304cd31e60df82c498b70b0462d4c7780b6305263ac43d169121760c5885c83c305c444e81e1049d31ce292800a98e307cc1334c6f89de13c401549e58c9a27943274c6d8816118a635c309106531a60fa81f304d1319e42b85b0891f11f4242848f0131289e21384ae8d5b00e404c432b8256289a0d3c18b0a1205bc29a87230e5a216c35686c104de069c195824e98cb182c2bb8a3918c708540cd4c61861218d20e6c5b50b5e08440e64c5d8b5e31742d94c5f85fa26e262ec52b18b7083c0e64c59812a0a2a62bc24700153156003809a98a717dc31e4c3d824230f2628c12b1899313e2bf8574989b048c2584c4b81b20b2a624c39308f9246621e8918988f14442c94c45835e1652621c48d1805245e2ee891698831e5c1178794987f05bc3e54c3d807e038a61dc2fd070130e626187ea986f14242984401883a100421b4c3582020be24c2c2cd02a60672304c43d130a18241c583890d9a26e2619c22700fe013c09d886f0d86029a618c3c90796101c1bc4a4f842a00aa010c24d00411d762c78a4e8b8f16fc2e345fb848a1d722fcc5f9005217ea5d8c605176130be316884c804318b40104b1784822c5a3a5c3450e950e3619e838c94bb10b452e49698a2225a252fc52714bd2f262958bc8962b090458a4a7d8a3e29f2563c20d158d300e2118c0297b315045ec4b99829a2e62583c03f160d0e561ca802a918f00fc4634c2d910e243a615c2910091248e34786a70156248c0d44935808e24d2614c2470c19309e2488c258526188a611c241062e0a0a610c239011e0a341434c1f800a01aa5fbc23913f22fdc0028bca983b0b743134c1b86122eb20edc1df03b6069a60cc15503352d360aa860c8e6f2d3439b4c17829a05f21ebc2eb0c550b961eb82e4982b125422f4c1380ce099a608c23910d5303e003806a861b0c344794c0d83ba078419a4c0b861a18ca604c5090abd2c3611c8b0c8b7716ec28589570a660b3c0af8260980f052c0be4733861214240c587330abd3016269891c98070d1c1d04b698e1e2da2600c22704a11d2e1b4874a89cf044c238441b80fa139c2384419883610625ffc30910dd2ff61f584ae97f716342b9430b86160c344bf4bf9845e25625fbc265007227e25fac34907412fce2d184ae97e300fc2584bef86920e9a5f6c287050a055c5ba4beb917a15725f4c0e105952f9e231805b09411bee37d843497cb13f423f4be3868a0de25f0c0e109692f7e02380ac97bb0d141ba4bdb8e4a1c325ecc34517452f5e222841516f92f56020860c97a708c40c28b3a97a30e7c2b94bcf8186030401c80a0979b0bac11d82c49573210455c4bcb850e2dd41424bc9839616d25e1c26504c204045e14bc784760984174c2e705d2007a5e2c23d0a42099413085510aa604042058bc383ea007a5e0c247138b092400544758e5e1c2c577846f08ea179c301844708922712577c72f0e162bba5dfc29300252ef606c8102893b) (q (ReplayFast.packedGroup 6 0x31445f18d3500152f8e25882bf121d29ae1c087230a7a342452881d11a7604ac69a8a6b06c6002a535cd3b025629441c087230a7a34246938d0691230ba413347238e4631445288d3b14d634d41c081d111222d6e1b0800a91232b144488be294d734ec266872314a20e040e882fb069e085c18c820f0626342459e8a6b17c6182c07083e3158a0b2c1e082e908be017c00f82ed19da20cc31987bd16b61e9269ec873001534ee0e8838114a234e64398d3797fa002a683cbe3085a00aa67bc5810c012f8e2d982c1096929ae10b8841001529465288c51070214f4684832718a20e04528853d0c76342451aca35005529465358c51064e07441c08a5118a218ec55cc4af09622b143368cf694d707441c08a5118a200a410b883710822ae400583c10772117c3368039096222a431d84fe94a324fc6838837005612bc52e842d17c6007462e4837842e29ac62e4381870220dc29e8a51198d34d6015842517c134ce4398753095d269e11f89a693ab20ac3e089d5104534c626187ee9a5f121423e8491160d34ae21d842e9a4f100c1a18372974b2e943d948379a4e0e0429e883706460c9c01489e71a5618ac25a80fb15ce038a696c7d30f4e08a41554d2b8c8620de31d88369a5333d43e4897d0efd349e01389e71a0d262611489889a4b144463a4d2389861f1a68cc84d0fad263e0148320906f0e0429e81d10c1a12c425780430ea50e061c081d1131e331a3a9c34300150e063918c5105f634643158cc7059e19b422f83c10c362b1425784cd0c760c9c01484ff09160e0431987730ef21d4c32e861912e21e3a1c0c7d7105a0e0441b4d218472099261fcc3f0f2d34761dc8d1e9a331c8c6288d19064e347401484ff0c8227c43368cc69a3b00a44f38d1d0965347e1a0839e9a3b1c8c012866d08be346430d86409a3318ec3918cc7024619b42578403068633dc1ba4d17896a344e070800a94ab1dc43194a51857e1832391c723127e074425a898f81c20afc00583450c191c8e49f8d070e460c9c49f8d0710a600aa3a6cb9b0c551c8e012893f096a263c257863b0e9a0f04014872309fe120461e80fb0c5519b601d866c931f24fc257863b0c851fc63f88834818700fc04d866d0185238e524862691831fd4451c4c310711d361bb837b000e1d32414c01b003a0bda391c3b906820dda0e8c1d118a200ac4518829131e1c8a414c5210a96344a391c8a303a231440158319198e0ad431589e7095e1334123831305f60d3c3918cd9105233b4460863310261dcc3938cda9183206c3d587c3104a295458f48298c3a24ba391c8a3198e0ad431581d113ce12bc2668c5100560c6417d834f1a2e20a439188c110711c8e30987230e9e238c5284d17914633f61238cd8914707444518c510056083c10b8d170a42152c1b785b11a32279c257861b19f92d4640f87df0f7a1e345a887fe99fb23bc015820f0a42057410b80091a36297c121823d044a0bec31d84cd19f9346e23b839e9a2f263c45180251a2e0f0468cc00508be19b46634d17804a002400283750036038c6634d158c4e1f2c16e879e931f14ac68448a383a20024451898f0a42152c6888d130056037c09584b313ce0f8c0e583730b6215fc3004d13848e084c0e2815c9a230c645c0c31b0055263e45181d100120bec1a7893f06ee2f24257812b005623bc18c8313131e2e0426689eb1066204c31987730e4e14c4685ca4910612e0631582b50969263e0e284cd048e1604293815d02be263c31987730ea62bc6308882e931f206c41688bb106d204e40888130f6e2e04486c98f13a9228e0048005114614f41bc893f00362bc425748a383a2342c1e183c11146152c2bf8583121a279c684802b02563424626802a9a1f339c3194d0d8fa61f1c57c877e9a13085c10785b0921b0bec68484af099a04ac448802b11de16bc107815d044a08f412184b5018a03ec07b862b121a33f667e86330ee61d4c3098c2f0fa533f6412883710ba1f0a486c12b05f613ac14b8bcf10621e9467e8cd719ea1acc48648a380120de449f8d070036228a414c829106d1c8e3918871117e1d5c3198613106d342e00483730036100c684c8a31a0f04ac09184b2914700144514d05804e00a4193466d81f2038a0e8c0270cda00a40e88326925321343e841d183a219b40148027000a13bc257871107b6038c07c892919ef0f0422f4ce584522432494c00906ea1484494860c969b2d342bd492984860c820e8c66d0052009c0048ce50a42152c67b83db07d2137c1b983c10786074213cc9290c21074600282fb0c8e18ac5948321048607440ae828104f2340c1d9c3b30fdd340e05f80c101fa01c2680c5110abd0ece3e887a507661e3267fc7ef087a1ffa67ec7f10c221d4436884c319f71fb428887ea99f31fbc3d288dd0f1933de3368029004e214c1934cf58f9210f43e34cf387820ee423e4ce58cda00a40138009000a0de449f801b01c633941934cf18a6233be26187e899cb13bc2594cdb93d614d43ae816f0f4520a64148817104220d45c089010eb919b61238883048e336c66c8711056a18ac06c82c10cda0d3c67784e9084a2f2448b836b19c9245e4188a491066207c41388150ffe337448b4cef848e1c4415a80d9058212bc1ed8ce5803e33940a8860c99db206441187c10f52069e11381a699d7) (ReplayFast.packedGroup 6 0x148c6e3c00b1b8b09243064dc3823e331c0708dc199fa002a6d5c429085a15ea6b8c11f0a7a331c0708c570c1932f611387bc9487206c3d581a70f8521c663587bc90870c243dc48299b421fba3a9c1cb05990706521861b023e070411d845f00c21d4c3b4ccd900151d4e08f81c10ea6074422f8829158a1da2409c7b70612204a3b4c45f00c208ec306800b07ae08ec5e4815b058a20c468582cf102a1dd4438876911c520a6034875304760dac174801f058a18340df81c30a59070608f81d103822f841eb834f10520de41bb801b148616040058bc910860b3c4f58d0b16b214c4438876912af238c418484384760b140a68d9c8ebb1d74421895696b333bc40c4a43823e0f5c3234829823e1d4e11d88c4870316bc6c38600838308ec201893f05d2152c16286951122038441d81bf0ea5047e0e8834f070220a408f8b590c56186c30e8cbd14020de41ba845f1abe16046b581011ae2109400f81c10f4a21343c0c7cb0f9a069c3d641c18f02290c27f81c10e2e04a45e54cbd96b2047c1c0862b05e62ca42018d9b0c3a18346b58dab197929060148a409b7b35ac22f4da583320a0a68ecca11795047e41483810a7a15f42c1801516b2369431583710c1a186c30e8b29044a117c6d98101007a1e5c00f811f001601ac68e80c10486070425880750f4a20cc2ed84cd1b7a1f343d6818b18c20c246dfc991175936f64de87730d8e25643de4dbb931a209c6dcc9691b6f33743ff4db5932a1e526d9cd6b198e279c013866c9b631e844fb8794935b361c3cb89ac96b320a432148c58a7a1832414c38116b220a42be8581158a23141bb4b598c7e0e02462cd6b0c36117a414c82916b223126d7c8110e361e826d4c14f0c1923166d4834f0fa2207c40a88c50f4936a66d485889b5b08e41478d210c1a36ae0a887429b530f046af845f1b4f28fc6cfc06100152d465a887a496b30e04414853d0c1a2d6430d845f0fa220c401e8047044a0b5c40f800b0f4a090c12887bd0d6e216c4fb4b59937e2d62414c34f1b4a0de449f87d510521fbc6cf84c310321ea4462c50902de231438d48299052006c6cd801d0c1a35ac1338151172936961c085830a7a349c2a584df0036368e6cd860c9b43130c4184d9f8986208a6cec26704c20a4c0364d9b896a23b44e549f7831627da6ccc7170c190e061c086449ab70a0c057828a987330e4411482b9ab620aa6b0c6331ac217746b24d9588fe363621483a09b0330bc3e84d23807e002a560cac10fad1f5669187d49ae704842424ac395861fd26a0c0f713952de6032845e8f2f0fa45bc41c7838e1e5a69dc4d90f9134766b9866c9a1b03ec4e547978b62293c6a04381870214f4323862b0f2e365468380fb1b19341e25884b509de279a3cbc3810c8e18ac167853d03a2215468684f109d618dc68e860d1aea16bc2d88d81044a100c0d781e71652007c005810101fe0914020858b07820f0c1b780bd0f4a1e5c6c58d070551343642a83810c8e18ac167853d03a212c466184af01f6100c61e801f165206f401581190c1a089438b858b018a0f041e1836f19e6285c3d280bd1a1a362c69d4d978ff625f43c44d9589e2009c4f384ae9b2700ac06b81bd003d36461c289549b1f1f243d982fd174936364e5860c8f2f34343cb4d8b85fa1ef26c4c0f304f135fe11786d09acf00ac52f800a870319141c088ed004e279c1f18af703a236042c34d5981022caa694cd290f590e061c08586994300e40054381870207445188d7f0b1a2ae41e083b91942360427f458585321d0a1c0cd671ab216141e08d6d06f224fc1c04d598c8a359c0e884ef09d6279c25a8d6b1ab2117c1e0858c9ab334741bc802b003600742fb89cb0446297c6ac4d878b5e08442da4d859aea002a46ec8030fe61ea446e87909ae700943008d729ae312bc1f4845f157235c46c1c0250c0106f62f981bd0b6136066618523146213c431b8b970b6208340154ca18a4628c423e84ed005632842d8857b037a2b1a6bfc52314620de449f801d0b6a23b40e381cc983b210c60e4d159a1618443a8872511a620c42988d149afb18f46bd84ae8fe3342c1a787f10c221d44392883119de292c6ad4d5f9ada357a6bdc42713cd35e66af8cc708be13c43364d7786121eb26bac52b038e16c26b9c0d301ba35be6b7801e8ebf120430680950ebd35ae2578d6b096935c6258883b007635be0e0800a988319b413347e19006208c4a087e093e727cc6204d6d998e117c6b5c1250cd924064808a4a9ad30664145478189d213b42fd802b0f02002a530c7b70f7629845254d67895e357c49f4d6586061f326b1cac5095d358618187ce9abf12bc55c8d5d804e279a1c0c4b500360e026adc4c30fd935660e982190ace18326abc81f0bba209a6aac9eb0ece1c9c6a9c5311029352e11d8d4a8413083c10481f699f333e43ff4b57862609045ab4d51863213bc0154d4f838616d26a6cbc10c19352e123817e9a93182c2958a6a9a8f13ac23e48918476224250dc7ad0fae1e5c3e287cd0f921dfc0c584d9143532fe3068a3f197d351609584e911de00ac10b857a9a87099c130828d00d935060ae800a9a7f08e41334d3b8556341e3598cd697c70a346904a6b808a002a528c8b914951c8e283857b13d50e064cf80e283a307441c08a510e4614f46848a6b06d2)))) (q (q (ReplayFast.packedGroup 6 0x299e070824914cd05760e5815c9bbf03f407f8262941b28346474cc5892a2452555c665155633143244ddd848e0b2a6edc20f058d3766114867c9baf06ec1624dd5887a1ec2229c7250d72114c3684dcf930e37126ddc2d1065d299e02d8a66993f00242948c9e97930f8c5e44c4b8476312c00f4db981be12c26b8c4ed039200aa2e9c52b048e174a099c0170c9e1bf409945e78bce0e2c2ae4133908a10d40994b198a520fac58c4cd59ae2289466a46f98df210d26b8c2c7058a03646b84d79965218aa37fc5290dfd0ffe1ff85309ae3070c00f4d6187c610323b6c34f0eda03da16dc64f05ca0b6a60bc1e5182d0c2e317830b0c65356e22d8463092a1d1a530c6ed06b5224e39c8a611125258640f8961104d35560308462839b1a0c0f885c30a3a05dc59483e3039921463e888510f79352e60184ae907b125441e4d4384721554132851f0a42347269fc5130ab934d624283bd08fd34c628e89c699e301a42314cef81ae12c216ec2dd04520aa2676c2e303ad151e2a380f69903355c3184c799a6a21ca61cc3e510a52fa618a89d4973f091c166821916a3037c0154b3d84922fa21c0c3eb069a16bc215838096330e3c1a64a8b896212bc06c83df003d29861e784ae9487118c5cf845a9463300c24249d5862600aa4c0c45b08c6019c25043e587ca002a4abc3e50055238e34a82cb041e073a46ec02b01be12da462c821102e26043d342ad85a20ab2442c303158102ee00a80ba8fb71fec3fe87b3031634023e2cce716a11e5e174823b1b391d9e0c587b08e9b224411d81e50f2d1cb628489108e5715f42c0837a8d83207c3de818b19c119e63e287db13ee1eba0e8c21103a1196e1768884878708e46a141bf96321d9a08fc247037e0b3207bc11f000e0d0c1a2820701ee2312103c62b096a23b430682b9173503de08f8343068a06843a68009000e0d3c10386431a0e13c42758d6b14a62e6c00c80f712ae27541e083c306c216040be865b1a7e27ac6858b590a621cb436087d51b4236bc4f4879a8cb7342c66780bd0cb6099c11286788cb727ac6858b590a621cac32d87a511c623724eacd0714a6006c1bd861b1af1255e1b48828922f13a4276802a918310b42ff4207823e0d0c25a80d911da2304277802b040e20a2471c84f0ece1c9c1058cee9183047c1a184b501b213341a281a10e9a245c1038957099a0d141a788c1139e183411d88e306f1255e1a2857d139e23041bc8773131a34c44ea4917899a0d0c476802b085a13a448b8345139e255a48bc345068200241a7836906c2273c48b4957868a0d040048b4f11820d3c6e987730e4e26344ea89571a1627ac678495786c636ec61c4917969e245a33cc82719fe19e440a48e39a161dcc393881504172a2c52587a2840f0d141a0836906c20d9400f81bb0b12183415c8d4b03ee082c103857a918b0d0c257474d823e0d0c3a684ae8fe30a6c142474d823e0d0c00387f10c8e12d4476874c90730bf43e548239ac218ba3f8c7f1023e0d141a184b5107218aa3eec62b06ca32020e3c1c70fb91fc608f8343068a068425a80d911da1904277802b10461fc41b0858c90730ae43064823868a0d042a5836306ce007c0dd858b0c1a17dc15c80cb040e07da3cbc2e905890de6438863283a308342bd41c78fda20743fe81c1887a25020d0c8ed0f2e361c015411f823e07040e8834f038e31e4167837910e612bc2588d331b92221c4f382bb19b20bb40f880291046358c49f8d0b0782117c0d08ba902ae356c6aa8cec904714f40d0437998f2071c518811f038207442668ab117c212d447680d905720aec1bc82ed0c7e186c30e860d118a002c66c81570bf20a0c41184e90056088c10c482385da007c1a780a110460ddc03883c3017e207c5218d570c5e1dcc3828cf890470dac413881f1066355c3178773131a36e21bcc11f18f2071c55884b505760ae406c88ed17c207040e88b3d19b220e4277802b118a18340ab8823146e0de2411c9eb059e0d3c4ab83c106d6117c00f8ba903da356c10c8ced0bb6238c3b38727131a208c4ca8a6092af28dc1ba4839823e31e40e38ab1096a0ae41678b3d19b213341a788c51072355c317877111a6255a0d0c9cf034131e60e3811f03a235c46998dc9048e31e26b8cb3d048e0b144e2c15b0c19071e08f89c51ae221cc25784b10216221c06f81f107d2002c29581c69ae3074408f8dd71a2e074408f8dd7139a371a4e2c11f03a228444e28d3c99ef180467b857d158930b616185b4938b074408f8a11138a345a518cd71023e07446168dd7146237646ea84031b9d28c60e8811f1ae230b46eb8a311bb3273468b4a31946235c461687971bb20e0431b85ae9bb335c40e8811f185a375c4e2c4ad138a0b1a6ebcbc9095a1d4a4e6c60b095a2732508c2471421373e6ea84ad0ea6271416681c30392007c080800b1b9e34d26eac4b5057616d23a9c2470ea5373e094804499b713c412480e116ba34d2616cdcf023e35c408581c30a7a16c42a58c2d03ee082c1104c2d9ae230b408f4839903620b43ae88389047208c66d88109ba7355c3174dd182ae18326b8cd711b9f28c42c34d559aaa238a6e4c4af0962100c06c801e9b870c243dd4b3d9562345a518c11f03a2370c5188b3d1b92091c0e58dcd8056037c1664dcb85da18aa6e4cdc3023e) (q (ReplayFast.packedGroup 6 0x2a063e88e3d110a2c9c68787730e1e33fc3ff878d19ce2a02593c805104a1e4c4168ac30f86144459342659c82099425881071b5a25a2722c34b0a5925a64b4891084cb3904722828f047212c4257860d020e0d2c296815104c9391671e89eb1c8a355c3e889bd1c8f35fc3b84d979b2e1ee2722c8050fae1e4c56187c3164f08bc593895a8f9f1f343e48cf50f9d390e539862b01f60bd2539c4050ba911ae539846a9c8338f44944e3f86060eca34fc8330d3e207a1dac8150f4a1e341da87de9c7b18fc4144ae395c623a44ef495f8892257a5e2c17717891f3e3e784d9150d3816363869b0a2238126b0c1771131352e6938d3b9b0e2e642da4c2589323092024c293009133ce4c7863c98d323a44adc22f12b529ce24c862292d31234583847e919f08bc36886c517fd21ee52b8a730ee1041e01d80f900d9024e083887b0126186c22f84b108b603e407b88571b65024e083887b0c7e024a0cfc7d1103e20543d288cf1c65024e43d81070126160c0cf8322870302545e543239252160c2a38323070111ae6ab88270a2211ac3b98379137a34ea191c5c3064514fe2a3853e812724a4049881e92c335846bc4093812625844b44ba587de006c61e84b093d307cc63489e904c125a6419869f9aae1a7a4b0c107012616243e888330fde209c6ab89bd0ee61c3c4c6896112d2060c1be88a7174a123423e4ba580ea140c3ff4093820e024c5d24ceb903633ac3db822f13252e963e888150a121fb46a5453f851e14fc4e3487b90f6207a4f4c03d00d9253e24b845a90f727a42a38829129e041a3edc7db10f62e924f4c815020e33cc414858909261f443d289e90b723432467c8cf0e35360e2628b909a87009c6c14cf3820e20a46798d4288d7263423587da9c371f443ff882719ba1ef42888e1a9c77148427d4d439052041c2c484931a8637c62e88d0c9a8728fc69a80f706d60d842ec81f503e6269c0054d358926116a679c547129f186c22d453f8a7e14ec6a1490d847218341a584ae8d3f209c3de890d10a10e063ff8cff19ce253a191c51d0aaa0e040bb89bf001507ae147869e833f186c2a440938b12041c246847d071e0e4c5068d3519e61fb451f860d095e024c0cf8ca10b5216b41918219044607ac0f682669a971ef46bf86c513ed343607b845a988312242a44bb78296002a5a0c7ed1223352c48847ed851e1fb2488cd2f09611fb651f82391b5a18345e5852919411a7e35f8bf68bbb001c04c45499a9611f2247c7ed0bba1fd2235c6c7131a244433c4107820e20ba16bcbfd176d09fe11782d716820bf434f41078c8e1914083858704fe389c2c584b1095e18e42138a4f1c76123c6208549047211aa620c0c51a1a03ec61e828b0fa2362c620448f895e12c46f8848f0472152271dc10704fe389c2c3858b0a8e2cf430a874f0eb21a4471d87d11c4b207c67f88271c4a1e9271dc4af084e12c47138d35091e01d40478e0288d71f4423586129c6b109c1f7427f84fe38e22a4c62b11aa152471a48df88c633c446a88df0c5538e630c874f10b638de3e8881f1c6727dc3de4e05903a27dc3dd4c418c1a310416786190ea21acc3e88e050f790c7e46a862b0aaa07c417a427f8c8e1914083858704fe12bc2a3831f16322cf44ab87170c1a14ec315802b07b62ca430c874f0a0e38cc3e84e3581f2099a496c92d0fa21b4c518c9890f4922966dd87a484ff191450588a5096212bc3368a3104fe30f401f898f160e006c07d88e7091e0fbc315860d180600242a48d47049602d4134427f94162c6404a827f12ae220c0054e3399fe37643d24e038fde1e945b9878c891f34d461e803f0036123c1c783ee966b2cd43c6477f8f5a1f246ff877e9b632814315498f804e263a58cc31d0c7922967018a0a863f0c7c31e4861849e1e920fdc683096207c407d801e820f191c2c3851d0b86151c2aa815f039a1b9430a88610c1a1c5c3e8874f10b61d4435c89431b6100c60188106812734d458c80930055041e197833103f6041c4524b199632002a1ffc3fb07fd38c63cf85090f4138be3e587cd0f8e1f242848c749c5b0b443d24e2b851a026a555c1b7155538a62158427069a002a713c027004a17f2712c5111bb12ede5db800a9c4714743068bfd0e2d11ae235881e9b2735d46c9800a88d71ffc413846b0f7938861f486e698bf08bc62f4e1f823a049c0604d7f99fe35fc3de4e1d8bfa18f255ccab91679386e4fb887b12a9386608c802a88d714442354e1783161e82620c53f188212c270ac4b108c6048c3364b3d967a12c26f0c3e91bc111ae3a7885b0eae1cd43a8818b045e11aa703ce070fb1384e42485609c23001c1f74e0f90e6123a706c3931b9e123a705c56104da19f2704c7f90f6e37fc3c34e019c021ff2703c8110fd207043fc4e05845e0aaa701c4eb024e048c51884b69c031e2c3dd8dff82762e2a6fec2d104521c82518cd35146137ee18c85d300152cf63368462834314a41f581a093b303844ec8b3c84b3096451e4c5b8c76316c25b4df980ca30526fbcd6b08c537ce22f8df308b537d63a3845e9be71d1c6634df1896234d401f8b9a9bdf070c59e4ded892a116a6f5c3eb001537a61f18c829bcf14243714de590ae18aa517c0d9145e312a1d3c3db07be0e9a6f1c2391542308454984e909da23ba6f0c6e70215) (ReplayFast.packedGroup 6 0x20cc6ab87bd18c20c244e98772840f081c31589fd87be320a4fbc00b08fa27961a384ae86cf153c31583671905276646a8629177926f658384b692d707c40c0479792121e5a4adc1f505f10dee205837a8f2f09943cb88309237090435f82911526236e2748be88f2f236c3cb860c91b7182c3b280e11236236c1658d7113b1246e64183e317c1206e47782868f2f091c124800b03430fac0d08b2510ad09963ff8e3d04c9183e15d84b51c8a1832132c6431066256c3cb82650c1e0c8c175891b137a204c00289eb04760f5c2dc8a051b3a057c0a68bcd05f625ac40d491b8f2e0994307832305d60a3c49747978c8626f44ad860f0646099411d82eb1236261c3cb80d91b3a05f40f983d69037136431a48139026206a31acd570c691e5e11d88e30596007400c8c170f2d26f63078323105a183c1918265123614a42958643130b0bac4c28def001526161eb85c9145d259e2788d3c92b7183c191826510ea20a248dc60f064626bc13245d7803600642eb489585d2007c06c88e290eb18fc44a891b05d60f5c46a85cd0b9e036462588e1137a071443a832892372254175828f0a7e2f141eb88d501b226f244ac5c307ad09963ff8265103d21a628e87c10cc20c6c01585f1112919863e0810d104600aa132c7ef0986183c191866104ca20c42ed863f1066355c28e85c3123616bc2d88d270386072c43448959c420fa444a8c5b0b6d246e2e1851d0b06228e48d854e8d7b2c840e742659c7a1fbc35e82650ee6259c45142658d7a1dcc30782650645246e1b68c8484cb20cc67382650c6a246c41348f384820a0a382c3891a7d1af63d287ef1c7a1c3c363843d0cc223cc3f7843d0e1e1c1471e898d0d1e1984297878d19f2380c673807912821af456984c114ed23ce4198ce7128211bc3ef838b071230ac47987bc8ecf1ec43b38c1a8cc31e9440a87ff0fde38f4414860f0646207c673850902de19840e08bdb113d19862628833103e19843b98265104e246c5a6413382760fe4099491b85f621c41208cd5147a17241f18bc91a2d19860b785090e4e1c1435386bb0d8e1c3c4c6853509822e3c28185e706a6012c027807511e627943c687bd0cc20a441208011050e060c57a48f3844e0c244dc48dd930e2b9a416c8551a22208c01587c18f8209240708b5c9047037c3a9802509e234f43f0c3eb11b91f062f981c9123614a41f585b68f5309044c2828a8f2318cc31782fb0bb6174a377c22f0ddd07362e181cd0c12151c2aa4323864620ba2a1c5430c191b0e09d895b0d862e2a38ac423095d1b362948bef18610c8e40f87d111e6144428486050c0606d42668c2f0d9a29044fe884d0c861c54191860919f61ff441688230ee61c3c28180750d52381238aca4113fa13343f487f91036295c3b9870f0a0601d43548cea8d9b1ea431f81b5099a1ffc2838b590fde271c30184c30f821b2c3c880490fc21c5436689f696b314245ac47a98f36130c31f87a891e71f4461787ef19b61ffc0da8cc9148227f43d288330d520c0c479807517061dca66dc1b50fde332426688331c8e0de2664c63f1b411b2e4be86cb12b5327669887ec98cb052c0ce4c2f985e20ba62cc0d70205313e36589de985f1f441268e48984b18fc4184b9d800e00241254409881210da5a6c62d1a1d2d0604b8c9c870300141c044f5825613d24bbc39b12ed2cce2948d48806f08b401b4b27848a3162531c60714c52c766af845a945f28bc00f4ac98c5a0de21c0c24507012b0e2138cf691c708ec47140c38242030a557cd6d08b52a062938b4c89eb009427a49bd84762c723a6c01d0e9925de2928d4492d31444664495980123192221c22712b100de2218036928f0a346f1491b8be637ea442ccdb10e520760958d5083bb07d40ee48058a4e25da3e7c51b189d1b6e14e888487eb10a468d433b87ea0cea08cc1191a8117861a18b9c89bf0c0409a8b3287b3170c56443a78a9e0db40fd433f8d3a0cfc23784d707b109de2f0818f1a01099626c8a12836b024c41481b5074e09943048b41091a188c2578bbf080224fc1e64265812620a40da83a704ee15242488a8104c909de246847f08fa188c257838f08020f8c13b893f157a3234059829484ef14742e184df0c1a010413b814f04950e9e59386db074d1dde28e85c30a9e352c2a846db812639046128093105206d4720860907522c9c71e87d1103e1fbc67f87ff0f1a339c40a85090276295c3b987770e1e1a6c38f84c108de08d411b850508220e2432686fa8c1314742e181cd0aa1099671e8d18836b38f40498265036a24841498928836b099471e8093036a0a44311849910660e9e1d3881e88d7239c4e343a78fa233fc3ff87df0606246a1c3c303137a2abc4c441b59c7a20cc6ab83a70f9a1fac3fd8d6519d220743dc89bd087a08bc3b987710e1e1acc281846f0982131404180810962031415582af05a606d40db86690cce0e1c32843a7812638f413283a710660a4c23543a79c7a27cc1d387cf1c7a30bc1d3c9f3100a1fd441287d7105a2b0c56087c30f5614443048dd90db614044a342659c7a09941d384b1095e25a424e803f11ce271c621c833150338fc3e8449d88fe310c24243a784ca20a40498a811c820a3c11c8623096212bc4e3810708023484131854516520e9c24e4e499c7a2132593ce3d1065))) (q (ReplayFast.packedGroup 6 0x1cc2b38b05042e0ed427489d5164d0ed60da8207160a0d9c5208c78842f06d40398207160a038429185270c160d9c23b8a410a7e0b3c0da82070a36148c1b384cd042e0bac1da46278d8e252a1dac1b50b02081c28d8b050aca186c24080890f4a1fbc65e83b488ef0ca435e42179a16189a039c1b5040e149c292860b06ce133410b8429001600ac27f80e108f611dc29f80450c460b3c023825d020201cc34687a514661dcc4fb4a338d76284e65e8250842f06d410385230a4e14941b38217005231e40054217942623bc10b85789427284c0158579001628be10688749427230410888750015277e012800b04921af24bbc3eb11d91e6e3d9879b08dd2396214842d0ae5081e0da8cfd036a190c6e289df139e081c01280df001623942ff8b4f068e23b23b0c7ff19fe11ba103c1b506ce37144ff800b005613fc656897703a2081c16487611905081e0da8dc5095a081c1a6872b88161caa3b0c3df0969189e41887610c4d27fe27f8cad11e51af635e82cc8ec31d8445f89f7959220ca4efc367036a00a46d5860d139e30624ecc79f13a71fe43db89df0f0d1c1e3d287ef19fe20543c687070fbd26f600d8a36932f109c2118804928f23cc47788970ae9085e10b85fe922f12bc25880df11e60d1c005484b8732212a1b3c1b506ce21cc2588b050c1a273c1238cad1a5d0d9e0da891706ce3534493c029004e255c257491b8aee15cc10a85fe86cf0d9c0da891790e62c1247bc39112b10d9e0da83670b0223da488c575032a054c6e6436786ce005443981b5139e183425888f7044a08ec30d80d9199e187403880bf076a1fba47bc60d095e12c447b8bc0910f183408588871207172c31548f7868e037c479c577149e15ca1b3c1b50a3615f41b389cf18521834124800b195a25621b3c643036a15f428d8367095e236e21384230ae5228e2ba842b0aed210e4218c7f0a9d0d9e0da83670afa146c25880d911aa228a1b3c1b50afa146c43984b101b223542a8854f06ce347c5db8576914312dc07082bf11ce1832449c3df08191056113841490eb092448148438aa62a54372884290c71fe43ec88111b221eda421c247058920ae14588c70599208e0048a948fc721cc0e281bb1516002a132c241139e1e5c28f80e117c20fbc59082648f571d9c431854e8f3737543d947979852273c28f800a8ecf154c0f9854e8e53355c49342f9804a009c3f0426580360be20dac265009e13ac0da8729091a351c1be8393071e18fc399802b06321f0450588730bb6002c6148815103e23dc3988831112620aa394c265009e13ac39489108e67009c43c831b1046389a394c265009e13ac0da8c91139e36e451384eb1922293c5fa8c230c3e351a346c08f0522206c549465793222932307c3ef095d14fe6ed82ca89db05bc45043c9811212021c0c24715b909f623e847f180626f2054c3cb0792101c21b404f906602a402781b5099a29343b986c71c6d07ae284889d0a6a16e41a789608153013c13280a9091a07ac6218239051e2fdc13e860d070236b40a88c9a83d712340478291124227fc0f540a984ca013c0da84ed09d214fc2488479188602a4453453f802a013c13281eb18860a3c13e849d8b12188a13ec28f0a7e188a0f5c947011e0a441c08d02815323bc354404f8c861e5c02788331aae207c05487bd0e66204a054c797009e09946e780a9091a20cc40f849104821fbc0f584cd08f2209c32b818311b60a2a0f5c26513d620540f58075093a12ba0f5c2650fbe1e3409d800f01561a34392889f02be05bc0f587a481531e5c0278265015209f424784cd09da0264240837d102617e64198d5710861dcc4c688f7103d123e23f8b07096109f6054804f0f2e17e41328241139e123c48b83130e5211ec4198265122e133400989cf04fa183c30e86f68e5329940ab828a8def0f241a28c308c1f0c4c479818319bd09f66ab8265122e0c4c27484cd139e09044f5858917ea188c240827d104e18bc3b887390dee18ac17682230432056c30746f78b7218a4622448f939e090423e83490016055c0ad854907262fa45cf82c503da088a054c797009e099448d848f0152133448d86c0815311f41c7800b0dee02a4175892e8def0a4c054c83301521ef2247c9eb0b1220cc3118d5705261ef418480a9099a210c3b986c7131a207c6da855d0e52252a054c30908fe01d4054894b1c2e09d2054cd57146501be315840d1905013e3cb826510ea01bc305851f0a4202a4005804f0fd61e6c3fa848f13a6133427484ed0c5e00ac3b986c713ee1d9a054c06f0a42147c30588750f2e0994248800b01c221cc5f084e908f20fbc022801b00e5013e03785210a3e182c43a879704ca002c4e984cd09d213b401589f7132e0a5437b8623199614ec03a862b059e27643d588250f861f8c3c982270316003c02780a893b3210c3b987790d1e1b1c32e89d906120cc4138813b044e1dea4cbc51f0a42002c07089d309d2182c0448ccb008a265c2c180b717c2279c2008abc93ef038448d809506260114163810100e527663ca8b730ef9210e31a88430c6a284c6e149d397e211fa037c2650c1a09244e7887513a6124403789f709da04fc5e089d9040d27de246891093a709943068249048e1e5c4fb84cd0c1a0924123800b139e089410388d501b212d41a3848100ea) (q (ReplayFast.packedGroup 6 0x9ce5d284ae84af00c42758b0b073633f469e41bf806206fc12b85230bd6099430784ef09e209cc0158d1f03a229fc39b85b08c1f17ac2918cc30c422ff41cf8b971502084c5a7427384ae0994018886b09de13c448884631ad600f46f54265806206ae43583810f8209240d5800b18de1f8212bc1bf00620994139851b0afa1834307825706d21afc3108d1f142e15dc0128c188d7f13bc2788a1684af154c12b814f08c600f4125460f8062127628d860d0afa33f44d78249093909ce13282730d7e2b1430746bf84e6358c13282730c3a00c467e8ac509de13c433dcd1f17c231cc479427384e60992173c23b11220b9c0f282ca84cb00c4132867b0a3615f41b4860d198e010c00581551146347c2bb467b84ca06fc35f8497157a099456280310d7e33f469988531a3e19ea35fc6230c7e28ca33dc03119fa2b145f08c6f0bee002c30d8a388cc30d1c51c46218bea33ca132c94f04ca06fc55e44c78a4a1832132c03119fa099428d857d135e2a52132c94f04ca116c0188cfd098e26bc3a28c72898f06fc52d84f109de131c12480e10056011429f831900be2c845b144c7806233f4278800b0c3614944fc89b508c509964a78031151226bc3a28b04837f00c417b81bf0a4617ac57389cf00160fac31f874b1bed06fe01882f7037e0a3c263851b15ce0992263c1bf04e62b14263860f8c3e36f2263cac500620bdc4e785251a2d123e18e8d6884e7187c22d41bf80620bdc0df851b0afa272426341bf806206fc139848f158a36cc22f8cc7095e23b442988c70c36347c479863b14f1123e01881bf08b6123c27784f10c3618ec31b802b03322b546d2448f80620bdc5448745121a002a0dfc031092e01540df42f784863362139c317139e090429382851932231c35e41bf892e188c31f8df0815f322c2fa856b051200aa018c031015e13ac35f8489113606fc6248cb316822c3447441bf84e602be01880af09262bb424781bf0c3a323417b88550b8b2c8c05441bf806202bc576848f15be06fc249862308b60d8407b800b15ce168c6de448f806202bc249848f05220bdc1b08447062e273c120852d02b6055c41544c9918e0a2a247c63f0ba202bc2498d0d0c450bde69a80af8c7e02bc41842658c42002a057c265006202bc28e8ae715be0bdc31b876f00150bde711803084cb00c405781bf04ca187c5694265815e09940188adf0c7e0bdc2778637074a123c562874b096a002c46382451795123e37f800b048a2f2c01c846285ef00c405782651ac61fb45444265828a00c20dfc3170cc102be018863f015e099450e81bf04720a3c4e3851f00160184690826302f2151467882f6837f00c40578a1d04ca123c30d81bf098f2b9c24eca9506d2002a0dfc031015e06fc132848f0c3e287430588e71796231c01c8a4c891f116c223cdb308bd0996018863f062e1e5c070887311ea13bc1328cc71aa906fe01884970522188c2a3845a815f00c40578145892e0a4424e40af8c7e02bc3d28d0b102a06fc42740af806208e4147860d130e02bc0ab819d042a2dd45e58a3b0c7902be1478239114e2c4414140318c7e20c4018863f015e13ac2448b0b0e660514223848f18920e3c48a8a670056002c18c81c5048e0b144de860e888f02bc139c4eb188105163e08381028902be0578aed006202bc434881f015e09cc3d287bd044e0b8c3ff8cdd104e14444aa87310d722bcc2648a91049e112422384c7159909ce0188c2904762454306851f12ce239c04f867a815f02bc018863f105a342c1398915103e1ef440a8b1f0f4909ce2e8849304e6116c07b89da84e7124c11d82730c190fa6296834508b509ce68589eb103e1e343de87ff102a209c03f818b07d21b14398827304ea25a42b08233060e08c459543e98e4a1dd20d5c4ef0be20fa46f084b70a52344a057c63f006202bc41681aa828b0514015852909de17c46f042dd827a03f422f41ab892e342c48a87a505c61ef440a8827044e1d744d08754828b1f044b3800b0056038446c40af903e1e343de87ff0fbe205428481aa806317140498145092e24543118031113631040578b6506de067a018c7d1028a18fc48a87a51062067c57689f3094a0b8c40f87bd146e362c71b858f0db21b14363821f0d721acc36f824f006209420a2c5c5157a1224247403185c6329c16e8ce5027205140184abd8c7e2af441848e99bea12c22e2c4eb09de13c431b88e9122a1714576819e8b8b245424b8a3715ba1474306845f00b6019412585c51ae92b7624b8ad2922b125c48a4ad38e8236f2474c63f11d12af63c687bd0ffe1f446348c3a91d320c43c687bd0fa238dc4748c3a94ef2b142d98737958a2f642db41ab8e6e181c0d54a6597b203da310c369152a188422d4a5f97520b22526cd0708c528de70d881e9467174407b48d989de236239bc385031601fc39b8954942f0e7c479437391322a540bd801d06e527e646d834711e51cae0da872b01ed27de4fc87428bdf17bc2db49d58fa229b43de4911801200ac1cf85f714bd1bde71e80728acf0a4c35744e98a4e091c0158d110bee244223bc34115290ed62fb800b072228e21b3cddf0279081e18c8c52817b036450b813d017901ce0da8367040e1494293852300e6037c09589de842f146c1cb848d0dee120431180b3002501ce0da820706ce) (ReplayFast.packedGroup 6 0x118c1a7881f074a19cc3ff8adf04d618443a7870b0eae1cd437a87510d661c940518d6b08c60d3c25a80c5070a27444a083af15de01d430186070892104c2b08183040a0a2c344860b0086002c08985af0b6e1c4c2dc81af055e0992339c7bd0ffe158e308874f0e161d5c39a86f5070a27441bf8941075e2bbc01a80830c06104c70945498f8231ba1fac30710910a26696867312e103e607c81ed806220ba0d5c4af096203641448c91062e2f346bd89aa82eb14840ba855081f303e405781ab095e300c25881ed0a921214245803f024200ac5838c3912ae109c38b8c9111062b1459e41ed8062191c01880f9035612c406284af015e158c04983f503da35ec4f383430806009c31e82fb06421c5c3068bd91af224b2307c8d5003e18ac0f8855087eb2b141fa4563835600c407c84b1095e21cc06c80df12ae315c1448563056a18343158bd90b7223544c08b388ac70b1464183db00550a2615d888d0c55086e18c863c81f300c43238029035612bc4f38025096202bc018846308b62cf407c803b06321f8c5e6806b0916086c46a88e71381086e18c89eb0c221d5c39a881f0c7a176c6db855c83db118c22d8d6b0942019402d88e70f55079e3088881186d0716123802b038a344416241ab8a6e00c4417803109d606ac1448aaf0942158c663837106d2079c71d8d790016035c46a41e7806213ac0d58289155e12842b183690c6e18ec27884ef03ce002c0158883143a05540ac821904361f443de861505fa1d6c32e88a483cf00c427581ab05122abc2508563198e0dc431b863b09e213bc057804301ae00ac30688d5003e141c31581e703da08640c1881f0ffe33744fd45639302118c032805b11ce0c7a144c537035610e4275803118520a2455883691a2d0a26231845b0942019402d867b001506ae0d584f1015e00c42b1834f198e15ac4f582888ad7267c5cd8db114a5158e0d584eb00620fd64c0882f037f1f446fe87a4835702bc40e81ab18de06fc1a2852d038a055c5ee801d09de18dc1118b9e837f06ac3058031103a13ac4c0846308b6011c2508caf01720a140df882f0f7a20c43d2822719d906fe22d84a1195e182c142882f130218443de87510d721e941138251059e06fc31541ab903a00c405789eb03560d3c1fa82899a160a2441743f58356331c06c8ab117c20d3c01880af0c1a315c3ee85b9105e27ac144c61104af1d443928d52835700c432380af09d613bc1d280310c1a118c22d8dcf0942315c0328c6f069a12b41ef865b003d02be05781ab051213ac12b8cc30a4621542588e150246151c4a342898bd6148c27582071bc221e401541ab84ae02bc27582890356146c30684af096235ec3ae8043167a32b46b9428984ae02bc0d58a0b0a36183427584af09621cdc70a8123008600ac2a386c484af095c05784eb095e12c45628b3d1772048458288c908fe0e6c005848b0c1a08f45444257815e095c27582890bea21cc58284b1122e037c274428989d6081c43c86d90055095e05784eb095e12c456281ab04ae15a46b98ab884af13ac2b141ab89d612c4257820710e6037c4ab8dc0815f095c05781ab0512330c5fe85eb0a46215470a839f0a8e15ca144c0af10d617ac27784f10c1e1dbc1cf8d670a8e00f42314257815e06ac12b8d631c2a330a12bc4ef09e202bc29181ab0062095c2c688f284af0e7c1a0825708b502be29b82890a3602bc39981ab006212bc3aa88db13cd0a260d58733006212bc56289810c8e12bc56284b10062118c59e8e43008e009c00e83ef0a4a18341128b390b721e9431582cf03ae20ba057c0af0a8e146c3068733035600c425784b10086385459e846308b618f42b5875d001612841fa80b905111d76004814f1c6a10142aa47558962260459e80d3063d1cde2578029004a279c59e45639c2a18f2057c0310c8e00c439984af158a260425881ab08b6118c55c8e15094200ec05c8e43004e18f400e8563015e270c1f7460f89de13c4488851b0c1e0da435f473398de00c40d584ef0e6e14941cf87330bee15e40c18199105e1f4430c874f10b61d166c589d48e6f1ccc27884ef03561afc47989f9068237da399c4ef09e200ac27784f1122206ac01887330a4a146c5328b1d17ce002a399c5f709de13c448881ab00622abc306825710fe16341fa800b007a010c52643f5800e0da44c0824a84af0fd41a083471bed06ae0d5825685cf018417342578e66095c28d8c290c1a092410384b118722d42399c2570a361834124803109e213bc488843900160da4231845b09420194323867b91aa18ac4fe806e84af095c018858c84af095c399867b1ac51cce28d873186d230a46e3467b84ae13bc2788ab109d219ea36cc4af10e61b1212bc257040e12c4257887301be00ac362c8db0a4e30e212bc4ef09e213a412b860f8062146c3b38553130205ea12bc25708b514de018864684af00c42508647130213bc27884e90062118c02d8439001614944fc806f037f16e459c4031837e124c018858104ae148c2f5886b0ae615d41c88155088f002c01e845e84af06fc12b8493088e34d2132c7cb187e14da12bc1bf092600c467e825710e62d6c22d425784ca00c467e81bf0926160427784f100560ed40708cc708b506fe01881bf09d6226c585839d0736095c139852319860c944a3857d1571))))) (q (q (q (ReplayFast.packedGroup 6 0xbf457141b783f616e431582cf0f4a079c3c0419f815e148c435803d08be0edc1e0857281c714dc05781ab06de06dc0df8361006a12c407180df00162b7c0cf41e78c221d443a786b910b627840b781e681c706dc25784b1035606fc057836b06c20dbc1a780350062038c06c8df901f623a431585b90b3e121c1de81fb0f4e205c41089e3077107ee30887510e9e1c9442d81e7186e1fec3c487a10f721f3403f844283cf19cc3cf40e3803e07ec07141bf815e0dac1b0836f006a330c29185eb10aa31444a38af71acd06de018803503560d3c057836f06c206dc0df854909e213bc63785f3001635d42dc81e70c221d44392881f186e1e7c3e587631031079e3d387d3102e20d44108c1d186d06fe01884eb015e00d40d58361036e13c42778549037e0ef431b836106de0d3c0f343bd95be002a0f3c1e70f4e1f4c40b882100161efc6ba82fd0b720ee666b8725186d079e308874f10b61d4435c800b1aea16e43d287810ce6079c6d741bf815e00d41b084f109de37e442b86371b0906de27884ef0bd6359c637800b077206da0d5c1ab006a2ff40df8d55051328fc00541bf815e06fc0d5c53709e213bc2758035015e00c422d8463092a15246b583eb07c606ac1448cf110ae35e2144c44f0a3a0c7c0808682835721ac2f5803d001600ac6b383bd036d00d601a81ab051216640d580350d8a0a2426e82390c1a1b0e6aa8b0489bb0a2401a84dd035600c43e980af107a1e3c4eb88010f7e118c02386c289bb137401a81ab0512166601880af06de0dac3238db3096212bc6ae85988d8b12c407c8b3c89bb14dc14481ab006a12c459e80f9095e0f3c2318047015e1b3c70a8d55107a2c1431e88df0c1a176c11c825b0c5616e430a87510eb21ce43488e091c02142c2c94289806206ac26e87d30f4e1b146d98035015e12c42578c15018a35ec3c782d113c60a2226ec0310c8e1b1401a80af035612c4062836f006235f417d86150fa21d443598b390b721e94315822909b903e671380f88d8b02bc01a81bf9bda2a220d5c1ab037e02bc1b78cf10a6e07b646a83d6835714dc0df80af03da0dac174823b006a00c41eb8cc51b9207cc0d589a288bb0c646eb41ed83da14da12bc7e316cd07b60188035037e02bc41e823b05d60f5c0d584af14e607cc4d141bf815e00d40df836f04ad06fe0df81ec84af12c443980d9148506fe01a80310c8e02bc43984b101b2290c699824716da0d3c1328c830c56184c2dc8256806b00c44178035037e117429b467b8a36183222ec0af06de355447388de837f00d4057836f08ba06fa33cc57f126e1f3c0a5867888bb13c4277802b015e00d431d836f08ba118c0238ad1092a13ac10687ff0f1a185409d87590d222e2c05387bd00ea277222ec87508b919e62bf851b152916666bc8a050baa272c089444f8802113a01ac031105e18dc01a445d88b6118c24a874714bd06de5828938806b13c4277802b015e00c422e8035047e3554030836b198e035c00f8647022735e45948c70806b00c4323811309e202bc557803506c2331c1e083b7001624ec2b54035806202bc22e863b198a044c2758a3b094a118c6b5803504720a2c30681930696002a01accc508020f3c02386190ea21d643488e091c021dfc2858035036e113e1d7834714b106de28587390e4a0ea4582860d04b618ac2dc85310b3206dc228860d044a08f400586d1066e0fec1ad86e912be113a01ac2370da2112401a895d0f0517461c8834c88bb044c057845d18ee17441a78cc7008619e45b68d148cf313ac46380310cf20c743f846798c261e943a8874f0fa21c9442d86730cf22db429846798b7218ac1678ab28ce71edc41c89d28ba300c400384ef08c635ac1f784050c8e158e500862a88bb044c27880af08ba0d3c1b08db3198e002c22f8a5317360edc5028a810c5627ac68a445d815e00c42318a43020228143158646875f161c5dd426580360dac521411389e213bc089802a83d72c1430641bb892a1172089c0310c8e06ec18c84eb015e0f5c31582cf19060bbc1b58a430226118c002824918ee21d40238ca1041a0a2c30987510eb21ae43488a130f3a1dec6ff879483770c6427580af006216e42e88a0503d6331411d8bcd05d6238446381bb041a007c145860d0a0e31b402386190eb21a4470486e302be268a0f5c4f109de02bc08981eb07de320c5f081c5001507ae1b584051ab612d2089c00706c2290a057c031015e20ba07cc1230c7902be1d7826501f2044c0578093147e14dc16b81ea8827037425b43af84ca14dc0578113012603e425884af03d60f8c06982d7003e215c295862b02ea0b3c562860d044a1c843d2426581f2044c085853703f7172c6e541eb967a358c1b881fb07b1044e018882f0062191c21c803109d602bc26680f90c7615240898981069e0994562881f1ad636f425086110ea21d3c392885b075e1f640f5815f17c619e21d7c7ff13a2158c03a87bd04720e16146828484cb151c304411381f2152431b863b09de13ac26680af0062044c1f182650942116c22f87410a3a1a0c2a381010c1d099607c8031015e133427584ef09e218ec31b854902260f8c1f5881f04ca0d3c562851d0d06170c2a385510c1a0b3c6ba815f0016091433987af0e121e62132c46300b6019442b8d6e822736f425087df1ad6) (q (ReplayFast.packedGroup 6 0x18a406b805d0205020e28e860b0a0e13ac26680310d621fec2b08183051601d4043803f0f0612d45b9893f0802168c4b0879c808b00c4275803d0f820c8c308874f0e161d6c32e885b0ea21acc35c81431b1e00c426684eb03f200f43e08323010617cc21e8ab700ea059c0ca84cd0f72365c17e822f00b2011406284ad01ae215c31585b3059e06bc1534167903e0e2c1c48c5f02cd050e01884cd09d600f43e083230c221d3c385885b0d62363a099c0b7025e067c01e8143138e00c426687c109d60c8c09987ff03570df413586110eb619743a7870b03f22adc03a8035103e0e2c0d587a51c5a08a455a8af90d1106ae21e86110e9e1c2c0168adb001609e41a786fe833f00f43e087d08287050c01884cd09d607e401e87c1064618443a7870b0106216c3ff881f032b1ef46c5838b071208bc4dc4167956e27cc3ca82d115f2094455a8adb0d11050e01884cd09d600f43e08323026718443a7870b0ec1020e67a87cd0f921eb423784710102020c5958515046231d2097c82f0c2200f4291803109d617cc3e084cd0e9e216c38587d10ec20df45cb887f03061d1205bc0310fdd01b66bf87d0807b00f40188e3c807b20bc27587ff104e01b429784eb025e00f4126803103f213343f78cff103e184428887510eae1d3c3ac875b0cb21cd4385871f0cba22bc23886b11282131403a838902861ef411c831d050a02dc145828d0fa2060c3c6813b026606cc0ed8c0d043e253433b41438c221d3c385897d0106020442286810dd6014c13c83fb06b902e6224860707ea26e2036c4eb00da1ffa05bc31904760a2c323820d179901b6097803109d618443a7870b099a00f43f78ab700ea1ac41be8751087a07e40a189eb103e130c418806d0fa21b446bf8225046e08d418e828516560a3403e878c80db20544f584f109de0c6411d82eb11c20f5c0e2845d01c216e444a800b0dc60d7c0af8319047613bc01882eb11c22dbc6e782610c56036403680b9016e10241e241438c221d3c38587ef19ba1ac2097c82f006213ac01e812f0c221d3c385885b0ea217dc26687ef0ffe1f443588ab706fa01d40a187bd1b1635fc117892b04dd050e11c848e825f0c6411d864711c203840f5403d905e13ac01e8031099a03fc3f78cff0ffe209c3d2881f0c2a14443a8874f0e16376455b87d100ea04bc18c822700de1ef2097c4eb0a2200c467f86d080df090430688e7145e0a2a01ec82f025e17dc037803109d613c427784cd028615fc3e7851b030606640ca88f313e60a5c30a83b506fa1d3c42d870b0cf218343cd83bb076e00f4020826f017e0bf469441438c221d3c67f88270f4a20543e8850b1bb104be0378143025e20ba0a1c4f109de15fc27483b5049219ea097c03109d603fe30887510e4a1c0c35c87ef0ffe209c3d28815098202f60b78b8f08aa22ea037c03109d601bc05e83230fa2032e3088e250e9d02f632380bd0c76032a05ec5f709de13ac2788911017a146c2b98d1f152902f627584ef09e217dc0378031017a005424d860d0a4a0e7c2bc8199052e03fc5e7870681ff04f407f8db0817b13bc27584f1122217dc30580bd0d7e0664003824a819713bc27584f1122217dc037858d0a8e146c18f860d003600640e98223043206641258007008625b205ec60b0af60e7c1a38007096a366c5cd8db080df18dc18c84ef019602f4037800701c221d45f083ef1a0e10146e786e50aad01be05e80cb025e13ac05e83190c8e10e401884cd0a0e182c473882f0c221d443a787250e16381c3f78143190618a40a4806f112612b4445800a82930d141bb41438c5616e432587de825f191c0a184b51a0e183418c865b09d600c40fc84cd044a091c120800b07be320c00f8c850baa03b42a9882f02be1ef430a87510e9e1d6435c885b0e161c7c3d2824f04a60b7c02387ff02061fbc5aa812f087a0fe42088666828713ac27783a50c8e00c425680d90c1a091c15c800b0c560d3446a837a817b032c18c84ef09d602f40038875073e08342bc40bd89de13ac27889110196005418c86470062126c0058b05147215d44fc8d1f033212d405080bd10861c1a065c64709e213bc27580cb1222162a065c319087213ac277814301ee32142068893095a0e7c0058ccd041a032c2c54143863218a40a180e11455050e314800b033e0cdc2dc8319006213ac0fc84cd140a036429d84b5058e23d416483cf068e08940d7820d0af620bc30887bd0ea21d3c35c873910b61c2c3d281c70b2e1ffc5aa87ef087a2adc20c884501022ab432682df0a32059c0a18148833f23542c6411f804a00a46618523128d038e18c811e815f0c740c98218806b0c740c98243051500c605781ab06d6038c0cf8035006214dc00282d7036d00c607180af03560dac01a803109e2067c32381b780c202bc6bc8b2918ee04fc62c8856833f00d405781ab06c20a24071c537033e038c00280af03560dbc1a78035006212c416b888518ee010c01d8a3510d6117c2f98487163206da0cfc0310c8e00d427780e309e200ac2f987c109d606ac057803118ee067c0df836f069e06da0dfc031006a06ac07184ef09e200ac2f9819f015e0dbc3e0834f037e1e9c3e98817118a230c38d41bf81c62b9c28381ab015e0dbc1a788150c221d44392853502de1e920dbc1b70f4e1f4c400878f0f7e) (ReplayFast.packedGroup 6 0x1cd413b843d0c2a1d3c38580370eae1cd42888d25046608c4595806d08e501be1c580bc809737fc3c44033807a00c400884a500de00cc3f787ff105e1f444138cff0096093408f88150a16184463a87510eae1d6c2608237046a1c940f1865d025e17d431e82fb168e199432986490d0a0d4c52582790b7225e4029412f8c221d6c32e87590e3e1d3c385875703c61d4439c84c10ffe142c63a8cb10c7a176c015810501161e3409d8411025e2d1c5468ae4825f0bfc1528845111e1b54327833b1b11012e71687a50c2a08a4262875118ea1ae428b825100961304567408b8472022a084c7590e3e1d3c38584db156e0424282411f939200ca045c08b070900ce0378031094a1fbc3ff882f0fa2209c6c587bd045e185463a87510e9e1d6c28b85190d66216c32e8271168e020432886970066050c260866881ff19c43248081082d02f626b86b0814320e43db406f807a00440378c91062e09042fa802b01be238416686bd02a6065c5bb8c2280df00f4008803100de0bec18d80bd0a3618e41ca89af052e02843f787ff0f7a1e94619878c8143005424d8bcf027a03f443980a1192502f6018801100de0bec3f7829d0c4a1ffc4178827102a2e042858611081e1d443ad87250cba0d645a380ff0c221d4439283590d721c0c05e40ff81fe16fc0ec86e281ff0b6c172821d065d033612389270015020e493876880df00f431e85f5008b00f40088db90055004601e8031002206d437b8c530bee083c31f804500de148c08f8d090b6e15f430d84050bb211fc2588019187901be008803d008a00c40da80250bee1bdc629821302660bec0148273096211fc336861b0922187c4a3860b0a36149c3a183b2808b00f40188011036a17dc6298213026600a4022811f165a2e5a022c029006200440da85f7007a314c10986f70266011431f8d0b063a12c406287d5106209fc3de4011905e191c01e80cd0be62c64097801114160bec037881f028e1ef2037c03d00de03342f98b19025e024c07f8011141600c43e687cb0c2214243ab8735029234dc0418bf3106e100449f8195116e11f404481aa832b1eb43e6837d12a905263e58025005235d42dc86e3147e30fa008c03d00de033400885f3025e1f2458c87b302921fea041c5f30c7a083c041414985fa051a097c03d019a17cc0378c5305f6083c5fe812f001628fc2588611018a1d443598a310fa103360378029007a05240668093032a12bc1e7840113ce209c308881f0a220c7401480251632293c59385db0ea21ce42c985b9033e1d5c39a881f1632176c018855d06fa06ce45b847d011e06ae1d784a2833f239c2a7419580de033471c4147845e2172066c14900de0094014803d0062314c2fb82fb063a084c0998273096222dc23f80c50cda0e5c25180cd102a1fbc3e888270f7a1f7c285897b045e18543a8874f0eb61c9435986d10cba0d6415582af0882076416a8aaa819b146c3068cc1023202ea037c647063200f40088025005201bc0668c910482293c611828b028e1ffa066c0cd007a18543ab8735029221cc0ca8c2900162a2c00e85cf1909065618c8a0b0bb600f43e0820713d626543de414980221ffa066c03d040e207a036c26d0ac100de26d8b4a8023191c2338011006200f401b8093064601b407f87d10c22209c40f8511004a00a401887510e9e35fc0668e2481ff009401485f30a3a170c51481bd193e364c25840cd96320c740a4406d816e00442338031006e0c8c21e81f9007a1294308874f10b61c2c07f85f31632207c3e887bd045e27d4000806d08dd000626b82fd18be0004066418d887a119c3e587ad0a1213047178b7104622ec45958353067d03fe0188467002200dc19186110e9e1d440128029007a27ac3e88e251afe2c6446e8a4f063a033e11c82831c560a2a01bc037105d01be11d82eb04ad00de18c803d043608445e685db016e1f0414e801103f2129430887570eb61cd4037881f0e0a209c3d284db09ae144468084c50cd6157434c846d019e00dc54d406f802202dc21e86110e9e1c2c42d87570e6a03fc18c803d043608445e685db0f8207e4238846f00ea01bc40f818d1a0201b43de418d8f761e8c5aa818d1ab103fe18c87c1006206541088bcd01fd065618c8167807a18f207fc46701fd052611c8a4f05160a0c1468bf1013502e630c87570e9e1cd442d870518bd01b61c4838b017221f423840118bee00f46298213040e04cc05b806d105e135c26d831d05f607e42528011005a1ef4066c4d709b618543a8875b0d6619745a3866b0ce21a6406687d1045e29c40a1c2d3065e075415340118052119c2fb8213063a0bec0fc8025160a002c2bd891106fa0ea436b80110f7903d607a82d30c9d0046308875b0cba1d5c32c807f168e211433a866300221304652864e826714944f2857a80db02dc233803d18a60c7410985f7040e00c40148133000e011441785f708ce18543a8874f0e161ac41be8b970e4601b2099c43d18a6084c2fb8b050af60df4237869d0eb22bc2097c523010733bc63340458a36322201ecc6f007a130c05b403d984a191c27587ff007a00c4275812f016e04cc28e852b0a52002c3e083230c221d5c39a874f0e161d64348860b008a0c7404184cd09de13c455b8075050a161c3e881ab051a127c09f80130d9a10e40a4896110ae))) (q (ReplayFast.packedGroup 6 0x23c0a48482854f170c28e8aea854b2dfc2708a8e853b01fc5b4850284031bcc387820106fe211a14bc47b025223ca144c29304720b64549811d06cd0a0e28d8a7f04ff318c2bb427d8c160ba4448883b059614fc2d28caa84f308bc13c89930ff509e611789bb13261e22139c0830f0d09b63308b0311b62f4212bc743007227da125c803097a1fdc5458d3c8407136448f87730d8e1c3c101421b847a3362101ca1917fd07ee36587b10d9607ae25c87b483cf136448c41d385960b140918b5e81bb074c06e87e483b72b0436d8d7683b30c243da41d381ba28220e6c291154624c404789a5048610a4192881a838f2c8461a82c6838b247418486270ee506ae240847d025206aa0d9c1b30d59070643887a512961ef20dfc34f176906f63b9898d0aba207a0dbc48915fe226a0d9c0270252242c58541ab8d5a117a0b3c6cb0f85052e0a58a82821f057c12a40cf821e033a0a4c3bf002903260c680c9104e08e414884cf0a5e051c31f883302ce1dcc38781490ace1fb20c4c69300ce2ca41b5846482cf18cc52b862f05f61f442ed85d3144a0bac5c940c983121c9428581670a6606240a388d304720a4439285bb106218fc25f850b02be05b413080c907e62ca20c4c189033f20cc0cac63f031b12f441841898ee21c3422284cf0c660bec4d986a882cf14bc2c78d0b0b7a16fc28581470c7e12fc0644117982e0982064c833051e08e4267858f0cca19a4064856702921c3c3b9830a819320cc2678dd31aae338440f87730ef2060c0c38189131a0a0c14385e70e0a0bec03a86710ca204d4064811682930a3c11c801516f601d435480c11c3e0d9a0a3c497028712e43f7413391b60fba097c12901fd047e1c88363078d043600f88d510c90426305834c819f033c3f940ff89f2000427f40dd887e10f43fb40d990162dec3ff40cf89722032066c21d05fe2b9205ec06908bd02ee2a28462817312bc47689fe816f08ec1318bc700d207cc00f40b58fea12e440740b18a3a170c3bb80b1085615a43008c031b0d02c628e85af0b620d1c693855519821b92041c44516a501c631b8639025901be0008644808b05e42a8403d8be62c62018c51b1981000600080311051000631f8000802315c45c24001905e191c01e8001008a01bc0388a1d0022020c2578ca307c9020e01e8715008901c60228001007a01c4513898f141501c60378045000200f401380b11c1e000401e804500de02c445b8011185201c40418089187102c621584231142282a038c39d0bea32ea037c04510aa00c40228001007a01bc03884af0846107449f81b280e30114000803d004e00440388a270642282a038c06f008a009c000803d00e23834041c031094609f2038c03d000201bc3de86110eae1d3c39a885b00e20bec04188b708fa01d405a80b112961e94175823b04c5020e4f5837d12aa207a038c045000200f45138a0a80df0114000801116120e742fa88b700de328c1408ca880df000401e8045073a22dc013862100de21cc04c406f873a22dc04480cd0105011632380110056314401e80110002011405e8071012600c450580b9016e147403783d8816f0004505803d008a004401580b7012e22dc05d838f01961c5c06787f0817700f40088001008a02f40388a0b0bb600ac05b8097116e0df423f80310c2202ec3a886b301722fd460184a3096e16d404580c5035e1834112881f17d60ab471840cf997e28fc2d484130015032e0468b4281771f2c3e6850917d502de0388045016e184205cc59f095d02de01e874f10b6004405e8e3680e300f40088045005631446614045807a00440158c4d002200040158a0b0bfa011464b8571116e065c5938cac808b00440008a0b007a17f4022802b006202dc13984b1116e11fc70c80dd01a60e5c2b68cad094613ec03880ba816f00440008a0b007a17f4015839b12ea2322000c82f0002191a019c15303350006019885500021ffa037c3a70eed0006019803d00022ff405c80b715be01ba05cc011005502de29582d680df2b9c0054001806600f405b80cf0bd6024c000851d039a0f644f9815f0c2a1d4435c8683059e2182000c033019e17ac01880b70172176c2c784a50f7a1844037843d0e9e1c2c01b8001103d01be21e86110e9e1c2c01b885b0eae1cd43ac87510f9a1f2c03787051812032c4248233137102e601886110eae1cd42f585db0f8e1ec43f587e914ea15741c580b8819f059c05b801118a20c82000c6110e9e1c2c037875110b61d640658a6d0172063c2ad80010d61032e17e8305108a19d436a818c817b00ac18d810d0c7a00ac17c80df0ea6221c00585ab10e902de4168032816719a4332865101fe0204101406d8a4e1d0a019c647105e209c3ff803300da207c018803d017a02cc3e880cb016e0bec067846b10a612c41ed80d711aa35e2067c0310fde1f4420788150c221d4439283590eb619743ab873503c62d1c00b86fd019e25a455d40cf8e9e1c2c26d8109038210d205bc03d144e18f2059c06d007a00cc05e8027103e00c40088c91062e176c2158421016e18543ab87590e6a1a4412083170062244c68087df0306308c14580751c0602cc05a83cb078a151c2c340bd807a00446588e1c816f0bac5e688e101b2038406783c302a607940e7406d905e209c3ff87bd0066207c05b86150eae) (q (ReplayFast.packedGroup 6 0x3fc21680011a0a13346638497118e187c30d80c508a223943058bd9050a18ac167800103b6069c3eb893302ce1e4c3e18a6300fe254436941a795921dc435987d1140e1ef20aac36906e2146c541860f0c1a055406b800a81c3209c0f58001106607fc40a850b034e37cc244861b092603843ff8ce700d6118c6638ac501be12bc52080ff118210a411f8d5719ba06f46e941a783fe2054000883303d61e9424b845b08be016c12481a7001634cc1a28341099a273c24087bd00ea07120d3c49708b60d3c67e81cd103e069c3de4249892e117c02d81ff102a000441981eb0f4a1ffc673824919fa374c40f8d570ee61c9c4c6872d0fbe0994641862b0b722672124c0011066339c24b845b08be019402d834f03fe205400583450fba273c2dc8901159107fe124849708b6117c03281fe849307ac3d280010f1a37cc24480e1106612243ff8ce71852002c28f89cf0f7a01fc0e240e1800a0382035c06b175236c211fccfd1472002a0ffc37111aa32120f6c00b0a4a000423181ed068e045a070c00101c209244398711148213fc62886bc82b30b2c29f81ce816317c42f9802a8133202c26986c0808314742e183150afa01040da80990c7e186c05885c30a3a300c1538afd0b5d02c623e84810252291427e84250b5d026602083150a3a00e431f861b0162243c4e3847d090208fc0ff4041862a170c487863f176a15f428e8369036e0104005824302b202642da85b1004a2b0a18ac3d9062a0cec244890f029e111a19dc51d0b86153c1ec87771a4e00e457443158a3a170c2a783d906d20d0c3bb803906290cae11c823f195a09fa14bc3d318f9059e3eb81670f25013e02784b5096210941f7852513d90246048800a837312342c08397037210b414b40f581ea2112194cb0d1756229a193c8330fa2202c3ff84e114ad09fe13f857286470aac23e4321801214846b0428386fa309c3ff8293178a18fc01c8cdd0a3629fc2bb82150eee246c01383270d520a0a022c5cf00890c7e08f8391086e108453f4319899e1b2a18ac51d15d104362c1810c861f15f43d540578012149c541402f815602b401780568617228c2bb8a831a3e208a144c23905222a4c61088ff05110be63c687bd0ffe01fc03040b5804e02d2173c23b05950b9620a891c85b70c4c5b042d9935a100c3078ac485af017c00542b984720a3c5e58025024e067458642af8396377214ec5131539046e08d8102852f120414b847c84fb07cc0be426391ca23ca02ec5230bd601745cb41ed8ae638a448d41e5995a15ec477812b13dd034e06984b483a70634405417998ba18f208bcd6b19a612d205ec28d152502a645f885b148e11a4187406196fa22b45bf405d958e16da01fc36108b500e6175823b0c7e02a4002800700ba156408b81e50072018401f8263172a0a3c5df861d0c3e007423082e706ea036c2e280b580520ca201cc11703ca01742ac81eb0152001431f806304760bac0e98107007214fc05e860d016a05e41948027065632e423f848d17e905e603180a900ba045c0e98005020e02f42ac87ec816b15640bc87ed0169045e11d80a9000a243c05e80d503d902f611d82eb059609f4471405d83d608ec306805d022e146c3f584b91011017605e823b0152001403182eb007e074c083805d059609f416c88e284fb07a41eb41d38152001411d82eb172a044e00e8112807f079405481eb0c7e08ec1758061134e12241928dad182e0ca41658029007e2f9205ec0bd0ffd05e63fb84b90fc902f605e8117815208ec1758116817b0bac11d8063015202f400281d304c2098c0bc8107121e238a0e9c0630c7e02a405e8007051e00c40e940bd8c7e07ac054806304760bac05e880f022e12e43fa41eb8152001c002863f00e621cc5f08d55130a2ac20f2c0a9000a08ec17588e100761d345ca40bd817a08ec08bc06104c6187c22f40bd8476050c3c287e7053a1ed414781e48153018c11d82eb015202f408b81e584c2098c08382b8816b02d43f781eb053a1e320e9c78903a6209208bc0bd01521bdc1eb863f04760bac14781171b3a006c00c827d0c19074e3fd87eb053a1ee208bc23b05d607cc60b817d179a0b2c0e982af00120544091801b140a0ca42db802907d902f605e83d70b9e170c175823b0152018c083888311c502f611d83d70a862dba054c3d705d602a446a85cd00d202dc5b7861f0a9a1192054c0a903ca045c1eb80bd0baa0b4e205845a817b02f442b411784760bac30f811683cb02a41eb863f00c608ec1758bcd05960bec09181e504c602dc5d785c9080a102c2578bb508b6133452084ff0c360ca44608429125e18340058b171472141c0c188331aae18d43b9898d0abe207a0f2c23b0596187c0a6c45b08be102c41d40a987ae18fc031823b05d6007400c85cb03d2173c05b8bcd05960abc009828f0c3a187c06f8b0708b60ca43068bdd00522c142e280a91026226c1be84cd0bf1018e11d82eb0526098c0318bb30dee01641578261029a079431f82d305ae00940e782d990ae0f5a16bc23b01ca14fc1948694855f08ec17582ae85a708ec175829304c6018c1308bb30dee016416b82d3182d0b5e11d82eb179a0b2c18a80e485a708ec175829304c6018c0f642b9982e0b2a157cc8717990ab624483970b02275c155c41f01510a2661384910512) (ReplayFast.packedGroup 6 0x339c6c08241010e02140188073088a202a043c005010e2f2a042c2410eca1832039c16f10660ea440f88271aae33846e98a87030e1dcc1168727131a2274459870507fa000e0018a6080ab1ef41138015103e119c02988150a12126431f883310e2339c5eb880b08be116c0e6804706d60b3c64182510fa21adc054887a80a7005440f8c2b0c7e1ef4438883319ce062c6df8632802b014c09e849708a204bc0b38ce7002a1c0445f8833032e295c40a80c10fa1014e097816719ce005438088bf10661fbc52b81b90fa100560998167025e339c00a861b00a62054321813d0fde1e942b38167106604bc3ff80630fa21ddc1818a570062079c3b9880b05061c3c03a8b7e80a7005430d812f026604f467f87ef02ce339c3d285670fbe20cc3ff80a306ae051c22b880b098a20a403980310fa2148c1818a5703ce1dcc1be870f0ae615dc2818adb0bda014c527867f020a1a1c59886ef010900560978133027a33fc3f787a50ace1f7c1498055102a00541ab84571052011c597801905e623e209ec9150f4904ce126813d102a065c0998110832f09340b38833025e125c02a82910f7a089c3ff819703062dac59d41978a3615f4568830a827b09340b38833034e1fbc24b8d810183065c3de829104821abc00a80bf010e2c144e740bf850a030405f8e1f00ca04f20cbc12f02ce1fbc0cb883119ce05bc41987ff0146089c63581bd059e0b840e6880b180a2f5c0e287730a1a143c04086bb0c922a1412941cd892e00c422f80651bc906f60b789a90cbe1ada0dcc07301dd069e228824d02ce20cc25c880b00e636020cbc167121105d601880ee82cf00040ca880a825f04bc31f8831025e053e00080c3897a202a044c581157e030c0448b04825f12440978c2702ce24543f786430972202c27d860d00621cac4df8c8f195a1bfa097c14f092220cc09786231b0233f40b38dc5195a11f424084cd00ea010a0b3cb050aca0f220a7c12f0f7a1e946358227106612440a7860b0a46146c2938b05102a02240b7847f0902059c1ce88310062360427e8025024a04ac35e414f825e053a0b3c0f105c628b20a7c61d106636043068d4d07362562097c29109222a8441f839d025e04ac0a7860b0d1904be2fd812e829f124441f839d154204ac3468897048609140f2412f995a11ec0cb41198ef6080c3ce40c3837223c205cc03100d70004321405f847a0caa027c13b0f19010e41987bd038a1e92018c04302ce0054018804300be06d4000807300d6183411c804e80d70a44000860b160a021c14281bd050d013e018805f036a0bdc000807315ce030c02784af11ca02e2027c04f00d5030e018805f036a0bdc573800b0c1a010c0b3814f05220004039872b1096186c681812f09620464061414f852206d400080730922023c41f828912420054681856515cd00c6021816700be06d40008073006205d42be851b0cf6309c5ce8899029e0dca0bac00100be01cc021803103b612440b388270fde20cc3ef88150f7a05d41ab850b11961c943688b7106b207ac29a41758f7a08bc3e840318002010c0b3805f036a01cc0ba81a70afa146c3e8884d064209fc4df8031068e0e6405c41a78fa2205441387bd19ce33fc28586ee82eb0004419416780be06d400080730ace24a2021c05f02ea010c0b38001000e323c0e689bf005a001403981a70c3e1d0c6b581070962133421283ef080a18ac16788330fa22b243bc865d12e61e320d3c00100be01cc28381b503da160410b81a683db076c41987d10fde209c3ef88150f7a069c11788cb0e4a1b441ac889f03d711046c141cd800a0004039828f04ae000435488a7037b314447e404f880a158a021c17500be06d400080730a362b9c4df860d008612d4258804f1562006c18741a790661f443ff878d0f7a33fc467417580be06d45828175000201cc6d1805f036a069c2be8b0502ea06f447284ae837b017c0da8175034e06f40048b050026006c2be8437039a18344cc814f113107360ba84af02ea23b407f41bd8afa2c1400588ed095e098c472839b01fd069e000805f00e624a40d3801b140a35e20d3c17500be06d400080731b36069c263800a834f05d4000805f00e6366c66c81b482eb05d402f81b502ce35e41ef800b191e33620bac05f036a0004202806b0afa175450281f50c3a27a40b3c05f02670004070c073125101ae0358661160604ca06bc39b147101ae21385ff1c6a009458289f880bf000407080d708b62ed423184970c36124c6b583cf02ea18ac2dc806b11aa01a402f8a89099a2904460826d1066355c6e987710e72209c623881e80d7038406b84631ad605d4315840508b6125c0d3874702ce01aa0d3c0d708b6125c070861b02ea18ac2318d6b080a17540f9861f000235545e1892f12c607b434f417581ae116c24b80e108c635ac30d8bb5000218a40aa855702ea35546bc825b07be1834005815719b20ca434f41759ad61d1c0358a0102cf1c447084155820207c412f82f481af03840008db3198e117c4f880c5092e186c30f8493118e059c1b8815501ae18a459480fb0f4a0bd430781750c162f2c0d340d78002331c0aa8369018a36cc31588d50a9a035c134800b0f4a28740d3c8331436355c1c3416781c236cc22f8493198e2b1447684af0ad603846d9845f09262b1425789f111da)))) (q (q (ReplayFast.packedGroup 6 0x1dcc38780d8804720cc01187d10026076c428881f0ee62634043848d11560c8a043c0dd14de1f6c13c81fb0ef901162c180450aa60d8c66040458b060114086801b0092004c0bb8cc1063e021c11c8905051e0ae45e5848d18a9021e2c180390092004c0f58087106507ae246838f0645021e0ed8086837314741ec85c31a76153c2f0836d06c600a45cc8160836308e447b8c8e832303e4231418b88be116c03288570fb905d62448b0b090204a40c5416b80b6117a039c36900e5059609180be82c316c42da842707d904f6014802501fe081a07ac023014b059c4194023813a008c3de80a504061ffa052c1ed106200c4405814303da20c4018880b02ca134c01187bd104e178c2f2809d001a234414a8ac900721dcc3bc87d10d8e197425d822f0e920c4407a4023813a07b441880311016355c0ba81610f4a09ac41385e30bca156425f84bb036206e409e866500460b7c350821f02d6254c36f86a70d761c3c12a804713e21ffc5bf80a5032106c66ab800d00261dcc387868f0e4e07b441881750062202c25d84bf02c21e9404e813b03621ffc15689f1126a1f7a0d8c1ed106200c440588270bc6179404e8d570bb6111450f841b06fa19c453f86650b8e20520b0c1ed106200c4405816502ea134c41385e30bca027401c89050fa212242498303119a1ffc3ef87730ef212fc25d844500c21c3c0f5807500f20dfc3388845114e193433281830a3206c411a81610cdd05d60f68175106107b6316890883d70c34456841a835b14942938d9e82eb00c4088416583da355c04e85810fbe003c0ba81eb0062202c269813b02ca2b243de877304061a3c3ff8ad9015905960f68827013a04ec6ab85810fbe07ac018880b001e178c2f2817508a207fc3ff821700fa19c433f81650d56196435386910dc2081425f84bb12a600bc16f866482cb07b441385e50bc602740f580311016355c2c087df001e04ec10b807d00461a8403c807504d6134c0d6857d102a15640c882050402059458981a911d61e92102c7730409085e3b58b7e83ff07b46ab81750afa12240e88d81139e33f42928565012a12020d6c82703da07ac018880b087e1fbc22286070c06355c2c087df0afa20542f2809d0ffe003c24481ff0f4a05bc55286a50ee206b4102c21f037212fc54b41ff83da07ac018880b1aae15f421f87ef088a1ffc225844d0c06205401c87d1119a12fc25d8773176a2e443938a0e82eb1fbc0ba81ea83e7027440587ff0f4a1ef4627808283db20cc31f81eb8172074a0f3c0f90a7a11820f2c14f106107460998dac839b090451e89cf15be34e468980db096a1c440158c51139907162be8a7a837f148c3068c8f00be0fac1cd872b021106f60de853f096212d4212802a837b037c43b41b9827a19c44bf84e2834f1d1c0e3419f978219ea07cc52101f1065e1b48554817708ec1eb88d50b9a01a444880bb0c19062e35685dd06ea11820a4c72902921dc20c4c1010591061e29189ce82931c940df8530819729a462480cb0055051e2b082050ab90516146832c8243201404a82810a4a15ea003c007024202fa003cd230242001a09ec4e5181504ce11c82f70c1a14946cf412f88c6116c087c497181d041604a81b681f3147c6cf40f7991e099a078c0010c8103ae38b875e81d3049407c40218bd60082072c0c913bd036e12082da817b08e405e40d58bd6262a005c0d50015032606d800a812b0254005405b80b6002a02cc059001500ee01d800a805b00b40054007800e0392060c00701d5001600280e8817f0014072409b800a026a01ec029004a03fc01e40a994ae1f4204ec00d0f19024e5ea809c811f138463d408785f2202a042c1d10bdd01ce5e0890e80bb18ac2ab82cf021d010e23384cf00c6339a010c5230dce017200ac60b17d9003600a8073002a207c24b8021122a1e944a78043101600045bc883310e2003407b8547102a02e4284876d10ae1c9c0788830801b010c40580010c86125c021880b16f200044a7800d002a117c018885700b61d9416c4043833e253c48a8021001a00543de862d0f4a089c02187ff09c202a2021c62d036e01d4269804280c700044054021929e024c418814f092e0a44311808f0a96028c3d28015001a018c3ff85471016111441984e100421f441208087010a338a051c06717c5024e00a84970522188c0478547101614f440f800d00c61ffc3ef863f17121c3c3b989cf064d023e00a800d0289018e04781b680ab2b143a58ba30b5d014e1138509154d0036006814f1212003600a883100a61ffc00687a5184e018c31f87d1051220cc3de822f01521334269809310150036418824d0c7e24a4418863f1066014c3ff824d0932005402a880b09a602fc11282270f7a023c1488c2b010e028c14282871a06205417d8183001a05bc4448632817f20c431f8833002a015440584d300a61ffc24c881f0152023c1488c2b0482028c14288150fde0bec284816f08a62952054c833103e1ef44388379132221b2051c08f0522090441f80bf0292248202ac499036a116c0e6836b1905014e418801500aa1e940298073836a044202ac4670932005440f804900c620543e8863f0a1220cc6738a570ee61dc43638055031206d46bf80c91015015600a881f047238ca029c24d08ce00542288053102a0154148863f1066) (q (ReplayFast.packedGroup 6 0x256c036403d83fe001c1208035147a18fc18b860d01b621ac48787ed034e023c4f88463092600f45ee819d137a082201ac007062e07fc12080350c1a01e40488095068a2ed2048c0911a46231c1a28cae81230b3459086bd140603fa03cc00703fe090431f83170d520a14148861f011d00d60038317048233f403c828b006a28543d480fb01d202fa03cc0070c7e0c5c0ff824100f2308c5868291034e02444f8809a8123389c0948c9080f3054c0d48a14800f202c0ff82411066030c4188039000e183403c81870a4a03d404887ff01b60a9403a80eb0e8e041431582cb058e07a45ab410582ba030c418803900f2001c120860d0a4a202c0c380f5106602443ff82a500ea03ac0238ba10ee61aec167881513061e92075c1ff0482183422f846314d6124c5ec861f0c560ad414240db892e05aa048c1ff0482001c30680790a4a061c24480951136120427a8ae080f307fc06188310482001c0ae80eb147a04ac30680791bca18ac16b8bd908c501e60ff80790912030c418800702ba04ac12080eb147a0e8c30f849709ee20cc6418bcb00ea231c0488ca1048e036c01584630bb60f74203842e81d707fc120860d007214b408282ef1b6101e60618831000e057409581ff101605fc07584f700f105fe0ff824107d21832095c1ff0482183401c849302fe00fc00c812b020a14b2095c2ed0b96070c0fb812b044105760ff8aed048207fc306851b043e0904306851b121e202c53780f38ffe111467140078482220c67e88331016134c12f80c3106220cc13280f3000e098a079c7710e7200e431580f30b9614ac0c0815c800f090417782b5000e0a2a132c7911ba5098e12f80c3106200e4131852b055e25ac0ae4263818620c441982411ba61dc43bc87390cba03cc1678263059a0bec4b8809c84c709044e240f393d618ac50280f284bf09046e84255848228f41c08094816f0ba405b424790160a943ff41ff8dee0442075c9cf070214a404a8d9501d503ce07a8031048218ac2dc80f3035e165441340f381e60b12082c60d068a04ba03cc63f030e041441984a5102a1b743ef809d03fe207c1c1824700f21ffa082c241147a2ed41c08104848f0df466e8b0b0ffd03e607c80f683c708dc3ab81e30eb619743a886b505aa0a7c151825f04aa0ccc10e824684bf0f541e8885e84ab140425542478a161d4435a8725048e0912066c50b0eae078c3ad865d0ea21ad4392874f0276033419882d5048a2aa433e82a3046e091e32883d50956135426883ff0ccd091625d866884670fe4510866481ef118c07b83710a9a35e2118c64f0df5080e28d89ce83230dc40c8419780ea2fe20c7c529138d04c631582cf0e41045e28f8196806f1c2c42d886f04ea181430382310466080c0c780371655029e098807b014d00fe01f811680b7016c6cf829a836300fc1034107851a23840838b6e8353091416641a191ae081a0bbc07b0ce10596183884482bb091c0ae411f8afe146c568849500260dbc49b88fb023e059446a84631b520b5a0b2c57f02ca06c44358176823f0dbc2bf851b11f6047c2e8841d081105de2bf836f126e05dc28d88fb0bae118c3d585d11b3d05962bf851b06de095208bc45b08be0dac16b801e809306845e08048810b045c1f5852317fa118c52e8341010a00aa0aac18f060a09ba090c5f314d10176231804700b9023e0d3845e80db072c50889bd011d0166293852500b201b2079c165059502b60aa87f880fb0e74090848480f304ec26c800f08ea1c74351868b0de20fe44a280ad076201e403e80f315362e440d4425b8ce21be209bc84500ea04dc3274033841a00ca12bc3170ba5095654a8da9126d09260048399197503fe07f863c8487090c061424581f6001a121c62500d508ae1aa866480071814115822d000614d20d9cbb5036627c207fc029004a03fa101c6070e5e1c2c101414b8a36052c2a841b7899a12cc53741b3836606da11fc717012a2f2a11ecd9f0572315210fc21f06d22ed210fcbb5143a041210bc4f31891051611c814484130c5c26488f4840f367c22f404380861ffa0e7c0290c1a30644514155900e09cc3db412b8412375a08cc1190f2903c629285d081cb05542aa40e180ca040a06fc1291279034e4e3863d051615bc0ce406f804a037c069800901ca01bc11d86bd025612dc1a5860c80df0394070803100dd038607280d30012037c07880e108b503c66dc80f1092e23b407280d3004e279c23181cf0032303a072c97701a7037c25880e5178204ac09480d311d903965e08db90256037c16689c501c9034e06f82c716420f8c3a980d3003d073e0048025039e23b42318b3707be320c61a420589562aa425f86688407382c239420185c22d120ffc81f0a1220520b0c1610ff507ee3ff82030f1907b604e83190ffd06f6647849500ce06f20f5c4871249076617d8cc280c30c2403040f788c60dc41b48b2901ed008e31f8022837b0d8423041b988ee25620b0c5090ff1043611c8c2116ea2a4a070cd33156212d206ec8ed01fe12ba06cc50f046a19f2069c10101a60fac535408f801214ac0b0408783e2040400f40499a2612d46f481bc808b18bc318808f03b1008e321811101c2160c01c80230c1200c2011c833007201242c181b9008a141c305851b0a42008c482828f1796123403a8a6f0152) (ReplayFast.packedGroup 6 0x15601883eb0a461cac42580dc809330440184045808a001c48a80b90a46086c3068c8f07d623b40424045808a202c2228467000e1f440f687bc808b08e433d81d0807b08e43a1823d179500e60038928801f08e414780070fa202743ef813b001e00e4419830312e60b3c4b1815f12461dcc64e8c8080730a3c000863f019e1224468858903ce271a005c0070fa21ef41178ba6800f029400387bd048620c401e800b061200e401881f2807b002c0228831006200f40038049013220ca024cc25008b053c00580451492012401e89eb000e1ef44198149102501263f784c3106218fc37b880b087e00f40228039001627ac00387bd10661e9426982e4808b07fc2448acb185212240228ca108bd0116244803d113612042148aed074100f602485b9007a146c0ff8731038900f601e80490b72002c524862b106100f6005804900aa292441881ff000e18fc41980f50062202c02284d30c5e1dcc35d87a5059e00f43de8227091222c202ac0490b7201140ff851b023e15f40e2855106e20da404381f102f627c40a54049809212740ff4049809200d4022803d801a00f2024c00b009202e44054049832a07fc02280070092001c3de8833001603d402284d30c5e1dcc3bc87270d8e1974413809d18d61e9440a87df0416171c0e08bd304020d441aa866900ee1942024c73d01120a52022c0390c8600e40f2403d800e1ef431f8833001603d401880450ee60464113870f101602b43ff844501061a6c285878a801707fc0248381007a015406480b11066002c00387bd01b607ea02ac03d147a14a416180550b6a0d0c39d803d147a0b0c29480550b6a0d0c11d812e80ab28f402a885700690156024859f007a08ec00580070f7a2c9406880b110660c240f9403d809200f403c8a3d047601542d082c903ea219c030836506d21762030c46308b604040874055807a012403c8a3d00c201ac231836500aa007a035c03d009201e40308a3d0476303c24b806b0386235c00f406b8a5216d41a1845a80c30184080806e80c300f4024807900c20d0c2314061807a012403c8529070216d4035880b147a0adc315818c80a301c4058400b809200f4003838100a20184005807880c3122422d801b06c20da41a08b7902e901460288381009200f4030801f13e201b403980799782266c6a6407380c2007c1b28bb480db00ec51e852907c230b2030c0510702122401e81c308b627c403680558c162f041a18d4e80a31224024803d0b3a16840ee8d4d0592014442b848908b60d0423e81210c85014600c814c8093001c02481c300c22f0402a848900e60b4c00f845b06c20da41a0817500ca0142039c84108b501560248061056e01bc024806105862f04305803d0ba601ac0e4800700aa00ac03c8341010218fc42b84f708c601cc07e8093025902060308bc100f20d0402480550476182c01e85d30386001c231845b0926125c1d28c0f0036176430d81b880f3012401e85d300d6074c0308bc10092169c0e1810906ca007c1b081c900aa00ac161823b0c1600f42e9806b000e18fc27b8073012604b407e845f0c3625643e24073892e062a02ac07300c22f0402a834108c5015602485a700c22f04305803d0ba601ac53e810906c20d9403c862500a901e6418863f09ee34aa039c0490b4e01841618bc1047600f42e9806b1016001c02380790c7e170c2e481b709ee20cc0398109085e0d8421d40738f7a0df41cc8ac90ee61c3c50f807280f3012401e85d300d6074a039c79d0ff61fe40b084ec80c300f42e98049038628f4306890f00e60b1c030820708b600fc5ee89bd007a174c3068523000e28f406d80490386018401f81b30746117c65082d7121e116c5ee840700e616b403581c90c7e13dc0a0842f025a00aa030c03d0ba628f406d80070c1a148c244849300c200e431f87c480c300f42e98a3d00e6018403c8a6a80c3122401e85d3009201ac4058007147a036c0e18075013e04a431e8833000e1ef4030824a80f3369c0e340738c1a012415d85a500df18ac01a406b8392070c037810b005610943888d17058628f2024c03d0ba60124035806d947a00ec166406b809200f4305823b178216dc1a1845b092e303c3a381888093117c231849300e629da01ec007007a0afc1608123147a0e0401d890f00d6117c231849314ed00f61c0803d000e01b451e8529057a0124192806b0b6e0d1c1f38b0b1a2213f2024c06d147a0ac4024803d10160bec03c863f14de023c31f8833000e18cc3b986c70d7628f411283370f7a37943418080811f047416e8497027d0206076810301c2011c4ec8271023212ec1288b8d04a6077c3348651010201dc3c1406d80920bec5e08d4d00da16b4165808f00f20b3c00387bd0c7e320c419840301b62d342318773008e046435d8c00811f2f046a6806d0b5a0b2c03c8c8308062ed2036c03d101606540368d4d1782001c05a8079011e00ac0938b3305ae215c6f282b30b65023e107853f10ce16ca03cc03d03a501b66a68523000e01ac18d8d42809308ec51e8007070226bc4d88da714d6049c024806b00da070c1598b9480db0b9c2d98c6d05d101ae0588b5e809316b417382e90806118a01ec381009201aa003c007039a02e40034035848620c2003c007062e090431f8035007a095c5088753039602c407d8cd10d52))) (q (q (ReplayFast.packedGroup 6 0xd3c03c40238c321d443928a4b104d006e041862b0476006c65b8073004624bc13e401b8c5616e4041806f0c321d5c39a80b50036015c0af89eb0dc6218a05ac6190eb21a443a88725047616e405880471c122db44db8078816301b422f40af848a0614554407d80ce01f2055c5b7132e0242054c62b1bca2e8c678408796520bac2e68371032203942314049810e2c5418b8a15041a288a002c2391602085c30684870baa32cc22f81b103d207bc00281570c6e086453440418082012451e40a5960e046c49e409d87ae172403980b68137085c22e8d1114d232d470e408d835a183203bc463011a2e8c1a0807680af32dc033823b0036044c603805f00ae05f204bc05f01ad02365ec86c28117121c0d88073125d020e07b80f9017601a446a8d790c560dc4072407d86d606ea03dcc07050d01ae08a84e680b315540af896e80ab0c140b2401f80c618643ab874f0eb61cd442d865d0fbe209c40a881f0f1a294445d85bd013e16fc00f8277097e19943388307129201ec0d18274803f20543de816f0019006630c82fd0e9e216c117886d103d004e2ea801e800b01bc4eb8059090e11fc23e838f19420df44f58b01042e10dc00c824d141a019c5948173125e004c011827b079a001431e834f0bb6184c3a887570e4a1cd4298855d10210066243847f08fa0e3c6508019008e018c3d28afb00aa0234065809b01c61f4202ac22905a2075a00fc01f08be0404315405186c203c201cc52507360d32003c717000e3472017c9a51b1a2a8a008c055002100ae092808e803b182c5e0838f0071006e175823b182500363d2806f000a00ac11c8063104e1ffc021881f102a11142de85bf0c22006c3a887570e9e0a3435a87350e162e1c5bd838900ea0a1c1428183062e34043e8859101b2003200dc06f0c2e1d3c3ac84b9005d001601585b90f4a08e4031800503f20c7404e8035003627ac037801d0bb60854108828b179a01d4413878d103e20543e8813b0c2e22f42df87510eb21d6c39c86910cba02ac0d28333066a0c0415082d5052e166a00ec5b9006a006c04e831d0026016411c80630c7a0144145847908f60aac306814308b60d145ee852d003a056c11180ae80a3133404e823903261834296834b068a01bc2dc86190eb21c7c31585b916521034027843080370c7401280290472018c2f98d750c1a14a404a823f051608345e685b30122006c047862b04ba29aa002c02b0f4a00d42dc800513d601bc02885db0bfa1084213806b1af218ac20682cf069e18643ab875b0e6a19744138815103e22ec027855f03460cd2035c63901790146534806300a22a8c0a1405194d218f417d806f0b7225e43c6400594d208e40318005147a2b7c6d3809514d6034c242812319660c5c31c8423011e00640bc40058472018c03585f1016218e45c2808b012e0a14632819d020e002429581530b6a024400d8141000a0142035ca690c7a32cc11c8adf0c1a14a404a848508fe0e4c041806a805702a413587a500c600ac17d8cb3062e103c0378055104e1ffc3e8844513922054285861116921d3c3ad8237046a078c385865d019a137c5bd80a5065d015665985f5099601f2015c06f0f4a02a402a80ad08a208e400880630c1a00ac30c874f0eb200be38586910e3e209c3ff881500861e342228b870b7e16f409d84bf0ca61414208868504620eac01740ad8fde12e4031405593921e92015c28d00a900462658b090c7a314c008802a815330443d240338066066c2d885b7001217242128090814b0874344403f9602121c1c08c83120600fa04fc5110bbe22d202ac51b00a902766108213017900f6301803c8093121c02440858bea0212002c4a50009026e25280be813312940604093894a0fc2048c4a507d9023e25280e6807b181401e40898c0a21b2024c1bd0091021e1208208810b00a41244083851a043202dc60b0a4e06642928095051501060348040800f001c02d4081800e161203cc007130101de0038bfa80e7001c14c4071800e0a6a037c007105d01b600384a080d7001c2514061800e162a02fc0070b1901660038586808b148c5fa404188be118c2438ba2807b143428780b280730d841a6400180022dec40540318bd2195439f4023800e268a007c0070c8900360638058800f059c0038038801711146c74007801a001c32181e5000f18fc00380410062202c01180451066134c08881b30015001e0208031101618fc41984d30046011400387d114ae1de432e800f01e5008e01e803515da008a01ec03d008a207a01ec05f101612e401e405f808202e201ec05f0fde065402080f5051e129402289eb000e20cc26980a90ee626342af855d03060df44538b0d1a0a049c27e8b0b013600f202fc7bd000e1f4417e80070fa21ef41178041008a21b4364873513d603d44ca404180821fbc0228041036a03ba024cc8f141a0e3c06f88a8808301042498a3f036101060068045006a01240208a3f0b1227c446882591b3d012601a863f001a011464e8043001720cc00381db0cae002a022c045009215f428d805f0cf5016625d82048093011400680490912086c0e889f103560e6c6cf4049806a01143f780ef037e00c2022c7ff008a012408840558c160162024c00100aa012432140558002190c02280310a46119c3068c8f07d6015423381cf01b9) (ReplayFast.packedGroup 6 0x12c3fd400d800600043d280150006000400787a50022003430a87510d7218ac641837100c20172006c7df0c52173c30a874f0e16004c3ff8c29002e118c54c874702b208943d287210c2a1d4435c8463008e2a643a388f50f7a241c0ef87590d221c7c3a7885b0eae1cd440f8a9908c61d1c47a87bd02aa011c35c87a5104e1e34027809f001a029c3388232802f0da42a08d4c801b1e94031846315321d1c47a800d0f79004e0318b89103d004600080030022003c00188d50b9a004a00ac51d0b8618ac1678c8306e2118c02380588023146c3d2860d033e0894008401380c6080c0cf8369010a2b2c231809300ca00e4036401186d204c2006c227094e2bca001c00300dd002e04480048007000c40a400584521acc36884a91311000e00080030f4a18543a886b90e361f42001c06f001e000c002803f1602320c10b848700c6004c049801d0135001640a80110002000c3d280050916002c4e7802f06922692005c6130ea21ef4029881e800b1f7c007800b062e000c4e78001000a095400b40058022003c3c6804f0016000430987590e3e1a44001801f069e00142668505075a2f7c2314005862e273c00284628017003c000801100061e94005858f0fbe018c31686130eb21c7c348874f10b61d5c39a87510d721c943de804f0f1a207c1138155003612ec28481e1001a135409b801480171f7c000800f00161e92008c815001e000c00c824100210066001800f003221ac2f5809717810066000800f0f4a000c00c87bd0916184c3a88227104e142c55340198fbe002e0318cbd0c261d4435c8b3f0eb21c7c3de8827009e1e342858a9f0036002c3688305060e015422686710c9a05a45c688bb009a08aa001c06f0ffe000430a874f0e16003c03180430f4a00643a884bf102a018c222846f0e4a0ea42288b0f0042207c2848389169208b432484bb0cca05c40014021902a2c3c1be86b5075204f4011802100c5008e2ac8063104e142c5a48225044e08b430687bd071a149c18b84ab018a1af2010c021030e17ac2918033172d00864358cc3178201441f38d10803301bc40a800f00321ffc309874f0e16018c66e8b868033000400786130ea21d3c38580430d6a1e94031813d003209040c389cf062e149c292802d0d7a031401d87ff088a2e1c25f8b0f07ee12ac19e84630c920d3c332882702e222ea00cc00f027a000402187a50ffe184c3a7870b10b61d443928063088a2e1c587837d097e00645cb83810335006603184450fbe209c3de837f0976171c1138b550165005e0388a78802b133426a848506fa15740a38030801b08cc0bb8b1a8017142c3a782270cfa1d4439285c70eb6197442d8201015e2eb2002c2410e8e0014166815b0d790016120874700520c4c29f805b17ea0bbc57d8484800301bc00282f1010e002c0338cb7001e18643a88725001a08e4051828d02be01ec03a80010ff2271c2318507141d000630c874f0e160002006c005059e01bc59480870016003c1758009196e1ffc30c875b0cba0cc41978139026a1f4440a8063088a18643a7870b10b61d4435983f30f7a08bc5a482a903aa00f2005c0051652021c037800b0472003c031800d1602005c008860d0c2a1d64348801f069e118c023825d00320052006c04f00de0014594800f00c6003430c80210eb21d6c32e871f0e9e1c2c1d483f3059e0cd43ff81fd088a01ac267841104b61412010c06f000a0b3c59a400d800a002c0078b29010e01bc03681a1102a28fc126800d0045006e21984d10a09005e11c82f305d62b7c51e8da70c1a02540108a6a80170014175806f059e2cd4004cd8b0fa10016012800500de18ac6f286830b721724034800f001208e41338a3d02be305c13e800b103e379c40a400b8a56018c2f580aa801300146f280690c5616e4341800900de027402084630f7a0d3c1b08c8f04ce21ac0af800b0c321e1c3fc80a110221d3c03f8036801722e429c40058012020c00281bd00ce01f431581130ba90016041800b000a08e4133862b04fa05444e3400b800a020c004862b08c60dac1b085d5191e006a002c00f01060024315800b000a022a005c62b010620542dc806f001e020c005813313d618643a886e30e9e1c2c00483a902da27ac392853100c6114425d84bf002e1bb41ad87ff06722e1a005c00f0b72011c041806300de216442d80730c321d443ac86911c1200ac4f586e302be0984112823b00161b42015c00f00c60024046823b191e01442028093084a109c67940278f1637fc3fe4025998a0022010c02b011e121401380448037099c0b9808080130024341800f004202a40c7801a804332dc03c80090d0618ac2dc806f001e32dc30c87510e4a1d3c3858063069e00840128c37103d00963ec87f917122042010c6830c562e8c1a08ac500ae008200dc0631bca01a434180a9013a02c42318529068218340528c95004a04fc04c8102801301bc31580090472051430c87590d2218345ec8463008e1e344b287de803301d44ae878c8013003c315808300de006c0048cb70c321d3c42d805f17461f441a081ab0f7a116400c80770c6e065c242405f88c61ef402f86190e9e216c40f87d11b162b5a02fc0630436367c01c84050126263c5844009803618ac041806f00f218643a7885b17b22e8c004834100be09fc71b40238046)) (q (ReplayFast.packedGroup 3 0x45c1b8800d103e183438b800900161ef2006c0630bd603542d88091035e10940ec82a8800b00040078007001a1e94031881f0fa2209c3ef8611045214443a88757053a1b4400286b90e6a113418082ff1286027c42281630c990036001851b0c1a089400380010f4a1f44716872106d218546cc87510e9e1d6c6c587bd0d72216c32e8dbb175a068c4d440078002000c00380150f49001e008800d0006047c1b780010f4a18ac0988ad108c60bbc11384950f7a307c60780068023000c007800d00021e9431487190c2a1d443ac8691023e0dbc0318ad108c6125402380490f7a089c013801115e6004e22287fe8023) (ReplayFast.packedGroup 2 0x1a8001015a003a000c06f00021e940018007000a0dbc00485c102be184c3a886b912861f42004c0030002003c03187a5000e001408f88270fa2207c11482d10c26075c3a8804715e607ac00940058006001428e85c3001e001c00087a500c61f4411482d10c2a1d443a786b90d66216c127815f0b82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h52 h56 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u20 := (R (R (R Z4044 u56 56) u84 84) u120 120)
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4129,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1126 7),(R u70 Z1935 70),(R Z2857 u120 120)⟩,⟨Z490,Z1365,(R (R Z2220 u105 105) u123 123),Z3413⟩,⟨(R u70 Z676 70),(R u32 Z1537 32),(R u48 (R u46 Z2439 46) 48),Z3707⟩,⟨(R (R Z897 u66 66) u84 84),Z1751,Z2681,Z4021⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4155,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R u71 Z1994 71),Z3098⟩,⟨(R Z526 u67 67),Z1430,(R Z2274 u112 112),Z3505⟩,⟨(R u71 Z723 71),(R Z1581 u96 96),(R u121 Z2523 121),Z3763⟩,⟨(R (R Z949 u67 67) u84 84),(R Z1795 u67 67),Z2730,Z4057⟩⟩,⟨⟨(R u65 Z408 65),(R u121 Z1255 121),(R u57 Z2072 57),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨Z578,Z1468,(R u48 (R u46 Z2340 46) 48),Z3570⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R u65 Z1670 65),Z2573,Z3830⟩,⟨Z1037,Z1839,(R Z2776 u56 56),Z4075⟩⟩,⟨⟨Z457,(R Z1317 u122 122),(R (R Z2167 u105 105) u122 122),Z3352⟩,⟨Z625,(R u32 Z1493 32),Z2394,Z3617⟩,⟨(R u20 Z846 20),Z1721,(R (R Z2618 u52 52) u59 59),Z3873⟩,⟨(R u6 Z1077 6),Z1884,Z2819,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4134,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R u70 Z1947 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z504,(R Z1373 u123 123),Z2252,Z3427⟩,⟨(R u7 Z691 7),(R u32 Z1541 32),(R u57 Z2490 57),Z3713⟩,⟨(R u20 Z905 20),Z1760,(R (R Z2696 u84 84) u120 120),Z4026⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4159,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),(R u71 Z2002 71),(R u128 Z3199 128)⟩,⟨(R (R Z551 u28 28) u44 44),(R Z1450 u61 61),(R u46 Z2283 46),Z3512⟩,⟨(R u71 Z730 71),(R Z1585 u96 96),(R u121 Z2531 121),Z3780⟩,⟨(R (R (R u20 Z975 20) u28 28) u52 52),Z1799,Z2738,Z4061⟩⟩,⟨⟨Z424,(R u121 Z1261 121),(R u57 Z2080 57),Z3317⟩,⟨Z593,(R Z1478 u125 125),(R u48 (R u46 Z2345 46) 48),Z3577⟩,⟨Z814,(R u65 Z1682 65),Z2580,Z3839⟩,⟨Z1045,Z1849,Z2787,Z4080⟩⟩,⟨⟨Z466,(R Z1321 u122 122),Z2183,Z3375⟩,⟨(R Z631 u69 69),Z1513,Z2419,Z3632⟩,⟨Z854,Z1727,Z2626,Z3877⟩,⟨(R u70 Z1093 70),Z1892,(R Z2830 u56 56),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4147,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1152 71),(R u7 Z1965 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z512,Z1411,Z2259,Z3437⟩,⟨(R u7 Z701 7),Z1553,(R u57 Z2499 57),Z3721⟩,⟨(R Z924 u3 3),Z1775,Z2703,Z4030⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4163 u56 56) u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1231 57),Z2011,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z557,Z1455,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3522⟩,⟨(R u32 Z745 32),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨Z1011,(R (R Z1823 u44 44) u52 52),(R Z2748 u125 125),Z4066⟩⟩,⟨⟨Z440,(R (R Z1292 u28 28) u58 58),Z2117,Z3321⟩,⟨Z609,(R u32 Z1482 32),(R u48 Z2384 48),Z3591⟩,⟨(R u65 Z828 65),Z1696,(R Z2589 u122 122),Z3859⟩,⟨(R Z1054 u69 69),Z1860,(R Z2800 u120 120),(R (R Z4086 u56 56) u120 120)⟩⟩,⟨⟨(R Z472 u66 66),(R (R Z1345 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),Z3382⟩,⟨(R u46 (R u6 Z648 6) 46),Z1525,Z2424,Z3652⟩,⟨Z863,Z1736,Z2639,Z3882⟩,⟨(R u70 Z1100 70),(R Z1902 u69 69),Z2846,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4151,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1158,(R u7 Z1977 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z521 u67 67),(R (R Z1426 u84 84) u96 96),Z2269,Z3446⟩,⟨(R u71 Z714 71),Z1575,(R u57 Z2506 57),Z3749⟩,⟨Z942,Z1784,(R Z2725 u61 61),Z4051⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4167,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1246 121),(R (R (R Z2062 u72 72) u112 112) u120 120),(R u128 Z3246 128)⟩,⟨Z569,Z1460,(R u48 (R u46 Z2330 46) 48),Z3564⟩,⟨(R u48 (R u32 Z755 32) 48),(R u1 Z1644 1),(R (R Z2567 u52 52) u58 58),Z3803⟩,⟨(R Z1027 u5 5),Z1828,Z2753,Z4071⟩⟩,⟨⟨Z450,Z1298,Z2158,Z3335⟩,⟨Z616,Z1486,(R u48 Z2388 48),Z3613⟩,⟨(R u65 Z835 65),Z1710,Z2594,Z3863⟩,⟨(R u6 Z1069 6),(R Z1876 u5 5),(R Z2805 u120 120),Z4106⟩⟩,⟨⟨Z478,Z1353,Z2203,Z3388⟩,⟨(R u70 Z664 70),(R Z1533 u96 96),(R Z2430 u112 112),Z3689⟩,⟨Z889,(R Z1744 u66 66),(R Z2645 u123 123),Z3886⟩,⟨Z1110,(R u46 (R u6 Z1920 6) 46),(R Z2853 u120 120),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4130,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R u57 Z2926 57)⟩,⟨Z493,(R Z1370 u123 123),(R Z2221 u123 123),Z3415⟩,⟨(R Z682 u110 110),(R u32 Z1538 32),(R u48 (R u46 Z2450 46) 48),Z3708⟩,⟨Z898,Z1752,Z2687,Z4022⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4156,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R (R (R Z1215 u72 72) u84 84) u96 96) u120 120),(R u71 Z1997 71),(R (R Z3102 u122 122) u123 123)⟩,⟨Z527,Z1434,(R Z2275 u112 112),Z3508⟩,⟨(R u71 Z726 71),(R Z1582 u96 96),(R u121 Z2525 121),Z3775⟩,⟨(R u20 Z952 20),(R Z1796 u67 67),Z2732,Z4058⟩⟩,⟨⟨(R u65 Z411 65),(R u121 Z1257 121),(R u57 Z2074 57),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨Z579,Z1471,(R u48 (R u46 Z2341 46) 48),Z3572⟩,⟨(R u1 Z795 1),(R u65 Z1673 65),Z2574,Z3833⟩,⟨Z1039,Z1841,Z2784,Z4076⟩⟩,⟨⟨Z459,(R Z1318 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3353⟩,⟨(R Z627 u69 69),(R u32 Z1494 32),Z2396,Z3619⟩,⟨(R u20 Z847 20),Z1722,Z2621,Z3874⟩,⟨Z1079,Z1886,Z2820,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4136 u56 56) u120 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R u121 Z2943 121)⟩,⟨Z506,(R Z1374 u123 123),Z2253,Z3432⟩,⟨(R u7 Z694 7),(R u32 Z1543 32),(R u57 Z2493 57),Z3716⟩,⟨(R u20 Z907 20),Z1763,(R (R Z2698 u84 84) u120 120),Z4027⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4160,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1225 57),(R u71 Z2003 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R (R Z552 u28 28) u44 44),(R Z1451 u61 61),(R Z2302 u61 61),Z3514⟩,⟨(R u71 Z732 71),(R u32 Z1589 32),(R u121 Z2532 121),Z3782⟩,⟨(R (R (R u20 Z976 20) u28 28) u52 52),Z1806,Z2739,Z4062⟩⟩,⟨⟨Z431,Z1263,(R u57 Z2081 57),Z3318⟩,⟨Z599,(R Z1479 u125 125),(R u46 Z2354 46),Z3578⟩,⟨(R u65 Z821 65),(R u65 Z1685 65),Z2583,Z3841⟩,⟨Z1048,Z1850,Z2788,Z4083⟩⟩,⟨⟨(R Z468 u66 66),Z1322,Z2185,Z3376⟩,⟨(R Z632 u69 69),Z1514,Z2420,Z3633⟩,⟨(R u20 Z856 20),Z1730,Z2627,Z3879⟩,⟨(R u70 Z1095 70),Z1895,Z2843,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4148,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1153 71),(R u7 Z1968 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z513,Z1417,Z2263,Z3439⟩,⟨(R u7 Z703 7),Z1571,(R u57 Z2502 57),Z3722⟩,⟨Z935,Z1777,(R Z2721 u61 61),Z4031⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4164 u56 56) u120 120),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),(R u48 Z2016 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z561,Z1456,(R (R Z2326 u110 110) u125 125),Z3528⟩,⟨(R u48 Z746 48),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3787⟩,⟨Z1013,(R (R Z1824 u44 44) u52 52),(R Z2750 u125 125),Z4067⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1293 u28 28) u58 58),Z2126,Z3327⟩,⟨Z610,(R u32 Z1483 32),(R u48 Z2385 48),Z3593⟩,⟨(R u65 Z830 65),Z1701,(R Z2591 u122 122),Z3860⟩,⟨(R Z1055 u69 69),Z1866,(R Z2801 u120 120),Z4087⟩⟩,⟨⟨(R Z473 u66 66),(R (R Z1346 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3384⟩,⟨(R u46 (R u6 Z651 6) 46),Z1526,Z2425,Z3654⟩,⟨Z876,(R Z1741 u66 66),(R Z2641 u123 123),Z3883⟩,⟨(R u70 Z1102 70),Z1905,Z2847,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4152,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u7 Z1978 7),(R u128 Z3095 128)⟩,⟨(R Z522 u67 67),(R (R Z1427 u84 84) u96 96),(R Z2270 u112 112),Z3467⟩,⟨(R u71 Z717 71),Z1576,(R u121 Z2516 121),Z3756⟩,⟨(R (R Z945 u67 67) u84 84),Z1786,(R Z2726 u61 61),Z4052⟩⟩,⟨⟨(R u65 Z399 65),(R u121 Z1249 121),(R (R (R Z2063 u72 72) u112 112) u120 120),(R u128 Z3247 128)⟩,⟨Z574,Z1462,(R u48 (R u46 Z2331 46) 48),Z3566⟩,⟨(R u48 (R u32 Z758 32) 48),(R u1 Z1647 1),Z2568,Z3816⟩,⟨Z1032,Z1829,Z2758,Z4072⟩⟩,⟨⟨Z451,Z1301,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3337⟩,⟨Z618,Z1487,(R u48 Z2389 48),Z3614⟩,⟨(R u65 Z837 65),(R Z1715 u2 2),Z2613,Z3864⟩,⟨(R u6 Z1071 6),Z1880,Z2806,Z4107⟩⟩,⟨⟨Z480,Z1354,Z2214,Z3390⟩,⟨(R u70 Z667 70),Z1534,(R Z2431 u112 112),Z3690⟩,⟨(R (R Z892 u66 66) u84 84),(R Z1745 u66 66),(R Z2646 u123 123),Z4016⟩,⟨(R u7 Z1113 7),(R u46 (R u6 Z1923 6) 46),(R Z2854 u120 120),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R u70 Z1941 70),(R u57 Z2927 57)⟩,⟨(R Z495 u3 3),(R Z1371 u123 123),(R (R Z2222 u105 105) u123 123),Z3417⟩,⟨Z686,(R u32 Z1539 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3710⟩,⟨(R u20 Z900 20),Z1754,(R Z2694 u120 120),Z4023⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4157,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1216,(R u71 Z1999 71),Z3158⟩,⟨Z529,Z1439,Z2276,Z3509⟩,⟨(R u71 Z727 71),(R Z1583 u96 96),(R u121 Z2528 121),Z3776⟩,⟨(R u20 Z957 20),(R Z1797 u67 67),Z2733,(R (R Z4059 u56 56) u120 120)⟩⟩,⟨⟨(R Z417 u105 105),(R u121 Z1258 121),(R u57 Z2076 57),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨Z580,(R Z1476 u125 125),(R u48 (R u46 Z2342 46) 48),Z3574⟩,⟨(R u1 Z798 1),(R u65 Z1676 65),Z2577,Z3835⟩,⟨Z1041,Z1847,Z2785,Z4078⟩⟩,⟨⟨Z460,(R Z1319 u122 122),(R (R Z2169 u110 110) u122 122),Z3372⟩,⟨(R Z628 u69 69),Z1506,Z2398,Z3620⟩,⟨(R u20 Z849 20),Z1724,Z2623,Z3875⟩,⟨(R u70 Z1089 70),Z1889,Z2821,Z4113⟩⟩⟩,⟨⟨⟨⟨Z141,Z4138,Z141,Z141⟩,(R u71 Z1148 71),(R Z1952 u110 110),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z507,Z1404,Z2257,Z3433⟩,⟨(R u7 Z695 7),(R u32 Z1544 32),(R u57 Z2496 57),Z3718⟩,⟨Z913,(R Z1769 u3 3),(R (R Z2699 u84 84) u120 120),(R (R Z4028 u56 56) u120 120)⟩⟩,⟨⟨⟨Z368,Z4161,Z368,Z368⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z3211⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1453 u61 61),Z2317,Z3515⟩,⟨Z735,(R u32 Z1595 32),Z2537,Z3783⟩,⟨(R (R (R u20 Z977 20) u28 28) u52 52),Z1812,Z2745,Z4063⟩⟩,⟨⟨Z433,Z1269,(R u57 Z2083 57),Z3319⟩,⟨(R Z602 u5 5),(R Z1480 u125 125),Z2382,Z3579⟩,⟨(R u65 Z824 65),(R Z1687 u105 105),Z2586,Z3854⟩,⟨(R Z1051 u69 69),Z1851,Z2796,Z4084⟩⟩,⟨⟨(R Z469 u66 66),Z1336,Z2188,Z3378⟩,⟨Z633,Z1516,Z2421,Z3641⟩,⟨(R u20 Z858 20),Z1731,Z2632,Z3880⟩,⟨(R u70 Z1097 70),(R Z1900 u69 69),Z2844,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R Z4149 u56 56) u120 120),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u71 Z1155 71),(R u7 Z1971 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z516,(R (R Z1422 u84 84) u96 96),Z2264,Z3443⟩,⟨(R u7 Z706 7),Z1572,(R u57 Z2503 57),Z3724⟩,⟨Z937,Z1778,(R Z2722 u61 61),Z4048⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4165,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),(R (R Z2034 u8 8) u56 56),(R (R Z3236 u59 59) u64 64)⟩,⟨Z563,Z1457,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3531⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3789⟩,⟨Z1019,(R (R Z1825 u44 44) u52 52),(R Z2751 u125 125),Z4068⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1295 u28 28) u58 58),(R u46 Z2135 46),Z3328⟩,⟨Z612,(R u32 Z1484 32),(R u48 Z2386 48),Z3596⟩,⟨(R u65 Z832 65),Z1705,(R Z2592 u122 122),Z3861⟩,⟨(R u6 Z1060 6),Z1869,(R Z2802 u120 120),Z4088⟩⟩,⟨⟨Z474,(R (R Z1347 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3385⟩,⟨(R u46 (R u6 Z653 6) 46),(R Z1528 u96 96),Z2427,Z3656⟩,⟨Z878,(R Z1742 u66 66),(R Z2642 u123 123),Z3884⟩,⟨(R u70 Z1103 70),(R u6 Z1912 6),Z2849,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4153,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 (R u20 Z1168 20) 32),(R u71 Z1988 71),(R u128 Z3096 128)⟩,⟨(R Z524 u67 67),Z1428,(R Z2271 u112 112),Z3479⟩,⟨(R u71 Z720 71),Z1578,(R u121 Z2519 121),Z3758⟩,⟨(R (R Z947 u67 67) u84 84),Z1789,Z2727,Z4053⟩⟩,⟨⟨(R u65 Z402 65),(R u121 Z1251 121),(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125)⟩,⟨Z575,Z1465,(R u48 (R u46 Z2332 46) 48),Z3568⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u1 Z1653 1),Z2570,Z3823⟩,⟨Z1034,Z1833,Z2759,(R (R Z4073 u56 56) u120 120)⟩⟩,⟨⟨Z453,Z1307,(R (R Z2165 u105 105) u110 110),Z3339⟩,⟨Z619,Z1488,(R u48 Z2390 48),Z3615⟩,⟨Z840,(R Z1716 u2 2),(R (R Z2615 u52 52) u59 59),Z3866⟩,⟨(R u6 Z1073 6),Z1881,Z2817,Z4108⟩⟩,⟨⟨Z481,Z1356,(R (R Z2217 u105 105) u123 123),Z3410⟩,⟨(R u70 Z670 70),(R u32 Z1535 32),(R Z2432 u112 112),Z3696⟩,⟨(R (R Z894 u66 66) u84 84),Z1746,Z2675,Z4017⟩,⟨(R u7 Z1118 7),(R u6 Z1924 6),(R Z2855 u120 120),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4133,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),(R u70 Z1944 70),(R u57 Z2928 57)⟩,⟨Z503,(R Z1372 u123 123),Z2251,Z3422⟩,⟨(R u7 Z688 7),(R u32 Z1540 32),Z2488,Z3712⟩,⟨(R u20 Z902 20),Z1757,(R (R Z2695 u84 84) u120 120),Z4025⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4158 u56 56) u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),(R u71 Z2000 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R Z550 u28 28) u44 44),Z1449,(R u46 Z2277 46),Z3510⟩,⟨(R u71 Z729 71),(R Z1584 u96 96),(R u121 Z2529 121),Z3778⟩,⟨(R (R (R u20 Z973 20) u28 28) u52 52),(R Z1798 u67 67),Z2736,Z4060⟩⟩,⟨⟨Z421,(R u121 Z1260 121),(R u57 Z2078 57),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨Z590,(R Z1477 u125 125),(R u48 (R u46 Z2343 46) 48),Z3575⟩,⟨(R u1 Z806 1),(R u65 Z1679 65),Z2579,Z3837⟩,⟨Z1043,Z1848,Z2786,Z4079⟩⟩,⟨⟨Z463,(R Z1320 u122 122),Z2170,Z3373⟩,⟨(R Z630 u69 69),Z1512,Z2401,Z3629⟩,⟨Z850,Z1725,Z2624,Z3876⟩,⟨(R u70 Z1091 70),Z1890,Z2823,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z4139,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u71 Z1150 71),Z1958,Z3052⟩,⟨Z510,Z1405,Z2258,Z3434⟩,⟨(R u7 Z697 7),Z1547,(R u57 Z2497 57),Z3719⟩,⟨Z916,Z1774,Z2700,Z4029⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4162 u56 56) u120 120),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1229 57),Z2005,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z556,(R Z1454 u61 61),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3517⟩,⟨Z739,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2541,Z3784⟩,⟨Z1004,(R (R Z1820 u44 44) u52 52),(R Z2747 u125 125),Z4065⟩⟩,⟨⟨Z437,(R (R Z1291 u28 28) u58 58),Z2086,Z3320⟩,⟨(R Z604 u5 5),Z1481,(R u48 Z2383 48),Z3589⟩,⟨(R u65 Z826 65),Z1693,(R Z2588 u122 122),Z3858⟩,⟨(R Z1053 u69 69),Z1852,Z2797,Z4085⟩⟩,⟨⟨(R Z471 u66 66),(R (R Z1344 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3380⟩,⟨(R u6 Z635 6),Z1517,Z2422,Z3651⟩,⟨(R u20 Z860 20),Z1733,Z2633,Z3881⟩,⟨(R u70 Z1099 70),(R Z1901 u69 69),Z2845,(R (R Z4119 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4150,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1156 71),(R u7 Z1976 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨Z519,(R (R Z1423 u84 84) u96 96),Z2265,Z3445⟩,⟨Z709,Z1573,(R u57 Z2505 57),Z3735⟩,⟨Z939,Z1780,(R Z2724 u61 61),Z4049⟩⟩,⟨⟨⟨Z391,Z4166,Z391,Z391⟩,(R u57 Z1235 57),(R (R (R Z2061 u72 72) u112 112) u120 120),(R u128 Z3245 128)⟩,⟨Z567,Z1459,(R (R Z2328 u105 105) u125 125),Z3563⟩,⟨(R u48 Z752 48),Z1640,(R Z2566 u58 58),Z3792⟩,⟨Z1022,Z1827,(R Z2752 u125 125),Z4070⟩⟩,⟨⟨(R Z446 u2 2),Z1297,(R (R Z2141 u44 44) u58 58),Z3333⟩,⟨Z613,(R u32 Z1485 32),(R u48 Z2387 48),Z3602⟩,⟨(R u65 Z834 65),Z1707,(R Z2593 u122 122),Z3862⟩,⟨(R u6 Z1067 6),(R Z1874 u5 5),(R Z2803 u120 120),Z4089⟩⟩,⟨⟨Z477,Z1351,Z2201,Z3386⟩,⟨(R u70 Z661 70),(R Z1531 u96 96),(R Z2429 u112 112),Z3663⟩,⟨Z880,(R Z1743 u66 66),(R Z2644 u123 123),Z3885⟩,⟨Z1105,(R u46 (R u6 Z1914 6) 46),Z2850,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4154 u56 56) u120 120),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u32 (R u20 Z1174 20) 32),(R u71 Z1993 71),(R u128 Z3097 128)⟩,⟨(R Z525 u67 67),Z1429,(R Z2272 u112 112),Z3486⟩,⟨(R u71 Z721 71),Z1579,(R u121 Z2522 121),Z3762⟩,⟨(R (R Z948 u67 67) u84 84),(R Z1794 u67 67),Z2729,Z4056⟩⟩,⟨⟨(R u65 Z405 65),(R u121 Z1252 121),(R u57 Z2070 57),(R u128 Z3291 128)⟩,⟨Z577,Z1466,(R u48 (R u46 Z2333 46) 48),Z3569⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1661,Z2571,Z3825⟩,⟨Z1035,Z1835,Z2760,Z4074⟩⟩,⟨⟨Z454,Z1312,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3341⟩,⟨Z622,(R u32 Z1492 32),(R u48 Z2392 48),Z3616⟩,⟨Z845,Z1720,(R (R Z2616 u52 52) u59 59),Z3868⟩,⟨(R u6 Z1074 6),Z1883,Z2818,(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨Z484,Z1360,(R (R Z2219 u105 105) u123 123),Z3412⟩,⟨(R u70 Z673 70),(R u32 Z1536 32),(R Z2433 u112 112),Z3697⟩,⟨(R (R Z895 u66 66) u84 84),Z1748,Z2676,Z4018⟩,⟨(R u7 Z1120 7),(R u46 (R u6 Z1925 6) 46),(R Z2856 u120 120),(R (R Z4128 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
