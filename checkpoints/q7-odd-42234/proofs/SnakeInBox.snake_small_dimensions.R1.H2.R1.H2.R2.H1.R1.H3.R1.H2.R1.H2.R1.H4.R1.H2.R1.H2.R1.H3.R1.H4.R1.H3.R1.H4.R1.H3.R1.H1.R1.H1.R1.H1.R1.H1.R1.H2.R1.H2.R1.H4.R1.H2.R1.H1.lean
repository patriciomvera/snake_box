import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2306288 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 90673421238059478307651620) (lf 7449731147) (lf 110016824868412175078228012)) (node (node (lf 118207768879251) (lf 1736788) (lf 118207768879251) (lf 118207768879251)) (lf 12819161239) (lf 122609976631447) (lf 141303419347153)) (node (lf 12684894365) (lf 17114325179) (lf 1135028616763637916) (lf 141304359002353)) (node (lf 125355601207458) (lf 14564335815) (lf 130307497435301) (lf 3424553))) (node (node (node (lf 147339658756124) (lf 3482023) (lf 147339658756124) (lf 147339658756124)) (lf 3154468903) (lf 7583965263) (lf 139104127590573)) (node (node (lf 119309428007063) (lf 138550948364346) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 16711884953) (lf 1728691)) (node (lf 10805829787) (lf 1441185969377509408) (lf 69825364418639) (lf 3350935)) (node (lf 31339370061861) (lf 1044953874766020744) (lf 136904835899561) (lf 3277119))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 6107586579) (lf 8523735147)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 122610245001371) (lf 1153058409375531192)) (node (lf 270365) (lf 14161633475) (lf 6376005665) (lf 3326221)) (node (lf 8560118009301034123400) (lf 129207314800843) (lf 131407546245347) (lf 3162443))) (node (node (node (lf 1243008891927830546) (lf 1245208) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 131953275027624) (lf 1531270608053633044) (lf 1144046262788374702)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 8389369941) (lf 69826438225983)) (node (lf 12013838499) (lf 15369674949) (lf 15369789635) (lf 3490073)) (node (lf 129205167022243) (lf 14832738507) (lf 68727060930667) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 14027448523) (lf 132507057873069)) (node (node (lf 118208171532435) (lf 1917034) (lf 118208171532435) (lf 118208171532435)) (lf 104465954029718) (lf 972895731106496662) (lf 9445818464107210014928)) (node (lf 14832607389) (lf 17114325151) (lf 6376087631) (lf 141304291885296)) (node (lf 2751782947) (lf 14564253833) (lf 1062975421309026468) (lf 3244331))) (node (node (node (lf 13691617436) (lf 3391859) (lf 13691617436) (lf 13691617436)) (lf 7449468967) (lf 16174948559) (lf 9298240007368015970476)) (node (node (lf 7969714099905612644488) (lf 125358553464916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638576115739) (lf 12765570287955625000986) (lf 25233924152)) (node (lf 12819095707) (lf 5033730115) (lf 122610245099679) (lf 3514795)) (node (lf 101716168335525) (lf 58829979639883) (lf 16175145129) (lf 3408193))) (node (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 14295916691) (lf 69826438324271)) (node (node (lf 120407194837147) (lf 136354072559706) (lf 120407194837147) (lf 120407194837147)) (lf 846779546229620890) (lf 999920078253801626) (lf 208915598639164)) (node (lf 10805821592) (lf 46734412128323) (lf 1585318752055590944) (lf 3260687)) (node (lf 58827831894059) (lf 5436448843) (lf 130307900137643) (lf 3342667))) (node (node (node (lf 117108525670547) (lf 128653061865496) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 121510330671253) (lf 1974385)) (node (node (lf 2214830101) (lf 139654620758136) (lf 2214830101) (lf 2214830101)) (lf 138551150084252) (lf 68725718556749) (lf 1720444884026638398)) (node (lf 15235080355) (lf 5302181955) (lf 1053967672365564066) (lf 3490077)) (node (lf 1053944578930204834) (lf 15906513101) (lf 59930565189677) (lf 3490139)))) (node (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 13893198023) (lf 139104127639757)) (node (node (lf 1253401) (lf 2080894) (lf 1253401) (lf 1253401)) (lf 8120639529) (lf 136903762043093) (lf 9445818464106941382832)) (node (lf 2214846487) (lf 4228358177) (lf 8523604055) (lf 3187075)) (node (lf 11342766243) (lf 15638143173) (lf 196819964149830) (lf 3522863))) (node (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 5839167571) (lf 7584211051)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 11584834534455803985946) (lf 122610379350227) (lf 141303956185305)) (node (lf 14966841503) (lf 6644392003) (lf 140202699579551) (lf 3211529)) (node (lf 128105521160359) (lf 113813212455107) (lf 61030211084363) (lf 3547567))) (node (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (lf 7583703081) (lf 14698569923) (lf 140203907735787)) (node (node (lf 102815008776339) (lf 131956697071716) (lf 102815008776339) (lf 102815008776339)) (lf 4094124061) (lf 6241869909) (lf 141304224522429)) (node (lf 2885984291) (lf 1459221259950268482) (lf 827491) (lf 3195157)) (node (lf 102816082665643) (lf 5436448837) (lf 129207851638955) (lf 3375445))) (node (node (node (lf 116558702747794) (lf 102265856147496) (lf 116558702747794) (lf 116558702747794)) (lf 1466515) (lf 972894631594852500) (lf 1657386792662171728)) (node (lf 6241361941) (lf 8523341883) (lf 121510733455517) (lf 141304358756543)) (node (lf 1351717) (lf 13893165251) (lf 1603340847750594596) (lf 3178789)) (node (lf 3020251173) (lf 8707854109071898132676) (lf 62129722662989) (lf 3440993)))) (node (node (node (node (lf 11275534473) (lf 3375473) (lf 11275534473) (lf 11275534473)) (lf 3288719403) (lf 16040714439) (lf 132507057823917)) (node (node (lf 10330428900450345582600) (lf 125356808634426) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622825) (lf 136903762043033) (lf 679987)) (node (lf 4228112411) (lf 4094107681) (lf 52232909938767) (lf 3252619)) (node (lf 1384489) (lf 1044953874766020804) (lf 136905372803301) (lf 3309875))) (node (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 6107619411) (lf 7584211023)) (node (node (lf 32437673615379) (lf 128657222615126) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648939) (lf 121510733439131) (lf 140754200363224)) (node (lf 2214846489) (lf 15235326147) (lf 1144036915530023070) (lf 3195149)) (node (lf 128105521225897) (lf 129206375243971) (lf 13355938164705535475754) (lf 3211591))) (node (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 51132995625029) (lf 140203907735727)) (node (node (lf 837756402579759250) (lf 131957099724906) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107757) (lf 51133398294605) (lf 140754468700348)) (node (lf 3422904355) (lf 125907840311491) (lf 876643) (lf 3211543)) (node (lf 129205167038635) (lf 7315497029) (lf 1062978719843958954) (lf 3490133))) (node (node (node (lf 47830836387863) (lf 128654135607336) (lf 47830836387863) (lf 47830836387863)) (lf 12819308711) (lf 52232641470535) (lf 132507192107217)) (node (lf 10537361557) (lf 69823216705567) (lf 139103053717661) (lf 140754602934462)) (node (lf 125905424130211) (lf 14027382981) (lf 128108474425509) (lf 3211559)) (node (lf 7315267629) (lf 6376005711) (lf 68726792429645) (lf 3539297))))) (node (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (lf 11879686315) (lf 6375989319) (lf 132507057873125)) (node (node (lf 10671562903) (lf 1753174) (lf 10671562903) (lf 10671562903)) (lf 104465954128038) (lf 122609976533143) (lf 141303419347121)) (node (lf 14832378013) (lf 140200551866543) (lf 1135028616360984732) (lf 141304358969585)) (node (lf 125355869642914) (lf 15638077639) (lf 1062977070778040516) (lf 3457321))) (node (node (node (lf 1417373) (lf 3506545) (lf 1417373) (lf 1417373)) (lf 4228243499) (lf 7583965261) (lf 9298240007368016167116)) (node (node (lf 101715094446217) (lf 139650460008506) (lf 101715094446217) (lf 101715094446217)) (lf 34638710399027) (lf 1117012018962530456) (lf 15168323762)) (node (lf 12819112095) (lf 1441184869865881632) (lf 69825364418591) (lf 3416479)) (node (lf 10920724719606218145828) (lf 1044953874766004360) (lf 15638241449) (lf 3309887))) (node (node (node (lf 3422740499) (lf 3375485) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 14430150867) (lf 7449960527)) (node (node (lf 10404368998033204142098) (lf 125358956118106) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844221098) (lf 120410684874907) (lf 2072701)) (node (lf 270361) (lf 15235375299) (lf 6241787937) (lf 3162383)) (node (lf 8560118009301034107016) (lf 129207314768067) (lf 131407546245323) (lf 3195211))) (node (node (node (lf 1243039678521843730) (lf 116558433779736) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 131953275011240) (lf 1531274456545656852) (lf 1080995317913600174)) (node (node (lf 2214830107) (lf 138554572243056) (lf 2214830107) (lf 2214830107)) (lf 103916332482716) (lf 6241820701) (lf 210015244632158)) (node (lf 15235063971) (lf 125908377247941) (lf 15369789603) (lf 3162395)) (node (lf 837765199746654370) (lf 15906480331) (lf 62129722712109) (lf 3359067)))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 14027448519) (lf 139104127639781)) (node (node (lf 14429642899) (lf 1966192) (lf 14429642899) (lf 14429642899)) (lf 104465551376534) (lf 999917878962077846) (lf 9445818464107210014896)) (node (lf 8117414157133615939732) (lf 1144019321196232862) (lf 8523604059) (lf 141304291852528)) (node (lf 3154452519) (lf 15637995657) (lf 1062977070777794724) (lf 3309867))) (node (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (lf 7449600047) (lf 16174948557) (lf 9298226494919463764140)) (node (node (lf 7969822186296669536392) (lf 128657088397396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32439015923739) (lf 12765570287955624935450) (lf 25233924152)) (node (lf 14966579355) (lf 6644342851) (lf 140202699612367) (lf 3547567)) (node (lf 92919941079177) (lf 58829979607107) (lf 16712016041) (lf 3440961))) (node (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 14698602707) (lf 8523735119)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 855786745484361882) (lf 990912328639266970) (lf 1711436585126035516)) (node (lf 10805805208) (lf 55531042021443) (lf 193520355377184) (lf 3293455)) (node (lf 58827831861283) (lf 5167996997) (lf 131407411962059) (lf 3178833))) (node (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (lf 1378133375235407890) (lf 990910679573217476) (lf 62129856946225)) (node (node (lf 4093911069) (lf 139654889193596) (lf 4093911069) (lf 4093911069)) (lf 1564735) (lf 68725718556701) (lf 1720444884026638398)) (node (lf 12013887651) (lf 5839052867) (lf 1876069) (lf 3440927)) (node (lf 1053944579064422562) (lf 14832738501) (lf 68726792478797) (lf 3318163)))) (node (node (node (node (lf 17716936713) (lf 3342701) (lf 17716936713) (lf 17716936713)) (lf 15906349229) (lf 14966972619) (lf 139104127639725)) (node (node (lf 18143619768341) (lf 116560715481146) (lf 18143619768341) (lf 18143619768341)) (lf 8120639513) (lf 119311441764505) (lf 9445818463007429755056)) (node (lf 4228128799) (lf 4228325425) (lf 6376054815) (lf 3195139)) (node (lf 11745435815) (lf 14564237449) (lf 196819964149798) (lf 3178801))) (node (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 6107603027) (lf 69826572574827)) (node (node (lf 50029859676187) (lf 139652204838996) (lf 50029859676187) (lf 50029859676187)) (lf 11584834533905444192282) (lf 122610379350219) (lf 141303956185273)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 1144036915530088654) (lf 3227913)) (node (lf 101716705222821) (lf 120410416455883) (lf 59930565173323) (lf 3178821))) (node (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (lf 11216124826914795126824) (lf 14698569875) (lf 132507192090831)) (node (node (lf 120407194820755) (lf 136354743648356) (lf 120407194820755) (lf 120407194820755)) (lf 8389107771) (lf 6241869901) (lf 139104127525053)) (node (lf 3422855203) (lf 13758931139) (lf 7181475939) (lf 3227925)) (node (lf 129204361732267) (lf 6241787981) (lf 1071986469458690250) (lf 3391829))) (node (node (node (lf 116558702772373) (lf 116559507521576) (lf 116558702772373) (lf 116558702772373)) (lf 12550824099) (lf 990909030104334484) (lf 1657386792662171696)) (node (lf 6241624093) (lf 8523341871) (lf 139103053766861) (lf 140203773386943)) (node (lf 55528088969251) (lf 14430036163) (lf 1603336999258325028) (lf 3195173)) (node (lf 7315234859) (lf 1695823) (lf 62129722662957) (lf 3473761)))) (node (node (node (node (lf 368669) (lf 3408241) (lf 368669) (lf 368669)) (lf 3288719399) (lf 16040845519) (lf 139104396091597)) (node (node (lf 101715094462613) (lf 128655343566906) (lf 101715094462613) (lf 101715094462613)) (lf 16711622809) (lf 16711885013) (lf 203416228479026)) (node (lf 4228112407) (lf 1441185969646010416) (lf 69825364451415) (lf 3260675)) (node (lf 26940786663461) (lf 972891882010476680) (lf 16175145189) (lf 3391803))) (node (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 5839151171) (lf 7584210991)) (node (node (lf 50029859659795) (lf 131955757547606) (lf 50029859659795) (lf 50029859659795)) (lf 103916399648923) (lf 121510733373595) (lf 140754200363192)) (node (lf 270367) (lf 13624729795) (lf 1144036915261587614) (lf 3244301)) (node (lf 6789194545579406164104) (lf 129207314784459) (lf 13355938164705535279146) (lf 3227975))) (node (node (node (lf 46730922074131) (lf 3506559) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 46734814781461) (lf 140203773485263)) (node (node (lf 981871590655615122) (lf 136355146301546) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107741) (lf 68725718605909) (lf 139104060407996)) (node (lf 6644129827) (lf 125908377182403) (lf 811075) (lf 3277079)) (node (lf 102816082649251) (lf 7315628109) (lf 1071985919098699946) (lf 3359063))) (node (node (node (lf 47830836371475) (lf 136350717116456) (lf 47830836371475) (lf 47830836371475)) (lf 12819308695) (lf 1540282755446358086) (lf 132507192107185)) (node (lf 12684861595) (lf 11732696719070832476190) (lf 1135028616763703500) (lf 1153061708313116862)) (node (lf 125905692565667) (lf 14564253893) (lf 130307766132933) (lf 3227943)) (node (lf 4094009381) (lf 7449747535) (lf 68726792429613) (lf 3375461))))) (node (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (lf 11611234469) (lf 7449731143) (lf 139104396091627)) (node (node (lf 14429659287) (lf 1785946) (lf 14429659287) (lf 14429659287)) (lf 104465954128022) (lf 999917878962176198) (lf 141303419314385)) (node (lf 12684861589) (lf 140200551866527) (lf 1826911) (lf 141304224751857)) (node (lf 125355869667493) (lf 14027382921) (lf 1062977070778040484) (lf 3162411))) (node (node (node (lf 1679517) (lf 3539313) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 1513271052884099148) (lf 9298240007368016167084)) (node (node (lf 119309428007061) (lf 117661971955796) (lf 119309428007061) (lf 119309428007061)) (lf 33539064487979) (lf 1794139) (lf 2039929)) (node (lf 14966595743) (lf 1597507) (lf 122610245099727) (lf 3449251)) (node (lf 10920724719606218145800) (lf 1663051) (lf 16712081641) (lf 3350935))) (node (node (node (lf 3422773267) (lf 3391869) (lf 3422773267) (lf 3422773267)) (lf 26941189365801) (lf 14698586323) (lf 7449960495)) (node (node (lf 87421711769747) (lf 128657491050586) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844221082) (lf 999920078253867210) (lf 208915598770268)) (node (lf 88521357631641) (lf 8338874188302428700867) (lf 193520355475536) (lf 3211535)) (node (lf 1400875) (lf 981897982156300482) (lf 130307900334283) (lf 3244363))) (node (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 121510599237829) (lf 1144046262788145326)) (node (node (lf 1946378261) (lf 139654083887216) (lf 1946378261) (lf 1946378261)) (lf 138551150198956) (lf 8389369933) (lf 210015244632126)) (node (lf 11476983971) (lf 1026937276964839618) (lf 15772442819) (lf 3195163)) (node (lf 1053937981860438178) (lf 14027432133) (lf 68726792478821) (lf 3391835)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 14966989007) (lf 130307900350669)) (node (node (lf 14429708439) (lf 2031736) (lf 14429708439) (lf 14429708439)) (lf 1515577) (lf 999917328870719638) (lf 8892402629997261095088)) (node (lf 1302559) (lf 4228358201) (lf 6376087583) (lf 141304157634800)) (node (lf 3154436131) (lf 14564335813) (lf 7449894983) (lf 3457325))) (node (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (lf 91277957943850287122169894) (lf 131955422773452) (lf 9298240007367613317292)) (node (node (lf 7969822190145161576584) (lf 131955623329876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455804051498) (lf 12765561280206010400794) (lf 25233924152)) (node (lf 12819095703) (lf 5033746499) (lf 140202699612319) (lf 3383707)) (node (lf 128104447402149) (lf 12175256455500821782594) (lf 1117024664621449384) (lf 3506497))) (node (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 14430134467) (lf 8523735087)) (node (node (lf 120407060603027) (lf 139652607492186) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 999919527894007962) (lf 141304224653533)) (node (lf 1335331) (lf 55531042086981) (lf 193520221159456) (lf 3326223)) (node (lf 10994520702001000833058) (lf 6241755211) (lf 131407411962027) (lf 3211601))) (node (node (node (lf 85772108734610) (lf 138548666662936) (lf 85772108734610) (lf 85772108734610)) (lf 1532083) (lf 8117540287063797563540) (lf 62129856716849)) (node (lf 6241394717) (lf 4228341807) (lf 121510733455565) (lf 141304358887647)) (node (lf 15235113123) (lf 5839118407) (lf 59930162520133) (lf 3490079)) (node (lf 1417261) (lf 15906480325) (lf 68726792478765) (lf 3375457)))) (node (node (node (node (lf 17717067785) (lf 3211631) (lf 17717067785) (lf 17717067785)) (lf 8707709976289488486564) (lf 16040714443) (lf 139104396091621)) (node (node (lf 13745439023113) (lf 117660227125306) (lf 13745439023113) (lf 13745439023113)) (lf 66524279021593) (lf 16711885015) (lf 811091)) (node (lf 6375612447) (lf 4228325409) (lf 8523604047) (lf 3219847)) (node (lf 11745419427) (lf 15637979273) (lf 196819158614054) (lf 3309873))) (node (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 5704933443) (lf 62129856929839)) (node (node (lf 32437539397651) (lf 119861129461846) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559979) (lf 122610379350171) (lf 141303956054201)) (node (lf 1318945) (lf 13624713411) (lf 1004422578034032798) (lf 3326217)) (node (lf 97318121808009) (lf 129206509478091) (lf 61030076801099) (lf 3195205))) (node (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 97318524526761) (lf 8043744303020015894674) (lf 132507192090799)) (node (node (lf 120409073901723) (lf 138553766936676) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860077) (lf 8389369947) (lf 140754468831452)) (node (lf 2886000675) (lf 14295802051) (lf 6778806339) (lf 3277077)) (node (lf 102815948431523) (lf 7315529805) (lf 1071986469458690218) (lf 3424597))) (node (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 990910679573102740) (lf 1657386792661942320)) (node (lf 85837127663781805736280084) (lf 8523341855) (lf 139103053766813) (lf 140754603065566)) (node (lf 55528357437477) (lf 14430101703) (lf 130307766132963) (lf 3309861)) (node (lf 3288703013) (lf 5436465227) (lf 68727060930637) (lf 3490145)))) (node (node (node (node (lf 630813) (lf 3441009) (lf 630813) (lf 630813)) (lf 4228259887) (lf 8781650092566125297862) (lf 139104396091565)) (node (node (lf 119307280507029) (lf 131953878499386) (lf 119307280507029) (lf 119307280507029)) (lf 136901614182553) (lf 14564368537) (lf 1859795)) (node (lf 6375858207) (lf 1441185969646010400) (lf 52232909938719) (lf 3293443)) (node (lf 31338833174565) (lf 1044949476048404616) (lf 132506789388457) (lf 3277117))) (node (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 5839151123) (lf 69826572574799)) (node (node (lf 50031738740763) (lf 136353804124246) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 122610245066955) (lf 140754200232120)) (node (lf 2214830105) (lf 14161600707) (lf 6376104017) (lf 3260685)) (node (lf 8560081976655523119240) (lf 120410416439491) (lf 13355929156955920744490) (lf 3293511))) (node (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (lf 97318457409704) (lf 1531274456545771588) (lf 140203773485231)) (node (node (lf 981886983818403986) (lf 138554169589866) (lf 981886983818403986) (lf 981886983818403986)) (lf 11658900734477227884572) (lf 51133398294557) (lf 1153060608667254972)) (node (lf 11208532131) (lf 14295867589) (lf 811043) (lf 3326231)) (node (lf 129204361715875) (lf 14027432139) (lf 1941613) (lf 3408215))) (node (node (node (lf 1252017190694215698) (lf 138549740404776) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12819259543) (lf 1540282755446358038) (lf 141303419363561)) (node (lf 14832345243) (lf 12819325103) (lf 995415378645057692) (lf 140203706269886)) (node (lf 125905692598437) (lf 15637995717) (lf 130307766132901) (lf 3309863)) (node (lf 7315234853) (lf 5302214727) (lf 110016382146554406048989228) (lf 3391845))))) (node (node (node (node (node (lf 141841429446674) (lf 3408231) (lf 141841429446674) (lf 141841429446674)) (lf 12684992683) (lf 7449862223) (lf 132507057873101)) (node (node (lf 10671546515) (lf 1867876) (lf 10671546515) (lf 10671546515)) (lf 101167016493206) (lf 999917878962176150) (lf 141303419314353)) (node (lf 14832345237) (lf 17114325167) (lf 6376087639) (lf 141304291885304)) (node (lf 1368103) (lf 15638143175) (lf 1044961022799544484) (lf 3195179))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 14027448525) (lf 8855504637150434525356)) (node (node (lf 6789122479188201341064) (lf 119860995244116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3080313)) (node (lf 10671579287) (lf 4765294659) (lf 140202699612375) (lf 3482023)) (node (lf 10920724719606218129416) (lf 58829979623499) (lf 136905372803241) (lf 3375425))) (node (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 14295916739) (lf 69826438324303)) (node (node (lf 102815008792731) (lf 131956025983066) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 999920078253867162) (lf 208915598770236)) (node (lf 10805821596) (lf 1613893) (lf 193520355475488) (lf 3244303)) (node (lf 58827831877675) (lf 1053955576194228418) (lf 130307900334251) (lf 3260747))) (node (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 119311307415701) (lf 1144045712696787118)) (node (node (lf 6241361947) (lf 138555109113976) (lf 6241361947) (lf 6241361947)) (lf 138551150198940) (lf 8389369885) (lf 210015244501054)) (node (lf 12013854883) (lf 1630279) (lf 15772442787) (lf 3277083)) (node (lf 1053944579064430763) (lf 14832771277) (lf 59930565189709) (lf 3440987)))) (node (node (node (node (lf 13020446866) (lf 3391851) (lf 13020446866) (lf 13020446866)) (lf 12684992677) (lf 16040730831) (lf 130307900350637)) (node (node (lf 963857191877664914) (lf 2064508) (lf 963857191877664914) (lf 963857191877664914)) (lf 3825541145) (lf 14564384981) (lf 9445818464107209818288)) (node (lf 2214846491) (lf 4228358193) (lf 6376054863) (lf 3162371)) (node (lf 1324083581899038754) (lf 15638077637) (lf 7449665575) (lf 3457327))) (node (node (node (lf 148439304618014) (lf 3252619) (lf 148439304618014) (lf 148439304618014)) (lf 11879702695) (lf 1728595) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 136353669906516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455804051482) (lf 12765570287405265141786) (lf 25233924152)) (node (lf 14966579351) (lf 5570617411) (lf 140202699579599) (lf 3178761)) (node (lf 101716705222823) (lf 12175328513094859710530) (lf 1925227) (lf 3522881))) (node (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 14430134419) (lf 110621361578709332567638062)) (node (node (lf 120409073885339) (lf 128658162139236) (lf 120409073885339) (lf 120409073885339)) (lf 4094124077) (lf 1810525) (lf 141304224653501)) (node (lf 2617548835) (lf 1459212463857246274) (lf 1859683) (lf 3178773)) (node (lf 96218878664867) (lf 7315497035) (lf 131407411765419) (lf 3342673))) (node (node (node (lf 116558434312338) (lf 1376296) (lf 116558434312338) (lf 116558434312338)) (lf 1466531) (lf 990910679573217428) (lf 62129722499121)) (node (lf 4093878293) (lf 4228341791) (lf 139103053766869) (lf 141304358887615)) (node (lf 8338730055520019054755) (lf 1468220762757849154) (lf 1603340847750594628) (lf 3522847)) (node (lf 3288703019) (lf 15906611405) (lf 68727060930661) (lf 3408225)))) (node (node (node (node (lf 11342651529) (lf 3285391) (lf 11342651529) (lf 11342651529)) (lf 1433647) (lf 14966972615) (lf 132507057823949)) (node (node (lf 10330428900450345598984) (lf 119859250413626) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416524441) (lf 14564384921) (lf 811059)) (node (lf 2080595991) (lf 4228259873) (lf 8523603999) (lf 3227907)) (node (lf 95668787273890) (lf 14564335753) (lf 196819963920422) (lf 3195187))) (node (node (node (lf 13825851550) (lf 3449251) (lf 13825851550) (lf 13825851550)) (lf 12819226795) (lf 5704933395) (lf 8523751535)) (node (node (lf 50031738724379) (lf 125358687682646) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 121510733439179) (lf 136904835801273)) (node (lf 2214846493) (lf 14161584323) (lf 1144036915530088606) (lf 3178765)) (node (lf 128105521160357) (lf 120410282221763) (lf 13355938164705535475786) (lf 3342661))) (node (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 1744981) (lf 140203907735759)) (node (node (lf 120409073868947) (lf 139653278580836) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860061) (lf 6241869853) (lf 140754468831420)) (node (lf 3422871587) (lf 15369543875) (lf 6778806307) (lf 3326229)) (node (lf 129204227498147) (lf 6241755205) (lf 1071986469458493610) (lf 3473749))) (node (node (node (lf 47830433718291) (lf 125355600674856) (lf 47830433718291) (lf 47830433718291)) (lf 12416606359) (lf 1761367) (lf 1657386792527724592)) (node (lf 10805813403) (lf 69823216705583) (lf 139103053717709) (lf 140754603065534)) (node (lf 1315075283132653602) (lf 117661570228418) (lf 128108474425541) (lf 3162407)) (node (lf 4094042157) (lf 5436465223) (lf 68727060930605) (lf 3514795)))) (node (node (node (node (lf 630829) (lf 3457393) (lf 630829) (lf 630829)) (lf 7449485359) (lf 1712209) (lf 139104127590605)) (node (node (lf 101715094462601) (lf 136351925076026) (lf 101715094462601) (lf 101715094462601)) (lf 136351858360472) (lf 136903762026649) (lf 1859763)) (node (lf 86441664369572614550798358) (lf 1441185969645944864) (lf 69825364451359) (lf 3326211)) (node (lf 22542605918217) (lf 1044953874094915720) (lf 16712016101) (lf 3309885))) (node (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 6107586627) (lf 69826572574767)) (node (node (lf 50031738707987) (lf 138552827412566) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276699) (lf 122610245066907) (lf 136904768684216)) (node (lf 2214830105) (lf 15235342531) (lf 6376103969) (lf 3293453)) (node (lf 8560118005452542083208) (lf 129206509461699) (lf 13355938164155175485482) (lf 3342663))) (node (node (node (lf 46731190542357) (lf 92369177608216) (lf 46731190542357) (lf 46731190542357)) (lf 131953275027628) (lf 1531274456545771540) (lf 1144046262788374734)) (node (node (lf 981886983952621714) (lf 139653681234026) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021037) (lf 6241820749) (lf 2089087)) (node (lf 11476967587) (lf 15369609413) (lf 15772459235) (lf 3424537)) (node (lf 129205167055019) (lf 13758980293) (lf 62129722712165) (lf 3424599))) (node (node (node (lf 10268893331) (lf 1523770) (lf 10268893331) (lf 10268893331)) (lf 12013854871) (lf 122610110881943) (lf 141303419347177)) (node (lf 10805813397) (lf 12819325087) (lf 1135028616763703452) (lf 141304359002361)) (node (lf 94569275629730) (lf 13356277897) (lf 128108474179749) (lf 3326247)) (node (lf 7315365933) (lf 6375989323) (lf 110016824881924623630434348) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p2306288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11524bbca9506351d1e3a3802e901725dc35347e188f61f84410880b0b212b1630a8a529587050c2a64835906a20dc3f8850b14f12b062a389c3157f0c5435747db8fb6214c3f68a78957b27042a34abb8c822a4241ac8350d4d2ae62a687f58fee1fd255bc5e10d892ad632886fc928b25142dc499393261b2a559c5ef0add2ac621786a291f31aa42f788f8955f2564421485190a22ab64298818955727cc3644aa98d8a2a9e4f986e2954b1c1c3474aa391f21aa2550c63715212a7e35f86bd0b4a1c2254ec5470d9226443f74a9b853602b23fec7fd12ad2a6631885590b21252e2b3894a952f09b41614a95859a177436b498b810a262a188c3110a8d2a4e54286a29523241c37149898b4a2622392c8090e4a215c3714a8f8cca174a546c5dd0add2a2e24a86be9513215c543c8371011287650e86ac904f0214056472d8e5a209c34d4a858012002c2b44a83852626f60a186ab0a8e26f441a4a8185d61b9a53fc2cd0d9129f612881a494f71fbc53cc1430a8d29de054827b015d29d6128867294e710c422e4a718a0e1512537c1630d4529b631986e294d70d9c1ce4a6985320a1a533c51114b52996218845e94c7281c2b84a618d5e24bc2b848f5886223d252fc6ab14bb20c4396885114b719043714a598aa615c252bc3c709992956178898694a71c0436b4a5185e2293e0a1831c949b1c0436a4a4b85261ab2524c5690d451ebe42e831d0e571cac3d74a478c821642522c633148714443714a4191ee28ca51fc19b0ce523de47b87fe947b19042c94a3b8a0a131251cc4e10d8928de26786da946b154c2f3834d0add28ce2f286c694631bfc36a4a2f8aa628b62ef856e8e272104389492382860c8a38ac7150696248a515c1411227244c017477b83f607d41914719805e1d1c38c877b031d28a62df85b9079e0eb2513c1430a9528960c385928e6f1cdc0104a238e461b22510c9930d5523e647c88348e230d1c1ce470f8e221c3a50fc5e50d89287641d872908bd286e2b788f90ffd286636287238e4621124cdc44b1335285e0e381cb0952129c05b80bf142b0eac1d3890a8f8320fc3e042e7866a0f7c1b242e585ce008c1724a13888a131a508c6d90dae13e430d4a0f87d20f942c14a0d92760f12505c3eb06c9282622584cd098a123402784f501b10e0624383810919247e27a891e9317124c4c54a07925e1a9a502c191050d280e35082848fa711843e987238e46280641986a693ff26c435349fd8a0e151a4fdc97f106527e6107802886ff02ac238837f091127de39687db08f527d636289f392f2210a4f8c4990d7d27be14d89ed89421af23efc8370fbd27ae42987da93d3128435f49e78e5a21444e149e592b21fea3d0c749102e1e822cbc1870b2d1d362af86a287f70fe41fd4721805e1c843a649e38d3e17524f0c0d70999277e28286e693bb035c16549db8c2e00a23c0c8370f0127664bc87fa93af192c37149d5826208ec18549b786c2160a30dc61b136d274e13682c493a323dc3ea49cf8c6e27362a88590939715442ca49c98b561aea4e3c5510c6e164a4e2c26d06020b124e1c5110dcd241e4838850938325e43f649bf847600da4dec7250fe12486490885087f70fec37149bb8fb21b8a4dcc8470ff926de30e80288ec31fdc3b049b592be1b924d9c35d08d526c639288348ec720fc3b149af906a20dc3d549ad8f5626ae39288350d5126a618e84cf059a1b623b2c8410ec9269e2f78956934b18dc37149a38d5625ee4bd86e6934311ec20286e2933f214439688190ce5267641c892d0b251e0e16986c88e4f1c9c3c1499b8a4a26661e084cc932f188401449958d5a1b244c9c8331323211c422498f89aa1c8c42286c8931b124435f498b888612224c4c4950d71261e28586e6930b1cb442886e493070f0c26649818fa61c8c41986aa8fb325ec35547298e521f624bfc8470fa525f632586e492f720c44bcc85310a125de2c88959106125d641a8837103925ce293848c92e31354364496f8aa215ca4b6c82f0ef525ae39688310d5925a63c1872710721ab24b3c60b0dad259624d86b892c70db423d84070b2125863ef895f906e215a3ddc82f0f7525762ac869a8a3310e428c836d08f5256e221848f09112566429880492af15442b84955821214041f083ef0bb124ee1f0893a92a7110c248848692a308640e6494f8b0e16141f686190051253620c8942929707842ed49498aa6177c2dc49478aa617942db494590862036429880c928708fc01b49418e061bd249fc5530b7d24f60c3816e92770f8c36a49398d420aec263493783a20b1a49ac5630d4524ce32b89318e021bd2497c7fd108e20ca496c821101524ae18285310df924a608482c4924f0b1409884c6924b035c26348018e4e2002491c713000d248639687d0923f13cc014491d85c2240a48dc5d50bb6084c1f1802892331bfc37c491782e205ba48ac3bb0051244e3a2891180421c5439c490f8c62164a387c70f000d24362b283c30bb1242e00380210e1e20fc39b4905920a1d0a484c6ff0ded241e39688310d4d241641f87ca9207184c308802892030f0429584c491ff0dc41de834491fb001c017871310821d1247dc745005d23e636288f78e4a212247ac69b0d52209c429883091e70ce419a85d291e30a5c05648ef810a1222476c0f90051) (q (ReplayFast.packedGroup 6 0xd341a580b70e1e2f1c3a7847b0fb60182122c4d108621f743f7847b08fa15142a383f702222f4c3e887d70e521dbc25484a7016e02fc19683c90d36099c15382ab0e261c5c47d87c50e760ebc122817517952f4e22f809310c212843f586bc97a30a6c35e4bcf8f1e134422f84a708ba151c074803b065a0f2c5e3886e979b1dbc4068a170b712ed65da80c0979717a41004bc985361aea5e3c9b907fa15443c882670e2e1f1439d83af178b17a43d24bc384de065a5e0c4df177f0d3422e4bbd875e1c5c3e24bbb910a141c4414bb9975e1aa25dbc8a70a0e22925dac76511f52ece2688833107625fc3c787910fea117c25484a70aaa155c2a2803d07ea23f25d8c43908f92ebe148886e975b1aac4188bab92f22e3a466c8cd0a16144445a48cd9182141c4664ba983a6175a5d3c471066612225d2c4d511912e8e2978531006d105e206841707412e86007833f09112e7e169831a9237078448d4b9d884610844894b9b871a0e443464b99847208f40b74b9783c22dac2ea4b9596d6174a5c9c0350826176c3e181e29723105c1bb4a3d8ab228f25c7c2f10dcd2e1e5c38b8d91be179446b4b8b8c6216da5c4c12b01b12e1e46f8b8311ad2e162a885e50add2e0e2a9856e906f20dc46c85e511a12e0620d8539162300c433248538836199429bc0310a7514ce29b80330a65211e33e867f0ba5210622385650d4520fe097808e906f17842f788ce905720ac362482f88e2041c23547e989da1fa2416c08b050920ae26a888490431b142f78886902f1a8c237846b00960d6c3fbc26f001d1ec60af87b08fd70a6c43047e9896613c43e1802886ff127435f8443010a27541bf47e587860d123f1c49b0f8f167c35f47c38ba608242ed47bd82860a3c19147b1840a05fa3d2c17512ad00863d28020800f1e94003475d8f4a1d723bfc7a50efd1cd63d287348eaf1e943ab402f8fd600ba38ec7eb0e391e6e3f587bc8e7b205c39e471f902e1c7a38dc8170e351e6640b87c68e2f20bc38b4753905e1d4a399c82f0e6509ae420826a8f2f21043e1478790821e1a3b9c8410ee51d4642087508f0b20fc3c24777907e1dda3b5c8370ed51e464238b108f1f211c3f2478d908e1e6a3b7c8530fc51d2e3d8874a823f1ec408f47498fee1d2207ac7f701e91db63fb87e8845b208411642019042080234dc82d0d351dae415869a84d71e5c13547698f3209aa116c78f04591d2e3c8822c84031e34100411f8ede047a3a4c76d023d1d063b5811e81eb1da407a402f8e9600ba39ec749005d00863a080208e771cec010471f8e7a0082003c71f000d1c7638e80068e371c6c00347178e2e001a4f2c55113c92a4e0298a9294af114c52b4b4b853a2d2a5bfc59f15152d3e1028b4e92a307bc4a84af587be2bd25bec5a10d7d2dee084850316f3009c1744b77878213125bac3c10bb1257642886e49053211c414895c96e70f042e94691883610343484b7187821072408c8211021211642286aa96df005c057480f908e203a422c84510652db609582c496d7181c304802896d3240c36b4b6783b20b0a3a1c743005d2d9610481e496c7145c373473f80421fac39f4b618a362d7e21c847a96bb1a542b74b5b8bc21b1a5acc4d5114d2d5e2a888a88f431e8401747138e26001a5aac3670dc6141424649e393c60b0a3dac7cd10821ed25a9c5df11552d4602480f900e12d3e0af818282cf059c0b282c2969b150c33b4b4b802e12840564b4989aa1b125a3c9f30d8d211642388450d8d2d162888a908d8316ac24a86c09687142c52d4b41884a2416482802e967f07841614b3d86ae160a59dc5270df92ce622586a2966f168435d4aad8bde2cb2402caad10092cd62d58a8a966716ac35f4b318ab222aa597c439114d2cb633986c71657264440d4b2986be160a48dc2cb058603ec48d49db8c161752312c61913b5188e31180270c492a4e02a8a92955f2abc2c94b27804a008c3134b25888a13bc36c8a13164713141098b2181f62c7e49d802895bf133c27785470a0e22124dac8490fe2139c56f86c8901326d44044b1d85fe253258dc23903c92c6627c84f7005120d62688834962f143c2a583f708f5280e012802705c5275614d8085140602b41c589d50d79280e07f8147024a048c501848693ab122424586a1050a0a1c37889d4962b04c41854b1385a6226a588c8290d352c3e0bc8584961b1c0c4c44b0b8cb20c0c37b45a78b4e0a6435d4b098cb22c1e18386f6960b16642c54b038daa1a4c0848b01841a0b8a57fc443092211ba57ec3010ded2bee096848c95f314c418486f895ef131c2648341078d1d0e41f874295eb0cd41e349e58b2227942b74af3820a186a578c70d0de92bbe017807d0e92205c3ad47fd908e1ff2576c09314c92bae37f86f495d31c0c35c4ae784a219da572c4b70d452b8e36289d193a211723eac8370fa91ffe41b87fe8ebf20dc3af4ae18ba2133256fc0eb0a8d295e005804f14ad2b762e882ca95b719b41904ad984e2036256bc26d0d4525ae4b5880492bf1a6c371895f10552b563738857106e20244e74a2194421e0a569c5790d452b461a389fa959f09f43514acd84a219d2565c675103f208440f49fb8d4e27ec22e4ac98b3626da563c50b15212a5622184848e8b0bc43724739805e1d14420824f0e72008222ac009001a) (ReplayFast.packedGroup 6 0x15bc3b58737069626224c2c985185d25de3ef843108f61f543ff82a112ee222c4c2817302ea296436b86d5059a133c18e831b0a8a29cc09d8141048e0fdc1a6891294b31ffc2ee86050c3622240708553146a16dc39b856f0ed60ca44c4c2690e1d25de128897714e926164c286d50bba181452c4985899e13d42a2861b083e1b5c2d28b028f4f1414288888308960aac27a8bd110c2050c60a87a71312261260ac321063a0944166888b0c361b5a4c4c989185d2ff602f80988da70a84369828f18462182369c68b059a1b4c373885b10ba1fd4395831b04a2222c30a859916061b5420f8bfc8da71a2c16685050a22220c22582ab123e1b4c1068c2310c2050c18e87a712f21b943178c15185f18dc445468b8db21b5c310891e88b7223c43782f10d161a9c4198839106220f44bf872712f21cac37286e71386101c28285171106112c5d7845b02e605d432687149827050c43047158e8623ec6078435143a11741a6834b0e6e0174389445b92fe26e410f88fb183221840a1831d05a20b3c60e805b08b61c52345c86f110e2ebc3558831107a25e439586e50dce270c317850518261b5c36a82cd123e0c6c10682510d16222a1a4c74311f6303c1a4843514390d2602f805b0e6e0d2438947158aaa1cb42b982670e2915562ab85550e25296652c8888985b14445de4435886a10dc3894c2b8abe1612614c16503c5309e2828c25889612645fc4ad1899e2b42611c4a117cd308621888c0983f241c373421f843e08a40d14c1d8e8623ec39b8c0f069a118a1a4c43506921172345c59b0d15306e2258c19810a125c2434c1787f61512609cc130c16188430a891f0556112c45d86331171304e45b844b055613d430d8c12982b16643454c139206234431988ce9823154c45c4c09830e28f25f9c49507452f8e2b381d70ba92ef6218847c9767138c5f94b2588621daa591c55f0c1e16222dac5f1084619c21d3cbaf13550aae36c86d51646131a154c41315e9093627786d90daa084c2228b2504020414014893b099601245c44201888a13bc24d846e8127024c448888110de223c4428201111a093444386a71102221426884330a1620cc418878f12f212a425386e70dc60aa43178791074e16d4444424d89a210cc28586a7106620c43c7897909521b9c05e82f705522eca100c881110a13442858201110e093442d87f50a8e167c60486ba849b22142858a5b17c61b8a100c50b177a2e3c134826709a210cc42b885510b2216c3ea878f0fea117425484a70a8a0d2c1a682ab016e0a9c1fa870f0f961cdc21281750be609341004bbd8a162e3c268843310ae215442d87d50ed61e3c3fa845d0aaa155c2a984a9094e15141a680bf07ea2ef2607c4e309be244222dc69508b615ca606c3f5075d302e24a8be6980f10d421b870e97a312645e84c058c821b92049c093112221bc44788850a160bc4373885d0e56301424886bd180e30260a187ea980f124435e828d06420c7412882cd1422222a602c9a31119300e220871693470bc414889a2975b142c5d645ff8bfe00844094c0189221ae25ffc63114e92ff6267854497f7110c2498bf9810a121a5fbc43f0f212fd60c5818911f92fce0a0854697e3107c3474bef8b0e160c108817e97db094418d4beb810a0a125f4c2510f792f9e2cf86b893cf182c4f38bd796321b524f3c6210abe1b5c10782070b1217542ec835b082a2832112c7c10e6d024e11289e7111e22440498bd693ef27dc4184be58fea15125ebc88d110a2f5c5638be3911218bc1d3c55f0c16174c36a86d712762f7a049c891110615ac466859f17c222244408885086213445c7885710aa216c3ea87df0f1e1fd422f845d08f611f425384a90a8e00ec19383a7016e024c3abc35100c21d5c3db4be18abe182c36a86d70b060fac5efc10909f92f764b086e293cf08945ec89e697b71cac42e4bd98b3e25924afc5590c82257a4f3c891111a220c5d789e697af19045634bd5888e0d6c1a24bd38f222802112c225110d2b7e2ac88ce848b190446742258542091456f888f11062334448886f111a221421c82250d4e2b1c41988310f1e1e444f5897904ce09a423d847d0dce101408d82f705521d1c257832d0e2d2f2e34f828493cf1aa417889e710612b7e4668883110a2b7c44782eb0872224443789c3044a215c42a885910b621743ef876b0f1e1fd4395847b04ce09a41b587170f8a2f4c253854509520ff41e480b70e762f2c1d74bd386d61c5c40f84d709a61cec5e58b4d11112f2e0ba82cf0496071c5e54b4d899e1b6436a82cd0bba18144458251169a0c7a5e7c49f17a12b7e21c889110de223c11282f11386215c42d885d0fbe1dac3fa872b08fa099403a8285051a1fac03c81430a962c5c18e8321059e091c3a1854707a603cc39b422588721a5c2aa85570aa6222417889c310ae215442c885b0fbe1e343c7881f0fea11ec11284cf15be2c642538545095205040f683c9178f02fc48542258db21b5416685dd0c0a0abc156888b017a02fc53a8717080a08943a347598eb201f2122c87f177609123edc8b70a0e230a122c245110e22044418431111a22143538833106220ec4bf89eb0fea11ec5e7847c848b091444347d786a2001c3db42459102220c442843109a221bc2a8824512fe1e3c3c8845f08ba12a4253826704d2))) (q (q (ReplayFast.packedGroup 6 0x244463c48058c6e17bc113821d138e20143394c79880631de08e88fa98eb168c639c017073d243e2ac890e98e30d7462f4c6f886612a2636c04700d90e9e1d38848947f28fc4254c2790861dbc25349f78d5210c44fb469b8e521a6a60cc21305c52bb65178ad593b229b251fc81f0ce127b617b89978c7e1b924b7c61f132d068631986e4818700843e740b58b1a1e42049c89110de02d4061809312de141428585170a2a1444442888305e2068437286410c9a222447d89ed109e1cac16a8c2710c127b6225878313da133c27284e1098a131c4888881077607b44768afe92df0bc4169886f0dce215c42a885d0ffe2a1c4c8872b0f061b1c26784e109aa17744408885088a0b54430849f08d60d1c51f87eb0d7e16644b7888694a3164434a847a947f21842678445093e11bc035806708d618bc320888911e6003c2b385d50ba6075c48a42d5851e0b520d0c85513221e0c26a888509c2220422284e5099e0b4c36389ed10ba1cac42b8a870ffe0bc4622849b110e11ac2fd8347122206844b7c55112de164c0cd819d06350686178864b0c9a25bc47d813b063a068418f4093816a1b0c38480928beb13942fa86c493db139c16b86c88e9309bc4f647318fbe1f545768bbc86ff271c2f78a3f12ad030e05a86c30e0e024a05ac89110de024c44780c30e0a222c17880b50a0a142c28888851106112c1288495090a0d9c31b86e510ae2174543872b139e20d444380b990c21fac62d40b590de1cc414682f104a21b9c42e872b106a218442c881f10aa1e3442b8a870ffe216c62d88870c6e31a456a85510b6a271c53a8675033a062c2f9842112de0c9c05c8881016a04ec18f82d10e6e301c38782690ed502d6210818b173a2fd416880b504d20aba05cc2a108ae0dfc1a788830f661d0c387813b017201ec3a4473185e21b9c42e872b10de0944190813b06360b3c168883510b2207c42b87810c6e19d42118b9d12221cc4009818b034920d614781430641030e4468baf111a2244355883112f2030c43082f10dce270c282850b1106056e60d8884818722344478c1911021aac41e872b106225e441c892d10661e344bf889110de0bc441a814314a21b9c4be89c306420b441678517048e0d2447d87210002001413387650f7e030c1b782b302b605542ca4c6b8be619ca634c55d0312164a60cc88d112221bc4d185050a16144462a8885110613bc263848f18ba30644154c67898e20ac2394c6585da0bbc47e4c6388460f643384c6186c2317e221848f08d5317622284ef08dd316e25087c698b3167c2c24c578b4a1afa62ac443088a233221dc43b08f5314e2fa867098a302ac05680ff028d313e218847a989b1ee41b74a9b810a126454d4c4b8ede1fb2624c40b0859311e5c484ca988b126c3d34c4395fe20ac5094a5994b21312620c6030b0530fe2c487b10bb130f62a785929877114c61cc2710d45305626b8c14986f09bc61ac5670d4530ce1378934982b02dc25443cd89520f342574c018c82237252cc12b09950f4e2a583d30a8d27b60ca8282905703e4024806c8663182c36d42ad8c1616220f9c44b17f1024e049889103e6221426a8c01186107ce0498891066207cc156885d0e5622045e7886110562962156c09311220cc444081f3088a0ab45c784cf0a0a14444f68882855b0cc444082ad10c21e0c427872b171e144444184910d7a20ae14682d585e2293a156c331179e22020f9c1f310ae26c414ac6a7111907ce446809311220cc4440886f10560a543558833107626c44c887f503e61b9c37189b505f20bdc31782ad09ca305447d891105aa1b1c2ee85fb0bda17dc44388891116157c2ea87b10b36161260ac9d71121205e034810a855b1b9c17b82f90d921b142a2845b05aa0f5448941f390de0a5435588330f1a264425285170a2a14444418c15099e139427388170dca193447d876512220b5436381f3055a0ac413480c2902f111417b88fb12220b5436385fb0bda221c444855f091e205a60ac86f052a2882415c861066222045c785050a222fec441433189c23054442850b086630c442b885510b626443c787f510561b2425484a703fe0f3c16b82a700421dac3e483310b660ebc1fa8544986329544424c1590de30541478c3110c2223427082f1184e30066008854984f270c3738c27110530c65d78c15982a22341788c231086213c4bc872b13861b9c4418505184a2184527c2d3149d308e2708782982f05d42fd8956982b13845104c0193221e0a5d5cbab10852d662708b5897e3110c2384225844a0eba1e4c3c90a892d361b08470960705843514a5989361af24f6c491180211ac1be8a94935310942a549a1909a1fd42a3443d807610f423e49898abe16224c2c3610b1525de1b084728f4f0d842354041887a010423e46d38226151a290c5211341116e28a8c1681270a84049889110de223c22d8881088a13bc12682ab111a14144d1445b911e21bc22d888d05e21b4c44387a7051a0a3c4f688608f4f1e9c373885b10ba1fd4395897711062f4443081431352151a4bbc4310f4e1b9c42b87ff10b2207c42e872b10b61fd442a880f054225dc317898502e605d44c4888b04a218fc319831b06422224168813b169a2e742a2498993121b5c36a84cf123e15141068bf093131ffc2ee86050c3622240708553146a) (ReplayFast.packedGroup 6 0x198a6d1c39f07420f941b24cd3825a25324dec23d006d20b60cc8cd28cc30a444de43b18aca0ec232fc271105913fe32f80350cc113ee27d802509fd334e36f809287630ec46694ba7888e2e9a601c55318052e4e20d8b92948f15645234ba18d3a2e824cbc567132d0dfe194837e900b09b44024bd58ac22f52614c23518510ae60b582b89a23057c6884da1873e102c1d14d03809e340a6cfc4e11329367645888eb185a22fa6cdc17f0b11366641889791489365e13986a2945704ec5154d9588861a8a6c9c26d06020a0a6c8c00900d9363e2708aa29b1b0a6c62d41f783f607dc0d14d8b853a2cca3cec79d05b9362624e846e9b0f07842ea4973889625ca5aec97f13722d726c2c1910505360e2d28ae893930a644e44b5d96ba11726c0c2d90d8d35fe2ab814f0ae135f62ef86729af7154c2ef8a629af314544eb4d778c9a1b941138ce88ffb1a9c3fe88329a3b34743534d75801601b26b9ca890dd135c61a689fa9adf0f6c1ea854c9adb07dc1294d6b8a2e35a617a86e69acf142c3714d6588962b5a4aec5f30e6d20264048592838718cc4ae8a748307070c0e0815d0305358e30286d49ac3035c5094d5f8dce046c23e44eb85b613ac364473984921ce22fbc5f7049e19ca5e1c28517860a226aec43113f51ab614886ac9ab70164053456d8ada0d426acc1650595355e22886a29aab01e4291847c9aa717dc36381f70ce514864f589790a41249622989249aa30bcc32686e4880f0d1c2c143f987f2101c3384d4f878613126a6c2510645352e2ac85b8998b33142a54d49867e0dda6a3c1f9063506c614581b105093516353892f0ae5350e06b82c89a8317e436240c38186109250dc5ef143534fe2708ae38bc22b8a69ec4db0d8934ee0a18abc9a730ce41b24d3781ae132a4d4c02112221f3c47d8113135134d61d08c830745334e30683590ba610641a24c038bbe16da528ccd3050d265e0f085d8843b08744cb476792b227ac528473d80320e722aac443092211aa21fc3ef021200a2200c43f180504663c784a718de1b9c2008119007a0394115873d0e8e23ec3b387170aaa030413387909a67142c3538833106220ec56389fb0f1e25e43fa834d18de1b9c22d8545023208ac5a04bb585be1b5a073c4af094e04640738bb49a631b6436a82e10c3534be29f89ae8bfb008440985fc992311146488a128f330ebc3cc87669a5b014441f4d2b8846137c6864d298d420a0c143812d011d32261d18c89073d0136026806e9a4f04140364d258c622222691c6f9107e0a2a21dc3270875348608480fd058d347e28d86e29a3b20cc4dc8cc89a3711ac2398d19893a01b268bc3df07890ae610382b89a2b083412f4c9985263262689c0fb01b1344610281e298ef0fe463b4d0f8a460bd43744d0d8a22151210fc5511a16342410f8d0c9a13255c3d28d089a1b2fd447d81a303f2244210fc18b043e164a685c1751a1305cc4854d078a362692669ccd30509341638086f69a07049c0474d018a3629b267fc4390a0e11ea67ec07505151e863d082fa99f701e467d411f817a0bbc08f4cfb8a3a2ef2125c24b02ea068a67cc43309a227ea67bc08d051533d610b8196996b065c11e8cb499db10e46764cf3883e0e72678c2fd0df933be355883112f2290a676c51b08f933ae54389c699d315442c94ce785ea244a672c51b0dcd338e38086f899c310e4283847c99bf13845394cdd898a336e20d85d299b3196c29586fc8227044c08a86e699af08c412f4cd58dfa19f437c4cd38476065a668c23d032d333e4c887a8999b04bc0cb828a9997089c10d831a855b157c1564cc98aa215ba663c54d07f21092662c66f0645330e26d86c8998310cc26d845e997f0c0c1614cbd83ea0c6a65dc6510e192fc62498bf09973077c1654cb78806164265ac2350ba932ce0ef830305951bae32686ea935f1aac4d7831c8c8f191c3a14cb187ae1b12657c4ef195b11142394cab8a161b9c25482eb01620b123cec71f0f3932a62f2884496c70ca41d64a7f94fe0b12369c5130da526764ce86a885f30be45b140ed864203ac18d40e9994e0c7407680e914c9329e07980ef14c918f631e85150dc5329631b86e885730ae40f14ca385a61b1a650c7230d8d327e0ef85d48adb2644362897f0f2215b422e4c9d826204ac1634c9b826a029a64cc143063a1eac4d88a4a965b094431b8b2c992f0e7c62483a2992b21343fa8a7899271cb44214c918826132a647c125028d32362fd82d90d95322e307860d005118ae01280230c55322619e840b06ed23f61b5836d11f927e636b86d50b0a04244fc4c8785be0b8458c802907da1b52642c24d09de1b6436a82df05c20fb40144c8185960b0c1078c8099070ccc1bb4c8181f60ba263fc2c5040e0b2a4bac67112ea1aa263ec22102aa073263dc9b91035201e16d813d0645201618082c286ff0f2c1a7430f8bde154431b837f0dca20142c88807150e264440e86c7061e19ca402c63706fe1b9440286e30aa217bc63e881d10361ffc4c889570ade1b1436383d701e607ec63d4c7d8c6e0dfc37184030dca201408e85510bde19c439087bf18fa15bc400884b0a7a1b1263ec403064e14441b7437f8c6e15442f7885710aa21643ff8a871322207c4ab856f138e0dfc36286c703f6053c1eb80f30eeb1cfc3ba817698f7)) (q (ReplayFast.packedGroup 6 0x1b6c0c282b502de061c4488e991ae63a7639288ce9d332364468864115113a5e47188eb117e237446a85df0ade27645224ab18a0a2ac256fc55115bd373e29284cb056e141436d888f15630bac5588dcf11212ac674b88ac87673a641b08e990ac60c0413982eb068e0ecc2928413132e3a845588ea89a7f34fc47043b39d32158c18082eb068e0ecc74e837d071e3a8c1e08d97085e3aa675488e311d6239c45f88dd1b3336643534ea99d1e3aa469f86a7106620c44bf89791386337c4594d3f91b634fc4574ea9915a2384753c4e113f53a8e4cb84ff08393a762b18d649d330c0474c844519220adc751841109820e4424283c10db60bac1a38e9b911a223c41b8e9b0d4e20cc74e89b9170e14447484e9b91ca22ec2888e9a9d4b144445e4ea39d32324415b86db088a0c041a38997098a141474a82eb0a0a20dc74d888d0d4e3a764198831137225e44d28b869d37239446c88d10aa61b9c4ec856e9d330c04006834706ca0b9c0128027132e0e5474c844b1d3a141425f8e9b1d431c2c36a4e9b9d2a3a4c139803505d620dc2d68e9703220ba4164815f1d363a7e2a888869d3b0c04173800d132e13fc7464e99932e1314265852505820adc36d85051d2a16b42828e9305d63a5c74f81711d3a15446a28e989d3f0bac2828e931d2e00d40c8883704e605bc2a78e9b84be06ec1468e9b1d3b234c46b8311116d3a6e2b7880110721abc74cc30f11d13a5e47288d1117637443734e9591c623ac46e8aed11a93a4e45488b311562bb44564e91916e22ec51788b89d1f229445d8d3f11710ece74783b31c713a3e26482b70db53a36262844506ca0f941be841c9d170b840144b9580520eec5ca4e89825a049c165496b92d633a26a7c4511a9d3a1e0c586450b253a162228c9115ea132a741c4ef088a1a2c36a860b12de03ec0828c9109962bd42394e818ca6195401b4e7f94e6117421988b49cfb00c401986629cf709a43964aa7954e0c825e3c0b7178d2fb61488bec9cf301fc14f4e7781060a7a73ac12b04da0b2c5b6820703c939ce3b180c09ce30b2c11a828a9a0b19646824de7891e379a737c193051539b618480369cd711c4417806c9cd3064c144409d88e602742354e0d9cca14c47064e678612021c1454e0d9c1a399267bc30919ed2ff6118868e9287106c0988942827b04f45fe4e658116113c2464917838a245a731c3c31bfd0b5e16b82c2949f0b445ce49ad8e1a1be24c7c9ad1c891ea61698a4f131e1ea20dfc1c1037e082c12f4e618cb61bf272fc9911691397605380f7028d396e18086fc9583096434646498bae174c0b681e28c8f19243234abd96161bdc32b8036862314442708ac10d922af43558831107625e43fa831113852af6288830d06322af44e14ac189c214444248843109a26c44bc87f5158112b626d84ac9cb31a1c33f8214943b10cc2688a1c922b24542634e57888a284c48ac4c5019e245272ac29b05320062729c49115292d9e16f8b669ca316ac24d82990d7d393e6948191001d393624d8d829c97081c0f34e49810604ca723c1790b0d1c9632087251479391612888349c870a942dc4e4180320e6a0eec1dd006d38fe17e80369c7b141452d4e3b8cc61bf271cc6db1c6f0b8416f80289c6b1b6436a82e112dd276e34e89da9c6700cc5884e318e0238bc50882df163138be3808d309c5b154c51985e5128938ae22188829a8f07fc6a34cbd83f632f2714c0db005204a416f8e2783aa0b0a712c6f70df208e4711c41b006d38861608df89c3f159470ec567001d386e0338d889c3313444644827852e209a70bc6050bad385627884ed0051384e2b08563001d38462958e0f8a5a00da706c52f006d382e37b89bd0515268609d85131341382648185d49c0f1144014891f076e1312702c4151c07112c2668973098a380607e8dbc96db04c45b64a898dd22a246744d738c6e35cc4e34dff8bb2174c11c81e298d7093c6354dfb8ba637ec2eb4dfd8ca22e542eb86f71bf7159c6fcc23703c537de1b087a70b06161c41783ef042200a26fac41106760f126f9c00d077e07926f8c08b051537be13a8ded84e6003a6f5c00b011d34ce56384d1086618dc6994dbd824e36f26f4c5e1111137860988de09bcf0dd42424de5854e12a26f1c88b110e0c3c4474de18252131a6efc4210ce11dde0bb818f0eee1dc26eec3091bb70c1c01b4dd98cae1bd26ebc2570d1d0226044800e9bab1f545394dd3825a015a6e8c4e10a2210c442b885510b61f543ef89910fea29cc532847b0d8a1b24686834d01de0db42fd80c29b9f0c3c4434dcd812621fa553c13b17390b5e0e285b884331d144f98ca281eb2a9c50f405d89c2287c42588111292251c421876f103e21243ff884d0bca154c50d8a350ae219c4339834b02a207c42108219173a23ec3c38797086a1c4c4a883ad017e017460a82d70a8203d26e5c20f058537264488dc78c8222226e2cbab1945370e1f083c69927324c3624dc1899a131407e80d89b7f008c2814dbd809e0362669c6f919a61bd26ddc8ad1b73154450d4d259a4a222a6dbcdb5099a131407e83e70a0536d620483dd085936ce17384cd098a03f41f585029b63064c1414daf828e052407f8017015536b608282e89b570a641658165032d369e1838da69b5314bc32d86f49b4f197437b4da5847e) (ReplayFast.packedGroup 6 0x15bc5374ef7937226443628a2c97b703f409480d8857f0cc416f82e1056a00a41ef85d881ef0afc5ed85771dae3bdc07b8f1d02623c2c711c357001d2f6e7118bdb1dee3c747918f0b01ee0d540074f2385fa3bda78ecef7057e03dc78bcd4f124a003a711cef7057e03dc1738ed31a6e3c5c78e8e231e3d3c862d286649e3f174c2eb869d0582132a78ec23f11e6003a78bc4c509921a7416085d89def0afc77b85771dae03dc78b8f1b82622e4c01b4f19826200da78bc2bf1dee15dc76b80f71a9e3c56789800f16ef114c5bb80369e2704a4788c00f08a6131a77bcf1101ee0afc77b8bdb061603dc15f8ef717b63c442228901006d3ae622284c71d963ae2788c0f7057e3bdc5ed8445006a08fc479800f07220df42378ecb008e284c4ad83070a753c3e46988e91da33b444734ef785ce3b4c60f80371dca13145c9841b1a72009c6fd4c1f847e2ea46fd42bf81ee0afc77b8c1e9e1b249478484c49e1700dc2098d369def15dc1368ee50d453bae1368d569a6f114c69b4ee98d9213844558b5b115920b644f88e9105a21ea60fc2bf0b3e3bac2828ee905d6224460f888c9dd73bac774830b006a2bd407b8ef69dd33ba4780c52b1bb93bae0198af51da53ba615f857701ee3b9435184c7098a014c78442bf9dd23c0407b8e8501ae0afc2228eea925f0bac1a3892e9e130cd40074f078a4a00da782c08b001d0b5616a8b8e9e07013c0474f019dd23a140948ecb088a3ae277fc6870b52060477ec2e504293ade75b84cb1ddb035c0074ee99dda03dc1368efd08a23ba277ec5691d6e2b5a77dc451001d3bb607b8eed05ce3b4c18582e7006e3be62958ef79dca131274bc8d511ba154c74b4ef59a261b6a779c8e9140e3bc646b88df145e2392776c0f71dd93bbe0b881ba9d9701247654eed9dca0c1c018803505ce131429d839105ce132c1be8489009e09f4775c00f1dd30ce43514ee79096328a41bcadf1a7e1a9c41989b9106d34fe45788e7117a10c469f4ee588a23ade229800e906f264451688371d6d28b646a88dd145a238a771c8370d8d3b86244853a9dbf00c401a86bd08fe14ea5c6c8eb171a2e7c47b8ca29da30c3c4704ec5920e3b625cfcb8711d508ee558888e81ef2e7c07b823b17b638fa5cfc0f704762f6c5cf803697b704c40948a128d7b09ec38486bc85ab2f6c16a4c47906e3b4446a4b9f973e159c76b4b9f806208ec22280091d8a3a1211dc0f7173e311c2b1857f1db608ec01b80d50262132457a81e10baa166c332423b84e608ec76ec1db02dd3b6e1818ed5860a00da623cb9f01ee0b9c62381311c7d3b4646e85df11c5311e26480d51c7d2e7e0068009173e1a742bb836505ce009462384c4973f03dc1be8391068e3b542bf85a30b3e166c7688af51dae00dc0988ed7006e04a4096848b098e10bc3508ddd0cca17540b2812d05d60a1c385828d0daa25ec76c885710ba26c439586af11c221ec44f88e704a22e7a76cc6e70dca18dc7574ed7847e08dc2ea4ed19da23b5c0988037137e08dc137816e9daf13240648037137e08dc0b786a109893b5607b800d06ca0b9c7698025001203642648ddd0996112c29d49d993b223a2768ced11da704c409484c89da3002401b89bf01b208dc26586a102dd3b3e7648ecd8126228c44c830f11393b2e07c80d89d93024c45043b392f2301207bc0f7088a0ecc019800919223b1606c80f91d730e442374e4b91aa238c51788dc81ef0ecc01a80331d72158c2bf80f7078210542098c590b46166c1858af10db609bc725816f030e222c7628ec797722232762c839125a243c4444ec38ab2164a760c44b090903de1d98035006603dc1854ebf912a10c44494ebd87220df42424ebb8d4e236a07bceb90afe158c1d980350066002417583470a56202426280b101b210bc350802301f603dc36d8c5907220e541be838f0b46166c20e862f0cb6079c0b78187050209e40568ebb11ce238c43e886d175e263a75dcd3f177220cc3c68839125a164c34b855916260abc44d4eb9876600d4019800d00120d94173802501b220241854eb78ade1b1475ac4e11151202629584c8876709cc4048445126a0ecc2d2880919220adc36d82eb068e0c0475a85050826265c497c92f183e276275ac3b31012324415b8301088a13141e085a9068e1b6c753c2eb1d1b24bc4ec8bb9106620c44dc89791d1a301446e4e8d8dca0914558cb851111276646d88d311ce30144ec8b84925f23a447586a7125e2e1a537c2450dc920261d985a50766166c404497b91d223ac75388b290130ecc006836505ce009c1f289970b522ac434e8eb51012061420d803514de141413982eb056a05bc0c3889112f61a9c39288da901300341d982e71d6a0d1c1b2802707ca16a4558869d132e2b7c17584c91d1a0b04317880902e23ab437288570ffe26c42b986a711a5202656f827305d605bc0c3880911213ad629586571d192ac626584c5056e14ac20d8ab09d5b23a46a288d6956300d4537c6db04ba2a921d9c27307662ac42228c91056e033c16085ab06ba00a45378eac9d6723ac28888be9d63144445b4eaf91ca144445d4ead806a3aae130821495630ecc2cf8ab09d3301d41434dcf91ca1c9446c4ab187660c04139800d05d60d1c1b282e7004e0f944cb837d0b563a8c28285251b9e1a7456f8ab11d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x14b42598ba9006d3d6626388ed00923d4e5f1800e9dff3cd407b8d9f19aa14b432886f7072216a448086a30ace3d4c7ab835d08de00a476584cb0ba23bfa7abc2e7006e175c26582351ead3d4e012836508de01ac034829f1ea53d5e6de828a9eab280c36d4f538506003c0ca80369ea33a1462e8f4f82563b2a4d5c6e30506215c14689aa9b3f367c798c5a91b99197e29285290cbe00dc3a4800e93b32764353883112f23cb637386e30c823b425cfc8d711be23ac5cf88f7143d3ca62628ee705cd226617888989e430bc44504c0998120a0a4ecc89f05e22762768c2f11135367e07b83471da211142258cd5141629347088ee50e920a346cf888e9e0f13bc5054ee7898a3ae40198af49da303dc66a852d0a563cdc2b4816d006e05a432c86f70d0e09026cfcd9f13c23b1646988a9116e3ad46ae4d9f91b62c4c537cd9f115527862f28b85100220e477386a7113d1af679686c9143e2c4a0ddc6370c82236207bc1bb17fa1af47628a6f01ee0fac35e85a503760df41b284451c2a0e3c0ec8ed11e72159c4f08eeb878238fe17f8e3e93c3175c11f8f21083627840074ed186060c145b8803694df1af45378ec58aee15fc62c4a6f81ee0fac35e85a5072206ec267834706fa0d94277830115be311c1758ef710aa0bf47838ed914de23aa748c23704620852517cf271d2222a44568a2f11553a467938e911e52357446d8a2f11c13aa646988db0aa63cc2746c1d90bb11af60dd86bd17fb0ce47754ab3883a00da35ecea906c203dc75486bd17fa16a41c881bb06fa3a32472c8d711ca2acc4754e8d89de0bac17e8f0711223b1476888d297fb3aa41b08bfd0b59304660888b697fb3aa41b080f7071e1af47548e1509de06ec1a3870717fa3a327a6c27303013a3617582ff1d1a07647a5c0371d020f042eb4f0785fe3c1c7604b718a56196c5b84f498ca2175279dc5271d813aa607b81bb141615dc2cd86bd1d513ce676b81d90baa17641e086649d53282c1a38ad7085e112c22984b71d523c6e4cb800e9d530bac7548e9b923e0b7c379c70b0d151af618081ba8617149c74d41bb81ee06ec2bb857f0d7a3b5c3798c5906151bce0068f1b1e490c2e37981bb01ee0d1c1c8830b088a12c479c430b81ee1bcc35e81bb0aee3b5c79d830b02621fa420d8f070a753cee07b86f30d7a06ec2bb8ed70b363cec797c4b30ba6106c332430b8de61af40dd857701ee3cec2348e151dae37342ce8f2f06153cee1a383911e730df42d184cf1d8220b2379c6bd037615dc07b8f3909661bcc2e94f3981ee1af479c8f2588a23c9279cc6bd037615dc76b80f71e6e12dc2e98f2b8cb639b2792c00b07863cea780c37d1d811af60dd83610d7a03dc25881bb0afe15dc2678347072231641be85a31e023cac4164f23916210c445f4efd9a7e1a9c419897f13223ab664c88b114e622fa35ec0f70d7a002c2288f389933222c55b8888983f1f544d88f2494ef22c46ae88be8d7b1af41b081ba8d7b06ec2bf857701ee0bac1c88c59072a0df42d1859b0d7a3b0453b482d905a024c4498ebf13f529de4488ed910ae26c4763498f82de003a35ecc590d7a13d426783470612051c79b845300e20bac53b898e93032604539498f885e22344fd88ad10e6218c497c293131d1af662c8ec107d6133c1a38503020e040c69f82eb14ee3cd4351842f13f6326444982d3116106ee49780f7037612cc60f86bc9d4f04c429580368d7b04c4780830a83773bf449780f706fa0d1c1c88395071e3c8c222846909de38541aa8f491d4e3cbc0dd8ead17c60c2c76b8c1f001e1af47a54f2f806600c47a6866517c506ee0dd8ead847e0c2a5bac1d7006e159c5ba41bb899e0bac5b88be31e5e26fc1188ed7183e003c2a7869f097616b402b827b037605c47568ec51e613a9e27784450b4a3a9c61b8f4d825a04a4007827100ad3d26497838f06fa3d227a5c69f0976015a7a4c309060e3cbc7a3c65b006d3cbe5b880369e5b1e0c44c4efd925e03dc74d81310966149476fcc1f006d3a6e1be83911d8124be77e8e9b02623cbc4978e9b026203dc77e8f2d09de1194222837d0a4a122401b8edf0b4a24be74d85051dfa03dc79684ef125d3a9e185870717fb08fc5fe4e9b9dfa03dc79684ef099e0bac1a38e9b0b56024c44d8899114217945374e9b81ee0df479684651dfa3b0427782eb068e3a6c7968efd01ee0d1c27785a91d4d3cfe2458f3d9b7a133277ecf011e5a111407b8efd00163ce619a8f3a9dfb3cb42228f3901ee3854277846508d213c41a38395060e3cf479f85a50b563bf27a2ca9301b13bf61308f350d4615a40b681631df93d0e56f8f419e62280477bcc471ded3cfe26782eb028e3cdc53b8f3f15e210545428f3a9e7f195c2b486f502da058c3438215059a3264469889f11b6239c2f28ee710022e1264cc6a7106626443648c9910d93cf679c80369e772f6c2664f39806604a457a84cc9e6f1a8c79ac26f1e6709c40074f3191a6239c50d88e09e5b03dc1f582e706fa282c69c800b08a20e445ed8f2d09993cbe29d803506153cb6780813108a20c2c09880350a763cae59c827d09113ca64548d5d11a53c9e40188010e5220e4792c6a7115e29cc45e4f2385ce282c0058bdb08a21332537cadf14dd3c7645888bf1aba239a537c6c51092210c3ff8979173e) (ReplayFast.packedGroup 6 0x2bd4547c0331d95173e5a28cdd151d09362e781210dfe093436a86d71416247c107857718b1173e44781210b5603dc6dd8f510b4a0b9422283471d56133c70a85cf05ca3e5c42487ff16063cce558888696073d647b28261032e060410a8f330d460a0c2e686b30ded173e25985cf0dfa060477f85cb16053aae2d58391088a3b9c2378f5b1d56012c3fb4eab8d46172c2b386f71ed21acc52845cf89661bf477f865d0b9e3aaa6ddc121068e3d441be83910b4a3cec7cd8db99b7222a46dd88b09b73223c7cb88490faa29cc45b8db911753e6e44084e1111d28b656f8c47026a138443e88dd145a094431889b91f33206c3394f518b3e0482185cf51117d04d627088e28243048409a830b0aee0d1c44684ef1e6e133c21789fb11010c2e090859b06152eae5d5878286170c2c09a8f9911d2238431b88e7113e133c3c189f30e893e6618581350242168c2678baf0d5220cc4c88f971d910c2e09a812106c20c2a7cbc6c91f2b0b4c43f430b868e0c2c44684cf0d4e29dc419897f1f0d3e4e01a819681370a0c04d828a9f1b13247c680d89f2320cc418897f12f21b8c3208f8f91ba22e466f88aa94df29bc46e4f8d88a613123acc4530eb13dc6027800e9bd337a44454f6191421384449497b984225ea7abc12f1ead3a9675288e89eaf049c2644c21984222ca66dcf6119b60a2a66ec3c119b935360ee86fa99b704bc2644bc38782336a09ac1350242263e2d18dcc8df717544de898e828b131c265852b15e904d609a81210aee3cda09ac1210df61b6c07b844b08a604d40a28d130c02141429585a3111a2ee441889eb085e1d6403a847d11051d6601b8f71001d180637e8eff09910516090857f0aee03dc66c81450ba612f437e414591e200da09ac1210df6114c52680f70a5a3d5c00786fd089618bc2d78445085e1b6c16686c30aee15ac07b83470b460d7c7c485d909862234086803117722ebc41e872b178602440418133026a05147c5802903da222c5dc883d0e5620c44f58839103e2ebc3008d4d10e518063e989fb0c02303c5de843d0eb12f0e14f8bc300ea220c5dc883d0e5620c44f58839103e222c23e881313f6180429e8b998cea07e4338481390c62fa4439460181e227ec26f853d004219c440986008df703dc37d852d173226b27c5c8751a9a22ea7c4c5cf03ae132406480289f0f220c66f88809eaf14b471dc031006638ea5ccc52d01ee335237dc12101ee1bec22986a10afe15dc7ab852b0b36003c01b8b991f0b1c3437b4f718d4206541454f578df2335438648f18d422e6477246fb824223c42cd870d01ee1bdc37d865d1c213d4627088a48df7240407b86fb1b3f197401b48f181ee0484478870d1b3e132c77080530fed3b862bb86a29b3f2bd477f852b0df523c62cd812081e31f4c07889fa91cb19cc324c25110ed04864728121088a3c1c7aa83648243239478386490daa1c2c4728f071b3e2964173839118ba0e54324852d098e16b4090812711e220aa6cfcd9f11ca3c1c32480f70b5a0e441be8ee10db6317436a8eb91d96041438582e319221bb41038f671c121a7c7b481b09dc33c1c1b282e7004a13142658ad91dc214ac01b865d1ead3ca60a18cc49b3f23947838f2907223d441b282e7004a3d1426548e58c9203dc6cf88e50d3a11142298a0b06ca0b9c01280270ba617645a28dff1ee200cc332852d13593dc606c81dd08361322712c8a91ee222c25a2c5d304721762472c649068e2d147128f0f0a0a1a9c4198831137225e44728f83971e21fa7bec4cf1ef9239646b855111c93b86505836505ce009401384cb14b236f45c480090912214c29d85d7006a078a712c6491b3e03dc5a2837d071e2dc4712852d1dc23e0670a84b3006e3d6632e8ba89dc319246cf8ee107220df41c78b71168a14b407b8e2506ba11bc7ac802901ee00dc32e8f7f84aa074c7bac19304813d6603480370cba3d9c0074e258a5a0b9c01b865d0bae1c347124b458c92367c7ba8db306ba0df41c88b11099e3b047878f7d11c622fc475863716892c4626283c108de3ae45888f589efb1a9c41989911042222a7bdc65d03a617527bcc0d3001d3dde2a888d49eeb192407b89ac9b3f19241a38d9f088a112c41b4f739eda00da7b7cc470d4e20cc4dc856f110d3db60c9828305160a5c7814f418dfa3bfc2624e93988e0d1c7b64d9f8c920d1c7b78d9f07223b9a6cfcd9f068e0b9c26285051d263a5456f84e11e813dc618788ac9b3f0d1c6cf8f6f899e3d0a6cfcf6f0722367a7b7cc47068e0df41c88f3b1edb2b7c69f8f410d4e20cc4dc8a2d0ade3ad2773cee71d0a3d3c2374eff882a2bd2770c6490b59367e7738e8508de14b476546499b3e3bfc7838ccd0b521922666c69d088a358c17388468c93367c1be839101ee3bfc7838a4d1ac61b6c33e864906ba31747ad8f59020a0b8c1e08be3040e382434f8f6b0a7600c466646499e0e0d941738025004e13142658a590c922e2402780351dc13bfe6cf8eff0d3a111417385a90ba619446e64f6b89123da6023800e9ecf159c0ee85d49ecb159c0eb85d89dff16a477f4f638192034c7a980289ec3049c069828b02ca003a73cc28b050639e40074eff9dfe37327afcbaf13753d7624486a3011638727adc4c51e9e132a77fcd9f1dfe0df41c78b7101ee282c70a865119aa)) (q (ReplayFast.packedGroup 6 0xa122b9c06d066a1144005857f0ae6132c52c8ef48ae701b419c833500e22514293857306ae2b522b9c94500da114419a8527067201c42bf800b09962e240708325068e0d5c1aa85a915be15cc76289e11142239c458887d117e29dc0ba81730522137c39b870f04d223d24f0c9e1162629ba4ecc2591ee92516036857f066a0ce403883570a0a0d1c4ec8b8d114515fe03683530afd20de46d88d311c2177c4a2457f80da0cd422884cb019e15fc0368335067201c441b852706ae2aa456ac3551d252aa60368451066a132c067833900e220dc2938a590a562aa401b4a3194623962554c35706720d1c56f83550ae605c41a9802903a2095c10a82bb0d452906117821494633d34161494591b6234c4708ad5170520de41b806d066a0ce40388505068e251478789ff10ae3a8c779494586ae01b241bc707106d24e62708aa8835b07440d68214906f01b419a84510996296419c807106ae033c28280f7068e0d4c2d48029112229040068181106e00dc0e88257042920de04d8203152d026e206841b0d1d01c62288a5919ba2d1401b406d80e2048407b8a3100da24942628f0d12720514173839108de2b5c41b8d2680db28c4588806d00e2048407b82a91a6e132c15d809b0daa1acc351800f02d20a0a04dc121146201c458882a909960aec0678d3701ee251477086a302d2026c5bc836481370e44237809b1a4d389e3818b0a94632c44038812101ee3adc7868a3104e6389a75bc94504e60b0c0b68ad69a9b15a456b4b1180e204845888eb7124a131426389151272035410783c1001e159c6a64eb781ee04847858eb701ee0484785807115ba387666686a2962301c409080f7162224540ec8a96962303dc0908b3f1c3a3ada0a2c57715ad01b60368071024203dc0a28f0b1e823bdc58883df133d3d0607b812100da05147858eb700da03dc09081451c3a3c2e4cb84c115493bde75b8add8d3e130456e4b3f84e62cfa4cfcb1109822a9466682cb03b2077c0148105001e267c7854ee38cbe387626082c5199b09d40074b1189960af42ec4aa584e63bda4cfc12f00ad1bee296827501ae32cc785414580da01c409080f7124a13142638915078207640a28ded058505160ec80d5124a24e41078e1d0df501b603685a9133e05142828891111a371c7af4a41859a2c445c388db1482239a4cfc06d028a04844cf827300e203dc2628a31071e3bfc0ea82c305be08345524b87977220cc4dc823b162120de0b4809a80db048403880f7199a267c0a2806d0552132c0678a591d4220da0dbc191050606dc0b748378a0a09cc1a38e95170e3b8c16682c303aa076c014803706ba149441b4b879092210c3ff8979170e3a8e0dd86e280db09cc26284c705ce033c1c880090d4611bc0b4809b00d90516751812100e2267c07b8f41149a051406782731c2219640ed82c305d2095c12081690d453d0603880f71e813a8e0908071028a03544cf8273199a03dc2d6839106fa3cec7a0852b1ee5336e46d88e71482234a666c071024215dc6cb899e972b033c1744a31898a131c1ef80cf0051267e09080711e1a25161548eb68aff00a416f86da897f29b4319899e80e30484222845319b60b9c78d8cdb088a0d942bf839507220094173845308961a8407b84bf0daa1acc6668071028e02bc5ca44bf888a15fc25f8cdb06ca009c2d581850b4a00941be82e7071e114c350812101ee003c17482c501aa251225fc57f088a336c2d585a506ca009c012812101ee0d1c5188adf088a112c3508c4705d23b7416182c50ade071425f87fb10061bf440687290c5e3e3c4a4888a99b7167c2bf4ccd9eae0a125cac08f05092516350869d058a059c25f8ea31d5518062f0894516b515fe22984450d42048407b857f06ca0e3c173837d004e3e1c36a8601149a33342d4867d030a003c5ca80d50596059466d4b95972a223269fc8831b8e290a5cac44b0d4e20c4350842f172a107425f82cb02ca33f469f4b958d421a745ca4601824211142bf82e708a63c6c7c386011d4106b60d682408c031a84229857f02423e1c00785ad0db61114173869d01ee18047cc816f036e364a7ccc1910b593e1e222857f05ce114c0908f1b0afe111422583471d8a223c55888030e523e1a747ce8f117d04d609a88ac9c7b203c2dc4d3f8a0a25e44f5847d117238f4460457f888a04841af8e390afe15dc09080f706fa0e3c2d1859b08a6003c22586a1068e3e7c4bd8f99132e34fc7d086a70a0a3e427d0c4c91d4603545ca4f99868e112c4bd86a1074a130c7cc82c50596246c16681c51a7e06ec353883314de203c2ac85be9f3f1a844d684bd097e265c162860105953e663508eff09863bde0f082ca9dcf13844554edd95be311c46a88d110ee233c75a863104a23bdc7cc4d45832a0902520ca41170929be46d8879052229ba588c8d310ee091458845739d8a15cc6a28f27115e13844734ec59d8a2352489cd771225180615e81db0c0220247074eab9dba00da5cac03703b606540b74b11852226ea429c6511729197e2e98b450cc9048607b8121049a3d447558f070daa1b6c35886b30e0a280c1b2844518ba3b9c2d58f5b020a2c4420980290cbe214c29d8be31e6a04bc5284537806a14da7cec4451eb611ba7cdcf6914a13aae7a8824d024216946ddc5ab1d9d2c0e2228f5b1d0a) (ReplayFast.packedGroup 6 0x6ec1c8862907c60fbc4468baf13761414262844b175e1aa44dd883313223abc75989750a7a32621c8c891072208241098a9693133854509497b8a56376248cc2c5096a33521c7c59b071e3a6c75048c19d42230448f48ff97da21e2460c20f0de5197e13982cb048212f606a8036874f09d46a1438f874e157c2cd838f178612f476b8f18897b2f0c32f83c3098212f425983bb154a267c771438f874e157c2cd838f08a2114c78d83c109863b940f08aa50baa3b5c332438f80da166c1d389890abe20dc1c78f1b11820eec1e081e102f6175448a80290cca3b5c690438f84ea035c2818925099a3ce476b83bb078200a41c78036918301b4007883787860d142e984190cbd0e9e1d38890905b0dcc1a243a78b460e9a1dbc451098e131406783b70051200e46e8a9911c5200626783a509890e9e2cd81bb07220e9c2a7869d0d3e158c70980d70a060b2c63f82c50a0a07140f282cd046a26ac47088e70c02236a281c0d7124a31fc16284cd1c2a04241f085028aef0b3416b43a7874e0e461c8888c874f0e9c2bb817f04e61ec4640469b888a385468d45778f62083c4468391152d15ce47f800e874f01b42c4439185d604821c7c12d020e015a1bec655193d0d966e5817e84ab0f0432985d2849b3994709423b98fe38520d6c3bd006d05160138dbe82432ee441889791b8e1b9207bc451006e0354266406d849a03dc1d381ad123206b42d58dcd024201b41f5814506ca114469c8ad6835b0484036839106fa133c1a381ad1e7622344418d5d110106b6090814505ce01b41f5836508a209341d384cd09ea002c1c88d3906fa133c1a381ad1e7e0364019823b0cbe28ba11dc121028a0b9c03683eb06ca114412683a709ea06b41be83911e7e133c2d48347105906b6090814505ce01b41f5836508a209341d384cd123e0e3c69c837d01ee0b7c74680d5047616b427f841d006e09540d6423b82420514173806d07d60d94228824d074e133406a891f05be0e3c1be80f70b521b5c33e823b14610e9e090814500da0fac1b28451049a36ca15dc97b032d05160a283571ea105162cf80f700da051448f8465049a0aec25d83a688cb1a8425c8c7e874f0d5c12684cd01ae37b47704145849a01b41f580f7028a00a40678109058a1a8413982751e1213320a2c0f700da15dc2cd83570ae6168c09084cf068e051478e888d074e32620a2c5771ac904860908a19028a0934036837d1ca6048407b86f90d66385423484f108ca0e541aa8ad501ae03540a380af1e0637b414241218d360d54090469b849a01b41be88011c2a111407b869b09fe0aec1c7835501ae12ec06a800f083a09cc0ea80370586065410682408d37385434d81d9121920062d281448e5319444794145828a01b412680f70e5213bc4d6472981ee05141268cd4828b01b427784cf01ee0d1c0a2836106aa048434d8f428ae73a3425d8572828b01b4232824d1e02051211dc1d1156505161aa806d09de051470a8445049a133c07b8347024216a434d8b9f0576035c007827303aa0b0c1668cdb170e2ee47588833137208ea15dc4cd057631fc13a8f088d3738540ec869b0d3e159c7768c7e828b11140a2469b9c2a176425d8ad48963144452f424d906e01b425a83eb01ee093429385250a5228b42d580371b9a12c449b891e8963140c08489d2849b20dc03684b1099e0d1c4f08729123e13bc37f86d705be081c126890d06721a8c132859f11062b7c4408a7308621a6a3f9cacb0fe51ca64f0852d0a5620dc460806d09660fac26783471482307c69c85ab006e2d1476e8adf188e15bc40188010e52212c7564a4193c201b470a80f7096a2b5450cc355049905161ad81450241278641b806d096a03dc4f0891f0b562b546e649e1918220dc03683eb01ee307c29b8a2d06ca34e4281800d0b56008c79781e51a422aa2460c5a5106f29bc50c852713c223041a383570a0a2904353883711d129064198831137225e47518ef0943301b451688c114de133c1a38c1f145d25ee11a8a409183286407b806d096a25ec48f88c114ee24dc7984c1f86ae278249bc2df126d230650c806d12f6247c5168a6f096a133c07b88c0943301b44bd891f0a5614b4380838f006e19646eb48c18a0a0d1c56a888d0d4e20c44bc8f2d11823574459497b945a29bc4f0806d0a0a133c1a3897b1dfa149c1ab8c471d52286474a497b80da0fac5168503021212d407b897b0a4e16a44e98dcc81eb190407a497b80da0fac5168503021229bc4f084b5099e14144bd83471e3a27144468b858e463e5a4bdc34712f63c741ab8ec51e4e2e147c88eba97fb2a0c4364b8d896a385456ac26d18fd29be4f08339001a01b425983eb068e23cc4868bc3168a18bc53b80370a5a28b45378dff0046081c281865f108e1b5a537c52d0a0a133c0ec891f12f61b8c60f8856945b0d544f0c06d01ee04841f584b113c20d946f78ee093c312d470a85738576333463f42bb84e60754165406d80da002c228833506720aec2b984c485771b6c2658a590d460aec689457394de01b419a833900e215cc1a389e115aa149c1ab83550b5636e45168880962329d443e4ad593c229bc036857306ae36ea554c34706ae3b3474b4a778a4a14a401b4a6f8b4a15ca4f0cbfd00d915ce036833508a215cc262494591322e14790457f853e))) (q (q (ReplayFast.packedGroup 6 0x1a8a36ece370db920b639087bf04d520061378d848e671b84007472f888a11aa370c56704aa1b8401b4715801a159473146e18caa3d9a347c3bb132d140e13a85031ba600da000c0011119181e22580d704ea140c4cd82cb0aef14a4271c1df006d12ee2b3827312350e0e13a850286fb0bcc3994001871e000444341219c2a395a009c565078620b2000c1210002111400984ef0c0a01b436d846b18be32b424e882b053e349c2638c910012011c29d85371bc2065c14440138cd2004c4378bb91ebe20cc418883b0c9619344bc87f50dce0bd447d87430f96223c4dc8ab3182e2002009c1210002004c0fcc607077610ac1ae84ed07e1004e09080010a0a004c3048e15131223b45038551128a32b2009c01310fa1a9c419883910622644559892d12f22e1c6bb8b2c8027241c00986a6803b09a447e40139b9a20e44968ad50aa220cc4dc89910002004c370859106ce007460b8ab31659007628285771d65004e09080010a0a1b9431780131a9e35847a98e568027141438384cf1c2a07642ea869f00260b3410686c90d1e3acc1c18576802738540ec84bb0bad0006000838f02420074302806d0cc2004c353883112f21b9c17581f91131004e302806d0cc219a400988730d4e20cc418883b137225e43fa85510dc6275c326837d099e137c27189a9012607b4438802905c21b6a009c60500da19840098714897712ec16447158d5a268c418889312f21b9c17581f880270a4435689bb106620e4418883b0c9a25fc39389790fea004a330c605077610ac27983f086fb151c2a281130e861f2c212834d07aa15ba009c6e705d6275c30289a305ea004c1be8459877610ac1f8437d90fe07e6136817382ea2d9c74540138e861cbc14884cf123e151c33081ed062e004c38a8173034d0076000838f0cd2007445488d51d6a1a9c4198831107626c44da899112f21fd451c86c90dc6275c2a281ff0c9a0f544d4401d800219a400e887310fa1a9c4198839106220ec4d889b513222acc49689790fea28e46bb89d70bf626a200ec0010cd21ab44198839106220ec4c8892d12f21fd456a801d11622e1c55989d70dce0bd447d87430f96200200ec6ad106626e400e8c17111d05d616282c3019e2b2a00ec839125a2b54419883112f2275c373888f13222acc399400182422aa40fc85050cd205d443985110d4e21d4418844b12f20df44388b9f0e8a193400082931836217a000c6a7107a1cac41989b90aa2000465e8d470ae1000628b851511f61d4441e872b106225e4419897f17861164607801d000206240308c1c973f0bac1788b9f10e12f0e372864d11f61d0c488879304a603b20bac2910d5205d44404b9f84da2d9c546418990761fd441989b9028635bc2a683d1199105d60c4883313721e9441c892d107a1cac393897f02ea351a0fccaa903f221cc43e86a7106620e44188991156624b44bc8a391aee17ec5964b878bf636020fcc6a703f22aa23f2c5650fc9062641c892d15aa1544419897f0a22145428b845903121d1a0fcc839125a154441989b9107a1cac41889790e4e25fc5c381f911612e1e41989b9182e2acc41c892d15aa2644596c5150a2e23ec48884e705b61b2256ac18b0c9a33a21edc3db0add2b2e0ec8028956726444dc85f919623322554c38f110d0df63028a8d03b20b7c48683a7001e159c1398b3f04aa0df41648129006d2a3648f891494df0bcc37247bb87760fc20c4c7bb0311251e2728d40928b0d1c546806c9003244421284e702821522399c4eb19cd07e614885170a2a14440ba86e50c9a1d1c3dd81890e2a351c3d241758522145c28a86e105e631a422c87470f4a05d40fc81ff0e66069c3de801288b3145c38a4189800a06241b78594865f0d342fc856e84d7100c23c832f06dd0486444864102420e3c7af850504d6111427782ab098e19fc036846b075b32b424e882a84d72ee441c892d147a20c44bc8c05044e19047af8a47080620cc40789b915be1294443886f110231e463482f1146a1e1c3cb84350f2209ac00183ad0b6e16fc2f48c7c8243223c4448121071e2ee441c892d106619045238f5f06ce14142bb8505088a11647584577891e3b0222cc80f1322287c400894682432ee44188979111219043a2838f177220cc44481210aee26444dc826504da20a435e894508b2224a2bbc38f177220cc4c88889107224b451e81870c823d7c407812105d62b7c141828b053e02146e68eb1146617942bb4a5f81160dcc00748c185220a4c42f43918c82226a1c7c891133e0e441c7860b0abe16242cd860b11810e3e44685a3071d1bce3a2887e871f166c1c7839103762ebc3798bb911163d7c1668839106220f440f89790e561d144388251159a1504191438f8b360e441c7896f05c21bca520c4cd01fa322a518c07711f928b603f800e9433238c31b8f210dc927862ad8590931f12341c3848687230e444c749ab8b121a8c3d8816104e22434007499f8af601b21c8c38f0bba15d42cd83911916033c1368d650b4626ac4cf82cd13c2238447488e7165a21ea4f0cbb9106626444f086c711d5278641c881f10662644363887d11c6094431b86729357033c2678109058a0bac7638891106225e441989910d8a238c7598ca4933f0b242e48d3709961a8422882c912eb078400743918b360e3c2d185dd1122) (ReplayFast.packedGroup 6 0x284e1d2877f8ab22e2a0f5cb230b1207ac10a46fb956a01242d6819900021bec47188d50d4e20cc41c89b9101e207c578862f0b6a1dfc509412d825a1be23bfc8d50aa224b43178ce911c612941f9865b188e2374725821b1afe16dc0c7877f16c5284e37c823f1cd920560248af100011bee55a80010df21bd411f88150d4e20cc79589910df520560008049156a1be437a823f102a00dc0948f7d14252056222865b082a13342628a9317b504b611f844b102a253470280368247048c09680ac8eff1dfc3e44ae190662af64c8880f0d8e2c4c2db86311946227255ac0490e192aa601283ef1f1901262cd804893471c044d14a91860a003c1c1c453070507ae2b181ea943f247c30e8bb492330f045484237846e385c2598d62874f1c041d349158cb21bda36ec309060e25ec01b40498092223233fc267175113061808abc80930004260852d0a56012436e8b0b006d13060008ce70db908ee25a823a8093000448a86f10e0219fc03686850dba0124353883313222224443888f04da14b42958a33143e0b3426782c5100a130406783f10052074401b4915800219f472d86dc90a7144c5d947bb9dce237236ec0010dba1eec295852d006e211e1838d048f7700043dd897b0dea335432c8e6c902b149c096898e8f77000438086dd8d4e20cc4c8888f0092221c36e887e8e67223c37dc6bd1ec23ad436ecca30d1f179444446878d7a223a1c3c3030976003a024c0490002194433f897b0dea14b41c3464f90662644236cca310fd101675c816a870f369c01b416b888a131c7658472809305ac02489a3080a00040b580490c9e0e1c296852b00da16a401b86e103020b940388445001e1a1c2368b5c8d0f0b943288e910ded193e0008049074d11661838ab480930004380840505ca05ac03685a9009214ac29686e103020e1c038803703f211140078459005211b6066806908da042c24e814888b3074c72c43878a5a14ac7c0404982d607e4202844500da000432880491a9e131c7b18ecb195901260008cd502d638540008701080a0b942d4865117c6060472c81d30d0a3c940078e6d088a01b45b883c1070e13340248470880b05ac222800119b6385448a86fb00e214b4399416b8b5205aa1d3c6510de901c62b283c300e105d634e80d715c20e9a0b5c00119ba05ac48f8a4c82d70004328816b12f61bd437b852d1bb505ae000817502d63374036845900521c5432886690d0e101400786e10a5a0c2466a44058dbe00e422980cd1202132c263852d0a4e1bc401b84050ba230e2202cbaf177220cc4c88c81042e20e449685af0baa09042a781870cc23d842c98595080a193c1b588150e26099c47a88808cc32ee4271c83313223e5c447416b82ea3374000865102d6138c34780fd020e198437b416b8ace17542e9816b15c91a3e000817519ba1c5432884e301fa041c3308cd919aa14b42598037108e175c11a869f1cf1198638a800f08a619446fc85d50d3e015c09683071e95138e66e81750e2a0004328885300521a7c1dd8dfb0bae30a473c417599ba01b400081750e02198448f86dc82eb3374000865102ea1eec0678afd000233ac296852b0ca21bc427185d50d3e0b2a0bac0010ca22dec57e80010ca205d401283bb0d1e214c2eb869d0d3e2aa448c4175800233ac37884b302ea1a7c4234ceb8002339e1808cd499bb00043288cdb19ba1c044bd86f50dee14b476f84b3149933760008cdb0ca22f8c0c082e519ba25ec37a86f70a5a3a4401b4cdd8002051466d82e50ca22f8c0c08e5903a638446a78f1519a9336e000865103b217542eb830115ba33525aecb5d00511f9622887e4990322fc185878311291eee036865100520eec3dd8f1f0d0a1bda040c081001d2d761dd8dfc95531bc471084cc927b01ac640421b925a207c31d8ce9043619ca3d7c34b1751000600088908beb3d6c656400195520004446438f8f5e3012113c90309ea087648e86d8800300042fa8227043a0e3c0dd893c93db11bc4f6872e947720ac237493d8aa224f24f6c82b1d090e3e1c780010b5a17d411385dd0332240c0708551111630bc3538a63106620e44dc881f125a19cc2da89c703ea35fc3ba421d8bba129426784ef123e184c0dd888b111222043538833107220c44dc880f16ba207c4968979146a300c33989cf1d46301431e8b63043a1e5c63c493d911622242ef8a630d4e05c441988391476203c496869d0d4211442298949138e003c0e2893c844f00042fa8ea10bea0e3c00085ad033215443538839125a20c44bc88330e1633344458637138e273c1138f82905b36d4216840f0ba5089e201887f0a2e27b44168226999b13cc71b86d6947720cc418880f12f2300c53683a5147532c624e846a994b1a6422f4c9f89e61b52640c4451b11307e1dd8e369837240c36d4c0799d6215a5e1c44b0bed2a463e181208beb17d444845f788a2114c72742278dca1e4411381570e3105be0f0816e8beb00041c78f0f1786234431b8a910c6e23543538833107220c44c8881f12f217dc37282f30bea2cb25e1c88f061e222a21bc43700c12ea639b8b9f980e39ec3874af3830e25aa000c00111212b2e5b586e0942309cc1644a07846e0b124d4c1d10585268e2778a111ac61b5430d8af301f63a14656491b96d619545d440018b52000242fca8504ea)) (q (ReplayFast.packedGroup 6 0xd2419780010896263c24a808b011a12141ba837319a600dc00786b3060e1d22197c88f110e2204445887f0bde15442d58ca31092212c42687ff0fea269c2b7832f0696220c10d880d950e15443ef84310ed609a4133886f0e26258c685885311f5162600085ab0b111b4e471863711d518b61f7862c8b130d2476742198c6e08622beca3f0d890b5628882d48af3057400744b784ca1e42122c24511ad1016455864111650d262d2800083d7187c64f41e7898a380426641b7923e12dc3098f6482d7353c7bc84c682c71dfc339807f901a2062000c0011119004e124863b1559000636980010092004c03f899f02c61a740b58ee50692247c31784510d421a9c41c881f145e009455a84c901f61a2c36d86ef0bba15f447881e7036e07aa1a4c62102f616220b5c00102c61bf417586f500921b4c009807f133e1a9c41c883d103e1cac434816b122e1774445886f17fe22220b5c45308a21a7448f86cd0b1205ec00741638092004c0b58e7d0002058c2628415137a1b4c03f82ab0dde131c434899f0c5e2ee441c881f15b217740f5c86f14ea222a0b1c0010da60124009807f133e05ac73e816310d2247c0f68349175e07ac35182651112156447a41eb90d21b4c024807f133e05ac48f8621177220f4395857903d608fc11e8ae483d721bc2b18261032e07ac57282cd05d62fb444543498c5e1d044c78663010a085c5d78bb9106620e441e897f103e24b4395888b10fe21bc56684051102218421082ef18d20d22202c25108092ad620a83c6945f25bc36d85890aeb083c171416b90d21b4c0b584c70002012403f84c50f5e26ac37e81ad05d63cd449a86a30aea1b6c689804f14a20a34357883d0e5615d448bc6db059a222c5f6886e90d3168c03f47c3828621a20b5c0490da6000403f899f0b46247c31084f50f5e26ac37a803704c21b4438a81eb1e6a2b4a0b1c4ef02d501fe02485ad00261b4c000816308a61144350869d00fe18bc3538833101e22244458887001e25246bd8191122d01fe222844b00fe1a9c419880f156a13241d287c280ff0664267891f03da28bc692807e82c7012400981630c5e2c4c26283a50d4e20cc40788891116300c4434b1382c618bc02485ad0332004c3698001099e13bc48f81ed162628bc03fc6a7107224b441989b910622b7c43f88891116221c4408ce9069635ec2ef814f00fe2e7c3b84b13923e04b43a086cd0da2198c11c8233042a05c4444888b1af6221a261c4c31151058e02480130da600040b184c7156b1ebc5498d1301b22c9c36d41638da600040b186cd0de9058e00089ab02c523d644088f5110526ae18386fc82c700040b1890d8f5e00da3e1c88711123494601888a8f5f0c2437e41638da613d40b187158066002c1de80d90999058e02480130da6000437a86d1123e3cd4351856902da058c10a82430d4e20e440f88890d2f221c6928d7d111519fe1498860898718c4601440598260c82009c6d30092004c2d6860b0abe00044cf85890f6217641dd85d50cba243440a8db5080a111422584c3096e0ddc19886d51626083c3778029006e040472445c38662131c10780fb005110163698049002616b42af860b133e26aa009c6d30026267c305855f156a162448f871502f20cc417180fb1e21004e00086d300261014225867f08a61144350869d0cb61a5c48185c30992032407d8f730dde1b6234bc65d0cb61b5436d86ef140600dc0078f89036d19fe2298451123e12dc3098f65001d101600984051a9e13142e58f36875b0eb439744058002004c32d84051bba1be2202c0131d3e1b4c3538839125a0004377891f0c2601b427a862f080a1a8c1378271001e16441b387e4880b1a7c2e58f3d0361004e00086d3080a0124009867f0df90f6e1eb83da8cff19fc353883313720bac229844b08a21a7418383090f861774481861319ae21fc34b828d0bee221c00b855116451a5e07086a7107a1cac419897f137220c42178b5d0d2e099c44388810ae215bc5e08cbd0f5d2d762178e9f0f212c8e443800f0ae2064477747c38db6175440a81dd040e078a33fc69d123e12dc3e1407f910e05dc4ab401380021b4c353883d0e5620cc41884050dea1bf41838309002601fc4808ddc80ff0bac4bf84cf123e13d43668f2516ea051c43f867f051a0a4c4408883001e2184532801700fe356a33fc1ed110e22044418551086229cc07488f517820d2c33f40139d7a004c4c7808b04fa003c2b38b38880b111427784c7080a353c26280c90776240c7b14ad995ca1a8c2c4826f15b2008c0bf4ae58d3e15842b18e7894af106420a8345001d284e32786a8902b196c5b947bb901e264409a8c988e83106470246d395ca205402480010da62d7209ac4cf026a1eec26285e114251bee0278a57099a0f8426346d380922c8c57288150c5e1bec00080330832105470186d30d4e20cc447880f132210543178741085e326409a8f610f762d6c2ac88290bc2390a3a0cb7109891b4e4cf844502d6133426784f101623b2c06c8471007212743538833107220ec4d88991125a1fd45b888e310fa237445f886d153215647438c6911fa144c369807902721d025b8c4cf19312d766d289ac9647168c37d4b1389463902572c8150002197432d8049006e0c244d64a419a9e05141e18d4f14821c5255ac17d1645) (ReplayFast.packedGroup 6 0x2454520832f9122223c270832e922b004c296852b006e377448a4ad9852e39a211bc2371a092b4e305865d1dae1bda556c307122929c653889158e062452554c4a1002e16ac20b853b025e04945a54a718c063b5a52fc7050b4d0c2e382859906161ae2520c7050b4e024a51fc5a509422ba21f4c3e908590466219811893d31b7c76c42bf8c160afa06ec00901b926660988998895b10cc25649e784e2399a4edc2711be1275674189e693a33b2c72e450381ae140a4d7c4a113a9037671480dc875b13bc1d6499f80623db24ccc0311ce906362ae818c8ae73b942b9446988d22c0a4a6c1311e251d662288758928b09cc755493d8ab23a1a48dc4d114e123d62938e02912b279c5f0487389e224f2434c02312350e1e32e838690a7112470d482d8886379a406c567172d1cbe277872e901300d46f947f787962d8a3ddc4811a591e5619a8d16887f084c21f46f392221cdc47d818d0e1d1bae63183508b0307d40fe877b0a8219da272c2ef027626ba18fc60b18550b564008191060e06fa13fc51304a704ec2a3418d8c7606342c941ad8c76332c2c941358c7223ea096c2f30dd503664998ddd19c5004e000813501b2004c2258495090e1afc0f38db5025a0b9c18f412d8abe09dc59c40138026036409a8001025a36340b1c55f0c16160c1af882d0c16157c2c1835f13f216141ab8c3b0af21fdc3518d291caa0a6435a87b10742276c20c8c82825b1e5409681351116221c6e6829910fe18dc2a8888111061bcc28882f105aa215c6b982650fbe061c74c8c2c81b30364000858881b31604009812d026a13fc06c84e50896131c26283a504a636f4027808d004603ec70986db16721774137827d04fe3cd40f481ad0482090c448888b0376058c3728855101e1dfc444416382c63b42272c4e510fd17de1b38cf289cb220c09a8795025a22042c084e50ab22222272c1bb10c20bc476c885510ae21a421887df1aaa203c3ef843101261dac2fb826704d222242628511074a11ec27285be8f2b04b444840d98b02004c09a80d90896131c2628715004636f4129c495090d0366096801315be160409a8dcd112206ec14c85f7098e13145498715004636f406c8129050a09943ca88951d7e094a3cac89105aa220238ac7150db603ec171471587c6189a36ec4110741180624a848714be12122c0c0010b02162614d89e88b0304b46e6812d099e04d400082990d7e125444881bb1106218437985111a750b563a282d5110513960e488fc86171c1434586150daa247c107820d160a0e343494135825a004c38285a71b9904b600986ff0b12004c37f86f915d60c244a680010d76395414c8bc90d7204d424a8da5081e0e741a3830b025a133c44588830dfe1be4175888110c221bc7228dd50f550c2e575841510a613d438a413580261bfc18540138b0204d4225801300021254243848506ea0dcc0f384e50abe09dc35144e58df62bd41e38e1309c9160609a8b7f002513961f1858284a7226c288895e826b04d444741c7968a34442ec413590fe04d444084e110e504d643f82530026000416988811b1a04d434e842f08a611440e384e50af234a472a85890d6a32241af8581105a20541bb83a089cb161c1a384e109c9071e0008ee910921f540e383470b0e160c108862907c60fbc5548ed31c75071e66f8e8e826b04d42af8a411e6d04d616987bb1dd21fbc424884b0faa204409a888b10c2220c4448d25028629942ac86010392071c2a6854700be144c5ce44e593a23e5a1a4c29d18b5094e38186f91282195c6ee402d86ce107c1cc4013911e00b412980010026112c6d98db700260c7e24a8e550745004e44388810aa21384445887f110620841698849109a004c50d87ff0fea0d341a589a705322032129c2531d3e00b4000888109c23e5c42687f510922a1c3ef87d5063e21fc34c84e105a6099c134888b110e220c35f84a119be004c4b188610696050c38985470a2623ea18fc4e11f2e21243b58431110500b6016870306171b7437c402d805a0c2c14c8ece861700b438480010d750b565928856805b2024016825380022a2a016c88f0cd2000444886bf005a1384439887e805b224c45488a506920b4c28884e709ca37142fd80210f9e1cfc3ca88b3061614445c7885d0e56216c3fa82f109420b5443181990286152c18f8425005a094a439c891065f220c197888e90d30a6404943498692224a404c2991b990d2645888b3114a0cbe2888baa85ab22c44598873114a0b5443142ab87de0f9c349412d8dfe07ac34586f915d60aac36a84510c1625bc55a8da501f62022000c0010b3e04b42d58000825b21a4197800115d61bfc1a486f9061227bc4a680190b12369420a840f10a613cc46b8bdb099a1144783812d0d6e0e6a096c869065e000437f86f906922bac4f785891b4a105442984f311ae2b7c096862f111623d448bc8870bbe222246bca9311ad23d65ed84cd1a52061c2c98a87103a23c653a886e8e2b282c228871491af002c2298ab50999214e37f86f90daa2c9c4294869800216ac6e648539da63e320e1c5df03850cbe000859f065d162637c86f51b4e3caa197c88f110e00041a4832f0b563b3c445887f000217bc2a885ab09361114651884910961ffc40f894508e221bc53a862f1a4a1bf41848ddd1d962662197c5890002))))) (q (q (q (ReplayFast.packedGroup 6 0xa2a4dfc39f0672368a367c2fd033a061c392888885af177436782d69337112c56b826d1d820cfc007816902da0dd471f865f0586098e106826292eb0a64599491584da0bf46d84227844e016a41bc5df14e9208e36d83f11c6d181e48b888a83d707ac24a805a83d707ac2b185610d3e05d402d800f01ae181c37dc5250a5200dc06b844b044e022c17e8057058a041403946078896121424386fb082213320f5cd6500b505d602d81750d8607ac2b28567001e181c06b899b1c7d1e9617f80368d4b083c0c241eb82ea1a9402d844b03d6365c2258e1c83d71b0c22583c303d6287c6a784cb14ee033c0ef85db047e2a5c3afc21305d115de0428a0482eb016c0ba888e844f09b4612829b17d6149471f41759aca089c34f8e1f01ae1d7c4cd82c90aee05d23b4c565001d089e113830e8ebf1b4471b83bb1a6d1c764df82868d4b016c2af8d648d2b0bac544461787823b9426545cf999e1ef229bcb2b14e9118658888e286172a4401b41eb88a20f0c2e78837168a3cbc6d9413d8c2e2ca202dc8830d4a058c09e805b03d61d7c31886a502c618bc444855f04da0c0461d8ae483d71a940b1813d00b622443178dc7185e157c3018a250ba6175447986951bde114c3a6409598fe079202dc6a502c604f418581eb012a016c424881d110221bc3af888f0cd229d42708c990bba157c1c3881516c50c5e2ee87f10f56133c2a186db059a331204ac88100b6212409e86a502c60c2c0f5875f0692223c33484e1012a3262185c05b10ae290c448429d85322df20cec26d050502562af831680b7220409e86a502c60c2c02d88910cd215ac0ce886f01722a1c63482510fbe10c4288847b06d60db461687810faa050c14780771aaa14dc5fa87d7034a0254230419d88621f7c288859f08f60d9c6168075150e067414e801709422d2c63a83a11b5e0d7c019842c86570dac4f0419d833a0c5a02dc30b110204f435281630faa07ac4478cdf09c22994543856b06561c744378c690172050c02d870f0f661f5c37584231572208a195c36b0656164238ec349150e0a646c98317030e30f2185ca870fbe1f544408431027a1a940b182a112ea1e94445889110de0c2c2888c2d18d2223c23d84e119be0dac53283470076289438e8769122928962cc81aa92eb220409e87a5111622441858511111e1384521885b06921fd43f9ca7910c106762a7819c8f4b1a940b1875f92ea222a345c3050df114de21187f307a50676512819c862f2b5c14c8bc283d71bfc34581eb1c6d04f635281630a6e04f44418881110e3a7c4458891086230bc28887e1062e1fc45d98b14862f10c43ef8a87185a271c03a818704da0674143886f0fd62b546348d5514610b0609f8546833f215c40e87f10a961ba418b8674833b09b4534413d858214dc35281630dfe0c3c2ee822715be04f446788d10c622c0c43b8a75103a2a1c5b88592827b0b0435281630dfe0c3c1138adf0bba1b0c29b82a111123494440888b139221bc4788251103a20943ff875f150e1cac4f78571146a1e946748861033e06743de813d0f392dc60c3826d060227bc69189a1950a30ea187cccd0da90b0629b86a502c6220c4408887111e222c187889113420e1c1608b6396c600da4d0c88b09c2222464c8d25134201725b1c30516452d7676d8b23164b00dc1c3c38704ea035c6594b2381aa2a94548c0310a5a03dc548462d8942362a07bc3c301ed0e1e32e81df070e15941e185da858314ac66c83c10cb6252c7728ef9099a051431682c10bad2c562a884310fc20db43f8881d10ae34ac0968d0f15d71d0c6358736943f051431645378d4a058c29b897b8e0a287c69845378cd21a940b1897b0a6e220c4408887111e22446e889c314860bac6e3826d07822bac69b80d716f60b12575c3c10ca62aa44a5800e8a6f25ec352816315d614ec29b812b025e04c4589c26d050a36ac1454aeb92f619a4352816311062204443888f112237444e18a4305d618bc6e3826d07062b9625d8aa9001d2b4e37386e305d618bc25d4aa98aca355a538c29b0942315a4bdc6a502c625d6713870312f6383c3818e2712bf3b5437c491592be222234ac3c312e90cbe71288b282c7058c44641ab8abe31020b1c87f0356156448a86950026220419780931d3e22242cf8aa902c51a5600985050a5614b42ac854f1106220474f8889006e085c34a888f0dfe2b4a34ac55d0d2a0b4c27086c9109221343ea87df0fea29945de847b04fe00ec47e4915922a2204197830b1d3d24562ac80130a5614b42a78e9f111229c401b41ab90fe22044418ae5012624545728013111614dc58a8299100210c4282889105e23e0c42b885b0fbe1fd455485ab185a11ec430807506ce050c14482850a96061c34f8271083e35cc007888706ae0e740d5858695cb24540098aeb15ca220a581c6ff13912b9621885050a5614b437f888b006e369c692888915ca27bc437886104a21f841b6836b16061a2c16687bd0f561f7c5438bbd121e01e403b8bf49607221c2ef863108621f8453a836b103a208c3ff876b0fea28d42b882691766342a575c88f1106004c2828ae989c210c43c18849109a1f543ef876b0fea337c532843b04d2099c5d985470e1e050c3a7806095cb16ac4e482990d7e1bc401b84a103260a241418271011d290664a8782922b) (q (ReplayFast.packedGroup 6 0x161a163c52d0a5600dc0298e830de20d8409f8235195a0b1c13a804705150b1e22280530f4e12741b08cad1056349c4e2413f8d9e0b1a09cc5450a8e04fc09c8b9c80a7022c029888c869f0c1c145405380a61bb41d6862f08ae129456f8ad50d4e3dbc419883907ae24b42c88327069e1ecc3e0862707fa1fda313c80f188e16dc44442c7888a11ac656849d10560b1a1d6c4ef0daa1b641d682130c4d014e296852b006e022c02984ef10bd2b5662386a71066264455ec6c5111d014e296852b00a600da558c33b1721267e1eb83d10a89182646e855311a9014e304885315623a1402985271a06022c1838285133e0a7a558c00b00121114656804b14911826304852d15620d1c7428b891a262c9c36d8ab995be3dba558c609088a32b43118f5b020a2c9c1d286db188e2b7c3538833157a223a42fc3071f091cf62d6873c8e9300941ae86228c1314b42958609006d1a6e3868e0a8c13022c30483031f09188e222846b1a3232b2304c609088a1b6c71b82df05c20d7442f869a8c13188c59383030a5a14ac30483ad078e38dc69b8749001d0eb6222835d07c60eb4265460980160d5434d83ad126d048630481209557353c26284c7077603245b58f62952f04a437e4a918abe084248cc65b0782252c48c4a3b888a319a51ac28b030e272a4a9c5d704061a3246bc70d1b4d1fa61c38e10897b385418084bc8f8f022c38686c0897b09b472d8c7f0cb2195c25e417b8ac605ec2c2476992de00a436d820f0b09193e32786a68e9309cc01b81db1db60b0a365c72319311a1e5938c188ce3321c36c407f80fe19c2185c0d303d50aee4c8868684b3236c46985e511cd02be0f383c703d600946de406d8d6601b464286228117111451a86ff0e0602bc2938c250922254c045808d1bce18046ee8037186630dc59d8239188e235c6218e6b100a223c2678347059a221c36588490ffe2ac2057ca350e061bfc222849b0576096405786b31caa0c2c1a384ed1202133c4458a93111d13b6641832e861702bc72a8a350d660a6c38182bb1ca2111412c8c370302126c7358a3b073e002c5c840af946a1bfc38182bb088a394412c8c370616126c35f8a970a5a1bc437680ff015e13b41aa806d001e30ec2e28f9d099e222c447834715251af632488670f7a21da276c4711cd609c40238284815f13b41aa8395001e019c05744ed888a11ac23887e900ce1da215dc49b0f8e167c1b08e551b4213b212cc49b146a1c0c37f844505760a6c35e834706aa0964234846f099e222c4478adf152109661808ad704da15a40b6816904b10aee51a87030dfe188c728849b088a1afc036846b152e14ac29686f1096600dc5c686bd0576223a35ec9a10936111473542bb89361afc72884450c4601b423584cf0d7a212454387491c2a11c456f806703020b9400782bb05061a7c1a283671a4a164254bc0011cb62b5c6c9816919a12a4e74f8a919436221a51dca3b088a28d437f830b05ca1c0c2388e6b105630ec26685cb0b8a174437e8215060e0982185c301070e0f9466c830a951314ac29686f1006e064c144828304e220fa48cc4451231269e3ff89a6923314ac32d83c1123213342b28eec81ff051c07f810308dd2a162af8df691af28ec01384451cfa235c6e08eff1cd528ee22289891c2a28ea52bc4cd15263702276c445093631141b08df709da35242168398946b28d46d38a570df233647074a579b4e0c247538f470de928d651a852b0df20c0451a852b0002259251aca351c9a198c70786f4946b2ab45e78445146a295c24d8bd90d72188c0368e6a858f349c1634a57888a13bc36c8c851a4e11ca51acc3b17b22a12409c8131159287e1f3842c940f08d43674a058062003c13a809493c32aac3714095812a0b2a304c1d90c1217524eecb7b15ee26fe0128b7893370754164450387ba140a4bdc41507da133406b8e1314ad24e648a80369257340c14249158532245238ec2730cbe0b0c165820d17291bee3af82c28ae72c3c71185728d9f09d44ee43b79c462fba1c1cb470dcd09661458d030595074649281db03a20edc00742118b0e08442c140f780b603541c18aa5001d016e018803301ed004e02d844b02ea149c00984951e76121c1ba837319a61bfc3818db70d9e00dc1818b3b070626f4007827307da36cc24a825912ea364c00c86b317e51b3e019892b060a2c8c73e46c186021be2187cde311210966042829b0e3a2faa0e0c259032607020bac175061d0fb62b18d9687bb281c164417580b612540ba85a50d7e25ec225826d1aca395436083ed137e217c1ba8373001e38fc0b682c313c22dec24184c51b660f1c1ee8bf287db09b422585610ac60fb2360c26d00b6112c1f28aa907db180437d800e84671a4c344823304b90f961398c34865f0e841cf83e508590c3e6e6805b04c712544ba417580b612540ba89751b9905d602d849502e901ce0838072844f0a6459b41eb899a370c263417582ea07ac38484ff00b62f9c197822704c614144488c47037624e4447426384da112c76084870c020dd40468e3f006e076c0ca82c304c60902113c2990d8107ae0ba81eb00b6112c42f8495044e07ac0ba84ff00b6112c1368ad712ea266c53b82fd13c2120c448805b14ee1494282801908962b5c36789bf0d660c3c1f4839b07da34e24f0cba102d2) (ReplayFast.packedGroup 6 0x34c025888e83731c8c640404b8606012c717417b906620c44c889eb189e3202069c0470026034a07cc36b0c6210c435388331072207c3c8826904ce1c3c47e874f0f6601e403086eb0fa5034e069888c811709b404540d38a4e220c0238881086214143538833107220c449689eb177a01d44448d251d8615640c3879104ca0d3a045c6a31c26281c145407191161a9c41d87f5106227ac41c892d103e20cc4dc8adf110222246928917110e220c34b85930b6a0cac3b38bb306da2ef412787391afe1cdc03d870e80a71b6434386d48097247c25a8936808f012c0298651008e1ebc029808b0096012403880d30ca238542788b6b006e10a41e0895281a71114029890100e2011c0258651155600da038c04700961164029404780a6012c70880471c2a12cc434404780a6369c296804b00a601c41aa81c10292268c07c82e502f6111402381b91005011e045804b00a614b40388355038207e4328844516d600a43708b9b1ef6003c237869f008e034a0e0c85310e62b2c007417b83f21a0c12b86e10052003c4398149037101c6025805300e2385425988691c2101c670880711b4e014a038ce110de2012c4d180f905ca14b402981f90ca201c40bd8b6b00521b840e98f7b042a157c4ec81808373033440b417b80a603e422284731eb601a41e1880280e3111434182570dc201c4014800f00d211ca07cc52d0a562c94029c0530096268c1b083470116223c44686a7106626e479940538382014c045804b0092111407c84f11c2a06e4312817b0422162c2b0820b001e07a432b84290d1907a61858036837307a407c84cf0116012c4d181b9052909d620884cc83d3014c02584bd01f1073e0f288048383012c02981bd8cb226aa0cac49d18e503e61d6805380a603e41b089a081f3022c02981bd0096166c295852d006e19642828195099e13c470a862504ae162c346817d083e223407c8bb8832b012c2cd8659001600242228195195a01a47ad8625078e162c013842b158205fa069c30701a506f64d08052832b002c02589a301ae34dc13a8303058a26fc1e340f997ca20ea029c52d0a5600dc02983550096196400780f91c2a095c0e783071a8903e60298355001e149c07c883f03270c1c0ca826f051503e60298355001e0aa424e8f9d0096196429589a30606076c0ca871c80a73844295804b088a014c2cd8e131bee161c09e8211093a3854656882b1a4e132c1e3800d02fe14ac70a8445195a20ac26583c7001a012c07c81e90cb20c1c4ec40f990562712029c4450096014c259808b0092149c70a89a301f2223412b84cf0cb20704183816b0326276441f8b4f039e082409c81bd001e1a3434f8385068907065dc81b9857620ca0b5c297002e070207cc1b900a5034e09c857e80a7012c29589a30116111423586230e9232b424e80231a4e03e426583c7001a27140f4888d0cb2223c444830713b22ee4419899108da1794443404b82d6012c2e580530116111435e80d315e11af6045816b00961b2c029416b8096172c0048053088a13bc0b58b770c4f19744d54243802e34d2025c0530a5614b401b808b0096235a120c5ef1115012e045888d0b9630ec295852d006e0c1c138808b0a4e014c025836109de214c2828347088a1a9c41e872b04820a7c1428d030996171436d82cd0486174635e88d084871a9c5d786268483012c1b080530b9614ac29680370cba149c27788530d4e20f43958c3b1b4e0c1c1388505068e11147b98a890326132c14685d10b8a090436d8243059a1c5449188668e2b1a9c313cd1d107a1cac41d87f511163ca443045cb80a6012c1aa84451005012e3f480530096189c22287c70e2a034e32d803701a613342e58c3a8f8f014c02586271c2a1f1c0008a910c4e1114029808b09de133c3f4862f0fee0d9c3f28803986e003a3fbc295106620e44c8892d0b221544468882111a91fa6045862709de012c57847c780a6189c277891916b91cf601983c11b811c5602984ef01161b2e32e8af08c4f0eb4025c08b0096014c46b8e108b77168c7234139860e39ba025c52d0a56149c029808b088a13bc3978caf093a1fa47ad83c30096157c51781050661012e5588db50e7a30dc02586a30b96171436d86d5020a0b8c3788f7f006d012e025800e80a7022c44680530b760d841a38ab880a716ec1b0813900a6111427784c7098a2bd438a803300463d122ddc08b111a014c1d684ef099e1b2c447441188220cec0f543d79cfa2a5a1d6c445196228ea163c303135107460e88cbe827f18c410d81cd0b7504e609c84ef00a61f1a09cc44500a6131c06784c5124a188c77f8e5a80a7022c446813f1c2a07b427784cf0a5a14ac2828053006e085c3538833107626443fa8c9911c604e44364053827e13bc25984cf00a60d84222849d08e2019c3538833107226444968c9910060d9c6198bd5001d06e61808b8c827f014c1b08cad088a1e9c24e882b09960e940dc813f111e222c44485e10d4e1564570413f80a638440dc808b0e1a0d84181813f04721bda0dcc44500a60d8465687a7093a20ac26585270a56022c74186f10dda0b1c1d683c70ac21a8c44588891c2206e40c986310ab2061c5d7899c875b187c7aa41b9888a0d8465687a7093a20ac265869f009628bc3a4883f00460f1c00681e90512090414f81b90366))) (q (q (ReplayFast.packedGroup 6 0xd2c03d8ce881a7220c045804901ee007400081c901a6157c305858306be27e437780470abe000418f88810c16160c1af8c3b06ae15e41a38d5d099e0cc43b485c3006e032408086a103d204cc14181791ced034e00e8e6d0116012435380d3107224b407b81c90c5e00040b9837703f2221c79a862f074e011c674818713ce0a2c0078083094606dc6da82e7073106de0f381b71ead07e600e803682e71a9c41c892d086205cc1b38e9f0b2107a661d800e8393012400e890c82e7353c56887e481ef022c00e804902e60c0466c80f7006d070637e8cbb0df105ce045801d009205ca0dec65b037a1bd20b9c30104da33645b38173006e247c1dd80d5099106f61e0894b1dca3be454686cd01f307642eb408b811600740248047037a03e40b141bd8d4e034c0de808b03d106f6023808b003a012407cce5b060209b437c870d0cae00dc06a89dd01aa0c14162408b911a022c02480f91266222a07cc049003a03640de408b8116220a057c0ed154d022e07c8049003a07e406981c9111101ee218883312fe2f0441d87f5106227ac4dc89b10a26139413f80af177a022c0e0807b1afe1c3a0e4c4a507e610c435388311066203c41e872b0ab218c441c892d121e0cac43f872d04d2099c632826904ce1c4c00387790f9228a40e482a517da063a0fcc669037b198c486413f907a1cac419897f009620f4395813b15b602ba07cc8831112007418086690092396c31786a7107224b4195881f106227ac419897f0cc60fcc20a826d121e061c6c9828b051a01d406981bd177a04fc2b580f903f224f4437413f8d4e20e4496890f103e20cc4dc8917110e29d410d8d7f027e23ea0dcc6a3037213320e8c20503c9070629e831681f3168c07c41bd8d5620f4395883b0fea20c44f5826d0602144c09d827f177a133c03a811b1df20a2c18e82cd02cd06e606b8e1282f7093c2f18672827f1dcc0e840f98dfa105407c84cf123e29cc232834712f503e649284c91c2615cc067896e815f20ec3fa883113d6144c5de81110a9500760238013111a01243138049037a222c3538889006a00c402480f9027e112c18389ab137a276c6e08af51b6a0e943178001003a085c0238833107220ec407892d0fea05ec2ac85930b220d9c4b980af010a0c941ce8019033221fc3bf85bf0bc6072c0c787790efa1e6c1b783f70806303c2a2417b966216dc26185dd1c26160a09fc01d110503e602481bd01f20c0c02489ac81f30c0c02483870542007410b8031006a06e472d826d0df218bc4de823902f60b2c6c9828b0d9e0b3436882e105be0a34703800f029a1aac4198839107a203c40f892d0e5603e42258b39010a13141f6854f1112222c14f83a50b2606640c787790f0e207c44389170d2e093c09f40f9842e00c401a88b911763dcc7c58875028204ec0e0401d809206f400e409f8abe101a00ec0490c4e0072045c6a7106625fc653873703fe07ec5314071929e05f4014401d9116011c23b80d30116058c00e856b042e01c444484310d4e20c44f5883b0fea20e4496881f0ab218c454c8963065607e423e8bb301f101c6023847701a610c40b186a7106227ac41c892d103e15ac0248001042e226c2ac8631121e2a644b1832b030e0d9c0fc847d00ea0c1c4d58031006a011c0c9828b0eb21a7c1388dc1076e36d477f8ad909460e6200ec0490c4e0072025c04b11f50076445888901a6011c23b808b02c6129423b86a7107224b42188adf106227ac4b1821700e2144c39087c9003a21fa045c88d013e012467882390c5e034c045888b0d4e20f43958303070e0a8423b8217006200d436f820b0a26143c01787a304da201417d82cb059a3dcc47f420b8d4e20e440f892d065610c441889eb0ad6085c2ac896303f3144c39088fb0f6e1bac6ae853d1732303a0e0ca75159a178c5ce408b81a610c4353883113d6027c181847d00ea00c401a87590115027e181838708ee00c401a8adf0d4e20e449681c10c5e26f411c86cf0b220d9c1368d9305160b2c0478f730142027c2d6832e83a31a9c41e872b1072207c6bd858102ed070602489aa83731964498401d8c621a9c4198839101e24b454c832b08f228a43c881cb003905ee0e882c7123d012e074873912220b3c18d40499c22011c293804b00920e1c0b181b9008e149c024838702c61a9c02385050a4e085c024838702c6012c069817b10662644611888e82f71a9c7b08a83106620c441d817b12fe27ac3fa836d14ca2ef413f81c08097012402580d303f201240238505070e149c0b1820b11060d9c18386a710761fd441e872b106227ac41c881f177a01d40c9836d046e0a5412b888a852b0a347348bae84af2ecc10b825711f62bbc541814309be303c39c82cf0645095e03a813b05de01e42a5832110c219bc3368ad911e108de21886a7106227ac01c843d001e1f4c1a387e484171a9c41889eb189e220a0fcc049070e21fa0e0c43d15dd034e02388808097197438082368093011c00980470382149c025816301a6012432c888103d22ee4355828d02d62a2458341e99066264444784e11f2d070642380d280972234293888301a6149c024852d00962ee4355828d098205ac544404b808e141406986691102085c4198831107625fc4f587f5189e2ef402584e119be15142a3899f07ee109408889048097) (ReplayFast.packedGroup 6 0x25bc71c45cb9c6a2c643108bb4809f09b418086c10dee106c73e86631c1608e440282cb05c2013c06d41c39112222c0e188868b4f2184147886e8ab714bc6ec41dd8a7a07742ad42338cb6367a0b1c05302c608ca1dbcd4b11550e360c3872484671b5c50185ca84631c9445c41b38b4a1c141188d3114be06cc36f8dcc8367297c382823104661ae42508495071a34c430e86050bba06cc4488001161209741db86230c9a0c24317867919c614144438adf0b4e224c44b84d10c21169e56f8885110213442fb438d8e0a259202bc057001d08c6119861d0e0a186433d838d0dee08c42d3825c871b1c142d3838c8c331c1435d82990c31193637b81310de9186638281b304660e3458683b7147e1864311c03702e619644a046198c3a2c6436f860515be186c07e891f087e133c2ee89c50612338c37b85050c5e19e4443861190fe17de00c82e7110622244428bcd0fc21fec1b3871117050ede3488932871b08cc38286b90c3a2c6448f843f099e2f2424a88cd11220edc6e64087810e003a119c7050daa1b5c35c82330936004c2e542338e0a042401384f707ce08cc1fa82e283671c142cc8615071a1aec36a86d70212083401483eb07ce2c140d98232871b18542cc87050d261ae436a86d705560424014838d041e2c121d9c5df14ea206c4078949038a20744d886ad104a1cac40c8979111a21fc1d982eb04da094416182cd148a1ef444188610fd62faa1d9c5df14ea0ecc40c413d8b3604f22fac235032d17ae17682ef059e293a2f2cda91b4e2be401b45e391062eec2888587800222422c0c5810b0d172e36a8bdf0dad05fe2b1817e8b87097434645b788aa0fb22d6c6ff0df21bdc73e8597883605ca2c3c55f0c16259c36a81090052083c62c45818c221b5449d83eb070915fe24d8a848af31e5420a85d480c72cfc07d8aa48077025c04c803b00c515ce1b988ee8adb1a742ea84150bb1156e34e844d08960f8e2ea85db07c60f1229ec44f089a003a29dc2fd197114d62a8834b069a2a1c21989c70c6e273c3b586e302ae21543c7880f18de129c02283fd0e2e1e243e283af0bbe12fc4a48a1712a1066e2f9819a87eb098c00984fb13921b4437f84cf119a18b444883b7828a218444281430a8e09b41db427f84fe151406083f50f3113c6278801280d301a4007452d96a20b02228c451130514ae0f08a1085ef193417b86e48a4f1354289cc271691143e2ad8bf689cb1124223800f0d3a130e1b085ba897b04c457d40c98192132a25ac8af09b62322256c6bf1caa105a23ccce512c233b2232c76f1085116600b8bf9010a209c0928dae8823000420885d50ba637e40138df488230004306860f1bea37e42ed44079c2a17d2201c2cd0eda213466143ff8b4626da06fc0df0292042a1f7c49b0e5d0ef620b832e876f1fbc3f6878f12f232aa1d4c5ef16910e9e5a988a8873313a42f586c4870f267c22e43858c16157c61f437799da146c5ee43718c2a29321a9c8b309c223aa0b1cb2702c5046608c86e2869f264c35343459c5611ba198c3a90c8616da01fc99112fe10cc66186c508ba07fc07783d90e3e00843aa87b700c2000c01f856c862f000c01e84ad18de0ffc1d7430b8046140217dc8bf09aa22d2173cc2100020516173814511490b9e0a28b2e85ab29e443242c78286218a160cc7f1b5a0b1215dc49112e9095e139899a848f17c44ae423788e2110c644420b89ae0b02102c32706dd066e4ab86731afe07d40cd877483f322a426888c283d72d6446584d11161079e1ae84748393134473f41bf825e05ca0dec8af1c32051422f41b98d3e1a841a2413f86a600dc1b8813e836f0dcc1b881738a6a000429d416387de13f20a2c433086222d209fc427073904064638ce1117503de35380e989a2012e283804a81a7091c1768834809720cc418883b12fe27ac3fa8a7319fe15141a385f68093115c0094047912e000602380130002223200ec0d503d50006000844b0092012c0698741167600741ba8973049a2b3a03dc6190d19007606980490002012c3a08b3b003a112c578807b008e1a9c41989910e65034e00e804b00920c0472d86f90117195c386401d80920004025808b01a6112c6198033003a03a45048e0d077a003a074c00106ea012a069c44b1cb609b420a81b88117012c000804901160f040de837511e9022e0258001009224cc019844b0116295c1d286a71066222c4078889122e1dfa045c04915be012c00083f3089611dc25283011cb61be43178415098a247c36888051aca1a9c0e281d5106615a440783251112202c1b787b90f2e28a2025c01d006e0c240008b3b0c5e007401b808d12e60d9c3538839125a0dcc79a85970515000602380f702c603dc04580490002012c32d8cd90dea1c3403d869d102a1774327888e80f70f0432d80470e7a24042668145019a2dac6fd404b8092007404580011cda0702000c08b01a600042af860b1029000604580f701a6011c440888310fe012400e83a711160e9c32d83c10dfa1a9c0008033110e3a7c025828d05262ebc430801705aa06fc772828113a21332025c431106625fc5e0883d0e5620ec3fa8839125a196c37e82eb07e603a402585dd0be6205434e873d120200e42678a7304fe0d2c379404b886220cc4bf8bc1107a1cac41c892d1372086c664813f0096)) (q (ReplayFast.packedGroup 6 0x2484371885710b61f7c3fa82d50a8e151423d841f06ce0e741a3845d058d0d7e2af831f0c16071c2c1879506be0d5c01a8d110b2908de1368237074620ac21482c101b61e922e4c5c90751034e3f887f90fbe1cac67f807919c2034c51845c9934e21222d6c06708dd15fe56b826d1082032c0f085950ada15fa094c129001116562ea85d9082a0f122bfc9bf0af738fc1614577803205fa29dc59f06c226340518bf087af0a6c1eb45378f86151a29ac26d1552111456b8c371e2e3bb406d84cb192200dc4a68adc8a4709b40428beb14a215d40f08e3f03ba250c20985da8a3f147c1ee84c70996104c01b451f81aa249a28ec6a108d5144e41582c08a07301c683417f86c2167c24d83a3073e102c0bf44fb804e187c6cd42199aea364410c41358c7604d2276c0551491139e53a88511a3d0a9e32b895e80f310e428e807908f908a616d84e7132904462ca82290b2103ae28384d5106620c441d899113d61fd436481ff0f1e10e423e80eb0a8e1e44254811100861cdc1538e72895b136c01f446d8a46357a230c90714cd1166347888688a7114c093800888a73dc4093800a889f15142a383d5145511264eb864b196d10b628f8d68882313946fb4407893e35d20bfc36107d210b44db858b004e05fa1edc50b09a210cc68388570faa14d422e43d7893e1afa1ccc3db1ae1011e28a8509008e228a18bc3510f6a1092015c4330952129c18b80c100560eba1bec4eb07321cdc1be86470dc90ec6559891286b718fc53741138a2e044c2a3403f92fe00fc6604353852e125c22c434f891e37da1a4c087018a015a0cdc0cb0d45007e00f819a809f000402743339e6a39e2198c1b30b590b9679a8f5c84e304ac1eb426f8ab20cc2129c26f0aed089e0688a04843314f47b541e98a7a180206dc26d0a75032e22380da801f032c00740c5818a003a068c0d1001d0196032800e80cf019c007405580aa003a06dc449001d0146028800e807300e4007400b8016036a004c00901b5023e004808e83bb0dd424b848a822f122c24485310a5e077206fc4d104a5035e21984d907a227ea031c035006205cc313404d8bba180c30580d7009a018c2d780df03d6045c45888a7114a1b14283884d0fea0d2453c8862822f178c08b41e39196141c45f411783d62af4447888b03d6051442687f50a8a10846c688490faa117442687f5133e151c22f88430ede1f7c44282d50a2612a4670843d08761cc41d7811700fa1d743e441758e12089a06fc04d092a0a72031c04d0b4213942bf404d8c06182c026806300df1c245ec406380de182c06b804d1916180c2ee855f01be232c3698ec915ae118440c89791a3e1b9445f82eb00c614f206fc06f01ae180c2ee888b110a30bc43788810a6e34f2037c891009b182c06b817509f6322c2af806f1b1a167c24a81e917de0d5c00782710d46013402a805114a21ad46d381970516279c1808149069d01be6c6801901ae05d403781e901be078a0f4c4551865078e2cf860f0c06157c5f784ed006a196c5c981e30dfa176c2088db50741037e2cf806f02ea035c301855f060216dc5f784ed095a3982037c17501ae322c305860303d214f46c6859f00de0c04031406f889e01bc00c842f09f6177417280df00660fa41d18347043109de0a1886c843307ac4478f9508da212442787d50e56117440941e98abe1a8c61b8271001e07a42cf8bee83d315ec19986bf04ee12220bacc8b0abe05d46ca8443092209bc138882f06b6003a0bacd8d0b3e126c1b08019191215fa06bc0010c16180c06b817503d2177432741e9876223aa0bac0010c06035c307855f043223840ba844506a630cc0f442198432004c44642198c1e035c70a84450002182c62285dd04310ec6353883112f2286210cc8e711d2086444f40cd819a003a1c1cbaf14250d4e22283c306b6101a1a7c2e50215035e06b84530025035e30180d70a0a17742648453069e23844578a39108625e400089a511d10d3e22984c90002182c06b85051916177428183b107060d4c1a743b1819e0b342958505019e00042ee83b11122185c37384cf13e9140e64580cf05d6140c16689d28a0713242ee8ca088a7322c067860f08a51326305888e88a7111470a84cb078610fe6f7874c8763033c136853b006e2db417f8109059617240648d371df5035e64580cf01ae2a9429581091dd6132206bcc8b019e11446f7860f0c163c5c06b800f087e041c229850281af3c5c77283c1099a03f406b80290762003a2fbc50b1d4515762ae876a8aeb1a7c143816914a103ce02c8c9a81d703ac07985468247110c042829b04da23bc091838b13e111a60a382df123a2f5a0a3c6d909f22da2091c285015a02ac091806b028d00863d987b70f0a1d0c387802112a214342208c1487df111470a846b08de3a141ae88ec8767126c54f4395890e323c0544201802608041f74363820a15d2100c36308d208021b1c4ef088a17dc24f846b18ba3a1403580d5028e0d8c042839486c70ecc27784450bee127c2358c5d00d60d8c4678067068e000446f81b31172144456f8ea310ae1ffc2b785dd0e9238e22fbc49b0bed0ece1d986118366222a2fbc4ef088a27b22c3c56115ad0ece24d83b2872b0a6c35f839501590ece150858709de11142358e85019e0d8c3198887076625d4437436386c6) (ReplayFast.packedGroup 6 0x210c1d440b98092178c0008885086613840a887ef017105461668001110a1e3c25480b1138a3e5205cc5e309c229e405c4117822e012402e8001110a330c42687f50bc6138442487df0faa220c2cf8600822f027c4458e9f00920004442805d0bc610cc66188430e5a10cc2708cc310861dbc2548045094e21343fa88490faa212c54e845f08ba18744cf80e3021e0ca40ba87390e9e1d8c3e087430e1e1c741d7863505da056204fcd830091017602484951b06125402e809f12ea02ce0248001110a10cc05988491096213442787d5103e1fd4395888b09c221844378887028609442f784e90a9a08ac33940b396920904443405d80922f44381888b053627c424c8085013e18b402e8523135e02ac1c581170dda122a02ec0490e060004442843309c2349456f80a508b2212442588430afa1ffc40f88110ede108c33986490ae2286c0fa8a7510f2352c02e81510a1a12a450b80bb016616f204fcd8d0421013622e804d013d084638480490002221421984e108ae1b0c38a826d060214b413180190b3e125416384030d3a08441a3845d0faa212464c440380920c041368001110a13841f68ad703d215842828ba31e0a015c14580b1046a31bc20188048e2b1c24445826309c23e5c427872b1f2a21bc5f488608e132c34024417588662124421884d0faa1dbc3fa845f095229e45d9803d00c101264488049110a05d438484e10a162eac43f871f10aa216c3fa87148e3f09b437386e305d618bc6e384bb0c0628942af874d0baa23cc02a81df00a22c4a384c89100922214285817509c2221c39784eb128e2e1c48885a51122142c391871f0c97192c384472f909a1fd453c8a7110c11c7e448850b09c21c7a391c8910a161384371871f90b61fd42c487f282eb1b0c18786c308ae05d403f471d807a039406047158a8e050c25642c780020b1a08cc7dd0fbe25fc42b8a7308be0d2c08c471181a20b1226cc34d09b229ca384c42d025a23ea369cb6b03b21b4a1fdc3fb1681028e24d80a28e0b1c4c62643358ac20cd42c146f98f0e23ea377c0fb08a51b4e2eb8eed0782036c01b46318a22141c44882578002221206ec4f7163213bc71b80dd04ad16561b085951591173e34e846e898316a421583a286ff01ac0818b6e824b10a41d040218c621dfc6a585b50ce600841bf40ad882e06fc0b98125015908ae1478a790982201c41a82d9122208ac63b44c18b9e1b1a153c70305421304153462981f6036a306c49b04da210422182e5186e0dd40f48f050a7200c417f86d2873f110c2488555105e1402108c2110b060e8c1cf8a0f0c510e7e2c183a3073e183462446eb9caa102a1b2c7b106c91b8613181b302fe01fa2bbcd8d0aed0a9e43f8e27054e1bd2260c301155a130409786d382562c4a344c6030b3a174c2048688837306e46f7422d806a00c40b9415982ae056411646cf982a312c10546cb9e6a3c14528440b86c20e7c1d1840b1a9232246fb453b8c5e18dc484889081470d843f18c450b3e322423a84e5014505fe15d81b302fe14ec00c46c59e6a0a2a336c5a318c219644b7866c8d7f14bc41645c3806a195c2e1430b804e0c2a35ece91135114ee29d817e8147028c00c46b98b3626121ffc3610abe0ffc1c242899f06224213ac13b0e7104c62728976819309b4064803680b7111453b82751ca50076098801d088a016c1e1856514b238540ec8e8d04263272098c01d001a0354018826d01930bfc04a40a588b21b1200ec0d5003a26246f782ff18fd007600e8def088a04c4097823b0192296200ec4451bde00cc00e8131047629641e3802501aa0b2c1138165088a0354742846b08e604bc0988d91014a0a22356c8e71466234a064c0d5058a31fc1dd8aa5019200a221fc3ed087e089a34ac287050a061c34a4697917a3a9428380011191100625784ab0802135c39d4693910610e44424581912a16842c0469191a206cc46a43e1932e0f842bc43e38bb6104c1f1468f88b22a8a343c8c709b622b2341c6f70dea3b5c5d1467b96122e8a129c29704a519e64b48a7c8cdb26140be8b188b2b1a742b185610b29198e26888a4818f07840ec80d1018e0ee4014465b806615ea274c4e9177d1966247836109ca20ba327c69d0a7a05742c2464d89ca1e9a323c00f00510dee1bd848c8a3b3cd41aa851c81ff110c24f8bfb1536049407f463f86aa11aa31dccc70a8d189e4638cc31159188e2af8f488c431414257461f86aa35d4238461d884214242a2461986520eba06fc50d01bd155e2ab82670e5916f62a9873f0e761e2c38b8329180616f431a81cc843b087436a40c99dca042408280c90786015a2cac06708e115e600685670b29147e107810500510ef67728eed0996307c28f407f80fe0ef43848c0a877b01fc44883bd0026223c4458881110622146f488891a0227cc69e43bd80260b1e2cf804d0abe0b1a197c8c509b622aa16bcd11006a1e52163c5790b0901fe44880131b9a0b1c6c6859f0c1e06ec24a8b7f1816006430c8a871112222c13685590b220d9c1de848b049a0e84197827b083e109c71b82c30f6216142ee807f05ad186642b86e30a16231442b8b4311090b1e448859f0026183c0dd8d8d058e220430bc4d11109183e2af831f0c1615e63d885830af21762300ca73068e15140168c4e858f23340a280190dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x16bc0a2826d05d60bfc17e89e9006e215c42a885910ba222c1f9878f103e18dc44080bb000e12a425783cd09ba198c0fc83af09ce1f041234007910202ec31b83f305d616bc0588149038a0ad400384a7099e198c36d85dd09cd05262b6891d0591001e5438881000e02ee43b83db10e9001e1288c6914ea0f3c1d787c90f2e001c05d88fb03161d2a085c0d10042004c13685b70b02183c3a6855f0c161acc65a828700a20d0419b838481a3008400980d10216167c307410b809e1b84068c4770366004c44280d11a4a2b7c02788910a16042c0a6888109a210cc371885710aa2a1c3b5878f18de129c0228887139a0ff419687048217034402784950042004c29e81e915ae26642b481b70a720ce4477840d1c81034624a81b30042004c085814915ae0f942b281e91e0a0b941ba818300620bfc0688b12830700dc29c86ff1b4d05260d984990a7a07840c78e3f07c209cc13186648217184c48e818502161a7429e844d03c205bc59f8e3f100a0a041ba848b17020f8a085c91d120609b456b83e50aca171c00782c8810f1594365402185322cd402486c307ea004c1318021043a25d4358826d0216021c3a685b70992157c59e8050810f0124316810b1a0601d41fa801304c6008410e89750d6222040d9891505322214136814905d620045b382c504be060c71b891d07260e5c19f8823006e0ee40434149912227a423c885710b622ec3fa82828217012431683f504c6004c4668021043a25d43588885110210cc44881b3122a0a64136828505d60bfc4f489390292215c42a87d50f1e0afc19f8903123a185c22f84a900b202c4085433f8db60b7c71b8d150306109c1da839310450afe36184c90abe0afc2c142638dfe08740274049911e00f4440402184da221444881b31a4a13fc010829d04c616842db88cd0a6605147518049115622941bb8075071a29a2024c85b0fea21543c788570fbe1f5448a888509a212a4253845d0a8a02c41d28347083e18b4064804907121072010c1b3110a2244285833f115222b445583a714b61c9425f8aed10ae215442c821b049e1ffc3c7880f103e35fc010433f9122221428581b31a4a1b8c42b885b0fea222c141c89109a2142c14c862d0b562a2c2a382d50e620f6c433420989a2347c42b885b0faa1f7c3fa8a73068e01220f3cadf0412080402788cd036622447518855101e216440f80e304da043c2de804d1c6e059415a82830d6a0a6c2f781e6809b06cc692820104da1b6c2ee804d038a16e446c8a751ca221e2026c04d0585043e006844703360ce4235840708e5038e100804f119a06cc44882091d46216c3fa8859103e2154407878f0a6613fc4428d2504da133c36884f901ba066c2b4833f068611d41ee80c907e6107420f849b12ea222c33a88830c9210e42a485b50952043c0714475910a02c400584a90cb610e40e288bb1172252445b4209840209b423a8b1909f2037416f819b0dae15a410482c90cb6002a23ac1b3179e09b436a8671164e11d2027c1b30dfe013a23ac49b08ea17be6c88d750b7b15a40cd45958c961b8a163cb19058d113e31c8dde87ef151423d83f7089d15f6301855f1591063e2b38d8682ab28f4002c18f02aa0014514457b83320a7c604457985e21f646978b8e8ab7123c5a6452398fe025458d822d135513a623486cd09d113c636d84e993c6076458c41f58ca21c040fa86f68987108c62944a1899e11ac0f544998a7a07842b64415900a396c0ef8ba281bb13e406e441199aa1612201c0fb00110fae1a68cc881c7038c39c42c7819618fc16340b98b4602e21dec067053d0ec6136857b075b1bbc16540c783be07640638037076a202432343ab86ea10721d4c55108920ec21a9c5a30abe10421a8c2c305960b84229427384da08e411e80db05861bbc14541bf8dde0b0a0acc30104da195c2cb81bf025605620b7c27302dd0c1628288cd1c2a0eb2181c5d90baa38cc20a89bc85db158c26142c7819611ac237835d00d200a2120cdef077908ae2a889cb02221c62010c77f04de0eac0104211893a165204dc09b126507d61828303006e195c30289330826175c15a86d682b326646ac828a82a3156c585803717461a2a094c65d1745045e1a982530a79044e41d87f5106225e408940e59a8e32f43fe40c182822a72059c51308de02cc23840b982fa2612059c3eb0a0203f4494409f84da007422283e51d0214d442084f10da6385202ec1e1167e26fc2bc404d82520b22024c54505aa107c5358c4e807b012400088850866138402e85e3017202cc381804d013e21244258843109a1f543ef876f0fea117c254854705aa222c30e803d021e1cc45de8aef10ce17bc10d409f813e02cc35a804900ba02e4000888509c20392026c56b013e02cc35a86b10092017405c85e30002221421984e101ca212406087d5009903966618f97059a09b4180892b138902ce024805d0172178c000888509c2045c14c80b30ad60b1c0608f97054e3262060c43309c2212442187d50fbe1dbc22f845d1112129c254803d07960ca41a8855901ca1f5c3d9876b0ec6099c430888319f60302059c2990092017405c85e309c202cc153887f0e5e1e0a08bc0b913921aec2cf85a5016502e6250809f822e012402e809f0bc6000444284e1059a02e47ca8887138a02c4637876f1116) (ReplayFast.packedGroup 6 0x124445886f0c62169c00c800710fe000444286930d9e00744438e9f00da1eac3d687810fbe2a1c3fa851900f233fc23e83d306d601dc3798bf5049501b6128800710fe39143de82eb059a0b4c44786ff028e0cc2024c0491ca201b4037c0071b9901b672680498366012202dc14104e9014620084d30955013e0af81d080431be40e6401d8936167c205400986520f2c13f400784da001c0048001088a007429a874d09de027c187401d8042395414d8009040209b400384450d46126c1f780230c3e00742b18b4d0b3e3bb4289840b05fa016a00ec0070012126c1f7802300420a6c222804f1b2211c400e80510b4a01b200ec0090402223c0008021000e0a6c24d83ef0046013c6c8826d088a1a8c2e784cf014a212c4088471068e05b40b4814d08b207b42a78891003a0a84165823b05160b0c6818485059a083441683670cbe00dc317821713c2145c28a88fb0f0e07342dc89e5119d01460048201111e000401080070536126c1f78023009e364413684450d46173c26780a5108625e472a889105d638fc13d8417090e178c373404f80420a6c003849b001211141f780230c3e3532010c0090402001c00083b2801f008c07d81ce8013002472880068013003c00380090dfe11a4027400980120084007830b00ba0c041368805138a03f422985f505150026010800f054e0c04003826d01ba0c2c028805d138a09c407e800880bb04241744051967e159c0f089548043003c180826300a2008459f8aa501f61d7c02e4021800e003c13680511082098c18080cb0042126c0594051801e0c04003826d00a2066c03780731e0a0ce42aa4073819601cc7b88d0306720272039c523059501be007800704da066c065826306020a1414d851301662bfc23986b506721b0437b82270b2d014600782a7060209b4028828b0326059c58980fb04e20022028c00f04c60a9c180800704da01346c9829b0a26014457f808e80a339f40978e5a809b05941d681668043032c24f85ac801f003c4478021009a001c136819b019606cc728849b03020b1c01180510ad2043c30f812301c5014616f861303b2085435e8260809b003c447800702fe1f8c24d859f0dd50086007888f000e09b406e8021126a110c0514021800e394444888850a160084007888f112206cc037804d00e60144437404d90b2207c42a880f000e09b406e86db009a184c2b3818502dd01ce13682e1056e114c145406f95a63a8a028c02100a2159c29586a502dd0146007888f036622441368ea310aa2164407881f009a0b8402882cb05d6070a028c00704da05b46ca81e6809b2b7c003826d01ba06cc36d8b2700990086007888f03662214448800704da061c0b4816503221a8c2178c55088600840288ad30606215442c85dd123a1e3c40f8b3f0a560a0413c80b1095e0e942ed862f0d2a23943484051911e06cc4488e9d1b9e140c1184021801e001c136888f02d21a8c22180dd0145003e3618021061e00844488885001e29c428588851122116472f88550fde135437182450a6e221426a80f51121003e003800f06ba1b0c00383b30936169414d8e55046d003e00386c3001e15fc34e826d0b4a0ecc728849b07ae395405982ff05fa3a0401b842907421a346fa80f904b9003e00388850bba2dac5a4884312f21834003826d108222442f18ad30dce066c00782eb0b8e0b2a010c6c3000e01bc36180070b320d843f1849b1caa102c5f9842b073d001e024888101a2001c30881b30042004c442804f1122220c03f83db110d001e00980d103660084442800700a2162405d8909112223344458019110218dc37189c100e502ee0108019002606cc44282eb0602224446686e710b61fd4617888100e7082426882d480a3008400980d1017604fc0cb8007021609b42c48019023201cc35182ff163a00dc20783a1073a0cdc0288a0b14a21ad410e413f85fa09ca08cc5c10aca008400385890032034431780130176042c0d98885032e01cc17582ff06022c7401b8891119a103c374839d10ae21741a38a0b0faa1cac36d82cd0392204a039c26d00e60a2a05dc455186d01ce00982730042001c2c4801901a206cc1368d0306a22a9416285cd029238dc35180510f760cdc09f8c891c661ad43604007802603440108885000e159c03986ff0d6622442ba814900ea0bac0a24073800e15942b3869d0042004c13689ef043a01cc05d8f7103060b141708118830701d40688013110a0bac1808891028b11e44414119843a004c27e83e716d20b3401080070d3a159c2b2810b036627bc03980bb00ea282c267801901a2153c0a2888504da0d440a485cd0d6e1bdc1cd8891119a0d9c0c187ab0fe2174440982d5023211f20c1c1b3150e222c29d859081770874136805701fa240c5b484fd056e0af449d828b0bae09cc0cb40078366042c010801301a20514442826d0d46115405d8a5105361acc10e84cf03060bac17f82fd060200dc44888cd13d2215c42a885910b621743ef878f103e1fd425482d516c20dac003888a830709b41458cb5032e240c0ef8d208177004c06884550366014419e83370176052414d86b71caa1acc6f5839b043a00cc50f40bb8026034422a805105fe02ec4f78dea82930084009826d06a206740ef81968177004c44286ff11220344466845500a20c940d9810b0042)) (q (ReplayFast.packedGroup 6 0x424171820d040e026c7048565141a385a02ec0c30a89013e2fc80ea809316a4121400f8092003c32886030abe174c00087950826396a026c4a713fe1f9a007c55f0ca2180c2e9800f0002166c2c282d7035501262cd81aa8063001c0008885117a10e434b88e7174a129a007c6030c45002e013830104da0004007803100920a2c0c9823505860b2c27680fb001501260078035004e0c0400083b1046a08e40ed8d931cb60a3428280491e0a021429e8ad708fe0ce402684a10d1e2ff2026c007004e003c000803506020ec402482391cb60214282888511ce09644358ba51cbe29ea024c00f000200d418083b104720372007c007111a001c13680010602003c024804d1b26022c162828d017605b4351804f085e07140af81d500ea0b0402e829f01060214050894508aa0d14354806f1062396c4f5850508f9022e13680010602003c024804d1b260a3405d816d0d4607140af8075110a049c4a2806f1cb614145d1845500261aa4715883113d62ec2037c007004e18bc32b8c47111a2b7c3548833101e16e4444404f809e01bc4e2404f8602200414b87bb0d82396c317828d04da000402680bb02da07140af8027059a013c046809d014a0054623808a814b1164422409d800e239c46d8e2d11a5022e3548845106623743048e3c809f001c027406f800e0c0440082970f761b0472d826d0002013405d816d02be049c027c08b1289012604a80bf037d003e013830104da0004145804903220254027827109da003c005404f84da0c0401382850516064403781af0362013c4cc8ba302b202c40b9406f8c562d9437d404f800e09b41808285051a009c00088851cb6013c22c8b49109226c402ac6a91119013e03788d48093001c1368301050a0a341458187004e00040cb8adf02ca059c04e82cb059a04ac72d862f0092236c55786ac80932b7c4ce4027860209b4052828b00aa059c4028235032e001c052826d06020a2c02a8167100a08d45b281e5004e008c10180d1009e0714142828d111e06c42c58049111a18bc1b080b281a309b4180828b032e06c4038869d0ac210fc01b86571cb602c6206868c80ab09b418080a5051601540b28235057a025202ac26d06020b2c07d875f000e0294058826d060201540d882cb05160004138809d032e00d434d4055816209b418082cb01f60b340528285051a0a2c447800101a204e40c881a904e20ba4024858b001600dc20d8419068e015424680b900021b7c17380d30d5620cc4c886c90c4e2d6c19740d3800e236c47084b515c622ba068c0b1014a09b418082cb05160004138809d1f26001c13683010d3502c61368301059603ec052828b111e189405880d301c6065c5d1815d19aa162c32780d081c7223c05280b101f6189413683010516064c11e822f0a7a0d942cd868d0b162e6c1bc848881a709b4180828b01a6065c11e80dd845a396a069c26d06020b2c14580010ac6057404e812b082102c607d862501620b341368301050a0a2c09c81b1032206a42c582e9068e034c05c8001110a1b7c5ac82e70d92212442187d50ede11745db84a881a72e8c29e80d186f6121a052c30104da000405283ad05850296052830104da000405f82391cb608b478284810b0d02fe04a81e50046114a052c30104da000405d81db014902ee744809c81671aac4198889101e264400088851932136c34385e1076d029600380a51cb61b04059808d011600da059c88f014a396c1368001060201346c9828d029a01d405986ab106620c44c889eb017e22e417d80ba817f01d40008ce1110902ee03a80010d922adc1668101138a195c09380368167001c000888511b622f45d2869708722ec43ee87df0f1e397c25484a70bda16cc3c889b5008a2852052c00704da0004180804d1b260a3403a850517462234051c001110a1aac41889eb1762220a04fc001110a22c40f58c6e813b0b0c20182ca811f001c386407f9bde1c42039c2471afd01be003862f11ce0a14145828d15e5014e2ea80c70ba501260038f84807b3b942678d5d14ca0d1c02c803d08a237bc02b403d9dca1414259847b06ce1f940dc80568077077c17e89d8802b001c47381990cd221b414988bf0002221421c827703c61aac54188311076135c26984d113d61d843fa8b170a9610943e687cf0ea21cd400a803a803b138c009867f0d55004e4468007800e21fc00e849512ea024c0298457002600f4447801d0092001c37f8c0b0bca058a029c8811ca2014c0378007111e3e54024801d09223b34000888509aa25c4424884f150e1cac35f8ddd00e6174444585510886286c1a3882f08e2187c10c8c6d1e6a0d9c51a4073803a0f5c07f838b131501be024801d09220a742bb4053803a05fc00e82bb00de007415d84430922012400386ff179e179402984f90c3e3cd42f78471068e01cc024888a80e70124692886f110e2224303883718f62e0a00ec01d110200f444780730dfe000444284d1139221bc003887f110610c42f189ef10c229e43f880d304ce1572039c5e3003a2204003887f11222e3c049885b0fea004c442862d09a21fca00ece51003a0f5c5e7806f0002221437f888f0bc60124445888309aa001c43f878310861dbc21c8c150952129c05f84d510de167c4438a930b920f2c1948d0a80db2f1c028401d800e373444188610286) (ReplayFast.packedGroup 6 0x12c4414035920e002c0048891006a21fc0208c3080970c44440403580160024448888f175e005c2d4828d022e220c05685e30622290c4e188810c5e0bac1868315006a2a742b2807d02422212020c001120e0a2428281f30bc500d679a828d097628b405580670a59002e0208885111e012c020888500fa2224447800b11222d0c285885b13c21fd418c85468017002c01a404b80fa37240058b84808322241498861175e00044488dc900820116230888280830214129853d0d4e20e4418892d12f22d54523403f883226f4333823f051500e62b085631e09001e003857a8063001c1de402b800e070200ec007053d0056003870a801f001c251400d800e1c1a004c0070b5e19a436f8001110a1944007806f0012007402681eb05ce003400a88e711a622f434b88af006202340448347005629ca00ac6df05ce00040f588850cd200e445f88b1002a1a9c2d48017009500e601c8bb7114a2d5c04d88a8807300e43ed85090d4e288c4fd883310760b6c16c834d007e1fd40618ac280732a0c25687ef1066151c2a286ab06321b24424884302ea1f543b7874f1cfe129c3e0899f06523032018c0070dbe0b9c00081eb110a19a447388d3117a1a5c4578089011a16a40158e7f069600e43f887ef0fbe26443c78519191a08940184039800e151453c841f10d612b400b87dd073a0d9c67f402b8fa225fc3ea89eb0fde212428c8545191a030a006c0070dbe0b9c00081eb110a16bc02088e711a622f434b800d115e21ec0448551011a020c39b873b15d21d8c3e0875310fe063c01c802b0fa225fc4ac89eb0fde258c02e402b800e22bc34b81bd1cfe01841a58a79189600aa020c001110a1a9c4198839106220ec4dc897f0f1e1c9c49689eb0fea011446a88bf03c622c404f887d01be33fc28c84d917660104148836b043d013600e800900de003c3288001110a16bc03185650e52174c1d2833b001a013426a800105f622143348069002a16a40ca404d8002221402788bf03c610e4026404f80022214022c04f0d4d003600385650ba60efc1d2800d0002221447388d3117a00c40228ba50aa210e43f3876d00a63b6c3b5884d04ca29fa031c007003a0024037800f0ca2000404e80a111ce2e94043818f00c60c040cb83328143000444286a7111e013e41989911692221c4418e9f009d02760008885001e01bc00e86690142027400940a1800e2234000806f003a002432885a9002e127405180a50ba6159c03380a0814b16a405283df098102961e28df50249028e34e8c890ba60d741e284090db9028624e8017000211bc238835d0a020dfc081828d015201d42f180a2813b027426a8014813b02740f18bfc813b027445b88650d4e050c5418a231076062428482db05b21fd4061854c813b10e42838a8310ce154404dc6a7011220cc0758e5e811b0b6c06040898bf2397c29387ef0791020e64688f7182d01a6353883113d6146421c883d0e5620e44968727106626e446a887d09ae134c67f8ce10aa20a441b58bd30086087c684811b1a8e17fa00ec01d002601bc01dc88f006b0154500401d803a194472d803b17450076004806f0ca2000400e803500d2020c0ef89e30baa175c2b289bf0789020e0378083010f001c330888c81070004442806f00fb13544474069860e00763288ba30dfa00741ba8ddc803b19445d18e5b003a2e8c32886fd00de00044428ddd00fa123413d827d00d207ac6ca8567010d01f600486510d3a14f42b685d303ae10242e1406985d6021404188c109c61aa200ec65117461bf437a800900de00043428069031e377441681eb00fa021400e4083800e21ec435828f010501f600086fd1bba20b40f581dd003901a65d186fd0a7a263c25e8037083a0efc7824055932200044428f9512e10116003800111ce227c5d2803108ca1e0a004c00916d603842ee806f001e0004442805500d201f402288a111aa22fc0f1886d002a10e42a886a71a3a2a0c43e87fd17a620c4269826913d610ec6854045808a01f600388e7113e2e944358697148101a60038001110a003c03785dd00120154048806911ce234c44f8ba5117a1a5c5a482d30aa210e472f8a9d1092210c3b585570fba04ec1348b5f176201f41b5871b0eb501a6022888e80ab00245b585dd00de003c02a808900d2004a045c37506e63774362406980021794042808b0d42099479a808d03d6125c43f8085000222145fc8ba30de22b6414a83831eee01a2046c49300d62e9a045c6a30a7a094c1c1888e8113001c00485dd00de022c47388a110da0224525408b800222142ee8e5f10661a9c009408990662644651888e80ab01542f24083800e239c44f87a910d501a65e98a21086622c202ac65100de2dac004869d0d3e159c2b280690b8a1a0402a852f075501a60008089018a015c034806503d6007202ac06f111e001c01b85650ace17740008885169221244d883071e0a2f2c1468054801300242ee8001110a0114037888e808b1a9c72f88328013001c5b5800f0ca2234c0228551001101160038001110a10e402288bc80132dac3288009008b396c20a862917450026003806f11ce003c2ee8001174a324c4428b4910861dbc34b84a9008a00c442687f510921ffc46982a116d603842d78007117a1a5c004856e80df181452987011ac618140fa86510002))) (q (q (ReplayFast.packedGroup 6 0x221c00886a91066222412b8829001620ec3fa8839125a203c4dc801d0e0219a474f896b139a055c01285e70bd2009c43f81511c62220c2f188811766246c1b680c2804f20e449688330f1e095c13480d9002e14144418c150656242a012c157170615c413785b9064e08840f888fb0f0e1c4c13481cc8017004c00780110d5220ec3fa8833101e095c00e800b1c62037c440401d8026221c74f888b1a4a181c354896b14c220cc41c814f1372207c10d801b14ea1dda00cc883002f1c0433d80d880230004009400b90fe0bbc12b80bd1112004c3548833106220f43c6878f0e56004416782d100161a6422082b3039628542868050801721fc16882cf0f1e003c443800b04ae222474f88290aae09a41528a150b7e12bc3178d250a0a24c2008c2ef017a0ac4157831b063a07bc0e5869904d204dc08a8a15095d002e4448013111e002c7ca8ca8801f003c0088257002e185456283711406042401480bf041e1ae200bc03b002500460078009004e19a42b580130e020dc4718800102a2133c44088830bc61aac4fb836d130220ec1b587f500aa1512007c0130002222c12b80250022003c00b886f04a2006444185e308721abc41c8831107620f440f872713d61fd439581a5034e33fc670818b0b1e2b3453a81fd07ee02bc26b811b1739006601280131116003c00b801910de00440008679030e02140458489091614f40c98ba2802f004412b80810026000400b85a310c2050c3578831107627ac3b087f5012e026403a8059003a012c44084d1150614140158486803b220c2f18cff005a152a007c0250022095c009808100020e2400e86af002e20ec43087610fea050c04b809900ea01640268883001e27f42678130809b004c12b848f110213445418505091a00ae026853c804b095c009888b0102000401286af107220ec41e892d0fea1cac00e85a30056125c24788611102050c2688a1d01be2a0c30e854d00be141420f8423073a1ce41b3837306420c8c54c82eb0bd60b3444486fd10fe08cc59f807e805720ec3fa883113d6220c2f18cff01d20d9c440839d093a107c5138860803b004c44580010d5e20f4395883b0fea20c44f588390e4e15ac12b886f04a2007444185e319fe338428c836b005612744308143125e1ef403c8a83041601dc2a583d30bd62fd426a81f70f3900ae44184390bc6004c357883b0fea20c44f58881001e134450e891b13f62ecc06b8091087a1d5a00ec88b10de094400980010d5e20f4395883b0fea20e440f825701021b7c24b848f018a218400e8881084224bc3de80df05d617ac166887f0f42364c0b38cf4804b095c00980810002009406086a91116095c41988391322207c393892d018a107c1cd836706ea0dcc54c8889005617745a484c88057157c445886f04a2004c0008257018e223c03e808f132a3e543418edb025200aa063c55f10de095c156838502e21ec405d81a30baa13ec0c3823302c233da062c86f11162b9c56685dd0c5e34942af85d50d061ec4156808e8183095c009888b0102009443788830bc62ee441c88311076207c4f587f519fe0d9c1cd841f1b6a2b9c566854512361774692807d07fe2202012c0130002095c2d18c970746107c1f3864d11021aa426880e91076220c3fa854d004a304a040c013068e0d8467c8880804b168c009800118ea325c6d083a306e600941f483e70b1619340bc88810a7a020450e80590729019633983d50ce9007e28880648037006c00f40638ca6018a05fc4a509f902ee25283c48167129429940b189962212056c4c7110902ae7bc888481533bb444240a7819a2212052c4f51109028e067888481430354442409f8972221204ec4ef1109026e2798884811b14a4442408987822212043c5251109020e1e1888480e30eec442406f9dca2212034c44b1109019e222888480cb18dc58a40638abe1a22030c4470c3d01762ce807080ab0f4418b40539e6a0d22027c443069d01362b185ba8097110c2ad404983c2031a01ec4f718e100ce262888480030a4c430804b0bc6000444880331542222a000c04b00021a4c5d788830092178c14686a7106620c44f5847d00ea0a1c132803d10522222025c29310c2045c5d740498526218423b85e30066222c0248aa11121012623b80010d2622145d7829310c200cc4458017030e0a343538833107220c441d897f125a27ac3fa890f19c2222403a803d050a0c24628849d1102134453280f313f900f6000826504da015444787911d3e168c1af4035899a2212019c28d175e00d401e80531122005c2d481170bc6220c056804b009a221c3538833106220ec4bf897913d61fd453388890c0a013c440805d00920e8c019865306aa31440c78a2c80bb107c2158d0d1c6e28da027c4571a66313c300888506ce133c6a78da2809b013c026404b822e012a029c5a9002e045c05680d8807b2ebc00b85a9092e12744418881007a224400080f7110900f624b85e3007a013655d8888807b125c441849d110210c42f18baf0b5205ac146804d009e221c3538d33106620c4442897f13d62ef403a80530ace1594776803d0481014e136860504aa00dc17f8284809f181400b85a90abe0c7c0d5813d02f20d5c71b8071145a1b6c0328103014d013636f84970097178c020c907051100d6447800b0012224401a8497093a) (ReplayFast.packedGroup 6 0x1f44dd809d0a0a01e2001c00911220074009806718aa032c35080011c56000c3558093106225e44f586e717620bac0c88cfc803b004c011801d0a16010200ec04f007a000401187d9004e141404e8c5f06aa123c237801d0dce0bac172851d186e120c7378030809f00f404e848f08de02b45fc882a807b00043558023106225e42f1828880472244150802318aa004c001c0670196053421780011c561aac41988310f1e25e44f58521025a1b9c371846d16c22ec447d80030e26010c05a40238046224200bc095091e027400b806a8047004c483804f0a1601ec01e8e37091e261c37182eb0c5e008c27480170101008e01e8e37091e09b456b82c302da0b1c01185690ae6018203dc04f000202cc355883112f201ec234808d002a005c04086050db638dc170835d0856052c043847280f71aac41889791a7d000e001832d01cd013e04e8095002e013c247806b98be01ec237404f80020244355883112f209b4540800e802f127400b846f1c6e01ac027400f812a027404b8e3705c20d7400b8473105636440074097813a013c05182c4812b027423480150c0a1b6c0458e368123027428280ad0146013c16f8e3706ba0c12047cdc91375023604e8b1905be00043ec8d67130e18bc17584e8811701c4058807580ea028474040878db60b8471b882b08ce31b406d8823076a00dc17f81328103020423783450196146c56940819056020408282df1b220b1a040cc1b0a56008c163407b905601ea03cc06700f100860108948803b019c00e846e80f702c415480ac809f013c30d86da804b01ec448401d80ce009400e846a80ff20c44bc850b1e5901f628589ba80f7261c04e80670dbe00544ef80798daa1b641098033164202b203bc089006501d60518073101a02a2039c0830aca174a008c353002101b6038803280bf028c058404f802a1b62008c011009e004c0048889112212c4441404f89ca123c176804b0b46013c2b08f69090e1414336836118be133c02f81bb0dc621544c88c99111d017e272848f05da012c2d1804f0ac23da4243869f112204e45d1405b815202b2018cf3500623e6a02cc36308e5015e2ce80ad006a029404d8335078e2ad4014840904b601ea02ac087004e38fc738402d80d209b456b83ed005a0f74064802706ea0932028ce350dae026c71b404d8ac62c3a010c223004101262708b2d14f100ee0548056805b02a404f85610d4500ae47d87970aa624fc514832d148d009e0468087006d00960198f4f016100761548af5151e02b200bc49d1365003e04a822d0159002e45c85df116d00260098257001e221c005800911160044354883310721e3c40f892d003a005c22786390a1217c42f9896b139a055c01283fd06d201b443f4017803a1a64132800b0012222c007888700260044354883d0e5620e440f88330f1e25fc4dc80170d8616bc74f8257004e00ac530821b0ade19dc1a3841f07a200b419083230ef60bac15182cd10fe1e745b382c3058a038426b80ef005201244818ca507e213dc440402d87a204ec2a1854111f6129c3cb86188057009c00e800b0012222c007888700260044354883d0e5620e4496881f10661e3c00b86c31d3e095c2f885f300560504488873f0f3e04ec0a0869911f604d40d6867505ba150c2a08de48057002c004888b001e221c2f985f10bba0074132801300221aa441e872b106625fc00b86c304ae0c8419182eb05460b3443f879d16ce135c07786db194a2c644404027803a002c004888b001e221c00980111d3e095c1248251004e17c4335866f00b625ac0ab871900260044354883b0fea095c286854a804f0944124824f00261aa441d87f5106626e4530856f02a605dc3b88743027614344cf854709ae1dd2012c36700160024445801300221aa441d87f51072207c00b825707e6113c1b68edb0bba220c012888109a21872012c03d091e38dc54a812909e1007600580091116003c00980110d5220e4496881f1066005c74f82570f22143c219843908822204441801d004e0d9c01586bf091e2a542988129005a113c2ee8f67004900b61b787b90f7e1c4c0c687208057095c21c8883002e10cc440842f0016004c00886a9107a043409d850d0466047c43f86bf007a123c016402784ae10e4441801708662204220842f00160024445800f110e004c00886a9107224b441989b9107a3a7c4e681110c5e1afc01e848f004e00ac286811f10fe00b61f28edb1c6e0b1c30984f08057002c004888b0026003c44380110d5220e449689cd0c7218bc4e5801717ea08ac0a68024804f273431c89cb027605045fa874300e608aa012c2570d7e00f42478ddd058e1bf43098ba31eb2074c05d85650ba9007612b800f1d3e004c44380110d5220cc3c88439110610cc4408839125a01d44ad83671396061c045401982862bba00bc0130002003c443800b0012222c447801304ae135447c400b8026003c12b80110016223c22c807d1545002e12b800f0022007400584390031002e0058013001e221c00886a910761fd441889eb10661e3c4dc801d0e02222474f8829004a18bc321864511f61d0c3a387cb004e2e0c2b88153002e2bf443f401784ae09a438b8017064e33fc441402784ae179c2f485b11222009c43f80b70c420362013c9110cd238c44408c0f028218ea012c013001e)) (q (ReplayFast.packedGroup 6 0x21846a984c306b60122002c001002a002c0028c610096041c00740058002005400180048017224400588910002000c617807d137614140ad400b8002001e00186ab106225e46178a431105001624780108007004c0008009002622443348029001a220404986ab106620e4418883b125a25e44f587f5007200cc0108d79003635446b58003000e009c0178559180a296c63482eb0a0a0012003c00b00d2036c00f8006801b004c4488029006206643558833107220c4407892d12f2220401c8d511ad6007433486ab106620c44bc89eb10761fd46a880030542006c006803d0016018c01540039af225fc0118035000600b462786e3002e163400c402b8d5620c44bc82a10036001e13680db000e00dc01582ff058900e6355883b0fea20c44bc8833132225fc01e856b0cd213846c781130d92116c0ff84eb1aa20df43a185fd0e9e0f646b7845d08c6050c21b40318d5620cc4c8803e8053004c448803d008200a4049887f007a1aa42be8031106225e42858dc70dc500c6136844315ae0fb42b08039006200ea014c03d00522244020c88319de15f46e3403f804a21fc7ca85791f2d00760138559003900a601e800d0b3a0d842478c610cb2189405c8985005213040da82aa807b0054009400380063c8a01ac0031d6500ce0018ec8805f000c600402d80063672015c00316f5009e00188dc801b000c00640258006223a011c003117d0086001887c802b221c004889100061aa44188979107224b441989911372154444780151ad608a41d4401f804e022401a401d800611243a3896d0e421f2446e8c011686055200ac5fb0d8e07ec2b8400b81462dac03a400780d2009c03b80ad014200da001c00900262244001800700021aac418897914aa220441889790035001e003800b003a00846e6801f004600842af86050b3a013418f858300de04f40e3817d06ae017404480a5014e1b6c00a851f00a605ca011c0690e99007e010855f0c0a3cd403980830caa17640e382b9063e19f44b3401d80262244005800700420074178887e803b002c00380210cd2007400086a7106220f44bc872b10fe024c5c782f905ee007c4be81990e861e4c01288870a7e03943a1874f0d5620cc4bf89b90aa2307439b8399031210da010c60500ea008404d80710116265c037402181b609b471b852b058a0b2403782ff03b200dc0148089014a017a00ac015015a0294014401f82820b4418e401789be0e1a003c01311221a9c00b807f000d005e44882a1000e005c483801b89a2142c4c38595085a1d9400d87ef10662afc2a3401b886625fc00d4017800e000c2028ac6800f22242ac8891003a001c02280010d5620cc41c8831125a25e400b8f2d0a0a007c04988710722011c28b86e505d631a46a88005901e23ec3a3879712da10d425b8004803f01a400580070c2a167400f869f1e6a160c1ac833500ba0294019401f80d2002c003861500ae167400b8c330d46158401c824d0702029c055803f0d1a096c580802901361b6a00bc069186609b456b8561007202a400f8055002d007e02786d10059001e00980071121006e3c7845f0e3a31ba003c6a7000e297444440199ad61e441fd80430032152a003c50b15be006c28b85150a0a00043558833107220c4407892d12f2007c46782450dca35441758899005e1c84136877d0f920016034880b1d860d9c00280070919007e00085150a2e2b7c6e488890d5620c44bc8745107224b4419880f13721b94179802f0e421df43c587c912d600140158bc518f9006e28b85150a2222e445b8c110c821a9c4058833107220c44dc880f125a25e47618c051aa21d1463c802f00561e1c3cb877d18fa2f140024015813601b2005c013002a002c00d80210c5e0004354883112f2224403e801e8043182c36a89670212157c2ea85d3040e2c7a00dc8870d86000c448800100a2222c44086a910761fd441889791072207c4d885b5007a11dc02085170a2a1aa441c881f106225e43a28833137220f4395892d1d3e25ac4e7801b0042008c39087bf040a09ac0784051985e2242020c6e9033e2ecc17a82f308422baa01ec8910d4e26c401e86a71072207c2da883b0fea178c3748bb305ea0bcc575403d8a2a10840cf401f8e8a007a005c0130d4e20c44bc800b112206ec00a87450bee007e027887e80171a9c44881bb1116002c23b801d111220c44bc8839125a207c536817b1ad60d6c31e88fb0e42303c3df8a9904d600f200ec0031101002e448888b10761fd441889791072207c4d881bb0082007c3728a45003a002c1898672803f22e446785111766007a00ec1bb106225e43a28839125a207c419880f13722b7c4dd817b148a3ac400585931afe0072027ce3500a202944b740419122000c45588ad1b322292003c085000d00f610289fa804b0c846b6831c804723ec3a18911048e0faa010c2f3049206b407680650f39002e00588ba803b29b40d0863307f20474010401780de016a001c0130012000a007cd911aea00c2001c0011122003c43f8bad001e000c00e8615013a019c36d836100b21ae2007c003003a18544488001001e142c564855f011d003e001801d0c2a2244000809d00ce025436d8889059a2b2410880170d3e304c00782eb071d00760008003112200544ea85cb003a0bc400087d90049007644d889d0c66) (ReplayFast.packedGroup 1 0x4801300022244003800b000a2244012800100061aac419883112f220ec3fa8839103e26444458c2f1102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2306288 : (runProg 6 (evenMask 217) (s2306288,get4 s2306288 0) p2306288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h32 h44 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h115 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2306288 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1079,(R u7 Z1974 7),Z2778⟩,⟨⟨Z504,(R (R Z4052 u26 26) u90 90),Z504,Z504⟩,(R u91 Z1365 91),Z2209,Z2899⟩,⟨(R u70 Z673 70),(R u91 Z1573 91),(R Z2379 u112 112),Z3292⟩,⟨(R (R Z895 u66 66) u90 90),(R u100 Z1830 100),Z2586,Z3510⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3830,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1122 7),(R u48 Z2019 48),Z2797⟩,⟨⟨Z563,Z4088,Z563,Z563⟩,Z1428,(R u100 Z2269 100),(R u121 Z2944 121)⟩,⟨(R u71 Z714 71),(R (R u32 Z1612 32) u64 64),Z2399,Z3328⟩,⟨Z962,(R u100 Z1850 100),Z2688,Z3610⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,(R u57 Z2083 57),(R u51 Z2817 51)⟩,⟨⟨(R Z601 u5 5),Z4131,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,Z2317,(R Z3103 u123 123)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1684 65),(R u48 Z2444 48),Z3380⟩,⟨Z1002,Z1892,Z2727,Z3661⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),(R (R Z4016 u26 26) u90 90),(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2141 u44 44) u58 58),(R Z2854 u115 115)⟩,⟨⟨Z633,Z4162,Z633,Z633⟩,Z1517,(R u48 Z2341 48),Z3231⟩,⟨(R u65 Z826 65),(R u100 Z1733 100),(R u121 Z2522 121),Z3437⟩,⟨Z1048,(R u70 Z1940 70),Z2755,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1093 70),(R u71 Z1988 71),Z2783⟩,⟨⟨Z513,(R (R Z4058 u26 26) u90 90),Z513,Z513⟩,(R (R u91 Z1373 91) u123 123),(R Z2220 u123 123),Z2906⟩,⟨(R u70 Z679 70),(R u91 Z1579 91),(R u48 Z2384 48),(R (R Z3314 u96 96) u112 112)⟩,⟨(R u51 Z902 51),(R u100 Z1834 100),(R Z2592 u122 122),Z3521⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3835,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1129 7),(R u100 Z2043 100),Z2803⟩,⟨⟨Z575,Z4116,Z575,Z575⟩,Z1440,(R Z2299 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),Z2421,Z3337⟩,⟨Z979,Z1866,(R u100 Z2692 100),Z3615⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3876,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1172 32),(R u121 Z2100 121),Z2821⟩,⟨⟨Z610,Z4137,Z610,Z610⟩,(R Z1479 u125 125),(R Z2326 u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1698,(R (R u48 Z2459 48) u64 64),Z3386⟩,⟨Z1019,(R u6 Z1909 6),Z2736,Z3670⟩⟩,⟨⟨⟨Z454,Z4027,Z454,Z454⟩,(R u57 Z1235 57),Z2161,Z2859⟩,⟨⟨(R u6 Z644 6),Z4166,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1533 u90 90) u96 96),Z2346,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z834 65),(R u51 Z1758 51),(R Z2537 u115 115),Z3456⟩,⟨(R Z1055 u69 69),(R u70 Z1947 70),Z2760,Z3739⟩⟩⟩,⟨⟨⟨⟨Z141,Z3806,Z141,Z141⟩,(R u70 Z1102 70),(R u71 Z1997 71),Z2787⟩,⟨⟨Z527,(R (R Z4062 u26 26) u90 90),Z527,Z527⟩,(R u32 Z1393 32),Z2252,Z2910⟩,⟨(R u7 Z691 7),(R u32 Z1590 32),(R u48 Z2388 48),Z3318⟩,⟨(R u91 Z926 91),(R u100 Z1839 100),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3543⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3858,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),(R u57 Z2067 57),(R u51 Z2807 51)⟩,⟨⟨Z580,Z4121,Z580,Z580⟩,(R Z1452 u61 61),Z2303,Z3095⟩,⟨(R u71 Z732 71),(R u1 Z1659 1),Z2427,Z3352⟩,⟨Z986,Z1879,Z2703,Z3620⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3880,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1181 32),(R u121 Z2107 121),Z2834⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,(R u32 Z1484 32),(R u48 Z2330 48),Z3200⟩,⟨(R u1 Z798 1),(R (R Z1716 u2 2) u36 36),(R u57 (R u51 Z2490 51) 57),Z3413⟩,⟨Z1032,(R u6 Z1918 6),Z2745,Z3707⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4034,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u121 (R u91 Z1258 91) 121),(R Z2167 u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨(R u6 Z651 6),(R u32 Z1538 32),Z2362,Z3247⟩,⟨Z845,(R u100 Z1773 100),(R (R Z2563 u52 52) u58 58),Z3488⟩,⟨(R u6 Z1063 6),Z1952,Z2765,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3826,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1113 7),(R u71 Z2003 71),Z2792⟩,⟨⟨(R Z553 u44 44),Z4083,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1410 91),Z2259,(R u57 Z2928 57)⟩,⟨(R u7 Z700 7),(R u32 Z1599 32),Z2393,Z3322⟩,⟨Z951,(R u100 Z1846 100),Z2684,Z3560⟩⟩,⟨⟨⟨Z368,Z3862,Z368,Z368⟩,(R u71 Z1152 71),(R u57 Z2076 57),(R u51 Z2812 51)⟩,⟨⟨Z592,Z4127,Z592,Z592⟩,Z1459,Z2309,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u48 Z746 48),(R u65 Z1676 65),(R Z2432 u112 112),Z3373⟩,⟨Z995,Z1884,(R Z2722 u61 61),Z3644⟩⟩,⟨⟨⟨Z421,Z3884,Z421,Z421⟩,Z1196,Z2122,Z2841⟩,⟨⟨(R Z627 u69 69),Z4158,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1496 32),Z2334,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z809 1),Z1725,(R u57 (R u51 Z2499 51) 57),Z3424⟩,⟨Z1039,(R u6 Z1924 6),(R Z2751 u125 125),Z3713⟩⟩,⟨⟨⟨Z481,Z4043,Z481,Z481⟩,(R u91 Z1353 91),Z2181,Z2888⟩,⟨(R u70 Z664 70),Z1550,Z2374,(R (R Z3260 u123 123) u125 125)⟩,⟨Z875,(R u100 Z1826 100),Z2571,Z3500⟩,⟨(R u6 Z1073 6),(R u7 Z1967 7),Z2770,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1086 70),(R u7 Z1976 7),Z2780⟩,⟨⟨(R u91 Z506 91),(R (R Z4053 u26 26) u90 90),(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 Z1370 91) u123 123),Z2214,Z2900⟩,⟨(R u70 Z674 70),Z1575,(R Z2381 u112 112),Z3295⟩,⟨(R (R Z896 u66 66) u90 90),(R u100 Z1831 100),(R Z2588 u122 122),Z3512⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3831,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1124 7),(R u48 Z2025 48),Z2800⟩,⟨⟨Z567,Z4089,Z567,Z567⟩,Z1429,(R Z2272 u112 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u71 Z720 71),(R (R u32 Z1613 32) u64 64),Z2401,Z3331⟩,⟨(R Z973 u52 52),(R u100 Z1851 100),(R u100 Z2689 100),Z3611⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3873,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1163,(R u121 Z2093 121),(R u51 Z2818 51)⟩,⟨⟨(R Z602 u5 5),Z4133,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1476 u125 125),Z2320,Z3158⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1685 65),(R u48 Z2450 48),Z3382⟩,⟨Z1003,Z1895,Z2729,Z3663⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4021,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R (R Z1215 u72 72) u96 96),(R (R Z2143 u44 44) u58 58),(R Z2855 u115 115)⟩,⟨⟨(R u6 Z635 6),Z4163,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1528 u90 90) u96 96),(R u48 Z2342 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z828 65),Z1736,(R u121 Z2523 121),Z3441⟩,⟨(R Z1051 u69 69),(R u70 Z1941 70),Z2757,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),(R u71 Z1991 71),Z2784⟩,⟨⟨(R u91 Z516 91),(R (R Z4059 u26 26) u90 90),(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 Z1374 91) u123 123),(R Z2221 u123 123),Z2907⟩,⟨Z682,(R Z1584 u96 96),(R u48 Z2385 48),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u51 Z905 51),(R u100 Z1835 100),(R Z2593 u122 122),Z3524⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3837,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),(R u100 Z2049 100),Z2804⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,Z1445,(R Z2300 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z727 71),(R u1 Z1650 1),Z2422,Z3339⟩,⟨Z980,Z1869,(R u100 Z2693 100),Z3616⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3877,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1174 32),(R u121 Z2102 121),(R u51 Z2823 51)⟩,⟨⟨Z612,Z4138,Z612,Z612⟩,(R Z1480 u125 125),(R Z2327 u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1701,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3388⟩,⟨Z1022,(R u6 Z1912 6),Z2738,Z3689⟩⟩,⟨⟨⟨Z460,Z4029,Z460,Z460⟩,(R (R Z1237 u26 26) u27 27),(R Z2164 u122 122),Z2863⟩,⟨⟨(R u6 Z647 6),Z4167,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1534,Z2348,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z835 65),(R u51 Z1760 51),Z2541,Z3463⟩,⟨(R Z1056 u69 69),(R u70 Z1949 70),Z2761,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3817,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1103 70),(R u71 Z1999 71),Z2788⟩,⟨⟨Z528,Z4079,Z528,Z528⟩,(R u32 Z1394 32),Z2253,Z2911⟩,⟨(R u7 Z694 7),(R u32 Z1592 32),(R u48 Z2389 48),Z3319⟩,⟨(R u91 Z929 91),(R u100 Z1840 100),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3545⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3859,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),(R u57 Z2070 57),Z2808⟩,⟨⟨Z584,Z4122,Z584,Z584⟩,(R Z1454 u61 61),Z2304,Z3096⟩,⟨Z735,(R u65 Z1670 65),(R Z2429 u112 112),Z3353⟩,⟨Z988,Z1880,Z2706,Z3632⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3881,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1186 u8 8),(R u121 Z2109 121),Z2835⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,(R u32 Z1485 32),(R u48 Z2331 48),Z3204⟩,⟨(R u1 Z800 1),(R u100 Z1720 100),(R u57 Z2493 57),Z3415⟩,⟨Z1034,(R u6 Z1920 6),(R Z2747 u125 125),Z3708⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4037,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u121 Z1260 121),(R Z2168 u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨(R u6 Z653 6),(R u32 Z1543 32),Z2363,Z3257⟩,⟨Z849,(R u100 Z1774 100),(R (R Z2565 u52 52) u58 58),Z3489⟩,⟨(R u6 Z1067 6),Z1958,Z2766,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3827,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1116 7),(R u71 Z2004 71),Z2793⟩,⟨⟨Z556,Z4085,Z556,Z556⟩,(R u91 Z1411 91),(R u100 Z2263 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z703 7),(R (R u32 Z1609 32) u64 64),Z2394,Z3323⟩,⟨Z952,(R u100 Z1847 100),(R u100 Z2685 100),Z3591⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3863,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1153 71),(R u57 Z2078 57),(R u51 Z2813 51)⟩,⟨⟨Z593,Z4128,Z593,Z593⟩,Z1460,Z2311,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u48 (R u32 Z749 32) 48),(R u65 Z1679 65),(R Z2433 u112 112),Z3375⟩,⟨Z998,Z1886,(R Z2724 u61 61),Z3645⟩⟩,⟨⟨⟨Z425,Z3885,Z425,Z425⟩,Z1202,Z2126,Z2846⟩,⟨⟨(R Z628 u69 69),Z4159,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1497 32),Z2335,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z811 1),Z1727,(R u57 (R u51 Z2502 51) 57),Z3427⟩,⟨Z1041,(R u6 Z1925 6),(R Z2752 u125 125),Z3716⟩⟩,⟨⟨⟨Z487,Z4045,Z487,Z487⟩,(R u91 Z1354 91),(R (R Z2191 u44 44) u59 59),Z2889⟩,⟨(R u70 Z667 70),(R Z1560 u27 27),(R Z2376 u112 112),(R Z3261 u125 125)⟩,⟨Z878,(R u100 Z1827 100),Z2579,Z3501⟩,⟨(R u6 Z1074 6),(R u7 Z1968 7),Z2771,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1089 70),(R u7 Z1977 7),Z2781⟩,⟨⟨(R u91 Z510 91),(R (R Z4054 u26 26) u90 90),(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 Z1371 91) u123 123),(R Z2217 u123 123),Z2902⟩,⟨(R u70 Z676 70),Z1576,Z2382,Z3301⟩,⟨(R (R Z897 u66 66) u90 90),(R u100 Z1832 100),(R Z2589 u122 122),Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3832,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),(R (R Z2034 u8 8) u36 36),Z2801⟩,⟨⟨Z569,Z4113,Z569,Z569⟩,Z1433,Z2276,Z3052⟩,⟨(R u71 Z721 71),Z1640,Z2419,Z3333⟩,⟨(R Z976 u52 52),Z1852,(R u100 Z2690 100),Z3613⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3874,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1164,(R u121 Z2096 121),(R u51 Z2819 51)⟩,⟨⟨Z607,Z4135,Z607,Z607⟩,(R Z1477 u125 125),(R Z2323 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z766,Z1687,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3384⟩,⟨Z1004,(R Z1900 u69 69),Z2732,Z3665⟩⟩,⟨⟨⟨Z448,Z4022,Z448,Z448⟩,Z1216,Z2154,(R Z2857 u115 115)⟩,⟨⟨(R u6 Z638 6),Z4164,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1529 u90 90) u96 96),(R u48 Z2343 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z830 65),(R Z1744 u66 66),(R u121 Z2531 121),Z3443⟩,⟨(R Z1053 u69 69),(R u70 Z1944 70),Z2758,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),(R u71 Z1993 71),Z2785⟩,⟨⟨(R u91 Z519 91),(R (R Z4060 u26 26) u90 90),(R u91 Z519 91),(R u91 Z519 91)⟩,Z1375,(R Z2222 u123 123),Z2908⟩,⟨Z686,(R u32 Z1588 32),(R u48 Z2386 48),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u51 Z911 51),(R u100 Z1836 100),(R u51 Z2606 51),Z3531⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3840,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1132,(R (R Z2061 u72 72) u112 112),Z2805⟩,⟨⟨Z578,Z4119,Z578,Z578⟩,(R Z1450 u61 61),(R Z2301 u61 61),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u71 Z729 71),(R u1 Z1653 1),Z2424,Z3341⟩,⟨Z981,(R Z1874 u5 5),(R Z2695 u115 115),Z3618⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3878,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1176,(R u121 Z2104 121),(R u51 Z2824 51)⟩,⟨⟨Z613,Z4139,Z613,Z613⟩,Z1481,(R Z2328 u125 125),Z3198⟩,⟨Z792,Z1710,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3390⟩,⟨(R Z1025 u5 5),(R u6 Z1914 6),Z2739,Z3690⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4030,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u121 (R u91 Z1255 91) 121),Z2165,Z2869⟩,⟨(R u6 Z648 6),(R u32 Z1536 32),Z2360,Z3245⟩,⟨(R u65 Z837 65),(R u51 Z1763 51),Z2547,Z3465⟩,⟨Z1057,(R u70 Z1950 70),Z2762,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3820,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1105,(R u71 Z2000 71),Z2790⟩,⟨⟨Z529,Z4080,Z529,Z529⟩,Z1395,(R u100 Z2257 100),(R u57 Z2926 57)⟩,⟨(R u7 Z695 7),(R u32 Z1593 32),(R u48 Z2390 48),Z3320⟩,⟨(R u91 Z935 91),(R u100 Z1841 100),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3860,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R u57 Z2072 57),Z2810⟩,⟨⟨Z586,Z4123,Z586,Z586⟩,Z1456,Z2306,Z3097⟩,⟨Z739,(R u65 Z1673 65),(R Z2430 u112 112),Z3359⟩,⟨Z989,Z1881,Z2712,Z3633⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3882,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1190,Z2112,Z2836⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,Z1490,(R u48 Z2332 48),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z804 1),(R u100 Z1721 100),(R u57 Z2496 57),Z3417⟩,⟨Z1035,(R u6 Z1921 6),(R Z2748 u125 125),Z3710⟩⟩,⟨⟨⟨Z474,Z4038,Z474,Z474⟩,(R u121 Z1261 121),(R Z2169 u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨Z656,(R u32 Z1544 32),Z2365,(R (R Z3258 u123 123) u125 125)⟩,⟨Z858,(R u100 Z1777 100),Z2568,Z3495⟩,⟨(R u6 Z1069 6),(R u7 Z1962 7),Z2767,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3828,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1118 7),Z2005,Z2794⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,Z1421,(R u100 Z2264 100),(R u121 Z2942 121)⟩,⟨(R u7 Z706 7),(R (R u32 Z1610 32) u64 64),Z2395,Z3325⟩,⟨Z953,(R u100 Z1848 100),Z2686,Z3602⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3864,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1155 71),(R u57 Z2080 57),Z2814⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,Z1462,Z2313,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u32 Z751 32),(R u65 Z1681 65),(R u48 Z2437 48),Z3376⟩,⟨Z1000,Z1889,(R Z2725 u61 61),Z3649⟩⟩,⟨⟨⟨Z428,Z3886,Z428,Z428⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2138 u44 44) u58 58),Z2847⟩,⟨⟨(R Z631 u69 69),Z4160,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1506 u26 26),Z2336,(R Z3210 u122 122)⟩,⟨(R u65 Z821 65),(R u100 Z1730 100),(R u57 (R u51 Z2503 51) 57),Z3430⟩,⟨Z1043,(R u70 Z1935 70),Z2753,Z3718⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z4046,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u91 Z1360 91),(R (R Z2193 u44 44) u59 59),Z2890⟩,⟨(R u70 Z668 70),(R u91 Z1571 91),(R Z2377 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨Z884,(R u100 Z1828 100),Z2580,Z3505⟩,⟨(R u6 Z1076 6),(R u7 Z1971 7),Z2776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3786,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1091 70),(R u7 Z1978 7),Z2782⟩,⟨⟨(R u91 Z512 91),(R (R Z4056 u26 26) u90 90),(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 Z1372 91) u123 123),(R Z2219 u123 123),Z2903⟩,⟨(R u70 Z677 70),(R u91 Z1578 91),(R u48 Z2383 48),(R (R Z3313 u96 96) u112 112)⟩,⟨Z898,(R u100 Z1833 100),(R Z2591 u122 122),Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),(R u100 Z2038 100),Z2802⟩,⟨⟨Z574,Z4114,Z574,Z574⟩,Z1434,(R Z2297 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),Z2420,Z3335⟩,⟨(R Z977 u52 52),Z1860,Z2691,Z3614⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3875,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1168 32),(R u121 Z2098 121),Z2820⟩,⟨⟨Z609,Z4136,Z609,Z609⟩,(R Z1478 u125 125),(R Z2325 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1693,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3385⟩,⟨Z1013,(R Z1901 u69 69),Z2733,Z3666⟩⟩,⟨⟨⟨Z451,Z4025,Z451,Z451⟩,(R u57 Z1234 57),Z2158,(R Z2858 u115 115)⟩,⟨⟨(R u6 Z642 6),Z4165,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1530 u90 90) u96 96),(R u48 Z2345 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z832 65),Z1746,(R u121 Z2532 121),Z3446⟩,⟨(R Z1054 u69 69),(R u70 Z1946 70),Z2759,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3803,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1100 70),(R u71 Z1994 71),Z2786⟩,⟨⟨(R Z522 u67 67),(R (R Z4061 u26 26) u90 90),(R Z522 u67 67),(R Z522 u67 67)⟩,(R u32 Z1392 32),(R u100 Z2251 100),Z2909⟩,⟨(R u7 Z688 7),(R u32 Z1589 32),(R u48 Z2387 48),Z3317⟩,⟨(R (R Z919 u3 3) u27 27),(R u100 Z1837 100),(R u51 Z2613 51),Z3540⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3854,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1142 71),Z2064,Z2806⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,(R Z1451 u61 61),(R Z2302 u61 61),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u71 Z730 71),(R u1 Z1655 1),Z2425,Z3351⟩,⟨Z982,(R Z1875 u5 5),Z2700,Z3619⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3879,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1178 32),(R u121 Z2106 121),Z2830⟩,⟨⟨Z616,Z4148,Z616,Z616⟩,(R u32 Z1483 32),Z2329,Z3199⟩,⟨(R u1 Z795 1),(R (R Z1715 u2 2) u36 36),Z2488,Z3412⟩,⟨Z1031,(R u6 Z1915 6),Z2742,Z3696⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),(R (R Z4032 u26 26) u90 90),(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2166 u122 122),Z2875⟩,⟨(R u6 Z650 6),(R u32 Z1537 32),Z2361,Z3246⟩,⟨Z840,(R (R Z1768 u3 3) u36 36),(R (R Z2562 u52 52) u58 58),Z3467⟩,⟨(R u6 Z1060 6),(R u70 Z1951 70),Z2764,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3823,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1110,(R u71 Z2002 71),Z2791⟩,⟨⟨(R Z552 u44 44),Z4081,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1409 91),(R u100 Z2258 100),(R u57 Z2927 57)⟩,⟨(R u7 Z697 7),(R u32 Z1595 32),(R u48 Z2392 48),Z3321⟩,⟨(R (R Z947 u67 67) u115 115),(R u100 Z1843 100),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3555⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3861,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1150 71),(R u57 Z2074 57),(R u51 Z2811 51)⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,Z1457,Z2307,Z3098⟩,⟨(R u32 Z742 32),(R u65 Z1675 65),(R Z2431 u112 112),Z3372⟩,⟨Z992,Z1883,(R Z2721 u61 61),Z3641⟩⟩,⟨⟨⟨Z417,Z3883,Z417,Z417⟩,Z1193,Z2117,Z2840⟩,⟨⟨Z625,Z4152,Z625,Z625⟩,Z1491,(R u48 Z2333 48),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z806 1),(R u100 Z1722 100),(R u57 Z2497 57),Z3420⟩,⟨Z1037,(R u6 Z1923 6),(R Z2750 u125 125),Z3712⟩⟩,⟨⟨⟨Z478,Z4041,Z478,Z478⟩,(R u91 Z1351 91),Z2170,(R (R Z2885 u52 52) u64 64)⟩,⟨(R u70 Z661 70),Z1549,Z2372,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z866 u2 2) u26 26),(R (R Z1798 u67 67) u115 115),Z2570,Z3498⟩,⟨(R u6 Z1071 6),(R u7 Z1965 7),Z2768,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3829,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1120 7),Z2011,Z2796⟩,⟨⟨Z561,Z4087,Z561,Z561⟩,(R (R Z1427 u90 90) u96 96),Z2265,(R u121 Z2943 121)⟩,⟨Z709,(R (R u32 Z1611 32) u64 64),Z2398,Z3327⟩,⟨Z954,(R u100 Z1849 100),(R u100 Z2687 100),Z3603⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3866,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1156 71),(R u57 Z2081 57),Z2815⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,Z1466,Z2315,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u48 Z752 48),(R u65 Z1682 65),(R u48 Z2439 48),Z3378⟩,⟨Z1001,Z1890,(R Z2726 u61 61),Z3651⟩⟩,⟨⟨⟨Z434,Z4015,Z434,Z434⟩,(R (R Z1213 u72 72) u96 96),(R (R Z2140 u44 44) u58 58),(R Z2853 u115 115)⟩,⟨⟨(R Z632 u69 69),Z4161,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1516,(R u48 Z2340 48),Z3211⟩,⟨(R u65 Z824 65),(R u100 Z1731 100),(R u121 Z2519 121),Z3434⟩,⟨Z1045,(R u70 Z1938 70),Z2754,Z3719⟩⟩,⟨⟨⟨(R u91 Z503 91),(R (R Z4049 u26 26) u90 90),(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1362 91),Z2203,Z2896⟩,⟨(R u70 Z670 70),(R u91 Z1572 91),(R Z2378 u112 112),Z3291⟩,⟨(R (R Z892 u66 66) u90 90),(R u100 Z1829 100),Z2583,Z3506⟩,⟨(R u6 Z1077 6),(R u7 Z1973 7),Z2777,Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2306288 ok2306288)
