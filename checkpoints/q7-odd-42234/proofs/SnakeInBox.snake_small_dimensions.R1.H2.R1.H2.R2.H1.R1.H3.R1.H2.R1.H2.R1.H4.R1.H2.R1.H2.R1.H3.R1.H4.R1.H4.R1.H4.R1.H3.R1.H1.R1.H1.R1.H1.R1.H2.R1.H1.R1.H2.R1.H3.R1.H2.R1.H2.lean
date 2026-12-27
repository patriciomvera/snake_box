import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762366017742) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 4094074909) (lf 47834259308566)) (node (node (lf 253959) (lf 140754468700348) (lf 253959) (lf 253959)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 68725718605853)) (node (node (lf 117110136316053) (lf 3227927) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 128107668971721) (lf 17248755873)) (node (node (lf 120407194820755) (lf 3162479) (lf 120407194820755) (lf 120407194820755)) (lf 12819161239) (lf 62127843434569) (lf 1925227))) (node (node (node (lf 873787397950718084) (lf 141303419314385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557072931) (lf 11275477032) (lf 3557072931) (lf 3557072931)) (lf 1135011022429847708) (lf 119311441764553)) (node (node (lf 1187857) (lf 141304358756543) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (lf 954873085387358340) (lf 16980353237)) (node (node (lf 10671546515) (lf 3309863) (lf 10671546515) (lf 10671546515)) (lf 1080961229026328720) (lf 129206375243971) (lf 15772475619)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 5704933443) (lf 8389533803))) (node (node (node (lf 1237127) (lf 1859763) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 15704662122) (lf 56628003282983) (lf 56628003282983)) (lf 17114325167) (lf 14564270233)) (node (node (lf 5570224147) (lf 17249018097) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 117661971955796) (lf 3288703013) (lf 3288703013)) (lf 118210990497987) (lf 12913288357382577569822)) (node (node (lf 88520954929301) (lf 3162431) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 630853) (lf 56631426072614)) (node (node (lf 4228128799) (lf 14630821978) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 8043744303020015894674) (lf 62129856929895))) (node (node (node (lf 630813) (lf 8389615675) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 126454038577176) (lf 26940786663461) (lf 26940786663461)) (lf 5033730115) (lf 122610379350171)) (node (node (lf 46730922074131) (lf 3244301) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 7969822186296669536392) (lf 3211601) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 6375989319) (lf 1071983720075411622)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 121510599237781) (lf 132507192090855)))) (node (node (node (node (lf 548883) (lf 9372026984762097385646) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 15704580202) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570810909) (lf 119311441649815)) (node (node (lf 647215) (lf 69827243663455) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 116560312827956) (lf 128104984289417) (lf 128104984289417)) (lf 5167947843) (lf 12839492372788972978204)) (node (node (lf 7822230220957683957892) (lf 3244315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288719401) (lf 8560262138234951729288) (lf 1153043565163184288)) (node (node (lf 981871590655615122) (lf 3342703) (lf 981871590655615122) (lf 981871590655615122)) (lf 101167016493206) (lf 114912858317001) (lf 61030076801099))) (node (node (node (lf 303109) (lf 1085498367650955440) (lf 303109) (lf 303109)) (node (lf 3557138469) (lf 12483436602) (lf 3557138469) (lf 3557138469)) (lf 4228341791) (lf 16711885015)) (node (node (lf 663569) (lf 140754602934462) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 139103053717709)) (node (node (lf 7895918115861830975622) (lf 3260715) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187619) (lf 129207314800843) (lf 15772442787)) (node (node (lf 12684861595) (lf 11275378728) (lf 12684861595) (lf 12684861595)) (lf 16711622837) (lf 5839151123) (lf 876589))) (node (node (node (lf 40134926082057) (lf 141303956185305) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 16644186232) (lf 96218610196643) (lf 96218610196643)) (lf 4228358193) (lf 1794139)) (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 368677) (lf 131955623329876) (lf 368677) (lf 368677)) (lf 127008023060679) (lf 17114587355)) (node (node (lf 101715094462601) (lf 3178821) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834789) (lf 14832738507) (lf 131407277777095)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 4501284810151336230938) (lf 46734814781461) (lf 62129856897103))) (node (node (node (lf 1417361) (lf 8255266907) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (lf 5570617411) (lf 122610245001371)) (node (node (lf 46731190542357) (lf 3162383) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 43985364631560) (lf 14967087313)) (node (node (lf 50031738724379) (lf 3277149) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 14027448523) (lf 136904835915977)) (node (node (lf 2214846493) (lf 11275395112) (lf 2214846493) (lf 2214846493)) (lf 855786745484361882) (lf 8117540287063797563540) (lf 140203907735783)))) (node (node (node (node (lf 1335429) (lf 7584210993) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 122609976533143)) (node (node (lf 1695889) (lf 69827176546398) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 128654940913716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5704851525) (lf 16980353243)) (node (node (lf 47830836387863) (lf 3277089) (lf 47830836387863) (lf 47830836387863)) (lf 7583703085) (lf 50033081278531) (lf 843875)) (node (node (lf 1946378261) (lf 3219847) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 14027432137) (lf 131407411765419))) (node (node (node (lf 1351813) (lf 1007715) (lf 1351813) (lf 1351813)) (node (lf 99517413499043) (lf 14228267092) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 136903762043033)) (node (node (lf 1712273) (lf 141304359002353) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 117661166649416) (lf 129205167022243) (lf 129205167022243)) (lf 56630687899719) (lf 52232909938767)) (node (node (lf 31337759301653) (lf 3309873) (lf 31337759301653) (lf 31337759301653)) (lf 11289668610479358230546) (lf 1053962173398212802) (lf 6644342821)) (node (node (lf 14832378013) (lf 12483338298) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 14698586323) (lf 925773))) (node (node (node (lf 110512261243017) (lf 140754200363224) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 17046839422) (lf 127005338443943) (lf 127005338443943)) (lf 4094042145) (lf 51133398278219)) (node (node (lf 10403111059) (lf 3260675) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 14967038111)) (node (node (lf 119307817394325) (lf 3162439) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 990906280989769924) (lf 131407143526567)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 46734747664404) (lf 69826438324327))) (node (node (node (lf 1679493) (lf 2072701) (lf 1679493) (lf 1679493)) (node (lf 252227970163589128) (lf 109962437656616) (lf 252227970163589128) (lf 252227970163589128)) (lf 14161584323) (lf 999920078253801626)) (node (node (lf 83418980732527781374738436) (lf 3293455) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 110514274869385) (lf 14967054497)) (node (node (lf 10404368998033204142098) (lf 3277151) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 13893198023) (lf 136905372803241)) (node (node (lf 10805829789) (lf 12483354682) (lf 10805829789) (lf 10805829789)) (lf 4094124061) (lf 990910679573102740) (lf 140203907735727)))) (node (node (node (node (lf 1597575) (lf 132507192074449) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 17046757502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 972895731106496662)) (node (node (lf 1433759) (lf 69826371108926) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 118207768879251) (lf 3309861) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849709) (lf 12175328519692063703115) (lf 7181492323)) (node (node (lf 4093911069) (lf 1106053) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 8855378520966094717072) (lf 130857655943338))) (node (node (node (lf 188423) (lf 811059) (lf 188423) (lf 188423)) (node (lf 810742502000967812) (lf 14630920282) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325087) (lf 136903762026697)) (node (node (lf 3422724115) (lf 17249067249) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 131954818023496) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 69825364451359)) (node (node (lf 252219172996694036) (lf 3277107) (lf 252219172996694036) (lf 252219172996694036)) (lf 12148170899) (lf 5436448837) (lf 61029808365639)) (node (node (lf 8117414157133615939732) (lf 14228168788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424494424216) (lf 14430134467) (lf 1024077))) (node (node (node (lf 237585) (lf 1153058409375531192) (lf 237585) (lf 237585)) (node (lf 15503515811) (lf 109961363914776) (lf 15503515811) (lf 15503515811)) (lf 34088618950688) (lf 4501428942933745877018)) (node (node (lf 14161240211) (lf 3211529) (lf 14161240211) (lf 14161240211)) (node (lf 846773498580123812) (lf 136353804124246) (lf 846773498580123812) (lf 846773498580123812)) (lf 8486466157489772093574) (lf 140202699612375)) (node (node (lf 119309428072601) (lf 3162443) (lf 119309428072601) (lf 119309428072601)) (lf 270245118056103956) (lf 7449747535) (lf 1071984270166999206)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 119311307530389) (lf 69826438291503))) (node (node (node (lf 918828892453732484) (lf 68727664771132) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824393) (lf 126455112319016) (lf 97318121824393) (lf 97318121824393)) (lf 15235342531) (lf 51133398294605)) (node (node (lf 117108525670547) (lf 3227925) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 128106595147913) (lf 17248788697)) (node (node (lf 102814874558611) (lf 3195245) (lf 102814874558611) (lf 102814874558611)) (lf 12819308711) (lf 16040714439) (lf 1117024664621465768)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 47834326425623) (lf 140203773485263))))) (node (node (node (node (node (lf 286725) (lf 9372026984762366017710) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 15435874311) (lf 3422871587) (lf 3422871587)) (lf 8389107765) (lf 51682885550102)) (node (node (lf 647175) (lf 16980345020) (lf 647175) (lf 647175)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 46734143692867) (lf 68725718556749)) (node (node (lf 117110136348821) (lf 3277079) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769540) (lf 1153043565163249872)) (node (node (lf 120409073901723) (lf 3211631) (lf 120409073901723) (lf 120409073901723)) (lf 855785096216887446) (lf 62127843418185) (lf 7449960523))) (node (node (node (lf 1089541) (lf 141303419314353) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 12080021521) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 136903762043093)) (node (node (lf 139273) (lf 140203773386943) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 126456320278586) (lf 129204361732267) (lf 129204361732267)) (lf 954875284410613892) (lf 14832803997)) (node (node (lf 118208171532435) (lf 3162411) (lf 118208171532435) (lf 118208171532435)) (lf 1080961229026295952) (lf 129207314784459) (lf 15504007363)) (node (node (lf 3394471143134332141588) (lf 10200743941) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 66524279021593) (lf 5704933395) (lf 7584178253))) (node (node (node (lf 1368199) (lf 1728691) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 16107044881) (lf 56628003266595) (lf 56628003266595)) (lf 17114325151) (lf 16711884953)) (node (node (lf 3422773267) (lf 1157564759124410608) (lf 3422773267) (lf 3422773267)) (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 12913288357382309134366)) (node (node (lf 101715094462613) (lf 3277119) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 761933) (lf 60480052314150)) (node (node (lf 6375612447) (lf 15435874309) (lf 6375612447) (lf 6375612447)) (lf 34638576115739) (lf 1744981) (lf 69826572574827))) (node (node (node (lf 630829) (lf 8523833451) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 128653061865496) (lf 31338833174565) (lf 31338833174565)) (lf 5570601027) (lf 121510733439131)) (node (node (lf 46731190509587) (lf 3260685) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 131956025983066) (lf 7449485359) (lf 7449485359)) (lf 43985364631620) (lf 140202699579551)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 7449731143) (lf 136905372803303)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 119311307415701) (lf 140203907735787)))) (node (node (node (node (lf 548899) (lf 9372022478413690945710) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 16107044871) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 122609976631495)) (node (node (lf 9961593105864873607174) (lf 69827243663423) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 117659824472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5704818755) (lf 12839492372788570325020)) (node (node (lf 7822230220957885309060) (lf 3277083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62125695688745) (lf 8560262142083443769480) (lf 1153043564894748832)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954029718) (lf 14027448521) (lf 4501501008774590709802))) (node (node (node (lf 565253) (lf 1153054011731607728) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 13422362641) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 14564384921)) (node (node (lf 1187977) (lf 1153061708313116862) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 138550948364346) (lf 102816082649251) (lf 102816082649251)) (lf 56629748359235) (lf 139103053717661)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 129207314768067) (lf 1053968771877191842)) (node (node (lf 14832345243) (lf 12080021509) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 6107586627) (lf 8389484621))) (node (node (node (lf 79790579942186610048679940) (lf 141303956185273) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 16912449553) (lf 11342766243) (lf 11342766243)) (lf 4228358177) (lf 52233044189267)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 499757) (lf 136353669906516) (lf 499757) (lf 499757)) (lf 118211393151171) (lf 14967070879)) (node (node (lf 119307280507017) (lf 3195205) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834773) (lf 14027432133) (lf 131407277777063)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336165402) (lf 51132995510293) (lf 62129856897071))) (node (node (node (lf 1679505) (lf 8255266875) (lf 1679505) (lf 1679505)) (node (lf 2066251531580122365960) (lf 139648178307096) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 3615931174303144902723) (lf 120410684874907)) (node (node (lf 46732801155093) (lf 3211535) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 43985364615176) (lf 17248805085)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 14027448519) (lf 136904835915945)) (node (node (lf 2214846489) (lf 12080021511) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 990910679573217428) (lf 132507192058063)))) (node (node (node (node (lf 1597573) (lf 62129856716849) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 16912449543) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 999917878962176198)) (node (node (lf 1302663) (lf 69827176546366) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 131953475846196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5704884293) (lf 14832853149)) (node (node (lf 10256524826167014998022) (lf 3326241) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 7583703081) (lf 58829979607107) (lf 876643)) (node (node (lf 4093878299) (lf 57349) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 132505178579145) (lf 129207851638955))) (node (node (node (lf 1613957) (lf 1007699) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 14362001425) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 14564368585)) (node (node (lf 1204243) (lf 17249067261) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 119860189937736) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151012419) (lf 69825364451415)) (node (node (lf 18143619768329) (lf 3162419) (lf 18143619768329) (lf 18143619768329)) (lf 1482931) (lf 1679437) (lf 565285)) (node (node (lf 12684861589) (lf 13422362629) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 14295916739) (lf 925741))) (node (node (node (lf 6198790635083801870468) (lf 140754200363192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503532199) (lf 92369177608216) (lf 15503532199) (lf 15503532199)) (lf 34088887451696) (lf 51133398278171)) (node (node (lf 12013723795) (lf 3326211) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 126458199326806) (lf 11879686309) (lf 11879686309)) (lf 7896134315035445444742) (lf 17114587343)) (node (node (lf 101715094446217) (lf 3211591) (lf 101715094446217) (lf 101715094446217)) (lf 270246767524986916) (lf 1695823) (lf 127008828350631)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 414377900465750036) (lf 69826438324303))) (node (node (node (lf 1417373) (lf 8389615709) (lf 1417373) (lf 1417373)) (node (lf 252227970163572744) (lf 116559507521576) (lf 252227970163572744) (lf 252227970163572744)) (lf 15235326147) (lf 990912328639266970)) (node (node (lf 83418980840616371454885892) (lf 3326223) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 128107132035271) (lf 17248805073)) (node (node (lf 10404369013426366930962) (lf 3318163) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819308723) (lf 14966972619) (lf 132506789159081)) (node (node (lf 10805829785) (lf 13422362631) (lf 10805829785) (lf 10805829785)) (lf 8389107771) (lf 1761367) (lf 140203773485287)))) (node (node (node (node (lf 1335443) (lf 132507192074417) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 10200743953) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 999917878962077846)) (node (node (lf 1695903) (lf 572024230268092478) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 109963645616186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 139103053766861)) (node (node (lf 10671562903) (lf 3162407) (lf 10671562903) (lf 10671562903)) (lf 132503030849705) (lf 120410416455883) (lf 6913024067)) (node (node (lf 6241394717) (lf 139269) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 1728595) (lf 129207784521898))) (node (node (node (lf 319495) (lf 679987) (lf 319495) (lf 319495)) (node (lf 810742502202318980) (lf 15435874321) (lf 810742502202318980) (lf 810742502202318980)) (lf 17114325179) (lf 119311307448473)) (node (node (lf 5570207763) (lf 141304224751857) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 136352864600136) (lf 3288703019) (lf 3288703019)) (lf 98531217785703672605851654) (lf 69825364418639)) (node (node (lf 252215324504653832) (lf 3309875) (lf 252215324504653832) (lf 252215324504653832)) (lf 1532083) (lf 6241787981) (lf 61029808136231)) (node (node (lf 1302559) (lf 14362001413) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 14430134419) (lf 1024045))) (node (node (node (lf 368657) (lf 8523849851) (lf 368657) (lf 368657)) (node (lf 15503581351) (lf 116558433779736) (lf 15503581351) (lf 15503581351)) (lf 32989107322912) (lf 4501419935184131276826)) (node (node (lf 7748434236364146507923) (lf 3227913) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3195211) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524872212) (lf 5302214727) (lf 8781695141208057757862)) (node (node (lf 12819095707) (lf 139271) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 121510330785989) (lf 110620845065368920025317422))) (node (node (node (lf 253969) (lf 141304224522429) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 14161633475) (lf 68725718605909)) (node (node (lf 117110136283283) (lf 3277077) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 128107132035269) (lf 17248788689)) (node (node (lf 120407060603027) (lf 3244397) (lf 120407060603027) (lf 120407060603027)) (lf 12819308695) (lf 16040845519) (lf 1080992019110232232)) (node (node (lf 2617548835) (lf 14362001415) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 52232641372183) (lf 140203773485231))))) (node (node (node (node (node (lf 286727) (lf 8855513644349823500462) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 15436144742) (lf 3422904355) (lf 3422904355)) (lf 8389107757) (lf 119311441748167)) (node (node (lf 385055) (lf 140754468700348) (lf 385055) (lf 385055)) (node (lf 101716705222793) (lf 102266661453876) (lf 101716705222793) (lf 101716705222793)) (lf 4899512387) (lf 68725718556701)) (node (node (lf 6641530511650192507012) (lf 3162395) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7969930299079227113608) (lf 999920078052524192)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 104465954128038) (lf 12396576851988690042896) (lf 7449960491))) (node (node (node (lf 73733) (lf 1153054011731804368) (lf 73733) (lf 73733)) (node (lf 3020234789) (lf 12080783412) (lf 3020234789) (lf 3020234789)) (lf 1564735) (lf 119311441764505)) (node (node (lf 270353) (lf 140754603065566) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 128655343566906) (lf 102815948431523) (lf 102815948431523)) (lf 954875284611965060) (lf 16980353229)) (node (node (lf 14429642899) (lf 3195179) (lf 14429642899) (lf 14429642899)) (lf 1466419) (lf 120410416439491) (lf 15504007331)) (node (node (lf 10805813403) (lf 10201636888) (lf 10805813403) (lf 10805813403)) (lf 12416622761) (lf 6107619411) (lf 1024107))) (node (node (node (lf 1630343) (lf 15168323762) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 16107315312) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1144019321196232862) (lf 136903761928345)) (node (node (lf 5570256915) (lf 3162371) (lf 5570256915) (lf 5570256915)) (node (lf 401453) (lf 126458065109076) (lf 401453) (lf 401453)) (lf 118211393167559) (lf 14967070935)) (node (node (lf 119307280507029) (lf 3309887) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 14027432139) (lf 128108608643271)) (node (node (lf 4228112411) (lf 15436128358) (lf 4228112411) (lf 4228112411)) (lf 2287666513556575436826) (lf 51132995625029) (lf 62129856929871))) (node (node (node (lf 9887797121271134814212) (lf 8523833435) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 131951596797976) (lf 22542605918217) (lf 22542605918217)) (lf 6644342851) (lf 121510733373595)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (lf 360328107062231048) (lf 9371950412022486253726)) (node (node (lf 7969822190145161560200) (lf 3178845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 7449862223) (lf 132506789404873)) (node (node (lf 8191210140627843104918) (lf 10201653272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 121510330671253) (lf 132507192090831)))) (node (node (node (node (lf 9518817198302440767492) (lf 1974385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 16107233392) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 122609976631447)) (node (node (lf 1302673) (lf 69827243532351) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 14832853205)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (lf 7583703087) (lf 8560262142083443753096) (lf 1153042465383121056)) (node (node (lf 981886983818403986) (lf 3162491) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465551376534) (lf 132505178595529) (lf 131407411962059))) (node (node (node (lf 1122437) (lf 9445818464106941382832) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 13422960712) (lf 95119098552483) (lf 95119098552483)) (lf 8523341871) (lf 136903762043081)) (node (node (lf 1319057) (lf 140203706269886) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 139650460008506) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 3178801) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 981897982156300482) (lf 811077)) (node (node (lf 10805813397) (lf 12080685108) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 6107586579) (lf 8389484589))) (node (node (node (lf 79791760533807327459983364) (lf 141303956054201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 16912621692) (lf 127004935774371) (lf 127004935774371)) (lf 4228325425) (lf 52233044189259)) (node (node (lf 12013707411) (lf 3227907) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 14967038159)) (node (node (lf 119309428007063) (lf 3227973) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 14832771277) (lf 128108608413863)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 4501275802401721630746) (lf 50583239802948) (lf 69826572574799))) (node (node (node (lf 1286277) (lf 8255135803) (lf 1286277) (lf 1286277)) (node (lf 252227970163589156) (lf 98967321215016) (lf 252227970163589156) (lf 252227970163589156)) (lf 13356277955) (lf 999920078253867210)) (node (node (lf 46732801187861) (lf 3244303) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 114912455614661) (lf 14967054545)) (node (node (lf 50031738707987) (lf 3162463) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14966989007) (lf 128108608430249)) (node (node (lf 2214830105) (lf 12080701492) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 972894631594852500) (lf 132507192058031)))) (node (node (node (node (lf 1204359) (lf 62129789599792) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 16912539772) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 8191327264458147414166)) (node (node (lf 1433735) (lf 69827176415294) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 121510733455565)) (node (node (lf 10256777031044682629126) (lf 3178789) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 91882494582086001678942224) (lf 12175256455500821782594) (lf 811075)) (node (node (lf 6241361947) (lf 1105925) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 16174948557) (lf 130857656139978))) (node (node (node (lf 1105927) (lf 1007667) (lf 1105927) (lf 1105927)) (node (lf 774711505958748292) (lf 14362484822) (lf 774711505958748292) (lf 774711505958748292)) (lf 11732696719070832476190) (lf 16711885013)) (node (node (lf 1543675923) (lf 141304358969585) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 126457259802696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 52232909938719)) (node (node (lf 18143619751945) (lf 3195187) (lf 18143619751945) (lf 18143619751945)) (lf 12550840499) (lf 5167996997) (lf 6577225764)) (node (node (lf 14832345237) (lf 13422862408) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 14295916691) (lf 8389533773))) (node (node (node (lf 7379382255801213173892) (lf 140754200232120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 98966247473176) (lf 11745419427) (lf 11745419427)) (lf 34088887451680) (lf 52232909905947)) (node (node (lf 14161207443) (lf 3350935) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 128657222615126) (lf 12685025453) (lf 12685025453)) (lf 8486430125394151096454) (lf 17114587295)) (node (node (lf 119309428007061) (lf 3227975) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986900) (lf 5436465223) (lf 131407143297191)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 50583239688212) (lf 69826438324271))) (node (node (node (lf 1679517) (lf 8389615677) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 999919527894007962)) (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (lf 114912455614601) (lf 17248805025)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (lf 12416606375) (lf 16040714443) (lf 136904835670185)) (node (node (lf 10805813401) (lf 13422878792) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 52232641470535) (lf 131407411994831)))) (node (node (node (node (lf 1597587) (lf 141303419363537) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 10201735192) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913260) (lf 999917328870719638)) (node (node (lf 1695919) (lf 141304358887647) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 116560715481146) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747322053) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833321) (lf 129206509478091) (lf 6913024035)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 5839167571) (lf 1071985919098699946))) (node (node (node (lf 581639) (lf 67076786634802) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 15436226662) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 136903762026649)) (node (node (lf 1812127763) (lf 17249050873) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 138551887888456) (lf 3020251173) (lf 3020251173)) (lf 98531217821735768226848774) (lf 69825364418591)) (node (node (lf 252219172996694024) (lf 3277117) (lf 252219172996694024) (lf 252219172996694024)) (lf 1466531) (lf 663629) (lf 60480052543558)) (node (node (lf 2214846491) (lf 14362386518) (lf 2214846491) (lf 2214846491)) (lf 34638710399027) (lf 14698569923) (lf 13429788193594112835628))) (node (node (node (lf 630801) (lf 8389615723) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 117657945423896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1597507) (lf 4501428942383386017818)) (node (node (lf 1220629) (lf 3178765) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 1646665) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447603) (lf 6375989323) (lf 1044962122311188646)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 121510330785941) (lf 110621361578709332567638062))) (node (node (node (lf 385041) (lf 17181941980) (lf 385041) (lf 385041)) (node (lf 128104447402121) (lf 131952670539816) (lf 128104447402121) (lf 128104447402121)) (lf 15235375299) (lf 51133398294557)) (node (node (lf 99516339658901) (lf 3162391) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 128107668906181) (lf 17248788641)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 12416508055) (lf 8781650092566125297862) (lf 1117020816129196200)) (node (node (lf 2885984291) (lf 14362402902) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 51682885648454) (lf 140203773452495))))) (node (node (node (node (node (lf 286739) (lf 9372026984762365821102) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 15704342535) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 122610110881943)) (node (node (lf 647199) (lf 2089087) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 109963242962996) (lf 128105521225897) (lf 128105521225897)) (lf 46734412128323) (lf 12839352759550854397980)) (node (node (lf 7822122132367603810436) (lf 3195163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 1153043565163249824)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465954128022) (lf 12396716465226540220432) (lf 7181459499))) (node (node (node (lf 172037) (lf 1153054011731804336) (lf 172037) (lf 172037)) (node (lf 3557105701) (lf 12482723857) (lf 3557105701) (lf 3557105701)) (lf 4228341807) (lf 14564384969)) (node (node (lf 401425) (lf 140754603065534) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 131953878499386) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 16980353181)) (node (node (lf 14429708439) (lf 3244331) (lf 14429708439) (lf 14429708439)) (lf 3959857203) (lf 129206509461699) (lf 15772442819)) (node (node (lf 10537361557) (lf 11274616837) (lf 10537361557) (lf 10537361557)) (lf 12416622745) (lf 5839151171) (lf 876621))) (node (node (node (lf 1122313) (lf 2039929) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 16643981329) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 4228358201) (lf 9150562459341049888920)) (node (node (lf 3025491222364862709779) (lf 3187075) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009381) (lf 128657088397396) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 14967070927)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (lf 31339638579237) (lf 13758980293) (lf 128108608643239)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 4501284810151336230954) (lf 51132995624981) (lf 69826572574823))) (node (node (node (lf 1286289) (lf 8523833403) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 136349643374616) (lf 26940786663433) (lf 26940786663433)) (lf 5033746499) (lf 122610245066907)) (node (node (lf 29139004497941) (lf 3326221) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 40136872591368) (lf 14967087321)) (node (node (lf 1269787) (lf 3195229) (lf 1269787) (lf 1269787)) (lf 6936804533563976614036) (lf 4058707078566841499718) (lf 132506789404841)) (node (node (lf 1318945) (lf 11274616839) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 990910679573217476) (lf 132507192090799)))) (node (node (node (node (lf 1204357) (lf 7584211025) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 16643981319) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 118211661586583)) (node (node (lf 1433745) (lf 69826438225983) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5167980613) (lf 14832853197)) (node (node (lf 47830433718291) (lf 3211553) (lf 47830433718291) (lf 47830433718291)) (lf 3288703017) (lf 1663051) (lf 1859683)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 16174948559) (lf 131407411962027))) (node (node (node (lf 1220741) (lf 1153054011328954544) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 14227767313) (lf 99517145063587) (lf 99517145063587)) (lf 8523341855) (lf 119311441666201)) (node (node (lf 1450129) (lf 141304359002361) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 116561655005256) (lf 129205167055019) (lf 129205167055019)) (lf 56630151028807) (lf 1826911)) (node (node (lf 13745439023113) (lf 3211569) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 1053955576194228418) (lf 811045)) (node (node (lf 12684894365) (lf 12482723845) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 14430150867) (lf 1024113))) (node (node (node (lf 79791760605864921497911300) (lf 136904835801273) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745435815) (lf 17046683665) (lf 11745435815) (lf 11745435815)) (lf 4228259873) (lf 52233044189211)) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 17114587351)) (node (node (lf 101715631349909) (lf 3342661) (lf 101715631349909) (lf 101715631349909)) (lf 31339638464533) (lf 14832738501) (lf 131407143526599)) (node (node (lf 3468267126628559306774) (lf 16643981317) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4501284809600976371738) (lf 50583239802900) (lf 69826572574767))) (node (node (node (lf 1417349) (lf 114248139091603012690067514) (lf 1417349) (lf 1417349)) (node (lf 252224121671548936) (lf 102265856147496) (lf 252224121671548936) (lf 252224121671548936)) (lf 13624713411) (lf 999920078253867162)) (node (node (lf 83417800140907063963435012) (lf 3260687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (lf 128106595147973) (lf 17248805081)) (node (node (lf 10404224882845128286226) (lf 3244383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 16040730831) (lf 136905372803273)) (node (node (lf 10625473221738958618640) (lf 12482723847) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094124077) (lf 990909030104334484) (lf 140203907735759)))) (node (node (node (node (lf 1335431) (lf 141303419363561) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 17046683655) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 999917878962176150)) (node (node (lf 1695879) (lf 572024230268092478) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 112713432342723) (lf 139103053766869)) (node (node (lf 10268893331) (lf 3227941) (lf 10268893331) (lf 10268893331)) (lf 97318524526761) (lf 12175328513094859710530) (lf 811043)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 16174948553) (lf 130857656139946))) (node (node (node (lf 73735) (lf 811091) (lf 73735) (lf 73735)) (node (lf 810740302977712260) (lf 14630469649) (lf 810740302977712260) (lf 810740302977712260)) (lf 12819325103) (lf 14564368537)) (node (node (lf 1812111379) (lf 17249067257) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 128656283091016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687948871) (lf 69825364451407)) (node (node (lf 31338296188949) (lf 3227955) (lf 31338296188949) (lf 31338296188949)) (lf 12148170915) (lf 630859) (lf 1892455)) (node (node (lf 14832607389) (lf 14227767301) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 14698602707) (lf 8389533741))) (node (node (node (lf 7379454313395251101828) (lf 136904768684216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 34088887386144) (lf 4501428942933745877066)) (node (node (lf 12013756563) (lf 3178761) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 131955757547606) (lf 12684992677) (lf 12684992677)) (lf 8486466154191170060422) (lf 122610245099727)) (node (node (lf 101715631349897) (lf 3342663) (lf 101715631349897) (lf 101715631349897)) (lf 252230719546621972) (lf 6376005711) (lf 1071984270166999238)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 119311307530437) (lf 69826438291535))) (node (node (node (lf 1679533) (lf 8389369917) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 119858042454056) (lf 101716705222823) (lf 101716705222823)) (lf 14161600707) (lf 1810525)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (lf 128107668906183) (lf 14832836817)) (node (node (lf 120407194837147) (lf 3178861) (lf 120407194837147) (lf 120407194837147)) (lf 12416606359) (lf 14966972615) (lf 1117024664621465800)) (node (node (lf 725166411895472272) (lf 14227767303) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 52232641470487) (lf 131407411994799)))) (node (node (node (node (lf 1597603) (lf 141303419363505) (lf 1597603) (lf 1597603)) (node (lf 2751766563) (lf 11274616849) (lf 2751766563) (lf 2751766563)) (lf 1135011022429913244) (lf 14564384981)) (node (node (lf 927837191354318982) (lf 141304358887615) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 117660227125306) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 918844288368394372) (lf 14832804045)) (node (node (lf 14429659287) (lf 3227943) (lf 14429659287) (lf 14429659287)) (lf 797232803100295312) (lf 120410282221763) (lf 7181459491)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 6107603027) (lf 925803))) (node (node (node (lf 1122439) (lf 1859795) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 15704342545) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 16711885001)) (node (node (lf 3422740499) (lf 17249050865) (lf 3422740499) (lf 3422740499)) (node (lf 368683) (lf 139651399532616) (lf 368683) (lf 368683)) (lf 98531217821735768159698950) (lf 12913148743045081579550)) (node (node (lf 252219172996677640) (lf 3309885) (lf 252219172996677640) (lf 252219172996677640)) (lf 1466515) (lf 6241755205) (lf 60480052543526)) (node (node (lf 2214846487) (lf 14630469637) (lf 2214846487) (lf 2214846487)) (lf 33539064487979) (lf 14698569875) (lf 1957999))) (node (node (node (lf 368669) (lf 8389615707) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 122610379350219)) (node (node (lf 29138736029715) (lf 3195149) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (lf 40136939708425) (lf 140202699612319)) (node (node (lf 7969822190145161576596) (lf 3178833) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995733) (lf 7449731147) (lf 1071984270166769830)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 117112149942421) (lf 110621361574202983892762670))) (node (node (node (lf 647185) (lf 17181941948) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 8338874188302428700867) (lf 68725718605901)) (node (node (lf 117108525703317) (lf 3211543) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 128106595131529) (lf 17248755921)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 12819259543) (lf 1712209) (lf 1117024664621220008)) (node (node (lf 3422855203) (lf 14630469639) (lf 3422855203) (lf 3422855203)) (lf 4094074925) (lf 51682885648406) (lf 140203773452463))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x224c4e986b310fe22fc4df89cb0b621f1c3e1884513861c844e345f780022ff44db89ab066604345d88bb7084a22542fb86b3107a26fc38785b110892ede1998bcc976320e45d84001937600040868bb6977b1a5c4414bb7906600ac01385d1176e26da000c10d162a273c4dd8001073600a4013802506b60d5c09f844b17792ea612984e5989e270a000cb15139e0e844dd810d004e00945d4800113ae04fc0f38bd880032ea458a89cf074226ac19989bb021a00ac01380250002264c09f81e7037e045448088cf11da2f0c4e18bd3136e175461385d117b619dc313859b137e26cc36284e4975326ec0868bc713ae2f444db86cf0056009c0128ba90ba2189c2cd89b3184618725e3cb15139e0e844d58333137604340158027004a00044c9813f037e045448088cf11da2f0c4e18bd3136e309c2e886ef0b362f1c30e4bd78aae30a25e9c5af17a6187c2128617071a1b345eb4bc386662f0c2128bcd871a0e1c11e8bcc97b32f444db86cf0056009c0128bd917512fe6350888492db263c4b64bd98c4e17442ea89b30b3619dc272c61d0e12129c2bf84e4978f00ac01284a709922f1a479c97511ab022c46a88f297532f4462e4b15962a2f645d489ab07262ea44d5883517392ea65d48bf897b32c540868c3117b2311262ac3f907912f6662a8bf1170e10941ce8bd9134d31561c989aa98632c5462a8c310c6a31965fe89b6986330c461589ab0052009442a83ad134e09cc014802708a20d6a631c8410f2d30fe0c28674984b16dc6124b159376043458a8c3e98c30e3c42a4b158c5226744ca802307260e744d589a717e22e1c127824b162a186430b857703c6027a61fc9bb0c5230fa62fc83b0ba130fe08689bb18aa30fc62ecc27136d30fe2d78619094e00ac01284e7187e26ca62dc46d09a931663eb889098af0ea442b4c278056009c6134c55917a23045d94c538822220a628c18507d12f5e4ce89950046096c12c8bd7013d313e0158029175531363e38c4b8e221cf2624c4b1188f1c443a04c45871e00ac0128393073a26ac4d38b8704a6214c4e18775136612c42734bb39766274a621c7110f8e1cfa620c2530eb12d7619d8b5c987f00a4012885510a20eb43b789a7139630f6189827298771b8461cc7fd114930de2648756986b094c5dd4c3385fe027a618c027004a04fa617c629185530b63b1885098570ea442a4c298ab22242613c5d117b6166c4df8c258d8a185a611c4a709cd30862cb8c1f8ee620ba60ec7c71125306e3b78850983311b42f34c178992186a60ac49d0bcd24164c789049827204422c4c118eea2ee2607c8950aca224a606c33507c5302e045817111d630264c88906980f17f42b18890980b1f344484c0390c2216c4d7843b13ad2f361d28bcc980310441f14bff8f9e224a5ecc8b713ae094c5ec89c297fb00ac0138bf297f70fac43f4bf98056009c1d488550c6a2fcc4db4bf78b1e20aa5fac8bf10f92fce2ce85d097e30ccc1d4838697df0fcc43c4bed8d422fae459887c97d3126c2f34be78d5e22425f2c7e9114d2f8e267861c97c31aa443e4bdf901e13aa5eec62310a92f6e015802717152f6646088930f8e272a5ebcb150da2185a5eac5af0c312f4e2d788950c3e1abc30b4bd18b5e187c5e7c6cf0c2d2f365e689a6977b20ec5de4bcd805200941374bcb8db618725e1c99b13262254449856517852ef601580270ba226dc2d7861f0c2e1abc3678bbc97931efc3ac4bc58b622f125e3c4e713650e0e19983a507052f16346866e97871f640454bc18c522e0a5dfc35713552ef644a89d697770ccc1d2838897730ecc42b4bb78b5e187c30b86cf0d8a275c43289be976b22cc43f4bb38f5e272a5d8c02b00521cd25d7c6d90c392eb6257873c97571c4439a4ba9916e22f44eb885b13a52e9e45e887e974b0cfc19e80209747262c48f4ba1933a265421c8437013d2e7e3b287e90ebd2e76014802706ad2e6e2648b8897331a8443e4b97896e17f42b2873c972b13243ae4955931625525c9c71910792e462d286b1171f12dc2fe4b8d894e1cf25c5c59f0ba12e262d786210c312e06015802517012e1e19983a907112e163b18b83918221425c0c4e70aaa13aa494c90b130a24a25bfc32707f20d4a5bec4910e692dee45b8b798c8621525bbc7b50f6e01925bac54910f92dce2d786230c2d2dc616e829a96d715e45b54b6f85621e725b6c7e10f392dae181809e96d322d44524b678e4a00825b2c52b056200825b1c7130f152d8642183d70cdd2d7e3f788b111492d7621d83e296b710fc37188ac96b316d44224b4f91ba2d3a5abc3e303c619ba5aac1850cdd2d4e4198b51892217325a7c7b300c92d3621d88ac96970cec1f14b498e4221125a3c0e50b9d2d1639f8b43847a0e325a0c00d04522c9259fc69b00f12cf61a0834300412cee19d83e0967301940f788df1322243a59bc8eb166b019446588de96671f0439f4b31918e0394597c8c500192cb6393852b0f352cae393872900412ca60768b27801a2c9603288c5131e2372591c41311052c8629486dd0cd92c3e4208b0e963f13243094b1d801a022c464899111d52c6e475808a963311cc2378794962f0eac0b14b158b7216ec0104b13849a1d72588c11f0c312c3e129875c961b08bc1b64b0b820217b2584c02f0196069c0c3808d00f1) (ReplayFast.packedGroup 6 0x29142ec8cab082228a46628a51116232cc41586770bc21efc3f48a31020e28f42e780cf01921cf42ce859f094e28d45d78a38998b02c4057842b11261efc65ac8bf105532ce458887c995732ac52483eb01ba231c512839b06b532ae0958a41016202bc03389a119661e7c52288bb105e32d43b185e10216041c1af801b003a033c64cc72b10891766520809100d6019c4d0886b10d228a451c8411021604142f085d9003a032c2978672923f1f4439e48cb8752232a464c7d10e7d231e520891f1442331446388c91956333450e8227144a0fac1c7821f044a1c4c3d28a4d082228a44358cbf199e27744ce80a103da18cc51680491931333e22a845b084a10ac189826114a2291445888a70f7e1fa439f8a3c999b089c1d38a24998309842294cab923e28841138a25043632ac6674c99993232e624284a909cd32ae52088c70bc2220c6554b258b4e2cba464c91f1442089c512821b1192232e19983689193231c6628cb91492247c5108a411956086c1138a250be6330450e83a3043e1c4c4ee899d014202344f08411145221ac65f8633145a0124199836d01ba03ec09f813b025206fc59284a9095a00344648389119608f447582710612022a592c04909ce13a429c8b24998304046144cbf8b5232f6197883c996732ac5204b258746087c11289dd133a02843198a2d0092121409f800d03da2c92463ccb91492331448f8a21044e289410d8a410e26019c4d08a310b3a1e9c6598cbf197a0db41b4849101ba0fac51685cf0c82287408383a30166231a65fca41123e2884112821f044e28946628a310b3a0e9c50e8cc10f4e32fc2e7848b196d330652087a5149a19dc3cf8bf51489231e10f822513ba2674050848b0b96003446288c711ba01940f68cc0998b247c5108227144a28d466283a7148233346554cd18cee220a666ccb9123e28841138225043e28d46628ccd1462289450e8a41016202bc056808f011a189c51684910f3e32fc5228677117e1c244418c951056181c367835d08221df4222874b0719333e199836e999b187c51a4cc5948232ac662862b1439332e2d085a3164d331648f8a211482187c6624cc981ba30a2662c227144a087c112821b14621e9c6648cc5192133264f089a101ba32dc1b6845d198f0cdc19c8020998b02c405688bf0c4e28b424885d50ba219dc2cf87090d8a28e2660c45b04d204fa65fc5d50b9a1e9c6604cb9923e28841138a25043e089410d8a410e6632e465f8a350c62188c50e8a310f4a1e9c3cf8a4d148a32d433b8cc38baa1734660c5a1196d32fe5208cbd1462290438987a50f3e29345228cb50d2e178451c836d0b4a32ca65ec7130b3a32cc2e88cbb81ba0db265cca41109a213c64a4cb793ba267405080e101d22c9a65ac8bb10f932ce1928335107a21ac5144c9d8d2e21f264acc951921247e48f8a3d0436290405780ab193a094c1474caf83da039c09c4cad884a0e32653c99111912cde59b808a923f2904648821b14821c4c6538caf144a08846568a510fa2218c12f89dd015e02ac050873f0e7a08f41478773145a12bc448889305d60734467c08b11da233c48f824499631e2c29b8514995f29041d28713015e02ac145823d0e7e1f445288cad916232ae3d28a4c994f1cdc10d8a410e2602c405780ab0122023c3d287a90f4e1ccc415882f149a1efc405877310fe21f46538ca30515329e1f58a2d04be1c4c1c7827b0e7e1cf40fd84b1095628d465386970c4a28e450e8869195620f465683a5144932b61928327145210ec1c68607115132ae4ee899d014220ec2d6800d118a231c46e891500ca08ac654c0e706a9329e33b8a310b9a167c3488a3897e703ac5f94ca5851e1efc651c23d0e7d32861ca832707da0d4a64fcc91148132763b38c909937094c1c64c99801a23143d388c7192f23740324c95816202bc4174c9394a21f0c5224c918f3e2912647c829148932363d08a4499171e945204c898b3a3212597c8c7165d321e25885fc990b03ac2e74c83880621e2640c0eb06a931fe04587db11e225cc4c34c7d931e256220fc46f0a8e128a20ec41f00e6107263dc5b10cdd31e6129829298ef16dc2d786ac98eb1fb412b875898e71a9443e4c7196ea14b2611c4d1184531be2a784a298db012409f469d8b6e19d4336861d01a21a740c34b3f8d3a2cfa635c6410e1531a6263875697ab18945ea4c678fd2209262ec7650eb1311641782f7104930c6125838898530ccc1b64c278d9a131430d4c238fd61d5a601c33516912f6612c838897a71bd40b14bcd8f4a271a5dfc3af10a92ef61da8854976f1c843ab4ba9847a0e225bcc63110ad2c561d78b788bef1f8c5b44001821a2c544e7800107460e6c4d389ab17522eea000c001021a00a401385f7106a2efc5de89d7133a26545db8c03088610ec22089d3013e26bc45986d310d622943fc89c6977b20d4014802710ce216c43289af13a626fc5df841117fa2ef44db494391de26144a14bb1847a1d0a2fbc001021a17dc5d889d6978f105c43f4bb18052009c0128bfd027e26dc0f38bb1176e26ac1ad83eb08062ed44e94bb1933a2654221843b088226bc04f86d3176222942b787090cee1a845f789d297871c645d9c4b10e792ec645988b9176517de0008029004e00945fe813f136e17dc1ab835b064a0fac2258403112a)) (q (ReplayFast.packedGroup 6 0x35721efc3c314a2293442d8d55148a064c2db8d03016202bc04780910cee21e467383eb1056202c3df8893084a2fbc6908a291a1e0f7c1f04ce7816202bc41587e119151a7634881928787355452281930b6e340c046809100d60f0c4588ce71ace22a44528a3d0f7e353439e84a70c3a10ec1bf869d108a11f429743c3949a35545228d511a06293433b88a517de0f0a6b8c863112535be3c983e89adb1f1c3e18a3d0e4229026b5c21716560ad26aac1930d2235025d2c9a113c22e92687c08d00ce0cec670c33f030d331e19d8844997f33843ca4c9f8f7e1e5a5bbc4910ba923764d089e1198e21121e1cd551451064e68180b1015a019c03586771472064c46e86ad0e1622fc5bb887b148a294443283c3146a327c449809100d61f1c6878a3d0a5a11ec65f48dd8d4223726b4c22706ad359e45887e91149343e3df8d0e9acb057450e4d63816202bc3d288290fc2290246ecd030162064c056870b1472293442f867711ba28d43d78a451172294443c83eb078534de52888b91a6d23762d788dc9ac329246a5c8c11a6d34e6126875891bb340c0c98a4d0cee02c4056870b1472217c4ee80a1133a1ebc52288b914a2320c43c8bef144a1eec3dc87a507d6101c514806514820cd446e898f193e23a444988950aca1ae404587d91a71348e3df88929a4310942158d229a2b16946434cf3890217321e1c6b30b4a0f0a64fc425193d32fe2678612993f0234033842b14520cec1f1818919de034430b43c390ca345432c8895064a059c21283c31a412fee19a884496ef22cc3854959894e241e2d78612832728e433b8193146a187c3138a31145a23b62cf8b5091d710ac4494193947219dc2d28193149218d431f88df146123162588c4a8783006c00f85c0832728e42d286f91a0619dc0c986b30d621ad452883c1146222944548425087628a443688c50742287432088df96a228b2462ca290f7e2774050899d19a617343c48a3d0e221244249848b107a32fc39f8a2d065a19040068a1d119a32dc4c583ef11da114c16f808a8f131fa43f98c9e8e3f23b404543c19472064c3598a510df218cc3508a4d145a02c40578d37078220aa2adc4b10c010f063df87e91a9a2ecc51e41939472169437c89dd0142267433b83c114a2219432b8659112222542fe85ff05de158c0e48467017a022c4758991120e237c4ad855b14621a845268d4b10f229140c98b768ab7334c2e681910a6a05bc28b83c30f1220f21e0ca390b4a019c03583c10ab61ab431b83a11439156e1c780ad015619dc3508a310742287466985ff01ba04340ad43c19472169437c8d030cee0f043508a3119a617342ad864119e5156e2ff8a1d025a22a42128bfb08a90f0651c85a50bfe17f44ee80a1133a19dc526885f10f2195c32c853707d6064c165855b08ce059c05e806511ba2d744c78a29118a25641e0800d0a2e1c7c41e4d5f811623bc4c28903022535761998844999f0e8c6678a209aab10ec6aa4d578b5e2c7a655c01d030a32aa59ec50514590f7e4f089a10f1e21141ef8b3c9aab22e46ae8d03011e02340348067115a0cec1f083e31aae0624677801b1aaa21126abc663030a355c42243df908614ac33a83df1659357643d8d59917235626adc3e9056234f26accd371499355e048808f13c226845b38b2b100935563c782b49a6320cc2ff4d039a6229346818d3697df21845f74d038dd6340a6a9c8611905340e6988d03149a34466888d518fc6322a6a7c43b114d35363f487e3147a1c645204d438eca1c4451e4d039a86340c048808d0d1a1b926a5c85b016235260578d4791221efc4154d45820205926a1cd43148a1b3c6988a4d14a2216c35780b1015e22443df86eb1055350e6988d418f5e293269fc3f3145134f63d08a409a771e7c5204d39969228f269bc7af148934d605680ab023e34ce1d781629a631a846814d2f883621fa696c7c10e321cf2695c4a719c134a65fd835297ab047c5ea4d27890217b2688c0b1015e20aa681cd030d9e3442692c2270e69348e5a58a289a430f8c5144cdd90c6337268fc4c90ed218b42854d1d8c5a215a68dc0eb06ad34663e388909a2f089c1a94d119a22294268ac8650cae20f4448850f0e1e1e243df8d138f2a2902688cd030d8a28e44328a310b3e1bac3578677016202bc32b88910a1e1efc4158a451a1f1f1c3e18a3d1482343639087949a17047c50e4d09803600743954d078b3a321a682c0b1015602444f0806b1342136c251850696cf27844d0872316cd340e5188a350b3a1abc33b80b101561b9c2fe85cd094e12042828cf29a0302b4055838f074233fe0b18a1c99fb0fac43c4cfb844e0d6a67cc227175533de189827099eb167435785fe99e712445164cf18b3a17fa677c08d00ce33b606c818899d702344f080d5025133a61d3816499cf02c405787e3105532563cf8c9499cb16742e64ce3841e2112670c7bf0e79337e1d68c7899bb1f0c4484cdb8b7e061a64acc95148933661d68388992b1e9464a88bb1499176652088c70bb2287431b8a310e2619045be8a2c99af0fac4414cd58766214a669c59d0b9d333e05780ab071e31e2666c2590ec1331612c875c8bb329043d2879f149a291445f85d8995714bc33a45d98bb229043d2887f1499176609580dd14821c4c05880af00ce26843d2879f149a) (ReplayFast.packedGroup 6 0x89c5bf4a0181f627f61b6836b13f30b5c11a49f58b6214ac291865f093e179a4f8c63913d31da442b49e5864e36424f0c52b08fd00864e6802093bf26f44f449d5937227924e0c9d513c126864e889de932b27644ca4991939226424c7c9b5131d26364d6898c931726944c54985938a26124bcc9a912f125ce4d8897292cf27044b3409f9342027a4adc9a112b5251e4cf8946807f00b401f4035932e00d24a0c023128127b60188de493330bc469a4057805a015a029c02d00a501560168054809b028c026404b8146012a027c0a3009d013601b804c809700dc025404f806e013a04fc999013d006600c809e802f005c04f4015802a027a010ca0d004127a64fe802093cb27e401049e1942a00824efca110041265650c802093232824010498f93ea00824c6c9ed0041262e4f28020930b2814010497993d200824b9c9f10041259e500802092b72784010494793be008204ac0950041024e0498020808b011401040438086008201fc03f004100d601a8020928326540104097812e0082020c041004101964a38064801b251c0064913928e244a045c9730115238e4c288e291a7261446948d1930a2342477c98b11dd23364c588cc922f262c48b49019316240247cc98b11f1236e4c588da92672644499493b932225e249cc99112cd24de4c8895a924b264449248f7932223da437c98f10dd23c64c788f0926b263c4a04923931e248a48dc98f123523f64c788fc90df2634437433192720cc2499c935066123c6499833091df24dc19848e792760cc2045c8f10115238e477808a80cb239c03248e191c20192469c8e300c90036469800c91a3234400648cd919a00325b7c72916dd36c60228db0995716fc6554caf872632ba711c7c1178536be0228dae9b770cf46dd4c01866a300263ac72518e92db63908b6c862b029c18a41ef814a07ba078c02701e103ce01380f2845700a4115411580720452089c0390225091601d8244848f00ec12344b9807a12e225fc03d097d12f601e84bc897700f425d4495805612522c2c0a90b090136012804c8097009402545878152161a027c025009d03be01380ee9c3b216c4494de5859e379269ac0af1c3931be3188d3498b7011462d4b71806631ba26dc04509b5134e02284d289af011426b44d9808a136226ac04509a9128601984a080af00fc02b459981621662082c02f0209041e0178106821300bc084431f815e0c7a191c0af064507de05681f680a700fc0294055807e015215dc2bb16e12dae0228b6a82530104094410b805e042a190c0af064108ee018823a84bb010c12e44a38066128a24fc033093d129601984a4847300c411c4235806208d211bc031046d379e0178de69b0b151c6c2441f8066107a710c62910a9387e11782330569387616683209c370cec6de4e1980ee108a70bc4d10ec1385629487949c27209c2b7882e9c2314a43908e0f8fea1e52706c0510a15382e294857c9c1301440b24e078d662b0a150c2a1060938160ee83e29c0716945604e0185520f826ffc19f10f123a6474808a9bfb14743ca4dc5896237126fdc6cf115137e620488789bef039c20483549beb067c1aa4df38ae21e52472c06512e623926f8c6b31bdf16942fe4ded90860f8a6f5c4750f29250e4a1808a994f329c0064c6398c60f824a6c98b129937a615783e0929726444a54de78196069c0844de5841a08e26f1c05102b5084e109821107c13786028850c9bbf0b3c1f04ddd8f7e22b26edc2f907d137663d28ac69baf16443824dd58fa222426e9c2b107c1374624087349b9f13043094dcd8b6e21126e2cdc50e7934763ba8d1c9b971dd442b4dc995921ebc5664dc78b4a2b0a6e2c8370c0134c669888909b8704341c54dc185f21e5a4a8c98f12a136fe3d78ac89b7b094c1c24dbb84b20e326dcc1df03c62dca6dbc4b10c0536d635e8894998b1c946624db3906a224a676c33b108a0f841f3843919d936c6269856b0af220a26d7c43916d536b641a83529b571aac35480789b531a9435380789b4f01d403b841a9b4b078c2224da386da0da40d981069b430fcc5524d9f8ee23352619c0431865367621d8d729b371fc421e88a6905b0c6c3f8882c9b3300bc01985ec9b2f18b460d4d95888622a26c9c62910a136461c88d169b1f0bd44154d8d8b5e188c2f54d8b83be18726c4c66f0ce211ec2974d878e221c4c57548e9931e23a26c2c46f0a5d360e01780330bdd360651e8d7f8d3a29341e181930cee1a34518859d0b9a124451687af148a358e3b28d629303263c4c04d7d864e0d4a6bdc43b071935e645788a491bf1a740c9868d11bd35de45a88509aeb19dc5f74b3d816202ac25384b11679237e52683c31a0602c40568677146216746a5870b0c7e237a6b9c33b071935ae158879a9acf14ac3ca4c95992a2902595c9a113c204945954d5786f621526aac78d0ce9354618984589a9b216c64143c3946a1a741e143df8c42355a1e1ca4d07860f7a65fc4a7197d330e0478069134227846b54b65902e1e521e1c3c314a2216c33b88790596064c2db8d031342278434686f91462185c3098125023e2fbc6418a1d145228945b284cf0992008451681f909221ee46614b65894e16dc51e8d5114a226844f08d4d0e7a1f445208b2b0f2a2d943cb4d518e1e35726a6c08f13422784048880b1656))) (q (q (ReplayFast.packedGroup 6 0x28127f0c39114093f6606e8fd29e7319dc6a94eb18cfe1a047444c619e72397c54088bd1ea231843148a750d663ed453b4c618d5e22f47da8c6114ee1acc53a8fd914e629d41f683271d620d527efc30d08a53f761c98c809d6303ac7584fdb8b3a29ca7ecc8bd0d423ee45b98fd902821c1a7ecc8bd0d423ee45b98707019206b40824fd79b1a17b434f8f5c9fab11b424f4fd38b621a342f54fd18f3e2b527e7c0eb1dc123ce47986be9f9b11d42b884d29f97224466e87c715d53ce64338e5f143e279c53f8a7d085622547e18893181e1f0c1f6832719420f1c1e482210452071c79c4fc98da21b347624fc78152029c40a4fc5815a02c41e187089f87219c2188bfe9f83089c76f4fbf835a1c327ddc48d09c53ece7dd8fb29f7b00bc01989b90d4217c27ddc0ad0162340c3864fb98d423ede2d785ea9f6b1a4443e4fb3815a02c43854fb1807a00e43004faf8b0a3eb603289629f570d5c598cb31192d3ea64718b1b12e21afc2cf8b351f4f123433c85cc9f4b0fb474f4b1f8c4e2c7a7d1c73d106e17f27d0c76310ad3d1619e8f449f3f1ebc5494f9d85c60bb41384f9b8b6e3bea7ccc71d047e1cfa7cbc5e71f2b11bc7c9c547093d3e463d98b349f1f3d0c2f74f8d8cee335a7c5c7af16013e261cc8a049f0f12c42714f8591b623827c1c42708522c727c0c59f0b993dbe2548f6e9eff03742f74f7d8f3e2bea7bdc5af0c42179a7bcc6250bd53dde17082709e9716c434b85ea8f0f3d2c0f74207840e1e1a7bac5470ce53dce3d78a7c9ee31dbc42b4f6f8b4e17f27b6c7af14153dae2d2883c9ed316742fe4f6380923d8a4f4c64513d134ce08f86311a653d9e32287691ecb0ebc42b4f639d8213a424184be9ec318b458f4e9188560fb47484f5f9c7619ca7aec46d09de127a7a6cf4d0cd93d6e6538f329eb316fc19f88449eaf1e7c57b4f55867a3d4e39488449ea3219c7304f4f8092139a745c7d31d153d360ee86729e97238c4884f3180923cc27a4c25b0ec13d1e01b803b044e09ba7a2c25507093d0e0d380cb02093cf61938f3c9e831c5c38a8543164d302e193835507920f1c07281c718153cfe3df8f349e7b0fdc6fa4f3b8a862cd279ccb1b124a0a7279bc3ed079132a619383f719513cd614b879687f70fec15f83c686171f3c1854f33886610c458d4f3197ae158c2744f2f8f762cd2796ca25002a006400b898c9e572c6c3dc8b349e5316bc2f64f27958a1f1c5644f258392070409e4f23981205c2790c68711a625a278fc019002a3c7600b89789e37005c4d04e839d0603c278cc6030bfa03040894f17816a16a42ff47878f0e0a7278ac027004a000409d4f13823e0582788c7210eb102f62d480bd0bfd3afe1cc8ebe980f1aec6034f0f8ac617f2786c6bb18b13c2e3d78a649def23a477b8b1a9e13124c59b4f078e262a42782ca930f8e2a3a781ca910f862a4a780c0e9027d3bfe24884e69dfb1d9461b4efb8c5e3a9277cc0e901c23bde64b8487194d3bd638b8715194d3bce2d085a3194d3bc610882b29ddf16dc3188ea49ddb03b40728c9711c22cbc775c8db047e01341374cf38cee33ca774c59d15b93b9e19e833f13293b9608f862f09921862771c25909a23b12770c4910ba13b7e05180a704e53b760b3866e9db712442e6883716f93b6617182ed04d91196232883c9daf173c2ea8eb30926325a5a3c5a3168d121e2d084870b993b563168e80925305c4494829c9da71c4c56a4ed18c622692767c6451d013b363948ecb854e1e5a764c32707ee3b1e07683549d8b006400a80429d8701241384ec1809213aa745c7d51d153afe1138d7c98170ba46054ebd8ae6361275dc6791ce13ae63f087569d6f0e641fac32707e93ad61ab85c9906e172439a4eb38b42168c5974eb194a63abe3188bbe8b5b16b44664ead8f7a01944bf4eab8c462142754ca3b14062cda753c5af0c4a3a9608f86169d4716ac41e4ea1848208fc58e4e9f8626114a74ec11f070d0fd61fa8e9b84460d4a74cc27304e207ec1234e979b5621f274ac5ad0b5605ac58e4e9386262052748c3130722114a747c57909a53a362bf87bf10490c2e18588149d172c6c3d38b349d1310cc2188b369d0f21041c34e858c7a2efa0b6c16d164d3a0e47c88e09d031da44284a399472006400a801712cd39fe3228bbe9cfb0c9c41e4e7b8f3e2bfa734ce6902dd39e624584ba9cef219c4368ae89ceb0cf412e4e738cee21f2738c4930b9939be41e8e6d8e222b4a735cad50fe62b4a734cc091635399e2d285fe9ccb0e7c731c39514d9398621588949cbf0fb44f24e5d90ce21945504e5b85461e6272cc6e10dc6006272bc56d0aee142a72ac7a51321394e0ee81889ca30e8c02482729c9f0bf418082189c9b095c3b04e4b8f4a2bda724c2b10f2d391e2b987949c8b1d943ab4e4390c221745524e41808a010430c4e3f8aee136a71ec85f10ba2b82464c719119138ee0ee81869c731e9457d4e378f5e38d63d28af49c6700c4017836c9c631ca419b88449c5f218442d8aac9c5b16cc39388449c5707840944e29893a1412713c4990a093896391875680af02ac02b4de58e4e1ca40104d918bda06d42f34b5986722d6269ac125070d286642f88611541285616687969403006c19c8a0094231d643b084f70efd283603a8186941301140218760940b) (ReplayFast.packedGroup 6 0x23a24a4c94911ae01340758494a19b02dc0b750cb891e14ec27150c9806600b42cb86270a19431e019802f218b1a5c861c5b10bdd24f6469893ca18321942cf85d10e6220f285fc00f002600444ea86371f7942f63118d998b5e366285dc0130022003c840c6290c8618fc4de9081131542e60098011001e275431a8fbca16f0abc04f50b592aa12ea859c7a1004142c62d88d82a10f187431084d4a0c7013c09d4ef7871e0a2a697c10d023e421a1aecef706760ccc1ae806f00da34ba77bd06313720cec4d88011001e004c199898d06ba22cc77b89d8a15f004c008800f0cee1a444b390ad8b3e173a855c7cd0d762262854c0491369429e22c819908a5429645988a4a14714e429d8ce4a143427422a909f8336065c669509d83420674669509b99ae114a84cc0130022003c389871113221fcc4e2509587aa0aca1aec0130022003c1ae4c058d763012849c6c91151418e0098011001e210c019802f0bde1a841aec35d1381418659a81cb16350d760098011001e0d74823505b84520ffc1a9435d801e0044009905b001e0044009906113720d744ec8333131a3bde1f68ef6a0c30d744ec906120c541b6157879686bb22e41ae906d212a424c4ec50978d2e17ba84ac35d00260044007838f064a0ccc19d898d136241841f68e5f137226a464083ab134941b60098011001e41b44ec87bf20b623ae43388eaa0db0d740098011001e0c943f487f10fde1f8c4c2809f13921c6483680130022003c37186df137a259c4348f6aa1270dcc45350918f4a2722847c5cb06ad42263f08efc99eb20f439685cc86bb004c008800f066626341ae89d519ea2764830c0130022003c82d8867002600440078033005e210c2f7867707da21e484489c099eb33d42219061006600bc421800f002600441ae89d50bde36643f786e711490d760098011001e0ccc4c6835d07d6100c43f89c0a11b13244e24f138da62d7a67ac8a711521fc43f786f18daa027a1aec011001e004c199898d06ba26841ca83250de232044c546f18022003c0098333131a3bdc4ec835d13420e5478986f10c56277a378cf13005e00b4378815b021a33d2378c1e708aa109437888a89e2700bc0168161021a3c4c4de8cf586fe33d44544ef7867626c4433842b00260044007835d13420e54192899f132e008c1aa83531d920f1c1e48893112a303c22980e503fa0b0417481c71816193c77b508b83ce056a844c843006600bc35085eea10f33c44de50838fe21fbc04f435d86ba418a832ceb3122a08aa827c75905e60c7a821c7150e2e2cba1aec00f0022004c82789c1117a0d72768c06f005a00c4148829505e60c821aec35d20ca0e3c1c98ed110a90d761ae89b520ca410c4dc8491001e0044009904f1382420c843898b01d621f433b85d4a10f18c4842c3b710a9420e00780110026413c4e08979044e0c94694435d801e0044009904f13824194316885506ba21fa839c31304d9413e201908320e60c940098011001e413c8235083a1060e3c8328393134a3c4e017802d1e25420e839906500260044007863113160e5c82889a8a0e741940098011001e41cc1c788570c6241f61c9898aa0ef1eec38a8717164d41ce832904313720c940098011001e41cc07589a50c62215c1db89790806345a839c32520e3100c1aa5065864a004c008800f137a41cc83b89b906662634838898b20ca2734460907d10a218fc840c9b520ff12445f9507d81d6004c008800f0ee235a44bc507b8e12212438250658022003c009906520f31ebc4e05071875e190c008800f0026419483889c0a0ef210c83ac6351b3141ce831838f001e0044009906513820e4c4d2864320e32154837c8c1208d419645e906510f941ae35989d886bb0d74037806d0676106a832c9bd0cee1a844dc906b0026004400783af20ca262a836c373115141ae4de86a1137219dc45e88550c7e26d42ce8b50a0d31e7c010506786ea1d62832cc8920c70ccc4d650618882027a82fc7590ec21da4269505d8886027a82dc33b12e541661778b36a0af1d040888ea0a0ab1fc4829c441114d41463b89046a09f004c008800f0ee2345c4bc504d81da412e249904989162c9a823c7af004141162b98672a087210c3118d98a08307dc37881d511513ede30f8fb6a07f0ed481ec10106d540ee1f5836ea07312c43a050378ede143281ac4b5096e2c72819c417083201e2225c44b02713a5e2098e96a06303ac2e8502f8b2e142a816c46d09b540ae1138a82a0530f8c16883e8a04f062472982e583a21c1214dc2e504020a6a812c40703da116a811c83906a527d62d88fd30d1a3d0c33789f50ce540860eb81f6a03f10ec1f04b4184422d0275cc7211d71407638b83291079406e1d48384a03300f459a9010a02f0fe41aa50158dc21ff445650138e461c944c850118ac2403e0e68b1aa01b169c2548600a017094c1d68290a013037c195835496671c645995007893a3dea802c017003201027adc4a9095a3d6a801c6b718b140063f087589fff00bc01985f09ffb18647fdc57718b53fe605480a309d628aa7fbc6b711213fd62cf86589fe703240824ff187be2b6a7f7c8bf17312fe645f8bf89fdb22fc7da4feb8d421a345734c6198c23f847b94fe9878e0af60fe82bd05393f867f08c609fcf03ac09d4fe581ca23327f1ca65072e)) (q (ReplayFast.packedGroup 6 0xa5489bc30708a5384e24380130022003c37889b9006600b42c68507094e131426389bd130a16748b04367890e0d7401780130022003c0188e1306ce26348b189df166243244c7508b887210dc04f4b31890e004c008800f0de226e41a7802d0062124459889a90522094c14a8985060e1c445be8221045244f40758351134a422c89b51639c260044007801300620d740178367131a121c37889b9069e00b42ce9163136a2cc44d4829104a626142589160a2c71bc44dc859d090e0d748b184a70c02458408689c5070e0e2412d84c70872027a8b1c033005a165c283516186ba1804623915d821a2ea28acc57f0b2e26d42488f869c270fac1ae91591c26276421d88b1070e229c45481e12105441e2538c469c27004400780132222263445f86f113720d3c243835d220e0e1c2128439086e114c04f83071c25441e45f80130022003c883810d0b3e45744de915f8d6617fa8aec0130022003c864811f136a3f3c4c5515b8b1e20928acc35d005e00c4037806d06da108a8abcbd70b0d121e1ae802f0062121c89a51558236027a8a2c5c7107a02e40ff88f09bc720cc43985cc890f0d3c0098011001e1bc44dc89970046378c4e690f313521dcc3b389b5130a12443888b7d0592088489e80e501d603b48a2853d0a86121c2758b2f22a7235c0255145933e265c0118b35192e2364597804b227f12ac273513d933e265c01185d10baa20ec75985431d8e325a879c99f132e004c0088023001e089c598898f0eca26145d58493091642041958329165e23344a4835b07fe100447049498916124c113899f132e008c07589491dda42ee1628272a103089c4cf899700460d5c74d80eb1dd92cc6113899f132e008c2488b7d1db620dc41c87170e2a150c2e88ec71d362cc26f1c34f00260044007906f0de226e41ae880d1bc625e43bc822706261e7c72f826d132225cc11e8721070a10e421b809f0fea44f26f1c80d069e004c008800f20de1bc44dc835d210226143bb8de3227e0e14388800f047a093c39f8c430f7e276445686af03c234bc04f86e11c55378e009800f00222034840898500de00bc0168031084a44b4145823d0702310c4ec843b13620c9c1f68c8108aa26940f38de2a1030d74037802d006244e2837c6f11372004c008800f1c66263483789c1117a420442a506f8022003c009906f0de226e4008800f002638cc4c690bb10a942c631a9099916e2152378c011001e004c719898d0de24374835c6770d4243ca378c013001e00448a2898b1c6626342e1834f133e008c4de906b1382100c3d289912132109422a81ed0de227646a6914d0f761ee479046f18886110404f86f10ff222943d788b9139942660098011001e26f43d2899106ba42c44ec8387070a38ac11e88ad0f7e42643f9873f130942c6008800f002638cc4c68d4d0f7619dc3dc8fff0c6626d48a890b112cd45464cf8997004616948a6868121ca10b48a7c42f166d41ae0098011001e38cc4de914506ba431c4b385a5221a0e1c0868e2b0bfe3ef4835510d801e004c00890c712ce10948a689d908863ef4220910ca29b21948a5c6b31129452621d8972a28f22c445451458c6e004400780131c6626342e18fff0cee42fc879c68d138243cc4b3507d880644621a7c0130022003c1c7834f13aa41f44d08e33072a263283ec38f002600440078e33131a41f4017802d1d0a18f40b286fd1ffd44de1ae8387021a047c4de89d18b3a156a1a7c011001e004c1c78e33131a0d3c1c88978869f44dc4e8838f069e3b441c791409c670d7471951419182214a1a7c013001e00448a089850e220e3c1ae87710eea00844da87af09222df44e08e33131a0d3c2ea8677228722f443e5141805a00c4805c76b201544de1c7835d005e00c489b50b7a26242da89fc35d070d422e017802d084a0e048458456a27b0d741c48761021a129c26889bd22771674300513984a636f4896828aa26f0e5489ac36d135944ce336857b0f2944c63fc86dd115944be0e081c3112944b617a8320a25722b440b88a8a253047c3158c24a0bb110482e512783ee1c2a892c2ff04b9448e2cd835d0ec20e34253860f021a18044de512180de01b421d844108861084789809ea23f0cac41e511d84ba0e32660c345002600440078979108e08f488d84251981446e1ae8385071a047c1dc4cc1887626c41f68cc119410b7e17582dea233080c0fd835285bf0b7c22951178aaa161a88ac9ad06ba00bc018903aa227120c593511186ba00bc018910f88220dba886c6d3013d442e3348798a21321745c946f18da61bc2883c87d0d22259a882c99f132e008c3a0873f0ac62c6c59a84931756087c2a18ef30b99440e33d910190be21e287fc59f0cf6173a87ec73b0bf93a6e1ff8e9aa1f70ffc1a990f98582114a87bc3eb07c53ca63128f28a1eb1d9c3ac50f390be320a878c2af07d143be2b0873ca1db0abc21e83e8a1d722f47da50e98806114a763c4011d8d439e45c88a4a1cb1aec25685fca1c71f0c6b84f41933e265c0118ce51e821cd2870c76b10ad437e8068ca6a1bb00cc017861f0b5e17a286dc6c5184a187431384a71dfe26d286cc99f132e435e44a8c0f11e543566539010a1a7100c64050d18d1a17ba7dec5c300de01b43508fbd11662204452841b208222a4384843d087e15bc04f50cf8fa6) (ReplayFast.packedGroup 6 0x42be0b58429039d3c2607080e904de09b40978f0921071ad467849498026004400789790e220d9c1a789489933004c008800f12f21c441b3834f193226e48548949874e2634113908317562df44a450a9834626f42ce86490026004400789790e220d3c4c58b972152432439f87bf21b204440879105215e087c137826d025e0c1c1898f0919a627343429159105622fc4e051058f7e1f643e589d9139a1b2487350d9869e004c008800f12f219244c590c921b6068c4de87110e7e1efc854859d172e33c435790d91e8207b488287d90f96276487389cca1b70c3c112826c9e83068c4de80130022003c4bc834f133e265c0118139027a03a40708f0908b209b4177821f20693c264cf899700460c3c18482691e123d0286cc6af0026004400781eb0d7a07344ec8455115a137c8a450c9a152068c4de859d0026004400789790e222e5c1a78241047e42bc67890c903d6073409e826708b14326120823f215e16744cf899700462c6c81a893901c2334c2e88139092607b47978688a15f267c4cb802322bd42a60d189bd0b3a004c008800f12f21c445cb899f132e008c3008c470e7a044408782411d422c6c245846b126e14dc3c18518a11b00cc016913ea10316742e8848b0e22267c4cb8023027604fc088810f03da3a841378271044a0c248824ddb896236662488f4e9b07165c81b4c998d1a360a0d1c033005e004c008800f034616dc64c90d113a932660098011001e068c2db9129131625e464c8c2521b6189c8544c99802600440078367069e068c2db8ddb13b21b1489490811b3244444e087af139a216c4c589790e221cdc4cf806d004604341bd837d024e32640fb908d136a12445be80491d820b2409d87b922ae03a47d6508d8e22004c008800f0c4e43242cb86130e16129c2628823123e027c18282af13214206009800f0022262c4bc898d077242f44dc80eb210525262a0848b1292121c8405083844e2eac83cc35b06ae0b2c200916e9933459c2db835d0026004483c87e5193141e61ae80130022027c3f38c989bb7068c6cc80130022003c39b843b0db2459c45488ad210600840098011001e22cc83c4d99834619242f980130022003c4bc8367069e26c484689ad074e262c6ed8d9913b1376e26f842b10ce23ac22a87d903d643626ccc0130022003c1b38979034642344d683a7131636644dc85b700da1b646ed8627136a012486d837b024e22a40c386f90cdd423672f89b09bb716dc38886d90c26185c253837b1bba1cf20d1cddb1362068c26fc3ed2229068e0098011001e25e46ed89b106ce0d3c72f89ad074e068c4c587b30f760b1416489cd138209cc6cc845b08a626e409a842b215e32cc4ec41a380260044007897912ce376c0d189b10e6e0d9c1a7899f132e00cc016802307520e9c4c58bab043e36644dc859f0ba2173407480e10a862cd464b8b2f09be263c313908d094e44fe28285090b2e1de2846c711133e265c623846b048209842888b1b0852114a26fc049227d068e4d8886d0e220d3c0098011001e1ccc72f89ad03460cb411f883d0b3e137c84641a393621c441b380130022003c1d3898b034627546ccc61f1b3143ce21288a8834721b44cf89970046167c249848b107a0cbc46688e10cfa05a40f680e90345376e00780130022259c0378ddb084a10ec845843713b2154c18f91710022003c009898d10ca25e41b3834f21e60ebc85e898b137203ac2cf82270e22267c011883d1756173c1ad8541091619f41ff916aa1e700440078013131a21944bc8367069e0ee460e89cd112a224c35787bf1d4e26e42c790f3105145c6432899f132e004c0088023001e44444e0889511261ae43ec88e90f761ee464b9169880e43de34088789bb7003c036873722ce0624009801121ee376c4c650f7801e004c008896706ba44444e0885f22d20f8a6edc0130022003c4bc8367069e0d741a282271bb60ebc85e898b137203ac87b835aa2df267c011916d8a82122c8b5c487192d376e39b835d0022446c6ed825ca2d30fac43c86770cf643744ea516786ba004404c81272239459635c8894a2c7049c1c6508d93aa42344c751618f4a27028afc11122ab043c81a51358812039c1ad4dc19b820972846c6211b3137061808dc0a0bb19ec2e64ed18b4a457a719c2271ad220e45be4e138fa235c226fcc4709be09ba598c30710511bc624287150e69121e4cb802306560ca4597436786ba00bc0188367136a2cc489a436780260044007848706ce3b444bc86f113720d7470989d91c6626f42ce908d094e18048b0810d138a0e1c263905ca11b004c008800f004200cc01685070a1215fc749879f0f7e2644846905d0dfe229a846c06f002202742b68569115a1e6421d82b29c6700cc0168e3320df189c2844e3386ba004c008800f094e1314264905d130a0e1411e8c469c27004c008800f090e0d9c0108ed112f238cc2538e13189a42344ef4e33806600b40098011001e141c2bf8e930f3e1efc3e38991176e2712709c6f1137216740098011001e0d9c010835d094e313430089c5021a131c1c3908b20dd0d9e1b389b10022003c0098e33131a0fb419386f113720d3c1ae8b31131e384c8378387070a397c1aa89a901d6093c8aa89a4a0df26c4008800f002638cc4c683ed090e41bc4d0834f005a00c42128ebf1352)))) (q (q (q (ReplayFast.packedGroup 6 0xc40f681eb091244444d884df04ca0d3c0098011001e0e944bc81a3133e265c011842b10ce303c449845305c60c4c58d88d5166a26243d387da80630d9c01689ad091244444d884df069e004c008800f074a25e422a845b08560c4c4ec89cd005f122401689ad06ba00bc018836f034627143f49121136b22c44534489805a26b41ae802f006240ec007801100262704132834f06ce00b44d683a512f2267c01187a5132212247a090250f5e1ee43998e51166a26d47ffc9611f5b0124760911709cd39460d189c50e420d9c01689ad074a01bc3d789cd0fc21d948278e509e83004c008800f13820d9c01689ad074a25e43d28991034627141838313139a1f847a08e51131d3d060d189c50026004400789c106ce00b44d683a512f21e944c88313139a1f8424482690e421ee43998ec109ce1554253876106f23eb44ea8f410f293eb63dc8265133e008c6f188790d0a3eb42c34f41834627140098011001e1e944c8872104ca0d7403888450b5e16c44de89670a5a217c2b98879115a45444ec4489834627140098011001e27041b3802d135a0d3c1d489a1074a25e43d289910e420d74037806d005e00c43d789cd0fc212241838e51136a0124137823d06de1084422879707a2448a728c1a3138a1d9462ec597105112260098011001e3944136898f047a3172132c0130022003c13280130022003c1b3802d135a0e944bc830f069e068c4e291111362137c3d484531322109421589d90fe622cc45342658f762702016c02d13921e7c13289cc805b003c0098011005a2754095848913820d140d189c506ba1c8442285af137a3d047ff910d07193ffe0078011002604ac01689d5091227041a281a3138a0d9c12990b907713d060078013002200b44ea835d03462714095848913821c8442285af137a0d147158f409f7b27343f087949e83043400780130022431c4b38fbd1da22762784c1d902513b5e0ec818893531acc66e4265801e004c008802d13aa04ac24489c104ca2fd2244c345034627141b380130022003c3d787a5139a26443f08721091225263b38c4089131c843f0806f00260ee485e87631d721d6412d831f1052165c6d8402d81d60d3c2fd80eb069e00b41138032890f18fc4284033933e008c1ab835b107610048b685d0805b068c4e2834f135203ac019802d00260044007848706ae3b1c110913d09261244245898f12921db44ef84c920dd068e1b3834f0026004400781a304be0eac1d2898b131a12244dc80eb0bf6121c1ab800f002600441b381a3074a26341d5898b091226e41a7825f01d617ec2438c8107da25cc76390d31e12277c4cf89970046088476b913d001e004400989c1133e008c24988d312d21a2486089d90d9e10ec45988a8890f03ac4cf80231076174424984910916121c46b8c97009e07b409f4f09869e0044007801306ce068c1d2898d0756262c24489b901d617ec12f8711133e265c011859d172e17442498491091641e411089490802428465781ed2012116c0888ca705c22c6a4a4c99f132e008c64b8b35165e236408790628bf70ffc114835a8b83135430e448980260044007836703460e944c683ab1316097c388834f133e265c011826521ba3ffc4de8633136a12c4623873d05da12244b390c71382100c8049119048a24744908ca70b4e40345cb8c870396022a244c011001e004c4c6899f132e16945c88c870d5e1acc35a89d90e3e3ef45d189c120fa0912132c0130022003c83541a386ce004c008800f04ca12241d4898d034627542d889670c6a42e484041a38026003c1b38489075e09940d185c30b811226132859b034626f439b80130022003c2fd898b091217f464384a71e8117ee0098011001e09941b383a7129226344ea90bf0b6218dc4e08f0912cd12260098011001e09940d189bd0e6e0d9c1ae802f006204ac1dc836f07d617ec0f581ed0912129c2588f41931e423431989b90b8342a42e0448984ca166c0098011001e25e438881a3137a2e5c1a7835d133e265c0118c470c0208f4120810d021e2c6c1c68ea1084a114c1878261166a12245d545fb84ca0d74017803106ce04ac1dc836f07d6166c0d189bd069e115421285fb188e180477cc23d193304341c645fb80260044007834f04ca0d74017803106ce04ac1dc836f07d611540e6845b0b3625e438881a3137a2e5c39b84a7096217ec4c7813d211a099c319873f1e8226e24a1c943086909961b380130022003c64c896704ca275483a8ef9131a0ee485f863721032704784cfff10be19dc6414ef980260044007835d006600bc018836f0bde0fac33b86a122022702132c1a3137a16940098011001e25e4388834f133e265c011894913163c241138225043e26b45cb908304ca311c39f84b51df2334c87f867d0cf2270459a8c9722222c6c59789b105de0ba443684df065e0f1a77cc99f132e008c070903506120bbc138813508b1099610f8225133e265c011824104ca2c6c474908101d23be433c8b349e13004c008800f12f22eac24584930e222df44a4898b034626f42d2834f133e265c0118b972106432439f90db1e123b646698b1b0cfa2cd2864c1a3137a420c2d280130022003c4bc8711172e267c4cb802304823a8447480e1021e257c66990ff1da218042c286771382276439d8e9319662732841c1112105) (ReplayFast.packedGroup 6 0x23a45208903069e28b42588db70e823c6482b810d047a0e0c510434f8e6e17cc05880ab01220d3c59ec50b205a14321a7c7110e6e17cc4ee80b1015602844ce809100d61dcc510839f0f762cf488d850509022c6439a84a30f7216c42f58c9701ba040450e834f2049446e26d84791bd52cf6388821f047e1cd462384811679343e38880b1015622fc5228c43189a129c2588b3d145a1204285873503f6446a661c7110be602c40558cc3149a22fc5228c4d094e12c459e8a2d0902142c39a82212235330e1a28887016202b4046806900ce0244438885b1a9a1e94211867714821c1435786e5112222543df8425085634845148d0f0cd20f840c28cc30f29446e39b89dd016202b4050869d117e1c1452287790d5e1f1c6218c4d04be22644d884b7085a233a88ac77122230eb4429510d88220cd41f051058976254c4ab8ca711aa087c170826c9f272c647c95101871244941c350dd803a041a86cc33506d24356206840f00f1432646a8988a18f10f43fd88ac97ff0b845ff4bb98ed62ee209bc45308ae065c09b81eea18321e43da83fd192d415e7d185fd0c061f5c41b85a70b52415a85fc3b3076a014a85ec34d21731cbc41e44838906172c1ad8355059207fc1958b26a16f16bc31185e68b5b16ac2d650a9866a40f284ac7eb0d9a15f2848c8650cae3fd444a855f038a02dc0c882ef11c61c7c58d890b119a3bd40b7908d865a20f2845c87d1b524206209887e9cd3197432b81c5032a39a283ec59f107941e62cb86330e0541d63b3906f84a21d62835c893181e44bc1718b1aa0c7268c50d88e4a09f1d643ab84c304b20112822c3951906100c5a388351b5a378c76389aca0671cbc811500f8b62411463d500581aa38aa4c5ca1d002e006400a898a9f93210c1c2838903be04a27dec36d019e368a74bc311166d003e0078e969e83003c8194ee3801e3f22762c00f2009394e0078ee29c83003c7624095801e0252049c00f012501060078040812f003c04b4043801e010a707c00f1c81011600780449413003c5044dab801e36aa6d4c00f1b51368e0078da2967f003c59f4079801e01e26f9c49f0bdd330643286b311210d7e350835e9683003c4218cc086bf21f445e800f012a220c6f98b411fde00844218841012e26841af85ef1c1e1e6c728c79f1321383e2a3852c9be70b4484a4d7b85aa0c825a0c00f10fa220c0498b41117a1bbc4d08fd306bf0fac19280dd06be2634697c39506a933063118e409683210c3378b6113b306a40c349cd8f7e1d824e4c2cf056526f600789bc938b155c80749bd8f7e1f1c504898493731c843b049b18d7a10bc44c49ad8926122c5a049a5906a20e405c889111261cf439f845f0406267e17590d4877b216c43c8891112633d41a581cd107202e41de873d0e7e158410182eb0116239a3adc7210fc21d6a4cbcb97096a172628c846a86cf1c440d1835d06cd137e2cb87650a0d122630085610bfd0d9e7508b1b04da0b1459a435d84823b6439f434f84c209a43a0873f027e04ec17181bf22a9068e112821f164d027e2ce85d1044e01b4245835706b60cac84e88cd05962382037c00f0086010419283271af625ca036c22106520d5a019d09d0596325a017c76f090d00b631f8e80804703ac7194013824e0e1a008c3ad0ee22162007c0130022003c1a78367004626941d383ab131a25e4113802d13b200bc4e4871310c61e943d489c1217e1cd401985c901da45bc41e402f801e004c0088367004626941d3898d075625e411383af134232844b981a3138a1c84017837921161fd46f98760805f003c009801106ce008c4d283a7131a0eac4bc8227075e2684650897303462714017806d1c2201c4037809e80e31c843fb906c80df008c4d28013001e00441b383af13420eac4bc83a7131a089c65089730236060c0f981e480db003c009801106ce008c4d283a7131a0eac4bc8227075e26841a78ca112e6068c4e2872106ba01b4038806f07c6062404d811b0a5a0e3411e826d06263ef2037c00f002600444b38367004626941d7802d13b20d3c1d58979074e2634113806f00da0fac211835b06a620e439a84890d66277c85f911b01da09948b74489802600440078367004626941d789a1074e263401689d9075625e41a7822706a620ec1ad80b912ce219465081a3138a1c844cf899700e22254448842f085a1efc3ca850f0a5a195c32e8553033e39a2017c00f002600440d189c50e4200b44ec80710d5e00bc4b3886511221efc3ca85730a5900be35780130022003c1b38023134a0ebc4d083a7131a0eac4bc8227069e32844b981a3138a0d74037806d005e0fac211835b06a6431c41c89b90e6a34bc076916f071a099611e90da805f1c841ae83e107c60abc0ee86691c1e027a016c00f002600441b38023134a0e9c4c683ab12f2089c1d789a1194225cc0d189c506ba01bc036843b005a27343f48be5115a22c44e08423203e2d7472981dd212210ec85b402d801e004c0088367004626941d3898d075625e411383af13420d3c65089730876068c4e2835d06261e7c1368991047a330439087f30ec20e344de88ad094e043435786028047068c4e28367069e004c008800f005a26b41d28979091244444d884df0046276401788b300420c4c3cf845313221094018c7f3114d008e1b3802d135a)) (q (ReplayFast.packedGroup 6 0xe22891c99d014223844ee9123047e23326ffc40906b636b46ff512393ba02844ce88e1192e23344918329053e0822882ca3d12b620fc38780af0156024414a828b0ee608f451684d50e8212c451a81250c3933fe6888a5110b633fc35780b1015e1ebc52288910f7e1bbc4154cffa20a32545248d1114a204c451a883f01221e94520872119fd44168828c8a8f07195c3c18890a20b32545248d1114a204c451a885b0d5e210405880ab011e01ac39087290e4e256c3d78a45220a35b4282850d0c221dcc12e913ea20b3444528885b0d5e21c441f806900ce17ac06580fb0846348444a4f5b97de28a2688c7af148a22e46884d81811e0234048867b0d9228e2682c185145132567ad8635192a36045228f5b016202ac0358a311ada4414516862d0ede3412882d1051eb6212464a8a3d11be02c405686290e1228d488dc6af1a0d44166c08a45016202bc460882e992b360464a8a449a0b341423c85069b03350446f8d8110f93f161f5835a9eb73ecc7ad88c1148933fe394872712b6135467f4c958e421d8c64a4d6d88e6128a6b2cd6d19ba224452088671aca28a27adcfb31b031ebc45e8a4c9acb1ca4393895b108220fc047808d0122224444c8865084a28e40c28d6f0ce533fe092861899d306143394ccf88e6127a647c6291f65306651a86cf1f892e963378a3896cf02bc055825307560a4a2fcc33b1c5a21142da895a869f43943e68833112104c667f8ccf0bf2169c2d4883b106e166c1a78a3d183236046878ba516ce28b40988a312236225444882ef0392023c0468091191e3cb467485590f9a138c52284810ece17a451080dd1ad133a64ee80a1133a2c6c38f8ca71202088478c87350736120403680dd0bd1333e1a78a3d1b02343c5d28b67145a33fc0988a312236225444882ef0f7e07244ee80a1011e02344ce809121ca17f438f84a70952323c3b08f2d04a6407451088cd0732089c05a832b06ad323e1a78a3d1b02343c5d28b67145a33fc0988a3122362254212810d06660e341c3823d04a60e3c1d38a21143a33a4024827101ba113c09f4131821a02b4055859d092243942e685d11aca03740cf8a2502ba28740988111025e13ac199853b191e20c442d886716fa2934514821b221d323e19989dd0142267444a8891084a0bbc1c68b1b047a094c59a90db14412d9e67f810d174a28b41a78a3d13ba02844ce806b0e1e20fc390872316ce29046c0849f0166218c68785e71462167424885fd107a359439a8895095207fc7ad88d191a20cc260cc34f147a02c40578c190e4229046c088631a1e224466e87bf191d30665d28a2d069e28f467f810d199e17cc0488d811a1e4414518911b11221efc3ab84d30b66306288dc08f011a0244035886510b6219c4318a39149a28a452085b10bce127c23786730f360f644415105821a277405680ab014226742ce84910bfa17342e884a7095203740cf8f1702ba287409784eb0a761d7411e82531442068c1374d65815a02ac2ce85d101ba03ac6b24ccf815a02ac6674cff99fe28c41a7859d0bfe36046874cffa24244145d2834f147a343c2ff86031066166c41b85a9094e34c488d825319fe288288dc7bf0ebd44165d2834f147a01ac6c08d0f1a621efc30185ff19e220cc2cd88370b5228c467f8a210ece29143e18a410bce2c6424f4cff869e3604687889519fe179a6b4c3991ad133fe51689dd014226740358481093e1cd42398227043e28947ad8bfb14512e961a78a3d13ba02c4055899d09ba3604687911b0eda1d945108a45174a180c2ff8d31094e20dc2d485a70f9a141425d848112a61cd410f8ca6974b0d3c51e911b0eda288405680ab021a2e941c783a319fd2e960868a3d1b02343c8828a1d015602b40ae80dd02c61db451080b1011e02340488ba5074e14147968481044e0ef2882c10d147a1d94522876d1442360468784dd13ba02c405580a1133a01ac088810f174a1414240913d224628c425185cd0bfa174422e819f220a20c439a87b10345441651e8cdd14821c844ee80a1133a224444a87bf0f9a1d8411e9104974b129c3a684c30bfa2e94419913f871a109444a513d8eca291466e8a410e421db45108481093213bc89f8899112210944188dbb227944fe39089dd014226743df87cf0f9a1d8458d82591dea44f64ad8735044e2d64512512393ba02844ce8833106e169c44887350f9e1f3410f8b1ca2370d3c6c08d0f147a277405880af015602844ce850b0a1a129c23684810bfa180c41988370b52169c0868891112a1efc21282ef03922e941c6825314421cd410f8829194e29143e68b1a9a1f02c405686af0e09333e1c78163199e28721a7c34f1f652c26034806b110631ec58484111e8533a66748a1d1a1e446c2f591218d1a064a88dc9dd0142023c046899d0122166c2da85b10b6628e44ad86b3229a3b440fc85fd085e10b48aa4d0f8be6023c0468091147a36042f585b50b6216cc6758a3912b645342128dba99d302b40558ce8998704042f543bd8e6a20e41ab434f908e343c526834f0e6e17cc4ee80b101560284048867703261a343d28a31148216742e785cd077a120424887bf145a446c282434f908e343c526885b1e1a221c4618cc3144a1c442f989dd016202b4050808d133a024438286af0dca22544488425085e10b43df87d111c6) (ReplayFast.packedGroup 6 0x28c42ce8cf10bfa043408784a7192a22443df87c70f9a28f458d88d501161d841298ef512ae0e1c1dc883d09760d1400588e6992b10ac51484251062222c19d869d108e0e341c3823d0e7e28f41298c53077132464238a450326225444c88330f7e1f1c2fe85ff147a129c3ab8761047a094c510877f073e0c4c320845904e204cc50e4ba594021a7431586270c3e28745168a3107422e945028898974b064c047808d012210b4215842f14520cec5d28dcd1471317e158895a974b12444ee80a1133a21942cf88910ba217343e680e90cf23e4458d4a018d3a02c4056808f011a01a40488705026228d43628a3910ca280444a8891084a10ac3e38a29147a0cec5d28dbb071a08f41298a21046a0c4c1368c5f044e3cb262fc0b100ce1044600836f0196409a5d2c42b14520cec0c9860d1089280668083a11a1517663c08d3a8327064c51e87211921064e2ec8193149a1a7443e8beb117e28025c4c36d0192368a463c39b190203ac62f45d98d5e2e2439b85d9146220fc3878091174a28b45be88c7165711e426a48c78c3a184c59588c6974b2e240c98a4d0d3a189c6874b898bb228c438789dd0142267451a859d172e2e245168b7d092212c464382c919ca174439e87410c02432c0cf82ed20c12e260488737192a17645188a350b3a01ac6b68193149a1a7441f80b10156023c04685070a0a2e2408685ff0d5e2e945228d3b0e523294393895b147203443374ca58bb228c42ce85ff0d5e064c526869d016202b47688a5111661c2264ac47909b52e2664a8a490e6e210405680ab17120e3c1c48387042a44943b98a451a761c9c4ad83a1072a28746958a24971317645188a350326293434e870f014226745c4888307d632945128cad2142114c1628d5519ca1cd42a188c711c201943c0891712fe1ef450283130e7e07ec1154d558326293434e888307d617645188a35082228a46568453058a428443e870f0b3a210441f808f011a019c0488d5501660cbc0c3883d10ce21b45288a39071a22843374cad908232b26aac5d91462122c2498193149a1a744418411145221f451a859d0e1e2774050899d11c22334196883d10ce22cc5284d2b81ea056a652c193149a1a7444183eb0bb228c42ce88410e1e2774050899d194a1cd46d6835b0926122c80e80ed01ca23341c688e1084a340e1628452994b1764518859d0e661744075864114392e2638787370326293434e8841011e08f410a873f04ba1dcc13d8a45070e1094502c8112135176664a8a490326293434e8841107e1c3c05880ab011e0234048806b0bb212042398ccf140a17ac06e8c910e52256c06480f701f62874796839b0e6a089c4418a2107d60d541938a29194a142c5c48a350262294421d8cff871a09ec1c34ca58122023c046883f0326293434e8a050bd617642398c910e52256c07d8f2d0e1e1c8451e84810e6a089c5108069047201ac66780af0156129c2778c47047a0a3a648ca4119222e960c98a4d0d3a2fd2502c06b224617665028c95107e064c526869d0bce17bc2ec8721147a01a4394872712b603ec11c80f70192210438780af015618cc30f8a2d146a12c43a0823d051e0ee41c44a058326293434e883f0bde179c2ec8721192a18cc5fa8776940329146b28a50832728041e18d7f194a28c42ce806b0be6064c6818677107e02c405580911ada17342488ba5145a1e94520872709b6256c28286f9140a216c4308a51145222940c28d54940b28041e18d7f194a28c433b859d147a01ac2e68491145a35b405880ab0be602443d28a410e4e136c2828641143a321451285cf01ba2e94420806910f20fac399836f140a08d2652d1211401322e0c283e6940333fc05680b114021c125d2c7291915280667f808f011a01a40488c8b0e421ca43938a3d12b602cc500838f174a3cb411c8ca5210e28c43dc8eed146a412450e80eb21fe28e46958a29064e405a824c83f0c5e04642e04eed8f76412407587bb209203b42ce89dd014226748828491091626b45028eed1441441638787351bc642f2824c59d13ba02844ce806d19a6174434286832091421e048808f011a2e94796806919161ca411c8ca50e4228f4393895b19fe20fc38785ef0196032463d8a3910be421c51a85a5107a0c9c8828a28a10f1c9c390883f210d4416420870f0b4a44143a085fd047a1acc1c6843b14a144162588633145932966458721147a1c3c05880af015601ac2408ccf0e6a13f43d78227148a28846528828974b322c393872912b620fc0358ba5220a17bc891c633199d4416393872912b61c8451e8ba519fe21c4420808f011a01a4033809100d628c46b69123046a4412891cba519fe21c4420808f011a01a40338091140a086c882c36f07d610846959103147134ae41f8b54940b1c3c05880af01561ebc5be8d2b148928063908a3d0e4e1ca44ad8841107e1c3c05880af015628145008ba506da086c3d78735148a12042f78a3116fa34ae51687730a0e34ac4144ba599fe20fc047808d0122037406580fb0cde28c487f8a38940333fc420883f011e02340488a0113fa28c406e80cb21fe2e92502cc9514921c8451e87270e52256c059878119fe210441f870f011e023403480911e5a08e43d787b90f7629148828a2104ba0e6450282270e6a0d742408dff2246122c51885ef0192))) (q (q (ReplayFast.packedGroup 6 0x1b9442286670b7a0fa4108895a9a8705cc528842f026e293442d8d591492350c44a4d59815a02bc3218137149a05cc52888df01621c146a5c6af10b622526a3c3af015a02ac033816502c603240844d4382e62944057808f011a024435e86b9146a0f0c51c862b140134ee09b8a4d014226744868c9703de101422b4ce7861a3a5a3c4c7890ec105ce69d817298330e1c73a838a934b03bc0f781c31e2d05ce0578fb3183219042ce8a2d16a204dc52680b1015a19dc6c08708815f04dc5268173015e29444d286af016202b467349a5815e29440b98137149a02c405689a519cf1c2433b88a908763d6a4d2c0af14a204dc526808f011a02443648d811472217c7fa910302ce0fac5ae8f5a815f05cc09b8a4d016202bc056885b191e29144d287090d5e351a584cc8719ce28f24d2c5c302e63ecc58485f311be191c6478a450b3a04dc526867710b6277405880af014226742e785cd1afe28f4417882b1a861efc4d2883c9a7f16f44224d3794922d564608c8f148905ce09b8a4d1ac228741d08172839f23544ba86c082e72c2409b8a4d039e16740b98c071a6d05ce5848137149a2874423808d011e02440b9867b14721a0c34286770b3a17cc2e180b1015a02844ce8b5511721b2452287050c8e13743db8b3511b234fc08881eb0bfe04f40e68d51009d34fe046808f012228e43648137149a277405089611636161418688150f7e0bbc4568453087634fa5aacb09026e293450e8847039e0234047809102e619ec51c86770b3a17cc2e1819313ba028452888c30262343c37786471a9623746828b1b1c3a28f417187bf0eca114c82783f30b7e2d545144d4b826e29340b986830d0a02844ce8f2e9a8303ac1ad4d0f82221af42ff4ceb8aca3c3a5d2c5bf16a923764ee80a1085a10bc58d41cf826e293443981739612287409b8a4d011e02340488ba5147205cc418883510b6218442e8a511452290436488b714920e848698a25066a10ec2f98193011a22b43df87f3147a1cfc11e838d025233ac00e88dc82e72e94584859d143a17cc09b8a4d0b8602844ce8c8f148a230445c8a4914a204c432385cf01c203a42e6887917de150416588d3166a242c0b981cf1a0a358c51e4d0593ba02847868b1b196f10b43ec8e1c839f044435e912f085e073a61ec049073a30f2647c1371a812e9609b8a4d1a6e2c243598137149a217c2ce89dd0142267465b4b09946a2c245248137149a352c6474b09943a0e8451a8137149a2774050808f011a26740488b091a1e2e9435786cf0d8a294451c867b0b3e32de2e785cd1122122c8484ba59612343c1e18a35026e293405880ad011e023404887050c4e28b42488d3b14a21ee43dd8ba5196e2df46828a391aab19ec7c04d05826e293451a80ad078602c43828627145a12443dc87bb196e1e9452087af13ba02844ce85b70cde19b40b3852b1aaa2ddc2e8868510ee20ec2d085a311c223340fc81fd12b60f346824d55826e2934050899d01d2019447289631232455c760822b03f207fc4ad883d030a171c7ad4cb7906e1c5438b8cb70ba134ee09b8d589a1f04dc526885b1a6d3246032897498bf14ac62f4ba593ba02844ce8403118e320c246868509052c261e18a35026e29344ee80b1015a0284047808d133a02447d987091832189c35786c514a228b451c885b0cf6167c2e780e90b9a440c7fa86571122225424682cb038a157c82c488d90b62242409c8430b76041c1b7469d880a114a2ecc7c311d504de5d288bf148a22f452488b314a202b434e80b10bb21abc3828137146a18ac50e8627145a187c51883a113ba02844ce849110260fac4638a25082228a4433842b1f86303c22a8453038607b41888fa8826f02b434e80b1174a22f452488b3117e1764357870514a22914047808d01221acc51c8d3b026e28c431b85b10cda14ac5844137974a02b434e80b1117a292445988bf0bb21abc382808d011e02445288a450d761af44ee80a1133a1674409813707d623ac51484111e5a0e54687812b0c823244516888d085a124480e8b1b0e3e174448080e50226437a687cba5117a2924048808f011a22fc45985d914a2204c056869d01621abc3828a45026e23ac51484111e5a0e541f585c30be62774050899d143a191c80480eb118e13741ad89ad1a1e32ba695c52b0cd9343e2ce89dd014226745168641143a043c0758c890ba20d6c036848b135a089c653819b11b2013c09f4d0b8626116a5d2c69d10f909ee3b0875704f61dfa409c69d110504de34e88830f9e223c2b280ad0d3a02c4357870513ba02841f58d0b025618ac3208637146a28b451886bd174a12442ce88e9073e174446b890d009604dc40984ea9a171a7450e83a114092c26056869d01621c1403586330b622c246f94d019b76202264ac95b09a63332648c9dd0142114c22a90a1061a1e1a5d2c6bb0d7a2774050888f0f9e115485087868bb317645284a01816202b450087048bf3064c3df8797056217e2500c6c5026228d22ecca45140227740508ba5146a3244216842f0bb204ac3208637145a28c41a7859d19e2124438f85d112023c5c08945d9885628a42128a350bb229044238c95145a191c6528a3d195b12c46264ca58676064c42285f919d636ea64aca1d085628a419d842f085a1094423819313ba02844ce84dd0c66) (ReplayFast.packedGroup 6 0x3cbe3fd88a69e1f0c0c4024f098f3e2be2778c067002e006400a89c09ddb1424285854b09453aa62b88ea18f2a38da74dc1df16d53a5e1808c929ceb049c30b4c9380ce324a726c7a50f5e2b543f18ad69c8f019c3718e59002e0054720c04300820e32713c25f1fc137ce1cd8c80902716bc4094d35867e34d2401c067034e01e2400c801013a200a0d1c029034526b601489ac9bcf00f481a4c61868a31821fdc86107f536b601d8ea09b03270c7544d7f87223a6a6b5c57b1c8d247e38c891e9acb1fb483a49c5815227126b1c8652005358601e90109ab71c947264d598e5235aa6a4c7f31371351e30f8fb8857f0cec80f4207857e081a6a1c2f91de101ae2b8806a939308344e44d3d8e42404a69dc7a115d934de284856b0a1934863d78aec9a27019c00b801500322612688ce7b15f131a66348c9499df03447844c9580ce005400c8017141130ce0338c329927005c7204c8f870a3236212889298df0ccc1b5838507d610942294c5f87520daa5e4c34110892ebe2d78844971b037c1ab4b6780920e741394b55867610ec1c24a518666047c1d38388949b006c0824a498666368c5c4801b220129160808a4187620db251ec63d146b0edc42b42c3858e0b0c1364a31847a2f22516c20d046924f649e840a94532e342824a258c7617aa510c5b7175d28061258384933b006c084495b88aa116c170831491bb006c1058da28f0f43243ef45f9996e23a20c9c01d020905ce31e8fa0826f40dc816850a82630b14165845a81630b2464b40ad874e0da2055c7110e7d0246199901a811f082c11a408d86763732035c47509a9019e3c38d3700ce28c40478a2d0c6605cc05680b10e0a256c048808d14a228043728137149a216c357806b094e18442648a3d188e08f47308895145202862128d7280d71e1c6478a4500ce28c40478a2d0c6605cc058895b012229445008137149a064c055806b1c4e142c29688170f4a344a047c08f12b62942047c8dd149217e409b8a4d011e28a41f98067146202844ce842b144204c451a4a2180ce28c40478a29026e29344308173016202b430f8705143b1abc73049dd833611524adc1371a22293246ecb550f0d04c6098863708aa28740f68bef229a114c2a182c51e41023e510806714621e1c0478a511172291409b8a4d11ba227c5b38d3c91bb04dc5268067146216c42da85b312b633bc4218d5a8bf3019c51880ad01560e3c1d08395143a289431b8d44811f02b40b980b100ce28c40478a490c6a1c144438193011a024469086e50b62331a047c137149a216c2fc817300ce28c405880ad011e28d430f8be70e09023e3c38887026e211c461880d149a216c2fc817300ce28c44ee80a1011e023404881310c6e1bbc50e83a1112238744d8833b0d761acc212842d11ba23a451c8939125a16c43368c6f148221e42a1868700be40940cf819b18da0c52520c0a1133a0fac203840507c22cd43d58c5f148117e63c385f91482323452488b71182324a646c5f9148232546468a351a43019c51885af1441323609b8a4d0f0e04c46464c95826e29342fc8a410f0e3254646ca511172323264ac0671462187c2fc8a410f7e13740c980910fa20cec51e88450b6a16cc64a4d058b4a32963598c8698df061463d45f980ce17e45184a21867628825b3c09100d616c42da85b30a5a2dbc4ad4b09833e3c82510c1931089237e340867f16691e2640487968f0f1e245228137149a02c405681730e121e1c3648a5110b61abc6a44789826e293405880ad02e61c243c386c914a2216c0338a311f66187c31b86af1122225466e87c7084a290451e842b194a28a23c3c06714623ecc30f8a350c6a29243198a2d0c6e287405880ad02e61c24357808f011a024451c85a50f0e29146438a3d0f12094c51083a311bd1e260338a311f66187c05880ad02e61c24048808d0dca28d40478a390b4a1abc2fe84a70c6628b46438a3d03261e2246fc23d04a628840248cf68f0f019c5188fb30c3e28d4046808f012228e42d28137149a02c405681730e1218cc51686af161105ce0339121146102be44a8069839217fa033c137149a05cc528885b015e019c3158641146a28b42ce848d078601a2246c40709071a1443c4069815e019c3158a350b3a05cc5288137149a237c524885b180e350c09589dd0142267403487bb11a62cd4474891111ba34140f78e1d147a1f3c1718a4508b20e7c510876716cd01a603480af00ce1904516862b146a05cc52888df1492350c09b8a4d025602844ce88d7121a257c64b81ef09060e541cf8a251442012c199848d147a36f45b384250ece29141888d3a891b216c25884e90f6e455a241c405058a116a1e1c683091a1732034c137149a02bc0b98a511a86019c3158a350c8228b42ce885b071e301c09589dd0142023c046899d01220eac1d38a211e5a100c64186850d06120c2e880e5217a0d4c19480691c3a115476c878680d32774050899d085a237438f8ca71202044c806406782e6294446f8a49026e293442d80af0b8602c405680ab011e02340348067012204c451a83c314021c1451c86af0cf6167c6378895023e0e9c0ae84231bce3482637c0ad0156059406e85ce91bf05cc52880af0b86064c05880ad0156023404888df0c861c146a383b502ca03d46ac8425085628a46378333070a)) (q (ReplayFast.packedGroup 6 0x241a700c4131c0147a64598dfaa3cf1dd431c83ad10ad47961d08a62a0431c348108702a3c721ac4348aa0a3c33f241258042a3bf18e43b78d76a3bb21fc43e86a91e8146ae22091669d1f2b5c3e38ad29cdf08bc1b44c6f8eb23a3c3ae45f9a35616bc7378add18de2b6c2fc8a9f0b622b4451989fb13763ac643683f308562fbc22a84530cfe1a046818b3520d5237e4368fc311be3ac48ecc7cd1fed3ac621987b710da3ac447490c091bf3f0c3db886d112a303c35c88e91636237c86051d58d022cda737c5af1cde22e456b8c6f2395474e0f081e31b7539be2d78c6f15b616d42d989df1cde2b543d08ad723a622a445283030fde110c00b51d38da61b5482a80169cdf39bc3fd87f9002e1b546ca4e6f907e22943cb86d30daa39ae156801698df31bc2d78fef0b622b442fc8a9f10da16d42d989df108620fc7358add1cde2a2c19383ed23a6475414b82189cdf16bc2fc8a9f1cd62b742158c6f1fde2b5c73788eb0f8e1a8456985af0b6a16cc4ef884304b247641b7836d07d60e94229831314e947662d785b502023f241b188829cdf16bc42191d89cd716bc2d985b50bf22a7c2d88ad110da31bc7358a8b1cde105c6d58beaa3a3079c22a4e6f8bf216bc63785b30b6a2a7c2d88ad110da39ac8e88a8a9cd7277c421859b107e0c9c1f68e6f04320a5c75f8a75078e20f421287110e262b4c56a8e6b238235243ac91db8eda134a637c5af0bf22a7c10d8c6f19422a2a637c5af0b6a16cc4ef822f14ea08c46d5820b1fde2b5c1cf888306260d841b28c6e9cdf0c9c75f8a75049a39ba8ecc38f07420db40808a5ca3af1ffc45351d588560f1a8e9c24b18c14746421836f0bba220a410c8210e0d473e1f381db0311472621b8016a38b220c726c4151a03104c03c45f98b5e16d42d989df0b622b4442191c51c9a2b7443285f915ae47243cf8ad5239a1efc449842507d206a40c4809b0132076468051cb8f5e2b6a8e4c5af15ae16c45688add10ca210c41f83e1084a224c3df87c3239117e62d78e4d15ba16c45688865238a210c41f91c315b617e41f583e1084a224c3df91caa39b20fc3cb45f990ca28cc4fd89bb0f4a21e456a87bb0f721a043cb8c970f7e1f84449889115a6073435b85f89c9b16bc7268adb239a22c4659887f082636aa8e6c5af1c9a2b6c8e285b50b66277c2d88843107e2b5c3cf8ad50f2e35643df87fb0ff239ac63880170156227c11e83e903b20e32726d1c50b5e39348e5c83f0f4a47263cb8ad4a38f1e9456a51c58b5e16d42d989df05622b543cf8ad70f4a2b6c8e1c8bf2115470641f87fd115a15dc3b051ab8b5e46ac1ca8a8aa3570e3c2d785b50b66277c42191c107123f2408091ab21f1470612590f9873e29d263fc893181e31fa681c2cb1a050b1e16390f8a37f062403c81db082646f615283e0a3771f943f38014a37346e4393872912f146e63ca879b05fa1f9478e50bf907e2c7a512c0f71449019e03390bea1b3019c86c508b80ce422a007c067001d3d060338f409dc7019c7714ec580ce3b12729c0671ca5005e0338016802b019c00a401980ce006272cc0671cb136ae0338daa9b5f019c6d74da980ce36a259fc067167d014e033805280ab019c02a4b6b80ce2daa03cc06700f146de2ce883ca36b0d4c1ab8735033a150447051b38eca1fac8d8c4c70ebd46be573914d160d46b60338c93002a006400b80450ebd1a6603386990d2a01e28d5c8430b6616d41b6822f008146a608081af036240f442185eaa34f0b5c11c51a58b5e0cec5e886cf0c3e049409388ad0c2615e47f0918f05fa0fa40d48188a3470eac74e51a1872640228cfc8b91bf53c6e03380191e354676453919b9d2e0e322a6c7070e1615342cc4d979182365a86ac06721a9466616b9197836e108247bc8f7121d3c7e03388a7114a30ec0f184411e3d4656033841508260f4c03c8b3f0a4619c278ec06700323c7274dc06707121d7474d8758a32715d42db8675144219b48c8c1ab2019463e21e83e105fa22b2702c1e31c092f3e3148bcea31b17ac2f78633093d462e033869f0d4601e28c4c6950ce5461e8c285bf0b7a270442d8994a30b460c583885f15d1460e42d886515cd460657f885b160145fe3cd879505fa0aca8bec067002e005400c8972a2f71e543cc872922f30bec15951778ae211d42965175803e149c15a517380ce148c03c869302ee19ba8b8c76b0eb12e563b68b94a2df04941c6516d813202748b5c4d3003a04a28b3c7ff115940360ec900ca12b13442c79094a2bf06b40fb51598922138a8abc17d07cd45561548796a2a30bd44145149898a184a827d04f152544fe3e88a90a1bf437c549513d88861104796448f8b06123c27151238f422a42866c65b0cae071c86651218da644163f788a4a1bf1e7c54850d3863220aa865c7131079048e0918092826f04dc864c067050a014a85ec5990e054246166831ea10f030c0b75075849a0a42830c6290c25416612d8758a09f1ebc54b5049840a0a7281ac8951122195c177855f18fd40b6294852b09a5409e3d28a90a03f15242975017844e29ba809c6750cda06ac0c350118f5e2a9a806c0d1030d400e03388a91d3622927f0c067002a3b127dcc24f07093ece02881609f5306cc2114fa1875a0fa4108825c9f230bec3cb4f2f88823cba7adc7f91149) (ReplayFast.packedGroup 6 0x3d7c2d8801f00364a4c0c392f500ea4c36978849ea6170d0417f930985560862982c43d087e005a7afcf5f0646107c98281e323914c1e41f888307a619ca982c67103064722980d2bd15d94b6642e93009ebf007c00d92d9107e128c20f80751ebe19b297ece2f10ce2aaa979caa9153a37cc52b4f9186063e4296cc32325fa13bc00f84810946107c97d807525e6005c18187951ab64b62981ce2f26034ab458352ff9f162c1a97ec01f09414bce97992fb83c6076c33852f38036005c619818705f619cc4218218a5c7110c220801686470c8c97192f309fa026c2d8801b201e4bd42f552f995564bde3d28aa4a5eb069c0c352f381360c8c971801f0036127c03a8187201d4bc627e85ea98ab0c9c62a52ef8f422c0a084c16102c606b408452ed9592167456b52eb958e1c6456252e98b6e184a973ca9f0b3a2a72972c4fd09de184a971c323013a026c00f801b0946107c03a8187088a4b8636e8670a5bf1abc44a92cea5bb361c954c7350f4a2a441138a7a86474aa480783d31106109421d83230d5e15cc6ac92dba59e2254956c85b10c62be2191d2ad2552403c1e9817d07ba16c400f84810cda146c2948569093e13f43b287730e060c8c96cc21b25af361c39a52d595ee1e9458152d391721c0a954c6c725514b469658a98a553007c956841f0946152c25084fd2552205c38152cf9c722c1a966c6c70cd94b2e6928a82a5930da41b783a7020d39be1d98e6ea58f0ecc1b452c595ae17f4961caed09622ae295ec79f15d5217642d885d15f54ab6956900f07a64b0c29492bca5874ab480783d311064aaa960c72510894ab636392aca57f092c10c52bd91064a9a95dc36906de0ec408352b98e261cd295bcac70f3e2b2295acfd115ad4ace3cf8a62a55b4ab4958851b23894ac633883d31105448e8918a92a55f1d3410c52ad883e4aae6ac92a6a55319b42d884a30942152c277857ca54f38dc68852a595fa1ebc58149bd937a1f1c3e18d3d13094a8e04a809710b621c4443880d100e13743df85b10d1a2244357866d0a4616644618702a54305f40d983e6a53f1a3431985971fa6457c382529d93aa37cc4c5529b80f2148c3ca5157a1aa455a94cc1df03b20fa294bcaf10cf62b7a695c5bd1a55490600b9240a52b152c2a7870ca21f0cd488752938b62403c6c28672a52317bc06e8354a51f1f943f38fe0a51b33942e6859f15a141d6117907498d7165c635528b8fe622b2944c84106d94a1e19c833724bd4a162fc86258c4a330a941c6251e5204042f5854f1b563d04940c23306e125164a284349e530404794416d82d205b293fc39f1d3d48262649208a4fb045c1dc5259867e0cf41af51ff88861b54456516f83ba0cec1f48e0505a20ad272cc7a1154d30ee61d86e30dc23964450889d1e3e391c4208c949e3f1b8c3708f1f04b645bc420833d24be1d828b7c25b071a49643088d5a9e3f0cfc00a825b22dd396661d86e10dc63964092833f002a11048ce4e5998761b843718e59114e3c7c21d8441227a3e9672f917c9cb330ec37187ff0fd21fcc72c922b24b530ee8ff8fa5114a1fa461d51ff803648f48ff8441088648b28ffd23d067e22b43aa916e9f4b3e94456916724ba36ec92f861d23fe210c933c04307193e962208443113e48ac9168fa5012e1c8c93383810ec13e967629224987730ec4548d911cca109421d8441088644f48be922b002a25e47d28020a4f70cf4049527981ba3eda93bc11f0c56186c6fd88a508862daa4dac7f1136945263109148a4eb24c44ad5273849e0e326c8c44108860062082c5ed1b220412938c24f071505162f781450bcd49b6377926ca4df1db42618b0ea4c70eac931526d8dd6179a935c6d3214949a66ec8acca4cf006426591fea4cb110c090838ca3631ff48d852638886498608d838aa1eb1fa487a51cba3962b5a92fc4cf008949760939200a4b741a44c85259a2c60e348b792012436493c02051638886458a92bc40308a949561d5805702b9494e2688daf086e10e49125243a47e490a928c7af160d493e2678760a49b2e6c925c125243549267be8b00a48f1bbc376882aa48b1b9c43e524383c615ec1819241802a00644ca523f8af6078c1818016a1770b1c85d4f0183da3c0291ec1250b76187291dc7f70fea3f8291cc7eb0fda3f8291bc307105548d648b88e0a4671b8c0938443013236ec3aa91ff0c3a16ec04952318a5645fa917c333074a36f2859d0b3132148b626784d1002a0112915c2590e4a005c3fe8e16a45306bc0fb52278032005400b89dea44b46b464a8745107e1872911c25b1ca6187288bc4e7222e13aa910c7af15e10c86149829105a60c8290fc333074a3ee290ec42100ea06bc0db85990e09486e3928723008148666d18107242f01cc11a52158f4a2ada909c3a3009204ea908c7a51501483e1d1804904dd48363d08ab8a4171d6412d8c68a4131db43af52078ad6134a902c637231617aa901c441070948063fe87ff1fc147fe72c85b90c3945ce3659172a3fb1f9c18d8828a3f70ce419b8994a19f1f548674fbba1463eea8fccd9b114e1fbc7f051f784a60e228fac67b0cb50c8e04e807923e60c8c16c51f390460b628f7d1ef0cdd47c62d88c7b23df19b40be852300f13cee201885b21d2115464182c520d6066c79d51ed875e0eb402951eb8c46))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c1c642b7a73a4e4415b876525b74b3c35792da856f4e749c893930646127c03a80770d8e361436586af265a4eb43be86731c764e5c00d831b049e0adc18287bf275f224496753ad8ce64034670939704b60e329d4c0151d8a324c1c652dba65a4ea496d53aba38e2b6a9d4c891273e1f449d3c7a515e14e9627e84fb0e054e469c9938f8cda4e4420f529f998619b49c7929ea7473e5424f854f0cd94e862158aaaa73f10ac552539d86461b24895539b844e2a5a9ccc69716e14bee36e86df25f54e5e00a8186a72b1b2445c870327271a345b853918cda3e4c9c7c09b1b094e3611392b8a71721e43d28da0a7134e243e387c315d54e2657687d115e94e1e363857ca6ff0cd49bf53858ede127a9c1d2b719ca4ad2450c2a90f350c8e450832326ab11cc9aa53818ee6127a9bcc84506860d04707432386461a349bc537f868208da9bec6d926f62dac4524e0b8dba1fe4705537b8db24ba21edc33507b54de65b88322a6ef1e5c3cd852910110f761ee8674a6eb077c7f05081a1022cfa9b9c69300f14dc6566859d15b54dbe19b83391c1d39665528e5915554db61d28c28a6d70c0c4525361953a4b9c2e6535f843202529adca9d159e31845444d6b874e30a2451c7a11321228645083231146197c9b081e30d1a153c5b88d6d1ad60062451c3230d1a228a9a0d01115554c560ef81db01260cfc06d530d802e3bc400a904691430c8c34688a09b1f0c0c6c7530784a61d8297dcef125bf006400b8e55802a3952921c70f0ec2361a450c3230d222282512c09d088922861918b712636107c212932511424b7c51248a3883e228a7bac76f254d352e5668ce515b5289620f832311472dc42de801d144a19d2450c01d144a16f433a81e31142228c36e930d003128960d581db030d0f6e86a836e8647289497d85b10646220c209841507a63dd403c4323a6b64bec98a8a25260e4d7c9ab83db064610949218499132a352c4e05243a62a10947ca93650af6490c00c8ef110b64d029afc43714494c1e97d93150b6228941ed8323090234ac5d291f118f619b404a809705520f4c7ca88831de24d6c9af87970e1e1ebc010930720f14d7e4ca8095012e3bc421287bf1c394d6e21d8a24a60f1cd43d7821b23e6008297dca2507b60c8c212841f25f633a49a5935f26ca228c921857b00324d6c983879b07a2220a9adc6af1382216c9ad53658f2a1e6441f83dd0ce54d7e1818b1901294d2e3368671107e0f743cd5341802a4d7a978c5b7268145ee0ed80930b7e19ba512ca2506460f6c8bd9315088a0c8c1ed917b262a1b247c9c5b10cda19bc7ca932725e1289619183db22f64c542d8830305f60bd47c8936116323e4c4208523012a13f427d8a250bd64c9c07d80f918f61abc22093650eea08dc81088bd26954d962d885eb019203ec06e82ff084a4d9444183eb07120e3c9b3889526d320d4433835515094d9e5568a99064e0d529b2c0c901f60bd417d82ff07124d2c14183b8a2f7107c97d936126c64cc43368d6b0af635b403b917aa6c7107c50680190ce6128c41f807722fd4d861818e5b22f54d7e4ca935d8d5e22529adc89513294d665d293450cd94d5e00a857319d14d5619d8d3e99d316fc674535395f62afc5808af31c462b7278acab714f62bac56a8f1514c54d1e9a38b02a6a3201c64a4f039e062a629a7caa30f8e2a9a9a6caa9160a318454a534b81f603e420e82d900f14d265558b0718c22a5a9a3c7a115f93c562588f4e93473c544d15303a166270279bc3271e6d32d654b832707da37ca1edc3db0b6232d41919293030a4d1433683d311064c5421b86c700324c0a9a2cd8508de025a65ac3db262a16c465a929310fa4c9c7a584fd1f2a1bbc3365017a02e2a129a1c61f099544fe89f8a8ea6831b5c00c80151c1d132e30b89071fc204942658044996b32d4953533f875a215265ac3db262a32d4222830305ea4cfc9239293264e3f4a99fc3db0b62027499ecd850cd94cee23684d2a6670344094532995f21f445784cb58d9232d2986c2f510564a9a958c3b106d532d61ed929303b64c9c2d8866d0a8e11bc986482390461dcc11b841d05b10f6e65a841f26520f6c191933b25624bec3639332a6772fd49945339802a008299bc5bf265f411c4e05329864632d41ed9329084a4cba999c019002a496a997d2d925be107c5d2866d0b7a4cae72a89c0a653107c97d933326550f6e65a841f06464c8c339818507b602542398844996b107c97d8323196a4cbc9948444a66b2a943cf8aa6a653107c97d9333141a4ca4338532f883e4bec222841f2666283499753338dba19b4998c5bd0b7e025a997d2e12657006400a93039caa3bc2506c019002a283425149d993b2220a65ac41f06464c8c981866d26524cb435782f506064c6c2128cb526554cb6996886710c62a92996caad10d62bea995c89524914ca6450887ca607107c19193230cda4c0c953532781964bd2992ce43155621ac57c530385ea0c0c98d882b084a228498192dea64716f42df8094a6431ebc57e531f95562a5c98ece5f15014c6e27d854b09494c3e03a807708413d7e277846d09410c8e98783231ebe4c548e4531984620b62987c3231ebe4c549878016a62f2af457c8af115b6388c57f531583c6076c63d53138f4a2baa987d30f26231ca47c8530f8132) (ReplayFast.packedGroup 6 0xccc1d48c29108a083c4fe54358646424c11b543386de0da41da810699c3210c3398f4d19c1424e45b9092a863129c48f542f9c5e21e2a16c7c711d550ae717887907e62ab46a68a84a85321e41f98c831509509e1f984031509508e9929423262d509608d8fe0a84721e46d087a117de2a9aa10cf9312ca1a22a0fc5b70d8a19b292cd259108950761c281430719506e3e88bb2a83310ac54d54178c6e330aa0ac19b08b5504644a9411273d504e6498fe1071550463e893fca81f15dc26a540d81ba0dbaa05d15f0e0d50269c48890a7cf268c9f354078b7e0c5aa02caa718c22a4aa01caa518c22a42a00c0d100814ffe12a8c92979716dc5e553fd88562a8a9fdc1e103b219c2774cee9159d4fe63658c7b1f1207449fbc81727eb206438441b9837201e2899c52922654fce735935ea7e30e5454c53efa2fa3d4492053eb86660e941b453e98f8e00829f3cf3d1e414f960d48ce0a7974f2c42253d9a59a1b2c9ec866ea7c71b1497453cb9dce0cf419f897318c22632966c52925994d7e3cb8e9726be202218bc843071a324c18b8042a79322b415b8670a76f0b1440a4d0b9a1629e29d9c3cd07920b9c14e527d90c249f29b4c4b11f450c5e421825507190b964218e4f264508de18b939905ca16c42df84a309424c6c20f807509fa4edc11b5235a46a08aa7c9c5d1033e173211bc31705ca16c420f93990b7e128c03a81870ce23d7c4418843046e0c8c3638da71f261de41d293b89f2716dc2df883f141a3a5c9de4a0d992a356c50442e5862e4e645068f4d1f2a13f427d86cb05ca19ba506c317273208dc1918a0d27ca4f24441887d1f260fac37786af0d8e3f4c06e93c50366148c7ca80791e8213fc16a82d705a24f2c3bc93b30f7e3a5c145838f26ce4da444853cb862e4e649e48883141a3e4c43e86ef1fa64f142918f410d8e0fac9e593e9002a45f47968f1b1d7e3c729e4ca0d062e4e6411b83230946107c9e480750cda19cc3bc8ce127831b1c36293a8a76746ec3cb884119fe4e3e0648040941b0c5c9cc823706464e3c3638d850ce64ecc2518a0d278201d403b8779201a220c20d83a524e14ece9d993cd8dde21f29e0c4a300ea33848069390862f4f0418b883f0b6216fc5b884a309424c6c20f807500ee13f43ca879b22fe4f349dbc6cb276d4f360c38e6b0af619c218bd393062e1b2c9d1866f09fa13ec1724317846e4f049f2939306464f9c35786c70d8a4fac3bb8779261a13f49e688410e5202549f1849d0bd64f1407c878d0f2601e418b93e0a7c7107c9df8672a79b4c349c993ed083e4c342f593cd0f7e4f8a9e6d3ed0a4646ec3cb82a327994fb63ca82fd0f354fae9e093e527ce1b1c11b939306464f249e5877f09fa12749f480151fc2005c8be924118c226341999390a7d31c843fb91bb0f2e0a8c9e685eaa7cf4e4c3368f93083d4f969c986c9274619b433784fd09f6107c38281d11f254f8e97f92fd11214f861278304a7bf1fec8dd8094a7bb2b6c5668a9717e629a29edc22d04314f6604c88091f114f5e04c8808a7ab218480853d38f5e2a9c6a98a92a7a30604049527b867e49ea9e7c017208d4f2e3b68e110e424f247ca849f27461e548c480750fee07749cb4031a5161c8470880310dbe22746a4879705f232529e4c7211c222dc4251841f00ee1e6c7a68e6b22fd4f0611b92a6a7534ea49dfc24f070a0e341d59332a77708cc1b453b58d8a241a9d2c8c30e1207440fb536386d60a0c1b74c19866e4b0215bc5751b0908de9da82b7046e20fc2d88b710946128420f80770f2a1e6c5b2917f0fca3064735527d87f20f32933c6190192383a8ddc7291c7739ac3cb4237a7260adc11b93810ee601d403b854709424e8c33993c51e9a38ec00d91bb0f320acc2f5831b248d47ce7a685231f121b2c63d4f8982ee06049b1807890470e341c2927d008108de15b93c309fa0c8c9df849d0bd608dc411881718331b2c9d248238d964eea11bc2b7278613f4411876524ce0c8c9df85eb278a14a424e84fb1f261abc9e493cb1f1210743948793278208dc03c91f305b21c3481083190282053c60c53c98fce49049e4917c9f131e5c9e58e6b279a0a8c7c48ef0a79b01e415980f901294f2e08180fb00f23b344ca897327934bf473053c78c322114092872900814f1633693b10ce54f0e7ca877d0fc234329dfc4a3083e01d403b866d0ce6077471d8ce1201a46ec3cc8d430719208e15b88230a9e3d7424f84fb1c160c8c5b8869927024efa7c4c0151e3a45f478d8f891e594efe3f1926722561b7c32f8e5b27514eee3378f931006032c9b1cecd0125208e9df87731046499e199833d067e26344e0897912e60fcc75f89a090470c8c15b912b0dbe1f8c45393bf09fa13bc9bd87731642211439493c126c612742f58079264e19cc93387931045499e66180fb1c56499a9b1c41f26c61e6433982f927754f0603a84a30bd603fc08180f907724ee29dfc323056e1f8c7ca849f0f2a1e64339807500ee21046a193bba01a0e329cecadb15e2321c55e42b7a73a0adc2d885bf16e2128c250931b083e13f43b28bf527754ef6421838d070a0e9c80253bb80ea4b6c9db53b9870e0e1402082551fc14ede33882e5030d0ade15b93b5a7322fd29d9d2931e964ec60ee9326a75b4e443be83a526da09d41c55391908a)) (q (ReplayFast.packedGroup 6 0x12049a85309829e4aac1a0803106464e8c336866f09fa13ec20f818302fa1c1498481f6a6a3361c95490510e694c2642285eb042a5072400c14f00620c8c25092ab10023af43398f4d0ef20d049e052fb84960e14141821890030d0440092aea5571284018814f26b21abc75e8ce9130a2644955814f00624d6475e8ce92612025465992faa6134d6475e8ce924b54b861a0944aa55f19b4337854702fa01e2955c99525471f44949c863112147063b2876727853d7e018814f164647ba6efc343108937565d2932e894300c4250814f0e971c8466344a18062053c25087651f2a08943b38ce916ca12043a54ce1801e2212250c031029e1284949818516ca496a5e4c5770af61d825b2c7251791200615283e108264a9a250c031029e089425184a1083e01dc3b68ce91e9a19b411d925b0d8e0d04172c7252612095e12b80168063053c19188430b6216fc20f82e50062450c2d880311eea1282172cd591c8100c60a782e5238600c23a5c98d12f24e344c84031829e0b94441887d006216c420f85bf107e1d2c3ca879b273222748e0474b80621de40a785b11ebe107c98d85bf044a0c8c92d874b100251349c38dd5002e27b4140827506091d2e42185bf0062053c172925b0ef2220c2d8841f107e0c8c970874b04320a0c5aa474b84961de2172c5b1094213f420f931b0b7e20fc0a782e50e9633846ac879516ca26548c387bf17ce1c0a670c323029e00c417285b1094601dc11284a10ee608ec27e80751ebe107c98d8d871bbe3382828d39b1501377e2118dde99c316c425087730b7e12044c68d2512f11d2e2d884a109fa4c6c9ca42e5806216c47af841f263616fc41f814f05ca4e6495342e58b62107c2df883f254e35649f68e0b19c100c62d884a300ee3d7c20f931b094216fc421814f044a0c8c3b2876d04764aac441803105ca356495142e5a89a16fc41f92af05ca1b1c3a540318b62128c03b822509421db411d87651ebe107c2df814f064600c4828925aa55716c42508765083e16fc955814ea55f025404b809326a11d2e3a58843107e19c42be83d9255d1d2e421883f0e9615ec10c91c187b219c2828c843107e4ef4828821323824c22951c04310454146421883f25c20fa410c86670e9622b26efd44d108620fc1f182130cce4c243818817270d3756421883f2791213e15883e8844b053c1918335044a213c2a785e50d3243546ef83da909f08942d8814f066a314c6ea92a309fa178c4278f95093e0db44228ce900ee083c11a905113814a8e11285b10bd603ec0a78dd518a60cd419192a31f2a4e8c9c886d7289d4e466ea814f044a314c2d88cc3064617ac9518f9501f6511c5f852a381f6040c9515069a0d234f2951c335093a1dbca0d4dd5844a16c46ea84fd029e178c7ca8ce9066a0c8ca0b861f288e4eb26eac2250b6217ac07d8cc3029e314c19a83231baa4a8c3b28f95283e511c9c852a38646053c1128c531baa16c42f580fb28a23e543bf93a31e9a1b243639453131e2704010899525461e7c4c88d3d0f29514e19a8725045e093498454518b6217ac07d8103066a127486a807907c20aa4152925a9bab16c42f580fb198651446ea8f950efa01549d18f4d0d8e514c04a83a52825514e19a822f002e0aac124831b07c20d8c1454dd58b6217aca2880fb02060cd427d849d25a6435403c83e105520a9496c899126b226144ca86af1ba9514607d8103066a1ddc24e941ba1aa01e41f082a5265d08965b8822509fa12829ffcb0715e22b6c57c8abd0e32506a9e4c01704924c229dec1830dbe4f22112c4a1029e107c6748c53044a1d94955532b9baa2bc28a2c2f310550896251853300ee053c629931b09420c8c20f8ce9066a0d14240941f289a51443b992d3044a4cac8a2883f0e5619b410a86c727720e341d39446a6570cd411a808f041a0f841b08384a28b12040a783450646107c6298ce9094614cca0f944d28a212843b9931b25a6089403a8f5f289a33a419a91450cda1b1ca25932aa28b33a419a92c91c82507c19a93bd289a19c438183d9102e08649c393fe844b0eec6ac91b913aa26144a08947138226544ef871110b633942ce87350d0a17441129145192d51460a7841f18a633a4955d2ab265d51360c186cb0ce14b861ec82ab27924b84a26544f97e20ea49fd93b8a77b199c1f4821127794c26984801685cb28341729350a89b1b7c00b544b802e0aac12a8218a5a71b2496954498fc64a6a9cccd59012e08de3ca93ed1011053e11b814f2732450aa23d3fb025151162d8943da78a17aa670c0932619053e11b8ce10b624e4c31a8fd3029e1da4a1a53cb84b60e120a7c23719c218d47e9939327964e1446080750a961c3442a814f20414f2e11b8ce10c6a3f4c9c985b1279650d67ca93c4a79708dc27d8ce10c6a3f4c9c98323279603e40d6870d0e0a212c36386cb261a3d1404a53cb846e338431a8fd327265104a1a82370eea5114670849d09f618d47e993930b620c8c9ec92cd261a18d4a1e93cb1e8a21049c79100a88b08dc67086351fa603ec2d89393093a50d495393d9259a38c4a21c0952619338611b84a109fa128c03a841f26362dc4191943d19c20e1c9fd900d0ce219cc36385bf277151062d893c525263614a1fc09b264d50f642583af204150ee3c68844a87329e472f8a8ea86f) (ReplayFast.packedGroup 6 0x10e48e44c8b8686322a9e0c33b07cd4ef67c881e326a94ebe34c85eea75b130423f53958b7a4dfe337866d02fa147c03c4d2d95f234b457f5373830a2e9481492ae8a031c242808706a6ab005478d5303884a1efc98153518f7e3b32981c8931c3a20c49aa52db8fce41b26f4cf911bd14abe3479372a4b701ac30e45c180323f842e051c18a521f943ca50a9874e0fac85451bd8d1a179a374c525003111be7328893227e053c7098a3b1406270c79d8af0829f28fc50389c71e762be2018c4fd029e00c42a7868d26a10c8e2de8019030619d20a7c0310d2213f437480310a9e19dc7ae8323029e00742de846f0cea06ac8068187179646f48e0868d0902352c3d7937ea37b153c7ae85bd08de19d40d5900d003a061c5e586770d1a1204252876527050c8e01886e906464c0c2d8869924b6199481491bd10824b6a92dd3030b6213f437480310d3219d40c29395255e11cc390872524b54e5698185b109fa00c42a78765199e331a981c0310a9e13f420f8d6d094a1d9498152db85524b6a27ec0310d2213f29b0cac519ca2b4a981c693255e01e2964c7f1115513f6018854f2606128c2de86e9094a13f47ae867709024b243099360a59300c42a793030d2601e420f8d6d11424a9c98180310a9e12943b993951ada107c251869300f2228400e8677064612049d690d5066a0f8416792c8a75b4b746a5539b88062a529cac0310a9e4c0c6b6808ca723074c2a6538d90f2352a9b0d3611a954e165f78aa8a6c32fbc9b053819086198c814537f95924bb42e642a186320a829afcafb1a9a2a429accce5158d4d5e2c793868f130f6c19a82cf0f114d5656d8abd17662bc29a2c0450082186a8dec675237a40a41a19344a5b71a643cd866525b54d463b484a4a6131dbc2524fe394fa2bfc5538fe315254abe45092a6a3e70ccc6e646e980621a4498192af006219dc24086c5270600c42a7869300f21ba437591f31a024abc18c882b0f7e1b2496c86af275d4c0e3468030a5b70cec81452afa3e611cc018865f27da34028f9d393006146f61a082a507d13d3631a88209a031b1c365801885cb2adc53d8a91158e008c5314031806211bc2de82e50cd927663d293a09043208438242e5806211bc2de801d05ca34043398f4d13b1431e565859d15b13d7e6318abf15ba2bcc7748c869a031b246804e4186364f82680c03108de11cc11292a700620b942de846f1e9a11cc112846d25b61b1c00c87ed1e91318ea08889096771ffc7a4481b9512089c53948019106126c6804793974609123c4d0d507c112868138a9685cb4d5401842258b7a3d348998217a7da0062018c4a10062053c1728217044a19b4957854708264e1495342258942450c11243d5916a366a112c2e5254e0b940a782250062128410b8ebd0ce605f470c9384842f0b942508031029e0c8c441821726b24abc1a091bc842f0f5410b8ebd19d24c0a1eac3d5042f0d041f08217198d0f563b1872b198d0b962508031029e0c8c3c983d5174a19b433791ef1ebe2d840c182d705ca50ec45642e58a8e4e14294814f0f121ca417293f28f13151c9c2932e87ab12848a18323029e431c3c4879318c60c8c0a790c725560c8c0a790c7094200c42b98d6f1f2a1da41ea88448f2700c40a7832311061e4c8f782a916751e4e3c98323029e374c95586691c811e4e191814f1ba61e26250814f0ede3e54674877112f21d8c4c28481044a33e44c644a190021284018814f0646206c863879323e61e246b78ce90ce63d3404a809707b21e64404889d10fa4c323c4d3090a8e3934863878918c7318c99751f38f260c8c0a788011036431c8f98d6f11064aae674932ea3e712843c98323029e200440d90c7006244cc8f98ce9046e1e5444e8885265d47ce40087930646053c40d90c70cd2220c720c3e306864cba3c9c323029e200440d90c70d5e00c43c98e412702151c674867307b21e643df87e3102e265443e889110b62702720c7930646053c400881b218e128401882251c81431e6ac8669109d390686388411ade33a47204d6f908219a46b750c789024c2420f93090cd20cec1f482af0f224aac8f993568f27206c35788010062053c1918dd30f264e0403a80770a8e33a47a688830086010404a89c1012e431c8dcc8410719431ea24929b26a249026e9c3411ba51e4e40d8801029e08941918481218e1c3c42083e107c638143c98185237234944c650c78942206c400814f044a0c8c4418481218e318c95550c78d5e12049af866907c60d0c9554789a61219a442791330d5e0f541f482a9055e01e40d98789218e4d5a3c4c985004226544e087c711190f561a183d5012a1e229afcce90f2a26544e093518f7e2232984c67307b21e6a427c341109d431e0f080da98c71b7c1a1818521da4d5a40dc801094200c40a78323174a19b433791ef1ebe151c29481830552206c9c08c6307c20d04a214c638552060c5d28b6105ae318c9af8729265d318e0c190c72619206e1128801029e00c48f782a90cde060c336852909420c8c240877926120f84631937f10360b62984cba516c20b5c95587291c92393c00b52ab931a261467c8978900320040a791c30062053c9848ebd1e9a4aac1a0832326a20f8415586c7002d4d464009351270201dc112814f00624c2475e867302fa108a9a8c2250942))) (q (q (ReplayFast.packedGroup 6 0xf846e983e3055208d4401836e89071c44a418c4f1a06120c56d86bb20c5120e357862725d2120c25388890e79418e5668adb1a961af48508b369a972b3424985431a95120e60794830d5e19242f9862722524ba44798a69094e44bc3a0848308b1098e8318262a9130e7c4a5c333014e02944a58458a0c71ee465b87bb10b61c44a418c4f0c92520460791b528f644bc1cf9062a90f0aa403c50638f761c44a418c4f09ba123422a8b35192e0fcc4a990631d6620f447880b928e321dc2e7538d8a463b1634785509297029c05284250856116c51383eb07c2374c1f182a9030a4abc695894684c71ee465b87bb189e1c4426e864904c60e7c42d8c0f145e520c4a58ac10d7a2c6c59a89dd880e277443c494b90b6303c51794830d5e19242f9862711e606ec897845525d20fac1f98c25098a130454e812500823b1421b8dd284c728bc42d87112906223c0e680ab0e7a15846b088f3129617cc25a84951756098c51787bb189e406424a840717564e341309414a23f1c44a418c4f0f022034a3f911f152e0d9c566511f8e22520c88f9470a90700f401d8740a23f216c32487bb2902303c3dc8cb7189e1abc26e947b236a44bc0e5911f15163994a41511f8e221ee43dd8c4f044e11bc39a8b35192e2384245895320c63acc88f88cca907313c388862729061d04a42c4a725d1520e79d845904ce44a409e8a54a9031c443dc8cb7189e223c0e680ab0e7a00ec2b0947aa8ff288ca3ec3991f8151ee42d91b511e551c665b885b189e1c4426e8a8913ee206c51783990f721cd4a38888f1e75515e39483411ba6470496d83e703b6005a9accb3f23dd4cae3ec929f885a224a8a7c5230aa11a76187869c8907099ca21446f8812120a205c77d081611bc8a7921189fa46f62d886332379453e5758fed229d28b61678a2ca29f2b1c96c8af9112a22443ec8c59138e281c51f8f9b8f7624fe3dc878b891a453a237c40b15d611bc6c3877d1fda4b6457c86af14f624fc2d8878a927f32dc3dd86af138e281c51f8345158e1ee449f838f0746298c1999211181e46d47cd8ad4a423271c5038a3f084a223c74e873d15aa15848da493f89ba24fa8dac6bd16362cd44ecc685213a21e249fcac70f7232dc3dd89c7140e28fc324848d127e019459a8c0f12ae2c6c35e8ad513b2418e005823f09721d024eccc0f091a271c5038a3f11a62cd464b8b1b1d6644bc0e5883d08aa0fcc894833114c602e409c493f958e271c5038a3f111e1cf4995901909261a0c9ac440b88161e947f68af0881711bc3be840b24221f4447591c314dd14563e888630156247c7098561085a0734045871f124225541228469040620f2205cd8709ba0e7c3e88863068a19240558891123e2764438851500b60164052805d0146029c76f845b066623ac10d83eb0816289c8878369127e03741d3813f20c5145670981cd0ac208fc120803b0fa2218c6b0871f12aa23ac234851510792766709891f0fa202ac11f824110c622441a28649236a07342b0803b10c6358438f895508d220f44ec85158f4e1452234c5610bea11a425c51b58f4a292a4ecc3bb13b1145649b89250a293f9627e94568f1718cc346929f0bcd11be6c3880d08de21c43c58a3f140e271c5758a9114f6089c1cc803128f62b1c1b3c22707321cd4245854106ba3f943eb8367085e340c8da87bd106a25f476388e486cf0e6447489770f7a017c82d832b06cd46d668187bd12ee25f447488e5225e100422a4fe5844e0e6439a848b06ba3e64a3e88351afe46d47f28356a8fb3e6439e873f1122224c2b081cd1ac236b4779911e8f1711bc3c5943923862a8aa3dc6972186220c06e8fc4a8f30744a3bc1a503ed51be2cb86270e051e2e3e8886308de1df444886af0f1616c434b866f0062179c861863b1e851e2e4648e1305d61f444318891123e158401d8e651b0e1924627946f144629b45448d611f3210ac3d38925126e3bcc41e85159266002428a878b28eb1ea414d546f85d607342b0803b0f5251bc50f8a7311d2022c3d38c97124203b40368244a8df1ea4175856110c63f04215822728dd51ce3469078a8e3224439e8e1d1ac2117c4a58494a657224439e8e1d255315840e688f288df4b646c3864908de4aa45258af115f24e8499593291192247c82883bb085a1ea42b0946f9ac21cd43d38925126e117c14d851516c54aa696c846f1cca361c3be946f0b621e9451f8a07138e2bac5488a7b26be4aa465b842f0f761ee420182270cee12041ad80dd033e17a459a862116363c3456a546f9cca1e946c38a9114f62b1c9af92a90806089ca36c5cb06b551ae30f85e6a8d3043409e5467824a1304022546595da232457a5463873e0e84529546181f6430aa2fc8eb153951764758a84a8b7026c3658d88a8b31a143418c968c2b16dc36286270c29515e31d8b0aa8ab045c020544f8e361cf2585c5b116154dde6e0944f04aa4dda27bc61d09ee185aa29c3f91e7d4ebe2d88103275d51460bd866e8a7323544b185389e7f0f1c79f8892a887072ca21544f84223702a25c3f9064e0f1aa24c399074629527bbc2411eed510e0e1813c8a73139c27485390b0d506e0f68b36a82316c43469416a74b4e9433853f3a712224a9d2c8c30e0619049d253e18d3231ea9e4c6dd22094f0e55e84b115b54206840887ca393) (ReplayFast.packedGroup 6 0x60406b93970546107416c827505060e22a4cc6af1a560c74406864904be10749ed9497a92e26129edc22d054e0b6277bc2330d5e34ac18e880d0c924e3477b8729054e0cdc76693db0f7e08f470e80ab27f94e3611985bf0cde032c9b64ef784be00fc4c289d5006a251c4a080431dee4a3a4a5c2b9131a1e04131877304be203433b894b271a524e4e98a1315e22af45668a970e2212445be85cd0442168c2d088cd1d6625ec46b85d50f7a03aca4d538d8cee50aa4a5c64904c6097c3b9898d25fa0ae41a2947b04660c7467e894b05b21c9c15191c1271a0062a3dc9d31426292c5788abd159a2aac388849116fa33942e6883b20ca07ec0fe80ab111e15943ec83cf038e23ca4a5c233063a0ae497e86af0c9233f416c82a705464c0c2df894b0cea14a400a938d83764e345f78aa2a71b4e345f78a9ca71b4e343889483196e313c3dc84911ff251eca408c0ea71b2fbc54d494b8672252a981cbef12e52cb62918d58931b098c59685b10b861abc95f87730c921a345e292cd174a47bc0c182b91e3652644c28035128226344c7894713824b6e42d8711072a320c3dc8f2113ba223c0e6842d0e7a2ecc2b088f2a57f1c9c29591c125b60c8a8abc33522ae01e2596c0310d5e098c3b98287271a2cb495780791a562e948f7817d130a20fc2db9302965b2b1455a8af110b61244154831d165a524c5d292bf1309524e1548b2d0cee173441b9492a71b00c414386af04c61dcc3888281271a4abc03c8d2b174a47bc0be883f0b3616dc62794832606251c4e089d5230e277c3dd87b9196e301c8da53038562213c9818796a71b1c44357825f101a1924154831d165a4e345d29497257f1ca41168341257d526639492db002d4e361548b2d0cee526415c825f13a6284c5258abd159a2a5c5be8491271a0e5411085cd07d620ec7598ec71be6235c64b949b809614f4275549990b6524c6418a88a92733f49c6c2d91916086c1168b7d131d0a060188281050f16549c64281a9260a0414390d89e37103418e8f1aa92f263401a8941128e27044ea8395251d524e19a90d51e3601e4957817d1a562e941f382b10082010c5dd4f1b855208cc16c42639fda098c5818f1b1c954d2e07481389e371df49a58f1aa9230cec2d894912912524c3f287e726aa52560c1902927c1524e72489a10e4e359aa48c439086e4d5429487e507bb0f743cc534b806246f278dc2631e361df49a594909c931ca4724549184c629fc54a8b0315de0e443dd8acb1606291c50789cf0f72216c62c946ca91b0cac594548986864dca9a5ca7f15962a545818a47141e273c1c8934b15b21aec3dc87bb28db216c79d93bd885a1e2a78dc0310efa46f478d50fd8fae12dc39e4f1b84c62bbc3be90fd1e364eb67a88aa8a6971b142415345887210dc9aa4f1b8b2e4d1486a910b1e361b2c3639355277a0abc39487271916268287ed0fd16062b2c35787bb148e273c78d8aa926961a143418b3508561abc42d8a47141e303c44987d916361af42418ad8a6972aa41f9942e9e3743548858335275a2e94695934b134214a439482b125b60f9c0c18f1aa75b4abc1548b2d19160f9c4d086651ab147c634c91f0a6330a9c98c4f898e4e14ac9d642639f12098a97ac04d04e5442e19a90d5291d3e2601891bd0ef939862918593093a1a542a8440b814a029c22c436798f634aca3090c31f124bd2131c40b0efa098c1b38a791fda398487ec593268939865788ac510b60e7c7308aa3112a109419d948f07d6435443c8a8f2066089ca36873486cf3fb41b34f1d802a3c72831cf4111050d9e1318367150229cc50f89e7134e216c44887d70fb21eec49f88949297032c1b74367873e102c3be8597268a098c4a586c50d961b1c1b380a3014e292c5178a3304e2216c2ce90fd11210d9e7a8948b0e22520c627880d06ce2b345608a9d10b61ee43dd8f0d112222543df8425085e2c6c19d8b35031e01e4154910b20510d9e3889483189e1e0483192fd10b60d9c7788a97055e435419a843707c1418e3889483189e1e0444a948d0f7652224a5c40b0efa098c4a59062a91f0f8c1f0817d290d252e4a5947ea0c73d44a4587112906313c2cb934520c62b3454e885b0f721eec4488c59112a1efc212842f16360cec59a818f00f23b3481482a9030a2cb44ea50638e22520c6278597268a1e0440690630f76522468150639ea2522c3889483189e165c9a28781101a523442d8367152e418c44c87d709062b6c6a58cf1214224f459a8455037e2c6aa46d48b0e22520c627878118b2225449f9489a0c60d9c54b42639fda098a73cc0bf0271098e205877d04c629e473c8af0a6c33b6470e82e105d609b273cc39f1cf14d16018938c9cf31abc26e84830f762b1442d848d1386280c51d8ad30d761af42ce9345166a46d44878953061210b422c8e1d03de0bb413881350266174473c913aa68b2b14249868326c1098e205877d04c62a045398cb70f72216c50f89e7134e1abc32487bb2902120c60791b514e94a3e65b87b910b612343dd948111ca2cd4607893116360c540e184588907189c6128127251e120a88fc10d0271278639389e0890716dc9748617098a130409291bb2689098e3be85970d5e102c27e911f068a4e34a4482632916418c1cf8482a91709043ec80aaa0c710949d0833521aa)) (q (ReplayFast.packedGroup 6 0x8160bd92fd02ee0814143d3fd11290816102817b25fa05dc131877305020a8c03c818f18b2224444a87d9050e3d4454e42878e2212445be80290f723fe4a4187bb1d120a1a151c2b925fa316444888950fb23d44143ca9d135e27bc513893e840b05ec0bb82630ee63d4454d417b8f02098c3b9880d040a274c5258af1157a2b34388849116fa0b240bd883316a63e4c2a18eac82f705dc0bd428180620a1a102c17710b605ee27e8895084a0a1c8854177840a2c0c72582050d5e0a042d882a312321a649f08d2b0cda148c03c817702f647044d049198d5e0b62151c6af29210a061028b0315de098c3b98abb15960a041518a950f76216c55483f909221c44a1786830e6a291c4e78781141e19244c642a3840a098c14086af1b42246401892af0545368610282811606098c3578aa91aea34ac9c689a11d9a277e3df88ea8503081458186af0502277c95f8031050e4abc03c91ef174a05f441f89a1109e0ac48e081d527ee1e5a4efd2bf152a098c42d831d13be36846414ccb8baa17340768cca9b434afc33b8ba516c2268476691c1102e20640c1870903aa40a2140c2630d5e0a024efc2a919164f6c4d042a3850e01e415189df13412636248871108de088464b8eb318fa20f41958b2f095611ac2ae8518840b081496c8d8704c61dcc12f8649131a284c5258af115f22af499488c9123e384c17585611ac212ac0e6871f126e2e8c6588201048926364c682051b42098a947c5b10bcd3cce2068233066a0da26d0c4fd0ee6192479993511b421e943b987bb25b5368634c93af00f21e948618101251e0c1c9cf91e51b42114a947d4610d5e1dcc947822f04ea264428f8671201a2eea9a8c77309fa192415c831d26a21e9496dcaeb156e4b6c548535184661e94947cab715d616c4a08868d00aa179c30f8ad50962311c11e928e9e6716c435786490f4a2bac55b8f330d324f845d2866d26fe05f40c1899100f2146c00b831b04924d4454887bb25b7271c5038a3f0b864b6a9a8c22f2186040402a928f874a0a2a799c7a51e662bac55b8a91138e281c51f82b90b86192496d5231a2320912799c40d148308cc9f5498d840a361c13187730c9229044c6923113a6284c5258af115f22af45668aab1192247c7098b7d09221e9c3d48f32a4634b646c3825f101a48c43d28dd925b2361c55b8b7d059251ea4c6c20525b2361c131877304be20344c689d31426292c5788af9157a2b34464891f1c262df424887a70f52514a4c6c98d246348c43d28a910f764d424c6cdd9068a19244c686850f4a1ee435792af174a192451f8a07138e2bac55b8cb716fa0b244709481122e303c11591b503f22b544c885b726fd26363d28879156e0fac5be821b131929066c3880d0572290494789d31426292c5788af9157a2b345558b7d09221e9c464891f1c263cce17581fb0ac24064a288f32a51f0ae496c8d8704be2034324928f05724b64324947b868a361c12f938b1bb21a143dc87a510ee28fc4e38aeb156e2a9464b88e1290232dc5be8923122e0af4115832d078d514e17581fb20323584a28cef31f25290696c86491482284c5258af115f24ffc2f988c9123e384c954c2eb2551290615c8d8704be1924520928fa4624a3c9a8c7a50f7221dc51f89c7156e2b1c2488685118e2cd446cc8d912c2012c88b528f951e2a445448a232902384a918c7a510f22adc5638a9116fa12441a885d4948301cc357825f0c920cd42068233131a19dc5d292ba931b1e9451f8a07138e2bac55b8ac70922175406e8371071e4a3a151c773045e0cdc8e081f102ee208433785b7148108161518031131a4bf43c086af04c61dcc12f880d100608144e98a1315e22af45668aab0e222df41649231068a0c9c1109493107a3acc2a189770f7948c65668abd15e21c445be82c91496274c3c0880d0c920a1ca3d80790a86063c75648038b621a649f0866d0a46200c8614205931a0a8c97e826304be081448c80310d5e0a1c957807913be063c357864924624d4439491c102ee19bc2cd85b728a20c9c41e94530e224ff2a28ca8f1512288c4d589eb15161ee465b86bb0f7646d29a8c80d292d48c63248a9d135e27bc5138aa312e61eec3dc8cb72382325ca4081bb181e23a2102c2a3131a4bf41028262a3831ca48e0894b9296005a65fcf9311c9246600f8727246108161a280310d5e1dcc12f8287255e01e46958919040a277e2df9450840b1abc9578d2b00620a1c03c8773040a277c65f881710321c0c3848ef783ea191a65fc72923820cdc1178773237607c44108a418c8e03f452049df93aa261401a898f128e25044ef84910e221ee465b86bb0e6a0b248da4205831e4abc69587810b6e507c966866f22e6059c21583f30f7623ac3dc83cb07921efc1748205053a46ec4958947128223924a5c7e7237524660c786af0c922a6c54e89af13de289c55184910e221ee465b8735059252044728c0f123246d41158a9f03f216dca2889728547263435782d9054511fe393852b197e11fa16cc5b100ee1a345e28d2b27f24c9c8c642a3931a1abc131894b05460ae497e87810ee6097c40689d314262bc455e8acd15561c445be82d929262a5c2a1832704421ef441e8eb312ed0b665558d2b271a23ac9a889c08547252c4c682631dee0c7403986af293216fc33792cd201a) (ReplayFast.packedGroup 6 0x4bf446187770ef20d9c8e5859d074a20f419289190a0230fc1ed8c3f1b9224644d08b6100f130fe0d681af06d52d86039823303ee368c04d81d1003a16fc33893d90a5d2686320805103ea07cc38180790b1608cc1b482d5197d246633b92af19a608cc65d4367813e230c3bb83670c2b189c2db870309e6184a1b3c09f0ef203041d287770b6e189c40192fd0cee4abc1b3823302561852401cdcf26dd18565c483690c2a33f425385c5989a2bfa1b3c67722520b6652b8bef14d1030604f87790eee230c27e8dc90182472c16c836721aa103c1edc591274a148c9534367a54e2e9419a8d2b265e08bc15892bb25420dba16cc3350cee1a3c9578cd321aa08cca0640c1866a16dc31380c106ce0b6496c93f321aa43641ed842507624dcc606817d020d0d9e119822f255e4dfc6ea42d98d1e164438140c18b6e3e240608ba50a0219bc8f792cd265e07442068233261a1ca49858dd281830cd4349868f255e435411982a919164aea04fcfed013e030416c86c70d96490418d8773157e2bcc3628add09621abc2e28fa309fa321c3df859b1cb63ba204fc0c1013e2ab4583877d05b20fcca1787bb09fa1b148de8add155a38bc5798a1713ae293c3248acf1dd20d9a04fc77d01820b6457984fd160e46f436386cb24821b1456e8711159e38e4140809f21aa200a04fc7b915062c141cf8a1713ae293c54c92d1208a172c04f4803866a0a0415783e722ae19a46d045c58d8e1b2c920865f255e368496743678e2220f4196832f0f721a1464b8c7d06ce2cbc3d2899689073acc65e8b2e85b33fb416c43678916171441e832f065a2cba16cc0c115e62c1c16c83eb0f4a2bec401930f09061074a1785b10cee34ac336803123f60d9c86194610f7e1e443c68365132a086448bc23d0155200e58387a515f6200c95f868d174a31ec4d0899490072c145678803160e1e9457d8d2b174a26541588b612382060c21c83e890072c1c1f587a515f619dc43c92bf100643542a48d59230e30fc4ca4803906a2a649f88b5306a62afc113877315050b660608b071d9a38e4241803105b2200a241c0c1160e2ab43dd87b91c720fcc3d28e2f15e61c4450b89d7149e1924567848d192e2384482891709061df455f825f09222df49a8891904554d46003832d03fa0f1c1e6842902e1120e63e8acf0e22285c4eb864909062b7477491b7172e0cbc1968519165e122c25a846a9d9b03047668b071c722e9469589950562515a766cb070cee4b3c5f78aad255e3b3415492bf0fca1f9c6459241132a060c885c34107cd3b3615492bf1d9a322c4ca4eb585f60f8a72dd2470bcd37de33793a31bed336e3368cdb0ce137de7a190c29b431f9c72d4b3f9d6a20f2500c01b020d11fe6848dde84c72cfc32f866108260aa4450884107cd03067f680c082ef0fb41ca8452825f2a7c1938a8a81832034131877302ee030409793ff26264b6412f921518b2471c2588db7021a00e43dc8fa3189e1eec7258cb7123e311c44a823d084a07241c5808b16360e3c1d28931166a44fc9af8403040b066c4ad412f818205dc1318773025e4b641029329112108169898891112a31643e887d9147e281c4e38f9b158d05ee19e8a00818303040bb93ad04c60304577817b050205dc27e8205152a1a34581885b18b2291c5078891112a1efc3ec928f085e238c4b48b0310b6170c32487b919061a1c0c794911bee01e2060c0c125fa05dc44a8da102f6098c3b9812f27fa4e8414088910f7e170c12f880d0c921c4462794831c9613f488587b918b2224444a82ef08fe4b6e7a88a84a2171a342d885e72186040c03c83671bef0c74923412f8d1a507c7ca812e9343060c8e0447f8f760e544d040c19b4205ec0bb8263050208143b984fd025e11fc57880c110664e72097c68d0b6251aa060ca971496284c4e9868d101a224444a8c590fb24a3c30f863715b629a42588db7073610bc2fe853901821c7c7b7812f00da233223fc68d09fa170c12f880d0c92216c448889505de4a3c30f863708fe28ec50189c3151e2b4c53087bb0736320c2a18f21134237dc41d8c0688ff216c44a87110f72313c72587bb08fd392e05480a3146612c4274447f884a216c34685b1259a0a042e186490676523c1f588791e42063c03c847f20524fe49d442059e3608126d0c17704c61dcc55e8da10ee6216ca0c88949b43098c0bd81771b421dcc55e8ab50f7213f43dd868d150e2af442d8a2b13e626cc2e1825f101a192462c8891112a1f64947863714b20e6c4d0c85b080626826d0cf1b0502081603c84fd275d05ee0bb826302f608145774cbf8516093c649493f895611aa102cacb16061dcc55d885b0e2231645be87b90592216c5238a0f139e224444a87d90f1505ee3c0817704c61dcc406817b040a28ec4e18ab5158a2bc4547885b0f7611bc448889505de1ee464b89810fb615662b1855922b108163c0877304be2034388820513a6284c5258abd159a2a5c2488b7d04520884a4985430f7a25dc4be8eb3197d081642d87110ee6097c40686490f7232dc62c8895040a313ca41893f145e2a243dd8403072a2686641842f1e422636045819b24e924fe627885b0e2212445be8ff9059224fa48cc46f0442325c759883d05470d342e84205955e28ac4f989b310b63e6a0bdc17702f64bf410293a11129)))) (q (q (q (ReplayFast.packedGroup 6 0x6a4210512b8886110489545498a9219d2895d3c9114a489c00a8d13002e00643df89911786263a86cc861289531ee63d90c303b64c9a822c44308824f249aa504190d639f271cc33b1c713bde51d8e4b145538e621d91f92339054604f86c902a132ce7c989a082a3027c6ea809f02a21a446594cbb9522397c53d4515955e2ac454385018b3a39f20a8ce390a2a027c99286c902a2140433b938b0b834f2482245018b2e1b2428092d30c824f248208075034a36220a8c09f1c721704364815115e22af456d88c50f7e22920a8d0d9013e38e42e0877d0d9214549928d87271619dc65d8ef70cde19c442185bd114a4f242978819261e4b4c384864702a24ac277bc09f0a2a38e499290d90b824e2c33b86c92792229489588190fe2076c9698709002a3bdc0c34cbba71619dc65d866f0b3616f42df883d279244ac89e92e300dd32ee0b393c9114a44ac3f8842503b63cb462a917c8b831b242db8dfb19763e249be93c90fe2189c2e050d9813e1b2471c85b10d1a2f14a39866d1f2a17bc99381db03a24fd44555045914a44ac3f88fcb88863bc27c4c6d903be076c7c486749f57510c02483149f1313dc92d4f7d9c9202527abc5b10cde4c9c2f74cbf802a006465f42258e4e14ac1124ecd8f2e21041f44e399172027a6eac43b225532fe98189c099771b6445249e18b7a2782627cbef153d28a608c80408a2b027c45c87e30d922292234c7b1192e01b41ab8eb30e661742060c0e51359027e234809f16023df4234809f160a03043bb8691006246f465f8acf20c62a649f88a2914d614540758b61955a0fb49b34a2996021a440188cbf20c62a649f891bd159e285c4eb8a4f10e2192428a8aad064e0fb46508ec920b64d9c07289ad0f6201944b5868919ca44a456e499f8b22141228ac691006232fc8e24469813e11a457e85151ead1e2e41d8ec68a2b0304348846915de027c57e8777006232fc4418e4d1f5511a65148dd50182027c3bc825f0eee00c43c58d8708d24c0426e91bd21be220c1f585152712313c7e39483189a310c5b0839b2232402465d8df3118e20d42458fcb133e4fca234c09f0f16361c5148dd501821ddc26e87790cee1a5c980825f21be4e2428a8c4f1f8e520c6268b6108d232ee65d8ac688d30e6c0758c8500da20cc7798fcb12a611a25b0ccbb14c51e2e0188a291baa030404f87770f162a3c530839b0d222d845698cbf237a2b145f9859d238a2a8c1938c0b0e62346a3c5c09f0eee1de412f80c11baa28a40188ecd16c232fc38891bd2906220c1f58e4d1c721f1c6218fc728ba23ac54f92e725e626c487e88350f1538e671c8a9296c3027c3bb8ecd145200c42db8f89197e1b1431393d90cde51dc5b087049f37061404b4c0b90ce39f2514c09f0ef2097c3bb84dd1816361c28a92bd013e1ddc3208f9b0ef2097c26e8c0b1b0e14549c4805101821e7c51488eb0b2239345524c0b8182027c3bb8c0b15de2bf48228f9a9f571f1c7d5469b9c9a1a6c43e50458d221f1c0188cbf1c9a3eae4758aa89dbb0b5c16a828a9817027c3bb86411dba3e6c1f58ecd0ef201446ea80c10c9200c465f8e4d237a302c7d5841b03ea06cc1d58164981728ec5018a8f158a4ff4551839510ce0c9c1aa80ed11d622546078c0a9f570b5416b8c43047a0eac1454edd9f363b346ea80c1013e1ddc54984fd1c730fac65f8e4d154e219c71c842b064e3d441e4883f0d5e3b72514c7110f8e13f45144f9b8182220c766c6910181396e1ca8a8e9c73219c21583ed064e3cfa6eac0c10d22027c3bb84dd0ef2097c6ea8d87271214544418411265a224c3cf939e9bab027c3bb80c10d2200c46a5cd4b1105373e32083b101fa07d47044d4b8d223d0465fc591229d14569c48a4314162bb457a88630a2a224265ec5b706663a945288e9d0dae1b6c6194cbb8a2a4a8a060c09f01824bfa645c34d0e6913ee38284fb23792686032896b0d11233e2de85bf23c11e2e449883d05d6080c4674615856208621edc7290431030604f87772422027c952877901821abc36286c70d96246430a87111b92472c627948321fa0f6c41a918110b61f1c7e38d4b152e3bc44d8839505b6416c7638b368c2b1c446e491cb290643f467883a5021a0f6c8c092fd10b6310c778823d086e0e2a1edcc4f112222543e387d914863e6c57f40c1813e246404f88c30eee372406092fd07b50306060809f11864a943bb87111b9226842808ba503ce18548e58c4f29061e2c41a9181255a216c3e38fc7189a310c6958d4b152e12d411e932f072a07e41a087290562086482d8ec704363eaa3c5c71121fa520c627859d107a1e2c57f8a4b152e1f1c626901d0656224c44884b5194e10b46b0478b8e22520c62787af0f7232dc3dd8a4315261e2c1ca92568c2b027c3bb89a1118618525b0c4f325d126863888677255e0ae45b091cb0b3a339401584930916334ca4190fd1342460442d87c71f8e310c54b89b1168e03b464b8b2f048623a24d0c711134220f45258a97065252325b0c6270be61c44324948316c24604a428c4c96c3268457f8a4b0f8e31346218893255222424d0c7af10f2100c54940c1813e030448cd22115d90f6e3888c4f29060d9c3d787b9196e290c5538f510f7623ac5f787d70cee46d430a91ca86cf2bfca168aaa8183027c6e487110182) (ReplayFast.packedGroup 6 0x23042cb8c6b0e06055c81b850b08da4e4a09bc8c10b2e1c2c38181b103ee026c09b882ea2832a741d483ad26e544f61cb80229f9305448a04c81864e0fcc5ce8327190229ac4f18a1b08563cea7c3c3a9075a4e1a746c3931e75368e48c83330cde2114083928906d650dc119913c92330ccc2df85bd1f92453c6d148cf892223147468f86820f032c0d381068b8318c451a42b3824a44020a8c15121d60aca28acabf1dd22d4227ec8bd119d0ace28a82b312310b6645287f91f950ace0a882b309fa4c2a159c5c102a2145445b88a5056638dc7ad82d8a6cf1ebc553935f94fa397c549523d8f7e4d9c3df87af15ae231455c45c18a2a4a9c9d2935f1a5605443ba85c10a2a4dbc91e937b274f1ebc8088b0125da2a4c3888c0aa47b34ac2db866d108a01ac394861d247a01029d2c5150b824e1e9c3938d8f5e4d229c3d40516014dfe57f87c7160d4df604d93d6a6cf2af44628adaa6bf05449b387750cee170428a935f28564dee57f8abd160e32b456d536f867a0cfc99751c1a38229a29b3c5150cee1704a159348a6674e243e08afa8b83054478a85c0a61716c434686350bcd406e00b93389e9b01045c345c18b821454953901b0a2a3d34953521da71e27f28fdc491157d406e0a885b71c621dd428a8333108a1c9c997923d024a01ac26a8b870cea026c13a932726d93d362db913f02a136ce16982d506dd17060a885c115b636cc45b88a50f7e23144678abc9b67145457f8151160e1f1c4628abd0eea3d3495345c18a2a170495348cf8c7e30aa2e0c1510b82424c45b88a50ff61fe42218e971fc22e1a2e0c7af0a2a4044717815120360ecc3ba871115ae2c0456492ed15724b0c98583f308564d9c4678643243a37942e08db30f7e47ea90ec3330766045c07a8b8704ea0db28fdc7971c2a0b4490e48cf86660ecc02a88cf1c62211439391fb262a45ec06e867719a547ee1d988cf088a093c5c38edd266647ea9b3cbf122e704343004cdb80ea01dc291868f22e6336a80dc51502a21dec31f8f4d116e30aa7a6c1510a2a44fc41f833326ee2e1c80d81df1f221112664c21b199114560a88f4d0a2a4dbc0a887711e7f50e455145c190ce3cfa28ac1511e9a05442e085f70a2a1c445838e2f155a1dbc3b888c126be3ba496e8e7d153114560a88f4d0a2a2b340a887110ede2aac2e085f725fa1dc4460935f15b6167496e8e7d152d14560a88f4d02a21dbc2e0935f0bee4bf43b8936f0a2a26bc5138a9f14de2a7497389ef15362a1424887bb07221734786868328d91456388876f0a2a1dc49b983f326ce279653a89e515154d9e248871111821dc42ce8b1526ce376c5f98a6ca6e729cc72f8a88a6df17040a8876f26be23043b892dd98560ea489f86430b7e16f496e8a48a6cf39f452a530ba5e60c9441e52f386d2086c5be52dd9f92453e10580429fb73f6c53a513f875238c41999437108a4404393938e8b83170446081508b8305442e08f158b621a3431a80310bcd170697981510b821dc43b78f150c5230ac42a838f24d244fc5558a81152e0c9c1f68d16a27f453c90a4f159b0e3c5456d8b07157a12c4994873c9e2b4854934932509221e9457d89c7140e28fc53d8ad50f764c2c78687b9227e30ac3218f14a27f44fc1c8946ca29f124496e4f4d8b621a345e286351e9a453c2f5535f8c524d462db8c250c2601ac8c8530b9b0e2eca89fd13f1531395656387d1159d17060a888b5114a1fc49e488a90b82110c9718d911ca94bce9d38aeaa443488445551918cda464433a40c181da0302141c923057905460a88929013d0546141815125490a0e04f892905054ba620b8a40a5a3110445652cd8136007429281870ce94afe1d08a54a57b3cb4650917c92531a445f542dd88a6115416e81bd12514aee0938fe0a5631c4454752ad8e2246da954c3ed15254a861d38128a4c715d4402525b813602644024e2395462a9c54d8a9f1c462a92910c68d18f5484648781eea3f74abc3375173a55e45cc33651bd83ea1c128c9c5792325227e262937a8507054404f8283113e0acc45242d991520c0c16c42b385663f2e45483031f953e261f68354996b1fe470a489f813e054414188a9114a0c0c15982d9888613e2159c7f9254d0a0e1418af10e22027c16c8acd02a20acc3bc877709fa3e2456d859d15e21c4455591bd0f7e227c39e873f094e08f465a9325100a39f490f8a96996b1fec4f08ef124c649ec5348385074a32d28dec8ad23fe46f27c4caf10b6e189c9bd84a70e7a1efc4568f89237b1104778428382a23484953809f056605443bc91bd113e0a0a27bccf109121b02141c7fb0f7e1c4405584fd0e7a08f425389e109ee49ec1c28cff24ca0a0c020872904321e4415392af27f547e63cb82d1084146f604f82b302a246f28f0c1d503be058a8dec8ad27aa13ec33b8d2b0886110427b44fb90f20fcc80842d982a21ddc3468bc50c660b640e884fa85b313f416c44f9803213de00a93ce8567054415992a685b316c43468bc50c664c9c2f442b382a246f4294809f0ff2027404d87770f2a1e6441f88410e52272415982d1164219d403986770df6403499393870df21bf427b836f09f2057416c93d323832b3456d8c89152d46f604f85b10d1a2c828dac44326a9461e21f94890125455e0e881a5272d453e0e89326a27b)) (q (ReplayFast.packedGroup 6 0x26546b7872925551a6e45e869b110126567a686cb0d8e0cec6638f591a7e199c4ca54afa55e47baa56c8a1255d3d36a5392a70676529c69f94ab107e16fc7a694850a524e627a6c5bf265e20fc7a6884ea9570cec69f8f53265e0614a4486750a525212a54c84327720c5c1d78cee9e9b19ac9cc4ba1a25e11524cac843295210948e4843717423d3401a89c1128e2654a308f2d071e3ceaa54c84f00820c5aa2dd447030652244278092a88f026404d93fea7a7060c04c833b08723e841f4902929120f8c08d92af272a511c04993d30422516c04880750845529e45e90809a1327f44228d092431395672a8ac4a94b271c5038a3f166d528e02280410c39528611d8e4ea8ef047c1d794771d39504e2229412a93f0c6c1278292a93b2bc4a4dc71116f952663b885c09d6b3ad41f35497905e209417b831ea9270c6c1494f5386823d4aa48c7a514c52de61da8b78a91f2e1c6198bf09b970eb46e5501f8cea407c3375469a8d21872776c50908e63bb2978c6d70db6005c9784fb9867610dc7dc548d910615447265485886e10e4986548185ae08eaa25c2b126ee35643cb944b0a520c0c404547b8b6e184c035866c9863047c6184de985ae37a2a3bcc3307115186020804307113bbe31885b71dde047c04686d716561862a2bc71125e5514e29493310ce53d367ac8d3f00863d32a28d3c91de136766498fe11b390ad681482b4a89f0c4c541544b86760e12a20c4b5289d50e636f940d887e22a2a03c33b19b1461e778843f230d3df67be8343030a43b28c3c183109e026436f93ff230d28d6322877514694ffe29583229efb1fec1578f7d0e4e14ac3ce43dd8dba44c429487f916de4cc41ee53f9896a12529fbc8bb21014fd61a18e0520523ea406d4fa186760e1c7d0838ca7db22443df8e489a7f1c9c69f40c181820d4a9f0c3af1ee319147b853d38a560ac40494f5f9ebe2a1409b8a9d0d8e1abc8758aa3153e2aac80893e10ede230431f859710b2019c59e4f5fa7a643ac7af53e590c2219c5834f5f826e1abc7af8f51026e1b2497f4f5f826e1b2435788c11bb644543b792dd1ebd4f4e09b86c915321abc96d52718f5e2aaa280c3ab24e10a1e28093d310621b243578711050e2bca9ecc3ad10b14f4e28086c90d5e4f4c5518f5115e54f4e28086c70d961abc9e98a9f22fa2a7487593d927c3341c54d53d99556311480853d3a1d6140436486af27b24f4c7a88adca7b73f7453553d38b3a0c9c9e9886110793116460876f0b2e31129eccf51159d4f5e22093d6a7ab005400c93d4a7af22d43f888a6931f005400c8017131d4f5600b89d4a2231dd488853d39ea22c1a9e7c8bb22294efe1f683271fba397c52953bd916a44529dac2d510552ca633b92af0b9e2d1c15c8b288a0304dc57787110a021a4409b8aa915b22b2c2ce8beb18162c12280c501026e1c445774e0d8c82165c7065045a08a22a2280c1370a022c0a9d7c4291e6d140609b8aa910c22b2c2808ad8a75b03b42e74f5fa65a3d7a860c7b72181063600d818ca74f22f45cc49198b6e2462159c01b05654bc636d92f09e3f110478f516f83c645ba941c3b1250547d62cf91f4a66720349995265867e49929d2c8bf178f2f1c9c9cda910f94e2e3f988b7114a1c8436988a703c63e4464a44698f6611a281ac865206946fe42d93bca1832184860506b814e41aa721ce43271506368df818c869f1aec1a742b3867e0aca832c02920c94bee19e92faa70f02649df44cb8b5e132a9a1c5af26854c3600c930c9e3f1ffc78f52259fc248928b7c09922dd391e3708e469c4f0d14713478980ee1e229bdc5e5288145ee0f1917aa6df16f4a035255a4aa057a941c5af250547d642f91f4a34b10ec8d248039086200a65ec3a719793df63fd8f7ca6671cdc999527d864e49f29b3c61f276931564308c549cdf0cdc7374ccd8e4a33328a4c5af22914a162f99284a4ef1b3c93b51898b624622729c25b1ca54a3e34b928ea2eb02748ba43d787ae4f9297ec88725f940163069004a47b2cd464b8b1b247a2cba944c0a5014e116a91ec7cb04861cfa8f6c7cb05be1cfa8a7c7c91635450621687d911313e1e05b93b2826f04dc45e8f86a25701dc8314fc98c5a185ca3386129f0f3ed409b4f6591763ed2592c5a916493a364608dda93cb190c4f24da38b0a20526c9c6431ec9360e38494770ce127961db8858919f10ac74645c5a7da27243cd413793ca04dc6c185b720c2129c3148af102a22e0c0abc5c5160d04de4f28acd15b62bc40a88d93160e0d9c56d8af1118204dc4678abc826f230431f885902ae04da6c9c9e515e2054445b88a50f7e214431f88c51579360e2db86290c2e418445b900293cb27943148d8293cb27946908d9313ca05447e488b71f0e4e9c42b86f90c86368a7e4c9e502a2376c9d3923d1149376e1d488529b2718fc6c1c9e502a2360c45b8f8710ad360e4f2815110b230ac1d6936699032a3c53c8a61227a2ad24f2c8c102a2364c4f24c6b83a607da4f2cfc9228205441d483ad075e27945428a6f14ae44f463549e59f9247b41d783ad075245044f28ad3151e29e4530913d17e62ad4240863f1b052796460815110a23f241d483f3075a27947e483ad0c7e0ea41d79141071e44ac6408a55150e376c536512b9182424c2fb912a98d72a6c31f813682af) (ReplayFast.packedGroup 6 0x33a2033c08d1102010c37686e70d8e1c843928723108218fc4288857117a0bcc3a78045235a06146748eb51d7a14bc28680671c310bce2858503007e107c67442ab8132024c1a182b4850331d400b40439102023415587630cce010c63a91d3002d010e046888105561d8c33393f71f422fec14087e11d72455494d817d05e6456c6b3804285e73d7c6f691ac8503023444082ab22de1d8c3338f5f0502010c00a8ddf09b10a063b1866700321fb417982808ccf15dc2bd87568557529c69e8881011a340442185bd0b6e199c95982ab0132078c1f4884f0422201c82f42ab802e0aac1f48f5f06061da42698d5aa567340469e888126464aca680c08d16ca02345fd8d3d110234049538071261a060c8ad80930a561e54018874913c14ace365930ca2b707840f193f4856b0ad41f44d01811a34f444086cb13ca3d7c68092a71bdb1fdc157879d09b214ac0224d018d96340400a804285e70bdc17987588ddb1bb437988509bbf0be417e87588dcf1b9c37588509a7b22040468bc9198e09649984881811a377c44094a70e421c94391883f22b6152469e4881811a377c39088809bbf02346ef8ded22b71d8c46087eb22b54aae9558a929bdb02346ef8ded11014aae564916194ca29f489e8ab89b07360c564514589a241826f6c7f51c29377e0468ddf0ec623046f69145003e31d400b8183203e16dc428863f09a633128a2c08d1bbe1d8c7d08cc69bdb23043b187e11d724554a578ded0b6e214431f84d29bbf377c4404e2b95721f0c55b4ddf811a377c8e48e2aa1a713b43824e2ba8b638aa6efd4a71bbe16f499b4ddf811a529c6ef90d300e20052869d0d30fee4c32869cd671411377ea238ddf012515260c28549174942ce3aa88289c3301d470c5069a566299281cc5750ae23332655c2a507cd15262a48caa9f4316f42df80429ebf27946198b6b0eb13bbe18188069a7b458469e4043808601143ae4ecd8032005ca514ec5959e2afc54c8a83227a29aa715ce490fee005a6c1c7c3158d3146392872320d127963ae8e970ead24662ba85710ead19863ac85790eb904de1da8b7a811b023436481370876424a0d7c1af1fc24aaa143c8c10ee227920d7c3ad1f7102360d786c5026e0a1c36285b720c2365c0358675118218a40468eef165651e42c7870a850f06bc3628137294e4a9c2db94aa835f211c0d7828684273c2c53441af835e18fc10988c1183511fe0ea870a84273d7c10981af09fa198423f9485254e0cd489f8d3f18a111fe0d7863f0752215c19a8385070e11fc86a840d0d1e16440478b8906da045c0a0907b0d8e4ee424b851f1d892206a5392a68427084c0d78439086e2464440930d0d8e4a9c21c8437261a0cec69f94ab18a314a441f85bf2731303600a90b2923306bc31f8dcb042610dc21c8b15075e22f498686c7254e52ac41f944b2661084e0d78213123222049538099013a0cec1578d3f07d20614a548f530129220631f88bd0d22220420a8e4d0b22408248cc33b162a0ebc45e83871e8a045c9978d3f254d084e31f8dcb06762464a538661261a1b1c2c5948902523e841c6817d28f2097410984230e0a08549c08cc6923318fc6e5833b162a0ebc45e838504ba08549bb92a68d37162c38246618d964f4a28ac63f1b9513661a18c50835f211c0d7828689af1b1c36594b4835f19844608f5f0a2a06ba23fc335181a0f840be8185145a50ca0d7c4d70cc223040d782fd06060c046c141af89ae10dc0d742819182209a0d7c1af09ae027426c86611182246437688510502361c26b8099013a3d7c33088c106762c5442a869b071e11fc715838d047a3b345798add20722afa766c2e5119232066408ac4923306bc26b809d09b2198446088250502026404e88c106762c5434d847f1c5645141c64281855e0a049848ecd030a24626c1c33b162a0e34331ccef07d106be26b84370cc6135c04e84d90cc252240d7931b123219848e192d92912135c04c809d1ebe230419d8b15296e04a49b7838d198e0be412a872b08fa0f8433683eb1a1319dc43c41af813223040d790d3255d198e26b86630cc1246672489e10129198e04c88c106762c5421b948902520e34179882689af3d7c33088c109ae145619a8b1525ba0ea448c8a49198e083c68444d78cc2470c7af94b92966135c40c87bf272a10944608b1527a652dca5a85751b0619dc70e8515159d135e3308f5f297252cc8e188c106762c549e994b50b1e20ac18f82d500e60b340fb83e720f619943319357198e11e426b53958cc23d7ca5c94b311825224a5d8819272a06bc957938106762c546638129071a085412e54bb8cc23d7ca5c94ba835f06bc3218702a977470c460833b162a4f4ca038bf7296952e635786c70d96489c4c793d51a0e344aa59c6611182376c33091c31ebe52cca5b88c127a6214c1c794b50b1e20943f287a505c952de5668abd152e2a0489e8a68a96b262c78e898f27aa44f479654b38cc2230458a5407863e0b3416a83e0a72b026ca2d880a9ebf19847a6c8c1222937b69579394835f1c24a3c81f70cde06bc6f6469ba00a4dba330c8470cc20a1e1438f5e8cc33d34363869b0cc21a44a0392aea9630cd475a54078676521481449958c8642143bd88508d37265434d92a6a5570cec1d6940718660e1a4cac33b1e9a1b1c69f94a7290a))) (q (q (ReplayFast.packedGroup 6 0x134a297c015203e404c00a8b230a5d49ee9199162a4c716dc0ef81db16b62882766c0151d99030606085cca1831edca2c90c0992b4a2c3f9872108863252679cd2b19e62782910c43b2262516c6ce48a38032228a90cc59b107936462218d91002a5182906c44301a53e0e39289fc877f2b248a38b5f08864f52006c86b107a0cbc1968f8310d60cbc1968ca7001a24744ae8cb105320efc93f8244a3e3339c22951df88864b8c6c8933881a70ccc08d80d2a3a7044c2444e51802a006400b8e50a36300f401c913b13f546b655c871309222df42e8821b01ba443a8cdc725049a19828c7c79f156d46262488aba80672ff4019518786660e14950838ca2df102c6738b3507de114a8adc3ef1669455e18992f497773cb45dd8f1ca2471f2c05548a3802a005c45150b18072357a837c7210ed631d2833c28f20bf13d44144fa19536405c3898b7c9f37397c5394a09864a0e32426c76d109900c60188a090d9222e4a39465f8d32197c6d04ca399460a3a7c7c13d14353d5e2c688249def092c1c64eed84a646c271fc1db16b72d6c33a4df787560144a4f4b3b94463f0450f4a098d9200c45e286331412032c7e94a0996761b2450485b10d1a2c846958df7261a024c2d88f55167537de04c93de9bdb1fec9684db980a22cf269dcf73150131ee3fd8796830f01e40a181869893312c5784b69a4f60e325adc57108ea407a591c0750a3e024c0c344f189e20a3a374c4751c7d13e63898af883a31de40c0c0530a0d00c6364803103021f8c87341818b6200c434686c91a562f1427c8181012638c40e845e9957a312456d41d18d9216c4018868d164219b42918599178a13e40e887050c6e34ac6fb44f98d9216c434684f90dd200c227cc0310d1a16c45908f7d09f217a2374cd2b27463d5a2f4c6c9006247c47be85e90286461a2f4c7f90a522dbc776451b964a20f20a1c6971645034e1d3838680631b2401885b10d1a19b403593670d922824069814315ee2c0c3d08afd117241120a1c5b10d921a343368a090062170c32481430a36504437488b90bd2163c6c28c7b11511ba698b86e915d6271c51f8ad5156e2bd48f28a630f6e508c3da8d5d1e421c3c812881117651ba698b920d264a4c5c69d94230f421eac3d68ef715ae272c5328f2117860e846f689dc8a37050c2d886c90d1a19b45e2851b117217a42c78d8524421fc48ab87070c6e3e3a28dca09028600c42e186490a3618dc3748e23262e28fc57a8a9123ca1edca1187b527cd1ba671193172846448c3d587ad1dee0e549f3451b8b621a347e9937b0bcd050e01886c90dd2050c19a85b10d1a19b428d840d169a463c931451b8d92050ca088bc519de0cd40be81830b621a3433680790a362d3421d919a8dd32f140c185b10d1a19b445c85e90b2a163c29786e9087a4b222f4c8b9178a1a3496987090c6e51e20a1c5b101a61b243468bc50cda060c19d8b4d087615d415b8e97070a4ea41c683b9028618dc2f444e1894e1384a3446d9887622a218cc31d04660a520d7c87708a506ae03c8319105100c65b481ab035e1b64346928b0e4216c4590866f18f6076c0188f5e835f1fcc39086d9035e38545ad922499d3497430e4b698b6206ac34686c9178a2c84695928b03b6134c6198d4896cb110c61941ab8d9206ac2d8868d141219b47ca8c7b11522d0645c92a696774a9c504c8b3193917de79b8aaa83571b240d54549863a20a20d5c1af169a10ec19d87fd292a3672069c0d30bee1da42d889f103561c843f99067169106ae06985f70c721da442888af23be4a9a069c5f70b6206ac36c8b7323d61344267854914121fcc5a4928b01a62d046dc91ba94134644297901f00ea40322a4c5f70db247ac26784d10c4616c45b28a090a92383a504c5f70b622d243f987211ea63df41a18eed14123e849ff484d84a21d7a36ec7e916d106ae85885f70b624c2c7ca8ce903561b7436f933b167601d434a9189288a4e5c426905e9677127c6678b3b1f4106ae7ca8f9b27461c8c0d58d91108a22a41ba884b0eb933a67ca85b10bee3f8c6638723199e4e8c34a86dd0dbe33a404a8d9ca0bf11048eb4fe3867a4b022fbc8b70bed3d667f187af263d261638787191eb22612823c39114a53e8636e86df00313e6e23693a29ddb16c436e87f90a52385433a87271f3537b62128ddc961718f41da8b0b0062215a69ec639182117de69e8f2f0bee50e421d91311b3917de2d88d3d1e5e17dc64e8ded115244c436f930c9bdb3cbc2218ded114a05443fc8853002a0dcca1d90129bdb110c36e8ef1002a006497190469acf3e543cc45f79a7a1b242fb4d3d9ace4f2469e4d678b621a3498586c9267934f664e92a69a031b7461c4c758fee41ba628c253075a3a6c6de4c0d917a21425bad21913f922063fb879c835719d433681ab2599019e0218067087e424a033c043011a019c3b188b507aa4f243f491ac89af0ed44f442f3887a475a0d7c43d22cd019e021808d271622dc36490931872529c21e93051de200646064043811a220402187230e4a1c84033818303c60aaa033c08d05e61d8c021872311021b1436388c11b2606bc6ed806709ae134c3f684d984b61d7a0a4c83f099218b4776861910ae052402942f391021b1c0468043108231440c280151d6a02340218721254e22f43488e4d16ea) (ReplayFast.packedGroup 6 0x544a38941006a4c344c583931182445478e8e3924823e9419d91c3071a3bc42128f3a9c73006400b80151c72397c4b9530d875e2dec00c8017002a518419d941282bb03fc0fa815c9c53164471453098d4217aa983c6a111054c162cb850498e331c43ca52efa38625ca96ec54f1b19305e3138c1693db27b44cc828a9baf1a7c6eb52d3823a04641408040a59b18440f089e4a4971dac1998c3524963142964c7af15cd4ace41d839b06a90dce1bc8373084a32841f6832704360f1c1aa829701ba4c543928218a55b2cf404d8e57251f1c0c3859265836207da931c5790a1548862fc85ea9e972ba47a5937b251d483642f859f22061734165819d0a82325c46988fb241a03bc1a590431079483605c8cf4a3eb217c00480b723ea3fd42aec55d0a2d47ee2a785eaa3e318d47e9515b87e2456a8efd1770f2946d68d98fe097e32fc410580c993fa03245ba4ee99dd200346e351a98cf6464a746c7631d19371e6e389ad1581464e57387a515c1464687f85d12263124455e4dc7935a371a849c6d10c52185a2ebc5d70bc64c52822c6cf0e053ea68148fa907c533863508ce0a0372a9c6268aa2a027218c4328ae099570d046554ffda77601e27e5c6230b5e3ff45b941058b5e17b408280c9003a2dcca078618969f1ec45a74f7d917a2c5270ad02316f9042608f81089c23094c5ca44af895612bc58e4e0b88be12e26d1c8bd2115365641e901d06b60cac6afcb2f0802325a680c76b10a533ce24e85f099931c8465ac76b18a1325666485d09777114c22a830928352e3646a89570b3a33c42fe8d5f001212ea5b4cacf1dd21742594c799254d2c865738a218f5e2b8a50ac00d013d26b62cf859d15a12616117824b0521250e1cd832b171924d62b7857b0e1524a605c819d164d228e08183b50c7a46a40b242f1863e0bc417a83e0913f167c57446fb917a2f1a36fc6a51e811b764d685d08d93210498346c18cf6322221ac8bf20f10b6684e8354839f47ec5674031a3122b2a006c00d0d9222dc4528031011a340494d86dd271643ac84986df1f96228c8ef400d8d9200340e784350ff224a458182d9114910d60e784350d92003445288a90ff646d221ac1cf11662c0c16cc8b92641073e00686c9039e3d6c00681cf05b21b2479786df114a1f8c43a43dd942a209a16cc00d039e24a43d786c905b1073e00688b91166073c1ee8435154e2bfc5f78677196a20fc5904435801a073c3d783dd0a5210d4360889f0df2507a360c6c111660f7404d86c90ff214a41c7839507422a5c5348e15107e404c8c8866d01ea1bf437c815e8d8300c44599131086a2bc456d8acd084a428438888b31426274c5258031159a1b241ee85290ff2154c04d8e15107e404c33680b30cee4abc37d8ce50572382c249848b094e48f489d81cb1ed110d604e86c91c21073e01888b3117200343648a21192a37b4360843515ae2a9c57f8ac91486282c57691df07e622b43df8875128624d441c873f05be073a4a1c39507422a4c0698a64926b218495648758032406a21ac00d086a1b063648ded192a16dc4c281271d9910d600687af086913de7f08c93177510d632480310d9222cc51084351bda32545788adb1de21c448ff87bf088600c44598acd0b3a284c52586c90e7e1cf40e7823d094e109c186824124ca33cc0bb8a8113822a5c1d2817a839f47fc3df84430376167436488870c922e5c39f873d039e08f42538cf119e604345b444359bda325454e89af13de289c5558a9f25ce2a8c8be8435037647fc3df87b70d82428427b88390f6a2e5c5d98b3519ce25846d146c1872a0e8459444f7a8821edc8be81bb144e27bc4d790a109ee20c45cb87b510ea47c227bd17d0376289c4f789af110e1ed441e8c970e3a25b459784f7021e02d48388b28886b289c4f789af110e109445687bf0ff645f40dd843510622e5c39f82eb128510d63db87b5091a325c59a893512da258421a8089061a1b046d14c95a516110464a4a218d923df491049858d92309451086270df234ac26a47a38a82150c672452f8d062cd2006c6c9001a14bc3d1904515f91e8e00692b315ed14be0068af7117222cc9a3400d8f4614bc006887127924a9a297c7a31b2a1b2429785b71bf6498c766452f8f46365429786df132114be0068871241a4c943d180311b2a1b2496486df114a22a48be93d50032324c7f08015002e489c68987bf084a251c4a080350a5e26144218389071e46dc4ee832f065a464ca2088cca593365400687a30d9222a445287e90f42477a906c7a30d921b628c9c7ab0f5a238244fc6c9113e4d424c8c019002a005c4c84b29a2fa2a149068a568d83341c4e881cb0d811f060f784588f4700344388b40801b365436492c9001a16dc6fd88a524c63b3421d9192801b365496489290f461b7ca28800c8f471b246808fcb1149003657f8af915e21f0438c8a1313a6292c0188acd0c922b6c2ce873d096e12d439f87a3001a2aaa3d1caff15f22bc43e0871900621cfc11e8adb159a1cf425a859d262e284c4e98a4b0d9210ec5a6833b16aa5224402925b071a15bc8c38129152e0eac320814715021c147cc87a316514b2645988b91a214ace49492ee9b2b1b246ca844111514a869b58dfaa5371ffc4524d9591662d0236fc6df1b2938467088c94a03f1dac66a4b2388ea)) (q (ReplayFast.packedGroup 6 0x14bc65f9227229a259c04f815d0e7212c48db898f0eb627520aec7370162225c00a80170032490460e88951126303c2978cbf244e45344b3809f0fb2251c01a86bd163621d4022803f128205744c785970eb62cf44ea8641236e44ec4c5871d0e36043c653415d8162490444b935506be3c741cf88930fb2303c00c8017002a00d44a38895183a14bc65f92270d7a238c4888e13132245344b388e90d5e00fc4a08fe11726262c6a089d5178a1a342d894110c6e19b4796815d0a463cec0c389c09a830e7c8508fbb03de325c1878458997f02c492087d90d5e006400a801706be3c740228947006a3f8430d8ecd0c4e18ac2cd85b7131e262c41e8a3900921ce435c85388a5f02c49208019002a005c1af8f1d11261f6444a86af181e30740228947006a3f84297873b197e489c30d8ecd0c4e18ac2db898f131628e435c8b92997f005c00c8015197e275444b835f1e3a02c492088930a5e1cec41d88390fb21efc60e8875181e22547098737008a251c01f8941006a453435e913b12ce2c6c47180bf013e24dc4818dad02262e4c4c785970a0e209424088bf19ca11ac77886830a3132fe44b835f1e3a02c492088930a5e1cec41d8019002a005c3ec88950d5e307443a8c0f0e6e01144a3803f006a4d0c913914d0d7a18044b388e3017e027c48181130eb6263c5c9c0490a7114be41c88970162490400c8015002e22543578c1d10ea1cdc022803f0e8214bc4ea9343244e45342588967131e027c3ad452f912e4d5441c835f1e3a0e7c05892410e82006400a801711261f6460e8875181e225439b8045128e00fc4a080351726489c850914d096212d435e8967131e25e458d809f0b2e3cb428393a509023bc4672869d0a5d2e4e44b935510720d7c78e839f016249043a0883b064a006400a8017112a1abc60e8875008a251c4a080351fc2324c30d8ecd071a189c31585b7088a263c4c591c3147212ac024920f1de243fc88190bb03fe0f0c494497990720ca419588cd1b5a1c7c3ec873e8eb718cc81740b19fc2003451c8019002e005405885a5244e167c5e889d48dbf0d7c78e8897073e4d52058c019002e00540068a390dbe3bc46ce80b113aa19ec65f46df8032005c00a8711001a28e427b8f2d00de20f44368d4089ef22cc5f586df10fd0fd64348b92843b22cc84540b19b3a225c9aa800d14720d7c78e8019002e00544a38941006a3f84649897317a2489c2d28b9109ee19fc340839f07e602c48c38333084a364422984550d3a0e9c1848c97131607ac47440b18032005400b897307e6225c9aa835f1e3a0e7c0068a3910be251c4a080351e5a4af403780b107ea0874884883d12461c6c0b693b289ef006400a801726050d7e1af875b2482003451c825f112e4d5400c8017002a25e477884f710be251c4a08035072a01bc87d8c830806277433f8353206623848e8c2210b5a20f24bcc9790eb62fac92049798032005c00a89790d4227524bcc75b2482005c00c8015001a28e44bc867b138219dc5f549798eb649040068a390b3e225c9aa835f04be006400b8015007e3f846ce897309ee0e5403783ed1be6173c4c580dd075647440ad435f8eb649040068a390032005c00a835f1de225e44ea867b1b3a4c0a4bcc75b248225e49138fe117a10d7e3ad92411b3a225c212875b2482097c9aa8fe10032005c649801512e60e2c27b838d075601bc1f6835e92f3097c27b875b2482005c00c801512f235066ce897292f31d6c9208019002e0054037889726aa25e44e084251fc2324c1f6838b071a0eac1afc35f253925e63ad9241001a28e42d2825f0032005c00a885f09ee01bc41e89790e22344a058c85f128e2504641806f08061a0433f80b106a51d6e00c8017002a3f846498d730eb525964b28543192e1a1c1648d40a5df16943598e690bfa119c28b475b8032005c00a80351282251c44b93550eb63bc48ca825f09ed46561ca8f3a8eb73f8400c8017192600543ad8d73884a10ac6b989728eb7005c00a80190eb600840228fe11926465487189911372344c3e38e39112623ac357886512e6259c19d8c711c020c5ca574c718d22221c2228017003200540228c931372344c3e38e390d5e31c28cac017002a00643ad88871fc2324c3df880711d638e444989730d5e219419d8967071a1a44638d19511051d6e00c8017002a31c43ad87bf261931c621592ee8eb722fc00c889726aa221c3ad8d131c2626449d28f2d072a4c6c51c8865229a225491386af1d9a20fc638531b917e1a4404f8885104e0fac89b530d8032005c00a88eb25dd1d6e00b8019002a0114649875b0ece26443af87bf1ae138e64438fe119264fbc0508898937b165c3b9850a92f3005c00c8015008a324c6a4871313211d6e3b3875a912f225c91389792482005c00a80191c7200847f08c93137a23ac4b9833b071a10948a6889312ce216ca5389c092f325e431a86430c7e262c9868017003200544ea898f112e41fc913530d9fc2523c7964979916e006400b8015261a4cfc4bc530d802e005400c8fe1192636745c389731cbe3cb28f7c8650d6634627d2c5b10d2e050c8f74e519926352472848978c52005c00c8015008a3f8430d86cf0032005400b8e0f0b6e28e492088651c7200844de80451fc2186c3578317084a225a71ccfe119262e1c79680170032) (ReplayFast.packedGroup 6 0x470c222427f8ece09fc45f88268a93094c3b38dbd23ee077c74d923924361c943af8125022e4a7490380550a9208e4148529d84a61d9c3af91b3002a0c6c82f949ea4cb32fc9d292cea12f094c3b38723212e0e941998e9b245d425e3b382530e461d74267875918e211b423b8d65003e32fc54c9097197e4f3c9675097a12e2c12930c3ab24c1425e56e8afb0e260e543d28b0724ca2ab4193904107da3ba42d2835515d2037484b5265867636bc1c681d9056931be00f872518dd490631a8b82a44f23a4079c92d12b502d609e813f016a03ca912c819102e1c340eb87028fcb1f943f380149dd717ec1ab806d06b60cac200904a9b2b2384775904a9a270e4411387110e6a17ec1ab8541091620d441d8d94918f03ac1cd87b3244a1744463883b1a254896075839b00da1ccc4a1835b0342412a8e7c1d503a60e328c3c62d2222185a893c33507cd448641f91138f2e15d43cd4e178fea385a62fc33522261c8442285af22223ebc0838c5ea2270cd41d4836906d628b41f381070b5e44fa888c5bb0b72024a885c83f21aa0d8c2f5854f0bd943c621b90f097c3393445d8be0a21318f41da810102c1289604d8a2498e722f48884b0f961e47da1a4c2030e2219e433e87b311c2412c5d18735246a0d241019235068e47b412242758c6a190c42483b3066609d48848b8884eb212419983b3071209d49638c731e8144261199392a1772ae43d78abca1030d342e9502f91da2ae2800c43f087a00527f6c3ad1a013f86371801481f303e40494ba59a562e940494fbfa586311a76bc0751c323b5c1f14fbd91823ef496c94089f7b0cec7de808d230a225444893ed084a1efc1c3811701261c9c422847b0f293ef619d8e2d1f7a461444a93ed084a518408b83869f7b3c546c94fbb866635ac1b589fd046210821e1c59f21fe17341e180e901c2444a7d7c2b1221510c63ec843111253a8e8bb87988e371c6c7514fa5917244827adc4c30932140a799d38516053cb639184cf0c261b3478ec619259a184a778c1d30e093bb608186a30bd53b368f492a69d07199c4f24e5190863ef271cc7f51c1f1fdc00a4807a4be1d8404b8c328b7f1d6433088068b7b16fc2de80929b173974448409783c6362a04ac7c315f9024e0498097012a00526cec7e1105215146864d918cf62b3a6b9c67b190535062ca88249a531f844134d13834211a265fc2530ece2702659c6431709324e567867b15d131c63f687eb0029319e771861c973f1acc57349d5898e39124e0c721200126f62ff85fd0226021c25d499194ba29d4558913d15812236581888d1609052e0a58054931f0e9c74e498ba08a2f4436786a3024e449a4b9c8b90d9e22aa4b3c64100a226f24a3cfbf20412506932870291631d94633487582021ce631b93088dbf0884003806d06a606747414669874a3ccc6d58c528a5f11042218eed002911f644882ef11290d7e00a86d31eb5098e113930901ba0d5a0dcc3ad14f5061e3148c0c82bb110c00a4159868a0fb41a993bf1035050e72f8a7681631acc68340a18f321e5c415847d0b1e14b2037c899112a21943e38ae2807f0cd4208803e808b19dc629403fa39e443200ccc6f08ee1d7200bc6cf2541005601a9241002e005400c806f0042011401f8e511a2501be01a9241001a28e400b8019002a011401f8d1319261b7c1af8f1d173e263c04f89c1116201bc796887d23ba19dc47689d480df22c403782271a51027e64980352482005c00c8015008a00fc6898d4925bd00d601f8d13002e006400a80451fc2324c0508ef110b6027c3df80351372264201ac89726aa0284778885b002a324c00b80191fc200fc6898d73112a1abc04f87bf244a489c35e835f1e3a0e7c4ee869d128e250401a90cf0f72325a050c0a1002a324c00b80191fc200fc6898d73112e4d541af8f1d073e251c4a08143131e05644ea815d1c721abc60b922721421aec05887e100423a4c3d18d031f5d057600b8019002a00fc68980a1192601140ae4159814200fc68980151926005c00c804502b1050e050803f1a2600546498017003201140a189d502b305640aec7bf137105660508fe10032005c6498015013e23ac71c886512e61abc7d2896682870284438803f1a26006400b8015128e25047f08c930922050c3df87e1013e0084419886516a61ec43d98cb282870284058c03f1a2600546498017003201144dc40a1802a324c00b80191fc200fc6898d731322218c04f87bf0f8621d444a86af244a489c8a68fed12cd027e4758893014225ca01fc019002e00547f08c93016249046b98019002a005c44b835f0162490439b8fe11926384c4c8803f10b6219443389c112ce25cc19d809f244e16dc1c691011d9a383c35788990f7e098c9b28c530a4619a41dc8e4d07ce05640aa82a90371027e01f88310162490400c8017002a050c4ea809f1a0e22245d9409f931e1cdc0588897002a005c00c9241007e21944b3809f10ce25cc42d89c106be1a440ae88bf0b2e2214209949682bb005c00c80150162490401f885b138221944b3886712e60cec70989910e6e3f846498021101231c41c641438032005400b80b1248200fc433897310ca259c42d89c11c2626442d8814321024d643578899117e4fa201fc019002a005c44b80b124821cdc022803f183a22544498c0f10ea)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb487052c784a61d7a94dc7230e4a024a586c3b3161942f62678e24a00b06cc16b836508352016402800d25b2529c9964805913e28346ab88af100a39cc80291d71dcd401644f843b14193b5e3cf8ae09ce722a461c929b1cd710fc00a4d579c7a39ac57c4805941a227c0db88af01a30cec21d86d9114e15ec92d8805233a0bf415f83e9082a03440c44a0da0262bec4348ae8919f1e8457045bb85624482084c2492222210c1d781091862015a084c6310b5e16ec1d781088dc72a74305ca57153644f453743178fee4a9a124c6290dc616bc2db85bb0b7244446ab90050da21b341248bc1030e215c1d688ce8493355c36686d1002a40148888843062e092466c43179aae1b3436890050dc616bc2db85bb0b724444823860b036e0c5c8e48e728c171dec6ab86cd0da2401430585bb0b72444441f8a0d247e36ea467c8cf23920c5a6abc6290dc6444441f8ed704b24b1c3b190bd264647242688e171aae22f495350bd8ec6444412c8629108636ec1c2860f024e212c66690bd128324d42b78940a6471d8c88882590c52210c512931b10960e243078127199a0c0c00a531ba17a4b860ea854ca58f3b5c65a911104b21b8c2d7883f1782061c66287590c1e1efc6dd9253084a4d2470e8ec4996b210c41f8cb49daf18a402a85af2222210c41f92c7118222f476b83ad049627b410c8dc904364b84a4e8abca5c3413c6e4821301d6100c1c9835a9daf16dc37185af119e4b845328a690f423b5c53152e18b6e1b8c2d788cf25c22b349988abc9daf16dc2dd85b92222210c41f8ed6a5c316dc88885af0b7616e4421883f25c22b243d08ed7158d4b862db85af222207e48c292e10b7616e4421883f190619ec57187a115c23b5e1588d590f2e4484035852d10120c0c76b861aa5c3288c4f589ab15262a345448a870cf61edc1e148cfa6924d6c97088cf2855411e98d904714a94c6e1c9839d14d94b8652a8a6b18c2295a963c6290b7221541d6931b0c36049c99190bd036e1b8c2d7862910aa0eb442885b92636186c0939323217a0e3c2db9111107e4c94039823b25c239ce96392df1ce6008c99888cf17dd4cc654b932fa27a2a02739ce7314ad4c960fb88210e16165435650bd8a9a42f40fb53238c52214499293230e05233e33d89bf13fe28dc5468ae9119e2a82992c62910a24cbc0fb9324a65f06c4992c70b2647163c3bd531b89aa15ac04d928e8dc7444437188b70c521b3c45292e30af2355e6ab861a9ecb1b848824f13943250a2735c86915cd2f868888e6b23991b8e2dd85b911761b8c3709005062d22ee45b88a891031fe43fd8014877f4b8c2688ccc856709345ca42638e420bec7a48b23110106de45d8263185e470c45d82631d5e0acc0db876f0ec61dc496386230b5e215498d810484c7470c5f082b304c63d940db876311763c4c5618ac515820efc6528ace9e2722ec5cc4e7394a6397c52a4ce39f9e294a5f0c1b70ede1dc45f042b3836e1dc43b782b323862f869d292de96eb190c5de42b39176098c2488e730b99098e0db87631eca098c3b88dc70b3622ec7578be11e260ea41998a490566338c5ba4be19eca098c0db876f264a1dc49918837044e2df40db87711eca098c99188bb1b8e3abc5f083971076470c0ac8a9ca64b2acc2cf8aaea64729dc2cf8a7297c3296c2cf8a5e84c7098c311859b117606dc3b1876f1d0a30ac0828be110aa4c6e7e5837710fe21146d38cce84c722ec8ee8635117620ec2cd8f65036e1dc442a838f2636169453b826315194c6e41d859b14ea098c545530d9b0e227c41e5303955a397c54152df950e2a6c72f8a70a58f4dcc54e52bd993a02325f0c8bb17c221fa789ca8d0b3e2a224c8c9911515008e5428a9d14de008c54d49b59e2626d482a815ca54310ac55040db81b6024a4dac9b51dce451a8f1c8a703c62292090caad064e2a62020c1210081227e8f18aa510da2b8237bc89f159d06de45d887d10fe06dc42886a500f20b5437b882e9ec318b43b484c91ec215ec78e529d866a104488783e70196069c01f5265a52a3d723a4c8b70d9e22943a4861aa17b153403a81b1217948e63d28a7a8e3b1c7441e82030e81357e03685fb1abe0d6a90ccb01154e2b8c56b92078d663d428b6cda918a5425e3148f4a867344446634337866e0ce4049506781fa0e9c1b54ee78da63b9a1dfc80d1e26415400a86d5077d3d2e45b88508b831dac2e0447b803e11ec8bf4ee78daa00521a1c34301250dce2bb831b83c2005213fc767197e094c84b8ee704fe0e340868373107e486c092812101a22b7491c875f094e0c6c96786011dd216945748f4b16b61bbc64e431b84a61d9c84b8ee704fe0e3465f92650a920eac1b9921b024248e43af812501a21c9415a9029063645b411c906686e73b9c1c6810d0eba1d642538c71024e07640f08add0c02166c2d2837284ff425c77392650a920eb45828a99197e2bec38982530ece09fc3ae87590cc23d7c6d78aad265a0a3a1b9cb5b15d10a3e193838f24320dca13fd0971dce49942a4838f1532094c3b3883f0e4a09fc8d9828f18bb31c400a831b18b90a3e98a843901ba2ab41938f8884ff20fc84b8ee724ca15241d68b05071e2a6465f827f08722ab4996837284ff499484b8ee70a920eac65f8afb0f4a2c1c02a82530ece31c413f828f0636) (ReplayFast.packedGroup 6 0x19bc58b900d034a11a43834b17984a397247ec867153a11a697e8e5d0d22219c8a18aa920c62a141ca8835117e2a9c76387b3135e289c4f7886510b620cc3d884691342335c06046f590ce4bf41ca8835117e2a9c76387b3135e289c4f788651cba216c41988310d5e1bd436286ef153e33c408687b108d2268478b80eb16a6295c47e8a9b162e29ba9b2c867110e4cb472e92fd106a1a5c44183eb10fa08942d8936f278a4dac291839526c94dbe34b85b1231a4c243778cdaa6d703749e283550a464d968318a84a6b3094c19f838ca6af159417188e8a6ab4444528923f049e3b8a8fac59f10be196432b91f502de021c28b53518da2047460b534f8d0a4d1e07485cea67b1a0c2a08ce4a67312343d58c97237e433c449498d931a4cc2079c19b01e54cc63dc8cb7166d36d62178db4a5371f3c94f517d88861fbc8be49cd8d5e18444e68890a41b483487f4d95801a4cb24dec32b01ca0d5a47ec7b10732089c5be87350f662d3c2458d9511fa25444de4b3f906620dc41d8b3ea52f22cc613c35f184d49be77388a8a4cf1c8c392938e8e8b1d14595456b8b3215ac3668906a4bf129c3578906a47f18ac752523d915e229a3a3c74704b248760c48844a437520c91e4bbb873a2eea651c7111945034600680d08f07218c3c1482381f6208a494c0271251486607d93c698cf444463351fb866e4872218c867086130c619e8c30855705fc1555067a222499a796c33320cd16e62dc8f2c886b1a8421a4fc9a2223f228d2c00d234943c619d90f0931f0ccc4c745b58fe6343219fd26f01f506262d9833e81f70cf40c4409381f6024a0bcc179012505fe0bf8092824b049404940f781ee024a07ac0f5012506160c2809281af035c04940cd819a024a06cc0d90125033e0678092867f16d404940cb8196024a0c4c33f0125035606a8092816702cc049401d803a062200dc01b031104a600d8128a3032a049078abca14b0e74839502f95fe2a0461e8abc9fcb296c52f910314d13ef6459894121492f86512844506062f827ddc1e70e093e9e9bf86cf1bb939fe2cf8fa6962f014458b4e2f95fe2c1c5788ae723de2b6a6f2c8911ea24d3a69ac02114c90d7e797844306bd336645b8c279152229c3fd8ee696b32d647168092977b4a5c5624b7b960e4dfc4494b0d98ea0b3a4f4cd3502f6024a4b2d3e51c5e2aaa36ac84f247e2dba322c59d180d13fe341840328da23a4098890d12ca07ba1a1c34106850b3e00a87f518d106d63138c26807f06d46d5869701f60b3c01f411790820e2410a910080433df40218021011a2b8c5648aff0cf6045c817416595fe217c8c0800d15c500860108e850c7a13fc0b28ad689ff39fc58085f300423a149858ae30d663df458083af00863ef490c44d7820235aa010cf7d075e2dec9538117008618f41d788570ef600845808aff1f2a191456b84ff198e135a322c11f1f9513fe6f28ccf01ee47ea26bcaa708562fbc8a68677287a2b8a010cb0115fe010c57681171572210c2d785b50b6216cc2ef8ad715c6127c0108b0d09621acc03a8e19049633647a8891f0236404457a81891f5d05962d7926d1d4904de31e8856822f19146e584ff09ae010c1d7833b022e04dc5498d93075e1b54021933102ca2b8a36acb55087622dc45488a70daa1b4c74b4165880621c471b8165220637220b2c33b075e010c0b241378086135c43884ff1e8a2b5c1d7864518ae27a45718bbd026e2c043598fbc9e8b0cec1d78645023e263c8808c27239113fe27f8b011cff0ebc5bd44ff954e318454986450086315c27f8ae313d33f9404644ff89ae21c43228aa718c22a4c62b83b517de19dc33d8ac902023eec2f884ff1145135e57f88bd1cfd05967168164822f006c08b910082cb0cec6f28093108a0ac48908797101247247a24043a4362c044038ad713d22a4c26b83b50c86438402b804316164424571810d1da1010e4f48a9309ae0ed432190e100ae2c5445e8aff1572486c4038ad715924bb42488ce50ba219ec06e8ae302ca010c0fa8fba9ecf021404387da93d32c544f48ac924be2c3c90d8b01068a50141d7833b1c6e1c847168cc70b6a024c12c82b1070a44848e449e993d212447b38ab893d3201c56b859d162a17344f4925f917a2bfa4f4c5c3068a486c580867b15c6190c02189e92809486e90d8f7d15fd486e438938b254d046608c921a8dfb1bf46a24bd9a5361d1408c8618900f0ebc08f880710862f648884807875e18c47528b1109a2497c0f18807108251da92fcd3524bd201e3188b1109a23a940f1947716d60cf419f8806a4bf497c3088dba986f078c7af41498ed213240a48cc5222230da998cf15011949862e08635266e2e0e3b88b82a2e32c3c991863900aa188c3b593469ec31dac1d6933c9c7f0a4c1488c6f063a08e2587c63d13d30edc87045c1811a4cc41db89e926620edc046876b001a010c71f85c1161e310422288411b7917063b5809d04a245c43af87230b82134a71fd331011a003402193370fda31c4587c3b70ed600341298cb5023649845878da51c7d30de7b08c36a663023499893390b6e34763b583ad1a3a3f8c02a933da0164cf463c5339a66202343b5933900aa4d1e1d68253201631e4637933d85a608e299cd337011a18fc5c25337a1d64a9a998c08d21d64c9674692a6a647)) (q (ReplayFast.packedGroup 6 0x133c26892d2a11f133c07d50758f4a1eeca52503f8f4a1eec51f933115d502be35e80ae9f8b3f14953903f15020e7c1c892d5203e2a5a81fd2391f8a0e7c1c892d5207e409a826c8c11d0940fe953901f91822dd27e2cfc524720e74a484fc595020e745344fb59dce22aa7abc7651ead3c4e78981d900353c4ea0081d90039365630f84d10c25307e18e8c1e9aef153c24f4d1d98b21f5c877498d996e263266dce9b0709314624888370e6a089c11482211d66235c64b85430a7a175427580eb009530f63158b1097731f5c5d649f98d7210bc44a46e38806440a2efc731211d06ae66985cd168e4132011c5df268206ac011802d917a00b2011c5df154e06ac011862926461ebc55588bd18561b8a0b9d24b1a39008e0b98a9d15364b9c0118b508dc7177c0b98a8519b61b8a3a3c76b18a20cdc6c9833d066601547b045df8bbe2e140d545df8c8605cc54e80230356295c7468629150a322454f42358c6a2e120b9c173075a05cc0d5863521c105ce11a901714de05cc11a8a85004606ac55592711a9a2a9c55687630c6a35da0b9c17314ae06ac0db8aa7187a2a6c3b48639181905ce0d583af1d0a05cc6ca45dd83d6116211ac1ab0bba08d42ef8e60846b06ac1d489f10bc201542ee8e8d06660dac61482d7046a188c72c89f90ed648bc8968c78846b0ea4614833306d60b5c4f88bb9046a007c72c92dd093d17861d489f106662c3c74284d7207e015c16b88a300f222f498745dd8752178431e8e85020217c42ee85ec8bc306ac3a386230bc239640c48e610bdd39661d4833304b239622f0c1ab07523a3419985e106d630a416b8dab26811d1e0d583a918561d1c2ee85ed1cc30ccc7f188450e46024a2eec333031217741b58c2910f608c48cb474798ae0ea419990b70bce06243a38e59870a2e1c612c1df0251008e0d58023153a18d45c28c249b9b394c1c64d2b9c62024a19bc33f1991008e0d58023066e160e3b4863f18ad0cde0d580230b0618a433b8d2b22862aac33d8aa10b6e1b148a28613099e1d1419b8dcc9a5706ac01186291d1a2a9c0c385b915560cdc3cf867b154a2a843908dcc8b0706ac0118e8d0cee160c5dc83b30ed6407c32186ef117a015455590750cf62a8499b85bd0e4234ac6d0c3371089160e54d81ab00463a342c18d95917a4d022c1ca6f00462a7c2e192e7092206ac5ba8a571a963a345538a2713de17440cf8049187a32e476085830345352e07085d0804706ac0118763184b2a9c33b87af22862aaa011c1ab1b2a008c54f8629030e16e40848aab0cf62a843628c25228a06ac09281270e4a0964140875924763962011cd4b0c86295c6ca80330b86368455588bd10a60eb454283930045368652b8a85072616744d78a2713de19ec3418aa1001a2ab479d87bb180e46fa6a5cc0d155619ec3418aa1001a2ab46c98c0d15562a1401989af144e27bc52b83931a9621426cac1ab0c7e3034555867b154200345568b27153e1a0c5428033135e289c4f78d9314ae0e4c0168d4b91822a9c79d87b7180a46fa593c4c927c527d6460802e8d3303ec422465f86be33620d5c1ab116e352c9eb8ee7115245f445245998f721bc43dd913520122c9a0d5c5990c6a06ac54f8aad1a962a8c2cc88c1036e069455589af144e27bc6158e85222a214454290470ede1eec3dc87a5154a3cec6418f0d1b6a10b458d8b350d0227d455041ab9a9606dc0d28aab15462ab42cc89af144e27bc31181ab154223046158e85222a2a1482387bb1e761ee46418d63085e10b48ea41ab9a9606dc55592f70b32188c6a581ab0e4e14aca2286990f2a36843f292f1024e2dca0d5c5990b5e3d543118d4b243204945b986d70db64bc426a87e51cc2197c3b790b71b1a13b407c81aa9a97404455593a70b33352c0468599155a2a8c5508a9d1b2a2a6c0588a9f0c523c4c8088aab117a303442a8f71875a1dea6cac63f1b2a3c4e0db88c1155630ac33d942a9b2b18fc52b90111556372c45e84fd208e405c542887f01d63f126a5cd4b0c623df45559011177f23045df4d4b8b322ab4551808d153a2a8454f80b115360ebc7b88cdba0223df455545998b32336c31f909899b7336c1d48aab011a2a8454e867b1e25336e94b88fc8b331664553901115561e7c94b8aa4976b22dc4ca4599811a2a8454e81b7155619ec4768a9a8adb166404d856d281526d61108b3f203923f637a9334913f1dcc41646f5916626d2019c1a5006611a66ca889e834b2aac4b2800d143100ce0199297155900ce72e869122862aa40d29365110611a454290630a46507c54f8a9d0066339424084910aa2164454d4469868a369c47e41a59f6a3972019c54300662a7c33b81a5150a21f44598aad1cba16dc3628cdb20c5069643e88b3155a1bd40d240338cee21c44d78a27106620c40198f930e6a0b244d0886517d62ab2019c4810922172c2348a85072a00ca234ca9b0cee21f44598aad1a963972019c871106a00cc1aa886507d62ed4556403395560b644d78a27106a20c4550900d00662684114908f0e6900ce41a800d265a1a448068aad135e289c4f7883319a62d1c2e680c109160fac0198b2f03f222142de86f519b611a2806c833162f150c73842d9906a03b416c41a590ce20cc0d286270c561c1e54d8fcf14ad0696443932d1cba16dc66d92fd0d22) (ReplayFast.packedGroup 6 0x225409e853d28861d460cb907487cb025c26780fb013e049c1c68253247236ec059911110b604b444a86af07ca05fc3a843e590b6025c26780fb013e049c1c6825324720e1c1c78c0f03760c8e72189dd10ee150c5b8409f812e134471b8871084a0f9404f844308724b3c42e83230ece48e47e28753061206bc7214323812e21c426883e5013e110c967885d03b6078c0938425099e03ec096832304a6096491c911101661d4606d80dd024e185c0dd85f310e248fc849861f29224b546ec9213022a240487f8c0f112a25bc35f4323812e21c426883e5013e076c0f18127099e0ad43ac883f0e4a0c8a1f2c097084a0ad471b887101320b6c12d8441086e0bd4967885d07ca1d443a9ce370ece21c47e289dd1c86303c43b8543174241d23a8c4d10eb23a0c6b68827107e1bfc30b43e590e21104967885d084a4d7204bce37056a333488883e5012e1496666812507021c8c3b04097812e187430c86cd248e0bd400a43e5856a333488885250c3a0f9436686d1013d149671b82b50cc248e409688711f8a33348888c3d292201240868127024a04f439187611e9208f4771809f04e24d0c84a84511bb2149488191928cc31d9c96343e584b646e47a442b58cc20ad48e384cf01f60f92330ce3718e20ad48e386d110e2049c5e5861d232616bc8888dd91b7619ec21c8e4287cb21c471b87e9259e31c415a91c7024e1efc3aa838d084a387215ace37056a3a348138c71025a230411a8fed09ba015c1f2811b0c860ebc0f98162856b21c471b87e9259e17cc638885d0fda1fac3df812d09ba1e944498cc1112210948c986af056a4e7a266c0491d310f966ec9239227a5242166c8711c6e21043928723059a20a4638874f0ea201041c48b6507190b36391872510e238dc09684dd103e0b348e384d30ebe094c12d92391f8a027c0dd80411a1210e41f242cd8e461c94420883f1c6e21c409282cd0ea60e346b686d103b60c8e98a861716b6037430f919321fe3762166c75f04b6319a147c87125aa0a3c71b87eb013a4b3c42e8db5064625243308757247209642668d0901f60b3226ccdf123250c8e43892d5051e0c1c04e88410e4a1c8c26c8323247113663918725108220fc71b87eb10e2094c3af857709b20434a008ed116b6464a26cc253186a0e34813842521d10a3e71b87eb10e23f141d0839523362524a4890270e46515461a412d9c6e48543b2828f18ba471c096809d0fd63d5c4ea84c70b1a333471288291172217443892cf10823f1491c8db506473424166c31f05aa0b34a0383e7084a06148a69192825b485409688711c6e130c3b2872313ca31748e383232922165c3208d890a063d6c2408d851bb2339433b867b289a464a191c8711c6e130c3b28e250fd24b3c62e91c710ba1fb43df872313ca0a3c0958cc100a6464c44886af09be36141918d88825b38dc90a8765025a384463884d9002938466c48e370eca331421c82aa9b1306ec62e91c710e20a3c7e292391c6e342496787e923fd3426721854310ee11a443892f91ea210ac35d89dd16e3114c184907496cb109421c844306f211a49678d230ebd141e6388c330ebd0f9607d838d04b6027c18f817f059a0b541f2412d81f648542838871051e48e471b8765025a165c5b892d516ca0e9c8138d091b760e3412d8755013e20a418f82cd05aa36240bf83e49b13100c3d28ebf1549342671b86410b2e1d946b684391a1135b66389151002934262349027080607cc0f18d090e092d9671b80fb0c82165c2838765070e0e2412c875318662d9461b81f308722174382815f0cee03d4a144b7191823b3a096d21501f604b43578e370b2e129c2838c5d238e21c43b28d6d104a22e4967885d112a17f421285a5071a464c12d86cb013d04b671b8597051e014ca4884a701f6141c62e91c710e23f143b28b711ada209441488b9060e4b3c0968dd90c6636242128dbb070e0e341dc825b012636cc18f4d89a29a11648c981e70d1a1c12096c59d0c023da49a781110d764cf483a842d08b2114c09694709adb141c4388e370f7e1fa43aa92cf10ba32341c64b718b2e18fc460823516e1141e62e91c70a0e129c26384c31ad92dc681b8b710e0535b608686010c061abc71b85970eca21c42ce85a51bb2464c319868d0e0a074c140938f1fa5141e62e828f1c6e1d946628507023601040298e250fd221c4967810d238e38dc3b2875b09be376420f848119ca3b4433b93fb2325141e71b8765198a0a3c6388e450ebe389412d9455013e014c2c6850710520c7c03b875b1ad9317671b87650992331462e812721c1317671b87650992331488886270c310a3e71b8253067e317414791c7024e3844264838d107e025a147ce37051e1fa442e8871259e1efc62e81bb0a8a0e9481383ab2922320c2a188931122109421686bb26b241d40868cae851f21c471b8c5d0a8a0e9481383ad25aa0cfc129876512921c3c392872300820e34297843910ba0a3c97c4c5d84a646cc3b28c5c8a8b094c8d9833f0eca36f48fb81df002a31c417a949f20be213215ac33b030640a415a8bc5255e36eca268d890236074c2a286470e09450e3d28a07147e2bac552843111e543be33d920ca1c331c485e81249d07133c26881270502049208ecb130c31046658986190c26047408c8e82962720fc5899110a133))) (q (q (ReplayFast.packedGroup 6 0x1abc253866d056e140a079c0f307422174a4840f384be1d4442d932b012e361c3dc8e37101a520c68e898d085e03cc83a949100be016420381ed244d26363a8885b26562f343dc8e37101a102c4ee8d03166a41d4497912f056903ce1d5825f01e6409c2b39215104e38da079c85b012e361c3a88d1d29064cac5e687b91c6e20342018c8325124654217907511d2017c079485d8ace485471b838f072a409c413c051130a165c3208e0d0a1a11b407a945502c1207e36691488c971b4473a45678ace192c42e8871259e207c21788950d72464c41391292921209e3258871259e129496a881f085e1eec3a88e1310ba0e844ee89e4903f1d44438864b10ba4b3c99580971b0e2ee4a4185670be61ee483a8059080e123443c8dd90d0216bc8c988f30d8a187c7528b7118ba52422b3c64b10ba21c49678567012e1d446c38bcd0f72471c2588fb1107a3c34725871d12e6247c6da855b1be22c6c05f8937194e1464242846a8c97159c04b8871094a4b543a88d870f7238dc0068d57232622e432591c7096220f47258bb3172e25cc2ad8c87104e1efc05f86b5115641d48588425080e07b41d084548c9738dc00bc8b9233e005c7b2815c8acf21c43258567103e4b3c00691930b3e187c6ec49738e820bb439e481f812e361c3a8864b0b3620cc5e687b917724cac4b988790596101c83a807b085e207c44a89e50d5e48fca48497390e2129496a8751012e361c3258bb91922464c43b88332656520c2f9912929220e8462e928911e619462178ba08c9720cc04b8871094a4b543a88d87179a38dc40691c7096216942d385a923260034725948317661d0496782ed177236d43dd8dad26621c7c29c840711b621e402583a11319159e58488770be620cc43884a525aa159c6ec859f2326003489486c5259e52441d08bcb18c5159e58488770cee17cc41d859b106621c43dc8e3716e232f497b8c63259e00348c986810c96194432983c90d9e22e421284270852184c381897320ea129c2bf87bf0acd318e97b80972512361c3a89483179a2ee47588c6308562e848a14cbd89ba025c4388b090cee1d446c391a5259e2ee464891930d8a51ea648c8330f721a04325847d112a10bc83a4c5d90ee025c9448d870ea2520c5e68e37101a2ee444887d1112a1eec21789e5131a07b40cf8c6c979721c404b8b090b3620cc3a88d870c26185c253810d0e7a1efc5a692cf123e1eec4f281ed033e04e2584c59b1066025c43887511b0e1ee458491930b3e376443c83eb0596101c1f9840325ee409c19d8b8129222f2c3578613094e1d0439e87bf05da15945a690750d724b3a5e5c8710ea2469496792a313c92e061d3903c96e321c425292d509ba025c1d083952922409c7528bcb1e512c2643c8871001a4b3c16584070806409c65e94910f4a27963a8809710e2129496a8d8707422ee4a418bcd0f7238dc4068a3f166a4cc4995892f085e07ac44a8fab08b112964f291c709ba025c5c08b71161204242528ea517973fec58844a597022dc44f291c709ba042458480971c6e23045df8ccf094a3f2c42a837786ee21125dfc0750b2a153c8104b8193ca18a48e34b099c6e2efc5b8902710e22c248c989e5238e201426e8097020a35cc6ec4b719c6e2d964608c2a961327948e380971c6e2c240464b398c460ebc1d4810496133c545e049e593ca409c3a884b1012e361c3dc8e3710e223045ba91151856524491c8fc50c6a01246ec808d23263c0458486b10d6a41d412087409613341c3a849e593ca3d3471b49e58ea221c491c8fc513ca00ec11f8b09167252425adcee70db12ce62018bcd0f4a089c51f8598961317cc71b904d012e21c46ec808d1b8e46a45a849e5812e1d442588d870e81275607b81608dc31b847f048278d5e1d44438800d0d9e464c68a91c6903f1eb49518e132032247a3f6c0971b0e1d44a418bcd207d1d568c590788ea71a046fc4751812e4c4a191c8b91b363b9c45242b5862a11620a7d0bf1df904b664886be813f167c248905c812f025c8e38871013e4b3c42e812d0f720a3c91c8fc51b6a053c81382b500fa0c24216845913ba387434e82ed0faa09c44e3804916710ad61918db50f720ad483a84d9880e21e2191c871095a0c8c26c42b59b6a21c42a182b523260c8c83a848d0336067c6ec941118da5242191c4ad0c8a2f5c2748dd900925044a48414f9b6a320c7e08543029e10b415a83230c8a43945c0883b20e235fc58443239906150c83a82271bfd0ad62a185a50d02301c83a414f9906150c43889dd029e303c70e87d520e90a3e04f8097238e0ad409684dd1c6e1d9c4a4866110821c8c6d884d3051e3a341d68548813f025c8e382b51c6e21c40068d572326027c2128443088210ec00a8553064619842bb90e68647169443892391f8a0c8c35a85ff1c8606fc1f2c87708a9027e71b88b917c9025e15a8871012e133c07d809f07ca4b3c4568f1f1c8d0f9604b84cf013e1d440938dbb07ca21c421582ab25f11d461f2885b013e025c26780fb09a2129c0968e3710e2394c00a838d070a0b6c0868e83023e0e3c3b1876729224b5491c8049242613a409e8f250a7a2f5c3a843e590b6027c04b84cf01f61344253812d1c6e21c41f28e53002a0e341c282db021a3a0c08f838f0ec61d9ca4892d52472012490984e9181e) (ReplayFast.packedGroup 6 0x1d14730877a8e8b0ccc9dd8edd049e092c9a143b7876a3d7434f854b076e1b343688611291d0ede31485af1dda2dcc635907a876b201c1db8b79076a1dec252cc3126a911fe41f8bd8876f3df40a38d93094a1dac08483b715e2055c2538c3c876f364c252876b076e18a484281090c96047c61e923f08fe01ac366827d0e8a0e2c5b58ea08cbf318482744a59b26201c3bd447f97a6185a179c68111c10ade3e5914e828f051c15b82f3116e11fc3f487ff0ffa22d4773801501364b8223fc2b705e622dc7a584a511520c0c32f87ef103211fc00a465f916e0bcc0a382b7176a4c6c04d8940894b051c15b8ee70fe222dc17988551ee23d2a0a3c2b70cbe3b9c3fd87f1028e129486f4147801a051c3a48dc7116e0adc32f8ee70ff61fc45cc92a68e930adc32f8ee70ff61ffc40288a700460c9c6c3883c8cbf0adc45d82f3116e00bc74087490cbe0bcc45b8f0f24b62c547de48a79b461d2645b802f0cbe4a9a360c30326e9051e15b82f3116e1b3c42a87490d82026c2c581b5126a051c94746c18e921b3c45b86c1230e4b8c45446c18e92425c3b488b705e60adc36088a7002a0c0c3fd8ecc914f496c0ef8cd88e9322dc17982b7212e1b0436788a70ffe1ff43a493910029229e45b82f3056e425c36088550d9e1dec1d98109179e400c83046c18d9e1fc43f78819002a1c2c0ea8dfa856f0bcc45b8c2b0d8222dc6a782f3001a197c42e8f4b10aa2c541d688a7088222ac35786cf1eea0eb49d591930b4a24a464082b715e124a664392de914f3b9c7da8443002a4a3c2c7858b0ef5229645290531dcd1b0645b86c110bb49ac8f1905300291b069c582f3170a4a9a252c8b705e630aa067c84513fa3944067921721b90bce25282f3116e198e22084431dce30e400a44a58c521b0431f8ab1116e197c33184a515b5198e31486350cc6008c3608ac10c86297437d8a8b025e0fb47ee46c185e618d431f8643116e197c2208ee70d8206dc45287bf0df621f442e8677114e361c5d99300914f29646448a8690bb2b1455792eb17651b0617984410886005477388b70cbe18a431f910503a64c5a331c43b05e718a432188b719b21b0417988a707aa22a492d8ee70da60bf419d866323391b0666c81d30d810f0e33d83c28d831b044068cd90c5218fc45a9317116e217245ac8b7105d1b0645b86c1116a20bc57648b58c7e2ae431a8ac9116a22dc88d88a88ea31bec54946c199b206dc36081d315f11b063608929036e2bc466c8750925322dc5f246c1836e008c44386290c6a3ba431f8643001a1c6436083a9208224a24c5ca5f01d62b0a494c9eb1356288c5468a9715122954543867b07ea0cb43d683c28d831cdc38c86350c8618fc66c86c104be06dc49481d3296d1b060db8023116a190c44386290c6a3ba400686c1277a41045368929949202441998bf08d830ea41d68a6d150229dc53986c114a522d666c86290c7e2ac425288b487ab22dc1ea926e916b18a445b8adb10bb4914454482fa3ae49ba179c8b71ce60bcc773482da80a221c9c6480b8ed631023f6c7210676331c03881891ab20ac481c91c9002a4a646dd47558e4604922b3ce8d075a094c71f41f19cd622a20e9c8711c6e159c90a81d325aa07c49f0949083e338dc43881d325aa07c46ec88c1056f21c40e992d51c6e159c90a8639183507c60958567242a38dc43881d325aa1dbc04b81f1056e18b44608597188a216441788252192498c40542b790e2074c96a8e37118221c40e992d5012e04ac2b392151c6e09e63b785970c7e20bc42c90c9255907c643881d325aa025c2e1808d232619ec4028c8310e2074c96a8e37116a159c90a876f1bb6409a0e9c751012e361c5e687b91c6e203443880f3259e00346ab9193056e074c91c8fc5290609e40f88dd90cf6167c8818bef0b9a173c41e82cb192e24144c090cd08c224a40ff8f990f4a0d742af87dc83e307c443882b701e64b3c00691930ace48543a887b91c6e165c45c86330eaa19dc38190451dce471c16d8b91050a41d23aac567242a07c4319887101e64b3c71b88b90b2e04ac15b800d23261d443dc8e431316471c5c8828520ea0b6c5ad42858b4a1ad408885fe83e30adc13c80971b0e1d44438948301e64b3c00691930ace48545e6949121de376431d81f084f31ee403d807d00fe41d20f8c87103a63f1407992cf001a355c2b392151c6e165c45c81f1204e100c64186770e061c3477381e70fe248dc22d41f190e203cc9678e371172159c90a859703e219dc3818ee70fe2363c45341f190e203cc967800d1aae21e48548e4283a738dc2b392150ee621c407992cf001a464c6ab80971b0e165c45c882d183e209477387ef0eaa00546ec867b0b3e320c81381d30c4e471c2e791b701ba0c9443c8e4307d610fc1f08e1f06dd074e43880f3259e38dc2b392150ee622e42cb882d1dce20943f78015183e308438581f103e607540e98079177e143413c828507150ade43880f3259e00346ab840721ee464a079c8470ea2025c6c3887110b603cc50a8d1d232627e48b487ec81e7159c90a8e370b2e216c3a880971b0e21c40798fc5056e34743f6842f225e387422c87bf16610ade04b80f310e23f142b392151c6e165c42d87511b0e101c24688791bb219dc340819b0c66464c2d8845b060e20a43df88910e7a)) (q (ReplayFast.packedGroup 6 0x3fe2493cf391f6d010e6a985c30cf628dc4938a47011a266c0758a1b0086397c50f4043850e1ebc021499b8b8602341fc832706b2089c50f92610e8f1c843a349278cf628dc1fc83271be6286c493859d225228ca493c32707f219ec430883d124e03943978358924f2184193883d00fa01ec02c899b1212249c0b8820724f9266e4308327107a276c4cd8715203a2332232cd151905118e23184649b0744447724d79866629448928e9c9adf129c89d436d84660ccc1b68d6d9c5a024a6a8c071002934fe7a0836f01ba175268ac6770be1342638b908c97c3234c470890b119a11848664bd9844e0e643d988e111b6455a401c11f071a36ec12d8803002923769e59425070d200e31591110c9506660cc819d027d160e3908629117a2154422869906ea133c4dc44d994ee2a347138aa0841f007c3948c1a83730b5c0d9807882af160c65e839702ae06e444887af131906e61cb8cbd0042083c3df81b90752292489f8a2d2399083e448839682af37241cb808d197a055c50589cb148629f45718aff15da1eec35c86b70cf61ee4a4588e909b2325a0abc6af072e02345ec87af0c7e200c57883a91f92055c0118f4514922374516820f01224724688912117f5055e1d483bb02ae344425386130c36047c09388dd17c202425eccbd9239533663598b20997b46140338964992b19ec5f74c9195c219ec5634c819aa229d263cce071581318e2de884498bb10e400a459986862112166c2cd0f2d121e2d985eb0bce03fc400439798ba2c044608c630c6a30ac2438abf1506317458088c115320e5c58a8a6a872f2c0411381b7160e293c4eb8a17072e100c1a983290b3131ae08284811755318e6318c5d160223042438b151d89318e62e8b0116ca2b3c62e8b01036e2c1c24386291dd2318c0468ae90cf6073c2e64c63890e190c62e8b011d1a3b125f8ccc7067638b40c482b1183644845f84c5d95061ebc5838da30df6008c72f8a98819f0ea41998e59019d31164628af2890f121c4608b01183f22f49284487890e1dbc5808c1f15321bec9284c21866a1ca4885809306dd307e243876f25fe368c9814c1b8f2e1e6c2ba852c97e338645e9492993ea121c3b4802326be18fca16892897b31acc9644bd387c210e45e7c43700292ed604e80990dc92ca6088810f1639233e297922e915f233c57342e58f7e0b945948bb5254e35e491e88af0882078c429801506f215dc3af480ba016202c12983ad18f221041c282d322592f36049836a97972104392872301263e0a5dac1b924912ca60dc8bb5028e2ca212bc83f22221d5c3ac84d104ad2ed60dc8147160106e617281b91c6e2bfc5da88bd1bb52ed60dc8e3715fe0b9445e8853075a422ca024ba58e461c940494ba1885e07ac92b41b98f8606e43d78af8826f0ebc09b4b57894e37c20dcc8bd0f860b944298b5704be06e25abc3a92116500a172cb5705ca4e9c9534b99824a18625abd2a721d62d5c40293890ed2167c2d28d831732033456a4b9996ae4a9c87588050b3e360c2d293890ed21f0c0668ad6900b2b8c3e18ae085cb2d5c6c18805110e0b94781883927121da4715849116f30ea45b8cc950e692dae1ce8e9e900b2d5c6c1888727121da495390eb100a0b947818b6b16e22bd450389c7147e2b8455b8a63092220f43d985d10e2a1c5c07088cd0b9a03a433c88e096e320148654b6ba54e22f45ba42e5868a2d5c9c487690ed60b9401092aa85cb0d145ab93890ed21dac95387c314f60e447be82e496b7463c55c4b57828e4922598c111215d2ca69998af2961318d478a885693cb3984a1b4935867634fc49a498da6fe2bc24a0c0ff0be113b627685f0926b16c46638f55174a06148788673201e00548bd8d6e92532bb46e58a7906263df445e84fd208e21fc84583eb27fa114a45dc72123e522de3f08796916b122c39a48ab91563ad433786730ae60052455c18316ad229e42185e690971db463c481993f223a48678ff68e933d0c7d4454d81e2001c7c343b78d621ad438f43778eda310218bc86523b10b366ef9091105108e6909915d241d07c677381f0819b16bc1da8629076e153406686eb0d3e1a8c5b991eb1fe63f542f640cd876e153445e85af076a42dc7db823908da127c03a8a4d271e3f2c849922d019a41bc95340cda16e08e42368fb7076a0edc24f8075149a4e3c7e585af212648b42a688bd028e03342a58f9525fe2dcc2d790930d9a22f47298389071a212c21b8b6b05f630dc98f8799059908e61da83b71f6e42dc7ca854d117a16bc31490610c321fa436686d100ea01cc00a849f199e007c11c831706ee215a18bc05510960c5c127828b13da0bdc5944317862e1dea2a6c5af0a9a418436886cd002a18a47558855076e0ed41d6877b0e921a7c35186a10fd217b46678317862e3d223f4c193149a419a3a4c3b50c5242dc7db915f0e1a4a542b5454d8c52215475583b70b5e0ed43a283ad0c961dec8af84d1099e1d342a6801501f618441c684370e92499485b47498d423d623a2c5af0c523f5a32fc0230cbe4bfa1dbc629185618a42d78eed076a01541db90610c321b3436886eb24da00547db83a90666315c3a2877b04b64f2c93386c10ec11d16127921f05ea0a2c119822f00f2126c09243b78c52315c31485af076a015442583b724da17b42f3918b0c96) (ReplayFast.packedGroup 6 0x28c6522822f031128be1358a1f066624a44ca826b143e0ccc494849701ba12945198a2f0b3a01fc03e807b00ba016402d85d10902334c33b8a310ee61db45218d810f5e3f1c3e3879f14962c9e5279297147d28c61358a1f0c820144413850d148616443d790631495125e517826b143e12945198995092e35aa4caca2f145612447fc4497846608bc32080511b9e058403c810d28aa164424b8d6f0a0924a60808a4504664812465c0fb0932229a135c26b148e0e7c7e08a230b8e028c1998edf043602941b4836f074e037409f8a1a881704347c7426b9a2a01ec03e805b00fe016402e826b1b02102c52581b714861f1c7e344479b4624a2205c92704d62654511840b073a286c8268a2f011a28dc881839d14360e3c135825f07d6111c1f988cb144e28c421d8a4f229a28cc6bc820b14a1102e4ca8a2304d6097c944840b07d60fcc2128a2714630cd446580910416097404e82f917a526561c8854d88064a22135c07f00fa01ec02e805900b609aca5289950a9a291a4cad47f066626524edc4990bcd26564ed8a47132a086c1cf8ede932b265451189db28fa291a4edc05b00fe017403e805900f609aca52854d8a9a292c0db89da932b2654523826b14623a345214a3180b601fc02e807d00b201ec3cf94a493b71e7c5214995873e265406e80a3014a04fc50d85c701591536135854c932b0e7c81d92888a9b016c03f805d00fa016403d87a5294909ae4ed8a4b124e26544ed826b14963a34493426b93b6292c4938a230a9a270411e8227014e028c1c8826a93b715344ed8a4714620e3c0e24a3193b6291c37d825f1675276e4ed8a430a9a1c8405380a3073e3f1c518827093b706dc4caca47073e153405380a304e208f44e0454d84be15344ca89db148e22f437d8b15208d276e1cf854c932b292c2a68995073e291a4cac763124d214e1688da88a9b097c59d8edf04360ccc2e3854d06dd1bde093923a8b8f0fac944454d81ba028c05287331ff204fc3b28a1b148604043d78a2f149633442ea43fb8e421d8491d838887f337c456b4397960e4ca462442f39f3208fc623856309710b9e3909088844b1c9c29594ad044909fe13f86810cfe239213fc879080e1ee4472419580f2462c60a40df81be0e5c6398b070c7e06547c540df872e0eb41cb80df0ed60714928827f1601071645e885281bf071456e8629032a2c0460f80de838b07140e78acf072e0b9c46082871b3e29ac5f98a9885cf2afc0e28acf011a1bdc5808c1f0f5e2c1c37d899515323f3c53541c5838a22f44ed8b06838b18d406fc0df10a906565c1839681bf0eb41cb40438c4e2c9a002c2e70cce010c582834501be4fc400240df85ce010c3338b0510c20fe41a2887927e23cf2021c86107f221e406f83270856436462a81fd032a1cbc41e86530085031631b862b218d010e06f82c910c20fe443c8543008600a4472892b11a6242c19387a5276603140b88085038a364a002c861064e010c06f802907f221e42a1872f107a0b24472892b06aa171c79082f30ca600143d293b285e7037c164886107f221e42a1802900862dfc179415b82b6057c3208056840f049406d40df864e0fe41ac886110f2067c0138d7d01be171c05d8207072603c2103c86107f221e42a1804311f61eec46940df864e0fe41ac886110f2067c2a180271afa199c021883d040e0e6c06f8a0f20ed081e19381d30f020fe41ac886107f221e40cf8543004e010c19387bb203a234c472890b11f624ac2a693b30cf6218423783f910f20c9c2e380e5107a05c40e290d918aa0fec1034b7f90c20fe443c83271a5e42e2173c04310c20fe4193800d1a6a21e42a18d53072a2e745bf83551e7a0b2446988e5121624ac61b8d8d0f420b9c05b8db11b1205c26d8c0850852364e15e90d89b1b2b8c8818ac8986f0c9c69a8d53072a2e7443083f910f23cf4021854316fe0b2447085c31e4236345058c369b1b21841fc88791aa60e5479e8043064e2e742a18b7f0592239449587a11b1a0b9e43083f9064e0f2493e82e7057936364308d53072a2dfc16483f910f23cf41938b9d0a86010c2e18f211b13194c85c4d539a6a199c9904d3583a6229645c87e311492c7650789cf163934be32985ad03fa49f261bc86107f20c9c1ca8ca120664742333c1470ccd276e1cb87af1aa62c024cdc5730f31199e0a18f8b1e9a0e5a22bc667186d0fee042817082872184193842b1a9a436462a829708ae074c6978d3502862b14046871113362b0a0a1c3271a9a10ac86c829708ae074c6978e5f18aa06542a183fb0086050c3248d89134e3c820a1cd4d0856436414b845703a634d462a8d8910c20c9c1a283bb0286276c79f4d8988ae354e3b892409a5f0fe419385c31fba440c697808d1a6b1c8445b4d2f87f221c40a182871fc9115e19383f908ae1ebc28dcac91fba34d222bcd4d0a8610ac62a8195064e0fec02183f910c2436422b802711c223e464b80b701ba19dc2e18d8d01e20e4c5bf81fd0e5e1ebc505851b15ad115e1aa83930f5e34d2021c043148e115c68ac147149d115e05380a507f210ac22b404387f20c9c02180dd1a5d276e388899b8ca620f2021c3950085249e3d78a428087266c51b8043145e21841938b7f0e5e20f42d289271465266e0218a2f10c20fe42d888790cee17ac86184810c66)))) (q (q (q (ReplayFast.packedGroup 6 0x7c42f34271a3163eda0f8cbbf093d06965c38091162a30920a0d2e3070904ee3b687211619020e70b8e0e810307c40d2403d92ae12ea01dcae30cf62b2201ccadb19a62b3201bc6cd0da20052016c081006e00b450785f90b363ec201bc037142e00344ff803913f616947d84039806e285c3f78a0301021b3c5e88d9524ba049c9688014806f02040168a0f006e00e401e808313ce0e7c09d89fb0bf2187c01d89e3028227cc90980dd1a4e139a0a0c0810c3e192c3f78a0309920f7c5cd881f00861abc00a89ff04b6219444887bf0ec2356c3aa403b8076279a09dc02d141e020c4f3839f010200dc01c803d0076278c7d8859b0b4a04ec4ff80dd0d1a3f4c2f786330902139c4f9403b810200ec01b8f4704de27ac10d84d681071fbc501808104e2020c4fd8bd513c60fec4f59367186a48bc4ff84250a4a21946914083810627cc04087ef140600dc01e84e71be212044ff868d092e278c1d581410c6e229c8fb4497807a020c4f9802d141e37c44ff80810d1a00e4300859b006e139c24083a11efe04ea138c02d141e02043f78a0304e230d44f5839507f6278c1d591f710860c9419d80fb13de133c23683ed000a3d444fd929114261acc34b89fe87f700b4507808313e60e5444380810fde280c01b8039007a139c274813b027a12042bf80dd03ce0fec4fd86031be21abc4ff868d218a1c2450988c3051f32fc14743fb8102187c6a385f114260b0633b8d4c84e300b4507808313e6221c3f78a03010200dc01c803d0282278c1d084e709d204ec240857f01ba09c426784d1024e18443048d47024a4a3c00a87251aca230a138c081007a27ec7d88df10b3643444ff4141810200dc01c803d023e27ec27384e90c0637c4240857f0d5e27fc31b868d0e0a05042f840838fde280c129876d067e020c13884c709860b041fd89e307562374a2a84518e4a3a6a1fdc9fb005a283c0408037007200f41d086331be204ec7ec89fe8583020c4fd87ef14060cfc0408037007200f49ac91f7084a0e3c1d589e3229a27fc319868d0c0604ec09e86af01ba079c276870484e31fbc501876d04a61d74662875f0e421c8c3df8a0710c609c4646935884e31fbc501804118e21e7c50540838fde280c3b6825301022e6c26482c1172902060168a0f0fde280c4fb84970102279c13889e3074246c404189eb04a60e941998c35245e049c40589f30992249c90483fb0d9a31c477742c1998a1d52138c08113ce27dc3f78a03236218bc40589f2825b31c4905408193ee46c40168a0f073e02047a389ea810700dc01c8fe68103125c50b808113de219c01b803b0fde280c4fb803d19ee10ac5058893112a1efc357814f1dfe27ca040c059006e00ec137821b04e20b042f98497142e27dc04180810072264c284898f13c604ec09e80e901ba443c509885b089e114444a88792206150c09645098fde280c01d8037084a10dc21c801519ee13445058c71199a1494888861d0d5e1b5c44a886513fd125e24b89fb0a1227cc3f78a030d9e2c7c60b91ab2222049c915450993ee142400688ed13fd249e264876d16262c7a317c76d099218bc08c4509801a27fc33b867b17d6284a24bc5f3236227da016c50913e61fbc50189f5005a125a284c147142e249c28489fb006e00f450a86b313fe4c2c24084e6942b14244fd8039007a180a4cac7a50fb5249e4fb880b806e00f477f45098fde280c01b803d0a123b544f9880b1dfe27da405c7ef1406142476a8623185a03323f7c7112905171e366923e8a9b0eac61845099182282c3d788bd1425125e7b68a1288171e5c15891f8864722f495e432186661f0a17bc0c92201098e51284450606098a135c33304a648bc1d28c351d36499c1b541f1943221b4573417585620aa40bf81750a4201e20bcc09b17a5028e57181b715c901fe5cf8ada80fb1e546ce917680f71a0c738405d80b200947c2804e80b701640128037166d016602c8a4b124e028c523826b1e9a287a02cc0a3148e016451b82f7117a327202cc0a3148e34540518a47036e290c0f88a3300f601f402d807f00b201740bc91ef1b010bde0518a4702f2023451b81f1036e290c519807b00fa016c03f805900ba36040a391ef149d07c60518a4704d6287c1d681f10146291c45e88c1124e292a0f8c0a31c42291a0bcc26b143e028c523876b075a4c8c1298d010c8618fc460805519be0c8417b880a803320fc00c40a991720c8c6cd87ef03e1029e0bc8078814b19ec67240a38a12029c052849714464a2422c83ed084a289c19d80a904d6287c05180a5070a0e341d5840a815315340548a428a9b125c511850925120fb4513854d2386292a054c07b00fa016c03f805900ba09ac50f82531b0208f424b8a230a12153452580a916662c9a24bc26b143e0e9424b85c6925313145c48613045e44422e3ca1b066609ac50f83a50a12028c052813f01ba0dac28485c68f8728c4494452f84a648bc61a87670a5e294487a8c6f0e465152054c0a91f8d142628483a1143514261c78497072a288a054c7bf04d6287c05180a90f861f1c51f8a3b04a61c843b08c41094e1db42748a2a892f09ac50f84a514660ccc423807f00fa01ec02e805900b628bc5188497132a190428487730eda290c6c08a150f5e28dc525879f23de2c9a284c051130a03d423884770a11) (ReplayFast.packedGroup 6 0x13fc35786bf11e625d44b78309265610b4489895515be1a74449845900ca1efc0f7814f156614f47b144ff90e246142468ae9137e11f446884ff00c62c4a27fc871230a26fc61844979b6a12342ce8c0719062c3421684fe883b1dcc413440b9a9e46121b2d0a7165d0bc64f2877a838b1ca420541a7828e028e0d380df038a29dc42389bf06ca028c57392a105e22a341c88a0e85e30d9457182f107f62b0a178c36515c63a3456f89f515660bc419983a928ad0d9617887af174e2b9a178c3eb05e2069c06f92a1038a29dc42380a31efa0c4c52f839d08a50bc60d381c5083a0ccc1d482f1200a0b5c4fe808f16422304615862903490bc657381c51442083e1d488c11d1a0fec5ba8a48834f07146d18ae70ed60bc43d78ae31182069c21c84370fca00542c793b5092d069e6d18ae7034e07143d78ae311820cec1788e190ed60d942cc884900f20aa481480a1041e3c4c3f3911c9093368c57380df0ed6071453b81a7151a1ebc57188c105e20d942cc8adf0f721eec4fa8ab3044e26fc0c78d4d293623a21b2c33b05aa501c21181a921e10bc61b288c1038a29dc0d38a8d0ed6368c573839108060bc42128439086e1f9400a858f226e20aa178c33b1182374c1f083e305520abc178859904ba0e340ec87e517ee00522ccc7631a510d966d18b20834f0ea46d18ae7034e18d41b241a7838a1dac19a8da315ce069c4fe8e31078218a41b2cc7310a9069e0e2876b034e103c6d183651092437472885990e422922424cae718e62dd20d3c33506d60da4516912702f2041c0d3801b003a03d23b5cda323250ece724921c84f31f34469427591a22cba0e2c2750ed609e41d681c484eb211c13c80a315be09d40a38c0d0c7e18a406f83b31565159e3d98a4684eb09d413c88bd267d09d64248274876732b4568427995ce288413c8adf0ed60a1c1d986290c7e01542b343b384f24c8c56f427995ce1ebc5718771118209e4568862927b109e657387af15c6230414387370be60ecc13c8ab287670ecc5618ae70f5e2b8c1438a5f11821dc466a907f151909d613a8677222a2b8c3d78b7790fa2b9a13ac27515860ece1d98635267d0ece4608ae3117a4b2213ac27514be190c1d988bd21090ece13a8a5f050e2c8213acb77151a0ecc6c78ae7117a071413a88549b1f2ddc54687af15c623046cf4c73918228825bbc0eb18e62ddc5594c739b1e31cc5734d8f81d6173c4198c829b1b18bc4e24d898f6e285a61cc8a9187205726bec7a115cd1e4e3c9871e99872cec30447eb9dfa0f7c5cd87650fd64b3237ec6fd198535be8178a689adb38c46b643fb8c6a2d9219ec33d07f5358619a82b12439339e67385169abf50742f84d5b8b5e3de26a9c22f26d934be1998b809a4f0ec49404d23812617aa68ac7211a0127964f28e590311344e51d88d29a031fd43ce4a31908628c2673c93711a5337e0c485af04b2006266cc08b12620c521bec0fb06fa036a0aec44102b9334655e8bb315b5308e6118c7120b20052665d2db1531329e31d85f0993b1ca43cd4c978c3e2b6a04ac2e5012931fe86a8eb498ab02ac5794095812a2bda628c91707110f6e15883da8f5b16f40c286728f571eb43d58608986f28a430b4c318f7612343044c2d919a1c7a612c5210f29307e56f8c8715652f863888ac497b323543044bd58f7218225ddd185172a34625cfc8d10c112e765458a8d1a0a2a1a5caccd9239509fe578898d2786312202cc05904fd2c7602c8b1c805b00b402c8be0972701645ec4b8d805a016462843b7805a01641db4b7f805a01648774b29805a01645944b4f805a016486b4819805a016440c41ab80b200b40d542b7805a016415b44ff80b200b427f4b3b80b200b49ab4b3780b200b49984b35805a016499c4b3380b2456a1a4c02d00b20d22463c02d00b2231a597c059169d1b7e02c86de964f01640168d5e964b00b402c8d12895f00b402c84ae963701640168eea962700b402c8f2a878700b402c83c292f3016401689788f0f01640168786961b01640169194949f016401692ee949700b402c8b8c948f00b402c904a8dbb016401686dc948b00b402c8bba948700b402c8b92947f016491a4a3b805a45ba060c059005a030251bc059218128ce02c90b0945f00b45924a2b80b2486a513c0591d59288e016805919cd120e0168482934301644d04a1f805a0164a364a1b805a4192479c059005a23ca50bc02d00b246fa29cc059005a14e250ac059005a332a509c059005a31fa0b6c02d00b205b2507c059005a3cea505c02d2085281e0168059219d237e02c802d11bd280e0168059206924f602c893c93ff00b402c8e688b5b00b42d649fb80b200b482b49f7805a41aa0d1c02d00b2068a4e2c02d138927ce02c8d6093df01646f349eb80b240624f3c02d1de5278e0168eb2932700b477a48ed80b200b474448e980b23c82472c059005a3a2a471c02d194d238601680591d29233601688cc91ab00b459748d3805a016458d471f805a016438f48d180b200b447448a7805a016446a480b805a0164471408b805a016404547ef80b2234a3aac05911c9019602c80648e130164470462f80b22cd2304c059192d180e02c8dac8a1315ec37244ed805a2342274c7a509cf2b3427c91310e69125e4158d8f063d0606320818087f70e24612838483e3)) (q (ReplayFast.packedGroup 6 0x2a2c875914d0145061e45e862910aa0eb445e862910aa3df41248187036e1dec325879f15222d24390858306ea020a0acc137008606dc3a841378162010c03f8137274e008c0a380df036e056417288ea82b3051c06f8023036e056414382970e8e318214bc14701be10ac7be8323014626b48a68ab11f9e2972143c159028e037c0db8ac118c21d1c0a380df06462b148f780a282b322f43148855071e3df419383ad02b105266718a70826f02c401183ed064e010c0db93a70a3502c66d1804280ff18fc02184fd181a1dd445e8147088e037a021c0b113ea02c403f862d1b9601fc0588137029204dc058814702ae2a5c8288aff15022b3403f80430146167c65e89d315e240745d581ad8f661ec42458849164901fe09b807f028e2c1c05880670b82055c416407f828e2c1c03f8adb028e028c58380b1026e32f47a88cc1112a2aac3df898d05ca109419b833b27da1da43908157035a416426191df18d2386413fc17f07c506b63df8bb705c90426249867919c902c60a38137197a2b3458389d322620a5c051810901622bfc1da8adb00fe30143d98ce50cf219f4317817393f211f446940b18162407c08440b1835a05cc13f81ad0162051c14b8b0715fe1d1c5dd8af084ff06b40849499076906b654b9051035a2af409b8acd02120ebc32188c110b21d8ca4e41ad957a2a0409b8acd2262274c57f87b10e6a1bc43d9871710920e447194173850e042609b8acd028e0a5c051859f226229a40849031152d052e12583da821302c419981091d1a33240a5821b1add052e0a38137052e028c1d48acd0b3e44c461480dd0ba104261d48137159a051c14b80a30b3e44c4578871116e102c609b8acd028e0a5c051859f226213e40a580b116f252da058c137159a051c14b80a3157a052c0b98af1160e02c456d805702122aac19d83af0c62047c74e8d3322020e240b08437035a0974688820f133905ce992813702962be482884e882970424555833b075a22dc0b99323196a47dc960814b1ec105ce1d6810915560cec0a3829701462af409b8acd160e2bc499480b115b605cc08f8c5082e7051c45b8a97026e2b3414b80a30b3e44c48188a6882132be414b8137159a2af40a38b0702122b6c03f817304fe3a3473d427f9a0e2bc20b9c137159a051c583829709f2028c2cf8c0b152d04263118a81077604dc5668147052e028c2cf84e7152e04241938173100e4c320b9c137159a44c4534817301d609fa45bc3ad028e0a5c27c8137159a028c2cf913116e1188e12f862320a2139e45b84e715b522de09b8acd028e0a5c051859f157a2c1c652932515e1188e57c813709d1139e3148c2b1182344214bc1370c46170482884e7028e04dc2e08a810c46019c0118a97064e023465e8b070e424e841f683c71d220a5c45b8afe8b8317040464623826e023431185c18e8e1702311c137011a3a3457f862311763c22311c137011a3a3457f83330c4639643cf8af90e42318a311c14700ae0ea41998137011a3a3403386431a221c846318259070a4784131427f828e04dc566808d1716028a09bc62315e2051c13f813714d22c1c4e988c107f600bc88a90511502275456d93c317561204985807f13f5275613f88c1222a188c01783fb20a218d409b8c6b15e1228e29480148c4708d413f45e194161cd213fc27f0bc2188c99185e104fe04dc02980cd0ddb0f7c68f87690dd917862f0827f026e27944ea463d91a218e60f68b2e8bc318d4991827f84fe051c31c84dd0bc118e631e8a81028e2c1c578827f2916028c388898d026e29a44e98c4b1f3218e456d90fd28822ca47684639828e2c1c85d863904fe46144c684a717ce241a3b8d0a70edf161403289628c7b479c13f81470bc30334717427f9a22051c13f90bb23ce4c2c24c868d23e216c46958935269109fe5788711028e263426e80cd19a104de0a38137161e28f43b88a35076a09fa09bc3af1d0a228c2f0833b161204da2f0c14711824d2209bc5e11d0a0ebc09b863d0ede16bc7528b11023e3a742bb83891443078c619476f828e028c5788adb0ede23043bd476f828e2c1c3b791ef15fd228e0a383af16160ccc08084d713fa082c528809115b610948d746fda31617c22f0ce85075e04dc31e87690ec6015c4ea8b0b0666178408084d72212228c37e89fd145a3c4c1f491c9224234424eac147160e20b43f68d1092eb235459740438086023212ec20b04b925be46887b70c11244e0d48f12909303940768bd8908f43c400a4827901e45623f3c83f193e23123b5ce771cba2ab234ec259084a50722cccf05198106363548dab0d2e39340c68caa8b2720fc2f5458d8ee6164c28645898eaa24c2232c9010e3d0f96263858d0a150b4e201835b20460d4c06e8735106a1204232429f80a20eac14f80791a6e1264149824b28aa2752149c29105a60a4a14fc49d0b121432104c3ab1c11053e2cc808790e2461457481a715ca0e7c043842f1b6a44bc1f281a715ca0e7c217869d137e12345688a0f112a44bc22a83f30f72182449186af08b2224c042814f0b3620dc41d89e3247e297ca21826904ce08243c2829e829f26fc3f788fb0c5e254c3aa87bf0b9e33d43578ad1034e2b9441c80b911ce03bc005820303fe483c55984b90e82053c56f4599834e2b941cf8871230a12345748ad1137e) (ReplayFast.packedGroup 6 0x17448c9883d03fe02e451f88d50c5a265c56f87e11f5a2acc3b28597104a22e41078ae88817102c50c463187e621840d38ae5137e0c4c1cf8879004a170c3db87b509d223a2316c5d11f2603ba311c85b180e4cf45cf45ff868218522e0c3811d35160e3cd879726fa15d474b458183c23bc207cc1890bce17ac24e80f900f115b60c48d228a77022c4a2451b8e22311c4b987928a2b08f4907450986662d2227ecf651b360054370940c8383114c0e0845a881721c48c28e3d11721f8c20544e7834e2b9456180eb0736173c273887706b5139e0d38ae5158603ac4df85d1091603ac2e786850d060e6c3db860908060d5480481ff11a90eb631383ac835f216c50b86090c5e224c59d890f0f8100961cf8313035e0e7c18984e90f6a009433b84e70f6e3a4c304862f0afe21cc43b890f12c2116c0f381c103de145444884fd192619ec28485550b023da45598ad10d9e189c38245098a12234228ac961138a155c284c2eb076a161227ec39f062613a4273887708b607043da80250f6e18bc48781ef03ce21cc3d08c910c123a4c4388891192613f46e38ac10bfa17fc2aa813311a20bac67b44fd8afe109433b86cf0e0a4a2c3138bbd155e16040248f7711a113a6203941489cf0e7c3da8313004a139c0e0887708b50096012802904e5139e177842509ce25bc56188710aca1f243e685630f8a2ef46498f6919224a2c3678ad089cf21c433d87b70f4218243178c9111a20adc18b85650ac62ef4649928b0d9e371c2fe8ac087b718bc90843b587463b0a1d6c4c90eca33142dc911117310b061d6825f076a0d1479f82c123862bc2160c5430722089c4e184030f760d4c811835b06520cac39a819f148e1c2456288f9119a03c424282c115690ed657683db04be0e44113853b0f6641cc1da87af1f1a2bc21edcaed0f5e0f6c57843b585be0ed21edc313044e0e4412f8677102a150c3d990731db2335c1dac9c31a160d6c88c8197048e2e8c38443ad95de0b56008807e858318cc113839b05a5092614f8df70029083e1d0885b1b6a191467288d1142e21dc23e8e1d1676114a0f8c54d222102864518798802307c400887af13ea2bb2008c2c10022074c10781f1068a21c43d780a115d907c60e98011068a21c412489f5041e199c01180a1814220fc5f840a1867638b410788c1162a18d466381f10d3e462c66782a90bda3d0c1f483e708720b543f280a08583199c011424983a6051c06f824918c2008c008834510e20b0441f85b117e10b0600881d3028e037c1248c6100460cec7168871075a18d41a28f53198e0ed427386af07b60b0410785eb1f52109403744e7828e004431a80df0492318401181d3075a0cec7168f53198e0ed443891cb09ce2f1485d8d05034d0ed61da80de89cf0cec1a2887121e20b042f580f701f23ea421c801503ee1a6a1edccc71ea60cec716814701be18d41a28871076a43c416085eb0bce24d407c8fa9093a10e403c80150a120aa44cd43b581960b042c943ad828e037c63080230c6a0d1406685af103e3d4c19d864b1f9238b400a9477243243c47a18fb70e8a1b9a124c0110c6a372c00886351706051c06f81d310e242ec06691cb09620eb442b820f034e2e542d2824906764534212917319fd092642d8de4841f1a3498591f10b6224d4a1a401180762b1404688711b92083c460814701be004431f8629155e2b046e38c79190d083e01d8147011a2b0c1ed867f0d02037c56289b710b629cca4587bb0c1205664fc8d6311a1055e54880eb14c504de359871113f6522c87e8d0f0cae12d467340cf92322c8a064c7250e4603d47c1403b807609242e1808d034e04dc1d480c902ae21c485d803b10821c3c88183eb25e500ee09b85c30076033c0d381590119033e33d813702ae032401d83b510e2170c0a38cbd2206074c27d83eb17f6317c7379110807703240ab85c30f5e2ae424880cf00764a32067c13702ae170c04680670b82074c02b83a9028e083c067864307b9083e199826318c6096404841a5907e186430b86cd16550326273813711822dd46cf8e8d0b8613a4314820f06660ea412e8b87034a0322274cb65026d139e09b88c1185e026404e813711822dd46cf85c306660ea4a4781290191111e3cb909110550f760f9811b02c50a1e2bc8ea8826f0a1c09b81a70cf60f6e0a38d4d01bd0a1e09b81a70cf6167c0ab8b51150d04de09b88c102ae170c1ed413787ba04dc0ab82871f3d0f760ab81370b8621c42e081a71e16413c2cf80eb232104de58a88c1026d0f6e0468067170a1d8c31481d30e421f844e08eb907ba350c8168b6c877f1acc60381730cb230240b7415793ea051c1df802301be055c28a8c6082af170c43881470c7e055c82743bf90e2170c0a3863f077e27d40ab8067034e19ec3d78ad7152600846448a6482af30440ab43bf9b2e21c42e183bf00ce069c33d814701be353482743bf8c7e051c6088d9702ad0dd60838fae866f3c7c3704323866e0c8c45643378ffa1ffc92e815d002a36ec919911122c6423c30e432382ba0b961df84d12222149430e42978fe62d2494583bf22210a1e3d7916084931c840e941b78f7618220acc8bb03a504de3d78020816302dc0c8816e81473f0c5a7407f808601fc0588137014605620c3c9470a9615b2051c14701be008c21586fb030e))) (q (q (ReplayFast.packedGroup 6 0x1abc4df8ab31b6a11f47b785b3151a100c0f08adf183e12c462c88370b521d0430191190f25078627f8ab304da07843e2828f14ed07861388ae90d5e069c572826d09fe102c1e281e315a226fc2d98a8d092e2b0c7a88aa10676224423e8db510e22ed40378a5f0c6e18442a9801503ae07740f08fa924a9184639b880d114e26243ed878101e516ce1388ae90d5e09b427f840b03c62b445598f5115420cec448847d1b6a203403785b30e6e48bc53b87c514be0e9c46e85530c211f161388ae90d5e09b427f840b03c62b4439b889108fa36d44068f310c23229c4c489948b672acc7b789bf15be307c6db84b118b220dc2d4810d0e8208f4301838b074a29da27fcae704e22ba413686af1ea21f12138c26d11723b9c01a905284db09b45748ee715c600d413888b3259109c6574885d1e5e22ba136c4ff04da2b7c0f18ad10d5e2b8c3e39369156609c4443806f0b662b0c6e38d191f4634c441888350ed612dc086873f228226c419d88a7047a06f44b1838b0c22001c78b87930b9e1744749853f0b09184625b84b5137e28cc4f7860303f629dc68d83a5151916ce573806f006a1abc7f586331196179c24c879f15c216cc6c5460d8c862a322d9ce491c0203e227fc26d15be078c56886af00de210c57187c71a3234c4418810d168909b61388ae715c6078c568806f006a1abc27f883f108609b42d9860d158516ce41f81890b6609343ac87611792476a306cf6919e2129c0868cff0ead09b6421883f00de18340f18ad1006a1abc53b83131ea233745508ae11c9206245618f6919e2129c0868761047a09b41c3821b0c221fc61138a8c8c230e9c6008107221d13fe27f8ae28c1b069c572839f072a29dc9178a8c89ff1abc7a88cdd15421d2c57042fd890e03da138c85b15c6078c56880350d5e26fc7a88cdd112a22446028aa115c21f1c19d8e4915be1c84422818915864cf46c441e385fa2b9c3678ae90d9a00dc03786af03c64a8413884ff0c0e0abc0e9460786762f4c48983e889ff1b3c57482fd034e01bc01b86af03c64a8419d86cd006a49cc1c68387077208f412d82f904aa18ac56f8bd3222218644648e191d462b82138c06f006e1b3c57482fd23062b9c357889103c64a8419d842f0d9a181c1c6838704b60be456f8bd30fae10341b1827109fe2b0a303c6cf15d20bf457386af03c64a8430886070c1a074c5fd872724310bf617e87f1274a2a323f8c7f105f91fee54687f182e21f168e18aa085fb1b3c57486af0fe22b8c3678ae9006e01bc357833b0f8a0e3417e82af15c2201494947c5847a096c56f87c7112220c439f406f80de11043578ae90f8a1fc67a88aa08f8b10dc03741e3a3062252037c1e3084a3b9c51c8da50ae601bc5718ae90d5e22548e1918480df00d4357806e837b069c572838f078a0e7c1ca8ae714ee2a342088369046636a4441406f901a2ba466e806f15c2343456f40358af61f1401a81bd15d23b9c3f887fb15c62b846be84f721160af65468171154106f63df86af1b161efc35781bd230622420ded08b006b069c572889d0dd61ffc3b59185006a0e546298a8c806b22743ff9185117e2b8c57490130ed620d42bd833b057a06f401a8a7703ba381460083eb1a2e2a323ffc89d15d21efc5f347c58606078c00a47c18b5220f23bdc6d915411dd6a438c1a8ed30c0c3a8c1e30af600523a3ce1d039a1c444628cb702eb347447940a7855e0aa40ba80150a3a45d40534745809212c452187d91eee224a37dc7b90c5d1496666852518cd1296253874115bd0f161e284a50c862b0a333c18917d215b2321c1a715ca0e7c1d08a770642297a31fcfc311a228da252c1a715ca18fc09583c50c86097c2e1838f137e12945688dc70f5e2b8c20e8ab3092233947c986830f7618bc46c4643834e2b941cf8a768c7f0e8452f44fd8e22347459b43c5834e2b941ca8a8c849318ec3b98248863700dc91f430195d222e427e42fd87c20fa420a8f12857b0cec17e830121e20f84489838c837b1efc406833b0d5e15ec4488a0d037a202417e90f124e6244c1f041bd8af6094c3fb831b0719034645992971a9e034445487ff1dcd05c61dd800515ce05c421292a115d247a437d8ad082e3069c5728ca1072a0c9c1f683550c7e11542298643061a21ac0cb83ed064e26fc33382bd078a06f405b8171120a2cba333c9bf12462cba321c3ed034e2b941ca8455064e0d540cb863f21f632841e38f3703fa02dc3cf82dc8c7f0fb41dd81a715ca0e54571863f15d21dac95088eb1ea2303c22a8453225e0b8c40589710cce1afa31fcae3077618fc35786428c7f2b8c002863f15cd1bee1dd86fb0cce2b8a37dc3bb25422ba419381a715ca1ebc5738ca1252e11a43978bed236e2b0a333caa1000a2b9c32186af0c7e199a373c92d0629199e0d38ae5072a2a8419383ed06aa2ba43b592a10d7a114c22a8f37032e27dc05b8f228c872a840028ae71ea21bd4574463fa28e2d7c0ae44a3937e0b243f788fb0c5e25843048c7d0e66378c43891930e5e1e942e18ae3147e278c12f85cd0ba220f433b80b9041e18b446a8ad102563eb422e80531566189c2cb82e715be18fc25384b3260a128c03a90211172053a31fc46b1896157c28c420f834e2b94571840b059226fc3f788fb0c5e25843048c7d10e2167439987a50e5e) (ReplayFast.packedGroup 6 0x4cac0a745b38e222b442bb8a5f0602018c3dc8ae308160f1424684ff137e311c4b985b31566078444387bb186234740a7ca1711a2053c44a805d288516ce5be81fb094515de27f8a8d006a294491f811f0c5608f4888861b04b2441c56f44ff8602100c571840b078a018c4df8c830d0a1a0c3dd8609206626d4279c9e3107a0cac523846399161742180c30115cd114641a8ec7106620c48068423086a334c06083ff144d10d62e585fb1341108e2e68735045226821b9ccd30bf6174429f848b0c1223341958ec686032b8c9d287fa84db1ea43d3860883c3165c57488b90c4e0c048228d751541018e01a806315d209b454681711542078457188b90db107861b98ae704da2a3456181e115661e8457081711542018c5748035067646945a6843b15a21efc3f98adf0962371477c874286e72b0c0318bed15d109b6561806315d209b457187af17da2b9a136c06315d222e401a877b08462b0c1b9806315d24e9457388b9006a26fc5f790f304d9108e561806315d22fb457392c908162b8a1b9c1a715ca0e543064271896203ce46891530a71018e1b98271078a078455987bb10b603cc0318aa1137e2b7c38887b9177232dc3d7843507d621e413688e9085e067c46988d1127224b42d98cfb151a103421193ed111e1d1a211cac3031209c456f87af078a216c0f08ab3196e1c445dc89bf086a0fac43c826d085e234449688d3127216cc3dd87b911d2063c33b887100f2108c33394170c3e297c3a28ad0886b09c456f87af15c6069c1e281e1156632dc3888bb90f721eec0318aa110b603cc19d8ac3137e10d443c867704da23a4212842f031e13a46e983e307c2234c46883070552029c49c892d00f216cc2ca825f0aa21df424d882902fe1f9221ac7af078a32dc3888bb90f721eec42d8ac3137e101c2018b370e121d54546842f225e23e44988b8108b2297c18a804901690dce0318aa104e203cc19d8ac30e422d240c482b104b20dcc1f58bd3207234021b9c063154209c442d80f31586062415883c5067626fc43c826d084a4484303838c84e3018c55081e1034e2b0c57391c315c609c456f8ed705c30cec3908b490312337c6ac82b10efe40e48e492fa84e32b9c0318aa105c210540f08ab304e22b0c8e18ae31fd600d438887c7189a2ecc2538ad10c3e3a9c3f48fb685c32b0c5738feb110509c60318aa115862b9c7f58c5280c707845598ac3137e219c0b88a8d0c860ccc7a8827100c60fac1f98b8115ce3fac52f837305c22fe45978ae286e736d489781cb15a249e409c42e18856219c60788d11f863fbc57140638856219c6078f5111d6115422981c313ee0b8c4688b4f121a24b40f782e100c6340c304406385c6018c408831485c3303c1898745061e284c3d3862e84e305c454683331586190c21581e107e211540f381ed14be18dc1d387c300ae3512136cd0313ba150c47442618f7223a20f0c1e1158609845718ed715c64b243198adf15c609b48c588cb17da03e457488830e5250b45508c531c9a10541588d59093a1e5c2c185750be208648e48809149a08ec303850084db01dc3d78ae71fd6220c8318413057903e60c489db01f1098601a8ac3086a2b9c20583c5101a078456f863309ba26fc38881d304da21e43dd87b90cee23a483c89dd033613a445c82e115d2347421792a108561c7c045894d1262256c138822704c22a340558611111e4fb2138c2d30e6a1254004800b11ce118a136c035158610d4573840b03c22b7c38881d309ba26fc1f583f3080e10142018aa1151a1ee43048065129e09b439a84950012002c478846284db0cec5c08a5f006a10d457383c50e22102c2cb8633137e086c1b493eb06de29dc029810304da14349828dd5094e2ba43a089731a3a0984589842f0bb909b624c849d18421dd20f0cac3006a078421a826d197e464a136c1e1006a2b0c21a8ae70eca165c0378ae901e61f8439082cc81e7069c0798ae483c32b0c3198035034e2b9457181e116421a84465826d14ee0e7c189837304e21144308872518a62a8495088eb08b21efc0f3876109b313cc382445195c613643cf8ae10e422d240c485ff0562520411d807319d90dce0d38ae5073e08f412c90730c221fc2138cae3006a09c474988eb0f3e15fc5508ae10e0a1c8403891cf059d09b631986a111961db4129826d154205c45468611245e0e9422842718f7e3c44402426d84a61db431986a1119600d49838e4d1bae12742c891cf1bc248a20f1c41104d5078601a8ae9259222cc61c406f8b2e22e445840358d5e078c136827115d213fc20581e1006a2b7c3b28597034e2ed4568806f0f763d446da847d15420cec24b8ac30c663d6c3e2857706e600546dd838d070e4d640ee87ff03120df23ffc0f701260ee23e2c765034e2b9475c80f2892f2b444df89ad091a188a01ac6af04da13fc205827115d2078c62c8ad11b6a11f424b8f51154200d49518ae11c9223440f083c5137e1ee43dd8c3116262b0c203863310f219dc3088a8d0d0f089c16946118312276c2b64497914e25ac0458931092e2a340f0826d14ee13fc1e2827115d220344df83a5083a297c3dd8315204a2cda24bc26d09fe102c1e281a715ca09c4574880d03c62b444df8403092e16ce43c87b90f761a1c18a84e883c309b427f840b078a09c457481e315a2)) (q (ReplayFast.packedGroup 6 0x44e0758112822b100465791a1022907a619d8cc716921c9439182ab024a488c1c64155823e05548888dbb24a633320aac11f06763a9430e84cf24a63a741c68dbb02aa0df40bf8e52837b0ccc7a08f2d1ff906be41b87310ba1069e19a83a708763cb45ae8f13070d06363848a4711f218b20bac32b119905c64058970829f1c9c3ca40d1814e1e52037c10d1b75018e355818c806b1eec59b4025834e2b9401a81af004a2a340b88aa1029e018c19d8b4d087630ec92e8c9a80c7053c0d38ae500de018c0128a8d02e22a840d7880d0b8600d419d843b01a22b9c20182bf010e297c4c592b309cd053e0d38ae500de018c0128a8d072a05c455081af0b8600d4574835f029e2b7c3e381bd03d2125c0f38a5f1316447a0a7c17506be053c0d38ae500c600945468395035e00d44df8c17163e047c2cd8a5f190a40c429f8434837b05d40d7835f0c4e2ba40a7806f00c600945468171154200d44df87c703d2297c0de873d094e184c2cd8c85206219dc29f8705134215fc9db41bd806a06bc0378025151a05c4550835f15d21f1c24b8831107206f460e44978c4e0cec0da861b0c2e129c888874323922d0a0f4c627067648fc08f9111036a186c8e484a717620e320bac1af06be189c0d38ae500de0094546817115420cec5748063072a17cc01a8ec7106a20e494d817503d207b45a78a5f084a047c1c68c170c3608f4252417580de069c5728063004a2a341ca8ae91d8e20d494d883908020d7c0d785f3006a115422d842f062629dc4938adf02ea34621afc14f004a2a3403181a715ca2acc1af844b872a3b1c076883b1dc10d7e0318ab300de009454689bf01450a5e3e3883510720ca4195929b095e1cf2051c7b3014506f60d38ae500c600945468395035e170c086811f14be262c2258df2814712445c685cd0a862682012c1a715ca018c0de8a7700de06bc2e180350666028c5738631004a2a843d08ae1057e0ccc14b83c5230a33f215fc1a715ca018c0378a770b8600943d08ae10c622a840d78035137e2b7c1af8ae9169a1efc4409163057e08f41f5873f106221e215fc43b057e374c3c78dc086bf216c3db87c70f6a123444988912536363474940a3837a29dc27b80a3082201bc0d7835f15be3b5c1e2c3330e42300c88882590562385c5e9435f837a29dc27b80a308222ba4199806f035e3134253879f06be314c8458ae117a6449c89081790d4e1be400e921881472a840d38ae5073e01bc18981af0be62ba43b592a1014608268978458837b08240de8adf00de0f143cf8ae100de4a5c574876b254230721e2c209041e4a741afc06f0f3e314c5708301855236a2107c23322d906f60de8209829e2b9a0dec06f00c606bc01a8927156612443cf8ae10e4206f433b8da90d4a17345e382330b361be469f92870c2506f6037879f15c206bc2f9887d11662ba4629888315424a843b583eb1ea223ac05181c70f7e3cd41e541af841e069c572806315a201bc0a78ae704122a340d789ad137e0f141c7839f07420c0453b8a5f0e1e21041af8b71037a2fac2458aa115d21dac8558fc31b6a342441e871f08170cbc46643c580c62b440378209029e2b9c0d789bf21420f1433b8da919ca334c15c848b0c5e1c2448788f9081629dc1898459134a038409a81a304e5102e0a78ae704122a349748da8878b018c568806f035e42840a78ae704122a344df8beb18a62ba43b58aa121563f0c6da8d128603069c572806315a201bc0a78ae704122a340d789ad073e0e8453b8a5f066606f4550835f17d60c04574876b156642ac7e18db509222344a108ce486bf19dc6d48cd3082e03746934301834e2b941cf8a770742297c1048a8d00a201bc4068333037a2a841c7814f15ce06bc5f58ae921c623ac57087bf0f8e1e5c56f89991095082610781a715ca0e5403181af00de2b448508171029e26b42e189bf0f6618244d08ce519a632240d5849101ba262c80e879f15662e4c437864114ee42ac1d5820900a205840f3810d08b233c435e8a22841f1ec403741af80de06bc96441f18392073467841af841e2a340d788b315d210bc216887100c601bc56881f1135a26fc3d987b103c218bc4d088ff11a60af66448b4723a5083e0d788b315d24a840318ad1084a104444186771b52334c06e878883e3069c57283c5072a2b9c54688b306662ba40de92a0835f053c57381af03e236a42098417057907c60a78b7683c33e4c0768733163506be0a7887f15cd053e3d7806e810f07c491f406f95c60c0420583c5034e2b9403189bf091a053c2f9859d00f6078457487bb186219146da8a17010e125c59a889511262b7c1768ae1167606bc65f8a77076a01ba0f0cae3060200d445c81d306be22a2043cdb5166d01be53b8ab306022b8c1e28063029e167403d85f30816123427f806f15d2021c3dd8497041e4d820a7cae30602018c4df8ad10f7215dc52f814f15be0eb4559849103c220dc38985d115c2038465f89931ffe29da0f0cae315a2053c56f83ad15660c0403187b90816123427f8b7d03a6128c65f821f14ed053e56885770602018c3dc8ae30816123427f8a8d0666170c01a87110b66129c0a78ab316fa086c25181f9043e444453b861d074a2e220a7c71115a215dc52f830100c61ee4571840b078a12344df84dd03c2221c3dd8c311a3a) (ReplayFast.packedGroup 6 0x31231ac0111e6518c6008888c80630044018462d802246220e8c01103a118a600893448c1b00449cd460780224a922ffc011104515ee008934c84f7004413d4577802228421dcc011077115d600888c28adf004453f45278022273a27fc01115ed10fe0088afc887b004458143fb80222aea1f4c01115b10f56008864687a7004456543af80222a521d4c01114cd0d7e0088aee864700443bb430580221dfa17bc0110ef10bc66238aa2856b00ac4db8ce513750a2632b865b038e421a05ec5a5017a1962112c4b5044a510213fc189012615b46bb85ec84fb340c15a4249a63a2aaa11ac57d0a4e0492067c0cf0ead08964b987dc842f1dcc6dc42158ee601443208b3c83b30ceca0e874882cb02a4953414380224b5206cc21515e102060408d57001a4b62050c34304fd02060a181d9042e0284012885f230a03643f98af10102220421f821501424614012885f07d603643f98af10fc6059444081bb13a621b48c188331062046c0938a6915b62e5c8f688d10a7618e422a42178142009442f918501b21fcc57880810f7e0e3c48b8b5483b30284012885f230a03643f98af10102220421f83e303b208563df89170719050e050833b0101036610a80a1230a020406c87270f2e0abc77340d981424614040821501b20d0c8768ee681b3085405091850d9e0284040814301a21c9c06c40d181a21e5a06cc011042a077435781430142009442f8081230a20cc06c80cb042e00540548d4f0dde10f415780710de61bac2f587990dd2107c9ce85050a061de4144827d0609085e05082150da6461210ac0a106be02020bfcee711590546773928a828f229c4c441438142392404040a1801a25940508147030a0ac43948797014200344b28147030a0d0c0c1817d028635643358729165a44cc03c80151bd2393a050c147001a25941a180a107ce0aa47d785bd255e22aa050c17f001a2594050840d21aa103c29181c5042902860bf800d12ca0d0c87882170b7a054406d8fa907a210e40504151801a25940bf821721e2010400a815128a5085e5b7884f0a5247220bfc00d12ca0d0c0bf85290f1a1e441f48f9118b905fe006896502fe19d46ac85bc82ff00344b2834302fe1b5410ad2af0f59061e1d08a6a82ff0aa481483030f3620fc3a88674828700344b2866502fe06143938795001a25940bf81850e4e19940c18217001a25940bf81850e4e19940be8579028505fe332800d1ab225920a8c147001a25940a881850cca2dba0a8c00d12ca39242de81510a521b1c33a4151801a211c4b24147801a08944b2414393c2153c450807881bf00445818395152d033615784371c8103260288773075600342cb86411dce0f7438587030a1a06c42a782490d5902362e685cf01d2291a03fc395257d010e2d78cc70676010c06d817f002a10dc1c3838d24e60be45e980110c3e442c1dc4043867608548e4838c807700444618186805f0034012402390820322010c337064500460218023028e037c03f803b002200840a18a888043004403f803b1b7e004403f80210c52190a010c07f007600440108e8d1b7d0086008807f00762b040a380430046037c215808d229a0092008c02107f6010c011814701be01fc0108235002210ac460802f0c6a214478a82f7004a4534545402180420544178807f10e234f406691ca82a3008431a8043075234f40a880430046051c06f920700490ea601082f1a2e20eba010c3a9004105462d88fd30d1a50d4985402182a2033431a814701be010c010940505e2315a1d4c7af00fd05461e986350086008c03f886110e2051c06f83a913e2215c215889327e622543df86af02a22e542d7906116e64b9426091fb216e1ca4765918a87530ea41e9c07f10e2051c021865e875f01fc4388011209d0bde17b80cc863f095401b42f78086008c03f8861028e037c31482351782365c4608bdd16723abc5df8f5d143a241a033c57b0ade1c12021c04300ce0bdc346893485ef019c875862c80cf051c033807e85ab1ca42ff4105a7da5022048c5af067638b47a9812480fb0f4c06d406780ce010c3f681d280cf21c403380df05aa01f48278a8f13ea2e7203ec06710e21ebc03e804307f6008471a83a9008644fc41f81891ac2160c19e407d808618d406f802523ce4c8c5c18b95239616949624067808621c42d78cc700fa1ebc033407d8c6a0fec11a88c113ea2c540828bbf199d019e02186350b5e192c01080cd23ce207c02988970dda10dc16a904f0122523c17c8606808715dc021803b00fa019c18f8a8880cf01f41d780670c621aac306857506760ea417b431f8022010a03ec57700ce18c42ba872109fe1f848aa876320b21d5c18f807c875f15dc021803b075e32cc6df43af875e0f542bb804300ce18c4355860d00762b042ba8025067644040868ed101bd1aae2bb8043007618a43218dc887ab15dc021803b1b7e10ec1ea4643807623045c28c2b00222a22318c5770c5b074c021460d87823d522eec4770e9a03541c645b39bfa01e22bac5750aef21c403f45759e9a13fa29fcd6302e513fe021803b1b7d139e0118aa8894b037c58240f99b5603e217ec2fd2441128e3cd87970aea2f4a24bc39520b510d63d8860886fb089c6b48353033a2cba1afcb4d23090afe4f7832b0f810aae2a08a2684030914100800b1961))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25a248bc5290cd90a36145828d0ee60152489c8410e521c9c5e648ff8a461e6a47dc14f1c9206120a7c52b029d23c63928d3891b32104393818507cd233e1578c7a915318ac01b9111115230da13cc7cf04f1230e39088c18fea228245dc8bb0f2922f63ca91551177148c03c48b78d2e220a08cc1192132185a459c711107922c603c817d0cdd22be34985bd115714a4363866c915318ac2dc48a38a4619b2450c5290f2922761a283990d55226e1f4839b14b9225e0b28aaa911b020444841438286198a094c1291b750f5e3488719004a211444186cb07ad1c66348871890e719dc85686908c334f2c439431f8c320e3430d831f222121ce95d838690d70614337429991723e9482a815d24dd050e14c81428c0b1b44302870490c300546388f4885330a645fa485fa11a120a42ec47d0f210a6627f852702861bd445f86910f4e1ea4252886923864e9443f84e7075e0fac21583270531135630d847709a91a4e347869300f115e628585791679216e993866e90b31a4462946fd8d5e19ba14cc3c9078e05ac0b487850532182444d86b711a106e616b81b90df9170617285c08e3316f433645bf84a616fa121c71910c6232487e82430401215e0c28024820f10448868c01020e0dac1b783a514592156469893710c61c4c5b18cb108ce247a428c0eb07263b1c68d806d0c121ccc4f185d08db748bc61a876704a6289409386c105021da409246d78db61b5c00a484b83ba062a424c66d27620092417cebd1b0a50fc33747f9998e1b86392872301ed152631d8c1483031c949bc40d9875e0e3c1c885490add005e00b8823030203622b4c0e10eed060627b92a70d9e37b206cc0170882208c27b80d909ee4a9c370802f03022d348ff9011105e1ebc106cc951591060627b92a706661efc4409163047a1ebc0558aec81b31b84220801710460ccc01792a715fe2bc406c809b0ff22d344178acd0b3e21245668aab15e21c4457f89d3254e020441f912122221e54153820d1a8607e4287841f0ae214742b48a5100f239440c783a5165e0bdc0c08483157a44c449f48498e223d544228727024a18740da84a7157a209c39e482f8b5e3d541a040d98dc2057400a88ad024e0362220c441105e05743fe926a85cb05743fe833705c920be2ee84408cc713fc3cf843e8bbb22cc4174441855a11043318be5254d035619e80d50711008e392872306660e9ca2a91f70045170619b9015115a459c93d801488830ab45a043798b8229a2156c82306661c843f9879706f241642208f49055a17745a443798e421fcc3cb85b5066647fc7738151002a2d342b8903922f227243b082d106f20da2416c8692195208e4169297104520b641188a5209d208e25086f521bd206641c83ce8a8b1d94199880707120e141bf87230a8a47ea403c72504b2336a402c53d10291ffe31380371252005217fca5105fe263a3fdc70f0f29001e3a089730f26001c51947f1806e021a3f6c64100a214142c8858b13da39343b141ad805606b21b6c3a506d9016642f80588fc702045bd40038652000a144c83b05111e363938c208bbf20e42ef47578b3e4642372c1eb0f19034672480d086ff0dec1bf46ad8d9a1d5a324c6490dc919ce32486ac8037192400d401d8c9200721e0c649078114b6324852c8a631924298418b8c92062a012c673004919be33780248f8b4f440124185830a009234ac69500491996332802482fb05f401241838306009234bc6970049147e28f80248db71b6c01246cb8d960092363c6c700491b1636280248d271a4c01246918d220092347c68f00491a3634680248a5314a401246d78dae0092295c52b0049148e29180248b7b16f401245b78b6e00922d8c5b100491f06438808110f11eb6438808119051e864328a4e805b009c01646df8cf647d2179c00b05e5000e00186de818303041aa4289906a0a220b9c86502e51e4643188188f1f00ac58d453f90ca14fa0acc86502b10a7e31d829e8f1b1ad4598478987262e822fbc5a31a9517068c0843c834f02042fb41958c660652006c00d034d0dfe1bf85c08eff0e8c636477d804e21223bdc3a71af106060c0850280030004594477990ca27e220ec3a708390b3e39082ce88f720fc23d47778056291a3bac029147d0d0601b9342837b0e9c0de414b8682052a1f2c76507c91dae3b688ce8ed31c8c92740838e42020a3b1c33b17a51d5e2d78d948ea30e944c2454d8a9a4d523a6c7211c2d1d263198dd68e8f18cc71447458ee637da381c72118e90e2e1d5838a814f0ac405346f98d52401a031c34100c51bce459885c85671c9415946ed9cb60d7a374d3f109491b568f284fe8d57398c2b7467580a219041ee825300a219d21c5c11f0a9a44441c5429380a21db4149465fa346288432f466d8cda0092338c671004919d619f876d23ee0a4ca4f91b48717094c8fb838b108203ec267924f0ed21872280c675004911962588fa31e321f5c3ec846488eb092c1c5429384a60cfc4258293225a36f2181c773209d0bee08f854d222248fc61e8037049e140432f82fb0606210407d84750f3903263b98df711720322335c1d301bd15263b38661188211e442085488cbf047c1d5838885c32104392825b0e460b82323c8671129190e0408aff1a322bc2170c1250719004600882e08c73004458e40c58022) (ReplayFast.packedGroup 6 0x4b0c23e8279126e1e82191cce10d421c0437f86ef0bc5036e01f83bb0c7a003c3a586a111060fac726853304ee10542f7880101b509de27286e916022b745358af3095a0a1438891ed0a76189206dcf951ab202cc2cc84e506460cec43286f9084a09dc87880db021a0104768801515622b5c52e8ad31cda154c3bc87b3195e0a5c38d8a2a84ef3e546ac91a70676015467783d91ace1e6c3df8e8719820e341dc8ad304ee328a2f1c883082a39347a185e31fe643c4a46851d002a079621c81e48df326548a68865183a2b4a2ccca990b322a2a007c6a1001e220a31ec03f0c7a1be4333463d927e21ec2d885318d4200fc43e86ef0c7a14c249fc03f0d42220c00786f9820a492495a88650d6633047688df10b4a11f47158ceb095240740009068820b1be4545406f8b6206242fc86f91252453443286b31da2109403781049253018c57d46f995322a444d48a928c4b26544a389968a9316bc30f86cf0c490f7e3508d5b1ef6126407b80ff0df201e42d785490e520a9c3cd8797222614b436283df0cde4df499345498a92471248acf95199e1e6a417c6c50d5316c434bcf970cd90bf631b86a1090e33844418e4d0d2e219417e86b327da062407b873885fb1a8431b85f91ea60bf234bc523127e104e6ac80f681f3220c0d98413149a03e2333c6a10b62179c9848f4302f118f63368f43125118862d881b3035217160bc85ee8a6316c4337817924d9003e3508e4d128a003a28fc5b10d42351c362840b9e8619ba01fc4f7007d0d8e19788e2807f4c1c7a086a90d2e00fc94281030202104431b89850be2164c5fa8f9509ae171443d403f89ee00fa17ac3a505e90c460ff877484571ea4304421185c623ca01fc333260e3d043548419082e00fc37c849d0c66065429886670be220fc71693a506c6035412c82110b0500fe9d293071e8214cc20883eb007e0d14310882f0a3e21ec3c089a30e920a74256822a853b297452b920714d508ae4ce8aad157e2b744368429084e1694468808b0e3e342448a892b0c7a116c1888313144608ac14e81690de2102c1e6499d885e10b421588d3153e24dc768899b821e1e823a4cb0108562a9a28fd3071e821aa420885b1130a1d24424851f012630649a9842b1c452666a328b008c434c1c7a086a9083210442d7861f0c42179c325854b03ee492438286af109520be9838f410a660fac01f89a3105e26544cb84ad128f114c4a38454932f29748a68a6a928f07ac4a344ad862e2afc56e84ad0d6237ba4cacb011317453456b482f9e821aa420885b1130a1d2442484690a3e024c60c898a8e933d0435484110b62148c42489848ae716c441785ea8a633d043548419082e127431981950b22199c2d8801f0aa214c42b9809b03ee1d224c5d3f326a52616354893f23b90a9681c8d1482f3009475e866e80370a946558179003521ee2ec9248905f16c4424882f0bcd21d641a883b0cb5212e7a893348ad7152c2b545d990962b5456b85d9153d212e359914d1ea24e7c4d48aa68d2f050c8ee930708223d0443d8696820704040814697a52e139c8ee84a508563fbc31083e9087e1a5c8a685b08d2f14241af91ef0a46212449f4621866616bc6b68d4680870ccc3108e2d1a56486409284c50086036c42586168cd3199c03c463b9c5a34ac1b746258c2e400c30945d78b5e18922a3c333045e0a2a14ac3a114b10a461cf8a8282071274653403f82060ccc35093a5260e104401f84d7020218dc3e188750436164c2f884810a8e12742e2830519be4b5a01fc03f05220e842eb4291820601d403b838f007e518c0c5819500aa4c1c9d283332272015419182950522093c6bd45d7807e4e94532838f28c6062c98384110d42086c80285ef09021cd43cf87110daa0cf62848a60820700fc199838f1e8234bc1b58369020601e41199462852b0154191829485eb0ccc0c58844807f00fc17a856f073a0ea426b81011a5e18ec16b8f411b5633ca17ac38f007e4ba46d5833303160bd4081819485eb0dac2f7849d1e8100fe5f6803e831716bc0c48a31022f092c19e403f86660e3c01f83e90b5e062c42282f50ade2f2c08b839d023e0ea217ac6970b5e0ccc1c7928300aa220c2088f4105ea17bc6a98f95093604943368389049e1b5a17ac333200a2124145851f0125062e0c58101075201541ce856f25d236ac3348883031604041d4839d0ade16bc1c78f41200a0bd4a35428b84960a2c0bd42f58666178c24d866713d2092c145c3890516077c17a8444831716bc199838f18520dac16b84111e8210646d58d5b0bd617bc1d4849b073a15bc6a989e9024a175c0c580da807f12941c789850666453421584e708220dac1b4803f1105261634b85b1130a4e9421f885910921e7c27f89899106148c7a049858b621a5c2f585ef1f2a4f3433640638e2616c4434859b107a0d14090878103124b3c031879f10fa22fc5804971901a18cc3508afb09e3220c2528345031216c4421859b107e0fac4b780dd0be212747268aad024221b46508e5f107a086c541871115e609343b682190eba2664278496f868a0d541ad8cfb0242086c0a58a8292d71c443e48bac80d30734034496584b20cf24a3c1ed144525162d8893f1e860094337854724d924fe2d885eb0bde1bbc2a3866c926b171c314880292533e542f749198fde)) (q (ReplayFast.packedGroup 6 0x2adc57d89c710e20114548844b0f66028c73f877910ca0c5c317929b11a5011600082e5158e2adc42c859f008a2d4200dc8831b521a9c00d42f98b0a3a4a172c79f05250b464c78106852700045808ac905a2167c1728a9315922bd4431871305250b960008ac905a2167c8d68af485a30004438885915260e5455c8ac915ea218c4e584910e261ea44da87a7142a0a4c3c589a0852720f45ad8b7d069a3b82145c1e1134109de2de886a84ab2a8c9fe88671e6e3d440b386fc82eb0ca40ba416b90da05ac9d7423789661444235422d914a050a0f4c4271fbd064e1298d48831316bc2e0833705ca03ec45684cf19d106067e68b6e82e305c4361417b84421cd20bcc401165d04be253851a80e7407403989fe8253407415f40ff8012119c4ff40f982fa0f8a06dc2eb18a902566638725012903563098617099e06045144095998e07a4391843708720494916861c80e7144c471406f8a464712033c7271849018e2918025007f23ec0c187e4803f05e42f340018d422fac000400f95161acc66540019fde0004007811f0d42187c2d785e7162211b407d864b0b8e00546a380f704aa507421b8ea50cbe037401f801f07be11a40318276803f316c18286e11ebd003e0008d470c3e16bc325915f007e147c35085e7001e007c40f88cb0932005403786af01ba09dc43280631fe6049403980671bc901be869861280cf1324159872529423332031c5af173605ec30b401f807e00046a3861f0b5e192c8af800f0a3e1a842f380dd0ad61c143578037007e16bc13b8865109622443df8d671bca0be45a4876901f5003e6a38f430d42187c2d785e70c960cec0378cc70ad611cc667870500ea00dc5268ff30fd210dc8788dcd0e55000607f81890b62166c000803f003e12941d783e910ca003c03384e70af60c9c10c88b306bd003e00f83e901fe16c425286b301b600fc35080010c6603e400785f0803f00fc07f81890b6220fc00086a10bf2007c06a809515321ba403140958c664d9435981291bca1acc465825911221efc4dc8759229a13bc04a41298d664d9409440d5803e03fc2fc803f031216c42cd800101aa064c54c8b01024220b44b8401f81fe000431986a1007e007c0978a990dd213c4494412f8bf206242d8883f0d42219435993ed025d08661d58292825f1acc43286330253502412c88cb046e33042f887bf199a13bc3ac401f81fe17e40c485b10d42000431988cb007e035400f8a9900c72c040318970803f219435993ed003e502206ac38f022e399200fc01f107e096406a83b90eda16fc04c8437025103fe35080010c66232c01f93090bce1264037812f09ce15ec1d7832707da086407f80f700a20eac0ca822d051508661d780dd07520e4c1aa412f807e000403786a10c66179c24c930901ba232c13b812f01fe03dc0ca82d11692220c39482a7200a160c10c42d180021a843199309007e01bc06e82770bb215ca13bca990dd22d82097d30901ba00fc9b282770bb22d2409786b31bc909de9b29309007e3d0c35086670cde2d240bdc6af1bc901be35086330bce003e24e91c48003000425283e9001e16c4359806f01b73d442734095884a357a037c3e90b620624033c6b310ca33049f68094801f00fc00084a5001e139c21583e90d42019c31b87390bce3e548a6884880cf139c21583e9229a00fc06d85310ccd003e1f4843f094a0fec00787390ff20046656835e801f0fa421f84a5001e47bc1af874b0285000601f800100ce166c42185b1031217e4008806f03262a640908aad07da21b475f883d15061c441d5824b15e605ec1c481058236098a037c5b1020a176449440118bf2062441f806f05620bf43cb8abf00221efc62242378d662194a04869d2299019e00086370d4200fc39c85e701fe3e54033884910f6220c6d3841b05a22452033c6a1000218dc2f38f950e72019c3fc8237090e104a11bd35303674e2466092b480cf1a8400086370bce0cec39c86a90d961b1c00a84371106393424d80f704aa5072000c03f00ce00042d881890bf2064c54c8121155a21b4650872f1ed5064e9b282371be21acc3df84a7199a3792000c0670c7a00fc35080db260e0fac6d380010bde463422e8b190f7e08dc54c89d70dd22c045358121155a0d4c8d08221195225d2000c03f00ce4c1c6d380dd0366064c24f8000846f4d94660889308562a7a097c12f1516226c7c48a9e8003019c350803f00022a643748121046e2ab2000c03f0d42019c13b863d01b64d948a68df10002506425893fc84ef04bc13b4001807e1a845a4872124b20c9422e82770b4a37c43598cc11da2301c41e84a7199611f43df87171ad200043648a5284ef2a2c44d8a9f046f0fb494840db8d4200fc45b80db1b4e106c168887d122a17bc936840a81b706cc0d485ef1f2a0092033c63d007e0eec0078067107e06242fc82b101b60fac72687970a6600443df8cc104ed036e1588dd30ec61094152914d157e1f9c5794067807e18f400783bb0f021a843a584e50b32220c1f58e4d082a14cc13b88650df2109406d80dd1e86064c7f98a4d21e202cc19185e71f2a152c11b915f002a1c142a980670d5e1e5423e8e87071e1de40b98355126e1e842f14237884a1e0404d81bb046e3a1c1c7835510760f642f1cab115ae0a5c56943d990ca37c43598cc1180e) (ReplayFast.packedGroup 6 0x1c9c10488af030a1b2c42344f186763804438849107be13bc5f3820887bf21942cf8bdb11223e4c35b8274869f0d3c1ef407580022abc560945f118a330403a8ac5067a1fdc3fa84998d960052053c4250f7e1f1c3e6888b111e09e44688c09126e01d42788499135e2a6c97380a689e31c842728ad3156a12442ce84f089331e042338499156216fe2b58a4b133633c224cc59f0f2a143c32e80b11dc1029e24884f080eb2b0454e8ac506761c842338df11da2129c086827b070d00ce02280f900ea12642df88eb1126226443280a7006516fe43888eb1126219480680330d2213bc4d98ab1215626c42cc90a1072a314c543459994461ecc2c1c76f102913be8068833106212445a98b7d1f261a243d980291231126624c800128be224c44c8865014f1abc34885b7052619bc48b85230a56029c0c181851c9a0d0c1f09311002912660008aaf15822314a2f889919822b14357833d8d221c840379155041101be3fb87f5002a060c037867080eb03e4022800100ea0cf424c40a18872028219ec7c709de1de420d86c50b6e14cc897923f18260e8419e807e8a67219c01944ef8f9e1f3446882790be61f1c3df88710a6613bc1cf85310b060a5417d8a708a6323cc2988b4e89df23442f984ef13662a6c4338b4f0ae7167c2b58b331476115433e81970b9d14ce46885730a66219444a86af0b062ad40aa82948b07167c2488ee11f26009c597457391a217cc43884ef13662ad4390846710ca167c44a86af02aa29642b58947165e06849a3456b8b3e3aea277c939092213bc259c59f17b613c224cc04501f2000403a87c70f7e12640dd87790966152c54f8ad310ce3d4413181c71e6e2a2c284922f0b7a0c1412c8c6e8a971af46da85319ea200ca259c7790966119c3908ab4893300043e787cd0f8e1efc43882790e3e236c2988499073e0e841ca804b0a9612445ef454b956a29c4543851fa45e30d40ef82628933147c46884988a63000419d8531073e0e54299859f229a2ac45698a7515163b843908c41082203749b145338d22119c3908c530dd914c646888710932147e28f8ab08817219c20544b38ef206ec43884910a6231942ce8db519ca20c4259453190e226ec569872122aa082445d86c7031e10540be801501460abc8938a8a8a3f124449c88d1137613bc289c59f09e33e4c59744ef89222d3c4198b53201a3e4c344449998ca01de8508b2e80eb1f1c562807500ee2a742778499073e0e8423944ef9ea2219c3bc81c70b6e3cdc2848a8889331f3413c87b1136e2ccc93f894708e729cc17d8a5a80ef1efc3e38ac50e42119c43291551b521f3c3e6841b112a2344357815514b60e844db87b1128e2cbc2008c53151101d63e38ac50e4226dc3e687bf158245343488467153a219c6da827900ee22ec03a818f08e60e7c1d0839514e6296c0de8a8888e71ec451d40778e4201dc3ca90631f9a4d6c236c2531371119e8aa82090d961b1c8368014858f1b14104c69108da148c2958e4d00f209dc0be8fae81f303e43a48aa7157200045648045092223ac3df8209071e0e7c1d0839514fa299454982fb037a4bb44ca85230ff62dc2104c871000201143c080f9154e1d244338ab91592303c44a84670be60824163877903861a4414984550a46418c954420991d6219c55c88950f0221c421882e305d22bb40bb90a715260ccc5a4859b0b6e2d4432788190411119e4338ab91592303c4758491112a1e044388ad7132a428467286bd0d220824388814705c6426a07cc001008a119c212842f085a0cec700847306762ae456489cb10e2124407c8499093620c4419886516a612ce8068b7d1f260b244d0449b91222f5c2b09158893317cc5648491114e258c24c86c511e616dc448923f1066121a24ccac909220cec2cf8e7f0b0e45642538487023e18ac18f448786762b24532810720622a4a07ccac910e22b5c97690e519ca33047c9880b12d21a242998e4d01f201e2239c425067638046d48ac910e21efc4478e490f7e2ae43c085590116051c4be87111a0e2df41648ad70f7a39fc362814f04ed119e0008045090e2ae4564878110e212442398466890f0e7c1d0839514fa29945498411037a1a944414473957215643df878110e211cc2f9841b058e1efc16d87d905c60bb401b8aed08a605541f58a65076a29f4129874d0ed200543b1843905620282239cab909221e044388ad7132a42846728691041220c4388889515da1abc236852b1f9a333413b446d96de1c62233c893106220cc5a98f930411106e3bc82fd8d2201bc14942c7811625f468187bd201a39fc5a742099572272c5be8543058e289a0a3c1470fb50116000804508d20bf457d8ab715ea2a94563939f27e613fc4e384910816106c53d839f06260824209441b95aa124444989c707161b54209912f1825104e607929b169e234c2cf8e7f1f2628ea205c491181e4a6c2ce8db507bf3e4c13a43d98d22220a19bc6b5037f06fc67843238cfa4d1a17ec79f008a11a400088711602272c55c8aa715921d2444a84912572086c3d388eb0f521e143ea82e505fa167c3c88f930c110bf62f988eb0d5e11a434885b7169e19bc0dd81c7264e3cdc1e583cf1e060fac192836e85cb2b244e585d925da4e0c7c989a0808b01140a142938d8a1a442db866c808b00041728ac70526))) (q (q (ReplayFast.packedGroup 6 0x10fc25283fb0a4e01140088075084a10bc215842d09ce0cec7008da9069e314c1d7806f06be1f1c2cf886511660ca419584af189501d60088019087e1294022807506be1f1c06b88eb05fa139a06bc7c710ca224a03ac011003200041e9862d094a011403a853309ce035c1d78167020a15ea0b3c6910b6e1b1433781671e6d05562b7810b85f60ea2082c3af0b3e0bec81883a881af004400c8001087e0114284911104b229441d480d707d610645008d5316d615ba06bd111110636a43538231102501d6022801100320824037c72100020cec03782c700e23924068803722220f8c0aa8e4d082a042c033820680df10dc31487f509a214943a64011803210fc25283fb008a0fa403784250856139c03a8010819f20f41518b7c80eb1c8402d8cc10f7e1e547e680cf04f6386c182406f80320fec1f4843f094a004400c83e9094a453400c8001008a12941e9862d07d201bc03a857b000212941e983e900de1c8406b884301f63d5429583d681af0ebc1f48bf30752094c1d591f7020a0e12051c77d1342334a03ac3e900de139c39083d90832105c4ef88ba80df453402dc7210d220cf403786cb0d8e455445d8015082a05f41578eb50f3a14ac1a1403385f629aa00cc00100662b3c5808abf13ae01140e7805b155a01d4214842700322bcc4b580a711a22b74597844b1f262a642cf82828033016c03a8033155a00040e78acf16022afc4eb80450032035c2cf886d1dc23e4c06e80a31532048459780e5141641f200ccaad084e10a400081cf159e2c044eb8ee916d23e4c06e8435003101d6019805b155a00040e78acf16022afc4eb804500ea2bcc3888b7d014e2b7419c8c4b015612ac0fd831b13ae21c4277828309060a5c54c4339814e2b7438889d71022209c0bb84ab15320a0c18dc59f10da3e4c42f8b2e85071a444c48292814f029c46240758066016c5568001039e2b3c5808abf13ae01143c0807501ae167c4368ee11f2603740518a99024205dc1f68ca1165e0c3414183c681471c8455f83331692444412c8d5314a20c145418a6b0eba129c7a74075955a00040e78acf16022afc4eb8ee916d23e4c06e80190ad601d40bb816b095a288a03acacf155a3ba44368d090ad62d4433b8f9315ba1c844eb8a990a1244ac1e087b3165e11ec8bf87090166143c4668a0b095211aa00ccb01157e275c43880a3153214242de82591aa60c1400c405b800200cc0e78acf1602011402d83390e420f6c212807507be167c19d8209058e2a643cb8e4920620abc888831b14d501d61ed8001039e2b3c55f89d71dd22b745b48b511f2607c433b80750ad6314c54c86e90f662fcc59780e5095a1fbc5058a2312222df40f7835108b510d6256827487b700040e78abf086a0f6a19ccb01157e275c5798711189602ac3d987b116fa12ac19c8609043607ec4f18ee101ba1df48878a98886b000456789d707be167c7708f9304122a64597903101ca282c5358b7d05f640aa1efc6c506790f6e02d8001039e2b3c55f89d71dd22b745b48b511f26231433b8af300ea15ac6298a990dd21ecc5f98b2f01ca1fbc505891116fa0d4422a833703dd01d6037807480b700040e78acf157e1efc2ac805b084a392407c9111104e129c19d8c3d1c0229ac083834f1532167c818433988963e4c54c859f10b10a5e2258b2e81f30bbc56789d71dd22b747c981f104e9016e55f8001159e15643df81cf01f20a5c57987cb0f661ec4408880f104e392427584a7222230f453583a1214e11640f5805a852f000456787bf13ae1c84233859f1dc23e4c1048a990dd22cbc0728a0b10222df41a88452841310441e240f980022b3c55f8add01f22afc0008acf1dd22d4433b81cf1f262b742ac87bf13ae1e0439b80750ad60824042830d18a62a6437487b317e60f6c22c42098fbe260459740f995e6029e258882680eb1c848aa89d710e20cf405188bb0d961b1c54c841502fa52c400a4033806610b4215842f01f20114000887100ea17cc0538209153a2a6c248833907be035c5514209884a10bc216807504120cec7008da918a60d3c4328891052e2f6c35b8a870e3e23441ef839509162cbc0ba8ec6852f0cec7008da918a617cc43884f1058e139419c8296869f36a436285b7052619bc291817d00f10ce6248896b07be23cc2778890852f2a3c248844b07be028a104c001067638046d48c5315120e5414b82c704110a5e3d98aaf136e2b145f08bb901560a5c3d888d311a20df4317879308024462163c7f70fea186400a88030772049c64d4209867638046d48c5315121ecc4db85f31c920b1c8888865062e224440588d10d5e240c91f8a5b022a10d2053c04501f200cc03a842d085610bc00087bf0f8e1f3446880a7041226bc54d8aa30922144c06bc6c50d2216dc149866f1eaa2d2429580d68413000402280f9006610ac03a87bf0f8e1f340538e49222208243a58ab4841310b421788d1084a124419d8e0109660b1a053ca9d158a3924390833880eb10b4215842f084a0004053807504122a7c4d7834f1535082610485e313662ac42ce8cc10d2201bc55a8711172e510438f8c53150e0e540ba91b71d8e40342cc406f8fee1fd424c806e8bc721c424883df09de2244357833d09ca0d3c479896b15a50d3e248859d069d082672484f11562330419d84671c02) (ReplayFast.packedGroup 6 0xe84539821914b509ee21581e78d222812094c6910a961c8439b87bf0a661e0455387491ea2284c35782e302ee2a4c199837714fa2d241cf80858b7a1164666825903ce1d642bb84d880df01bc1f48085025209ea18dc7b3060109ee1d7800107a610fc293801b0022330402d835f0e220c6c1c98391075215bc87e8011003633041c7864100a20f7419c8391136233043c0827b106a0c7a19cc69105b6450400a86af0a52245c2dd8718863f022c13a8921080203b41ac8221048a310a13dd29b04f50c6e660805b06be167418d86bb171d0c6e3c085271982016c1af82bd106a13744d887b31d8e09d41868301900a160a15ec9b119824a6c602827b91a624dc38f87110b3a407441e82bf02ea091e245846b0a6e1462094c129010b01bc1f4843f003600443df87c70f9a1f3c1af872100b645546d48084817b0e441bb856e81131f3c3e68274810b1acc432835f0e4200041e9859d0ef205cc6298377075e15bc11383910a4e40744de8993116a18e203ac391044e4074123907280df09ec05e807500de006c00884dd057a26ec5458395060220c441a88651d8e016c569873d0156021404485610aaa2cbc44c8e93102a246c2249230810b02ac39e831b010a10bc44c81c308b20c4c597891b12a2091400584b8863702ac0bc91410d7e25b4597430193762244449929b136a10bc1808ad31cda02ac68e8793044e06b45d543018f661cdc02d859f062e234c453871f12ae12f4168883913263b1c4de80e50c5e1cc433c85d285a3167c41e8175091611ac39a864d21010af600884dd000216746328cc11362016c1688831106a403415e838f00fe1bb4732873d21fa310c2538599047a3e4c24087ec857b016c348800118ca167400884dd10e20af454790fd0b32063c8508f93084a120419d8e0100f20b962c885230aa10af62ce87b31d8e1c242cc89a112020af2168c9b10b3a191494d808b11a21c7c490895f165e01847c9858509163a4c396883d040605d46218a8e8407080c122427b80ea04a600d885910ca0cd444984251c0245b205ec07500de006c00884dd000226dc56080bd15120e543d98cc11362016c5f08ac50e7a02ac87e8129106a05e4216830d102a20143b8417991a20df43c98179223104a6448929b0bea04a205ec001158201d4660885880eb01bc00d80110f7e1f1c3e687cf00ea09ec05e403d914e03fc01e427b8f9a1f1c26e887104f620c441988651112222c02d8ad313863c1437690a10f663da480684230e12122c85a427b8f9e1f343e3827b15a6270c78286ed0b3a36d446881e183c22cba13dc7cf0f9a1f1c3df83bb0f021374390805b0b3e1de413c8937022626ec5458395203a0ddc53a8227137a264c45a88e282271de48a686b30b7d02f60008ac115122b141ca872100b621942d2901d0ef2022c490824706ee29cc40d907280eb01bc3e3801b10b2219419a8c53003236a43908e0115a610948a5406f80361e04000887113962b2456b92ed00ea2a4c1ca806f198226c402d8aed08a21c4439e932b025101be56b89cb0f0221c4037886508a101be56b8ceb139640746da806f15da1f6438882bf11a2202c38f883d2276240c1b9832b022501d605e807510b102f600092ed1592006c42c886515ae33ac3c08db500de2bb43ec88d3126e2b5c1dd8c5310b219dc3598995021202f43d0406f8f021cdc02d8147085a265200dc011003609ec03742a38b6e2c7a13dc27b24910a5e264884d006e249a13dc46904f61e7c552939f11d63d449f987bf0d5e081e264820684f72a9c13d88ea850729942a68a7c84f74e2426487bf154e3d443578207963e07ee666911080df492400d806f271207ec4758aa483f74e243cf815791d62a9a037c6630036004403792b500024adc2348c650c8a176494d8db507b223441f5879f165e4e7c850927f02ae1b52037d2b500024adc00d887115ea1d243d487a715ea1c4c55389cb0b3a11a444a883d0d7a1aec196832f11d601bc17241e3891630b20abc21914f50476475821914ad01be24587d51859006e924801100de189c000801b02ae050c95b90df072a139408e879f15d63134253833b0366298c61e811f222206d48e4831e83671ec43d988c710a220ec642411da712361c57a8aed023a26644318d71136a4cac12f8d1d085e1e4a0bec3290f25055e31384c90216050c95b90df1cca04743cf8a7b0f661ec4189822720e609cc11e804702ae1efc749857f0a0a120439a83bd0e2e1c543be41578ebe490c3b0873508fe055c3c7411d95ea29f443187a90e26089c4da89bd0e6a1ddc076878e8217132431382b30eda16e4092811c8037104419a801100de189c62988592116042c375801b2222331c30984790e55059e19a82d08217104419a8c5310b2422c375801b22222c7a037d2b5249201bc43880010286437c1ca92b702162ff42ce88710f3e1ecc3d881e102ce20d443286911342335c06041678c8a4a6c6da94a482172ff42ce8af510c61ea43d3901d03560784083c8630c122684359885c820b122c0ba40d789160cac0ba87770e3e02b60f890a080df01bc42c81b3249101d66608ad680df004442c924908220cd40008075015a1094037910c815b21944c5914b1fa101d63b681e280df041c51680ac808b3f740854019866a1044629830109450046000801907a6)) (q (ReplayFast.packedGroup 6 0x174a071c59f09ca2e8c35780c7010f2a3c1688075132629e44de80870e6240c453040c78676059c21c8437002a06d42c584c5023e0dec2be87ff083e0742060c01b00320bf443280110e42082419d806f0f7e3234163406f899233347a49111006e2c7a027c019009e0e541cf83a105062a4a027cb010022006c00c804f0a661d246078aa70a66000431385f30f023d4444986af0f7e081c576806f0ef244bc2db829308aa185c29592a9014738c4092406f91261f645648871169e234c49d8d0300cf15ac3de404f8032006c008800105fa219402785530d6e224444a8c5927da1efc2128aed1b060a5c0b3833b07721862027c04f00022b2400d801905fa167c43285f30022137444886af0d72224c212842d02ce0cec38f8a93174625540338aed0e22312c055883d1c1633e4101406789922c7c16381fa809f000400c801b0022137420d806715da1f64469871f11a224344aa841b15920bf42cf89cb0be615ac0278a7d05e601bc7c9867d0916173c07188cc80df272c037862f025607bc098404f91b62b2417e859f04be0bec0278a651e0201be3888ac913962c5c3178d03084a222c0b38487107a041454940678022006c00c87bf0f021cdc1048297028e2a4c53e82271db1006600d8011000201bc2528acf1dd200641c786e905220e845358641043201440de8af30d4a16443888b71090215442828521018d006600c806f00022c0456e8acf1dd2006c00880670146122408680f91d262a0c0608af30e222e5a07cc5550aae3da2060c4a51602275c10c8c3514d606cc54c40a3803601bc00c8067155a00045808add159e3ba44eb801109ba21c406081bb0852428407c8a8302762bcc62a87112882340c0898121153246dc1f6816b223240340514113874a2dc424084930c12217c436869105ca418a07cc313063503064eb84dd015a3b247c990a100ee2a642408425084e0c4c38f8a8311b648bc0278af31e02312c53584a70c8206f4028899e815b1ec42cc4067955a00045808add159e3ba44eb801119d602b457987cb00ce2a0c189807704ea10a422c81c3037d01de1f8909f08b5019e55680ad15e61c4456e8acf1dd2275c438806708524284681807702422a648db83ed02d640344d080c080ef1c441d28b710916124c304885f10da079a033c25f015a2bcc3e58add159e3ba467587bf13ae137438f88d111b601dc02780f909022cbc7648f01153229ac32081bd00a21a942c880670aa21414063c51d09b502b656e8acf1dd233ac3df89d70f0221c439b872106ee2a0c05687870fbe10a44c08076815b2b745678e5f15320ccc1898ee913ae109c1768f9d03d23b64850845921b60fac10d821f06d20dbc1d380dd14d62da466981330916124c3bb89a102da0cbc063401980de129400c86e9023a0a4200cc3bb00de00045808add159e3ba44eb801b0f02004426e811300322bcc62a8711172e1ecc0948a830626090418080ad03e104a656e8acf0f661c447748b970776275c26e887104be047454c805b025207c480682d90c5e182448e886f048a1ad4841806d19e229ac06e810d0c820eac7d9405b861a0b7c2008300803300045808acf13ae004426e805b003215ac0ab85990aa61ac42448f69021a15540388e93002a2a0c21c935882af06ec042813b289d006602d872100022b3c33e8cd3003203b454c411387762b745678ee913ae1e044388ceb02262bcc3e581571532216408e8a83062602140f8c8d10a7601da0abc7cb0e222b745678ee919d6275c3d9812905b2403413a860910de2044042412995ba2b3c77489d7236e407406b8c8b16d10476208820f27d5044e3df83bb094a275c3c088710e6e1c8402d83770ad62a0c18980850f0e0bbc1768ed9214249fc86d8227127902160f8833708b101be037811309ce021447540bd8e421db4129833f19b5021608983e900de006c21f87c706be1c843df84e7085600448a68691010a02f41d7831f08320ddc796856f073a0ea2042c43f09ce3d44357842b229a1f1c3df869100360d7c390843f00220ddc2bd856f0a120c4c042411380de00440898001023a055c09484dd00023194299945f11d6152c94d8c050b3a2a8c04588d10e2224844af873f03c320f413a820300c20be208ec11d025323ac54f411d8a661374a2f88eb0a9622444498aa7135e1aec21688d111ae257c59780610b0a3a4c40a8a6f009e1134780811c822701bc00d801102263a3c0008f270b3a319429987810a96379435986bb0d2204a43e387cf03c21bb41cf83a104ea29e45308f93037a120417241e18d761f3c468888f00ed04a62ce8aa715da34243ec871111a620f449b832f13de091c47141138f7e01bc00d801100021c840898ad7158204a41cf837714e904a654f842b0f9e1f344dd87bf0a6604a413c85730a6104a654f842b225e0ddc64041138a961cdc299801b0f02004426e800102521acc8a68f5108fa1d2454e87cd04f224dc0894129800231942a5801b0e421efc00881290f9a1f3c468827b068a0e5419c859d03c10ce61bb935a84f7152c0008011003604a43e787cd0d22319439087bf04f609d40c7831f00fe0864732431fa25622ea13dc01100360004094827b0a961f3c3e688d118ca0c7c542842b00ed0c7e348801b0f7e14242de8ccd094e3da44478a0484f7000454e827b073e) (ReplayFast.packedGroup 6 0x1dc273832707da036c72f80450add036e9d283af09ce0d7c38883e90b3a302a060c00f028501ce19d8934801f01cc0078011274a2a643748001159e275c3c0880d10e201dc556812107da3b2472f93db092e2a0c17d8add0f46289a05dc0690a760bbc06d4083916a25e2007c01100e603048e1853301764e943c0880d01061de40b8932b1ac605644698925023a10ac0d6800f011a05a20d6c32707da3fa46504169924a2f6c2cf92b10ad6340c41e8b33209218240b483ca823b167c9d288bf150a21f480e856b023905c69fe8aa3151e284c44982e302ed05ae05f87a082cf03ac8d086dd06b5030600880c700e502ee9d2878100022a241ca80c117c202ea060c001274a2a240608cbf1f362a7205dd1c30a662a74215832707da32847a88c0b1a063cdc1e38355044202ec32a819105b905560e580f280e700040398acf00222bec03b8469274a05520abc48b0eee23340b6867d076e3fd20aacaad0e26275c3748121153220f44da81338f4e1ea476489e30c110416195877708c503be11388690b3e1c4c865832906561ea439a81290eed01ce03b80ef00e60004082813302a904ee5698a610e8a1fc2099c59f10ca361c41e84e5027604cc5488327154904ce3e8813328b904ee57586ed0275055672a945e8277139443293fd02262a8a099c77910ca04cc09d8a07253d04ee3c88133825215ac11541298b3e19f49d6411d8cee36a443985cd0572122c3be40ef81060042039c0110002470c0418073020a0eb4406811d0252167c09988eb19761c4c3ea904101dd04ce7d08aa482530e2c03f877917b6167c234856b025210ac44987bf12921c3c605810b152104a63838a84823b11a44db8ac7153a2a24389842b28be1f4c3ea8c0b19423cdc11088e08227167c3bc856b0217342460788930e261f54503883d0e3e234c19788cd1666122c2298f93058a1822039c011020a020c8e18737101a042c08e8e65022610ac0398a84823b11a41298113084a4e7c2158713153e1acc67891b7021a2822089c59f229a2a2c7698c0b153d042e00080f9953a10ac07c4105a74a0042077c59f10ca2a447838a6d150e1e9c3c8883d09223b8447a895f1f2602e47d680ee80e710b4217859f10ca01cc56a86b3180e051c448407390ca1c4c03982270f521e9c4da873509161df43c740738e2610b42cf886514ea269c8db86b306561914039817281f3453456040c78fc21c843cb88bf10fa214c43f40c18e421f8445f807122aa36a44428e4d0b2a35043b3844681131c4c563408583061b2c33740838d222fd203bd1c30021013e19d91a3086e1fc201ec7cb17220c4c03b808511a2243401e83ef08b60b240f78273214a04cc39d913a807b1e8c3044033a1461dba00dc59f10ca1acc68c8f690c8a36d444a929b007900661c9839102a900460198001087e1294008801b003201bc1af87c7009e23ac273404f80de0d7c1e9843f05fa21942cf804f075e22cc3888329010606b4692408398860ca402ec8650ef2358c94d8792809f0cec03786270822059c06386291b5e1b340da8613023e0dec888837506d500ce02e804f0022006400d8001073e0e84046808300660a42041c06f01061f1c04488eb14de0bec52b408980de0222046c07f05f63992044c62702ce031c6d78437006e186c1c080f881070224530405d8022006c00c8001009e189c26e805d01062b3c0378af30182315462584a7011a038e2db86c50c25023611e87b318961c4455689d710da167c684883d02420cbc5288a6b011a19f41a483131d26155418040c18106004400d801900de2bcc02e8aad00022b3c02786270f7e0414436859f0f961c4455689d70be6038c684883d15320cbc06081bb021629ac4c782ff0889042e21481eb1825041634885b70d8a0a4c32589170c2e14ac043d1bb024901be03780870fee00da051c4c91371020e02e80110036006402780010a664a6c31385f309ba020c475889128be224c4d786af085e021c80d84a70ac2184c479871f04ea166c4aa867d1c161732043c06f0dee305a041c0010c4e1efc3e387cd00de2a8c2728f2727fa021c3bc808281130bec53c408795463d4435786910b6e0a4c12a86170a56028c782406f8e4201ba041c57304f10176008801b00320004027808713ae2b3c0418af300ba3154625823d094e03e454c80890676047c61e81b5071a472488840f98c4e059c08e80c714a210dc17b80531012162c285405d95e62b3c4eb82fd09ba1efc3e487cb018e2a643d980e3106a3b1c13a805d15062c943d880eb1725017612f82fb14d607ac075813f0ad60172071c7cb0e22167c4eb85f3107a26d419580c1036629ac17d8a8306262c941a581c0818f059c0638437006d03063e4859f056e05c413a88e30cfa122c32c81910ba5020e0438001159e275c008801b0032013c26487210412042c54c8a83044e41cc11e876101064d44044c1b314d5021e00d801905fa0044000804f0f020304272886525360c5c3bc88d112be1c7c5d188d30be613740448891112610940b380e30b3e021c38881e11885021e2cf86af12aa2e8c2f984bd010d038e272871f12aa2e8c5f08ac515121cfc62681791c163494101408989ca0c5c432929b0ef21c7c4aa88d3126e17cc26e87bf0f8e3c9c25e859f01c60224030867d0cb2195c0c885170916)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4441e93dd21fa343c245817526561c7a044c00100822a5c4d58a99151e022406b81bd02562dfc13641bd951e2a1c9588bb916fa01fc0008081152e32dc3dc82c9135620340de825f142e12343178b37125e44bc13e41bd8002020452a8a97150e12444d58a6d037a087c7608fad0786257c36285b711a244bc27040d79532010454780890002189c54792b1153226ac54b80d7023e04cc04087bb1a3a1de42468b3681af189c10480d701ab166c2cf80e30266130406a40d780022a6452a86270b2e2a3c9588a9701ae097c181807f010220f468e8cb70f724d3c0d784810a1a140c02384a7188e1c743c994431e4a22520d7c73505920c4206bc001010229549588a97107a2a3c68e87b90c4e17cc4d581c114da4d3c3dd8609166e25440dd912f023a08243f280d70ad239e43bb40d78b9a19ec0a785b7026603567aa8124811300040408a9713562a2c0d78f0d13b202bc01a4041811208b404483d3075e010406a8001010218ac21e811f1ae604ca06ac08907a60ebc06a80d7040d083e3dd87b90ef9081e3f08001010210f4641867b01f5035e06a808907d209ec25240d582860226040804101aa00bc41188a5015222e406b8089153a0c9c7b592771581035e06b80d5800203545668acf151201041078005153a08741038ac0843b2a241ca8cbf025609ec557800101022b3454487bb136e29cc40d87b91bfe4d840018609145e439405788d081db020411389b50f7611bc3dc89bd0c121ddc2f040d584ba0e5402080ed043a03541498283000a087414982071536405ca138e14850700040408abd136a0a0a149c7e10ece1c0c47888a88507000454090511c662df476d86f12046150c165877c84af0204057862281db03b412b80d5008201143f0812b16fe03ea12bc0ed04ba03540408d7304ad03b6000825d072a03545838adb0002274c3c0880d197e2a04828827b157a38cc5be80ed20661e8c1658a2684f71f84390825716ae391212ec001152e26ac06a804102562dfc12e826d8d8a16dc91f425d80022a5c4d5812b16fe09563f0825701f7230c0a784d301f6333412a42578fc21c843b28e451382130c12c80fb04ab16f45a440d584120e54020825503a600045838af907160352099c6c50b6e185a06ac0810002274c3158a81026603bc55586c50b6e035212ac1d3000208240208adb15f213e49b8800101be0004040822b048e44c40678abc848f0eac33a422b800202044e98a8120a203bc86587a70f520ca40d587351342172c0d08cfa843b4d443b28ee518e2095a020c041114a083c06bc02f01522294411859f03a6000404084f91cfa2aaa020c04101ae0f4c1d4821d05ce0fec1d78cbf227a15ba10ec0d70285083e000926882cf19b4295827682931b1415140d78002010406b8149159a1e940028ac7040e2a720a4c3ad029232fc1038167000a182a103c7e10e4232fc3a59155222208ec12c82d482cf0004534932f157905261d6821d03a60522050c0a10c110526040800113a62be45349131073603ac0998aab0ba21d5c2cd86c50129035e0008041075a17cc39b880d152e2a2452a8a8709221ee41048cbf0e421f8453681bd1d823eb4253855512be26e47a48ccd12a2319c25f845d02490286075806d13c617442ef820e80830004020843d075e0f4c1d48403072603ac0a18cbf19f615ba020c00100fe268c06b8cbf077202840a48acf14b62b3440d84030f76010489a894306a61ee455783290e121bc446641498102035c0508cbf00fe091c23781491dd229ac2018166829301fc65f82470772268c0a480418fc21c843b28e45138241642618259059e03ec0208387084a2c32050c00101021f843908cbf00fe268c54b8a991512295454581af14da08ac3dd848d1b6a191499e86230eca391450b82db1382130c52282cf04b20fac050942681af0004103821d24d2074c000808100fe268c56d8af909f229a49b891c127ba191441e80eb203a17ec24980d7020e10b48504247800229a482893dd01d61e3a103c001010201fc4d18a9715222a645448a8b0f7636d43228b348293000404094b708de07044d1820702921eec03d8991044e18240578c0726c22342115c001010252dc5448a5515162a1c53681bd0f72276424884a7095217dc4dc81a30a29087600092ce841f020441e934f06520cac3bb420980021282040c001010104ce38989b50266302a103cfdb044e2cfa0fdceb7144d07c6319850c83cf16dc77d41e185fe097452841d18cee19ba0e0d4490d5506fe17583b4837b29545368d99150d06be544859d151504a62cf8e0281b704a45ed886901b505c63d98169825205a480e8105107905a641c856b092e407438a800f8efa06bc1ab4001801e05c44119297043a23f419381691b0e1bd4234802f000220f42cf92b682bb1b4c773815d243d00f638885670e6a1ecc0198775007a3a4a0b8c4f7001d05a637985dd0ffa0572090c71113c6286c4bb873509261ef208ec2f3043e2df206dc26d0f521c4c4da89e3107a0cac3bb85d1069a4ae2063c5a30b4218240d1895113c62df417940c1927a1d5493a40a393e62154492947480ef1c848888259199a028c3ac860f186a0c12014c42f085a09d2013c02b004e00a41de89aa808b2ff44dd4011829e03ec5a4400f8002004400784a507a603049d283af018e) (ReplayFast.packedGroup 6 0x2de00080110006170c4e98aff1502414412483bb016e05a408240b7810201842a085430a6e1cd41de88370e2e1c54866865b121202dc466416980022a0415c87a91a06436c11d8af9084a08f416a87210fc226e46f585fe820b0004040877913a6041409d8401206633ec1a98735017206440cb883b065221d422a865908c210b435b8c2c82770004040877913a6289c3048a07253e1e42082c00113a6048c082412f8eca165c0f84123833e06841ad410592321a2a075cb9b024631c2008c001152e1ebc0008a93152e0a3c00840c5801e281c660401180022a5c549800303a61e943f080c50b620042062c08115262a6439b877901062a1c0078a8b0bf2187c356864b002a0b6c0388a1308562a12041c7e10e4201ee2cb87650599003e04085a5229a330405790e505de051a001c0010006003c303405d81021942027c001209d003e00080031b92000c007805d005e208c1ca86e301020004017859f009d0176000904f072a139402e87af01021eec580813b15d901760008081209e0e5427289b5131a2bfc5838af1111a02ac449879f0e224cac68e842f057a23cc0bc805d04be020a027c17115fd003e027807b072a003a03dc04f0002000c57f879f15f20004001839515fe1ecc4e981b30f6229a403d806f07160a0a03dc001010226d44e98adb26e205a414581aa809f0004001904e8083020427e40338102167432280330616095a007c7bb001e009c020400f9072003a020c081025d003e41b87170e2a01ec0074003800601041e983af009e0fec01880c4819f020441e40c580020d7c388843d0a4e033c0628b7d044203ac11481c881d71a142ea40c5819e167c2ce83e90d8a166c07583a9018a3a92027c04100060d7c1e983af009e04140e0859b0b3a167c1f486270d8a3a940bdc393075104161af8001068e0cac194871107a610f439a810500020204237843c809f000c02083d306be013c0bd41c993c62f520bdc001087a1eec0008081087a1ee41d7817b0a4e07042d185a10e1226d446641c1810222ca0bdc08108dd04163dd8776809f00041af8711087a0ebc41d804e81cb020499540db923e232470982eb13dd013e04089b5107a1eec237810480070004020804f159a2f8406d817b15120e540008081101a26dc5448acd158a2abc0258ac1000a2a743d28ac71a3a1eec3dc81b7166e06f42cd8cc71ea61c9c05980e50f12000a0dec081107a407419580e4836f02043a984090d8a16dc43c803f03a10396032860912c623542c384850956138a025c081196e34743dd84b10142169c2d48c47107603b459b88d10a72180c07288d70736012a076c0810d7a22540e48db681b700040278041158a2f845668a8901da036c0bdcd35159d036e0008acd09ba26dc00287a50f721eec54e8ac702f6166c41d80e503622b043138cc71ea61c9c059812501b616ac09941b18b4e16a406d417b80022b344db87a5158e001454e80a11582189c0bd85b701c604cc7a9946682f700040408acd196e26dc3dd87b90ea603be0ac860881db0e5454440e5810210246fa887881b70194304894f11aa12540bd40a1810232dc68e87bb107a4074057832b13de2cdc300851b1466089c1cc9134809f010402788a51046036c0e980011b0e00bc2cf8abd2262028206dc04f114a074c06d40df8cf60ad45bf40db8002165c027802f0b3e22e4452882315f2036c367862728de1c2c33b81b1190a19cc0778a690a9e2a04028858c81b7000402780d7114a2be42cb80411b0e00bc2cf88b910462b6c115889f20823b9c36c8aaa81af000406f40d5807e19ba044c5b70d8a189c2cb870528f219ba027c80d0082022402780db01ae1c4406a84e5037a020423789b5203a22741cd8b8d03a60bec52c40d793862ad424880d7106e1c5c38a820f1dc1036e000880d13a62af48988af10e22035e5be8227044208a4050883b171a278c03088d712be285488b81a11be6012a06ac0d501ae1c44040846f09ca06f480e859d171a2ac206bc08115a6270c55a859d092211bc5a88ee10d0603940508a0b036d03560009371157a44c457880cf8e22028604080ce809f010404480a101ae03541ca80db15e61c4404089d7000a26d43dc87bb08de2ab430489e3107a0cac3bb804f2595036e0408395008213943dd80ed01b604ee38887b91a3a287a06dc5f3025604ec53c40d580022c1c57880810e220e544da80d5107a167c36281e681ab02043888d1d0c82035408f87790265035e04483950082035c04080db13ae2bcc388812f936a06f206dc081136a13943dd80db0e2206f206dc08115a64cf43228a1e81af000406f808100020104578871115b64dc458380a1011226d441e90fd015e0356041825f025e259a041c0010e22274c540905101050286044804101ae00040e080d500fe139405040d580022034534800101022bc41cd87110c4e17cc26e8d1d01b61e0406a800101020e6c4da871101d6274c41e8b170ba20cac245817511c625ec48e89531c16311c4b9820319f60b2c3de40db80020e5c57c84a701b6038a06bc00101ae070658389d714d60e6c05040d781ae020423784e50f7602841cd889b14c2167478680af166d028604087bb08de26d40de883710721c4403d8cf5014229820dec0810f7611bc3dc84f30c11035e000808113a629a49b88af115b6)) (q (ReplayFast.packedGroup 6 0x2a5c4e987790e3e022c2d6892b107a01d4195851b095e062455e40a181021c4468e80e51b6a012a036c0010e22274c194822100da125c1a98735033a0aaa025c0810e220afc28d4021800202045788b0713a64ca457c83971122224c25386af039a27cc49b802115b6325c48340218102347438f8ba31982090c15f401f8262007c00880030b8613943dd802115e62a0c38882270f721ebc20187ad05a60d4c091861f0c6620ec4748add157e2e440de4021803e04c400887bb09ca008400185c3009634843d780e50f7229f41138d4d03220312025c0110f7613940028003026a012c0508a6f036e100c02e80408143187c343404b81021ee43888d1d01ca20343dd85c30326089c34386371bfe0104025878914b9012e388804b036202820c9c0810f7629d46da8d4d166e234437384e8826b29e41608d4c82630004010801f0022000c82789ab15324ac454787b90f7632dc0988a85026a2a2c2fc861f03120644346882e832302040ac91690c110626000861f0676192c40f87e5002a10dc15783e1012238b470c813302d314b43cc413581022a1454c8d1d0f7626ac6da8b37031e101c4ee8879084a19dc340833b0b6200fc031902900f104c6040801f153200449588a8f1a3a32dc3dd89ab0776509c215805d13ba2c4a05bc08110760cbc05789ef114e234c6f8895d0b92238a010c1d3003f0004040801115e21c44583905115022a5c4e980030b862eac0728d1d0042007c57f898d18963074621889108be07344bc8178803f0204000878115e22a048288bab0a821c4468e80e5152e170c406801f155602dc6da877915b617e4082c68d0d8a035205bc8a712fe1ef41ff830f026217ec05b813504e5007e00089d3003e07ea010c00101022bc45d585410e222c1c68e80e513a64ca41cb8af91122224c7cc87a90f3e073415f810511e5004601087af00422034008818902d1009e000802715f106260008003254e16d439087f306ee064c0c48fcc82d300044068823150241443cf8af90e421fcc0a99073047a35243ac8305098e0456800906d02a100860108011104600140e988a50e421fcc55388cf0f2e03440a883d116b90086000801110462bfc45284f90041009e82088968043000457f88a5112e000457f88a515f200bc82085a500422b6a00fc3f71d7d0046000801f24a2007c3d78081003e009c008800302d213740c88c0502290646000868d0b622b6c64b86c50d2d0456040868d02e21e042d8811482d302040008003004e1a3400f85b100222af40a48adb180a05c43c08115a53636d4045892b02d201d6000808115564e840d64027803e1ebc0008081003e01d418b801100062af401381710f664a6c3bc871f11a624040c885f9192e000456d872113a6094c1c5864b14d238e43b08115094e123c31741918b4a1acc66085fd0f7e129c236417180023c2203ac01f0f5e000403a876d000618cc00f817115f21c840c88adb0bf21ab42648f1c832333043df837682e3000466e89a90d5e3fc203ac01f0f5e009e0008081003e0c5c008873713a62a0494d87790e3e23445d1837d107601d200fc001004e007c5808171160d007e00f800115fe004400180270b621a340028e37154e05a604280e79186354203dc001254d007e03d828f0022009c03d825f02ee000c2d8868d010a31c400f80e702d1007e65f87670c66165c7ad85b10d1a021463888f1030a007a0bbc00115564e8419383ed11d63d440bb805d05c62cec49690fb062905a63b389490cc223c43918fcd10ad01ee0008081004e004400185c300f62bfc4e58a7d044e100c43c87bb0f72031203dc027000601ec0a480e78d8a187c073415380020922073c68d0d5101ee0b8800115b600040408db500220924001868d02d2054c000824920a2000c19d807b01cd054e3f088c3029e01c4724849904ed039e0009051157a1bc4124833b13a6000c27c8af90e6a1e9c24080e70c6e17c406e835706562c9a073c00101022af48288a8113a60ee453483790472039c11e88e5191d01ee000815309021cd438784f90fc201ea0a9c7650c66165c7ad812f0be2014c0a9880701ed05c600185b103a61c843f0814f0d31031609188e8804f000401380c5160e0a3c58040c5818a009c0088005051e02043dd875313962a9c50787791c6e1ee4212842d00e218bc46982530676154c35b838d002a2244093856307f1046656b80f1810216943598cc1180e02bc23e8146818b009c008800300022bfc3b387370ef203c4062817115b617e464b80eb157a064435786130232185c2538a69021a32bc09d85410a7a138a0c8c0810ece224444a87bf084a19844a488f10c960b8491640c58a860312075c7670c66165c7ad82b301d60a5a0b8c5a50d661e0c50140f180021ea465f8af8818b000457f825f027610040cd845512b610b44968cbf0f222be205bc05f04460c3c6bf835b08b60cac0f788f701e101a62d280c500d24532013c0110006009c0408001160e2a0c3dd89d70f721d4c384822708060b4c81983530e6a05d42428633157d02c63bc8791140e10b470e4027802202dc04087b90f7600143a980270eaa18bc3048931121e24142018a0f0ef2109421688d30aa61adc448855f016229bc4ad833b03de04ac80483b902de186432e85a514e902c6040822719f60d4c058883b0cb9) (ReplayFast.packedGroup 6 0x1a8c10b432b872a01ca046c0ed08c90066039808d075e00640a1408d811a01ca170c3fd0d0250ba046c08d06550b4e11c914d02f1004e21c801285930b240c941278676192c09384391dee4442120ca43009209047ce874280d301a43d5409b81361b44325812709a90b260cb81791a0a05f2128c6af1f750856128949283cb017447941dda1e2005436581f3023607920c4c597042901ae2db86c5115619b4035852b0c3a049c4a5812482ef065c0be817904ba2f0c0db40958dae0252039c011045a004412481770e6e00440d883af094a203400284e7000601cc1f481430f4a03c41a44073867616bc30f86ad00e6192c3148619002a0b846b283b882ef0044252852703620ebc3068005068e06241f4835f09ce000c1a486b30f821a04031853e81a306c433b87c080970eac19d8003009610e408d81f31d0e495416481dd01a22074382404b8fca05dc724801500961e541698f951281012e393804a85a745542d942178b2e1dcc0288217053e395c8de41d787d20d242d284a50d660d7c16981d70c660d2a169d18b0d3e0b4c18e82a90f7e20ac3cc87970b1e1c9c29641d787d20d242d286b306be075c1a5cc8707f5075e2cb877320f21c340eb87e510490d262d8868d03490d1e0088142834b021401f88ab108d062600881b1075e001427380030b5e187c0a18189198e02440d243438c3e16bc32587e502ee00dc2658015120e15c45b7433f8d72191a0abc7a509fd0206040815682270204089410b8102042a07fc08101fd0cf604084128193020424d40018002032219cc00106f10cde00086428657000433541658002059201dc001007508060408200826f020409b432981023012193c081077d071600081c4864b000464b431f8102342218dc00127850c5600092fe805b0204016431180020e5a187c08113b100e60008038861b00047e2430b81022d3a182c0811a3902be04080ae860700048cc430181023daa17ec00113190bee0408db485f3020494d42f381021912177c0811bc9084e000821285d702044e642e58102432a16fc0010fc50b76000863485b3020438e42d3800218c2168c00121750b3e040847c859b00043ab42c980023ea2163c00122610b1600093708583000427c42bf800217a215ec00118910ade00093408567000469d42ab8002472a151c00129390a5e0008dc8852702049f6428b8102120a141c08109f509ee000836684ef00048fc42738102277212ec001265109260008606848b00049ce42438002344211dc081276508e600093a08457000498742298102284a113c0812199088e04091b6844302044ff421d81021232107c081180d08260408bfe840f02044fb4205810233d20fdc0811e1907e60408c0e83e3000463b41ef810230720f3c00113a50766040889083a3020444941c9800215d20e0c0810cb906f604083c8836f000457c41b3810222520d8c001087906b60008a968357000453441a780022b320cec00115fd065e0008af083270004583417d80022af20bcc00115b505d604083ce82df02041e6415381020f1a09ac08116c503de0008420819b0004540407580022aaa031c7bb0df5016e2d8868d0cd9012e07b8592804f1b5c010c5290a01007e34a8062802302040088003003e00bc411802100ea139401387530f5e03343dd805912421ee4384804b02de469456b404b8806089c5d582d306a618cc0ba84851571009e00080810006004400f8823004201d42728711005e2bfc09a80270d9e16bc30f8bd10c26129c6968c4b12e63e9c3e4842503be46946f684cb1556069c0fc88e11cf9009e040800104be2bfc3d984e50e2200bc56d85a51cfa20f4013901d15560c9421d814d1dce05fc6ee8881118a1cfc62481bb096e016c025414d88764e1c876413580022bfc4118003150241440a9907317564a9c11e8481184e10ec19d8b5503b20e341dc814d023617c444086eb11590336002901080eb007c45281d3003e22e40018011104600842a48001114a1c440178adb0b4a009a010c00115e234840008d3515e1007e008801f04be008403a84e51a421ebc0918b0080eb0004010801f0022000c03a84e5026a2a6400292cf0f5a2ab433b81790b6200fc042866f0fca1b1c066801482f302043dc8005155a100c38887bb04be1d4c02c8709124205bc56e85f90c3e0b4c11085ad107a0d344b7864b068205de3f280cc82df020438885a5203a20f40ba84b5188e25cc1224135901a04c612f8123810203943dc87bb01aa44bc21789dd0b1209f206ac0810e22347407280410116101c498820510f1031607287b901431eec0c84075804200445798011151e270c00185c3000a1e943dd8d4d15462bac3dc867700ea16c44748085007e018c0c787e50cde22f403c86c710822f3c814407580222a3c406800301422b4c30f80810f76270c3dc87530fde242c02c89870e1218bc20190330f4a00141698221161a16b402e842d107a360419581750d6e01d2050c7a501e101d604088911ece05bc0b985110cb901b6040806d07fa43da036c0810f761c4468e87b9166e23b48b24021800202040088af10e222c1c54b89d3003e097c00180e51a3a00840368aff131a30746218891039a05f40bc406d80021e0454b89d3101a01b40508adb0bf201d434686c501aa05da03ac08100021e043888d1d01ca))) (q (q (ReplayFast.packedGroup 6 0x17946d988450e9e20a2088c0030c660ccc2cb876501261c9412c8281239e160438284571b75017e0018253074a1512023c00306661d941238101074e201c4fe403da49a1faa00bc175002e065c01e831b02fa017c0d58179008e00bc2d2813d033a156c087811117220b640cb81170a3500f600b805f02ea05e4023802f027a06740cb807503ce137401e81ab005e1b940178197033a2e442d280030c66065c0f38711063e033c1978117019a146c1d2818b13de3bb40ca81e907d6290208bc003032e1c4419981e70626045c3008c4712e6043411e88d1071a10941b24117896a27bc30191228213000c31983a5022e062c1b68eed0329017e00b8197008e00bc0ba81790b4a017c0be855b021a000c0cb82bf06660e9c5d4405f802e05d40bc813d008e065c03a819d03ce00bc26e8189007b069c06c8b910b4a1c44084831f04460cbc01e805f07e23e4c0f480808313000c3208017032e135c697821b04562eac24081b882eb05640234169841a2a9a00bc7af01b204f4023802f15da2a9c0b48711065a0c0400b8ad682df000c31b81011a5e505c2f8822b08e2127a0b4c0d9005e0a0c340867f09ca221c5768aa70e221eec3d280590c121c2400b89870b5a2b5c0678b91065e089446a415981b2005a09fc9cb16fe2b22090c121034d04f614c80468243167c1fa40f389622e44142824081b72dfc52d40b7836a30ca022c045136d019e6ae8002808f019c02381e7032e01d40c981790e223d4447582d30d5e097402d81a7058a017605b822280b7000c2d8868d00b614ac2918d2b2319011e033805d15e6275c56e8aad0e222fbc2a187af0f4a1eec0238ee9159e0c7c3428b9700c618244c182250515011e02e8af30e221eec55687a503a61ebc5f7854300ce2b744eb804700b216945c88681130e033c18f82250c12031619788d4808f000c2e187af16022bcc3dd85430cee2b744eb85b111d2505c455818f04e6067c0cd84e914d6109409f8139060e011c08680c5157e12c40248c47150608f41c140c58006505c04985970c660654394931920422cf440b827680bb01744e18aa327fa0fcc22a80db00c6081c229406d97de04cc06d87bb229a098202ec0670e2213943dd8cb7060a01b402e8a9f25ce2a7410e825680db1c441828cb70f761394062805d80da017400c804101b710ac139405d87e610ac02e8530818b000c2e18711060a32dc3dd84e50f72019c54f80f305f6064438f80410b62253420387c10cee067c274819b282e295c09f877f04d2099c39a93f905e102de18f871121fa0cbc0578b170862036c0f180b68127000c319861080d71a141fe87c080cf03140cb8093032601d411c827b032e23ac12e8e1303de3d4438883050862069c681806b02b225dc033406b81b2065c68181a703ce17cc13688f3010e01ac0d581eb038e072c0be8677027a0a8c5a88049107604840fe8174818b024c0628acf155a2fbc0e987af0cee19ec580815784da022403540c5812603144e18aa327fa2b14099c3f317de09cc34187bb1ea223ac02e8cc308a503162f9871109ca32dc18280c500da074c09982ef07e60792099c06d018f021c6ba806a810f16dc313864b01c604cc3f284c50982021a062c0d90e220c1465b87bb09ca1ee404985f3153a03cc0c88a17043a09b40d9830b0e121d540638a5703d6072c4aa80cf0272047405c88e6812705bc04980cd00ea055c0b680030356187c2d781970e22064c0f38eed01ca0c1406b871f018a20347a888eb0d5e1efc12e86130c2e129c3a0823f0b5a033c197860308ba04940b48a4302f905a63948ecb032903160c9819705fa312c92f81d88127000c0b784e50b5e187c77685f30c96055c0b680c515e62ab45418a6b0f5e1c443dd8b0117de074c33b86810cfe1f9491085e70e12019424089631756087c2d680cf065e068c22e8093046e161c7608abf032a127440f82a702d103160b684e5033213940628aa282db187c2d785f30d1a05b4910416f82de065c0c980030e220c1403a84310c3e16bc776817b04be4fac1f5823901ee01740f78453057233620bdc003046608bc8c5866882df16bc30f818902f6036412f84e503322bcc38887bb07e62fbc33b86810cfe179c24087350eea0cb418f81fd0ca605ba0ccc3f317de10ac22984550d0219fc681862f040d062612f80f282f7097c07980030b5e187c34685e7282e1b140bd87af00b62c040448f9482f717cc1f98f5100ba23ac21584530aca08420b6c6c50c96216a0abc00303c2135a079c2b7154626bc556880d024503661a28002809f087417c8256802319fc340860902da03ca001c0d90006013c1ca801081e7248c11d40058b6e1b14349800511610366001824881af10cc19f407f8f6e012403f81990f82066c0cf877e80ff0ca402487b500fe18bc13c88d31c3a08240df407f8d7a01fa068c55d0dbd01fe79281b280e73ee4025c0851156005200cc6bd0866191a002c5b71145000e0398003000a01cc06b8003051e3992002c0d90fc2050a001c0730006229441183950285000e03f83af00e605ec03f81b102ae01fc00c8073075e0e442b78003031218dc0d8860d000a139c0eb80d1009501fe039807f00e60e7c732812b06562a640d6801915162a3c406800303122a1c25880ed011a1aec65b80f2831318dc0c48773053e) (ReplayFast.packedGroup 6 0x45aa052c0030666021c007838f014a518c74e82ff14a228946d282592222047c5f18116814b1b6c0014069810e1cdc40681cf008a0b845bf8ac1155e01a40374087801e0e3c04394630522026c87c807901be003c0718c650149038e1cf8a78814b003c0fd839f05f6039453988d3061e018a04cc39f14e501e60018333020234bc26b863713fa08ac16b83030416481403c816f0b6207d42cb83850e0a02646d2409b80060ccc0f082ff131e047c3158d6b06d200dc22281d523c2185c30d80fd0456026c27a81f10c09021e0018333001e097c043819703260e840d587c3083a15340d3817d02f20c6c0fd80ed22761c440034087801e044c04380a5024a061c00783a1008a297452d87bb025d029600180870226097c406812b083a04cc07180c5014904ce06c804515462bcc5628ad327fa0fcc47587bb0f721674179830f0a96360418f818d05d20cbc0a940e381c62b7455f8ee9159e12c44e88711190e2e5c4b9815481c70364072800f071e1c443dc830501c610ac1f98f51026604ec5608531043a12440e381af037904ee2a5827082671eec0228aaf156204be187854b0081038e0018a9d25ce2a6c2488b70810f000c007854d030e044c04384e50742036a043c00301b2003c2a681250be6097c043829503a60e840728a5708e61c4424887b91ea210ac1f9821d177206bc47981c70379021e04386270daa50c407141138006003c19987c3030e04941c7810b02260e8414e41138006003c1c7810b06661f0c12f868d0222044c14a412587422982089c80d001e0e840728a5714ba00640fd82708223000c0c583330f8618cc3088eed049608bc0ca831d0519042e001818b06661f0c30f864b1dda05ec1b480f7063a0a34125824f0681037e1cf80cc81af0fac3e040c581be2b145608aaf0d66023205ec1b301be1acc560409d95060e8c535407780061ffc0da40178f760102007c00f0312005a036c003005e1694129922f186a110c08692010c02129c4dc8242801f000c007819300ea01b40ce809d02fa3f0c00b8737018a0c5c0b880d70116248416988eb1ea21efc3578077017a48fc06681ab06261332062c017001e01b40ce809d02fa064c03a81e702e206e40d382c7047223ac7a8840b0f7e05e405e80cd062611640e1833c817b000c1d28253186a0e2c3b480550a8e049204ec00f00da06740c9817100ea3f0c0f38017017a033411c8f51062607e422c90a7038609d2036c80d001e064c03a81e7002e1cdc11c806d02fa23ac3df80c5034e0b1c04e8e7f01ae167c0898f93036e08a439082ed05c6252422980cd058604ea04ec017001e01d40c9823900da05f406281a71ea223ac40681e7021605e416282fb1dc2037404e8003001e064c0bc82fb00ea23ac0be8239002e1cdc3c080fb045203341848ed91f3a114c10d804907d606ac1d383708217000c3df817d0be609b40d5805501f203343b383a50cc248bc61a82150ea2077c91640f98092510c7ce830a818b000c0078075032601b47a886af002e031416985af0c3e241c2678c1904fd0316001800f00ea05f47a886af0b62016c34682c1282e0154001800f0b621a34a0b81ab00ea23ac0db87d5047207e47a8880d03ce005c0b6817905f6234c06280cd0092290c65c85f5063e0d8c06740c580061d9c13583a506320662036c00f032608e400b806d229a0eb40bc406d801e064c11c8075002e01b40d38149058a05240bc82fb03ce044404ec1b7162e042a036c047002d013e3ea81d08023167412b400f83a6005c008800e80770bd4001401181b20ab2007c0111f16005c008806d0e6e1e0402782830cee19ec04e803b0f5e2ae40078ad6813b26dc04e403b800616bc30f85d71f6e00ec2f34011809e1e0403680170e6e20344528147002204bc0524011828e2294027878100da03e44eb8aad157e2b745f783f30b4a1eec18f80110e2a12142548f6f0c9a11aa008c6810cfe1824062801081f32294036804f028e03e44068781002e1cdc0df8bef01ae19dc33f816f053a268c0788a7508560fcc09941bf9536003c54f4147914a013c03681bf039e051c64a8ace828f013c03681bf039e20343c080170e6e2fbc06b867b10ee517c2158f5108a615941718146839f2a6c04f8a9c837f01b400b8175800616bc3f087210c3e1ab43258861099e38ec13f413383f21eec52240a5959e073c0528adc80df2abc567800f1581013e037802f002e1c840ba81b9008a04cc5568aa7153a2a7c97387bb009d04ce7c580450f5e2b243a48132837316c40d64175800616dc6ae40fb8a3e000a037c0170fc201bc03680fa822f000c4c78a5104b230cc07a931481f332fc00b406f8006005c2db87e10e42053c6d0406d81b2005c22081d300da05d408b8017050601bc07c406d822e06e40ba9011008a1ebc08b8b0115ae1d2403640bd80060e9405e41b98292005a0bac117002e06e40df924902ea17620dfc017037201bc3c0811702331cdc3d78119160106e600b85b103a606b628480028333188407b418981b2110204ecacf013a2a720bac003066649345d7413d800616f41178e50813b237c5644099813a0264324412f81e203e462741038006462c081807881f319ec07c8ace822f005c0e9811180be020a023c00300be0ccc2cb87650c66011c029812f0eb60f94088918b0bb6)) (q (ReplayFast.packedGroup 6 0x2bc07e8103012a01bc02f800d03260084058808f038a038c3df8cc102f100860008097023500763d7801d00420142011c0970e421fcc1d940218002025c08d8020803b00040ad8022801b025c01c816508760e1c06988811c9205fca2a90f1001a06a400e4051801e04ac09f4023801e000404b807b0046014401c8b5508760e1c06988811c92370439394548043000401080a480a301cc011800f00f60574000809705563e2c02886b3015e07643df8e49007202c2039c15d001e00bc02f82ab052e3e2c632859d05e6087417d80350f6e0be43114035806a2bb2011c00f0002025c08d8dbf00f6008c028c00f1b7e057409580510555008e011815d001e000415580730cee1a3c3498cd3018a03740964073802e16f4039415d8c56003c00080970072038c74e811f0296004c61980370b8e186c41f828681b3025c03d80050552025406c84a282b7056c00780e781ce01ea0adc43901a5036639488d8801f0004054800e8007078400140c181b203020aac0d9035d010e021800282a718ec001414f9226000a0a5c2ff0005051e13f8002828b2d64001400d801a000a0a0c611000504ee6958002826715b4001412f974a000a096cd270005046e3e18002822f036427641138ef6000a083c78d0005040e69780028203153400140fd89ae000a07dc98f000503de7768002816b036405a40d381a6000a07acf1b000503b6917800281c7294400140d781b224f2062d0d5000502f606c8932816f036419840b193fa000a057c1010005027e1b4800281330dac0014097866a000a04ac40d000501be207800280db0d840014069845e000a022c3a5000500e61d3800280470ec4001400f808a003c0c980690046015c0d3817d058e04ac01c8779059a0374036862b02f20bcc8a686b31da210b478b8a328073069c13682c502f22d447c98038809b000c2db82ff0129008e0078069008a037c0668023032500e60f380010cee01d40db87a70f52041a011c4dd034e04ac00083bb0046021c0cb82c502f20394388820f015e234438f8b17019e235c026803900de3b4405f8a32807303640bc81a703ce00e467280b90916180c47781ff04dd01be0cb80e511a624e44928001077619dc34480750342066c0db825d08b63e6415d885480d3000c00780450326040403480570c6e017c036c003074e0584086811f1da205e2034c02100010176562877900b9017e001868d0b62505a007c06d008a203400780a500be2afc04f8ace80bf000c052812b000202c402f873700d21f041f580970f4a0f14037405f800602941d38001066a02640f0805e8163000c05283a700020cd433d86810cfe020c4db87370f761824058806f14a2047c17f801304b2394c63340a580060e9c0008335020218dc26b8d2f13fa28b416b918b0be23e5464e81d280db003c022812b0002008c010808700da02660958083056a2dfc3e080bd158a1014217805c810f000c1d3833514a23a7408f8013016d020e33d867f136e29cc56287bb29160642010c00309ae34bc16b840f0205003e00081d3007e003c0ee85bd0d8e0082040c08303a5008e011800280eb003c2de81a480bb101c02040238eca008c096843901a50116000805d00ea064c0358003066a1f0c0d3859f0a9a01140bc86b3048901d6001805d0256000419a87c300d601b40018001066a1f0c095854d008a0312036c9d716fe2b3a034c59f00d1017602e819300d60004012826d008a05da035c41d0005017600081d3004b000c19a8f1b007e003c34985bd004a012c2918c7e808b000c1d887671c3630d4011837e801f000c01f800e802f000c117814a801f0ac47d7872911fe4352000c05d002e00bc02280010f5e05a2000c00300ba011400780010666518c1c7818b0f4a0a0c36a8677007638b44898d2b0456463202ec001001e0e840d5405198ca2dfa000c017005e003c00080df00a2017404c867b050501760018001001e0ccc00b838f0202135c69789fd0462023c18180f72406050461f863702de3b9c34d4051801e0174000c0030256005c19987c30a9a0004028806b034e06740be8179014e01b40cb406b810e005a028c0030a9a0ccc3e18001002e00bc094800f071e22940358d8703a6069c1638b708003000c19987c3002e00bc2a6812902ba04ac007838f0ed60144000864107ba02940f38075034e06740bc8197063e036438880cf065e00bc3d8807b0f6637b40c680151f26162c24080810a0a129c4b940a58006005c00083330f8604ac043c02f0f5e04fa035c52f000501a62e6802b16fd017e06b836880bb005c452830c808b34d400bc00f00be005c06f839f1ee5005e007801700be00661d08212802f000c02f801700460e2c10c8253245e30d42128a250d821d84269933b08ee0064022805d00ea069c0be81790326102c0ce405d81f6074a00cc00309ae34bc1818144802f000c00c805f056e0a5c2a68017055500661908002802f319418a859d002e00640cb401780d6005a00cc71100b9005e27282f3003218fc00b8aec80bf000c007838f010e029402f946300f2037c011812b05220ccc071806903a61f8445088dd04c607cc08d838902b609640a780f481c7000c0118333071e1d94320812d100e07cc08d815f01ea130c75c830c80bf000c199876700be094c9178c35144a3a6c0ef85070046) (q (ReplayFast.packedGroup 6 0x740b2800b032609740ec86af0d6605e41928959062100760058197001e0b040db8001077600bc0c9825d03b202ac0728311060a384c0e680a2801f0044007800b114a064c3c080010776065c38880e5060a1de4469880b126e0074066802502f21694359914d1da2033c05f80b70f42088410f853517550076452800f0326000407a918b003a05e416486b30526024a00ec3430001002e0e980330016007401787810059002e000801d0016008c0e940339a6a00760e9801d00661e04016801d0002002c0738071030610e45a5884f07d616f43e08677009500d6390809700d2093430a40338066074a008c001012e0044390800d028a0ac412c8965054a0b540368762806700cc0008097001600443c0801d0232002a019c1b90015007600e81d280573edc097861f0b5e03dc356800d0002192c4308c23002a07dc2678e53104210dc0a382eb1b75007e2d880671fc604bc39181850b890076406800b0e6e00343c0802b003e518c4d18035003a036c5678a7301e21eec56082e7155e00cc340803a80671ee402480630e12258447c8fad016a1ccc5b3844f040d00ae000800b0fc200ac04b80110e4205140c08ccc80571c843f0915523163924049401f997e002a007c001001e007a008c7210b5e3f8c0a2400b83a600ac008802f0f0200b4005801102b20034a3184e50f0200ac000802f110e014c04b83bb0f5e0acc3dd8aed0e2201644c38ad7087616945c88e2d019e08940198117017e02cc3008dd3094e4b0c3a380c480673e6410f8ed90fb900ae69a80118022074a00cc089105d00463c08019002200ac016c01d052d00ae008800d0032084c3c0802b05563e2c14285a500020eec37c8ed10d6637c4107842d021e05cc07f8221126e145c030867f064d00ae00880258b5e0092008c00d0032002c01582ab005a0a5ca318f8b001a084c005830f09ca00445768a790f6e01fc0194011861e03943dd8010805b00647c580191a420064005800d00560aac00082fb0b621394a31868d00960abc16d81fb11a21ee43dd802d0c1200ee20387c0805b16c42e1800d0426000404b87b90f761ebc47480d5031e07b4139819f084a1dfc1f082d1012a0652015c01901b2000200cc7810016003400c802b006a04a401d801d136e296c5628a7315821ee40168136807700340058acf1506275c5798a6b013a2b7433d8ce519a61c44249848b01d203840d1835d21062e4403188d2806b0004013c03f00ea009c349402b80321e0400584e5005600b43e082cb003a0174567402d81063642015c001007e0014013c09505524f0200cc0010032002c00f8781101a0034a31805f09ca014c04b80350f820b2c1f58407005618cc013918b0552128c1f3870f107e1c9c394814f020e032c10d8dd10bd900ae015802c806b000400c800b003e1e04406800d28c6017c27280530cee19fc013802d01ca0282016c00d150629ac56e80f3157d00ae3bc8040804f18cc2cb81411c921f949128578803f025c2d8801f007e03149e08a2d02a5006600085af0032009630f80f70b5e00040068021812e3d540218e2d028d00662d781048017074c005802f0f02006400ec59f0cf600041dd87c10b9a101c202802b21fe150403287ef12ba242c113846101a1006600c800b114a36fa005c1d30032008400582ab052e009433d801c804b0a5c187859d09ca1f047c587a305960bec1078a17002200d43e78e1c803b000400b85bd008a19dc0b386af009633c421b824f1b85002e00c802109ca1e0412f880d003a003c00684e500020eec094867b21fe440c02f80db043a10142e680e10a8200b403287ef00160b64102895d12161b7c2b080248043003401084e50426006414b8001012e01140098fb9002a154c06c867b0b3e440c7c0934f05963e2c2a087790c1200d417c88d0803b003400e8a5a80430084406801904be00340008097008a139406d801d21fe440c06e83eb01310076567801d1589009628b82888043000401f85b7012e011400990f1004e005200cc7af0031006e0008097008a00ec5aa843b029a1c3c11e817f0f7e1cfa00cc1d3003205644528ad715da0004006804516aa042411e8fbe8033097c006801b003100761d081228037006c0e9800d000203d4010838f003a061c09283a114ba1acc04680250529008600d81d30f020084026805f95a603c4579404d8036008427281d300021e042e1825f001a0eec0988add14d616943dd87b90e2201645c88285019e261c05d822504e6018c384815511a6253424a84b112e500968c581108043074c00ec0010b5e025c0228017198e0244393814f070e04ec03e401b83a6097c006800f00332bb47c580191396048a007c02500010036007801d033a079c00083bb00f600840d3804d001a167c0c9805f01be033418b831305f21de44688b2f0cfa429c5a88425003603ec0bc405f803a0004007800d032604040bc86b3066e06cc028c42501d9013600e800f00f600840d3819d03ce04ac017819300a2037c066831305f201340bc82c505e60bec38f88d111b62cbc7c984910e664bd2028c01d005e064c007807b0042069c0ce81e704be01340bc82c505e60bec17c871f11a22e8c5978f93058e1cb410c80cf05fa065c10180aa809b00bc01c801d001e000404b804d1d3a065c21282de8043000401c801d012e) (ReplayFast.packedGroup 6 0x600041244003801200040028003028632fc04080310002002400283d31aaa00040a1800704aa000a003c0010b6e050c0d68002800b00041168001094a000c39b880d000a0fa4006878101e206e2002c0010006011c0ba81428007000411680010006003c1af800107d2129466080090fae1f6400387c1080e0012003c0090d020016000800900160fa403182fb11a5000e000835f094a003c002856f00060f4c00580090cf61ee4a4587bb002603ba001c00f0006001c30f85af01ee00040a185af00410016000800f0006001c0028343028500160028010802700ec00440058c4e025c02281271f720012008c00100120f4c33d859f0021000e0008007094a0404000862b012e0d7c04380390296047c07d81130006015c01b81630c3636bc04f81f5094e071448f84fe801f001c000800e800f000425284e70856004c1f4914d0002004c003856f09ce00342528019002e0f4a009c001001200541af80070ade139c1f9801307a6440c00080230019004e00084a500260b74005800929161eec340867f01dd005600080070ade00e400a807907a6006600084e705ba0004004800b06be12943dc83e929161eec342862f004a1af435d88d2802b00e404d40078002002400c80070036139c0068045027a007401286af003e01541ea8d75008a22ac336866f0a5651e46778821004e527c00a401f8002007c3b98597008a04f4455866d0cde14ac677802723fa0052013c04503b611d43e2402580023d44252402382ae007e33b82dc803b000400480190036139c063800c8037002400083d3192a139a003c00100320f4c25284e706be04041f480010b3a04ac12f806b07f612c40fd8f510d7a1c4400386008033000427384a50856006400d914d07d1006e022810a80330004273800d094a005e7a886af00b5004e346861f0031004600083d316a20fea007c027028500360008142801700042934009800206c2002c07700290006006800b03560e84004807b0022001400087f30e42003c2a98114801f002c00781a7000a00240ce800d035600bc2b580110002004c00b83bb0f6606740f3860901ae23444a382db084a0542009c00d035600bc0008097210617040bc4011801201ec005800f000a00240ce800d0356069c0cb802f002e079c009801102f22e4405380ad0f9609d200bc59f0645004e0ac8004802300bc00681ab000206ec841888102f21b3c5a64009800202a4002c00b000a090c005800f034e00340d58005036e1e9c0f387a90012182407480170b3e0042004c80d003a004c0058193001e069c00281b70012281c46881d90d7603240bc83ad02f9005e006880d0036014c00580cd0026003c0d381ab0742000404b8f0103da03a4024813902fa04343b281490b2e05e4162801721423e4c18384250902137c859838c803b002c00d80cd002600340d583a103261de421782fb03a206cc0bc80f9029205f200dc0130016064c00781a7001a06ac00281b700121e9c1d081e700020eec12f805103f206cc3d4801b11a224b430481ed04f9006e0f381eb03964d2c06040138016064c00781a7001a06ac00281b700121e9c16081e700020eec0cb831104ba232418292a31c2627cc0e6892500261ea47cc89eb0536279c0748855026a19342e740138016003c00282c10326065c18281b700124a8c70981cd0116248418889f3126e232412e820302420802004c42d009d0016005800f034e00340d5819303ce00240ce82f9000a1de42cf831711a20c8c59740118cfa173a002c001012e002c00681ab001e069c1d080090022064c0ce82f903ce004c0668313000a05e417982fb11a22cbc00bc1ed213a116a002c721000a025415488c10ec5004e39080010326014401a81d1036616f43df86af02ce1a4c04a82a90f2a19949e04011833a064c0f381970e22310c18282df047a109401481ed01d2326409c40098f02002c00781a7001a06ac1d0819303ce000440680270b3e15ac00480f1032e05e439087e105ce05f41638f93002203347a78fad094e25843b082650c5d00460058009197e065a004c00b001e069c00681ab0002009c2b5859f03261de43c083a107761c4407283050116229c46980cf1242255c4ae801302f20044066811d017a167c00480b9017e030c28b85cf059a04e40e086770c4e165c128401380020eec8a6816b1da1004612f8001012e01147dc80170406004c01b9111188e1f9400a84a70b1e08d430e400f801e01ec008800f00f6002c007801d0002007c011800f00360bdc0068053001603340cb819d057a3a4c253831b0afe18cc2854023812e38b4613843b0f7e377472486eb0dde04ca00dc00f00f6002c007801d032e006c00fd1a5000100760cb819d0002064c17e81c903de313462181d9084a08f43578243003a05e418d86330d66003400085b10d1a0214a0585ea803b025c048838c801f00040078165001a002c00f801d0e6e003c0db8001012e0eec0c987790046033401281790b4a1acc8a68e671bde0b9410782cf02e6109408680bf114e03fc1c680bd12ae12ec11e821f09ba0ce2012c00b03260074356861f0b5e000401e864b005631c400a918b04b610dc150402383261d9c028914d03a205e419287bf217a03ac4788146803f007400780010d1a007a00ec00f0002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h50 h52 h54 h58 h59 h64 h91 h112 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2853,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1493 32),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z292 7),(R (R Z3207 u122 122) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z990,Z4046,Z990,Z990⟩,Z1693,Z2339⟩,⟨⟨Z463,Z3425,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1842,(R u112 Z2480 112)⟩,⟨⟨Z619,Z3818,Z619,Z619⟩,(R u91 Z1365 91),Z2017,Z2700⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z854 50),Z3982,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1531 u96 96),Z2251⟩,⟨⟨Z315,Z3247,Z315,Z315⟩,⟨Z1032,Z4081,Z1032,Z1032⟩,(R Z1743 u114 114),(R u112 Z2367 112)⟩,⟨⟨(R u91 Z512 91),Z3505,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1213 u96 96),Z1884,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1394 32),(R u57 Z2072 57),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z4006,Z905,Z905⟩,(R u91 Z1578 91),(R u112 Z2267 112)⟩,⟨⟨(R u1 Z383 1),(R u112 Z3307 112),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z4113,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1774,(R Z2406 u48 48)⟩,⟨⟨Z554,Z3606,Z554,Z554⟩,(R u121 Z1260 121),(R u54 (R u6 Z1924 6) 54),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3922,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,Z2112,Z2807⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3112 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4026,Z952,Z952⟩,(R u1 Z1647 1),Z2306⟩,⟨⟨Z425,Z3375,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4135,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1806,Z2425⟩,⟨⟨Z577,Z3690,Z577,Z577⟩,Z1306,(R u7 Z1976 7),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),Z2156,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2857,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z3970,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1500,Z2205⟩,⟨⟨(R u7 Z297 7),Z3225,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z996,Z4052,Z996,Z996⟩,(R u50 Z1699 50),(R Z2353 u48 48)⟩,⟨⟨Z472,Z3445,Z472,Z472⟩,(R u32 Z1168 32),Z1849,(R u112 Z2485 112)⟩,⟨⟨(R Z628 u69 69),Z3825,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1372 91) u123 123),Z2038,Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2908 u118 118),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u50 Z863 50),Z3988,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u32 Z1537 32),(R u112 Z2255 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3260 u123 123) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1748,Z2372⟩,⟨⟨Z522,Z3522,Z522,Z522⟩,(R u57 Z1225 57),Z1892,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z3906,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1405 91),(R u57 Z2080 57),(R u54 (R u50 Z2760 50) 54)⟩⟩,⟨⟨⟨Z161,Z3095,Z161,Z161⟩,⟨Z925,Z4010,Z925,Z925⟩,(R u32 Z1589 32),Z2276⟩,⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4119,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1780,(R u112 Z2411 112)⟩,⟨⟨Z561,Z3632,Z561,Z561⟩,Z1274,(R u70 Z1940 70),Z2626⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u157 157),Z2126,Z2812⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3122 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4030,Z963,Z963⟩,(R u1 Z1655 1),Z2317⟩,⟨⟨Z434,Z3382,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u112 Z2463 112)⟩,⟨⟨Z590,Z3746,Z590,Z590⟩,(R Z1317 u122 122),(R u71 Z1988 71),Z2681⟩,⟨⟨(R u32 Z742 32),Z3946,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1480 u125 125),Z2165,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z2863 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3974,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2214⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z4058,Z1001,Z1001⟩,(R u50 Z1707 50),(R u112 Z2358 112)⟩,⟨⟨Z481,Z3472,Z481,Z481⟩,(R u32 Z1178 32),Z1863,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u6 Z638 6),Z3868,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1386 32),(R u112 Z2048 112),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2923 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z876,Z3994,Z876,Z876⟩,Z1549,Z2259⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3292,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4103,Z1048,Z1048⟩,Z1754,Z2393⟩,⟨⟨Z530,Z3550,Z530,Z530⟩,(R Z1237 u27 27),(R Z1904 u69 69),(R u50 Z2551 50)⟩,⟨⟨(R u70 Z674 70),Z3912,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R u121 Z2096 121),(R u54 (R u50 Z2765 50) 54)⟩⟩,⟨⟨⟨Z187,(R (R Z3099 u122 122) u123 123),Z187,Z187⟩,⟨Z931,Z4014,Z931,Z931⟩,(R u32 Z1601 32),Z2281⟩,⟨⟨(R u65 Z405 65),Z3323,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,(R u112 Z2415 112)⟩,⟨⟨Z566,Z3642,Z566,Z566⟩,Z1286,(R Z1952 u118 118),Z2633⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2817⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3158,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4036,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u65 Z1675 65),(R Z2326 u125 125)⟩,⟨⟨Z443,Z3388,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1829,(R u112 Z2468 112)⟩,⟨⟨(R Z602 u5 5),Z3754,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2691⟩,⟨⟨(R u112 Z769 112),Z3952,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1484 32),(R Z2169 u122 122),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2891,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3978,Z840,Z840⟩,Z1526,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,Z1721,Z2362⟩,⟨⟨Z504,Z3495,Z504,Z504⟩,Z1193,(R Z1876 u5 5),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z647 6),Z3898,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,Z2060,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z896 u114 114),Z3998,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u91 Z1572 91),Z2263⟩,⟨⟨(R u1 Z376 1),(R u112 Z3298 112),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4109,Z1057,Z1057⟩,Z1768,Z2398⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3559,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1252 121),(R u6 Z1918 6),Z2606⟩,⟨⟨Z682,Z3918,Z682,Z682⟩,(R Z1427 u96 96),(R u121 Z2104 121),(R u54 (R u50 Z2770 50) 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3104 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z939 91),Z4020,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2299 u173 173)⟩,⟨⟨(R u65 Z412 65),Z3352,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1105 u118 118),Z4129,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1797,Z2420⟩,⟨⟨Z572,Z3661,Z572,Z572⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2147,Z2824⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z983,Z4042,Z983,Z983⟩,(R u65 Z1682 65),Z2334⟩,⟨⟨Z454,Z3415,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1835,(R u112 Z2473 112)⟩,⟨⟨Z612,Z3811,Z612,Z612⟩,(R u91 Z1353 91),(R u71 Z2003 71),(R Z2695 u114 114)⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,Z1488,Z2185,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3967,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1494 32),(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z294 7),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z992,Z4047,Z992,Z992⟩,Z1695,Z2346⟩,⟨⟨Z466,Z3427,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1846,(R u112 Z2482 112)⟩,⟨⟨Z622,Z3820,Z622,Z622⟩,(R u91 Z1369 91),Z2023,(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z35,Z2903,Z35,Z35⟩,⟨Z856,Z3983,Z856,Z856⟩,(R Z1533 u96 96),Z2252⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3257,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4084,Z1034,Z1034⟩,(R Z1744 u114 114),(R u112 Z2368 112)⟩,⟨⟨Z513,Z3517,Z513,Z513⟩,(R Z1214 u96 96),Z1886,(R u121 Z2528 121)⟩,⟨⟨(R Z656 u142 142),Z3903,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1395,(R u57 Z2074 57),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z4007,Z911,Z911⟩,(R u91 Z1579 91),(R u112 Z2268 112)⟩,⟨⟨(R u1 Z385 1),(R Z3312 u96 96),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,(R Z2407 u48 48)⟩,⟨⟨Z556,Z3610,Z556,Z556⟩,(R u121 Z1261 121),(R u54 (R u6 Z1925 6) 54),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3927,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1440,Z2117,Z2808⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3116 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z4027,Z953,Z953⟩,(R u1 Z1649 1),Z2309⟩,⟨⟨Z428,Z3376,Z428,Z428⟩,⟨(R u7 Z1120 7),Z4136,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2427⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,Z1307,(R u7 Z1977 7),Z2678⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2158,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3971,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,Z2207⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3226,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4053,Z998,Z998⟩,(R u50 Z1701 50),(R Z2355 u48 48)⟩,⟨⟨Z473,Z3446,Z473,Z473⟩,Z1170,Z1850,(R u112 Z2486 112)⟩,⟨⟨(R Z630 u69 69),Z3854,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R u91 Z1373 91) u123 123),(R u112 Z2042 112),(R Z2726 u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2909 u118 118),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3991,Z866,Z866⟩,(R u32 Z1538 32),(R u112 Z2256 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4088,Z1041,Z1041⟩,Z1749,Z2374⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,(R u57 Z1226 57),Z1895,(R Z2537 u114 114)⟩,⟨⟨(R u70 Z668 70),Z3907,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1409 91),(R u57 Z2081 57),(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z162,Z3096,Z162,Z162⟩,⟨(R u91 Z926 91),Z4011,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u32 Z1590 32),Z2277⟩,⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4120,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1783,(R u112 Z2412 112)⟩,⟨⟨Z562,Z3633,Z562,Z562⟩,Z1275,(R u70 Z1944 70),Z2627⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u157 157),Z2135,Z2813⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3123 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u148 148),Z4031,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1661 u161 161),Z2320⟩,⟨⟨Z437,Z3384,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u112 Z2464 112)⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,(R Z1318 u122 122),(R u71 Z1991 71),Z2682⟩,⟨⟨(R u32 Z745 32),Z3947,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,(R Z2166 u122 122),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3975,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z4059,Z1002,Z1002⟩,(R u50 Z1710 50),(R u112 Z2359 112)⟩,⟨⟨(R Z495 u27 27),Z3475,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u32 Z1181 32),Z1869,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u6 Z641 6),Z3895,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1387 32),Z2049,Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2924 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3995,Z882,Z882⟩,Z1550,(R u112 Z2260 112)⟩,⟨⟨Z368,(R u112 Z3293 112),Z368,Z368⟩,⟨(R Z1051 u69 69),Z4104,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1758,Z2394⟩,⟨⟨Z532,Z3553,Z532,Z532⟩,(R u121 (R u91 Z1246 91) 121),Z1905,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u70 Z676 70),Z3915,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R u121 Z2098 121),(R u54 (R u50 Z2766 50) 54)⟩⟩,⟨⟨⟨Z188,(R (R Z3100 u122 122) u123 123),Z188,Z188⟩,⟨(R u91 Z933 91),Z4015,(R u91 Z933 91),(R u91 Z933 91)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2283⟩,⟨⟨(R u65 Z408 65),Z3327,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4126,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1794,(R u112 Z2416 112)⟩,⟨⟨Z567,Z3644,Z567,Z567⟩,(R (R Z1291 u58 58) u154 154),Z1958,Z2636⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R (R Z2142 u58 58) u170 170),Z2820⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u54 Z3166 54),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4037,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u65 Z1676 65),(R Z2327 u125 125)⟩,⟨⟨Z446,Z3390,Z446,Z446⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1831,(R u112 Z2469 112)⟩,⟨⟨(R Z605 u5 5),Z3756,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u91 Z1349 91),(R u71 Z1999 71),Z2692⟩,⟨⟨(R u112 Z772 112),Z3955,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1485 32),Z2170,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2892,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3979,Z845,Z845⟩,(R Z1528 u96 96),(R Z2221 u123 123)⟩,⟨⟨(R u71 Z312 71),(R (R Z3237 u59 59) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4078,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2363⟩,⟨⟨(R u91 Z506 91),Z3498,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1196,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z648 6),Z3899,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,Z2064,(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z897 u114 114),Z4003,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u91 Z1573 91),Z2264⟩,⟨⟨(R u1 Z377 1),Z3301,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4110,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1769,Z2399⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3560,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1920 6),Z2613⟩,⟨⟨Z686,Z3919,Z686,Z686⟩,Z1428,(R u121 Z2106 121),(R u54 (R u50 Z2771 50) 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3106 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z942 91),Z4021,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R Z2301 u173 173)⟩,⟨⟨Z417,Z3353,Z417,Z417⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,Z1798,Z2421⟩,⟨⟨Z574,Z3663,Z574,Z574⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),Z2643⟩,⟨⟨(R u71 Z726 71),Z3939,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,Z2148,Z2829⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3200,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4043,Z986,Z986⟩,(R u65 Z1684 65),Z2335⟩,⟨⟨Z457,Z3417,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4161,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1837,(R u112 Z2475 112)⟩,⟨⟨Z613,Z3813,Z613,Z613⟩,(R u91 Z1354 91),(R u71 Z2004 71),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z795 1),Z3959,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2188,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2855,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z809 1),Z3968,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1496 32),Z2198⟩,⟨⟨(R u7 Z295 7),(R (R Z3210 u118 118) u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z994,Z4049,Z994,Z994⟩,(R u50 Z1696 50),Z2348⟩,⟨⟨Z468,Z3441,Z468,Z468⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,Z1847,(R u112 Z2483 112)⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,(R (R u91 Z1370 91) u123 123),(R Z2033 u48 48),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2906 u118 118),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 Z858 50),Z3984,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1534,Z2253⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4085,Z1035,Z1035⟩,(R Z1745 u114 114),(R u112 Z2369 112)⟩,⟨⟨(R u91 Z516 91),Z3519,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1216,Z1889,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z661 70),Z3904,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1403 91),(R u57 Z2076 57),(R u54 (R u50 Z2758 50) 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z4008,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1584 u96 96),Z2269⟩,⟨⟨(R u1 Z386 1),Z3317,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4117,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1777,(R u112 Z2409 112)⟩,⟨⟨Z557,Z3611,Z557,Z557⟩,Z1269,(R u70 Z1935 70),Z2623⟩,⟨⟨(R u7 Z700 7),Z3928,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1449 u157 157),Z2122,Z2809⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3117 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4028,Z954,Z954⟩,(R u1 Z1650 1),Z2311⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4137,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1821 u44 44) u164 164),Z2434⟩,⟨⟨Z579,Z3742,Z579,Z579⟩,Z1312,(R u7 Z1978 7),Z2679⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,(R Z1478 u125 125),Z2161,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3972,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2209⟩,⟨⟨(R u71 Z301 71),Z3227,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z4054,Z999,Z999⟩,Z1704,(R u112 Z2356 112)⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,(R u32 Z1172 32),Z1851,(R u112 Z2487 112)⟩,⟨⟨(R Z631 u69 69),Z3865,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 Z1374 91) u123 123),Z2043,Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2910,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3992,Z872,Z872⟩,(R u32 Z1543 32),Z2257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4089,Z1043,Z1043⟩,Z1751,Z2380⟩,⟨⟨Z528,Z3545,Z528,Z528⟩,(R u57 Z1234 57),(R Z1900 u69 69),(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u70 Z670 70),Z3908,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1410 91),(R u57 Z2083 57),(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z163,Z3097,Z163,Z163⟩,⟨Z928,Z4012,Z928,Z928⟩,(R u32 Z1592 32),Z2278⟩,⟨⟨(R u65 Z402 65),Z3321,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,(R u112 Z2413 112)⟩,⟨⟨Z563,Z3635,Z563,Z563⟩,Z1277,(R u70 Z1946 70),Z2630⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2814⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3124 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4032,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u65 Z1670 65),(R Z2323 u125 125)⟩,⟨⟨Z440,Z3385,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4154,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1826,(R u112 Z2466 112)⟩,⟨⟨Z599,Z3750,Z599,Z599⟩,(R Z1319 u122 122),(R u71 Z1993 71),Z2683⟩,⟨⟨(R u32 Z751 32),Z3948,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),(R Z2167 u122 122),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z834 65),Z3976,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2218⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,Z1715,Z2360⟩,⟨⟨(R Z500 u27 27),Z3488,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1186,(R Z1874 u5 5),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u6 Z642 6),Z3896,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1388 32),(R u112 Z2051 112),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨Z88,(R u57 Z2925 57),Z88,Z88⟩,⟨(R Z894 u114 114),Z3996,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1560 u27 27),(R u112 Z2261 112)⟩,⟨⟨(R u1 Z370 1),Z3295,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4107,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2395⟩,⟨⟨Z538,Z3555,Z538,Z538⟩,(R u121 Z1249 121),(R u6 Z1912 6),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3916,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R u121 Z2100 121),(R u54 Z2767 54)⟩⟩,⟨⟨⟨Z189,(R (R Z3101 u122 122) u123 123),Z189,Z189⟩,⟨(R u91 Z935 91),Z4016,(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2289⟩,⟨⟨(R u65 Z409 65),Z3328,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z4127,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1795,(R u112 Z2418 112)⟩,⟨⟨Z569,Z3645,Z569,Z569⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2639⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2821⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u54 Z3167 54),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4038,Z981,Z981⟩,(R u65 Z1679 65),(R Z2328 u125 125)⟩,⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4158,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1832,(R u112 Z2471 112)⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,(R u91 Z1350 91),(R u71 Z2000 71),Z2693⟩,⟨⟨(R u112 Z778 112),Z3956,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1486,Z2181,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2893,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3980,Z847,Z847⟩,(R Z1529 u96 96),(R Z2222 u123 123)⟩,⟨⟨(R u71 Z313 71),Z3245,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4079,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1730,Z2365⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,Z1202,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1392 32),(R u57 Z2067 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4004,Z898,Z898⟩,Z1575,Z2265⟩,⟨⟨(R u1 Z379 1),(R u112 Z3302 112),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4111,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1771,Z2401⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3602,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 (R u91 Z1257 91) 121),(R u54 (R u6 Z1921 6) 54),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3920,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1429,(R u121 Z2107 121),(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3110 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z4022,Z947,Z947⟩,Z1640,(R Z2302 u173 173)⟩,⟨⟨Z421,Z3372,Z421,Z421⟩,⟨(R u7 Z1113 7),Z4131,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1799,Z2422⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,Z1296,(R u7 Z1973 7),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2150,Z2830⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z987,Z4044,Z987,Z987⟩,(R u65 Z1685 65),Z2336⟩,⟨⟨Z459,Z3422,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1839,(R u112 Z2477 112)⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,(R u91 Z1356 91),Z2005,(R Z2697 u114 114)⟩,⟨⟨(R u1 Z798 1),Z3960,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2856,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3969,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1497 32),Z2203⟩,⟨⟨(R u7 Z296 7),Z3211,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z4051,Z995,Z995⟩,Z1698,(R Z2351 u48 48)⟩,⟨⟨Z469,Z3443,Z469,Z469⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,Z1848,(R u112 Z2484 112)⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1371 91) u123 123),(R Z2035 u48 48),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2907 u118 118),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u50 Z860 50),Z3987,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u32 Z1536 32),(R u112 Z2254 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3259 u123 123) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4086,Z1037,Z1037⟩,Z1746,(R u112 Z2371 112)⟩,⟨⟨(R u91 Z519 91),Z3521,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1223 57),Z1890,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z3905,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1404 91),(R u57 Z2078 57),(R u54 (R u50 Z2759 50) 54)⟩⟩,⟨⟨⟨Z141,Z3052,Z141,Z141⟩,⟨(R Z924 u27 27),Z4009,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u32 Z1588 32),Z2273⟩,⟨⟨(R Z391 u137 137),Z3318,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1074 6),Z4118,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,(R u112 Z2410 112)⟩,⟨⟨Z559,Z3613,Z559,Z559⟩,Z1271,(R u70 Z1938 70),Z2624⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u157 157),Z2124,Z2811⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3118 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4029,Z957,Z957⟩,(R u1 Z1653 1),Z2315⟩,⟨⟨Z433,Z3380,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u112 Z2462 112)⟩,⟨⟨Z580,Z3743,Z580,Z580⟩,Z1316,(R Z1979 u167 167),Z2680⟩,⟨⟨Z739,Z3945,Z739,Z739⟩,(R Z1479 u125 125),(R Z2164 u122 122),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z2862 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3973,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2211⟩,⟨⟨(R u71 Z302 71),Z3231,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,(R u50 Z1705 50),(R u112 Z2357 112)⟩,⟨⟨Z478,Z3470,Z478,Z478⟩,(R u32 Z1174 32),Z1852,Z2488⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,Z1375,(R u112 Z2045 112),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2911 u118 118),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3993,Z873,Z873⟩,(R u32 Z1544 32),Z2258⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3291,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4102,Z1045,Z1045⟩,Z1752,Z2382⟩,⟨⟨Z529,Z3546,Z529,Z529⟩,(R u57 Z1235 57),(R Z1901 u69 69),(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u70 Z673 70),Z3911,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1411 91),(R u121 Z2093 121),(R u54 (R u50 Z2764 50) 54)⟩⟩,⟨⟨⟨Z164,Z3098,Z164,Z164⟩,⟨(R u91 Z929 91),Z4013,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u32 Z1595 32),Z2280⟩,⟨⟨(R u65 Z403 65),Z3322,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,(R u112 Z2414 112)⟩,⟨⟨Z565,Z3641,Z565,Z565⟩,Z1283,(R u70 Z1949 70),Z2632⟩,⟨⟨(R Z709 u143 143),Z3933,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1454 u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2815⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3129,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4034,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u65 Z1673 65),(R Z2325 u125 125)⟩,⟨⟨Z442,Z3386,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4155,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1828,(R u112 Z2467 112)⟩,⟨⟨(R Z601 u5 5),Z3753,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u71 Z1994 71),Z2690⟩,⟨⟨(R Z761 u48 48),Z3951,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1483 32),(R Z2168 u122 122),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2890,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3977,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z310 71),(R (R Z3235 u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,Z1720,Z2361⟩,⟨⟨(R u91 Z503 91),Z3491,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1190,(R Z1875 u5 5),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u112 Z2054 112),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z895 u114 114),Z3997,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u91 Z1571 91),(R u112 Z2262 112)⟩,⟨⟨(R u1 Z373 1),(R u112 Z3296 112),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z4108,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1763,Z2396⟩,⟨⟨Z539,Z3557,Z539,Z539⟩,(R u121 Z1251 121),(R u54 (R u6 Z1915 6) 54),Z2594⟩,⟨⟨(R u70 Z679 70),Z3917,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R u121 Z2102 121),(R u54 Z2768 54)⟩⟩,⟨⟨⟨Z190,(R (R Z3102 u122 122) u123 123),Z190,Z190⟩,⟨Z937,Z4018,Z937,Z937⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2297 u173 173)⟩,⟨⟨(R u65 Z411 65),Z3351,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4128,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1796,Z2419⟩,⟨⟨Z570,Z3651,Z570,Z570⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2145,Z2823⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u54 Z3178 54),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z4039,Z982,Z982⟩,(R u65 Z1681 65),Z2329⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4159,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1833,(R u112 Z2472 112)⟩,⟨⟨Z610,Z3810,Z610,Z610⟩,(R u91 Z1351 91),(R u71 Z2002 71),(R Z2694 u114 114)⟩,⟨⟨(R Z786 u96 96),Z3957,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,Z2183,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2894,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z849 50),Z3981,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1530 u96 96),(R u112 Z2250 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3246,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4080,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1742 u114 114),(R u112 Z2366 112)⟩,⟨⟨(R u91 Z510 91),Z3501,(R u91 Z510 91),(R u91 Z510 91)⟩,(R Z1210 u96 96),Z1883,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1393 32),(R u57 Z2070 57),(R u54 (R u50 Z2754 50) 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z4005,Z902,Z902⟩,Z1576,(R u112 Z2266 112)⟩,⟨⟨(R u1 Z382 1),(R u112 Z3304 112),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4112,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1772,(R Z2404 u48 48)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3603,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 (R u91 Z1258 91) 121),(R u6 Z1923 6),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3921,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1433,(R u121 Z2109 121),Z2806⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3111 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4023,Z951,Z951⟩,(R u1 Z1644 1),Z2304⟩,⟨⟨Z424,Z3373,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4134,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1803,Z2424⟩,⟨⟨Z576,Z3689,Z576,Z576⟩,Z1301,(R u7 Z1974 7),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,Z2152,Z2832⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1687,Z2337⟩,⟨⟨Z460,Z3424,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1841,(R u112 Z2478 112)⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,(R u91 Z1360 91),Z2011,(R Z2699 u114 114)⟩,⟨⟨(R u1 Z800 1),Z3961,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1492 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
