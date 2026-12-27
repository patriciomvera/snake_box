import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2438883 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652204838996) (lf 286739) (lf 286739)) (lf 1433647) (lf 663631) (lf 8523833435)) (node (lf 1252017190694215698) (lf 846776247694688404) (lf 1024077) (lf 3490067)) (node (lf 6375612447) (lf 8389107765) (lf 1062977070778040516) (lf 3277139)) (node (lf 56628003282983) (lf 125908377247941) (lf 62129856897071) (lf 3473789))) (node (node (node (lf 1679517) (lf 126459138850916) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 102157552558725185994768402) (lf 1720444884832075838)) (node (lf 10330428900450345598984) (lf 3825639449) (lf 52232909938719) (lf 3277083)) (node (lf 2214846489) (lf 1135011022429847708) (lf 131407143526567) (lf 3473761)) (node (lf 22542605918217) (lf 127008023044291) (lf 1144045712428351662) (lf 125354526933016))) (node (node (node (lf 82814444134824463330082835) (lf 138554572243056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318457409704) (lf 1540282755446259734) (lf 141304291885296)) (node (lf 50031738707987) (lf 136901614280873) (lf 778321) (lf 3309867)) (node (lf 11208532131) (lf 17114325167) (lf 136904835899561) (lf 3195245)) (node (lf 8560118005452542083208) (lf 119860593516738) (lf 9445818464107210014928) (lf 136350717116456))) (node (node (lf 99516071190675) (lf 12550824099) (lf 6376087579) (lf 3383707)) (node (lf 237595) (lf 855787295844221098) (lf 1035953273856082082) (lf 3350935)) (node (lf 10773132750418941878306) (lf 15235326147) (lf 13429788191944442740780) (lf 3539315)) (node (lf 4094042157) (lf 7449747535) (lf 3080313) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 1753174) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 925777) (lf 2072701)) (node (lf 118207768879251) (lf 12819308695) (lf 12839492371139302883356) (lf 3277077)) (node (lf 6375596055) (lf 68723570810909) (lf 1062977070777794724) (lf 3490133)) (node (lf 11342766243) (lf 1026937276964839618) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 647199) (lf 138553766936676) (lf 647199) (lf 647199)) (lf 1450033) (lf 1531270608053633044) (lf 141304358887647)) (node (lf 119307280507029) (lf 66524279119897) (lf 122610245099727) (lf 3227941)) (node (lf 270365) (lf 4228341791) (lf 1071984270166999206) (lf 3309923)) (node (lf 10920724719606218129416) (lf 126458200178887) (lf 62129856716849) (lf 136349643374616))) (node (node (node (lf 10403111059) (lf 139654889193596) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 122060287959238) (lf 3187075)) (node (lf 102814874558611) (lf 1531963) (lf 193520355377184) (lf 3375413)) (node (lf 11476983971) (lf 4094042145) (lf 1117020816129425576) (lf 3285391)) (node (lf 102816082665643) (lf 630853) (lf 9445818464106941382832) (lf 116560312827956))) (node (node (lf 99516339658901) (lf 11363464596172608782372) (lf 122060489179290) (lf 3178765)) (node (lf 237589) (lf 855786745484361882) (lf 1603340847750594596) (lf 3473729)) (node (lf 125905692565667) (lf 1017924579749298371) (lf 139104396091597) (lf 3424633)) (node (lf 7315365933) (lf 14027448523) (lf 25233924152) (lf 131953878499386)))) (node (node (node (node (lf 2751668233) (lf 139652339056726) (lf 2751668233) (lf 2751668233)) (lf 7449600047) (lf 6107603027) (lf 17181941996)) (node (lf 14429642899) (lf 12819161239) (lf 8523604059) (lf 3408153)) (node (lf 12819112095) (lf 139100906021045) (lf 13208364209366475784230) (lf 3473751)) (node (lf 15503532199) (lf 6912794691) (lf 132507192058063) (lf 3506559))) (node (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (lf 3288703017) (lf 14497259668) (lf 140754603065534)) (node (lf 119309428007061) (lf 66524279021593) (lf 140202699612319) (lf 3408169)) (node (lf 1335331) (lf 69823216705583) (lf 132506789404901) (lf 3457381)) (node (lf 128104447402149) (lf 180324605132808) (lf 1657386792661942320) (lf 102265856147496))) (node (node (lf 29138736029715) (lf 3959840787) (lf 136903762043093) (lf 3260675)) (node (lf 120407194820755) (lf 94905178124558541550600218) (lf 6778806307) (lf 3506485)) (node (lf 8338730055520019054755) (lf 1441185969377509408) (lf 68727060930661) (lf 3441009)) (node (lf 102266125508770) (lf 15906480331) (lf 1007667) (lf 126455917625396))) (node (node (lf 810733705035423890) (lf 11363464596172608667668) (lf 745549) (lf 3293453)) (node (lf 12684861595) (lf 4094124061) (lf 128108474425541) (lf 3490115)) (node (lf 125906229469349) (lf 5704884293) (lf 1135039063399366860) (lf 3539321)) (node (lf 15906218155) (lf 13893198023) (lf 136904835801273) (lf 117661971955796)))) (node (node (node (node (lf 368669) (lf 131956025983066) (lf 368669) (lf 368669)) (lf 16040468655) (lf 5839151171) (lf 2089087)) (node (lf 18143619768329) (lf 104465954029718) (lf 6376054815) (lf 3522841)) (node (lf 12819095703) (lf 139100905971869) (lf 128108608643239) (lf 3318163)) (node (lf 15503581351) (lf 56630687883331) (lf 140203773452495) (lf 102264782405656))) (node (node (node (lf 1812111379) (lf 2031736) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 1761367) (lf 141304359002353)) (node (lf 7969822190145161560200) (lf 12416524441) (lf 1004422578034032798) (lf 3522857)) (node (lf 6644080675) (lf 12819325087) (lf 132506789404841) (lf 3424615)) (node (lf 128104447402121) (lf 120410416455883) (lf 141303419363561) (lf 125355600674856))) (node (node (lf 46732801155093) (lf 12148170899) (lf 119311374647448) (lf 3449251)) (node (lf 981871590655615122) (lf 103916399648923) (lf 15369789635) (lf 3440955)) (node (lf 29140078370853) (lf 6644359235) (lf 68726792429645) (lf 3539313)) (node (lf 3020251173) (lf 1062963875027697860) (lf 1666398938913718322) (lf 138550545711156))) (node (node (lf 1237015) (lf 103915996881045) (lf 8389353501) (lf 3244303)) (node (lf 1302559) (lf 68723570860085) (lf 130307766132933) (lf 3424585)) (node (lf 1026919682362613922) (lf 11953940565911115702338) (lf 1135037413527748780) (lf 3375485)) (node (lf 12684992677) (lf 16040714439) (lf 136904768684216) (lf 1736788))))) (node (node (node (node (node (lf 548899) (lf 119861129461846) (lf 548899) (lf 548899)) (lf 3288719403) (lf 7583965263) (lf 8523833403)) (node (lf 1252047977422454807) (lf 846777897163456660) (lf 1024029) (lf 3522835)) (node (lf 2080595991) (lf 8389107757) (lf 1062977070778040484) (lf 3391829)) (node (lf 1324083581899038754) (lf 116561924366530) (lf 69826572574799) (lf 3506557))) (node (node (node (lf 1679533) (lf 1867876) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 1744981) (lf 1720444884831944766)) (node (lf 10330428900450345582600) (lf 8120639541) (lf 69825364451359) (lf 3408159)) (node (lf 2214846489) (lf 1135011022027194524) (lf 127008828350631) (lf 3490145)) (node (lf 10920724719606218145828) (lf 127008023109831) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (lf 131953275027628) (lf 122610110881991) (lf 141304291852528)) (node (lf 10404368998033204142098) (lf 136901614280857) (lf 778273) (lf 3178801)) (node (lf 11476967587) (lf 17114325151) (lf 136905372803241) (lf 3309933)) (node (lf 8560118009301034123400) (lf 1679437) (lf 9445818464107210014896) (lf 138549740404776))) (node (node (lf 117108257235091) (lf 12550824083) (lf 122610245001371) (lf 3178761)) (node (lf 2214830101) (lf 855787295844221082) (lf 1876069) (lf 3375425)) (node (lf 10773348923201055662114) (lf 13624729795) (lf 139104396091621) (lf 3252619)) (node (lf 7315267629) (lf 6375989319) (lf 25233924152) (lf 125356808634426)))) (node (node (node (node (lf 1597603) (lf 131955757547606) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 14027440332) (lf 8389500989)) (node (lf 10671562903) (lf 12416508055) (lf 1826911) (lf 3211543)) (node (lf 6375858207) (lf 95509714816837451367415836) (lf 1892455) (lf 3359063)) (node (lf 127004935774371) (lf 125358554316997) (lf 13503521126143398363182) (lf 3408255))) (node (node (node (lf 647215) (lf 139653278580836) (lf 647215) (lf 647215)) (lf 3288719401) (lf 119311307415701) (lf 141304358887615)) (node (lf 119307280507017) (lf 3825541145) (lf 140202699612375) (lf 3309861)) (node (lf 270361) (lf 8523341883) (lf 1044962122311188646) (lf 3375461)) (node (lf 97318121824421) (lf 5436399685) (lf 1657386792662171728) (lf 138548666662936))) (node (node (lf 12013756563) (lf 3959857203) (lf 122060287959190) (lf 3195139)) (node (lf 120407060603027) (lf 94902964506261946789871642) (lf 1859683) (lf 3391797)) (node (lf 12013854883) (lf 11806195463340117327904) (lf 1117024664621465768) (lf 3342703)) (node (lf 102815948431523) (lf 7315497029) (lf 9445818463007429755056) (lf 117659824472116))) (node (node (lf 117108525703317) (lf 11363464596172608782356) (lf 14698496154) (lf 3195149)) (node (lf 499741) (lf 1548349) (lf 1603336999258325028) (lf 3506497)) (node (lf 125906229436579) (lf 1613893) (lf 139104396091565) (lf 3449251)) (node (lf 11879686315) (lf 14027448519) (lf 141303956185305) (lf 136351925076026)))) (node (node (node (node (lf 145138219417609) (lf 125358956118106) (lf 145138219417609) (lf 145138219417609)) (lf 11879702699) (lf 5704933443) (lf 140754468831420)) (node (lf 14429708439) (lf 104465954128038) (lf 6376087583) (lf 3424537)) (node (lf 10671579287) (lf 139100906021037) (lf 1612345298024710182) (lf 3490135)) (node (lf 11745419427) (lf 5839118407) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 7583703085) (lf 118761551593620) (lf 140754602934462)) (node (lf 6789122479188201341064) (lf 12416622761) (lf 140202699579599) (lf 3424553)) (node (lf 2617548835) (lf 69823216705567) (lf 136904835916005) (lf 3539301)) (node (lf 101716705222823) (lf 180325276237832) (lf 1657386792527724592) (lf 116559507521576))) (node (node (lf 46732801122323) (lf 1482931) (lf 119311441764505) (lf 3285391)) (node (lf 120409073901723) (lf 94905178115550791936065562) (lf 6913024035) (lf 3522869)) (node (lf 1351717) (lf 1441184869865881632) (lf 62129722662989) (lf 3457393)) (node (lf 102266259726498) (lf 14027432133) (lf 811091) (lf 1474612))) (node (node (lf 954848893111279762) (lf 103915996995733) (lf 1024091) (lf 3326221)) (node (lf 10805813397) (lf 8389107771) (lf 128108474425509) (lf 3178821)) (node (lf 125906229502117) (lf 6778626117) (lf 1135039063399366828) (lf 3162491)) (node (lf 11879686309) (lf 14966972619) (lf 140754200363224) (lf 119860995244116)))) (node (node (node (node (lf 630829) (lf 136354072559706) (lf 630829) (lf 630829)) (lf 11745452199) (lf 5839151123) (lf 69827243663423)) (node (lf 10330320810210796666888) (lf 104465551376534) (lf 8523604047) (lf 3162395)) (node (lf 14966579351) (lf 851282596235411612) (lf 131407277777095) (lf 3375457)) (node (lf 1035923583082487970) (lf 56630687948871) (lf 140203773452463) (lf 116558433779736))) (node (node (node (lf 5570207763) (lf 2064508) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 1540282755446358086) (lf 141304358969585)) (node (lf 1269787) (lf 16711622825) (lf 1144036915530088606) (lf 3162411)) (node (lf 2886000675) (lf 17114325179) (lf 136904835915945) (lf 3457383)) (node (lf 128105521225897) (lf 120410282221763) (lf 141303419347177) (lf 126455112319016))) (node (node (lf 46732801187861) (lf 1532083) (lf 136354006220952) (lf 3482023)) (node (lf 981886983952629915) (lf 103916399583387) (lf 15369789603) (lf 3522875)) (node (lf 55528357437477) (lf 97322144410151951708749891) (lf 68726792429613) (lf 3391859)) (node (lf 4094009387) (lf 1695823) (lf 1859763) (lf 139650057355316))) (node (node (lf 47830433718291) (lf 846777897163571364) (lf 696397) (lf 3260687)) (node (lf 2214846491) (lf 68723570860077) (lf 130307766132901) (lf 3457353)) (node (lf 1026919682631049378) (lf 117111747289283) (lf 1957999) (lf 3391869)) (node (lf 15906218149) (lf 16040845519) (lf 8523849851) (lf 131955623329876))))) (node (node (node (node (node (lf 141841429446674) (lf 125358687682646) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 663629) (lf 8255135803)) (node (lf 1252047977422446610) (lf 12416606359) (lf 8389304397) (lf 3178773)) (node (lf 6375596059) (lf 8389107741) (lf 1044961022799544484) (lf 3424597)) (node (lf 1324114368627269666) (lf 125358017388738) (lf 69826572574767) (lf 3539325))) (node (node (node (lf 13691617436) (lf 131956697071716) (lf 13691617436) (lf 13691617436)) (lf 16040583343) (lf 5704933397) (lf 14093884496544365527102)) (node (lf 84122774184073) (lf 31339638497305) (lf 69825364418639) (lf 3522847)) (node (lf 270367) (lf 1564735) (lf 131407143297191) (lf 3514795)) (node (lf 10920724715757726105608) (lf 117661570228418) (lf 62129856946257) (lf 1245208))) (node (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 131953275027624) (lf 122610110881943) (lf 141304157634800)) (node (lf 10404369013426501156891) (lf 136901614182553) (lf 6376005665) (lf 3244337)) (node (lf 12013838499) (lf 1144019321196232862) (lf 1117024664621465828) (lf 3342701)) (node (lf 8560118009301034107016) (lf 663629) (lf 8892402629997261095088) (lf 139649252048936))) (node (node (lf 117108525670547) (lf 1482805) (lf 14899962058) (lf 3211529)) (node (lf 270365) (lf 855787295844155546) (lf 59930162274341) (lf 3408193)) (node (lf 99517145063587) (lf 15235342531) (lf 132507057823949) (lf 3375481)) (node (lf 4094009381) (lf 7449731143) (lf 25233924152) (lf 126456320278586)))) (node (node (node (node (lf 13020446866) (lf 136353804124246) (lf 13020446866) (lf 13020446866)) (lf 4228243495) (lf 16107839694) (lf 1711436586065690684)) (node (lf 14429659287) (lf 12819259559) (lf 6376087639) (lf 3227927)) (node (lf 86441664369572614550798358) (lf 103916399665325) (lf 1612349146651181126) (lf 3408215)) (node (lf 11745435815) (lf 1630279) (lf 13503584176538181550126) (lf 3441023))) (node (node (node (lf 148439304618014) (lf 1884262) (lf 148439304618014) (lf 148439304618014)) (lf 62125695688745) (lf 14497259716) (lf 141304358756543)) (node (lf 119309428007063) (lf 8120639529) (lf 122610245099679) (lf 3211559)) (node (lf 88521357631641) (lf 8523341871) (lf 1071984270166769830) (lf 3391845)) (node (lf 101716168335525) (lf 5436383241) (lf 1657386792662171696) (lf 139648178307096))) (node (node (lf 801725406134829203) (lf 3557187619) (lf 118761685827734) (lf 3219847)) (node (lf 120409073885339) (lf 94905178124558541550665770) (lf 6913040483) (lf 3424565)) (node (lf 15235080355) (lf 1441185969646010416) (lf 1117024664621449384) (lf 3375473)) (node (lf 102816082649251) (lf 893005) (lf 1007715) (lf 119858847760436))) (node (node (lf 117110136316053) (lf 11363446580124630417428) (lf 122060489179290) (lf 3244301)) (node (lf 10805813403) (lf 4094124085) (lf 1603340847750348836) (lf 3522881)) (node (lf 99517413531813) (lf 6778560579) (lf 139104127590605) (lf 3473785)) (node (lf 11611234469) (lf 14966989007) (lf 141303956185273) (lf 138550948364346)))) (node (node (node (node (lf 1245321) (lf 126458467762266) (lf 1245321) (lf 1245321)) (lf 11879702695) (lf 5704933395) (lf 17181941948)) (node (lf 963857191877664914) (lf 104465954128022) (lf 6376054863) (lf 3473689)) (node (lf 12819095707) (lf 139100906021021) (lf 1612349146650951718) (lf 3539287)) (node (lf 127005338427555) (lf 6912860231) (lf 140203907735759) (lf 92369177608216))) (node (node (node (lf 13825851550) (lf 139653412798566) (lf 13825851550) (lf 13825851550)) (lf 7583703081) (lf 14295793812) (lf 140203706269886)) (node (lf 7969822186296669536392) (lf 12416622745) (lf 140202699579551) (lf 3457321)) (node (lf 2885984291) (lf 11732696719070832476190) (lf 128108608659625) (lf 3359079)) (node (lf 128104984289447) (lf 180325276221448) (lf 132507192107241) (lf 117659019165736))) (node (node (lf 29139004497941) (lf 12550840499) (lf 136903762043033) (lf 3293443)) (node (lf 120409073868947) (lf 94905178124557991190806554) (lf 13060754226330580041762) (lf 3359035)) (node (lf 29139809902627) (lf 4765294659) (lf 62129722662957) (lf 3482023)) (node (lf 1417261) (lf 15906513101) (lf 811059) (lf 131953475846196))) (node (node (lf 954862087519248530) (lf 103916265447589) (lf 745501) (lf 3162383)) (node (lf 12684894365) (lf 33539064504365) (lf 130307497681093) (lf 3375433)) (node (lf 810742502202319010) (lf 6778691653) (lf 1080994217999302828) (lf 3187075)) (node (lf 12685025453) (lf 16040714443) (lf 140754200363192) (lf 125358553464916)))) (node (node (node (node (lf 147339658756124) (lf 138553095848026) (lf 147339658756124) (lf 147339658756124)) (lf 12819226795) (lf 6107586627) (lf 69826438225983)) (node (lf 10330428900450345598996) (lf 1515577) (lf 8523603999) (lf 3195163)) (node (lf 14966841503) (lf 1135011022429913260) (lf 131407277777063) (lf 3408225)) (node (lf 1384489) (lf 118211393151171) (lf 1080995317645164718) (lf 117657945423896))) (node (node (node (lf 1812127763) (lf 2080894) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 1540282755446358038) (lf 141304224751857)) (node (lf 50031738724379) (lf 16711622809) (lf 1144036915530023070) (lf 3195179)) (node (lf 3422871587) (lf 140200551866543) (lf 136905372803301) (lf 3506535)) (node (lf 6789194545579406164104) (lf 120410416439491) (lf 141303419314385) (lf 1376296))) (node (node (lf 10182981046451145187346) (lf 1466531) (lf 136354006204568) (lf 3514795)) (node (lf 2214830107) (lf 105015911276699) (lf 15504007363) (lf 3277117)) (node (lf 55528894308389) (lf 13356277955) (lf 13429734148748914294828) (lf 3424627)) (node (lf 7315234859) (lf 5436465223) (lf 1851570) (lf 116560715481146))) (node (node (lf 47830836387863) (lf 846777897163571348) (lf 1024085) (lf 3293455)) (node (lf 2214846487) (lf 4094074925) (lf 128108474179749) (lf 3490121)) (node (lf 1368103) (lf 125907840311491) (lf 69826572574823) (lf 3416479)) (node (lf 15906349229) (lf 8781650092566125297862) (lf 8389615707) (lf 136353669906516))))) (node (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 7583965261) (lf 13946306041455445753914)) (node (lf 10268893331) (lf 12819308711) (lf 8389304349) (lf 3227925)) (node (lf 4228112407) (lf 68723570810925) (lf 1062975421309026468) (lf 3473749)) (node (lf 96218610196643) (lf 125358554259650) (lf 69826438291535) (lf 3359103))) (node (node (node (lf 385055) (lf 136354743648356) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 46734814781461) (lf 1720444884026638398)) (node (lf 101715094462613) (lf 66524279119913) (lf 69825364418591) (lf 3178789)) (node (lf 2214830105) (lf 4228341807) (lf 1071984270166999238) (lf 3539297)) (node (lf 10920724719606218145800) (lf 126457663250626) (lf 62129856946225) (lf 131951596797976))) (node (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (lf 131953275011240) (lf 122609976533143) (lf 3162371)) (node (lf 120407194837147) (lf 1116994424494424216) (lf 663585) (lf 3309873)) (node (lf 15235063971) (lf 4228259873) (lf 1080992019110461608) (lf 3162479)) (node (lf 1342097980676988962) (lf 7315529805) (lf 9445818464107209818288) (lf 102266661453876))) (node (node (lf 117110136283283) (lf 33538661720085) (lf 14899962010) (lf 3227913)) (node (lf 4093878293) (lf 846779546229620890) (lf 1603340847750594628) (lf 3440961)) (node (lf 125905424130211) (lf 15235375299) (lf 132507057823917) (lf 3408249)) (node (lf 7315234853) (lf 7449862223) (lf 25233924152) (lf 1523770)))) (node (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 5839167571) (lf 141304224653501)) (node (lf 10671546515) (lf 12013854871) (lf 6376087631) (lf 3277079)) (node (lf 10805829787) (lf 103916399665309) (lf 1612349146651181094) (lf 3424599)) (node (lf 127005338443943) (lf 5839052867) (lf 140203907735783) (lf 3473791))) (node (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (lf 7583703087) (lf 118761551593620) (lf 140754603065566)) (node (lf 119307280490633) (lf 8120639513) (lf 140202699612367) (lf 3227943)) (node (lf 10805821596) (lf 8523341855) (lf 1071983720075411622) (lf 3424613)) (node (lf 92919941079177) (lf 180325276237892) (lf 13577312605488510795824) (lf 98967321215016))) (node (node (lf 1220629) (lf 3557187603) (lf 122060220711062) (lf 3227907)) (node (lf 102815008776339) (lf 94905178124558541550665754) (lf 6778806339) (lf 3473717)) (node (lf 15235113123) (lf 1441185969646010400) (lf 1941613) (lf 3408241)) (node (lf 95669055742114) (lf 13758980293) (lf 1007699) (lf 125356405981236))) (node (node (lf 117110136348821) (lf 11363464594523139899412) (lf 745557) (lf 3260685)) (node (lf 10537361557) (lf 4094124077) (lf 130307766132963) (lf 3547567)) (node (lf 125905692598437) (lf 55531042021443) (lf 139104127590573) (lf 3506553)) (node (lf 12684992683) (lf 16040730831) (lf 141303956054201) (lf 139650460008506)))) (node (node (node (node (lf 1376393) (lf 1785946) (lf 1376393) (lf 1376393)) (lf 12819243183) (lf 6107619411) (lf 16980476092)) (node (lf 1253401) (lf 101167016493206) (lf 8523604055) (lf 3490073)) (node (lf 14966579355) (lf 139100905971885) (lf 128108608643271) (lf 3342685)) (node (lf 15503515811) (lf 6912925767) (lf 140203907735727) (lf 98966247473176))) (node (node (node (lf 1543675923) (lf 1966192) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795126824) (lf 118761551593620) (lf 141304359002361)) (node (lf 7969822190145161576584) (lf 16711622837) (lf 1144036915530088654) (lf 3506473)) (node (lf 3422855203) (lf 12819325103) (lf 136905372803303) (lf 3408231)) (node (lf 128105521160359) (lf 1486237360290627659) (lf 141303419363565) (lf 119858042454056))) (node (node (lf 46731190542357) (lf 12148170915) (lf 136903762026649) (lf 3350935)) (node (lf 837756402579759250) (lf 105016045559963) (lf 15504023779) (lf 3391803)) (node (lf 55528894275619) (lf 6644342851) (lf 68727060930605) (lf 3506545)) (node (lf 3288703019) (lf 15906480325) (lf 679987) (lf 136351522422836))) (node (node (lf 954862087519273109) (lf 103916265447573) (lf 8389353557) (lf 3211535)) (node (lf 12684861589) (lf 33539064504349) (lf 125909316706469) (lf 3408201)) (node (lf 1026915284316102818) (lf 55531042086981) (lf 1135039063399170220) (lf 3219847)) (node (lf 15906250925) (lf 14966972615) (lf 140754200232120) (lf 126458065109076)))) (node (node (node (node (lf 1417373) (lf 139652607492186) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 6107586579) (lf 1720444884832075870)) (node (lf 10330428896601853558792) (lf 3825639465) (lf 69825364451415) (lf 3244315)) (node (lf 1318945) (lf 1135011022429913244) (lf 128108608413863) (lf 3440993)) (node (lf 26940786663461) (lf 127007486173379) (lf 1144046262788145326) (lf 119856968712216))) (node (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 132503030833321) (lf 1540278906820018198) (lf 141304291885304)) (node (lf 50031738740763) (lf 101716973658265) (lf 1144036915261587614) (lf 3260715)) (node (lf 6644129827) (lf 140200551866527) (lf 132506789388457) (lf 3539303)) (node (lf 8560118009301034123428) (lf 113263389532354) (lf 141303419314353) (lf 131952670539816))) (node (node (lf 10182981059645553156114) (lf 1466515) (lf 1794139) (lf 3547567)) (node (lf 1946378261) (lf 102816351084699) (lf 15504007331) (lf 3309887)) (node (lf 55528894341157) (lf 13624713411) (lf 13429788193594314162220) (lf 3506547)) (node (lf 3288703013) (lf 6376005711) (lf 2039929) (lf 117660227125306))) (node (node (lf 47830836371475) (lf 828761849185206420) (lf 696349) (lf 3326223)) (node (lf 4228128799) (lf 4094074909) (lf 130307497435301) (lf 3342667)) (node (lf 56627600613411) (lf 125908377182403) (lf 62129856897103) (lf 3441021)) (node (lf 8707709976289488486564) (lf 1712209) (lf 8389615675) (lf 138552693194836))))))
set_option maxRecDepth 524288 in
private def p2438883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a2516c6370c5d28ae31d85f2934f17ec4d34a2982fa144a513c2350b651cb6396877d0e9e2702512c325053127464e885f48e0b1dac382472f8ed61cba349c76b0d25288e511878e8df31dac37c4a238e761432510c635051a14a22d4c5a906a1287e12582ed13a5287612f80d69437096c2ee4a198c72163c3174a17872e285621d850d14271cec38848a5914a1cd2508ca0d0dd1275649189d50c3d283e0a28506941b1d543a94a0b872e282620483ae940f09642ee49e9892218044f44a0589ae05c429a850494070cac3104a01872e24824ffc57d072e253430f49fd8a6a140233cc679005922de45b85e093f714c428049f9805a19ec3a4868f010126be2b189ae93ef094c2ee49f585521792391c7250e4527ce1bf89f18a02146c1b449ef84aa17724f6c94b0e351e1e3c387898f121d324f5c57d13d3245c30f49e78c8217ca4f2c2bd016d278e19286308cb7196c2a78753133d27862bd863092df02344b749df939e17724eec15d1129256622a895893b715ec30f419f833e16b24ecc54f09cd275e02c826c93ab1e3439cc76b0e71274e0ae8269117e225a4e8c2bd08b1273e003800909c12736386877d0eb5272e12989c989ae17724e3c235034d27164a587648cbb10f432e87129387053c2ee49c1846a16b24dfc1470bb926f615d897e93770aec14b49b985d6185a4dbc2c10be925ae4b584e8936b065c29749b3832e14aa4d8c12b127526be31c8612935b0cac4d5c12b069d26a631c86108ddb13842ee465f8cbe1bb24d3c4970c3d2696095809c93470adc129827a934310242d5499f881216ca4cec3970a25266e1b984e693330db41c783b0932f106432349958a9e185a4c9c47f0827104c20a8862932314dc31e85f4931f0c9414d498d800a1ab4325c7770c9519ae335802c931707940ef83529313015413548df80b2237a4c3c2a304960bb413446698cd200724c2c15d112d19261ba84e68c8f19243234983872e10ea4c0c05904d5189645f84e887130cac312431f86be0f3c1c4431d863e007c18e497f8322070a4bec593032a14a24afc3a312bd25ee1d08527089e164c2c88979812600d24bbc4d70a0925d615289738022028a4b8c81108a220024b7c453089925b615185e492d721e42f0496983120a5a4b3c9170c45259632c85e08df71d5437d496384a609fa4b0c4531289257e2c8852692bb1c0c3b3495b857a17da4acc2c30bed255e16185f492ab05f414b495391721de24a8c4550bf1198633087871231253e24b8919129b227c21d470f8ed61c3a4a5c7890e15252611a81a8928f2264395494580da10c24a1c11f016d25062a18640920705f428a467f872e14321efc3df1205195e01686570cfd24fe06a846a927b0be4167493b8812132249cc7350f121bd249bc0d508d924d61ae83a692670adc2fc49318622185a497c0d505d124b62b280248d73197c35c492b8b0e187a359c76b0d6524a61108344924f1c1c44b48fd8ad223f2428c8510d99249626585dc924715f4490c4cd0a19247e2668512923b13342be850e92370644294486d84b621b248cc4970c45245e3c389158cc21d942f04913896624462cc862e921f0644398490d844200d2485c5370be5242615b85f6920f1b2c372465d8cba1dbc2f2490589361324481c3e10c3d1b2e3be86ca9203231430f48ff8efa1cb247ec56b004923ee3b786978e4a1a5a45ec5e30afa22f247cc8f70bc51da62f186598cb21da234dc7750d3523de3b4876b0dcd23d631183e70c4123ce1a782eb0c2923c612a82e28cef00b406186770d3b1ddc34e48ef8aa22252474c8e90d9123b62f288bb0c4523ae21d83e50c3d23a633087870c45239e18882e291cb096c14a48e384f2141a470c73b0a1d237e207842891bb094c15b82948d6b196c35a48db8ade009246cc58f0c61235e1d0844e91ab1d9c469c77d0ef5234622885f8919f11442fb48cd8922188a465c4ad089d1b4e32f86d29193165c01a48c78ece1792462c8bb0bc91cc612982b3052d1c1e21487310eaa1c1a384c7090e4a1b42381c77d0e05230e16085f8918313ac45fc86b0d9d22f631088bb8eca22e63c48786916f143445ac8990ec922ce3b4876b0ea122c6255844e915f194c06148ad872a1432455c4cd09d522a632486bb038d1abe3b186ae914f0b3436ac6610da9229633087650bcd1ade37e86b6914714cc2f946fd8cba1bf2450c39b08760f9c286489f8e1e1dac3c648778bce1afe43b86ca8ca71a8432986bf038d227612982b7052d226e12582f904d122663c48734912f0dd42754895899a13a2449c45108952246282850307ae159c012488f8a0a140c1eb838291170fe4445488d8b360fe401a488b844a00d2444c63b0c5d221e1e881f1004922161e88610910707241724881867e0cf401a487f89b6177243ec59510f718e431748798e5a21de3be87668e771d5439d487584d2054c2834873867e12d431a487185c60474233486f81aa119a436c33b05c521ae32d873090d30cec31a48678cc21c2c21d4861800a057c430486586760b82335c6770c9b0074326866a8c8f191c0024863800a218600e86470eea19a242fc4af08c921762ed884c90b7154442cc3010c19215e1de836890ab0014016864b0eee19da429c6770059214632c877e909f0234226484d832214aa425c5230535) (q (ReplayFast.packedGroup 6 0xd3c06e803901f61a7e061805d0d0e1a7a58fc24b082e0cac17689190f1a1e2c3c9870f0cfa1a9432f843b087a0b341678aab06b204fc05f80c1160d2bae1fc83a48cc3135c2998526800b2b5c57880050fb61f5c33087ca800b138c5678af104962bac42387c51022207c15384170bca1d9c3b286cb0dae252c21d843d06b20bb44c3826b02aa00dc002839709a92bae5678af115d61f0448b8ad495d72b3c5788b030f1a19645758b1710352bae3c9865f15d61a94365824b08460cac14f82ed155609ac16782cd145e0d3405e80c1026a056458ec22b16230174454868496072bc456a4af587d6102a56bcacf15e22bf457a87cf10562b5c4138ad50f26197c19582ed15561e8422b87290bed08b611685b095af1ee456b8b1695eb2bf457a8acf15e22c0c58887d296370ccc198866a9633176c14a4b17854e1792588cacf15e22c444238b158f8a2c4e38986bf12d92c4647487c10cc32b6c2f2832b0cc21d9257acacf15e22bd4581c8110f6a23a43e54af595e22c0c57a881e961f14dc2fa4b0d88ae256a581cb030fa52c2e03c8294961303044314b03882e2bc41258b030f8a2c2436b8aea9613092c21184cf09a20cac17689190f1a1e2c3c986cd0d4a197c1678aab017a03043ca864708ae1a142fb805d053a09aa583c64b0d160202582c6870cd92c0e57888e910792c06402848d10252bfe302881695df2bbc3fa4afd8ff22bee237881695f3092c36b4af788de200a57ac7b711d21f32579c2bd0be92bc63018605103d2bbe237881295db1a0c3c88ad495d71e2c56a4ae984961764369871295cf153c3084ae58f9a12343e54ae390022b86237881e91d30cac474871295bf1f2423787cc95bb105c21e4adb855a0a8c3d74ad98bca2b5e3b288b915ab0cac311471385da1c4a569c6030c021f82567cacf15a3124424b8802959f2044246881e959b11cc40d4acb896a00d2564c2f30699100e20384030cd52b1e158801103512b16239881e958715cc01283810a0d2b0610f822302a12afe0ca852e957b17fc3f3440d87da103255dc7a7144e1e522fec5fd102d2ae62398816955f045c06b47638ec620da4bdc40900220eca44dc02f097d12ee12b85dc896f12ec01884b690a317fc2fd87ee8efb046c04a477789ba149a3bac2570bba051c13d477384fa0a0c12b81768ec71544411475f88e6200a377c75f0ec61bba3b5c09105291d8e30682f90ec311cc3e6475f8bfa17fc3f04725800e0964392475d85f217fc2a8874110a218323adc02101ad1bc60a186f08e930af43cb474182ba226a394c2bd0f411c96033871984fe09f40fc81768e27092c14f815d04d11c0609582ab06a51bc60f681748ddf11cc3f0415b82b62252370c4dd12f5084e1098aae803b1b8400e402d8e3200b2002c719000919be3a4866e8cab1d2432a46518e921942327c7630c9d1aa63b186a88d1b1d8c34646878ec61a1a333c7630ccd1b6e3bb87408d7b1ddc35e46078eea181a35dc7750d7519f63b5867c8daf1df43ad46a58efa1b5a086c6ef0219010637780408d471bbc36d46998dde1a621adc72506b519ce39286728d071c9438946078ee6181a2ecc7610bb11a063af85d88cfb1d742ec44d58e521352210c70108410d6e378835a821b1a94086467b8d460432020c683008119ce3408040805b19f4016466f8cf600b200ec673003919b6336801c8cab19bc00e40058caa0012328c6510009193e327800493e713744f94947899a251a4f8c4dd13e1277e02589de916b133445a43898c060e2253ec25d14f9239e12a88e692fb137c4be4ab78bf6216255ac5fb0c4128ce1e78a32956715042fc4ab182ca05b40e74aaf83d6090a556c25b14fd2aae09582a1069d2aa60118322954f0e8c2974aa587f60fb42e44aa38b860fbc2e543ab875616aa54eca9d0bc92a860be838d0a551b363b586cc953f098c1714a9d8ef61d9a54dc11705c519d633a802c953307c40e74a83872e2a0a1bcc3b3076a0d541bc4a97893a188a338c01d0e3219c23aac9650ea11d4e3a987550e4124b649685aa952b17ec306464b8c960012549c14b02920b82548c1cf05c11dee3be877b0c192a3e12a82e0951b0dac2754a8b895618d2544c22902fa06f2541ca830a192a1e2a085f48f13154454047358f121cd2542c4170fe52a0e2e9843e950316b4496c60d11a61d3a2b9c567125915c62b880230ae529fe0c8829294fb065c14d4a7b8042007c2ba4a798c2a29de233846503fa29d60788885004929ce08c811d112529c61cb85e1138a1102537c4a70c4526ce26f89b294db0e941f583f90b8929ae10f81ce87bb125426483dd087529a601080230635299e08e8344916b178c45a851294cb09fc13d8a6381ee01ca530c2f30fcd0f561ea840a94bf150c4db475b8eb6176252ec1670a0528f651e8a5b8b2e296619e863094af150c52ac2bb0be9294e31d8a519496291c3198a4f90fa29361a180349497165c524c3410c61291e25a84b3006929161a18632948707d418d4a3f8c6212cc1a08a3e948311442184a3d806a220451e4a3f806a0d0c51ec4b50c6528d60ae8a3513b928ee08c844e947313344164a3781e211aa33ac7750ce928d645f826894670d7c1df49478a1a251c2734a3181ee23f24e6c5d9139a10ea48ac6450c5d1d1e3ba87468e1724543854a2f8496) (ReplayFast.packedGroup 6 0x1e6c5ba87f08d7b1af44294b7f82aa218a5bec41b007a10f25bdc37f0859108612582f504d6195401c86a10185000e000800308412de623e8004914f0bd40ee88a70d91194e5bc81550ca52de6125805b04d6014c06148eb894a23aa1f2c3e50875001600287d296c31f542be87d094f31344267864a8e2f125c5ad40058496001438b8a790f8621245b087ab054a0cac5b74b778da21a5c36786fb00b200441ba8975098e0ed25b9c4d70cc20e844474b618f860a7c30187c308be2dcc422832b11e6203c48c878d0f161e4c352865f169e2d825bac45516752dce30185e50ece1b2c195826784ce261a53cc717000a29e4301883c96e30e0c2834a7994f220f25b7c2ed16b92db633a82310cd12dae12e825f00192da6209844f09ab12a401a4413874600d20d1c209041e068a1abc20b0cd5099e2f287651172188c24d849d0c421d9c365805b0d4a1c0c0ac815502ba092c23d8b03082619c442986d70b12082c26a8357059a099c2144b679606214a5b2c36b0a0d29e63de829f14f12d8e05d846694f329e43de44ed86ea13b253cca7916b32d8c1998b5896c7117c5b148a988f622a43344b638f1a1e2c35287930cbe2d86366805b04960cac176834d145e09ac16782cd045608c40aa8053115d2d7e150879496bb0164555890704d52b8e1958ae30c452d6e207843c96b31e4c32f8b4f85da04941a74ae38f1a1b3402d878b0d4a092c19582ed059e2b8c1354b21881e19f2571c03901861a8423d865480b7092c17b805b04d51c5e00282c90e2e180c5a788488e2f001438b8ae310921f0c59088448d7b1a7435e81c705a600e40614b4d80220ed2571c2c9169a200430a861114ee07f4571831a96af154c20385aa96430a9c590849d093617945a8c7670ee21b2c352865f01bb092c19582ed01b92d365a68b5096ab057443b8a2e96a705742764b518f8229e43c6876995b61da253cca7709162b5238bc00508be29e43ff87c310920a7c38b8497101e11445a080fb16a220a429e8533108220cc2be8a0296a317dc195871305da1b2c3728aab057a1eaa38bc7c3053e2b5407dc7930cbe1e2c352878d0d9a092c19582ed01f5122600e8717091129e61648a79169f256c4004a7994f21ecc5a6cb21091629da59cc20b0ced037613582cf069a2aac1a7803901ba08ac02e86870cf129de30a8a770c212c86125845f06560bb414f8b210c451a7e01c869e94f30b244adc6150c2207f453c895b0ada0094571c0f101ee11ac21a8adf87e628ca4adc6150c2207f453c895b01ee0094442846b008a2aba4adc1fd086a0f5c1c2802506be28da002c00512b62b7a56cc1f902e91a8e351879292b70014571800515b2256a581c47f08f61932578c2a705eb092c17a442784da174c21384ea95b32bc456c8b391605104e0aa815908251a5637d8694969722fc1364b47889a112c1d0839d097a00bc0cd4b4388de206a589c40915ad2b6640b87930cbe1e2c352878d0d9a092c19582ed053e0b3c51782cd069a02f40aa81590456071c36084710ce1256e3d9890b88de1eda479c45512b500160028af112162b643d787d90f9a124419586230f26197c4798b130fad23ce22885f711e604ac3a448f388a217dc14e88f2964f107c3274b1386560ab44764ad992162c9c0028af116862d1c1538b131026124456c4b498abe00743a24b4795e22d1c40988270922114456a85f70f26197c394c32b05da2aac3944b47968e124440d84510bee0cac38982ed0d961b9455582bd0f3d2d1e57888e89687242c0028af10f6e124419582ed0c461e343c986590cbe2aac3ca845316861f045a2cadb0bc52d0e4ad8794968311442f9490b964e242c0024b15802204ac050490b8fb6092c42487c510562c5442384510bee1c4c17686cb0dca2d0c11a884312162d0441a4b438e020af43d64b4188a217dc14e8b3f95ce28d258acb1510552cf62298b3b811a112a593cb27107a2ce62488816966f06040bf8854964f2c9c41e46f3824619d43794b3588a610b2593cb270fa62c0c3c6865912da20e2599c5050a0207ec0ba4b31846a0d32597c08d05290bd617a8b2d82b209a2593c00515e211442f985f70a7a14cc593881d0fb21f0c4248841106612442be861f057a1e4c3d5865f05da2ca611a8700964f11442f9842d09f2184256bc2350b6104e62048836800b2b5c002813895ef1ffc237881c82732b8c5788acf02722bda433c8670ec92bde40b8ad50f1a19642f0846f0ff904e641e813915ee1fc209ccacf15e22c9c3e98139102d2bb61b5815312ed04e65678af10272105c5944139959e2bc45768b1f0bea0a7420b824b087610f41c686610af6187c3c687930d9a19f432f835906560bb41a78a2f04d62aac0928139006e2c1a593c5330a7a2c9c3f98819102a103c4ff4b2b913e187a593c417164e2ca65768982964f14cc58fc46f0fed001656b8b1f00092c9632f8792963f20f45678af1163e1ebc3e687cb082e0cac48c878d0f261c3c32f843b087a2c942f985f508ae0a743cb812b00fa0e4c1a8834f08ea11c40f0822b0cd52c9629983970fa12c8e11a829f06992c7e5678af1163e1ed456a87930cbe0cac14f82ed15560d343ce823508ae202c29e85f2963f092c2118af1163e1edc195829f05da2464590c78d0f161e4c36686a50cbe03ee13582cf1556))) (q (q (ReplayFast.packedGroup 6 0x24642458b751015048e15281231742250a562c4090b61250e152860306562464310857b0afa250c36682ed00be1c4c51787f10fee1fd40a9853316e5250e3738b9e8247048c3fd42f78c06092c2118ac505ee2074248832b05da0a7c311878d0f161e4c36686a50cbe28bc13582f5059a0b3c5cf834d02aa02f40608b1c86af105c21e84c900f2250a17bc42305ee0d5c3c6878b0f261b3432f8b1096870cac591c2ed16452c46352860304960cac176829f069e0d341358a2f059e0b3417a8129045600e4588435785ee180c1958623091612441ab42f7800a00ac5d082a50c7a0cac301824b0c46188447a8491093a20641768b9f05ee1614373866f0d9a1a84116826b00a2030a16ac03905a92b1e12e800c958b0cac0158ac708be108c30182c9171e188c48c848b170a11942338431085a099c035806306be0af406b800d022a044c5624ac788be108c3018b8f05ee188c05d848b08cd206e245849716ea203a0edcac708c900ae0ed89170f820a7c01581db122e1ff45a181db0056245c3e087fd0c062d6206ec25f0bb900ae0ed8b91173a1f0440d8ba1053e180c21187930cbe1e2c352878d0d9a092c17a832b05da2d3c06e82cf059a28bc135802b017a0304588c15516212e8e29884d70ac6140a5d0c7930cbe2e7e1958aab85da2aaa5cec91703b52e6e1fb84bc9723076c48b842308be1f045c7c603053e03ea5b7c0e509912d4612e887e968f0bac4ca41db8c06076c56a4b3980220ec258bc26708d52b1e08b846a931328cc2354769878a13223b0c1990a5d099e077804500e1076e0ed860309161244133881b08ce02ec195880d05ef092c1768aab059e1a94372426785ee0aa42f287670d4a124424586030496099c3db846701760cac168426785ee0aa42f2849b093a099c0ed469581de011406b835f079e00c41df42f783b60bdc59c4357959e2cf43cf42f7854e2c5c24d849d04cf108c3018b5083b7180c0ed8ad509221edc3f9881b0656099a0edc60315aa092c24582f70f821ecc23380bb09361274301832b0c42076c3b486d883b70b5416781db04162d9a17bc4c30916180c125846701760cac17682cf0daa1b8c14f834e85a30bb41674267854e2c5c3b386cb0c06099a116c24b05ee2622091c32b00bf092c5b74005800a0d5c3b08357000a0b2442887db08fa1f243d782d1168e1e343c5878f0f261a4c37c870f0e72234c506848109061a5402f409b85f618340ee82cc80bf197c3e48b0d0f2e2b1c2fa85f708a21f2c0088b95171e19343368687172208b4429807d0246043404d8b7d00bd08b65cd87d5081216141164b9b8a7a14dc3e787d1072e16244904b9186660cc44294b8f85f618342ad85570f9e14f43ea4b4786ae001416488510fb611f43e482d115aa1a562458497098613043e584511126290422485f7085a01e4027838d053a029c1b58797013a1a541d7415b8ab6056a563c29d0ddf0cac21042d186ae0b443c686590bc21f5a168c3570fae001416488510fb61bbc56a87af056217943b686b50ece1a94469845f093a126c2408483158e18845a388530d3a193417d860d03ba094616682d104a2030a5a3c2b1168d2b1e19888530c9a0bec30681e303ce2b1a5a3c209041e00440d346ef8f2e11f43e486ef15a92b1612e82948ddf122c24b8b3d0f95108617989aa86af00141ab8ac506ae0014377829f08411d060468299052a097412f8b47001910861ab800508421bbe23987b688430d5c164800510a20cac2418473171e179440d84210d921b4c45c87850e82188a210c4730906092c17c82c9145e0bd40aa8b9b0f3e2e44311878b11a61a9437782cf059a0f342104b9b88e62e6c3bc88b9123223cc4014b9b88e6229a5ccc47308fa1fca5cbc7f70afa1fea01ec103007a030a1abc35710792e56200839307652e4e08380ff01412e26085849510a52de636686d896bf21dc135435796f2117c00282c910a20cac5ca87b306ae0a745c486230f1a19642f087c116be115c2fb4b89853a125c3da8b89119e1f025c4c2a916732e243ca435784960be424183570c461e343c586cd0d4a28bc13582cf059a076409a8039090219c432a86c10d422e4c06143578906092c17c849d09360d5c3bf87790d9a1b5445c826b059e0b34310803916710d5e24b87b509361274245848304960be4306848109820d5c2f287c108a229042168449009e0dac1c6826b0d9e1bec1d7435784961d9c3b286cb0d4a22e451782cd0c42079c1ab4b958592214414f8b94901b20343d44b9589062e52453c483114d108633884210d822e4a5cac45f04960be45ca877f0ef21b3436a88b9145e0bd413582cf059a188431181550072082c24e88ae972b117c453c24b05f2183424088a70e82188c3c6878b0d9a1a9451782cf059a19a40aa84210d762e4e01381c69723126c24e824b05f21d043bf87790d9a1b5445c826b059e0b34310805116711d0624d849d04960be43068481114e193433888530e861d04310878d0f161b343528421059d1d0612582f904161614166855d0db21b343a048a78496229a582cb0500b92e3e12582f90ece1d9436586a51172120c1678623090212742104b8d826a07640e34b8b888210ec01f80809713122c24b8b3d0f692e1e20084c8901b122c24b8b3d10192e1622884570f392e0e2ed85289703) (ReplayFast.packedGroup 6 0x3c406b43b7894e0cbc313437786ee0dbc430435b91420e641db835a84db055c126826c92bb2574214470780b21c1a617c6390c6130b608980948e1314e448d470786ea1c1c3844c2b85fa057c1384c29872e309e20b848d0875043605f8329021930960468b4e98470bb41258a349843024c14d4309861201541384c1f8c320bda60ec4a51255305620b8c148e13057438485d5112d306e1ff82290b89133e1b684cf09d530662cb8c17866e18d24aac07912a9305624f843c982708bc5b34c118c02127c3114c0f8c7218ca606c417091a10f25d4c53b175103fe07f81010c45302e148844e9813085c1214c078c6a16e43194c058442066a601c34d0c1a234c37242058832215209ec20d040904ce09e813304d10816102834c98030c441404b2d85fa2cb25ffc33d05c12ff617e826917f7077c1a6404180a601022aec55d00250f8e1f1850c97f30c041a64b7f839e0b9a0acc15916fd23de2f288f7069d27164e2898297ef14ec2fc4bf5892a2e1a5bbc05916ed155e10d81ce860f0c1c2ab46dd8caa1b725a7c3a7089d1afe1948b4e8667180c1998a9685530aa435f4bf381d62fc6072834e97df160c24d861e97db057c17e82689407180c5014beb80f2047c0594be98dfa1baa5f3c4cf09a2191a5bbc15d16ee09b2384c15d06ea225c13685d30e112f9657384e697c70b142fb428d851a14ba5f0c51317bf01f459b4bdd87e611aa5edc06d04f915e6010801f0af12f6621f8a139426144a49cc93907652f5e1cc839b10a92f5618b831900492f4e4ad8bd18c2a2f3e3088313062a2f361eb802497970b8c0f782e8979322cc2f14bc791e20b9c10e8a98978b05c42814bc386020a7c0ae8bbe978323fc3a74bbf8e5e1b345dec4e9177717541344bb9856e2274149804306720252430c15710c12ede1a1809489830c1c2ad860c8757134412686d6833f17ec2a884cd0afa067c30f83ab0a1a1ce43a884c08e6b0adc14944c1898216aa0cfc57d099a17ec2a8878d0f161e3c397873911a6283444a84e7123a067c30681e502660f2407586710d562adc0b043ab8afa13342fd85510e6a187c3c6878f0e5e28341d584e6976b114422447358afa15444d0857d099a17ec2a887510e9e1d3439788d311722254273860d0c4207941b980eb0e6a2ece3268baa8e6b15f42a8820d040e247439a85ac976312cc2cc8634975f13745d6c4df00192eae1f1810b10a52ea60c882bb03812e9e028824f04d52d5618082a10d9a1cbc138826900aa01442ea824d09d213ac2ac855b06da218a153c2a716a92e9620c864a973b11341fb893493f70e044fd4b9186d60bd24fac04300e11afe02c89f50d7e09aa32ec079081e19725c7c3cd024719c409148678bc6103c4334981854226025c2c1fd06352e061ae838496fb1ce45b9c70f16211c26384842896cb187c2be882c96b3180c19885850c41236e2b688da86e30dc41d74b1d8e26204a588c397160f14342e9843a95c714dc2fc4a7385561bba511c483090219a24f2c2fb0aaf155c306419f923a15440cf889492170db432549038e96162a457c2ab02560d42454cb6b0bb9229e1c68902903715542d644d389a605fc287428f851e17723a0c42d0dab0d7c1e783848d7b119c133843485ef0bdc3e9469f825625d2333c47d10011576333866c879704ac02e410382060eba1c7c407079616aa1acc15316c90bde002883c82ab0e3c0aa42f5809e10d209fc453086103ee09f81c6805711f43d940058f7a001401582f5065611f417b860308e60a7c07d862306af24642458b8085ef180c23982f685eb001417c86030496108c17a8491093a0cac1ab829f0906229c3bf87790d9a1b54135869f059d0d5e248860305ef0a9445382a50f0a197c21042f58846180c1958473171e188a0ecc587072a288c4954155883210ea091c7430ab9040e4a586f480b714cc2fc40058056016c19580050f66040c24584970f6a017c5ba879480bf0a8402f41039216180c19586230f26197c5cf879504960bb43c586a5059a0b3c3c6845f02061ed40918455053a2dd404684ad002e02d405b80f3025d048e12582ed0c060cac311878b0d4a0b343c9865f0f1a1b345178b4f03b22b8a081c70f0496103c21d8b7d16b619f41ac8103027e2c1a002c02b00b60b24002848b0922125c3db87b508a2224c233843102260124133806b01ad001602d800500561f0c195863d0f7e180c311878d0f221e4c38787230cbe2e7c3ca845702461edc15e801708120d5c3da8b3d0e8202342268a731735048e3c9865f173e1e5422b824b0c060bb4195878b0d4a0b3c05d846b08ce2b7c216405b8056001417b81230ffe0cac14f805f0f56206c14f832b05da180c12586230f1a1e2c3c986cd0d4a197c17a805b145e0b341a68155045622a2329c40f0875048e301824b0c7a048c329832b05da0a7c11a834d0dce1b9437186cd0d4a22e41358a2f05ea0b3c311862111ea037c0aa81050922161435e46538ff611bc40c412388be048c457878d0f161e4c352865f1686194a4a1c08d08aa2792329c6cd0c06092c3fd832b05da0a7c5a7834d145e0b3c16682f50456194a457c45f0c06092c4a18ad5093a0cac176829f046a18841a685850dce1b9436686a505ea09ac51782cf059a00e406f8155115d2b563018ad49287180c3d3832b0c46)) (q (ReplayFast.packedGroup 6 0x346e12f803503322b02553cd1b1226166c52349139b3e2a9c4894d9f98e6367c1a083430825367e639825f0c6a14945604aa7954e18d46c48a7d1b16113a553c341068618ac5538413001a13746ad82910a5d244e4898d9d9a1218ca6cdc2e904360a6a617c597185d366636382069b2f063414d4d95948e364e0c682989b2310d4054842c9b1f0ae46c64d5b806a0e746ad4d8d8686022c14c4d8b874200326c4c0931abd361e6108ac11abe2ebc6c2cd7d001930861a18c209b070e8c6c0c337067200d2426c4d7109935fe39184c89afb0e842974d7b81222eba6bcc5910b2600d20fbc5c90b8207dc12046a98d5219b26bbc4b5012614942274d7584a60acc53f4a81846a2a02553c19709be00d42cc8aa69ae706646b8c413089d35be01b808485e30bc42014d6d8c8a18ca47cc8f91a9135ae2cb8d569ad3070c0e081f30485359e12982b319e123ee5328073003e05da04fc2b1002217a447d809e9acb0fac1d24d6382d609fa6b0c19906820a4a6afc5990b3600d26aec17318aa141a6adca47089d0f1620789cc86e30f141b84d5994b618c46abc595006935560c88296979b290462680f71799255e2a389569aa70d3448382689aa30aec2fc4d4f8566094c62a4d4d855e1e926a5c3411a25352611a88ae9a8f059413d45698c2a18442b48bd495d714a4575852a9a8b07a43268c429a8721dc4c34d418f1a19644b64d3f8b3618c269ec6171a770c5469cc313004934de30a8611062a236a69ac639189134ce19d8ccf0c6a0a6c15c877c98ef0ab43da41e983d231da5fdc1e517f534c60e582e09a5f18c4319821f1a5b0fec01a4d2b82be22540f48268903b207460888489a530a7c1344d2785722cba692c2a1174d348e2578d21896200d268fc631188e0a6a68ec171178a14141eb8c54850707f40fd82829a3718c43178913023a341a672c2970a5633942944a9b87ea1192379c11d15350de61bc86f3099110061ca84010765206e119881a98bf1cec3c7873d0d0615f424b8c5f1305346624b89fe9583024414d416782ce2b0268bc3a51a2b002404a4d138b3618d267bc11319ed344608e8d0c9a1f14c42944d0d822a119a685c46f0f9134261a18d07868200d2682c5950c5d340e17b87c69a03254c6414cff833214a267ec1f905c133ee641895315a9251e1ba8397128d33e63f1815d0f6133de02480d694130dd45044cf5899a139a679c31f08c933c60c6829299df016415089a499db03dc1914ceb85760ba40a4819a8207103c1cb83750812040c4c14ce9844a1672673c05f0f55339608c888a988f088c01a4c1f833a307a5bbc2a516ed001613280048ed7097c3b548e98c0623a204dc5ff0135001630c80049773096c5dc4c23853e308a596c29f165927ee2b289fa93cb17fc4f24abf8b26311a432c4df157d077612d886481f7077407d4ce387e2324a630c4f518c130b60248c2c99c31ffc4248717101d337e2e6861e99bb001c0b58a6492ab1a4c35980a112aa069266dc917134d1b6e36d885299b3125c1cb83af160e1bd266bc2610bb933561348271049e0172669ca3308c9334600882ab0351333e12d833b052533362208ccb913e2462664c253011a0ad414b4cc7800e01c2662c58116cd330e1298a6518fa001c62c4cc18a8232d265fc76711a6216265ec49b125532ee15f827e99730acc13d4cb780da116a65ac45719670b142fc4cb184c6177236ec14302ed0c2e36e830a995f01b421a4cad83120a4a655c2b70be9081e1a78353040e08da3a5c5470be916363a5858c931b26340c14ca98b122ad41068c9e994f23fc2734a298e7228a2652c00900e11ab600882ab025608d420484c90e3e1c8435986f9141a06a45a684e5133d061635681849947115c5714ca183c607a41a941e183c208da5c3c49b170d327e266850e993b124430f4c9b84a61cd264cc2eb02a609ea64bc14102ed32562aa866899270d8c1d34c91841e214a647c417093e260a646c623020e10f261cc22f1871322e19d88e499130e5c5f086f4990f05241744c8580fa129c21e43e587ce0f92475c94b117223aa4a4c01105562522641c5ff05e61832426c5351099320611a835298ff0dd443c4c7d84fe010c5324c7b86ca0e9a63cc04908cd31de0f1834c98eb0acc0de45a78a9e169c30b82eb069906de14d81b7052921e62f0887909d531ce048844e938b105c4e285e098e310d4637c06308b531b639d878f134d31ae2078a16978310241ba85ab1782139a634c94b1305319e02780a298cb0d841c24c6391fe1c32630c361186d317e2e7861e98bb0e942934c5b82ba18943894a8f86222a3a62cc297180a0a5262ac27f04f603dc62a430f84aa09ec186c30d061e009262bc25709b609fc13d85030a0a03dc1eb8c5583fa00923a5c6570e95314e29d88c297c322644a58b07087611042c385d30832106c5f04b079132252c5834c51846a178c45985ac989f12b40688466989b11442164b27883a2c9a625c25517b5312630a8611062a23f25ddc72f0d9a2eec2754c478a72063c294499b8ab2266a622c4c311ed310e31088f501fe08244294c4180ce01bc06c4bdd97ba119a61fc119012930f607b807093730abc09585e30ee2197c4dc834e98770d3c1a98207187308cc3354c3787ae0e1261ac385086930ce300849f0c3d30c60fa824290c3) (ReplayFast.packedGroup 6 0x39862a4829b0a32281c6f94e5f907239762f087651172396e72986229cb320e451c85e10ece1d9447f88b90c46208c43c84e703ce20ec3f38809105a307458dc4831635395e19587e29cab0cac3f64e5386561f9a727c1511c9e301c25884af115213840a78035029a165c31885bf044d394611e818d044d393e2c786d5070a18c431a8021004611ac2df84b1095e035c50e8007006a07441138e4d8a321772725c4d517692dfe19b825b16fd392619e84af0069391e1b08a1a9c8b14fc1c24e438bba39061318e3f84c2003271ec4f10bb9329e3b38ca7104538ee255844885bb095416e41cb8396003271cc119006938de4d387de9c6b0acc4b14e338fba200400287c891f30abc47c4e31856a258a717c119022a003412f804c9c5b19044844e2b80660d12714c2ad0f790b76186828082a30b7471181509c4f21bc22184649c4b00d41f9893e9c4713c450d4e21927e0032701c82d0afa20da59cc7bd105a202459c87a49c0311f43fc4383879e0d7c1c14dcb8fca15f43f44dc78eca22e4310883c82a3380416e84f102a20d140198a331b8e185c23580f101ba035a6e3ce031c0205441a282dd1b8e14f42a082211b9622746f94dc79c06122c0a88dc696730e5c59c4e039c020544710834482a305442578d089c0300c45198e0285a3092c16849ab9c021f4a18fc2f70fdd054616e84f102a2177423384650096110a16ec31f02a2262406a82dd1355386e31f85c70a8926ae2ee83610019110e1af800c863f0c7c68883250886185c4c4861105d637fc078843101ae33dc2f5804b0daa1194245862d1c220d140198221097e114c14b829d107a188c3c687930cb2197c2f489ab0f5133e667c87c6873b0e7400644439c360c7c6888325068a08941108e211c4a00cc32084bf088615142a38e0788a20aec2fb44438c82110c22889090a7637ca221c48b157a0dac41d8e23088611146d1852f121e381a711ce230861389618f8d111c360d1411282171c4200cc6f784bf0b8e18fc5208e239bfe2622710c03319a5387e1ae83a49c3b012404a4e1b931204540ff84af1a0d386641d88230ec628e4273886b0f0237b65308dec9bdf0f4c20541ff8daa11920bcc17903fd379e45c894b0c461d6e2e78de710590c7e18f825b1bde0e1a18fc75b063d371e7088dc6863f0c7c7018345063e217c01a4e1790c2185a6e3c3251b8d38560788cf69c2320f4707c6030fcd37fe0228dfe8eb700bc18f875b08d5381e2658e0e9bdf0d842ee4abd957a20ea05cc049012a37fc05c4ded8ec618326e5c02f0066384422284be9b9320e456d85e30ece23fc6f6475b870e0e2c004875a9b7b0084011832082a3372c68880351c0e36f426d84fd02a136f67038dcb1a2200d419e898905ae185c51984650916098410b8225064a0dac6e48dbf1b7a28e46f48def0a8620ec707c763107a188c3c6878b0e5e234c273860d06021f3a6decdbf0016383c70a8dbd0a8d38562e383d30709383e2f687749b93381c4c482d70c2e372c51984651a2200d419e8dc89c0f372c6888035043a243470784db09fa381a709c4430749384614486410bed25564aa878c9c1f00bc00580071312035c010838482a3098411081cd02a10cfe19f80349c1b1d8c41d4de99ba637a2705c8510c061fb2704c6230c42376c2be8ddc9c0f09740a84de99bd22122702c6231079380e08e811508d1380600287e69bff03bc06b4dcb96a2372a6fec53f1be537ee2a08df29b9700c46e5800b000e0e1401080d717b92676408899d106937e6125893c92bb25742f04075816a02dc07980749bef1f943e88aab0f4537d63f487d500be1e9a6f9c2f70fcd37c63ef840f0fb9379e4c188089b9f11f43fa4dc79b8e20f26e5c26110fe2f7416b86171b9e002c192836b1b9614dc1c28023079e0f4c42f8465091637c40a9883d1bd237cc51c872f1bcd37c623283fb09162f7416b861704c237c26f9c78d0c4537c629b854300660c9412085c70bda09ec6f7c83d1bd2188c3c6872f1bdb208c51c8deb89d61f4c0ae87bc9bd317ec41d4de789d6208a6f2cb451071373e130887f04c236fc5ee82d70c2e0cec1b58dcf09162d965b2883a9b7b0b046a34b6594721d8c6e98837107a36f45b24de3858209ea6e7c00b1b9e11926f0c849092e203a6efc4971009377624b88069bb7210c24b880a9bb314546ebc397101137561cb882e947328e44114dbd8f1a1cbc6de4dd38bf620f26e8c4db1435372e6e5800b1b9f0ee41c24dcd892e20226e5cbdd05ae185c19d84651b9320ec2458325107a17ec6e3c6230f1a19642f088389b8b190c3084dc3892e20f26e0c4df19ad1cce32f87329b7f137c2ee4dbd89ce208a6ddc25504cd36e608c811305d136de1cb840f075e1bf434041a582ba0a7c0d248a5914a327a6dac26305d136ce26b844d089636c61fb8c7a98030954600498997ba26226d7c435009e2d7a6d6cbdd08d628cc21a4dab81a6119a6d4c53f1a39369e2ed827e97930ab411a8bc89b4b04a4095855c97932f244cf4da38a5e14b426b854c9b43135c29a8528961302f45844d9f855a2cc26c3c6390ad11d1604382c68ac300743a285609b0b045c12d82e90de607bc0e74acb8f5625ec420491392262a9e2598aa70c5a18a456584b50966346c0cc8d870bb609746c24d8783320a6c6c3844710c9)))) (q (q (ReplayFast.packedGroup 6 0x840118dbd1d5a2abc0bb8e8f1d5e37ca464c1511c2e2b0c2a18e5108ae11442f58e5f095e12c446486309cbf2af47654e519c2e2b0c29e8e749c8b18f43084e1782620d7c232813106be00245618e4508d6076c70b4e479072245c70d4e4582620d7c0a881db1c8a12bc01a8e470c8a34fc68c85449c8f3914257813106be076c01a800b06c22b0c004846b155e007c0e8835d02a234642cb8e510ec21522722cac3157a122c72f883c9c471f240ae87b29a73185c1bd8d389b931dbc34b8d318fa61fe467787a49a330dfc74547478332089a2c5c58b0e8e288a65dc8390e171c2c644c7f9105a2024563c40f13052b0e7238130836b0fb41fd85c682632b1c0988e2303fd04c65618131158e054456f893f08d60b640da86110bda1774006814d05253206416883d101220dc7018c5f0cfd06d65638ac315be11ac16c80cd036a38f45548384974b18ec52d4ac3958e05445618e27190209846984ac395be388413082e1131b053c50d475b8bb60a6a098ccbb0b462b0c68c8ba50262322451c8ac7036a05441b58ecf09162b7c23581db1da218246e4819d1c8a0f0c30b8bcf05d60b6c2dc85bf1da600d41ed84a9131a20e451c85e10ece1d9447f88b91296379c411887909ce079c36d875b0c3d1b6e108855f065e1b6a749c129040d26364238e9313193b4e0c38226931b178c3b8865f0eca252c3b6873b106a122c408899d14e205544c1813d007e2632768cac71d9e2b7c0ed848b158634645d28261026232240a8836b1bd23b4c17081cd006a12a441d88390bc23b4451c85e10ece23fc411860b09cd3b4e65d8dc91c8a008c0da8ac71d9e2b7c23580cd06453b463b3876511a6252c30688230ab620b44048a7102aa260c511803f0c8d372664481b515860dac6e44ecf991207fa70dce030c3d346665d8ac7174a06d40a88d1913523a3c06682611a46165c0e682e1064608ec7684d1982a2398265dcc8915861512644cac709e2335c5d24c8188ca119c1e780cd00492e965638b719c4e2b7c7104b6581a60ba259cc85308362e924dac4df13692b0e5638989039703540e548b3907220dc2f088b3133d27be04a829488d3346441b43878bc21db439d850f10590b7641b8c810f7906d61c38ac704aa06d44f782dd085617c436a827f0bba24fc0a3800c85bb2b1c1c382550862019c16e8dbf00190b761c3843100ce2b1c0da89ef04aa054436a81ff05ba12a423442dd836a0dac5638387126227bc4a2815103fe122c36a82dd16ca150c41e880909fb20b43d287bd19122ce216ec43100ce09542578468836b2b1c4988387036a10ac16e86d5070a07fc49f83d309fa3b3c00644fd84aa152427e8165001913f62a4848b04fe32ec14e81bb08b612ac70d883d1bd215ec480883885bb13f41c082dc836b2b1c1c3843100ce06d40e5cbad143506d61c3843100ce0034563838702a224c44a2843100de019c0e58ac3079e119400a854903b60f4c769825502ca3b5442f84a907f63b340da827b0376386a0dac54904ee386c0da8298958709545b841cb9da6095427884fd07022b0c18681ca9da73b4c2a24ed584aa059401a81cd030e08f4170827703793b4e12a838116e30c3401281cb83960b821c3cb71070d3b460c982269d9f09546df4ebf995219aa5b8cac713df13c44f7446991ba0adc2348e66958f3afc5638b710daa0e1476485f10daa00847568151052a33dc2354ecd88d2025244dc03311353b2e41e8ea51cd13b2673784309d8f067c3f14ec583320a4a761ce8118b11a56737869513113b060188dfe9d7f13c44544ea59d4a1e4a75ec8210f761c4c3e84ebb8bda18c275cc253056e258c75bc5dd028e1c625b8cb71070d2306266815d11821c4a5b8c4f1070613f45b880211d5a177275ac6a9101d3ace23e88409d6311f44194eaf850209ec16180729d5b11ac0ed8a1c9d5715f45014a0b9066203c50588409d530bcc18087c69d4f2c945014b37966e144a752c65f14e71f9c41d87bd14e61e92053c293014e0a6a751c3f7074d375e2f0876d0df6375a002c7e9000a1f52750c04900193a7e37e87569d3b1fb474dc47d0fb93a6619587e488d3046c2344e978226113a234c11308d138de5018e370fd903b60768a1c9d2b125c3ef4e9385461f6a65cc25319713a460788a1c9baf20b409c8dd7075d3a3e233846b095e28ca0f1c5b103c616aa746c79b16521eca727cc810f752b1e727898909e217740258ac69d17380441d4e8980b22572354c47d0fe1058635481609d0f03a44ae4e85846a1ee2741c1b71d03010c00640d181a2003270ec035031a0a4c14d82b91c3939fe2cd818f0a5d398631a8e7308c9393e727815103fe262408b83850a8a00847304e7d82da09ea73dc6450c6139e6048800c9cef095c6df4e759cca07fa739c3f51465398667b8e609ce307fc4c48431096237fa730ca1d1cc11d1614d82930e8a0032737c4651cc611aa736ccf7053539ae4078983106539a64048e531231399e149800d032600d2732c9890862398e08b8dfe9cbb122c7088e5c9c9f393c0ff81510daa0e1423580210c2e2abc67b8a69008a012c7308549056638d40d882989cc3177428c829a93b722e44ed4e5983320a6a727c1ff1c9e05442458e1106d61b541c2883d00420f0c2358aaf19ee045c0258e610a7239642548d970069) (q (ReplayFast.packedGroup 6 0x2162794c1ff1e4b3c942334f2782ae106c3234f259bfe10d2791c5cf13053c8641488970ffd3c7e093833b180d3c76255862e9e3712c42334089811200321bbc05306ed3c6630a861106222f541eb83d11e2f39bc21a4f15886210b4133898895f3180c57c4f0d899a25aa769c2ed0fd107561298b3b19922cbc25484ad1219049e0ea81270a8939764208eab0fd903ce07980f504f932c63fd819f0ffd32a6405819f101d30ae4c48eec86b70d6c3234a31871a247a452c17d1149264e333884883ab075441e490b932613aa10ec21d05c51b6e30a861111fa28c40788dac884f23fc36584270dad16fe003807283ab075441c4313939e32c20eac12703aa0c4c4118e5d091618242d185bf189216ec09889310c2e10d41758d3b009e0f0c41685e10eca22e43b386cb11fe1f4c1518daf04da30ac2e8824f0c46187c495832f065a1b6c429890b19e90c4e09383131045264e125815713261b5a189c3131c22049c0ea85bf08ce07fc23284350bc2338c0778dff0eca33dc45c88cb1cd116fe51c87f918fe17843b388ff0c92079c3fc860919510c4e0ea8f0d10de119c2328a7701a616ec2dc85bf0c2e0c4c69d82db05ae2cdc1dc800d1da600d2789c2ed05460d3248bc0bb05a1075641c81d5024e208c41681271bd220ec51c89170c3e188c49585890bc21d9c4698d990ab625ac0f28a94995b09746564f0995aa1f1a6ccca23065e19d2072c0e51b312c6e2f0876511722b5217dc2fb163532a62d1847b0abe1d0c23f867083ab075441c420d993e083431047fd8ffa11f442241d5824e208c41d8e8b024e3c342f08de914721d9c47f86dd03aa1d9c46987e71e120bee2ad82fb152931d664187e683ab1d9445c876d0e761d9c469848b105a3bdc65481d508ce21bc2328b37019a034c0068025077200d411e818718ea1f4c2608efe98eb059421a806d002a31d20eac1d51e131d9445c876d0e761d9c4168ef71e113c4636a84349e1f004c1da4f0d824e152265fccbf0bc53c2e77280249e1332a477f4f0785ee1f8a782cbd50c2d3c0e2ad830315293c0603c809c9dff126c24e88530906193277ec1810b12327a77dc3cd09cd3be63b8865f060a2fc277bc8ff0ab20f2467a4ef58b12276619686208dbb0dac4ec813083db07b436e4ef380f202826aec0231ab93bc66a78dbd19713bbe15682af0f29049e093883c9ddb019c21a4127824e20e2775ca030fb93b7e2f08edd8eda283476cc837027216aa093c9650f1a3b640938e111ca63b726fec83706f327043de41279072049c2b183791c2237f42f087651172396c2458e691dbe121e6718464824f049c41e4485890e12143344ee980f22a0a093c12710713b9e03d8bd695030bcc5404e0b810e00326e3c2530a0e09fc26c84db1d85049e76c81271c161f9c2f08e030656371a772c06f086904260658466820304240804ee385f2092c1664ee186022d7a767c2f70fc9040608080a0824f20f441d8dfd1db220e42f0853f024e20b26a2c25313ee136426d84f31d86369a093cabd1d9e1dc432f87651172094c4fb84d909b600340488c59053a0ad45308e530f4a2a741a6834f024e0f346a24edf98e627da27cc4f9026137f676c8dfc9dbb380c3104edb83e20b8276cc37909de286a76bcc071dae12ac2458cb719753b5e19d8c07095e13642ed8e1701aa2f2c171832300423b561df893e9c4b13640064dc59c4a21ba1dec3bd10bd335e2578d048aaf0de4098850713ee14fc2ab8cd702e9155e29f86f103f207721bcc5571b8a0de2723c8371bcf367c3de455786f224c46f384db09b2176c1bc853f0262391c76a86110c2e16f418a8313004a0f642318d8105d2155c3a24ed5806200cc712800c9bcf335c6f34ed184c20ba41138e9f81a600d26f3c53f06f204c4283893102ea07e430b4cfd9b9a379a1bcc83d06f2286c67e8e4790de385a67ecde90916391a59bc46708ca03341dd8024926f33f40ba44c799c6113a1bcc83d126e14fc1bc88391bd2122c41685e10eda1d9439d88b91296188c49588090f7a05541cb8a71166e260a1bcc937091637a429f813106f20954745843500ce3a7a1bcc839105a3a2c27184230bc21db43b2876f0df622e434b87230c3e188c49582110fa620ec3de8481085a10d4229804f0f4a00444ba84c706f124de41e853f126e3b4265bc42d196e10d2768c8391bd220b4767c5e10eca252c45c876d0e7620243de8919092e0e5c60e8a711306055459bc1070ba6106c59b49379436136426d893718e731cc70b4e9f9c2e17721dec3bd001938661de803491e323c4173821d039d24de67189370019385e26c84db0019346674f8b4c9587394c41e49459c0620f2441c30d04aa3aba1c5c533071507be0f782268ee70c4c441415197861dfa098c13100120d7c1b0877302a21192464c45712891dce30b846b03b6177416c886082a323240988e17001205445618773095e12c401a8d191c3139c64e087c29c333a3c5578021157a0dac1c58e710bd634fc70c47739586232409887731c2d37b64698ded10751dce745835f00120dfc3b94ecb9472320272fc3fb0b3d1dce55e836b08d6076c7378e75155e21842f8801f0ee614ec70c4773907a1dcc4d54e519c1a1e34397882316a71f4c5a987bc9193385c722813106be2b0c70b85430a7a002c00488c90716) (ReplayFast.packedGroup 6 0x1f8c39b873d0e72234c37e87230ea2120c4f283af076616c41c7864d1b4a08bc7948bf501f2214a3c0c57b0c6a344479446ef8cfa02b417d854710120aec3c087e68cfb071c17d880b05f620942668735015a331433e8a010e6e23fc36e8467085a10d422b82668cfb15ec31785eb03fe10b20e3c2fb038e21044148849101e08161cb8c5f1245071e17d81c7104a20ac4028ddf1aba269c62f8b730f19071e0568cc505f638ec4288735099a0bcc3208b0d0dde15440cf8c830fb620443d6877f0f061e1412581c702560a845aa86cd0cfa1c8c32f8bf50d7e055c69282048ddf1f54421832b0c82382458687930f4e197c15086ee9d9b3d040564e2d800a210a6fec83b1bfa208a6e3c8410afa21226aec8250afa20aa6a2c7ab0fb2395402f44bb89b612ea39acd45015a0adc129873509f2150477284f31aba00946268eed085a115c190827b02d6316400683bb1d9913ce27984ef1b8d1cd612980ad056e351417d8e2d1e8617744e78ec709c205340a3889d0e6a258c1a1806d01293b1e12985dd06ce1192716cecb08a238b26a2c0ad198a150415b8d44927324e42864c81990220242e9846899bb095c66e4cc5907633147a18ec710453d0e05682fb1e83121c2f585b49e6f3a0438c4ec785f637f66fe883c968b237403c8b449c7738ec3f74cc585f6380441487ff1513203c266884106ea040c505849509321bdc37a88ff1132225c2738a0103ce3312477c47d0ff51e062048551072e320c3bf87810e5e1be439c8a0d11de0ecc48f899f02a6003c5444e6d82a6013c4b14e3b9d8e1fa26feccb1033e3aca5ecc1310859274e2288486929f1ed43e5829f0496274a493c37504fa09ec0278153124d1e261cb894e89fb0bdc74e42fb90760bec2dd8131015a17ac2168e0085f720b441d8789107a02b429e85430f123a2c4118a39157a2f643f38809092e076417b88c91012125c1cb87bd0f4a13f45f083730e561de40ad82fb09062464334878d0e1e1ce42208efd00fa19d2636cc6d0cfd2f6622887e712120bda5a2cbd9087e05f4386829304921b5a243c48708911e26056863b0c5e1d162cb8cd7149a18ca2dac62f0b6a18ca353c56d0c2102b605688388b6b2a6c67441c7845e16043c440ad8b6a049c2ab8f37038e3c7c53b846708ca18ac1fa8c47015a1d1412986a68e8b3a440788e6c815b155c0e38f1f024e11941fa8c470b6a3cdc53b862b08ce02b427c857b168a1db450687450a9e37f25b1c08d1a6125964c387d2815b049c2da85571e6e13e40e38f1f1e4a15ec53b846708ca18ac1fa859d188e08640568e1d0bc23a443b68617141a13ee2a78ed8815b049c2328ce308ce131c71d8cf708ba02b405580f1037a13ec30b48e387ea0efa353c61711b613ec35346d991c6185a35dc8db0c2e141c0fc831a838f071c2da8467024e155c79b84651e763cf431a8e19064a2dac43f85dd09de185c430804918b20a742f487710cbe13bc5b18616838f049c23381c71e6d1a9e0778280859704ac3d241c7833a02ec2718f3b0c6a37fc19281c7040705c471a41c78bc225943b387e70db21b9c36587d304960a8c17689871e262fec16581350406058c0e386bb0d4d3cfe53d86169e7b0d0431a4f3b868618d277dc1f901e200921e4c3c91df53ce63e784cd0fa13cde2ab85449c8f20dc56b87bc943b0ad404a47458e8a1774283825d143a007c0ba47458bb6136426d874496c70bac723493d84961a945b1893c9e6b0fe41fa836900193c7e018802f0b3916d67458f1f0aae3cdc2ce802f1e6a16d279bca9b1e3d3cd627c8f249e3f155c48a81268b6b3a2c09385b50c660d0c7944f1d806a022c12981b69daf044408c80b68b6b19142abc8390b6a3c7478f8127096212bc2ab812714b600d22abc127135213e42dd862d1dae155a78fcf1f1e3b16d409389a9024e3c742da84ab091614fc27c8f350e1532264a58c889e6b20ec25584af091632dc68485e115b63c8c3058435085a116c6c880b1052a09246d7cdaf0fa53c762da81271e3a26a62b189a89e3b049c78e8c069e4f11f43fb4f1d9e3a3a2a771c5ff1dc53c762da84f91a67119c21a81151bfd16d62da88388b730cec6ac45b5824e16e478e85b51a66122c25784b1105a202453880790676096c68f4d33824e16e478e85b50bc21db439d8823105a2024500857b10d116e60938f27091612ac2dc870b024e12ac2dd8131196d16e60938f270c5a12ac25884af0c7216e42da81270a92096c70e8bcb05c60ba401a8323043611ac0108d331e5f00241df4f27824e16e443485b5824e3cbc79386db0bc21d944a58f1d0b6a122c6444f3390421fd456388049be31f943ef8df1130516d60938f2f0b6a3c9a795c7f714021fc22dac62f0b6a26a2793ce8b1e4e20ea59cc6cb04960a8c17686bf0dae04cc59c4f279e56122c0938f2f1e3a28e42f0876711fe234c7938cb702621b742a78c830fc53cae09384650daa3caa78ec4ab1e3a335c6038f318b2e00d42558119022a131c2364f2f824e18e474581270c7220ec0938f2f0956122c2dd8131196e3c9e2f087670eca3c8c365894b1046156c41687d30fce20244c18987144605547934f2f824e18e42dd81311e563a2a796c2ed0546092c6d74f2b88ce10d46ff8115180d3c8e3b388d319061d944a5876711a61f943e387df1e46))) (q (q (ReplayFast.packedGroup 6 0x28341cb840908f618441d984c90a9e339c4cf4b5d906e017c3d24ae7858a2a1a4f1c2bb038f11642fb413d924636dc245813d0fda1f7431e8aa30fc637c4386837511fe2f9209ec92315ce36dc2458265027a0bdc2a181c713c618f457949e3901e2ddc42441c784ca071c4a7c2f706e318f452b413d92462b9c6db84af096218ec09e853d154617d415e89e2827b248c6db8ae70496122c1328c2318b6336409e880505da253a09ec48b1b6e092c5738c5b04960bb45ae8f330f7211fc38687110e2a0e5c14f86cb0df61cec32f8269165a0dc428986bf0cd204f40d084010ce92d7631d8b5c98b7203c2078397157a2732611c63b096212bc24589e30c76092c17684591456150c5ae8f330f421c34365898096bb18442a78c230f792cfe176824b13021c4c3ca49e384961eac01a82ed16ba165c4f14ae79b6e1ffc551863d0fea2cfc66c87b315ce316a66cc63d0a86336259fc63d05da092c3cd82a114ae2cfc3d94db79d36182424587f91d6a17fc125840f0dae1c345634d85960622562aa815f1129358e6b38f1c98a30ab46284783800e1e0a279c4f109e5307e08e8c1e8083093c02049458b462512560c25f158134c673a842c96bb0a845ae4a818bfe2a02351c6030d451e0e12f878289e7135c27948f184aa23c205cc113017132ce732842c983f00bc6c24bc784aa2f1a466c265183d105630088cc808310540204b6983322da20eac2b503a925162858944992717fc6fc4bcd823a392253bc1fd1799059e26d81668827066420949fb87ee384a4c5c2571ac51bfe26b89fa898b0b6474840ed821e03b20efc1df03ce262c26285b286ef0ca409288f68213142428288db09b2136c084800c86b704942628a76803b014c207847b1a56055c1bb801d0cd21bfc1ad4b21865a16243134b1b892e2c6a491c0d710711bbe20d896d0ece1b2c4c387710cbe23fc176824b05460a9c69581570d921a143618e9300b916d670a84c6863f0c7c3f440d78b6a003c06b86ef12a20b141618df28ddf248c2da883d105a202470887f9081e11a2351c32b14061a8c168438388ca0e0c28285090bb615b462a40d78b6a248c70880d70dde119c23284c700f2012470b89f7107a380c72986210f1a1a4c69846ef801e1bbc59087e68ddf0adc3774b218b6a003c17b82bb0ddf11642fc40d781ae0adc129846708ca1774574836709c2051c13f40d79d16248c377846708ca277c6ae801f19ee035c227803119251bbe2da8e8b147238444918df31642380c15d846708ca277c6ae801f19ee035c08a829504921f9c3778cb29abb357430b80f1063535761e88574964320046ae87ee8ddf0cac5018b210ddd0c7e195831e9abb20443d687db00be210a39ac7351055248e4918e8a954718f46ae47458b962a8c20545b59d1618dc3a285b48ddf1bbc3e547459d1628b431b87449abb158c3084d458d36030a66bc9931c021fb46a287fe98af18bc3198cd71e61265e0b88cb88d93106c4cb43dd82d6315a02fc2ed0496103c09582a100be260419483270d921b44365894b0e461b941ee835310a608cc5814ce7944e339a4e8ca2b0c762742673c2331b49336616285f4998b2dcc2334cb38fe220043e4879b065632c65cf8b251231317e686863497d717740a2850297d3201c3e887bb0f46103c383c2a50e0d2a26419845515112c86590878c97af32c43fa4b77881e2be656a8af90f152dce574827d04fe36f477d4ae9808a03bc0394acb88aa32ca53bcbd70875071e4248e5519cd02b66f08e6a801f02b40e3800f12b617ac485c4310d2a10b2007c1c7015a003c3c2c63714ed1bbe3ef87f100be1e7218fcdf50ff5003e0e380ad001e1bbc18f47838122316218fc53d0a820bd47168ecf063e15f417b87df0f620e5c24b8409046a1d36583874d0b611a9e30a86a717a90bd627c82f48e6b1f6c3e28b770f59003e05681c70dde003a1e2c7e30f9e20ac3fa87a10656017a007c00f0f062082007c0ad0f0a0aec1e2873512161f943fb88350fa2201c6ee840f06ea102474c8ad500be1e343c887a30e0a1be438787230852003c1da490b899a242c3f787db102220041258375081238446db490b899a15f45058ae9159615542a98375081233643ef860314061e343c5872f12152ba63c087ca9597282c2668bc094171fc462f8f2a878b1cd405687850a861fec41287d5105e13343f488430c06092c05681c70dde202c6ed8dd50789248e31e8a7690a3133457447858e6a37ca007c7170992013c0078bea8e6b02b40e382fb0e6a3b2a3c1c7e31056395c3fa88050c06103c3c44781892e040a39ac0ad038e1bbe24382838bd629da023c1fb0506011c13d467d8ff21c5c40442fb8c7a15a217ac541056e13cc4fb41c7838e20b2023c04700e5071e05681c709f23a2c17d82f51d9a150439a86ef0fda1f0c40787d9072e0bb433e845708591bbe05681c709f23a2c17d82f50a821cd455e87e70fa620dc3de80ad0dde0c9431985eb08591bbe49e86e5164519f642082350f562b2c5f4870085eb02b40e387351bf5071e0568cc513a619f417d8841198a102440787ed0e6a1f641258829099a0bb40e38a010e6e1cf439c88ff0d961bf43a886dd141616ac27282f504dd071e6628781038d19f666281c705f619f43778805072e151c0ce87810f0628e433f47838812) (ReplayFast.packedGroup 6 0x18ec52f4013802605dc17d8c228abb0b2c16e4347829a17720bbc0130bbe04f40bb8e8b062218dc30a4177868e004c0bb85ad1bd2157441e8e0d1c06125c30f878f141a11f4738884082ef05dc00985df027a0c4415b877482ef0d1c00985df027a05dc320855d04aa0adc62c871912ae31f461681ed0b4b09e4173455d8c8216920bbc3470e92177c09e801304aa15744e783110d520334757817703f624c23a4c3470aba13842ef813d00260c4451c82551bc6054c0b68931166e153c245889b156220f45478e03064a189c67e878d0e561c3c2748f328e2f380c31346a984aa23c41738023003e07b4441469f82561eb22d2c5ad058217dc2d284588b5b1aa43fb45a588fa2a2441445618042007c2bb455d8bbe286c09e443f803e05cc44843478bbe04f40098e8b015b0c4415b82f507ba24c446d80cd178d004e404882d0ff211f42ef813d002602b441d8aa3068e10fc7018842887f0d1c4a243b79796073a056c5df027a004c21f8347076e02b43a887f908fa1f0c58988410a7a274221fc7f9015a1e3421f451586022ca21dbc0130ff202b43c683b708b210a615d8ab2876f177c09e82c5087e103c1cb84290e7a1a0c1db41038812040a21fc83d092e337c63543b584b60a4a081cc390b6102b63fc843f015a1f6c207870f076902b639c87f9015a10fc387801309c6177c09e855d0ac2040c1cb8a830a2a01e40be87808ac31c3c349805902562b1c4ba84970f89040e23e87ad0f2a125c081455d8e721c3c2ef813d072e2a0c5058514887f1fe400985df027a10fc1a3892289a70e5c4bd443f8bbe04f400983470ff2380421f87c309a61ce4387825b06760af4774829489a71a4c3d580590d3d10fe39c8693087e0b14214443f8f5633bc03c825b06760aec14a4429872e14540be8cce876f10fc03c8c8a815b1fe41db870f081e02b400943b78bbe04f400983471d150ed624b8982815b02b45518ddb130502b6387840f08fa02b21adc483090230e21a3c6371a6d004e2ef813d168a251c00987d10f961f243e78f390faa1f6c2078b61092e28541a3847f10350d1e207870f0e721c5c48e807902fa096c38182970f5e1d2477e84d3190a3b9a009c0131045040e11a829f08fe103c366870f0e7210ec26981030f1e1e4c506865f0b6216b423d856103d23284596832d049e0d6a081c39b076e2c8430f88530ba22cb4581401393ba2d144a38e8b0206201c408880b099a15f42048bc10a9e154c2aa83470e5e261400943478ea216c41178233093a126c5b342338f1a1d4438f83470991004e1ba8409099a1cbc36686f9112e28241da8157072211fc58186170cd2199417586471a4a004a081c9dd128e3a2c2ae8103106a125c23f82330f760a7c11a87050e3e1d44214847b133e16142c185a48e0b0dd40ae872f17762d1c27645a58aaa16943358663824a1322214c78d0ea208d424b83b70c4e16c44e0832d0aaa100a119c835092e11fc0ce840908521c7c3a8878d08f6132409283470b0a160c33582330aaa267a1a3c627068e16c2214c375081e1cbc38286f90e1e237c21483b502aa014c009866317ce191c0ab88968f03096c15e8296820727742ae89470f0213340818bd7092a126437b86f511fe22646c2899d19222802505c07914152f5e1cb8a08941705f4381c25b137515764ee8947168a20bc6ed84cd0aba1efc0ae8ac718c6225a2aecb45128e27746ed847f105e1334207819d1baa10ec1ba847b0e1a1c4447f87030df6139c44b88df0762079c2ae49dd968a251c3fb87f510021fec2be8a0a8e5b1cb44ee494790463a2c31b86110a9e2d144a34b77939e03724a3c8090ff220dc4a3882c96bb289c3de49478c6e2ddc24589470af628b240dc4cd081e28541cd87510f1a11ec59083b70cea206c3344b458bbe04f4573ce8b14c718f462449e384b60a54675829a93030cfc31948e199522012354cbd710011a9e1f88464827b04f441c45c9823a237209ec5c9027a1f4c26589f68b9320b406b813d0b921f7c3e387dd0d4e1fa4354889b0fde299c2be8c9b11ba05f403c871711c21c42354c0d7095e12c401a83411936088c31886371d391a9e17d8e9c8b93035c245813d0ff21724353889b14ce1aa43e588111016326c56a857d02fa1e3439c850e8d531a9c06b889b14ce1aa464d88dd02fa01e4207848b087a1c44387873b0f1a2b544ce46a9881e1f6c3018ae68d4f172406b8c23095e12c431b87d30d521a9c12989570bba3ae430a89cf14c51aa631b8cab13c6341c6b145c981ae1724354894f85f6253a354c89b14ce248c46e80790d52203c4248e5519c2180c66546a9856e17fc354840f072e2d12491c47d0fb117262e480d68e9b0ae46c9413d827a20e2234c9810f4104f6491813d105a20243a68b5d0b9a174c234883c96bb1d3426685d30b9a09945ae8aa30c7a295c7834b5d98461f743f8880115cf0cac3c4474d896212bc24587f90b923a2c40487e716ba18dc01a8a3915ce04e43de8837072e08d43a6834113c1308e23e883a8b9312c42578af900690f562e483d50b8504f609e882c97cb1e2c56a4af9868218ec2cb8630827b1f9c491813d0ff2122c5f28af91022180c6404af9881e2be441e4be592461fe46db848b095e12c4404840f107618dc1cb8a150af6341c3184b77958e1c3c38f87110df6)) (q (ReplayFast.packedGroup 6 0x2f642fc435b977618ec31b8bb70fa628d415d8bc306b621a419d825b06263c7c4f7435b977618dc31d8bb70fa6383455e885911a620dc40482cb06b52f0e25784b10c5a00d40c682990526097c3be4a35860238344118bc3105a21643d287bd0ba20a8451a4bc38efe2f0c3de4bb784a60adc2ee89cf176e05340068bf5031a348c7634bf58336088c6028c590efa18d25dbc2b704a622745db829286b7102438e874f17ea13244cf849906b5220e01a8c47110527b64f684c893a712ac4e94be388ae2f8a5ddcbbb095e2a6c3174bbb97762934690863297772be45dd4c239d7a1f925f4cc6102612eee5248b0d17752f4e5e9842c97cf0dfc59985f108592eee2bd822517752f1e78c861517a630f421a4bc19d1e10d25ddc6330956122c404882d0bbe2df438f4b75895e24425b2c3a512f52cb60c882bb19ca29fa559c96906c625ea1c5c013071604c247dc8fb0e312ac64ce8ab101a63c6a558c99d0026096c19d8b2d1562002406a886f0e6a0b8c2578d2f006a18dc6b082b715652cb619d84df032e357c6678ebb0a512ac64ce833b04b6004c5588b2d095e00d46b085ed1a7d2ac64ce8013156212bc01a859b001a066426e852890cb002c01a83a50b3621925a2c7b30fea1ab43cd419589be098401a88810b36065259bc0f3025d2cb6009853310de2ebc4378013133a2b9c01a8013001a33cc42b4ae7867a344a558c99d00262ebc0068ab114be344c01a4ab18b320e7c293499d8026267450d84dd09be2ac4069811d15512ac60098a1b09be13744ce8ab109522ebc01a83371a352ac644d8ab0958f06642964ab395063b52442c885127d2ac66e2800c955b086c39a4aa9805e003413183b692fb25f401a4a9587ee0fec293438b87ae0e2a544c4bf1b1625ea1dbc3b705d1086610c82150a512a0e0108aa894bf25ec486888b0a51282e112859e90af0e7c42b4a0987ea0fc44da49dd806600c470c846493a32ebc50d452b8a56149c111859e933b286c009886f175d0656294819502922d9401a498585762ab24bdc52b188e149a4bac00b1c4d25a61fa83f10a4d255e29483f90a55254e26b8a1a925f00d4491c2bb1239238640d82e08eb309541868edb0aed1d261dd83d88e6b098c497473198620712396c5fb0c46254c54a4705848207ac0fa82e0839321bc0e681c9166e003202cc25b14360c8c26c80d500b224fa0cfc7e30fca1fbc3f4819f0fd91aa65f488208a0b37440064059877e2f2c02c4147828e14041e8802489fb238440343239ba2389450d431f81fe0d3a0a3c50503f6140206bc2c51565016601083228027004c02c84ab01ae18ec62b40d78026016425580d70d5213f4434857b063e051c706872d10450c7e00980590956035c19d886f05760c7c656891d01260ef401a46a98956172e31b85a5867618ca27ec01300b212ac06b8dd10956286c1e2c86f1c490e7604682bd0d522cba0eac23d031a070a02cc059078a0bec009839d01ae12b4254848b056e13f470885a51472075466181530b96396c41e45cb8f1a1cbc7008f2083ab11540ea45a584a60adc29e83dd0bf2111462c44fd8a86230c2228730878b0e7402c8013078a13f42a185a4878b172c1ce80d709160164009863d06e223cc05683c51c22396c17b878d0fba1f1c3cc87b105561c122e5c013073a016429e8aa30b4a13f61ce84fc8b4b2b2c66b421d843a0b9a263c5cb0b820864120414784aa17743a482b70f06330c0a3800d09b23ae40f68ae90b490e765738058863f0c7c15d825b0e06113c2638295031211b419c890d01aa0e7218fc2bb123a135217ac2c312a101de4d6879680b31cd4009807701ae12b4254848b05ea1154222805912ae227217ac735002e01dc06b848b0026248c02c82b705ea151c2fc42f5856e0bd42fc4059863e20d440088430f8a1eb43ed8945002204ac02c8b130eb21a6414f80a2863f0c7c7018e111c361e3c50682f716261ec2491c1d5011a0af43c180748e6b004c03b80d70916248c22a87348e631cc44abc90d11b9248e15d80771c22004c06b848b156628e441e8e03105a386c3c687390a1a0e34226808d0e6b20f470884878506386a056c7ef10021f6c125873480ef02b4491825b0026121c22a80ad0c82286c26c84db001a024449c8c59056e01da49cc2bb150d121e0568013090e248e6fe882c890f286c26c84db1cf236ca141c7910e46177a056c0ad00260c4c243883d08aa0a0c3fc89570026380c4168a391246380c41b87a50f7a04e41ba8d191625248e41287b90f42004409582ab08122c4c49c8751071a1a4c779844e8bbf0b2c09c84c885070aec48e84d50576247450d8455002a11941b3800d03120a0c6b444878bbe02b4009892312ae121a396c82d0fa620dc39687bc92af122c4a3c823124f20dc3d286ad0f79248e00982bb123a121c26ac4ad09a9247612d833719e1177e2ef801291bf185c1ec8d3a815b237c50d84db09b2176c056801308aa003403bc0d510de24fc2548445077e0134010807691bf286c26d84d90bb602b4009800d11be12a4256803501aa1d240488337009a0b8c07b807691bf31e42254899877634ea441c2190385206e0fe83228f0302344b4474984b62dd415e8b2f09523602354c90d052d177e22a8b75011a286c2548c7b089916b626689268027202400987f882ef) (ReplayFast.packedGroup 6 0x17741e88a0e85bf0c4c21a84ab00b210b422d806300d636440578e6f014e003469184d9028e152c1a0874c815f0c4c25884af05be02bc27c8adf06fe0e044c4893f019a0094006826102d200d40e6888109b6140c1708759103502be18982df1a46374421a84ab00b210b422d8063015e01ac05880a7095e0ea4258833d001a385c1b483bb028e1914012854b0c6205bc11c8c4703790b7e189840d095601646e882df15be0dfc71042df886a10b422d806b00c60b7c0064313862612c40538059125a0dac4c489df0ee5288653d8b848ee728e43b949df93be218479f8aae925b0c4c25580590b7732dc41c87e71e5a1f4a189c059014e28e42dd836b0ee6029c5e683130bb6348c2dd836109c20734170814d18ca008c4c484ab096212bc5e786291da2387412345bb8626176c02c8bcd095610d4216845b1b2202c414a431380b22f342dd857b0c520c4c5e8892c862701645e685bb0af60c4c496ce0d144116ee02c80a7147218c42dd836b125a1dce7068773107124b631885bb1312033456f893f06d6016405385dd1c7e34e42a7883914721dce65385e08b7701643228313814e12ac25783a900b2177421a842d0626116c71f806b1a460da423183bb0ee60092053cac7014e12ac49685bb09ae177423284671ce62d940258f251b163a5a496cac7014e16ec54584d70bba12ac2328467125a34cc08a804b006a13e452c4ac7958e029c255846508ce1b547928c4f02262ebc465844b0742003422985dd04ae1af2563c5bb014d288676f88388b7712ac62b417386862432053c5bb02e62b1c26b85dd014e163c51040a7814e2b1c0b985bb0ac3119426b8969146614042b08146814f2b1c26b81730b76029c02c846515ce25a45194b838c6a0d040c8803507e214b2563c05902e616ec05384650daa32dc5638d330c6a15ec2c787ea958f119436a846700b2286421a8f251aba013c0188c5f00460efc2bd84dd06c61774124885d158e153c3e9861705d620e456d8b5e958f3b746f24173958e13e42dd80a700b205ca5b2c00b028a238c1e8850695cf119c65b8f25018e1aea496c465006600bc5198f24907f2af46f647eb9c1a2af476e85e1107e21143f587d708120be44964ac780b216ec23286d5014e05ce21684351a66116c05881730c69296e1d28ac693a718e436d48df8b36063c2948b830a5916ee2dd84af11be13741d28d230b362b1a46fc5bb096212bc0538b6512f62acc1ae8f168b7712bc2588035095e12c443280a700b216ec26e84d717d234c4638800c9167234c352885911330b443f645bb8b36029c659876113f60d741b18f16814f029c62b419589ba215c01a40a7896212bc43280a7032a07fc01a8d3500b2296c00685bb04c6035449f8131043a0efc65b8a8283ff137450d4195832a07fc26b8dd10bba098c5738467077a3a7a0ffc19503fe22640ca8bd89133065457384dd10ae30aa0cac95303290b7e46d86171132237a0cac4af014e01642a681951c3e2fa473f8d22832b12c4257803500b212c42578865032a003406a8bc118de10b20cac059067a34fc053854d031e166c20684dd1cfe0d8c23586450bba237c16f854f044e08a445940a7814e274c0ca81fe93a7135c1bf8dd117ce17720cac0a7095e12c456f81951c3e274c4bd40a7814e315e57388690b3230ae6d5803497cf098c0064a5992d2137c1de40a780b212bc2588be70b1e296401a862d086a10b422d825b0332029a5f3c42d00b2116c61584af0962065402c843500c62f9c2068629006a003426e8ab30a52237c0c7854f106e20e45e4cbc90f7930ae25784b10c8a2f9e52c859b1a45016e38987b480b3016402d84ab11262ed41d183a117ce11941df8467004233da5f3c05909562ed41d08bd99b8221bc0064b65895e12c45b24bc380ce2eba52cca5900692eee09587a0976f0d8c3bb4b8389ba0e92587c63b161d2dd626e85dc95c7163c444490b8e4a2eba02dc05903a6016c15d82b71216135c06e8be70019242e02d805912161b5457181ff095e12c476480350bde24f2571c6d500b2074c50d89d389ba3882485c2b7057a016421685ef16ea24f469086bc86b70d0472c405b80b2074c02d835b09ae14cc4e580dd001a17d41bf8b3317861af21adc05900b6242c1ad86d50d2a10c44c4846503b6217c61689d31c3e17d44bd862d16310d6e02c805b002a10b41ad84af0962274c2fa862d0c5200d40cc8b831d89274e25884af0bd600d449ec3411a7d0d6e02c81d31a9624f42fa863b12c61af43928ec70019016e02c845700b60d6a0e9c25d1b7d05e60e9817892c706446b4493d80b217ac5ba8d9c92170cec50d825b09be0a546b08c2d076d0d6e02c8457161a2b8c2fc86370ae22f620b9cd4b0b3214746c6803480b3274c5dd863710762eec31b835b00b22d444858253056e27dc26c800d00ce258c13e817309ee3b94190490b86b62d445dd805913de24f448585eb0bde2f0c5db8bf581ba2ccc1bf800c976f2eec1ad89ef127a016448585ef17862d442ed8e1718b230b40218bc0946b0a7c3ca493d86b627bc35e8bbb0c760d6c02c8637157a0dac73083250fa620b43f38809027224f41cb86f7075d0c8e12587e680b32eec31b833b06460354437886d095e30ac02c49ef88ae0af42fc84f908590d6e5dd863b0c6e15c41ad8457057a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe0c78c17043e01fc41b85e10ee2197c19e82c90872080401780330c32126424a802d0dbe096c0ee833505d20bac70e8de680ff091c20785e10eca252c03f833d087a01e40df407f848e0cf4207826100b2080422f8a390bc21d9c3b6876511fe1cec4a582e5043e2a3c03f882d11420d6e41b88230fa612646c2885285cb063c79e407f887201fa154cbf318721934177834c84c3063c6a54053849625b415182ed0ece1d943b8837705521b2c4a5865f04d62d6c3298053073627e404083270d162ff4581418f831e348a0f7c0591d15063e02c818f068230bc745418f831e09840f7883684c30164009859b0a66135c67f41ef831e208c255805915621f9c00984af03de1ef413082390fa5098611a824b05da057414f875d1aa620ec19286371a7d091e02c87f884730adc1298d6083df14ec46f418f90720164245818f09561c2a0c7c839031e0164255848b0bc21d944a587f910122d6c03c81ee844f10241c9899f030e13220f7c25306b506fe12d85dd1c2e2ab414d401d80fe1f4c2f0876f0eca252c3b6873b0ece1b2c47f8a390ff22024411882d0fce259423f82a305da092c00e8b5e80ff080441b87d3059217843b2894b0ece23fc30c87f91012208c416847d08fe103c3298b5b112a0e6c23d83990cd219ac303807f0756191a0c7c0590956122c130818f0e1604f20ddc4090ff5063e0df84af095612c42cd82610376063c316822103a214d426b86151b46177426283a506c611aa0e8c615144218420ddc59b095e12ac258886511be06ec26b85271c3e2cca0ddc4ab095e166c13081bb0bba137452d41bb895e12ac258859b03320b920c7c4af095612c4432859b04c2063c27c853509ae1aec00f81d1048e1d1a0c7c4af095612c4432859b04c215340c782e50376063c2ee8baf09ba185c53483bf08d6032c18d823903dd06ee2a6818f0b3606ec11381f103a106ee2a681bb1ac10b962ed852f074a0d8c004846b1d5a218479f4261896212bc255848b00b20cf41308c470fa61fe441c82a304b60a6c32e880884c30164255848b1976098419e84af09560b940048735074a086c29642e584c22ebc67f4261867a39ec25884af09560b94432826110fe1512172c33d081a016425584af09160b940988d3d07b21d2423183a5001a36d410d8cbb1b4620e42f0876f0e46247415c85de85cb0cf4318860f05ca035454f42e5867a18c4307800d085e0cf402c84ab091629ec06684ef08d60b941b1821b0a5e32ea217c8db13a215121f4c1cf03b90f862cb8f3c83270d040c9825d05350f3e133886c870f0d046cb423d940e003211dcbaf13ed02ee78f80ba839307245ff41bf8c8a24f20a3ca690c2d03be3228d1e8177045431a40a7856a0a5202cc059014e20e2057c82d1012280441140a7815e029c232846719c603bc0df80bb089e012408980351ad60ef44348f2516a21b5205dc23b00b202bc23281470d2a1b54218845b017627dc27b8e308177016411d8147015e119436a8a3307d20f3c1af8e73037e274c55e80a70aae119c05d8e61064a2dac5a885dd077a318406585c5004a08a411f8adb0bca1d9c3b886a50cbe08f41c38ac90f8d0e1e45983138c160d3211ec8990fb1051e11d80af1a6601640df8cb7014e155c11d8147015e119c7928435085a099c0588a391b1a18d40be857b070d05a626d81690a0508ee0df80af01de119c0698d5710d106fe07780a7015e11946718467037e113c0248113006a0ef470c83f516d621a443f86d51e4906fe057846500b208ec0df8e73122906fe05380af047a003c11d8059196e051c0df8914847b08ec02c80ef015e119423380d3006a0fd448a423b80b202bc23280a70476003c11e8313028d0da646d80250c2e07e4281423d8daa16ea11dc0af01de119c232886f019a034c70c8e3f04760cec1708d3b077200d211dc2db110e185a0dfc57b0fd503be07780af08ca00cc519802f18323c92077c05901de19140578465006628cc0178f25067a18ca077c033015e1194519802f08ce10d42168f2501de011419e81c9151e01c4058802f006621a46238cce830f049461c40af80b220e405780a700b2155c1b489d309560f840a3869513120dfc1c084b1095e00d4257840b0956122c11d854f0ae613fc065800d030e03c412b8280830f20ec79185e5053a2b6c0c3823d037d08ee2cb85c5047600940658e1717d600320a3c435085a39bc22d806b00c6385c0a343e186d202bc4e985a300b212ac25884af0916029c1f0820100690f86217836b0d2a0f84218845b104628e443c81531c610f8651c8abd105a20243f388230fa617841cb82a30ece1db43b28771116a1bec583865f16720f841d7442f94722af42118cb710761414027842f08b6025c41688090fce208c3e983970dde092c4e645058fce1f4c12582a31dc10da63a68adf131224fc1b4837f0a090da605384ab096212bc1b482550bba348c1b084e1029a0cf4733829b056a1df21b4c0cd015e029c02c855713a612c4257825b0b7200d4314836908161d64012436986f62a0c1b4800c8eb308ec1ea85c50c5a206c76d474d8956016421a842d08b636440588c8a875308fc0e281fb0b890da61308035039a220417040af80b212ac0538839015e0c4e1b58dd685bf0afc68e40af815e0c4c21a8e6f095e0b7c00584db077e) (q (ReplayFast.packedGroup 6 0x26441ad8ab11989010e38c804311f50b7612982b71136299c64d88dd032e3cdc004877c847b3554233846b088a0fcc172412d9d4a38da084c477102d03ce21e82dd0fe101a60348537056e0f72034c4d70a6e03cc1be8933056e094c59680690cc204241d0835d073e066422c80170a0200d4096857280d308f407985b700d110f616e8a8486fb03cc26b8537087e1bfc1bf8f0a847b14dc65540f389ae08f2034c4d70a6e140473985930b222f1421f837d006a005c0128933056e094c0798069087a1b8404985c880d3022c034412d811604b4034c069016510f64f98458885f150c461440d979633b4171410f81ea043c097424388a23544228853b04860f96046840708590a3e30088168487313412184511c0e18dc2a085ed0a76101c0488093051e11241298a4100de0f945ea8e7d00490f961eb837b026224c400684bd195a00cc533428f97020d7449a800d07ae00cc65689310689090e29d84070a8202441218bb5170200840388a40848711442a086d5081a14ec20380931c0e17b431b83e5097a00cc2188091002a01c4010801f070a3194121800b02f60a3c0de440d962e10c2203c451173a224a1f2c5430c7a2d021f0c55319290ef60098ae087731bd44a58c288733054c138439182ba15445df438387220e5442a435b97322bda19ec62d1b290cd629d85f4863b11cc420430f92d20efa172c11b05bf12e400e84be824f007409342dd8822103c401424589fa20420cac165031207020c7c22b064e22ba0bcc2c517ed05be12a827d061e01bc0fd8024814b20041ba882a80b30d0431940538b3618ba00ec18f00a601640098ae305ba00742998560803b00740c78a4505ba014c31d8059014a15ec5588e0d107e1d3c76c40a5803a063c79d401d814a014c02c8013003a063c4888034814b0164029801d02de18ac31d82dd0026063c679819508ca02945048d08814b15c402c8ab108ce11946ff8035001a0ee40658025014a3ae418e8178814b0164009853b014905e6122817882df014c02c8013003a063c0b7863485bb063c3c2805285531a9416842619aee3082123c5670b8907be2ca86448393135c2988526837f2c4c3dd405380b20724029818f08ca0fc40df41c9831e007401a8d0d00b23a2c0c7801d00a600d45458c0f0b3a36246bb88b114fa2b046c541a393ca12120c5c0610405014e02981ee81fb137c38c40a58c6a0d0c5c1885e80bf05c42844053907200740c78053106e293c60740539012016402f80fd105a063c00e800f03160f6c12385e10ee2197c3b68a0d0fce014c12981c9153618d41928261014a068c3de89c1168e367a0d1c2b30345098614e82ad1a9a0f743de82df077a05c40308da6814b16042f087710cbe1db450680a50b4e0f0c2038b5d17aa265a0e4c05f105a091c2f0876d0df62f5c41140538bc21dc432f87d305460bb4029847f0d7e11ec2618c3a834705c41c1418b8b4616745268634814b1dc432f81c90ee2197c09285a9014903f602f801d0b46063c434859d07ea217a02fc18f143220dc02f8838814b1dbc3918765129612645ad80fd0991017e05289cb00be0abc1518adb03461e5a02fc0a50316063c50c80590bca1d9c3b687650ee21b2c506894b0cbe1fe440487e70fa6103c23f805f0d7e1e940d187bd16462bc41938b6708060f9472341a3909a06440538d8f1119029e0c88da0814b00740c780a7055e0a8c15681a306861f4c3de80a50069068e14e86350b3200d40d182531aea0a54045879483472b6c1308796814f01640c5818f143200742f287670d96068c01a83430fce1fe416e880910460aa43e98d7504a61ef447c87a50116029a16ec5e5068618d42bd80f90ee2197c3b68a0d0ece1b2c193880910460aa43e98d750f7a391c6288555080604a407582dc85531c4c02f87bd0f4a09860c88d8e834701642f287710cbe1db435a8a0d0316063c00e83db0b3218d419287e70ff2098412980a50f7a08d46cf88f917e611ec1a882eb05de1e943348125056a19d413d81530346040a052ca1900b2243c05289dd02ca31e400642618bca1dc432f83db0ece1b2c3e9824b0d7e2ff46098f12814b094c48781911c6a32e41598c7d014a30c40de418b831e016400e88690676096c2cc803501a6239c17483b7029229f4667807901160a7441c8dc90bd105be2cc8034827b137c0c58956803b016400e82610025007641c818f07c20072084c4d71a1d00760c7816f006600bc0c7813d003a0d0479e8c47158211945198261001e17843b3876d0d961cec3f382a90212385c4fb815312c90aa64168f3d0af6016451c850d071a06fe4588449011a117200ec01d101104f600e833d027a165c5458808827b04f419e818f003a00bc0198059037e21a412d8c47199e0a6c14e80790bca1dbc34b8b63101100760c783e1031e00740b7c26100663cf46748d6c827b063c19e8d6c80ff22440b78024803b063c00e859710f5007641b80590872098403f813d003a063c00785e10ece1db43658a0d0fce0aa40a9896502e21ef479e82350af62b12154c033031e334c08441c98552214a00ec26100b210e4123807f027a00bc019818f08be20b400e8f3d16ee311c1a082530526287414d401d881e10e42f0876d0e7628e43b2894b11421d9c47f820106b6007203fc07f107106fe12a83110391) (ReplayFast.packedGroup 6 0x1cec37d870d11fe0e5c1ba84cd0dde247c1d888970342084a02ac0770a6e15ac02a8aa30a8603cc31e88f306e60dc415b825319861e0c4df88fa88031284095895486e715ac02a863d01e623cc1b98077154610642a184010bae174c152815d0ad2225c45f89d68ad301dc2a1856b00aa18f40798a5304ca312471944f789221fca20cc81308221fd2200c7b708221eca1b9c79b08221e7a02ac05508a218f455180770a6e24242168a630bee08c620382850c2a17745348c6480ab18f42b4863d161a298c2e9856b00ee14dc2a18aa30802201440187b5100e1f7c3ce87cb053e00440ae871302561b3c368886b0d6a1a5c27581a519a2028c1b9817f0462015427b4401882e106420d88130f6e1f343cf87e1102a0a7c389801102561b3c36886b50df61a5c05081a508022f7a38dc8e90fc91c2e3f986050c491bbe26683970dc2273236dc8050fbe1f2c3da8851100d18963fa87dd0f661fdc42887c88ad701dc29b863d0db6004a27bcb270cd90dc63e684110f9102b627b87ca80ef01dc31e85f30bea0dc42b48c490ad60af422c8aa314a602b22b5c63d0ad20dc462489aa84271ec412587ae80ef18f42f985f506e2391430a82eb0ad231242a78aa30db6114422b82131ca601da1b6c32b0fc1084e1b8863d0bea39142f984510db60a742b5854f1546084c4098b01100a20ac20b8a4b04821bbc1ea857b0b1e28e450b882084271b6c109836d0f6e1f143da848d082e292c12086ef07aa15ec2c78a170f750db636d856906da1f6c3e687cb15ca292c20b82410dde0f542bd858f142e1f421b6c6db0c2a0bac624815d06da1894517436d8fde1f7c3f08a4b09d2090439586ef12960f54614858f0fc9084e2658a39107a292c2c78a19152a0f5203bc619159e01dc370862280ef0a743c6878b0f261a9432f807704261ca43f1407780ee1f1a109c6cd0e5e1b845df8cf902ae057c5a9824b059e084c1b9836d16110136026800c8deb18c408e862e8b2f00d416f859711111bbe552887c811f023c00646e195fe1f9a36fc53b10b91b76112829a8d772c2c60642f1993630fc44e42ef864e0ca417782f08cf70cac2508b25115d19ce3e58ae5092e00743ed465d89e627da329c6370c6618c478f864787f60b7a322cb130f0e280a316c53b15950ea60c8853914fe355408c8ce51af22ebc26f852d0122021c6b28015075205ec0e0462b8016137c57543bd89d621ac3b684230bce0ef442346298bde112a303c0311c550d6611a8a270a9e0d6206bc0d7077a200206bc8111086102416284570bf2035c415842d106a13341cb836b075e1bdc37a88ff12961b74613881e8b9321746aa45bb85760cd22d7c065001915be6f48e1a8acf094c15b8c59005e04640cd8c9a8663162419886208ac32a544bd42598a6a09622abc7530b5d14ae2938f350a55154e6c5852f09fa2432282c45d089513f608e8a3a84b3135c68e425784ae096400640e7882e039a27cc01d100513de3ce87b50fe21c1c402431d863a2062277ce6f1b7611aa269c2b5165d09b6608889f1829039e24f894d182100060ab800104da09a40738b0482cf029c0b38191109a222c08c829709870e845b544af88ca076c54444698c3e084431144378d6a1bec4e38aa107610b0e15d87bc82df0994176826902de2cfc7114213963a1eda0b7c4690fe901ce039800704260c4412a8073008a05ba109c25506220b9c47881f11261050e03984af0c6e2674437893f15be3bb2039c4af0c7a0b0c12a83111262050c10982b704fa29ec0394213842624c42b7831102860b0c57488f1056e3372109c31104aa05be15b827c828724c425783110286236c2b6806f02de30042f784ff086d050e26184d3028612bc498863d0aea0f5c2164143895e18f410982c304aa0c442f785eb04f600540a181ed039e086c0e144d3895e24c431e8637058609541888a8f05ce0c9408a82b704fa05bc62083d107ae1194626842d0916226c25f85eb1cbe0fdc3ba85dd001a2ee43bb84cb02fa20f4701871719fa1e3438d87390a1e13163d189b1105d130e498831100460adc0b744b989b21772161c3110586312c558881705860c4462584b188de1fe2257c3110c290d666688359169906e617a8111199206e400b44a189222b52154c3170c25048646d856f062a2a42060c605017e048419484a100fa0aa433d40518496105c060807b00a22e9c33986d08957305424f8b2a893317dc4a085f88817094c68e43d587aa102c0fb4495832e010a088c2c304a6250c5978111166d121629d8253121e35ec5964167909a0e840c8853509ae255c0538ac1001a097453e816712f1118e1bf843487730ee4269443f8bf615f463684970ba627fa205c40b0046090221ec83d06fb007440b423b9cda028a0eacbb7175a25a462e40a9856e01a405481d50e4a08ea16ec75f101d075615b80a91946005429b893308a2264458782531aea2cb40c88d5503aa0c9408c8baf00f20d146bc8dc50a5a2b3c1c68ab9101e207444f844081530adc4c88b0f04a614dc499806906b60b740548b2d1aaa08f40248bae81530d6c5588253056e24cc75c80a9052e23741be8199022a0d121bec35b1562094c15b829711ba0664533846685bb0adc4c8835b15622c3c1298537126601a45b9823d06fa0b7422284ad16d20a5a1bec2b704a6))) (q (q (ReplayFast.packedGroup 6 0x37cc0eac2bb17ed05a600e8065133a011c0048013028a238c1df83f11be614ec0a3c1910a5905161e8814681af011c032801309ae0372023c0650026011c06b816900162ebc29985dd028a223a0b4c533175e00340ed84650ac22a541d082de81af00dc02380d714f628dc30b40d7808e0194009801d133a3ab406b8b750019035e0238065002600744ce8ead1b7d011e01b801d00ca004c06b80710776003426f80470c2e267453482570bb9035e00e80650026267429d8df3008e01940098f050776003412b8dbe808f00dc0328013003a0f44038853b0a6615d453d81fd0c2a17b40238065003a26746f9407180e22edc5d6830e81970e843bb407187ea167c471802f175e2aca032c037003a014c06b895b019610b4626843508ae17ac73782630c2e01c446d806f00ca1af4245889b1cbe0754243883c80e3035c06584351cde098c30b83d1085a115c01b81fb04ce05a403841fb806e032c216845701ae256c2f582630c2e10d473783d10aea07ec2f78c4d003a3bb462a8775051e08ca131c0cb085a115c06b84351cde256c2f58c4d006e0074307814b0a12098c7768f0504e60eec0068dbf1d95098e737826700e229a40b4cbdd1e5d052e07b81f904f20c6a065c0d712b61a544c484311482115c2f585ef185a005413183810296032c3078bd501e20c6c1b481f903ea05a42ed81c518b1032e4c4837f0c2e236c0658b510019098e06b8989006e1b540ed846513be035c34a84310daa11944ad8a4103b60b7c00e86071312115c61685ef0bd62c6454a414b86fe0e0426b8aeb06d217740a581218196003206bc12108ae035c216414380c62742090c01d028600dc78a8451024227441194121800e098a038c071187a3cfa06bc2bd14362fa42fc405380a600746f48e11006e2ac406b845108ae0484119c837107a202441681391c06125c102cb7d0465035e029801d1bd238440398ab1006e10b4218836b1312013c066826705f60cd412182c517ee035c41b88231012081441643358fa617442e688230f7a0574275829f16950bee1c088db1a790486029801d1c222ac46f480731e2a014c00e8e11156237a46e08121006e11442f58263001a13742ee828f06ba110c4ba81db0ac10a3e00684dd003a10d4295836309dd098e00e80d504c621bc5ee889b097e34441db412195622f4c30a84571a7622145e34053851e0d2c31b82fb0b761b841a5828f066a18dc17d8053091600dc0908946866b1b84147834b0c6e0bec19f8037106e01cc3e986310af6174419a87bd024208c4411875102ba1b3430a82eb1a510cd61628334867f1b8419d828e80a718cc4888053067d048631b8dd104b624f419d81210c210d2e2fe883a85f70a3c37080370c6e0a9612d833b0b4a18c41fd8f1f0b3a347c10f81dd05d20c5402480d8851f0a3c41e423196261ef2109c53d1455068614f885b06020e443bf4185830a28d43cb418585420aac3d740a595562c8c3ca40778966341202ac01315f501461c983ae806f02942b580770a6e150c31e80370872294c479805100e60adc48482530f0611444b88a650fe61ecc3ee879b09ee18040a9832b00220aac09589550c450146531863d006e029402a856b00ee14dc2a18aa300a211442fb82310859014638587dc806f18f462487e7014a01542b580770a6e150c55180370fe6181417d8624806f01542b580770a6e150c55182fb006e204c3db88150f9a1b8442840378c0a0bec31e8b0d00aa01dc29b854315461b6c01b88210f761e8c75e87d10022057415286cf0da60bb412586b50bb201440d28cd109a229e41158184806f2a8c03b85430a6e015430282fb0db618f45868397129e185417581a10b2e0f6c2ca887d0c62122c19289830e1a1c4438a86830d961bec39d86990cbe084c01b87cf0f72004415280c1025611d41d9834b080a08ac5b64037872e133448f836d0f5e0044155812b1332028c050803717bd0db6125868084271e843ca87130f2d06861cb86f5068615ec6078a3909162852079c3971426260a056c29505261df4003819a814b029403b863d14960dc4052863d14c603cc529842300aa15ac03b85370a862a8c24584591212068405640f3814a18f410980a514a601542b580770a6e150c551863d05f60db437080f30db50db603b8537154628e2079ca4b06da0e5c1b9857b0c5e122c4e680f30f9e092c3f1437398d6122c1b8ca4f180d0db63e888210f761f9414f8a1e8427169415e825b06760a5408d8d58814b108c02a856b00ee14dc31e80a500e6084c2378815103e0db4569837112b21e2440143718ad601cc3f0881f00ee14dc40a85430f6e0dd421180550f3e0aac15b8253198616b40a982eb11561ccc4d6421380e601542b580770a6e2a8c31e8813104220ac72b8601042623cc3c4880484272a8c03987e30ad6204c03b85430f7214dc3d080110f721e8415582b704a6330c0a98400814b108c2b58aa315de18f405288f300aa15ac03b854308de1edc3e687070f3d029621180550ad601dc29b854315460dc410987db10561f1441a80a502ba0a7c26683bc86e3204c40187b7102a1f341ba815d11561cac5678c68842718f4624860100ee14dc02a856b0a862a8c36d849f1e0e03cc3e8871b0f750686354842313061c3436580f30f9e1f8c3d0824b054205ba079c9830e22) (ReplayFast.packedGroup 6 0x11cc2f288170eca232c45c83a10a4a18845b5898e894b12943b144d188fa11443fc41f58ec607d4252c0a90fa6164c6bc80710fce096c19c8473102e034c6e083b683eb1d8c2c7883d0af6336c41c413d907204f43b18591006620f46e985e50eca22e41c584d10e12255c29387bd032e0e7c2528b6b03e9134641c813d0bca1dc432f8765129622e411480330bb6137c26e84d10f7a07d425244d189ba137c2ed87630b22064429683f709a201e47508c1509a7119c40b44d18322243c14d87d3064a2fe209ec7630b22182424382af054604f438487a50fa61374705890e83eb09040fa81eb0e0a0b9c19280d51822205a260c33901b112961e6860b0ee2197c3b288b90fce2b5419584a51df212fe1a6822b095d12ee6bc890d0a5901c655c807104ca007417b40718ec6150c267883d0982202425f8817097601c2267c01d1571130624b847d0ff21d8c2a182c906e20aec05b87a51742396a25fc7630a8611dc3fc84bb88a2354225ac63b05ed02662a780a905ee14dc31d893d0b1e2b8c46c85c106860fb401a408187420e8c049897d1cf100a624b85e5079a1dbc39185fb0eca22e44a5876d0df6120c25a802911d624141c98823083611042ad866d172a1a3404c8080896b17ec2f287651172187c23486230ec6168c257810714e2208c2ad858a895f208c2ad866a8947129c646448790761ef42438e0d055a0a7c41c87d30152128c46487f88947108c24fc0130211121e3de82ab0f490f2e45d841482270f2c089800687973a840898008807700ec1e543e39256161c1f1448599ca0a4a225c5871159110e251832f0c450196242806482cf0aec0b3440b88161c8221fc2b704a60a4c44e81191a2910ee12981d30bba1374006443788ae32920bac14102e9109e24e86628833102461c81030b66161433a83e088170aac00884d70d6a10dc576894880eb115403a440586fe22a2200c45116a210b41bf8e79080d0f76205820307ba0c2626c800c82b7133447f899b099e23fc365815b06122e9c431403f8e1e1ce421d8441123e00fc5ef43e78efe3c0c076c78d01d902b644d8a6701590f4624b878d090630741c584690cd50eae15d8498823f047c4a1415182a2216219fc157067e0eaa1b8c3710dc10ef62e683c887770f9c10486748763095c140439d8ed219a21cccef71d7d0e462aa82fd02be2ef21c5c32f14dd0dce2c289d886e30074708433f8b9e174c2eb8426866b18dc318407582d201d2131c60904c50a9600e82a4866300dc3294145892e333205dc1170175049e0a2812684bb180c198418b84ba1e0206cc0cf1551019e12984d2801b019c00640c981920032067c0cf0019018e031800c80c3018400640d581aa0032022c0450019002600480d8800f001c06c4095800e02520b9c7bb0f4625244174091812212d4259890d03150246048817303171dac19a40918316024419ace1713ed062e0c58015006600c466e8253089635cc62c817104f6117454381770bd61cc20c5c25309a6023466483430682356c5238d730976066c0c5800c86371e9c3ca8b230f310c3e3aa89a085f7187c56a8dca85e3291c22442c5905e1f9440a87bb0f4608d433d428f89221eda139c9eb1065098e6418e9c84bf103c475423d8c2e1424175839883f710e424681fb1bb508ce2ed8297029a316203ac08d057a005c3c1811100e907ee00e8818837301b471840b788ae17e205ac295016e02d476b806b025d05ee2998af282d30af422a8b3b109e0e8c0b4811d02f6176c1ce41698ed605a20bdc455109e0e8c59d811d073a222c12e825f0aa505e652f8957152a0a446b941699b16111c53e41458172151a06ec50b003a004c0a2845101ba20220a2c2bb0172150c2fc40dd907a011e0238043104620ec05c8543147201c42c3858901ba1f4c0b48cb50f49037602383970b12161c0218823107628e4038819d1192037478181450a2605f417889cf140d051639d878f028905a61cb8497033a014c06e8483098205143c6872f0e1e266c220807d0cd5051602980ed9b32246206ec49700a61dfc3bc870f0e7222e42208513123201e4161817d1449035e4168c6d101102e60238071008615c406e8131003a010c05c80d7189a091206ec04300e2011c00e80dd048a02e406bc83d01ae1e3439c80ed104a10fc41040ed9c06280441640dd8c822d0206bc4970add02e6021883a808f010c00e853b017202a402340b980e2012e04381d5002a114429d804a809314ec15d8048810f115c0bc407180863a2a032c53b0576074c00a8049975201244bf404b857606445d4897f0c5601260f9817a808f19044db404380860194009801d133a074c0238049002e03742ee853b0322003436f895706c612ba023c04300ca004c00e899d00921774129804680930af400e85db175e021c14a8169052d011e032801303a600744ce80dd008e01242328a95095d012601b814500e1011e01b80650026074c06e800d0bba010c02382bd003a2674299838b10ae01242f581d0809301d4172846701da02e2023c2bd00261154316808d109e06e44a8801700ea145c06e404380ca004c02380d70096002412b8007003a267415b81fb0086012429d823d118507ee00e88dd113a05a668889288097011c0328013003a26740b4846b03b6012c02481fb16d226ec6f941fb88b2)) (q (ReplayFast.packedGroup 6 0x14ec51c82710c22153c13f817d0362353c1e1828501e6205440387a3025613143908727141a11d44cf8c39021b01f408640f3902e03cc4044285905e2064079880a84ff094c4dd843f012a13844fb42718af60cd419d82018c6e0742052c1310af60cd419d87e7145a18dc5248a47064a122c021820104e21f4c41b80a50f7a205c40483b90f49029620487a3014a04ac6bf86ea84e314cc0e84201945a18dc5248a47056e242422c865d03ea151a098c201003a20f41388533104620ec29d8571026238046268809085a125c22b892684e3380c41d88370457133c107c9451069080655c883a81e7105c07941ff834a13c421941f588763ae20b3cdc7106501960b38064835306a410e81cb88ce11ac1f980348353034c43841a784ce10320c0c27f08c6095a0bfc17f11b601bc18c843509fe0dfc1d8417f830205fc36c81a589b60c220c0c43502ff0e04782417986fe141a0adc87704e1056626c8e7882a3089471c413d8aa2320a080c53b123503b62ca898081c723fc273836b1899032e22b82bd0bf2150c46487d30052208c02981510f7900fe65587d28053133c6e9883d007e20e42f08765117200a4038c32f152d00a603884cf1ba620f43b288b91dea00a451c876d0e76112c0658483095d0376289820f0a19035e197831e808f0ad45ed403f957200fc40480290026313401f88090052004c228854f026217e42038609003a0eac499828505120bdc3f38a1b06c2319473c8a83029e0b8201fcab90132011c3e98071072e014c0148a39003a004c464883d0f4a208c2ad8c6d03b2162406e80ed0f7a1be401f80111331026624b848d0879011e04c8071087200a451c84cf107a035c0238ab8813301c430487bd090e02640bf80e30f4a208c008830100e20e5c02980291472032c3b1854f0ab605745aa815b0d621bdc39b81a9076619fc11483ff0af6171c31d83d11079038e3de8071013206040148609090e0c040298a390ec6208c0ae8101161a18ec071883d03b20f9c366870f04d2175c4c14101805203e624f87f8813300a41328071072e28e4289873711fe026407180f90f4a2c3441187f906ea37aa07cc0290f7a01c41cb8a390a261cfc35c8011034a208a071c7630c76370a04cc0290c12121c3de8071072e28e4289873d0d061cdc3658301019603cc0aa85d7083609a413580e902b1020608b89e280e320b4014c07110121824267883d0102121c04c80291071032e2ac8822813f0fdc35340998102133c3b180a91be6027c3b181f500e202040ff8537074a26d4296809903321f9c2608034813f1d8c29b808103ea027c4da877701321f9c55c80d517b9027e3b180a90102133c1cf83f707e20bdc23987e7102e072c2364081899e01c440481f50ec6153c29c8709028e176c26e8a6d074a04f405482bb075101c60fa817900e220f4553863480e3032c1d08b6b02f20204049829b03221ef428f852314fa0e340fa876300e22dac049829b02fa0a5414e87630a9e20e42f3876d0d6a1bec04f87a500ce1f4c46680d90fcd027e00881a718360eca040c0f90bf605e406583a116d60e8c1c68763082600d414d8293040201e4040808d053a14dc29c87a510721ef400885e7013e1db43b2876f0df622e434b83b301422e4c1e383df01c503e62fd817901960e845b583a3071a1d8c07c8413006a0a6c149820100f20204046829d0a6e14e43d288390f7a00442f3809f0eda1d943b786fb11721a5c1d988f50c4602841e3810101c7038c25740f981960e845b5817901260a6c291876301f201c605487d300e2286c3f340f9907217ec06583a116d605e4049829b03221ef414a829d0bce1d9445c88f501f21dc432f8ef90c160f3425f417981960e8c3b18609064a13bc01a8343107a374c0bc85370a7220e43de848709ee179c11587710cbe0c4a0bcc0cb0c120e8c277803506860ce40fa8763096606441ea81790c7d12ce06583a309de00d41a1883d1ba6045419c811d01260c941d08b6b052e0a742338817092212ca277c0cb064a0e845b581f50ec6153c304820103320d0410b883d1ba613bc27b80810b860a5c314863e89ef1d8c29c84f70a6e20e227bc609090e179c3b287711df222e432f88f50c160f3418f84ae89df032c1a0883d1ba60cdc0cc832507422dac2458447052e0a74259c76311da20e40bcc0a90fce01c43e940cb83ea1d8c3048147090e032c19284fd0522113c24581790a5a14dc41c85e30eca22e42598341066e20f426acad50fcd12ce2458609006a1354259834b1c0905e60bc854f0ec607d40658291089a113c27e8609033214644868a4707da1704268863e82f31d8c0fa80cb0522113c27e83250c12051c24381790a5e1d8429b8b69148e20e440b83cb10790a464da8e790522137429740cb8ec607d40a389b50a9e13bc41c80a90a6e1f4c06585270a5a01c45b58e7916321f9c0cc844d0e0a17bc2e144ef8ec607d427781478a72051a277c1f50c121ef424385e70ede1a5c277844f094a135455c44ef80f2023458a87a487970f2c2f3428d8bb60a32252c1990eb61d820fac6090ec6163c41e84a5107235e40fa88090126374c2bd84f709de1f4c48784870bce27a43b288171172232c3108525131d13de0498b6b0742232c4f4881689df129441c87630b1e20f46bc81f51012024c6e9857b0546) (ReplayFast.packedGroup 6 0x120c1ce425189023bfa0ebc32b18860d2434e864d03ae0942205c32b118a311456a41a187020682138c4db09ae09c470582b508150bbe11a88f916520bac17789950b6505e626c8178896710b41ad44af980e140a24fc0f1000d125631c88d8890f272c485447780c6003416344038cae240a1eec2b511ce2ba460040f384b603cc1ccc3dd05d10896112811d1a590b462ac864c83472d6433a81a2859b013c283836b12b9082e26683e3073104161ee82e081bf03a4201403985da092c37386e50d9a1a9413582cd05a2082c082803901be19da233cc0f10fa342215fc33b04b6165432382e5022e0afa17cc835003a20520c1c2f903610376266891f01ba060a201c4030991118e2a18cb487b70e0465741b5836a21f215fcc1f190e0a6a03bc0771479051e50c858f11b2051c1fb8d08818309c46d34059803a205458f882f08c61e8c233803f0c6e102469b87e50256007440a847108ea184430a854f11b629dc18c83d5100e01643e882bf01820f6c61c4467803a119c40a4463803a2054231846788e620ca231c637161908f621a804f047911860f48bfb1e1910fe00989ef01950e8e0d3843081fb137c26e806101f908e62cc859b1b1200d46bb8c210986113a048c239148e024468485990745024615b8253087a237464d809109290e8e684829187460a442274109803a04220acc159143510f60b480648877329461b44339676213c245838d13a910a608e890c8193032402640c389ae2cb448d884d01862daa212c01306b5102e1018c5887ff05040cd40a1802202821f8c63b11b10f9e2cd8b41148e146c5da43e587ca2a043d743e5800a1d3c4d043df866218d21afc4d906be14021eec0f102250f5604c880687a3026440443c78572382c14b43bf8ce21b1a122c80f048a11cc27c42c98d1a19e2076c30319422a72040c63b0592020407643b98aa208d4601404983a601220ffc1ff13ed03ee22a842901f601d21d8c6f1126d0ea60b88541058207040e282151862268a1d2c53309ae00dc48d884d03220e7e1fc8a0b05310e265068b1281db1f9c5d280ed0c5d020619d8af90b72046c040436393da260a198c033005e0b7a0c1c6790d5e060a051c12b055602846b780a283ef2bd40fb431f801a159c68a431b8af615f419a883c862713143a989a080b30cc431b803700b233a437a430982ca38d2023c253008d07ee0fd880a8433135c4de821912c50be61bf8e4080b30b7c02c8034857f155c264428b8fce0cac5cf831a830301b415f8171030109be1c0826e848f2dac145804c83e7007c12381f311210a4e0b88c53058228142158180851314fc15983dc850f3bbc2f442858296141a13fc95f1af233fc01a42799e121f6a138c4d909b601820edc25b03b600d2137c5650a110086010800b01a600bc12d81db86720eda010ce41006236ac08e81db077e008406982e901b2052437980d3131210d408d811d04de09dc14c426f81a6262421684350236047466380b1053109b66e880d884933514334422b84f209dc0e241c385fe2fc20d2c7cb082e1f3202ec05d100d062e15c818a8343069421a416398c2177209ac005118d03ee22b81a081c315041ee40c386c616dc1ae89f080bb13344024005800a009e267883c800b234c55b800509c600a2002c8d3156e00142d186a50656324c07083cd0496026c091400591a61a941958c9301c22adc1e68ee30496026c36585ff05f2070c01c86710cda19a435586c10d0e1a6c41b885b000a28bc150805d08ee1094061802701f61b5a002c13502c603841958265059206740028b23171a1b8c01385851172030c2308388838709ac137829f026a20dc338885b0385083e1298cc9180a2cba0e1c6ab02c506c62ed824910e906860b483e4814304ac15580a08263018c21840f39b020b8203dc07d00f62152052c9b10f3900fe01f80f3014a15ec0e18131034200fa080c1d5020206440d884590bb602ac4dd4131814a00fc05a81310f49070e51683350c6e0d0408e85f5006a0a1c1fb852c826315ec05280f3016a00540d887bd106e102407980a50af608d400882ab0262070c3ab86eb144e22bc70683250669070e15580110256102434b86fd01462e445a6413189ae1984294838d02fa04c20d8cba90202064415d897f0bb60a4c0f98c08834300741ad41398c6e0d6a01fc03f107904c61d986b7138d03ce41b803f0af6083c079883b0c6e28b451f8809106e00fc107882d0262007440b87a501e620ec05286370bea0ee41614131807e20dc10780f3014a20ec31b85f3003a115c57e40f3906e00fc11540b79742128201fc8370c32029405b803f01e61fe422b89e681e7108c05b8e8a807f1e9405b8619014a190401f80f30f7a02dc41d8e0300a6068428a88230dce1ba426b86b30df2283409c835881e7186405b8641014a295205bce03014a15ec05b80f3057604040c880a7002a176c26f81c103860a4c024816d181103ce0528043016e205c24887bd0f4a380c49388230816177a05bc0a501e602d615e80b6814b0294701853b036204c402188170a66208c00b82711192115c4d5816910120af412d8e4d016a0a4c03c832504d909c640b8491124d029641e81310c6e029458681b1826203ce0218afc814b15ec09886370dea292401a83db066a0cec3f38a2d148e122c02180a51272)))) (q (q (q (ReplayFast.packedGroup 6 0x47c00e883d000e232421c829300d200fc021812c823f23240938079121e047a093c81701323034387871f0152177a08fc253139207d208dc2530e320c7c62c40f98486114424c40e3800e37ca040c081168501d600e881700ea0f543dd87a301f2038c41740f98b461ab402c882080eb007400387e700ea1ed43e5879d05da03e440582dd046a2ca431b86e90cb6184207cc01d006e0b7203ac01d102e01d441b80e3806e02ba03ac01d102e02bc00e88170c6e168c2468417185210243888363141a04ac308854f1575009e04f8837003a205c01380750c6e02be239883a804f007404f835b0c6e00fc308854f06f228440134075813e02ba013c027003a205c03a8d0b003a205c00387e705da11bc74640af968210042a34027813e20dc15b80170222028400387e7004e1e54204812b015e20f42be8a030f221c8c264848b051e004c00788d0815f0adc04f801d01960d6c22888d103fe151a013c0a1013e001c3f380af107a032c41d80070fce02bc01340cb856e18dc655865d0e9502be2be86448143027c00b80070fce1eec4178409046a02bc06587d1022202843d1871f0ea20aac6a4812b0e02063c5138329065632841e684c501d60be4247866a81971eec00387e705da0a7c5948e4f023e1e8a057c09f105e1ba4506803f037d028635986930f76027c00b8111056e1e8c0b982ab0256004411d409f806e20ec07c809f0a7a001c3f384510426234415b82f6813f00dc41d80f9006e027c4648007015e233c31d883d01421b9453940a1814220ea057c2b7013d028601488231472038a04fc0371076001c04f84cf1a05027e00387e7013e12d4467409f800e1f9c01b883b000a1a4415e8c4d06d6101c03c80af013e1eec05087a2815f1ee405087a0813f001c3f388c1058502062be8ea6804317fc3d787cf06560ee2003c00709e2096c02180af056e0af401081a71b5a001c021825b09e2177405782bd056e00840d38a41019a30b414d814d086e0352010c0af056e001c02180cb057a020412d84f10bba007441e8021064a0cdc01a8bdd019a099c52083d1086210dc21a809f0bde17c406a836b070a31844d9802307a6131c72887168197001c12d84f10bba008426d84d709b2100406a811b09b2136c06a83b706620f12057c25b000e13c42ee80af11a22fa462640af800e096c2ee8081015e136c26b84d904663a045b8843509e102be003825b09e2177401080af09be137406a80cb02370cdc0e540cb84b63b141db40af8102001c021883b04b613c42ee8021046602bc19283b5029a138468a80b50196049a057c007008620ec00e882307a200a412d84f10bba132c41e8cfd0e5a1cac17584e909ce054c1b589a3086a364413381a88103020419284f10576001c05788d1003a20f412d8021125e02d408d8d5519fa1cac2ee8703029a010c41d84cb17ba033406a82d709b210dc0148cb902a613a4411411b985a2f72057c5410a8614ec093408192460aec00380431076096c27885dd004226146568295076e035426c83650172392c21f8c2c80e7007c07883e8800f01cc19d84f104b6001c2ee8081015e39e41b08c4c815f02bc7508c2d06c23642057c2e917960edc53583de810301cc278825b0bba02bc19d88dd052a0af40d383a3148210d42f783610b4a18c406c8646800f01cc040833b04b6370408d829b03262a4c4f180f10176001a08dc073015e020419d84f104b604c46678c9b057a069c08d8a410129046e78f811b10d104c60a48399152502be19d84f10c6e0cd42e582a507ce166432382e514fa307a039c81709e2096c41e8601157220ec01b8073015e177414184dd007e0d1c4048131095601e41fe82670462185c17382e303e22dfa118c231157220ec03984f10506012c057825b0bba137440b8037007e20f41a388090262061461987930cbe0bac2ae43fd89e2096c2ee8431086a01345e88c610bde185c16b82948263115c098434789e2096c05785dd050613742288e791126113460f8b9a85072ae441d80af046213c412d85dd00e600dc2708437062a3cfa118cab9107600dc12d84f10bba135c40b883d0c02100456782311c36330414142319572096c2ee84d7102e20f43008acf046102be12d887f015d08c641d8037007e00dc41e8e1b0f1e28341188836815f37042788ab9107600dc40b883d0c020d1c1218acf1c361e3439c883b006e00fc0574347907a205c2488347157220ec41e88170c0200dc70d84c309ee0ff43de44c38f1e283426144f784b60c5416b811305350ff655c883b00e600dc40b883d0c02096c70d878f0f26283432f84c305d6263417483250fa60a7c5988836868f096c1a343f187fa00d2040c33b07e20202278cab115f913be092832f069d130e01b803f09f6185a21bc5dd06c210b421b8434854b00dc31b82a4898320f4196ce5308290bfe1518bec81d3174407441c39692157c0e181290e860cbc1968b87005905762e785cd08fe11ec324837518fe079c744815d16062d2433284091e1d03a607482ff04d50d56188837085fb2f845c5424f899a0a8c695846102be093c30e88790c960d54490408599de2c0c04282fd1a49104e12d8a1b09be137406c8e791ae60a6a123c08d04b62cec22783a11b062cbc14d8a7d0162091c0678412897f025c67780790a090e7633a82510693) (ReplayFast.packedGroup 6 0x1e003847d107602042378007809200dc00780070fce004c01380210f921fdc12582ed02d210f43cd81851d1a1ecc0dd86e70dd21acc36686f9141a05bc26b83588043012401089130042009c0098037001e001c3f387d100b20bb401f87a302560a8402a8e4f120e308a01fc049006e02d402885468043009c0098049006e001c41e80211d3200fc05a80fb057a03e42a3403f801e1f4400387e71bee1b94002883b04860282010c83d0092114401b800f000e1f9c0258169030a00fc41d86411d52228c01080050dca0a2a01fc049006e05a4025883d08a2001c3f38043007e014c26b84050859014e08f8816804f004c01b800f000e20bc3fd804b1c5a012401b801d154e08e4516831c8027004c013805300ab012400e80af102d014e009801d0272003c0138013003a00dc003893903a20d6a028c2bb011a115459d833d0bed004e01382bb0092003c2858037000e1f9c41e80f90c061fec3e480130afa205c05b879b01f6115421987f4804f003c00387e705ee142c013804980a21fe4028805500a21fe40288037001e11f441d8065057a0174034853b032207540808075009202ac1cf805280eb07540c8853b057a135c1d289570156022c441406580a211640ea806900bb007457d4053857614ec2e44051806e003c029804b00a201743e587d50ce61024032883d16c20812032c00f006e1f5420487cb0ce6007440b81a508e60d8c41d812b0c6e2f8c3cb405d806e20dc00387e700a2014c025803700ea2f8c6608065107a1904021881715a22b543c6878f0e1e1ce45068c290afa017440286a308962d5c05f80bd08310196029807500ca2f8a03ac0070fce092c028805300960aec01b801500ea007440b806512720f4403e879d014a017440282a105da04ac38f87270d9a1ce432f8d2504d2091455586bf06a6054c0ab8325064e08a40de831b070605f4288407d882e18142048c2906c61a0c5dd84cd06d901d60288053009601f403a80818086205a03ac0070fce20f430180370922049a028c053009600dc007882f00a21f42025c087002a012a028c0070fce092c0298037001e01d400a804b07aa201c3d184c501020bb420482a102561c7c3908727107a0be408686cd0df2283432f805900ca11d46fb8821064a278413489a116ae1394028810280970aec01b800f0a7608640254081800e1f9c30188070f463a646584075806e001c3f38be3010e33041ea880710421024032883d0c820cac56a80430f1e1e4440b8a0d0e46039c2388475084e0e4c20c405380a62c34032806880a7003c00380811a06003c02980748103020404c800f00a601d401b80070fce20f456a8b25051502060298037001e001c3f388070f961ed4405808100ea20f2029c06900a614cc01b800f000e080401b803f000e1f9c00e800f10760c7470683e480a7014c032c6370151014e0078037000e02a40e981d109ae2fd201bc053006e02a2029c0070fce003c17b883d006e20ec23e80070fce17fc00780530f92001419586e50f162e7c1ab8ad480a7014c29b800f0096030c52b4053806e014c032809508c601f641e800f000e20ec75487e70bfe0eac22883d1013e1f443cb87cb04f20cac3c483970f1611cc2eb841b028a234c352807d0906026c16784810491027e00387e7000a2f9204ac06500d3003c071406580a618ec034845114ae0192034c63b00a628ac2a1809f00cb003c586807480a700dc212400f80ca003c0098afc801f2324007805300d202b405c8817012a02be12180ae812b003c03480ad01722bf2034c053001e00dc21784d11075014e00780070fce01a441e83d100a600dc217883b08b20a240148cfa80a70194034800700a620f400783d11cb61e44391878d0e1e025440b8809191e1312056c00f002a0ea204ac2c10026038405c4069803a205c057800f02ee00fc032801d102e0b0431b8a870c22153c404809900d20c4c41740699472026420b8a16801f01a441d84cf00d20194007809f07a2014c003883d1d4a396a007c069107611f43fc80950c82044403480950c820194003883b056e094c55c8cab015a003a04ac0a900d3010c01b8065000e032c31b883d058a010c40b80cb0c6e01a401b817f0129032e12982b700ca00dc655854709e61772034c037007e010c03280cb00d1025601f82b708be019451c8053000e20f424882fb0f1a1ce4287850d02fa0e3444e8c9b0c0e046425e8bb5012a046a093c57d05f61e343c88b7d0e460292054c4cf10750246094818680cb272c0324069907a205c00387e708de02443fd4065815200dc41b806902d20192048c6450f65019609380690152010c40b8065025a024441e411f865612443138787023d01960328068825b11bc2488b44824f02a4034824303e9047e20485b1124e3a12088c451121101a60348808815301a400387e7107611f408887f107a2232405482f30f3a202c052871d0e4e234c32f813d1652201414987b48223047c29d8533002e044409381f50121049e054883b0c821344484411f85ea02a415b8cab11a20244320406980d2047c57e40fd8bb603f208fc06901320074054811f008620dc41e80070fce20ec320847d02f61fd42a88cfa823f0074021806901520adc21c8641038d01a60548069023e10e400e883d000e1f9c0218e0d007e20ec6808e3680d3)) (q (ReplayFast.packedGroup 6 0x194178414182561e9a09ec635064a00842a7813d13721e9a09ec7a511f21ef209cc139027903e62a787d30282051c684834101f220dc0a387d3028200840a4850b06fa20242f0848d0eca252c6068079121e1ef41568102829334242cc8aa7052103e608b863901f20aa41204147804205043e9805d04a605146ba849506fa177407e8487053a20dc40485e90ede1dc432f87230eda2834304848d05961ef43d2811f0ed2328417784750615017602e87f881fb137c26e8253056a382c6aa80fc8283050426b813c828b2a9c5d886351a26098401a414193ee1f4a09ec0291075040e2f4876f0e4624ec092840916de0df423887710cbe1d944a5876d141a18646138393044e040c2c682110b4d0246204893b01222dbc092867507c2267a09cc63914a104b620485ab0b6204b41ca8091092604c61e68475187104b620485b1045e078c56b83b3075e0e3c6d2893b0926123c23a866a812310242648471012103f626b80fc824f137c0cb848482433324110806680030934000411f817e157208dc3711cd1045e31c8146819f1364067411388be12f206dc45f01b5044622f84b6821b11ac40b40d181a2205a06ac0d5102d04160908816818f031c40b40cd819a205a069c0d3102d0406256881681f712a440b40f98c7206d2079c2a3072101fe29f807e81df0ac44b940e796d60f1a071c2b5041d03863008442819f095c13840cb89ba35f2061c2b3032902be15c80ae817f353401040bd86aa010a05cc2a30fa502be04680ae8143349c21480a0816b119440b40af8322355414c85db16d60e846be8225089d02b62368816815717841cb876512962c1c5c585870b120b22054c3f9188e1b742d040a5889e0fac1d340a1811a0ae414b40998bb6137c0cc84dd0131027e26c84db1cf1026e021884104e601ca04cce790535001e00384be812b001c23b408b800e1412044c007196d021e003880c8103001c163407d800e1f0203bc0070c8501d6003863e80e7001c4224069800e116a032c00708b9015600387d680a7001c3d44051800e152a025c007106101260038544808b001c413403f800e153201bc0070a9100c600387fc805f01c42348674804707a45a4401f948e302c31a401d8112113a004c01f0676096c00e8023005e00c414d81930436066417082e90dda03c40044031804600cc19d801d01e6087c0e68869006239e450d844506c212ca018c023003a00cc19d80f3043e01d2011c25b003a0cec011803113860142018c3b700a60412011c01f0676096c00e829b004606440c483b7006202ec3768073001100c612d833b003e0a54159829b031200dc0d981b70062307c52382bf008a0b7a01bc57915322382018c25b06760a6c0c8801f003a205c4348473105200fc419402384b60cec14d801f003a008c2b8803102920124174811710d216dc2d24031803e008c2bc825b06760a5400e8a9905c2206c13b80770619008e12d833b053617740a6819b0a32137429080d910d200d41f680370e0a171200fc33b04b6012c14d80311526077410d801f1392066a00fc04b04b60cec14d80311526077410d8a99039e008c00f81eb00aa21b414a829d02fa01a202ac25b06760a6c03281b700fe136413680350b2a21a4022c3ed0b8900c612d833b00960a6c018814904360b6c1db403184b60cec02582950536015401881fd0aee0f5c0228a7d0322020403e8976808b007412d833b00aa0ba405d804901e20024022803103fa15dc03bc3d7107610d45cc403180aa012c01880770103096c19d829b0a3a00da03bc0070096015412d833b006206dc174829b003a02ec024819b006603ba018c05504b60cec174804b052a0a7414d817d00620e1c034c191017600dc01a857b07f60fe42278007107217943b6873b1bb220b2018c05504b60cec174804b053601a401880770176311c16f886880ef096c19d804b052a29f426b807d0a0500c619d825b003a00c401980490336166426b8a9510d101a612d833b05d20a6c00e8077009201a40198bb1033501de12d80bb04c221ca034c00704b60cec077405584b60cec17480f100960a6c41d801d0ae60154034807700ca291c0058a7d009200c45a7407780ee20ec025805501e215cc12d833b052a0a6c00e8033005e064c1118215033200241e0807d010216f471e83a7010e0f641864087800e0074163896f173102062e28def0a1101f613a83b080d3096c19d829b00d201941118075866221a2034c25b06760ba414d801d09b605040248117095d01960cd858f039221a41fb8c1f0069015600380f10ae6096c19d829505360e1c0c882b3036e0ae40d6850900aa016422d83a280b300745cc4055948e21a422785951269012e19d825b003a012c1cc82e08097012c19d825b003a014c10f886902b20cc2029c3b7039e007c089404b8676096c00e8051039a012a028cdb90091012e003883b009621a42d28051012607bc01a405184b6007419d8131199e0a7401085e50eca252c4048079003a303440b404b800e096c00e833b0262333c14e80790916291c566801d102e17943b2894b15ba0b72024c2e1093e0ba2021c34b003a37a201fc0070af6211414a829b053a229201bc0071cf5009e1518b5e8043001c41c40139436096c007804d01aa033c01a83370536066425e8b4e801f096c0a68d810535) (ReplayFast.packedGroup 6 0x113a007c83d0042003405c803700de122c2118609001e17443e988230bc21d9c3b786cb0e460bfc0748013059604fc035804f03820bac01340138ed21222007c00d006e01bc07d800f086210d422286d517a2063c03b88fd1a72004a007c037001e2cd403581c11a760dec031811f02e9003e006806f091602e42f287651172188c192814d01f6099c0e1810d085a111412d8a1b01f2365c0078367012901be08784d3016a114c1338f10806f20f401b800d004202e40d04037804220f400680b90bca1d9445c806f1892182401b81110c02327420a857b064a034c218843500d20dac36a81430c2e34ec1e1837b07a606b412d8a1b09be0364705829b0332148c1f8414398c2286a069c00d006e034c03581c105d6025c02780b90bca1d9445c84150c02327430e81430311034e00680b90bca1d9445c8037082a0c943008c9d0af61dc432f876f0e46252c3b388ff00de3124304806904ce10b41b5825b05c634ec18a83c3198e27d41db80331c3e12940b18a3902fd02c6273815f035100de03780bd11fa070469d80b1086210d403486d5038634e41e980b505ae0b6406980d513f60cc432389b502961c1401b85c482970ae465640b1817a070469d83c305d601bc624800d0c12052c058836b028606b651c80b90bca1dc432f876f0e461d9c47f882302ff13ac27381e703521f4a058c14b012e013c05c85e50eda1cec3b2842d1b2202c40a18cfd064a0a640be817f031317943b288b9004e20241c580ab105905fe6ef8ddd0c3a327a0a5c06904ce070c21640bd819a070c21a842d00d601a2037c06f00ee00340e8406f804201dc5e88435009e1854175806f107a003405c85e5004e1d9445c80bd193a050c70140bd801a02e42f28765117201dc5e8843500de10b40588d91107a02f419288e480df01a403b800d086210b40378610825f10d41bf84f51151009e2e880270fa503de07b80f1086a1b54086410f8e8202d2037ca7b0875012607b80f1003f070c21a400d80de008400683170632062400f806d12c201241be85e90ece1d9447f894b04a606e415a8153021e01e4606880513ee10d42658a8c821f0a5414b8343192e04bc0d780b2809301bc010800d003e25842f28765129622e415a8253062201240d6832502fe1aec4088ad50fbd012600f82b5037200344b0806d03120c6418884350daa070c05a810f19ee0cc453380b3053206bc00b401f801a0624188802100de099412981c51b0e06d400f81450bba17943b6876f141a1a5c048836b086a013c0a58277009208cc03c89a5037906d60e28d87004201bc0da837c838b00340e2806f004217943b288b9062213020e2c00d06222f541b8806f004217941e182eb15861d9c3b287710d4a22e432f834d069e1a7c07f812b0252075c3cc41c3821a2b7c26941c1838201dc30a41c191fa185a0d2c1a5107906f655d84090f4d05fe24684911021058e4028c2910410036010806f02c6361c0bf861704a6011c2f4876f0e4606f42ee8c61086a177c2a78253124a1774245800d179220da006c04f0bd21dbc34b8047056632e4006815306ca25ac22787a117763c020dec2530bba318404441b58bd21dbc3918809091a177a0d9c7e7118a2b520d0c8c5023503be09580ee82c7094c30a861702c606820d6c7651172105441e41a1836610d20c4cbd5062215b41c081a1050a10d2037c06f017d059612981650311039e1888931035a1852037c06f04a60a740dc806d008e06d40b2843506f6382c026810f016606bc07341bb855a1ed458d87b0836f0ab43e241b580de0f6c0dc825300da0a7475b4049802a01240da81c1031a30c2037c02104a60a745ea804704fa09ec037802502da3bba0dac015009207120d9c06f035b23f403b4189831232b414b81bd0232085c1a241ab899a15fc45641a98c3201dc2d181c2834f141c0a9815a8047168c011409186fa17a43b388ff106e20b42f4876d0df610241d7876f0ee2197c3918a0d147204b41ca88230b02024443c8cf509260f3423a81df0cd5069620a80bd8c3201dc30a82eb0336122c31185d1017a383c05c8bd11b5d066e308861503fa02d453a84d280bf14fc02f400d84ae351c006419589ae27f20c9c17302ee0612063c0c709a5063e066810c830f135c45489cb16a22b640bc418581aa134a0bdc4d70a6209fa04acb6b012a3b0a0bac96f1d462cf20a4c1f30b8a06ac0ba414582920512047c4d70a6a05dc0538191109a14042cc835d111a34245b5808f053505a612d8a1b1ba205a410e814d18e602b667180ac82ef136c52e417389b20dfc280416f81aa01320b4c4b901a905661888a8f11ce2ba413e8281056607b20a6c10101f600d20a3c4dd01fa39e4045413d816a398c086413995be28cc76084d2823f137c72140f99436104c26f809909ba03ec06a81da818704a4092866a80cb096c427808d1096286a00fc1390fa6007c70683411ace04840108eef0a9e17a43b8865f0c2e0bac08f401f827203e43e98e0d148e153c129837d0042007c2ce83f907de0fd403284b10bba1124782861707b20bac1bd842b09c20c2414387710cbe047a032c3f9011a113a00fca4706fa007c59e84b0803f291c2a78253027a0acc30b8319186201942ee8049002a08ac6b480c3086a007c1ae84e080cb094c03285bf061101962ee84e106ca))) (q (q (ReplayFast.packedGroup 6 0x1fe430480651472015c192832b001a1f9a02bc265105a178445b87670eda1d943b78771071a23fc39d88b90d2e197c227805b1406188403c80bf0f4a0b2c1de809d08c20d3c02b830a80cb127424d848b1046187441685890bc2214c3b687710e76197c02d80bf00c71184581405b999202340be8a31089d001e6e6848b000e016c05c85e50eca22e450180330fcd001e2858dcd093a126c24580490b46000430e805b01721fe42f2876f0ee21a5c32f84030fa608240038f130f4a091c3f3405b800239dc12981470bb9014e47f815d099a22dc36588ff067e188477a8bab049e11fc23d8bb2809716242c3849d0c3a11845b3402f8b0a160c01786750c3604942d48426809300842f08765117201241b88077107a394c20a86230916066a024c0771a6e01dc41e80010c12014c02480b90ff21f4c411804b0bc9014e000860914f6039c3fc80b90bca208c41e87d300971d9445c876d0df61d9c47f883702ba23fc36580f306e601c45f78b6680930c44309404580021fe201dc35103c20d3a01bc001064a003612a800c804f2a3c6ba81ed07ba09ea009c60306ea23d41b9840f07163a1c4ae802d10a619d41f086c109da19245c685d505aa29e2006c06702b100060108027001a004c3e980b9000200ec02285a30bc61d9c36580370fce092c176898716be054c027837d16a204bc0bc8b6b1cf2013405d80db01e2185a01bc037101101160098001135220da01dc03b0002009c00680130fa602e402280491226004a024c4d70bba17943b386cb11520dfc0d882ed006e1f7a022c03b0002135c00985dd004e00343e980b90bca1d9c365808f1152061c1bf89af1da606c201dc0010026244c26b88db025e22a4035806916f500de01b837c804f000400680b900261f4c01d80270bca1d9c3658d350c2e0bac69d8183070210d411e804f00a2069c26c84db06763a0a013cd370c1e34d42f287651296009c4048045086a2cd41e7404586fe13d4721402786fa123402940138096004c41e800d00c5004e00680b90bca20f400680450092012c00080270ac6185c17580130eca22e402d848b09a9016e26985b50169004e05c85e50ece1db43b287710d961a9439d88b91296197c00984ef15aa1f943ef8b2114e20e5c4c18b1102aa174c20d85870a2627e4099807a8097012400080270ac6011400680b90c2e0bac69d8381086a013c0ad81a702a6136426d826f0a7e0252024c00d0fa5011600680b90002009c2b186ff1746054c024803b008a350c29884d701721fbc30084910bca1d9445c861f0af614a42938af5029101260008027001a02e43ed803b0f8e0cac1e580458a62158c37f84d70c2e01241b4403b92a60002013c001107a01dc69b87e70656003405c88c5034900060108823001a000401380b9008a0dc451c85e50ece1f9c3e982ed054e092c1be84230d961b5c17f898704d6107c20e8157164e1944344803b0bca1b14176876f0ee21c8c32f86bf040e0d3c1938679091e037a01dc1290075011600089131046003405c85e50ece1b2c01380010fa60df4022863908ce045c46c858f1a120fdc14689250096016c3ef404b817217943b38371082e0c8c36b40459012003405c800106fa12340224037891a012a013c02100de00dc0138a1b02ea0d944b74027800234d400680b9004e178c3b787230eda28341be84090bbe122c249848f00ca21a2013c06f000234d43d38141001a02e42f1876f0e461a5c01b809106d6009c24584c9075a319c21a40278676286c013843480df000401b825b028901962bd830f026216c201bc037004101160258836806f003405c80011a6a00dc022880500962092022c00d000234d405c85e30ece00dc3b787230eda1cec37d8a0d0d9623fc3e9837d008a0194405880708e224ec07981ab025a160406140658bc61d944a5837d00a7309c6ea804b86fa27140814045801a000469a80b9006e142c4048103106d00de000837d091a2022009ce950c06122c3398e9509a60cac48b400f81aa0cc41db4001907a003c01b800d0026019402a80450fce000414e829f054201f402980af08a6213c0468b3b00960e341fb81130942133408e878d14520a62000c00d0fce124419580550496180421188e9016e128417b80530f1a1e4c229884f015e1b3439c865f071a012c5fe84710d7e13340ec800101b90196006800f0026018e05c85e50eca22e41964013801e00dc00684230c1201bc245806500c6014c02a80450fce0a8409582ed173e1b9c37586cd0e4608b4517815f0025018e0068037001e018c0374065827e2cd436a813c80c7003405c848b0365003e007883c8067286c26f80d2801f008400680b9118a00dc019845300c6003c3008623064a286c59e884f00ca36c2019c063001a02e40078601006e17943b288b90c460c9450d80d90066099c00684710fa6286c12d8601001a02e42f287651172188c19284310162111414a829b03220202019c25b05d2053c60f83b70066044a06cc037001a003c0318601017217943b288b90c460c9450d84130fa611c401380b18c02003405c85e50eca22e44118e1b09961dc432f876f0e461d9c47f8609189210d41b580b110f1009e12d8267004e0ba40a783b681a7286c20984dd066e0ce473c8d7080c71244007402784b6099c0198337043a026463d831513ea) (ReplayFast.packedGroup 6 0x8c021805196c2269c3e540438032009e05c85e50ece234c04e87651172120c06f8071004d0066006882f03f6006440540358172003441e85e30ece1d9445c80350086096c69383250116039c026c47d172d010e006804101a601ea020c0b9009900d60068b3d12de122c1fb80db04b60282019c00d00a22cca018c09d0906009e054885309021932000c0cf0001003600680208047033c03b807b0033010c055400d81720032007c48306660122006c021006e00343e980090081003600c8031003220f402a8027001a003c4a987e680330064258801900a6009c00686ff003201d429884d7092217943b288b9011e15ec0538cff03ee072200cc027001a006426b8a1b1be5006601a80d7006a009c006853109ae38040408019004601da00cc00d006a380404285a3033a006401384d7157e0534019404d819211f40264035804e003426b86ff00fe00d403c87db060200e42f2854f0ece0654002809b0fdd00d6013800d0dfe135c03f8035017a068201ac0270dfe135c03f853112be2afc0a680c7006900360068031001a035c2d18027001a138c039847d006d01ce2f287710cbe1d9445c87670d96234c3e480810fee026424180f3060203a403884810cea048c34280ed03ce04ac66a404d810200143ee400d801a0082007c073000a1e2c043400d907a003400785e50eca22e4038882d0f7a03cc074866f0d1e252c4048397092e0bf2007c00d05ee1f9c013803708e6096c50d8dd109b2027c04a816e801b1f4c00685e50ece1b2c46980270a7e003c03c8005060202643f784730a9e064c0bb81730306035408683f305be0b9408e80d90099003e01b800d0bca1d943b388d3004e00143f3853f04b633f4192809908e6153c0c9817702e6003a006c00d0fa5032604287c71d52102a006c037004e01d409a87e7001a0e041bf80c90ae611cc04d40c984b614fc0bb87451cf208fc01285af0191003629f825b0bca1d9c469800d0a9e0262006c17702e614240a984730019026e06681c2801b035421a8193009e0534006815a810f01cc002832b15aa1b945558086804f015c0104023804e008a000c001013503ee013896681f300040cf4031800200c2004c001001103b601380ec81e7009c65e40f1804e128a038c02700e103a60138ef481cf00040b340e5804e0e2a06fc02706e50376013825e81b7009c17d40d98002103206bc0011325034e0008e5c81a3000477840cf80023782062c0011d39030e01389008177000475940b780023ac205ac0011ca902c60008dbc8153009c5f740a5804e310a04ec027060d026601388588127009c36b4091804e22f2047c0270c3d022e013862080eb000403a4073800201ca042c0010fb1020e00087aa810300043ff407d8002210203dc001106501e6000884880ef0004407406f804e0b4a035c001064101a6000882880cb009c306405f80021f0a02ec0010fd9016e2ad82d08077120c0244039918e009c3bd402d804e178c3b288b90eda1cec02287671dee133447f88d300361dc432f802d01fe0cbc77c83bf007500b601384cd07c60114024802d060a039200dc0270ab618340f284e88033000401387ed1caa092c1768d4114062b5447a80391e26012c1a7820907761b0c11b801900362ff45bc81d680af009c3e98037005232fa029c00108e62122025c02701ad0126013820a808b009c2c4820c8087009c2538967020e29c2020c8c7000a1f9a01bc0011075009e00080428047125c43385e5071a1d944ed8526800f04841ff8cc88003001c000805c801b0bac10e4007804200340038049107a01041b887e71ca6008c08d8623006e122c01382f680471e346a086590fa617940118e288083001c02080010ff220f402480070ac620244a98497105a24c405c839710cd008e2b182030046017a013c049000e158c29f802716d60d7c05a40278092001c2b184d30a7e009c0208b510bba136404f8c73014a041406880a90b8a290c30b404196a2096c50d84d9013e03540c2814d066e366a01bc049000e009c000825313ee033c04f80370082122c0a684d50f1a19642f2829d1dde063414b404193ee027c067808a806f0c440b44027939205ec5b581010126235a011c1390279001e010883d000e003600084b0800f178441180010ff21db437d876711fe1824020800702ba1f4a003c76711fe000400380230ff21d9445c84d5105a01041de802708fe2b543b8865f0eda1cec3048265006e003419b814d00b602fc165846106160d3a020c02708721d9445c80070046000451c87f909aa20b4590847f15aa1db439d87710ece188c03883e3006e19bc33c885301721f4c350868f00960cfc062808316ce01040af864f06de21e2013c765000e008c0008c888047208c2f08007008a01243b288b915aa008c3f3825b006604040a68d7903320cdc14d8099088e1d82011c0070eca1db437d876711fe142c02485a30c12202401187d302ba22e430f846900e2097c20140238ece202423d87651296000433e80791172046c23f87710cbe23fc0248609121e009c3de8325055a246401185cd0c91012e3b786970ece1b2c042402784b60c44013400790460004003805701721fe42f287710cbe1d9445c876d0e761bec3b3860900961f4c029882c809702e42f287710cbe012c41640579046001c000848b1b9a)) (q (ReplayFast.packedGroup 6 0x20b400585e30ede1dc432f87230eca22e43d280e901e604ac03880ed0739000601b8e0108e6000c003800d03a6000426e80d5003d000e2678003005200140058eef1046179c01c87670eda1d9423c83030e7622e441e800f1059000e7008a39005200140058eef0bce1d9c47f882309ce000c1b58022800710e400a830300163bbc2f3876f0d2e1d9445c876d0e761d9c47f80eb0846139c1e4800306d6193421a868b009e004407787ac8023002c038804900221e8a007c0e1009100160148007002e28e4007400391a6019407588ff09d2006c1e480050caa000c09b8092801f004c0078822801700dc7008007004a007400c84350702002a000cbc3000100960238000800b00140b040238112000200ec30d000100660368000802f0954000401385660002005c001008e0bac0148014800f00640058007055e020a005c0070016005c000800b0026272c017400b8002004c005837d000e0a740b8818101820074040820301a21044166401d8002004c0c0805900150066267800a802f010400581090079004e005837d09620004023803b01620224632800c801f000400a8c9912d5002e003829d0016003c77781b7007a004c00b804100320074011800104a600ca011cc77081e17843b3876511a622e44a580dd01e2068a00ec00f000e0ab43d84019800e003c0134017855a1efa009c001000e003c777829d00da06e402381f900d603d4009898b002e00b2009c001000e003c777806d04a6002c14e8719007e049c01a400f800e02fc000800b000e0a74129800f01fa02bc12c81911aea243c192860702a214bc70f8d910bc21d9c3b288ff0d4a22e400c805d00d2020403b8079002601f200cc001000e0a7412982590bc200643b3400f803a002c41e85e10eca22e400780c501763aac05b401d8002025c01d8181107a008c2398024802b178446a80648017000400e89cb00020054003829d003a010c01e8eef04a600ac03680470e3202c40058385011100ae156802a808700041298539032235d4487860719ca046425d80fd1a2d00560008253003a001c14e80151dde00ce59781210c0e299c04688d7006500560008d75121e0054303815080830ab43d9403d855a017a00ec007003a009e0db80270376001a01ac0071dde00bc01a402d805a02ca01ac001000e3bbc02380b100da094c14e8719001630d2013c001000e3bbc071812100ce002c3038a671849007601e8079016a00d4000803d000e0abc041807b04a60a740908cc900ce062c0be860714ce0d142f0801d09fa1db41c683650e76247c0138068807b11cc01e80410bc21d9445c811b0ccd010601e800700820abc23e879a808300040908067011a05341a2844f022a02b201ec001000e0a2401e8025055e1eb43cc8b1b0f3900960008047037202c40b680f7004900f600380bf00772584000401d874e007200ac0010566064448780af019600540b28e78800f001c01b4035819e03ea018c9cb0001001e0008007139600c200cc029003100ce00080671992065c48680611c5d00c60148a610071001e01b84cf000d00be00082b504a606e4036816b18b200b621a837f1c15009e6d480008033234c63a4007800e00da008c0110145001e003883c801f2e5c7754007800e003c27187e70656009a007c7e505e6102a006c9f70001001e003800d00ba01e42f187651172033c56a400d801e1fbc003882b106a178c3b388ff099a234c00d8c8307921dc432f876512961db439d86a505e62044239848306ee016c334868b001a108462283971715003634d84cd064e2e24429839b1142247c22085d70d9200f4006400f801e208472b80910bca395c00c87e2804f02442f180198ece1dc401388d30cbe320c0f48b8e801f003c3f28e9905e6179447b80390eca1dc4013805b1172197c052834c801f178c3b288b9099a1db439d876711fe234c00d800f0031009e1958ef88033178c3b288b9099a1db439d876711fe234c00d80070fbe039401d400d827601ba003c007001a01ec02e807900d202042f087650ee222e432f825d066603cc42980b500c5003600385e31e4e373c06b876711a6098c2ad876511721db439d800f0189001e01b800d0bc61d9c3b6873b0eca22e43b78723000e009c4698018804f234c3f287ef0fc61e640228ef71e0603cc038812b1dfe19d41a440078002001c0dc400d833a178c3b388d3001a00660148c82801b03e43f287ef0fc6168c016400584ca000601087d3006e11cc00080b900ae254c1be8301001a178c3b387650ee2234c00288b90cbe1fa43f780df009600c2000c037099e008401b87d3017200042f28765117220f400c8ab50186042c05c85e50eca22e43b388d3004e037c0184027817200342f287710cbe1d9445c882f028203a407682508033003470140018066006400680011079006605c800d0bca1d9445c883d00a202e42f287710cbe1dbc391876511721d9c4698097107a009c00c809d134e125c0178a22806700d405c800d107a00cc020807d01ce017c2f283890ed9010604680b90bc61d9c020825b00a6178c3b288b90eda1cec5068043037e2ad4061832509160a6c453844e80870034026403380ae2cf44b783f708a602340ba8db3126a002c0194035812e00d40214053801a23ba013c00d004e202a021c0b9001a17943b288b9107a) (ReplayFast.packedGroup 0 0x4200040048006800300dc000800b017d00060008031107a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438883 : (runProg 6 (evenMask 217) (s2438883,get4 s2438883 0) p2438883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h53 h58 h59 h64 h91 h96 h100 h105 h112 h117 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3929 u53 53) u117 117)
  have u66 := (R (R Z3930 u53 53) u117 117)
  have u3 := (R (R Z3969 u53 53) u117 117)
  have u67 := (R (R Z3970 u53 53) u117 117)
  have u8 := (R (R Z4005 u53 53) u117 117)
  have u72 := (R (R Z4006 u53 53) u117 117)
  have u36 := (R (R (R Z4108 u53 53) u100 100) u117 117)
  have good : Claims4 f s2438883 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4122,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1110,(R u48 (R u36 Z2016 36) 48),(R u57 Z3117 57)⟩,⟨(R (R Z495 u3 3) u27 27),(R Z1320 u122 122),(R u48 (R u46 Z2343 46) 48),Z3408⟩,⟨(R u7 Z695 7),(R u32 Z1494 32),(R Z2588 u122 122),Z3703⟩,⟨Z905,Z1736,Z2813,Z3877⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4147,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),Z2086,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z552 u44 44),(R u32 Z1387 32),Z2395,Z3446⟩,⟨(R u32 Z745 32),(R Z1531 u96 96),Z2633,Z3761⟩,⟨Z954,Z1786,(R Z2858 u117 117),Z4025⟩⟩,⟨⟨⟨Z391,Z4163,Z391,Z391⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2195 u44 44) u59 59),(R (R Z3314 u96 96) u112 112)⟩,⟨Z599,Z1416,(R u48 (R u46 Z2437 46) 48),Z3524⟩,⟨(R u65 Z821 65),(R u91 Z1578 91),Z2688,Z3811⟩,⟨Z1001,(R (R Z1904 u69 69) u117 117),Z2906,Z4045⟩⟩,⟨⟨Z450,(R u121 Z1260 121),(R u46 Z2280 46),Z3341⟩,⟨(R u46 (R u6 Z642 6) 46),(R Z1476 u125 125),(R Z2537 u117 117),Z3613⟩,⟨(R Z866 u2 2),(R u65 Z1676 65),(R Z2778 u53 53),Z3841⟩,⟨(R u6 Z1071 6),(R u7 Z1968 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4127 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u48 (R u36 Z2028 36) 48),Z3158⟩,⟨Z504,(R u91 Z1354 91),(R u46 Z2354 46),Z3417⟩,⟨(R u7 Z704 7),Z1500,(R Z2593 u122 122),Z3713⟩,⟨(R u91 Z926 91),(R Z1744 u66 66),Z2824,Z3881⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4151,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1163,(R (R Z2141 u44 44) u58 58),Z3245⟩,⟨Z557,Z1391,Z2419,Z3491⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1537 32),(R Z2642 u123 123),Z3773⟩,⟨(R Z977 u52 52),(R (R Z1797 u67 67) u100 100),Z2869,Z4029⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4167,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R (R Z2217 u105 105) u123 123),Z3318⟩,⟨Z612,Z1428,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3563⟩,⟨(R u65 Z830 65),(R u32 Z1601 32),(R Z2697 u100 100),Z3823⟩,⟨Z1032,(R u46 (R u6 Z1923 6) 46),Z2910,Z4052⟩⟩,⟨⟨Z459,(R Z1291 u58 58),(R (R Z2326 u110 110) u125 125),Z3372⟩,⟨(R u46 (R u6 Z651 6) 46),(R Z1480 u125 125),(R (R Z2563 u52 52) u58 58),Z3617⟩,⟨Z878,(R Z1687 u105 105),Z2793,Z3860⟩,⟨(R u6 Z1077 6),(R u71 Z1988 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4131,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1130 7),(R u57 Z2070 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u91 Z516 91),(R u91 Z1365 91),(R u48 Z2385 48),Z3433⟩,⟨(R u71 Z720 71),Z1514,(R Z2617 u52 52),Z3721⟩,⟨(R u91 Z933 91),(R u36 Z1749 36),Z2838,Z3885⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4155,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1174 32),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨Z569,Z1395,Z2424,Z3509⟩,⟨Z792,Z1549,Z2674,Z3780⟩,⟨Z981,(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z4034⟩⟩,⟨⟨Z424,(R u57 Z1235 57),Z2252,Z3323⟩,⟨Z619,Z1452,(R u57 Z2497 57),Z3569⟩,⟨Z840,(R (R u32 Z1612 32) u64 64),Z2764,Z3828⟩,⟨(R (R Z1055 u69 69) u117 117),(R u70 Z1941 70),(R u57 Z2925 57),Z4057⟩⟩,⟨⟨(R Z468 u66 66),(R Z1295 u58 58),(R u48 (R u46 Z2331 46) 48),Z3378⟩,⟨(R u70 Z667 70),(R u32 Z1484 32),Z2570,Z3629⟩,⟨Z886,(R u36 Z1704 36),(R Z2800 u117 117),Z3864⟩,⟨(R u70 Z1093 70),(R u71 Z1997 71),Z3098,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4136,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1146 71),(R u57 Z2078 57),Z3211⟩,⟨Z532,(R (R u91 Z1373 91) u123 123),(R u48 Z2389 48),Z3439⟩,⟨(R u71 Z729 71),Z1526,Z2624,Z3756⟩,⟨(R u91 Z942 91),Z1760,Z2849,Z4018⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4159 u53 53) u117 117),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,Z2170,Z3292⟩,⟨Z579,(R u91 Z1409 91),(R Z2430 u112 112),Z3515⟩,⟨(R u1 Z802 1),(R u91 Z1572 91),Z2680,Z3787⟩,⟨Z987,Z1880,Z2890,Z4041⟩⟩,⟨⟨Z437,(R u121 Z1252 121),(R (R Z2271 u100 100) u112 112),Z3333⟩,⟨(R Z628 u69 69),Z1460,(R u121 Z2522 121),Z3593⟩,⟨Z856,(R u1 Z1656 1),Z2770,Z3832⟩,⟨(R u6 Z1063 6),(R Z1952 u110 110),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4061⟩⟩,⟨⟨Z474,Z1312,(R u46 Z2339 46),Z3385⟩,⟨Z686,Z1488,Z2579,Z3654⟩,⟨(R Z895 u66 66),(R Z1718 u2 2),(R Z2804 u117 117),Z3873⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),(R (R Z3102 u122 122) u123 123),(R (R Z4118 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4123,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1113 7),(R u48 Z2019 48),(R u57 Z3118 57)⟩,⟨(R (R Z499 u3 3) u27 27),(R Z1321 u122 122),(R u48 (R u46 Z2345 46) 48),Z3410⟩,⟨(R u7 Z697 7),(R u32 Z1496 32),(R Z2589 u122 122),Z3708⟩,⟨(R (R Z919 u3 3) u27 27),(R (R Z1741 u66 66) u100 100),Z2814,Z3878⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4148 u53 53) u117 117),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),Z2117,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z553 u44 44),(R u32 Z1388 32),Z2398,Z3462⟩,⟨(R u48 Z746 48),(R Z1533 u96 96),Z2636,Z3762⟩,⟨(R Z973 u52 52),Z1789,Z2859,Z4026⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4164,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1213 u72 72) u96 96),Z2201,(R (R Z3315 u96 96) u112 112)⟩,⟨(R Z602 u5 5),Z1417,(R u48 (R u46 Z2439 46) 48),Z3545⟩,⟨(R u65 Z824 65),(R u91 Z1579 91),Z2691,Z3816⟩,⟨Z1002,Z1905,Z2907,Z4046⟩⟩,⟨⟨Z451,(R u121 Z1261 121),Z2317,Z3351⟩,⟨(R u6 Z644 6),(R Z1477 u125 125),Z2541,Z3614⟩,⟨(R Z868 u2 2),(R u65 Z1679 65),Z2790,Z3854⟩,⟨(R u6 Z1073 6),(R u7 Z1976 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4128,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1126 7),(R (R (R Z2059 u72 72) u100 100) u112 112),(R u46 Z3178 46)⟩,⟨(R u91 Z506 91),(R u91 Z1356 91),Z2382,Z3424⟩,⟨(R u7 Z706 7),Z1506,Z2594,Z3716⟩,⟨Z928,(R (R Z1745 u66 66) u100 100),(R Z2829 u53 53),Z3882⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4152,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1168 32),Z2158,Z3246⟩,⟨Z562,(R u32 Z1392 32),Z2420,Z3495⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1538 32),(R Z2644 u123 123),Z3775⟩,⟨Z978,(R u36 Z1800 36),(R (R Z2880 u52 52) u64 64),Z4030⟩⟩,⟨⟨(R u65 Z411 65),(R u57 Z1223 57),(R (R Z2219 u105 105) u123 123),Z3319⟩,⟨Z613,Z1449,Z2488,Z3564⟩,⟨(R u65 Z832 65),(R u32 Z1608 32),(R Z2698 u100 100),Z3825⟩,⟨Z1035,(R u6 Z1924 6),Z2911,Z4053⟩⟩,⟨⟨Z460,(R Z1292 u58 58),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3373⟩,⟨(R u46 (R u6 Z653 6) 46),Z1481,(R (R Z2565 u52 52) u58 58),Z3618⟩,⟨Z880,Z1693,Z2794,Z3861⟩,⟨(R u70 Z1086 70),(R u71 Z1991 71),Z3095,Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4133,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1139 71),(R u57 Z2072 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u91 Z519 91),(R (R u91 Z1370 91) u123 123),(R u48 Z2386 48),Z3434⟩,⟨(R u71 Z723 71),Z1516,(R (R Z2618 u52 52) u59 59),Z3722⟩,⟨(R u91 Z935 91),(R u36 Z1751 36),Z2839,Z3886⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4156,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1178 32),(R (R Z2167 u105 105) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨Z574,(R u91 Z1403 91),Z2425,Z3510⟩,⟨(R u1 Z795 1),Z1550,Z2675,Z3783⟩,⟨Z982,(R (R (R u36 Z1824 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z4037⟩⟩,⟨⟨Z431,(R u121 (R u91 Z1246 91) 121),Z2253,Z3324⟩,⟨Z622,Z1453,(R u57 Z2503 57),Z3570⟩,⟨Z845,(R (R u32 Z1613 32) u64 64),Z2765,Z3829⟩,⟨(R (R Z1056 u69 69) u117 117),(R u70 Z1944 70),(R u57 Z2926 57),(R (R Z4058 u53 53) u117 117)⟩⟩,⟨⟨(R Z469 u66 66),Z1301,(R u48 (R u46 Z2332 46) 48),Z3380⟩,⟨(R u70 Z670 70),(R u32 Z1485 32),Z2571,Z3632⟩,⟨Z889,(R u36 Z1705 36),(R Z2801 u117 117),Z3865⟩,⟨(R u70 Z1095 70),(R u71 Z1999 71),(R (R Z3099 u122 122) u123 123),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4137,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),(R u57 Z2080 57),Z3226⟩,⟨(R Z549 u44 44),(R (R u91 Z1374 91) u123 123),(R u48 Z2390 48),Z3441⟩,⟨(R u71 Z730 71),(R Z1528 u96 96),Z2626,Z3758⟩,⟨(R Z947 u67 67),Z1763,Z2850,Z4021⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4160 u53 53) u117 117),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1193,(R (R Z2191 u44 44) u59 59),Z3295⟩,⟨Z580,(R u91 Z1410 91),(R Z2431 u112 112),Z3517⟩,⟨(R u1 Z804 1),(R u91 Z1573 91),Z2682,Z3789⟩,⟨Z995,Z1883,Z2896,Z4042⟩⟩,⟨⟨Z440,(R u121 (R u91 Z1255 91) 121),(R (R Z2274 u100 100) u112 112),Z3335⟩,⟨(R Z630 u69 69),Z1462,(R u121 Z2523 121),Z3596⟩,⟨Z858,Z1661,Z2771,Z3835⟩,⟨(R u6 Z1065 6),Z1958,(R u121 Z2943 121),Z4062⟩⟩,⟨⟨Z478,(R Z1317 u122 122),(R u48 (R u46 Z2340 46) 48),Z3386⟩,⟨(R u7 Z688 7),Z1490,Z2580,Z3656⟩,⟨(R Z896 u66 66),Z1724,Z2806,Z3874⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),(R u57 Z3106 57),Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4125,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),(R u48 (R u36 Z2022 36) 48),(R u57 Z3124 57)⟩,⟨(R (R Z500 u3 3) u27 27),(R u91 Z1351 91),(R u46 Z2346 46),Z3412⟩,⟨(R u7 Z701 7),(R u32 Z1497 32),(R Z2591 u122 122),Z3710⟩,⟨(R (R Z924 u3 3) u27 27),(R (R Z1742 u66 66) u100 100),Z2815,Z3879⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4149,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1156 71),(R u46 Z2124 46),(R Z3235 u64 64)⟩,⟨Z555,Z1389,Z2399,Z3467⟩,⟨(R u48 (R u32 Z749 32) 48),Z1534,Z2639,Z3763⟩,⟨(R Z975 u52 52),(R (R Z1794 u67 67) u100 100),Z2862,(R (R Z4027 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4165,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1214 u72 72) u96 96),Z2203,(R (R Z3316 u96 96) u112 112)⟩,⟨(R Z604 u5 5),Z1421,(R u48 Z2444 48),Z3547⟩,⟨(R u65 Z826 65),(R Z1584 u96 96),(R Z2694 u100 100),Z3817⟩,⟨Z1003,(R u46 (R u6 Z1920 6) 46),Z2908,Z4047⟩⟩,⟨⟨Z454,Z1269,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3352⟩,⟨(R u46 (R u6 Z648 6) 46),(R Z1478 u125 125),Z2560,Z3615⟩,⟨Z873,(R u65 Z1682 65),Z2791,Z3858⟩,⟨(R u6 Z1074 6),(R u7 Z1977 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4129,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1127 7),(R (R (R Z2062 u72 72) u100 100) u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u91 Z510 91),(R u91 Z1359 91),(R u48 Z2383 48),Z3425⟩,⟨Z709,Z1512,(R (R Z2615 u52 52) u59 59),Z3718⟩,⟨(R u91 Z929 91),Z1746,(R Z2832 u53 53),Z3883⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4153 u53 53) u117 117),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1170,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3247⟩,⟨Z563,(R u32 Z1393 32),Z2421,Z3500⟩,⟨Z766,(R u32 Z1543 32),(R Z2645 u123 123),Z3776⟩,⟨Z979,(R u36 Z1812 36),(R (R Z2881 u52 52) u64 64),Z4031⟩⟩,⟨⟨(R Z417 u105 105),(R u57 Z1225 57),(R (R Z2220 u105 105) u123 123),Z3320⟩,⟨Z616,Z1450,(R u57 Z2490 57),Z3566⟩,⟨(R u65 Z834 65),(R (R u32 Z1609 32) u64 64),(R Z2699 u100 100),Z3826⟩,⟨Z1041,(R u46 (R u6 Z1925 6) 46),(R u57 Z2923 57),Z4054⟩⟩,⟨⟨Z463,(R Z1293 u58 58),(R (R Z2328 u105 105) u125 125),Z3375⟩,⟨(R u70 Z661 70),(R u32 Z1482 32),(R (R Z2567 u52 52) u58 58),Z3619⟩,⟨Z882,(R u36 Z1696 36),Z2796,Z3862⟩,⟨(R u70 Z1089 70),(R u71 Z1993 71),Z3096,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4134,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1142 71),(R u57 Z2074 57),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R Z522 u67 67),(R (R u91 Z1371 91) u123 123),(R u48 Z2387 48),Z3436⟩,⟨(R u71 Z726 71),Z1517,(R (R Z2619 u52 52) u59 59),Z3724⟩,⟨Z937,(R u36 Z1752 36),Z2840,Z4015⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4157,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u32 Z1181 32),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z577,(R u91 Z1404 91),Z2427,Z3512⟩,⟨(R u1 Z798 1),(R Z1560 u27 27),Z2677,Z3784⟩,⟨Z984,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2886,Z4038⟩⟩,⟨⟨Z433,(R u121 Z1249 121),Z2259,Z3325⟩,⟨Z625,Z1454,(R Z2511 u53 53),Z3589⟩,⟨Z847,(R u1 Z1644 1),Z2766,Z3830⟩,⟨Z1057,(R u70 Z1947 70),(R u57 Z2927 57),Z4059⟩⟩,⟨⟨(R Z472 u66 66),Z1306,(R u48 (R u46 Z2333 46) 48),Z3382⟩,⟨(R u70 Z673 70),Z1486,Z2573,Z3652⟩,⟨(R Z892 u66 66),(R u36 Z1707 36),(R Z2802 u117 117),Z3866⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),(R (R Z3100 u122 122) u123 123),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4138,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1150 71),(R u57 Z2081 57),Z3231⟩,⟨(R Z550 u44 44),Z1375,(R u48 Z2392 48),Z3443⟩,⟨(R u71 Z732 71),(R Z1529 u96 96),Z2627,Z3759⟩,⟨Z951,Z1783,(R Z2855 u117 117),Z4022⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4161 u53 53) u117 117),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z3301⟩,⟨Z590,(R u91 Z1411 91),(R Z2432 u112 112),Z3519⟩,⟨(R u1 Z806 1),Z1575,Z2684,Z3791⟩,⟨Z998,Z1889,Z2902,(R (R Z4043 u53 53) u117 117)⟩⟩,⟨⟨(R Z443 u2 2),(R u121 (R u91 Z1257 91) 121),(R (R Z2275 u100 100) u112 112),Z3337⟩,⟨(R u6 Z635 6),Z1466,(R u121 Z2528 121),Z3602⟩,⟨Z860,(R u65 Z1670 65),(R Z2776 u53 53),Z3837⟩,⟨(R u6 Z1067 6),(R u7 Z1965 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4079⟩⟩,⟨⟨Z481,(R Z1318 u122 122),(R u48 (R u46 Z2341 46) 48),Z3388⟩,⟨(R u7 Z691 7),(R u32 Z1492 32),Z2583,Z3658⟩,⟨Z898,Z1725,Z2811,Z3875⟩,⟨(R u70 Z1103 70),Z2005,(R u57 Z3111 57),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),(R u48 Z2025 48),(R Z3129 u53 53)⟩,⟨(R u91 Z503 91),(R u91 Z1353 91),(R u46 Z2348 46),Z3415⟩,⟨(R u7 Z703 7),Z1499,(R Z2592 u122 122),Z3712⟩,⟨Z925,(R (R Z1743 u66 66) u100 100),Z2823,Z3880⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4150,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,Z2126,(R (R Z3236 u59 59) u64 64)⟩,⟨Z556,Z1390,Z2401,Z3488⟩,⟨(R u32 Z751 32),(R u32 Z1536 32),(R Z2641 u123 123),Z3764⟩,⟨(R Z976 u52 52),(R (R Z1795 u67 67) u100 100),Z2863,Z4028⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4166,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1215 u72 72) u96 96),Z2214,Z3317⟩,⟨Z610,(R Z1427 u96 96),(R u48 (R u46 Z2450 46) 48),Z3550⟩,⟨(R u65 Z828 65),(R u32 Z1595 32),(R Z2696 u100 100),Z3818⟩,⟨(R (R Z1027 u5 5) u53 53),(R u6 Z1921 6),Z2909,Z4049⟩⟩,⟨⟨Z457,Z1286,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3353⟩,⟨(R u6 Z650 6),(R Z1479 u125 125),(R (R Z2562 u52 52) u58 58),Z3616⟩,⟨Z875,(R u65 Z1685 65),Z2792,Z3859⟩,⟨(R u6 Z1076 6),(R u7 Z1978 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4085 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4130,Z141,Z141⟩,(R u7 Z1129 7),(R u57 Z2067 57),Z3199⟩,⟨(R u91 Z512 91),(R u91 Z1362 91),(R u48 Z2384 48),Z3427⟩,⟨(R u71 Z714 71),Z1513,(R (R Z2616 u52 52) u59 59),Z3719⟩,⟨Z931,(R u36 Z1748 36),Z2837,Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4154,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1172 32),(R (R Z2165 u105 105) u110 110),(R (R Z3258 u123 123) u125 125)⟩,⟨Z568,(R u32 Z1394 32),Z2422,Z3501⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1544 32),(R Z2646 u123 123),Z3778⟩,⟨Z980,(R (R (R u36 Z1820 36) u44 44) u52 52),(R Z2883 u64 64),Z4032⟩⟩,⟨⟨Z421,(R u57 Z1226 57),(R (R Z2222 u105 105) u123 123),Z3321⟩,⟨Z618,Z1451,(R u57 Z2496 57),Z3568⟩,⟨(R u65 Z837 65),(R (R u32 Z1610 32) u64 64),Z2753,Z3827⟩,⟨(R (R Z1053 u69 69) u117 117),(R u70 Z1938 70),(R u57 Z2924 57),Z4056⟩⟩,⟨⟨Z466,(R Z1294 u58 58),(R u48 (R u46 Z2330 46) 48),Z3376⟩,⟨(R u70 Z664 70),(R u32 Z1483 32),Z2568,Z3620⟩,⟨Z884,Z1701,Z2797,Z3863⟩,⟨(R u70 Z1091 70),(R u71 Z1994 71),Z3097,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z4135 u53 53) u117 117),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1144 71),(R u57 Z2076 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z527,(R (R u91 Z1372 91) u123 123),(R u48 Z2388 48),Z3437⟩,⟨(R u71 Z727 71),Z1525,Z2623,Z3749⟩,⟨(R u91 Z939 91),(R u36 Z1754 36),Z2841,Z4016⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4158 u53 53) u117 117),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1186 u8 8),(R (R Z2169 u110 110) u122 122),Z3291⟩,⟨Z578,(R u91 Z1405 91),(R Z2429 u112 112),Z3514⟩,⟨(R u1 Z800 1),(R u91 Z1571 91),Z2678,Z3786⟩,⟨Z986,(R (R Z1876 u5 5) u53 53),Z2887,Z4039⟩⟩,⟨⟨Z434,(R u121 Z1251 121),Z2265,Z3328⟩,⟨(R Z627 u69 69),Z1457,(R u121 Z2516 121),Z3591⟩,⟨Z854,(R u1 Z1650 1),Z2768,Z3831⟩,⟨(R u6 Z1060 6),(R u70 Z1950 70),(R u57 Z2928 57),Z4060⟩⟩,⟨⟨(R Z473 u66 66),Z1307,(R u46 Z2335 46),Z3384⟩,⟨(R u70 Z676 70),Z1487,Z2577,Z3653⟩,⟨(R Z894 u66 66),Z1710,(R Z2803 u117 117),Z3868⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),(R (R Z3101 u122 122) u123 123),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4139,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u57 Z2083 57),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z551 u44 44),(R u32 Z1386 32),Z2394,Z3445⟩,⟨Z739,(R Z1530 u96 96),Z2630,Z3760⟩,⟨Z952,Z1784,(R Z2856 u117 117),Z4023⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4162,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1202,(R (R Z2194 u44 44) u59 59),(R (R Z3313 u96 96) u112 112)⟩,⟨Z596,Z1415,(R Z2433 u112 112),Z3522⟩,⟨(R u1 Z811 1),Z1576,Z2686,Z3792⟩,⟨Z999,(R (R Z1901 u69 69) u117 117),Z2903,Z4044⟩⟩,⟨⟨(R Z446 u2 2),(R u121 (R u91 Z1258 91) 121),Z2276,Z3339⟩,⟨(R u6 Z638 6),Z1471,(R u121 Z2529 121),Z3611⟩,⟨Z863,(R u65 Z1673 65),(R Z2777 u53 53),Z3840⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),Z3052,Z4080⟩⟩,⟨⟨Z487,(R Z1319 u122 122),(R u48 (R u46 Z2342 46) 48),Z3390⟩,⟨(R u7 Z694 7),(R u32 Z1493 32),Z2586,Z3670⟩,⟨Z902,Z1727,Z2812,Z3876⟩,⟨Z1105,Z2011,(R u57 Z3112 57),Z4121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438883 ok2438883)
