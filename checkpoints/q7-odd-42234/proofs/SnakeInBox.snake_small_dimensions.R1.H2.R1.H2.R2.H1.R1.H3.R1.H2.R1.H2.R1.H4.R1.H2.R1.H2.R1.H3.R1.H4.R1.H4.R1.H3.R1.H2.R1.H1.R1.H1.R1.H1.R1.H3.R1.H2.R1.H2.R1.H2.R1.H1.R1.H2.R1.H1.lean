import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s1821668 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15704506474) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 13893198023) (lf 3162383)) (node (lf 1204243) (lf 3557187603) (lf 6241869909) (lf 3375445)) (node (lf 10330428896601853558792) (lf 11584834534455804051498) (lf 128108474425541) (lf 1105925)) (node (lf 88521156264080) (lf 4765294659) (lf 8523735143) (lf 14630469649))) (node (node (lf 1613957) (lf 3288703019) (lf 6107586579) (lf 3195163)) (node (lf 29138736029715) (lf 1482805) (lf 8523604059) (lf 3408225)) (node (lf 10404224882845128286226) (lf 855786745484361882) (lf 128108608643271) (lf 14362001413)) (node (lf 12013887651) (lf 125358017388676) (lf 24696963180) (lf 125354526933016))) (node (node (lf 1286289) (lf 15906218149) (lf 1540282755446358086) (lf 3473717)) (node (lf 117110136348821) (lf 1499191) (lf 122610177917086) (lf 3506535)) (node (lf 6241624093) (lf 851282596235411612) (lf 13355938164705535475786) (lf 12080021511)) (node (lf 8412526040113556504708) (lf 180324605132808) (lf 1941725) (lf 119858981978166))) (node (node (lf 1695889) (lf 11745452199) (lf 119311374647448) (lf 3440961)) (node (lf 100615582834835) (lf 855784546461073558) (lf 7181459523) (lf 3424627)) (node (lf 10805829783) (lf 105015911309471) (lf 7315742797) (lf 15704342535)) (node (lf 127005875364007) (lf 7315497035) (lf 3293443) (lf 128657088397396)))) (node (node (node (lf 1204359) (lf 102816082665643) (lf 16040714439) (lf 3522835)) (node (lf 1812127763) (lf 3959840803) (lf 6241820701) (lf 3490133)) (node (lf 119307280507017) (lf 105016045559979) (lf 130307497435301) (lf 1089553)) (node (lf 2886000675) (lf 6644359235) (lf 8523735087) (lf 15435874321))) (node (node (lf 581639) (lf 7315267629) (lf 1531274456545771588) (lf 3522851)) (node (lf 46731190542357) (lf 11363464596172608782356) (lf 6376054815) (lf 3514795)) (node (lf 120409073885339) (lf 4094124061) (lf 127008828350631) (lf 15301640197)) (node (lf 55528894275619) (lf 6912794691) (lf 24696946736) (lf 100067638165556))) (node (node (lf 1417349) (lf 3288719403) (lf 122610110881991) (lf 3408183)) (node (lf 7822230220957885309060) (lf 11437260579666835947558) (lf 193520355475488) (lf 3457387)) (node (lf 10805813397) (lf 4228341791) (lf 130307900334283) (lf 12482723847)) (node (lf 56628540137507) (lf 1663051) (lf 210015244632158) (lf 12214845494))) (node (node (lf 1433759) (lf 16040452263) (lf 12765570287955624935450) (lf 3547567)) (node (lf 118209782161559) (lf 3825655833) (lf 15369789603) (lf 3252619)) (node (lf 12819095707) (lf 105015575691422) (lf 7315693613) (lf 10200743953)) (node (lf 15637733513) (lf 15906480331) (lf 3482023) (lf 126458199326806)))) (node (node (node (lf 1089541) (lf 129205167038635) (lf 5839167571) (lf 3277079)) (node (lf 10134659219) (lf 12148170915) (lf 14832853197) (lf 3424599)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 1062975421309026468) (lf 12080021509)) (node (lf 87650737709102135901454371) (lf 55530505150531) (lf 131407411994831) (lf 1032209))) (node (node (lf 1630343) (lf 11879686315) (lf 119311307415701) (lf 3211559)) (node (lf 99516071190675) (lf 103915996995733) (lf 69825364451359) (lf 3424613)) (node (lf 120409073868947) (lf 4094074909) (lf 1044962122311188646) (lf 15704342533)) (node (lf 12148056227) (lf 47834057990211) (lf 203416228479026) (lf 119858847760436))) (node (node (lf 1679533) (lf 7449468971) (lf 122060287959238) (lf 3522871)) (node (lf 30238650343447) (lf 101717107957927) (lf 1859683) (lf 3408241)) (node (lf 14832607389) (lf 8523341879) (lf 129207851638955) (lf 14362001415)) (node (lf 11745419427) (lf 12175256455500821782594) (lf 1720444884026638398) (lf 125356808634426))) (node (node (lf 1187857) (lf 401455) (lf 121510733373595) (lf 3457353)) (node (lf 6715326495144419672198) (lf 12416639157) (lf 1053968771944571042) (lf 3416479)) (node (lf 14966841503) (lf 4228259873) (lf 15906726093) (lf 12214255633)) (node (lf 1044936280432230564) (lf 15906611405) (lf 3178761) (lf 126458467762266)))) (node (node (node (lf 565253) (lf 837765199746654370) (lf 6107619411) (lf 3473689)) (node (lf 12013723795) (lf 12282388627) (lf 995415378645057692) (lf 3391835)) (node (lf 32437539397651) (lf 855787295844221098) (lf 1612349146651181126) (lf 12482723845)) (node (lf 15235063971) (lf 6778691653) (lf 1076488969238724782) (lf 102264782405656))) (node (node (lf 237585) (lf 11879686309) (lf 118761551593620) (lf 3309867)) (node (lf 117110136283283) (lf 846777897163571348) (lf 122610245099679) (lf 3359079)) (node (lf 1946378261) (lf 12685107373) (lf 15638257893) (lf 1187847)) (node (lf 12148121765) (lf 117661570228358) (lf 1908921) (lf 12080627764))) (node (node (lf 647185) (lf 11879702699) (lf 14564384981) (lf 3522875)) (node (lf 47832447049751) (lf 855785096552530086) (lf 6778806307) (lf 3506545)) (node (lf 6375596059) (lf 69823216705583) (lf 1062978719843958954) (lf 15301640199)) (node (lf 15503581351) (lf 119860593524939) (lf 3195139) (lf 117661971955796))) (node (node (lf 1187977) (lf 1466419) (lf 999920078253801626) (lf 3244363)) (node (lf 1253401) (lf 1515701) (lf 1603340847750594596) (lf 3441023)) (node (lf 270367) (lf 1441185969646010400) (lf 1067481769849749676) (lf 14227767313)) (node (lf 1044936280432214152) (lf 6375989319) (lf 3195149) (lf 128658162139236))))) (node (node (node (node (lf 9518817198302440767492) (lf 10994520702001000833058) (lf 14966972619) (lf 3211535)) (node (lf 1543675923) (lf 3959873587) (lf 6241869901) (lf 3391829)) (node (lf 10330428900450345598984) (lf 11584834534455804051482) (lf 130307497681093) (lf 1089543)) (node (lf 1335331) (lf 5033730115) (lf 7449927759) (lf 14630920282))) (node (node (lf 73735) (lf 3020251173) (lf 102157552558725185994768402) (lf 3244315)) (node (lf 46731190509587) (lf 31339638579221) (lf 6376087583) (lf 3440993)) (node (lf 10404368998033204142098) (lf 1548349) (lf 131407277777095) (lf 14362386518)) (node (lf 15235113123) (lf 125358554259588) (lf 202317522370608) (lf 126454038577176))) (node (node (lf 1417361) (lf 15906349229) (lf 1540282755446358038) (lf 3506485)) (node (lf 6641530511650192507012) (lf 31339772698647) (lf 122609909481630) (lf 3539303)) (node (lf 10537361557) (lf 1564735) (lf 13355938164705535475754) (lf 12080701492)) (node (lf 1368103) (lf 180324605132808) (lf 1941693) (lf 125356540198966))) (node (node (lf 1302663) (lf 12819226795) (lf 1794139) (lf 3473729)) (node (lf 118207768879251) (lf 1515577) (lf 7181459491) (lf 3473779)) (node (lf 12819112095) (lf 105015844192430) (lf 7315742765) (lf 15704580202)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 3326211) (lf 14228111444)))) (node (node (node (lf 1335431) (lf 129204361732267) (lf 16040845519) (lf 3277077)) (node (lf 3422773267) (lf 3959840787) (lf 121510733455565) (lf 3539285)) (node (lf 6789122479188201341064) (lf 105016045559963) (lf 1062977070778040516) (lf 1187973)) (node (lf 3422871587) (lf 6644392003) (lf 69826438324327) (lf 15436226662))) (node (node (lf 1122439) (lf 4094009381) (lf 1531274456545771540) (lf 3178789)) (node (lf 46732801155093) (lf 11363446580124630417428) (lf 8523604047) (lf 3539297)) (node (lf 102815008776339) (lf 33539064504365) (lf 131407143297191) (lf 15301910628)) (node (lf 55528894341157) (lf 5839118407) (lf 811091) (lf 102266661453876))) (node (node (lf 1679493) (lf 3288719399) (lf 122610110881943) (lf 3424567)) (node (lf 1237015) (lf 11437260579666835947542) (lf 193520355475488) (lf 3342701)) (node (lf 12684894365) (lf 8523341883) (lf 130307900334251) (lf 12483354682)) (node (lf 56628540203047) (lf 58829979623499) (lf 210015244632126) (lf 116560715481146))) (node (node (lf 1695903) (lf 16040583343) (lf 12765570287405265141786) (lf 3375433)) (node (lf 118208171532435) (lf 3825639449) (lf 15772475619) (lf 3449251)) (node (lf 14966579355) (lf 4228358177) (lf 13429720636300764741676) (lf 10201735192)) (node (lf 15637717129) (lf 14027432133) (lf 3514795) (lf 128657222615126)))) (node (node (node (lf 73733) (lf 102816082649251) (lf 6107603027) (lf 3375385)) (node (lf 10403094675) (lf 12148170899) (lf 14832853149) (lf 3473751)) (node (lf 7969822190145161576584) (lf 105015911276715) (lf 1062977070777794724) (lf 12080685108)) (node (lf 11208532131) (lf 55531042021443) (lf 131407411994799) (lf 1187966))) (node (node (lf 1122313) (lf 11611234469) (lf 121510330671253) (lf 3309863)) (node (lf 117108257235091) (lf 103916265447573) (lf 69825364418639) (lf 3457381)) (node (lf 837756402579759250) (lf 103916399665325) (lf 1071984270166769830) (lf 15704563818)) (node (lf 15369281699) (lf 56630687883331) (lf 1859763) (lf 125356405981236))) (node (node (lf 918828892453732484) (lf 4228243495) (lf 122060287959190) (lf 3359035)) (node (lf 47830836387863) (lf 105015777091735) (lf 6913040483) (lf 3441009)) (node (lf 1302559) (lf 8523341871) (lf 1071986469458690250) (lf 14362402902)) (node (lf 12282290339) (lf 12175328513094859710530) (lf 1720444884026638398) (lf 126456320278586))) (node (node (lf 139273) (lf 401453) (lf 122610245001371) (lf 3490121)) (node (lf 7895918115861830975622) (lf 1515703) (lf 1876069) (lf 3359103)) (node (lf 8191210140627843104918) (lf 4094042145) (lf 15906726061) (lf 12215001142)) (node (lf 1044931881714614408) (lf 8707854109071898132676) (lf 3211529) (lf 128657491050586)))) (node (node (node (lf 1122437) (lf 1053937981860438178) (lf 5839151171) (lf 3490073)) (node (lf 12013756563) (lf 12550824099) (lf 1826911) (lf 3440987)) (node (lf 50031738724379) (lf 855787295844221082) (lf 1612349146651181094) (lf 12483338298)) (node (lf 11476983971) (lf 55531042086981) (lf 131407344681134) (lf 116558433779736))) (node (node (lf 368657) (lf 12685025453) (lf 120960574849172) (lf 3375413)) (node (lf 99516339658901) (lf 828761849185206420) (lf 122610177982670) (lf 3408231)) (node (lf 2214830101) (lf 12685107357) (lf 1908967) (lf 1187975)) (node (lf 15369347237) (lf 126457663250566) (lf 1777849) (lf 102266795671606))) (node (node (lf 9961593105864873607174) (lf 11879702695) (lf 119311441764505) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 855785096552530070) (lf 7181492323) (lf 3539313)) (node (lf 6375858207) (lf 69823216705567) (lf 1071985919098699946) (lf 15301927012)) (node (lf 15503646887) (lf 128656686547147) (lf 3219847) (lf 119860995244116))) (node (node (lf 1319057) (lf 3691421747) (lf 120960977551514) (lf 3260747)) (node (lf 18143619768341) (lf 12416622745) (lf 1603336999258325028) (lf 3473791)) (node (lf 270365) (lf 1441185969645944864) (lf 1957999) (lf 14228267092)) (node (lf 1400875) (lf 7449862223) (lf 3244301) (lf 15301853284))))) (node (node (node (node (lf 1204357) (lf 10994736874783114616866) (lf 16040714443) (lf 3244303)) (node (lf 1812111379) (lf 3691405347) (lf 6241869853) (lf 3424597)) (node (lf 10330428900450345582600) (lf 11584825526706189451290) (lf 130307497681061) (lf 1106053)) (node (lf 2617548835) (lf 6644342851) (lf 7449927727) (lf 15301640209))) (node (node (lf 188423) (lf 3288703013) (lf 1744981) (lf 3277083)) (node (lf 46732801122323) (lf 31339638464533) (lf 6376054863) (lf 3473761)) (node (lf 102814874558611) (lf 4094124085) (lf 128108608413863) (lf 14630469637)) (node (lf 8338730055520019054755) (lf 1630279) (lf 202317522370608) (lf 128653061865496))) (node (node (lf 1679505) (lf 8707709976289488486564) (lf 1540278906820018198) (lf 3522869)) (node (lf 7822122132367603810436) (lf 30239992635415) (lf 6376103969) (lf 3359083)) (node (lf 12684861595) (lf 4228341815) (lf 13355938164155175485482) (lf 12214255623)) (node (lf 30239724199971) (lf 22012280840) (lf 1810621) (lf 126456051843126))) (node (node (lf 1433735) (lf 16040452267) (lf 12765570287955625001034) (lf 3506497)) (node (lf 100615985504407) (lf 3825655861) (lf 15504023779) (lf 3506547)) (node (lf 14966595743) (lf 105015844192414) (lf 59930565189709) (lf 1032199)) (node (lf 12416508069) (lf 13758980293) (lf 3416479) (lf 119861129461846)))) (node (node (node (lf 1335443) (lf 102815948431523) (lf 8781650092566125297862) (lf 3211543)) (node (lf 5570256915) (lf 12282405043) (lf 14832853205) (lf 3359063)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 1062977070778040484) (lf 10200743941)) (node (lf 6644097059) (lf 1613893) (lf 69826438291535) (lf 15704342545))) (node (node (lf 1237127) (lf 7315234853) (lf 1531270608053633044) (lf 3227941)) (node (lf 46732801187861) (lf 11363464594523139899412) (lf 8523603999) (lf 3375461)) (node (lf 120407194820755) (lf 33539064504349) (lf 1071984270166999238) (lf 15435874309)) (node (lf 10773132750418740527108) (lf 6912860231) (lf 811059) (lf 116560312827956))) (node (node (lf 1417373) (lf 7449485359) (lf 119311441649815) (lf 3473719)) (node (lf 30238247673875) (lf 11437233557518980268054) (lf 23623090208) (lf 3285391)) (node (lf 12684861589) (lf 4228309039) (lf 130307900137643) (lf 14227767303)) (node (lf 10846928735012479320070) (lf 58829979639883) (lf 210015244501054) (lf 117660227125306))) (node (node (lf 1695919) (lf 8781505959783715651750) (lf 122610379350219) (lf 3408201)) (node (lf 118209782145171) (lf 12416639157) (lf 15504007331) (lf 3187075)) (node (lf 12819095703) (lf 4228325425) (lf 15906726117) (lf 12080021521)) (node (lf 15637815433) (lf 14832738501) (lf 3547567) (lf 14362329174)))) (node (node (node (lf 172037) (lf 129205167055019) (lf 5704933443) (lf 3408153)) (node (lf 12013707411) (lf 12550856883) (lf 14832804045) (lf 3490135)) (node (lf 7969822190145161560200) (lf 105015911276699) (lf 1892455) (lf 12214255621)) (node (lf 11476967587) (lf 5704884293) (lf 131407344877774) (lf 98966247473176))) (node (node (lf 9739988966106397196292) (lf 12684992683) (lf 120960776315076) (lf 3244331)) (node (lf 99516339626131) (lf 103915996881045) (lf 69825364418591) (lf 3506533)) (node (lf 981871590655615122) (lf 103916399665309) (lf 1071983720075411622) (lf 1032197)) (node (lf 125905692565667) (lf 56630687948871) (lf 1851570) (lf 126455917625396))) (node (node (lf 253969) (lf 7449468967) (lf 118761685827734) (lf 3391803)) (node (lf 47832447000599) (lf 105015642841239) (lf 7181475939) (lf 3457393)) (node (lf 2214846491) (lf 8523341855) (lf 1071986469458690218) (lf 14630469639)) (node (lf 15503515811) (lf 129207314784459) (lf 3162371) (lf 128655343566906))) (node (node (lf 270353) (lf 11879702701) (lf 122060556427466) (lf 3539273)) (node (lf 7896026205551489900678) (lf 12416639129) (lf 59930162520101) (lf 3383707)) (node (lf 1318945) (lf 3825606689) (lf 15906676941) (lf 12482723857)) (node (lf 1044936279761125512) (lf 5302214727) (lf 3227913) (lf 14630764634)))) (node (node (node (lf 1220741) (lf 1053944579064422562) (lf 5839151123) (lf 3522841)) (node (lf 801725406134829203) (lf 12550824083) (lf 6376087639) (lf 3318163)) (node (lf 50031738740763) (lf 855787295844155546) (lf 1612345298024710182) (lf 14227767301)) (node (lf 12013854883) (lf 125908377247941) (lf 131407076245678) (lf 117657945423896))) (node (node (lf 630801) (lf 15906250925) (lf 1761367) (lf 3391797)) (node (lf 117108525703317) (lf 846776247694688404) (lf 1004422578034032798) (lf 3424615)) (node (lf 6241394717) (lf 12685058221) (lf 1908965) (lf 10200743943)) (node (lf 15369412773) (lf 126458200121478) (lf 15638143161) (lf 116560447045686))) (node (node (lf 1302673) (lf 12819243183) (lf 14564384921) (lf 3375425)) (node (lf 84023517438318590189256710) (lf 828762948696850582) (lf 6913024067) (lf 3359091)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 1941613) (lf 15435874311)) (node (lf 100617059360931) (lf 1679437) (lf 3227907) (lf 125358553464916))) (node (node (lf 1450129) (lf 3959857203) (lf 122060489179290) (lf 3342667)) (node (lf 13745439023113) (lf 1515673) (lf 13134568224772871192612) (lf 3506559)) (node (lf 270361) (lf 1441185969377509408) (lf 7449960551) (lf 14362001425)) (node (lf 58827831877675) (lf 14027448519) (lf 3260685) (lf 128658296356966))))) (node (node (node (node (lf 1335429) (lf 10994736881380318609451) (lf 14966972615) (lf 3293455)) (node (lf 3422724115) (lf 3691405331) (lf 6241820749) (lf 3473749)) (node (lf 101715094462613) (lf 11584834533905444192282) (lf 130307766132933) (lf 1187845)) (node (lf 6644080675) (lf 5570617411) (lf 8523735119) (lf 15302008932))) (node (node (lf 319495) (lf 4094042157) (lf 46734814781461) (lf 3522847)) (node (lf 29139004497941) (lf 11363464596172608782372) (lf 8523604055) (lf 3490145)) (node (lf 120407060603027) (lf 4094124077) (lf 131407143526599) (lf 14630821978)) (node (lf 1351717) (lf 5839052867) (lf 24696963120) (lf 10201579544))) (node (node (lf 1286277) (lf 1433647) (lf 1540282755446259734) (lf 3359031)) (node (lf 7822230220957683957892) (lf 34638307581975) (lf 23623090268) (lf 3391851)) (node (lf 14832345243) (lf 4228341807) (lf 131407546245323) (lf 12214919222)) (node (lf 56628003266595) (lf 22012264456) (lf 15839494332) (lf 128655075131446))) (node (node (lf 1695879) (lf 12819226791) (lf 12765570287955625000986) (lf 3522881)) (node (lf 118208171548823) (lf 31339772813337) (lf 15772459235) (lf 3539315)) (node (lf 10671579287) (lf 105015844126878) (lf 7315693645) (lf 1106046)) (node (lf 15637733541) (lf 14832738507) (lf 3449251) (lf 125358687682646)))) (node (node (node (lf 89070240841860) (lf 129204227498147) (lf 14027440272) (lf 3227927)) (node (lf 82814444134824463330082835) (lf 12550840499) (lf 121510733455517) (lf 3408215)) (node (lf 7969822190145161576596) (lf 103916399648923) (lf 1044961022799544484) (lf 10201636888)) (node (lf 6644129827) (lf 46734412128323) (lf 69826438291503) (lf 15704662122))) (node (node (lf 1368199) (lf 7315365933) (lf 1531274456545656852) (lf 3162407)) (node (lf 83418980732527781374738436) (lf 11363464596172608667668) (lf 69825364451415) (lf 3391845)) (node (lf 120409073901723) (lf 4094074925) (lf 1071984270166999206) (lf 15436128358)) (node (lf 10773348923200854310916) (lf 6912925767) (lf 679987) (lf 117659824472116))) (node (node (lf 1679517) (lf 3154468903) (lf 122609976533143) (lf 3506487)) (node (lf 47830433718291) (lf 11437260579666835849238) (lf 23623073824) (lf 3375473)) (node (lf 14832345237) (lf 4228309023) (lf 131407411962027) (lf 14228185172)) (node (lf 10847144907794593103878) (lf 58829979607107) (lf 1720444884026638398) (lf 119859250413626))) (node (node (lf 927837191354318982) (lf 1450033) (lf 122610379350171) (lf 3424585)) (node (lf 118209782210711) (lf 101717107974297) (lf 15772442787) (lf 3219847)) (node (lf 14966579351) (lf 4228325409) (lf 130307900350669) (lf 12080783412)) (node (lf 828759099600830600) (lf 15906480325) (lf 3383707) (lf 125358956118106)))) (node (node (node (lf 303109) (lf 129205167022243) (lf 5704933395) (lf 3424537)) (node (lf 10403111059) (lf 12282388643) (lf 14832803997) (lf 3539287)) (node (lf 1269787) (lf 105015911211163) (lf 61029808136231) (lf 12214902838)) (node (lf 12013838499) (lf 6778626117) (lf 131407344877742) (lf 100065759117336))) (node (node (lf 684626317392527492) (lf 15906218155) (lf 120960776315028) (lf 3260715)) (node (lf 117108525670547) (lf 846777897163571364) (lf 122610245099727) (lf 3539301)) (node (lf 981886983818403986) (lf 12685107381) (lf 15638257893) (lf 1089662)) (node (lf 125906229436579) (lf 127008023109831) (lf 1908953) (lf 128654940913716))) (node (node (lf 385041) (lf 7449600047) (lf 122060220711062) (lf 3440955)) (node (lf 47832446984211) (lf 105015642742935) (lf 6778806339) (lf 3482023)) (node (lf 2080595991) (lf 69823216705591) (lf 1071986469458493610) (lf 14630838362)) (node (lf 12282355879) (lf 129207314800843) (lf 3187075) (lf 12483280954))) (node (node (lf 401425) (lf 97318457409680) (lf 122060556427418) (lf 3195211)) (node (lf 7896026205551422750854) (lf 12416622745) (lf 1603340847750594628) (lf 3408255)) (node (lf 2214846489) (lf 1441185969646010416) (lf 15906676909) (lf 12483436602)) (node (lf 1044936280432230536) (lf 6375989323) (lf 3178765) (lf 126459138850916)))) (node (node (node (lf 1351813) (lf 1417261) (lf 6107586627) (lf 3162395)) (node (lf 1220629) (lf 6863008549520194945170) (lf 6376087631) (lf 3375457)) (node (lf 50031738707987) (lf 846779546229620890) (lf 1612349146650951718) (lf 14228168788)) (node (lf 15235080355) (lf 116561924366468) (lf 7449976881) (lf 119856968712216))) (node (node (lf 9887797121271134814212) (lf 12684992677) (lf 52232641372183) (lf 3424565)) (node (lf 117110136316053) (lf 846777897163456660) (lf 122610177982622) (lf 3457383)) (node (lf 4093878293) (lf 12685058205) (lf 1925227) (lf 10201653272)) (node (lf 125906229502117) (lf 22012280900) (lf 15571026104) (lf 117659958689846))) (node (node (lf 1433745) (lf 16040468655) (lf 14564368537) (lf 3408193)) (node (lf 84023517546408279781031942) (lf 855785096552431766) (lf 6913024035) (lf 3391859)) (node (lf 10805829787) (lf 105015911309487) (lf 7315742821) (lf 15436144742)) (node (lf 127005875298467) (lf 5167996997) (lf 3260675) (lf 126458065109076))) (node (node (lf 1712273) (lf 3557187619) (lf 1810525) (lf 3342675)) (node (lf 10330428900450345598996) (lf 1531963) (lf 1603340847750348836) (lf 3539327)) (node (lf 88521290514576) (lf 1441184869865881632) (lf 8523735147) (lf 14362484822)) (node (lf 58827831894059) (lf 14966989007) (lf 3326221) (lf 15436071014))))))
set_option maxRecDepth 524288 in
private def p1821668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x249e2bd852c924b13542af84f68bb31bbc2ec45f98bf2016a115c22b044b08941bb4923874a1112490c0d50889247e06a82cc902f1e3c26a855f0afa1abc27b83990ef611643bf83af0b421b3c37a8816923b09ec165491b88221dfa053c0a7055122460558890923305f42664917864a0de22fbc5f7007d21f624d84a110f924562088913815610aa488c39909ed21f623a87828baf21f427b45d58bae1752487c3af0881243605582a892170e6427b887b0851047e0fe820108ce119408d811f079e0f2c40d49098696173a483c09901e124160ed81f692070fb41cf49018fda11643f148ff88fa11d422b8097092604ca413c493104d23c60e982dc91bb1b5c33848c38aba142a453c1db05b922160e182c890c70d5c45e424d849a0df21e1c3510b950dbe275852c86db14740e182dc858f0b1c1b7853d0a761ca439688670d5e179436887350b02169c1b688f086df0b8c380870d10c61c842df83c30d0617943508735110a129c1b784cc90c71c04386863d88ba16fa1e1c45f11850dae2ae85a4858f0f0c16387110e021c3400b801510c6117c38e88930c7a1a242f285eb0d42190c39a82af110a129c1b584cc90c7229c38a8863058e1c4400b80150b7e1cd446e8279052a0aac38c863b069617bc37988bc91bb032c16d834311e1229e1638711002e005413d82ab0c7617bc37988610e69218e38082fd0e19218625388fc87870b1c38887010e1a032c390845d11fe0f0c38e863d0bca229a31ec019002e005431e868311b90f0e00c8017002a004c4288455074a101c1e1866d0bca18f4155886104f61c52430c017002a0aac43082790e32218c16d48ff8e021c3422e82c70e22032c00b801505ea1c5413d82ab0c7617bc379845309361cd447ec3510b9923ee1d784a711f322f447bc85d088123d63758690915b1bd434645258d0a22b426342c7858e149429e853b0e521cb443388a3114d14962928734887f10fc26345258e021c3417d80cb0a4a16fc442c45f0e3a224c41588bc8a4b0d0c1a8888f0e290b1e39a87210e021c3417d845d0b7e032c1638715111e21641a188710a490b1e29e853b11e21ca439682c709a61604442886691e7215c35648f18a7a14ec394872d10ce1604477c6b30b9617a437d48ed90ce1ca2475c4db11d30ebc28c48b589ce16d2380c70101aa1c5406588b511d2223c42c81db0e5a0d0c438873491d30bac38848e7919e1722472c6b911ab1bd433548b58e020354065871511aa16ec0be8013002a041430985ef0de6239444782db0e220a5445a83250e3123961a188bd0e6923560be8013002a041430b85e70cc2184c2f786f30e2a235438888b5064a1c6414a8735094e1734471c34311b523564478859051a0bc41a185bf06f20c8c0f382b68e03032c46a82e905d61c0438a87110686223a380c73505d21c5438088710e592386457842e91bf1a0c37886a090e30064009887091bb0aac2d7842c914f19b445348db85e60b6a46cc5290b69235e2c685c891ab1c840658019002a004c0be81050c2e18642f385e90d4619c426683c109360e9422b48d389361332468c1310641233e43686ac919b099c1b345258e5a149422a48cb90fa2152433c019002e219a464c2950635231e2c084d30a3123162f7869f094e1332461c8930e39230626985810a3522fe0ed852e917b129c2e648bb83b6216245cc4c90b9222de436869e916b005c00a8013020a0abc459c8a90c2922c6133806e915f1a1426788ad8bce1a8a415c82b0de522ae32f88a98de218f2453c01900260f1a452c66d11471bc4357461b8d52186a450c8570d3d227e323889d8dea197230fc6ed0c3d0fee2e683fb0b95226e147831a8c431bbc31048998b0e172244bc5ef0de6173244ac3370635224e00c801511231044216488f851a0bc416d488d896e0f5c23e488b8aee014a444c86d0c75221e22c85be8e030bcc0ed870105b92216357851b0bca1aea441c4a10b99220624d84528c8b17b4322487f8bd61a2243ec42d10f71acc36b868690f31a2443bc6a90c8521d633688738de21a0a438c581078e172c436866a90df0be42df464190661902436c6f50de521ae2d982b690d30eb428c486789a613ea380c7010022219614c8297001d194e2f7865290c71c1c380836106be01ba430c27d10bf005c00a82aa8ce717ac339485d8d221bac37c485b88261c7242cc28d05e20b7231bc6250d9a18da42bc6f50d7121561cc84fa90a7134c27c485188b2114a07dc27b0de61be42f785e70c76197432582a906f203ec165484f8492080a426c50f0a1a0fbc1cf48438812210a425c2170ab5212626a855f0a85211e0ea88458a7614c2362c6f50d89210e135806e90830c3c23b483f89d216d241ec0d901ae203a41dc64d0d7f1b5c35f4839813e10aa41bc17108ed20d60988476906717a4359483181aa0b2a417c399085120b627585b4905717bc34048298a7a142a413c49100a5209619d881490470a6c14e800e8c0715542ad824307d2014a2fcc6030bb700fc2ed85f8904315f428d45d58baa000a40fc4ef001d2076056881b800600fc2ea86ed0bed206637a8646902f1ae428c48158ae615c402948138b66201a408c3570b95203e0e481cb101b000c02d85d90dde180a405c60300b520260748454900f076c298480583620aea401c0bf0871) (q (ReplayFast.packedGroup 6 0x1acc36b8687085e02ac3b782f1066e0ae2328c77f05a61cec03083a50ca213441dd84eb09ca1e3c3c389290abe0efc45284f68ca3041c2f2870b0e7616d4328847d10462792328c1070efe16d4432877305a6123402f80430e161cec030804507b6208c1cf87770ca217044e946518e7601841dd804507b60e942bd85230a8e1e4c2858787102224a437988d5077d0b4e3bf85e5020e114c32880ed10ca16d4246877b133e1dac4bc8793019617140be867106860b4c15c896f0ede0bac4f780ff0df2185e37586168ce30174020870b0e76018402285b313d2256c18c81328ca31e4c2f281070efe11441d28453091a01ec03c805f00ba0104385873b0ee60da41a885c50b8219442df86710b6a134429089ef13d61e2c4b6c9f50df519c604c8907022a031c148800e8ca31e4c3b980cb05c616e433882cb074a1dec3858045073e1942338c77304f60a0c3b7877705f6277a328c64d0ca21b5c33486710dfe0efc4f7839912d9256e4ad85b493f7154423e495b903e256a337c6eb0cdd27a602f80430e161cec4f449f98cd219424fbc6eb0df2172a4e9c5b50aaa06844e949f58d7e14624f9c70b0e76003c432883e93e3025c4ad49ef93d6172a4f6c551064127ae2c0857f0f1613ac3c749e98346207c10d49e786a21e4a4f2c05d0082278e04d813290cb1c2c39d886493c30e64217492f8e161cec49785b493bf017439d80f1120e277604b831a93b705f4267410780820114083849893ab0ebc4c9c4410a321a9e35f86928b331a4433141078b321e1c4c985e500821c2c02285c50f261a9c3bf885113aa0e8421c8091020e26b417880c29193231c4bf85cc8d4f1e0c3c984a10b8a11fc263841909421a8435386f10d521a6437e8467117a045c46449d98a7616fa4eac9d508a216fc1d287830942173437c86eb0d7a231c29d878a93af14dc29748c986860d441a588c893ab0d0c02e804106a20d2c3b98777052a0c6c09a809708a5166629e859893971bec2d386918dae1b522ccc59913961e3c4c987830bca0104022847f0b7e17043c9849909421a444ea84e50a5e079428649d58e7601843c583bb08a2258c4ea877e8d231c2c39d80610a16139427484390776003c22880b30efe1a443b549d58df20e34375866f13a30ebc1df49cb80c201142b684e707b2154a2ccc05f00861c2c39d8061008a16642e089d10b3a14dc28689cb07b216d42ac89d3904608624e8c05f00c2166a2ccc05f00c2139c2728598939f0ebc26389af0881273614985b493970184022819507b2156243bc4e5037a14e428746898d1221dc15449c98696172a4e3c581075e271647b85c893870354174896b06a225d416549c190321a024dfc2cb107a0b22302c60500b5264e3c18041008a126422f8992937b1a8c263499388fe1dac22c877f0d231e4c24e841900be010c385873b098e1a8c35086a70dd61bc435486910d321bf44b5844108ca17244b18773075e0f242bd878f0f1613ac2da855b1046264a4ddc8b7099126264c4868c93731aa435349b78262256a4dac6a1098d26ce0be896b135e13224d8c28f0b6926be456869e935b017439d8107012203c24d5c581135317244d3c5a1134b1bcc4d1c6f50d9d26862ce8552933f01ec03c80e9133b0bd408945e58bca018402e848d0981266e2be84db0a31212e277884a933309ec15345eb8bd61a9a4cbc9730b69263e2a7832091931ddc46487728bcb0114020849908da1e4c3bd849b08fe263c2f28772932b16042e445e78d7a179c357c6f90b9117be17985be8bcb131c34f86a10bde179437986830d5e26544b1878e932b26543c38399085216ac2e484f70af616042ae855309d61e2a4cac05f008615b427385590b6a0a544c9c2970431263e3c9849b131d26462ae84f6931f131c34f85ef0de623f24c6c5c913171bcc4c4c5ef0d3e131a4c3c17d0991261605582aa93070d4447e82c913031be4325c6eb0c9525fe37c897d8dd61af24bdc6fd10fe10a24bcc0410e1603a407680c492ef0c9418145eb8b5217ac36c49758d2a1aa43274973801a13c24b8c68f0de21b7a4b7c09f01560ae43b7496d8a161e1a4b5c0d50885239e3c9878f0d76239a4b4c4110851259e03e807912cb0bcc48249638afe1722473c4a709aa157c2bf88e709f1231617982dc8bd31aec3c784d5013e23143b5845f0ef611743bf8411073210b434385e90d6613f62af84fc92c3157c27c495f8646171a4aec4110855256e1ed847c91070d2c4414959869605f41bc48c581f2027c35d878f09aa018402280410e1623143bf845912521dec062809307b6256427e86b30bd21a1c216842f082611fc23d878292b3157c3c7495389e216d2333c6ff06f217b62f68666918b1e3c4a987930de605f446249578d3e13324aac58b0a31254e3c989518afe205a4a5c793102f129c2e446bb8f1e13540d388170bca1aec2dd894a929f157c2bf85a0929b0a0c165494b80fa01e40f781f9038614ec410878a929316dc0fc494785e20a3415b4945875e14724a1c58b0a3525060be80fe927f035449ec345059524ee2ae847f0b8d24e62ae85c6926f171415e4935885e10b4499c4891263105420b881a925f0a44149800e8acb13542b2839b09ed24b632386f50c2524ae14185b0902f069c03e8079102e1e2c29d85bb03f124a622c83990ef5) (ReplayFast.packedGroup 6 0x12743ec4a338c42202a4b3c9671447128425387e492cf1fb424e87f492970a0c164420b8416155a301c2170c05250e1a283028ecf035422341a584ca09a40d244bd80c6019c25e4763806200b422a40f582de03d21ffc3ff00fd1d7e26d89428e971d2c3adc34b0b991d5e39f89630f8d1d4e2be85408e9f05ac09945e98bd21e1a3a5c8fd0f751d1e26a84f68e87007c4a5473f86ae173239dc7d30f8a0a0c1ab83008a4712ec20584c100d205bc2ce852308a91c9e205859d0e1701a42614705803e007415d46f589de12fe14885b4897712fc03584ba8de3019c03184c28ddf05bc07b46ed85221bae2da8199056d1ba621c814f08691b9e07682da8dcb007c00e82be8bd700c40178534899717ac265428584f60a12007c723001d1b8e38f86e28dc31c5c37046df8e6e1b7a36ec7330db91b3638986cc8d531c3c354469d8e5e1a7234cc72b0d311a5638d86948cff1c9c33f406f8e1601ba32dc70b0cb500ae00d802a84b3007c4b3423184b208c201bc01b006d00d60398023006901be382806e8017002c0374009801201ba007c753001d1b8e3a7800e8dc31d1c00746df8ece003a36ec763001d1b363a1800e8d531cfc007469d8ebe003a34cc75b001d1a563a5800e8cff1d5c007465b8e76003a032c065001d018e031800e806300c4007402f805e003a015c02b001d019e033800e805b00b4007403f8cb600fa001c65b0005016e34e805a8bc31a742f045e38d9a178a2efc6cd0bbd19ee366867a8bbb1ba42ee462d8dd218b2307c6e90c1d17d637485f48cef1bbc33b462f8dda18ba303c6eb0c0d19a637886de8cb31bc434c46558de219522ffc6f50bfd0646334819082bb19a40ae408f8cd2023a314c6690cb11876334861c8c4f1aa434a45b18dce16c2304c6e50b61181e37085b08bff1b742d845fd8dc616c2211c67f08450646314819082bb189c0ae408f8c12023a02dc60700b500fe2ff803e8bf717ec01f45e38bfa00fa001c5e3000517862f080028bbf177c00145dd8bba000a07dc2e701f521ee269887a907b009441e480f804e203a504c09b132d267e2738a2291d715f4475489d852e227244ac28f1129037601280dc815f005405741ad802e06b20d7c017035d037e01280de81b7009406d41cf804e073a0e6c0270399211e2768846806b004c01a496784662822118c07d0461241e22e899e92070084481484f8a76259a207c02d120d01fe03f840e877300c41dc43bd80620ef21ddc03107750e8e01083a28187007406140c5803a0312063c01d018d060603d8180806f00ac01b42218442213a421c031108503c601680f081e700b407940f5805a03d207bc02d01ed0e7e010839e81930074064427780fa09da0bfc07b02fd078e01781e2874300841d041c1803e0702505c01d141528c61f283da924714f42df42cf859e0b2c0e185af124614ca142c5ad050a06b427c4231846209da517c29513c928b60be82eb06f128ae16489810b9528a61eb84eb0b22154a36bc8b709991b2636b86c8944f21b44b1454d8a9a11ea31fc6eb0c7d28962e4841911ed1b1e37886c6944715bc2a983e50a1528860b5831a943f084418c46018c02016a50ec2370435095e12b82550591286e25685cc943312bc20c8440942f16ac27b4a15806609bc0fc46d58daa1b5c3524a1384f6035417382cd12ea111a508c4d30fb9283e2f985d98bb2000a506c55f0fc1282e0498143018d28260ca81c0940f06740cd8318940b15ec1d2852c934b26942d14a0381aa1e6a500c1c303e127fe42e896a93fb08cc18c44df8392137c28d49f7894227d62c585c893e70e3427d468384de1a0a4eec29d13b927a624d8450934727a428c46b98b42268c35c49ef88321f6a4f4c5ab0889180e1908319028a180a4f3c05b0c0217c24f2c1db05b1277e1418357060522760ef82e086cb013c026857886c70d9403483628d1b0ba40be896b06f2227434649d3934e204235ec9f70d79270624b849500a525e625284cc92e3013c028834092df05c41b3495b85760adc0a680c4909b21344a5c0210a1d242e269890a8dbf1b7c2d848b1805e22c249bc01d004210e2417c413105d24ae13e827b0f7523fe22c843691e705b422b48d589a613543fe48a5925625c44b546018dda180243dc51911e613da43ac5b112e21102411c01d004210ea40fc27d054d1bce214887b09f51ace1cc83bf10ea10a2323c47f05a61e4c253898b0c8e1e2c2c0881705a51ac613d88308d07070c0fb4647820e123432382d308fe1a0c3c346478c8e1ac4275810705a6017c021870b0e7611fc246856d0ef6142c208838d08521a0437a86f30d6615ec4a546b389d6274a342c6eb0d091ac629b878705a6041c23f848d0d071dec208839908521a0c37886a10f2619c625384c68ca30a542da46478f1e0b4c23f87930afe129c4c645e58dd61ac2169c73b00ba17943bf86470b6a194422b82d308ba219448346478efe1794083865105a6123423f86710bca041c3bf865108ae16cc26880cb05a611743b5848d0ef61c2c39d847f103e139c07680910f0e1dcc49489e70c8e21540d389370ede09ec05582e70596270421746478d5a1acc37a86d70c8e1a1c21485af05d20b2a338c4570b66134422e876b0ef60174020870b0e76018402289f107b603c406288ff13e61e1c49486bb09f6))) (q (ReplayFast.packedGroup 6 0x21e456b81a903561a542fb829514ea1c5c216835110e62a8a509c61b137203fc55084cc90f30e6442a82ab0b5621e24e7c06b077524de00e801b1575247e17586a890370bf4387473389ae136440d46e58e1e1a5e22e859185fa16fa168c6910b51036e39180470042007400d8007000a036c23f8a1305a2164421c85c50e3e1b943668b4d0e1e058608a811102c205fa2c8c7230e6e284c06d847f0b66164438f8411123e1cbc26386a311ea11041d286970e662d14395491f8e3e284c411c411139d164639b8723000a001c50980db08fe123422f867f0832164441189cf0d39208e29d8697942616cc296857b131916463918005000e036c246867f08321cdc3548a130036007c1de8591050314ec140459184f22d1a168c7230e6e00140038a1301b609e42d98b41091a24dc22f867f0b7a1aa420c874316921cac3668b4f0d1e1a5c33489f909a6135439786dd123e0e941dc85910a5e070c1688822923f16f417182790b6614c459f81c3123e1c5a5a7c007000a25ac48784410dc21cbc1d28b3e9683284c23f85b30042007c38f84110b8214445a0872a969b05f448a8b4b91be13225a4c279051a2d1e4e18716968b10445a0c3990a4a10a2399c71f0822012c00f84f30e6625b259fc5b305a216f42984a13894e1cda411ca130e2d1bbe1cc872a81b71cdc39188230e3e036c38b8411094e09e44e1870f008e007400d8007000a2cfc33f8b410dde2d0e08585bb02191bbe37780f702ce11da5a0c17f02be059423b4b3f894e120459ec98b10c1036e3918737094e208c38f82790e06007400d80070022001414682950d9a1c6c192834b117a2a1417986f90dee1bf438788f50caa26e454583010606032c06d810b090205d42644733800e00143958a930a6e15b434e8a530e652cee201847a9673116449b4b3795ce0de20b2c16502fd2cd6253874a966702fc15c46a7888a1a9c28e48e591ca0f12598c3b3076a203219fc33d067e014a597c9f90b612cb6252876696570c6c11a83209653093c0c48202943b226c18f826314392c9e0de850c964b228c3684b238b5a0a9a590c2f110b20b64048836101e520ce41984f6963f136413f8606963b136413f866896370bc416c415b8052056a58cc45908a1056e2ed815a962f059c07843f989da1b720adc3f902b6202a58ac2cb04a60b32589c41b074e1112140c1db05e607d2050c0a105020aa2410c4db10412c46005802c961f1154586c40707752c2e03983c69613104c2334b078122030a4e2c5870756271255cc01500260b1c42f8ab90e192c1643f8608921b0bac4864b0392fa2c0647a8af490f321e42164aff8b92258c2c087fc919f24944678962906720cc2fe4afd8d22168257dc0770b4d0d661ac85890b95222e2ba888a95f30e541df4af7805200942224af5875e2bce28c85ab0881077614b81dc95e315a42d14aef87ca0e82576c47715d72b1c21d4ae98bea17ea573c5ed0d552a7e54f83be95c30e9c5704ae581060372571c48d086d25b61cf851091af16341d6896d11ad2b8620d8440953f22b43354a8585d62a7a06dc8f50c7e0c9413e841108822adc54586070712055c0c785d90bba183431180db05ca2a1256fc3a515bb1044220499d81d211744ce4ac9959211d256dc2990b692b362428acc95b31bfc2f68ad786962b561928a2c95a7131c09e84cc8ac315842d04ad1852e2b3e27785b492730c8c49c4acd8236119a565cac708f52b260b5847a83bb077416c4ac78286024c0614ac58052008c1e2432d8ada171a053c27d065a029a54fc27d153d2b0e01a83c494a30a0c5284ac18ede002400586cc957f055c044812287830eac1e04701810610742214101802a004c3808100957b1ef43cd8ab50fb12aee07481109573190c30d8100956f10740448442956b11745364a8584fa2a1415480a502452ace20b80a508550e3e300838f10152ac62c087b4955f15fc3db4aad874a0efa1c7c5f7071e1762555c4a715152aa620a84170bb12a9e273850c954b066c10c4aa38c921bdc16585cd1543032c4404a9f864a2a3a54ec4110fd92a6e1a287c88d131a244ae4a99852e0a6436f4a97952e077c22b84b70a892a5e0ef83b70a892a5608b8476947b180440585f714f60e6c217438f882a0e3c21449078596095c51e80dc8c6f1dcc3b589070efd13fe1cc84fe840b048c31b820495271cac2b6857f0e652a462bf87f889c310542708606951f02ac5168a8d91560aa2545c41108852a26192817906f12a1e2088606950b09f41968a83815a0aa22a2c009005d0f862a183e10a892a062b385a094ff100c5184a7d8c521bfa53dc489090e176a53cc2ab084f16ac21384fa94ef237430c4a75882a105c2ea4a73890e131a365c4210bb900fe01f86ca94e31e243ae85f894df116c536c0e908a529ae2708a69883e19a2533c483098d299607482da94c7108420f811d1019298646f842894bf195c34d811f060118462c0898c8bbf177c3084a5d8822271a52dc85d0b912966240842a94af22f45168a558bda1bfa529c4db13a929461ab82ca949f136c2c58669149b1bdc2e44a4b88120ee2524c4e50a6e14b2523c4e50a15291605785df0c15290e03a84cc8f071e0c004800b0cfd290613e8668947f17743114a3d8c1e181251dc73f147319a437b4a37890e0e6c2144a358fb6) (q (ReplayFast.packedGroup 6 0xbc01884c70d4623d448788450d39148600285b3005a00c4366867f0dbe1c14290861908ae12842e7800f0df21bf420c88f51372110400285b3005e00b4018802b075e1a74266853102ea05f42db85b902261aa211ac23516811c2611d82768d9b001403185c70d9a1c16002806300ce130c381c4590ec51b3623b88410cc70514099461986a229d2309c23304311486002857b0b0217ac34e441785f20ae2168c2d10cc50a9625a83550ba103fe06a80fe84a7059c079406f895e258a002c00505e601ba0b0c3af02bb106424e8440809704741a4815c8093228c42a40218156104c52c401f91ea2aaa003c419000d006e2c585ca802309bc1bb4007895e110a002c737000a1c3c551801a800b012439184a702fa1334010871f00921c8c2538007000a1c1436682530e562d34244817d015601bc00f804b0e121c0c00886a30d3e1aac342861710da17b407f80cb01a60b6c1a18a2d06fa0fec19782711479012600380050e0a1b3403780210e3e007c129872b0096012435480ab02fa0584351861712fa03fc06582dd03862304309872e82c3001400380490d5205f426784cd009601bc002800700421c7c240867f0b6a11fc02486a902fa1c1436680ab003e126c23b847502c2186433180ff15ae032c34a82db08ae04bc1af8a8882c31afc55182530e56001c00285bf08a20e9429088c70d39008600380050e6e0a943548b390e4605f425380210cfe133420c806f00961a8c34f88f510da110c02380cb06860b6a023c4af0b99007620c849d0885006e023801d0036058200fc007000a007c37182e3000e001438286cd123e0a96023801d0036117c0b04049882e01ba00fc2e3000e001438286cd123e1cdc152868f003e012220bc45d126d007e171806f008e007400d8717003d0126171806f00960b6c06580e915561c8a00fc0490036007c20b471785ae042c0b1817e8e0b012c38242a584a61cac00280070c261a74269887311460b8c02587090e0600441cc885509ee08b42b387050d9a06a415289348e2712242fb461380de006c00f8280882f0a1c0f742cf88ea102c2a9428784ba09da129c06f05e614f4550422584a60892126c18b030a0a9a112c24b06ed057e14384170cd1043632588f5059d01be03787130096007400f82f9057501be38b873706a201bc0af8b5b0dfe17b4086415f8e861c8c39b8b570e2d01be3a187230e6e129c38b835100de1c3c13d82e50e121c0c00e801b0022206c22f871f0822057c324864f0c9621cc45486271372198437c813b1516245c53982070ba2032c06c85db0216202c0ba824c82bf1c5c13d806f0e1e206c39b822506a20b94023801d00360b2c065810b02ea05fc0af8b5b0dfe17b43094b5b8e2e1d0c39188610e6d2d5e3258b438df22182112c22502c601bc387801b003a05b45a142258e8601bc3878047003a006c002817f01ee2d0a086c71700de1c3c13d82e5008e007400d82cb01962d5c0864207865e0894153419183220cbc1034b5983b214ca5abc17502fe058c0af86138e2e0b940258007000a0de444083230c252d5622d84388e8701bc387845d00de1d0c3874b53842a0c82574cae900691d0e3a1881b80de206a5a2c26b06d12c5610d831e957709ec172834f01b20b2a541c3311505245e25983ab088122061728345122d18562bf85ca8c270c6c34a415b893a25aa037cabb0e2e0b94002800702b6003c59c871f0c2a09ec5478331065e1cdc055817d0c26032c06880cd00de2c5444084c8962b1c5c13d82e50e121c0c00886a30d3e1aac342863f0c9621b42f682ab05920fec1be818504e20e3a037c7090e06001c0088005090229ec33f845508a6101c24d84b900de091c40584cd116e0fea30acb450e2d184e002800702b6003c59c871f015605f438b827b05ca03fc3098819168a0b2a0adc71704f6001c002815b0dc6008433f8419093a270c39b415b8e2e03540be827b05ca1c2400880ab082203fc30a861310e622a440c88ad122a0aa41658b15151611142438489065e056a1aec35d01a20b2a1cbc397077d0086010801d10f12d4625085cd08ce0d0c08b831a969f134c43a43d187060f425a4c0d908852d1e1dd8456951310040374a1b8b8e0d6e2ae85a082830d24544413f86b6286a09dc13f06f204f409d895c827f050409f895c968b0d4439b4b41861a086212bc27104ae168a4e2c4b313892cfe24e84c69527095411685f894eb1b841a582950d2921e6246843a8e370d4416440db819605d4085404b80961c4c146871710f20a3c39b871b000e001406d8b390e3e09e43818011154214ec29e869d0e56134c2c083991022274c37c85690bca25f430384fb09be284e53a862b035925b6339866490f3012c17c87128dcb19bc1e3404b81b6012c387845d0e8616e43724743808e007400d81150222039c0bf46e581b6012c37246ef89ae13642ea404b81b62ce438f85b310f2012c2db87430ddd012e43c80db16721c7c0be80ab05d61cdc2d9804b003e0e643958a1312da1b642ae8a930b4121e606d8b390e3e05f405582eb0e6e16cc010804b003e21e4395896d0a1e157454985b70b42284c36c487990f22aee2dd8aa38b6e2a86024801b003e07d40fc825b04ed21e606d8b390e3e001400380ab02fa09e417588e1090e122439b87090e06004450986b50cca) (ReplayFast.packedGroup 6 0x1c43c9463792fe1742038c0710ede160431b4aa589561332494c3550b991dbe427878a8d77134c28d46378c6e0d2c35d87768e0f12842e446bb925201c231bc7070f1618dc3bf84a70d76174231bc7070f16134c03882c1087a18dc2e586f90dfe25f42f6851b03861dbc494c13d0ca11dbe02f805d0eee0d9c56b876f0e730a3458d4707909e01c235bc5690bed031e0fc81f70326070203dc4a111f901c6279813d00fa01ec03c805f008601843238b230ef624a4038876b05fa117408a80c710de14ec3c5859d0b02134c5a0855d0abe1e3c2aa85c7056a0cdc55281ee80e324a42798b230ef61dcc1a8873900e2017c02e870700c205f41748b4f093612ac25684a10f061adc33086a306f20df41138271101629ec26746b781f2191c02e866f07320efc1d284570d6e03c2494c4f316461dec3b9877f094e1044494876b12d62cee47a8b42925313cc591877b0efe1044253877306a201c438380f907322cec340869f0d9e19ac4948429099a0f1c43d80350ad22d6e53d85f29677129c09e886d115a174448784410af61e2c1d2853b0a5924a6253873900e21a0434f86cf0cba19ac09d84cd10360f1c1df8179006a0eac2f889290c0216242d34b238ee62cec3bf8b570ed6117c17e8b2296af129c5a7c35112af05f444b89569677191c02283a1126927ae13d82a884ab09544054961883212bc4874949875e268a063c07b00f2010408a81130122031a494c73900e21c1c19fc271067d246e42c8368896b034c25a844291870e3446148e78536196a43ec1a710a520c61a88830900f14e4403487b86ea16a239bc2bb01221c3a35bc09708ed167e2ae859f0b8e0c8c1bb45e98afa157c43d4505838607ca083c48d020d05de098831e827b1e4c2f4878709ca1e2c273878f0afa011403083db0a0a191c268873900e21c1c43e85c911ae1be437d86fd12fa1a444dc88eb0ebe15842d085a7098e13343bf8563049604f422e85db0ed605dc40545e98bd21dfc35b878b0f2627ac2538b570d772c0c37c46b78bd21dfc39b85048bd3141426884590ef617a43c584eb0f1e157c5ae45e98a0a11643bd85e90ede1adc356886d16b6191c2ae85c7066e1e4c3bb89eb13911ade282892909a201f403c84fb034e1aea2f4c4f30a0a134403e807900860a842f486b709de070435dc5bb12911ade3c786bb12c117a602286470a0a13cc2f4891b0ef61ad433983990d6e1dac22e877f077e0ebc3c5873789d6239a35bc0450c8e141427985e912361dec1cc86b70c8a1ad443f86ad10ae0a84055842d0b5e1cdc2758b3b0d760ab239bc78b0e6e1e3c2af8b5a8e6f1e2c2798505008613bc0e08737038623043c9491b874210ea2f4c6b510fe1ab442b82a109e6141426880430bd213ac277878b0382246c22c877f075e14740e1873692370104150809f0ef603241cc845d123610b2282c647008a14143bd84350742191c282877b086e134402f805d00c2011427284e709d21e2c1dd878f07b6196c2be8093012211ec22a87830efe106424e89d4937705f44dd45058a0a1e1c2688b4f16bb2d044f5879296b713445a085810f252d5e4f585c8969f14143c3864700be0174030855d0abe1e3c2e384eb09de1e4c191878b0cb627ac5a788c70d7e1bec4e487770b92126c25088350f052d3e1d283af0efe114422a849b01da038c3b9876b06a20ba40be86670ba1257e098847a8a0b14f42df879305c613a4272864700fa01e402f805d00c20bcc17c82fd0ee6078c560876b06a209ec0f98a8f0a0a257a5a0c3990b422c9427b4b3b808613942758647064601142bc85c69673076c1b44b33883228e40234099813216d2591c07b00f2017407b489990da2262588c3b90a592bce1c6850a81ef0454089809101ed2a8e23a8782954302fc21b4a9783aa07ca544c337051e0c6253ac55f0a81296610b855893830aec15b814d1381294e14782b7066b0ccc19a8052947b0a4427482bb056e1434287814d07de2706121805292b714ec437493790ae22b457949118abe2442096c4b9025a11da49ac45908691b2e20f86ca923f0a3c599488b83b214ba422c7730016002437044f589ea2c8a420c0b9018204d2413cb3b08ed19ee056881511be2572312c3d30cf61892412c27b169d0b2613d82e50591206e2438670902b05ec24484c88ec7053406147438afa1eda39bc07d00f216f60f985bd03dd0cfe13985f8800b001419f472f800a2c42395c0051115151600285448e47001454b4603800a180a032c00500c91bc600286f080c70014031402d800a00b2033c00500cd00be002802e8e3f00143b14031800a00c22f5c0050bd51c5e00289c08e1f00144ad4705800a209a029c00500a519fe00288148a430014412415182a2051c18e44bd800a00bc01885b30cfe14c434e8521097a1a642e7845f001e1aa436f83af02fa129c46388a1099919fe2db85208c330fbc1d045218a42186421a83ef074212f600286190a4216cc017803100ce15b42ba86dd07b6173c0078705086a12f428384750a6219fc34e8419093a15f45294705800a14842bb802f00ca00ac2dd85b704ee07da25ec00500ce14842b6857507b6196c44586190ec610dc0a1847b09791c0e25785c88d9b0fa41ed46198b8214862e78521001d173e00287028a430014290848d0cfe127420c847f0b66)))) (q (q (ReplayFast.packedGroup 6 0x13a42aa8a3117262efc0a285c697932f1c034800d0742013c0998b92978f13bc5e14bc58b9a172c2c08ba6978709ac1318554977f2efc5e0c17102d211e25dfc00d026611ea5ddc06b17752ef60a18132975f01ac5d78bbb80da0d9a5dcc7b50f5e1ee44978bb8928b1fb44a287fe97731ed43d788eb0f6d2ede3e987b515aa1e8a5dac7e109b61f7a5d9c7cd08221f2a5d8c7f90fce1fdc1d785ea975f209c5d6c30b0b8d1bae17c86ea97570be415b4ba9894e1f9a5d3c4a70fd12e9649788ea91ab23543fc84db0fed2e8e27685b497430cec02948e7866a239a5cfc26706d12e762af84d5106518261d78411077e19cc3044b9b853a0c825ccc4e5172f11545cacb0d08a52df60058b7c8acb0e6445188730aca1e1e42a8ab3085e1e1c2144b93904e28c423d4b9192d210a420987e490eb06c443a46e18dc216d25c5c5b305752d5607584569187139429c884583662132370c293052200c225fc69111ba168446183be825b0edc422812d171612fc370445b88b62d5405f843707da1c5c0028b8f83720afa574c17b02fa2ba25aac0bf16a92e3627289d6971713b43704b89852e018a5c3c48112252e1621c86e901852e0e54287a296ff12043474b7b96f62dfa403c4e5100d18ae076862a97032d2c2154b7f82e2102c1358b7d80121b7a5bdc40b02e209ac0054b7981da115a5bbc62d0bf52dd614682ed13c92dce004800b001d2dc60a780c496db07dc0fa823904ed18ae276802c87fb0ff41dc4223830a093c111862a832f06740cb81f296d70a4c14886de96cf11dc23a812907aa014a315c1cf0c5606ba153c37711560a9a50fc339143d2d96176828d00812986240839914c22cfa2f3c58b0bce1d7a598c52f149614c2590c31f02d204d258bc5c715e30cec19c805295830f2c2fc4aa386a21efa4e0c13500a605a419c820d0631010602089c094a701045294a3d808228f2002c04100091cae020872a8e47010439146038082180a005c0410015002602080088e2f010438b470580821c1201bc041006d210e020884280a70104029467f808219fa290c0410a412a7e02080610012002c018853289170104247848b00a52a5e11f81c095170bac0504a7587de0fc421d499b86a20b2a41dc99b10760b2a19ac0410669090e1218241057d29c6020867f0aa91dde02082dd0a621ddc2974a59828e1e4a510c09101e1270e0b88a20888b2a7c22249bf8b0218de31b88c093330d442e84955894e270a4a0c5590aa6099410c493d84e62bc249bc5530aae13bc1318218925f1afc37d8581102d046625389c6814710041ec408f8bb617640518119011d0b8607682e0834b06cc0d2479382ce1e4a47cc17111f12446256880a91f305a423b48e782520c7a458c41111f118ae317862a850b136c2a042578bee17ec300862d050a095a43ac1d503e921963ad87aa909f1dbc33648318f560a0c3d4482587ce0f6a40ec2e512791e4e04b81328f1f0e641df472f80820024397478b89a613da3a1c7430f691e1e20a81a910391a3e0be8b4b122519160eb82d8869f02ac175894083230b9413d841109a620942d885fd0cd21e0c1da83b30c8a1afc3478345069a0d3c545860500b6035c41e85dd0c721aec0d4857d03220a9a3c1c41110ea16c41da83b313f226fa3bfc411075e0e6454f890e8ef709740fb477782da210a3b9c26900c3010403046e785d220c2358c2e70d61165e14c86e68b2b165403685968ed700a4598465b852a2c82323c72d14e1184e26a8a748bd7136c4aa454589aa2442282c4ef14b1140e20083ba846b140c30c41a1834208d21fcc1950c250aae04b8b1684a713ac1fc413d8082002c004869c820f025c12940798082002400585ea80e3010445840618016151202ec09f05710116172899880870dd4266404180e21e1c022805d027a010c02081070b8e018429b850d0b6a24bc0cb8341053a196a030c7930f16160403082ab0776017402281070b8e0e3403e877f08b201e447f407d894e0ebc1df89370cd501e609e8043008211542da892f0122239c1a0405f853616d2022c2ab008a0e7a02ec04505560e7c3c980710f0e0aac2838509027a01f403c805f00ba01842da892f04f2219456087730c8e0b94282898285a722dc33842ab827a01c43c38b670a162d943c7855d16d60aac3c582d309b615f402f805d00c21e4c2d086d10d9e1b1c436854112c60f2424d84a115450aae5b5877f05a624d43bd813d00e21e1c5b3850b16ca143c0d3805f00ba01845b88ac1109e2a5c5b687730cb61e4c2cd852f03ca16fc3c7857f04f6017c02e8061008a1174224876b01560b9c155863b10da258c40884a10eee26dc3c14b7180e221dc3c34b6f88ba0bec2df4b6b96ce10f45b5878b027a01c43c3850b16ca01841dc8b6d80e21e1c02f80610b3629225b5cb6700e21e1c09e850b0aba2d943c78b698afa1ae44754b6780e214f43c34b6580e215b43c342ef851a03a417782dc96c702ac17382a896c314f42c84b5f86a203ec47e4b5d817e0bdc15d4a9780e21e1c29c807d00f206cc54b49ad91fe0244428459188be1642323c6470936129c3bf88ff08b216fc4d6885096870d441644b2d866e171a4f3c9e700691dbe43988a30edd2c8e0e982d8929b0d144a64a0f806a02945074a17876a2cb23b7ca1708510b3613d82cc80e3) (q (ReplayFast.packedGroup 6 0x322e253899897d70f5457843c393920f0c3dd4bcf8cfe171a2cec573046209d45388559080a16722a6c1290a9a239a387c1b917d50bb62e38bcf017619fa121c5b505da25cc27881990e1d052e121848a829305240a582b8985330a43cc4c898f0e13ea320c4fb0c820112643c2630635321613e85fe990710443de4a79914622a453c8668926725cc61d478784fa06a43c389330cd1320619c821117ea16cc18f4b23852e2c8a63fc0730efa0ebc1e24c7d875e1d9a63dc1d700c11e1e1cc88a310e61e1a63cc42f085202b44984333866606e414782b68a0b0f5428248e7851e239c0294c77985e172a301c4ef0536180a63ac48b16cd31c603a807706f92e866388a1f174131ce00285c698e30c6c18c81290422014a28ec029004e1472637c3d507e526461c6899101ed0fde53d817b099d0f461fb83d098db02e421d4c6b98d606fc382832c98d708fc2b684e7036e00141ea894098d31c142e34c6793921eaa632c28312ee20740ab8089101d1b2636486fa98c702ec15f4c5989ba1462211c00308452b0e2fa8ac295d731642458aea98c3273434e4c5f8c422afa283c50701ed31762e685c90b0230ba62dcbfd0b953166245847697cb2f9441a4177853a05da62bcb2d037e1c1262ac2690b39314e281845698a32cac245489b91360c7c131821a989f13a40164c4d8bca1a8a625c4a51079174e1a58a9a81ef03dc1f6853d07410c3e2e9828f04660c3a623c4d311d130ce14d820d06412ffe22f8aa097ef102c2cd4bcb85da0ae24fecbff0b9117a62af84d50afe2d02280c7b70fc20d3c3d2430f866a0c62136c96302c9082e208890e82cb23f43e340f781ee14f460040f78b8e2f2c61989fd04160e3424d8a7f12be11ec5648129061e0c442db85b90b6a14040b284d10de22e8c0cf859505b203dc25b800b04da09bc62385e90ffe1fec2af857d17ed311e40085e997fa272c2e440f787460e34571876301ee00cc62285e9188d31263f387fb125e2ec2623c7ff185e225c33583c68bd324943f687fb075e17a2492cbfd0b921be42f2897d124a2ec2622c7fd10021fac5fe8c43925e23a261fc1a30b692f2e61f85c71866082c621833b0672014c2db83e51795310e2828473042d27b62d9847313d9085e14d821683a307441364c4186a21f1a61fcc3316ce30f619c85c698770a742da49a592c615fc4d24c39853601e6032806700c601e2617c3510f89085e10b832093fb30cc105828f185e30e41f6843309160cd44fe85d298732cb46194c3784ee07ba61ac50500ce154c60c859c8e1701b43854bdd82d610da10cc2190aad2ef65ee87e2934305ac5c98a3100d62ef2167cc19059e2682280c5010b6930ce617853d15de0e841f6816b0b6e10da618c3450f8930be29e83a2857b0af415b82fb018930b623d8ac913c530ae2468902985316044e44bff8b9a2ffc2c58c028eaf1d5c4b187d495372a6c3eb416782de059c23c4a9d953a1f8a167c3d7059d309e3f4896b0f4508a62d382290b41309642f871093a327443df4c23921e1f124e8c9d10f892dde3ef890f0fb106b65bb81ac98430d143de4c1f850619a260ec1cb01ae1daa60dc091005930662a982650ab1305e3e888110f8530563e9873f0f89304e034859c97130a645c44c1183720ada607c3510f75303622a80910e3d083e277820f0ab124ae22a85b501da13bc016416b88ea05ac23d4831925620c2605c7eb17fe22f2604c3570f7905ae0b58bbc980f12dc25c84550b2e1cbc0ee871e980b0d2c3e84c0386961f4a600caef07420fb423a4bff86961f525fdcbfb17fb16042bf87fc97f7272c2e5420b8a7a082a5fcc26304ba091258ac35f052a2c525fbc4f711461b442d14bf5842215625f9c65106d10c4e1b4817106252fc62da8bef853a2fb614d871e96f716cc2778b7a8ba70a3c2e94bc3978608442aa855907ae1672236c46d0aa6102c2ce4beb856e0afc14980c497d31f8c3dc868f0f4d2f9e4c585cc978f1f843f1801b0fbd2ebe1768bd6975b27340994b7b813a018a2e7c06b06cd082e10583ed07410d8e14b829900cd0c4e0358169146211f2105cbaf06c6082c2e78501178623e45bd8be500ce14dc2ce8555062616d25bdc477062a22d249bc32d06720cec184805307ca15622e9c3350579173e1d1820b179a2eb41b18baf11f22f9424d834315de24dc23d857b08162dec18b855909a213ac09e85d30df225f447485cf16e52eb6105836304d62bbc49bc557062e11ea105c20b11f20d8c2808bc306cd082e10588f906cd082e1b18aef04d6082c49b4363975a0d8c2808bc7172525fe4bf801a97cb0024201895e97c720d45ed847497c3115c228845d055501e62cd8078955f2abc3dc4bdf87ca0e7a5e0c5810fa52d1e3978b4686c72f045d6850106c60d9c0368a310b8e11ec0a28adb02652f7640087ed0ffe0ebc20884db0afa264a39bc28d0e6e0b72080c1010e192f060358a31178125de13e897697b306e45d54bad975a2f625edc06714612f6647c85c7172605143c983a112e20d9c1b1826710b12f5e14682ba97ab11e45de843697a712dc5e8c0090e3d2f3e17b82b8979b2bbc23a4bcb88f604c4378c71f0de12f1e18a85b4977f05143c94bbd81262ef25d7cbaf11f2002c5e38bbf175b2eb45c94bc985362e8a5dfcbaf11f2002c131826b1792) (ReplayFast.packedGroup 6 0x15943d24b4d98ce1f2c3e687d7169a1eaa633cccf068e2ff467287af0f2a319c25389ba99cb2354543c27d0a030d2c1cfc9c9150e1aca1a3c7ed0e6a1d943c887a7068e1ee20c8c705043e170424880fd0a0206440dd839f0a25064617e863d19ca0b0c38c87750fa61f2c3a487d10f9a1eac3dd84a703210b0e5fe88d51062272437c86070586338a672c8d510621fec3f687e30ffe1f5c39a87650f2220043dc8a9b0f9232cc2af82e50f0612a404745018b821c1407e8501147b06ec48185128a0311fc46a8a3d0a023112161c4110fd20b0c3f346098ff61fb43ff8a9d0c11338e3ef87e30b1621f43ee4501957a2ff42808ce18f96337e3ea8cdd8abe2d02280cbfd0ba6272437c86f70dfe185c4be86c70bda2edc46383a517c2115c23e80cb0792184c2804a3d9062255466785d30d66104433485ff0dee1a045e2842b0f4e02ac3dc49558f9a2ecc3eb879912aa1eea359c6b30f5d187e30f81229407280c3ec466782fa199a0dbc1b714792bd62c08af499b333643d24cdb8faa33662538a4e94670b94174879486931a241bb80a514650d1e192827d02fa02ac1758a85121a1a241a483470c8622a44dc865f12f20dfc405827314f528ce09182711465335e05882b89283142c2868bdf037606cc4a04cd588c221ba669c1bd1099156660c83f90ab1334607e84610bdd333e3ec87e30f5a33363cd834b19972b5c52a88bc99930d143cb4cc588ee209423e493f85060ba449f4cc193b61e8264cc4110c112a1e54386f899131d6c52086f696f3080450948398af6205a0a1c09302860312133c2f104cd173e41c82b884cf0a3415c814f018a2de407685970776216413385ce989302ac4f04c0995362e0e3d38a850f712d363cc84a7169903f607e848d0b6e10dc23b8435028603dc33f89a08d671f343ec8a850f3918261d786b289eb1ecc2af87b681fb14f460480fc86af1f7c5c187b484af1f2c3d68c210f36272419280fa81fb182407e883111961f4c396875d0f121f7c3ff87f70f8a1ed43f483570822218c4e286f90df61bfc2f286850c7e192c30386910bda0c941728a370276081c55d84f504ad232e16187d10ff61f743f387c306ae232a161c2c300fa1f5c3f68a9d0fc61f243bf83af0f1e1acc33a84c50bda2202304cc090c1131163e887b30ff61f743d0834b15092d963ef87b50f46300c5424abd8f721f8c3d3839913a302ac0be88e0925f1f2c3d68abd15b22722304c609198a1fda304c2f301fa18243e987df0ffe1ed43f48ba708220e64601875b150a1be437e87a301b71a1433788f5137210b406d83c68c13134c03e87d70f721fb43f1827d0732182203ec4d30b0221f44e8892f0ad2159c1cc807d0f9a1c843be875113921be437b85e51911274658d87ae925f21f42698b4090fb1f644978c988e1f2c1421440fd81fa0be4387859f0fa61f7c3ff87f70f8a1fa45d383570732104445e86f90dfa1a1433788f5137210b41e38c2701b72aac266809f0066036a07ec2f110fa1f4c3ef87ff0fee0d2c60487e9174e2f141cc84110df21bf4342866f11ea26e421683c71556133404f8033019603f40ba810b0f45167e15082c30ff62ea43ee8a5d0fcd0b0e26989d10fda2a743f187c915360e641d7878f0d661114336866b0cea11fc45188570bda13dc4a285190586167a4e8c58113a233043e649d18b02134c4e486f90bca25f428e8c990a36219c33785e5073221544e884f7045a06141418a130c0d1c3e17c8cbd10661244249870508ba0014387487d981221f465988d5189231142af8cc716ca272437c85e512fa151464c4cc796821f8a43ecc09074621f4662c7fb180a1f743f388cb882223ea43ecca105f2232c43e8b658f9a1f2c58dc4a70efd232e269828d153a1f8c4658205840a001243ec4d319420a342c089c90df217944be851b0386216458d816d06ce01b403f8cc30aba15c443e8b64998731bc6394cc1925e311a399c0a50e6531961a28c64997f0ebc49788c69603205c4978b010df132f623b84750a062f8265dc4750b6a140c277845716f200b265cc26703c532de2c087fa982701ac609483b85d220ea646c2910dda16d40cf8c8c996b305c3fd4cb397fa15f44004cb193a61ef2472c8e50a3132be62287eb195b16ac08c4af592fa23d43ec84a715e930262db883291970e6415c82b7013e069c4654193832600ba419c83308a50126024866c94b330243e5483388a2140c52c458b8fc2162c3f1408f8506134c20885fd0b6220cc35f839b0726146428d84df076a072c41e808f1015296623a8a5908f932a62f685b08d8b1b1436749e3880a0f6a1b1c9e306c632a2655c17d0f492ebe0de8bae9953013c1ed4ca7907e00b2652c3650b8d09261968477047e0514029420587aa11d20aac37706f209240aa820499471ecc26987b499431c142e281b9128d27c604b89f108fa0f9c23b475389b61d4a64fc3b31079203e0b1816d0225107620e84a9101d31462378c50993b1fdc3ee820b0fcd326e3e987cd1766243a64cc7df188e1f624fdc13113f605da64bc2f7022a07ac15f45a381c600b2125c6bf0d22161435d824b0b45199e333801a992b16bc5414c93886e10d45638b92992308440bb4c8f8abe2bfc2f389a50df2070c13785e510fa07ba0cdc2610336078a526ca411499323611f823b03dd))) (q (q (ReplayFast.packedGroup 6 0x4cc0c88349045e167c650828d040a0bb2117c041011e03f40998191049608ba1a4c7cb0f9a2c6c3e84191832203e45a682890e5a1d743ef87b518062e9c3fb8411178a0e6437c86850cde23d458f842d078e2b845074289969a01f43ee8ba914b906462308c450bde0642117c5d3045e2f143ef87e9174e1f1437c841111ea309a125c04105e20a34650847708ea050c1ea8005057108be2c089c90ba61be437d86ff0c9625f434885ed073e08bc390877d0ea21efc3f384790506137c54084d3064e0ca44988606845f16044e486ff0bda1bf44dc86f90df6293447a841115ee25f43258581094e2aac40d84891486110416383b5076628f40be893f096a033c3e184d30c0e0a243b585dd04e2092c2fd822f06f5088e1928044832320c44aa85d3199e2f1435986f90dfe104430385ed09a62eda047c04101fa1fb43f187ff0e6a1d943c8808f02761fec26986090912121c1d7877f07321e3c25284a90cda19ac451885710aa13dc4a28a93188d04ee273856d18d61432047c04101fa023c099c4e70ada2502047c5650fda1ffc1d782fd153a1f8c3fd88cb09a60e643c784450cd6032c42b8a9906d9010607e81330d2e04cc07c808f01fa04ec17a81bf17fa088c02088d503220b0e3fb828b8fbe099e66e87fc83232ff446a8ce303221fac66e87e6832306446714223826603e40df8bfd011e2ee413382230fa5099e0998bb901f206fc5fe808f04461f345d287d484472a540ffc34b139229f44bb41bf8fda1ffc3b28791100215f426d83af11d62ef4472897d094a12a436985a704e2279a09dc133011e03f409d81bf17fa088c3e9872d0eba1e243ef87e918062e9c3fe87c51392104414186f90dee1bf447a865513722aac220881b102a036406b8477022e0c0c183832703fe08042fd864707621772111c22301fa04cc09d82fb011e01060de847517be143c28985b30aea0102111c59f027506fe17d87ed0ffe20042be84db037e088c36981bd075e169c50a88e4844725f447541bf8b3e1ffa09dc463106204ec27c846302762ff416185d3139213cc37c86f70c7e192c32a81bf0f6a1f1419282c9008a088c39d41bf88c604ec5fe89c90dee19542e9808f037e1ebc54a8976837f118c09d8bfd13921be457a81918822046209dc8310fda1f8c3ff87d70e6a1d943c88801153a2a6c3e487b909b60b941928783190a16c425284a90d021974314813b11020c0c26283488267023c099819108ee11d465e8c53012e03bc62783630b69064666881910a021f5a0c8c133011e174c0c88bc50dfe17b413386b308f20c8c0de82f9037d099e2e98191178a1be447a864b073e10441338283127e33643d14267894e308a0dfc2bf028611da0c8c7ed0ffe1e9c4008a9d0f92136c0df4133811e04cc0c88477028632f4178828d17ae06c62da81b109e10646099808f03220bc414684770b6a050c27881990575064609988d5011e03f41338bfd0a0227240c886f900a2192c639839f048208f414587c30f4224fc3f3428b93921be44be86fb05161fa446082f914010a2e47a8411051514063e68bb30f321eec3ea84a713fe25420c8c8d504ce2ff42e989c90df21bec37f864b11ea17b40c88323073e11e4208850105170a2c5d38c270f8914063e187a117521a32145c69115f60a2a23cc7bf0f3a0ba44ac428b92fa231c01485e510ce23d420883b50766181c141828905161e5c3e385d9096a157c125880a873f1f643cd893f0f790646099808f0b8e0d940c88c2d08f2050c20b42678fda1f5c3d38a9d0f9206fe1418b2f127d04ce04781bf08ee11d45048267009a1e4c09989cf08ad06fe46a808f0aca2ff40df82f308ee11d45048267009a1e4c099816905b609e41cf84f98fa61f345d98cda873f15942808cce84cf06442e38145068106fe2b2883112aa333c2e9839e83230fa42bc408f81fa11fc38285c50b82064404782fb194218f413381bf10d61432133c2fb0c12099c3e987cd17661f542538a4f037209e415b42678c122ff446a89c90df2338c2cf87e90f8a10441418606811f06442e085c50e0a03f404781bf0a1a16cc5d5408f83221714382847f11aa023c133838317fa13e43e58cdf0fa113e61c18bfd12e6272437e89b90dee1b1c37c88d50542087c4ed84f896f3230446381c3074a11442dd8037037207d227cc5e50f2e1c3439e87a50f420a0c2af88490c0e2de427c497397fa1f843ee88a58abe32c21c1c8d50ff61ffc4008cb30abe331a047c5c50e0a124c23f808f12e60e0c4aa827917b10e0e5fe8383114925ce178828d0b6a0ae44b980c48707174c4e486f90dee192c4be86c7149a1fa4390877d0ea21fac3df879d0fce1aec463855f0c260a0c17481c90596034406681cb0ede0fd41c1880c949b0b4c4e44a3d8f461e5c3d08c9f0d7522963ec879b0fc2129c4dd8950811f2354382821f0ff61fb43f187ff0fae1cd43b287910f4e200454e8cb30abe023c65087c8811f023c25488a4832306442e0870501fa28f22b2c7e3068e1f5a0c8c19108fe23542b28ab5177218245fe8ce3169a104452687d300fa1f425a6c7e900fa1f9a526c27d149a1c3c1cc8ba88c1318243f14565988a23540c882c10e0a087c23f8b4d087a2af45fe8ce117fa2354497856509ea2d022b2c27d064a272437c86f70c7e24343b4870d0e7a) (ReplayFast.packedGroup 6 0x1a9c12a87210efa1d443f487ed09a616045a0855d0ace15a43bf83f78d461b4c2d382710d5e12b4255880b07ee0cfa3bfc39909a61794342863f0cde21543c783c703520ea463c847f091229ec2e385f70be60c8c2ea8a8b00691dae50f8ba10e0a0a961ea850512be003a12ac6a704aa0a922f8c17909990a963ff84a7088a1d7439682a50d461b4c37c881b099a05e42f885890b0e191c33dc2730ad216a22f8c5d106e2169a152c39908221794342866f11ea224421683c715c2029401a85f10dde17540d4885484ab1a9c58d84d308220a9439a87910efe1dac25284a90cda19ac451887310ae19ec4a28255188d1dae1d7878e8e770a54462473983ae2f92353c7df0fba1f8c2c0887c854b00a401280270d4d023e269841113260ed435186d30df2206c04782a50c0224f42fb468985ca192c47a8abb05920b2c60e84408c5b17342e483430af6180a2d6c53d164d167e29e886e882b0a0c51d4389837a06dc13ac1f903ea096c0f1418f8e0a17140dc82b703f207d4148827503c503fe0be82e9127e24b407f407d8082126c03e8463031e16ac20a875d0fbe1cb43c487e90fa61ed438587ff12de1d6c37c86f70dfa23d432a89b91556110440d881501960e2444787c501ae136431687f689b3136437785dd0bee188c1938abf13bd10560c784db09a616ac020849b00fa1c2c4b784150b3e14f409d8bb50fd620044fe86f911ea2aac065888f0c59167e3f387fb180a23ea20acca30e461eda0c7c041093601f40c787df0fd21f4c3da84110e161ffc4b7875b0df21bdc47a8aab0196223c60f87c4831f010424d807d031e1f343d587cb082a1c2c3eb896f0b02223c0658a5b15551056020849b0f761f5c2c083510ba21be447a8c9a831f010424d807d031e1c2c4b784150b3e1ebc3f687390eb616040e186f912fa146a2cfc0410e1625bc2cf8739111e070c06584110936110c34988f50d7e1be43ad89448b3f10443dc834b11f5007e00f86f8882b01f420a87af0c5a167a20ac07d0082063c20a85ad0c5b0be4020870b0a7a06f40db81e303e21c2413b82b7047a16cc59345ad80fa01040c7859f082b104424d87b9106228e443243f98f421f0c181c96b12ea24fa144caf30ff5063e344804082331fec2b6880080fb010424d846300fa16ac2d681190eba1f7c39687e90fa60c943ff8c030eb6111437c86f711ea1954555844106060c041c48ab7157e063c51f41198e16136c26984d10e4e04643f387eb0a7a15b40c883f90aa9046615085ab09b6134c144853d02660464400428985121fea03ec04100fa1fa43ef84110fa6126c64487fe868f0024316407d8082126c03e87cd1766271c3eb407d80821a2413e849b05420d1c3be87ed0e421d442c08b4d0eb6322403e8325069614f437c86fb0dfa1054099863f12fa1a444dc8caf17f6146c2b08229102a13341ba824d035d0d1e1a380f9082232240df877f0ff61c8e29e8132868f0a841a38581150d1bae2be8cdc8d2b081c009468d85d61e5a344c49b0fc61d6c57a86f88c5b002c371442b85ca011415481a9148906be2fb85fb0baa18b405281af055902b60568489085519ee51b86290bb629ec056842a8c5315a40d588528c13301c22845ef8ada24da09bc00d026d12d614e84b48ba712e45e9401380ea004a2d8c5731901116e17b845a85c30a64170458f8b5e250a2a6c54d00a515962088a608a030bac5474137938204da259c4b3113113e600b8a12896b16cc61c4479851e226a009c01315d11116244867a88670a3c50e430f80a20c3a1e8c43313410e7e2408b3e86db09ec40e436385fe2cd20f0c1e10e450d5e28a8cb286930a4437541a589d20692176c2ff0ba5092e2468434845f0f7c1e840db8bb617dc40580db0ba9071e03a807706fd06462b68aa681fb02b4244868881b716140e3851a811f0d4c2c785d080bb129c4fa404181fa010404780db02761bd4419845d0b7608bc65e847f0b8a06443e587990fa21a540be8399052601720c8c04101fa036c09d808f0dea20cc1178cbd0e0a171423f819108ba092c65e847f106616ec22e82ed0fee31843d183990b6605f402ec05d11c10bb62c089c90dfa26e4660858113921be44be80fd16f1092e3ef879b0b0205f426788b7139108be1468ca11975064602080db01fa023c09d88330b76117437a87e30ff60e643d3817d032211d423b86df012e314a0c8c47f0b8a238404f8b6b0571036e07e8041011e20cc099845d188a036c0c887d30f961e643d5858109a605f40558399168223842ae847f08ea11dc2e38bbf18a5064606d808f106611745b281910582010407e808f1066117406d8133188a10f42c0892f040b0d2c2c084d3168215a42e58871040a1bec37e87410eda1e5434889b902fa169c26784cd154a09c410fca7b122108162c084d31682159c2b483990b9621c437c86f70bca19bc42a8b0b158a1e1a0c8c04101fa023c419845d01b604cc622843d197a174c23f8705043e0d5c418858109a6272437c86fb0bca1a144be86070d22219c460851d15f606441cc885509ee06142b38c791425064612b892e81b703f4020808f026620cc22e8c450fc61f5c55e8b8308fe2a6c54c8cba811f010407e808f0266064410287d30fbe1fa46018ba70fee08bc2088bc507320bec37c80db0df90816020808f01fa)) (q (ReplayFast.packedGroup 6 0x6ec289436182620bcc0768597013a0d7c1b080c909262f921c0c6dd0dbe1a74033806500c61aa45a3817d093609321bfc4e90e3e038c5cc4373801e01fc16784e90e3e04c41b584b70972002424d85b3011e14f449182e305e60bf4104895f0d9a0dca104c7050b8a08240bb43738262257c2e38a3106460cec28980c9034e027406583730f721f243d3804511660d3a1b9c2470df2185c1b9837f04f61ed43db879506a2199a1bfc7a9069e1e5a1b9c38106e5091e123837f185d0e06325899a86ff091c4fa8c4086e71ea43e387c50f2e27d4444898486d7114422989f1080211f2167c00f0b6a2fc422e82ce86a7124c382872b062706ec28642cf806e14f414e829b005e01942dd8b6c80ff01fc37a81c484ab1144281847481bf097c0fb407f801e095400780df062613bc01b83a3059e16ec38f8131111a01fc1dd836b08aa11440bb816f042a1cba167c4ef0b660b3c1a98131111a01fc1b5817713f60c6c12c823109722e7c0f7436b8b8a2bc42e18c6e86a71c7c0178065065b16dc5b64313859e16d414d8bef0b6e16ec01b827504b20704026857317ea167453883d718aa07da167c2950ca20bcc27782a50b2e04c40768361111a0af603882dc854b00b401782dc85470e645a085670ad20fdc2f286850cde21541e381a9006a2d6c63c425588ba2fbc2da84ef0e3e038c0988455111a0eea117c45d156a03a425b81838776115206fc0df09ce15b457881830b8d059e0b38bf484272c144894203868618da0afc82b12b901f60de8baa801f057c03e8213001d057e117815f09e2080a123cbfd0ba108be03e800f040613bc0e2c28f066e07146488a1f005e0194031802d1235084e19b8348840701f44d8800e838b1c1459685710a99057e007808f00f9037e273856f07aa3064167846d08fa04c461a408f851e0cdc04780df02be170424884930e0a315c15e8a53026205dc2dc889504120c4c289415f866e2cb439585750aee04a447388950866084c41b836881bf023c19b828f05e214f40db82b718ae1cac0948432811f139c2b68c5700bb144407b850c801f01743f6808f0fb21ebc3f487510efa1c8403e82ff0a3e003c1a8827b05ca037c3f584db00361be437b86ff0c7e192c27086c702be17b454182c9040e072c0e485dd0c6a17ec10183e081bf139c2b680df0b8a060e382821117ea2f0c0b3c4710639037e2b6832d054a2bc2007c05d011e01f43f4851f0fda1ebc3df800f02ce1fac06f827106a6272c00d40df8fb21efc0c184ab095a0a543a8877d0c0a183c0e286850c2e25f455980df069e1e7417a875f0386095416e41c58df2006c1a183b28307262c4fa4167852a139c2b681670ed62f0c382400f8f7e1fb43f487d90ea21df4390807d08fe121c24481670fd6071412384ad0956131419f800f10160d4c00d86fb0dfe1a442f685a512720dea007c47f093620d4262868509b61d443be872108c619dc53d832f0ac6169400786d10db6060c36385ed15521d4c1bf8607045e0a8c21642478e421df43a887d90912121c4fa824706d61bec348878286d705e4126c6d713e9091e26d88d6838b122424386d30df227d400d84ad09560d4c405833f0d8629ea0b3c4e70ada0cb456d8beb18690176047816700ba1ed403e87ff038a15ec5fe84e70ada154c2aa83d504220ed20e2c7ff048e129c22287890eba1cb42088c8b06a209ec17286f90df61bf437f86850c7e192c47a8691137217b455d82c90596110440d820701ae17ec12681c504e217741b5838112d109363c4872d0bf611043ae8647076225e426385dd06d60dcc1264247894e11143c4875d0e5a10443e28295116a1ff44a886f90df61bf437f88f50d2226e42f68aab0882206c06583ab0be20cfc39c824706a6131c14a847f06d60b8c3c982dd05b60d845f2802e86d711fc1bb832306d6171a3c9c2e311e11ce622287890eba1cb4323833f0d87158c2d2405d811e147c02e46a795ce133a313c8dd1586181228fc57b09e615f42c083570232139c2a98bdf10510ed65788c6887670a5417982db04aa0bcc3c381d7052a0b6c5918651020e22d46278b9b037f2cac10d405d8e721be402e81be869b0d34138837c837f205c3dc405d811e059c39c86f90da61a8c03e81bf102e14f402e851f0d02215c47483b30769147e0be8979082202b448a84870d4e12fa0dfc8170a7a06fc28f87c90d02215c1d9451f882202b440b83af0a7a06fc3e483b30d821b0c339862713f22be41058abb094a12fe3c887650e6a1e0a1d9c7910e6a0ebc1d988e90a3e12fc1058c4b134512fe26884bf0d2506fe07c807d052a22d40df4787852a0b623c1c33f0b4d01763d384a700ba17443d2835109ce19443cb43b38766316239cc1670d0a224c4be88f50cde01f41d7820b11d2252463f851f094a129c26e80cb038620f439d87c8876b134432887c884ab19440708c4e82cf1f7c0b386f904aa0ed2353c4a909990ed640b87e284ab16043f141678fbe2bd43f1408f80fa059c3b687410e221ed43d787ad0f66328c3dc84111562129c4c982550d462054047425587660ed4388876d11ea25f455588c10196070c41e873b0f51059e03e82550ff61fdc5d48cb70fce1a9c37c8951133217443fc87c306860a541798a1f17422c8c16d82d90e0a0f5434c81670e711a9e47a8c9c84ab) (ReplayFast.packedGroup 6 0x1d5c37f85ed035e1e6c3de87ad0f9605f444041af8eae1bfc2f686fd13721bec34886f917fa07b40d7828b061506be31f88310f321e5438687690e7a1e943cb8cc913060c941038a830ac2072427081ae836301fc391803f00820ffc047800f0972126c021886f03621f5c54d87ff0fc61cd43b287910f921e9c3fd817d05d20a0c1cc84d3099a1a8c35585e50c9619bc2f684f705961e3c1bc837d0ace03441d68329067d06c60d8879b0f7a1f2c0be86d70e7d06c60d88c1503ae1e8a0d8c2a103061604102817d02ee1d6c1a588c90dfa0e944dc845509920aac207847f08f616d42a481b0840b305c0ebc17d0dad060e2c0879918521cf43cb87a11992060a021c04303471f5c54d8b830fc5010e02187df0f7a160412b4043988a07b41028176807f01fc02083ff011e126c007845d05fa18f4491803f0706091c0d18bfd0df20b0c4be8255074a115406580430fba1f8445287ca80872ff412386f90dfa26e437d86910c9605dc52880430b4d02361b087ac807f03e421e84630a7e023437a803f0fc61fec0eb86a30cde1e3c1d2845501c61b7a0ebc4c7099a11fc0ba81b10cfe170c05d8c96836303dc6614183873218dc4e984d30df207242b484150bca13e427d403f807e1f7c3fb8c150df21bec37e83990cde1a444dc84cd078e29cc33d8012807f00fc52c87dd11920e9422a80e30dc500fe29f858102ee1d6c1a586fb0dfa1a444dc803f11920e942d18454807f2bec39487c314e620544e98229007e15aa0bbc5810fa21eec1cc84d313321abc5a086fd0cde159c2b489b903620f1a046c08d0fae2a6c3ff87e30e6a1d943c887c90f721fec17281770b06060c325866f0592145c3c74183864a1984351814106ee29cc40a833e82ef0c9426983990c8206ac17287910eca1cd45a0855d0ace1dfc33086a30da622040a08815097e004c1d688e4811b05dc3ef871d0e9a29643ee87bd0f5a1f2c26989bf0b0232240e481ff11920e1c046842282ef20c40bb87f7182a300c3e287b50df21bf437f82e5073218fc33789b90bda13341e38a730d2905de418858103061d6c37c86f70df61bf437f863f0c9619bc4be86550d2226e42f68afb02ee1ecc1cc8a73078e08a40d8c013099905de1a58581064a07fc180817711020db402284df05ca05ec044822b02a905de2c087c30e8a1c540bb41838b021c643a487750f561f440bbc4d30545023e179808f001e01fc02084b9096e126c0c1845d089600dc0d8853d02ee2164038888e836301840eb877b05bd01860308b6c83070bcc03f808f001e010424d82431246075c46a838317fa0b0c57f86f912fa14641d2845501d205dc14681b10e6d05de01b838317fa0b0c57f86fd13723114647830a811f003c03f8041097212dc179808f089631ec16e82df052e0a640328366811f0bcc007807f011e010425b849b0486075c0bb81830dea0a3442c80ed0549060e62281830fae1f8c3d387b904fa0c940be890d099a26e432141838412060c3ef4209830607b660187a30f6a2a143e941838b02134c2e486f912fa14641d2845512560b54304417781d2060a047c4e70ada04cc283882880ff01fc047893302ee0e0c0f6800f17fa0b0c22e82090936091c37e830f93720c3a0f6c07f011e003c49981ed02ed0b0e46a82c2861f2354167830b0dd60a2c3cd430b99561332167c7f90f420a2e0be824c8413003c22e8933197a11fc24884930e0a0a2c57880c5074a0822145c1a311aa2ff40e8828b0a3222841678351045d068e0d187bc859f32ac26741d197fa1f0c1a881d08413117401b8be108ae03c4034816d063a30cc18782590462078c2de41ed85e608cc10481ed096e12e422580610e75082622683bb0e76074c03341ed85e608cc22e803708ae03bc397806703a60cb20bbc07f011e003c0bb81ed0412126c25c80f108aa0e94133c383048e1be437e897d1372099c3ef88c70fb9099e5fe88d5059e146413342cf92321e8212ac8d50a320b0a104c453055603c423e847700d620920f6c00f052a05dc047807f05e608cc1218451074a1c7c591834303da1f7c3f1822f0fc107b60f68208848712dc25c800b0ba508ce14a835f0c8907b65fe88d508a2095412183a508fe1c7c591834303a207b4133822f92fe17aa0f6c7b719561e941cc80ab11c107463fb87f90d7a17aa0bbc08f00fe003c0bb87df0fba1f8c3f0858b0abe08bc3de8351134e2f1a0d1c8d506d61f1a0bbc00f05fa05dc19b86ed0e3d05de03f808f001e0bf431e822f02ee08ca0ccc5c707e62bc20bbc5b304122ff42ca84f10332068c167849b096e12e4123800b07761bec22a8691019605dc0e8870508de17142e08bf91655074623d8a0b025205fc08a81ed03a20c2c50d436b8f861bac3e241778936091c37c864b08e605dc190834709ea0d0c1b0c2e512390d1e3e1855f0f8d0b3e228845304aa0eec07385c500da0da418c4233801e2fb42da420991aa1ffc3fd86eb100105de5fe89a7048d023e03f800f011e0b3c2d984e902ee1c7c1bf837302621f7c3f1858b06d6126c2e486ff0bda04c41b584b709720d1c3d6879b06c21ef4104835112be28b41ed83230aea171a0bbc2cf09d216cc047807f001e11741c083b50922124c382890315e21cac0bb85b70466144a1dac131106a257c25b844b07b6027402780c88767))))) (q (q (q (ReplayFast.packedGroup 6 0x199e22c86668d2b1164341868d80d605bc1dd8b188d07288433dc437092a0e8233bc439170a0244333cb0f10a111b622f846c83af159c35b40338b2a1fec2f287e30cde1a143c887650e6a199c1e387ff006613fc42a85670ad216ac0568733085900ce01986850bca1e443b28735034e06a40d582810f92075c27b85ab015a10b451b873283af18fc34287910eca1cd42ae856718f211fc53d85c70be60c8c0eb80348ccf1f8c34285e50f221d9439a851509a61e2c314800f10aa159c3fa81a9090231e2320c1610fe90c0e18187c883d71ecc3f7841316fd045614682f5017e117c5ae85bf03ce07ac16c86410229198e275853b04cd19164ec81db114e14ec0848b6c8c83203c0a4463786d632d2319c2c307b518c60b784c28c1f104c20887e48c131fb44b388228c0b104c3fa45eb8fc6171c3fd85950ace15a423f82f90bce10bc214809f08260afc3fa81b90e09179e343887311ba1a841e38013099d164e0d189d9001d068e179859305f20bf40d1459385f20bf42a3c5470fe9068e01681a28a8f1ee43d387e302fa120445780208a0f1f8c3f68901126a141c2df44a58f921f5c3dc843d064a0d141c043b1851e0ae452980c10482014a0e7c4811365016e0e786310c66176402d841b094a0ec422043818f720e043d3864b0cc228b2297c19d0b660af429785930a8e2b24005415b8832056a2e9c48d09421f3a2d2c033078d16563f183990ff5162e29c8b268aeb139437044b58fc21f7425a8612833f067c0fa4573866e0a3c15c408d811a1ef22b7cc21065515ae6188bb68ac704bc66245618b0a1582195c7ad15aa1e6a182c7c705061f520fec5d50bba17dc31181fd0656048c182456183961aea2a6c1db1719152600983c6895312a45a44543864e176a2a0c5410fa90ff6275853b07f913861d585a909c213322a0c5450fa1149e2a287e68a3f24643cd451789ca16d211dc23b047e07e2288c9710b8d143e276806489f712342b98c3c89f31ff43f58c470ff106d627481b50a1913860bc833e897f28243318ca50e9d12d636285a0892313b4031447d82f60de2239c297174511c60ed8b6c88df0bcc49140df80c21dcc06f446d816610e20a5c45f154202fc17d814b08be0bec40180f70b7d114e01b81b0889b26bc266444595de155c57782350ab50cce17c833288472c942d04405876a0b0c23e43fd8b26222a133c1db05e61ddc4f2402f806200bc03281990a6613ac2cd4149829205fa115c4ed03aa0af2016c00f005a099c27684eb045604bc0b883e0865b0cb43d2422b84560fce29d800e8567192c1b0426586d206fa115c00f04ce13b42d9802d0456149c2038031153e130c098844f0892023c04e85bf0566053417e80c88457003c13384eb09da16cc016822b00da102c033853302622ce40df422b845601c413585328457099454f853300ca0984115426597ee0994115806487c301a4031829d037d0ed6203840b0a5906fe0df83208713097c12d852e87031fb43dc87c90d621e9a1b5ca910ff500b61b58381001e13b4033813108fa1004202806d00d600b41b4853b03b614ca1c3c4d50afe0a8a106c20d063d0e06016836b00da01ac5f9436b801e099c272836a84cf003c5e4826684d709ac2cd42a38a821b242e54267987614ec0ccc02f006214c20b3c78f0ff100b6007819904ce12445788167076e115c4ee802d0545059e248816709d626dc01641678922059c2da89b7053600c429d826884cf20d423b8267005b13b401642678b6a194414d803117c106660078267033216cc2768067026220d4595870483330664151c00f02ce12d42da4199801e099c41a82a300ce0e8c1c083fd0802066429d82bd0b86281a1c0c83504ce019c423800e84d314c429682690b35076629d81d90a610dfe2bf87e082cf12445788705092619fc108816685ab129c16a437385e628ba133c2a3001e099c1b5c4eb06d626dc248883486d713b426882530dbe1b8c34c832d8afe3372133c00f0a7616d414d829d04cd0c3e26a8cdc85ab23dc64542a3801e1394151805f0b6a0a7401642a3801e14dc27282a3058613941a9847485871014200852c857b14bc20485308547003c29b84e511860d4c41a8267877200bc298425794661a32119c2f30465095626d8542848709ec51c422b853a2342104c70903f106be0d7850b07d2014a102cc830f7d075e13d8b62835f143c120850a831f0bf449141838e521d643c285f8805b00c4016845682ef0b9c4c240f181d20bd415e8a6480bf13a402f408f990e0c7a03fc0ef0e5d010e14d8ace808302ac082403f945a1e6a007c08f00fe010424d803f01e2003c1c1874b17fa1bf418782c2801f01fc020849b011e00fc00780f1006e0ffc02186f505f216dc0c78275034e05dc3ff87e30f4e1fec269817d10aa31342664177835e05dc3ef8a590f3616040eb85d082ef0a840c1817703ae30520bbc2050d5a21b43ad8176840b134c42984fb0aba0e34661418383061e8a0d7c7f7196e08143d040f1806e13cc29e8723036206bc0f680f118121f5a078c1af03da1d5c07886fd13720c2a0f6c79b05d21ef20d8c53d05f20e22078c7570df61a445fe8037035e07b417185a70d06179a007c03f011e003c03f80410972126c0d8820904ce0e9422a80f1081e265a104c4f312460b8c17c81af8346) (q (ReplayFast.packedGroup 6 0x12443e082d7117504d602386f90dfa23d44dc844301960e7c50187df11761ef2033c065051e0cdc0338b2d026a01f417c82b9018a050c1b2831f0a9616d20a7c14f12ce083c0af87c90fc61fd40e787a682bf057c3ed87bd14061604017415f832a1f04240815f008d065624887a10f3e26fc2698b330b020b14017414f8f461ffc3f487df09221f1209ac33300ce2cb41478337029e065409a80530182105a09ac3ef049604d20cac23100ca0a3c19b85bb0b6e0adc1d88037032a15c410d826103ed053e0338b2d051e0cdc544831f02d20be415c83b110820fa41f78475126a1c2c1b486ed054902ee48c87a280cf0194147833700ce0ccc38b406780ce031420b40b1891a00b2033c14f082d0196147833705f60ae405882b7123e00b405d8349032a018e033806500c600221a4c28f066e0d2203ec28f066e01f2219c9950fd10d265908a88826b0a3c19b82f90692304415c83b1017203042b88433026a01a40b4821b1511143e350869f0cb221b45a84503890213d626388df105d0bbe3e385450f8505265b7814903d20bba265ca0d0fb9018629c8060827b08f413b406189ca14c2017c007095e296a015c419095e271a005c48d09f62d9a004c02b16e6002409e845116f9002600580090a7600ba015c4cb0b6e002c00484f50056018227ac5bb0997002c5e8449181aa2cec5554227882625ec03d421f954a0d441bc837d044e0d34266821f099d058e250868e82930bec146899d14ca058c0a4419987321e043aa8725033223843e7809f0ae50b46187857f0fe9069629d828d117618ac133413f86960fec09f8359067e18042fb83270ad20b441bd41998732238426780a90d421a7c3b7886d0ad2159c1fd813f06b217e203fc1db0a72139415e854d05c2066414b889d034a01fa236c4a70f91116e24080950f7911563e287c90b021c1a228c581084732b4621440f82b61e82203c3290a850ece051855286e3032c45d436d86ce0b0c588436789da12442878067153d0d1e453847708f6112c201863086272d5c3e642b390c2260449f42ab97b61bc40318be317a9099625388b0841f083c30787d8848f2a6c1768c0e848b0e642eb422f86a21f02107c60f13dd07be4c3879c832f0bb44a540eb84f607ba073c8fd06a20acc37c40e389421f0204ac45901c616fc34b886f05e6039c075819708fe125424685c5012a16cc27584ed074210e460d8c0d10a20edc24d84c11386083c4c5826c812b11642da83a1087202545c2422b8942131a107c7a70f721f243eb817d0d4e22020cbc0eb01c61a5c22c85bf05e6039c01b886f126a23fc5778699032e083c1db83a1009e014406189ad012a1304034827711b207ca10ec83104da1be437f864b0bda1c6c077420f88aa11440b78682832f0e840278051018600340e040eb81c61a5c22c85bf05e6039c01b886f041e13941ce821d11fe03ac4288455080e065c0dd81b300a602dc38f419789ca06442868a7f0e5615dc34c80b70a2e130438f819700d209da10ec7170b820c4a075cc1b144206cc11581d500d206442cd8b8c81cf116407185bf05e60b8c437869701ce199c07588ff036b1a3451040eb8556032c38b85c50b8206ec0da850d03221c7c2d980eb03a2023c13241d183a21e9c3dc87c90fae05f4440889f06d907465fe83c30df21bfc32585ed03a1083e07189350e2e17041d941ef864a2a3444040e781c61a5c22c886f0b7e0bcc07341d19062266c077c7a90f2e2b5c3dd40e788b219dc34a866681c714f429d80ef08b6038c074866681c711640718717126a23fc1c68667017a02cc065805307de1c7c0e880e70ff61ffc40083570abe108c3c541d180861442073c8d501ce2ff4326864b0d7e1be4123849b16320e9428c8c7681cf2ff410e86d30d9e19bc436824709362ab458c40e388b2074422a84510196038c073849b03de083c5fe82470df21bec3258691043b08743d9822f0f85087610e85a0845f0d441b0421d89ea157c1a38c4106c1083e3fd820f0ffd07be026867f03de03dc12541ef809a19fc260840303dd083e40083570abe168436986d90bca26e43a3838d098e11fc49a41d180a211641d28503074211b449a824b08fe17040f788d503a21fec3ff880106ae14642af86b883a323545fe81d1043a083c2e5421d8df21bec4be86910a321ff42af85a0841f0d4462087c1068e12844d283711171083614d820c83df083c38f40ef8a7616e429e8459006e03bc49a8677049611fc38b85c50b820ccc64681b91822251c2d981ef10a2115424d84070a460e9428184c10aa601a410e824504de08bc33d87fb100205f42af84ca845f1e9c3d187a10f320bb446441ef81de24d438b853b08b219dc2dc85c5182209e42d981b9128e00dc646833304961ba429e80cb081e01a40b781e3163207bc1d2859d11aa0d9c3d387a30f321e94176822e86cf11fc1b38bfd0cf6174c4e486f912fa1464354c4a10fe119ee4c5874a86cf1ffc4008a9b10761f22077c53b0b7214f433386950cf60a3407787170b8a3042077c4590a7a16e429d866701da03bc1b38451051a23fc06086a9000a304402946a9851a0fbc07b8b2d054a1304591806d12dd0d9e1d083bb006212541f7806d16462cb41b3467b88b214f429d86670d2a19ec07680c3009e0e8234eca5515a91a66571848d1595) (ReplayFast.packedGroup 6 0xcce25b84b90892037c5ac8008858b14ec66a42098f72082429d8b6e84131ee421280370f4e276c35186a10bca1a1416287fb0b2a15144f0876f08522004213855d07fa17ac0d3853b05f20822162c7b90a6e0a26272858b05f206f42bb81f9071209da08fc7ff023e1f8c110c00f031718240aec4810fe9047e3f687ff05fa117c2df818f0ff6047c3ff84d3075e0e341df866d0cd6228c456899102ba1fd208fc7ed049610d43fa896708fe26240b0408b9026229a00cc4d307260e6c00c897d082623042c088c70c0e14742e4818b0dee1bec32c86c70d222c242328afb01160fd42ee86350cf20f4c2af89a51092047c11041eb89421f8a051c7b9012300b404884a100ca1ec2048c065098e1a7c43688fd0f5217242e68ab106860dca037c02d08fe01942e2806f0f5a1ec43dc84130942131c350869f0cb221b447e80910f5101be051802d0b82019423f806f05a20a240f5879f02fa1324351869f0c2e21b41a782c50b9a032c14a88e283d700b423f80650b82028c03782d1051217142098525098e07ac21486a10d3e14f41c6865910da142c2898467058a16cc27384e90376045c58a831a858b23f416242d18fea1e9c15bc1cf00410a26250879f0156053c3f8853b039e10bc1c689e1148e1fba0e7c8730d42276a0a7c4a10eaa1e0439284ad0956160405582eb02fa276c47086a30d4a0e54342863f0d22244c64a878280df028c037802d08fe0bf422e892313b2073c0a782b709421c943c087550fe216041cc84d3168215a42b3828907ed0ade3fa87ff0b2a104c41784d30de6242c0d582a58ace179a0e7c1cf006626f2144c5e50d0a25f463c8855030a23020e7c98b0b9a2bfc62e83430c5a073a056c4f50fed028e01687db0fc6128423f822b0d3e21b403d85c90f7a0dfc2c082950145024614a8b5080df00b42e2806508fe259c107806f17d202b414487db0fb21e6c4d9817d01221ef2144c967056e0a24347879c85130a2437e89b9073d0a26381804706860d4434782c505e628bc2c087a2815b083c3d687950f621ebc248817d0f52024626482950a1d01be016896700ca11fc17e806f0f621ebc3dc898b00f61c0c02387a915620d0c517406f805a259c23f8091015a0a9403787d90fc6262c4a8406f8a7600b410789670b8a170423f806f01ba09ec14484d10b66139419982d10fdd0cce303870f0d361be45a8859481bb1f944c580dc8513131c351869f0bca1a14436854512d2258c144406f8f821efc3e4806f098d0a960568091005a11fc15289670666208c3f887c505f61ffa152c967054902b6048802d12ce11fc14a8233069202b4152c2a50fbd02b64b380ad066714fc4b387ed13162bfa056c8230fe21ffc59f806f916e01ba048c02d041e259c2e2847f01220a5411980ad06660d2617e86448667259c19988230fda131c45b8432866f1604381433392ce1fc43f487ff167e262c350865916a102b63f082a50147198c3ef4091805a259c23f80910fb61ef417d87e2812300b44b385c108fe02b43e087c713161154048853b09d615ec2a9852d07ce028a056c02d08fe259c05687e5167a1fd2056c02d08fe03e44b380ad1369037603d87ec815b09ec016820f12ce11fc32c80ad0e421d443f682e501ce19a45848465130602240ab80dd071606342ef40ad85fe00b423f820f12ce21cc0568ab312d2196413d8669161211941c283df098e1a8c32588f51576110409083ab0c490bee4c5807a858b1f043d4879708261a3a0f5c2c503d61e82162c2c50a061ec2162c399058a13d43cf42c5815605f45a5842e856f1ec4347879e854b1f6c3ec820f167e26bc487421389b609ec109423793b61e52105c20b0f5d08c605b806282ef09ec0bb41e7906a018a0e7c59700c5071626e8a6883332db403480de832b1e9c2bf87a4829f1fec25087ee80e300c429a814f00e1057e24087c0829f05c447940798b660a441498078816b106405a4147911a0f5c25b8475028e19fc51441358fa61f1449f87a2800f011c42e8006816b12bc47b804680ff153403f81db100e210c0b68b8905b902463e487030f7d019e3f383f90fa1019619b828f00ce0654032407d80da0da2032c07d02be0d0c09a85150162019c032828f066e073c04f81430122023c0a780b506d201ac4e183bb16a902d619b806500ce02c409a807d02be0d0c0e7809f012200340a18231016a19fc596847f051e16d4268814f087a0bc442c82b703ce21bc0d381990fea1fec480859508261bca0cccbe709421e7c3ed87ef02fa06620a7c28f0a2a07140a782f110b20adc0f38cd484630a3c19b831f08f201341184135826a0a3c03385b5016200340328337012a073c04f8143016a0c7c11884790cfe13ac59687a30ffe1f7c3f8847f02fa104c2508b808463014411b84991659073e1478337082d04d6058806700ca0a3c19b813502be0d0c0ca81c58fda1f944b387d9090207bc44b869e826b02c44b3806700ca0a3c19b815f068604d43fa87a7083205f40e287e3090226cc26487c90d460bc434285ce838b02e415c82f10b761f2421b847f136502c6033800d005a02c441a895f18da071453f415f80ce0a3c19b88950126105a09ac967051e073c09a82f10572057c32d4135841e04d43cf87db09221f020e7c28f032b02e420b415f841e04d43cf87db0fe2))) (q (ReplayFast.packedGroup 6 0x24920c9c48d086a2e4c0988bc905550576058848d02ba10d45718b93158e025417e89d9023d0576246842508b2117c48087a702fa064c3ff8bc902b9064e058848d16d223ac2ae855f0d82171c3fd89b915e20ce4266839d09362baa0bbc8010fd61ff45fe842282c70e743958b1682bb018c0a7c131053a20d4413870b098623e40df40d1899a26bc4b540a39466095c3d4406d8a1e1eca025c15d0fc50086240842e8037025404c800f0a7a1a5c01080d10036012c034c7a30fe21f7c0b187b48037006c29e809509ce06440c98c3b0265012e0bb80210036026429e8095009632e40e3853d0d2e00dc04c802101a2006c04a800f03c6018c13a806d00d209840d383bb09822f845cd814f0145071e04c802101a2006c04a800f0a7a1a5c17181e5109a13a40f18cb900c601b403482610776130422b8be101962e6c0e84177813200840688095001e14f434b87c90fc61fd43d3853910021ee424082128043006c0e98063053222d404a8099001e14f434b80210f461fc43ef87fd0ffe05f425084810afe22e2010c01b03a6018c14c88b508de070c04a8099001e14f434b843d004224043fa87a7100212044ed88a110410086179801b03a6018c2cb8343053222d404c8bfd0b961be437e897d1372006c0e98063053222d40e180950132003c01088210fe5008600d81d300c60a6445a81c30a7a1a5c25088210615006e29e801b0d2e0bcc01b81f716da09740ee82e100c5006e00d80950132003c29e869701a2028c0bb806300421f043cb87a908b60ada0bbc0950a7a012e2748844804314f434b809901a228cc00d80a3106202540078081006e04cc111804b034e21340f984d104de00842b987430b4e1a442fe40218042166c3cc8cc9064a32a41bb402182fa02ac01080eb0f9d008601084131609012e41881770cc2012c31d864310fe17641a2856b038e136c2b985fe82ef18fc025c04b043d053e0078bfd07861be4342863f02ed034629e869708a5028e29e8697012a07b404c8449034e064412687e08037025404c800f0a7a1a5c0378065040213a427380630146006c3ef81ed0f5a1c743bc874d0f361ef43f087db0fc609ec1a8807b01f607ac4c186f706460cbc19880e703961b1c2e380d1079a15743a940a381da1cea00dc095001e019411180a304aa076439287550f021e7c3f887f50afa0a2c25684ab029e121c244833f0b4e1b4c367861710da006a145c7f50fe20a2c3cf41d9812a003c209848103b210bc1684255812a003c340886d04aa1e7c3d389f70f45028e3d8848101450956345861d0d0221b404a800f02c61fc43fa801b869e006c065873b045d058e209848102c60b42111c7a50fe61edc20984810d1e128440042019876017c03141d98f461fc45c387b482031f7c12a87e08133025427280991876230c031409989ca14f404a810114920764423813317ee115c04c80628203025429e869709ca21340d381bd077e0edc4eb803703320b8c1798449106215ec080821f130a1eac3d483451706145c408404b906226143d587a9068a05f43d884810402133c25180d100961aaa10fc7970f2a088c3cc4201906230940be89850ae61db43a087ab0f521ec43db8481099e0e4c35186a10d560c9c19486850cb217b4214837d069a0e541e6833f093e1192080c6430c360404454865f1372112410087750e921eec3cc817d043e1f5a100c4490af613720e3c8a90cbe0c940e381410c86186c080887f0c76194c31f8ad5054e0de4180873d0f3e166c3d2827104e605ec100848114be127c1c744dd9152197c31d886d048e2e0c40880ee88931eb43e583250ade22ac40f43bf812a139429e884d037a069c4618063076e1a5c0e181db0a5607944918449077e10f42da8c3b04f2026c1238cc50a8e21cc45485d702ee07b42e7821c82ef176426e879f0f6205dc3e045d98f9e1f2c3cc80210f55175e48085d397061f5a2a3c6490cbe03bc519871b0a8d0f361e68ac08b9f12843ed45c18fe2104c3ef459d8fde104c3ee459b8f36104c3cf458b8fda10643fa4575848e1f343ce87af0f7e1a7447e43038fae0c0c3d342278902089a2b9c7b108261eb22b8c34b0f9d011e3d880470f5d027604e80628aa711ec2a2c47708060f6a077c0ef0f91150e3eb827d0f7114e630287e28a471f1c03d87f28a2f16d428b87a908e60a64018853b1025145e37f85ed0dfa26e43dc87ad0e221d043b6839b0f2a28cc0be821e8a1f15143d6450d87321e6a1c9c17d05d20e4a281c98b0eb51376441849d89421266240898a877f267c1df44798f5e129c3dc401f803e25421fcc3a507f1115601b828888671274411442f89421842213c0e1194d0fe62bd8a4887bf13940de858b0e56170c631429185220f7a1fac3a500c10fbe513869e849b1f7c3cd800f0fb605f43f184a104990f7e1498062877f14dc099856d15e20ec603785c6873714ec34b4393966e276a0d7c537035d0e0621e8380872313b4598411989ce04640d9c50b0a1a0e740dd81b300a6018c05b8497086d0466279853f02310e1602188b506d30a74031407d80d601f21afc5d90722176a1a4c28f063d0b1612188fc82870d7c5a9404989021fd421287b908fe0b1429d82f910de069401b8875066611dc5f08143074a00c45b589cd057613440d38575084a1fec2ca8049077d) (q (ReplayFast.packedGroup 6 0xd437283f6816f31cc66183d5016d059e2758163852216d20aec5ab0b5e29e206dc51d01b5053e05c892a81d70b9407541438582065a095c12b07c103ce14a814281730a5c07940638172018a092c12500c504ae095806281db03b403140b38166018a098c13100c5024e049806281e70a6403140818102018a006c00d01e504a63fa87f1022711443f241118b921d6c5e04107939a018a07ac4af154503c656d8ad100c5038615e8198818b1f5c22887cc81870a6c1b440bd817a123c21b40c185b6044c088880f017a05fa038c45f000a123457180bd179d00c617a845d14da20241db803102e201c42d980f08063165c018407188ba20241db8a6d02e203c44218297053201c2018c031089e227200fc53b05e6007a058c3510f71026e3ca8b570f5d025e23687be80f3117c17e89d8809f14ec1798473006e007e140890504720702002c005003e1c1403c804f012e0cf40dc82f917560afc1498b70809f007c002800f0a6e013a04bc079003e11fc00280970fc61e9c3dc859513a1025e03c8005005a311404b87d50bd21f2a04bc01f00f200140168c4508fe0d2c04b85e90f360cac57389da812f1e943f08a850f6d01e617e801f0e0a00140078097067a01e42d98cd7018901e604b8005001e01e42da40998fce17a43f54097803e1c1423f8005001e00b402f80970a6e13942bb89030a15025e04b809b0132302c16987ea81371f643e584a70a05026604b85e90fa22ea4281409790022a742a18096809f13941a9401f809e0014007802d003e11cc04c8adb00c5026617a85b3018a038416d810705b9017e1cd800e803f013c002800f073600140168247013602c400f8bb300be1be42f28099082203043f5409989960262060c4110a4d007e002802d013602c41238463029e03d4002800f013600b40588463048e053c06181290a76057439487590f0a1f7431b87e71752099400f86f90dee105428183a5074e036406b85e50caa13442718489090e09a40fe806d00d610140608bac82bb091c26a8a3900bd053e3b0878d0e621f543fc87c70fc2302c3f584a704ca0e6437c86f7082a140c1d3868511ea19542448487085a110c38084d882530c14061828301eb1f2c2f487d081871f0c2f487bc816320043eb8a9d0f920a0c04b409b809e001400782fd005a0f7c27288c30b6a0a7c04d847b0186154a04bc7fb0b2a2e7202fc6151815013e002800f0162256c17c853b012e00b402f804f00f204a44e684d1054200dc230833308ea11dc22b83c9022e024c1d28529082e07dc191826f048e03d40a2c7e30092082207ac0f509960dfc25a40f581ea18dc19681450cc205f41bd41458cde18540b340f58df21bdc2f286550a82277c1774097800a003c02f80b100f204a404b847701ea112c4ad4129805a0bc409480970a760d1c4374129911e2164083c8f9119902c6027805f000a003c058847b159211d404d8097020e049c0f088c4824f1184086c2f313b1041e24d8005005a091c08385d30fc5041e622826d0df61bf434889b9129e0c2a058c005005a013c622805f001e0f2406189e307b6100c2008477012e115c29d853303b6091c08386b30646171c2ae84a5070e02c43f04107800a003c01682470d660e0429d85330386129c051821c81870fa4288404f80be001400784e50b6a026c23d84770aa629fc02781ae81331f8c3de837f13a5017e002800f0186031402f8005001e14dc04c8ac908ea0ed426140c380be030c1b285c7028a11ea061c005001e031402f80c2818b13b403140c3800a00b461685b48183013c1b28c72816f0ffc23a40b18fd61e9424887c680bf0014007802d0162171c05b805f009e25c4062806300f20be440240b7800a0fca058c005001e0fa429d805f93c60d9c3194005884a123402f8005049624d443c845f0b6e05ac1e480b10b8e1574061872b0aee030405b8aeb09361c2c5fb836d020e20044808b690ffd041e5fe8aff0dee1bf436389b906160a1405d40c3800a092c22f803700be16dc24680b10b8e21e40b583e90af209042dd823d03f102c6002824b08be00dc246805f10f216ec2db8067016231b415885b5033e018a058c48d02d62b1c4b8854480cf053411f82b50681001602f848d07a22e4c571845f0b6e16ec01b8067073a02c4002814504760d02058c48d172600dc2e382350e5614242da8127097a06740fa406780be12345c98aef159211d425f848d00be0f445718aef08ea23fc56484c308162eec24d8b9308be041c2dd85b7022e0e3421283b509a216cc11a83a105b6171c19189711716069c03388010faa1fac3d282b30f8d019e12380670fae240418187a70f92163c17480d5021a195a033c26d0dee195405880670fa2163c3e140b18df2179427e405f812a017c24680b108be10d457180bd02c61fe440087eb018632fc3fe40c38162117c57180b3038d02c602f88010162030c6558459029e1fac25384cd02ee1a7c129886d0ca20592061c48d1925017e058848d0326116422f812910f22bb4563870b104e130c47c814f01861d8c0ae804d063a017c10d414f891a00340a7415d81861d8c65241298326117c0ae848d071a2e4c094813102c62bbc23a849b038e2bfc37e89b9037d071e5e48062837f02ec46782ce832705742468435071a2e4c09481630326025457784750936) (ReplayFast.packedGroup 6 0x1cd43c8842508b224040a6869f0cba05f444087d701a2133424d800b12cd05361d780d505ce206445682cd12422c4c63e8a17083903be26987e68173123405c800f0b2600b43eb80ef08fe091c3d387e3150a082423040b9801e14ec01687d70172001427587e301de1f243fd847f00be1fb42ca89690d021a1c43988190d222374350878f074a14c429681c30af6133c2d38375028503be002848d03a6003a05cc53d0e0a124c0dd8c2b0e56144a033c14d01390176273805d0172123457180670b8d02e622c84e708be00dc02e855907aa0f5c21285bb0b6e123463582490b6a171c24d870b04f202e40d085550af606640e180ef094a141a077c0a3048e174437f8a2b0bda03ba07ac5c90b9603d411741f78e2e0ce414a82110ca20c7c27780930871062e007804a818b0344062818a83e700b400780c5000907b64b486810d0e21cc40c88dd0d42253421f878e8317062c3f141e58ffe003c320418b84421ffa08cc7fb0a6e04620b2c0b3086d034e2bd8165076614b2068c0050316200406887ff09b600143f18145012a1fb42c5896713a9034606887e2819f034c067880c81a314ec00280d1012a162a068c09500f200dc3f689670f4e05f406887c905e6078e0f3890504be11c20c5c1e30ffe10941c1801b0315078e4008145061e1fec00d842500961fd43f68b3f0d461a94342869117220e341ad81c683a30e340e341b9821a07440ed81e708c216cc08488c481ef0bd407b414583c605940a281b903ca15ec03c80370f4e05f40f387c9000a07ae3f6858b12ce03420f3c28103a2076c17989050b660b6411c828683c705940a287ed037215ec3f180050fea259c0258b3f0aca1a8c3fd88f515be29220a2c01b03ca078c2df800508ba059440087a706d6079c22e81e50372078c44381650289078e17c816505fa00140f187b90f4e006c1b581e78abe135404a87e30a7202ac12241e382ca20020dcc16503c5065656c888282cb15fc5fe81e50af605940f3819503d60bcc0e881db0a9a00dc2d984ed03ea07dc16c801f03720a1a0f5c7c716ae02543f541e797fa01e40b2c00503ce15fc5fe857b06fe12040b287eb167e15943518a9111ea29241d28a1882cb0dfc00281e717fa059424084a10afe00c44c5852282cb00140f3837f082615fc5fe81951956128424084c90d1e1a7c557886d00ca05940d28c0a83cb079429d8bfc83cf15fc3f941e58a76078e1ab87fe80a3074c5688aef074230040c980510e4e1c2c10c40f38ca22b440f3813101e611ec413800911f227b20e3c537148d01fe03f81c683c315fc30941df85220aea0eec28d1795076606185b483a314ec45f41cb897212dc00441af9302218a0bfc58d10d102062588928804300840d787bb010200c40bf81c7834a013a03fc2f300fd05fe0e387d681031f5c0bf87cb010200843e684a7098e1a8c34f868511ea21b44b48add07320e943e888391491071e010853702fe020409987d5000a1f3c25083ef098d06be010853b035e1e640e381cb0f99071e0d781c70f3202044ed86a30d0a05fc3e5801b05f21f4462487aa838f06bc3cc82e90582020401087d7048e05f401b89db0d461a7c355864b10da17b430a837d0faa09bc27585b503ee09e40e1871a835f06bc1cd8020835f05fc3e580810f9a071c3e8839912d221cc0d787d6838f05fc0408133000a1f3c4b382fb0fad06be350867082ff00840bf84e50a6e06bc3cc801b0f9a072c3dd80e183b61534179803701c105fe0d78037012a1f3401081c703a21f5c0bf869f094e1eec4368963003e2b443ea41d389d603c20e8c1af0f3202044ed41c7804201e40e341cb96ae1f5a0e3c0210f32071c3dd80810a76256c22c87cd0fae19c425386a30d3e23d443687670eae205c1d284eb124d071e01081c700420bc403c8037051a0ae45eb823f0a762dd41438904801b0bc414681df0019071e2398062801b0b6442c816d0019070637a8062810302043eb417f8fae008403c809502fd020604087cb004201e404087cb00421e6401b817d0a7602543e684a716ae13343dd869f05e621b4238895107fa1f520d7c0790041020601087190eea1d242128481090e12243e780050fae03143e880810d5a1ad445185e513721b440d787cd037e067c552817d00be1e620dfc4ad0be1067e19f87830b5216240cf41af915a129c2598add0d5e1334270858902f2067e30081d6818b14dc09940218fa603143e5800f0f9e00843eb419d890210ca0c9c0ed0ccd03160c9843d018a1f4a0cbcbaf036e018a0c9c0950f9905fe1898798803312842408413066e1be43428019085105de2ac805c81ef117c2df40bd88be02f40028071091a092c5718bdd0cfe019c07b819115dd052e0a5800e82d7001405c88b482bb06a40ae8b1c816f0e642b482730ede1b442d440818f9e1f4438c8775016e1eac0b584ff0356121c38987d10f5605ac27f81ab08fe1c643ba848714f602020b5c47f0fa21c643ba85670ad2122453d81d7010317cc04040b788fe1f3c2a0842502d615741d180b682d715043e7847f0fa213fc0d38291084a0e8c05b85c317550206212800f0a8213ac3e883990e321d240b5855d09ee1bbc29d85b50a5e02020b5c5410b8e0c8c3d58425001e13ac3eb87d107321c643ba874907fa16d407882790342091c2aa85010af6)))) (q (q (ReplayFast.packedGroup 6 0x1942b8801b0fca22f437c897d0a7a06f40c887f305f21f9447587f107be1152069c01b02261fc4272853701c215ec0a2899f0ada034a070c1130fe214dc27289670fca1ec407082fd031e01e410781b3117e201c0ed81ad081204240cc41b38f8208bc13d82e513320b5437c83a50c96221403041ad8a6e139413388bf100e076c14a840905be04cc13540e18a6e13943cf8b5701c21f020d1c1b50ccd068622c846e833f1b542d0419d8abe13e20cbc9a713ed02fe05f87170b8a0bdc5c7418b92321e720c1c7ef081e1f0a0b8c4e512ca0e24238409b81361ea2082c10500ad05be03d89810e3504be0ea8390825706f44ad82f910ee10c40ef406b90ca1ee2033c12f00ce123423b406780d6030c0b8816f18a2019c564406b818601ac2b18171025e0c8461f812a80cf04bc18d8b2b07aa085c033805282d70b7416d81c304050536098847a828711ac2348077090a012a09fc17b02f2187c01440dd8016259c62e86f911ea083c06e86fd13722ddc1cf890f0fe103764b387e50fb2120406e4135826a1fa209dc33108f903c650887de81df03bc3f440cf80b200a2015c39910aa13dc11680f08047008c01580ce823f00ac01183cc8233008c015819e820b00ac20341038056075a07fc02b00460d7a07ec02b004604fa02dc0230056016a078c02b035903ae015802309c1036e015868881a3008c21540c58056008c1fb40b9804600ac19f40a78056319203bc0230d9501d6011802b120d01ce01185e08007008c0014071804600ac53140638046177202cc0230ba9015e011802b1015015601580230c01014601585e2809700ac2fd40418056176a014c02b0bed00964be88f518fa311c3d040238eca008c3a884a70052008c3a88025088e1a4c46e8ac4804f14dc2728cd28047009c3ae839b004e1d7401180250e7a05f456286750c3a040c174807f0e89009e0208751004e00a402587590eca23043608673012a1e3c3a6404b8082006c3a840418eca129c02088f50df22652020c765094e00940148446807b12043ec403b8cfa0f4a01cc4eb03b100ce14a86628057018c0158781000a00cc3b4807108be02f457885c315c61414059403380961df4028879116ae290c019877080571e44025877d00aa015c01d8059007200f4020802b0c8d018e020800f0f021de402a80570076016401c803d0c8e012c0ce877c809702540208779001e1e04025801b0f09012e1cc803b007a12042f3882e80831e4403b805900ae015401e8075007200ec02080730ef2012c3b680650eea0d2c031877d003606941cd81830ee21da41cc82e9161625b41be406380ea014436b88bc80970104039877913b21e4403a806305d60b943b4877108ba012c3be40738f2214ec03c80950ed21df401b8b5703c61dc2031c0410a761e4403a80630efa014420884cd0d461aac47a85ed1556110463880cb074a0d44045877080c701cc02c805700aa00f403a80390076006c1cd81830ed20e640558b0b14ee0412020c79100ee01cc03a82e305f20bf4179876d0ed21dc41a8827b06fa198430b864b0dce1df404a80410ef1014625387908097129c26680338d4a1a4446e8afb0af601cc2bf85810f1a1e240ed84eb0a6a0e941e240138b320df2005c00b01a2004c0198079021a256c08c87a7012a1f24279817d03d6092c57786988067004c068800b00661fec29e856d09ce06ca019c0330ffe004c068800b09e6134c02580b904962bbc23a847b17ba1c9c425813080971fb41d787650f221fd42c5896700a205844c9817902fa1a4c2c285830c4d00ce04a801380161f8c2c987f50096004c29c80330ffe063c3fd8595105e242c05b82a48067004c17e800b13b1004e3d380330a76062c00940338016068c2df4013802614f401986a313b5004e3f1800b0f72256c2cf800f0b2a14e402581cf0851002e2dd800b01a20ff4009845f0f4e018c3dc82eb02fa14ec01b8425120211642388b6d0f92070c06a81eb059a129432784fb18ea26e446940638342002a024c53d032d002e009845f0f4e01243dc800b01a2116421289010ffe05f402880b901e61f5c0b587fb00c6028624d8bcd15d9018e269832505d605f41d787350f22133435186ab0bca18fc33788f512fa2c0c2f68629014e02841cb8ae10b06050406d40498026117c3d3817d0ffe10944808459009201463fa8967089a0582024c01301a216dc032845f006e109448080b902761bd4024806303ba10ec2e1805080931ffc068806502761fec26980b90fae0be43d387c904ea03fc49f81a7013e192421d88a313e5004e009814d0d461a1406284610fc6006c2ca80eb0096012400740eb8fc60824214800f0a710316009814d0d4623d434287b905f21f8c22e87ed037607940258b9107be1652009c0eb08ba074433086a30fda0a843f187350eca1e4408f80d10a7613ac1cf87f5005a1f5c2a180c501e20c9417687fb0b2a1f2459882e51102070c0a0837701fa07b40a18273090e1934009833f11ba0f020e8c7ed0fc61a1447a803303ca0314068802d0ada012c0e88b9081d7118407586a3003600ca0a6c7b9029a11743f681bb0fea012c59f41bb801e06860b380d0829b1f8c3d3814d001e01244ed40eb8f4e03ac3e4807f001e0532075c7a70fc602ac0be80eb0fae00b40a6c04b13b5002e3ff87a70f92) (q (ReplayFast.packedGroup 6 0x14f437c86fd006e25f44dc8b6d0616070c3af80ba80570a5441f8bc9000e0a540158013001602544b384bb00661be44be8ad10016001c0a28097033a2ec2019c62d15fd00a63f387d9007a13d2011c54b024a0c7a003c02d05e608cc032806f000e008c01985b70052006c34b803700a22f3c2e3804d027a031a028c3390e12031a01fc481002500a60378007005a259c01180330b6e00a4005806504660bcc14a846100a20b6c01f856d09ce17bc2854051852a04245b682d7143e09dc21380c68067001c014802d0046002c17989230066259c0098481015a1204308403f80260bcc46282db03860d0c5e286f911ea327424089bf015900ce02180ed172a053a014c0070fbe01943d6806f05e600b414a800b0b9e16042e486f90df61bfc4be86910bda00a449187dd0d7605ac2d08c47038615743ec87870b8e03a41a18323007d00a62e787df0b02172437e89b90b6e00a434b851e8053173c3ef85810b921be447a820f16ed001e179802d00260a54019803106e6229c1a180cb0016001c01487d88047002c011801b12ce083c57f86f911ea2ddc24c801280470514009800b00461f843ef84cb032d008e0058023002500a60148031028a004c4b3809909321c0a014c29509ca14dc1334023828a1284240898c802f05e41aa8378802b005400b82ae800311fc060855d0b8e0c8c1f1800b08c6019401980ab12ce00042c085870b122ac43fb87e9090a15a420c80cf0c8e0e9c04080230df100061f184850b921be437d869111ea0b0421285a700021fdc3da87e904e210644e28ae1004500062e486fb0d22169c11486ff0bda1be44be863f16061ebc39087e701de09c401480510d76235c31780550c1607341aa800104fe06a451680af05590306005847f08c6019404b80330156259c06089ab0fd1030620c80e3135216042c3858915621cb43fb848509060e9c01186a30da603aa011c2f30e5a0a5447a8b1f0886032c011873b0f4603dc22f81e90181038e51280cf8b02161c39687f7090a120c50c869311ea1a4435181b48157010c0c9409780ca02ac2e3833b019e068c04b40cf828a269a055c14500ca02ac4d3809788c6259c0058aff00f2025a055c6191269025e0058967009e2bfa043c3cf0796033a042c3310551020e043808280bf13440b140598ace15a40bd813f02060c1c0c480588057125c0154057864a09f4330865f0c7e1954154830112ee09440ac80850272015a01cc0e30156025c02f87970f7e05f4266869f10da1f244a883630f8e00e401040ab8f92038c04a87bd00361f0c02f87970e2a02ac3d480650f7602a423f815f000a0ff40e5812d17c211da055c05f0f2e05f404a87bd00361f0c055839911c2057c01687bb048e2a12071c05f0f2e038c04b817d02261332071c0e308fe06cc02f819882271a7c3e4886d18b9038e0d9805f0f2e025404b87c91376317202fc0e30b72017c22f853d13b21f0c3e280950f9232fc3df40e38b22017e3de87c90226017c3e0815f01c6131c46f812280bf044c3e1802d0f76017c3e487bd0e2a025c3df820506c6271428186fb0dfa121c2448691137206d60df811882270bf43de87c9036614dc31e87bf03e61f040af8113167d06ce3e487bd0f8a003c0af80e30c2101de42d8076835f15b42d641a5801e1e6c3de85cf16bd068e47f8a6f160e21420c8c2c30771020e04182ca8307060c3f3418588ba20245868a6c806300c403f40c5801e139401680c482ef021409c8120824720bc3e140578246188402b40c58ada03145ef81c680db1edc477806c826f15ec1b78144825306bc52841138d461a7c47a886d14320fe438140d387b2155a062c56d02ed02e605b87e880bb15b402e40b7894e002a01ac5810d5100ae24a8717091a2bc409b820c802700ac29d80d3006a1a5c01b8013034a007e239801e802700ac29d80350d2e1e7c0be800b02261f6c05b84870912034c3f787250f8208bc17480c5095612b405c801302310316005822f005614ec01a86970f3e05f408987db01a61fbc1cc88cf099a1fcc351869f09d619bc436878f140a174201ac00b02261f6c06987ef073202dc2438489005614ec39287e5041e259c46787f309d6031411780350d3e1b3c0df89c50231031601584eb0a76044c3ed82670066204c2b883a504c900d643688ad0ba2281456e402b81a61fbc3f884d302261f6c05b847f0e4a0e642448487001616045a0855d0ad2040c2e380c500960c8c2f2863f0cde25f42fa88550f1e0f1c4608185075200d40158a8b00b1044e089879f00f204a2089c0f902261ec417c8037032204a429d8b75120a09742384129812a04a20ccc1a311fd044e06980f90542044c3f8804f032302543f287c116ae002a089c0950fca002c0698cbf0fdd02de05b87db01a61fbc04a87e50016259c089879f00f232fc3f8411381a61fbc5ab817d0f82132434f886d197e25443ad87f10fe600cc01040fd8016259c28140b781fa1e7c06987ef0732002c05b87f107362e444b38524816f034c3f780b70e4a134c64c85810fca2d0422e8567018a19bc3c78611074a27a207ec1130f62019401080d30fde1c9400580a982fa0e644ed88e10d421a7c054876f10da159c07e41138156034c3f781cf13c1034e069800a81c306f429e82f903ea07e412d82890e12251c13a40d381a6) (ReplayFast.packedGroup 6 0x84107803900be105200bc28d105a002c0068013028a0dc40174007800e00360b38004800f04ac0038039002610640008079016e10f4010800b10c61be437b86fb0dfa23d432c86911372060c0ad8acd0e1a299c48b84a90231001e00384eb00f210f40068106800f01e400380cb1176001c00984190072035400b84e502c5005e000802100720a0c01140078026007447a86f9028a1c0c0054001802e001c0a285a10d9e00040168007000a051443680f50015005e0208007002e00b42af87eb007a002a00bc00b002e00b405c8041000e1ff42af8145134e2bfa020c00b002e000401680070072001406e802d002e001c000803906a22f1437f85ed0df2192c00289670026051402082c906c20b1c17280430fd21f9c3f581c909b604ec5b0879d145a05f40668323065e021c151893b1171010e0008039008200b400b8351178a1be432586b1007a005c3fb8b610f4501060328007005a005c5dc403d80ca001c01680171772001c0028013083200b400b800100720d445e286f90c96259c13d82c906c2072416380da805b025401e801b005a01943d6402d800200e413d87dd002e1f7c00387e10e3a00b400988d505fe051426585a10da61b442f2897d0c0e1b1c53586290d76137c210810100e618e4594403d8036000401c8007028a019401680130826005c00588d506a201b41218c5a802f019400b80790002028c29d80070072001404a8145001603d437c864b013609ec38d81c3007a139403082bd077100f600080390146002c0038145000a03d437c864b013609ec38d86ff0bda1bdc36388f50c7e004c0c1803d0832056c30384d50f4900f613d885f0fd61e7442481e106a2081c09d835d049e047a01ac7eb0fce062c2af819e804705143d087a509aa157c57e85fc802f002c00b802d000e0514000803906a2172c24e8012802f00b40098007000200e438e87e100ca05143d6827b05ca002c1a885cf00f605bc37c86f70dfe070c31f86c70bda081c09d80170fba132c26a838710920b141e5818900ee012a00bc01b00c2083c3ec83a505a9001e0038023076200d4003803d0016000400b804300ca0c8c19d81d909d601140208c5c808b168c02240418dee196401680130002010408b8b09034a1eb2022c45d172d010606180c9013a032c000803901ce024201ac00b000e00b42508012802f00f421e802300ca001c0168013000200e423f85c706460cec57883dd00160d4400b85cd0b9615ec01a84eb0b6a0c3453840178dfe17b437c864b0c7e0d4424284810e3a1eb4046827b05ca081c07d82a9002e01043068ae4807b008c0328007005a0004026804708fe171c1918033802600f401c820f001623f437c88f50c96110c06b80d9058e1bfc2f6863f09021eb402282e5058a2d0c0198187044a016a023c047009a001c016820f0026000401c82ff001609ec17288fd01ce0b144c186f90dee0b1c0c6863f0cb2119c232808902ae0e2c031862302ee02140904047809a001c0168065000200e400580b11316011a026c007005a259a019c5150065008e06180430a4219fc2da85b3004500ce06e8038800f00cc00380c303b2153c18c804d092a2bc2026c06500860134027809303b210dc01b8033000e030c2a78319000213ac1c28a970b7616dc13a404f8066001c061898f03b100ce06180070c0616d4275800100a60134019806703320ef421b8c1b046222d421a83a107d601442a8804f042a12ec0c0840d02e60022033c0070c06014c0268051063600cc00085b509d6066c45a8215006e019438482590b79014e01982110e2d01460198001000e180c2da84eb033622d410a8211024a024c1888053082e096403383ed0872117c0284067800e180c2da84eb0002024c0198211116a0c4420b8259042a066c026843700a300dc2dd8c36809f0854108806718ea122c0048403029900ce00386030066030c04983208067013c01983f107ce155a019c007009e0544019404f88760e14222403383b2001c02985b3143d001e0008007062a0c5c0b480430262024c09288b5168a00cc33f849500fa034a019c4450875001e02180070686030c0ec80330aa20c7c027832303b213ac000803915e2171400583e5009a2f1421d80a30df2027c04d863f13d5013e06181d90066154418f8af10b8a0f9449a403380660764061800100fa16c438b804f001205b45bd82310cfe2f3c1848556809f098c04785210aad00ce0ec84eb0002304c5a24007851e000402189b1038202740b68007168a00cc184841680670d242ab8a750669001e2a88349066a0f9c1f2843a8003001c0008033091a03ca019c0050003001c032803300560002026c45f02c900ae03c804e800300cc01580130016001c14a800108b2117c4b3804d00a211fc2e287170422287c18f8343022e2f1437b86fd0cb226e4233841903dd01460038295005600cc02685b500a22f3c2e38231046a10ea028c007000200cc2db85bb08be00dc032823300a1013614a8952800300cc14a802b0b6a13c40038095097600ac019801300160004037843701660132037c495074207da026c007052a02542da84d100ca10dc21a823118362f3c46d873b06460d0c18481c3178a111437c86fd0af625f44dc851b046e1fa452b87a280670a5400388b50b6a139400581a112ce2bfc179823316c2))) (q (q (ReplayFast.packedGroup 6 0xaa4041809f002a19bc39f85750dfe03ec17e85ed028204ec4408ae502ea183408580ff0b49003e002800d000e00e4172800100420c9431f881f03520d14325800310620aa4041871b002a002405b802510c61bdc37f85ed0276003c00e842501a2106c26b8a40801f001c01c800505ca00040108345064a218c37f85ed06ee09bc44081750c7e207c325800310621c6c05b81c314a2032c0d382a9013e002417e810f03e2117c29d8503001e00ca006c00d000e00e400282e50002008419283450012000c41887e717521ca4431812913061be437b86ff01b2035c47a86550bda0c04112818900b61604581400d800e00e4000802100221cfc00686f8802300244b3802d002e0312006c007007200141728003000220c4325871b038618fc0068021064a0d14004873f0aea1bfc00d85ed002100360038039000a0b940008021064a0d140048003106202dc43181290df21bdc37f82c701b2035c4c1863f0caa17b40e1822506020ddc0c4826f0036007400b8013083223d4006401d90c61bfc2f682e5064a089437c88f50252035c06c834500461044006401b8a7a000401082fd03e2069c40f40058012001c01c80030002008423c801b146600743d9853d16c21eb4099800b000a00fc281401b800e00e400180090f5e11e4000883100361ecc005806b0136260c37c8b61038623d43d6820b15ba0fd43da401d800e00e400180090f5e11e40008a33001601ac65f86f90df61bf43da866f0d2226e403c84cd0f5a21ec1cc8a730ad2152200dc00b000e00e400180090f5e11e4388800100420d14418809b10ca260c09486f90dee1bec37e80d711ea195434889b9197e131c5708ad3099a1ed403c87ad09020994539805901d5005e000805d0009003606d805a8013006c0008021012a002428a800f0026001c01c80031062002c250874b0b021be437b86fd0bca192c4be8655038a26e400e851b0c0e14642ce8573075a219c0534009812a000c004800f0fbe01a4009848108ba063c00b80ac801300040108003000e00e404a800b048e0e6c051801f0036311400487110f2a02a45a78489090e12ac25681190b320032004c0010042000c00380391062025400582470736028c00f801b188a14ec1928ab9150a14341138013000a051c29f83fd0012054c01386f90dee1bfc31f865502ba17b41548a83040e25dc18080a502a9009e0038039044e000401089c90eb60fec1ac813700ae01541d288810276040c3c784c5109d007e3d6832b0f360c94332817d169e065407d89b9154a006602b89c8800f001c00c8185000e00a400cc031000f001c00c800f041e007c3ec8a350fbe271c005401f800e0064007801309020004010801f0172140c005401f800e006400780130902002c4b386108033001c00180270a7604340dc802b003e04245258018805704340ed853b05ea13940d682bd0212039406f4027800e049a011cccd0fb10066179853b0115001e0018019000e008c3d7847900162ac458040258696295a011c0010042001c00c802316c2002c05e801314461d6c37c86fb0bca23d44be869111da05842c080ef0fce07fc0bf8a81023a046c08c4023800e006400180010016008c0098005091a017405080248047000400584a10049001e00c8003000e1ed200cc079006e008a003c007006e008c00c800a80470bcc001853b02e200aa00cc00100421fa43d18c031995001e000802100f22d8439680b90fd21fdc005834b0eb6140c05e86fb0dfa004c34889b9016a120c24281bf07560462001c003028a00bc0038027001e004c00c84810fbe1f845da802316de002c0cb853d0995008e10787d9146a275200cc007004e003c0178001004200645b780fc803314f40178003004e001c0078013028a0004010800b0032128448480390dfa274c4dc8022804f009c017c007005e00a604a8028805f000c0038001001600b44fe86fd13721be447a8145000a004c017803512c202ea017c2f9006e14f40db80e0805b001451140178942002a001c007002e000c014c00f00260004010800b00521284240879b0696255a014c00f0026002c25080011316044200bc0950002002c001800705f2005c024802902221bf44dc80bb000e000c00b800100160be402480250053126c5118c01038221e2012c58102221be437e8b031372062a00bc001001600dc00380390362091c5e286f90df61bf437f864b0d2226e42f681350b02005c012818a802f000401080b7095612b45d487210f3a2a0400640038006139c0d7400380020084005853f000e052c00984a1003200e43a586f90dee1bec37e897d0cb21a444dc8027003a105420f8421082616742e0871d0b02158426f88d704522a0403880030076005a00ec01d01e1009e05f8bfe8033001c0a5801302920454107800b0942000408880290df223d45bb8c9d090200640564007800e059c0a240178286120c2344007800e0e6c00b4023800a132c00984810455005e0b380050026001c00b8001004201fc01c800b1022128437e89b9099a131c0be84810f35007624084c6802f0254003400d85d205f41a6810512b1001e003800d0fb2002c013816701310036005853b000e01e4097800d144600142758106801b00dc29d80010042062c34f886d0e7e242401c857b03cd001e006800b000e10f40008017016e) (ReplayFast.packedGroup 2 0xd14004800f001a128425580110f3a28b407d8018802300240068967095a12ac250800f000e00e40008021068a192c00282e5000620c4192863f0552020c52880f9017a01d457287d903fe18345418c5e801b00240078007007200141728003000220c4325802114a2032c00683250c7e207c0d481ab068a)) (q (ReplayFast.packedGroup 1 0x1c01c80050002008419283450012000c418800d0cae1be41808bc5139207ec29d857b028a04dc27581910ab50036002800700720b940008021064a) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821668 : (runProg 6 (evenMask 217) (s1821668,get4 s1821668 0) p1821668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  intro h32 h36 h44 h48 h52 h56 h58 h59 h61 h84 h97 h100 h105 h120 h122 h123 h125 h127 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127) 128)
  have u124 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u120 120) u127 127) 128)
  have u5 := Z3893
  have u69 := Z3894
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s1821668 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4161 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,(R u71 Z1997 71),Z3382⟩,⟨Z368,(R u57 Z1226 57),(R u48 Z2330 48),Z3707⟩,⟨(R Z551 u44 44),(R Z1450 u61 61),Z2570,Z3896⟩,⟨(R (R Z791 u96 96) u112 112),(R u1 Z1644 1),(R u56 Z2811 56),Z3997⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u6 Z1060 6),(R u57 Z2083 57),Z3443⟩,⟨Z424,Z1269,(R u48 Z2385 48),Z3759⟩,⟨(R Z601 u5 5),(R Z1480 u125 125),Z2623,Z3919⟩,⟨(R u65 Z835 65),(R (R Z1742 u97 97) u100 100),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z4025⟩⟩,⟨⟨(R u70 Z271 70),(R u70 Z1102 70),(R (R Z2191 u44 44) u59 59),Z3568⟩,⟨Z466,Z1322,(R (R Z2432 u112 112) u127 127),Z3791⟩,⟨(R u6 Z653 6),(R Z1528 u96 96),(R Z2721 u61 61),Z3947⟩,⟨Z896,(R (R (R u36 Z1821 36) u40 40) u44 44),(R u128 (R u126 Z3198 126) 128),Z4068⟩⟩,⟨⟨(R u71 Z303 71),(R u71 Z1148 71),(R (R Z2271 u100 100) u112 112),Z3616⟩,⟨Z503,(R Z1374 u123 123),(R u57 Z2505 57),Z3837⟩,⟨(R u71 Z717 71),Z1572,(R u56 Z2756 56),Z3969⟩,⟨Z942,(R u6 Z1915 6),Z3325,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1032,(R u71 Z2003 71),Z3410⟩,⟨(R u1 Z379 1),(R u57 Z1234 57),(R u48 Z2342 48),Z3713⟩,⟨Z562,Z1456,Z2586,Z3901⟩,⟨(R u1 Z804 1),(R u1 Z1656 1),(R u56 Z2815 56),Z4003⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u6 Z1073 6),(R (R Z2138 u44 44) u58 58),Z3486⟩,⟨Z434,(R Z1292 u58 58),(R u48 Z2389 48),Z3763⟩,⟨Z616,(R u32 Z1484 32),Z2636,Z3925⟩,⟨Z854,(R u36 Z1749 36),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z4048⟩⟩,⟨⟨(R u70 Z275 70),(R u7 Z1113 7),Z2201,Z3574⟩,⟨Z473,(R Z1344 u59 59),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3806⟩,⟨(R u70 Z670 70),(R u32 Z1537 32),Z2732,Z3951⟩,⟨Z913,Z1852,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4076 u127 127)⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1155 71),(R Z2300 u61 61),Z3620⟩,⟨Z510,(R u32 Z1381 32),(R u121 Z2523 121),Z3854⟩,⟨(R u71 Z726 71),(R (R Z1585 u96 96) u127 127),(R u56 Z2766 56),Z3979⟩,⟨(R u84 Z987 84),(R u70 Z1941 70),Z3335,Z4126⟩⟩⟩,⟨⟨⟨Z35,Z1039,(R u57 Z2067 57),Z3427⟩,⟨(R u65 Z396 65),(R u121 Z1251 121),(R u126 Z2363 126),Z3719⟩,⟨Z577,Z1462,(R Z2592 u122 122),Z3907⟩,⟨Z814,Z1699,Z2844,(R Z4013 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1086 70),Z2158,Z3500⟩,⟨Z450,Z1301,Z2398,Z3778⟩,⟨Z625,(R u32 Z1493 32),(R Z2644 u123 123),Z3929⟩,⟨(R u84 Z873 84),Z1757,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4054⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1126 7),(R (R Z2217 u105 105) u123 123),Z3579⟩,⟨Z480,Z1350,Z2488,Z3827⟩,⟨(R u70 Z679 70),(R u32 Z1541 32),Z2745,Z3959⟩,⟨(R u84 Z925 84),(R Z1874 u5 5),(R (R Z3236 u59 59) u64 64),Z4083⟩⟩,⟨⟨Z315,(R u56 (R u32 Z1172 32) 56),Z2311,Z3656⟩,⟨Z521,(R u124 Z1405 124),(R Z2537 u97 97),Z3875⟩,⟨(R u71 Z732 71),(R u32 Z1595 32),(R u126 Z2787 126),Z3985⟩,⟨(R u84 Z999 84),(R u70 Z1951 70),Z3351,Z4134⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1051 u69 69),(R u57 Z2076 57),Z3436⟩,⟨(R u65 Z408 65),(R u121 Z1258 121),(R Z2377 u112 112),Z3735⟩,⟨Z586,(R Z1476 u125 125),(R (R Z2615 u52 52) u59 59),Z3911⟩,⟨(R u65 Z828 65),(R u36 Z1707 36),(R Z2855 u120 120),Z4018⟩⟩,⟨⟨(R u6 Z255 6),(R u70 Z1095 70),(R (R Z2167 u105 105) u122 122),Z3524⟩,⟨Z457,(R Z1318 u122 122),Z2421,Z3784⟩,⟨(R u6 Z638 6),(R u126 Z1516 126),(R u84 Z2677 84),Z3940⟩,⟨(R u84 Z882 84),(R (R Z1794 u97 97) u100 100),(R u128 (R u124 Z3096 124) 128),(R Z4062 u127 127)⟩⟩,⟨⟨(R u7 Z287 7),(R u71 Z1139 71),(R u124 Z2252 124),Z3596⟩,⟨Z493,(R Z1370 u123 123),(R u57 Z2497 57),Z3831⟩,⟨(R u7 Z701 7),Z1549,(R Z2751 u125 125),Z3965⟩,⟨(R u84 Z931 84),(R (R Z1900 u69 69) u97 97),Z3319,Z4113⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1216,(R Z2326 u125 125),Z3665⟩,⟨Z527,(R u124 (R u84 Z1416 84) 124),(R (R Z2563 u52 52) u58 58),Z3883⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R u32 Z1610 32) u64 64),(R Z2802 u120 120),Z3993⟩,⟨(R u84 Z1003 84),(R u7 Z1976 7),Z3373,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1025 u5 5),(R u71 Z1999 71),Z3384⟩,⟨(R u1 Z370 1),(R u57 Z1229 57),(R u48 Z2331 48),Z3708⟩,⟨(R Z552 u44 44),(R Z1451 u61 61),Z2573,Z3897⟩,⟨Z792,(R u1 Z1647 1),(R u56 Z2812 56),Z3998⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u6 Z1063 6),Z2086,Z3445⟩,⟨Z428,Z1272,(R u48 Z2386 48),Z3760⟩,⟨(R Z602 u5 5),Z1481,Z2626,Z3920⟩,⟨(R u65 Z837 65),(R (R Z1743 u97 97) u100 100),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4026⟩⟩,⟨⟨(R u70 Z272 70),(R u70 Z1103 70),(R (R Z2193 u44 44) u59 59),Z3569⟩,⟨Z468,Z1330,(R (R Z2433 u112 112) u127 127),Z3792⟩,⟨(R u70 Z664 70),Z1534,(R Z2722 u61 61),Z3948⟩,⟨Z898,(R (R (R u36 Z1823 36) u44 44) u52 52),(R u128 (R u126 Z3199 126) 128),Z4070⟩⟩,⟨⟨(R u71 Z308 71),(R u71 Z1150 71),Z2276,Z3617⟩,⟨Z504,Z1375,(R u57 Z2506 57),Z3839⟩,⟨(R u71 Z720 71),(R (R Z1582 u96 96) u127 127),(R u56 Z2757 56),Z3970⟩,⟨Z950,(R u6 Z1925 6),Z3327,(R Z4122 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1034,(R u71 Z2004 71),Z3417⟩,⟨(R u1 Z385 1),(R u57 Z1235 57),Z2360,Z3715⟩,⟨Z574,Z1457,(R Z2588 u122 122),Z3902⟩,⟨(R u1 Z806 1),(R u1 Z1659 1),Z2817,Z4004⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u6 Z1074 6),(R (R Z2140 u44 44) u58 58),Z3488⟩,⟨Z437,(R Z1293 u58 58),(R u48 Z2390 48),Z3764⟩,⟨Z618,Z1486,Z2639,Z3926⟩,⟨Z863,(R u36 Z1751 36),(R u57 Z2926 57),Z4049⟩⟩,⟨⟨(R u70 Z276 70),(R u7 Z1116 7),Z2203,Z3575⟩,⟨Z474,(R Z1345 u59 59),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3817⟩,⟨(R u70 Z673 70),(R u32 Z1538 32),Z2733,Z3952⟩,⟨Z916,Z1860,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4079⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1156 71),(R Z2302 u61 61),Z3652⟩,⟨Z513,(R u32 Z1387 32),(R u121 Z2525 121),Z3861⟩,⟨(R u71 Z727 71),(R u32 Z1590 32),(R Z2778 u62 62),Z3980⟩,⟨(R u84 Z993 84),(R u70 Z1944 70),Z3337,Z4127⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1041,(R u57 Z2070 57),Z3432⟩,⟨(R u65 Z399 65),(R u121 Z1252 121),(R u126 Z2365 126),Z3721⟩,⟨Z578,Z1465,(R Z2593 u122 122),Z3908⟩,⟨(R u65 Z821 65),Z1701,Z2845,(R Z4014 u127 127)⟩⟩,⟨⟨Z141,(R u70 Z1089 70),Z2161,Z3505⟩,⟨Z451,Z1307,Z2399,Z3780⟩,⟨(R Z627 u69 69),Z1512,(R Z2645 u123 123),Z3930⟩,⟨(R u84 Z875 84),Z1760,(R u121 Z2943 121),Z4056⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u7 Z1127 7),(R (R Z2219 u105 105) u123 123),Z3589⟩,⟨Z481,Z1354,(R u57 Z2490 57),Z3828⟩,⟨Z686,(R u32 Z1543 32),(R Z2747 u125 125),Z3960⟩,⟨(R u84 Z926 84),(R Z1875 u5 5),(R (R Z3237 u59 59) u61 61),Z4084⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u56 (R u32 Z1178 32) 56),Z2317,Z3658⟩,⟨Z522,(R u124 (R u84 Z1410 84) 124),Z2541,Z3880⟩,⟨Z735,(R u32 Z1601 32),(R u126 Z2788 126),Z3986⟩,⟨(R u84 Z1000 84),Z1952,Z3352,Z4135⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1053 u69 69),(R u57 Z2078 57),Z3437⟩,⟨(R u65 Z411 65),(R u121 Z1260 121),Z2382,Z3737⟩,⟨Z590,(R Z1477 u125 125),(R (R Z2616 u52 52) u59 59),Z3912⟩,⟨(R u65 Z830 65),Z1710,(R (R Z2856 u120 120) u127 127),Z4021⟩⟩,⟨⟨(R u6 Z256 6),(R u70 Z1097 70),(R (R Z2168 u105 105) u122 122),Z3563⟩,⟨Z459,(R Z1319 u122 122),(R (R Z2429 u112 112) u127 127),Z3786⟩,⟨(R u6 Z644 6),(R u126 Z1517 126),(R u124 (R u84 Z2682 84) 124),Z3942⟩,⟨(R u84 Z884 84),(R (R Z1795 u97 97) u100 100),(R u128 (R u124 Z3097 124) 128),Z4063⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u71 Z1142 71),Z2253,Z3613⟩,⟨Z495,(R Z1371 u123 123),(R u57 Z2499 57),Z3832⟩,⟨(R u7 Z706 7),Z1550,(R Z2752 u125 125),Z3966⟩,⟨(R u84 Z933 84),(R (R Z1901 u69 69) u97 97),Z3320,Z4114⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1220 57),(R (R Z2327 u105 105) u125 125),Z3666⟩,⟨Z528,(R u124 Z1417 124),(R (R Z2565 u52 52) u58 58),Z3884⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R u32 Z1611 32) u64 64),Z2806,Z3994⟩,⟨Z1004,(R u7 Z1978 7),Z3375,(R Z4152 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1027 u5 5),(R u71 Z2000 71),Z3385⟩,⟨(R u1 Z373 1),(R u57 Z1231 57),(R u48 Z2333 48),Z3710⟩,⟨(R Z553 u44 44),(R Z1453 u61 61),Z2574,Z3898⟩,⟨(R u1 Z795 1),(R u1 Z1650 1),(R u56 Z2813 56),Z4001⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u6 Z1069 6),Z2117,Z3446⟩,⟨Z431,Z1283,(R u48 Z2387 48),Z3761⟩,⟨Z612,(R u32 Z1482 32),Z2630,Z3921⟩,⟨Z840,Z1746,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z4027⟩⟩,⟨⟨(R u70 Z273 70),Z1105,(R (R Z2194 u44 44) u59 59),Z3570⟩,⟨Z469,Z1336,(R u48 Z2439 48),Z3801⟩,⟨(R u70 Z667 70),(R u32 Z1535 32),(R Z2726 u61 61),Z3949⟩,⟨Z909,(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),(R u128 (R u126 Z3200 126) 128),Z4071⟩⟩,⟨⟨(R u71 Z309 71),(R u71 Z1152 71),(R Z2297 u61 61),Z3618⟩,⟨Z506,(R u32 Z1376 32),(R u121 Z2516 121),Z3840⟩,⟨(R u71 Z721 71),(R (R Z1583 u96 96) u127 127),Z2759,(R Z3977 u127 127)⟩,⟨(R u84 Z979 84),(R u70 Z1938 70),Z3331,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1035,Z2005,Z3424⟩,⟨(R u1 Z386 1),(R u121 Z1246 121),(R u126 Z2361 126),Z3716⟩,⟨Z575,Z1459,(R Z2589 u122 122),Z3903⟩,⟨(R u1 Z808 1),Z1693,Z2823,Z4005⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u6 Z1076 6),(R (R Z2141 u44 44) u58 58),Z3491⟩,⟨Z440,(R Z1294 u58 58),(R u48 Z2392 48),Z3775⟩,⟨Z619,Z1487,(R Z2641 u123 123),Z3927⟩,⟨(R Z866 u20 20),(R u36 Z1752 36),(R u57 Z2927 57),Z4052⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1120 7),Z2205,Z3577⟩,⟨Z477,(R Z1346 u59 59),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3823⟩,⟨(R u70 Z676 70),(R u32 Z1539 32),Z2736,Z3957⟩,⟨(R Z919 u20 20),Z1866,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4080⟩⟩,⟨⟨(R u71 Z313 71),Z1158,Z2304,Z3653⟩,⟨Z516,(R u84 Z1403 84),(R u121 Z2529 121),Z3866⟩,⟨(R u71 Z729 71),(R u32 Z1592 32),(R u126 Z2784 126),Z3983⟩,⟨(R u84 Z996 84),(R u70 Z1949 70),Z3339,(R Z4131 u127 127)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1045,(R u57 Z2072 57),Z3433⟩,⟨(R u65 Z402 65),(R u121 Z1255 121),(R u126 Z2372 126),Z3722⟩,⟨Z579,Z1466,Z2594,Z3909⟩,⟨(R u65 Z824 65),(R u36 Z1704 36),(R (R Z2853 u120 120) u127 127),Z4016⟩⟩,⟨⟨(R Z162 u20 20),(R u70 Z1091 70),(R (R Z2164 u105 105) u122 122),Z3521⟩,⟨Z453,Z1312,Z2401,Z3782⟩,⟨(R Z628 u69 69),Z1513,(R Z2646 u123 123),(R Z3937 u127 127)⟩,⟨Z878,Z1763,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4057⟩⟩,⟨⟨(R u7 Z285 7),(R u7 Z1129 7),(R (R Z2220 u105 105) u123 123),Z3591⟩,⟨Z484,Z1360,(R u57 Z2493 57),Z3829⟩,⟨(R u7 Z688 7),(R u32 Z1544 32),(R Z2748 u125 125),Z3961⟩,⟨(R u84 Z928 84),Z1886,Z3317,Z4085⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u84 Z1190 84),(R (R Z2323 u105 105) u125 125),Z3660⟩,⟨Z525,(R u124 Z1411 124),Z2548,Z3881⟩,⟨Z739,(R u32 Z1604 32),(R u126 Z2796 126),Z3987⟩,⟨(R u84 Z1001 84),(R u7 Z1971 7),Z3353,(R Z4139 u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z1056 u69 69),(R u57 Z2080 57),Z3439⟩,⟨(R Z417 u105 105),(R u121 Z1261 121),(R u48 Z2383 48),Z3756⟩,⟨Z596,(R Z1478 u125 125),(R (R Z2618 u52 52) u59 59),Z3917⟩,⟨(R u65 Z832 65),Z1736,(R (R Z2857 u120 120) u127 127),Z4022⟩⟩,⟨⟨(R u6 Z257 6),(R u70 Z1099 70),Z2170,Z3564⟩,⟨Z460,(R Z1320 u122 122),(R Z2430 u112 112),Z3787⟩,⟨(R u6 Z648 6),(R u126 Z1525 126),(R u124 (R u84 Z2688 84) 124),Z3943⟩,⟨(R u84 Z886 84),(R (R Z1796 u97 97) u100 100),(R u124 Z3098 124),Z4066⟩⟩,⟨⟨(R u71 Z301 71),(R u71 Z1144 71),(R u124 Z2259 124),Z3614⟩,⟨Z496,(R Z1372 u123 123),(R u57 Z2502 57),Z3833⟩,⟨Z709,Z1553,Z2753,Z3967⟩,⟨Z935,Z1905,Z3321,Z4116⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1223 57),(R (R Z2328 u105 105) u125 125),Z3670⟩,⟨Z529,(R u124 (R u84 Z1421 84) 124),(R Z2566 u58 58),Z3885⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R u32 Z1612 32) u64 64),(R u56 Z2807 56),Z3995⟩,⟨Z1013,(R u71 Z1991 71),Z3376,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1028 u5 5),(R u71 Z2002 71),Z3388⟩,⟨(R u1 Z376 1),(R u57 Z1232 57),(R u48 Z2340 48),Z3712⟩,⟨Z556,(R Z1454 u61 61),Z2579,Z3900⟩,⟨(R u1 Z802 1),(R u1 Z1655 1),(R u56 Z2814 56),Z4002⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u6 Z1071 6),Z2126,Z3467⟩,⟨Z433,(R Z1291 u58 58),(R u48 Z2388 48),Z3762⟩,⟨Z613,(R u32 Z1483 32),Z2632,Z3922⟩,⟨Z845,(R u36 Z1748 36),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),(R Z4031 u127 127)⟩⟩,⟨⟨(R u70 Z274 70),Z1110,(R (R Z2195 u44 44) u59 59),Z3572⟩,⟨Z472,Z1339,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3803⟩,⟨(R u70 Z668 70),(R u32 Z1536 32),Z2729,Z3950⟩,⟨Z911,(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4072⟩⟩,⟨⟨(R u71 Z310 71),(R u71 Z1153 71),(R Z2299 u61 61),Z3619⟩,⟨Z507,Z1378,(R u121 Z2519 121),Z3841⟩,⟨(R u71 Z723 71),(R (R Z1584 u96 96) u127 127),(R u56 Z2765 56),(R Z3978 u127 127)⟩,⟨(R u84 Z981 84),(R u70 Z1940 70),Z3333,Z4125⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1037,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3425⟩,⟨Z391,(R u121 Z1249 121),Z2362,Z3718⟩,⟨Z576,Z1460,(R Z2591 u122 122),Z3904⟩,⟨(R u1 Z811 1),Z1698,Z2824,Z4006⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u6 Z1077 6),(R (R Z2143 u44 44) u58 58),Z3498⟩,⟨Z443,(R Z1295 u58 58),Z2394,Z3776⟩,⟨Z622,(R u32 Z1492 32),(R Z2642 u123 123),Z3928⟩,⟨(R Z868 u20 20),(R u36 Z1754 36),(R u57 Z2928 57),Z4053⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1122 7),Z2214,Z3578⟩,⟨Z478,(R Z1347 u59 59),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3826⟩,⟨(R u70 Z677 70),(R u32 Z1540 32),Z2739,Z3958⟩,⟨(R Z921 u20 20),Z1869,(R (R Z3235 u61 61) u64 64),Z4081⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1163,Z2306,Z3654⟩,⟨Z519,Z1404,(R u121 Z2532 121),Z3868⟩,⟨(R u71 Z730 71),(R u32 Z1593 32),Z2785,Z3984⟩,⟨(R u84 Z998 84),(R u70 Z1950 70),Z3341,Z4133⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1048,(R u57 Z2074 57),Z3434⟩,⟨(R u65 Z405 65),(R u121 Z1257 121),(R u126 Z2374 126),Z3724⟩,⟨Z580,Z1468,Z2613,Z3910⟩,⟨(R u65 Z826 65),(R u36 Z1705 36),(R (R Z2854 u120 120) u127 127),Z4017⟩⟩,⟨⟨(R Z189 u100 100),(R u70 Z1093 70),(R (R Z2166 u105 105) u122 122),Z3522⟩,⟨Z454,(R Z1317 u122 122),Z2419,Z3783⟩,⟨(R Z631 u69 69),(R u126 Z1514 126),(R u124 Z2675 124),(R Z3938 u127 127)⟩,⟨Z880,Z1789,(R u128 (R u124 Z3095 124) 128),Z4058⟩⟩,⟨⟨(R u7 Z286 7),(R u7 Z1130 7),(R (R Z2222 u105 105) u123 123),Z3593⟩,⟨Z490,Z1365,(R u57 Z2496 57),Z3830⟩,⟨(R u7 Z697 7),Z1547,(R Z2750 u125 125),Z3962⟩,⟨(R u84 Z929 84),Z1892,Z3318,(R Z4089 u127 127)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1213 u96 96) u120 120),(R (R Z2325 u105 105) u125 125),Z3663⟩,⟨Z526,(R u84 Z1415 84),(R (R Z2562 u52 52) u58 58),Z3882⟩,⟨(R u32 Z745 32),(R (R u32 Z1609 32) u64 64),(R u126 Z2797 126),Z3988⟩,⟨(R u84 Z1002 84),(R u7 Z1973 7),Z3372,Z4147⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1057,(R u57 Z2081 57),Z3441⟩,⟨Z421,Z1263,(R u48 Z2384 48),Z3758⟩,⟨Z599,(R Z1479 u125 125),(R (R Z2619 u52 52) u59 59),Z3918⟩,⟨(R u65 Z834 65),(R (R Z1741 u97 97) u100 100),(R u56 Z2863 56),Z4023⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u70 Z1100 70),Z2188,Z3566⟩,⟨Z463,(R Z1321 u122 122),(R (R Z2431 u112 112) u127 127),Z3789⟩,⟨(R u6 Z650 6),(R u126 Z1526 126),Z2700,Z3944⟩,⟨Z889,(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4067⟩⟩,⟨⟨(R u71 Z302 71),(R u71 Z1146 71),(R u124 Z2265 124),Z3615⟩,⟨Z500,(R Z1373 u123 123),(R u57 Z2503 57),Z3835⟩,⟨(R u71 Z714 71),Z1571,(R u56 Z2754 56),Z3968⟩,⟨Z939,(R u6 Z1912 6),Z3323,Z4117⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z1225 57),Z2329,Z3706⟩,⟨(R Z550 u44 44),Z1428,(R (R Z2567 u52 52) u58 58),Z3886⟩,⟨(R (R Z789 u96 96) u112 112),(R (R u32 Z1613 32) u64 64),(R u56 Z2808 56),Z3996⟩,⟨Z1019,(R u71 Z1993 71),Z3380,(R Z4157 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821668 ok1821668)
