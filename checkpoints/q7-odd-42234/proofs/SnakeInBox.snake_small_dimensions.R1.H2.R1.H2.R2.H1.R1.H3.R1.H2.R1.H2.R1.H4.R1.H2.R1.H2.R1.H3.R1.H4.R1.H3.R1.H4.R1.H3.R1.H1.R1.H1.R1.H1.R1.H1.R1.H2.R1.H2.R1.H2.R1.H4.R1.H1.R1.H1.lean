import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2465319 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 1753223) (lf 29140078338083) (lf 29140078338083)) (lf 4228341791) (lf 1859683)) (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 131952670539816) (lf 58827831894059) (lf 58827831894059)) (lf 8412670172895966150788) (lf 13355938164705535475754)) (node (node (lf 7822230218758660702340) (lf 3227987) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719401) (lf 136355548954736) (lf 3288719401) (lf 3288719401)) (lf 5302214727) (lf 62129856929871)) (node (node (lf 499741) (lf 3391869) (lf 499741) (lf 499741)) (lf 1396149972701069334) (lf 136903762026649) (lf 17114783959))) (node (node (node (lf 1597603) (lf 3260681) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 10201735192) (lf 125906229469349) (lf 125906229469349)) (lf 105015844126878) (lf 1876069)) (node (node (lf 270353) (lf 3506485) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 116560715481146) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1477224663142154308) (lf 1062978719843958954)) (node (node (lf 1253401) (lf 3490145) (lf 1253401) (lf 1253401)) (lf 434227) (lf 16040845519) (lf 132507192090831)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 14899962058) (lf 141303956054201))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 96218610196643) (lf 15302008932) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 130307766132901)) (node (node (lf 82814444134824463330082835) (lf 3408193) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 16912449608) (lf 12684992683) (lf 12684992683)) (lf 129206375243971) (lf 68727060930605)) (node (node (lf 7969822186296669536392) (lf 3391851) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834789) (lf 6107603027) (lf 1657386792662171696)) (node (node (lf 2214846489) (lf 1753221) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 1024085) (lf 69826438225983))) (node (node (node (lf 630813) (lf 3277083) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 14362542104) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 136905372803301)) (node (node (lf 46732801155093) (lf 3342663) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 17047404670) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 139104396091621)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 118761551593620) (lf 9445818464107210014928)) (node (node (lf 3422904355) (lf 1187847) (lf 3422904355) (lf 3422904355)) (lf 95509714816837451367415836) (lf 140202699612375) (lf 1153061708850118878)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 15301927012) (lf 55528894308389) (lf 55528894308389)) (lf 1040447) (lf 6778806307)) (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 102266661453876) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 4899528771) (lf 131407546245323)) (node (node (lf 1677910035) (lf 3391829) (lf 1677910035) (lf 1677910035)) (node (lf 62125695672361) (lf 139654620758136) (lf 62125695672361) (lf 62125695672361)) (lf 7449731143) (lf 7584210991)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 1794139) (lf 3080313))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 12080783412) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139650795946142) (lf 1603340847750594628)) (node (node (lf 1319057) (lf 3424567) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 1477224663142137864) (lf 68727060930667)) (node (node (lf 1261021641035644936) (lf 3391845) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 483379) (lf 5436465225) (lf 140203773485263)) (node (node (lf 10805829787) (lf 10201636888) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 14698496154) (lf 1153058410315055288))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 16107315312) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 1062977070778040484)) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 125358553464916) (lf 15906250925) (lf 15906250925)) (lf 129207314800843) (lf 110016824881924623630434348)) (node (node (lf 32437673631771) (lf 3195245) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125476) (lf 6107586579) (lf 141303419363565)) (node (node (lf 270365) (lf 15301910628) (lf 270365) (lf 270365)) (lf 8389107771) (lf 8389304397) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3457315) (lf 1417361) (lf 1417361)) (node (lf 128105521225897) (lf 131951596797976) (lf 128105521225897) (lf 128105521225897)) (lf 55531042054213) (lf 136355549880548)) (node (node (lf 83418980840616371454885892) (lf 3457353) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 14027432139) (lf 139104396091565)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571348) (lf 135804653084887) (lf 9445818464106941382832)) (node (node (lf 11476967587) (lf 10201653272) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 140202699579599) (lf 1148553160883421374)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 16107233392) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 7181459523)) (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 118211393151171) (lf 130307900137643)) (node (node (lf 87421443301523) (lf 3539285) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 14027448519) (lf 7449960527)) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (lf 136351858360472) (lf 6107586635) (lf 141303956300009))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 1187912) (lf 2751782947) (lf 2751782947)) (lf 4094042145) (lf 1603340847750348836)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 139650460008506) (lf 4094042157) (lf 4094042157)) (lf 58829979639883) (lf 59930565189709)) (node (node (lf 119307280507029) (lf 3539301) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 62127843418185) (lf 1080995317913600174)) (node (node (lf 10671579287) (lf 12080685108) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 1024091) (lf 208915598770236))) (node (node (node (lf 79791760605864921497911300) (lf 3408153) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 16912621692) (lf 26940786647049) (lf 26940786647049)) (lf 13356277955) (lf 7449894951)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 138552693194836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398212802) (lf 139104396091627)) (node (node (lf 10404224882845128286226) (lf 3342703) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136010772) (lf 5704933397) (lf 132507192074449)) (node (node (lf 88521156264080) (lf 16107217008) (lf 88521156264080) (lf 88521156264080)) (lf 68723570860077) (lf 6376087631) (lf 141304358953183))) (node (node (node (lf 1679493) (lf 3227941) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 98967321215016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681115943859833552900) (lf 136355549880488)) (node (node (lf 117108525670547) (lf 3195211) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 15906513101) (lf 9298240007368016167084)) (node (node (lf 1946378261) (lf 3424633) (lf 1946378261) (lf 1946378261)) (lf 4228276263) (lf 1108007568621101254) (lf 679987)) (node (node (lf 12013854883) (lf 12080701492) (lf 12013854883) (lf 12013854883)) (lf 851282596235411612) (lf 1144036915530088606) (lf 141304224751857)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 16912539772) (lf 125905692565667) (lf 125905692565667)) (lf 8523341871) (lf 15369789603)) (node (node (lf 1695919) (lf 3375413) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 136351522422836) (lf 129205167055019) (lf 129205167055019)) (lf 44535120453701) (lf 129207851638955)) (node (node (lf 711652314142883974) (lf 3375457) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 14966972619) (lf 8523735119)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 52232909905947) (lf 136905775456441))) (node (node (node (lf 73735) (lf 3293455) (lf 73735) (lf 73735)) (node (lf 335911) (lf 1753233) (lf 335911) (lf 335911)) (lf 1441185969645944864) (lf 130307497681093)) (node (node (lf 1812127763) (lf 3178813) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 15301640264) (lf 7315365933) (lf 7315365933)) (lf 113813212455107) (lf 68727060930661)) (node (node (lf 119309428007061) (lf 3457383) (lf 119309428007061) (lf 119309428007061)) (lf 12550824099) (lf 132505178595533) (lf 62129856946225)) (node (node (lf 14966579351) (lf 1089608) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 6107602973) (lf 17181941948))) (node (node (node (lf 237585) (lf 3522841) (lf 237585) (lf 237585)) (node (lf 1333091880732491784) (lf 98966247473176) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 15235342531) (lf 196819964149798)) (node (node (lf 46731190509587) (lf 3162439) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 15705227370) (lf 4228259887) (lf 4228259887)) (lf 630859) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (lf 103915996995749) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 3422855203) (lf 16912523388) (lf 3422855203) (lf 3422855203)) (lf 8389107757) (lf 8523603999) (lf 140204310388959))) (node (node (node (lf 918828892453732484) (lf 3424553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 14362673192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 59930565173291)) (node (node (lf 117110136316053) (lf 3490127) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (lf 5436465227) (lf 9298240007367613317292)) (node (node (lf 4093911069) (lf 3539321) (lf 4093911069) (lf 4093911069)) (lf 170428463464486) (lf 1108007568553853078) (lf 1859763)) (node (node (lf 8338730055520019054755) (lf 1105992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022027194524) (lf 778273) (lf 141304157634800))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 14630469639) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 827491)) (node (node (lf 647199) (lf 3195179) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 136350717116456) (lf 58827831861283) (lf 58827831861283)) (lf 1026937276964839556) (lf 13355929156955920744490)) (node (node (lf 7822230220957683957892) (lf 3277139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 138554572243056) (lf 62125695688745) (lf 62125695688745)) (lf 6375989323) (lf 62129856929839)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 136354006221012) (lf 139654621749462))) (node (node (node (lf 873787397950718084) (lf 3293449) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 11274616849) (lf 125906229502117) (lf 125906229502117)) (lf 139650796044462) (lf 59930162520101)) (node (node (lf 401425) (lf 3522869) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 14362820666) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 1071985919098699946)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 8781650092566125297862) (lf 132507192090799)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 122060489179290) (lf 136904835801273))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 92370185240710) (lf 15704342545) (lf 92370185240710) (lf 92370185240710)) (lf 5033730115) (lf 128108474179749)) (node (node (lf 10134659219) (lf 3440961) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 17046683720) (lf 15906218155) (lf 15906218155)) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 3441003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 5704933443) (lf 1657386792661942320)) (node (node (lf 2214846489) (lf 14630469637) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 696349) (lf 210015244632158))) (node (node (node (lf 630829) (lf 3359007) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 119856968712216) (lf 128104447402121) (lf 128104447402121)) (lf 55530505150531) (lf 132506789388457)) (node (node (lf 46732801187861) (lf 3375433) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (lf 630853) (lf 132507057823949)) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 14295793812) (lf 9445818464107210014896)) (node (node (lf 6644129827) (lf 1105937) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 122610245099679) (lf 1153061708850118846)))) (node (node (node (node (lf 548883) (lf 3326211) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 15704342535) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 876643)) (node (node (lf 1433745) (lf 3326251) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 12080185396) (lf 102816082665643) (lf 102816082665643)) (lf 5302198343) (lf 131407546245291)) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (node (lf 7583703085) (lf 139654889193596) (lf 7583703085) (lf 7583703085)) (lf 7449862223) (lf 69826572574799)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 101716906541208) (lf 6376087635) (lf 3080313))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 12482723857) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228358193) (lf 1603340847750594596)) (node (node (lf 1450129) (lf 3473719) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 131953878499386) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 62129722712141)) (node (node (lf 1261025489527685128) (lf 3424613) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 417827) (lf 62127843434569) (lf 140203773485231)) (node (node (lf 10805829783) (lf 11274616837) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 122060489179290) (lf 1121531562716496056))) (node (node (node (lf 40134926082057) (lf 3227927) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 16643981329) (lf 26940786663461) (lf 26940786663461)) (lf 5570617411) (lf 1044961022799544484)) (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 128657088397396) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 110016824868412175078228012)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136125460) (lf 12470404363979179180050) (lf 132507192107217)) (node (node (lf 270361) (lf 15704342533) (lf 270361) (lf 270361)) (lf 33539064504365) (lf 8389304349) (lf 1720444884026638398))) (node (node (node (lf 1679505) (lf 3522851) (lf 1679505) (lf 1679505)) (node (lf 128104984289417) (lf 136349643374616) (lf 128104984289417) (lf 128104984289417)) (lf 55531042086981) (lf 1117024664621449384)) (node (node (lf 99516071190675) (lf 3490121) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 13758980293) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 3252619) (lf 981886983952621714) (lf 981886983952621714)) (lf 828761849185206420) (lf 122610110881943) (lf 9445818463007429755056)) (node (node (lf 12013838499) (lf 11274616839) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 140202699579551) (lf 141304359002361)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 8523341883) (lf 7181459491)) (node (node (lf 1695879) (lf 3244337) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 125356405981236) (lf 129205167038635) (lf 129205167038635)) (lf 113263053914246) (lf 131407411962059)) (node (node (lf 118207768879251) (lf 3391835) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849709) (lf 14966989007) (lf 7449960495)) (node (node (lf 2214846491) (lf 3473791) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 6107586587) (lf 141303956299993))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 2751782947) (lf 14227767313) (lf 2751782947) (lf 2751782947)) (lf 1441185969645944864) (lf 130307766132963)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 14227767368) (lf 7315267629) (lf 7315267629)) (lf 58829979607107) (lf 59930565189677)) (node (node (lf 119307280507017) (lf 3359079) (lf 119307280507017) (lf 119307280507017)) (lf 12550840499) (lf 7583965261) (lf 1144046262788145326)) (node (node (lf 12819095707) (lf 12482723845) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 745501) (lf 141304224653501))) (node (node (node (lf 6198790635083801870468) (lf 3424537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333091880732508196) (lf 17046683665) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 13624713411) (lf 6644359207)) (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 132507057873101)) (node (node (lf 10404368998033204142098) (lf 3375473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 46734814781461) (lf 132507192074417)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 8523604059) (lf 141304358953151))) (node (node (node (lf 1417373) (lf 3309861) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747289283) (lf 1925227)) (node (node (lf 117110136283283) (lf 3244363) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (lf 4228276247) (lf 999917878962077846) (lf 203416228479026)) (node (node (lf 15235080355) (lf 12482723847) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913260) (lf 1144036915530023070) (lf 141304291885304)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (lf 8523341855) (lf 15772442819)) (node (node (lf 927837191354318982) (lf 3391797) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 138550545711156) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 1071986469458690250)) (node (node (lf 963853893275631750) (lf 3408225) (lf 963853893275631750) (lf 963853893275631750)) (lf 1080961229026328720) (lf 16040714443) (lf 8523735087)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 50033349713947) (lf 136905775325369))) (node (node (node (lf 188423) (lf 3326223) (lf 188423) (lf 188423)) (node (lf 3154436131) (lf 14630469649) (lf 3154436131) (lf 3154436131)) (lf 175926021586976) (lf 130307497681061)) (node (node (lf 3422740499) (lf 3277117) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 15704342600) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120410416455883) (lf 62129722662989)) (node (node (lf 6789122479188201341064) (lf 3506535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824083) (lf 114912791199888) (lf 62129856716849)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 8389353549) (lf 16980476092))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 102264782405656) (lf 101716168335525) (lf 101716168335525)) (lf 15235375299) (lf 196819158614054)) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 16107880560) (lf 7449485359) (lf 7449485359)) (lf 7315497035) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 3482023) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995733) (lf 14497259716) (lf 141303419314385)) (node (node (lf 6644080675) (lf 17046683653) (lf 6644080675) (lf 6644080675)) (lf 8389107741) (lf 69825364451407) (lf 140204310388927))) (node (node (node (lf 253969) (lf 3457321) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 954875284410613892) (lf 59930564976683)) (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 5436465223) (lf 1957999)) (node (node (lf 270365) (lf 3187075) (lf 270365) (lf 270365)) (lf 170428463464470) (lf 136903762043093) (lf 16510632114)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 6376005665) (lf 3162371))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 14630838362) (lf 29140078370853) (lf 29140078370853)) (lf 516143) (lf 7181475939)) (node (node (lf 647215) (lf 3244331) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 13355938164155175485482)) (node (node (lf 7822230220957885309060) (lf 3342675) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703087) (lf 139654083887216) (lf 7583703087) (lf 7583703087)) (lf 7449731147) (lf 8523751535)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 136354006220952) (lf 2039929))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 11275477032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139650796044446) (lf 55531981545509)) (node (node (lf 663569) (lf 3359031) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 119859250413626) (lf 1417261) (lf 1417261)) (lf 1477220814650114056) (lf 1941613)) (node (node (lf 13745439023113) (lf 3539297) (lf 13745439023113) (lf 13745439023113)) (lf 3557187619) (lf 1712209) (lf 140203907735759)) (node (node (lf 6375858207) (lf 1187973) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 14899962010) (lf 1153058410315186392))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 95668787273862) (lf 15704662122) (lf 95668787273862) (lf 95668787273862)) (lf 5570601027) (lf 130307497435301)) (node (node (lf 10403094675) (lf 3473729) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 14363033684) (lf 11879686309) (lf 11879686309)) (lf 120410416439491) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 3457387) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 5704933395) (lf 1657386792527724592)) (node (node (lf 270367) (lf 14630821978) (lf 270367) (lf 270367)) (lf 4094124077) (lf 1024077) (lf 210015244632126))) (node (node (node (lf 9887797121271134814212) (lf 3359011) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 125354526933016) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 136904835899561)) (node (node (lf 83417800140907063963435012) (lf 3408201) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 128657491050586) (lf 7449468967) (lf 7449468967)) (lf 7315497029) (lf 132507057823917)) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 87650737709102135901454371) (lf 1187975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 140202699612367) (lf 1153061708849987774)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 15704580202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 811075)) (node (node (lf 1695889) (lf 3391789) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 5302181955) (lf 130307900334283)) (node (node (lf 2080563219) (lf 3473749) (lf 2080563219) (lf 2080563219)) (lf 7583703081) (lf 100949364644900102929465414) (lf 69826572574767)) (node (node (lf 12684861589) (lf 3383707) (lf 12684861589) (lf 12684861589)) (lf 136351858458792) (lf 6376087627) (lf 3080313))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 12483436602) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228358177) (lf 1603336999258325028)) (node (node (lf 1712273) (lf 3506487) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 58829979623499) (lf 62129722712109)) (node (node (lf 1261025489527668744) (lf 3457381) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 417811) (lf 7583965263) (lf 1144046262788374734)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 745557) (lf 2072701))) (node (node (node (lf 79790579942186610048679940) (lf 3277079) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 16644186232) (lf 22542605918217) (lf 22542605918217)) (lf 6644359235) (lf 1062975421309026468)) (node (node (lf 12013756563) (lf 3424579) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 131955623329876) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 110016824881924623227781164)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 1387137825643986964) (lf 1744981) (lf 132507192107185)) (node (node (lf 88521290514576) (lf 15704563818) (lf 88521290514576) (lf 88521290514576)) (lf 33539064504349) (lf 12839492371139302883356) (lf 1720444884026638398))) (node (node (node (lf 1286277) (lf 3178789) (lf 1286277) (lf 1286277)) (node (lf 128105521160329) (lf 138548666662936) (lf 128105521160329) (lf 128105521160329)) (lf 97926090784102505085681668) (lf 131957033566376)) (node (node (lf 117108257235091) (lf 3539273) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (lf 15906480331) (lf 139104127590573)) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 119311441649815) (lf 811091)) (node (node (lf 15235063971) (lf 11275395112) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 1144036915530088654) (lf 141304359002353)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 15772459235)) (node (node (lf 1433759) (lf 3260721) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 128654940913716) (lf 102816082649251) (lf 102816082649251)) (lf 117661100425350) (lf 131407411962027)) (node (node (lf 118208171548823) (lf 3342685) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849705) (lf 16040730831) (lf 69826438324303)) (node (node (lf 2214846487) (lf 3506559) (lf 2214846487) (lf 2214846487)) (lf 33539064422427) (lf 6107521051) (lf 141303956299961))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 14228267092) (lf 3154452519) (lf 3154452519)) (lf 175926021685296) (lf 128108474425541)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 1753160) (lf 4094009381) (lf 4094009381)) (lf 12175256455500821782594) (lf 68726792478797)) (node (node (lf 119309428007063) (lf 3408231) (lf 119309428007063) (lf 119309428007063)) (lf 12148170915) (lf 7583965257) (lf 1144045712696787118)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 6107603021) (lf 17181941996))) (node (node (node (lf 684626317392527492) (lf 3473689) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333088032240467976) (lf 17046839422) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 15235326147) (lf 7449665575)) (node (node (lf 46730922074131) (lf 3293509) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 14631485530) (lf 3288719403) (lf 3288719403)) (lf 5436448843) (lf 132507057873069)) (node (node (lf 102815008792731) (lf 3408241) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740197) (lf 5704818709) (lf 141303419347177)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 6376087583) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3375401) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 11274879016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840311491) (lf 61030211084363)) (node (node (lf 99516339658901) (lf 3293515) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 1062963875027697860) (lf 9298240007368015970476)) (node (node (lf 237595) (lf 3473785) (lf 237595) (lf 237595)) (lf 3422871575) (lf 1108007568621101206) (lf 2023651)) (node (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (lf 1135011022429913244) (lf 1144036915261587614) (lf 141304291885296)))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 15772442787)) (node (node (lf 1187857) (lf 3424565) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 139650057355316) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453641) (lf 1071986469458690218)) (node (node (lf 963857191877664902) (lf 3440993) (lf 963857191877664902) (lf 963857191877664902)) (lf 1080961229026295952) (lf 14966972615) (lf 110621361578709332567638062)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 12765570287405265141786) (lf 141303956185305))) (node (node (node (lf 319495) (lf 3391763) (lf 319495) (lf 319495)) (node (lf 319523) (lf 14630920282) (lf 319523) (lf 319523)) (lf 175925887369248) (lf 125909316706469)) (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 16107044936) (lf 11879686315) (lf 11879686315)) (lf 129206509478091) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 3539303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 837768498751226002) (lf 131955422773392) (lf 62129722499121)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 8389353501) (lf 140754468831420))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 128104447402149) (lf 10201137176) (lf 128104447402149) (lf 128104447402149)) (lf 1017924579749298371) (lf 196819963920422)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 16644751480) (lf 3154468903) (lf 3154468903)) (lf 5436448837) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 3506545) (lf 120409073885339) (lf 120409073885339)) (lf 99517816152213) (lf 118761551593620) (lf 141303419314353)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 69825364451359) (lf 140204310257855))) (node (node (node (lf 385041) (lf 3506473) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 1026932878448541828) (lf 61030076801067)) (node (node (lf 6641530511650192507012) (lf 3162451) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 138554169589866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6376005711) (lf 7584211051)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 170427658059798) (lf 119311441764505) (lf 17114800375)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 516155) (lf 663585) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3293443) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 516127) (lf 6778806339)) (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 139649252048936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 43435608825923) (lf 131407546245347)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 138555109113976) (lf 3288703017) (lf 3288703017)) (lf 6375989319) (lf 7584211023)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 136354006204568) (lf 3080313))) (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 12080021521) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 59930162274341)) (node (node (lf 1187977) (lf 3408183) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 125356808634426) (lf 3288703019) (lf 3288703019)) (lf 1477224663142154248) (lf 62129722712165)) (node (node (lf 1261025489527685140) (lf 3375461) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187603) (lf 62127843434573) (lf 140203907735727)) (node (node (lf 86441664369572614550798358) (lf 10200743941) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559963) (lf 122060489179290) (lf 1153058410315186360))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 95668720124038) (lf 16107044881) (lf 95668720124038) (lf 95668720124038)) (lf 6644342851) (lf 1062977070778040516)) (node (node (lf 12013707411) (lf 3506497) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 119860995244116) (lf 12685025453) (lf 12685025453)) (lf 129206509461699) (lf 110016382146554406048989228)) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (lf 33538661720085) (lf 6107586627) (lf 132507192107241)) (node (node (lf 2214830105) (lf 15301640197) (lf 2214830105) (lf 2214830105)) (lf 4094124061) (lf 1024029) (lf 210015244501054))) (node (node (node (lf 1286289) (lf 3391779) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 128653061865496) (lf 128104447385737) (lf 128104447385737)) (lf 55530505183301) (lf 136905372803241)) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 131956025983066) (lf 7449600047) (lf 7449600047)) (lf 893005) (lf 139104396091597)) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571364) (lf 122610110881991) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 10200743943) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 140202699612319) (lf 1153061708313116862)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 16107044871) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 811043)) (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 14362771508) (lf 102815948431523) (lf 102815948431523)) (lf 12027628456416746422278) (lf 130307900334251)) (node (node (lf 10256524826167014998022) (lf 3490133) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 91882494582086001678942224) (lf 14027448523) (lf 8523735147)) (node (node (lf 846764701413228692) (lf 3408255) (lf 846764701413228692) (lf 846764701413228692)) (lf 136351858458776) (lf 6376087579) (lf 3080313))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 589841) (lf 1368103) (lf 1368103)) (lf 4228259873) (lf 13134568224772871192612)) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 58829174300739) (lf 68726792478821)) (node (node (lf 101715094462613) (lf 3506533) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 5436448841) (lf 1144046262788374702)) (node (node (lf 14966595743) (lf 12080021509) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 745549) (lf 8389500989))) (node (node (node (lf 79791760533807327459983364) (lf 3375385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 16912449553) (lf 26940786663433) (lf 26940786663433)) (lf 97322144410151951708749891) (lf 1062977070777794724)) (node (node (lf 801725406134829203) (lf 3178821) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906349229) (lf 136353669906516) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 132507057873125)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 5704933445) (lf 141303419363561)) (node (node (lf 88521290481808) (lf 16107044869) (lf 88521290481808) (lf 88521290481808)) (lf 68723570860085) (lf 1826911) (lf 141304358953199))) (node (node (node (lf 1417349) (lf 3195173) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 139648178307096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 136355080077480)) (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 14027432133) (lf 9298240007368016167116)) (node (node (lf 2214830107) (lf 3408249) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 135804653068439) (lf 811059)) (node (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 1004422578034032798) (lf 141304358969585)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 15369789635)) (node (node (lf 1695903) (lf 3309873) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 131953475846196) (lf 129204361715875) (lf 129204361715875)) (lf 117661570228358) (lf 131407411765419)) (node (node (lf 118208171532435) (lf 3318163) (lf 118208171532435) (lf 118208171532435)) (lf 132503030833321) (lf 13893198023) (lf 69826438324271)) (node (node (lf 4228128799) (lf 3539327) (lf 4228128799) (lf 4228128799)) (lf 32439015923739) (lf 52232909905995) (lf 136905775456473))) (node (node (node (lf 1105927) (lf 3260687) (lf 1105927) (lf 1105927)) (node (lf 3154452519) (lf 1753105) (lf 3154452519) (lf 3154452519)) (lf 175926021685280) (lf 128108474425509)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 14630469704) (lf 7315234853) (lf 7315234853)) (lf 12175328513094859710530) (lf 68726792478765)) (node (node (lf 119307280490633) (lf 3424615) (lf 119307280490633) (lf 119307280490633)) (lf 12148170899) (lf 101553901283135817486237712) (lf 1974385)) (node (node (lf 12819095703) (lf 589829) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 8389353557) (lf 140754468831420))) (node (node (node (lf 756683911430455428) (lf 3490073) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1333091880732508168) (lf 92369177608216) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 13624729795) (lf 196819964149830)) (node (node (lf 29139004465171) (lf 3342661) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 15302574180) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 139104127639781)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 101716973740181) (lf 1531270608053633044) (lf 132507057856721)) (node (node (lf 2885984291) (lf 16912449541) (lf 2885984291) (lf 2885984291)) (lf 8389107765) (lf 8523604047) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3408169) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377182403) (lf 61030211084331)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 2214830101) (lf 3506553) (lf 2214830101) (lf 2214830101)) (lf 4228177943) (lf 1108004270018969750) (lf 2023603)) (node (node (lf 15235113123) (lf 589831) (lf 15235113123) (lf 15235113123)) (lf 1135011022429847708) (lf 778321) (lf 141304291852528)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 10200743953) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 1053967672365564066)) (node (node (lf 139273) (lf 3473717) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 12482838586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120437257) (lf 1071986469458493610)) (node (node (lf 963857191810515078) (lf 3473761) (lf 963857191810515078) (lf 963857191810515078)) (lf 1466419) (lf 16040714439) (lf 140203907735787)) (node (node (lf 6375596059) (lf 139269) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 122610245001371) (lf 141303956185273))) (node (node (node (lf 581639) (lf 3490067) (lf 581639) (lf 581639)) (node (lf 385063) (lf 15301640209) (lf 385063) (lf 385063)) (lf 1597507) (lf 130307766132933)) (node (node (lf 5570256915) (lf 3375425) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 16643981384) (lf 11611234469) (lf 11611234469)) (lf 120410282221763) (lf 68727060930637)) (node (node (lf 7969822190145161576596) (lf 3359083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 131955422757008) (lf 1657386792662171728)) (node (node (lf 1318945) (lf 1753093) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 696397) (lf 2089087))) (node (node (node (lf 368669) (lf 3244315) (lf 368669) (lf 368669)) (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (lf 1613893) (lf 1612349146315407398)) (node (node (lf 46731190542357) (lf 3293511) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 16913186940) (lf 4228243499) (lf 4228243499)) (lf 663629) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 3539313) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 14497259668) (lf 132506789224625)) (node (node (lf 3422871587) (lf 139271) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 122610245099727) (lf 140203773386943))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 58827026554915) (lf 128654135607336) (lf 58827026554915) (lf 58827026554915)) (lf 1026937276495052932) (lf 13355938164705535475786)) (node (node (lf 7822122132367603810436) (lf 3195219) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 7449747535) (lf 69826572574827)) (node (node (lf 237589) (lf 3375485) (lf 237589) (lf 237589)) (lf 170428463366166) (lf 136903762043033) (lf 16712130775)) (node (node (lf 55528088969251) (lf 1753095) (lf 55528088969251) (lf 55528088969251)) (lf 4228341807) (lf 193520355377184) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2465319 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x324e25189a70afe204c4d78107005600a4190834d113220644c5877f0aea173c62089db0fd6178464989d6988310243e34c098056009c11c8254902726fc3bf84a3134e0e1c2bf87a91026276c3f58caf192e275a43cc30d04b1204e4df877f0946269c1c3857f0f521eac0158027188210243f889cf102626ac186825910ea21e440c88111316230c3e385f90875204e3328813138e0ddc3018705181231da658cba5124d32be2bf8c6b81f2157a409c665138e31dc382892d0f8a204c4c94c418f7e32bc4d587f50056009c620866104aa31ac4e34caf8f7e32b633387f499570884331864899470fbc1f68ca2995318543bd4ca781e605940674be9805600a41908be8994b088433186150d9e1922651c6e700f1321e01680271921128e2518c86988710246214c8793a600a4013878b12ee205442b8c869077021c406883a99431cec2ff4c9f879e0e6a64cc5350bfd238e499898d11c532563bc869c97e731dc4e34bdf805a009c5ef44a3937e1dfc2518c950af626ec64c83fb08122fca64ec7710aad32662bd8c98993717f42544bf393b616b45f989c2992b041c64a89be993326ec0148027039604b44298811118610dc2e083c10f72275a64ac029004e32544098855190d32563bf8577090a00b401388e9094a26da251c9bf0efe041c25189db0fd6275c64a8b9d192f17044dd4c958bc2324e2d889c2894710242514c8d86420d32251c9bf0efe041c0168029004e32342bd89bb136e072c096885310aa2044409891d11d217044eb87f1139e14d42ff84a30b9e12142bc4c8d805a00a40138c8d13b61fbc4e781cb025a215440988e9136e324629a84a8991b26fc0838c8c991f173c2ff4c8d8efe00a401381cb025a213c40c898b0aea322e2e787c6991311442494c87839604b2635cc6b18ed32160b283be99071b8c03c487f902e21fa640c97310f131fe5e6892698fb1c643e14c7b8bae1f2a63cc8a5103221d412a4c77805a00ac5df4c598dce316263acb17113931ce3828c718c06195a637c6030cb531b630187050cb131ae62d887698d32f3448c4c6798be21425f8c7e317e21f92632c2f70135318e62f88c098c3175c2ff84ff0f85317e4c1889a98bb2fac3e14c5b930624a262cc6e900f1315e4bb8c559246215a629c77f173931465d887c4989f1c3c32f4c4d914a263445f4c4b902225c2624c97b10b5311e1e08436988b25c44b988c298871c143e24c418cce08e44d54c3f918630f640889710f1130ee0dd842898730f043dc4c3786660ee261ac08702a620cc42ec97d10b930ce0438833100221742e9815298631ae45d04c2f984e2262616c4cb0b5130ae38287c298531e2c5e787c6984f20644c587c6984b0f9c1dc4c2386ca1932610c98b1032254c3a04c1f92ea2d9432c487b902621ea60ec899131a258260dc5df183313242d54c178dda01e260ac96f1827260c4c04c118af61eaa607c57b0f5130362bd857698172cbc44c4c0992521964603c80f126930162e987c69807173c2ba4c01976609525ffc5e30af12ff659688a497f72dac1a44bf990322fde4c587c497eb20cc38d80869147205c4514bf38bc21f925f8c5eb0e4e026a5f7c80f17db25bc3c54beb979e1e2a5f4c78d12de2f9e4c1889b0699243e40a890e97cb12142bb4be3921e248c4504be1930624225efc5350e0a12a43e28bcd11c52f761c287aa97b70d345ecc62d17af2d4c44f4bd58e321f125e9c70517a31e3c3e28bcf92da2f364c6898a9797195c5e4cba512d92f1e5b6878c978b25c44b98956978717842bc4bc18916195a5dfc6030c592ef6474895b12e92eee1cc8bb9903222c25dbc323176b00ac014834c976721ec40989750f1923ae40a88ea976325cc4c848dd92d623725d7c60b0ee52eb6242865696d71e345b5889a97572184443c94f110d2ea619183cf06912e9e1908239069a196c44c8ba5931a24ca5d1c4690c592e86301862a973f15043b94b9d8af615d25cdc3211316264440c8811113222fc454834b086e048c1bd4b9985aa0a125cbc64b0c9213cc3728078972b192c32484f308f52e2628f8b8897270a6c3514b918c0a1a9c3404b8f8c0a1abc33f4b8d8c0a1abc58f867f171725fc49fc98d127d2e2617d809a970f1df43f787e0970b18143424b8389da0b0c03c4b8189da16a25bfc25316fb24cc5bdc98d10e92de627687b496ef0eac2d24b7585160eea5b9c41f083a026a5b8c6190ef52dbe39287ed0fc12db64948b6b930625ba5b4c3790cb22d9e4558b6592b624e25b1c34916c307ec3264b5f8f02107c2f587e896bb03441a64b5b87722d660dd85a496af05942d24b558c522d4e409892c96a308e41bc4b4f87721ddc3f14b4d8bce179404d4b4b901e226c1a549079032241a5a4c64d0c8e19941124b37801e082c59b4b4787d62ca25a2c69d0d460b3c2768078968720cc5a0c0651002209a59fc6fd0cb12cf63fd800e9677186c26586a09673003c59bc0650ff625ec4124b358f1a2cce1bc8b3192da2cbe4c688a4965b2064595c96d0f0d2ca636f86dd00f12c9e2648b258bca1682591c4130f892c8635c8b1f87ae1ec258ec23d047e2c6e00780870ffe25f44194b199066021a58bc81113092c563b9878912c226344b64b1388aa114c34d4b1181f21582587c167002201e2586c031018a06140b3808900f1) (ReplayFast.packedGroup 6 0x187c3bd48c9932e10dc40bc817119135264c58819124e18aa6a3c7350ed1351611c8a249a6b08e432c49078e1e195a407c3c101a20d841a88a2888672044495862a81ab291430281fb01aa203c42888a7118224d45f78a4d120e34d45128209145210cc1998d4506d510ce30281fb1a6a28941048a29145a10cc6a2c0d11472350e2bf8a31144235060e58cc4886707ec05480a706d60dbc18f83c107fa0dec1bc8107049604ec2198cc783962882483cbef149a035440788a7148a241c5148385144a331c5168d3f87fa34f61948b50998f331c51c4d3b962e344a663ca4501aa203c4538bef149a241c5148333070e28841c28a250f461e84472885103f618840558cef1462072c02584a9025a14d40688a4906da0f9c66349078f361e8c3d081fb0c0a02ac0538209144a0e241398a21045e0c841bc83fb081228e452a857b19de28d43f280e10bc228f42a08b9f0aae241c4b04d3988d2324269bc24b0e8134d605580a704de09e41178667167e292258bcb17125534ce29a873e9a6314d43a24bef97de0352693c70f0cb134561bc824b086922c6233862890b7173c2d048258396049a40ac3fd06f51ff605480a70112279407c836b02760cdc08f40d581aa289468a8a4d041228a41038929148a18144d0809d147220542be8d27146a1a9435786b10d4e1e345288a4912da20644c585ad0b86019441287bb0f6a1ff41e083e70fda216c5168a5506520ff462085d91161205668a80d514720e4440a49098d4a1eea42bc2390cb5205606a8a251a2a29340ff82071252291430289e1134202744848a510d5e18a422f8d27144234bc518804b08ce11842e3878f00ca25dc41288150ac61ff442b80d10ff604a4084800e9a5f170451a4d278afa347e5188cd71469242606a8a251a2a29341048a2903fe081c494890903f629144f089a1013a347c510857d146228d42348d1b1a4e0344696c5571a57170c694c5430a8a2ce2693c0a9014e04ec1b7836b020e0f9c18f8a2d07fa34963c68d2396620dea68fc0d5144a345452682091452188468f83c107ce28b40e58d218f1e25c440883fd118610da68fca4500d601a43dc87bb0de61e3c3f6896d14aa2fde40c870f08122fda68ec335066e008a68dc6050d6211ac3144d15925229143028d0b1a2934660958d17914a26344274d158c521a9435786a714a2343c5244d138d5e1ec2688c77d0ef5343e3f887b49a1b1fac3da4cef8af628c42348a3499cf18145a1c6a70c5123560e380dd024d1ffe4be87fe901b0724404cb43010d200644584b5101a23da26ec2b5055e10f206aca450c0a339c52486a70dfa035206cc8e309410356124892903f627844d080ab014e02743148d0b149a1e1c4b6897112ee206440888151266255c42b86590cae1cfc3a0822f03aa110426e849909f60abc13780d9145208341c1886d10de21cc51087fd1002202467787fb103a2354007805108da03540944d0b946211a444dcced1469036644d89e1134202743c3896d12e22064408893312ae195c39f844109ba126427d8d0b10021ffc41388d1001e0194236832701b206041a54d0b93c2236c2474cf186420dea673c1fb19e2339a684c6850d02136c25a4d038d5e2c7a678ca451a061e84526878712da20644c58d0714aa1fb45288cf11461341e3878cb699e31e84526878712ee205442b89711022230c4b6881912661cdc1248981125218144f089a1013a1abc3d8862919ae138c1ed83d908c228d40328cf1104a209c38987110ffa20044188891010e0c3c682c1c5080e10ea681c9810c0a02ac053826f04f208bc3ce874f149a1e1c4b68819126619643878a5514721fb43c08a510d5e16c43d88a3d07820f5c1e485e10b4a28a451687e907620d9a680c38504f1339e5228ce70d4a1abc67fc7b514a133f606e834a99cf24a4522860519ce18a2596cb2d1265339e522860503f628c42348a3519da293405580a70f1a25b44b88819102224cc48e8ce704de08bc32c865b0df61c3c24c8a55147215f43c08a210fc233ee2e781cb0bfd339e5228605146211a451a8ced149a1e344bb881510ae25b440c893308c2188405680ab00d601a467886fb0ece339c37b4cf5878610da673ccf50e1e29546738cf98f0228e267ac08b0112108467a8a2919ef0f9c3dc4cf5867e0e3c679c57d147133c632b86590936122c51c857d144233bc0e5812a99df27844d0809d0212042c58e4ced8af628e2675c32307860d22674c6a51741339e37d86fd0fc61fb45244ce58d4e335a671c82500c933861048ba299ab173c2e98cd499bf09cc5124cdd8042133a66dc787149933665188cd788d218a266ac5a114792cf63fe8b3c99a703841a54cd197de2602458c96111620e6c3b980bf02a5333e5eb862a8f93100c3e448ef92f623ba1fac45309d612021f9c3f500e60fca666c0cb0231332e27884ef0c8d332602180470af22802663c06900d602b437b876a998b012c0964cc395c215ec5694cc18afa15da65fc5cf188132f62ab8bef121123a64ad88e899771a943234cb993961abc4e34cb788121f1265ac3870f5132ce1c387a6995f2f344bf4c938e0a2fe2409c9d31926204c4df4c098e3e2e1a409c4a3134e15fc3bf87a90946269c40989af005600a41c489ab06420d3444d880f10ee3022649c9d3192626fa64bc98d124d)) (q (ReplayFast.packedGroup 6 0x36563f7892d0efe1f8c70785eb0bc2198433387571b2930366d28c0d13f936561fd83c108420bb43b386a50da239fc6c383211d2e2bbc5648ae314fa08e43058d95173d3a5e7418e2f8c0629d453d8b5514ed361e2bd855e96ab11a45aa8b9e8eaf1d5c3da492d8fde1dfc03380691c32360c6ad87b914820f0474b8a2d125a1f8c1f88d870f7124b63528a450c0a1fbc3bf87470f4e1e942bf8cef01aa2884518862f125224b44c1895b10ee227c7398a29070a38ba74bc7ef0f720f046ad86a51c3229046c18a450c0a1dfc1f38a291d2e1d1c3d2857b0afe33bc06a8a35144218bc07083211262228c1a54e979c32290405680ab0fde1da43338a2506423a0a749c09b16e617ac3f24b4d8fda356c3a3874d0d4a180c1e08b4d08d236943148927125a26344ad889f06960d2407081fb13d226a452b805504e608bc4524b4d9ab61c9c4dc89f918b2061c5a68e8d8b5a2ada741c2091d06371273cce8f1cf23a346ad8e7f0dce158c01a8c5907d63a4a74aca1501353a4e01a833f08fa007c01084551c753a460db85789d1f1df43c08adc9d1b0cfc3938725158a27f44de87810136356c2f58c590fca0fac745c1b71c7b38f42bc4e89803e008471d4e87830e16a2742c97b10612d565aa89669d072f5c1a44e8188a6133a658c657196218a273fc031031a31625a6cb4d0b49328e4e48ca3152539e63f687ef160d39de6ad87b91cee39e473d8c591cfb00c401a85629cf706341f7855f0af62a6273cc9c119462a3a73bca8d137a328a73ac7f90fc137564c18dd49ce70c8c1a44e7196ce0de2737c1fb174139963f58e649cdb1df43f787a49cd71a94734c30d0e8937c63018df09b3336643bd4e6788421fa2732c77d0fc124ae4b9845f125618a268ec9a513ca3472485c9731215398e4b9892a9cc32644429c97310a5380e70189929cbf08245d34e5d8d3216aa473c97311cd396e3b38e598df632da72bc60b0e1e34d272acbfd06fd394e454837a915f232c4574e5193221f12727c699077d393604480671c9703340b34e4987ae0d2a723c6030d72335a722c6fb0d39390e4d289e51a3a1dea720c78712e325c44b98991196d38fe5e787c29c7b124c00f802108b238ee19e877a9c73174c6d04e379c462312710c6671c4138d605680ab0df61d9c3688e338e1e29125d8c7730f862ec44b24e318f8e26444b9893718e538be512823900960952716c40919e138ae37d87c49c530ccc6544c93992625fa621c78712e225cc4c88c429c4f0c343a14e2593261d0c711c95b12b138866a286589c3f14d42504e11811602347084e1d8f0215c270dc3370ef5386637080ad01561fc470bc6610ed538562e98c5c9c271e3c4ba895b127234d2708c6150e61383e3c087e09c1b0fec5e94e0b810e20cc4be830b104e0192704c6a71ac92fbe52286a717de3592703c76f06f120d641a808697972f2c3c34e05861a2892701c95b1272195a700c6e11aa937fe37d87669bfb0c846924921924624826fdc08913ca03e407981189bf31a9c3154b8b97161a026fbc221072137d6083837a9be7132c59d83b50b5537c635c86289bdf1a5c2674ded8f0215d26ecc0a9014e0e1c2c08dd89bd71a943244de98fb21a6a6f3ca450e3e1d9a5bdc71f0c1629124b0c77304aa2dec4b04de5811a02242fa4c0f8efe303a6f1cda90cb9378630188569bbf02244f2812f018604626eec73f1317262c6edc98d12a5376607c81449baf1c1462e4dd592522e826e9c6fd0c16195a6e8c3fd14592e4e30e8b9297cb041c5f24dcf86420d226e6c3fb0fc535ee2428d7a9b9303446e448a5914a24cc1bc865907f61bec3f14dcb871a03e41c84819903224cc69a4dc988be15826e3cd910ef537161048ba0992f325c4524dc38afe28826e0c4090f9536fe34a83be9b7b15fc65a4dbb8df61f0a408c937102226443e14db98e661a6a6dbc6a50c5136d6070834c9b67180c69a4db184721dcc32c8c07980e258a6d7c409188236b61bc8dab932222a64b988a89b5326446d3c973126d3696104834917ae2e8a6d1c5cf1b431e2c6cfc96d1b3b20644c58c409b370f0c1cd4d9980d226940f582249b2f04e409a80ce9b2b0de44b18983114d364e40c89610ee5364600e801f0c3d363e3308a490472363618682569b170c841a54d8988b613326c3c08b011236161f384209b0702b4055871f0da21d9a6c0c30d0e8135fe1e083489afb1a943da4cff8b8233fa6bdc6fb0cad35e6605837a9aef1bfc3e14d718756059a6a6cd4d144235c46bac57f147135c65268a4501aa35345108cf3146a18145188d63978e2e8a6a9c3c10f75353606a8d631a9a354c6b88a4c9ae70e143d34d7194a2226e2e0889a9adf14d437e873e9acf1fac3dc4d4d9a9a359c3dc4d6d839632626b5c78b12da20644c58d698e1e1f0a6b3cd4d0c4201ac0348d67149a1fc437987ba9acf2f1c6b180d5148a3596302862a9ac7353452286a50d5e1eec5284d59880630126aac7ed0f6d353652283c11a9a29346aa86a50d5e1a9c5288a491ab20f9c516878d12e220444618d5f1ac3356c52a4bc38f022f0a6afc4031abb072c21b4d5b8fda1ed26accd4d149a0f0406880d51452355e5b583509aab353452680d51aa729146a8c6051a9f2f1c3154d4d8242019c4d28a390efe15ec08280ff06b6007400f86211a97) (ReplayFast.packedGroup 6 0x3a401c803001d32c63018cb0963b00f458e4f1d819a371a78cc02b1e312fc63018bf09dff185477f4ca38dc2328a627c60b189d30961998c24821f00ec087430f81460c3a073c02901cd03a601480e8841b00ac106420f8056083a247c03f091d11be016846e88db00b4236404f804e013a026c027009914de052853680a3009c02840e580520392767c2bf1d9d10963bf84249e2b02ac78a4757815a1d5a644c0471911360e3f68d82999b010c666453d815a14f224ac0470929125e02384968927011c249447f806a11fa02bc04100ad14fe056853e8a7702b429d40fd806203f2080c031020103fe01880fe820700c4081431981560c6218ec0ab0639073e05481ce80a7010402941d18152074202ac04100a92e661538b989713011c5c441198086046208ec0430239046e021811a848b0114122411f8086047a23dc03508f504160188104863702ac18d422d806608b20e6c0a90399090e0228242848f01141234481806a120223ec03508f9120e01a8482845700cc11542278066089a114c0330451089601982249da300c47684e8189d63a021fac03507e93c6e33287aa9e33180c306860f0ff7003c10787fb12f621b278bc76f065608343154f15857a0c6a789c07707f13c462e98c289e1f13242d04f0d98e62b225d7c98b0f89258e4c18963175d3c2e36887b69e13132434d45158ec614543b54f0789321cfa782c4c90a453c0e63485fe928b256c4a2498193021e2a780c6910b513bce1a4889d92e622724a0c983128120ce3be87e2904f171c38a8087106625f44138ef30d6e1ad40324eff8db21a6c2758646930326044b74efd836a0ee277dc6d30daa01e277ccb290f6d3bde14983b69d0b3a140434ef585860a7a238c4a7095211042384ef38f620f7c1ee85c500c93bc617382e506f13bbe20d8eed8bb21f1a775c17f069520b6032891710593ba635487b09dcf16c45634ee58bfe25664ac895b123d3aa6754873e9dc708bc083837c9dc31c145664ebb9d7615c276fc60315911ffe3ff800e992b32541db48d392d6234a76ec2d905ae0de276dc299076d3b661e083b69daf0f0476ac0d1069523464be88d09da71a9c5654ed1818a06140814ecf83d208aa766c1f103de0eda765c7790c2a186414f83b69d9308bc1384ec7995e1ec24c0c98313021ec2762c23d0c1e1962761c4ed0de93b062e98d689d7f0a6c1db4ebd8b9e317275dc5cf0f853ae619983b69d6f1dfc3d54eb58d522b2a759c5e10fd13ac60df85fe9bb719943d349339bb624ca757c4c708b93ab63058aca9d571d04754c7b11d4f304c4aa4ea5877e0edc0c38b44906325ec4188707010d3a8e352874499071a9434e46f18dca320a377c6ef00ee1bc246cc97b11b124de4b989370cb13a661948413073539ee03a80730de539e63dc8b9d8b4a1684167818716f201e2212c1b703762e72211c425012a108a6eecddd1645314662889369c7b0bd414f4cc980ea01dc1f84c078a6a1bf4354873e97e31e245e4865a973f0dac1b3818d01fd2e561e48aa8961f2e5449cc0350c951d5e278853a8e971fbc5878757011e02444f8874b1b0a1ee23a5c757161e27c43bf87ef114a27b411c87e30df61c7c506860b0cb224e44ad88ab0e961d1c6aa83e713ea24b6194892987fa0de23a5c7ef0efe1f8c37d8757161e27c445289ed0e3e283430582390cb224d44c18963125224b43a580910036006466487a50af638f44fe86a50dc2282430f8b9f16e70c7c3bd48a58cce35ca3abc77f1cf224b43f78bf10efe39e43f7892d180e1c9c1768e990cce1fbc496877f1cf22c3c5b98c070e4e0bb474c87570ece22944da8a8918b238be1f787b8914b1fbc496877f1cf22c3c6648c070e4e0bb474c8ea30eae1d9c3c28329114a38ba73bc9630ee538be35289ad1c5e316473d87b8914b08e460382ed0e4e1fbc496877f1cf23a643ab87670c061a941fd8cc9161e1e141bc88a5114e26344c1892712c639dc5cfcb9f0c5211a455b4ea38cc21d5c3b38ca30f71301e496877f1cf2301c04d4ea184722da63058b689d3f08543244e9395223a2e2d68a8c9c7b35543b583ed0631301e3f7877f0bd61f8437d81b7173a30244968e7916e60fec6648e3d0af21214644849308b21dec18f8e9f1aaa0d641a98b4d0f4e199c74986031d1629ec53b8657180e2e7a74fc6fb0d4a1b843a387a7070a3a4c3018e8b1c5d3a4e5778a7d0c163a2e11c8e710cad33263bf8e79125a1fbc2f087e50fc23324393809b181b06cc2d24b0f8efe39e43f7892d067e2c3c2f087e50fc233245b987271d16026a587c7ef181a2c3c5048d958dc21ed2587c77f1cf224b43f78bf10efe39e44968b73161d31960228c64981b1dfc73c87ef125a180c6ca857b0f4a1ee4587866707823a741908c0d1d2536563f78d7d0efe39e43f7892d161e365474ec727083a1f8a6cac3211b2a3a4a73cc5e916dd365630189f9140a2d544fe4b0f8fde2c3c3dc4c1d806200d42b04c0d8efe010c02389f9181a27b25a6c6610c9d2c3e3bf87ef125a36541908d5b059e1b8437387470f4a15fc5a685e10fca16940d98187161d2d363c287ad1cf21c7c1e08b4d15c6299457780e10c162e7c60e834a9d370b1c1f8474b8e961ed26cac92d0fde1dfc70787e30bd217ac6ca842105da3a663b187690dce14ea74bc33f0715))) (q (q (ReplayFast.packedGroup 6 0x312c40b878b0786100c5418fed15f610d4739824b1a4d40360fd864e9997332c29d500b8796402610283489ffb3f347fe8aeb15362a1458590078ba63f3a802c30d1389400e5b28993164540062a48547029a2c6a7ffc03d06462ed4119824b100639cc1e688289ffb15ec3bf87a50ab618fc3da4ffb95f214d455d4ff991de338a7fbcad11feb16b45754ff395322a447ec8fed15293eb67d68ac49fe3205c4cb4fcd9f9a2b827f7caff1fdb1b5c3da4fcd9f9a2a3a7f5c991115234f27f4c30110113f9e33086489fcb0c3421a4fcd86463e147e68a789fc726444c78997113a22cc40b8fe186960e6c6ae843702de02cc0c98fdf82a6039c422885e9fbb104c1bd4bb18c161c3c5d84fdb82963f0a7ecc70f1c293f5e561830d1a613f563878ad89fa71e245744fd188ee11727e7c3231f9b3cf44c88997113a22a440b8403078634547394fcb8c162bba7e4c70f15dd3f1e20b841510113f165b589ec9f87039c40288469f832644194886a9f7f053c59c4fbd908a20a27ddc4e719c53ee629a84a69f6f029405085fe9f6b0c844654a3d947a006c00b801911fd3ece4e18a03147629ec57482090f163e5c4b74fb187863ebe18689989f3f3e7c5644fad8b5a2b527d5c6031b253ea644c89ec9f330c8c3018f989f4f0c8c4654fa58efa1f927d1c5ad15213e86359897c9f3f16b45714f9d909620d27cdc8cb131d3e663b988a313d93e5e1918c5f11960d3473986070c12038c06d83cb167a16fc6714f95900623ca7c9c78712de180c4654f91954216b45524f8f95a63e362d68aec985f100c61789ec9f17217458c4f898f1625b47c3cbcd1e7927b61e189ec9f0b2b842e98ad49f070ca41bc4f81851a1a7a7bfc5b115d13df62f485eb00353dee7ac84590aed3de614d8ea49eef14cc29688089eeb2aa47b9c3fd07353dc64ad890512923dbe3c58c151a253db60da81689ed716c45764f69811a02242f94f678de201e423c864c9ecb0bd417c81f89ec70a6c77d869c9ec33bec34d4f5f813214647aec6a313b20a727adc51d0a3211727acc047008615da7abca69180e29727aac5130a79349e3058d269ea716c45724f499e923d4657f86af15ed3d3e57f8b051e9b1bf433f4f4b836a059a7a4caff1e7e2bda7a3cd4d14813d163018f438d5e18a27a0c949120a3cfe30286289e4b3c9457c86af15e124e601989389e7b104c3e34de195ee37845434f3b8a4217cc79cc0950e653cde29087331e6b02542fa4f338c3a17c619a877a8bdb17c404b85ec9e63024c04785f49e5f1d3c3aa869a9e5b186c3bd4f2b8372047a794c3350ef607b41b34f2786d20dbc19a822680af029c02b4f258d521ae45774f2382ce16a2790c61508ee132c2b1869b13b216a436c8b0c9e3f0044009833c9e2f16c45714f15804207d426686a29d9f186c30e80229cef16c447f4a1188a611cc5084a01803a0cdc5004a1d98ea1ec250cc07502cd2856019803106dd284634d89d90df1283634e8a098c9a26760f4899c940b08245d44a0181e627f61b583690596089a4fcc1951d0927d626584c313e311f42ad49ed864608241a449e987fa10d24f2c61508ee278e265845c93b31a6c16186a2938b072c21e499d857e08924ccc32907fa08e41bc898d989a10d24c1c5b1154925f61038ba092f70c8478b402393a2008a4b4c9c112d1259e4de896692cb27644b2495b93aa256a4a7c9dd129d25264e68948924726e449149179362245a489c9a9122524164e48904920726b44814901936a240247fc9c511fd026e4d2809a91fb269447e48f9934623e2020c02f008100de4cd8036917b009445e497380663b3a4b5c2e91e29015e017805680a700bc0294055805e0152027c09f009d013604f804c80a3027c028404f8072013a026c0390099014601c80508137267404d401b8036026a00cc0190135005e00b809a8047284401149699402008a4b3c9fd0045259650c802292b72854011494f943a008a4a4ca0d0045248e4fc8022922f27c4011491393d2008a482ca090045240e4f68022920327d401148ff940a008a47ec9e5004523e64f1802281230244011408f811e008a023c047004501160228022808301040114037806e008a45ec9990045024e04980228087010c0114065917a0192007c8bd001d222e45e888a810f245c0434807922e201a47ac91711e9237e48b88de9047245c411482b929e20aa405c94f101520164a78804912b253c44a4821929e208241fc96b107d200e4b5880290e325ac438484b92d6212a422c96b1089207e4b5881e90cf25f443348f192fa2522466c97d11e1220e4be888290df25f4437484392fa210a432c97b10c922064bd888090d725cc435444f92e6113a465c9831ced0aee4c182ba907b260c41e40c19306030245bc983122522ce4c188b2906f263441b41a7931a069a41cc8cb1071223646588b690b3232c42c450d92461432417c923105d07964ad81e48ee725a43b9486b92ca1dca434c9670ee5152e481854a90cf23fc2a5486591fa152a431c9050a9520fe480854a8a1b23e4286444f919a113a15dc88d0575079643481e4907b219c0f2483990d6079241bc86503c9069e43181a6818320f4060482f907e0302043c839010d20ae41b808680cb20bc032482990520192405c82b00c9003e405800e900f201c0074805900a) (ReplayFast.packedGroup 6 0xc8c1e18e82a04b41ac812906f13223cf283bc4690c614096812820907263cf42e7907520e61ed283ac06700d20fc43dc5073a0e22e725d5c15317560a1a838c9c90dae1b844e686ff13a141b68368b23132241be44e8ceaa0db2c8c835906d0bae17642018991113a408c104858920de265c40b83c3086e10d4050830d1f16281c3708a0ea0df264444e9023131e22cc10281fd064616243db83c106960e6c1cc80db02a621844438997102e26446d384350602092c6938286a0db41ac81287c28c23150c308886aa0d728944d6904d079541a60708d5d20cf318c1a550659652418630e82910d390f2e20187c7132e205c4c788b3132222741e184031356288c2c48e7320c60f2c83050638786071421b43cb87960c8c1548403073141864c8889d2046263c459832308060f0c1cd834b0166054c82fc8610b7e202a811c323079a3f8e071834a9f17265c40b898f1166264444e832308060f0c1cd8399069610d4059815305aa3e2a73cc1e5204639e47f18b0aa0bb006c00b804489b71a0426d86849fc72c1c54285891fc5416e42e8883050e0e7c0598152a0b3185436d864ca093012c2544fe3949e285c2018fe10f8a1f1c28585d9209539e61c98e7913ba29545438ad316121ee43da8b9d07820b3c82a8af70dae41241f84e799cf23f8c56750578d7614cc39f4fe394ee27ec5198fe30bb2175c825c78912de25e462f88b3102e411619184030786412a73cd0450f721ed416783c11cfa0e4c8288f3d0b9e39e42d285a100d602345268b0d20aa158c52086d71d0141561048b6b1ce5414e1048630a0a316247f0504595062fac73e8a25173a173c79e502383ca16248228ad1150a2c2c82885cf15be408462981071fc2408c57a866120822c0a811c323204541467f08f3ca09f1c145814fe1932e205c4c788b313222274191840307863f82822c393208a29542378ad2a08b411451a89bd1fc641362e78b9c986b0b8461a504b86960e6c21a8d5d086e02cc0b7830101ce211441a4b9d8f722e743da4fe38646162420183c31fc61f1a7efc0b31fbd41161c9904508df1ee43da82cf1cfa39e423786d70dd601e4824c187031a16a42b190478a323a02822c7b90f6a0b3c1c9806707e13a1e7e6839a88df1ee43da82cf1cfa39e4237818d00f22de42d480c51e9511be1678e7d0ac613cc23e807908a63a1a0f2c1e508de3a4a81fc7170f8940de3058d929f9b22344cb4fb388be155a237c1e508de3e3a7d8c4510af13e263bf857f0f4a19847d88b0488df07947e6902f08de3e242e985d90bae2b1c4e18a0314762bac7d98ae30f1625bc4b68c5f179a40dc58c900b2073170c2df8b40a0170c8c8054fb38f1625bc62f8c5b0f0a0c8c1048fb317b70d34487c76d0aa618b2237cff720723cf42e985d90bae2b1c4e18a0314762ba45ed8ae3206e2c6474288d12086298c81f80e1064617e42e185bf19c60f2c1028351113222846c9890f18aa155c662844708dd40fe2e98323207d410e3bf857f0f4a198457390418e0a2c8a81bc4150f8a1c5c81b503f8eda1dfc51d8a031386173c2fc85510b8616fc81f904114c615fc2b88485174d41061a688a1156e3154662503f83fa08146944f9791d221525edcbdb0412174c51d8a03138617e47cb8403118233d25edc3230eda08242a8854f17b52f5e5eb834ca07340e4567903b8b5a2ba281cc9931c4626447e785d3158e40e4571903b0cc22b9c55b8705207b14d4713503b8efe214c3d2857f14c62adc07085f9198940e64c8889d13d940de7f68ae4a06b150c2a28b3ca06716b452f50318b5a29ea817ca7b0b5a29da816c5cf020e314a80dc70f0f89079680d81e514e22a442e984031fd73fac3e3502b8d4a34c27ecc549100530be2098d3c83cb406c0f28fcd1fb230bc7e28ae32053174c7c450278d92401e032894c985f30bc8038ae2a04b26444cb889d1152205c20183c3086a39cc1258f82985f30bc19185cf0ba62ba462981072047100c6bc89ec9fb33f64191901b03ca153453e8a7b0ba6100c1e187c71322263c4cb889d115222cc40b839b073235740a5814f07860c8c21a8e7306960abc76e820301ce407e1438887108d3f6680d81e51f9a407c53e8a7b0ba63f64541877f0af61814191870f0f8626444548da70cae12142bb81071fb9407e80d81e51f9a0c8c80f8fcf0b9e174c5718ae90c0a08242bd877f0ae212146e48935120d40862bd877f0f49407e191854d1ad6174c57189c314761814104878912de316c62f88cb0c5618b41a4834d016e1ac43598445079a2194671501d8412372280dc1e5153a0c8c5858a8715ee0f0c6be8e829ffb1bf46c04ff388be156a6e4cc5b18be18b46e4834c83cb3fcc7fe81e50ba62bac5748fed15ca40663c5896d179a405e3878b2283cb3fcc7fe8b0913b6286c5298a8716162bb454e8fed0ba2175457f878912de07944ba50158c22404e2a388ca83cb2d94191860b119615242a38fff0cb21c4c41a8803050607f40f24fff846e08cc58d4ff39ffa3fcc5848a8716162bb454e8fed06462bfc305878912de232c2a485471ffe2b0a808c3c306953ffe54e8a531ffe36545824fff8f1225d45b28e2312de317c30585350dfa16bc3a1865906123ffa0e1c1c31d0a233a807c57d0ab53fce7fe8ff31f122c1a7f9cff31e7a26444cb889d1b4e)) (q (ReplayFast.packedGroup 6 0xca47ee50dd880642e286dc00721ab435454e50d787320e741988152a1ab2a6453890d38652104c59ac239166942fe274853aa1730f246ae50b39452005c00d8019122d410e10386c51741001e0f2800720863daa7c3cf8712fd410e00381e5208616c453d5043800e079420185c70b62270c5018a3b21a61e2457490431132228c5e6898921ae1f1a821c5b11476280c4e185c7215615345028ae32086298c86d87c7131e304c00250438b6242cc4bf8bcd20862b52859c5b10a9a0012855c5b120e717045634007a156001c5438a5313b6162419181e5079e0ff42e390731132228c5978bb913120e6c1cc87b1055a1714405886106f641fe0cd80b902a541ce5698bbb1af32c241e78323069603446c38ae097772dac1e783230696402c2e38a5313b6171461e8829116a21141cd878b158642cc05989770336064c0738c55009604aa226ccd1079e171c3d885c516d60f3c5698323187a22d45298a1b13b639cc805834b03fa20a441680d1108a22242b1845f0f162b0c4b7897511d22eec07390b900961294226844b11952eee05980b7073e232c16f8678969705fc33ecb6b0695001e855858903ca100c003867d14ed221e00c89028cfb26ac5118323079e171c33e87c71322263c44e8c13116639cc1a5839b07320aa40eb80b30b8a20a4416880b10e22224430820f02a6344c04082868cfb171c4f58a2306460f3c2ec85d70cfa26144bf889d17722f341a5839b07321f140598c348cfb29e42eb85d90b9e171c4f589ab14460c8c1e787b10b8a17dc33e878b15061dfc2bd8d870ab615c4068845f090a0d2c53a889f11d2128233ec32312de25b462f88b3179a39cc1cc87c5056e41fa041c01912b5001e86a858906460f3c2e38007000a26144bf889d17722f34739900b06960e6c1cc87c50f8e07f405982e10bb241cc0a940058b8e0c8c1e787b10b8a2eec00287c71322263c4ca8853113a22cc4908bb51ce60d2c1cd839903fa02cc7db8b41105220b404140058f0a0c8c1e7867d000a28dc3bf857b1b0e42340688b4a8cfb204c6bc8bb4800b17641e787b1177617142e3832321ae202c002803b10c20dec0a988a711660e6a003c58906460f3c85f898512fe22746258bb9179a2ed4739900b06960e6c1cc87c50f8e07f405982e10bb2054c42f8861108a221c07382870cfa21ac41f800721b61e2c52550bf8b120c8c1e787b10b8a2eec85f90dd21bd020e85988fb108a222404150dda1ba2fa44e950df8f8e26444c7899510a622744598921176a39cc1a5839b07322d04671880b03fa02cc85988fb1102211c041c0810106066c0c980e7050e1aa42ff812b009614da86ed0d321ae1e2c50950d5a1aa423e2e38a331376162419183cf211e1f1c4c8898f113a22a4459837b0736066c2e290b2a11f27ec51989bb0b120c8c86b90db158a304c8478a5ea1b7175c2ec8323079e435c4c2897f113a2ee45e6834b07360e643e290d981a630d286bc5d70bb20c8c1e787b10b8a2eec5a0882d1632252c86b87c51322263c44e88b321660e6a86bc323079e1c5c170870d07321b1c45a889d14092eee1918bba9f7b3ef407350d5946626ec2c48acf0f12434e19183cf12de25b462f88b3179a171c1cd87c70b8a176485950d1962e1ec2867c6150c99433600480e6a1971c3c57d50c98a5217fa863c0d11b0d43162bd858114c119e633c8286894700a401384a30251430e261853aa183157c56750bf86460f3c5258a33013e02943c5896f12ea317c474834b01a2158c22f90bd895228ba85dc8a118aa04a285cce73201642de0fe8b38a16b11dc2ad50b38646402c1a5880b016642c64308152a15f3b542af50ad801200342a550ab8b8207925ddd00b055a2eec44c50a98cfa0a1a853c0e3069d413619190230696036c0a94feb96ca21a273cc6031b4907960f28e79153a2a6c5388403209a3faa852c3311679428e3028a94a09b28a44d8904ca143037c096509f8e0a2a5a84ec4850941426e23484a4a113182430387fe9f13068c1bd4e79864639e47c48b0b211229b4201905ea133150c2a287fea12f228462a889f11d2038402584691936331284ac6150c91424e0f7829ca1132a141919089160e100c1e1909113da2bd456f877f0afe1e943308faf1605424662f8adf211f1dfc2bf908d914e263c1bd87c71807041c601508b90ee094a844ca4f142e40963c5896f18be100c5facbf519d53e2673c81e5204a0c8c1fe8f8914de417e1e190689f130ff4543905f16122b841918f8915ee27b4843c899165e2d4282fca5313b60c8c2c4878b12de25e462f88b3102e408c80583c30696036c82f83fd20c6054c1cd50858c062e8a841c09f01460962840c39b028e169283fc2e110112fd63c5896d179a1f1c2eb85d90f8a0814015903917e9111e22388caa0fb0f040a3839aa0f740e458c5079989622d283ac3231426292c83a8899165e2ee41bd8f9d01720e6a83ac32320460d2c06d90749a2b25b44bc8b2f102e345283aca1314963e7483a88a69f3b0dec7788f9d021d41d6459839b186a0e62839c861110e1c3c143506f88be1932836c991113a402c8118323176a265c40b898f1166312c20183c320c610d41cd83991ce60d2c18081d701b61e1c0a98a1320d7217c4308803110e18441435025a0d641b41c99075204a173c3da90730d4a) (q (ReplayFast.packedGroup 6 0x22fc4f450918396039a837ca870fe22c1418683c320de423e62f88c113d141be1e18323150e0d2c06887f1160a407e18685630abe160453789c51186239c80f44e58a66139439f505183f641ba68ac005150e2c2419183c30f1225bc62f8ceb07fa3452822c0d10ac540c6058810ea03f117c80f8ac296bb07ec5ae4fe18afa157a0f1c1e30cf10f2e844862a810b22741a540058796001404285c114ed021600283cb079e021419184030b623f843e385cf14f2314c083837b165e17e445f84369fc315347f04fdf8a6a29d2002c3cb010a001420185c10b62423c5634fcf88f61932002c3cb079e0214191854d1f9e174c2ec84032062171c002898512fe22745dc834b1fbe0e6a818c5d30a9a00144c488172171380e38c848b1c0631f27e7c54d080616c47f087c69f17317c846430986121b043a04cfd81461d0a61ac0a51eed2c361e785c70f6217143628ce2879702141918b0d144627ac20183c319fa29dc1e585cf0ba6175c53c877f20be295c2bf8575020e42341bd8c5f116622bc8118c35132e1f121e5c3cb206133f60428b0d072633f42e785d314f629e42bd8c530b4a157c0d880c9204a03dc0b34cfd8a9a2c3420189eb13561f1c4c8898f132e227440b910520a229ec19183c3080622cc1cd814f02960e646d78e7306960b740ee82a920892c360428323000e2c3467e8a17149e2b4420183c320be29b47e785d30bb2175c56f90910efe15fc8118f8b164642344598c34a0b715fc75b500b845e31b267ec3230fe233f4832840307860c3421a88c3118222fc44e88b3179a0d2c739900b07361f1c3e28bd502e207f40cf85d30e1a1bfc5018a3b20b62c62832cacd209b16b45734cfd8b1233f48328991131e265c459881721e24132835c8db091d413644e8323159a283c4e784030786418c21a834b1ce60e6c1cc900b060202cc0fe906b209941962c4832320ca30ac2ec840307860c343e284350e1a1bfc46188c1113a22cc805834b1ce60e6c1cc80b302e207f45d550658b120c8c5668a0f148e29a420183c30f8e1f145ea8adb0efe15fc8468c5f1166408c61a4cfd99fa441c8204df58a6a1d0a67ed0db15992c36191854d161a33f450b89d715d6174c20183c30f8e26444c78997113a22cc40b8e730696402c1cc839b220a10d40fe814b029e0c048224cfd8a9a021400387f119fa37d44c8898f132e227440b906521e3100c86cc3c31fc94196459832315ce283c4e78403078610dc21a834b1ce60e6c1cc900b03920c0405981fd208b039c4208881167a40541434df5800e02143f88323208a100c1e1830d0f8e10d42e78f851186314c4548df4a08b35645734cfd800e021488387f108060c8c3e387c517aa174c2ec8a0314762b9c1e1910521e21c34461882b113a218467e834b01a6054a586c0850a9a16242018b0d1fc2293c50b854d06461f1c5ea85cf0bb22b7c3bf857b18a6041c8328a6d06f642348488b2f116622fc82250658f8e17645ea87c5149e285c2c483230786441487888c3118222744598cfd069643641cc4b0d880616242a68b0d1fc21f12586c0850b1215341c986fb22223f8473e87c70b9e43142d085a50abe156c2758453204a03dc0768b0d02ce01a404b808f20ca3a02889d0251b0d44462c4854d1fc243c43e38147221f173c2d2510d9b0e40942d25087a10e1682042c007010a1eb43f951018d9e191a87fc84501cd41b6326903b933a1a820f2c99d0c91021604281e517d62b3c81d81e5010a2fac5418acf0b1241b280fc535209102160f290ff22022a0c57491071496284c2a68997102e263c45989911b4e2274191900b08060f0c831904507360e6421a8e73069602140a5814f03fa092c0738d27203d442e4408286a2132bec3028af2a20f265c40b91058806440e1e18d5ca2032fac0f250ff83ca41462a69050a1fb05ec2ff50fb8a621aac39f50f98c3a1dea87bc3c1121107960f28f3ca1eb1c3c57e5087836a16a226fc4df0bfd40960c280c501f907960f283230726173c2e9902515062c1c57485a5028e100c8789086a1e706142b150f186460f0c6ae839b21db22cc46050878ba62ba456e85cf14d615f484390eca1df08e412b4fb9807e00e47dc89f6a1db39f42ad855f0b4a16840688185018a059c22984eb0696025c04483c1099e2ca43dd50e9864643a2812c5d3204a434c53d50258b9e16940a3878b12de22cc1e18e98986b0c8c1a5839b0732036c0cf8c3483cb079479e85d3140628ec53d8ac7204a2ba20f2c1e51e7943ae36b87baa1d30f3477541e58646173c0f28a8314ee16940a389eb1356288c2eb85d908061f1487090e7987a22d2870c3a107360aac170907a83cb175c2ec90e103c92fd62738b4083cb175c2ec81e50b122fd48698a4a97eb175c2ec8bf4a1cb115c28b8492a0eb1e244b68b2f1a792fd65fa841316460f0c83a4bf586461e244b68b2f08062fd401d803d07012fd63c4896f18be2fd2808c78b01c225bc62f9010a1c71b5c32650e1a1b6079267ec323079a33f286fc5870ae9436e201905f8646417a825c27b0d39079651989fb20962b3a003c007153a29c40f28991115230ba7cbc3d10f620ab41cc41e5800e079454e85c1151a436c79e85cf0bf217dc547877f0af6314c6c385710f52156c08380d1090a04bc22f8a591516049c7cb84a09fbb) (ReplayFast.packedGroup 6 0x3848cb91f39afa18a28cbc31f1262228c8cb51f18eee47be2bf91ed87121ea28f5c7370c4219b28f4c23904a5479e6668097092547964e091e3a37647862e089bca3bf181c3048b38a3bb388c6984a1d943a0d2a73cc6611cf227228edc209061a45e44618434a3b305140a081ab0399475e19989b0a3ab08e448151d3813210828e8c6b90045473e1b88022a39b17044b24e79802a004c0088667120639e44dc51cb88d6119459c51c9861a240a8e3c5ad11fd47160d885a4a38707340d481af0b49470628c85a8a3733c7c1a991b8a37f16940d98420a37b26c41998900a37715ec60e51b98fd61ddc00a801300221ea48dc8969002a004c00885e10af623fc2d689bca3731ddc3f580150026004473287e505f6108404b81b7236f25a48dac4930af146ce0d687e4835f06bc0e64d65841635928d8c6db0db201e28d7c0f906d146b61e0836c91c7238c25351ab87da0fbc03c51a98efe2b828d3c46f0f7246963da83e907d613cc03c51a3963e2c2a8d0c15d0b5142be1eb8c5f215d467e56985c1161546764c287b0a337232c4534bd986422f641a45199861e10f28cbcc39069546561fe8ab0a3271ddc1dc83bf05820fe28c8c3211c91463e1dc82c1077d463619083d71d05462e1e48faea3131cfc5e2cbc50f11461e16e81dd0509461661b83bd05e63bd28c1c2210c9146063008ff30c5145fe6c0917d98b625528bdc3db038e10f28afc37b22be101c74251799cc622748bbc62b22eb1dbc1a4517389ae11b2894d1290c5145c611086db0db20d9c1b5818d00f145be304832510d52cde1018b36a2d30f74783c6c50f6134de304832511950dc635c86030e0a34dc3e283710cae24d46d38c1312ae1ec4215874086e31c1469b87c50f86180c35c803f1e0e141c8b489571cc6369c5d0862918ee31b4220906b09c6075446887ff08da15141b8886aa2db00fc8b651698e0a34dc3e186b90bee1cfa69bc7050c061ae44c8898f1326398c6d38c131c462e843148c7718da34dc3d88cfd056a07542718181105a21cc58f820c9e0f1c1430186b922d21f0c4c889931cc6388c7838628a2d3121438285cf22d233f451b89571cc6312c7238a330f0e292c8b5c77f0af615c28b4c7050d7245a43a0916b18ee249c5a98bcd130e1f1421587b0a2d300fc38286030d72255c4aa89531cc6304c5e68ba10c5231dc3d887c5056a119c0c0916922db2d048b0516b807e1c1430186b90e7e1d0429884990c52249c5a98bcd130e1f143d8916922c206041588b40a2d31c1435c82e305b231b48b3c9330e8145965978d9306f60de4306810902162c728b1c1b10231458628381a51631457e1bd82e306f94576069915b864e0d2a8accaff167f182c59f51578c82190c27a4f5d8ef23d728aac0190036010a2edc5db18f9454e2bb851d1911454628f8c88a17b029404f90bca29f117c822514d92c62fb28a5c0c301f9452637d8c5ca28f034433e5145a2820e628a1c0e10cf945060eb82a9050d076e0ed820e97f32fe44bf513f9cc62e826f5c1fb1bd544f606d8802a17700a40138813176a42ec4d3513b850e0b4c3995139989241fa446c88d131144de0a7814b01cd44d61828434a267043c1bd5131859e0fc2897c45108f944b67cd87c49c1308247044be397c6155a895cce718fe35da894cb5310d1449e711873e99fb029467e51258e1a1f1260bc6eb182d448e2348ce6a243420c1048a3ea23f255439f510d8dfe1f12853c81b009d19e619183cd214d168e23586bb20a511364f68ae2800f0e4c2268a9d000e19e488f85cf0ba62a44547877f0b822a342bd8d8718a6156c2b880c3221a045407b81670b46145c644511f88060f2453887c71322265c45488e7102e17045468a8b21ba29642c0855b08be10dc21a8f830bfa093c254511da232446e2e385c519c544661e891178d821ec269bcc6d0d7234dc5d0511588c21ffa888c2b70f61438635b87b0800f113454e8a71000e2a6c33c87f1152e100c1868a8b0a6a438471287c4a1c31fc454b8705153943560e5843aa11f0ca41bd8f9d01724382837c60f046619620f2c1e50d39407e2ad8d7988a63506275847c9a2b1694586d0250ac519e686a844d800e001468a8a87089a2c241e78a5313b60c8c6a08af70412281444f88991142228c62f8b53177231544c488c10b8e1ec45868c49110235e433c8a6e9af3170456985810ab6117c5df46798b82072c85c83ff1986170456986c50b62157c2ad80d108be049c83f862d073e182433c4d41950e113458483cf1af222844518c5513121ec42e08ad30d4a1eb452a89dd1a8229bc2c0855f0ab603b407b847708f2253c03c86190432192433087f49a8317045438cc30b822b4c561855f01a235026bccd791d6317045694d79950e11346bc4bbb81a2157a226c5c10b6211345dd4d15800a001c5858d15150e1fc4582830d0786423c1e183230696034475885cf0fe22c1480f8ad319a629bc83788c311522b843bf857f21e315d40838814a0df2a1c4f4c30d13d1407e80f8a869d632a1c3f88b05061a0f0c7588af7211e27b281bc81f10513ac654387f1160a0c341e1908f150e0f0c73981fb06460d2c068906f15a6334c53787f1160a0c3481b8aff0dae1854324879d0f3e27a402b8ac3118e051429a89211d6140de54383c306460d2c2a8830d206e))))) (q (q (q (ReplayFast.packedGroup 6 0x448ea89a313360054009802500220e0c489823d213245928fcc81902de168c1c68e7d04d226f44dc84690c0618a435287670a4a128432a91f89e170054008801302de47644b68b2f23fa25e440b8bcd063e00bc01984091a0e0de44a48239135a09cc17f843b086a0f048ff8383122e0f5c7858964a3ff005400980110396244a8fec31f045e47ee20483789033005400980110b46256c3c4881913ba1bec4b851f9890a2cbc5e68015002600443bb831f08120dec3e581070b9e47de2bc896890331bec00a80130022168c4ad87770e4e1c9438f809b139a182c3c4897516ca195c24288190fca06dc2bc89c0a3eb0e8c1f851f18dc219328f5d0351b2618942ab51d9802a004c00885a3127105be01a803100220054009816f2373158c4b34d518412354249cc78712b505be00a8013002205bc48b893907820f5c3dc8964a3671e245fb896c9bff08246a74a15837606d41dd49398026004400a816f122e168c4ad831f1272450c48949398026004400a816f122e24e44ee877700da00c40178a1512d237fc09d81af236607326ffc7770ad604546ff87e0942b01b4018802f23b124e600a80130022168c4ad831f228626a400a80130022168c4ad831f006200bc204878b12da25e4597881706f610dc08381bf027505be1998a15136a0f0449c91b913ba479473e89bd002a004c00885a312b60c7c4d1899b004a1e2c4b7896d12f222cc5e68b2f102e3a641cc87c517aa0dec21b8435033e0b840b782a716322d0442e85b520fd479600a80130022168c6d0895aa37324e450a83c100da00c401789c1237206bc8f289a9027615ac5eb51e5802a004c00885a312b6477e0e591cd987e10da8dcc9c1002a1ddc3f287e10e4e1c9404d81b7236937fe3938725013524e619989b50eee0fec20989dd0fc61f943938725013620662f589c08b471ddc4e085a313620ccc4da8819142a24e48dc8dff07f6104c4ee87e30fca1c9c39285eb013546e6037806d0fe20fda6ffc9391032168c4d88333136a27048dd89bd0eee005400980110f4e1ea445286610afe26e448189c91bfe244a49cc5a31362206450a833300da01bc1fb91b913ba26d400a80130022008c4e091bb137a0c7c4cd8025127226b473c8665139226e43018705232f11a429a8b231bba264435e8e631b4e21ac3168ec520e340d45f1c86d041924e62d189b11032285419989b507823eba40cc5a313620ccc4da89c1237626f43bc8015002600441c383851226240c1fe88190f4626e449c89c908d22f8c011830d0a6a435482488eb118d2f8e4e08819137246ec4de87790f4624e44e48469002a004c00885a313620e1448183871226012c3d08333136a0ff460148198b4626c419989b507fa00540098011070a240c1c38913138246ec4de88190f3e2f8c4e88661137227246ffc04b08d2300e30182391f06229c4558c5b10f623a45b2862904ae12a432c86a505fe14946ff4be38b4626c400a801300220e14481830d066626d41fe838712260c7c11c8379115621ec12b804b124520664e091bb137a1de449c89c90eee1e942d189b1066626d41fe8015002600441c28903070e244c40c87f12399206600a80130022008c18689b921aa14d402584691186239c25445a3938220645f189a90afe2f5c3cf85a313712f5e0368031005e05140a081150399168e4e091bb137a0044009801523ca259440c87f1004614d45f189a90afe1fac4ee8777063e1de44d1899b12721eac4e4838912060824186840917ae036c0718c0306920f4c2d189271262316c597881712aa0dec21d8743032a1c2c7ce45a38412268c4cd80250b46477c5d14f8b8c0e182459e4c038eee0c7c7c54bd784120c7c5eb91ea97c720644e091bb137a1de45f18c030f3a26e449c84691391300e0088013002a248c5f18011002600548f28965103227048dd89bd039603843f589dd0fe2008c3bc8071006611a429a89c918063f3c4ae86a520e21cfa5f1c011002600548f28965103227048dd89bd039603843f589dd0fe2008c3bc803500e200cc4dc853517c627247e7864b0d4a41c43ce873f180625725f1c31f138246ec4de8011002600548f2896510321fc407089b917c61e843ce8e791206425e1048f41a12e0d3273cc06f005e00cc13a827905d60c6a5f1c9c1237626f40088013002a47944b2881901c2072c3f88023063e26e429a85bf0b861fac4ee87771346266c0128c03125e2f8c101820b19c640d42ab840917c24232601c77718aa24840938c030bfd20664e0877710321e9400a8011002615fc48991bb137a03848f2896513720cfc19e831f1e82008c73c86fb0f720f041d190690fc610244ee4f418eee20644e091bb137a1de449c89c90f4a005400880130afe244c07091e512ca26e42349197063e1d2c4ee840920d20f043db86a50da23d0273cc31f0a6a1ed43dc86a51cf147ae4dc831f04122f8a40cc0150026004440c89c90cca240c3308023138247944b28779006601c48dd8fcf0dae273437e860b0d4a449e186823922ce196273cc3c10696449c44f4be388d22e8c1a6876d17c520664dc89c1237626f42348011002600548f28965063e47ac4e8874b1cf2199c4ee83c112061edc30182090da22efc4e689270e1e20628f5c9b9138246ec4de84690022004c00a91e512ca47ac30191f11226) (ReplayFast.packedGroup 6 0x4c008896507f2026c692857d23c1349603889a9064200c401780150026004409e810723c634944ad409b82de01bc00a801300220fec1fe8901076e026c3f45227902e33d2728c8a91ca1489617d8428a4470a6420e83bea4430f5c20483211322265c44e88a9102e0d241bc824b2439487e38d87cca43b0f5c21a51d5880a08fc1bc50b7840a42da7f1c3d304020d2273ec3d51fc539e6622843699eb0ff467a409b85ea026c394829e9bdf0ee448048518356047a038c01500260044428895b067e04841c78321005e00cc0e5878b12da25e4597881700e20de421d822f05fe4752038c011002600541fe890108122774203840507f621444ad832102de268c4cd802500e239f44de91430b5a16fc2e1896907820f4c47f8b410f0217841db8b190b421fa427b8dee90a3004400980151906004400a801312d221444dc921b237626f407081cb064241a41e087b9002a004c00887f10f3a1e840118e7912060c34662843b18aa231a428c011002a004c4b491bb137a486c190921d20d20f541e987eb13ba1fc4011877f03962144083810b1346266c00a8013004a00442d6903911fe15dc2ba851d0b9e178c04d82d31eee2c642ff8c690e1548760088015002625a490d91bb137a0c8461c9068a4371dfc0b7806d002a004c00883fb07fa102448089dd0fd61f8c3f285e10bd217ac7b6809b05ea0efa428c011002a004c4b491bb137a03840e58321024e21444278c5f165e0d2c1bd83c10812359c4ee52198f521e94332838aa42f180c23491f2a12f038484b52158252345c1be52138e2a3a12908c41b06f6483e0d187c6a22f0f7488b520d8836042c1bd520b806a00cc331864e9177202c45d508f8826268c4cd80250f1625bc4b688b3179a2cbc20b87c517aa423a8eac26f23a914162829209888612d2901c5e70b4147f66c9896ca3b3005400980110a82480a8dec3c11301307e60f8788a1ef15f408c4eed8dfa31ee3058db0905f10048314417882e3bb2385c70b18f505e621d8179086920661828ef10e85168e0bd843682df0054009801102de008c8dc8819002a004c00891d912f2205c4ba8e2323fa05bc01185a30e8a43dc21a45a3a3b225dc4908e7d137a268c01291bd207221244b68b2f063e20641bd882f1dba168c2ff81c50396043a2d1c015002600442d1895b23b239f44de89a3004a46f481c831f12da2cbc40c837b12f2205c8fe816f0046266c0d185f9163210dc28583c1121246228dec819002a004c00891d912f2205c0b78023061646f421a48198026004400a816f004639f44de8819237314d449148198812277440c877707f61fa437d8015002600448ec8977124225d4711816f00461d0c21791b90bfd481e38585d70f8547961019098903320644ee85cf23c948161d4829ca3ff17f421e51bd802a004c00883c507a646f240cc0150026004440c91ff11fd480e4b485e111fd48061828ef10e81206600a8013002216b440c51ff8bc227028fec011002a004c64151f987921ec278fc3cf130120be00a8013002220bc084896913523c7c8f8c96723af15f460e4f1f905e04244d480b1020e3c7c00a8013002247644b78c5f063e01b4018802f0b5a170447f89650f720f041a591c313620d4c09d4f1f802a004c008882f12d202c405e81070eee1de401a807100663c7c8ec89dd12de2f842ab85ad0b8223fc4b285e10af2168428b84cf137211a487189c8905f0c7c41791d912da2cbc1bd8015002600448ec89751c4625bc62f8e7d137a17044b287b50d4a0054009801107f605bc0118777063e10241fe89dd12021f8c19986fb122e1d0406d842b069520be73e89bd0a8a0c7c00a8013002247644b68b2f06f625dc78f89dd12d216b447f85e10b4a051c1fe882f1202036c8eb51b98eee0fec2e787e90df6005400980110b46256c0b780230b5a17042fb88ff12ca462435287bb07fa2ddc4804f1f8f7e05bc2d187f682df005400980110b46256c18f816f13ba1e2c4b7896d17c22cbc73e89bd23722724204837b23f23c7c8f885450162155c23489229e3f05bc4ee80110026005420485a312b63c7c3c551f9a372272473e89bd002a004c00885a312b61e2c4b6831f0a86181c6c951f182de27740088013002a10242d1895b0f1625b45978bcd063e268c4cd80250ffe3bbc3e28bd51de22c628dcc011002600544e689650ef200d401991f0a2cb082c1e983489e3f25b4597831f047a0de2785c4191de21f120b7c16f0022004c00a87ed190727344b24b3185321a724e6c015002600442e088199cfa259a0b7c9cd13ba0044009801502de259459888190eee1f8c3f081bb0b46256c3bc8f0b0bca026c74e82f3136a0f244c08c831ee13c2e0088013002a39dc4b2416f82de20643bb89cd13ba1f8c3f081bb138217a404d8e9d1e3e0d4c3dc4b3190321ddc4e689dd0fc60fec00a801300220c7c3bc80350066192c331890304720de459891d8939b005400980110ef2268c01a8025006647644b7897512da304c4a08b65179a3c2c4e4864b0c9a198c35286cf0dc2240c4e689651a4e182c387867f0f620f643e18237120e1f141ed84d922d93c2e0b78015002600448ec896d165e2f344ba88e912de316c18f89a3133600d40188f0b08120dec1bc91f9066626d46208b2317aa068c7788b1923722cbc1bc80150026)) (q (ReplayFast.packedGroup 6 0x2592012c0150022004c01a89b102de00c4019836d078226e406f895b1346266c012878f12ea25b44bc8b65165e205c21a8437060e0c0411c83790ede0dfc32d8659032a0944284817b1381093e00a80130022093c49149c19d0a3eea4dec32d0a8a232a127c0150026004406f895b0f1625bc62d824f138226f423389cd8c0618a24e0c0150026004406f895b139a093c4dc878b12f2205c21a896f18b60abc5d049bd93720054009801101be256c3c58979102e273421a824f04a20b5c21b896f18b600bc4d1802502f62d0444889c1061e26f4125907684a30054009801101be256c3c5896d165e26e401a89b11f0624044c089dc849f0054009801101be256c4dc878b12f2205c4e68437086a25b4597897511d225bc62d80351346266c01282b302f6139c4148ce310e2093c1bf8379032a1dbc196832b10061184316820d04a20c0425484a509f63a12127c9a309ce00944dc80150026004406f895b0f1625e440b89cd086a0acc21b817b168222444ba88e9005e0b5c4e0830f137a093c2348c9a93bb37bc4b249c183920b5c0b78031006600d44d8836b005e037c4d180251682224418782490722475c4e049cd806a26c40b78031006646b24d4c0b1167100be00a80130022037c4ad89b9006a26c4018802f00661e2c4b68979165e205c77583c1086a10dc17f830d037e072c4d689a9070604ec1378107045e0dfa4dcc011002a004c1fe8901006a40244d849b58e7a10f206fc03513620054009801101be0ff484740df802a004c00880df004600d44d8816f006200cc1b5838712260e14481836d078225a48dd89bd1372072c0258535086e230c42988e7025a155425440df990627744e08035136205bc018803306da00440098015139a25941f389b5065210241b5838712260e1448183c11346266c8dd89bd1372072c0258d5f1186230445f8853115222cc5e6812b025a3e0c908839b17aa1f1c08480df046a30ca641c0150022004c4b4874b1905423e48090099bde320a775c035136205bc018803306d937be0b78031006634961f3836c988f1e043bd4c1da35a10da01ac03513812f5e1e99008974f10741db41a987a60d2404dc2af086901c61ea8eea80db3ebc011403580e226a400a80130022475c4de81a90afe256c3c58979102e00d44da83fd0786423c67a85c113ba06fc8e48964806b0054009801100e226a401a91d7137a01b40b191c680df1c7c3fc406d80e226a401a91d7137a00540098011035215fc4ad878b00da107c04d89dc80db00d419f816f00de01b41dc83c107f22f5c20489dd0f0217ac5d387e497af01c44d4803523ae26f41908015002600440d4857f12b61e2c4b78c5f0696036c1a48979102e25b45978191134600941bd8435021e0abc8f14ba780e226a401a811523ae26f41908015002600440d4857f12b61e2c4b78c5f0696036c1a48e7d12f2205c4b68b2f12ea388c4dc81910f0217ac3f487ed037a1bec01181bf0a6a2e9c21e8e27103248aa5d3c16f002a004c008843719ea0f046f741a980e226a401a811500da00bc018813d035e15d403889a9006a04540178031027a06a40d681bf23ae26f40b78015002600443c0877f13ba256c204908f0f1624044bc83b913ab205c623490f8afa158201ac071135200540098011006a47c204dc96d179a102477787c517aa25b459783211de225bc62f840900e2268c4cd80251f3a2c6406d903907a60d2a01ac03513ba102403889a90642268c4cd801500260094008809b0afe256c3c5896d12f22f3459788171dde1f1c3e28bd50bf23bc421b8b1907a640e204dc0110026005401a89dd081201b40e6807113520c84018802f027a041c1bd88a7115222bc4c889790f8e1f142e7893918b601c44d48bd713ba0c840b78015002600443bf83890ef615c44818601090a232c387894919522724104890f174d00d603889a90136004400a80130f020c840b7877b0c0200d42bf857d12b626f43c591d923f900d601a80310ac226f400880150026026c2f091c6813734943c0806d039a30741e0809b23c2359c4ea51e187aa0f4c03889a923ae26f419091e10f1610c44b68b2f245a0dea917d037009948b608383210f1625b45978edd12ee24844ba8b650f0205bc4d1899b002a004c01280110ef615e43008485092613dc5b7865720f6008c0d18ca0a3c31e1403889a906420cfc4d18031005e00943c5896f12da25e45f08c5f165e205c1bd843b020e071409d838d137209248f080090a8a036c2ab834d0b7e11a4414921b90e2083a8f0c9a3004a47828f1d03910913076692878100da073403889a906420cfc4cd80150026009400891c907f61014203921b0fca1fa44ad87ed0df6008c3c4896f12ea317c71183490696478c5eb8c1d071a26f41248e7d01b648ac3a08743056e30d2915c78912ee24844ba8b651346266c012842f06163ddc83d8f190bfe48a62838656a3c71e244ba88e91c46268c4cd80250afa26e44de85350e86155418584a1091641ea8e4c07113520c844d18031005e00540098025002247241bd8107027a15fc2be895b137a1e2c4b7897918be205c1a4834b086e10d415780b1038a478681c8849021d472600a8013002222a445788c312f210d449c8015002600442bf874b17ae008c1c491c89a4b1e0403681cd00e226a419f806f002a) (ReplayFast.packedGroup 6 0x11a475d92978b822942710cc511c413aee8ed8a550eea18043da8e350d4a32c43148485124e28e45e68ebaa3b71dd43d2806b23b62924330928f0ab628d42e08a510e9628e26f3c0ad01561a943578de6a5271c7c52251db8eea1e948ed8a51252618d494ac55b1a5d4a4e8ed8a5100d6170451a855b251f115423e51db8e6e1dd43d2808b011201a403587b90f6a18cc37986870fc636143dc87750f521ed4034873700d61e9431986f30d0e1f8c1fd8a410d4a0f040458089011a42cc8ed8321144a0e24510929120d24a3a948c455246d4a3e2ad8a34a51b032c3bd4ee38f1225b4597896f18be0c8405580a9014e46b41a581fb01a209cc771813ca51702a40538089250d4a2620c870d0f954a1e0a281430186047a942c5ad2507168451e52818db211d434d851f08b9333e1048ccf13d949fe1f38eb8a4fb1a9c33f4d419626350293dcab11cae2aa293cd0ed073149de14d86a0a4df0dac1b3818d24dd49d6199836724e70f8c1f28078a4e30cd430c836b06ce1924325818d09e649be1678078a4db107414c872b24d71fa4934c7750d39449616c9124a4cf0e141c38052a4cb05740c752638bc649860b085a4a4bf15ec2ad4fd98a8e3f6292ec333235d496e3dc87b507d6316292cc541162938be7178b28a4af158c322836ca4ab1b0c4585253837204628e6c5f9239949463e28bd502de0b6c58c524f92522aba926c02d005618c2925c065129a1b1a924c0f301f605a28e0d1c10b49491e51080190036005c489524586420de2921c18d01f9490637e8a94a47f29c454b8faf151148f669e8aa2a47702ac053827324731e8c137523383961e3c4bc88172463354c21b51dd88be158c068812d093628c28d3c6a50e721eec1e0843c802300448d351a5802246928d5c011235545560089154982f004460b51b1802246c277cc0111df145c60089170973b00445ce505d802241727b3c0111ecd3d8e0088f629ef300447bc409180220242798c0111e613d860088f60811f004404740438022010a049c0110125011600880449eb300447ac40478022011a7bdc0111ef51bc600886f09d4b00447524efb80223bea5cfc011173d31660088c58970700445c14b9780222e5a5a4c011169101e60088078968b00445a24b2980222ca25a3c011168d472607081cb186604b481c881d00a135be919801124721ee48e49231246e158c02291dd120a1a9404880410f0e25bc62d8ba103f635bc03980fb122e371448182730eb20c6a6b7c0110f0e25d4711892323921a9447e8c591652008c6b78948a47300448e49231246e158c0238777008606341ad80fd198225a28eed2392462472491d85810f3a48dc8ee87b8a47748ec3dc9231239223f491e8668a3bb158c0c691dca47b1b9c73f847d0ac548ee91891c90eaa19a291cd2312392156c91bc4f308f948d65e38ce6a46348c4919c95b23ae25a2918c92323921b8401186d712921a94916c78712ea388c6b7522b81ee1612905c4ed099d47de4b78c5b1399478622f89cca3bb0d6c07e51d780221ddc8ee51c98022475c3bb8043008e1ed48e487eb23c247da8e4d1d70046256c3c38977124247244b4520589d613328fec2c1240947c6163831aa3c70bfc13951e180221ddc04780930fee17d48eec57b1eb1475e0088777011e010c02380930f6a1eec6ad87f10782253c4ad840923ae47742fa8cc123be244a8eec5a516ee47660c38166a3af253c2048f1111fd472600887770086011c2bc8cc10b9e244c6b68922927326446258938a38f0afc14e51ad86422fea7aec5410ba62ec21e5c6d100460f2c4ad86a5235a00447ae83cb12b61b4401186d7120a23f459486a50f1225e440b897718aa25bc62d83ef006e23e445e8ba10e0e07ec1b680d101ea03ec48989670396137438491bb824e042c83d4f5d8796256c36880230dba1a9419989011eba253c2098bd29ebb00441998777011e02440498421235a1bec7ae87e9099a46e62f08968a35b46e48c443cb802223f459483ef1ace0f2a847c36906da0e1411343cb802223f459483ef0da2008c352808f0122253c21484090796423c1b48185184a2404491870521c714d46ee508f80460e1c1c2891312060c3486a892323ba23121e5c01111fa2ca41f7877707961ee400887a1211d0f2e008894f0eee0c7c02284090da2008c36f8091063623f459483ef0dae24143528041006e23e445e8e2f21c6034407a835d122609bc0e58903061a435446188c5117e398c42988a91c462f34093812d240248341bc8bd502122c6412683caa1c7004402280411e4e09dc3ce908f9eb225a2804c46b08ca2cda76bc7bb1dae158a6f7cba112fa37ba7ddc199024d3bae1038def83fe2ce2651c203064a0d32641c7ed0fc530ce1e9820b06a127762f1857493a30c1c1038252894b012c25249c98e3e1f8a4e0c2f90fc526e623086070c5926c617f8434935b2cf402684a5891212924d2c6030cb1268e206880893371fb43f243018c1a183c40142518b42093e290869a83bf1ca42f287e882df065c0cc87c681bf1fa43a787e4806b1a9458f4033861a0f5c75540318f6200be60988c0802b0b8c00a402583be07541a4401585ae10d2009c61521c500460b789a5006200540098011006600d44d880df12b600bc4e8824f13920db41e08025135a482c3528ca31302))) (q (q (ReplayFast.packedGroup 6 0x3da46c18d6d149133566fc8a51101e158c520855b1a9a187430d88fd01da288444d8a4d011a022c04480f321661e1c4bc881712de317c06287790b521a3434c8ed70f760c8c1e08a2d077e331e1fd8d5c901f18545228df914a233547088a490dfa0224045808d00d6185c2678cc70b4228f46e189570b5a28d440787bb0d4a381639f8535146133566638dc31322230c44d8a4d0c32185c47e8615148a37e452887750c0218cc3dd8cd50f0e0f0452489750dfa2d9432b8659090a28c4244848b14724a9c2bc4cc79472173c6e1899112ae226c5268615148a37e452886010156029c0458089011a331c7088a490dfa30ac52a85e1147a16b451a878912ea2d9432c822f101e1eec352863b0e8209cc702480f8c02226c5268615148a37e45288e1114921bf43c4897516ca1964117896f18be370c4ab88c30782203c5128e27061a47fa407c0ab014e09dc13981fb0c7a203c2b14cc78b9e370c4c8891d1186226c52686190c2e23f430a8a451bf229443ba86010116022404686330f7633543c383c1149225d437e8c2b16ca295432b86590bc2121451e8a310b5a14d4244848b146a17fc9538cc1198d384605680ab0116023437087650ed61fb439a4cd580d6023430a8617099e37e45288d5b14aa335470887c2a54f02bc04e89a10226288458e8407038210da719c165077937e671985c1146a37e42ad84550eea0234249857114714a8e357862a9c670224045808d1bf201ac71986150c2e133c2d08c729c6737e444d8a4d011602240468e330c3a186c47e878712de317c95190b3254e28d451c92af144203842db8a3d16ae28b419183cf06954abe3ba811323694a9e0468e330c3a4a9c30d88fd1bf2158c0618a392553186c3ba91b4a54f01ac94752a39c66186c30e88fd00d64a9c954861b0c3a23f45208a35254e37e43d68779011602240348067011a4abc0fd836d07ee2d5c95152af913629343c3896f18b618045d18a30a54f37e40458089011a031407985a5146a4a8e2db8a3c9fff317c1ef817f06a13986123826e9c67290444d8a4d0c02291406a86af1a9d37e66a38a550b9e367c6fc4e118c2a38ca6fcc89b19b523ee2ad856301da161229bc8fb0a6d350e0458089011a350a6e1c89b187a29326a3c08b0112023451c8d438bc231ca44dc89b146133be2d68a3c913701ac0468cef1482185430b84cf011602246a18e111a8e295444d85cf1cca16845288c738b6228f244dcd4714aa350c524853519de290430a8a450dfa31cc44d8a510fd61ed4352873f12ba24842ff8a390396370a6a3cd43149214d46778a410c2a291437e806b011a185c2678c730c02278404e89a119aa1f0c7018991132626546d38e231242349c87d873f0e8617fc51c86ad05ae05ec2bf8b411442070458c4d4399de290470c8a51113631ca67fc0f30ac533be6398ced146a28c46778a4918e6180467f80d5174628e44938bcd127e350c68792969a8729146778a490c421804034806b0d4a1bdc3a58a550e1e1f0c33f84ab19a933fe6778a491a8631cc3ce80ad015633fc6fc876699ff33bc5248d4318e61e743a38cfe9a8728e46778a49015a02ac6a18d470eca37e636892969a8f33bc52480ad01561a1c951876a9a8733bc52480ad0156022c04685c114a21fc43a58d4699f71e8413b4cef947231cc51885350af628d42bf8a211bf228a43008cef124e24bc5e689211a864a9c94e86fb0e0a295467d8e0e9a871a9435c8a510f6a1eec3f583e714aa41045164cef98e615ec51a8a3119de37e451487790c0202ac05386290c5a391c35281fb14a21ed43dd87a10f3a1fac1f3836b04f2295451680d1144a1c145918e611a8537e63108c730c0202ac0538069067e3ffc6fc861d147208ac2bd8cef146228d4314862d1c8e1a941048a51144a1ed4956c7a10f3a09e26fcca4501aa37e2955c8030b8e20a27ffca3118e63ffc6ba8a209fff01ac3108fff255228d4234892f11d60cfc29a85c12092294451287370c4201a403592ab148a1bcc35392a70f694aae3108c73011601a430e822b048e48ea954d28f0ac53ffe6398ced00ce0cfc6ba810498e701ac6398a350ab611547ff847ca54b2d4c4c38b209fff31cc51a855b08aa157c3ba808d0c32124c47e80c30aee28e275dc02f086d31ce75d92a51ffe290475d8c7314624a9e30085c1253a294438287eb14a931ce7ff8a411d76022c044808d0d4a1ae43538a51148a1fac3dd861d0c3629541e088fd0e0a4a9c6398b6513262c8c51687c30b9e174c5ab8a3ca54f1dd42428a390ae215dc2e78113144210240e588c90f953ffe75d8fff254b2924951c7f1252d4a860b285a89fff4a5c3ba8ebb25421eac3f58a55254628947ff8a30a547186405580a70116022404683850712091c8598a2108120c8413990690c76354a7ffc5350c2a291437e86190c2e23f4057860113c202744d0830d0e86255c4a98da7179a241c32c8d770912122c2ec8ffea543185452286fd0c0219945188a25253f0c3429a874312ae4a666d38d349d771dd43d28ebb0c6618d43da855b23b734bc5284ebb80d201ac75d929914a21ed4379861b23b627c451a51db94823aec524929914a21ed435291db14aa1c143008a31253b14d4234873f253745f43145299a3b6295475d8a4906e2290275dca4100d628c4947855b146a) (ReplayFast.packedGroup 6 0x72c18685350bfe247448f8c8111ce388c12c90490c4e34c271ac08b011202342e785d3147a38d42d252e185660ae421e52cb85620c3a864c5d721913fa620687c69c6b132c96f4e218d5e1814689862b0e7b0f040fd83668def1cf451286f7175d32fe35e8ce2975f102497046f78dee2ebc4c88c4b0f1229343828a490fe238d25d7c0890116023496e8a3d0dee1bec39e8a2508121efc21480d50e0a1c3c11c8a49148a38d436887f10d361a7452684cb0f124b7c4b68b2f248a3e0c5148c2514591bde39e8a2508121efc05680ab011602240468a510dee2ebc35c8a4925c61d943b387f30f3a1e443cf8a310c0608e471087190e3632fc4c892dd188228f451c85cf0b424b6c2b84cbf8812278405480a7013a26844548da723f60dfc32d832b065a041c2448143100628840858834975f294439e8a250812022c3df8089085246345148baf148a181438787c5131e304c4a087b10d020f041e4827b1d7228b25d7c73d144a102465f8a490e0a2ebc6c04cbf8112022c0468a510b6228f439e8a25231a28a437b84090f7e035405680ab25c61d943b3869b0fe6132c3c88e428def294439e8a25081218844f0809d00d2268403586a50df21bdc65f8a4d0f1225bc4b6897918262f3440b87b11dde31045ea81810b8a17e41ec8fe9087532fe39e8a250d4a4634514840925c60224045808d0b6228f43df84290c42035405680ab00d632fc3b485c1146a4b2c68e847d0ef64b963cb855a997f0224045808d0d4a16c451e87bf197e0cd497287b112fe2f3462092b59472173c3bf92b4a5cb0f041e48ebf14594b8e37d92e18f8a26443019298997f03543a492cb1a3a32fc96ac7950ef54b2e06a8067003e132c2d086a30b5237947a583b525931dfc3bd4cbf91fa2804697473d815a02ac053808b0e7a292496a86fb197e293433387690eca1fc43528a51259610249648985163d32fe39e8a4925aa1bec3c4896d179a25bc62d840913c202744d086030e321c6c3878a45146232fc52892551dde310474291cd07b20f6c6714cbf8112022c04692dd147a0354368869b0d3a132c96f8cbf0b494b7e044806725be007414d8166a5bf022c03488fd02ca0a7296ec5d318814b6e22b8492a5ab4b547208a4ca5ab102496a87c4a5b31b443da52d58e7a292433384090156029c045899125924b2e514838504f209dc1098246a59322a444e80ab014e0c8492292c9045e28d451c827316ba361a964c8a9113a02ac0538321248a08bc139827703f60e246da8a208e7b1cf43828e41149a25ee3bf8a388e7b1cf46218a4c8e7b1cdc3df862101aa02ac05480a7011601a404692d5146a28e439e8a21071215fc0a292cb196a1fd451887330e0a180c94e86a50d4e291434e87bb06ca0f9c849826e8e7b28e431092d5146a10244f0809d011602244d0808d03961cf42e785d70bb2174c51e897b118610dc21d82b1060a41ea4bdc1210112239c518853508d212842428579254e046239ec1cb0492102404e89a1185626444ca89971cc622a449088170b8617fc21b843b0a6614b4158873d259220a4906887112f54b5e81c881ca5ab28e405580a7011601a4035925f0af6361c23e802108a215dc6ef8dfb04563982969c6a516c14b46068834b01f228a2967cdd91441284623b8a10a5171dfc94552cda4423102965c0a9014e019c0a281430186040a964c9e1013a2684705c3051c154b1e360830b0e814b1638684190f894b0e1ec86c113014b0636087b105621d0295fc21b06d94af6205871b0f8921e60258878a577117c65d52b581aa16943bd83331c994ace0668e4d255f0ce447e52a987b210d227ec4fd0a161cfa942c4cb0b413b8e5f58d769bf31c3458c4cd98c06335a66ac3530ef52fbe399869c9137182c340480f87ce242206acdf914a2226c52692a90f0e25dc4bc8921102e035452a8cd90d4a1eec6ad83c11492203c51081cb1369203e771889b149a203c5208cd5146a1e1c4b78c5b1bf2294406a8a5519b21a946ad8a4917de187430d88fd1472022c044808d25664aba4dac9b50bfd33664078a411136293466a8a350f0e25bc62d860119b1035644d8a4d19aa28d43c3896d179a4aa461585c31462203c520889b149a335451a8ee30f0e25bc62d8df90c0202744d08ba319ae16fc06a82b70ce6409a771d2851472203c520889b149a335451a8df914a21dd4300808b011202343c3896f12da316c5978a3125622e8c66b84690aee1a9408387bb07824ad495d90b304120c84512837b1dc619a42048d60a57737e452883e7145a4ae61948814a56b0f0444d8a4d19aa28d43c38979102e25bc5f08a391bf229440458089011a288495b8a2907ce28b46af92b4a56f450c0708c9ca56b2954959c5e119dd4a1651c87750ae215d422c92b319aa28d40458089011a01ac47e861d099e4a12959ccd5146a022c044808d0192169467752a98b9e28e44078a411136293466a8a350eea1804046878712de316c5188ba325624aa42b852b188b2124a954ca3919aa203c520889b011a03542c3861d0c364abc47e52a7819216928ffc1d504193da615984349c2307cc1234dc38d4a1ce43dd83c1086935363c38b6d0c593356035880f251e33546fc8a51101e158c520855b1a9a187430d88fd01da288444d8a4d011a1e1c4bb8921018628c42c292a90b9e)) (q (ReplayFast.packedGroup 6 0x25d447486c30d8a093404e89a10b8e20b45a08897103a38140268c9a9fff29343c7896f18be1b0c362824d013a26847ff834906a2202c19385c1108e039a90bc29b0d3943468688ebaa3d72c7c85950d18dee295405680ab0d4a1abc94987649d7729343c3896f18261ec4526878712de304c8fc8a2d07ae434451447fd949a1ff45288ebb0f1e37444b78c1323f228b4868c33321a1477606a877aa1a325bc62d824d14422e840fd89810782170451a80f906d93d1e0838bc29d7729446e88de7811602240468d83a16634b61eb89808ffb1ff4518463198b6036c4f0809d134216fc2aa86310c52082c10186071671336e73e89e1013a26846518c33069a16fc8f58ce28ffb293466d8a490a6a1ed435287fd144a2f147344d0b98b6317c8bb47fd949a1ee41e087b50d4a0934510808b011202346858a350ffa42cc3c7896f18b6317c301862908be0c8496885628ffb342c51a87b50d4a093451080a9014e0e0c07c81450afa4bac3fe4d0b978e485a66dca310dee29546c1878712de316c52286050c421ed4352862919ae117c7a38a34849b336c6968a511ba209345a989750f0e293437b8a55011602240468de71a160f5c8594de799b634b45288dd121a209326e8c6f714aa1ae46f38a489b0b1ae48c64d2d99b6093449888170f720f040e584371a5a0f9c6e84d2d99b609345a989750f0e29343dc83c10116022404690b3049a24c44518321069603440708a351a3f361c51c4cdb849a2d4c4ba86f714aa347c3f58cda9a3f09345a9898712ea1bdc52a808b011202345288787149a1fbc52486b91a162c848594d0b8efa0354696877a849b180c37b8a55049a29246c28a511a16347c3f78a4d0f0e25e440b8ebb145a476e1fe90b89d771bdc52a8d851a16180c1268a491a3e1fbc52680d51d7628a41998cf999f21dea75dca5107ae46b268fca510dee29546f3862a9a171bdc52a8cf90dee29541268d8514a2072c06a809d011602244d0808d1a3e1dec69690b30412082c10183d71d7617142e38b4111223814461889d1a1610fc9598d470b493aee0458089011a31ca696c1cb066628b41e483fd1d761ec268fc24d14921bdc52a8d1f0e3e03540458069011a01ac352869d0d3634b451491a7099a008479683330539469e06a84cb1c8534b61268a490dee29546c28a511bce1fbc526878712f2205c36186c5039602744d0820907ae171c6964e05886e10f416c830e9a5b10dc21e8b4105b222441874d1f9b0a294452286af0c42347c3018d2c9b0b347c1268a490c061bdc52a86211b061fb43da86a51a5b18a422f8f469a3f28c451a824d14921bdc52a91db0c06335c4dac6a51ab50936301824d14a21ae4314845f186207ec39b86f714aa03544da87f90efa1dec68f8a25252a02ac05392ac9a3f08241868a29066628b44f8c3c9133126d64da8a4d049a29440e58a310f0e25dc49086b90dee295429a91890bfe1bec2e78e0f147126d6301824d14a21ae43148c3103f604840458089011a26d48598dc513e22892685c9e1013a26841eb915d255526d6301824d14a21ae431489b5144a08e497e8a3099cb19b43d349b58dee29543be83851a161ea2126c6f714aa093452687eb0f6a26d435286030242022c044808d216637145d08629144a07ec4f8cce50c42019c035923b146211a451a855f13e203f2672c6f714aa1df406a808b048e337e0f8877a936b072c37b8a550fd61ed43dc83c10d4a1df4045808907ce28b46c283fd0fc610dc37d88c51c463812126c78712f2205c4bb8c5512ea2d943018ce5136a072c126865719be1a943dd83c107ce374421b4cdf8c0634b4314424d99ca1e1c4bc881712ee31544ba8b650f0a188439b86030156029c0e591a7174218a40fd845f1a5a196c117856301a204b4126866919bd26d63c38979102e022c044808d216626d468f81cb234d347e046808b011242cc672878712ee31544ba8b650e6e180c6e28ba10c5228940fd8d1f0cb634b60e591dc9a3f1e1431080ab014e08bc3348272936b33942a6878712ee31544ba8b651c46180c4f0809d1342269432b9057136a2e84314873f0e824bdc10584410a6a14b416b846d119e235c59e8e8500ca043446a49b58f0e25d4711905716ca180c32b89a512f2205c4bb892118aa02744d086a50d7a1eec1e081cb136a00546ae916d06ee2352672c78712ea388c67286fb20ae2d943018657134a28d44bc881712ee248404e89a11a3e1a9435e87bb0782072c4da80152466170c8b64d1f8c06347a672ca351a5a3394514530181aa022c03487bb0d3a0f9c799829c99cb1e1c4ba88e90f0a188439b860301aa02ac053808b00d228c43348ce519ae2e8c29a8469148a1a940fd90490d3a1eec51283e7212609ca696ca350f0e25bc62f8be10c06278404e89a101c2328c5188cd708d21aec35e8d2ca5ff0c841be4f478ab63d1c2b152fd839614d404e89a100960c34971825710fa21ec6408c5511d623144ab812d2092129c4e290d50e8a1d0c0be846705720b9c8b652fb87b21ec297cc9e1013a2684085810916354bde30481d50c554bd630286a71a9d4bce2eb8c7ca5e31c6c3e282e313493c1e1e88f06a5df47842ad52ed88be18a2975c1fb1bab1e1c6ea896ea3ef47dc3c34c7998f20df24f8c01f13e14ba600f80fca5cf36a43e552e38096) (q (ReplayFast.packedGroup 6 0x34e43c3855f12da2f3406a808d191237ec7218a390ae61e042e78c4114a934e668f8d1d009e290437b82211a7215648de836c9a73013c52086f70442347c3c287ad01aa01a4035864b0c9a198c37a8787149228c42c289750a6a388c39f85630e0a03cc52a88fd0f023cca68fc6f7009e290406a80ab014e022c033801f004211dc68f855b0ac615f4518878701fa25d41108e230c96198c52485350e7e1c1452a87810ef60d5c7304d1f809e290423b87850ab6158c6f38d0181f21612676d2b319da28b4679c33b255d33b60458089011a336c209897f0b622f3451e910f0f8d33a61108d0099b70f3c3d846318b020e243184c9b8b9e28e46c3857b1d6e377c629484f8812491237bca25013a268437b8a4d04721e244b7897512da304c43d8b65165e213c674865b0cba1ec43b78c9b0b8a171c1be83791682068466d8a390f022952674c78912da2f344ba887b12de304c11c89e1013a268451c878114aa3bbc3d885c50b8e326c5a08cdb0f861f1420c916099b7278404e871b0e322c6264dc2b50562094a427c6f7149a28943c4896d165e25d45b2896f182608e406a808b011202343d8877b0b620c7c51e837907f6213c522860b1a4e196452a86fb1a8e1fa2427c0d50ef6213c0278a4101aa01a419d8339066623f411284770c9a192c3678670909f28b472683cf0b52469c51446f799da1bda3fec0d118aa04b237bc04f148228943fe86f71492198475b8a388def28c437b8a210a6a213c473904908be497c51c484f8a6a255c73447fd944a1bdc510804f148228c43fe8661109e2922181c239064214d40258c811152239c12b825506fa4124253830303fa110424592f8909f14d4025809d1342213a3feca31144a1bdc510804b013a26843fe8a490a6a213e0e5830d1cd2255c4ae895f1902239c490881704ae096482484a70bfe10f421d917b05c60ad4271916c8ffb39b452a8a2514622884025808b011202340e58e9714521ff44278bcd25ba310495a8a3c8ffb04b40688d1e8def022c044808d1bb216048598b1f07ae261444e855f06424b42318d28b0f5513fe6098b1e849b0f5c50e404f809e1bdc52a824d0efa4772126c04f0dee295427f87fd06b6093435287bb14a21ae46e887ef1491093627f83350ffa0d743188a25066628b437b8a55009e1df41268a21193632d43f587ef14a229241e491f9005e27a264dc24d144235d402747fd849a288402784ff070e0cdc05480a7011204ec0a2857f023d13fe27f804f0dee29543f587b907821ed4352808d01160224859831f0c4201a403387fd07e113fe02786f714aa294464d87ef14921ae427f4c9b94a2374427fc08d01160224859831f0c4201a41eb84ff145a1ff619c822b0c623a0c5124631809e093451080ab014e022c1c48e6089ff0f5c18f804f049a288405580a7011647e44c2889d13da0d2451281fb071209bc0f88246809f013c64d862100d213fc31883fb07fa28b43fe8a2907ce49fc1998367103707a411347fd8dee29543fe8c9b0fda292427f8a25061a29343c3897510f608248f446318dee29543fe8c9b149a1e1c4bc88170fda292427f8a25061a10d41e0843b12ea388c3dd86a50bfa39a227fcc9b149a013c3c3896d165e25bc62d8631145a206c11784ff06f2491418f8cdb145207ec1f3836689ff18c4516804f193633a451483e7066613fc1b34ce98dee29543fe8c9b080e101440d822f149a013c3c3896d165e25d4711896f18be1fb4524824d1442278405480a7013a2684190837d020e04ec0688c3306960f041ea842b1eee3a8c3dd481b8c6228b40278a4d0f0e25bc62d86210156029c045808900d2023413781fb19b6206c1fd84ff216608ac4b991ad06723b6227fc1fb149a326c3c3896f18b613fa66dcc9b0ede0c84315880f145127461f387ba9037029c055804f04de07ec3188a2d193629343c3896d165e25bc62f8c5b049a2884054837b020e04ec068834d145213fe1f384fe8c63326c526804f0f0e25b4597896f18be316c1268a21015602a405383fd06520de41bd822f020e09bc09d81fb19d628a41b284ff99d21eea027ca4d0dee29543fe8c9b0f0e25b4597896f18be1fb4524824d144202ac053808b011202340278a2d06520ff41bc822f09fe28941c190b319d607ec13987fd0dee295464d87ed0c4219a227fc979102e25d471189e1013a26844f4830d046a0f041e283c71a0a1eec7bb8e6a809f0e4c52686f714aa1ff464d878712f2205c4ba887b1c461fb4524824d1442278404e863114520e0c1f38a250f760c3435287450e8234c427f85331a0a274474282391036013c12b49d18dee29543fe8c9b0fda29241868979102e25d443d87ad013a26842028235086a05e44e888bb91760f82318ccf3146a0c8437b8a550ffa326c526878712de317c73e833f071a09244ba88e917c225b43f68a49049a02744d08cdb0c621aec35e8b41103a013469c8a3099e70c84526878712de317c1268a211d760f049688cf30abd3aee64d8a4d0f0e25bc62d87bb0d4a3aec4b78c5b049a288409c91e10ac53aee64d87bb0d4a4bba64dc7fd19361cdc3fc4c9b9936292452887fd049a288406a8ebb0d5e29148688f2f0e9e1d543108d411fff170451a80f90ac5326e528808b011202348598ebb149a0f5c7ff82091462189c3c78979102e) (ReplayFast.packedGroup 6 0x292437b86c10d7e029c52a85350152117c04e89a10f0e2f444ba8c4b081623a464d85c706b345b4250406b815201ac23d8453003e28d40538303149203540458089011a16b451e8359148a393452887bb101a1dec4f0877f1bca16824f0ca491c9a2944053830310331fdc3da480d8112019c6b885a886b3022c04680a9014e0c0c0358e3508f5029e1818359149a34345288d2f009e2904054847706b229340538a45011a322451c877d01aa1dec046806b0af6361c2bb8571018e377c2f088fd0f521f5478a43599472013c52080a9103211dc40680d500d2019c3c08c471c860d6419c83f090330c0c0538a45101a02a406a808b00d611ec01084530d4247f467c480d8606029c5228a490f0a14d4054845f009e290406a89e1013a022c044808d101a00840e98a29063e34740fa833903d642cc34e8a2d0c921e1c37d83fd078619c44ba896d12f246248d682491c4623a45978817056e083c40c84a120c621bc2458b189453035467c480d86060d6451a87bb252d0d66054804f1482035423b8cf911fa0c0c0538a45011a02a464480d5011601a4035833b01960a7435084cd178628e2053c3031492393452887bb14920c0c7268a511a1a293451486ab0d5a029a1a9c1c51019029e0278a410a6a02a422f80d500d2019c37e860b14721e043c389751c4623a45b28e270952196411780a708ee311c68e8cf2814f28943c3896f18be2f841e080a908be035405580a7013a022c04489a1011a28d43bd8359063e09bc1a990b3256e39f49174a29a45a2922181ca4919d201a403583030dea33543f58a2899ab01a403583030dea013c52080a90c7e03540338e610efa1e9c3dc8cd508ee1dec7218cf399e60fc266ac0a9011a0c0c74080d5011602240348067146a33541f8877b075616a46774e61860628a652286a514522922726c6a90ded28a629a8a289c6b1ccc5894e17809e290405680ab1c2d37e62e38fc69b3314d48c44d8f86920d4419380e699db034c1a6435f81aa022c0468a550e661a7471a869a815303540278a410152191c68f8a4906be33a65268535060629143528b5d8dfa46221afc0d5009e290405486471a3e292429a806900d60c0c37a8a450d4a192c51c808b011a1cc45ae8a290efe03543f587b90f4e0d7c6cc4b5d94721dfc06a806900ce33a451487eb0ef61ee48fa87e29453182c52486fd011602240468a550e7e25544a98941179a19fc6bb84ab0b9e174c941425980960962054c0a914710c0e0278a410d4a1b5c67640a98606292468f804f148219845268663144a2d745148d8f047202a43c08a550f1e25d44b68b65165e37e43b791fa9bf3349c522804f14820354326821b011601a432c86fb0d3a0a747ff8a5116e70f9c87540a981aa02a4083878d12da2cbc5b9837c8153013c52080d51a3e193405480a70ef60d741aa813a9b1f013c52080d51a3e19340fd8a4d144231d6025823918012d76181804f148229243308a4d0f1a25bc62f8d1f01aa0c8463a8a350c9a2d742b14d1f809e290435286e119d931d60278a4114921984526878d12da2cbc3318a2504720c841bc83fb12ea2d948fd8a550f02347c3f1875518e9347e37d8b7b0cb131d63c0854d149202b405587670fd21fb42f090ab14a10c0e0278a4101aa01a429a8c75149a199451283031186255c68f830d1cd21d0c35286fb0dfa2d243268a4503d21a7268fca2524be28d429a8d1f1442278404e89a1061a072c73487431a0a4b84383870920f5347e3bf804f1482035405480a7070e15fc0a28e690d4a19341ae877a860731d4526804f1482199492f83031b4e22a4640890b24be28d40278a410cca289468f8a210096363a68fc04f1482199451282390152029c1c3857f028a050c068810706fa1dbc3b8865b0aae126c6c74303915228943bf80a9014e022c0448067011a42cc190823906060df451081070afe04f40818577003e124a63acc3d18e933b637b8a5098eb1e1429a873718ea1a9468f8a550fee1ed452886a90d7e1b046768a449a3f31d4352804f148203543c08d1f0f7619341acc1fb078203540458089011a1dec1ac91ad2165347e29a8c75123a1e1439b8a510ff21aa45228d1f0bfe17040e58a35201e288268fc78101aa022c044808d0b9e1f941fd85b1147a16842658e4321660f5c8e64ced8e6e03540458089011a1efc64d85cf0ba628f42d08e3517dd326e4c89207123a278404e89a10b8e17fc3e18b4102de37e263ac9570a6a1bdc39f8a51009e290437d80d500d2019c38286fd14aa29143c086d70d3a43ac98083f107521dea37bc6f71a5d25ee1e78a1c8def347c52686f70c6228844bd8c9b14a925ee0278a411a3e29344bd86f70ac611dc046808b011233a4859866501aa02ac053877d0ef633b447e8247067609cc51681fb175231d458f4ced809e290405580a7042a07c4139497b9a3e293437b863119d2035403380fd12f6031c6884631809e2904332863092f72954046808b01121bdc68f8a4d19d242cc03380fd003e33b44bd4c9b811a022c0448ce92166013c5208665193637ee1eb8de788122e6c6204ce9809e290433280ab014e33a24bdcd1f149a03544bd877a9ba30c8469cc78b12de317c7244d1f99a20234045808923d6347c37b804f1482088468e8d391aeb03e46a3c38306d534e669c855b1a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48f691e8a78a64b1a944c05323852e0062990c32907312dae5b58ceaa27f44fc4c8531f8c164aca98ec78920f20e6298dcc170f754c661de81b302d14c5e1db83bd083e05a298ad30715bd4c4e3dd931187d64c3e1f48078a61b1ee43da83eb182d4c2e25688089e73025c79c530983f646b2983c5b115a94c163f6925a9b970d9c6e5836ca6071bf456d4b8b8c0a344c3578b8a9ed30ae47b4409b856a026a118c32b046247ea980cb2325fb263c97cc8b31d314bbe14783b6979f2f3c59152eb8fc61f9417a8521002d4b9e1d9910aa5bf1c843918016a4cf499c30d861d1205499e34d86a105ea1c84443404f809e499a937c04f24dd49d60279274a4b7013c92d5271809e49c2008c04f0021469602791a4a357013c8d54c17809e305a8d8c04f23613be60278ef8a2e3013c8b84b9d809e2e72237c04f08dd3d9e0278f669ec7013c7b14f79809e3de27b0c04f1ec100660278018802f013c00b401b809e006a7bec04f1ef91bc602786f09d4b013c7524efb809e3bea73fc04f1cfd31660278c589707013c5c14b97809e2e5a029c04f00a50156027805480f3013c03c4b45809e2d12594c04f16512d1e0278b46a5a3150c2a28b1ca59f082c5d082b906914ad6368869ea5670c8c58a52af9052052441a52a38c0a4a8a956c2cb04554aae30b861912b54a5e166836c8107013c00d80829d2b013c2f285e71d294a562798562a527013c11091830c9613cc937529188122c12945cba5165e215c941c76f06f94a06204837aa4e7013c939402fa1ba00bc8fc527d8ef21dd45b8861712053dee3c583fd1ef549de0278b290d3949060278079247712fc2d04887809e006c443523384420daa8ffc51b0b4147f606181189dfb10741db82f50fd111c60dd8efc838711c40e185fea3eb122c29484a6a3d708e430182090c5a249c4988b2f10fe228c1bc825308560d228eec7cb238f36a44d251bd8e0a4b9c63643cb809e005c00d83caa34f1a8434d82f5053945ee0278019002e006c48051558d36455434f51738eea1f6c34d5163908621228b0c04f0e3e3d8434f87e322ab1874885c2f3053938be0278e2f0f69434628b84570999424e01084c7053d418e19d8339122d35c60d88d70a0bb06ec606504582ba0ef2804c2930d393ffe54b8a9306e22a6a7f5ccd123f13f4611c91fe9f8f182c33f45318a62119c2504f87a30e22046714f7b92f2205c4b68b2f12de22cc60983c9065247e488c8f8307360e6427381750d52338c00a81dd22153dde39287e09ebf08bc4d24f15822e023a775c50f217d3aee4c78b229d47104c1948380822304440474e97800e2a22657ccaf188139ae0e28c349cc32c8c65791f89cb7232c4c787cc9c9b338c44082849c872a7471ac70f1529387e7c391f89c33304c8fc4e178e1e2eba6f2c3291511377e553820914e5376654483c9247d35c606481669713013c3f28b890fc1359652c91db151135862348e1e9a8b013c00b91549a87490454b4d2f852a0eda68fc3f50b4134767f58dd299f303844124cf3831a0fe2674c5e90e521f8266ac2fb0e61326e02780190036005c4b24c6585da09da5c4c1b717112dee56b8adb14f20f5c35c8e8294ab0be404ec04f0139294635786b915b21c7c56d4a4584922912002c33f000912e630d84b8949b1acc6b24a498eea3dea397c04f030a01e2396c72d01321cba522c7bf000d29060158eea947300ac80440058f7e001225cc4b92501284622a8a10946b1de478a4a318c0a49f2516c5211ebd241e3058906945300fc8b04a258c3a49da510c44322e527863be91a883c70ab40f149a18c2e3f4247ec2f12125203631c92908def07d48fe40d583d2471a056c0c922c502ae07680ce8153013c632409d80324172027c04f14610236822834c8117317c739408988263e0a033c35d0ac5013e0548a4d00ce347c06a804f1482198432481fb013a29440458089011a02ac4c8889d015a42cc318c3d71b9d02b60548a4d00ce347c70b87ef14aa02ac4cb88170812027452886f70f5e170421b8a3503964b3a055c0a9149a019c68f8e170fde295405580ad009e29043308e590ec902a604e8a5114721e1c406878112da2cbc0338d1f009e290406a80ad01561dec18f80a90eca198c512823906f20fec6a187e8815328e4406878101aa02a43c3896f0ef60c7c4ba8b6500ce347c0278a410116022404686fb16f61c7c64486591d02232c318874f0faa19242bc85a103d6032c51e88fd0a8211dc51a463180ce347c0278a41015a02ac318876a901b02743c3896d179a1e140338d1f015a02ac52a87f31cb518c63318d44860723c458c409d80ce347c6b0804f1482019c70c8a4d1a3e02a406a808b011202343c3896d179a02743dd83e7145a3cf459185cf0ba61bec51e85a10b4a3a0422992df0d3902760278a4100ce3864526878712da2cbc0458089011a42cc04e8663144a029e2048239248902760278a4100ce38645268d1f01aa19240fd806880d7354c1a440698f760f048d64067814e02340548c89009e2904181809d00d61ed43fb87bb08ee28e42bd8d8701aa01a4033877f0aee1dec72180c3255e0fc21afc3390ef5027652480a714aa1c140538a5500d629245288e4d148a0c0c29a809d149a0d7c0458089011a1f0c4ca89210bfe072c5108dd90c6242cc9108a24813b) (ReplayFast.packedGroup 6 0x13bc24152a580ea01dc1fb4f23a76a417400c8f232782511c95253c18c32190ca2052a59e464ed482e8019083a4e2c1d387bb1d0216842e7833905da0bec1fd845f283250747e593f10cce4a9457a8b0b15fa2c0c3e386a727814a9679292a50f8e26444c78e63182618a4a2ac7b128a70f5c54952a595ee2a7458292a51e914fc69e794450f8e50cc4c88e6327e1511657b8a9d150e3d448c6541d80425074a22932f0cd9513610b82d0a88b1d9c277847ca83b1e7c3c88f28a8333c8c9c583a70f764ed474085a10b9e417400c841d07f6117c9f64f23a76a507482e801905e60bec05483fb288a1864321869d03f25064740831f066a4e2c2d08f23028e061c3dd944d0cc219942bd8adf289f376456d944f28a32aa45caca7f172a3ebaa27c6fd0d524da40198a72a89b02a400c82f30c3207e419a831f08460fec2f0940ba8162b7aa25c7f50f51506600e9419271551267f890dca8733c94a1c8af4a88b5114a23c61d2851511604a8021003a4e2ca21c167287701d423e541da76a0084a0e943b0c32190ca20801902c606ec2d38e81098611eaa20c33905ee50fe14a81f8a87b107420f8018a877008423f543995fa1a9c5815437961250d657b8aff246a2c12a19ca7d15de50c680d942f9b52395aa16cacb15922b3453b86ff175d50ae3e2870515b550a617d82f30d39509e5438b35161150964598c9ea8470f247745421a7d62c22a0fc78d16115076010847b00ea13ac791cf23283706ec0d985a69e4700747915419a82a157aa0bcab1154e0dc45555415830a059aa09c007155d50465e6901aa81b2bd4a068b02a81f0c8c64f540d99ce2bf2a05d3ad12de22cc5478c9f15454ed69da94098132025c21054078c161962a02caab152e417c5345403960e2c0c57e8a850dfa50063058e12a7ff204456553fd8c524fee2e08ac8a7f317942d353e58b9e4fb29dac09906724ed48e083b327ca18643218663278d4f96010847d09d64f929fbcae127ea3f2c731862d15ad4fd64c887c6a7e7398c56b93f19f964fbe3168f45152a082453f53eda7d230a49f5cafb15e62c1c80d8c7f1e894fa65848b0b0f0e2db47a44bf59f962fd47e48d4d21954f9e4088afaa7cb2c949e14bf58f8a26447318c4b0c5a2fd29f1cd4d15ed4f861048d4ca7bf0c649eec7f30ecd4f6e33293c6a7b308e4408532f870a4cba9ebc99127ab398c3148ad6a7a70e141b353d195862bfc7a4917d180d4f3e57a8a85153647ae19091eaa79b0dc456b53cb9322369c6938ad8a7932c144088af89eaf3d5c5334fcb8c063f2a9e3c24503f14f162e08acea76b4ed49e1c099012e10a29e0cc7f0c514efe1b3836d070603fa9dec6051a994eee56b8adb19ce2b629dac339276a1df45b885e5276a1df419c85a10ef612ec94753b98b822b129dbc5a7074e1eea9dac3390cd2186432193b5238211e41d983a702ba19c40fc807904be0b429dac5e5004211ec27585a0a767170454653b186422cd29d7c96f275b1e1c56e53ab95322a5c54a923515254ea61f58078a74f05740c683bca7471efc00b801b0eee1dd437d870f12923a949d1829300f24e960ae877f0eee16942f1856f0ad2005c04193a508520ee29d2c01700820f04939818b031a42cc2af813d0642259c8a19246a7470a4c14c829b0eea01d426193a327421a6c36c8b290b52058c0b290a10036326c8e7d1cf12094e8e14985df26694e8603c84c31ec14e7e199869d0da63bec822d27320894e7617b8428823f06c4064811ea737082412a5399965a26929cbc33b077d4e56207841116314e4e2bb85750a3a4ac29c8c237271f1c4c32c50a18032428268ec60b1a3934961998d24a71b0c7c194836d07ce2ac29c5d1c11d0216a29c4d33f06d9451e8a38562a70f1ee43da86d7182e061c0c69385a38216a47408562a7071d9c3b082e9057a198c18c538182c616929bfccd116414df604a80970e614dee3319292a6f30cc46c953778ef60cd419b8046a6eb1de41b54117822e15e29b9c215161d2f161868bc4a577388c474873f257612829b8c57d18d548be0e481cb245d4dbe40e804c9f7f03e44874e6b9cd610ea5e2cbc51a61052e0a58fbea6db1fb4996536b8d5200ca8bfce090d4e45fa9b4c3cf19b62236446839a99071c9c6415367879e3ba29b2c8971c094d8e0e583d7164238129b0c1f71de94d7e00d84911ef94d76265869aa6b70f5c21b48dd91ba20a29acc9210bfd428600b801b129d071e0e390a0a6af21c441453558996469a9a9c30d1d554d4600d8017003225a29a7c7f90fc94d3661f9330a69709dc13a82c50635315e39487e88253012c3c78c57025130060258c00a693088c937864c9efb3df42bc534780ae160c0a053458bd215e29a1c723062a1d929a0c1f103d609ca99fc337066a253a99ec69f0d3607dc14e52138e2e484a99dc3e713a20da407a8c58a6731d743aa82d0a66f361c92f818d09e601e299ac5a50b420574261807897eb1e2c57949a98812194430689a882f70f5c46189851322487421b8b1f056649440bd8bf4a66710d463183489def0fa477b49a987ae0c843e28991131e265c44e88a91826205c1bc837b163e06a41a5802502fe139c4d448118e1e2044693504ba0960e62998c30d21a94cbe1098366a65b1ee43da932b8dce46aa994cd5f1fe24b72993cfaf14f1)) (q (ReplayFast.packedGroup 6 0x3594a0793af154e2aa462d8f42a9d72abc54d910314d953a64548c4b0f123e0c55654e78e0a1c3c57c54dba2d61dfca6d857684530ccc11454e58cc211f2a71c2f305da0b42a70c2930d41537e20e841f003617943928522a9bb198c23e54db8bbe3512a6cc78912da2f343e28e352036535e9d88a7ea84f2a741909426a9ab24146a6895a84530ce41144f238ef2187479154d38d421a7426486fb0f8a4282782c5e50e523c12a68c71f0d39533e2f08e1ca8370ccca0d54cda8520a4c34e86a109921ccaa5ec7f70f7152565848afb150652f45804dd9a92a2b82136cdd9153504fe09e826d027d532e3bd8f33066e023aa59c09129655326565901b15a53a9e57d8b07157e2c049b38ea7180d531e17d87e0a98b07e404854c1955e52fe54d907587861f6a791c0cf011d35065578b0720ea2a1269ec8a918961e245568d3d15051f6e5578b031f5e2a12240cbc71e7d109e1fd8f230902109c6a086350c8650a4a5f847720ba11e43ed94c1296a024ca5b86610e661a7414983af00f232a4a61d3a50be953063ed942916ae4cd42d2809305260e9c34e82d10ea61cca3edc7db0fbe1f7434e83af0ef51f6e99a85a505260ec434e87db195152fea3981bb084e12046a086352852530479183fb293e3e04290801b297e52daa60cd410c6a109c24094730fbe1f7434e83af195151cea4f85a0a83749cc1b64d41a83635042138d1f28e61204791905d296a0fec6bc8f810b5214841d9801b0d4252dc3ba948526a1506e2138d1f09021f7ca0d5473884e120417d941b9af23e026a0c42709023c8c1fa941b254216846a08f810a4251ca7c0c69f076616a26a0c2fb16260242213cd4120ba120431a94291f02109aa5bc01712713e067c0905d0902350431a94291e4611dca5b8a2d002e46e2a5bd429296e109aa5fc6610e6552de9db80432833011c5e189689f0312046a0863528523c8ca0c81bb145a52dc64d8f810f6952de0dd94b3802e006c50c54198902350431a8f23250a45529dbcf0f002d4556a4f915508f53e063eb84269a834174210848105f635047c051d395e62c24a0c8b06a2ab01dc8d34f8185f63e048aa44819e461204321948b23a652dca5987b50f760fa41f5807909d64edc3eb8428a9673c8c24091d30c6a0feca598477271652c40b283b10ef61f7449c86610cca52fa49cc94f0b9e24e2a5fc94f1292008c48194bda8e252ee6d4901aa2cf51c418686fd0d52459aa59cf230902190c8e994b7296552e63c3941112d924e649c87c6a96752cca458428a96f026417982ed1d024a842d48091074e057423a9498a96b005c28c92a0a967522c20e94b10bca51aaa58cb5728ae16829b3caad15f62c1c5809367153152be8cf87c71322263c6d38c13295652b657e8e57150952ae2e08acb1dd22b32a54c32326d1529e2bc85710afe02b2a52c5c1160d528e099826ea4f749ec53954a18a7e148aa4bd497155d527e275845308f552766a28c890af1474e8e98422a9372ab454c8323073552661688078a92f001454d54959546001454744a38946269aa48caff0d522c128e9d48b090218d4791949108ee4e2c8e987dd0ef60334a49c091084152468e987d70bc21ed4a47d3b915bd523650c8964a917025c740941a9b370c8c6cd5443a8264b249d9800527ef170455052c9800e2ac25dbcbb71365474e2d285a10366474c7404d4b8ef616942d080cd28ad120624094431e464e2c0b294570b42173c1d387bb076205741d9905d07f6117c6a58429244a0264176809108e6115403c82d1259207ec9fb54898e1e1f32964d3b52592521e3f987670cd1352e2d0841d164a1f7400d8d4aa90b15ec7ac54579d02114c0495443a8861ed46bc94570b41520e1cd90ed1abd4f4658593d11609377e6ef8a88a90351742af5443a886108aa24d4491e7951fe9da87670f3a1fcaa21d38b0366347c2f287df0fae17849da947f0036005ca21547f88be0bb43b3947d95be2b5c7928fcb28b551d68fc8aa2a8bf2aa45538aad246a2aaa9f6c38306d14ed6277853a9a3f35e42d0448189020fd468f93b70f6a1f5c9f6941b0851347e9f683fb08be51d49da945f1a3d51ee00b8022a7cb25948e7894ea76b12049f693e507ea506c9da866708fe120c00d845500ee16a42d0852107624f0418c8766a7cb51d41fd845f27ca347aa3cc96512b62524482878728ef2db47a2547587ea506c5929473803611faa38c239167d4fb624083f51e460fec17d841d05da16a42d08165074e0ec404887bb27d951be7e5878912de25d44b68c5b11d22f3485e87c700762bdc5698aff1a9a29342e1820319c640d459e80b1197937f66fe93f528db22a46784dfd9bfa2c229f6c455276a117c9f6945f8b9e4ff29f6c5cf0ece4fb49e0c7910ef512061fa941b1e464f04a36842707ea506c592848128be169aa36c3f52836109c1fa8b2509024fe4a35c01b28d3005ca33cc9b143317044b344818036005c50c8480a8cb47643dd5463830e35c2a30caf715fe339c582545f8fae1ed2a2ec0c528294f061fa85a9012a4f02a2dc62916a62a8c4c391f8a8b34f1458354578fae108a9fecfcb233e1f1c4c88e6316863c949fe4b4395ea2bf45a18b02a88f3c943d84f4996163d447a4941d962e47e2a0cc37116014fc65f5942a9e933d2458553c188fe120c00f8a18a76b) (ReplayFast.packedGroup 6 0x1e043e885a109d646ac6f2814707822b743c3896f11663dcc55148fd8b4a16a42f28e80904339e409f87bb07821ed46ad86430c6a117c2c48b272a1a179c2f087d10faa1deca8c869b0d3a0c7c275827b12d60b0437b91ab00f223f4048816d015e11ec338854d0492502c090882115562c041fe931c90432b743c7882101ce19f4547482192ea23a44b788b31082211c6248821009a3244a95c39f073206740a9550d964e39e409f87bb07821ed46ad863508be16942d08147030e13ac6b880792356548416094f124ee064437d87cf0ef60c7c2498bc315ba1e3c4b788b32a1a2aac54b83fd1b3554363c7896d165e25d44748e2319fa2a8c55a89bf151e14d41fe8815294719f425083790162122c2448b1ca81701541c7826ea4073ebc54142b38e860acc39f425f873e0e6c16f8286827f04fc2f38e791d4e19cc04a86430c6a188422f92030b4a13ac0ab81612a2201e40478697054a502c3bb878103f24f1c130825f05a211ec1e083f306d603e456e8adf0f0e25d44bb88e918aa128c55190bd0b8e26042738065129a3dec363540b827e179c2138de9269d3a9e2f380971d0216826f4c5e7012e480c2d284eb1d021c7ca884d97802e056ca908078827f39e409f86430c6a109c753940b2a1a1ddc3c08de90ce22c9c3fc952b002e1caca9095170d3a1f9c47e855f12d6167c2c28d972946033aa95d52b2ac3020c00c917b1936008c45e88f91ef55436a058ea7164e109c3fc950c9923324454f5555976a26baa86c7e50fc61784a74c72b26a1502e09f8ea7164e4ed473c86430c6a1c7c34e940b29d216943e89382a9d31c7c34e95192aa655547b3540b9d4e39e431a871f027e2c9ca8c866300ae109c3bd8eb3063e543406383370196157c1c68585027606fcaae8aad15062a6411c83fd19ea53a44614ea79cf204fc32184272716051ca2e855f2ac2502c3bb87810ce216146a383f306da3794753540b828e18d43bd947f019a17942f0831f0ff21f8c3988091066a3a9ea058ea70f0e25d47118adf07fa2aa454f8c071555558673c813f0cc6015c9c5945d0abe190c31a84272ac217842f28585276a558c3bb87d10fb2047c3b395671ece0c4ca785567830e060c1b69565871a04eaab1c66300ae51743bd8e4b019a060c08f813b063e0e3419a950caac3198ca3f87812aba2b72aafc3291ee555763c3896d165e556e55183fd247901b61e4806caab30064a335557a8e229daa39d40715f904fe73c8635027e2c9ca395555aa4253c2aa9c07302b65546048829caa9b2ab4541918b160152ce2e08a3313762b347bd8aa09bd337a42d05473a93e4554a9c801893e31794a598964827f109c73c89f10ff2553c2d4813f1c9601d423d413fa8e6190caa6813eaa9f3a0483c85e50fcd04fea2c949f08f6160c56f86710b4216a4a8a8075035e051c6b8836d027e327aaa6d2a508f527c6a398e790c8618d4331949f08f6160c02b85a10b52545403a84ef0bca051ca788e4b1ae21c9c3bd87d10ece0bfc95281cd06da04f46a08c9f155a27c45414c9f9bca1e1c4b789791166205c5518d6507fa327aa39c5e128e5552e6a686290d7a55269ab820caa8f05fc65e5545861a29f2aa1c3291195550630e953f8186010aa9ec167264614842d3553b95924ebe9d78ad0aa2f54e426195190d3a0a34a8b55398d360bd4350553796462a9aa9ac7051e7a2aaa8e7c017193600648e790a0aa671a7c04c829caa632f1c6f8552f848207e2a96c34b152537c600b8df0aa571caca8c8090aa5341840484df1993600644828df10045549e10881f8aa4b2abc5918b0aaa4702543999510aa431cac146869caa3f0584047547f8fd241e42d04e799cf219a2428cc7f10a14ebe1b88acca67b541468f50798a363a0273cd3af28fe356c33794dd00ea01dc275847f1a3e16a4a8a90870f76173c0a38f4b0abe0f0496f933d0d3e026413d85f50afa41e4a8f8aad14b61e1c0e584091cf1547e2018f3d1f9a0e7283ccab116121e1c1949078aa3b3f341cc551b879e0e7aa8cc61d26461a72a84c61d05221a82a3fd509275e19bca6e807500ee13ac23f8d1f0b5254548438f4b003a4b7c34f829d0abe026418a947eaa23055c0b0951100f12db65b68bbeaa2f01e414e80f1012154562d095030b51544e6ef8bbeaa2341840474d2183960f24690550fa8ba0db2a86c9031202256ca85c3fd166954269d7871f1af211f423f8d1f0cde1a6c34f85a9240617843bc827b028e51742af8585254a4fb456e878712de22cc6f28aa307fa0e826f2c3211bc9541e39a93de9fe33cf47f88d5eaa0b4e2c2af9503836a5172a7fc5cf29e94ebe68f93af1af211f423f85a900ea3d2c062855f1e3a15a43c14a018b9e117c50093e8a9eb1e1c4b68bcd28431f1c3e1870f29e92806a10878712de25b462d8bcd2a021f1c428c41329fd05060a28a0110a20502a80caaf202e2bf2a7fcaa71e8a2aa2a7ec24305460bf2a7dcaa71552377c302862ca9f3100c55354f788062abaa7ac403155150865568413284153ce1048a9aa9e3005c0b34d41955e0ff46a054ef8c3e07dc00c81f30e4e1f8c3ae82fca0f341e41cf54ed8b822b2a9d7cd7908fa19bc03a84ef0b522c9490185a102ce005c39383150ece1f4478e4f4395be3d0c860c3fd15453d0e7a18c4b0f0e43027a1c8b51186))) (q (q (ReplayFast.packedGroup 6 0x352c09f86430c6a3f3ca4f80750f6a392c9e055899322369c56c8d272b0f08e453c558595622c147d78a86a6d7001454b8a7104721c142098dad1645400e9108cb69ee734d45384d4b9a96400c23c813f0cca198431a8d0d1ee64dacac1d50116154daeab0936b000a0f2454b8faf14e15606a8a938b1d02531604b945ca6d729cc5588aab15122aa4382936a9ee7094424994c50efe15ec6c38f730aee1dec3fa8ccd025e1ea2abfcd3f14e153161368aa320ea0014ab04d4ba00604fc33086351a1a352ca2794c4a9e33ebc53f54c58c864e2c843951529e253142af95798f460dbaa27d53904a236e26a5c13f1a1a18d43218661200611e4332944f1d02025c28c8d4b29e155865588b0523162a1aa78c63527161deca2e87970abd513e264944f0eee1e5c3bf87990abe0d9c07d956307ee16941608f370d39513e70d8f332ac1400e09f86430c6a34347e7949f0c8618d403a8e4b0cca4a94801877b0efe3762801ce4b2a2a0db2686d0031a1a04fa801c427027e400ca27877d1af211f468f80750b52179c2f295151e9653c42af8f1d0e561e743f15573a31629f2a5fc72b0031513e09f877d200618d433086650ef6109cab9831f297e15ecabc8e4b0b52051c0ad833d03ea1a8456f90c1289d52fe42d855f154652fc068831f079255dc5408a97069655f644c957b965e34faabcc77d0f3a1f943f1954f0bce1794395801700320cf2abbc3c9264d55ce70d83352ac3240c480802323162592801d00308fd4e36566918b14ed400e09f877d0c6a527c3218fcf00ea392c3bd4e878b822c0a73cc36d06ce0e1c07f4e4b8b52421c725485b8f02533c759851f092514be1e483d715110d660479560827f04fc2978e7906b21eec1e0885b155a2bec584870f200611e49c591ab028e2a641918e86a0072c2457d870f155a527c9c6866320062a0a9c6caad07822c042d485a1028e173c97e8d7690b704fc2978e7906b21ed43dd885b08f246ac3fb866317913a1e2018e871645216e321949f08f61fdc3318cc910b62a1ca8a9195271a2cd2ab8c5690ef514be73c813f06b21ed429786630fed54f637d8b228a5f1ed43dd83c10c8618d4338874f1e5e1a74275949f04f60b048d58f67030e06342d2855f0b9e14bc5568b091532100c191951d1e7914be3c48979102e001c5588aa30afa296c2048d5c86b304fc73c845f06b254f433195732ae214bcabb9574aa0352b46d495009793001c5e48788aaef117cab890190a5f294c4ed8a1b15622c245858a871586001c9b8823906521e1c5378b3512ea012c6008411081e21ec47491f504ae12a458c85c7055e14bc5a0557195c22b7480cc78912ea2d9493d90192ae155ce73c953d0cc60d6409f919f2ae655d65568afb15061c3c801d0031cad55ce8cf949f10b7216c6b595719552434c53f556f95522bf486e8a66aadb2b643879154aad7100c54f53ada75a25b45e687c32ad31c3cab3d4ed15f954f61ac813f2a79554628e8492977b2ef4824553daa46539c4b8878b155a2bec55f8b07160214d43548ddc92e3539c4b85523aa462c22a9acbeb107d549635487409a971ddc19a8d4a907f3cf441f8aa8aa47294c4ed8ab1160a3dec58555179ae21692a4acaad08265252a86caab000a2a5aa4cc0c900854b0e475895c97932f2493d4ea7aa6a1f0a41fcd7715551b1e41f883486b31b1c73c863504a204fca4c83588d8f39e431a8ea704a211e409f83590c864ed43318095048a421c3f993010df61d4c34b86c70b4a173c2f192c28d8f0584363808f07e60cd40fc5499a76a52643f99300a9331bec39192df22f642840418beb16454c069c1869ca5874b0c8aa899118964eb2961d525161145565918aa29d4f39e41ac8635293e455434d86a10e42421c99146c7aa22055c34b949886b304fc3638e790c8618d422f86712a1a11e412892c309260d642fa93010eee3a9ca8b80c70196005caa88cc1039d545e19e956103ea07c4a8c82ef05a2502c03c94638afa4fc607b855ea6031dec9808569002e157ca9c80f12a2e01e434b82ef05a10d6624992c30b4a51742af83590afa02b42bc87772602005c0ad953ca60317dca314359828e1e0c3bd8ea715ba0d6498052c3812e3dcca9185a50b9e4c0456e4251899209422fbd3231921093e264824e86b32b7c1ac93f108062a8a1acc78712ea23a485e896f1166304c4ed8ab1160a2a7456191f92586171c2fb940f07fe139c1ac5563aa465172aa8d5390b3e063ca9ec079051a0c44168552598ba2b82a86d49f08f6455434d86a12a7201d400e953d012e1ccaa62c1871c954c063c7897512da23a45e690bd15be31044ed8ab11ef62c12753c777066a0cdca6594628d8f0fcc952813f1cf2190c31a862108be19c423d86c70eee0cd419b94cb0126518a363c3f3254a0f04339877b0f063dcc75380f31a8e157c2b485a5276e051c0c382d307ee0a94160869d0df61b1c556930116111b1e3c3896f12ea25b44bb8c1311d22f3462a84a32a4a42f43d884e70b8e20b45a0894b0d8e53146208f7b156153167dc90bd0bee473451481a509422c649038ac29d4f47648e08ea6a8c70244ab0531d8b4a518c2b94f73812e548c2f185a49d4f324499182c12aa1324634e8a55298a1cca410d3f7155d04fe73c8635027e1ed43dd88211d4e23f40c38e4b0ef6) (ReplayFast.packedGroup 6 0x4f9e6f48668a2b32bec5838d3b15e537a609f826908be18d4321847b003a0ce48ac866300ae37a4acd87bb07820fa41f58f6728f206bca4f81030b52421c1d681f9045e568c2e783390bea0e34ab8814522864f9c3c4896f12ea2f845b28d27152a2b2c95b8a66a287450c584559b8c6a190c23d91590cc637a409f83390ef656ec82390870f060ce42ef93b50fe6566a9d6c5cf275956fe0ae83f8aad355a462e5143953a2b4c5378321228537a609f83390ef637a4add85e50fa24ed4acd55bb86721684a3c8e81051e02649e35159827e11ec13484272b76206431a83390ef6190c338915928f2173c82385a9210e057403c84792b7e27c49d6c5df275a2b82adfc2410f06177c04e54798b421694275815d00f1456619c828f2b5a0edc11783c11a9651e43c493c912ea25b45b28bcd18564562a3cc78912de25d44b68c4b18262d945e694792b7b539c65b547994a6276c50d8a9d15fe2c2ca3c9406ab7704fc31a847b0672190c134842711fa058cadd85a10bca27c400c82410ce156ee47e815d0c6a0ce43bd878103a6190c310845f09d63a0403c809909ee0a9414795ad278e0edc117824907820fa46a5878912ea25b44748b2f151e4bfc19091ad00760de410781a110da42f42028e849a972bec5808d4b160d11ee09f94b10b9e411c950895b129246e423d55b98ef656c619d95b0ab6f56cc03c55b5827e4cd4ad9c3e90f7556c64ad80231bae253aad7c5cf296a42cc8508c9b259a221a610cd770dfe3082ad6c28f03f156ae12e82fca9e753cc54254ef960e2bcc54c8afb07ae34eaa6acfb512dd51e6a3c89f9160951e63e0817aa7a33a1c566518192821a024fcc3d71dd10fd614d83be84d30fd409f833304d227e48c085590af61e8c3cb8d7906d61dec95081ed12d146061fa855f01e631ac09f826913f2109c6bc8d1f0b524604a3c93d11e6151e63bf85df092602b42bb53d184d2117c09f83f513a227e42138d1f0b9e35e48c08a2527a2199c5709433aa664f5e2049432a7a33f2c33693d128720e14a7387f50f521dfc9eb87c2a303421c2af80f306661df442d85e50ef625a43be89d1066628940fb94ef076e2b7ca1c83c115ae46045a98987288d27e619986350c8611e43bd879924e909a609f89d107ea117c4fc855928f235e423e8d1f0b524a8427785cf066619bcad58fcb04d207ec10994d484d319bc2e7836b1a8e09a42c285e1290e4fa47e7c6fb18ba3f3aad5c333144a256c0238043120a180c6a681fb06da351c1d685850d3e2f0cad4c6fb2b4f31744a754798c864e8e23c941a93f30fd42af80f301f60344635813f13a2109c22f89f928f213ac84385a10b9e569c4ad809101261e1c4b68bcd2b523cc48508f5927461f0aad4c0930122216c9a855a7827e0fd422f842713a231ac2af80fb01e603444fc947909d616842e780550cde421cad495a7144a2c942ef93e91b422b72a3cc33324e601e41db828f052651e24fcd5a9066618d432184790cc63d9c93982a5076e0a3c149895b124600dc45e88f912ca244c48189490f1e182c025812912ea25dc4748b6518aa446c8fa939113f204b2ad4c669066611e49398079076e0a4c147895b1246259401189490a6a1bf43549188ab4f0ccc1098019052a090418a83b706c209ba23dcd6b129d0fd609f8333084e0fd423d847f0c6a55c42c187970ef555c6ab885a0ab4b0db409c8366ab470264122447b88f611faad0cc13288d34ee69d8f44ab3f35ac583559d9f923172acdc01913e23d941758766ab334fec57a559792b60244049808f2a61564e9788808aa6729e470b8ad8a7d729dc70b8aca9f9f10249f5447b827e109c1fa92a1066618d4321847b0cca3f3c02b80750ef61684843877f0f3206bc9438b9ea87f2c2c5828a8715fe52449efc6fd26a527c6a1f801888f7190c31a813f084e0fd495089d1066654cc331847b00ea01dc27789f12b2656642d085df27be1cd47b28090a7bf1fcc9c193df0ece565c0485599a33e2b743c3896d179a341cab35593a5424e8451286fb12b6564c4a749f19bd211ec27786430c6a04fc950877b0b421f642f287d113e21d9c9c180192b2f0bac0fc55958e3e4e82a99c13f13a218d421383f5254254ccac2919f29ce5164ac9cebd0b41561651280932adb1a6ca9c8732aa6704fc21383f5254227443388643066611ec03a93bf078213bc31a885b092a54cca2c878712de304ca558adeaa673c14a9c8a25011e55626a5cee9130a369c59f43f5866613ac1fa92730c860edc61b941b02ca1cbc149828f28ad3436a7c9432827f04fcac28d4b1a1a54cca728d7900ea01dcac8857b0f2e16842d490871e9617d400e8f1d01321c84ac94f3581323cd2ab1d5632ad954ce09f95851a9634346bc847d00ea01dca9953cda7a22b7c9e68adaaa6756442bd87970b4216a48438f371e9617d400e95331e39564e14e869eab2354542af558f95ea2c0c542956f8e0a2ebaab1d5011322265c7318da7102e49ecab78f452ac55636ab08b0aab173ccc4a755859a9611faab1c41328652146428883e9a97343409f86350cc2199402b8d4b2b164e1c3dd847927821e743cf83c123560c7c2af9581031a031c1288079238635bc07e9563028641842d28107247e561437d85cf2b1a29cc11c8dc1081236ac922558d964626444548814ab17)) (q (ReplayFast.packedGroup 6 0x1ef63be87ef1d3917de09f831d1a5e106c82385a907560f042fb83ad0b9e117c3de91b924d73f2cae294e70f8626444c78e631826511c5a151b98b9e0f0431a86430cca1dec0fc877f045e4f24a1f93cb18551ef620d813f04d20c7469790470b52057478994e48bef411c95091b9208e173c3de85f69a5f106c18e813f04d2109c3dd8d2f296251e419c92ee9a5f411c950908724d617942f08969067234bc00c526ba08e16a40ae90870b9e117c93585f706720edc14782950032177c9e680790cca11e49d2d19f29ce56243e145f7a08e4a842e7894927ca4a844a786650bed49ae82390870b9e117c33086670f7a0ce41db82950032177c9e78ae123274fcc4c88f319faa1f0a3dec667254225244a785f7a7b2240a20dc31d027e109c3de841b16ae16842d293352b6a2ddc0b183ad059617dc3be87e50fd21a4c9e045f789d653942648f310c3a17da798c4eb29ca132404887330d3a18d49f2441b8f7a0c7409f842727c2106c1f583e90f6a01e43f587910f3a13ac95089c99eb23cc220dc427027e4f8420d87bd274a109c09f93e113924f9c6bc89c9884e04fc9f0831d04d218d4128926b293e52742cf8ca90f2e464c0c6855e88371ef418e813f0cc235e423f85a9075a1a7c38f874f0022106a3dec31d027e09a42138ebf0f7a1eec4e48b570b4a4cd40218091011e0104049804712ca057414983b7192a1ddc2bc87330fca470c3ce879f250e03f42af8a189393109c09f8ebf274a27225b6c3b50d4127263de8427027e3afc4e48b6d27cf4a849f24df18d420ed43bd4b6d8b3e0ee419d93e493931ef4213813f1d7e0c7413486350cca0944a27859f07720eec19d8299011e56ba3dec427027e3afc18e87bb08361df423dc7ef1391106e18e8661027e35e4950866704d2024c0488d1f210e56ba18ec47b027e109c22f831d08364f845b687bd27ce393c95085a9210e256c0488093075a1e2434f896f0e66316c3ea87b51be14f9e22f926b09d64c449f08f651922565a3dec41b16da109c09f847b063a4f8422f87bd1c9e1eec95095968f7b106c5b68427027e11ec18e93e108be09449f392a12ada1a6c3ea87bd2b2d4f9e23d841b16da109c09f831d27c2117c2cf87bb07720cecacb4b6d884e04fc23d831d27c2173c5b693e729ba13ac95085a912b60eb434f86fb0e3e569a9f3c41b0cdd4f86512859f07e9393e3bc859f1c9d2db618e85cf08f604fc2138ebf16da537427592a1210e256c04880930f1225b45e68c41129e499e2f09350a23756549d08dbb21413afe19c8ebe96db106c18e847b027e09a4213845f16da18043bc83b7077211c434c816524ce256c48b93e112092db620d831d08f604fc134842708be446c6488b6ca237173c22f93e70b3e0ee419d8b6c88370c7423d813f084e18d432182510836198c88d926b09d649ac2cf83f5274a3d967b2926aa93b0cec1d4809117dd446e88d86f7274b178464889688def173cab6859f2b620ee220dc6430c6a0c7423d813f04d2109c37b90eb0ce2106c88dc33905363b340fc441b84a24e9424985cf27ce167ca4f83b90eee0cec831895b008600dc45e88f91206253c4918965127208e420d841918ba1c647428f311982244c88d820518014f9e950869b2b52256a9d2c71f0bce1784648951912d11bde31a831d08f604fc21386710dee49ac275859f07ea49ac2cf85cf27ce0efc9d282930372023c03c818d019d4f9e19d83a912b6253c8a4869ca74b49ac2cf825119520efc1498299298601e2935c5a9075a1a8237bc63504a204fc38f85e719221a74a8c93b501221bdc65487d126013d962cf8f6507eb0ce41fa4f6584a2173cadc8777077e0a4c14c8079274a063479885f50372033a648c5e70676059491194b4863b11ec09f842708be2d5c2d085a5266a56d427584c902c60a4c18e8f6529ba32441db833912b60244a984c918526058c5ab8b77059649ac648861d27c949ae0b1926d2a62020a7b2c31d04d211ec09f9335052616940b185a10992109c22f866b1eca0edc64a82290ea60b427b2cb5716ee0b2c5b6861d1ef23d9400c4b6d92b6245c48289030f1208245b64de98e3e49aa18ec47b027e4cd414985a502c616842648b57084e18d4321831d0cc637a41db82d10eee0ce4188949d12d137a62d084c90b4a058c99a82930d3a29545ab8b772a4e32446238968863b04fc23d9335052618d434e86431bd20b443a982ef063937a623d813f0b4213242d28163266a0a4c31a869d14aa190c5ab8b772b5a256c3c4896d179a024431a869d0ce21c7c4a7840929a511ee9f387372b4611ec6f4813f084e117cae085cf208e16a484395bf0f5a566ca6e84d30f7646941d6874f0eba573400c84f70bbe2b8456e8fcb0f0e25bc4ba896d18b623a45e68c27217a2b5c6a68629056e1f0c181c2e70e1e282c364840d0605573e0e48e04ab9b090417e55cb8e1e29faadfc13f2b82411c843847b067237a4213845f2b7e0edc14a80190bbe2b7c56e95c98f0e57247e5878712de316c56b87af0c5156fe9f3959b29ba01dc134813f2b82411cadf85a8ab9325bc60987b12b8f2b5c3578ad8ab8b2bdc57f8d3b1615570e3c393c4ab8337a468f4e3fa9ce38faaddd4e70f85568e23d8de9027e109c47e816327ce566c6bc8b2500321c9c14a8241062a0bf2acdcde90cdd) (q (ReplayFast.packedGroup 6 0x196a9d9cd0715f94eb65438aff15624e96a38930f96ce34fa977ca7704724ffa94dca8104724f22935c5351581464e53b8acb159245fc5464e25953e34fc53a4b759c7e2c12428ca87156208a63c3957b12d906be1f48b74827f04fc00f845308aa06bc1d582290b4115be0b3945d23b201cc84744278b0231aa1d5c7bb0f6a16a484393c107564762114c229027e114c22a8269084e15bc4288e24a29336045424e258bc2117ca3e48518bc238922b7c4270452173c09f845308aa09a40d7856f2292117c8cf8a0110a24ff2500d43914022c0a8a4c665233e540441f89911b4e49ec20183c9295d414e7e593d48adf114c23b856e9e93177c2f1801a8adf117ca8a8d872799109e09f84530b520574843822908aa09a40d784270bca178400d856f291d392e199877a8adf1df422a845f08ee11cca1c877b00f20ccc1d583b50cda0c441688fcb03f62b7c56b86291262228c3188a8e884f04fc22985a902ba421c11485cf08aa09a40d7842708be392c04c856f0bea1dfc7a4919f28724ff49488a011f9f0dc49fd4f498cca46e48cf8333188226444c78da7182652b47a1d3b307ae52aa725c453210e173c22f801b0bbe392c9e686652749392e22f84772799280657e8ac115a2452457a431d863a3cfc54a456f88be11dc23980790cda0c44396856f078249aa18ecf3f20a629fa114c1af1a1e04fc229845504d208a40d786670cc2173c010801f08be0c74241807500ee4a947258f4b044e23f48cf8e792842001c4c88e6329f50c76213813f08a606bc22a82690452199c330845f063a16042bd879d0f2e28042f285e70fc61c9c00d4a01aac63d2218ec1af027e114c22a82690452198499e4229835e343c0d786670cc2173c09f845508a6117c84382691f9e08a418e87970ef60ccc500919e863b06bc3308229090601dc09f8453210e3f3c2d4845504d2199c2e7845108be467c18e877f0aee02b45008333278232d2500d3d71f964f3c9f78d9d124d0c7633386610bea026418e8f4306664f02114c13f035e114c8438fcf0b52057422a8269084e117c2398079045215ec5004229827e114c2d4815d08e601e422a81af210e3f3c13486670cc21144213845f045228065008ae09f9f17943de801a84531dfca6d877b06260a2c1d5822905a128063df86670cc2173c2fa8a01066649cc9e083b7057a106a7a1d433288a4f3a500d193279d06be09f8453035e1682151d1d92a1d06be09f8453003e06bc15185a9210e51922fbcbcd28422b82151c1af027e1154229826914021784151866908ee51643c393d112de304cab3882128462b7a151ca010bca04fc229908700361784010845504d206bc00f85a91e9601cc151818300ea4764a8a84270bee1c9c0a3845f0906153433783151f960bf412e826104c60dbc08f813b0b0a3d0a6fec7af0d5e3dd264fc3fd154d17de39380210c8611dc3318c9f0fc61d742fb4c9f80ae160c0a3877706da047c6a0838d0286327c56e4a01827e06bc229845504d237f45004f499e922ac26fec4770b9e467ca7a9458835f04fc22985a902ba06bc7e78dfd260a19a28a4c6050dfe4a728a1ca8d041229da71fce3f0f0d44f63dd8473261d37f609f84530b5205740d78fcf13a2115413485cf087e117c7e5914309a611cc8a483c11bfa274c5098a4b15f62c245798abf159e2a6438787c31322263c7318ba3149a170c1018829137a200a6fecfcb0b9e1e244b78c5b1bfa294c4ed8a1b15fe2b4c57b8a9d27c6170c5268203064220a489e867c9bfb35ac54a89cb081251bc6fe51498f7606ba8a1c13f08a616a40ae95b7035d3f3e23a95b6835f04fc0d785e11c4a19a409f84530b52057422a8269035e178484385e500364ed42138e2508be3f3c56f9599278a1e1ca3b8ad89f9f3894393845508e619bc03c83110ece15bc3e883ab0ef5389623b948e9a9749cc1db41af835e04fc229845504d2173c22f8d4b23a630f44c895bb286d352e09f845308aa09a40d7872d0b52057484385cf084e11dc23a8671275a01e400d83110ade0a2c17e83c1045e352cab4919e835f1fcc0d74d2f803617de12182fc8adf0a2cad582d0863b006c18c841a835f04fc22985a9210e115413481af02ba173c22f866f27d20c741e091590ade006c9da831522921d9a2b7d3ad083611cc18b8078863b117c0d793e90cde05742e78427063a01e42778473275a006c18a8fcf0ecd0c762e783170836006c145831d05a1106e28985210ecd0c7612e8fcf05f906be0ae85cf003e190c23b866308ea015c03c93ad00360a2c18982d1078249cc1d5810323724ed42fa9567035e1d9c2b4856f027a1bec8a18c5d0f86567c54c9221150509a684382512a72006a09fc31d027e106c69782690b421694a58947916ee3a041d682cb0132347c31a93da84d334bc1e0841b063a04fc213845f0b9e411c95085a9210e0eac1d682690f6a1fac3c8879d0fe24f048dc8601139207cc39685f70bbe006417e82ff1c4a4bbc5618af7160a14d435386fd25361d0a977ce2529ce1f0c4c989971c46205c9778c210e861a9c29a8ab8a5df4a4421a4e2595fe3fec57c94e71c4a1f0a2fbc45f15b22b84a7387c31322398c56b8f3f0d4e2b6a134c13f1a5e106c82385a90756057418e82690bee1df48dc92eea79734d453e52ef9e2611f28dcc6350ef5) (ReplayFast.packedGroup 6 0x684331927d13a251f293ec1a113a201a4331927d0b9e35ae6b5950ea4fb186430b8b5724fa2524a0089169c672d5c0494069834204fc32681fb13a238cc54e8069161138ce0d089d10cc638cca3ecafb15062a64a00c2391cae3d961908b6723f538ce331813f034219344e8899d1c6608640f387b50f761d6c3a7875d07d601e427a84bb1eca0fec1d385a50b9e30a2867cbcd20362b627b2c339077e0bf40b180189c67198c0d0813f0c9a274411282cb0f7534be19d8e328def535c54a4309844a0b144ce8ebd02c634ba0d0c3090c2a0684867824f2ada132c37b83fb285206ec00c94b68def093cab684cb0b3e130c1fa8f650ded433e09f81a10612433c30a8b572802086499a5401827e3d3c04980910e6646de34e91b585264cd27a7c4cb08ba1a6c28f956c90030be43994309834220045848b0b0612185c30c894f17da2bfc305949112823d3c25592a086130e4c5848f95153a04fc3268221150e1e1c57f8b050dfa182ca4889db14a625bc4ba8c131282388c5b28ee91e9e1a041848659030213647c34f9595fe2c145f68c1313f124e657f860b292225049ee8f4e900306842c494e7100218048db85cf2b7626444c789931b4e250471191b513a6284c5808b0715f64aaca3788110d5202bc33f86810e7e13e426a8449096a07747ca480192720684a738393027e162432682212802173cadd8991131e264c6d38c4b1282388c3c38a8316022c1c57d946f20de1aa43058c210cfe1a0439f8b9909f213542248800a80324e409f864d0436088c0d0940116ae51f2a00c22104362d5c11194e70b4a16840ae8079097e240ca0089489273068449c9531236f2d5c30c86170eea51dc04991b692730684a73953112720fec3e28991131e312c4a0878716022c1c57d860b0d524f7433f55318b9e56ec4c889931896388c3c38abf160253965838c0715f546d62e78e3e927324e40d0813f236a0ce419d864d043e4f64a3ec95b247716942d0815d097e01e28dac93928fa070c10a91b516ae16940ae8079053e48ec04854db95fa374c581547d927204fc10f864ca7bb12ac2d053d9a9ce39028dac3bf076e446e0ae949c9273068433841c3827e19320d0c1a10c2a149459881c3214224e42f18ae0927318542928b31270242823a8c3fb284d070e0d0861516621494331813f038624e4801816303760fd488d8333186e463c3a8511b8376193475ec99d28fa089249cc1c303421854331813f1d7a0ccc3268223043624e4238875187ca49cc9d084c30ea213d249cc5cf0c2a2cc4292801b002e24e41fd878712da2f3488d815d07ca30da75ec61514121a7437d8ebc8387068430a8b310a4a070c870d3812007005c04141c38342185409f81c30c9a088c99a41c383860682598c7231661070e331813f03853cc62bc81150b0d070e3c3896d179a070a586d0e50af11b1e00d8d452369149626487210d35070e30a864d133a396434e41a1961a2b0c3318aff0d8e04fc8cf8ae10a9a182c5858a871612286c4ed8a530b9e18842c485df0bc64284169878712de25d44b6897710f623a45b28b2f1242171411c8857280e142424486fb03423efc537804b0386095c29282ff27b92c3658686c715ba173c3c3896d179a3cc2662c3dd21c12c3636385cf0cc604fc5868a8327b22bea586cb0d0c4215343c3897512da25dc4748bcd18aa24843e187c718fa3edc173870f1416272c57e8abb14fe17142ad85630afa0344533804b198a17f40e14b0daad25162363c663027e400c5868ae1150e2bfc3058b090f0e25d45b2939112da2cbc4b78ac30a9a162411c8857090a122c24481a11f7e2d5c53794e516c230020d0ca870472286c5298a9d284e0c8497f8963034202f43634b0d961a536a680c55b1a02158aa6dcadd15be16842558ad90f0e25bc4a0860b0e1e19fc35b94daaa0f1c6c74254db8f0e25b45e6897516ca1c3c4838d2720361ad43e182e3146e26fc2e3916c961b400c09f8b0d16ae16942d085632a0e400c09f8b0d1f7e198c3c794db157629fc5338239180207ec32686170c322d5c4a454db92ea2d945868907090a2d5c09f866329ca19342d285a102ba536a586d003027e2c32a87ca950812535a586c5a5201e2c32a83d2ab0c9a088c10d872f097e256aa7dc1fd064a08cc41b54f5898a024aa69c4c50035400e8018ae120062b7480194d29c7b38f49c150038cc604fc5ab85a10b4a43940ae900329b61934a72c77528ee15e2a6dc223043601e425d84bf09d20244a835003a33e536c5418b0715f62a643879002a9b71024a6d54dd8b824f52a6dc78912da312c5e694c298eb31d458454d9986e0ef4179829e98eb2a1c5618c7514dd534e20494b915b1530e3e28e352036290c50589cb02f62bf2a55d4ab295f2a1458393b1153552aea1394ab15062bec54c9221203552aea6c9426a93b0b2c1fc547d85960eeaa3bc6170c32010aa37c90715f54b0e9619048a8cb006c0b185aaa88f2b0c6fa8b04a88b398c48e4d0d9a1a2bdaa1fc3d7153150de3bf8578a8671e1c4b7896d11662f349ff839b2847100c8ca53ff9552341c55853fd80ae55929f9d1ab2b494fbe53c8ad927cf08e4a0353e38a6a2aca9f0cb0727b72c2c6218b02a7672c2ca568da927654f5611c8a769a97506c19982bf1a954f361fe8aaea7931c7c58953b58c16))))) (q (q (q (ReplayFast.packedGroup 6 0x4abc1cd83c1297952ae5568a4b13a62a649ffc3291b3620540cd80b91639406649c8bc920314d9e9f1873ea4fb2fac93e535396462aaa93ecb2327fd40663c3896d179a507c20193fe979f360453f4bc989fe01a460b83eb127252f2506c945132524e627f949d0dc201a449c8a0d0c2a1934111821b234e43ac26191aa941b283427f86e100d2198caba4a0d89fe1b840348663203124e627f86e100d2198ca4e89390dc21854326927d0f6924e65e4893889ff28345e784ff2a4544ee61e8942a2330f249a94bcf979e2834580870509fe2ab4583949d08262c8c4c8898f1b4e304c4598ec529564464110913b0c2a4b4c326513b957e2ab43828b231326388ca725119955a2c1c5808a4b13a64d9c54c91190ce6185466d940f16c2139c352817504f61a74350882d0992222489d54ab979e283427f954d160d4b4e35291f8a1a7530c03c504f8c821b649374e4581ea0dba69ec4fd0a0e255c6d38906979f2f3c27f8a0d293a19c411093d90c2a19348d894d7104234f470ccb0329ee2f4a69ec2210c2a19343c386a51c3225ba63cc00f10c52fee62f8c1319b64b4c5d44bcf941a2f3c27f8bfb1bca18543c3840312da2f343e2909f209e25bc6098c4b079e336c3528e4497f713fc5068c4315552f3e27f8a0d17f61e1ca738bce97f7539c5578a9f15562aa43548d98941b13fca4e8663295618543678a0d15622a1c5618bfb0c9a07ec111821b234e130c2658079267e253c0ad80ef0ef6033c0838783065208e40898c79009629ba5fdcb0b15621b3c30a949d153a0c8c1e7864d16122a740fd8bfa941b52ac36786150cc613fca4e8a0d0c9a07ec111821b234e130c26580791a7a2a0c55f8aad12b60cdc0ad80ef0ef6033c0838783065208e40898a6b009631e269ed49d141a52ac36786150c9a088c27f821b0cc607ec8d384cb098601e469e90d312060ca4209833702b603bc3c380cf12da041c597837aa1a7469c2618079099607ec8698d3ca9af03ec2b154c382b6169269eca9f14e6240419b815b01de08e43c4877b019e25d43c1887b022609540258a5a941b13fca5586cf0cc628345838a99155a0c8c1e78615080634f4722c8b513220e643e2827b1c89283627f94ab0d9e198ca4e8a0c8333068c0cc54b590ba41fa5b0c3cf06460e62506c78912da2f345b08615141a2c8a5b0cde50f1225bc62f955512da2cbc4ba8b650c2a27cc5158a73151208e459a837d08322d84506c6fb14192d8662e865920de1974514860d0ffe02c45b0834c8333066409554ab89fe198ca558ab1150e08a458454ab89fe198c80c9574a93b18fc09f4e71828e526a49ccde515f62a0c5568e570472104c73844ff80d224e436c91b109fe0574a13c33324e63c041de44ff80d224e436d84ff0d4a509c5808b09160e2a643828b0928322fe458f54278d4a1e244b78c13284e2c2ca3ecb1f1539509e3c4896d179a35ac2e793349ad71f1c3e18705252124e66b5833309fe01a4320863f0c6619c449c86f509da509ca2c919f1b461682a13c55b0ef655c43c14939866601dc039934907c60b0ca0d83831a5e0edc07f83fb0ef61e0ca13893916022c245838afb157e406c4c58c06a84f15a42ad49398f1e25bc4b68bcd283e24e4585541fa9ce1f129f0c2c3076d3e564a0867e9dd32b7c58f8a8e9ad701a427f86a51ad64f842e78ee90f1225b45e68c4116163e5454e4ee996022c1c57d943f1dd14f866b593e10f6250fc3c4896f12da312c49c8bcd0812530a6b5c98512fe312c5e6941f29ce1f143c5941889ff01a432086cf0cc61b8c37893f909fe506c93a80f5072113fe2e786a5295650643c48d6b12de2c2c27f8a9ca833102458453f982ba16929d8cd2d15391d7e3ba80df0ebe1784680948e8ea31d44560475f8c32185c331875f0106455e2f28e328107107c20e801701051d7e3ba80df0bca179c30b87790ebe05948c783b907f201d426792a08ebf186430b80911d291d462e08ab2861301a409f864d0612086c3a8841d083e1d7c71ed4b516ad1d7e5928e948ea304fc32683090436088c19980690ea249cc71e875b09ea1d7c3bd87d10b491d7e93984bb043605940b183ad0ebd38f60349157077e38f427485a8a2af05940b183ad164a1d7e33182431d2a1c9c04882fd097e1d7c8ab4e9580363514a0c4751866653641db816502ba0a7c592807901221dec25f845d0f02125a184c13f0c9a198c034899d0612089419c8e95276252740ae8751077d4ec6112801d133a4ec420e83a701060c649fc87250a1e1d9a9d8c33922360efa74ac339284e0edc3a8c7d30ef50c26331899d03f601a416282cb043234bc1218b2501063af40d0947d036a1f5417e83092166326c74a83d70ea1020e1fd841d083e020a592d4f51649020e0418887276242caa3ec99d1d7a0edc0d081b50eee106c2f08e9d26a13dde2f28f76a84f0ce41de83b702ba1074a1e807906321c9429c876683430edc3bb80de80d304fc0d080690c2a19344e887b524fa3d3ca1390eb07d601e426192a12b09509e16590eaa4fb1854331874f133a1a72034c069103206823a8d1ad122d01a60d0866300d218043bc86170c3249f44e88b0915861e3c4ba8b6512da253c0b28751153a2a1c57f9391129e02bc50d89db14a60efc13d94fb284e08e442b8407280e14242448b1aa4fb) (ReplayFast.packedGroup 6 0x3f2455c8aef15ea1e1c4b7897512da25045b28bcd1a4e241c80d82e30a0e28a42448883119a342420991870d6e0aac4c04cd987a201a47e5858919b2293c57e8ac121ea1e1c154c96f12ea25b462d894116ca2f34693890720360b8c2838a290912220c4668d090826461c35982a90c55336666c83d100d2567c3c38fcb12de316c6db896d179a25d45b2896f18261cdc9578a431416272ca5592f11f762a548b4950e9f7725bc60982490ac6034407c92fb1f754abe2e7870f10a13eee4bc881712ee31544b68bcd12de290c50589cb0812299ca558bd52a9a068c7dd4cd980d24abcacc4bc7978e3362957c3d100d23f2c3c3896f12ea25b49578c5b16ca2f344eb8a17149e2bf45608ad119b2349c483901b1ac611a468d86b3277d4abe2e08acb146626ec95753bf85c607548b68a292132551a96fcb5700e60ccc1f1821d277d38ae04984ce87a3173c0348e2b1df60f4496f959887a338ac77d86a52b62173c034959f04920f4496fc5a50b420614858cd790ac50f460b6878712de316c60983d119b2336c41043d18f0e25bc62d924d12da2f344ba8b65182642c496f87b107a2175c2ec85c10b8a27ec51995929c5756c42e780691c564d54a9e85a50b42130c03c815702b63d7c482553d9c5604fcad886730b9e567c12487372b1254f44eb8a1715822b4455786031ac61e1c4b7896d18b6336415b90b10646080c6c98947a06a139c4a386c8a1632b4456086031ac61e1c4b78c5b19b20adc4ba8b65116611a45578a4f142e275c33987370b12175c2ec90b10b7e551c81350b18ee2151483881d503ae26943e0871b07420e644158173216156262d285a109861cbc2b1553d8f0e17044fd8a33137656227afc61d0a4a3d7c00c53558042186c9aa52df936627cc51595889ebf1c8ca8c4e2b827e56c433985cf00d21cdc1528f5f138e28fc57a8aa70bae1e1c4b7896d18262f342e392df1c562a4c66d85c5249538ae5538a07147e271c03b82a50b8a50546fc8e2aa5bf01a496f8af49af7186c265845d1af63d827afc5cf2b6254f409f959f0b4a3d7cadc80c50ac556e6942831700e657441f982909ebf168418b8077282a087468086fb0d2e158c7df878705a20d8402a897504de2d947af553d80e656c42e7878712de25b45e68b2f2a7a285c5278ad115be2abc30185d70bb216942d08d7121ca15cc2c394f702420ca459189bd1f3954f63c3896d179a4b7e942959f062e01dc034953d0b4a16840b084c925be56e2a9ec821143254f483055d1811e059c2d2429184220a4416855278c3a0a4419a9526ab6f186c26589d8aad30cdcab455b18b9e56c436a933499b32b0466c8ad0ab63173c03495bf2b6e2d5c2d285a12b622412ae2c4c3144956deadb959eab63058c26495b0ab6f173c99a82932b6e173c99a82a52b7e2d5c01b88bd11f225942eb85d90f0e25bc4ba896d29562d945e685c72b25570682284c30d4156fe30d84cb0a4a2cc4a3255b98a76521a822c333208a01e2a93d0612a4e1bec7af55b78c3a084419c906103f21becadac22f273156c630e8b31003156be1688d2f03f608446b189229ff30f8c18b8293043a0b426d4cafb0e1e292c4e98ff90f8636a4a37535d9ef2256c30d935cab53059419d8b5718360efcad3c5e30532005a7bcc61d06723de24d1c17b0816268aad2ca2502ca256aad1d043162e4beaacfc0690cdd566ea6b8078ab2f1034a7dd2fb29f556264b7897512da304ca558b65179a4bec978950eab0b0284051843aa82b16949428cff0ac65444a0a557ba6221b443dd5575800e2a9a443c017110d55c627d8656a753558c77b93a8aad303141b65565a4e60cccab1c3b9076e0574a61554d8f8a1c6c58c8e851682223c1878178aa6346ac3dd52fb8d8a4bea4f1c61b13c5548e2eb9348aa1f175c2ec94fb9632171c5a04237846e1c6c4d254f589ce18a2a72c0a3013e43baa61c29300f152f64bc881707b6168aa55cc5b0d86138c4e65495807e00f432d53dd8da24cd414983e9167634bc482861d06723afc2928b31077a06cc00c52a9898613d2183c307255136de22f8db7027d206e15f881a9347172c4d153498bb241ea959c46b0d8618a2904c50324113fe63e1898f1282304c4c88e6325463d146898b8f09c60ad40c085011ff24822957c96f12ea25b462d8c1316ca2f349518f451a26241c978901b056a138c0c0916c9c43316c6098e2096d7141c225848e92730f541a8485192824f745c744ff80ee4d22208c70f155101a649c8b0909fe527420886150dae01a43268ab103f62f245b58a9c8823214427f84111032305c1f794bc882324e45618aff0c16214458286fd1612286c4ed8a53153a1e2c4b7897512da25e462f88b316ca2cbc40b8dd3167e122424592af156233ac95983230786075433e8015016e1ffc58c841127fd4abe49c8b0900d21a946cc485192722c2427f86e100d221425e4d2af21d521463318850927313fc5e486d712722062957c2cb0dae185410d91ab0986469a955cb231541438e4b789751282388c7e3901995f23fec39f4bc99272539c5e484ff293a40645808aad292a2bec19484130c162c8c55f8991131e264c4548da711662504711946f0cb23b1487d8489091608fca5592ab0d4a438a955c2211602292c50989d30b12193495580af100623cc25a867f0d5a)) (q (ReplayFast.packedGroup 6 0x2ab27c3ca4b13a60e4c2e18ce3110223bc5b5430380d2567c14382a9157e2bcc567846915f6292c50989d31f9609241818aad17ea26444c78e631b4e346c5d18f3f28de349c0ea86b3091234ae4a3820d20e221b485288ca97eb405c556430380d202ac14382a9157e2bcc567846915f61c3c52589d31f960e4c1818d69102226444c78e631282346c79f86b30b4212ac2e18f870d090c0e5678abf15e611a457d870f1496284c4e98fcb0bae17642d285a102ba12ac62c89d11532506480d8bf51322263c1058da71282349c342903905ba2c62154c069050e02ac15485cf2b3a53fc2e78fcb0f5a1cdc7dd925b0eaa04fc4e887bb0ac60f0498880d109a61e1c4b68bcd1a561e1c4bb89211f6e25b45e6897516ca25bc62f8c5b1ad231dca4a8a95228e328c61983270f8e1f0c63e840d08160c0c58c911513993eee7e587870e6e173c4b68bcd1a5625bc62d87ad1ad231dc7dd4d2b9ad22aea154c28700d20aa46958aef0f0e25b45e694f9203534ae1c9878715de2ae47e48a3f1f9616244b7897512da25045b28bcd1a4e241c6b4901b05c6141c2448a29110623342d08d090956461c156867e928f0c8c1018d2b11950aa614382a9128e1c3c93e4947850e0aa40558aa90b4a2e740a387870eaa25bc3dd88b307823a62154c0ab2b3e0a1c5ab82a90b4a16845ce81630eaa1d3c3ae87bb07d24c441d683a70f0e48ec25d896d179a35a44a495cd00310aa60558069050e2d5c7e58589128e16942d08b9d02ba35e43aa855b0ac6274407e87870afa25b455a90cf0f8228dc1548ad8928f1cdc2c489470f0e25d447492630e1e0aa451984692179498e4b78c5b18ee1eb47ddca431596358c66b8ed7856e3eea4a3c9b713ee2aec387878712de25d44b685a118b625045b284ab0cfe1acc5e6894696d7461c6844947945e2aec559901b120e349c2eb85d91a360b8c41d8e8519c623842478b6b08ca551a143c0ab0f5a1cdc03486730da204fc143926315e62afc30193dd155a4da44c8889d284a2a6419189471dae2b3a4a3ce6308d22e8c4a38628a84b1b4409f95311c5e1d6c9544947856e284c4e983230406251c4355369a6d24f76368813f2af6130c27a875b0f694d761f4829329c21de41de5263850e36828f2c34519790a1e1438add050e02ac2e786d1250a16942d084c30992439496c874f2a223d7c801895b02b6032403c8579051a49a26d4cc5b11964794316428780d202acacf82870f0e25bc45985cf27ba2a9c36885a1098654c454994f907a12f1e1e18434850f173c14386d1027e16942d087bb250a1ed42b184c30e9e1cbca8883e928b9152e5518323151d0a1e3c3896d179a32dc2e785a109861b44a9887870a96180c143897516ca52544b78c5b18ee23a445987c10a161c6c2ec8bc708d2358c66b90bd056e41ea5e3c5a5028e2a846cd8a8c8a97173c301828712ea2d94a4a896f116625b43688a2f153e175c2ec85a1098654c454583231b260f443e084150cae20ec4708b6a87a3169414bc1471b350a1e36895bf266a0fa418b8293052256bc6978966815701a42c482970156509c5798da9160d02aea1380ab155a567c55f8297160e01a457986031c06292c50989d307a2153433985891e7a26444c78e631b4e304c4598bc71b6e495478385c7105a202c44482871532158c67f80fb2a2a35ec26180791df6549c4ad428790c20c8ca078b6110d602fc0a9854b010200341434bc798b6304c92a8bc68157509c56e942700d22bcc30180ab1322369c7318db72a0e498cad4895b2b4a4d72931d42724c61c843919003277f06ec9c0526387f6567c03483d1284e2c1c055898f18262bcc30189911b4e398c6db95072a7a256c0b28b5724c64a8460d94b7098614ec18a93bf290e00d454c40aba84e0f4414b80690f861f1c37d83fb26ba059419d8b572b523cd471e9425037202acadcc5850ab54d767bc935d12b63bec26591a0ab633cf454455a587ea1d1cacbc1631ebd54f630e829b17260ce47b1869d099201cc35293351742178c0fd80a913e1541e26591a11af5509e14b8da0a84b04fc6bc91a11df54efe7fc9565208a01e41d994d7284e04fa1e8c3d128b14da679e8aaca55f172c1018ce3206a364c6fcc3450aad2f1e7838df887a301a41e88ac115a22bd45e386031ac60adc52789d70ce61cdc7ddc5bf0d92252c2e1882c87a301a49fd82970c061d44701878712de25d44b6897718b6304ca558bcd12421f1c5b287c305ce3edc63b94952b2d0a5e03483d115e60a5c7dd8afa962f293458b91689f771c3c58392af131e50643e2429787a22c1c2e7959f2a0e54f454c8fbb155a0c8c9df85a5250a16840a384c3099201e40ab815b2006256c3918315052e57347af83fb0d4a4da29dfc2a50bae2a6455683231496284c4e985cf0b8a16946fc93bf028e50944c74fbb95322c1c5258a1313a6173c99a86d5062e04fcadf8fbb07820b2c190941902f62274454834b248a2b74068822f121e502aa9ed5070b9e01a4a9e85a11a3e130cacd553d87a2567c2e7953d155a2c1c0348af3054a17142e385d90bae292c50989d3277e338c4c88e851b4e1c6caa6c23f134954f67fc9334aa0f0f44a2c4ff98daa3fe29dfc5d70bb2171c6fc8ce32a0e1f127ddc2931a5e0a444ad4cd9ab4a16aa1e8c0690b120f447e58cd9147e) (ReplayFast.packedGroup 6 0x4d5401a959d0e3e1de430e8b270cde5234077815b0b4a16a406785e70bc21a6400b8315217e1f5c17e825d2b4a0472114cf81027e00d4114959500f21dd426192a90eb64582114c0352b3a08a4ab48b272562161ca67948eab5f142c83d55698e3e4184ace95ae87ef179c60642299f0200d4ace82292ad2565403c83f70ef2130ca8a93ecaad3567438f9061043a5694292869d0d3654841609568ab4b0e0c30d937501d65232114cf812b4a2a841148a76ab4b3e04ad255af8a4a1a7434d952105820afcab4c4cb291a55a400b85e70b4954f63ee953d0b49569601a959d0b8235027c0c0352b3a1c7c19995a500ea01cc0ae9565208a488c20f8f81053638f4265948cab4b00d4acf8ff90cdd567e09f871f2b2a01e43ba84c325523e043ad87e2ab3b1fb471755978226010aac5c77509864582973c7d725ce16aaa9ed51107661082a93cb651c461c244d282d70e81541e35d8ce319460d3481a86270aad53fe3dc87b507ce46ac27984ed296f54542b148c99192406aa37c60328dd521e5a387b8a8df2e8451c8628a89b157c2ad9025271550ce2df8828a84f0a4c6974e6f8d4e56ec4088c21132208bc17f8e631cde09ba0f7c2f103de091aa12c16501254fa616582c704dd4f7659487baa4ab1b7c4b5831124ee1a84866c51b0e65405e0ae8f01208935ee07a8b28935b276499a43e9868a18b2034c29b03f100d601a80690cd1062e0c4818b06d10d8652d904114d10c0e56d837115bd02ae62d8ba30416251a01ac0ab006a0fa40348b09135a49f41e083030eaa1d6c09f8361153a451c1918ab115c24c44954901686c300d44d6927d06061d5409f85630eba567c1f480ab1af60d9467f95311a0203e41b095150bbe178c02a826f097e42841208044935b02acacf8ac3049201a457b86031612286c4ed8a5315a611a46b1878712de25d462d88e919ae170c2df82b719c620a440f90cd153a080c81a8cbd01b603844d650cd80d202ac57b86032b3e2b0c5848ad3006a1e1c4b78c5b19ae16fc6b182b713b6294c2e1882910e2338c62488b30492162419f8d7b041a2ac49ee83c124f935ee86680358156567c561806915ee2c2c3018b090f0e25bc62d92551b6e25e440b897516ca304c12483e913b6294c8cf854d006a2ac42e383c923f21a947a886c510522d0442288911af62a741919363119619f49bcc0b701cd35ee680856319fe178c07d8d7a806b02ac0348af707d2567c584878712de2c2c3018c5b0fe636dc6099379153a2b841eb8d1315fe177c2f190a1062a1c8c14c8035217f1d9c85f869ea6f3467c6808af70b9e2b0c584878712ee2484301919f18aa25d45b28fbf14de072c2ff855b0ac633fc2b480d1025a127c9f495072b154da61eb91469af735ec7af894ea67f40d49bc8b3ca63b12146374e4d8e263932957c6d32b891d4e11381ed03d257021f4c0ab00d22bdc30192af07d22ac41e08b090ea62a7419187890cfa25bc0688c5b18be36dc967856315622a743c4896f18be33ac50d89db14a62b4c2df89468ea702ac3a992af07d20f0458491ab0dce04fc98e856301f229bc3c381cb12f2205c8ca8436a63b4abc3a991ab015601a457b860307d21b9c09f87b50eb613d41f783ed24824cfca1283c116122b4c3378ac321ca11a46b18ae103f64c742d28587028e351c0688cbd0ee250ca1f4c753255e0fac1f4924101562d5c4a7931100d216942d08b9d075a0e9c0b1866f09761d3c3ae95cd21414abe3a9927d8f721d543dd50cd93a21d5492d5055851e085c99c4753815601a457b8b09161649f44c287530782344c57f9055254a4abc1f987b10d4a4a142d0813f267e50542b18cff0df61a5c3498365129e56d40fc505596160f046898aff266a1b54adf8b570b4a565c4a74753a4fa261446188b501562c2c0348af71612276c529936915620f248fc8d130d4a3d4436186c5255e15342d281470b8e338c4148b41110221144488753153a4154191867d26c6433412f47538b42130c2d29285027e50543a986970ac633fc397944d129d4abe03480ab15ee2c2c93e8985156247e436286c3079222d43018b091436276c529858915a6172c6718829189221c43378ac3049211a46b1878712de25b45f093dd255e08329eec009065e075ca955385873e10040a9536981564da403480ab24fa26145858f510f6206041ec8aff0726250c57b86031612276c52985a109562e3c3418d4f0b8a1c4c0eb8e4ca6d32d5c942894f05360ce475f83bd0366057477d8f5ea4fb02ac61e8b08a4c70ce41de5115928e18b2852c2f307712fd61918d9297b704fc27a449d8f720c0e96c87b518b239fc0c393848553316c62f8bdb11950a1e00e80fe815701a4055828705522afc57d830317ea173c6b48991132a214c6d3892128de2b742f19017093a04fca82938b0eaa15a478e91d90f7112762e7855b0ac615f40688a6b039617fc24e812ca02f496c3aa813f0f7627442ad856307d615a42be80fd1f7736447c3c33b0ef52fd60558303050e0aa457d80690b4a16845ce81471af21d543dd83c11f0e2ab497e8bf49f0f16942b1855b13a24094695c57d15b90c0e14382a915f61c3cacf8abf00d22bcc5258a1313a63f2c1248589159e11a418185cf1ad220447018991131e398c6d389411a362e8c79f946f03aa1acc2448f871a56))) (q (q (ReplayFast.packedGroup 6 0x2c1c556813d15323efc85c8a6a834302ac01a81a124db565456e41a1806a02ac0d090f18bc22b723aeccff012106860558afb0eaa00d409f875b24d904f646088a722060c8c535857d21e102ae01a875d2b2a02ac01a875d0342565409e8fcb0f0e25bc62d927d15ad4b7e68f8d00a4fb36dc6804d838032006c48240ab81564c14a4741a1806a02ac98281a1006a1d74681d595291d068601a875d2b2a1274055813d1f96068456c8adf15ae1e1c4bb89210b9e3edc2f385e512de25046098c5b0b121abc6c1841d1d3a1ddc28241a1806a1d7424e95950f0e04f456c81a115ea340c54d41a192de304c055813d1f96068454983d7163e1a9409f90f78642451a0d0c979102e06844b7475d806a1fb43ae85e121ee49f4a4745059e8a344c35792a3005a138c1e08181056a0edc671827b11de1a042828682a4fb00d42f08755027e340287bc0350eba17843f6813d24f9324600f84ce8343316c01a8f45005a138c6098d1318b64a8c15a818107821abc4a0839310a21684255868304f6075c1708285034222241fd958510591d7601a80ab0e9e1fb43aa813f0eba19bc64890f725be5564a4743758cb60dd46c9555996be1e0475985a50b4210741d986c70976411287bc0352ab23402648c66f006a02ac3a787ed0eba04f464895672ab243dcacc555996ae2d7c3c08eb30b4a168420e83b121ca2c34363877b0ae204645928135026607b40f9826e992300d43f680ab16ae04f42d285a102c64394648927d95b22b5c87bca8f1a071e244b78c131a062b7a648c781161a43dc2b840ab806a3244aac849d027a3f2caca95a50b9e2a8c93e8ab501562b5a93ecd5b265649f2055c78712ee24847db896f158a26fc4ff8a8f0b7e02aaad5c72726a156966488b9d2ab1567e194839aaab304f464880352ab21e1c4b78c13291a523c2f087811f02037c7bb87272ad2326aaacd559006a3244aca8adeaab300d46489595027a3f2c3c3896f18b6304caac8d01027e36dc35291f9154d56562f087811f023ddc06f87270d8e55a62f081b703662c342d54c91806a1fb464885e1291e00d464885e10fda2b7c01a8c910bc204f43aa813f1a0255663c395c7276d324601a87ed2ab2523c09e80350fda55643c3896f1826523462d8c911f961e042d285a101be2c340d980c928ba47645688af50cde2b048728ba30ae207ec2c3838306dd556664880350eaa04fca6b85a50b42158c2ad8d7101f22c342c255539a7e29f2a9ec04b061d324601a87ed0eaa04fc09e8fcb0f0e25bc62d8c1318be22cc648948d13ae285c5278af5155e2a6c57e8ad11a3602ac560548d90424fec8fc86af29d932466489467955e2a6c934c3c30646451a648c5a5028e158c0688c911bfb47e49344c919bca1ebc6fe952c961b1e0458642298036556209ec13d1df6519c0ae80350e3e1b5436886a504524cd459385a90bce3244265946b1b07360c64d546b883a3de40485467827a00d438f87551f021b443528229282b1e1c56f93b792de304c8fc896f182649a658f8a88a187347c133d0c30b4904f601a871f027a3e04133826922e6179c6488f5f12d145ce99a87e1052649a2133c035027a099c2f385e504ba1c7c7c0866f0a761d9c6f4c31526a1099e01a813d04ba1c7c3f087e70eea50a48b982670d3904f609e813f045200d438f87ed0eb637a41f9866f282a17942f385e10fae3d7c13492a926a202449db807901e2158a9dbc75d276e0a34ad554159bd21d6c09e813f006a49b638f92850b4a4aa493653b7851a4ce2936d511218751742b14de9806a37a42f385e11ebe324413489689bd31c7c99a926d05261a7434f8de90eea132420f86c726a10fde1fb85e50a75097603a807704b90fde38f87e10fce1dd48b98525218504f601a8d5b006a1c7c09e94150cde0fdc2f285e71ebe09a4a468017062a1d9c85f853b051a01d412e43f78e3e1f843f3877522e61a74a1484c304cf132ca9e413d806a1fb409e916104cd09a630d84cb04d1099e38f80df0eea149434d84c309961694a888d971ebe523209ec0350eb604fc38f87d725524a1409e95691ebd04f601a87d7045219bca0a87ed0eba1f4c942875b027e4aa43c3896f0ea225e440b8c5f18b60fcc1fb93b7291a0264a1482f3092616943008ed102b635c403c81cd17860b442c181fb04ce04f4410946715ea2e8c568546797523592a0ac0351ab600d438f9467282a3de43f187e70eea17942f38b3128d5505638f841d282a554aa33c71f282a56947bc959f02ba565414c93350bca179c6489466ab4b107420f87d71ebe56fc71e948c9cbb059472e8d2ea82b1c7c830829316761a7434f84c9282a107420f9468ab2b1a743bc83bea8cf006ca3353b7a50a037ca468c0d276d50563ba8e4f01bd08a601a871f045250543aa8efb0daa1b4c7c080fb29ae405c2af880d1af211f433786a30b52008488581870fc656542c25415845204fc33794d7027e00d4a0a80770986567ca5b54158e3e01e47fc8d010bc25052acec3571e5908a601a959d0e3e08a43aa8f81291d56563bb80f527d9562e1c1814504ce0dbaaa9d5530fba4cd2aa9c41f1f023ddc9a84f818bc2383a12ed5952b1601e2114c0352b3a1c7c7c0822900ea01cc9aa825d0d3a554c7af85e72ad354442d25553aaa616948b0c5e1291d09767c0822900e6) (ReplayFast.packedGroup 6 0x141406487ef1a0519063c08e0f0c821f92586c6eb0f6919ae5b79002819302ac3358b0d01922b74a5991ff19aa5692320d1ff19a903263358b0d24565274055920301924df41338add23fe1cc452a82ef0c8103263358b0d2456032456e52038cd62a0c0558b01161a2ab49d28afaa0b3205c3b94b0da45652743358aad01562c0430a8b0d0dae19345e48a99078653749014b0da45652743358035161a1ca43959003250a16942d0816102ae130c4ad807904324162586c66b160e48ac30a8aad006a4a1459385a50b42051c261888d0d4a2c32930d28524c1438e1fe905e9d671e04a048eb2987b24fc4a94b0daa22365c801488d86520f248fc83fd1119216e44291408cd702ac338885b015619ac915949d2bb24df413386fb0b4a16840a3945d0956146c3988a5505de190461e8221161a1de432686a521c61e3a586d0c12b3d190601a85a121ca169458694cf1ae2161c09a8133030e09bc32087baabb302acaec86709847308c3dd55df9a7e2a02aeecd3f14fd53f601094fd29a5576e60b87bb0c9a0b2c1f855d9806a1684255885b0b4a051c335922b01922e74a4e8c3d044257643f487750eee193460b87b3030a0db2aecd49d0156051c61e822107f64174a2e959f0ef21934352878f15b24c0c871559f86da0f043c7896f1166567c55155d78396299a61ecaa307fa30f455188b51b362a3a5e3cbc7151d032601a87811d6656d42d285a128ba2c346b880c9281202b403a818728ee133c3dd877b21ca008432094cf067a04d41b755d599aa1f92691c3fd1a45574e8ef8a68aba32b5c56d9303146156fe73d87baab6b1e04ab48eb2aaff43ac2d282cb1e63061c03c466b90b602acada866b0c2a1b5ca4e864d03f62f243c4897510f63cc44b68b2f12de317c675957e9e632aac539830d1e6156d642d922b293a537636b861529ba193411090eb07e2061c2d24bab886a10dc16a8193175556b6a9884c30d3553d627194f4ab13180c549555987862a5a99cc51f0a3611740494f098e523c2242dc85b267202ac01a958919aa55649a7d34f291d556699c80ab10b6562439880952ab1569601a934f8f024d3aac4d1ff26715566915949d04cd51a600d801928d13cc68f48a7294330afc59d485b806a48aca4e80ab0ce2556499c872b0e52216c56f949d006a1ca439580ab0ce2556442d849713c6185450c8f310c9a0854930d261011d3cc68d8868902ae169a42dc0350f021b1cab4928509263cc442d5559ab12537610f9058a96702aca6e5339a67202aca6e8adea67302ac99c94b2827b185409e4d97aa32365c0484a198032005c50c54dd806a1fe47075339806a02ac915949d0ff214143f34f4d8c163d32936d1b1042d48ae0558668a3a330348614e95938e28fc5788f7b154d38ce35c91f8861345ec8fc80df802e00648e88904815700d405580df1d2a1d6c5838e3306124f12719c035015638cc74ac0df006a43c406f80352ab23a5406f9458a36f1fb424e4e9581be00d493680df15ba00d43a780ab293a1e042828eb2941334fc5b388568ebf1e042108eb281bf02ac01a80df0eb646dc2f0948f061300d42f085e70bca1d6c331949d14121d7c74a83090de2156c91585629d2b00d43ba86191d3a3a523afc0350eb652743aa87d70ebe0c2274ac0171d2946de05591b701bd4c065ab808ea36f00d4719d3011ab600d498091b7293a0c2430c875f1c662d5c20e841f1d294c069fc86f09c67185c30c8e32a36f185438f85258d9e46da1fbc6150a49037e05580350eb6037a12ec6150e3e1b3c12e83f7260128262f086150e3e1b3c504869c81bf00d406f85e115be523c0558035293a198c06f85e10f0e34044b68b2f276e37943d79147267128266808a0881bf02ac01a80df0eb71b846ad40df8156198c01a875b01be53743f3871f0df61e043c3897529bf2d949f754dd806a1d6c06f8781291e00d43ad80df006a02aca4e87811a0202ac3c3896d165e25bc62f949d0eea1d5432681fb0cc637942b180d1069a4ce6abf8a88a2b32a849ea8f82a0ab08e45384cd98e3e1b3c10b475b8156198c6a080ab0cc61d6c3c3896d165e0fec410832929ba0de23adc0ab293a14162d285630366517210bc615285204f634e80d50c9902ae01a813d260a02ac01a90f1015600d410b8e8f01bd098662d8c131282141210bc0ab006a04f4583841d083e400c392875b1eee1dd43bb93c5006a107420f9003135a33641908a9916ae16942d08b2502ba0e9c25d8079042e0d9c6e582612b59336601a841d083e400c5ab85a50b422c940ae83a7076612ec03c8cd9042e4f1cad6826106cd33665838af315f61abc54c943f22b2453c50e49ad899226b23adc0ab160e4f143aa813f006a1f4c3ad80ab027a107420f9003160e2bcc66c9339063e0c8454c94d70ef6537c30f905500f212ec2d0505587c64152a6fc45b08b2537a99cc41d083e400c3aa8cd915f61abc5ab85a50b422c940ae83a7076612ec03c933920aa084454c943f1d062a0a66cc4c92b7e336209ec0ab006a04f4aacc7ed24d949f63f68b9c9ce31b446ad413d81562c1c9e280ab006a49b405580350e9e04f456e81a18f023aca09ec1a101562c1c5798aad0792344c4c4881712fe2ee46098d3b08be00d43eb813d07f62c1c22f8aad079216946808e70827b00d43eb87d307f6)) (q (ReplayFast.packedGroup 6 0x57e43f88b9cabeb57d45475197a32e57e2b11cc4902a51f6e56887db153558868cf85c11542297c56583c90806587e0e588c8ac3b0f5c11c830d13193b0e3238ec308b9586e69f8a84ac2b124c5e15271843649c28d3d1a72c29381e11c8e071a695866110838524e209e413a8315048d585e0fd8dceac2b185436786470c92527c81d51a78c2a1b3c3238649293e087c10a91a6ac2708f45d55611915221ac30595dcac1f086c587560da93e582ea9c80d50d4158261c487a6ac0f063c0d681ceac0b1decb01c1eb0c9142061e49080ac03579499847db955e0f0c8718a6d07121f6aaffd1db14c157f64c4881723b5466e194919b1a7d57ee435817a810b02140bd4fa79e7a3e9c4c755f99a06523aafbcc7f17453f067e08f3c9bb303140c280fe827b4654537905f15390326064813d1bb211bc3ce855f0b4a156c0c2813f16525602afacaa3158a417c53055f395ae2a3c53c917f15b157c654986a7152957be6c08a70a80b50145664dd9827a03246ec91978fd62e726ecc13d0192465c3c8877f29661e745ce47918cca37643308665293a2c343c8956b15b64eb4af3d4e728f626448aa556b8dae579a586c7b9161a46aaab4caa1151a0ff452f8b232a2f0f0c5cd5501959a4a44a0251978192340c8cb53a5953a2b0c543909714dd465e8cb80c9274a199c56d8ad7222a2b82a60caa715262bdc56490db14c9516e54f9443951655ac82f8a5ca22b180c3828ac5151e510c55a86bd0d7611a455189bf146e27fc5918991131e398c88a5443958a180c94e8ab4a74b37648cbc13d0192465c9d293ff84924e369c6833f15ae2b8455187050c062c8c4c88e631b4e5254562865918ee2ad47318469174618a415b81d5065241c4435538d98622b6a995d2a92a61465e064813d186219b283ac4cf00ea545a827cb0529ce413a618c7f126592cde99587b8827b032459b8c31293a465c09e4eb5a7de2d9c91e41419d6a540209ec13d0282032459b866529820504064938d166d26364c69244986303246188d0d027a032459b8665288530c60648b370cca04f46ec4b3781922cdc6868adf15ae41d459b854d027a162430186b91bca2a8c4df89ff151e0f3c3d889851cc621ac4468c310c52111405f820318f14be61fe93fea0eb050456d4e4784062eaa658c14725f12cde0a08cb11c8e2cda7e7d075155d391e064877d2ad12cde56f93fb027a05049e888210c06391c1e486b91bca26ec51989fb151a2acc590888d130a516c8bc897b016605c42308467166d391e35c91f9130a398c7238ab49403467c9e88fcf140132c60a080c91a0632c2894c469225132c656f8cb11d6157b6a868b04ab070bdc123556196061c14585502b95e21c1457b4253955e2b445858a6d153653dc82f413d8192094c815949d027a465e3be9196a8f7369c9f7413da056527412980c925ca05048158253293a535c0648d0d027a199456d84ff2b0617c467f85630b42099c255808f0c2e1dec1ae864d2ac24554a2886a5131e25047a645f18c3217c209ed49d236204f4af3502b84a60324815877d1a3e465e2ad85050f3a1f92815c0c904a60504686830395ae0c0c5704641827e156a27fd4e70dfa2bfa129c0c90282465c27f947b155e2c0c129864115bd094e3328a851582527430a830d047234fc4558e2310f6094c0fd902b0c991906064877d29661e74320547b8282465c064938d8cca17049c68aa0a6ef0064a3d44ff8192465c33284ff2b0613fc06491970cca05049bb93f7a75a2c129bbd4e7209e559c9fb86a929ce17049a9d3e31bb9413e57c8a81285e4d4a471c8e30cad13fe0649197209e13fc56f504f8c2a1dfca59928529961dec2bf9377199a50da27fd1970282032433295612bda04f606486150cca015ca4e87770f321e5c94284ff209e193410d91a70992130c09e8079012a02440c580ef02b64a1c08e80ceabdb2b6ca4e95e715461a94af5c7051cc1579e30a864d1e9e088c10d91a7099204f470d8090827b1ccc09e5197a91e579c56895eb1582092457a860302822c0caf68b0b0e0a285c4eb8aaf067e0ca48cb55e7a91e57b4af393faabdb03243bf81412ad352cc3ce8fa50c82383cab48ce905f61b1aaf5c1410cd957a63878e60abcf05049e88371233d57862348ac2a61f4c3c69a558fab1e2c2aab9d573154d507635c837115a650745615501a23229da6c1c0171b055076a0e8e46a75f47e44c288a92ab532c69fd85c1275d050665880c918120504af080c9196230248cf8141828203246818ade828332c40648c092a02343433386611546015c003814114f2298486e95e5989a34fa0a0c0f9070e16040a055e39b560dfa6d2ca79151e0c8c6d255d988d257620f3c1e7008954069dc93a58192340e9d2877f294e1692658c0c91a06199cac195011a06032465895e19a1a2b82acfc851126934369d2916a9963032433086671a0654046868fcb19622b6406486610cce340ca808d0d1f9632c4357870f1cc22a8a658d16b090a567c357870f1962569622f925eaa0303246818667233e540406486611a061704ad255d98096104c60155a595a22a845658ac915a6480c3578e60ab3f2aa45048a7ea9bb007c08c54cf88262a82a59c571274b43942d04fd59faa2b82915cfc915ed480e565870f15a5340e06487ef0efa3e943f08747027e) (q (ReplayFast.packedGroup 6 0x255c48e842f0bfd207623485350c06398c44e88e71746358425482030912170c81c87bb19c620741e08b3d22ba0132ae2c4c32b8a59569508968aca707142ff442f8f9610bc3a15651881250aa890d1211445590e56b948f0f0a17dc3f587b5290e59045628fcb15b6590c56c564f9cd21cfc37e8a7eac9b1bf4b25c3050e81592620f9646a8d751ac19d81652445591e0b183f52c8b02542f3930128cb132ca32546b8e560a64a35861b09961a8ab20c7850bee523cb08c7f124b557ee26487211e5a2e4c04955f58f8e1f0c1fd86fb1ef155f619084092bf554eea9d8ad2a7ff19948c14bc9844249c417541c38dae2f240e183d085d709e413a82eb048d17de2fb8adc966f2cdc6ad51018c2a44022fbc5f715451e463f58e2e8bef4ffc30586030ede1db40b385cf0bee5904abe95f5291e2b5c3c883d115fe50844c896472c2157d65468bdf2b1257d454a557d82ce17942f3957d291e1fac7178b0d1f9555f63be860b0c022a34ac48a952166170454d87eb2af95906b208c31291d59065468bdf2c5256229ffcaa30bee2b14b20964502ce173ca478a8f15c235ac4c888a91a7e29e49ff9647870a059c79a8791044249c4123827123e20c6c1b382c90ef2460ab22d6412c4a1fac5478adb1c5e2c3456c8ad72c8758fc55a5641a91e30c454756258b822b7a9dcca311a3612d22fbc5f715b9469e57b86d715fd26a64d491faa0a7414c4c84f3799a629922fbd6250bee2a8cb208f350c16180c300833f234e3cdc00393b915ae2b6456f86650dae425406a869ca34f59043058603234e58a4b158fcaa34f0cfc56280070cce56648d385c115f959062f385e50efa182c3018601291e1fac56b8ad926a255f636b872b28521f8a7e1c01700363f0a88ac7ef0e4e1f8a2fbc5f715451d5eabe89ec8bef58942fb8ac506464ee42e7833f0eae2b7c55a8adb146e2b844df89ff0a6a1c1488a8f3d1f4e0f0c3c889911326150c96d889d1b4e388c56c865921f60acc2e180252c6557d63c892da8eaf58942fb8ac527721df42f285e72bea2b6c56f87eb07861d5c8f993268eaf2b5c1e187eb26a21df47d78a7907122ad429a846917b207ecb1f8ad90e561f8c05482ed04de0124254875711c958fe37e962cac7b3ebc53a563b802e006c00c8922abeb0cfc1fe95f4a3e70e246ed4fc38032259a6e6cdcf0696080c7e14c838dfa2b2a2fbc5f715451d5e62d91f28e6b185436794288bef58949dc85cf067e320c79a80070cce2b7c3f892092c5617dc45f87b50f720f0c62c81870b52146439a875713621da2641d3b9190658a456f4c83ac4a4ee43be8ac5067e320c56f960915ae369655a83c31b49320e3f785e70bca1df46e6877d06460f0c9a88a6119060fec834563987860c8c66989ed14ad37361918a6d19360f0c83487271b9958de1638766ac131fc43339608ac6b1d8c3ab8768ac67338c59e80db069558c62008d9aac5f1af41058ba0ac4b059c56e48278e2e209a917c0a1245d4d7636f935c9e47186c79144ff8e6e13fa674c78119d1541e35e95069bdf49346f74ec38c2e3b0a99ed33d0ab5405e80b8078935300f44d4525181464942838c02b20e1536619994d8aa0b54142ad51cf8036473a917c027245d4cee199933aa51708e4945518586664612522c33f148908ee307823a81bf006c06f4d4b80ee352aa53c77f294d27c619c89f0a723182c9c843cb80320f2aa8dc5e10b4125ee191897a902b0c8440a546b8e5651aaa11c3232a354cbe19a932e9efb1e047be535f8f024d7a99bc2cf266d4e4e3ba93929ec718747b152098726508a26bc4d72411424e04c9092a0c70ccc831520588a64812b06cb4119c62c6411d8b3cabf30abc15b84dd0bf61d12af3c78706460f0c33e896d0aa22fd29c6c0a1014610f284ac6d7212908ee384823b0cb14d2638480150cb1487e3838b18a32f102c90f47138e2608fca0343f78d9e0fda7e6c0b304bd2f7e2e08a9a928f100c3828603253a1af429a87c517be251c4c9899513de289c52c8e231242072c3a185ff21920c149a449478e0a180c94e86bb0d7a11a43e28bdf1322263c73188e7174642f47dc894682cf340c0b3413d95a604f45584db3815a16920b3d6252bf2059c8cb8fcd01924b6caf38adb15461c1459189911b4e4e346d98ad6abcf445456d52db8c2a1b5c323960d0c913f368cb8ae087a3185436b8bc90c91059e0b383d10efe15fca594ec988062c8c7e68d9a87a33b2406495f9232e58940b383d115c20e1c96d82212bcd4b6e2d0949f0c96193c3bc86eb24dd3b26afc9625232e0f44b178ae087a32a8cb12919715c2539c591898f1166508c1e88a8e82cf340c551919702ce5894a118ae12856265c40b8adb14c257d4b189331078229e4110838506de37642d241679a0657e48cb81672c4a032457094e715464b6c03b9531059a0b2456d8ad7164626446d3953318da0e1476452dbac4a465c57094e71646265c40b92db078258c66af8a60a5b75894afc87bb2c6216820b3d5f92c4a58cc3bf85a50b423c74b1a80731ae2059ca1b809725b558ce8cb9632ac6b58c43dd818707e158ce55194232be958c627686f2ac5f4ffcaf35115a22a2b5aa16d42d15a5425e5788a9714d22af484b8a80a74b4e9457b562d8d4e4a72b15c7f125b158a63f88d94ac4f1dac28a853aac4b) (ReplayFast.packedGroup 6 0x412491c9490046253c0498091011e244c49186c7039614d42e78b818bfe31a46b44633808a186430b8b5908fe1d4c3bf8f590202173c6338ce107163adc9c98633020e1eec1e08b81153a2a1c5618a6f064208e402580e1242933863bf86170c323d64089939298cf1d4c3bf847f008a185c30c8f590202177c2e7877916b2199478d83892542482c0b292a10f763a041e083eb0c9e04140fd80cf020e2e0454e8a6f1b9e319c67c4b81ab7626445c08321152a296461cc4092c3d2e06454928082034a9c2ba404588fe1d4c3bf877b063e0ce419d8045159a2b4c4b3920308121f146d6899327aa388c3328b810d4a4d9a022c7530efe1dec19d8b5908fe0114670857f0202340c2f181cf1ca630e48f74e5386760ce44a49063120650044a74ce1808a1d4c3bf877b06760ce423f8ce10b9e1dfc3bd833b06723d6418f8b590c4247bc3528c1702ba16a422b8577020e394c5828a87234e599cb384e53a9ce37042048e531321499681e8e23115547be5c083ab87561eec84bc4bf262133863bf8f590ae2200622b85a0808b1d4c3bf877b06762d6433288010afe04040228d030bc6073c5c08c39982e0fac9324b818c8e1eec23a9310808b0154332833b06720c7c8318045129e02444898409269641a43d08c38900319943bf877b06760ce478d87a51eb20e2408088010bc6073c08c857708a2191c60b87b324c920062b8857508ae02b42d5447f8ea61dfc23f83331e6632a43bd8f2d202e4f94ad481652cf2306c2f18017244a0a64697927307c6130c5c0869e88ff1d4c670880115922b34a9d8ad30e0a5a2c23f967a90031704400422d859608b2767c2ef04ed397616783f8993b1dfc8f7448389e6120a400cce10ea63274ac790970ef23b3c0b2880118360ef4ad38e5c9d9f187430d8ecf12064aa44a75097ad161dfc3bd831f212e4e94b37833b0672240c954d56f1209327667087532d1a11fc57a8a9b13ae2c2c5278a17160629b4301956101c22b042348535253a1af42e195231216227464e950688ff11fc92ad4870f692006b3e931088ff1d4c67088010c3a186c3bf805508fe49543d08f5902ca306c29e92b1255215dc2b88d2f03720a646a252558c3a186c3bc925502ca306c29e92a91a5e39741dc897312d6178c9ce826ea5534c443d992a8a4ab1dfc7ac804501221e749a548018efe1dec19c96890f3a1e8402a82eb12e608ac03986df29c2495493b84c9100209dab46c24902425a2c57a89d71616293c50b8b030c06558456092d788d214d494e86bd2a46239c25492d700995a2e2bf877f2d121dec796861d1eb2044c0b285771836124ab44c33906763d64b37c4cb04d246845944ce18ea61dfc654831f2cde1fd46708a8d159a2b44569870507ae10246d687c527aa2e6c8f98a5ead0f10246d64ce18b8259bc3a9877f19520cec19c896509961854a278ce10b5159beb3796858dae4c4ab3fc4750c8d36b66d687c4a5cf13242d44ce182ba46c23a9c7850bee33843a9967f291d4b563be92e68ea71d4ca474d4984424f4a3a9c75315b2182c57087850bee33841998c3107ce2d6456d8ad70d4e54cc20493d3203607ec6a4475399c21e142fb8753291d2dcea878c408ea730c45b9875325aa186c80b475396e630c430e8752ad072c2c87a94cca7bf29f457a93df15dd5a061968802acff0f9c6b35149a2922c0aa13c36507794e7e9eb8af6a55f0ccc30e829b284e4e7c390801902c60ef49579272acf3059472e96790b5559f626192a0acf72ebc53b54cd95ea2c2c5d78a84a84f1c8c14c939ea65f072c537501786660f9c80b94271dee0244b3d47538536007419983e724fe4cbc1de815d165239e4a668752acf3130c9394b8197021be296ac33307ce38bcb3c92d506cd59ee0478428acf30cccb3c8227059a533477b5679843a405e4e886dd202d4c062f39300a2cf186430b9166acef01d403986f4a2cf008c4a4896522ce240ab3acd8114e901a630a8333043601a2b39c07304462e5aa6cd27300f20574a6c5671a8e224cc6c0566f8c2a1b64261944eacdb19941c29292acaf0ccc939927506d2088c07a8078a08b1b648224b59acae2dcc1f389d1182e1bac376815d208a30948c2829516b210a2ae2c64d027e1922670c7850bee3384ae29657291d4b9e3de87ef1eee597c9a84f098c2a51acb23841f26a2179478484c90e521f8436d92e6ac8f51ac0ef964726a15716a478ae119c22b1454789ff146e26fc3c285f70726599c20483212b8a2b64305901b1322263c4cb889d115218444a089bd102e39f492281a9047e08f440188851052136e14284daab8b1b5c87582692b8a4c42b35c60b1c0559a61e98c34accf1becb1496572cd22c14a7386150dae599ab34d6570df6188437e870509fe469c30a96678d361a74a4f829305362d22973cb9325ce1a8ab32d18f053d598e20283050875598629a9660a88f294c50d89db160a382ca2356619c161d0aabec661220126a619089a92af9597e2f3965d883e1f92b2dc32119a559669ea884e922b0f4c03285cd922a173271bc7411c6e10f2b2bc7eb2619590e15b8dce99c32a3c6708ad6ac8320b4671894b167a1b2c1938bb099c32b14b209643291e26fc51b89ff15c22b6c3018705156a14d494e86a50d761af4a918e6319c22072a91c9570e860c14a91842f9322))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c24583c71c150d861b0868d959a297c9f18aa103963c0c79e43618ce61eb41b08aab15e20ff452389cf157a29a479e8603039611a44c88995132e398c4908817174618a42e184df0136409a1b0c33f06c21c1463c842f080638c42428577015a33342d4877b0d1a33f263ccab92a6e072c29a8f0286c31c1452d836113ce299452e83fd18f1292609e9501128e1c14ab44947a982540421789472885248e33292da903b01140b38f550492173c3a9877f0b1204842bf838920b647b478d881d020a56eca7389911b4e29242428577020e248c19f8da915922b345658aa10d4e4d4a6d4d4e72b7626446d38ec51f965254731898f1b522aac5788abd15f20ca42348ba311963cfc35990709b5356ec4c888a91fba10ba4a7c9410d4e2e445d0827d20e2232a491d5bb132222a47e586371246533c471ccf11519207609087ad04921624339881d1e66238c5698b0515862bdc3018da9123a398c4738db71ac212142bb89e30226253a6d4c5350bfe06fc67e8b290f6603d4ac54cfd827e4caa63cc4690a6a47746ee8603132208f435e8fc11cc641c431648e391c6533c5648acd27c62a843828ddd0d4a38c409f84850aee278c089896691c719cc4718aab15e2291c4e78abd1e7a180c23489911cc62e8c76b862891c719cc382842f1e7a100c4c889931cc6388c47186031c6212142bb8113008636dc4f148e399fa271c55c85350b7e170c6ee82b3200e1b2a217c705153e2a9c23485350c063704217929d132a239c35d86bd12423d0c254481d8c6e2ac48ca8ad313b6286c5298b0515862a7457b881d0e0e238c45488e7248a19546b048e38786230c41784350b7e170c705481d8786180c561846917b2082c582853514a6286c4ed929d0d4a1aec40e88c312ae33d441785c3288e48bc24588e28c6f18dc4dd89fb299e2b245668a8d1542180c8de87051f4e08f47648e31089602fc63c46379bca18dc5558af107fa55645238a0f139e2af454b8f3d0c0611a47018991131e265c6d488a9102e49144178015163118de6f287050c6e3cf44c8898f132626544cb889d1152239c6d388b31c46248440b8ed115162a4c23485350b7e12a41598f43a45e17fa768c4030e0a0f0c764839919ea20546e78ec5039202e404d8baa8c6f1c144d989f314562a7c553860325ad11fe04e934a8203116c2d440458ea611fc02281010afe467c31b8c670b9e35ac4c889931b4e388c8cf94ad25363d5c76881cb15964f8c5c04ed18b8252b2737cacb14ee50045464c1d8b822bf454d9401150918de23f80450ea60404500919f0afe1fd43bf8ddb070a319c2e78d6b1322263c4298c13094618dc7a18ad08c6f467c6b5898f182626544908fb71326388c4c888a929ce3d0c2e18db3081216fc74387511536285c5368cf12cd6042cb30410188fe0114500847f008a1fd43a9877f0f4a19948cf81010b9e56ec4c8898f1326265c6d38c131c46205ca5684091e860ccc2f88cb50ef63d5c30b86372726072ca9f8c1c82031d4c3bf94b2808b11fc3a9877f008a3f2c7dd81010afe0414a738ed1285a4e7c5d78e6f150258fc53a4ed18ea615fc63385cf1ca356ec4c8898f132a398c6d389211ca139be57c8abb14ce29fc7fd8469258640f2729c6a72c7e59d2728d4e700aa3f2c6708657292a3b146d98e51159a297c9f181cb170139467db89bd1a3631dc2e18e51157a11a45d184890c520adc59c4e518d4e58fc737946f070a2a2a6d9d5d71ff617fa670caf115de299455c8c69839614d45c04c679a061d4a080c47f008a1d4c3bf810108aa173c2f181190aee12145accb59020b04145694b59ab7626446d394e714933f2c32b44559b6615d21c0caf91576299c9718a7e83c352ec4834101808a11fc0808ac9159a2b4c56592030d4e1024a6489931c464d9a080c47f008a1d4c08081e084d72ebc53f426389fe45fa0f0cfcb0efe19b408287ab29ce0e1c20481e10b9e56ec4c888a91b4e3dcc32b8be519e107862048575020e0784678905506fd0786a738e50820311fc0228fcb07261d4c3bf858907120414a73826306660f9c79493ed0ef64f4c7ac8a4901ea07ec10e843f020e536492089d109a6173c35295bb020226444c789931cc622a44a08e2320321a0420481e117422bc20f0c7410e7e0c2c27c84b511ee222c8c38b9903c20e02131c47f008a3f2c3a9838920b60414a73877f0e5a098c135802108b6115422c8a490ae2041c2e78f552b7626444c988a91c4618cc35290191247102449146338f7613d4988426b8ef20414a73872d0c3e07dca5985cf0bbe178cadd8019256226444c985771152388c08386331f9616a4768815d039a051413595cd07f60e9c3dd86a52032248e6788a97151658fc54946338b9e56ec4c888a91f9612ac2cf8101077e0eac1fd8cf0875757c454b4263a9ce1d4c1c4905b0efe3f2c3bd83391eb252cc2e78f492b76263c4c989411c460eac3528e7b0202406408191c309561a040a285a904f609ac13183b105f904167e58af7160a2b0cb1f8afe8203539cadd898f13262504711867f2031011623f87530efe011430b8619020a3d64670863315a6480c08085cf0f86265c40b877f0202177c52f84092542357426783c10dd61eea082c0450c32185c3bc8b5908fe1d4c3bf857f124605945ab92a10bbe15ac26780cf00ea) (ReplayFast.packedGroup 6 0x30e432384ed00f1319e534837114c930e632582cd0c8d307660d816316ae0fd40474c1b812a025ca324bc987123c6a5cfcdd906d91d4e3a980450bc2340a524cb050d722bda346cfff1539116e4e58a0b14862022129c9c7140e28fc4044167808e010c2bc41038e0a36b2022c10302ce173c02282531862116c3464a0196161d444eacdab18811a368cf8c41132222a43a885c10d191d46b0d8aae88b701141298c31067e1d4c08181670b9e1dfc12486670c6e0e1402a8bc9233e31044ea8991131e3f2c7318da7182652343a88ad1155e285c87a894708b63f041e28ec520e127566208997102e275452f8ad123b62a824eac055179231043a889911cc63ccc17581fb0b82116e8428af484a71d4c08181670bbe173c022877f04a61fc44ea87b90f6a332462c81870b52133c00f802108b638ea129c2530c6e504c96480071d2e4b3453946378cce04f2129d19f04a631044cb88170b8218da4ead62b00890d7e30c835e8f3f42941de40a79536029c5424103808a5844081919e8ad70f049c44103808a58443cf8753020615ac3bf833313aa1dea4fec76b0ec20bbc18c49d58c02275463385cf188226446d385c11596395c53b49d5950a43d457e8d3513931024a5d479f93921d4c081856b0efe0ccc02296110f3e248c7968a010b9e177c2f189fd1d62170452f8fc312ce072c2048c410532265c4ea8d2e93fb53344b28c9b0df60a6469792730da6130c34f49c98ea6040c2b5877f008a58442bf83870f5619844e49683233e4f5c2e093ea93930ccc4918f2d140227f407589c88ad70114b08919f0ad6040c7378103008a584460e856b808a15ac3a9879f0206292463385cf0b8229dc9668a8c94932b4457a8ac108d24f3a2b5c7f124a904163578a9482070114b08919f008a199cb0881030ea61dfc082833317ba0e1409e877b0ad63eec5cf821d0426536430f807508b6116407f83690782251c52485cf195e2d663d895670d5e4fea524d4a70b55251e5368c3915f915ae02a83330ef63ccc79682eb128e28042ef85e30ad617044b38fc302ca033c14c942694030ccc7968f330ef659e4afd8091011e1b1a4a3c9652b520594b3c8c1b0bc602a464d831504ed041602287530cce04f4b088c670b9e177c2f18055020a3102491c33921f1207611582ea82070114b148103233d04164c88409020a297c5688a8d0fb70f5c5cd4105915222742e08a6d1536326c1909245062a36d411781fb04e5040e3a980450cce04f4b1480552c321e7c0818991131e26544cb8921102e340c2e788a90209040e022875302061e7e3bf86152afa1b3ca4f8df10b5104167db87512ace10240828a5f15a22a341eb8d5c820b214c25184090c1617044de8a6d1536072c1909245219218449068b1c82070114b14840929921f142e090f4808b011408281030f3e2ac48ca8b05150e5804537479f820a01140b385cf1d4e2644454872d0206011408281670b9e3a9c4c888a91326388c712899512421c1429a85ff207a072c52b472dabbe2aaa1f6d4cf15924f548de414394e62ebc55341038ea615fc08280450efe040cac692c9160a4eb41c387ab0cda18540e14103820a01140b385cf0ea6040c3368143028b0e1c82d41439d4e26444548e251cc61a34aba8469000e544a081c045020a059c2e78ea7132222a471289931c46015c7aa87530afe108c2f1877f020632d41c387f51d6e52742f8956b209e1cb4a7385350e7e1d0c35282ff0f7654c41f783ed09ea0734a7e81452a7e050a081c045020a059c2e78ea7132222a471289951242369c02b87530bbe57b434687db02061704a4b41038afe1dfc08186d725b61e7c3da47db800e49ea346d4cf22b1040e29a85ff037e05140a19515022651dc081877b00ea063419e90eb19b918dea678a5f151a440c550456790da083a1b0ca891abe296209ec38920b5041602281670b9e1d4c3bf8589020a0d8402a8637027a04142c487530efe01140b385cf06c2015431b8a010bbe178c8e7953b0fea09246b589911cc6369c3a88923128e3ccc1c287a90f4e159c3018ba31b6e07ec4f18091066e0d9c1b592a5031a01e49f4900b1d0d18de3fa8665107e376c8cf87db1ad658844c8898f132e185444e8c13102e3594410842f975237ac58f43618fea09243bf81210afe47cc65a8a010ce618dc09ecab1160a2c2ca0e8af6820b01140b385cf103a04f41b08e5102090d8602281670b9e20741b0813d00aa3d5412487530efe29247998e2f070a1e7417581fb085e2b4c5828a6f15862bdc30181cb0a6a2e8ca2285fe885f248c346842f15562af479e86032bed10be4d38927179a3cf421749a78c062e8431686a508be4caa491d02b15e231e4532413d80aa248c41f813c924b24846d9483f8cca0e145e44361903a1d4c02281670bc6173c3bf8361107e2d642428577023233346e3483f9e360e1409ed501027a20fc4cb8817124a297c5468aa1039633d2492c83f132e205c4ca89211326388c4c894e7124a36cc634945a924b22746f28a5b14b2269c50f89e714ce29741fe8daf078606a473e90fb047a1844b194361808a248c40e81671eaa09243a985e30b9e1dfc5248bdd06c22ac48ca8ad313b6286c5298b0514de2b0c57b81cb065211a429a86030bfe24744928e631152239c40b862906f6358421b843b0d76)) (q (ReplayFast.packedGroup 6 0x1d7602a883e84bb2a8c5ca8ade849b50e456f8aa323f2261c4c48e23102e476c7ab406dabfa47e2033c06d0efa019c491946b2cbe09343f08729002e006c363896880db1df4033806d1f4a1f8439591be820337944c28989113a205c82a8d6480db37a43be80670bca179c3ae877d00da3b0c2f381cf08de09741f9805500ce1f7c210810105e60bb430a877b0d3a1a8c65a91b10b3e031c0c7410188de37a456f80670fbe179c2108de90efa01b4a0480a905e60bb402a8ddb02023b5c3d1911595ae42fe35c8ada8f47015412e8de51bd201b4033877d0f461e9c13781fb04560b34a90813f0c02158c0688ad70c5624c44518817069a35923d1c05504ba37a403680670f4609cc11582cd00ee2cec23e856301a23b34a3a4ed793ea1a7c88a855a9d9b37944c28989113a205c724ce491ac9376e30e95190ef644549a081eb2472156a12ecde900da019c3be83851ae6376c06485e50bce125c12e875da9d21f8a036c0670efa01b43ae87e50bc2591a3aec75d00ce01b492a877d02023b5c3f087291d993b5e2f28ecc8ebb1df4033806d124651ac92a965f02020ccc3bd8f2d195218043ae87e303be1bec64d8017110e037c89380228ebb51acb2f875d049a1f823aec6fb0e523b5a126c5e10bca4d42036c46f0202019c3be875d1eee03242f3824d0bca1f8ca5f806c849b1df43ae8f770192040403387df04993dde3d287a70adf16041c5424d849a16042b787a4849b11bc1368fcf1bca0e2c3d3866d293a158c10b80d10d4a09323aec46f020237a4033877d1e661d740364de98efa17842bd94b280db1f943f181df0bce1cac64d8017110e006c036917a8ebb5024033877d1e66125c3ae861513ca386c5edd4cb29251d7603391d104bb1df479985e70fbe1084179825d05eb35e488a869e84bb278c3ae410180ce1df47bb8bdb0e3e30242f381010cce37a4b1a410197b64b54033825d0efa1c7c3f183fb17b63ddc24e810105e60bb485f86a51df64454a6b855b0b022b7c56b9475130a0bd47318a571b8a296288acd79101a1a8a033c77d00ce17948ff87e09d8716048f64d91a7de2b5cacf8ad892672af48938a748a0b24cc81e40678efa019c28287310fc23e0449245058a0a2f6eaca90208a0b4b5428249258bce4d42282c06726a2179c7d2948b0a0904063be8b870fc6179c21040678efa019c74e8727222a0bb4b1a86610202160499e410180ce12743be8e9d0e4e3e0488a82ed15be0fec08086a5154629848fc82f59312205c85c8aa2820358d43b3813f0a76158c274951480cf02543be82f50fc21f8c7c0841d0152019c2c0855f2b02156a033c2ed083a0fec3be81010ef624942378adf00ce2e54551410187f61074176892508de2b7c551810117292496237877d223e364456f8aa3124a2e5688d8adb0dfa2e52492c0550cca20fc1398a8f079207ec5d4889f18be388c4608d5d1ead0bd63be892505e90046008855a924b16043d291ed0adf19b4a4e855a85eb1df42b780950df60bec52a82ef05ea24943f285e1092e01543be877b063e46f43f285e115be2f6c033833306722a3c0488ec30dde2b5c8e1813f0ab611743d1859f04de4ab41dd51c3a37a50e47e5805504e607ec115807301fa158c22f862f1262228c82ac3d706913b0e332847718723b0a033d1bd00aa1df465a94390dde473c1c28d7304de04fc0334cb58cca20fc9a0833c97b7446c199833920aa02444d084770b3e158c92183ba8adf025437d82fb14aa0bbc17a8925237a37c4377877d0fca17843bc91c300aa14f408083b7077e167c2b78d7317b649ca2b7c2ef05f632d4921813f0ac504066f8805528721de404a91cf070a09bc0f680910ade04028e7c5e115462b7c547888d12f6051c06888fca38714f48be51bda9fe1ee400892430ac545f63bc85cf22362b7c8b383b7077e1bbc82a8ad7078249cc2cf84f508be34ec1c049258efa3214492911f8ef6031c06688fd91fa158a492c46f0efa1f942f085cf1b22015488f866504e620fc5518adf03f618f42b180d1151e2ea44928c5f14d223048ed4925975225ec45086a91249447e3be846f0fca178488dcaa315be2b6c87cc3c9172a51ec4ab8c072c79429662d8535223d421683185351d51418e3548ad89833179460c50559f962b5ca1c8a791a6a2a3c49a8c5b1b8940ae8be873e9e6f3cdc549418b83160732805c6052c59401e5bc92a09fff0254047833b1f853fee4278a9a9f8759941df4f9babe62b6a79bcac91e063cda7b9c2930daa1a72789c0751e253d2630286ff14193d0e37f86a70c0a283633f8a0d0f893c6e00d801902cd3c0e1908a9296ef1dec99a8b770dbe1eea76bc41f083a50f400d8d83002e326c44380230c061ae48934ed18b5605941d88deb0ef53b3620f841d07f642cca1e801b002e326c443961d0045319e6338a6c8deb0ccc93993e10de93b1e44d8af89d2f2c1454e961d150d39be5858a9b150a55841908e51847236b271dc79f1a5e0ce40484e3186423e6a6f8c6170c3202426f5c6170c32024a642c33b190937762048321020708e40814dc7a696091c10a8ecd23e209e26d4cec70f8d340e3bb877505323a9267ec2c707793376166822a996b025404c82f514aa0efc1db911b04e50a2e5ab8295051648ec0484caf954e2ac45558371155d31e633687a498d3) (ReplayFast.packedGroup 6 0x6bc3e88d911a02158c0688e091bb71ee41e08d5195ba1e1c4b78c5f1b162a3a48ac7872b4225ba0d7c067035e117c2f08d50835f06bc0338ddb0bc2162468085630ab603442c28139026e2454704cadd15be37445474915922a2b726ffc5e70bca01b400c861e922b1eb468087790cd21e1c4b78c5f151e0c841a5834d078207ec3dd83b70d4a07dc1758914835f019c2f08d91035d37a68d287b8835f019c6ed85e11a0206bca1c8add0f0e25bc6098ee89bb7179c2f285e1083a4d426c8c45f1aa32b743c3896f18b64eea0d7c5e10bca125c033877b0ac6156c7dd8585199e03dc036845d0b3e12fc0d780789a7330f439f4d0d95ea2a6c6ff8a84867b2e5419e878915f62bcc541917f15310cf64b7897518b6388c19e4cfb8d4e462266fcd9b155d333e19c8d6e996b305c3dd90970c65329e6988a8a983314ec3b24c0795f62bcc3578b06885b301c3c5896f12ea25b462d8c1318be21ec5978c65085a306418e8d3915162a54538849f06f2344c215825698cb2bd4a29952c885b1e244b78c5f085a306654d94f3069910b64bb89211a7217fc4b68b2f12de304c54a8379085a344a603cb07153250fc50e4bdb993642cc1eb8f70922b2e545ed8c070c0a2452603cafb15762f1453f4bdb95e62ae45e28a7c922b15345bd8a831356288c53f8a71228e48d41ea84e312292dee1868b7b12ae34c455f8dff15152e565808af115f22a5c6a88a8096f7398c625862b0f12082454c4b1187fa296a52ad0750b41240e199941b07c60afc1de43818396299219ed0190e7e1d04af795451c123f7a054c605199d01b62f285e70035019e03387ef0fd61df403680a907020cf42f0857b22d612145818afd0dfa2b0422a85351ba6369c4ab873f207a50e45e48a8487031df4a358923120627a464d433d80ce1fac56f80a99bd21df403680a91e12019c3f780a907022a3c56d906306791f7e2c08bc887031df4036835f00ce1fbc3f58333084e1dec02a8617107e4c048b3811d194d02a603680670fde1fac3be80a90b021f7ca358923120624941c08389250e24cc4f4c5e50e5213244d685ab0c3650921c0c0670fd601b43be80a9084e1fbc3ef892307020c843f78b7a8703240ca3583812166186c2f28729135924ce00b801b008124960e681890abd240e04b96448fbf109c54783210dde16045bd83890c821eaa054c06d0efa02a4a3596470a7f107c5939350870351ac98089172166059460c40a980ce1fac3f7943901522a3c56d833d956a0f5c29a8ad904bb1bf475440a980ce1fbc054806d15b62ad41c2833315b2301c4aa8e2115ad02a603680670fde2b6c12e80a900ce1fbc3be833d266a01dc29f8a7912460c341c0877b063e240c3ef8a8b1b0a2ae2481ca591b0a29923efc2390096095c43a8b2f06f20fecb234381a8d6186c98084951e0a4d4219ed46b0bca2492054c0670fd609743f78adb0efa2a3ca1c80a907ae4f7c3bd831f07ae2b6474186fd210a29d212ec06d0efa0ccc3bd80a928d6248c796930126a21794b3c80928153019c3f7806d0fd61df47dd8adb15b21bf46c894390c022b6c2e787d71eaa2b5c1c086fd22fa24cc13d8c07187a226a036c06d1a1a2a8c054806d01921df42c087ab0712019c3f787eb084e09b47e78adb07ae4c9a054c06d0efa02a42bd84548153019c3f580a915bd07961fe917a8153015403680c900ce1fbc3be80a90fbe079448187e904ba4df430a833d0ef50976036877d00ce032402a80a903ca240c3f487ef00aa47fc064825d0201240e606824d04bb1e84a4085a483cb1f7c03387ef15b601b406487eb0efa09b412e83d70c2a1dec0f2872b0e52240c19ec5a50c2a055c0b091b12c060cf2481c8871f5e45ea0f2c6150efa1fa41fd81e50d4a16940a394a915451f7e03387ef15b601543be883f0be2097430a8e1b08fe077c24b89e51206462c480447f8c2a386c2f89409092e27945ed425d95b6514437e90f9154502a603387ef00aa01b4064877d222a097405487df08fe025468f8aa31bca0f248fc89851312227440b8d65143a2ea406881fb0ac21e849a582eb03e6337a489c01f00420cf4796447f80ce1fbc03680550fbe1df43f4847f0f4247fc3be87e9122647e48bd872b28fe099a489cecd01a2347c2b047df8efa1fa4064838508fe02549be934b1e66091a23fc7e9019247fc080c47f14aa3b3a054d11501921f7c6069409084202a4176827303f60404a3a47df81920e14606824da81210840548c6480db019c3f787eb0efa17842f285e70faa01b41268ade86230a3418882fc849b109c2c0824d0fbe18543bd855f01da03dc19e91b12a311f7e2c089f52b211e8e0768560849b109c6f28581151e0f5c56d824d179251443548bbb143909365518329079204842a6858928721bbc1268a8f23f2223450e8985016605c445480e7102a44e4420424d8b020e1c588813f0f5501b603387eb0bc22b7c2f08aa300ce1fbc2f08adb0efa1fac2f285e70faa0934036861500aa1dec18f8f2107921e8c35295190d3a09ec4b583fd07322ee445f91db13d2491c4898a5705e2031c2af866519f51e8e02a8a6123b6230c46088a91826336caad883f151d01b656f9115154601b4530425d95b655cc35c93af154509362f080670fd62b7c03387ef0bc22b6c3f5824d20c6473a126c24d04ba))) (q (q (ReplayFast.packedGroup 6 0x16940a38261051f5024a3f42618eea1e2c4b78261151e317c609842f1545098654d8aaf07fa439c66f410580ce047c8db8d010156084447e856301a2519c6f2878b12de304c62f8dfd0f5e0412108c067023e02ac06685a50b4205741088d79296251e4378822d8c3208643244211819a16840c285a502c6534c0ae8b5700ce047c05591b71a0208442b18c6901a2186437a421180ce047c8db8d01019a16840c285a502c6534c0ae8b57072602ac2558261045a0fec1d8828f0976143c592807903a60a94189831704221da43e985630ab61dec81281f3026e09ca189c78b12de25046098c5b1f962b5ca578a3729ea31dc37b8d130d5e2e3c34181811c990a3e00c8bda84c31c94ad5422d80ce46dc06685a10b4a058ca69815d16ae02ac2c487e90eea1ddc3c585630ab625bc8128139026e098425d850f164a01e4147842d076e08b49e342619f9600646c18c9b146e09844a4411f819a168487285a505fa061406685a100ce047c3fc8313067a553ca458420867b0334189811f00ce16940a38d0116e10c4e08f80670ff2061406685a1095616945ab815d02c6534c4b483390032146c25d8e750fce01e43ba83fb07663b3c6bc949d043219240fc86a5045e1e2c4b7896d12822cbc1bc8ad90ede4c0c33f411f80ce061406685a50b420c4c064833d11fa560483c8e810abe025c733858509d61dd43bb811f074e01cc0ad81830542515c48b821b27e5245e6f293fd042a07e41178aa30f160ff459943a7982e01e43dd82cb0c910cf66bc8e08862703345ce8067030a16942d08b5702ba058ca698ccf0626245c3e983a70ef61eec40686a5182e34042b1855b0cd2187c81281f3027204dc9a5833d172a2cb637e8ad8922f0edc98884bb26a10c4e1d68b830f75061606685a121ca16940c282fd8f0252cc2bc857d015906160c28067015646dc06685a101323a0404a85a51a02099c3938099083a057414587e90eee0edc72e83f91e260c4c60c41858132033403381850ff20bf43c095d51c1d0bf60338185019a168404c8e811d9d061604c853d019a168474080950b4a019c2b1855b04ce03440c280c5083a0a2c93f80fd0afa04e409b82fd196a305c6f880910c9a191c10a867085fb107404a80990cd20bf437d81011f350bf63f487771db2354214ac1c51c1503362f0806715ba033403380ab052a46dc2f082fd11fa56049c5847708f2179c2f285e126a2179429d85e1122e1a94378864502b60244a0a8187066a0db248bc7270ec21d943e8831300f2056c6f89605012123f668085630ab654542c280f701da31a430b86190fbb2404934891685fb0a5406691b700ce17842e782fd08be572456f42fd85fa2b7a2aed3b70f0d0bf66808fcb0a9a37943c5896f12ee4edc62f88cb124255547db84e70f5e0414068817f016e15742c2812101ce211c40586c50d6e2bba082cc650696041214ac5e100ce2b74066806701560a543ee87d90fa21ddc3ba80cd0bca332c3b086e30de2057417e88fc8fbb033414a87dd0eee46dc2f085891b210a562f08295208e4e2c9508b2d08ee0d7c4b44b2d819a46dc2f08589165a0ccc3bd8dff083a36463c38a3712de3f2c56b8adf04c22b62596c15d08be033403380ab236e17842f385e50f1625bc62d8c132b562b7c596853b00f211f403683130eca1a944e69454965b117c2398f13035e24147a28948852b033403380ab236e1784680829506be158c2ad80d10b0a03dc07686f10c8e185c37ac9651ba2245a17ec5e502ba06342d4879f00da133a14ac5e100ce340406680ab236e179c2f285cf0b12158c2ad80d10b0a03dc09c813715be0bf403c82fd0a761e2c4bb89211f6e25bc7e595ab052a10b618b8279059a1d9217ec78b12ee24847db896f1f9601dc78981af103a0a560418ad715b20984357831f2b0e10b20d7c33900320a54a1e83b6819b06bc03385e10dea0bf45969581293a4e2c2af81470b0a03343ba877715ba2dc45e38adb15be514455186a911192f1e1c1929296e32a8c3c5896f11662b7c54783fd281d03362f081af0dea0bf40338b2d293a11dc9c58b712b02157c2c2847915ba179c2f287f901992dc67a589692cee1864b0240cd819a056c00b877b00f218f431c8bc716e2538a5e3c0170fc64bac17782d116e30f041f98d4715be2b6c4c086a928a12cb603385e105fa3b3c56e42fd80ce178456e80670bc206bc37a95050b0a36449c5847908ee4e1c3e882fd0be254c44b4815b182d0bf603385e1035e1bd4a8285851b2211dc9c387d10faa1f5c2f385e5165a25a400c8b7103e207d417e82ff15461e2c1fe8979102e2f1a596c0670bc206bc37a95050b0a36449c58479270e1f543eb85e70bca056c00b8c1700f21eec16082c705fa2b6c56c8b2d045e2cfa6c8cd010ac6545407b80ed2bb6305c30b86190f76332471546f5835e179c2f285e100ce364456e8ed7293a411c23b847927164a840ae807912d20ce410c8019052a50f430c8649076e1bd472e4ed780ce36442f08ecf9a022b7c547832126d136460d78f550bc2019c9c387d70fa20d7c6c8904708ee59526c8c5630ab6161407b80ed182e32d43198ccf0122167c7e141af8bc2019c6c881ae9d9b1ed43dc94ff1d5339ec8984e839e3a4764adf8f4a835f06bc2f080671c13340456e8aa324d22a3a0d7c0670bc2) (ReplayFast.packedGroup 6 0xacc6714295852a17fa23fc323078611fa29fc1fb05d511fe33e8551263d10be9f18acc885b1ee475487b4881f0c8433e43d18d4a2732174c75905d21a721d3c273045e307a1acc6af1a590c268908a2685fb1ae48fb42a3818e35ba147cafd1e9a2c0a145c28b174d0986a9891ab252d08b657e860515e9037e66487ba819b1bf457840838492372a036c6fd167e1d041578fd080cf0334033871f00da037c06480830c2a1b3c1fb8ccb0d3a19243b282e901a9020e066806d00ce1c7c147822c80cf019c0418261012e01b4066835315b909860668b2700ce020c80182a315b908b611680df81060334033946b06b25924801408380da033403380df0e3e02ac041828f04c2185436783f722023bfc324869d279216946cb80d4851f4a142d085a50986055c77d951084c3037c041822d80da430a041c06701560334036871f266a0d6403b86d51ee614ec3b287750ef20b1c16283170fd2372c04140df80da033417e80df074e08b418480cd00da03243c08f3304c2019c14786c68613025c1a9428f8ff233a2130d261051d08b606f8067019a01b41d380c905fa08b41e89351032228dc13089b706122af2130c42d0c2a098456d878712ea23a451b896d165e388c4b78c1315463ee46438535223a12842458e850e12103c39f923d0d4a460a0b0c1610b5510b651b8adb0f0e25d44748e2312de304c5518fb9190e14d488e8ad70d721cfca93883087c721c47e843d180ce033403680df074e032456f83d125bd0e9e06f82fd00da033499a833300ee0f8cab1841f06b20e9c3c086c6874f0334036933507c601dc199853f2ac50d6639484c9172627a21a9d2850b4a124c0d88bc2867b14d41598df50c064e6482b865705ae338c2458e8486274ac46448646845b2c9c06640df86260cf403680cd00ce1fe41a9872901be08b43c087e5250a06dc2498bfe845b01b418980cd06a61e1c4b78c1301be03241ac8aa323f21a9494285a10b4a130c0ab816100f2023c1168a511d290d66189833d15bd037e03682fd06260cf406683530e5203248bd8c9b216616843c58f1f0d2625bc06f8c1318be10ba1a9c313067a019c3fc82fd00da46fc3f3433d80da03240668b9d0b4a4a142d0828f0986055c930816100f22ca430e87bb2a2208b41e082c705961f3c6bc877b0ac6156c18f81f101fa04dc8a38273247d0c4e06682fd06261ca4b248d45003658549a8431380ce0334036933506261fe40398e7522e61f9c3ba8e5d23620b24166841f135a06bc3348933013a09cc04143138dbe56ca17ec067019a1cac036809528d60324151828f0ff21f843f3877528521a9417e878712de304ca3a42fd8546033404a806d28d603241478ade854701b4066946b01921cac04a80671f021fe4147c2671a3e11e4abf909484c3117c680410584f654aa036c06721e217842f285e70f0e4d4403385e112da2cbc4b78c13019a179c03691b7020a098456f828f054651d43528f5f01220cdc079855f0b0a0c4caad428f819a178403691b70bca041422f82a3092e132c13489e50b521a940a3878712de316c4e68af5111a2a9a130c10508be03342f2806d236e17842f382a315be4d4455a878712ea23a451b8979102e25bc62f93b705a617144df89ff15462a3c2e38ceb056e20bc5a08b190a52122c2504105819a17940368067236e17842f38d01051e1e1c24b89e328ce4edc3528f5f26a223ec048406d80ce178456e85e100ce098468080cd020a0bf403687750eee1f64508955d06261614ac8855f13ea03eca4e91b123050c4e07c93ed1a8e4a94110847c80db03342f285e700ce17843fc8f33062601b400b8358862703343958a110fc611fc1798d79246e1a7a17ec5e10bce179414780cc84c30bf408285e1019a0a8c130831285fb019c2f082fd2b710c4e4db8abd158228bc184cf7b153d0bf606685e10bca125c4f185e700ce04143fc82a30f0e52dc26182fd06121f8c3ba856328ce03b407b93b700f21a94830952106b10c263c3896f1826125c4f1856328ce03b407b93b724da01e4352952906110bf6395917b24d242ca151c5e70bca1784147d46b26a10416066810504234e1c3da87b91652061c0c690b10b5104167aa80670bc2179c2f285cf019a1f5408282111a02117c1478d792a2a56442c2878712de25b462d8b2f05462ae44e689a70d4a07ec34d87791a8e3892151c78712ea23a451b8977124225bc62d89bf13fe4d4456d8ad705a614d430189cd134e53d425085ff056e122c1a9428fa93a0f42108c0cd020a1784033828f098608442c2855b0abe27d430a90eb293a06341d34211819a17843ea8105051e130c26582a308be35e430a90eb0dae527432483c103f608448d68a8a8547158c07680f7165201e483087dc851f2ad4a8a856304c3117c108c78712ea23a451b8979102e25b4597896f18be3794aaa8adb15462a3c40a8535105e0ff41e194a2820b1f443ea87d70bce51ac71e892300da35bc3bd93a91c9e1b7434f85a9075a1eea066c105019a019c2d285a121ca0bf456e41858caa128208fc317043a09e2082c0cd0b42169487282fd0422019c08f80ab030a03342d285a1020a56046bc90791d0213ac04b850f0abe1614130828f0eea1ddcb398bc700f20c640ad87650c8a0a8a130c0670422041406685a11af23a0408f91b70156)) (q (ReplayFast.packedGroup 6 0x29840e591ba80db374c39b8ad727761a9c97a912308ca01b424788df10e5160e39b930300ce2b143c389751c4613e44ff8a37137e160c83d45e5a7024d422c1c067158a1e1c4bb892112da2cbc4ba8e2313fe28dc4df840719e2068c37b44f986161ab43a043e387fa2aa2188ca8b275611a4549429588d2358c65e81fb01a23492126cacf15964f8c67d8ac88203019c3a9810100ce51640808add06221cac0d0824d0c2a1b5ca14424d82022bcc02b8add1d1e49f458082950622180c06480670e5606849428e0f012a0264a5984930b0e2f0c0998113026204d4021824d2a322a0c35286df0f663c9c5bd431182020a5402b927d16022b7414580c915f6026455f853506222954b0a43118dfa026430b85a109563a0432386a51a723d32145cafb1602019c1458ace852b040402b8e8f16ae49f414a835f0bce256a14ac067159e2c04a358afb0517182c579963f157d04063c3805705160a540338101291e0f8c4b68b2f0e56068494283fb01320c421f1c06710410e9e459908082031e1c080828b00ae1c9c0338295291e06841fd882112da2cbc04c832909f10a561f18057013249f4080872b052a06841fd9285074d0c46194831087c7015c04c828b24fa040439580c90b060a540d083fb250a179455387870c0625bc62d876907c6124c9538bc28ed32a9c04a80992a321a9466b8a9e8bcb019c55083a786521e2c4b68b2f06230dec0839614852b015c145927d02021cac03380c90b062b1456d8aa315ae1e1c4b78c5b12ea25e440b83fd065225b45978379052a0f8c1178b3514f223a4301831105da2ad429a8d6108d212a46b18655009207ec1d343118e56168418884c321a50f8e9428090852b0ff43018a37137e025404c861d2646546493b86a502da27346a7846b0136579c1f188288203015c04c828b052a04042f28aaa82030a2c14a80570132040455485e586521e1c1fe896d165e13e61bd81071786200424941018f0e0a2c14a897516ca25bc4a08057013203240808dd3090a16845e184ab1d024a9ca3b8cbb1e9904064b68b2f12ea2d944b7894100ae17940648781012a13e408081a105ee0bb437e8dd3090a16845e1857109564a9c08c8a31026604d413b95528203015c04c85e509f225b4597897516ca25bc4a080c90f02025437d8dd3090a16845e1857109564a9c08c8a31026604d4080955289f325bc62d84f88bcb019c55083fd06521e3c4ba896d16ca2cbc6e9837b090a3d1a27cca9f22462a9a14ac28b00ae2a8c0648ad915b6019c562878712ea2d9459f822f1ba625dc62a8e2312de250462d860b260627fc4df858927de0ca476289bd1196150c40188f3052a579c5478221038e0bfc6fa8ab4838f26fc4ff8a3704e209cc1c1804914c2071c37a429595b64c0c56b95d119f613e49dc428b80ce107414582950e4e0684a4742958516107402b8067269d0a2e2f2805724fa1e2c4ba8e2316ca0a2c3c08b57052a0d7c04885e7a47601dc3769312852b10740d086fb0132015ca358b570f0202547e58657090a2f0c2b881190cd204cc09a8d35020229fc9e58e5315010a2e02b828b0bca49f43c58977124225b4597897516ca388c4b78c5f28d60b4c4df8a3713fe2b645478adb0c164c0c19086571cfa2ad429a829521f6122c159916d1f120e322f2c06700ae0a2c93e946b158a2b2c7568a8d159a1e2c37e897516ca195c2428bc3020e1bf43c5897516ca195c4b68b2f1c4625bc62f89fb146626ec190837b1566101c2458071071917865cb821f00f1160e04a80990e56185436b8eff2a424d546cb85a485170ccc1f3828a871b43ecb3041cd878a2d0202bc0570bca179c933405780ce1784a4780571ce2015c0e6838d0c02185430e861b0122019c2e785e100ae51ac2fb878712da25dc4908fb7154625e440b8b2f12ea388c4b78c5b015e1da401f89bf15b62b5c2e183fd065234fc494823d0caa415caf3954b0b06110435e8b388ed3019c2e785e100ae51ac2fb878712da25dc4908fb7154625e440b8b2f12ea2d944b78c5b15b626fc56b83fd065234fc49486570b8608f4af38768871b07341c680670b9e178402b946b0bee1e1c4b6897712423edc5518979102e2cbc4b78c5b0e5626fc2e183fd1a7e3e0c11e86532bce2a3c0e18ad72b5a1a942c1438d80ce173c2f082d300ae51ac2fb878712da25dc4908fb7154625e440b8b2f12ea2d944b78c5f18b62b6c4df89ff07fa0ca469f8f8306f6170c11e838d151e070c56b86030cae1da66e185839742273404d84e32a910e3619483fd0786373c1a5882f035202c483d8f190e0e195a02bc0670ea6019c3b4805726da45820e6c0670bc22b1202bc5e100ce2b14b1281cd0ed202ac39385e50fda58d418a8d9500ad07360338769260a45820c1cacf15962b247b78ad080af019c3ea87dd0bc237941c6805715b2060c5798a93202229920c1c6051b4a2a3a02bc0570bc2019c2c185e70bca4a1c0e68183031201d49a385a919223caa3eecaad15522a9c54f8ddf0c0a358a3eacacf15422b245468fc514ed0d665678acb15922a341ac8ad08ed3019c3a990f10bc2019c2e789bf146e27fc5628ad915b64c0c3c3897512ee388c5b289211ba61bde55a82958b8614d42df8df509160a5237ac5450a8640d484c880311b61bd4247852d056650ca37ac5350b7e) (q (ReplayFast.packedGroup 6 0x156c4948949a2a6314a494c57b125224ce04b81b9191245aa494d1fd0abd245e33387f12041240e62995510aed1e8e2c087a291fb1aec65f48fb8b5a1d4c57643d187a21ed246fc7f520412376244848b16352236220848e855f2e843a092f7055e092caa4488ba1563fda418c5ad15a1184e30988ca810b0f5c042482193162c8a400c1b90bdd11763bc845c8bdf17bc02b85f48fbb015c01a47d58a822b523b4c32719d91d7e37a873381f6157a37ac54d19851a4e23b85628bef145404c82ef19961d8228ac51519961daa2f3c23916fe34d22c1c54115d913563a98f8e898b16b456944bb95a62b84661877f24be52743d5447f86660da493a80fb059a01e21acc6150dae0d6428f873321ca54e21acc6150627439434d4311915205ea145caad12f62a62021ce1d0aee17a42f580cb008635143958a3484531ca4249419594324d520b0c197032a0dea0a4c2850d0505060a08149160e015c2e78b092b76264c71189911b4e227457d860b16021bf4a0c81e11d8a2c0402b8b091496284c4e987f7270e4c345868acf155a2a647d390230de905262e7805716ea050402b85cf029238fc58541498b9e015c3fb9387261a2c341148de50dfa1e248a6860b18ba25d456989db1436294c7118b651796170c76286f48283173c02b85890282274c5098a4b15f62c24580941915e61bf435395bb03c247746108f49131e264c11f830b0a02112445989411c462e4439f84d5096a23dc445883b00ca461c0a483c71d3105062e7805716ea05040b085cf1c7e3f2c02b8ad313b6294c57f8af7286a1e1c27f963f179633ec235846512ea14b4711848f09f2170c46e424d8f0e25b45e695bb15c1058602b87f702c253fc3dc8de92622156c2b18b7901a216a46ed857d204908a657f953515f5077e0e28ca11a09068656995e115ed058602b87f71d9905065858b071dc62bf2036c06d159904d600d937682671e241948d228263296cb2d8a8882031ad435b88288157006c00b80191291019e44288f316d5015e033875300ad01b60a08ad080af02ac0338acf294a015c0998f0f026604c4055806d0202015c8018aad00ce2b3c3c081351786546c08a81b7099629ac0d0816121c62a6209ac0c900ce4b6c2428e711602019c5678af30c0604d437d8657127623ac6b08abe826b56d48014133826201b402b8693015601b43c0810100ae400c60681de826302ac0338acf294a02ac0338acf00da1e04080805704522bec1268b0102620d7c2f3875f1786041c30586fd026612ec262851b262238aca9f81a11a5e059408983fb053e29ac4818a9919e2345c67c41338f020d7c3af857117862c042d58ed108fe059405681a10ef204cc09a9339157e52746e3929f150509363f68582826308a414540ab80ae01b4189869300da015c3c080ab06220c4c09881a10fca1c943fc41318f02015c768835f098a455a055c313164e0c44189806701561bec39285f7049902ae03680570f021da42b88bc30626025c7dd8119026204d4099831100ce068473a83fb01562c9419c877b03da07cc13a836b06b21704a5747698ed20c4a188c31300da015c1888693a3fe3aca188c06d00ae1e0418983110ebe2f0c1af869302262c923afc7810a3e145c76881a086230c4c593831300da015c04b8101062247fc3af431180da015c18886938f02019c2c384548623015c189806d0f022dbc033878712da2cbc126869307f61da45e18571020e04d40988cf106220f9c19983688ed3015c28b85a08d270c4c036805723fe0682126cacb159a1bf41264353845e478c21d433d87fa0cf20b0d4cb1e661a4c0b0816686270c4c03680570f0204041a986c68e630e0c138431380da015c08087810d8e0c4c8e28bfe8627015c03681010f021b1c60687e503421cc42f3874901921bec24283131f962f2a2fbce8728721e1c4ba8e230e7e170493545e780da1e04080805716ae4e0478d41df8bce0682036c06703be17dc033806d291d1bde384954c83870ca47c9406d80ae01b478781c2867b2a348818a5e8387077c551806d00ae0cf430a878b12de317c06481c3212a2a3c0fd8cea867b2b5c03681df02024d440338e7115b61e1c4ba8e2312da2cbc5b288e915460ca40c88ac513fe28dc4df8929156a3584234848b0caa4b44aa3833c84532c9c87041df80da2c9c114841f00ce077c0809468845301b459381df00ae2d5c0368c1d00ce0404114466b8eee1dd48da8ea480df1fa403787e483bf01b40808057164e4d4420f866b03be1fa49a88c1b02c60fd45bb808f0d2a3212335c77724aa4cd43e98ef680db019c036948e8bcf266c39845e582f239aa23fc77b08fe16aa2c1d65f0cd501b60368adc88ff05946f541c784420e0c1b3406d95b201b403389bf146e27fc5628adb26da182c547878b064225bc4b6897918b6317c59788171cfa4c14551875b07fa24a45fa8ad7035208f468d8d2880db2b6439b806700ae01b406489bf13fe2b14551930308fe0ca41fe87870c162a3c59a8eb5229a25bc4ba89770a86316c7118b6518aa3b146e98b3f129e42641178ad711b608840e382ff1bea1d0c296848e80db1cdc033810100ae26fc51b89ff158a4c0c3c3860b12de25d44bb8e1318b6388c5b28c5514f2374c59f823f09f2179427b8583151e0ccc1f3806d044234941b380d10706) (ReplayFast.packedGroup 6 0x6c3c38979102e0a744b38d6f00823514859816707820874923838301f2062c09d421d83ca35720b3cc852166059c60f90030032005c00d8023006a42843c38979102e25b4597896f18b60a744b38d6f0c42079402b824911f222f43dd86a5079602ac77a8e7b0de64bd498b84d303f624046ba92470396026c7c1843725ee0f1caa44167983e400c00c801700363214011803521421e1c4bb8921053a259c6b7821d1aea491c0e593510f02059cb1d8cb58b9e3262642c0352142006c00c8017053a1fb499690b30642307c80187b90782079402b8a3d117a00dc98292d9120202ac302878b12de25e462f88b31196405440b834b06920e6c2a48d5d04063f6a0f2c1e5193623fe01a8c4d2141079601a90a126a21e0460f90030032006c00b80471a8a07943c5897712420a744b38cc10d8e491cb1d85cf03963264335d30502690a766428035983e400c3c3896d179a310465d866b12da2f3437d8c1f0f7e006c00c8017008202742e785d30f824d4447f8cb5006a10a43638d070eea1c1405581350da21a6c34e84c327520a7406a82bd04e519ae4b68bcd0df6307c80187bf0036006400b8c9b1b3e173c2e987c126a223fc21486c71a0e473405583c90cd6240265dc409183e2f448014cb58eee006c00c80170f8e4d442e78166995b08e43e28dad194326443b7929898e739dc64d4c1fa6a2006400d801718e6307a642d0a100ae33ba639c77f290931964c892dc989b015c6394c2191960c848594c1f983e1d4c47f4c1f8036006400b8c1d8b5a259a60dc07713f9280620483210109251e039829324ed22863ba86db2011147668296632cd210f226dca010f51029e05384558ea6222a053c0a715be1dfc22a838514ca512a22ac45515be1dfc53681cb1616102452789d71536228490c832107261fd439b86611d6e0e2c124851d11523fec678823d047e041c62985cf174e2bf487a89471882182c84683d307aa265c4a0881708760c3c44788911102136c5a04ba7929255f228ec77f14da102446189911aba4b7480d83c115d62bf460d851c88ab11543bf8ade88ab11541c491ed140332b43d5445595ea180c54d8b0b14da2b7c0e588a1174e08f460f8c1d128e0f042ad8a0108a211542494c1f86422c2c2048a4f142e275c57592dd211a232c5cd8fd907a60f542d78828983b2a6c1908409183614741e0843711862274863834a983710942f18c1c8a3b280422a8c9b053234bc2ad81191291115628e8454974f2b7c57a8b0b1ff622ac5b28c6d1606199c0614a018ae215dc2f185df015a3514666879e814f2b7c2bd877f14da2c2c2048a850472280454d838b014e39bc3d588ab0cc221ec5608af500964e6a500cadf0af61dfc50093b30c2a2f0a500c77f15ea5a0c50083331e5a2e9a500ca85047228043a885cf115645ac5b2931c974f15ec3bf8923174e2592450ca9b0642228260cd24f06522aba606c54d0ea63a32605c77f1b792ffe3bc927328361cbc1de879f0d1e4d825fac77701f6495a5eec4b10e2219fa5edca3b00ae294a5e1ce1b0be242d47ac4a558af61dfc92f855f129229548fe85e30ae12eb68bc919c974f03cc2af41cd878e07325cacb0b0ba62baa5c7cf6b161525a656f85b115aa48ec5ab8968970721640954b7f94be2b4c5509329158d2cde02b87ef166e222a5bdc91916ef2f3496e4b7595c2015c3ea4b71877a0edc0d992248fab1f545624b6b8812465259ccf5116152cce5718aeb0d5e2b92593d2091f052c9604c831894cb199c5ee4a559292322404b91fc935b0c844d64a51961655843e14a19a31e33cc1dc49f598821024a368990929f379450c85cf18a6041c6c380d113d2253c60589f4943315ec5dd8a1891432c2c5368a9b155e27a488240c38af6157c2bd88a10b9e45ac62980c30ab603f4228943a9143037c52a8899179a22846208b0a9143295444e89851142248444c8bcd01be294462089db1436294c57b8ac314de2a741eb81cb1aba17142ff8407080a14a4a7d4a5581be03445288a3514aa01546c583d714da072c1908409069a10ec0fd82ff04e608bc6d74a5593de26bc5138a9315162a6c52c81cb0812310421b8991132a0f641ed8e6310a6248409681270bfe137c24f81090f5e338c7c5862894a30344461889d146a367445f4a35953a46445854a199bca27a46208991113a27d4a7b94ea93eb379472449e9917e2f3446188a9188240b494049e393c629bc54e8ab10396279667a8c4d1029278ea738cb7132222a44a749ad8786419c67a40df81be269e09e8928929f379494040df929e245c332892926e21fac2bd877f134e497c6c3845f129203dc076810700f213cc2398f5901be26b45828af715862bfc29a84ff0d4e40ac4e640df9246037a4d6cfcb13c626b44fa49e3a9ce22ac4548b65132256ec2e78bad22d526b6a7389e913ca14d44ab895311ce2f34add85cf213a45aa4d3c7eb0af61dfc4d685770ae2041c08981150b9e269c4f194e72b7626444c988a91c4627a44f289f5a52233c454b49e593ca34ca4f4ce2d1515279671683aa93c72c1457b89e31585269e0398b290c8201cc5948f6d0be614649ae89a693c714d457f84ff0d4e1cfc4ab8e632b4a3cfa4d6c077225e497a4d3c9132a123d62494d25f125225224adce63139925262bd877f1291253e2bd877f1d86))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c7224d518dfa2bea6a5c0210c32583a6a4c991285535160dd85ee8bef19946b943198bee0b1418c4d3996ce501a697c3190ec934b619a8337011d31964548c6481df03bc0474d298fd63e943f1937d1a4714842f74d17a7aa47ea677c1cb0b1a17fa676ca5f0ea62b1c21781cb19da2b4c3f58a5f03962b344dd8a3313f633bc2ff85b30b5e17542e887b50f72382c35283c11c6d33be566891f1c4635f439f4ced8ba62e0266fc7750eee59b2667c6150d9e3f9a665c6152d0a582a410c821207932fe71d879f03ea32ee19d808e8ed318f42b140e9825604b405880e88e671c8439180168c4f1e2c4b78c5f17c2038435e8627197a4adc3b887328c4f038465186270ed20d440c091ca996b1c1cab8873e88c71ffc2318b40992f0c846e28c9716a1326e19983bc990b0e2402a827299071a7428d86a098e71a7435184ed099931367188c40897712ec7b545058dfa1414a384023861a39a4352802291f7153447d42afac5e1af41574c278fd6174c5694c25877a0edc0d984289843217c43088031fc6202a60ec41f083a005a5ffc72b04c103c6078808e979f0c846da496ba50a2d5c0474967950e34fc558496588ee192a48cc29b24c5149630a8524882b1c6c20a87c4920b183480941ab8356063a480c6490c8e088c23c8078844f0b3411348ff95ee174c57148f9a49a271a45ec1bb1d21024e37f8b0081232b8c57292f515cd023e04780930122005a443c4e90d35055e0ab85a88f2b16dc56947338302541a363c0e104120c847a0466b963252ac5a0463b80ae2b522b2cae7089b16c458143cb86522a8a0bec2030012328c1a4817d1f790a763ff90990882155a13bc05704ee1a7434d910b00ee434213bc0570db21b6c868910b0d4509862f585e9002d07b601d803d25fd079639c843c82cf113453d411799062b3201bd4090fc614843f2403587ce0ccc67b8035003a007c0b3803701e60da484787a100ee02ae23e8560806f059c0558cf701fe00d43f5803706660f9c0f28dd90f3e07b43bd8fad0852025c23892b1022d07b63bf8fac83cb00d400e833307ce423c03b82608317309c48c40ff806a007c00e8cf70fd61d4c5ab92a119fe405c82340ab806a007419983e7184a03146a5908e806b33dc3f887eb006e0ccc1f389d10d4a02ac0b3803506ce0da407f8dd91cf60ef43cf8c370d1e1d4c2148471036e062c3c9877a831707ec0c58ad515c22b5c89f92dc83171dfc2ba403599ee059c055875313a21fc43f5833307ce0e143ca80351cf201d40398bff0ef500d619983e7059a206c113927f077a2dc401a802103da06cc03a8e7b08521a8c04c84cc82cf059c4e886d707ce0ccc6a480ab0d4a33dc3f887eb006e37641de8c3704f60fec0c58b0515fe2a1c27f889b187a3ff20c5d4e70f8a263c4c989411c46226c5e78ec682cf0f9c19989d119ee0da469287950c761dea055c9d119ee0f9c0558c170dd603ec23f8d250f4219142b240ab815627440b3818b19ee27443f881e50de60966279855a83cb1ccc594418b99ee1fc44b5803706660f9c3d0879d06ce11fc02a81e910361b7414f82f104ed059e67b80ab13a21fac19983e724fe0ef40d9816706d211fc92484ed09e6168492f8f350851059e19983bd0f4204d62ad855f09e61cba055c9d119ee0ccc1f380770dda11fc3d087950ab64a3c3bd403787ce1ee419983e7070e0da407a925d0ea603ac01a836703d20afc3f580ab012a0a7c59480370c3601e404b87f1098236e2055c33302d21e7c2148c36806f024c048808f183d00d619983e7263249fa011c25920a2412200dcab90d4e2aea00cced31591005e60f9003006a221c01190a10f1e25b45978bcd12ea2d9400c801b002e23e445e803704721024118837f23f61dbc1968c41013a1f1432d81a30e362c643ff84892c75027663e87190a0e1972023c7710eda34d43e08b348047351402b8a3d183e400c01a88870036006400b8023120a1e344b7809d26a215044b38781008e1b1c2e78cc1248e58ec2a3854918b623e401b92e30b5e16cc09a8e771bde26d44b2409d8036006400b805718e6006c00c8017004624143018c21183e400c01a88870f1a25d4711809d0d4a0f2c0558ffd26da04d204ecc1f20061e344b68b2f006a221c00b801b003234fc4e889008047015c51e801b0032005c0118c1c80831b5c30a906c8047008c6268c9a804700d44438c1f2006006c00c80170f1e25d44b68b65165e34fc48080231fda02aca38866a8047006c00b8019006a221c60f90030f1e25d45b28d6f0fda008ca38935101561e046544035983e400c020878b12f2205c4bb89210032006c00b829d12ce079401a90a1008e35149a887810d8e3304b1d85cf248e072c881935b193224043358964808300d485080410f024d42020c0190036005c0b38d832166088414e8967183e400c47f89651ade35d4b1d92470f1e25dc02089210cc6008c9a886c7039632d2020c979102e059c6c190b30442006400d801703ca010404e827504e60e0c17f90d5248d059e01a90a100ae28f40b385b11935059e3108019190a059c19f818b0f76337410e80190036005c14e8967006a428460f80471a8a02749a887811982502a10ec2c90635062e00d8019002e059c19f8c850c42010404e92ad23e209cc60f866882cf307c8018019002e) (ReplayFast.packedGroup 6 0x72c29a8df50bfe43ec95d85c30a0e068c70541e784b61fc433280df0efe185484a81e71f0e4b6a12dc81d0fe2199406f82f12b06096a178c61926e5096e3df825b0cca04f402a8c0d0fe2037c3a98247011e0bac04c809505e207ec24985f3294e4e5c2c18bf684b730343f880df01521d4c3bf8665027a096c5878619048e560c0478099012a0bc424985f30af2529c083939713c520763f880df0ea619943bf8f8f0fd61e9c12d8b0f0c32091cac189c08fe3199409e8c0d17022fdc6f280df01521d4c02a92db166e1fc40fd8b0f04e6180417f881d02622a5c6a18a8b1bea388c434481d903a325c52d83fd0786416421a481d839603842d689ad15491fc66f2881d11323e441fe87f10c1604c46c9481d922e20722c1c0a90ea6539c65b8991113a160a606c665027a1d725fbc665027a037c054833d03f642545e7c11719da2b2a5c0c0df01521d4c332813d006a2f3c30a930d0fd62e045668a8d137628cc4fd8a5f15962b1c569832108124b745cd8c271b5e263c1e083d307aa27d411f89410f76042c24e86a51e992e0606f80a90ea600d459b87eb1f4616b457389c3140628ec57686fd170217642eb85bf0b86382c6068df517ee254a5c0caed15ce1bf453180e1039628ec4e182492b762e044c889930b7e170c29a88531c4604b402884f9206d2f3e06f877f0cca3e1c9b9808e966f16b4572496191362b2a48bcde51b6a3e8a40eca5919d6296a3f8cc5f1182440c3a5c5ad14c50cf65468aa107860cf46318e728b0716b45318bcf15211276258930a863b001c53940a9922e0c7424e80a90cce58a43f88ac9156629dc562874b18162b4c5468b7f2cb10c7661896111bca160c24e831d0152199c3018961156629dc52f914327aa20724b0c0a91252199c53c8929156a24a454785830c06379418e820912c23e6452d49618472207602589608b071274b148ac912522b5a24ec81d093a153459b449d893a1fc440e85ad0b061b1e6058ad48b07127401a80a90cce1534b1487f10d8d0c7624e80a90cce58a43f88771122e1f543a58583194e343c6bf8239063a302c0988b7f23f50c7663285410152127448b87d50e96199cb1487f1063a00d43634c658152127448b87d50e96199c56385830ee2319468b4d918ba62b1a6bfcab70a822aca687cae30a822b22653ca7b0a8229da64bca5f0a82298a610c81115b1245eb0880a90cce58a43f88c21122e1fc4605881c98431fc405496290cce5844494891795ae2ad453c8aa31a7e2dfc9968a8e903b127405486672c5220743a58917152629f45718af7047210246329244922f245c61080a90cce20743a58c972c22259a64bc3210e9610245a880a90cce001cb088a72984302a43338a711a7e58445444917903a1d2c24e88a91322245c54e92dd1521245e3f896290152199c40e874b122e22a44c8874b093a02a43338b7f14f64b745434b7f91562d9443d88a718b6180c11c885704124e6c24d8bbe922f2ae45458a7515860c841048239081247ec64b88a70d4a317c6bf87b6903b58a456b96110152199c5518a8f0eae29e224ec7f1093a1d4a373cb6b15462984547951718811b1e5768ae3156e29ec5318aa52bb22b1a18ecae3156e29ec5488a630d8e2b1a098ca910a822a32054c81d0fe21b9c3d287a70262343c996925b0da21a94b14831d071615fc5ba8917153a2bdc57f8ab101522a1a48bcde52c521fc401b8d9d1b3e1bec7e594df10d10c7640e87f10dce1e940988d0f0f720f04996925b0da21a94b1487bf122e2dfc2bf8c212982364418e8a8d159602a4550431d88d20c7449888a3102e0d846ae963914b53086a2d8ab296ff1fc499681311a1e1b44b14881d0f7e496c35295751bca30846538b7f1b262a2c54f8fa914e9329e02287d498433694302800515512dfe8948ac4922f1efc3f8925b16d5207609887f1265a3ddc373c1311a1e1fc43dc8e7f265a496c36886a52c521df43bf8b6b0dce12742b191a908be414c65346e79bca3f2c3be8b6b0efe1d4c3ea886b0ee626444578ca712cd04c668786d10fe2496c098877d265a3794b1486e90f7239fc3738fcb0efe1d4c3ea886b13222dac6538f8d15891b9e2af85630f36160402a923700422072098c7f11a1e1ee473f932d24b61b9cb148dbd122e1fc43dc925b1b722dacb04932d1bca0f0402281310b162a445319069158d04c63f8925b265a343c62c87b92c1236e45b58917008a160c6f283c102da1e146e1837b1026371c05e803b0b0637944c8898f113a22cc0988e9916fe16b42df819b0a862a4451d8c2102a5371e3e385829b872dac45493f4819f033c04749179a1e1fc43dc925b1b721b44b04932d04920f043529629122e3f2c6f2877311463cdc6f287530ee6216445184a316fe44a45458a5d145e472248bcd0f0fe2496c6dc86d1265a3794b14849d122e3e147e58aa310d6264457088f515b136e63f8932d24b6343c3dc8e7f0dce58a46dc8dbd8ac648dc9478e889b731d2c02b8fac826304c45504da5a1462a4a6cfc7e303761f826cec0170bde1c9c5c34d9795620c8c54e4d9583761f8a6c8ca7114e6295c86d8a768b07160c5694ca78efa1dfc7c287cd0e1e4b7457248f58826522218cc51506321922281c30d194d135e2818285111223d404385dd09ad10ce21989569b0729fc3578a7c9afb)) (q (ReplayFast.packedGroup 6 0x23a36dcb07161257ac556415b82b6023a127c4cb08ee52da0efc1df049e1d4a0efc1df049e4f1412781df00ae1b5c36d85cf23621a9438589e11b52467a4f0c15d078227840dd92e7002e30b465f470ba36205741fd870b13c30f0478083ba8e174c940ef424f8db646c40ae870a83bf093c36b86cf0db646c40ae8b03160e077c568870b8b524704265869111be0efc9d38ca90376157c2b485ee83bf293c50b805716162a6c4eb85cf13c21e2c4b6897712f22f344908817251210241e98dc10e1640e40ef8b1893c3173c5278a1700ae2c2c4eb878b12f2205c4b68bcd12de317c204832125121c2c21b81a9038a41ea36dd3f92361093e8d8815d0db6278434885ab2362057436c927306661e7c238824f002d278630a90452b81093e30a8057049e1b649e1956491bf0ce465d46358ba656ea27ac76d089b153c31441f38dd611e427a411391be291c50789cf0b02109c54b8c3102262b9c02b93f1160a4a440f9813f293a2bc42fa86031b6e2ca4731817b1605044e08981f398622b6c4a4905b025e361a089c58103e62c143be811323da1fac226411383e62c143be85891862109c54b85810cda11e423b863f0c6a278457c8adb02263d64623804303ea08a434e49e18b622c0c3f5860b150208e41908abd148e283c4e789e1261a1edc45388ab11522aac1e088b316ca230c1fe882f1412366c1cc94070e261224284814f05062c6a0f9cc31084e2b6c3df8949020e174c0f949e1950208e4190872d248a47ec94889e10fd64c3463c4c318b02156a613cd79184d1e8e09f8a11246d044e08989490f45309e50892370d352fde190860320392f9e11c939a979f015c2d88ae686230c449224b5786422d5a5bdc5810022157c07b93dc96af08240bd83d71de527768638a0091bf2b343a9904c91af037c46f46f391ae16cc03246ef8efe15ec532435b9ad20d6c48345f580ae00443778753060615ec32088de86df1fd4761435b8b9e12148b542c98af6136a13ac409153904562bf811513b9098e5338acb20be2a520f9cb0513ea2a5a008c0110ea507c67eb8a8681fb01d473d9530802302a402b854d002203f42ad85630b02545425581f10f761a940f98c1701f634542e78cc329ce56ec4c78995128224847e38db283e702a407e855b0b020154008846f0f3a07c43dd85632a2a13b437982cd0f420b2413c86a50956497c02b8b6b273e4fdc8278f4915b107c607e855b0b02015400885632a2a11bc3c987a10f3a497c05480570f6603fc32781f119fe54c41ad84bf0ef6023c0f9827527ee54cc9cf41f1aa2a40945e78cc92382324207fc18d05960d941f840fd802211bc05480572b024e2c2af8d87028e16043ce87a10f26015407e847903e246ac0c38a8f07e20b2c163827901fd07c602b938b08ee01540a395810f76203460b86450ef6056c1b78d6f151e07c413a80ffa7ee2a8ca738ec881fb004423795810abe1e4c9c580a91af2421c74185a0802303fc02b8011152a2bfc07e85810ab6157c06880f716ae2bbc131877f01be29fc104840906422f9c846426380222b6207ec01101fe51342bd8ad8802303fc054801101fa0044054826315e203fc54b85f501be2a042c0855b08be47aa2fac01101522b6a131c2630b020cee2ad855f01ee2d5a131c0ff015203f6a26857b15b5004600880ff0152015c5bd857b0b021e4c13185631a2a409479a91c10bea417419d80fd24862f3c03983bb06be0a7a19dc01d06752f3e07e92432b7d098e5bd858104c602a422f938b02ba2d5c6bc85a10b9e44ac6704b7b84c602a402b855b08be4e2c0ae8b5716f6037c6bc85a10b9e44ac56b4b7ba73e1a9c20489cd18fe507a131c0ff00ae2a745bd855b271605745ab8af71702098c5434b8181be2b825bdc0570de92d5e23c8c1726250cee02b816506762d5c8e08f350bea2c3e82e8fc280231d4c00887b90b024c4480391bc93c7107c00b49c1877a1e7c14f491f94e23bb454a491b9522377453d491785ee0912488c7052d0d24365388a9d213e1024656489f96f617fa42acc6714dd20766c08fdf2c9d1fc63018f9e8e9717a43928e0e8c971fac44545838e521cac00b435995ce174c94d42f18b5a2b32151c1e70efe02a430a86d704b60a8c3a982f11fda1fac3ce804186b21b5c30a90e50082454434d43598ae215dc0dc8f3b0be6146434d42f184b61dfc0548e2f0fd61e741ac8ca90ae215dc19b925285471b5c3bf80a91fda32a43f5925f0c2a11dc4a480cb23ae07d408c86a10d3a0254866425b83ce1dfc84a825b05e215ec65481eb0546157a178c6150dae191c84a92db293e00d481d425b8c2a0bc20f3c66503ce185c12d82f18dae4254323847508a6332a12dc0df0152199409e8bcf0152037c3bf8665027a1d4c0f3861700aa20fc21f8b3704b61dc464b8541026235fc57389c3140628ec29a81cb0b7e170c1788855113e247c67c8db50bfe041c0fd85cf1f62192a178c6fd0a82182c7118b65128a4aec27c8b3f0916338c477903503ba342212dc665027a037c054875303ce185c02a883f166e096c7d1874b039616b40708ae7156e155c37e853508be191c352873f12ae214c6d3812d0936374a12dcbe11236244442c890d1c46199409e80df01521d4c0f3861700aa20fc59b85ad15ce270c5018a3b14c62adc54886fd19f2) (ReplayFast.packedGroup 6 0x406c3e288c31416290c38d8f6916e5215e4c880c38ea6015cae38f2501861eb402b8b390812369c45495c70ea615ec3bf8fcb1b0608e442b8be506fd030e33386ef0c6e030a6e8c165019d371e187843a9b871b0c35a8aee8d5f178c2ef80168c270cac309445b84a62bbc362845a84a71adc35782529b732aec3578ab89adf02dc8484d1998fa1c649144cf983b20832676c71917812e9e204817a972b17747f449c588be12a243cc407038210ea3fecf33011d15762c092e8868f012c18681cb10b221fc40b812d10f2271497083470f5e22ea282c5d92ca5050e6dc8b95174e2aac0a18a7304722a7c2138a5b0096072c6c68aa310fa1ff46c34143972a29cc5d38aab1512050c6ee8ab08287015c5528d6f154633e42c08143153e1df45d38b950a0a15746748913092638742bb8ced0bd6565c39595188a0b29cc5558505155133e60a1877d154615ec90c4ba7828619845d387ef1b8d2e9e5ca8a7319f22a245b58ab10472050c54f842714b62a8c02581cb1b8649ec5d381071a320dfa67cc0a9155e2e545398239156226cc51589f316d60c425cac1430cca2a8c06f857b155e2e545558e6d129e2ac25cacdd1070a2a2455180df155e14bc1c48a5b19f22ac45b58705172937460a18665154636962bd8eb69307185c04741439b4a050c02b8db91546037c4c14b89971245aa6d2c14300ae2a946e880a91b4937460a18057154a36e43368d6f1b8f40845514d6f8fd636920a1caa3028602a45578ab11b72253c6b78a72929f15ec3bf80a90c6e253a6b7cd6f154a2ac42e982391b7215ec3bf8ab1154e371c0838577090a31bc5b289931881371e11c8ab116d6371a6b7cdb9154e050c5588d6f14e608e42bd877f16d6370c637848522d615dc2e781071b8f578c6204dc3927a2d9445789931b830dfc8168c409adf15ec3bf80a9155e2ac46b7894f94ca253a0a1cab11556505c3828aaf1b72050c06f8aa29b731d4c7c84db58b021eaa6d2c5b1155d35be02b87531ad616045bd8a89155e2ac44d98a2b13e62eec5004b7b8b024fc40088b7b0ab6157cac88b2901fe04fc84a8d789ad7109c3a94d4b8ede194c1be498393062aba154c203055234da695c32124b1345e2858d169a5314d4699874509fa345e16d8e849a2334b41b64cff8d7a081c83b4cf980ae260a676c5e90bd645ea670cfcb1629337e06880ce999752acac94cc38d7a0f4c105917685531db43b882a8997f422431586290406118a2f2c30d1a0a05e42f28e8511fa39a265dc7eb106532d629a8b02855f5254b06406380c60aba373c7bf0dcd010e02b8042995b1efc6b54ca78c0632d264bc0a91a51324e30191269923015c7a74c7f80ae513a5eec6052c7d0bbe3058bdc85d30bbc174416982be3ffa079cdf311bd023e079808e82b30564047415f82be023a076c0ed011d03ae075808e82cb059404740c7818e023a065c0cb011d0316062808e815f02bc047401f803e05a20b5c01f02d5007600e81688233007408c406d9542045c0364c79950a30045604c578f0215da13bd56118ca1f12114c6d704522b4436b80451fe908a636b86cf18ce2c1c63c8b03008a1a94114857d14aa1fe456085350f1e25d44b689771c462f344908d3314a217fc37d85cf1c1d08a663c80450db21b5c36786a50c2a156c23b8c570f02311c0218337092608a413b4c5795822c0cab08a511317262c699427784ee17a462b4277808a1b6430a90d104ee07d43514c798dae2b7a5cacb9b0f8929465ca8a5098cf1b5c022813d11150cde46f8ca8827b157433280450db21b3c30a83370efe04f42bd855b08ee252446b8c4723ce010a4c3c11314d1040e0818a7a8abb1b5c2ae824f0d9e1a94633929104ea319463c8b1f130e388c0f84c798dae157435286cf049e1024633ce6f1d2e319c4e78a0f148e2a5c54082390621319e74b890d19262c7a632c4091615157602286d70aba222a618c77d04c2597460f4a55839629b22aec77d008a1b6430a8337188e15ec2ad894908ee032c8eb804303ea434411486a2866f1b5c022931482374a3408d424f849e0cd419b808f2362157407d869293c32b7cabb8aa2849f1854688824e8ebf3b9c568470ba812315a31fce1b1e5a023a127c24f066632a436c824f0dae49cc02291b117ea222a127c55d049e46c436b86cf0ebe1a945b587f50bee18fca158adb1322264c38288a91c4634cc712463f8af6408431f855a8abb1b5c022888a849f337c3bf86d70d9e56345b5942b132222a491e4045a362015c0ef855d0e160114a6b80fb049e19142af87770f360daa385c6a50d9e077c4f08c310fba29542ae80570dae1b3c0ef91b10d4a1e1c4b78c130f620f045fa8d4b0e16173c9428c6382b61692618c05716022c2455687051646264c7118d33157d29564f080570aba1b5c36781df0c2a093c70d85f1011e4a142e795c30e1725b45e68ea7233d093e30a824f1c361c2a4f0c0570dae1b3c0ef8b0b160e53dc36dcb0b2ac22f422aec0570dae1b3c0ef86db13c21a942ae49e19c322c2a36dc0570d9e077c36d8b0516022aac54b8045000a199446b8ada8db71b5c8d886db13c24fc42c08d2a8db71b6c36b89e18ea6516236dc0570dae077c35286db14aa015c5708adf13c22a8a616c413295127863828b23131e264c6098e2319b634cc545470b8be2))) (q (q (ReplayFast.packedGroup 6 0x408c6758c5b07862c1452989db1436330c10185bf2072338c59e8f8b0f1625e440b897516ca4d246188657091a41ea136c7f704d9110e3bc831f16c509b61c98b09160a294c4ed8a1b261a2bdc92a87b50f722bfc35283c126220f9c30284d309e62a746a78789246a082c101896f12ee317c4a0892104da2b4c8a38327088616cc0e48aed173a173c64c8ac28887181441688291112200c2218a310d061c0c142426d8b8615548ad8a3882af06340ab84cb019d065630a95c500ae23ec0ca87f50abe03fc3dd41958c2a5714b05819511f62f643bf84c300ae11bc136855f11ca1cbc2d2426d8286087c1118041000a09b25ecc77b03d6031c2af48fb8af61854ae2960b032a16040a184c300ae23945e78ae1000a0274111821b11f52f3e10a821f11f7318c03c48e58c2a5714b0584c900ae3cd406a8bee851b1c8c34e828d274108de11b871b08163142320c5d315cd12ee46f877a89371924323847708f22e3c9c593f102ca086403c404180822b8212dc477066d06662af855b01ee2ca489e4041833223ec5698427153a15fc543849b161602a458282f7061a19cc25d8af7234e096c3208040897708e41048bf72115126e0cc88fb15a6109c54e8a870afe2b0c25d8af70412180c24d44bb833223ec56984bb24be361c42cc12f1291010630a86d701521dfc020419992522a1c0cc80a9233d06665378ad31586012c52989db14362c1417b8535233e0a8c57b81a125c6412447288ed11ce316c42c887f102e255c67f81991b1a4cc481e82e32b5d21de64c8b04815715ec3bf916b0aee06e4055449b87ae2fdc5ec8877126a2f9c24d8de0970303b42af4b378d3a1a8428d84cc965b10245fc89f885ef0bdc5698b2d166e2e04543811715862bfc5828b0b0d5234cc4ab8da727cd2e0633288d715c12cde17b8b2d161616c42fa8aec965b2b4c5968b81150d2cb657f81170c162c1494f8ac285ef3e342e0805700222c2a131c04b039614d462a88eb025a453c82442558fd61e9208bc255022e1bec27f877d179e2fd43f58cbb0f4e0fec37e8b37165a4084292814305ee0e141314b2d965a095259bc25509fe2f3c3be811717ea1fac3d280570b022cda5e7cdb904a92dce4fc8f5284ab045ca738b050df62be412a8bcf1605095602b8ae70efa1fac7328d9f0f4e095401a8385028600dc54085ef20422b342a08b7284ab2b6c65d83fb0fd6044c2929021280904ae8838d58822f539c08b8b2d15b5045e61186fb16b632ec1fd8e650efa1fac292826102860b4c08b81e71bb60bdc50789cf148e261c57c8a810096072c3058d3f0652282411c88a7115622b424288b310f6315412a812b025a07ec083810b0212034446e828303fa0e6454b8577078255e217bcdc30dfa0bdc60583c31529045e5ad8c230df61fac2928143022e044c64e8c0b1a860f0c17b4dc38dfa29fcb008a6685ef1bf4a78411798461bec5ad8cbb1cca098417682f70fd614942e7801100aa19b406f8dc3070a09bc0fd81171bb603347e58ba3125e248482686fd1b65376e6d28abc9b871fac2164b378dfa2cdc08b40cd819a2bba6dcc4ff00ae1bf47a94da58dfa2aea611d4e717ea308c5e78b0498472fd4a7386fd15fe015c7a94bf596061bf457e4b5b89fe2c124f8c693255e0fec645896a930715ec4a3c753215521e6232862c81df03bc067487590ea1e7c2d285a90a32005a43ac16316b5090604c824113e119ae1ee911122e90dae335836a8eab039c0048fcc8d27559495784c30da616a413481648cd71a4c69643ef8cd6305c07d83ef0ac6191423b8d108cd71d543358c230ed318644c147558ac619ae23c95308a0711dc32643078666274460b86eb01f62fd4a0d87690ef502763aa8a99060e2a4404e83479c722a7204ec3071522027454d8a710eaa2a6428186fb0f1a25d44b689791c462cbc69f8a89151e14943f683468a4b1e0470787e3083a0982281c2390a0614949cc8a928a4b08e49868fed15122a5469c8d3e8a0729643f6878b152e25d44bc934d1c460ff41a34307813a2a6c3aa8a9914e2015c54e8db91c6a015c54e8db90df609d411c878b166a25d44b6876f1bca2d945e68b2f1882196c1bf85cf090a041c5478579266a1dd44a3409d94e21d5454c823914b2289c4d789ef0f1625bc4ba896d12f22d945e68b2f102e34fc54485b11522015c54e82751b72243404e92bd1c6a52f4183837f0df6310408585cf0cd61494549434794b22a5c51389af1516140c27385b3068d1d563aa87531d251eae2d88a9a8eab29c41c5887504722a3c3bf857b0ab625243d587a9020e19b43aa87ef027e2a7413a8a912bc64b7243ac23914b2289c4d789ef1516012c547857b0ab636944a48661020e2a5c1868d8d10ea21ec597928b118a0dfc1be8879080a0cb419588dc9b731efc5e8c27517a124363df890c815747f4a6e80aa9b0756f422d898e99db06341dd4cb985860eea618c709243d00ce0198a7897cb2a14301930e81c3298c0708ac696e7182c8cd49e38e4a278c7d2445b98b6569431440c39b722dcc3d68b390186301c3c3896d179a3bbc3d68b73167225b45e692bd1f9625d45b28ced1b86171c22d4b738f5a2dca172c65b05ca195a5b9c05716e5030e3d680c316e716c459948578fde1ef43a58c3081871eb402b8b3910ae32e46e184090186) (ReplayFast.packedGroup 6 0x8ce22f90bc83c7425436b86472c1613aca98419da0de08cc6378509091d047e493897f0c561ec40fd83c127a5010657084d5023e0bdc582819d0082235c06f866516162bdc56186b90c06078c2ad87a31b6e1bec85241e38082135406f8b8e823f02a48cf8041033a02a45858667023e2bfc0f1838909b61dd46358a9d07ae0c847b5855b0abe117cac080d11a76287457b86a50935078e0f1819d023e51340548b8e823f02a408f8b8e83c701043778ae0823f01040ce855f01a2078c55895910986132c1488a6f039626b454e80fb00f20e1408f42918152109c9f880ed07e63bec03c83170521078e0ce855f008202a40f18a6f07124fc426d8efb0eea1ddc1348251166203b460f829b09fb058c82e83be83c706742af91a90082067409080d101522c2c5328923153a40944b583d70b5228d42658c5f097623046638e4e833b1bd426a40bf867e041400384fd049213fc01581e31166304c1e783230b62336c15b84e71016076c43088cb033a02fc00481d7270913f662f90e8833b13fc4598b61281e075c2c980bf89fe304c66d82b7079e139c0f1802b105a22244148871101621844598323041e344c12f80bf02a602040ce84fc8acf1854ae2455583f639ca27fc3cf011513f68a08b60894b180c56b44479426274c58d431d8c2a5342082c31d00ae059c0f18c5f18260f3c3d6832319b6139c4458f7f0b62270c2e3810502021adc422887119c62ea41a58963069f15348a380b708be039c55b878b12ea23a4432800d094a083a082c0570b62171c18e8f170f5a222c572834f0c2a270c60983cf19b6139c35281e31166317c1918ba906962fec15b80b708f211dc6718b37189204121a7c31d00ae304c1e78f170b622b9430a85c71386059c7bf87ad1116153466d84e703c622cc62f832311962ea41a58bfb0cd6076c22f882d1052492c55b8889108a1e2429a8bbd0ea90c7602b816703c622cc62f8c13079e0c8c2d88ae9138628142e38cdb22d2344c27385c1168220b44148891111221141a587550f1231149b141db856e4d5c0ed416782ce0c741a7805713062b821a7c31d0f5a222c2bd9314863b317c1e787ad06460d2c068855f08a9059e45983230806503c27f85c102ce1d4c301834f158d059e27f8c5f13da1efc19f8393063a100c4598c13163e13fc0b383232102503c0a391c10b1213f40ba84e71f2e078c62d8393129e17bc0c8860318ee232c67180bf2c45059e459840309fe503c2aa862118be0c8c22381668aab13f41c9894f260d13fe6098b1f064622cc2018f9709ce078ca07817518be2ed44168ba916c221cc0eb8a45041d13f660988b30806503c0ba8b1f09ce2d841918f9703c6317c1e7834b005202cc4168ce310e6222462484fd0aaa2c8473981d709fe083a2aacacd19a6261a27fc17508060cfc1c982492a1a27e486c9141117e02043868bcd02a6163c3e444fd98262c7c27388b30806503c0ba83231f2e078c1e78c5f16c20d2c014882d10e603446c38ba903ae291485f820e860316c45ed41e383c628cc1808a4b014213f406889ac89fb361c51b430198be0f3c1918ed50601111e301834f8b26232a180c1e31466158c22f878b12ea23a485e41e38a9a16dc51d81e30ea6292a0f1cc5f079e0c8c0f185510695078e19183cf0b6e304c66d86a50f0a28ec62f8be11196078c06d834f03f6188c51f87dd1f66193a0f1c3231196304c66d807d00f60164459830110be22140a981e328450c0619188cb13be267c18041db8c46076a222c445088d047e333842700aa047a233c16507790bf63888d3484db52c482385a883e318545e795c48343421c2f785a080472b0c1368b0b16122c140d08af703e21a94a48861508ce2a7417e86150f0e25d4474887b1c4614d41108a87004629bc2b3919e88cf2c243c3896f18be2c2c1eb961705fb57145c741f1961209b43c3896f18262c2ca3e81a115ee2c241368b050f0e25d471181f112de304c58585b115da1f748fc8ab10666088417e83831a8e2f1c938861701d50bf60d08af7161209b4582878712ea388c0f88221161616c457687dd1a620bfc4bb892112da2cbc52989db143601545378273039608bc43b85c70b8a13f470581a3034a0dfa0d0cb0904da2c143c3896f18262c2c31089751c461ae4698830b05fa0684233845f12ee248462a8a5313b6286c58f87b1153a06042188ce310ee34042b18d291f7e03440d1812714dd09b63fb8b0904da13fc310878712de316c2aa81a11c5e51822aacb0915862c143fb826d09fe1e1c4bb892112ea388c4b78c5b0c4253fc7178aed15fe518435384670aaa29bc2b3d37115c115565828ac31a620c2c52989db1436072c43b85b30baa34a467144ff961a2bda279c609065e364a237c52d07a31c0467d426d8fee09b454e92c91612365c2378ad315621e244b78c5f19d613cc7f68af707860d2c0688c5b0ac6117c1e844f395fe09b43fb8a9d25922c246cb846f15a62ac41e18b0509e62bdc91a845f228d13ce1248621270e2bb457f83c313b6286c27f878b263e25bc4ba85490a8e317c7118b6509f2501c01287fa88df092455883c316122c144ed8a1b0f1625bc4ba8c5f1c462d94675834b01b611bc57b84f31fda2bfc27f931f09f240d42b344f395ee075459f8fee88df2ac4584878b12f2205c417896f18be)) (q (ReplayFast.packedGroup 6 0x1dfc3bb877501320a840fc8adf045e52a47218dac85231a9404f81f104a21dfc3a980110efa01043bb85630ab603442c08d15204a173c79a85a92382005c27684cf037600847e1814315be5084297899712f6205c1b042518ea6094414885a9271613b4acd42918efe1d4c3ba81350f2e1e6c938829129ae158c63480c503423d6c2d042918eee11e4322926e84a31d4c3ba95c504360894a4e938b08ee056c48042258eea4b9432341f1813e1dfc3a987770eea01142b382bf04d209440d084c300f207c407d821b0522056c40085a483e31dfc3a9809f008a1dd415f82510342130c134856703e201e43be822504224cd40ae8d4507e90afe04f80450ace1df43bb821f04460afc10c82cb1676119c108c0070285027e3bf849b096e11c439081a1093612dc23887330eee1a5c27e84b708e235e424d8721013e01dc29d86d50ea6050c2ad877d0eee1e4c3cb879b0ed60c5c16282c706ce001a04fc49b096e11c439986fb04221dfc3a9877d00821ddc84384c31af21a5c858807929ae4e9c04f8a8e88e312dc24d877f0ea61dd426a84ff0342168434d94b708e228b227fc775096e126c27f93a10efe1d4c3be804109aa050c20982111dd635e4858855b29ae03dc3c987971a2a1d842e786a515be0f246d444ff8eee1dd436a89d90d3a3bac15e876727821d9226ac7530eee1dd47b993a102ba16a443a818d216112de108877f0efa010456c8ad715be3f5425b85cf10a2263c65b44b78efe2b5c1088adf2b8e1df47ea8ad91f9601043bb8c211ad208e44c78bcd14f2304c4a08851023e344c44d8f35078214bc13d8c24893708443be877f060508463a987750152004410887930ab635e463f85a90dbe04d2238c021246d07c63bb81f1043e0854400859f00f203c406743f38cc21bc44804309811e56043be87770eea3094a208eb886032f9457a426586522ab20f6c6a30a3231ca0b9c031007222cc1948b231e7a104c7ee8f0b2422142c7ce8087017a02e444488cb1d320e8415590a8807f0e641d0817320fd00f6131887c807327fc184877f060200f401f80390c02182c3018a0b140e319c238865d0df600ec50d8705141e198466787630f4e099418c403b8fc6383ca148260807300e40f69494807352542388a07127623ac4ff8309060200e401f89ef00760e144fb8c0f213627ea01dd495127a27ac4ff8309115e21fc01e803900760fca238c93d115e21fc4ff83090efe0c0401e8039007607b44f785f713d60fce1be837f0652050c6c68409141e215c50d430186020c26509803d00761e244ba896d16ca126a180c3f306020c245038a1b007a00fc7b28c6e87e70c0450d8309140e00f401f89ef07e6283c238870f141631bc50d803d007624f45b288af132612dc75189f2896f27c496e8a0288e302a450b8603007a00fc32f893516ca264c59187c50f86050c1fd85cf0ba6280c428869314150fce1808a1b0612281c01e83710e0a31b450b8b65006a264c59189f286130c2450d830180ae1fac1808a0286130c241f987bf13d627fc3bf803d007e11c45078661000e050c25b8c4f1416319c8808ccf133a18543508453066d12de4f781ed927a22bc0f64471807a00e401f87050cba2df46c64309807a00fc1848a1701521fac01a8a0f143627cc3828de316450c261848a1b0b8227ec213847113cd126e5979283292911c64ff877f007a00ec01f840906fe22ac4548b651186313c86e8a0b1c52050a1f9c9ff07e630344f743f393fe079c50b83f313f61d4c2db8a0287e7079c50b857b03da0c8485788a68613015c2d88a02860316c450b42f786565a02148c15b019d078638781e108922832119c41f077205549ee40a585360a4c0af8155098201e2051cae701522ba204fc1431646263c0b38ade80fb23dc25b407b92e6337434e40278062009c81b805080b700c40138039101100c651b809f149600c4511805b149e037c03d405b8062288c04f8a4b00fa0e1451383210712287c1eb805b118622741a58cd301a2361c519407d813e292c3bf80311446028c06f857b149e01f426d40a3813e01ec52540a18ac611e423b91ab1a21027e3c58233013e2f6c52980a5014602844bb89791242205c21d83fb1f6e16c42e7899b149d027e204809e84bb1da42b140a5948e028c052809f0f120fec204897512ee294c71189210e861bec3f485cf1f6d08ce119809e84a7056403c42338812294c3c08a36813f30fcac2407f8d520972018c0a3013e43bc0188bb3149500c6018807b94661d4c2d68a3a80b3174c3e14031945e00c452780a9148e028c0528059084e287c51b826312ba231c6c38743052203ec9ee811680b3289c02c8a370b0228bc0188a4f0152291c04f80a50efe01ec85e84a708be12144878577025e1ea46ee87eb14a501ee476887f29c9016604f80a1143e28dc2bd855b00f625244768107170500c602c803080fb1efc18040318062291c05180a512ae1d0c382830080f73fcc85e405b87ae4e32018c031144e016c9c6958507820f241fd8a2b06661024529877d10ae1fbc3f287e308e2348a02dc8c300b33204a72403184920cfc1eb938d11863204184803114860f5c9c688c31902333c0fd908280630f5c9c688c311ce320403d807d00fe016402d80310d4a094c84181fb04662d32018c3d700624e32148c3c12719) (q (ReplayFast.packedGroup 6 0x7240e2838c93b3262c76045758bd215d24d4c53519dd1b8e11c86e2934702643928d2e933f023c2af499ba7e22ca24c3c111019d25ee5308d6d1569253e23b88de926f183c2f78017298e3e9247dc1cd058d23de2e785d30b422ba23eec0f9070608841b546e993fa589c592853a8adb15b4067416988f205a2371d2dd1b5647ea357ce6d014d03fe07f864c899f255c48e8c9905ae34c225fd5b115390f7607b818e85bf10ec15886f485af07143d4429f952249fc5524003800609b630587051a7a1f0c4c8898f1b4e250432b85011e99000e5f58d77227608145e981a5057e23dc16387051e9a226c66887b103020aac26c858d043e000c25a42058c161c141028993221a449416f88fb2a4908163828e2316ca1d0416b8d268127045c04941f78c2e186407541e981f602820b4c6e30c9d055e10283dd235905064ed870f1395027e04a8163013e00840b4814106662c3a0a0c169013e00840b181570f5a004484385a504da12fc0a0829f26221ba43dd415782d2027c010816302ae09b42ad4157a702055c2c0908702d2027c04b8e810ac60a7c03992e883bf3104020415782d2058c04a81570d5e16920b4c09f0996421a0abc05703be058c8878add02d2030c0ab416998ca30a4585415795ba2fac62093b0813f058c2d2809f11be06ec0dc8157210d027e46f8163270206ec1df816903ee07a404f877a83d3237c9c081bb02c60efc0b481f70ef6015c2f187828127024c57d41df82c6025c9df81df11be25ec1df87750b4a421c0dc8157099e05a427681e92b89055e0b183b9231e130c1fa815700f1077e3ee81df04d11f7623b8617004224dc9df8163012a3f0c19987dd053e16923eec7dd18710a7e0108095053e421c2b18a15097e4c44679493782c6025404f835f126e169484381bb129e158c4bd84bf099601e414f818d142925ee1af833702d1253e23b8337271524de04f8163126e11dc46f83372916463a49bc09f06be058c9df918f0ef20ccc61c86651d7a19341678cb892231c24b25490f82ca16a2480cf15019d23f635b86b5043123ee8c089548ff7167437785b304491dfe0e481c52c4608623becbbb1011183e307809f0efe4c52307c60f0652050c01a83210efe2a3a307c77f013e3eb4054877d0efe027c7c28041195a183c054803502861dfc2138adb132e205c4c98e230efa01043828ab51a661a9453087bb0782357a307c0a90efa1dfc04f8f85008232b44cb88171326388c4c78991113a1eb447d886b137e2b5456d8a8f120a183c3018705081206a42d18ab51a6616bc3fd41f996a207e247dccad132e205c4c888a9113a263c54789bf15aa24142a48409109e08f40d482cd0b4616bc10c45a387aa168a17bc2f715b523b65d28b2f1c0d0bde38282f68f9305ec45487c891d7091c9a548e5859a086246ec469174618a415b880691af0b0c10c48bb8e0a29e411c891119421f1232eca7d1bba2a4a223c9910ede24da17bc2390f8626444548da70cb23b1432e876f137e2ad45308dad241a352c20c8109104d00e601c82f6806300c422341db8062076a455c031249521f601c8031174d21de01c803118611bce01886f2893b00c401c849c90eb00c401c8cbe90cb00c401c8d168bcb00c401c85e4907700c401c8cca906b00c401c8b56862300e40188310905b00e401889dc89af00e401884d680c700c4031429d80720a720e6c0310399189e01c80310c4d20ae01888fc88c700c401c846282fb00c40be4829806200e485b4827807200c446e451d80721472405c0390062472a404c03900622802042c03900620212403c0312a9104060188100871b00e4018838c900b00e46e642af80620aba401c0310072548a3ffc031204d1fee01880392c811f2601c803113511ea601c80311c151e8e01c933e8f3700c401c946e8f3300c497c4797807200c44d14793807241c23b5c0310072543a3aac03100724e520a5c0390062052a0bdc031007205ea390c0390062484a386c0311ef51c0e01892d08deb00c445d46ef80723f62372c03924a11a5e01c803114811a4e018803922bd19ae0188a288cbf00c488e4623806245b22b3c0392131145601c903489ff00c481c44fd807200c483d44d5807230d225bc03900623e7224dc039100d003e01c800e88e300e4402436180721ffa18cc03900624002184c03910050b3601c8b3c858f00e40188b18858b00e40188834858700c401c8e84857f00e4018883a854300e4018882a810f00e40188086852300c44054251806220b2032c03100c908960188828843f00c45a042198062338a0fcc0391e3107c60188039104d06860188b1c813f1dfc3a987770eea027c0f88011034207e435286e5059e0b0c1668adf04320d9c1b68799187211dc1844219822e1df4020877f0eee2a3c10c83bd02862c8c0b3898e84331dfc3be8a8f0082051c10c8c2d028508663bf877d151e01043bb83b707f6433c4bf8b1e83f3068404f87752b8a08641628223043e07c43a9877d00820894a4e938b08ee03140b2855f028637943c9851526d506860f8809f0ea61df4020877504a20684ae28225293a4e2c23c847700f21cbc0ad815d0abe08540a18de50f260c649b541a1813e07c4128877f0ea600443528291271611e423b864500f2056c0ae81f91d0206820fcc77d0082050c2098de5028e) (ReplayFast.packedGroup 6 0x59c45388c1131e3f74496921117aa204c11f82c51012212c8ed9030806703241e48033133234fc17f88a70ec6304c96945998192173c31d87db1f0a1f9436a814306520f2401e8a790c1634fc45388b3073616648cd46d58c1e1b523f2c3fb1f491f6e31d8a7900ae010420494308c7722ec02b80410192183c45287531d86102480d80f388122a3c3ed8a608193246c31d8673022e03cc0a180c91cc2010231dcad901e61eb431d8f85060606543a947e180ae4c520cac045032903ce019860f0b9e22ec0798ad904c7248c4b540f39176015c0208753156a2b6c30787a5218a1bfc2048b2d0f8a2a3c4ca8d7304c629e2064c6a50066183c2e78adb0d521ae456c8ad701921854324864701e63e143f0960b0e524812079c1950ea5032630785cf15b22b5c0648f850fca1f8420f8729126d032630780f28067183c2e7891b1f0a24ac56d80330d4a1aa435c8ad915ae0324079c0f3195100ce56d80411f0a1eb43a983030e0a2b6c3328ab5106a29e4019895d151e098c2138a609257246c0208f850c1e173c333866101921d4c56b84672a65246e02b88bb8b6200f236ac7e50fc2107c392893688cf027c99a89230e661b5414995b701e61a7c2338eeb2c6d20d66c08d3314e91906382864090074344249851f0d3512462488eae8f7b094444b46f395be0c0c31dc5b10c751b1e37e8f4d20ae1bcc510447b87b24b844c04103807a3f4a026c3fd154900f6051847b15d61fac3dc83c102062b9c0268a7b061a11ec575803d152200d44cc8142807b00f4571847b15d6180c1e0810315ce013453d8209061a0c842f3933307f627b223dc7ad1116013453d803d15c6040c5738d851522109c0268a7b007a2b8c0818ae71b0a2a44186847b0d72298c36386fb0f7a34c455b47bd861a1ae4307895512be304c40b8e330f6243540a183c107f60ccc7bc83b71e5a18fc0478293053227ba363c30d0c1e44646c08eab0286257c1e08333102e3cb486a83fb07720edc75f80c50526423a23dc10315ce00f457186b9009a29ec57281170c0a36044aa90ab08b62b52081c04d14f600f457180a915d6040c5488835009a29ec0818a91007a2b8c10480a915d60c843188899165e11ea081c7bd028602a457580a30fde013453d81030d8e298a3dec0a30fde183c1c98e9d0f7a12261308ad4820757948ed40a3809a200c0a1800709122b1c45d8041007a2b8c3c2810301462bac4018143009a29ec4e194492b4608dc46ec5d70bb2207e2e285c711ad200e02087850206028c5758803103e2a4241acb332319207e01e8ae3009a29ec4e184091069200e020881f10062b9245dc42714c5207e0268a7b007a385c571480386661224563860f1e5a3ccc0478d8715a9040e020804d02051226020878513be028c0268489006a27c40a1448980821e144ef80a3009a246a1b8c7c7232e1034161404d8f0a22ec051803d15c6180c1b88ac70492270c55b84690a6a170c2df892b0fd60104382929d0d4a1af441587bb100608941e08e63113a239c6d3881f174635842548c6d03aa122402688dd22ba0b32495c8bb0f0a00f45718371158e11a40518bdd15ca38bc92a8a910f6a1ee40a183230d4a0f044e68ad5126232744518cd314c522ee44583719176298c325866715ce00f4571892b00820dc456a80df15d524ae45d8a630c96199c573803d15c6180c55b860f1d861fac57586b9129234cc56a89571256497a4a4c8bb14c6192c333803d0c1e3b0c3f586fb022e2b5492f8d871292309c508954092cb013440f82c4917704844948ad48c97183c1c48db4888f329c1634355a38e1f1201ecab7088e2a44325842700aa20fc45d835500821fbc57384471522192c2138a6314f6012c1868239007a095a223c8bb06aa01043f58aeb0fde2b9c56a84470c9722ec1aa864b0081111e2bd8447130a20b644e8bbb2321111e2bd8b73163e1854352855b1b0e42d46238479166e07d406341038e0a29ec20482390206111c3e2435593ee260c4168a7b15d60d5454889c30623102411c831086ab22ec4c187bf0fea1984307840915aa15ec60889f90ef234b41aa896493f320b453d82390c1e27e44548da706fe041c654857715ca121462749f98c1e26444fc482d905a27de563898313bf1704575482d8c1e1f7c02a898315d620b441f8a90905b270c4168ad49177277c02088bb130727dc0f38ad491772b5430788bb15ce198457589830f4927e680d8ca915c922ee4ef804115d622ec53184090c1e1c143e289911152369c7038a7b0bee1f6c54848bb8c1e47cc53d89df008210244e1823913ee2bac1888a911966302c33088bb15cd27de53d8785014602a44f88ddd028600d448649df93be02a43308ad513c7408444547bd8c1e050c3de89e30fc127ce16688fc93bf2b544ef811715ce2b943058ab7253e29ec33281e7204241cc57549df98ce3fb430a860f15aa00ec395826113be222a4f8c3290826040a4f7cecb211d1276140827d0939169e2e785a71f090d6e4ab89531b4e2f341ad49339266252208cc60f0af602ac42b857700ee4a9408c91fd199a423a23dc2390c1e2d448fd83fb08f60102477c8ef043127b637d870519760102365c25112961b2a4accad5218a2ad46998959135127ae50a85f293cf183c64b87eb015224dc66a8d9e93bf183c5c48c5293bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c32f8ae70d9e32ac6178a7a83db07b475f83f5036a061c00e41ed83da15a45528f3307d115a655287d9106217b20f6c61d00423de40f68aa504f623cc2b487d11063173c3c08aed082620c23e8c03d15d62ba4552878b122e25bc34d80bf0a322a449028d008ad32a942e787d115da17b42b4855b0652104c79e845f1322263c73188b307320f043dd90eb0d4a21323e8c7d11c5e0fa248bc6a5154a00f45748feb15d523ce30e802103da07d43bd48d59e662a4245dc8270cad14ae29587070e7d22b60e0810b024d217e0fd91e887d302cc548415387d232f2012c3fd07860c844b7896d18be22cc5978e7d102a24b41a580250736036c0cd81531196217c2a18308913f49cc23c864d06ca158a44ac72f031a03ec48c882c910f30540814851833203b2426c9cd15c520c601e8c2915d120b654880b31549200ea618b3684a73f7490681090341029614c8293014a005c25e909304a51f9647784b489e313c444347b78d86087a293c41707a3180c68c883a855f042c1614193880e0b1a0bbd2f706560de2091c03d15d2180c6a781fb07ae2a441e48aa507b20f6c301803d15d20f043c3896f12ea25dc62d8e2316ca549c62a8ca720e60ccc1b680d101f2298c0e5812d024e042ca7a805a81670ff41e1803d15d2040c4bc8817086e0c8c4b78c5f069605dc09190d9086a06a467588b313860e646cd81d7032602cc16a8bab02a6217c430887105220a84107852707a1067e1e183231186230444e88b306960e646cd82e1033e02cc0b882ae82470f0c19187e507fa040c4b7896d12f21b5462f8b2f102e33ac1a5892d257206a421a8015049602c409187b68fcb00f45748789244e25e23edc88f061d1ede087830f112a21323d2c1cb14c51d8e571805715ed03962ab954701c909a604f826911be05941df91c10532005a198c0a10ab21da4326411591960cc408a474b988e1e043f4869d075e1a7434d821703ea439423b80cb0af1110e4a784428ccf2f34753464b8cce192a392c41f083a005c39286d10ec62dbc28c874b0d3d1d8e36887750d3a1d2e1d287b68e4f1e043a58e9d002e0984b2e46d592f2205c4b68b2f080e058421b46af8e7221dc0cbc435032e10f2330d2c70cb208940ea921a8c6f25b45e6840917aa4af42f58b35058a0cb4425810e8bd708e472a41f783ee4dd22edc32112de317c1a58979102e25b459781a919e2357411280b121fd16662048beb239a31022a9c10b0d2514762fe843d03021472233c0f503ee2e5a1fbcf69013637520a8c32702a1077e02083d70b820fdc0ef89290065077e2e083d700820fdc0ef882d13210fde3a98a5f1b22379a1b7c98f188104f623c847700ae183c09e86150ef6200c021435b83821034464433d972a176c161432f861223ca17cc0b106f5091603d869b043a09e2121ca8f15ae361453c40538486091448b82f91ef1013e029804f246500de3f7860f006e36546ce40a38e32028a157c15310ba0b1a146cd91113d049674583931bca40cc85d83c30b660e4c6f2828d067a2acc56683fd1592072c1058d5d0c0626b44f288c3118216bc06981250216239c6d3890523ea0aba146c54119a622647d58f9e823306240e84115927e364c33f8681065e12cc256827d11c9029e184888481472e548cb82c6808b046402287531062028a022cadf008a15ec08c80a6808b011408c864b0cce183c1b74045884e2a1411c81191616011457a8a9b109e2dfc560404595be119c542860f008a198408c8b0b06b615fc0a28a9b064250043718afd15d6185436783f70ea64fc408a828d002d0d6e022866106b5119e02286610c6e0d6e357813f8af61152022c4550af62c0c56081191616183c3fa87a50cca55845428821207a2abc4a9835b179a2bf45288615066e011409f8c9086030b1c08388d5043d0bb61b0906a82332b7c23387ef02321bec3928727002e09847d2841f02860bb4333866106010bb623387ef00ae278a08cc4670fde2b043078b870e961f8c29285eb04c20fec0a182ed2c6a199c3308a850ea22bd44568b7f0c06315454d8a09181612145368a550232012c096919b15a2154c601446795be015c23389291115119e02b888b15be166457e860b022e2b045818cb50daa119c94f8a848dab2bf43058117160650e439f89571cc656945a1459995be166431dc63b1b0e186c30e80ec8c77497c61389330b05166656f858108ce109c30a8a9b188e3f3c85a88de88cf015c4458adf0cca269a1d3c0571115099e3c08e4a84c7185c229864682cf0cd495f403380664c1a079c61518ce1922064c0db01c62392019c0330f5a015c3fa80f30cce03240a187530c96098c5478167118257fa131c0f300661eb402b87f50cce1d4c32580c90286183c2e78055107e098c79992850b4a347ca8f826684c7015c0208ad9018657a2079c0c902860ca402b804114f234fc45388b30806173c84040c980ae0104204860f00661eb43fa875301922b6404f85cf0e1e406c4c7885115ae19841af80f3084e0ccc725811d0c2e1da46e840f38c1e2a3c07992211b6a0e2453c40c98b9e098a019c60f0b9e03242cc8ad918123e14019814308ce1d4a019c59915b203242e78c091f0a01041c9840300660ca437d9155074e263a019c0c90b9e166456c8c090082100c3078785065200cc53c88a5151e) (ReplayFast.packedGroup 6 0x25dc62a897516ca388c2a68d2501a203e453181cb115a049c05e8867088d036e3dd83c1228d035e0808aeb007a2ba457689c301ae036c0708ae70f121bf435686a70d5625d44b68e2316ca2cbc6e98321229a112c38994711d8a048c05e80b719e219f420383d5085613543a141338c2e140a091c2cd10da086410783d52359038605993051549036e190803d15d202cc55289c3260a2b9c3c4914d0dfa2d7406d896f12ea14cc296800b016e2504711867d1e9a13e41ea87e481b7182c3c486fd16ba25bc4ba85330a5a25045b28f4d0d02374c59f8449096a077419740d782022bac01e8ae901662a9457689c315ca048c0f28ae70f1225bc4ba896d12f2317c7118b2f102e244406b83fb083a107c2d1832119e249140d48107047a036c0708ad50f024d7c46f813319522b8a099cc5b0c52111409940e18c1a1944166873f0a66086206dc78912da02f40868d9309aa19448c440d795da00f457480b3154a04045758ae502461e244b78c5b1386038475f80d701b60f4c1ea8d530dae1b7436f8ae30c0618a4315845f0682232c22281330a8a02bc56a8ac70c3612445af8a3d0ac60a6439783ba8267180c31582030c520b34271821881b70c8401e8ae90f1225bc62d867d026607b456380db0f3643ac57141ed807a2ba4875914723c22b8a099c16d27b9035e01e8ae901662a940f28ae70f1225d4711891116ca270c37d87290b061cfc3a08133032208cc299852d0f5210fc163831f07aa19f406b8ec506c10386576803d15d202cc552810115d62b940f28ae702461e244ba8e2312222d944b78c5f18b6270c1e0931109a6038437d85831b0234cc39f8741032214b418587a9058e21bc46891ad06423b141078e7d0c0618a4222846c81c300f457480b3154a3de41f59311168e0f043c4896f18b6038430086150c362b8c057862908be07b487b8ac683db170c3cd40e181662a947bc83c1168a1a6c14c83a9075a12f426084eb002e00f457483210cfa451c068898701c1079638f87ed0da20792091c10102462ada0f2cd550e4a1f8c98883eb0eea2de47b0412382460f0435287bb15d5048e5728aeb15da0794273812283cb00f4574878b12f2205c4bb892112ea2d9435289c30b4607241fd843d05fe0b640f68ae7193207940d2817f0cfa1dbc1928327117507b638f87ed0fc61f9c3b38775083613c429d4123807a2ba45728aeb01662a9457689c303da048c573871f0fda1c943f187e71a061222091c78b12de317c09196430d9507b601e8ae90f1625bc62f89c32c86076e03285cc820300f45748aed13860f5c0808ab70f1626044b7897512f2171c2e28c131c462d9440b81ed222e4dfc29a821f0d5e389c8d681db0cc107b601e8ae907ae26043528ae50f5a02cc552833f15ce1c7c0f6848901320a6420e8c950d3e1a747898d8883db2b9401e8ae90f1617142e383d7215615343d689c30bb60fec0f6806e84370c9c1844101820625bc60989c30b8e2c7c35b810110e2211447e83d70436317c4b6860b21560f5c01e8ae9064246b48c8834f1b25086e4438d1283e307c42eb82c683e325bc4b68c13179a07c43e141339d7e237c1dc83b702be0a6451e412388d2180c3c385351ac647dc4ba8209041623a4254862709fe4dba082c7c50c821f1a041c10b026500760918083003a1874010821b154a02cc54881051c5d086e25d87d324a904163e98f32810700f4574878b15d625bc6098123003a18740418ae3020a2a9414d943d06be1ca45c988a10d3a13b403c86a5112a1ec458f83c102ce2a42082c96f02461874082408392de048c30e8083154a0416082865e810700f45748979102e25bc6098123003a0fec30e81d313860ce414d943d0e521a74a5e83f70d4a1ec46ea8b1f0b8a0f040fd880701062a42091c01d07f6187401e8ae913862bb4091829b04362bac5e98ae7020625bc4ba896d18262d945e687c52bea2f5437d85d91ec61a740b686a50d9e1ec4571883b056a375210dc03d0042048c30e84bb24aa0a6c57687830a361fda091c423003b00f457489c304362b8c00e8aeb0f1225bc4ba896d18262d945e6812315da4bcc1f48aa51e0e105c3e7c5c710750fa65768e591ef1048e09181ed8f022b52091c03d15d2086c571801d15d61e244b78c1303da0fa43f4871f15ce1ae409187b087d3086c571801d15d62bb446a803d15d21e244b68bcd25e625d45b2896f1826270c8b480bf0b8e2a9441d85d92be900761f487d11f0a040c4b68bcd0f9e2bb428d8ae720820074552451b8c3a00f457486d108121a8434e87bb0a3648141e0855b0afa477c53147d1820625b45e687cf07d22bb430e87d115ce1b446dd869c8fa330ac576401d9ef23afc1fa8f3907d600723e7c3e904f60a6c5528aed007a02cc5488e2f0fee1b443dd83c1080600f4574878912de22cc99043e98c3a197c1f4861d01662a9419c8f790f9e1dea1f4d2551c5e20b210dc61d04360fa455280b30cbf2a4419a8569988e2b521fccd3f14f50fa630e8021007a2ba475f83f50782061c8d8880308f2227c32693091521086e30e802104362a947bc8ebf07ea061c00e91b110063ce403b8479113e44043a7930d07f1086e576856915d608a41f4821b2a6211e40094569807a2ba45f6803d15d218744e18c13017e2a443c4896d179a2cbc20b92f3082a)) (q (ReplayFast.packedGroup 6 0x217410f82a721ad035e5ea832902e6002425b40b381c22bac01e8ae9003a100c614803d15d201341e383c5078202cc54884030f7e270c7c285d90bae17e43c5896f12da25dc4bc8c5b179a315440b8b2308760b6c43282c71082223c10c84ff09ce138c563937114c603a442690eb15ca2adc886953c809b100c5f591cd1e79007606b8a91009a2a94199801c809b013457580e1807a2ba44e183c90f16260427380bc803b00742b48aec803b0134575801d15c6035c548888b020625e440b897516ca185c30c87750c021da40708a6323b62a942b181d38ed218f49d140e18fba29ec11c865b090a2b54048d5971981013600e8ae301ae2a4401e8ae9138601345528091078246ac26980e0824f11e412e40e18f1602f619483fd12de25b44bc88b3165e205c95c8399073610dc21a82a701721dfa048caed1c022b9c05e831f0eee34b40708a63012229ec110812703d2305c099412794c6072c01e8ae907fa270c3c5896d12ee25e45978921102e4ae421d9663086e041c56a810b06160f1c26a85ff0b9e437a070c0e114f608846be931a81c300f4a858ae8817b00f4574878f12da2cbc57680bd14c6071c1fc40bd9c022b9c4e181cb012229ec110836d21d60344572810312ea25b44bb897916ca2cbc62a8817125a4ae4456966302122adc11e88271ba5024601e8ae907fa4d32026caed01ae2a4400e8ae319ee1fb4573803d07ce0ccc574878b12ea21ec0268a63038e29ec186885f07ce0ccc1b680f52635013601e8ae9003a2b8c06b8a9107ce0c1c563878b12f2205c1998aed19ee1fb457383930f5a270c09081cb01220134158843b07f630dc6ec8d251bee0da2048c1cb024200f4574878b12f2205c1998437200a0fec53d8c3704422e7a026c5c30b7e1bd200ec04d003a222a026c03d15d20244531878d12f2205c0e580d715221eb40268333154a0ff421b83c501c1013601e8ae90122298c3c68979102e072c06b8a91017a0f041f3804d086d02f6484801d158e00f4574809114c61e344bc881712ee31544b78c5b0396035c54889c3017a07ec26e836d01a2049c0cb862908d611942a788cb03b202ec2e18697100d065e3b68625197902f601e8dd515d1024601e8ae9003a2b1c06b8a9115da02f40e987870b8225bc4ba897915d6388c40b81e5154a0ccc1f38091070629ec0cb936d15cd065e4e1830d1b0239a47f2843d032e0b9c1fd81c9053e135413d82070575024601e8ae90c420da41b380f503f61ee43f693dd0121079605e801d158e00f457481d30f0e25e440b896d165e25bc4598c5b13860ca41fe92b9086e10d41cd839902ee072405c82a71756346c3bf41d395da035c54881e50c06074a0f2c6a509a61b0c35d8aeb15ce46ac6aa41d395da007456380bd007a2ba43c38979102e07942e185430a8a1dc44b68b2f0242035c54889c303a610dc7b481c5044a212c89941d392da2cbc09089c30daa0ff455281d3044a212c184810f047a0df20f2c01d007a2ba4563878712de2f8409080d715222bb44e185bf11960ca44de832b154a074c2e180e483a71a9436286bd15d62b9c1f38d5481cb0894405884501c902f606b801d21562bac54883c1007a2ba43108aed0f1625bc62d87bb0f721a943f680e1078a0ad405e8d7b0121038601e8ae915d6035c1e087bb0d4a007456385bf0b861e2c4b78c5b12da270c37a821901c213cc304844c81c300f4574878b12da25bc62d89c30c0618a423287a2817b2a44552833327da25f453d401d81ae2a4400e8051a6e22b5200ec03d15d20144575801d14f61e244bc881712ee315406b854d1386298c0e5847b0b8e1714112884501d2012c55b402781f24fb200ec0d715220144575803d15d202f45528333020625e440b897712423154124801d15da171c2e281d308be03842b180d101f2298c0e5812d08f6009a0e9c10312de316c4e686b90d8a074a070c03d08be158c68080d101f203840478781188e298c0838459039604b42bc849f191d074e4e185c70b8a087c44880bd154a0ccc0818979102e25bc62d86030492273431687af03f638146ba87a4817b040c4bc881712ea23a44b78c130492270c71985c723f20f242e286c5043e224470281cb245e17f453180f90ac6271455b401d8c42014400e8b3315ca035c548833503a62bac01e89c3020617144b785c718b6304c7108f3f25461ec422f82b50ac6201c07c824907210146301803d15d2035c548878912ee315405e831f06560ca41968aa500a20dcc0708d2503f6203c6a740e181a203e44128a6280a32a441f3803d15d21e244bc881712ee31544b78c5b1386203c6a7862903f6026c6928dcb01a203e41248a63041a072c096886d10e60b34411846100a102f601e8ae915da035c548936d15ce270c07086a50d4e2b9400e80bd13a22a9205ec6a50f1225bc4658979102e25b459788b318b60ff449692b9017a0794316844524621aec35e81c90efe20ac1d081dd059907963c4896d165e4ae405e8107125a0ff44b788b30a9a07ec0ea81ed087e07920f6cd2d011e0db483e80ce83cb003c43140e1807a2ba457680d715224db4573878912de232c4bc881712da2cbc4ba8e2318b615344e192011a9e18a40fd844501c22a941fe92b9013605dc05e82cd10da233c1068bc50203138c23640e1807a2ba49b68ae70f12) (ReplayFast.packedGroup 6 0x1ec0d6860f124601cc0558159037102ae2bd855b00ea11dc22893f1015501ce039860f124601ec0d6818900f2361c0cc81b30373237c6df84ba8367062403c847324bd06660628f2d0c3613045b6418980e6183c491857b035a0a4c2ad8d87069e04be3bc88df08a65382039c60f0af601ec0d686870d164cdc72584bb077601cc5948efb0af6183c2ad8d8708a240942bb8571025e2ffca25407380e604d203dc1b3052606e446f807b0af6046c12c80790ab611dc22894630155046e589855a80f706cc0dc83b50752237c19987790c1e06b47bc825b05320a4c0cc869b16262d2426084c700f601e460f855b0b02046c3dd81d10bda06f40c4856283a3011402a8b4f0fde1e843ce831b0aca09e412141998332074424b41998366183c0d68f7904b60fe40dc88df03661a444d0829308ba11cc03c845f0532074460f86a5076a0ccc3bc860f035a3de412d80a9197649542d380410bda066408d8055037a06242af87a10f3a091456d865d195a256c4c841998b0206620e8c1d10372237c0f784510ac507be0d986910372237c30781ad1ef2096c22e847307d201140548cbb0bda52820e8c1b30d2206e446f83330ef2183c0d68f7904b60a6414980d1075e02a465d92550dae2ca436e831b0bda01ec07b94a1090a114402a855b03de1e8413781d0875f06cc30781ad1ef2096c1fc41d1951e2b5c53c84a51cbd06e630781ad1ef23cb43bd8ca9075e0ee40dc899f0ab64a3c789860f035a3de43bd8f2d067206cc0dc8929092a157ca9f80f11952156c94784ef075e1a6412d8299197617b40e88523037a307a0dcc1ad1ef2183c7968339075e06cc3bd86990af606e40548cbb0082169c6568adb132a24844bd41b98c1e06b47bc8f2d075e06e41d880ce837315ec30781ad1ef206cc7968339052604740dc896887631ff450c43af8c1e06b47bc877b1e5a03140d9829302b201e46c38ca9075a423c4b9829902be005c0f786990d1e096c19c855f0f76158c02284ef00aa125429185ed10661fbc3d0831b0aca09bc121425b85320a4c04f9335002e14648e0890f076a3cb20d9c1ad1ef2183c0d9825b069f3cb406283be84b706cc0d687790666237c35184530ab61604974902519d906ce307856304b60bd20d6c60f035a0ec41d981b31e5a0dec0628ca9069e0bd42b143a3a40a158a1bdc60f124506b6307892303590d06545903d14e106b61a0860f08363cb430d83af035a10941a786a308ae131c8b5841d0be506b6307841b1e5a0e8c1f0834100120fec211842b1f0a06b4307842b00821f1c4c888a9113a3cb418f843f27ba43ac1bd41ad835a24942c081ce86f705b40c783dd01a22b5caaa837b151e16bc1a58ca3069a0ad411283090212298220ec41f083a307a20dc3e107f6183c46f84bb08361a641de843108460f04054842b26220104275942b0ac626440688a8f113a362a218c8df0c1e12ec20d8699077a108c98884eb24bd106e1a0841b07f210ae3f592548837106c30784bb11be4f0c211842b002e06dc79180f116524f741d2869e88570bcc3cf8b470d3d108e1a083f888370d041a7841f1e7202a41fcc04507d316c400443e1868200241b9c03506a316c4022434f8b0648921a0c60f1246015c9e185a50b52132c19c809f125217ba19cc58117010cd653c8ab5207a2b6a197c523002d0be6939847e85cf1c1483242df8c361a3c0ac83bc85b30714206843685a300a401583508577156c2ae85628563264c711883484bb1ea414f88c3118a312c711878b040e4c343f5825c853f1ea421e966307a6235a12ec7810e8a1d0c35286fb0f761fa41d18ca91aa1081e0a18aac83e30ff467a90ed1b3507b63b480a083d3010458441e5896612b447240a38f1600ac39b820b040608244b68fab12f2205c4b68bcd12de317c2a086ef0a8e1524449836108e2211c0518ab1078638141a581cb0392039a051c5d301461f0a0b9c8510abd040e18b82d081d31ffc36485a30392252c206840b2192021a038c4df00e20862050c563014211e4322953080a3087c29b403d87ae1e2c4c085c70b8a25b462586b7179a05ec10f8eef081607c2013c6cf0c2a1a7434d8eeb2705007630e921680130074081896d179a3104074801d004e2a44081896d179a3bbc95e92f3058e25bc01e8009001a34dc1548866807b007401e8ae901d2180c0138a91020625b45e68eef257a4bcc16382c312f2205c4ba8b6512de317c62d89c302e601442d194f5043105ce30192cf07ee082c19387c11a9a0d842208c7081d30074081896d179a32dc00e80e9004e2a44081896d179a3bbc95e92f3058a212c161888f10da25e440b8b2f12de317c3e087050642213c6788b51035208f4187820f08760d340e5903081d3040c4b68bcd18820072013c03d15d2009c59540b3858623742e384df0431009e5e6802700a3102400e4027803a3bbc0138a6301661f1c3e280e900a22baa074c1cb007a2ba400e89c30f1647344bc83d9102e10ec16d88dc80a3072c01e8ae9067e1eb43c58979102e10ec21b8865056222e40c083e0804f02cc5528333067e007401e8ae90242102402887ad07ce03a40138a7b0f1a25b45e68eef0c6d03a601e8ae9016600744e18ac70f1625b44bc8bcd102e31042e185f90b7e0b7c2cc40b5816a0be2028c0511115038620186e50862))) (q (q (ReplayFast.packedGroup 6 0x32dc4d282ef2ba2151c2a4859b03d225640d087eb23da058420381a7021629820f3c09d009e188437941ad813a2b6a08ec09d15b6013c039809d0d4e2b62084c073022e013c310809d021250e401a8f9a821301cc08b809d15b6013c04e8c9314f1027e054809d0fc1013e3c2804f03d2015c0048351013a1fac9868ad6809f0274039804f008a00447d6809d00e6013c2048045015250ac4cb88171322369c45480110012045c3078785013e4914678881315ae2b649f7823d0c16168c3ef8a611aba04241e083d303ca2424506409f806a0472027c40903ce264444e81ad009e047419083d7176a2e6c862877c809f079c4c8809f035a01cc06184271b4e027402a883f009e045c9f7404f83ce264404f81ad00e6030c6d380730f7e02747ea804e835b170404e8ac4813f170404e8ac5013a2b5c0f3898f18262c7c04f89931c4626446d387ad0f7e0274307811d009e1fd42fb8334823b0274547404f813a01cc1998427035a013c41f93ee813f17043df809d00e6183c3c28093240648ac71a81ad0666109c2d88009013e1dec1af811d0c2e37420f3c09d006631020d6c0fb0ed20fca04ec073013a079c0f7885700824f5c0f3807303de215c020822b2b9606b404e80a9008a030c7e582390812116c453898f1b8108ae0f780a9008a06b42bd8073013a030c42b804103ce3f2c2048baf04d61f1450689ab1322263c26c925f0efa398c609894108be1ec497d86810c5e06040eb880683df090c039811703ce08ac0228011001207bc020835904d64b7435382b083df02740f3822b008a07bc2bd860f0cda0952121c09d00e6045c0f3822b008a00d4008800903de3f2c4e38aef15262bc47818a7d273e551411c9471253e1fac2f38935127a303c77681fd202a21fc1c58549059a095c09090a684570554039809d018607bc0f38fcb0082360c9cf41ef80e6045c0f3809d0c1e08ac12185c1008a00d41c58ce50fd607ba121cacd14ee2b2400c8c9284571d4c0048351022601cc08b81e7013a00d48c981e700e600d43a980090a82027408981171f9607bc3f587b907824c44269822b14e20eac6498a9284570c846d888690ee626ac53f8a7d16a62d944a288a31a3a1a9cb17834b1d8a3d3422480c883df1d4c004854103ce027401a80731f96010448685d31899079e04e81ad01be079c03985f507f1079e0f3809d035a01cc06f8045018615ec7e5860f0c96299442b8a951c86010413a85b1141a002425591130b51079e0d680df008a15ec0f3864b10ae077a0f3c09d00e617d400481ad0367037c1a841ad815602743a98009035a06263a9800903120dcc54641ad81520d420c4c321159201cc56589bb0ea600247e58393022e2b3421780190e7e255c4aa8e631b4e21ac4a090152c5e2694762854912c2126c4449186813b079c0d981890ea601cc04e80a910ae011402085c11b224bba04ec753001201cc08b888b006a027419081ad159a2be4540854118f5079e0c481d18ea6079c44541b9ab2e4e4a0d9c1890ea6222c307857f17920624054811300e6045c3a98009035b16b40cccead14ee4a7c55941898af642d4307835f0af6057ca9f855e82bf15ec3078902825f0c844024105951e37ec53040ab8ea616b40044097951a238c2d180b51aba039c03dd163021d01ce03d807308a901ee03d8035015201cc3a980090f7649541e093110fd6134c0208409020a265c40b89911152227420485b30b5a26ec54688e3064206a45cd834b05b2087c424903080f749541bd8b471652064436b80730ea6066446f807b025e3eb4241849080f7066418f80730ea600243f58041165205b436b8b470d4a00d405486fb0d16025c4f580ab1e72062403d85dd090a1f0c4c88da720ca057c78640ab80e61d4c7d64097812e148428f80aa83330dec5a38b290322183c3bd41918ef20b7a097cb2902da1b5c3528073025e0a6460f81910fd600d405487530c1e1dec18f8189801201040c486411b2223fc2a084090c0644b20c4ccad1322264c73188a91c4641940af89bb151a2b248ea962f05ce135439f415f801215043f8886a825f01cc3a980090fd601045a3860f18e627ac35184ab08ae1dec09783bb028e529c3ea8f850b3a22dc1b7412f8ea6183c05588bd1f5902ae7d6807b8c1e15c4a1b857f199901ce03d860f124602ac097815f0b061ccc19b8073031200d418141898c1e248c09783390156031425d855f00aa01cc0b2807b02be160c7c28041035a237c34a83b70e660cdc956830324aa1e843ce82eb05ee29e2097c0ab0c1e3cb430d83b5025e1a8422990f30156183c79683b50c3604bc350845306660aea097c12f1652183c491807300f60fe404f8d2312d5055602b83e8825f01ec34486a5015601cc37d91a102aa160c39980411f0a1f0c4c98e23156a34cc56d40ab8c1e248c03d81ad03723cb419980ab0d160eec1678b47025e11cc23b80790df208ac0c687230e921d343a3855f048e1e9c642856e825f158c2ad818d0ab902ae30781ad00f606e479680ab0312158c239812f00f1062630781ad00f606e40558f2d06664ba42c08189052601e4239855a8313186c35084530ab502ae30781ad124602ac0c682690f760fe2055c60f035a01ec0dc80ab08a6158a055c60f035a01ec0dc861b12461a8412d80091e5a0ea43dd835080e7) (ReplayFast.packedGroup 6 0x34416888e7009e3cf4373899717360e2440b882f0b4633d400a903109aa06fc424813b156a118c02484a8802300440208ad6802300d40a180111e7a027c4c8401180821efc0198f85008a00443a9409f80e6003c01a8de5115247ec117889d02860f0c1fe804f00823cf43738997013e205c4d8409f8cca00d40a183890aaa09c2039c00f00822a3a027c073009d004600c8035032a0042039c05700120d4401a81430032010456d87eb0f720f049934041801e00d40a18041013e001a020c04100e6074204fc04100e61d4c004800f006a379400c8143128e01143f58fed0f6a045c35290650332150448f881d078653c44b1895480830064007860f008202a43f5809f19ca19b41c5857f04a9027e0548041013e003c01a814300e61d4c00480190f0a0492054c07308a9027e3f58c9c808300d40a180730ea600240078de50032010405585d3022631043828991131e398c4548da711662414122865910d6195c6bf8d0f0262122c63b8798813b067c5914073803200dc04e80df0fea031a00cc035015201140078019023a0104039864b1bca027c2bd89e903be359204fc00f006a050c019811f151d01ce08e804f801e00d4108401981521152007c00f015201cc22a400f801e045c0278113006a050c0398753001216b44458ab315962b140a28c0b0fd601040d689d90cca0062039c427009f003c027807301e6027c2fa80090366003c079809f0bea00247e58117006a050c08285d10baa16b47cf85b315662b2c4dd8acd0d4e0e3461e81a6820b013c1c2807301e6027c082800f0bea222c3f58009022e16b43da842f14be2b34352873f03962574490815e8037006c55e4105827a02aa079c073009e183c054813f14c9027e3ae804e80e7013c007809f008a02a40398104813f013c02a883f001e00d40a185c10066030c56280371c3e0102036c0570011013e027804502aa013c022806d01e607aa036c04f008a170400780350286045c036809f008204245b583291b5a27a411c91db14ad0426027822b013f0424027c00f009e00dc01a8143065202a408b83fd013e08e44768b6912a62aec81e8af8813f0044817404f801e004400480a9022e01042e981ef1252027a007c04f0ea600242d6804f001e1d4c0b080a900121e1452f8acd27c6072c14681e90f22222a055c753001200d40a180410ba616b452f8acd0806072c0c5815e809f003c307804f015202ac06f82a31e6619b46c38c112b3a023a055c04f0156003c0548e2f0fd6041601a804100aa20fc5b5942b132626544cb8e231242205c56d870512f600d40a185d70bb22b5c4df8a6120ae0622055c0350286013c71787eb008202a455a8a79020a2b6a027c1090156013c307822b0bee229418140ab809e00d46079021070a03cc336819507f1013e02281090fea02ac027813d01e5013e0848041008a003c027422b808a07ae019809f813e0102055c041070a03cc019809f93aa027a007c427001e1e441d3407d83920b5a007c4270ea6222c0078615049e4ffc0208427006a050c054811300fa1c140f5407d884e02aa007c03502860104339822b1ad600242e98c411322263c4c98da7116e388c12180a90226109c1228fc10a8e15242a08d7f1a1e26ec21787050dee3b1470182b320ae0c64007807d03cd09162d68ede8487183c1c3804509b617042bf8581158908ae115842708a908ae01a8243008202a421381130ea600247c2822a848700d402080f30226109c3a980090ba608ae2d683ec83df002401a81430b5a07ae0d68acc83cf16bc3fd41ad9566208453b41a78d02127433f41898396598c47d8d5e82c301142e0875e82bf17fc2d693e2827b183c06f82c8823f3cf405f898e820b1c1441040f3815201144a3809d806e027204fc0352ab5027601a81431252109c003404f94c200d40a183c900663fc201bc04f013e00dc53c8057006a183c04e861518ce199407986472c16481428c870a813b027c01b804f14f2015c30784a5013a3b0c3f59314813b00d40a183fd00ae00241948a6103960fa402287eb0f7238bc1e08a8f086e07c4461859310d500de01b809d1252037c30787df0c75027e04f81090fd6031e607857b0abe497c42c8928813f015c98a8073806a183c039404f849200d40a1804f006e027456d8faf13c20f046b3409d806a183c2bd809d0c2a319c09e8c470ac219340f58bc31226031a04ec57b006e183c3368255182218ec6c3838b2b3a1ff201bc0350c1e30243f7871f006e009c3f1857b04c20bcc17a855a809f00d43078155008a013c039cc972812279a027c2490152045c11c80350286013caef8d3915f1013e0548249022e00d40a1804f2bba499455d404f815209243f590210cda183c2bd8239006a050c1949407127a22bc1f7837d020e057c9c98e88806b00d4054804e806b00d422a404f806a1d4c004804f0c4216b40c44035809e02740398785006a02a404f95330fc207a204fc09d006a192c0548045006601cc02786210186180c04f8041081204148678333023d0476054810982aa011201ac11d009e188403985f50012045c301809d035a2b640f38035151e0c8455a8d3312ae25544a9886b128204242cb95d0821302740f38035151e0c840278621137e01cc56c81090bea06b408e8009022e180c3078785179a2e9449f8b2f1b26)) (q (ReplayFast.packedGroup 6 0x220b1c16300110c1e2f1800885ef132400442ab8bbe0022102c4cb001101fe261800880c71aa439b86fd0a6a1cfc4aa89410b6201b4011820512a62f343e185d925e6255c4738c87113601fc155881e80bb0174031419d88121f22006c00d033905f636d815e800300040be42f3974a0dd20fcc76f03f10b9e926887485bf1eb45ac42d78b12222a168cc7902bd0b263c581308193198c2f040298052032201dc78100750af60158828805b00b440542bb8056201a158c61b0921078e30a81e28483025412042a397d2067a146c5a100110a2e2d5800884e306246fa814284df379410381251e7a0f0c4fa8daf131e265c459881703de0e642d1843501720a9cb09426b87865472007c00f219509a600788f684cb003c63a425b801e0992018c00f00610966007910884ab003c1454183801e060a037c00f00dd093e0078c06848f003ca574245801e5062121c00f287d08ae0078d008423003c8e941ef801e526a0f5c00f1a81077e007945e83a3003c6e541c3801e500a0dfc00f103106ce0078390835b003c541419f801e274a0ccc00f0fed06560078afa8317003c1c74189801e2c020b0c00f0fe5057e0078b06828b003c3fc4143801e2afa09fc00f0b0904f60078adc8277003c2c34131801e2b3a092c00f1531047e0078a6a8213003c3c140df801e19c2063c00f0cd1027e0078af2813b084ca974057801e5162027c109009e39c41d3404f81be015c199871f013a00745af8781009e3cb43fe899f0ac611f46bc82f509de0a6413080170fd2148c1d9856c80af027c06382491ce2013c02b80090ce61cdc0aa89d715ea2a6c30183210f1225bc4bc8c5b18be232c4828817259e044c1ea81170b5e1ffa089c5490a820c848d682030dde224c70281c90396201206fc09f1ce2013c02b80090ce6037c6f2815513ae2abc57a93cd15360f0c3018789235a25bc4b682031166232c59786ef0732475442d40df82aa013c73880c7013e1cdc02b800901be1e1c4b78c5b17e6180c4bc881712da2cbc1248aaf279a0ca41bc88cb23aa08f42a086ef15a2224c9b8811f14aa3da46e340c7813a39c438f8057018e026404a951902260a6434e869f0ef2186c91180c50746222a089ce7100ae002400785b11a81031e007804f0cde1c7c0638113013a015c09290d100ee13a469741258e3e0274958869a8227003c04e804f0e3e145c288866f0d3e1d9415e89a2818f1e0438f82610fd202740638125003a2d7c60e85790226186ca4c953f2b2e073c098869f0a460e941498539031e01e2098c1130ef2027438f850f0d321d9467e89a28227027438f869b1ee6044a092c7810e3e09843f488bd0841044e28789a2818f013c055c00f0cdd02767388057001202ac00781131df61a94738804f00ae049404e812102da015c00485b113ae2abc57a8131018e1e1c8fb854d0a92151c4b7845f0652317c7df8a9b07862012098caaf15a21504063412582261a94738804f023f015c004811f0b624f3208fc1050f1625bc4b6897712f22cbc62a88170b62128c5578af514aa30641fb8603047a0ca467a811d1ba9041600781048227015c00485b102123bec04f816d0d4a39c40278af50226275c02b8009022e099c54d411d919624145a88549059a2f8a08bc78912de316c301862b0642080c10588cb0dde16bc1124113801e042439387591df6027c36986a51ce2013c30087790c3a186c347819102b20efc939818d255a560c68680cf2b2e502a084ce710fc1027e0078e71013d04162d88b0681e709843eb8eda81bf3c5c57a40d586422c52063c1c315e902a644082cd228226e2027c71f0c2a1b3c34d80a91dd6013c9c187ed0fc102ae2d88ade8153185438f86cf0d36015c3c0803b0fda02a40558099240a403c1d340ab8e3e1b3c02786150d3601cc3c0805704c21fa4055920519b102ae3c0871f0fd21b3c02786150d365024039c78116be007414c801704c201ca054c6cf0e3e18543c0869b009e015c05487e90e6a02ac20f83b3074a005c0e784c70a2e12f42bc880323fa063a055c7810e3e02a43f487350d9e185434d804f01aa19343a5949e81531b3c38f86150f0200ec3f680a90d36013c02b800904c20a641748eeb0eca198c3c3896d165e16c43a840a98c2a1c7c367869b1dd6029402786cf0e3e1fb49c140a5801e027e02b809d9efe2c1a039c4c70a2e565c2bc404f8d9e0c72024c00f29dd011619381e480831a74052869a806f1c7415f895080332c2c00c8b0514de4dc454e8321006a25bc62f803701a203dc1a58c591aa500de7f08a6e806b1e240f4403387ce0c1a011c00f004500660078737004500462198d32801f01043c2801103d20064090800f008a170401b8ac480330064020803502861e1400881e900ae2b6c004807307860ff45308d5d0396231c0f889210b1e25ea007c04114c2003c020803500ae00240278de50c1e1fac76191f30f6a2ad45628ad7094a1a945aa4011806a050c1fe804100323524039803502860f0c1fe80410022174c2eb803314c235745cd809c806701040088033008a1efc7c285d90bae174c01a814307fa22a4039800f1bca0f0c44e834b016a3f740908b7b096e40c45628ec9109239f4a5a40118082006456d8073001e00d46f288a923f6050c7ee810700220f0c44e8e730406082c1fe834b016a) (q (ReplayFast.packedGroup 6 0x19e2a185450c0a3d74359819f06a217643e6898f12820dbc11e830900cd0dbe2ec91dc86a3067c38194bb1a4d0a0610a81e9010201140ca86b30c0a21ac4c8901b03d206540078bb10bae176430288cb126a21ac4a18f5d08160b1c4418281050a07746934281858e23343028b851a1211244834081808a065410a86b30d6202041a84031833e0b1c018821f040619e2040c1e90bae17642e98081032a18140cf8403001e406c4c8898f10d6184445989410a8a0dbc140828300610dbe1cc8d09078e23ba1acc3070556005a135c41304d631021a8c1950d4e1ac43598215008a02040f48605033e003c47a84131322263c4cb8e5b1b4e22cc40b836f067e2ebc1ba83510ace14544488219078e07241ac839886a30a0c1a843759d8a1e4a1b7c60511ea2644308889d0826396c4cb86b30d62067c092836f0a2a00a410c83cd02a10dbe302828304060d4611e883881030e4c12d40458c42093c0988195042a1acc35886a5008a0202169c28d2a06002213fd0471d02531418e4269801209a40a392fd0f8d02063dd83c1032a020408f814b027905466c58124829707a43028621033e15f42ad81431af20a3413482ab060e005c1698d69132e380c122881706e610da040c2450396065446481e8808b18841278195042a1acc35886a502960d44022836e8003174c0cf8125189a00042d186ef044901160f485d308161f2c4c78941116e26441038195033e16cc4e88291044a049443085b30c0a02042c8916f008a21aa040c0810d0a09fc37781e702a221aa1b7c3510c42093c0a58207042a07a42e981950d661ac4302819f0d4a0dbc25887c31322263c44e89410d0a16cc3dd89d104a20f040928889050a0c940eb834886df08540f485d30c42093c0ca86b30d621a946b48997102e0dba1b9c1c9038a235a1b7c19f0b661eec10f83c105b20b1a1a8c215001e07a20a5c21503d20d4410a81e90806188412781950d4a22cc0a5867b0b2a1eec1e0839c829708540f484030ba6067c0ca86b10d660dbc3e58991128222dc45986050d0a0a0c2d981e7072e0e540a5814286df22dc45985d30e2a1c5c33b86750b66087c163814d0b3a1dc41d0435988720a04187414b8d621acc112821f0c0a0e641cd867b05020a0c0a6814b0dde0b1c2308487089d0d464c78d58842b188410a89b5049d0d3e2d6806c8683575c35382d1839629a215fc5d500b508560ca81890d4e027a0eac2d114d905e60ca86a90311047629a90fd099e1c04699405d8b5e085201dca8b023a01740278a9700762a4c092878912f2205c4bb892112ea23a47119589135e01b406586fb0e0e1c2454787810236173c2ea87e910ee0b0c1fd886f07ee05e4186873919f2353a0bcc17903a9046e29a8c99023643f40e28340823b01740278a97007604943c48977124225b4597897511d2388c4b7958900da232c08e834f057e2a2a11dc23b091d0afe4d780cb0caa0df211dc8db11c20d8411d82be869f01b402e804f152e00ec54981250f1225dc490897516ca23a47119589135e31c4172870715160c4c29881c503921ea41a0c2c303ab20ac698411d80da00ecac4812500ba013c54b8a930f1225bc4658a8f0f0215045468977124225d45b289af020e047424281d518dd0c4e2c58c9883ab0ddc086411d8af233042e78a8b1ada2962086c78912de232c2a4890512f2205c4b68b2f18b60de411e82cd01822e842d9882a81830de411e809b0239017603687ab00da00ec02e87ed0e6e2a5409289af0f1225bc4ba896d12f222cc5b28b2f102e03043b893050f722a241e0821707fa34fc496823d073210d4377827d11260c3a060c12500761e244b78a9500da258c02e80c1260a2a22060c3931bc9017654a8125152656244d78a971a860eac3c493991a9e25bc4ba896d03aa316c4a08e232a4e2cbc02e8a3117220bbc6c0820d096621b444082c3059a0a140a684010a920cb405a810d0181085e3058015271d04ee3058711178100ee01d875b0f5601b2039c3d9043d00ee0928a97135e01b454585350f1e25d44bb8e2311d22484547803b01961bec6a1834f00e6173c2ff85ad03962a342be8a5880e7185434e869b0f021d2c3f4813b293e01cc10b40cb8a6a1cfc3a180cb0916046c159c5d509ce08562d987a8819714d43a183050566389c25384a109ca48bc189403b824a2a5c545878f12ee24844ba88e91c4614d4036803b0492085425384a101960acc3a184e5245e0c14189cc990baa17442d9805a819701b40928a970f1e25d45b282151ba62a541a786150df60c4c065421580da2a2c0928a970f1e2a3c3c08977124225d47118485091608546a1834f0195085629a89af0e86046c2e78570823714d42ff85af00f9032e01d806d151e1e0437d8d430c2a315c1a0864d042a1dec065811b1d150d0634d878116260d4201dca8b024a2a5c3c78a8f0f0225d44748e230a6a29c401d8341178a117c37d8d430d4a128430a848516261a6c1a8c4eb00861dea1a7c5b1045100ee5388a971cd2389c35286fb1a86185434e803b133a004c0a241118222005a02ec05f00b90006192800080871e040214041803a0102001c6a90005007e2c4801e82d716240b543398b12133219bc58909a10cd62c485ec801316a4004431d8b4a00220b2c1650011056e0ad80088637167c004415d82ba) (ReplayFast.packedGroup 6 0x3c4453743a78e664ad21d2c7b9074731640cc43a19672468a1cec6030e0e2f02074cabb0f7e272c0cc873701d10e5e32681fb1aad039e05a80e6872b17541634193880a064a1bfc979102e168c2ed424b80da1e3c4b7897512da25dc4bc8c5b16ca2cbc62a8817072e128c1ca8af915e229a424093bd0d6204ec35987130b66086412882c3112e101c682810b06fe092c18743979572006c4e643958f1e25d44748535094212a44bb8c55094625e440b89211c463f2c065848b019a1c2408d8d4d139a175427385b32bf2016a1c8c189032a005408f81430dfa34cc4aa895d128224844d48f4c86831e3c4ba89771c4623a462a892109460d0457880cd01962ae21a0cfcb0f1e25bc62d83fd12ee31542518979102e25b459783291a9a18a41a08cf501810d5e1948189032a0ff437e8b68804300841ab82ea871f01e42af818d0f750e3660287bf0332322c167c7b50f720b3c146831d16f23cc21c5c2f705190e260988ac91dbe353a1c3c07f0d410e160ae837b1ec605921bdc2050c361a6a1aac4190e3608fc1aa4377817e3aea1b7c07f2ad90da6658800886870a64395869c866f173c14643318d363dcc03f807885ff02e40ba80d885f7262c3e242bf82ba0c72159c07f051909768b487ce84af0d64146424f8f0e4bd48fb896f12ea082c4a08e230d8d07c60ae8008833706643dc41799432033a06cc1650639023e025825680cb198c72b81ac8067027c33181750c921de430b80ce802b050c0f9803303d201b43528015013e093c0bc815f032a062435686ab00ca255c4af881712ba24846d388e70a6a1bf4305819f1a6a1c4c09d81ad06e6023c0cd80d9024a10f468283d5053d066e0cf837308be12a42ff85b3057d023e12781890d4a005404f803303d205e40af81950d5a1aac0f9806512ae369c0cf871302760dcc036895d124214d415985fe80cb06540c486fd207a09c40d6813d011e403c06c8125031214d40368195033e047c0e580651ba624ec49e8921102e17fc67a85b30b9e17542e8825c80cb1e0406c811f039604940c4806d033e1214245819b040e1eec2b1931107d64ba48a5934500c9036611083310ab5023e3c086fd207a06b40cf845f08ee0364242848b13ba0bec0f88125014217c404741f180aa11dc17f806d033e0cfc0c5819b040e237c3bd91b90c7a09e20cdc9e503e2066c02e42fb8fba02446608107024a0d7c4f2820681b314d406c8dd2855b17fc2c7839a849f00cc0f4806d002a027c3ad8104842b0da41b68221036507ce01981e903a7088c03640a58396440c0f888c70b1e4d62032c53d066e07ca019c0330262029400a809f032a1a9400781d3042a019409e824f04c7182c3df930d0332198c0ba82ad0b9e0d646b48315131e250415c87bb00124c44255826309d21a1446f876504f60bec1df42b982ca1eec30b967f26210ab63318175063a0594131828c80cb00540528033001e04c410384130f7e067c1278b23131e22cc3d686a509ce170c3da87bb03320f0439b8399055a0192127c5c102bd08560ca8f5d0261074e00780a5037f06b43df82451ca105d630c8e9e8173185c23b8646806700540ca80a503a605d40078d07132e205c4ca898f11662644454811f02be027c3df819f0d4a091401982071a7e06b43ee81251d92491467885a3078647547b4882f017208f421a83990cf61ed40cc873700ca0c3c0a184e1111e209c16185d70a1900ce3df824502be027c0cf86a500664c3409281990b463da439b806509a64c4a0bac1d302be1efc35281bf002a02940e98175024a139c0cf873706de08520bac4e702be1efc04f86a50066081c20187b50332093c0ba81812905093e39b819f049e0ae4032424f8806067c39b80651abe0ab493c41d3802a1efc0528195033e1adc35a87af0b8e0894422837b03a508560e587bf06ee06520e9c54d032a027c0cf811f03a604943058d07132221ac9bc880883a71efc0ca87dd035a003c1228ea08267198c0e940a5842a047c09981ad014a07a400a8195033e139c127820708060d0ca0888be8687072c9709331217210dc1e38064849f005404f8215049e0d0c08f80a5032a00cc0af87af03d20dee0e58377848a23221bac3c107ae1eec0af436f87a60f540324343814a1a941a1817903321ed40af43438e6e0854098811f014a07a40e58015032a067c1a188c90572139c2e085c300c90d0e0528244826704cc1a183518b8204c21a1c015013e04cc0bc86630d4a096c12781d3844232ac0e9864e814b01b400a809f014a088e2d68130814b029412d8033049d085610a8131002a027c352825b064204943ee80f90066057c0bc80a502c2088c7df813c844711e4a0d864304461ba2127c321024908562e08133864204940af86a513a2096a071c00f0f85020635686ab04310196032894d0d99019e099808e808b12ac146401580ce1dc40408045032a08540f486b30d6218140cf8245049e0c94193901b1322263c4cb890b1b4e250440b83510686038c01482d9086a10dc12882190e4222245cc8685095e11241b98015189d0d462e1802d0aad093e3528621049e020410389d102490a067778bd5058d019e10a8245008a0a0410a81e9001e02040ca86b300ce175c3e68991131e369c4a091dd03d2150c2a2800f032a067c11e8309110a461c5c28501120d))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc989408b89be076a03ac059003e368c035c0a1063a0a342be90252161016600f812700b201d40358a9d03d2365c5588af70f160f0c4b780a3011501ae09e812701521b4403a8059003e2a3c3c5896f12da317c5e68c0529f2152c051806a815301640a7813c80eb02a403a8ae081530164093801f25b21b443dd83c1199203f41f88e9b05820b2c05485630ab60344169813f040a04dc09c80ed0c3a2d143a78279000e377c1038d57151101d609e805900ea04fc093878b12da2f3407485631af206aa074c01f00ea156407b8c59151e2a8c19180da80b3049c00f80e90da21eec98883eb00b204f2088c15116ee226202cc18d066a2b843c5896d179a0634602805907f61bec7bc819111be04642af8563027e35e427782f505320eb424a80cf0a46044208ccf7901da04620c8c61b09821a6a08cc13f02324094974914b0ab606f46bc84ef05ea0a6424a832e831b01fc004816b870a058c39940e9827a2b8471c816b015a4c4426983c1024e496c00f87ad031a117c6bc828d0b9e3f2c3c58979102e25dc490896d179a25bc62d8ad70c5a317431482b71c8635a4074418da1ee2a3a0b5c15d0182158c2ad80f7027d049e0b5819903221ee43da8b29031a061c2b18d790b4e04f409380228323007c216416b827a066492a80230f1625b45e686350332495416785cf0499053e3c5896d179a2a8c7ea8b22824f1e24333896c81fb06340c385631af20022054cd79251e1a82050d01f051901f60c681870182158a00fc01f02d64dc41f390c10142007c1e083e72356049c0b5819126da01f433993710f1e25e440b896d165e25bc4598c5b00da134c21a8437137e2ad456b8adb15460f2c0e48f831dba0c2c1cd83990432053c054407da6e21e3c4b78c5b00fa327c0c283e301fa339a03ed3710f1e25e440b84d3086a10dc4df8ad915ae2b6c237807c8323007c1f38b6b02d602849b881911e222b820c8c01f235605ac05080f9024e134c1f383c10ac635e414685cf0f1625b45e68c4113b602f4558418f8a5217442ff40e192de25b44bb897911662f3462a8817094610d421b932f02de072c0e480e114b505ae00f83e702d64db405083c12356049c0c7818516221e3c4bb8c55094625e440b892100da072c21e840707fa2a7c64c85d100b9063e26995d30f1e25dc62a84a312f2205c4ba8b65086a10dc0e5807d07020e7452e40a983ba02a20c2c3fd155505ae00f83e716d60f04050816b030a2dac788416b82d6007c8d583e716d60f04050807f051a173c614818482d7007c1f38b6b078202840b591df075105ae050801f07ce46ac26983c10f1625dc62a84a312f2205c4b68bcd12de22cc5b5816b030b477c537416b98821f142ec8411086a10dc0e480e080eb01d42af41358c06043619483fd021904761fd927f16d503060049047063902b60cd8c590f7502661c68022812b0e944e8407585a609fc2ad402183422fc200fc01f004201d49b8822b003e43ac3dd86a501424dc43c7896f18b6117c4e68ad680eb01b49ee80fb21d6061409a81910ac6186c2288c47015a3df404a81cf02d6063a010c01f0f7638bc3688198803f01d43dd936d07de01b4050801f03da4dc4010845f0682077a010c6a526e21e3c4b78c5b11f225b459789751c461e04036833f0ac63f2c06380c10b9e17542e88021036638943968f29106a14d411386fb019a1d140e887e905b60c7c1fd8b15058a05dc377402180aa1e0404c8c471a5a0d74010409980aa06bc04c8095256247f42bc40c18f1e3f2c4b78c5b11f225dc4908db3022a03042718f3e822b2ae45788381193103063c78979102e25dc49089751c46312c4b6896f1a9e2cbc4a080c1023a1bf47a685b3153e164408a40c195560ff419480c081fb117c115401f80ea0fbc9b680fd0f760ccc0f69371188e1e0402a880d018e158c00f81af036607447948226835f08741b1821311d5007e0368099012a1e7c0d7801f0c3d087610e8e1104e507c624c8b5c83db1eec1f780a10f1e25bc62d86a515ae3f2c976822a83570cdca104191827e157a03ac0a100ea1ee43dd81990d4a064462c845f1af206ac0f68b6b0f1625b45e69421180a0cda0f6ce3903e106ae8fb8af680eb1ee403a81988323158c07d83a2830b1eec9ee923729ad049e8d583e70dd611e409380ff81fe158a050c26905b20284717819907de04d4036820707fa096c08f81cb0312050c29a8185078210dc46088c711662484156418584b64f743dd80fb0d4a158c22f880d246e11442af813f0f02311c0c285cf0af202b605681ab199906160c481430a6a17fc0f6891d1152239c0c28378826b0f9c19989d104664f7436f86dd05f2073c07d81b3031e506c1098191026a311c09f42d984d20b621b2cfe102790b669b6824503d20284368811f13a254c43dd825b040e0f046af88c1117e22cc5e6839b25ba051c03f800881430284134d371027907b60c481430a6a3b9469940a1814207a49b6839100d90286050809307de027c0c48195081244344c78941132e205c7a184ab002a1efc12c81990f7210240cf83c107ce10dc16c82070392069c13440a1827a0fbc20481952036265c40b89911cc600540ca809f26e2047c0e5843707821eec62c80fb0ac6117c79f4077847206b203ac6e12a6202840f687bb00ea01dc1b28f668753) (ReplayFast.packedGroup 6 0x36f2045c195002a0ff404f860307860c8c0cf818906ae022c37e823d0146230449a8955105e10d42d18ca720ae1ea2051c8b31282232c17780a2819b0ffc89a401b8022007c000803b00da006c553832307861e2433e896f12da25e45978817154e317c6758323193e031e05881a9016a07e2058c3231166232c2c98d9a80d7180c065870900d502a669986c681470c64aaf401b8022007c6f28001007601b42a680a90ce6013c3c4896f12ea25b44bb8c5b18be22cc5b28b2f12422fcc8b28603119615242a3801b014601b48ea8a9f00d714d4035839d006d02a6008801f1bca000401d8ce10f1225bc62f8bb718be01b42a385490a9a25e440b80a9078633ac1a5820308e2211c67a80ad839235ba054c979102e25d47118c5f22ca250462d806d0a9a2aa40548ce70d4e1bf46cc86c6815301b42a38aab0fda1ee41e091ad0412044a051c3c319d6080c37788850b26097a048c3c30f1616bc1bf40598a8e152497a846f246a1a9c101964d0dde0b3416288cf0baa046c080401b92de317c5db8979102e2aac0c295590b4635740974011800201643c080111246006c2be899b201e023c64484510bd2565c6f6408f8afa1e040488e1d17fe2c4a01bc373006d022e37b8b6723a9006e000930500b20044063801b0f02248c0c481430a6a027c0cf801f007601b402a811f0316072c0458927125e24c45d28921102e0e742d985ff0b5e175414f408b813e180c035962f01161a94051891d190202a40d68239061a023a054c2eb255a1eea051c1cb0a6a067c2d9818f043e00dc1ba8193047e0c144c6408b8c063714315853f0359004600d814300024c140c4809f033e0e4c00f803b00da00540ca82590dfa34cc008895712aa388c1058203064221a445489410dde47543408885050900de2d985ff043e0e5200dc01b00024c1400f878912de316c5f98979102e25dc490897511d2388c02c803b00da2ae457880cb019a02b4054401b803e01640009305007601b401b857d015a1e247e5896f18b62fcc2a680a30036022a056c57d0f02248c0b940a38f1225bc62d8bf312f2205c4bb892112ea2d944748e2318be3f2c0458cc300d6032c1ce870902360dcc2ea80a281171e244bc881712de317c62d8af906422fdc526901512c637242a4811304060f5416681170d62086201bc001260a007c3c4896f18b62fcc4bc881712ee24844b68b2f12ea2d9462f8059007601b40588673006e2af452e8cc30c061bdc04580218baa174401040378f1225bc62d8bf30f0201b43df80370f1225bc62f8c5b198625dc490897516ca0c84301839d0dee01ac1b98313162900de3c48977124231544b68b2f12ea2d944b78c5f18b60b44534832123aa063c2d78603259e02b42ea8301006d006e55d801b049d02c600f800100764c143c4896f00da316c5f983210496117c2d981170d4a036a054cab915e2271c1c08115031e17542d780a38b660a7a045c1cb011617fc638873b0a3902863c5896f18be316c66188b70642232c48285af0b6616442c9822503ce234c10181011a99022e19081cb0b6617fc03884d509f6154a03dc321007501d63c5896f1f963ed2010c78b12ea2d944b78321120a2c542a4823b0041016602c813c80d71aec458405995ae007c00093050f1225bc02c8c5b00762fcc3c48977124225b4597897516ca25bc62f8c5b00da2ad456d85af1932330c190839d23aa0dca02cc01f00024c143c48977124225d44748e2312de317c62d8979072600ec0368adb0baa17444df8ab515ae330c25280cb10ee4c0c3848883058a0a2419089051196152437781a1040620e201ac5cf151e2a8c18e8403052d006692a81990da21eec0c693108003007c02c800100322a740f48d9715622bdc01183c3006a25bc4bb867d18be248467591650146276c54e854d0f5a01d40358a6f0b9e072c06e808a8033000400c80a10a9a007c2e98207080604941e18c41022204ac4c8899713ea22a42d988170162039c417807a814338e400c40759fc2403c6bc82d28033007c02c806b0b9e00046f28b6b00ea049410383c31e7a2e6c4c8811f113a3b547f0400180b2007c3d680a100022a740548018806f173c2ea8579090a195c1728036815307a456181cb0f1625dc490818f12da2cbc4b78c5f15ee276c190916523aa16bc05480ad80e20abc34940a98baa0b1c2d9821e8003016400f80a101c602a404f80ad0afa0484092925503321b4412292dd0642263c00084d326220e3c1498603203a37240d681fb0205000609292dd132e205c1908991113a06a42a686030001038e050801f0a9a02a404f825901c60484092824525ba0c844c88997113a205c0d485af0001038e05080a9015b007c0928143023e072c2e9819f048a4b7419089f502162e6c4c88995132e0f4c44e88a91242205c864807108763b7416140a997d631042e980a180b2007c2a687ad00d6173c1838359014202a457f8a9d03d2276c00c8af70f16072c4b7897718b62484526808b02fe060420740a980b2007c035830706b202842e787ad00ea067c0a18125013e00540ca825901c626444ca8e6310a6248405680a9023d02b600f81251fc2403c07b845f015a18bc1e093110416134c0a540a98a9a072c2ff80a9025a03440bf85630116117c105862e8153127c79f40a1a4aa0a640cc83a70da2)) (q (ReplayFast.packedGroup 6 0x66492a40318146027c05280010262062400d81990046173c2e985d70bb238bc0928031040e0acc15f93110036066477c40318c06100c5918323078626444c7899310d6398c44e8da71166388c2a185452c5e31b41cc905705ba00c2052c0a303121c1401140a38332006c7f680231c82008c382802300023b8400d878912de316c5f98979102e25b45e6819915e2028c79e92551555028e38d87190bb21f041fb84fc81270a8c4d7401b813200540c48023012606640ca801b0146264c711898f1322369c00081310c16067c12289bd0c1634cc1368dd303c23b1417640a396464c34103401b813206540118093002a00040988189033e027c805826d003626444c98e631b4e388c79f8dd309f2223427f88da8037008c00d8099a7b2008a04ac3e70129024619183c3228a33aa047c51504310176193802d1bf218b2021c6a518b218a40b6802c806f293410c40359a7e06b200fc43b259610da00dd4e7003100461f383331a4a0d9c1c18010803309143e24011850e37648c2400180ba006c00f8125003201b4000875b0312004401a8207006e15f43c089130c2a311c36b90eb1fc23324076838f00864394a84405d803604f201ac6150dae04f43c084bb08ee0ac429e863321d6130498840118036050c00080190eb60624036801f024a00540ca8035040e182c37e8d3312aa22cc4a080110b66017201bc3fd028614d4052811e806b0064036801b00021d6c1c8813d0afa0cea00cc01b03d2007c0928001006a1b5c7f686150332006410383230786100c01b8d59131e22cc1cc827b0d421a74641874f0172191c23c8338806f007c00d81250032081c1e18323000200d47f681990c2a1b5c0f490eb199203fc23b813d006e06b42018d3f037e01c645386fb1166412a01bc6150dae198c064909502ea056cb05831d1dd64d0c1ac4019800200d47f681990c2a1b5c00d81e9003e049400c83210dc606b4331864708f25a1201ac01b03d2007c0928015032a00d410383230806003c591860b1d9228344c8886b028e12ac2cd8008806b006c0f48195006e006c00f8035024900de00d81e900024c340cc800f002a065430586e1006e3b044c789410cfe007c0928663017205d405781e91d82265c40b8991115222740cf8245248a168c190823d0352079201bc0010036003c09e8195003e04941318035a80206b200dc037003e00d401d800101221854038878912de25b44bc8b2f102e026400d808f078619f401d8c5f19d601b41fe80c6811f1854623878912de317c5db8977124225d44748e230dae01b454f80cb0df61a7434d874b03ea43942e78c990396036c0478a5a80371e244b78c5f176e25e440b88b3009e01b455183c319d6004406681fb212a004c06f845f04922ad43c48979102e25d4474806d0a6a12a4250848b0036259204cc31f188e152a048c037003e00d401d806d0a9a01c43c4896f12ea25dc62f8e2311d224845db809101322aec30583fd016102661e183230cfa1e244b788b30022317c5db8979102e25dc490897511d2388c06587070dfa21dc00d8f75108644da048ca9f15521bf40654071803e00d401d803700da00042a6875b00e1022e1fe809080e3273c5558185012100de000801f006a00ec04c8001003e00d401d80a3260a0e4c01b86a5136e2af455d878b1b4a182c5ae896f12ea14cc4a08e2316ca13e40458b3e806f4c343d986ed0d4a4c14056878106be03dc2b1900f204a270418f803b228e1e2c4b78c5f0ac603448078c8d056a25dc62a84a3124225b4597897516ca388c03691d500e214d429585af006d01c6807856323aa128c0688c5f260a00ec57c8a6905a204ec06e88ad058601c207bc4770c7203a646f8c4681bb00ec074806c815b2b6c9168ad88133185436b87bb07824c4423c856301a20e5a045c6a5182e1a040b6918700fb220410c403581ba0264000808b0dc21cdc00f854d006a38e44ed8ac315624b246cb83c30492198c0ba87870cfa02e4057896f12ea25e462f88b3120a2d9440b8ceb002207ec84a8aff12c6085c09d82c5010e21141848897015a08048cc403581ba0264000808b0dc2007c31087bb078233243c4896f12ea25e401a8c5f11662d9440b8ac315624b246cb8ceb105e092433180db03f6425403e80c115fe01e40a3821702760a941cf82c503ae486a01ac01f01ba000404586e10f7600d466487b512da2f3459780f70b9e0c1c1ac82ab1e7a5084399853b0c2a0ba43b2866314e637945b58b5081ef33241e0831d051a061c8728d710af215cc3ba857d01922dac00391df14b500d63c5896f12da22cc5e680351e7a2a8a074c3210b16258a071c3250435037604c800101161b84051c7bb262211e419080da8133007c54e8099151240a404c80010116007c37087bb07822a7454484030f1e477c4b68a59179a12fc2e78a8f063a0a342be8fe128ba06c487285728133007c1a3801f0032390c5e88a9c8117000401181991fda4c34045840317d60262045caa915561bfc70a8c5d0b9e0b3a02ec19f002a065437e81a68037072c02e843c80230534b1840018036007c000803b0022081c1e1809f00da0ff4051808b027a3a3c48980dd114e230495c8d5d020e047c660857d0aea124a06ec20707fa180c1e183231166232c2c981ee8147007c3f687b91992356c73f813d0f02) (q (ReplayFast.packedGroup 6 0x2cbc59a91d5006b31043c58979102e0192018c6150da238bc0f18f2f00fe54c2012c025013e000409881e9001a19cc1228031024a0c8401a8037040e0f0c3e3826b1322263c4cb889d1166205c3018dcf1cfa06a474c89bd1c8d00de00d800d0da20634006957b003500d60128031024a0c84122809f000204c40f4819f001a006c39b85cf0bae17643018037040e1d5c1e18035116a230c4c88399086a2c8c17082a710ca1f6a01bc6d102d60c72018c025048a07a400d800d0da200c4103803700fe1eec1e080510f8e0da44c740518b9e0aca01bc6d12a6100d6454886b0e062c9a019c6030f1625b45e6897516ca25bc62d8d1900ee0b1427e80e3041621e2012c00d0ce6006c39b80010f5a00cc4ed8ad315ee1e2c4b68979165e205c301803516d62ac41fb8b271a7e08f402180250b7e00da021c1c9078e10da01bc2bb0ffe375201ac9db0ce61cdc3d68031153a0c843c5896f18b6317c96785c30c0626f43cd84e70ffd00ce00d87370002010c0288b6b006637943c5896d165e2f344b78093196e3bbc5ea8035006e232c381837880ef180c3c5896d179a25bc97982a9162a159c16340658bae176404388970bf2007a028c00d00361e2c4b68bcd08121b443e287c70df6173c1bd801d01b1010e3c3896d179a310400d800d0da2173c1599530806f19445fe892c806b2a9c4d9878b12da25e41aa8bcd102e028c1404033859210244b7896d12f22f34597881715424aac79e8d3f082a105c28580d705860252018c6d113a100360188001026216b4018801b001a1b84310824500a226444c7889d115222cc01b820704b600d409280070786366c40a83490696051c08381fb01a200ca01ac031032a07a4000813100a2264401b825b040e003400d8da700ca265c40b88a9131e091437080350e6e09241108cab001e18043bc88cb0086119c6a34037801a006c018819503d201444c88da700ca22a444e8037024a213c03b86e1011d014601881e9001e0062018c0310f1625b45e6805125ba2bfa028c031000246cc262403180622bfc00d873708121e2c4b7896d12f22f34597881700a22aa465b8bd51dde0ca477880d705862cd404ac1cb111e007a028c03100362bfc204878b12de317c0068037152a0c8404a8b3514fd00c63058031001a006c8d989db0f16014454e80a5004a2ac2052c78b12da2cbc19091d512ea2d944b78c5f13b602545438b3517ae34d4203871109f902563708663011f05d415c87bb0782373c060900c80a31e2c4b68b2f001a2b84028801b0dc20d644e88ab112ce24b43318221062a08bc139873100a901463c5896d165e25bc459801b001a1b8401b8ab112ce2dac1948663195608840ba831d0c2e051c062856b073500de00d800d0dc22742018c001006e2b4a006c00d000204c42d6800d03d2003c04f8195000207cc0188001026215143b881e9033e006c39b8245003206fc5d78991131e265c73188a91282205c44d8043024201440928cf1248a475411e85671092224408781c5003d014619f80af040e09f414187931741010e3b8819f023e072c6d691d5003e08f42b38890806300340f4800f04b200c409281e91c620062018c001001a07a40f9819504b2003c0f480191322263c4358941063e096c44d83e704f60ef40ae8094801b1e1c00080a515a616b44b78001014a2b4c57b8aff13b6170c0068a9d18b600c45268be10c0a0aa4066400d8002029456980430b8625e440b896d165e25bc62d8af715fe276c00d8d1b001a2ac40288b6b164e0fdc11e808e80a325bc3029542801b25bc62d8ad315ee346c19f85c312f2205c4ba8b650c0a276c39b87ad0726003409d8cd7052a1acc06e86f50162085c1b9400d872625bc62d8ad315ee346c2e1897516ca250430289db0e6e01440e281cb14de02bc5438fa127220864161888111b21c440068bcb050a14045c24051872625bc62d8ad315ee346c19f89771242170c4bc881712ea2d9430289db0f5a17fc06380b105fa0142021c0a515ee25bc5f08c5b00022b4c57f860513b6010c54e82a90b86293401880cd8a2a232c193802d0aae0d149de4043814a2bfc4b78c5b00022b4c57b8d1b12da2cbc4ed801b008615140668ab101b64ae405e81a3021e073442440db814a2bfc000801b008625bc62d8ad315ee346c30289db0396031c06d8a870b8603762a2854312ea2d944b78c5b04321a5c46c85151746003206dc001014a2bfc57b81cb0036010c066896f18b62b4c68d873704922ac44bc881712ea2d944ed8b6b0e2602f400f81cd112103363b88af712ea2d944b7860500022b4c4ed801b0e6e033453780af1bc22a1c2838b350472064c08e856704f607fc41e40cd87260cfc56987ad15ee072c063896f18b6346c4bc881712ea2d944ed87130b8602c410f8249166a19ac6f040c792f2205c4b78c5b018d02c637a825126c9010e5698aff15ee18144b788cb18b626f43098329156202c453780af150e3e8402140b192f2205c4b78c5b0c0a072c05880c78d6613745d040b198b6010e02189d0815f0e0c99d40a5814a3682056cd0715dd029600080371c82050491587c10bb2175c3c5871b12f20b1c40b80a387ee13fa01bd2031c8100c668d80368037066400d8fed0146000409885ad0062028c00d86730332008c71780a5040e100c13740a58036) (ReplayFast.packedGroup 6 0x4301812502be067c1038323017e0f3c49a898f1a324bc420b82c5010e0b1c422888900d601643d88255175a26144bf914110d62ee4a11817126f101662e3805880d700040af8125040e0f3c0cf85c700b21ec412a8bad130a034c1058e6305cd016636287b6802f000400b8af502aa000400b8af515262bdc4e380310f1100863c48c5d12de16347ca40178002005c01d806d00421e244b7897512ee316c71188e916ca24845f98059160658bc0358ac080b3055400b40218002005c02787370c0600ec036878912de25d44bc8c5b18be2d9440b8bf30b622bf4a6a8a4d0ee200841ea81c9042e0d2421e8209040601641874021800201b43c48603009e53543b8896f18b62bf4526897516ca25b408b86b1044a1bbc101823d1d8a19dc41b40178002005c3c4896f18b62fcc4b68bcd12ea2d9434680230c06346477782771826097200bc001003615343c4896f18b6304c5f9802116162a7405f85c70b8a0e8455885b1006e002418e820505ee237c0478359002e20040dd83f502f1023e000896f161602fc55883d705320efc1fd85da804300043c4896d179a25d45b2896f1826316c301802115360194030ceef00bf171c1e840218e6e0084047878912da2f344ba8b6525e2180c68c8eef0586223c16388f1058a25e440b896f18be316c02f806107aa072470282091b8a2efc1a486c901c61104483408f8f1225b45e6897516ca4bc43018d191dde0b1c4218979102e25bc62f8c5b0a9a023c1e9820b259e30cc685832721224b82047c78912da2f344ba8b6525e2180c68c8eef058e25bc62d94f5043d00b600094f7203600b2010c737011e1e244b78c5f00ea0824010408f8f1225bc609860318b601944b68bcd12ea2d9462583d1081a05ea03dc6d3031901d63c4896d179a25d45b292f112de52ac3018c5b182601944bc881700ea05bc20694bd00ef1ef400f40758c06346497883d1010e0f6c44b95ce80cb1b143d882b50c5501763c4896d179a0cf42de821880b31bbc4494033843207944408148805b000455794f7012100a63b08eeb0d3500860bf893880370004010801b03a6084200dc0010042006c5468ac915a24dfc566401b8002006c4e38af515261e242db8c4b10fa1d8a00dc021005201b401d85b700021e244b78c5b00da1504581962f003500a6000868d0f1225bc4ba896d1896316c5b28bcd17e600949bf8c1322d200b4582402580024f6a010c00100ae00040128ad115922a344dd878b004225bc4b68c4b009e304c5e68ad322d217142e3821f1dde05ec205876b18fa0b1a012c0012b32000402e878b12de0094036804f0a8216c41168fb4804b1e2c4b78c5f1826017401280010f1625b45e689d716164af47778032804b45a402c9555004a00a202cc78b12de1dbc3b88058804b182430385c9004901760008bde80b3316c5f08c130552232c8b485cb00b901461ef8b4a806f057477d816a8063312c43e402d8c0652ac68c879680531e344b782a90f0e25bc609916918b6172c95982190a2a2c54193802d23ca3532010c00115a20f5c0c14013851a081406c401186b200361c5831d02c6005a000c0010041001610f825103260b1c4398379046a083a000c00100261d6c0024001800a01b42d68001159a0034002803b0f1625bc62f80292aaa25e440b8977124225b4597897516ca23a471180130c4201b40188acb0dae185401b867d0daa025c00883fd06862a82008c06d158a025c3c0826107f61fa437d8010806f004c000800500da003401d86210f1625bc4ba8e2316ca00a462f955500622b2c1e090ea80632b344b190150dfa51c42a484f91d8a16bc0914029801a01ec002401380260086002806d0002088a00dc78b12de16e462d80291a6e2c54193802d02a5004e00680050002004c027803b00da024c2d6878b12ee24844ba8b6511d2388c4b78c5f18b62b2476f8acd003601ac01080a080531dbc3c5896f18be16d48b28d370c0e009601481970699004e002806d00021efc006803b004a16b4009402596ea01d2009c00d000a00ec036800113762b2c56480250f16022c4ba89771542388c490801300b22b32012cacb1592181406a401b84160f4c6e7400d800a01b4000800d0445004e3f68726801b001403685ad000200140068025009e185403689bb159a1e244ba896d12ee388c4748b2f1242006c1338aa107fa24b48ac8221002610bc559845f094219540654025800a01b42d6800d000a1d6c000806d13762b2c566878b12ea25dc71188e912421bf4008c0cb15650036002806d000200440128005001a01b400085ad009e0cfc03689bb159a04d45504025800a01b40008011004a0d3c00240258036274435283e7001a38bc000800500da16bc2d9804f0f0e25e440b896d165e25d45b28e2312de316c56689bb066608cc2c1833f0f0203cc77e87e9002e0fec27b817707121bdc1fb85e50575006e0008ac4801b00349b68004801b00140368001001a00462d68ac8801b001403685ad00020014036833f05e21e1c4ba8b6513762b2c30292f503f600340868aa0801b27440008acb1cf60044aab4005800a000411180050002131471c8005801a009400d8001006e00c4028812503d2081c032800480a3000400d800d004a00dc0188051000e019633192da80a337945b5801b0e6e2ac43c5896d179a)))) (q (q (ReplayFast.packedGroup 6 0x1d8c5438de10c060ca42e285c7208634d45a8821f0a121d52028c78912de316c5f9896d165e2f344ba8b6500a230bc53e40519826005e7838016808b1e244b78c5b17e625b45e6897516ca2ac45398aa72086018201fc0df011e029404b80f30c060ca41aa878912de25b44598bcd165e30143e28bd52036105c0448fdd010e0a8406b825311122184222803f2282353201ec249007616c400283c916d61e244b78c1326e247e427380e08077052c4d98ab1154e1cdc03a4035867e001601a800100a202840028051015e00d401d878b12ea2d94190806d12de24144a080df00b20f0c1e983d5011e011409f80dd007a3b142a481e5059a020408c405980a200d401d8321000a1e2c4b68b2f23aa25d45b280df0cfa1b540518059027e048c01e8ec5016e209a02cc051006a00ec190878b12da2cbc8ea806d12de24144598c5f01be19cc022808f0292038c04880b5047a029a028c15500690116002801b81a6006a01ec97516ca00d401d8005027e048c08e865329a900d60028023006a03640cf8125048606243828245033a20243e280d10aa22e6c0988365023d00d60028023008a01443c58093189600d401e4051800a01260978028808b001413a8bd3152d00f6002929102f500d65e98dd7034a1e2c4b78c1312da2f349628034801b173c0064035a22e171c90382c70b8a087a018c06d015e037c43b85af043d00b611e8ec506fa042c43b402997a602ba00bc5c70a4d00160028001000a01b400b85b10141005e002803b009e01b400b8781005200b406f80dd019a182c3c594d512de1dc42a085490a8e317c062818b0116023c1af8055014616bc2d98031006a025411c82bd180100d633182ea806307ec04684770c7a03a2014c0050f0200ec027806d006200b406e80950642182c11c878d29aa25d44b6854116ca2cbc0628029276900c6002803b009e01b400b802d01ba182c0188d2b018900c62be900f08f211dca318058805b0554002402986fa12140838cc0800f304c5e68817000e47e2006c941008a19fa003cf69203622aa002c029000a03640cf8125001a07a2002c005024e1cdc00b8621000a00a400385c1025e0442014c00500ae00140938737002e001431080070b821cdc124878b12da2f3495e812f0069001e3c58979102e25b45e6896f18be304c54680c513762c7c2e392f307ae00f495e8eef0b8a0b0c455884108f60adc0e58d8e800b005c00280d9033e04940f48007001b0c440d6400783d2001c103813d01b607a406c800d002a003c58f897f179a0062006c6630d9e440405c84790051001e06c80bf131e0122002c0170e6e00b400380a5153a1e342e385c5014a25bc6098b1f12da2cbc4ba8b6518be2a1c1eb89db0c422b0c190863102ae1b540fe88ab02760012003c02d000e00c400b878901b625b45e6800d00a2341c06e405192da2f346258c41012601444b78c130b8a25b45e6897516ca182c387901b0cae09d4a0385c7198a0b8c311405190fa2a52006c0270df61c8c3e185cf0ba60032018c08f0a5e1662016c02d151e00b43c5896f18be304c00b86630062029405f83d7163e2ac42d886a505fe05d405c844302ca002428c85ef100206ec09580ce806300b401880a0809b1024867402d81b6005c331802d153a03543c3896d179a01340378d0722022a52026c0d5151214bc026402d802e036c3318051014a1e1c4b7896d18be22cc5e692f3257a3bbc0438889005a04bc683808501ba1b3c0604051802e153431087370062276c561878706420f5c8d6805112ea260415b85c516ca087c1bf88ab0276064a037c47908ee00a406086f10b6201ba060c47908ee00a43319627062e01e471c806e8053237c33186150d9e00a406481750e660564078890080631e2c1518030810b4404a5c80dc80df057406040598cc61bc4064817503710006000806c80371e046748525183a2ffc0374017802e03640aa80170036040a024ceef01b2067c19180bf1646100c79e88a71182142c8818085016a12da00dc01701b2090c0f48125013e006c2a680590726039c00a8195001e012458f8bad162e2e345c5898512fe080c6d38bcd25e2135c6b440e781b2090c092819f0a9a04144c8898f132e22744548c13102e45a42e285c70522211c12281511aba039a082c73703d203649798eef020a463458f8bad130a26241058da7102e4bc4161888f061e091490e410583d203640cf81050b9e174c0a7c0370639041636186c525e60dc42e3821880b3049406c820700b21c3c1bb4001800204120a6c00103a9052e0008cae80af000402b414980024f32024c0010091051e00082d6828b0004181413f80022fd209cc00110a904de000817c826b000452a412f80023192095c0011431049e000919e82470004a6d411d800251ca08dc00104590466000828e80df000403741178002452208ac0012a75044e000956682230004123410f80024f42086c00121e9040e000821082030004a5640ff8002503207ec001287103de00081ea81e70004a7b40ed8002070a071c0011831037e00089d681bb000457e40db8002058206cc00102bd03560008a9a81a700040a240cd800229b2062c00115a102be0008b02814b000458540a380022b02050c00115bd025e0008af4812b0004542408f80022aba035cd691022263c8c3918080b3) (ReplayFast.packedGroup 6 0x23604085b1011900867e58af715de3f24010408d9f9601842a682490f1625bc4b68c5b179a2fcc04580ad0ec5022e60987b10302316c315806529ea023c14890ad03b2232a040c0070b62005a030c0610d722b5c0308737018602046218a4880c3030c030804f15b60206003801b809e006a03cc07515ad01862d880c3049200a45788a49139e01d2014c007001200fc046807b006e020c03c83b900de581a00bc03f00f600dc041879f0021002606b800700c2009c0588009002e026c3c08028802f0024058878912ea2d9406780c50a8202d403080af000e00fc00b803d0126022c051808101a2037409181f1197902d605880a101621a9404980cf00120184003878901aa1e0404dc03f195203b2014c0b1025e02940048028812701840588007007e005c01e80b7016a02e4326808b018a117ca4f847501a2024c65e82410a82095c0504061816200243c4896d179a25e440b8061012a02f405789751c4639a408b86fb014202c400480af061a001c04d805d01a6149204dc06d014a04bc62085fb0875018606b80bd019e092400480b10f1225e440b897516ca388c4b6896f012e02bc06f8027018a150462d8603194e2e844e68d93137a1194195849b06c221cc0c9809b00c102f605e80d78162028205ec0b1012e180c00480b10f12033c01380c50a8202bc04b86bd0d7625bc5f0896d01be04844de8d93065616e405e40d592da2f34058805c819f002405880af00da02940978bd281972b4c0018aca817f076404740b18b6202c4004806d00461e2c4b68bcd2ca102c62d8800900da008c3c48971000e02c405f805300d2002403680230f1225b45e68cad0b9e004a05fc02701620024003803f002e02fc01e80b5078202e404589810d4a043c32686a9293e11d4a768a25012502c62d88027001201b4018c5c1022900260188009014100d601a80b0800b04cc00240c9842a001204ec09d000903066528004817f071c00240bd806a039205cc1f7000902de3ee8004816b595c00240ab8ed20012053c36b0009024e07580048123326c002408f806a0aea034c069000902367fc80048117351c0024089a8360012043c1d10009021601a86f4810749cc0024081a2e2001203bcc37000901be07d800480c300d4106404d86da001201fc333000900f61108004802f0e0c0024009806200240368027002d00c60aa8009809a002401f8004801300140038333001200f4026878f12da2f344ba8b6500c2036c052812f02021f1430a86fb006101360268ae1004e049a033c0050666185402980690c7d013671c804c80c3001436786f107ca057407a81672309013600280610012001c3c3896d021238a4026406180121e244b68bcd01b6009c20487c50df601842e0920280c31b3c30a8030807b00141c1822103ee00f2004c0350012018406280970f1225e440b80a501be001c1c9812f0b8616642df83f70de90186002800926e2028202ec0a5025e301202cc5b70b7626ec53b8ac92b4608dc02e40098b620164004805f024d0026002800700b20ccc00280ab01f2036c9b8822b021235e43bd828d00124a3c94a81b50bde144c60d405f8b821e1c4b78c5b17e625b45e6897516ca29dc5648eef2b46017a02cc061014a01640978f1080c316c402cc059014a001c097878b12da2f3462087c50b9e053c0864059849201847588059006a030c3c3898112de25b462d8b2f07b60f649fd8113081205dc30292a329ea0aea02cc00700860156002803700b1010e002878712da2f3400380370666015464d879f186e0fec61d84290f8a0a2c0db86fb008501860028383000e0ccc8d783c124e601ec061898080871a64102869100860cc202cc29b1232187493986d3070d0156002878712de304c00383c124e601ec16f405180ce0012022c00513021cf46a7404381de0012018c69b0d3a01fc17b853b2705009e9b88004800f009c022800700a2023c0668135015e1e3c4bc881712ee24844ba88e91c46037c0368149010610dc02183c50062032c051405180a2009c07b4051800a009c022813500a2088433180550f1e25b44bc8b2f102e05241a980e280a3009c02281350492001c02780dd0e6e01b404b878b12ea25e42d780c716ca205c04780df02921c4c0218076808b0014013800700da00fe0509371028d00f69bd8004804f0554003c027014a03cc0148005004e029400380f7194a00ee0868e40804f009c01d89db15621c34582403b804e2dac003862117a62aac4e7803a804f00f40138eb0807b0014003802715622dac1948d21166a29bc3ee8a86804f2dac06d80070c421e244b68bcd0f8a1bec0138411028200ea00bc5ad0189001e00380a1002e2ac457b878912de316c30194f50792276c2d880bc802f005c55389c729f200ee5e9878912de25b44bc803b18262f3440b91f920363da427388aa8077100ca5e4007807a00fc5b5803b15ee2a9c4e38006807700fc5b5803d00762b4c558860307920ca42db878912de25b44bc94bd18b6304c45989bd165e205c0328d1307320e6cb098f82807700fc00bc03b0f1225bc4ba896d18b6304c5b28bcd17e6005a01dcb6b136600ec3c495a30bd625bc4ba896d297a2d945e6920f07a1001e5648bd30f1225bc4b68979297a1724003403d807e00f42d8878912de316c5f9896d165e25d45b2804500a2)) (q (ReplayFast.packedGroup 6 0x9c2000c00300021a9430a803d0c9a117c0a180b7023e002c0018009000e072c29a86bf0d8207a412287050f8a26444ca899711ce248440b84a90a0a4324b3185c700b5002e005806c800300140018001020500260028003031100160038155000e16c4001813d000e000c1a8800303d200240068011001e065400281ad285e0062006c003040e0034003800303d2081c20183c90012185436780c1035a096c69f823900e236b2005c5b1000d0026001813d000e16c400380030026047c00d81ad013e07a411b95a300160e4c00b8003000e002404f860303d2065400a800f003a0d6c2ec818100d6171403e401d800607a40078015032a027c30180070012171c2e28251043e222416385d700d5006e00385b100060924009811f0396002c04f86030e6e091400b8003000e00240f48195002a003c464901b03020f644c789970b8a09444a08817112e1a0421d82d5003d004e0018007004e0d42005c0030016015a006c003000e07a400a800f1cc1002e00181e9013e002c00180070012047c103840304b6476c01788c3117e139c36285c711522f3410f91d50501002e001802702790026001819e800f0364001c00d000603141a7800a80070034003800b0006002401f80a1188e004c05580c88027000c003808308f2002c01f8c470156158a006c1550017002c00980090016033400680c50f1a25e440b897718aa25b45978bcd12ea2d944b78be1014a037c0018007007e04bc95e8d07188200a43e28bd5058a0b1c06e86fb0c2a08a40608041003a02541188b350bd6011c3b7832d0072041c179829d087e337a006c00b014a012400580a5000600240038005036600340038005012a08e4004822900a601a40a681fb00a2029a006c0dd13920402005c78912da2f34005800d2b7a0034005878912ea2d94711896f1282304c003839313b6524457f8b0516b61ec459f889b1e9a4b040c0918709b201f2006c00b00460034005878912da2f342e98cac801b002c3c48979102e25dc490896d179a000c0038cad0b9e006c0108e0d0019008630a807f0db20dbc512828b0972059200dc00914d2273c021400d810600fc03b83b702ba530a005c00d0042002c57089bf15b21e244b68bcd0036172c4ba8b650c16406c68c840d00550086006878912f2205c4bb8c5512ea2d944b7894100060024010802513b629bc57f860b0b961c4c4de802900561c445e58ec50a0212344f9867e80570b0c16388fd1302172403940298012001c01f81c1080e22b40148436804b1e244bc881712ee248462a896d179a00242518043004900a61e080d1019100960048d0714cd008600385b700231b3c30a8b3100210036005878912da2f340068ad308125322006c78912ee31540018009000e00140d9800d14de2a1c56182650396012c0fd812d01a2029a006c0090f1225dc62a84a312f2205c490896d179a25d45b2804314ce395c52b4005807a198c00281690de201bc044400b8006001c06080810212019a001c003001603141a7800c8037102c81f400d80060034009c12f026d003639b8003014a002c06280090f1a25dc490896d179a04d46308eef12f2205c4ba8b6512de316c04b80df25e20b0c447800d012a170c2df821925c225f2006c249025e007a005c003001600940068003012e002c012806d015e1e244ba8e2312de250462d854d01be037407e813f01fe13e4054400d800e006c050400b8006002c08d80dd012e002400681350f0e004c0638975012a2d9469a87110012000c06685af01be001c1c985b3043e02140c991de8027000c003800b001a0374004878912f2205c1248737012e037c1c981350b5e031c2d98034801b000c005806d00760292005c0030f1225b45e6804f00ba001c014801280070554001800d006e00340188fcb0186000c0048007007e0e4c2a680210f1a26046a7896f12ea25b42dd85bd07820f640fd802b18b625045b28bcd044a013431488d301a200b45438a6f15fe07fc9c886ef0066338400580bb025211b2006c00700623f2c0618003001200fc3c6896f12da2f3400681b3008900367e580c315ee2bbc7e4800d1ad100c6018878712de25b44bb897918b62f34490881717e6002409c80230087072c777847b18c24af4059403780b21e52018c031024e00c4001805e8063001c00185b1002500b65ca83d0802700fc03d80370106024440d8086800705540098249005a030c7e580310e6e032c0018789122a353c1ed83d912de25b42e4808f18b6076427a8d92806300b47e580c3002609243c5896f12da316c6098bcd17e61ec40458043030213d42e480651a9e02fc58a402d805a004c018402d8026092439b802d0f1625bc62d8bf30b6e010e5698075159100b6003801300aa010c093401380f201b40098061049200b47e5878b12de25b462d8c1312822b5c2de85bb0c56019404781d903ae364c2c8868315b100b603c801300c209240278ad70f1625bc62d8bf312da25d45b28c130c0601b42de85bb165e00243158065011e087c0ec8a61005a2b6a045c0ad15ed01e600981450026092439b878b12de316c5f9807915c1004e0aa808d00260262001caf115ee000c5774013811a004c5788c4315ed004e030878912de316c5f9854d0b62304c3d883c1000e092401f801101161e7c14c860116e21a8c04e831b0025) (q (ReplayFast.packedGroup 1 0x1c0018001032a018c0a140018002001c001814302aa000c00481e9048a1c1417d40018002001c0aa8009000a000c0d6830d03d2091438288ed12a6) (ReplayFast.packedGroup 0 0x1c00183510012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465319 : (runProg 6 (evenMask 217) (s2465319,get4 s2465319 0) p2465319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465319 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3320,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z850,(R Z3960 u43 43),Z850,Z850⟩,(R u32 Z1537 32),Z2488⟩,⟨⟨(R u7 Z295 7),Z3517,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4044,Z1019,Z1019⟩,Z1744,(R Z2722 u61 61)⟩,⟨⟨Z471,Z3701,Z471,Z471⟩,⟨(R u32 Z1168 32),Z4162,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1971 7),Z2809⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3874,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R u27 Z1348 27) u59 59),Z2265,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3355,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3980,Z886,Z886⟩,(R (R Z1581 u91 91) u96 96),Z2541⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3569,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z4079,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨Z527,Z3762,Z527,Z527⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2004 71),Z2835⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z4002,Z925,Z925⟩,(R u1 Z1644 1),Z2580⟩,⟨⟨Z391,Z3615,Z391,Z391⟩,⟨(R u70 Z1091 70),(R Z4111 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1884,Z2768⟩,⟨⟨Z577,Z3803,Z577,Z577⟩,Z1274,(R u57 Z2070 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u32 Z745 32),(R Z3920 u43 43),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,(R u48 (R u46 Z2341 46) 48),Z3231⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3446,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,(R Z4022 u43 43),Z986,Z986⟩,Z1696,Z2684⟩,⟨⟨Z437,Z3651,Z437,Z437⟩,⟨(R u7 Z1126 7),(R Z4131 u43 43),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1921 6),Z2790⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,Z1307,(R (R Z2167 u105 105) u122 122),Z2906⟩,⟨⟨(R u1 Z809 1),Z3940,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1506,Z2420,(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3326,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3966,Z860,Z860⟩,(R u32 (R u27 Z1541 27) 32),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z4049,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u51 Z1749 51),Z2729⟩,⟨⟨(R u27 Z477 27),Z3708,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1176,Z4166,Z1176,Z1176⟩,(R u7 Z1977 7),(R u51 Z2813 51)⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2276,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3984,Z895,Z895⟩,(R (R Z1585 u91 91) u96 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3575,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1825 u44 44) u52 52),Z2755⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3776,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u48 Z2016 48),Z2846⟩,⟨⟨(R u71 Z714 71),Z3904,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨Z951,Z4008,Z951,Z951⟩,(R u1 Z1653 1),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3619,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4116,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1892,Z2777⟩,⟨⟨Z583,Z3811,Z583,Z583⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2083 57),Z2887⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3926,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1485 32),(R u46 Z2346 46),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3483,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z995,Z4028,Z995,Z995⟩,Z1707,(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z446,Z3656,Z446,Z446⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1935 70),Z2794⟩,⟨⟨(R Z628 u69 69),Z3841,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1318 u122 122),Z2202,Z2910⟩,⟨⟨(R u65 Z824 65),Z3944,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2425,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3972,Z872,Z872⟩,(R u27 Z1546 27),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,Z1783,Z2736⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,Z1190,(R u71 Z1991 71),(R u51 Z2818 51)⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,(R (R Z1426 u91 91) u96 96),(R u46 Z2281 46),Z3083⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),(R Z3992 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1601 32),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4089,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1866,Z2759⟩,⟨⟨Z557,Z3783,Z557,Z557⟩,(R u57 Z1235 57),Z2023,(R Z2855 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3908,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u48 (R u46 Z2332 46) 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3433,Z164,Z164⟩,⟨Z963,Z4012,Z963,Z963⟩,(R u65 Z1670 65),(R u51 Z2607 51)⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,⟨Z1105,Z4121,Z1105,Z1105⟩,(R Z1904 u69 69),Z2781⟩,⟨⟨(R Z601 u5 5),Z3825,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u28 28) u58 58),(R u46 Z2124 46),Z2891⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3932,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1490,(R u48 Z2384 48),Z3243⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3491,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4032,Z999,Z999⟩,Z1718,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z454,Z3663,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1947 70),Z2801⟩,⟨⟨(R u6 Z638 6),Z3860,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1333 27),(R Z2217 u105 105),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z832 65),Z3948,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1528 u96 96),(R Z2431 u112 112),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3976,Z878,Z878⟩,(R u27 Z1552 27),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z313 71),Z3563,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4060,Z1045,Z1045⟩,Z1800,Z2745⟩,⟨⟨(R Z521 u91 91),Z3758,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1210 u96 96),(R u71 Z1999 71),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2289,Z3087⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3388,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 (R u27 Z907 27) 51),(R Z3996 u43 43),(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R (R u32 Z1611 32) u64 64),Z2573⟩,⟨⟨(R u1 Z379 1),Z3598,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),(R Z4106 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1879,Z2764⟩,⟨⟨Z569,Z3789,Z569,Z569⟩,(R u121 Z1260 121),Z2040,Z2863⟩,⟨⟨(R u71 Z730 71),(R Z3916 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R u46 Z2336 46),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3439,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4016,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u65 Z1682 65),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z428,Z3642,Z428,Z428⟩,⟨(R u7 Z1118 7),(R Z4127 u43 43),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u46 (R u6 Z1914 6) 46),Z2785⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,Z1300,Z2158,Z2900⟩,⟨⟨(R u1 Z800 1),Z3936,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1496 32),(R u48 Z2392 48),Z3254⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3510,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,(R Z4038 u43 43),Z1003,Z1003⟩,Z1736,Z2707⟩,⟨⟨Z463,Z3686,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1962 7),Z2805⟩,⟨⟨(R u6 Z647 6),Z3864,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2222 u105 105),(R u121 Z2943 121)⟩,⟨⟨Z840,(R Z3956 u100 100),Z840,Z840⟩,(R Z1533 u96 96),(R u48 (R u46 Z2439 46) 48),(R (R Z3316 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z854,Z3961,Z854,Z854⟩,(R u32 Z1538 32),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z296 7),Z3519,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z4045,Z1022,Z1022⟩,(R Z1745 u100 100),(R Z2725 u61 61)⟩,⟨⟨Z472,Z3703,Z472,Z472⟩,⟨Z1170,Z4163,Z1170,Z1170⟩,(R u7 Z1973 7),Z2810⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R (R Z2270 u100 100) u112 112),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3357,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3981,Z889,Z889⟩,(R (R Z1582 u91 91) u96 96),Z2548⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3570,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4080 u43 43),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1821 u44 44),(R Z2752 u125 125)⟩,⟨⟨Z528,Z3763,Z528,Z528⟩,(R u57 Z1223 57),Z2005,Z2836⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,(R (R Z2324 u105 105) u110 110),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z948 u91 91) u115 115),Z4005,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u1 Z1647 1),Z2583⟩,⟨⟨(R u65 Z396 65),Z3616,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),(R Z4112 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1886,Z2770⟩,⟨⟨Z578,Z3805,Z578,Z578⟩,Z1275,(R u57 Z2072 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3921,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1482 32),(R u48 (R u46 Z2342 46) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3460,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z4023,Z987,Z987⟩,Z1699,Z2686⟩,⟨⟨Z440,Z3652,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4133,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u46 (R u6 Z1923 6) 46),Z2791⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,Z1309,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2907⟩,⟨⟨(R u1 Z811 1),Z3941,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2421,(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3969,Z863,Z863⟩,(R u32 Z1543 32),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z302 71),Z3525,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,(R Z4051 u100 100),Z1032,Z1032⟩,(R u51 Z1752 51),Z2730⟩,⟨⟨(R u27 Z480 27),Z3710,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u32 Z1178 32),Z4167,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1978 7),Z2814⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1422 u91 91) u96 96),(R u46 Z2277 46),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3987,Z896,Z896⟩,(R u32 Z1589 32),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3577,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),Z4086,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,Z2756⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3778,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 (R u27 Z1231 27) 57),Z2017,Z2847⟩,⟨⟨(R u71 Z717 71),Z3905,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R (R Z2328 u105 105) u125 125),(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z161,Z3425,Z161,Z161⟩,⟨Z952,Z4009,Z952,Z952⟩,(R u1 Z1655 1),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3620,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4118,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,Z2778⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,(R (R Z1292 u28 28) u58 58),(R Z2086 u43 43),Z2888⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3929,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1486,(R u46 Z2348 46),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3486,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z996,Z4029,Z996,Z996⟩,Z1710,(R Z2695 u115 115)⟩,⟨⟨Z450,Z3658,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1938 70),Z2796⟩,⟨⟨(R Z632 u69 69),Z3854,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1319 u122 122),Z2203,Z2911⟩,⟨⟨(R u65 Z826 65),Z3945,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2427,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3973,Z873,Z873⟩,(R u27 Z1547 27),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z310 71),Z3547,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4056,Z1039,Z1039⟩,(R (R Z1795 u100 100) u115 115),Z2738⟩,⟨⟨Z504,Z3735,Z504,Z504⟩,Z1193,(R u71 Z1993 71),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z688 7),Z3884,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R u46 Z2283 46),Z3084⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z902 51),Z3993,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u32 (R Z1608 u28 28) 32),Z2568⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),(R Z4102 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1869,Z2760⟩,⟨⟨Z562,Z3784,Z562,Z562⟩,(R u121 Z1249 121),(R u48 Z2025 48),(R Z2857 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3911,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u48 (R u46 Z2333 46) 48),Z3199⟩⟩,⟨⟨⟨Z188,Z3434,Z188,Z188⟩,⟨(R (R Z973 u28 28) u52 52),Z4013,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u65 Z1673 65),(R u51 Z2610 51)⟩,⟨⟨Z424,Z3635,Z424,Z424⟩,⟨Z1110,Z4122,Z1110,Z1110⟩,Z1905,Z2782⟩,⟨⟨(R Z602 u5 5),Z3826,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,Z2126,Z2892⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,(R u32 Z1492 32),(R u48 Z2385 48),Z3244⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3495,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4034,Z1000,Z1000⟩,Z1724,Z2700⟩,⟨⟨Z457,Z3665,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1950 70),Z2802⟩,⟨⟨(R u6 Z641 6),Z3861,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1334 27),(R Z2218 u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z834 65),Z3951,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1529 u96 96),(R Z2432 u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3977,Z880,Z880⟩,(R u27 Z1553 27),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3564,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4061,Z1048,Z1048⟩,Z1803,(R Z2747 u125 125)⟩,⟨⟨(R Z524 u91 91),Z3759,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1213 u96 96),(R u71 Z2000 71),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),Z2294,Z3088⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3390,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z911 51),Z3997,(R u51 Z911 51),(R u51 Z911 51)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2574⟩,⟨⟨(R u1 Z382 1),Z3602,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,(R Z4108 u100 100),Z1079,Z1079⟩,Z1880,Z2765⟩,⟨⟨Z574,Z3791,Z574,Z574⟩,(R u121 Z1261 121),(R (R Z2059 u100 100) u112 112),Z2869⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R u46 Z2337 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z4018,Z979,Z979⟩,(R u65 Z1685 65),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z431,Z3644,Z431,Z431⟩,⟨(R u7 Z1120 7),(R Z4128 u43 43),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1915 6),Z2786⟩,⟨⟨Z613,Z3830,Z613,Z613⟩,Z1301,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2902⟩,⟨⟨(R u1 Z802 1),Z3937,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1497 32),Z2396,Z3255⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3512,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,(R Z1741 u100 100),Z2710⟩,⟨⟨Z466,Z3690,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4159,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1965 7),Z2806⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3866,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2252,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1534,(R u48 Z2444 48),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z3962,Z856,Z856⟩,(R u32 (R u27 Z1539 27) 32),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z297 7),Z3521,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,(R Z2726 u61 61)⟩,⟨⟨Z473,Z3706,Z473,Z473⟩,⟨(R u32 Z1172 32),Z4164,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1974 7),(R u51 Z2811 51)⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R (R Z2274 u100 100) u112 112),Z3052⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z892,Z3982,Z892,Z892⟩,(R (R Z1583 u91 91) u96 96),Z2551⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3572,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4081,Z1057,Z1057⟩,(R (R Z1823 u44 44) u52 52),Z2753⟩,⟨⟨Z529,Z3764,Z529,Z529⟩,(R u57 Z1225 57),Z2011,Z2840⟩,⟨⟨(R u7 Z706 7),Z3902,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z4006,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u1 Z1649 1),Z2586⟩,⟨⟨(R u65 Z399 65),Z3617,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),(R Z4113 u43 43),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1889,Z2771⟩,⟨⟨Z579,Z3806,Z579,Z579⟩,Z1277,(R u57 Z2074 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3922,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1483 32),(R u48 (R u46 Z2343 46) 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3477,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z4025,Z988,Z988⟩,Z1701,Z2688⟩,⟨⟨Z442,Z3653,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4135,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1924 6),Z2792⟩,⟨⟨Z625,Z3837,Z625,Z625⟩,Z1312,(R (R Z2169 u110 110) u122 122),Z2908⟩,⟨⟨Z814,Z3942,Z814,Z814⟩,Z1513,Z2422,(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3970,Z866,Z866⟩,(R u32 Z1544 32),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z303 71),Z3528,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,(R u51 Z1758 51),Z2732⟩,⟨⟨(R u27 Z486 27),Z3712,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u32 Z1181 32),Z1979,Z2815⟩,⟨⟨(R u70 Z676 70),Z3881,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1423 u91 91) u96 96),(R u46 Z2278 46),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3988,Z897,Z897⟩,(R u32 Z1590 32),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3578,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1860,Z2757⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3780,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2019 48),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R u48 (R u46 Z2330 46) 48),Z3158⟩⟩,⟨⟨⟨Z162,Z3427,Z162,Z162⟩,⟨Z954,Z4010,Z954,Z954⟩,(R u1 Z1656 1),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3625,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4119,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2779⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,(R (R Z1293 u28 28) u58 58),Z2117,Z2889⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3930,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1487,(R u46 Z2354 46),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3488,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z997,Z4030,Z997,Z997⟩,Z1715,(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z451,Z3660,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4139,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1941 70),Z2797⟩,⟨⟨Z633,Z3858,Z633,Z633⟩,(R Z1320 u122 122),Z2205,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z828 65),Z3946,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,(R Z2429 u112 112),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3974,Z875,Z875⟩,Z1549,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z311 71),Z3548,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4058,Z1041,Z1041⟩,(R (R Z1796 u100 100) u115 115),Z2739⟩,⟨⟨Z507,Z3749,Z507,Z507⟩,Z1196,(R u71 Z1994 71),Z2820⟩,⟨⟨(R u7 Z691 7),Z3885,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1436,(R u46 Z2285 46),Z3085⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z903 27),Z3994,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2570⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),(R (R Z4103 u43 43) u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1874 u5 5),Z2761⟩,⟨⟨Z563,Z3786,Z563,Z563⟩,(R u121 Z1251 121),(R u48 Z2028 48),(R Z2858 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R u46 Z2334 46),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3436,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z975 u28 28) u52 52),Z4014,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u65 Z1676 65),(R u51 Z2613 51)⟩,⟨⟨Z425,Z3639,Z425,Z425⟩,⟨(R u7 Z1113 7),(R Z4123 u43 43),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1909 6),Z2783⟩,⟨⟨Z609,Z3827,Z609,Z609⟩,Z1297,(R u46 Z2135 46),Z2896⟩,⟨⟨(R u1 Z795 1),Z3934,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1493 32),(R u48 Z2386 48),Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3508,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,(R Z4036 u100 100),Z1001,Z1001⟩,Z1725,Z2703⟩,⟨⟨Z459,Z3668,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1952 u110 110),Z2803⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3862,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u27 Z1336 27),(R Z2219 u105 105),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z835 65),Z3952,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1530 u96 96),(R Z2433 u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3978,Z882,Z882⟩,Z1575,(R u121 Z2532 121)⟩,⟨⟨Z315,Z3566,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4062,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1806,(R Z2748 u125 125)⟩,⟨⟨(R Z525 u91 91),Z3760,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1214 u96 96),(R u71 Z2002 71),Z2830⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),(R Z2302 u61 61),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3403,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3998,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2577⟩,⟨⟨(R u1 Z383 1),Z3613,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),(R Z4109 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1881,Z2766⟩,⟨⟨Z575,Z3792,Z575,Z575⟩,(R Z1263 u91 91),(R (R Z2062 u100 100) u112 112),Z2875⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,(R Z1479 u125 125),(R u46 Z2339 46),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z981,(R Z4020 u100 100),Z981,Z981⟩,(R Z1687 u105 105),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,⟨(R u7 Z1122 7),(R Z4129 u43 43),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1918 6),Z2787⟩,⟨⟨Z616,Z3831,Z616,Z616⟩,Z1303,(R (R Z2165 u105 105) u110 110),Z2903⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2398,Z3256⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3514,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,(R Z1742 u100 100),Z2713⟩,⟨⟨Z468,Z3697,Z468,Z468⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,(R u7 Z1967 7),(R u51 Z2807 51)⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2253,(R u121 Z3026 121)⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,(R u32 (R u27 Z1535 27) 32),(R u48 (R u46 Z2450 46) 48),Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z858,Z3965,Z858,Z858⟩,(R u32 (R u27 Z1540 27) 32),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4047,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1747,Z2727⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨(R u32 Z1174 32),Z4165,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1976 7),(R u51 Z2812 51)⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,(R (R Z2275 u100 100) u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3983,Z894,Z894⟩,(R Z1584 u96 96),Z2560⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3574,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4083,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1824 u44 44) u52 52),Z2754⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3775,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1226 57),Z2014,Z2841⟩,⟨⟨Z709,Z3903,Z709,Z709⟩,Z1457,(R (R Z2326 u110 110) u125 125),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),Z4007,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u1 Z1650 1),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z402 65),Z3618,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z4114,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1890,Z2776⟩,⟨⟨Z580,Z3810,Z580,Z580⟩,Z1286,(R u57 Z2081 57),Z2886⟩,⟨⟨(R u32 Z751 32),Z3925,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1484 32),(R u48 (R u46 Z2345 46) 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3479,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z4027,Z993,Z993⟩,Z1705,Z2691⟩,⟨⟨Z443,Z3654,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4136,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u46 (R u6 Z1925 6) 46),Z2793⟩,⟨⟨(R Z627 u69 69),Z3839,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1317 u122 122),Z2201,Z2909⟩,⟨⟨(R u65 Z821 65),Z3943,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2424,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3331,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3971,Z868,Z868⟩,(R u27 Z1545 27),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z4053 u43 43),Z1035,Z1035⟩,(R Z1768 u43 43),Z2733⟩,⟨⟨(R Z496 u43 43),Z3713,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1186,(R u71 Z1988 71),(R u51 Z2817 51)⟩,⟨⟨(R Z682 u110 110),Z3882,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1424 u91 91) u96 96),(R u46 Z2280 46),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,(R Z3991 u100 100),Z898,Z898⟩,(R u32 Z1595 32),(R Z2566 u58 58)⟩,⟨⟨Z368,Z3579,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1864,Z2758⟩,⟨⟨Z556,Z3782,Z556,Z556⟩,(R u57 Z1234 57),(R u48 Z2022 48),(R Z2854 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3907,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,(R u48 (R u46 Z2331 46) 48),(R u46 Z3178 46)⟩⟩,⟨⟨⟨Z163,Z3432,Z163,Z163⟩,⟨Z957,Z4011,Z957,Z957⟩,Z1661,(R Z2593 u122 122)⟩,⟨⟨(R Z417 u105 105),Z3632,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1103 70),Z4120,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),Z2780⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R Z1294 u58 58),(R u46 Z2122 46),Z2890⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3931,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1488,Z2382,Z3242⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3489,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4031,Z998,Z998⟩,Z1716,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z453,Z3661,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1944 70),Z2800⟩,⟨⟨(R u6 Z635 6),Z3859,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),Z2215,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R Z2430 u112 112),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3975,Z876,Z876⟩,Z1550,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z312 71),Z3550,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4059,Z1043,Z1043⟩,(R (R Z1797 u100 100) u115 115),Z2742⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,Z1202,(R u71 Z1997 71),Z2821⟩,⟨⟨(R u7 Z694 7),Z3886,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1445,Z2287,Z3086⟩⟩,⟨⟨⟨Z88,Z3386,Z88,Z88⟩,⟨(R u51 Z905 51),(R Z3995 u43 43),(R u51 Z905 51),(R u51 Z905 51)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2571⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),(R Z4104 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1875 u5 5),Z2762⟩,⟨⟨Z568,Z3787,Z568,Z568⟩,(R u121 Z1252 121),Z2034,Z2859⟩,⟨⟨(R u71 Z729 71),(R Z3915 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R u46 Z2335 46),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3437,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z976 u28 28) u52 52),Z4015,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u65 Z1679 65),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z427,Z3641,Z427,Z427⟩,⟨(R u7 Z1116 7),(R Z4125 u43 43),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),Z2784⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,Z1298,(R (R Z2141 u44 44) u58 58),Z2897⟩,⟨⟨(R u1 Z798 1),Z3935,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1494 32),(R u48 Z2390 48),Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3509,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,Z1727,Z2704⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4152,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,Z2804⟩,⟨⟨(R u6 Z644 6),Z3863,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1339 27),(R Z2220 u105 105),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z837 65),(R Z3955 u100 100),(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1531 u96 96),(R u48 (R u46 Z2437 46) 48),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3979,Z884,Z884⟩,Z1576,(R Z2537 u115 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3568,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4078 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1812,(R Z2750 u125 125)⟩,⟨⟨(R Z526 u91 91),Z3761,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1216,(R u71 Z2003 71),Z2834⟩,⟨⟨(R u7 Z701 7),Z3899,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),Z2317,Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3408,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4001,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1640,Z2579⟩,⟨⟨(R u1 Z386 1),Z3614,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),(R Z4110 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1883,Z2767⟩,⟨⟨Z576,Z3801,Z576,Z576⟩,Z1269,(R (R Z2063 u100 100) u112 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z739,(R Z3919 u43 43),Z739,Z739⟩,(R Z1480 u125 125),(R u48 (R u46 Z2340 46) 48),Z3211⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3445,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z984,Z4021,Z984,Z984⟩,Z1693,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z434,Z3649,Z434,Z434⟩,⟨(R u7 Z1124 7),(R Z4130 u43 43),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u46 (R u6 Z1920 6) 46),Z2788⟩,⟨⟨Z618,Z3832,Z618,Z618⟩,Z1306,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2904⟩,⟨⟨(R u1 Z806 1),Z3939,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,Z2419,Z3257⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1017,Z4043,Z1017,Z1017⟩,(R Z1743 u100 100),(R Z2721 u61 61)⟩,⟨⟨Z469,Z3699,Z469,Z469⟩,⟨Z1163,Z4161,Z1163,Z1163⟩,(R u7 Z1968 7),Z2808⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3873,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2259,(R u121 Z3028 121)⟩,⟨⟨Z849,(R Z3959 u43 43),Z849,Z849⟩,(R u32 Z1536 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465319 ok2465319)
