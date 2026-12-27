import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2464130 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10200743943) (lf 286739) (lf 286739)) (lf 128105521225897) (lf 6375989323) (lf 141303956054201)) (node (node (lf 1433759) (lf 128654135607336) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 12765570287405265141786) (lf 3211535)) (node (lf 7969714099905612644488) (lf 104466222637210) (lf 130307497435301) (lf 3342661)) (node (lf 2214830105) (lf 46734412128323) (lf 139104127590573) (lf 3506545))) (node (node (node (lf 172037) (lf 16107044871) (lf 172037) (lf 172037)) (lf 129205167038635) (lf 5436465225) (lf 140754468700348)) (node (node (lf 3422724115) (lf 15301640264) (lf 3422724115) (lf 3422724115)) (lf 1378133375235407890) (lf 995415378645057692) (lf 3424537)) (node (lf 102815008776339) (lf 139100906021037) (lf 1925227) (lf 3342673)) (node (lf 1351843) (lf 12027628456416746422278) (lf 69826438324271) (lf 3375485))) (node (node (node (lf 79790579942186610048679940) (lf 14227767313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 46734814781461) (lf 140203706269886)) (node (node (lf 117108257235091) (lf 136354072559706) (lf 117108257235091) (lf 117108257235091)) (lf 1515577) (lf 140202699612319) (lf 3309863)) (node (lf 10537361557) (lf 17114325179) (lf 62129722712165) (lf 3440993)) (node (lf 15369347237) (lf 12175328513094859710530) (lf 1974385) (lf 1106053))) (node (node (node (lf 1417373) (lf 92369177608216) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 14899937478) (lf 3326211)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 1876069) (lf 3391803)) (node (lf 4228112407) (lf 1441185969377509408) (lf 110016382146554406048989228) (lf 3359083)) (node (lf 26940786647049) (lf 14027432139) (lf 9445818464107210014928) (lf 15301640197)))) (node (node (node (node (lf 1204357) (lf 12482723847) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 14027448523) (lf 140754200232120)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 122060556427466) (lf 3326223)) (node (lf 1269787) (lf 1548349) (lf 24025874470) (lf 3408201)) (node (lf 88521290514576) (lf 55531042086981) (lf 7584211051) (lf 3424627))) (node (node (node (lf 1220741) (lf 16912449543) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 7583965261) (lf 210015244632158)) (node (node (lf 10403094675) (lf 16912449608) (lf 10403094675) (lf 10403094675)) (lf 12617973908) (lf 6376087631) (lf 3162395)) (node (lf 837756402579759250) (lf 1135011022429847708) (lf 1630363545496281130) (lf 3473749)) (node (lf 1351717) (lf 40136939708425) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 368657) (lf 15301640209) (lf 368657) (lf 368657)) (lf 15906218155) (lf 1531270608053633044) (lf 141304224751857)) (node (node (lf 10537345173) (lf 131956697071716) (lf 10537345173) (lf 10537345173)) (lf 66524279021593) (lf 6376005665) (lf 3457321)) (node (lf 12684894365) (lf 17114325151) (lf 68726792478821) (lf 3539297)) (node (lf 3154452519) (lf 120410416439491) (lf 1657386792662171728) (lf 10200743941))) (node (node (node (lf 253969) (lf 119856968712216) (lf 253969) (lf 253969)) (lf 7449468967) (lf 16711885013) (lf 3482023)) (node (lf 84626873552489231146975240) (lf 34638576050203) (lf 195719848296484) (lf 3309887)) (node (lf 12819112095) (lf 5033730115) (lf 139104396091627) (lf 3178861)) (node (lf 10920724719606218129416) (lf 14027432133) (lf 9445818464106941382832) (lf 16107044869)))) (node (node (node (node (lf 1335431) (lf 14227767303) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 13893198023) (lf 208915598770236)) (node (node (lf 663569) (lf 125356808634426) (lf 663569) (lf 663569)) (lf 132503030849709) (lf 122060489179290) (lf 3277077)) (node (lf 50031738707987) (lf 68723570860077) (lf 136905372803301) (lf 3539273)) (node (lf 2885984291) (lf 125908377247941) (lf 7584211023) (lf 3408249))) (node (node (node (lf 188423) (lf 10200743953) (lf 188423) (lf 188423)) (lf 3288703019) (lf 114912791199888) (lf 1720444884026638398)) (node (node (lf 15944596496403) (lf 128657088397396) (lf 15944596496403) (lf 15944596496403)) (lf 12819308695) (lf 8523603999) (lf 3440925)) (node (lf 981886983952621714) (lf 8523341883) (lf 15906726059) (lf 3391835)) (node (lf 95119098552483) (lf 1477220814650114056) (lf 140203907735727) (lf 3383707))) (node (node (node (lf 630813) (lf 16107044881) (lf 630813) (lf 630813)) (lf 15906218149) (lf 119311307415701) (lf 141304157634800)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 2039993) (lf 193520355377184) (lf 3244331)) (node (lf 14832607389) (lf 4228358177) (lf 68726792478765) (lf 3457381)) (node (lf 11342766243) (lf 1053955576194228418) (lf 132507192107241) (lf 12482723845))) (node (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (lf 12819243183) (lf 136354006204568) (lf 3227913)) (node (lf 10330428900450345598984) (lf 11584834534455803985946) (lf 15638241477) (lf 3440961)) (node (lf 14966579355) (lf 13624713411) (lf 139104127639757) (lf 3211631)) (node (lf 101716705222823) (lf 15906611405) (lf 2039929) (lf 16912449541)))) (node (node (node (node (lf 1597603) (lf 15301640199) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 16040714439) (lf 141304224653501)) (node (node (lf 1712273) (lf 138550948364346) (lf 1712273) (lf 1712273)) (lf 1080961229026328720) (lf 139103053766861) (lf 3277079)) (node (lf 120407194837147) (lf 11658900734477227884572) (lf 136355549880548) (lf 3260747)) (node (lf 3422904355) (lf 8412670172895966150788) (lf 8523735147) (lf 3506553))) (node (node (node (lf 1237127) (lf 12482723857) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 5704933395) (lf 140203773386943)) (node (node (lf 10182728842672787832836) (lf 139652204838996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12752191638) (lf 14967070927) (lf 3227941)) (node (lf 2214830101) (lf 69823216705567) (lf 131407411765419) (lf 3318163)) (node (lf 15369281699) (lf 58829979623499) (lf 1144046262788374702) (lf 3506559))) (node (node (node (lf 1417361) (lf 16912449553) (lf 1417361) (lf 1417361)) (lf 3288719403) (lf 118761551593620) (lf 3219847)) (node (node (lf 1253527) (lf 136355548954736) (lf 1253527) (lf 1253527)) (lf 12416524441) (lf 1876131) (lf 3309873)) (node (lf 6375612447) (lf 4094042145) (lf 68727060930637) (lf 3424615)) (node (lf 1384489) (lf 7315497035) (lf 141303419347121) (lf 14227767301))) (node (node (node (lf 1695889) (lf 11274879016) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 1558297154224275530) (lf 3260685)) (node (lf 119307280507017) (lf 105016045559963) (lf 15369543845) (lf 3547567)) (node (lf 2214846493) (lf 1663171) (lf 132507057823917) (lf 3408241)) (node (lf 101716705222821) (lf 5436465223) (lf 25233924152) (lf 139271))))) (node (node (node (node (node (lf 548883) (lf 10201653272) (lf 548883) (lf 548883)) (lf 6789194545579406164104) (lf 6375989319) (lf 136904835801273)) (node (node (lf 1695903) (lf 131952670539816) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 122610379350219) (lf 3244303)) (node (lf 7969822186296669536392) (lf 855787295844155546) (lf 1062977070777794724) (lf 3162439)) (node (lf 2214830105) (lf 55531042021443) (lf 8855504637150434525356) (lf 3539313))) (node (node (node (lf 303109) (lf 16107233392) (lf 303109) (lf 303109)) (lf 102816082649251) (lf 7583965263) (lf 139104060407996)) (node (node (lf 3422740499) (lf 15704342600) (lf 3422740499) (lf 3422740499)) (lf 12685090965) (lf 1135028616763637916) (lf 3473689)) (node (lf 120407194820755) (lf 139100906021021) (lf 61030211084363) (lf 3375445)) (node (lf 11476983971) (lf 13893165251) (lf 8523735119) (lf 3391869))) (node (node (node (lf 684626317392527492) (lf 14228267092) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686315) (lf 186922681647172) (lf 141304359002361)) (node (node (lf 10537312403) (lf 138553095848026) (lf 10537312403) (lf 10537312403)) (lf 3825541145) (lf 17114587343) (lf 3326247)) (node (lf 12684861595) (lf 140200551866543) (lf 68727060930667) (lf 3473761)) (node (lf 8412490009117514285188) (lf 120410416455883) (lf 62129856946257) (lf 1187845))) (node (node (node (lf 1679517) (lf 102264782405656) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 14899937430) (lf 3350935)) (node (node (lf 31338296188951) (lf 139654889193596) (lf 31338296188951) (lf 31338296188951)) (lf 34638710399027) (lf 59930162274341) (lf 3178813)) (node (lf 6375596055) (lf 1441184869865881632) (lf 110016824881924623630434348) (lf 3391851)) (node (lf 10920724719606218145828) (lf 13758980293) (lf 9445818464107210014896) (lf 15301910628)))) (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 14027448519) (lf 136904768684216)) (node (node (lf 139273) (lf 12482838586) (lf 139273) (lf 139273)) (lf 7583703085) (lf 122060556427418) (lf 3178773)) (node (lf 32437673631771) (lf 4094124077) (lf 196819963920422) (lf 3424585)) (node (lf 88521290481808) (lf 97926090784102505085681668) (lf 69826572574827) (lf 3473779))) (node (node (node (lf 1351813) (lf 16912539772) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 7583965257) (lf 210015244632126)) (node (node (lf 10403111059) (lf 17046683720) (lf 10403111059) (lf 10403111059)) (lf 12349374612) (lf 8523604059) (lf 3195163)) (node (lf 981871590655615122) (lf 1564735) (lf 1630362445917274154) (lf 3490133)) (node (lf 55528088969251) (lf 44535120453641) (lf 132507192090831) (lf 3506557))) (node (node (node (lf 630801) (lf 15302008932) (lf 630801) (lf 630801)) (lf 11879686309) (lf 186922681532436) (lf 141304291885304)) (node (node (lf 14295441557) (lf 136354743648356) (lf 14295441557) (lf 14295441557)) (lf 1405189058262794264) (lf 23623090256) (lf 3522857)) (node (lf 14832378013) (lf 1144019321196232862) (lf 59930565189709) (lf 3375461)) (node (lf 3154436131) (lf 129207314800843) (lf 1657386792662171696) (lf 10201636888))) (node (node (node (lf 385041) (lf 125354526933016) (lf 385041) (lf 385041)) (lf 7449600047) (lf 14564368537) (lf 3514795)) (node (lf 10330320810210796666888) (lf 32439015923739) (lf 1603340847750348836) (lf 3350935)) (node (lf 14966595743) (lf 5033746499) (lf 132507057873101) (lf 3195245)) (node (lf 97318121824421) (lf 14832771277) (lf 9445818463007429755056) (lf 16107217008)))) (node (node (node (node (lf 1597575) (lf 14228185172) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 14966972619) (lf 25502392380)) (node (node (lf 1187977) (lf 128655343566906) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 121510733455565) (lf 3326229)) (node (lf 10404224882845128286226) (lf 68723570860061) (lf 132506789388457) (lf 3162443)) (node (lf 3422855203) (lf 954875284410613892) (lf 7584210991) (lf 3424633))) (node (node (node (lf 319495) (lf 10201735192) (lf 319495) (lf 319495)) (lf 3020251173) (lf 131955422757008) (lf 141304358887647)) (node (node (lf 46730922074131) (lf 131955623329876) (lf 46730922074131) (lf 46730922074131)) (lf 12416508055) (lf 69825364451407) (lf 3522845)) (node (lf 1286173) (lf 8523341871) (lf 130307900137643) (lf 3440987)) (node (lf 11342749859) (lf 1477224663142154248) (lf 140203773485263) (lf 3408255))) (node (node (node (lf 630829) (lf 16107315312) (lf 630829) (lf 630829)) (lf 15906349229) (lf 121510330671253) (lf 3162371)) (node (node (lf 1252017190627065862) (lf 136355146301546) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12416524441) (lf 23622975520) (lf 3309867)) (node (lf 8117414157133615939732) (lf 4228325409) (lf 68727060930661) (lf 3506533)) (node (lf 11745435815) (lf 1679437) (lf 141303419363561) (lf 12483338298))) (node (node (node (lf 9961593105864873607174) (lf 138548666662936) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 1794139) (lf 3178765)) (node (lf 10330428900450345582600) (lf 11584825526706189451290) (lf 15638241445) (lf 3473729)) (node (lf 12819095703) (lf 1614019) (lf 139104127639725) (lf 3285391)) (node (lf 128104984289447) (lf 8707854109071898132676) (lf 3080313) (lf 16912523388)))) (node (node (node (node (lf 873787397950718084) (lf 15301927012) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204361732267) (lf 16040845519) (lf 141304224522429)) (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (lf 1080961228892078224) (lf 139103053766813) (lf 3326231)) (node (lf 102814874558611) (lf 12685107373) (lf 131957033566376) (lf 3342667)) (node (lf 10699336765825203077155) (lf 1630279) (lf 7449960527) (lf 3539321))) (node (node (node (lf 1368199) (lf 12483436602) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 6107586627) (lf 140754603065566)) (node (node (lf 10182981046450943836164) (lf 125358956118106) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12349390998) (lf 17114587355) (lf 3309861)) (node (lf 4093911069) (lf 11732696719070832476190) (lf 15772246187) (lf 3342687)) (node (lf 11611218085) (lf 58829979639883) (lf 1080995317913600174) (lf 3539327))) (node (node (node (lf 1679505) (lf 16912621692) (lf 1679505) (lf 1679505)) (lf 3288719399) (lf 120960574849172) (lf 3227907)) (node (node (lf 10671546515) (lf 138554572243056) (lf 10671546515) (lf 10671546515)) (lf 16711622825) (lf 1925315) (lf 3227955)) (node (lf 2080595991) (lf 1441185969646010416) (lf 68727060930605) (lf 3457383)) (node (lf 26940786663461) (lf 5436448837) (lf 141303419314385) (lf 14228168788))) (node (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 1558297154224275482) (lf 3293453)) (node (lf 119309428007063) (lf 103916399583387) (lf 130307766132933) (lf 3178821)) (node (lf 2214846489) (lf 1613893) (lf 139104396091597) (lf 3441009)) (node (lf 128104984289445) (lf 6376005711) (lf 25233924152) (lf 1187847))))) (node (node (node (node (node (lf 548899) (lf 11274616839) (lf 548899) (lf 548899)) (lf 8560118009301034123428) (lf 7449731143) (lf 140754200363224)) (node (node (lf 1695919) (lf 136350717116456) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 122610379350171) (lf 3260687)) (node (lf 7969822190145161576584) (lf 103366643761306) (lf 7449665575) (lf 3342663)) (node (lf 270365) (lf 55530505183301) (lf 9298226494919463764140) (lf 3359091))) (node (node (node (lf 565253) (lf 16643981319) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 5436448841) (lf 2089087)) (node (node (lf 3422773267) (lf 16107044936) (lf 3422773267) (lf 3422773267)) (lf 12684927125) (lf 1135028616360984732) (lf 3490073)) (node (lf 120409073901723) (lf 16980091053) (lf 59930564976683) (lf 3391829)) (node (lf 1368227) (lf 113263053914246) (lf 8523735087) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 14630469649) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611234469) (lf 186922681647124) (lf 141304359002353)) (node (node (lf 117108525670547) (lf 139652607492186) (lf 117108525670547) (lf 117108525670547)) (lf 8120639529) (lf 17114587295) (lf 3408169)) (node (lf 14832345243) (lf 140200551866527) (lf 62129722712141) (lf 3490145)) (node (lf 1368103) (lf 120410282221763) (lf 62129856716849) (lf 1089553))) (node (node (node (lf 1679533) (lf 10201137176) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 14497136790) (lf 3416479)) (node (lf 18143619751945) (lf 34638710399019) (lf 195720318328900) (lf 3277117)) (node (lf 6375858207) (lf 1597507) (lf 110016824868412175078228012) (lf 3441003)) (node (lf 10920724715757726105608) (lf 14832738507) (lf 8892402629997261095088) (lf 15704342533)))) (node (node (node (node (lf 1597573) (lf 589831) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 14966989007) (lf 2072701)) (node (node (lf 270353) (lf 116560715481146) (lf 270353) (lf 270353)) (lf 7583703081) (lf 999920078253801626) (lf 3195157)) (node (lf 50031738724379) (lf 4094124061) (lf 24025546790) (lf 3457353)) (node (lf 1335331) (lf 117111747289283) (lf 62129856929871) (lf 3252619))) (node (node (node (lf 1613957) (lf 17046683655) (lf 1613957) (lf 1613957)) (lf 1053944579064422562) (lf 101553901283135817486237712) (lf 210015244501054)) (node (node (lf 84672462880915) (lf 119860995244116) (lf 84672462880915) (lf 84672462880915)) (lf 12617810068) (lf 6376087583) (lf 3244315)) (node (lf 981886983952629915) (lf 4228341807) (lf 1630363545428901930) (lf 3539285)) (node (lf 55528357437477) (lf 44535120437257) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 368645) (lf 15704342545) (lf 368645) (lf 368645)) (lf 12685025453) (lf 121510599237829) (lf 141304291885296)) (node (node (lf 14295474325) (lf 138553766936676) (lf 14295474325) (lf 14295474325)) (lf 1515689) (lf 23623090208) (lf 3162411)) (node (lf 12684861589) (lf 4228358201) (lf 59930565189677) (lf 3391845)) (node (lf 10846892702916925472774) (lf 129207314768067) (lf 1657386792661942320) (lf 11274616837))) (node (node (node (lf 647185) (lf 128653061865496) (lf 647185) (lf 647185)) (lf 11879702699) (lf 16711884953) (lf 3547567)) (node (lf 10330428900450345598996) (lf 11584834534455804051498) (lf 1603340847750348836) (lf 3375425)) (node (lf 10671579287) (lf 5570617411) (lf 132507057873069) (lf 3342701)) (node (lf 101716168335525) (lf 14832738501) (lf 679987) (lf 16643981317)))) (node (node (node (node (lf 1335443) (lf 14630469639) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 16040714443) (lf 208915598770236)) (node (node (lf 1319057) (lf 131953878499386) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 139103053766869) (lf 3211543)) (node (lf 10404368998033204142098) (lf 8389107757) (lf 136904835899561) (lf 3195211)) (node (lf 2886000675) (lf 1026932878448541828) (lf 69826572574799) (lf 3449251))) (node (node (node (lf 581639) (lf 11274616849) (lf 581639) (lf 581639)) (lf 7315234859) (lf 6107603027) (lf 141304358887615)) (node (node (lf 46731190509587) (lf 136353669906516) (lf 46731190509587) (lf 46731190509587)) (lf 12819161239) (lf 69825364451359) (lf 3522851)) (node (lf 1946378261) (lf 8523341855) (lf 16040943819) (lf 3490139)) (node (lf 125905424130211) (lf 1477224663142137864) (lf 140203773485231) (lf 3441023))) (node (node (node (lf 9887797121271134814212) (lf 16643981329) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8707709976289488486564) (lf 120960776315076) (lf 3187075)) (node (node (lf 10268893331) (lf 138554169589866) (lf 10268893331) (lf 10268893331)) (lf 16711622825) (lf 1925349) (lf 3178801)) (node (lf 2214846491) (lf 4228259873) (lf 62129722662989) (lf 3359079)) (node (lf 11745419427) (lf 5436448843) (lf 141303419363505) (lf 589829))) (node (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 52232909905995) (lf 3195149)) (node (lf 101715094462613) (lf 11584834533905444192282) (lf 15906676933) (lf 3506497)) (node (lf 14966579351) (lf 13624729795) (lf 139104396091621) (lf 3342703)) (node (lf 128105521160359) (lf 1695823) (lf 25233924152) (lf 17046683653)))) (node (node (node (node (lf 1089541) (lf 15704342535) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 8781650092566125297862) (lf 140754468831452)) (node (node (lf 1543675923) (lf 14227767368) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 139103053717709) (lf 3375385)) (node (lf 120407060603027) (lf 12685107357) (lf 136355080077480) (lf 3178833)) (node (lf 11208532131) (lf 4899528771) (lf 7449960495) (lf 3187075))) (node (node (node (lf 1630343) (lf 589841) (lf 1630343) (lf 1630343)) (lf 4094009381) (lf 6107586579) (lf 140754603065534)) (node (node (lf 86321931657363) (lf 128657491050586) (lf 86321931657363) (lf 86321931657363)) (lf 104465954029718) (lf 14967070879) (lf 3211559)) (node (lf 4093878293) (lf 12819325103) (lf 1071986469458493610) (lf 3375457)) (node (lf 125905692598437) (lf 58829979607107) (lf 1144046262788145326) (lf 1105925))) (node (node (node (lf 1286277) (lf 17046683665) (lf 1286277) (lf 1286277)) (lf 4228259887) (lf 14967054487) (lf 3252619)) (node (node (lf 1237139) (lf 139654083887216) (lf 1237139) (lf 1237139)) (lf 16711622809) (lf 1925283) (lf 3326265)) (node (lf 4228112411) (lf 1441185969646010400) (lf 68726792429645) (lf 3506535)) (node (lf 31339370061863) (lf 7315529805) (lf 141303419314353) (lf 14630469637))) (node (node (node (lf 1433735) (lf 119858042454056) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 1558297154224209946) (lf 3326221)) (node (lf 119307280490633) (lf 105015911211163) (lf 130307766132901) (lf 3195205)) (node (lf 2214846489) (lf 46734143692867) (lf 139104396091565) (lf 3457393)) (node (lf 128105521160357) (lf 7449747535) (lf 141303956185305) (lf 1105937))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275395112) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 7449862223) (lf 140754200363192)) (node (node (lf 927837191354318982) (lf 138549740404776) (lf 927837191354318982) (lf 927837191354318982)) (lf 7583703087) (lf 121510733373595) (lf 3293455)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 24025874502) (lf 3375433)) (node (lf 270361) (lf 55531042054213) (lf 1957999) (lf 3391859))) (node (node (node (lf 1122437) (lf 16644104312) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 62127843418185) (lf 69826438225983)) (node (node (lf 10134659219) (lf 16643981384) (lf 10134659219) (lf 10134659219)) (lf 12617973924) (lf 1826911) (lf 3522841)) (node (lf 120409073868947) (lf 16980091037) (lf 1630363545496281162) (lf 3424597)) (node (lf 1400995) (lf 44535120453701) (lf 110621361578709332567638062) (lf 3441021))) (node (node (node (lf 237585) (lf 14630920282) (lf 237585) (lf 237585)) (lf 12684992683) (lf 1531270608053633044) (lf 141304358969585)) (node (node (lf 14295408787) (lf 128658162139236) (lf 14295408787) (lf 14295408787)) (lf 8120639513) (lf 1144036915530023070) (lf 3424553)) (node (lf 10805813397) (lf 17114325167) (lf 62129722712109) (lf 3514795)) (node (lf 2751782947) (lf 129207314784459) (lf 62129722499121) (lf 1187973))) (node (node (node (lf 918828892453732484) (lf 116558433779736) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 14899789974) (lf 3449251)) (node (lf 31338296188949) (lf 34638576115739) (lf 195720318328868) (lf 3277119)) (node (lf 10805829783) (lf 4765294659) (lf 110016824881924623227781164) (lf 3457387)) (node (lf 10920724719606218145800) (lf 15906480331) (lf 9445818464107209818288) (lf 15704563818)))) (node (node (node (node (lf 1204359) (lf 1105992) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 16040730831) (lf 25502392428)) (node (node (lf 401425) (lf 119859250413626) (lf 401425) (lf 401425)) (lf 91882494582086001678942224) (lf 120960977551514) (lf 3227925)) (node (lf 50031738740763) (lf 8389107771) (lf 196819963920422) (lf 3490121)) (node (lf 2617548835) (lf 125908377182403) (lf 8523751535) (lf 3375481))) (node (node (node (lf 73735) (lf 17046757502) (lf 73735) (lf 73735)) (lf 1417261) (lf 132505178595533) (lf 1720444884026638398)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 103366442385556) (lf 8523604047) (lf 3277083)) (node (lf 981886983818403986) (lf 4228341791) (lf 15906726091) (lf 3359067)) (node (lf 10773096719422698307588) (lf 1477224663142154308) (lf 140203907735759) (lf 3359103))) (node (node (node (lf 368669) (lf 15704662122) (lf 368669) (lf 368669)) (lf 12684992677) (lf 121510599237781) (lf 141304291852528)) (node (node (lf 7822122132367603810436) (lf 139653278580836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1515673) (lf 193520355377184) (lf 3195179)) (node (lf 14832345237) (lf 4228358193) (lf 68726792478797) (lf 3424613)) (node (lf 96218610196643) (lf 981897982156300482) (lf 1657386792527724592) (lf 11275378728))) (node (node (node (lf 385055) (lf 131951596797976) (lf 385055) (lf 385055)) (lf 11879702695) (lf 136903762026649) (lf 3383707)) (node (lf 10330428896601853558792) (lf 11584834534455804051482) (lf 15906709733) (lf 3408193)) (node (lf 12819095707) (lf 13356277955) (lf 139104127639781) (lf 3162479)) (node (lf 128104447402149) (lf 15906480325) (lf 24830951474) (lf 16644087928)))) (node (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 14966972615) (lf 141304224653533)) (node (node (lf 1450129) (lf 136351925076026) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 121510733455517) (lf 3227927)) (node (lf 87421711769747) (lf 8389107741) (lf 136905372803241) (lf 3244363)) (node (lf 3422871587) (lf 1026937276495052932) (lf 69826572574767) (lf 3473785))) (node (node (node (lf 1122439) (lf 11275477032) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 5704933443) (lf 141304358756543)) (node (node (lf 46731190542357) (lf 138552693194836) (lf 46731190542357) (lf 46731190542357)) (lf 12752191654) (lf 12913288357382577569822) (lf 3178789)) (node (lf 4093878299) (lf 69823216705583) (lf 16040943787) (lf 3277151)) (node (lf 11611185315) (lf 1663051) (lf 1144046262788374734) (lf 3473791))) (node (node (node (lf 1286289) (lf 16644186232) (lf 1286289) (lf 1286289)) (lf 1433647) (lf 120960776315028) (lf 3195139)) (node (node (lf 10671562903) (lf 139653681234026) (lf 10671562903) (lf 10671562903)) (lf 16711622809) (lf 1876163) (lf 3211569)) (node (lf 4228128799) (lf 4094107681) (lf 62129722662957) (lf 3408231)) (node (lf 783718705347707014) (lf 5167996997) (lf 141303419347177) (lf 1089608))) (node (node (node (lf 1433745) (lf 102265856147496) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 50033349713947) (lf 3244301)) (node (lf 119307280507029) (lf 105016045559979) (lf 15906676901) (lf 3522881)) (node (lf 14966841503) (lf 1630403) (lf 132507057823949) (lf 3375473)) (node (lf 128104447402121) (lf 5436465227) (lf 25233924152) (lf 17046741118)))) (node (node (node (node (lf 73733) (lf 15704580202) (lf 73733) (lf 73733)) (lf 129204227498147) (lf 1712209) (lf 140754468831420)) (node (node (lf 1812111379) (lf 14630469704) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 139103053717661) (lf 3408153)) (node (lf 120409073885339) (lf 16980091067) (lf 136355549880488) (lf 3211601)) (node (lf 11476967587) (lf 5302198343) (lf 69826438324303) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 1187912) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 1744981) (lf 140754602934462)) (node (node (lf 10268876947) (lf 131956025983066) (lf 10268876947) (lf 10268876947)) (lf 12752044182) (lf 140202699612367) (lf 3227943)) (node (lf 10478020867438799962132) (lf 12819325087) (lf 1941613) (lf 3408225)) (node (lf 15369314469) (lf 12175256455500821782594) (lf 1144045712696787118) (lf 1089543))) (node (node (node (lf 1417349) (lf 17046839422) (lf 1417349) (lf 1417349)) (lf 7449485359) (lf 14564253847) (lf 3293443)) (node (node (lf 1302679) (lf 138555109113976) (lf 1302679) (lf 1302679)) (lf 136901614182553) (lf 128658162860194) (lf 3359035)) (node (lf 6375596059) (lf 1441185969645944864) (lf 68726792429613) (lf 3539303)) (node (lf 26940786663433) (lf 7315497029) (lf 141303419117745) (lf 14630821978))) (node (node (node (lf 1695879) (lf 125355600674856) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 1558295504352788506) (lf 3162383)) (node (lf 6789122479188201341064) (lf 104466222637226) (lf 128108474179749) (lf 3293509)) (node (lf 270367) (lf 55530236715075) (lf 139104127590605) (lf 3482023)) (node (lf 128104447385737) (lf 5302214727) (lf 141303956185273) (lf 1187975))))))
set_option maxRecDepth 524288 in
private def p2464130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bf423684691066210c272854b0896110c21b8a429437026404b853f0a82286a523c5490c21291616882aa94871fec3e18089016602dc47f4a4186f20f4251fc2bb034a075a51ec6490c3928ee18482a69473150427246578f3e195a51bc18706c5241e0c288fb920e01ca472c23d046e0d8a32cc84f11ca214c2a085890e9a139437e88570be61e3c3c9866f0cce1d543bd85090b96063c11b86588dfb20fc1c38469108519660ec87250ff61f0c04485f30f1e1e4c33786670eaa1dec28485070b92172c1b383db074e23ec32c86570cea1bf40038055071602d421c844491f7096c3fd86bd039923960d488fb11c928d6296852907b20efa47dc84f059a1e8c04b80930406082c0e285fd10ae17cc3c7866f0eaa14242cc885f0c8a287442d48e58352026404b809311ca14fc2f385eb0b0e145c42b82cd0406071447d4a3181f611c2472c74d0352139441f8387108628c442b88e5146923ee28488fb0ea9239616082c711ca20ca51ac84f035220fc1c388431462215c04b80930bf21e3c3c9866f0cce1d543a082cd04060714284850d0b0e16641d3885f08d620cc519c63b094e061c2684a31812e024c28b82d5041528be0e28508945b10d42214a2b8b7e179a339c67300a928a616085f88cab129c2558654944f0c24512ca0b0c25288e4b885f691df23bc3c94a21907e287e1c384e48cab122442346538caa194a50ec5490c1d286650c8798943717ac4294a198e56111250bc549142b0e1c509c4e5142323bc3a74a0f8a8628363078a0b93e21e8a504c38709ca1d442214a078422085423d8479021a04441de83b911fd1c4e3ce871287330dc41f18398940b188430f849f1339280e1f68392940300fc07949ff88d222e24fec4910912119c055849b0251242e24d890a93f711ac23249f9922617ca4fbc32b057127d60e882ba93e71c944f8c66513df1e442f949ed932617ca386c77f0e1927ae3f285490fc127a64a9879093cf0b7430449e5838a0aea4f1c60f13c325143d049dd88da182a4a5c3091295247e2d4891e93a70a340f449b392521d2a4d4c5110f79269628b864c8dcf1a143b986e681c7038c3f682c70042007c4d489d293430fec4d24689804a0084225466380e6198c344495188561342383c7550f621c1a3e6c12709211ef64e487e081c703444ee80e30f7a1f541608025003e0b0c3e686070a2e14543f487e1085627244d083b48f7b1ef4195897c8f7b1ef423487d90faa26cc3fa85fd05820b0c3e68951125526ce01280210c8e26ca4d8c9b10895277e39287a50e7d2546012802112a21fa432487f108961c8c39287270cde199433387af0e7e1e9c31584d30c26183c2c3841f061214fc2f281eb054d2546012801f12a11ef63e187bd05861f344be892b03a61194231841702ee021a4eec0d1004a008400f818701e61a7c35086650cce1c943a089dd124a112c3ec49dd894e13324edc39b08cd2766168860a93af129c31649d586de0e924e9c18701e5274609383068aef15dc03346cb8cda1b2a363c7950d8d273e4a2874a939b168c314495592aa249a4e5c4af0c5d2726012802309d1271e0e281e4933b15ec4ce49c58b1e141a4e1c58f0a1127061a08300937f18ac4dec8fb0f5d26ee26689b98c5226de4a2873c92bf18f44af863e936b09ec04349b38fd2112c21589b18e4e26be26989ad8cce1d024d5c2d10c1126a6352866b0f3217da4d3c4af09a226961fe86289347256431449a18e12267e3d2874c933b15f4033499b8f3226663a386a4932f24c4315499592521cf24c9c6670f251aa63ce86a893231bc433387930be91aae3cf86aa931f154c273498d8cde1ebc4c5c58f0c5126262fb89470c59261e3d7862c930b0c7c18049838f5e19bc3bb85ca930317dc3cb89110a1125fe1c8806692fb0b4415c497b861e184a364c6690d9125e625c83cb092125de1c6845492eb160403349738bf2184c4b8c79112df1e943d1496d8cca1e8c309496b88d2182a4b4c4690c1124b601280211259259e255862c92cb129c2314935926a07924b1c4bd08cd25861e6849092bf13142d8808692bb15d42f5495b8f2217da4acc9470bed255e16682ba8e5719ac3954955888e1d463a8877f0e51254e3d2872492a310ac2c783b50c562514383494f85b6182a4a6c5a30c55252e2ba861e9293163c2fd862b128f1e3c4a2c7b10f5d250e283894192521e3a49fc025004613a448985f8927b1e4c3ca877a927712ec2334939873e141a35fc78d0d7d1b7e33786de926f1e3c2fc49358d9219a43cb85f88e1f19ac38749338ade187a498c7950f6924be1cd8506925b10d4223492b85a20aea494c7b10ea9249e1c384e892330f9448c492588d2118a12cc259042d248e389879d0df524862a085288ec31ec43b0491f8c8e18ea48ec3e70492019a48dc4d7122d24661f3861c922f136400d430384320c0a48ac5af0c8a18ea489c74d0f4a1e42488c77f0eb5243e0578444921b049c245490b8932019a484c32311f1241e340890580aa196433a49038b121422329c653000d240626d84dd003523fe00380550ca61e7433948fd8c8618f247dc66f0f1e17ca47cc5730ae2019a47bc3cb11eb12fc24448f3800e01cc32b879f0d0123c6340807291df183c476c6670f4d23ae1cd850c91d3036423248e781961162472c0cb0555) (ReplayFast.packedGroup 6 0x29ea337c91b1095199633280f50cde28a4572c5a90c8128a617f807700b2069c115466f8cca03d403b807500b2015c32082ff060219bc095801515c919be093866e92e325c430a466f80f201dc3ff87c7120216ea332c61b10b60c2407a86410b0e2b9c42b86130f421e8c33786650eaa1e445148a2f056d2b9e03c80770ffe1f1c323897d0b7614dc48080ab060d2b9629b822a95c7132c215883e95c3183c2a9884a95bf016c02b84a295bb032c54f82a895b719943d1860e95b317d42a988ee95af24a43d04ad58b921ebe3d784838f621dda07ac48310ae03d42f94ad393c2184a55dc60f14b7278431440f59576214c07a8a5b10b6120c42f84a70132025c568c78f0f2219bc33287af0f4618a430785870a7e192c2f34acf91de17d255dc0f509062aea333c58f1581120e07a885f14b6120c2538469158e20cc168860b0c12193428b8837107e00fc1618187099a1cf43a0866f0cce1ebc350862d01e20cac068897c959b13343098acb92de1cfa564c64d0c092b1e04a809301b2041616b810494b7120c03c8075092a131a07ac0f510a6015c02d84bb0946120c2538a5b10ae2afe54a883e957b16242834a95935a2ad252dc64308d2182452d8853094e20fc215828d152a19a63be86690e86132a554caa90e892a5632185cf0b9a14fc2c38589152a213a557c0c705592aae1a089fb863e0bfa335c09501260b04163883301b211ac08240f580ae016c25d84a30906129c04c80970c8a03d453b85eb0bce161c335498781b227ea335c66b10ae11a42888abd0c1119ae553883308d62a9c41985f30f1e19bc3aa8507073623a207ac05700b612ec2518645152614fc2ba884b1556215c33584a7012a024c07a8aa7155d19ae32c8a8081eb0b0402b805b0976128c2ba884b1556215c322853f0906261c55f85870bea1e3c3c887990cde199433587550e9a1a9428384e507360dec2328459107e034407a80af075203bc41949878ba2261a555c05700b612ec2518645090611a430285d115552af602d87c7054611641b98394955718244c3c63d00f21ffc158846512bb0ddc1d2448380b6015c24184bb0941120e5558843094e016c02b885f0942120c2428abd10a6261c4ae4ac588da20ca4c3c987012e02642b485e70b0e2b1433787af0c5e0cac198883b0a6e0c1a562c73d0f1e17cc42b84cd030e20cc561c46d13cd261e561856900ee016430d85d30c9214f442b81a70be608a43c783010cde0cac4c34ac38ad2026404b8abf0b0e17ac3248857158326f4314495d909e217c4ae8a6a957f026404b85e90c2e17924aec099012e1ebc337874b0f1e17cc42b8649157e212c288895c957f148404c809700f201dc41f85bf070e2adc2f34abd90be129c4c6883e9577215c2f9878f0cde1ebc42f84a713152ae63ac86670f6a18a24c6cab5131a1cf255bc53f09c926b64d685f2956b10ac2654ab38f6a2ac63ca8758943328642fc4aaf906603640824aad80ae1f1c06c80dd019d2aae02d805709492aa6525866b0f011e1633787850bdd2a9e1638aa5830e17dc551c4cd135b26b43c94aa1865618b254fc3090c252a7614681e68e4b1c943328a9b8e7e2a660c384cc952b01dc02c863d0c76187c30e8a9505ee2a5e0d38228952b01e402d853d09060de41e74a938132025c2d485690bcd286e2a08a1b10a52a4614685ca951f0e1c2214a8d8b1618a2545c49509112a2616a82ba9437152450d864910b528ae515883308da215c32c8a2b106611ac4218a87907e29be4fc8926945728ac5374a8585b6181a541c42b0b121722540c9f909cd29fe2fd891309cd29f600a801709bd29ae2cc8628945729ac070884f00f2016c02b87c70a7e15242a0885b10a628ac3248857058e061c2fb87930cce1d04311844f0942133406784a7002e02a453dc3d1092129e61988966945729ac29f884f0a92216c2a0885314ee026404b807900ee28aa53bc6450c3d29ae07080af109e026404b80570f8e0c24535885714de14fc2a4854110b6214c18f883b14da1e3c3c887930cde199433387550e4a1bc453b885f0c8a29c42f3844f0b0e210c0678445014e141c21a839b1276211a53bc2c714eb0cc4539c18706b929c6322861c94df29ac42b865909ce1d34332879114db0b1c2fc4a6b81c2015c3e38469019e005400b84e109bd29a63dd86f786ba19b633686f694cf16fc2f44a658b32141a52fc7a714b3199c3a784e68cb3213c32c86650d3e1d5c4f8885714be06a452c883714c202bc531c46d107e20cc0c3803f058603ca530c1a90555297e4f882d110ad29764768a4694b70b5441b4a59812e024c101820b038a145c481885291db23b43a74a5785a20a9a52ac42b0b91292e21585ce93e327c432c4a498b3214221c2c38509c919760c380ec8cb3292c1678a490cb206a45258833106e215c41f8a290f261e64333866b0de21d04352865c94a30dec22d465d807e0b043fd8089030e03cc07880af013a0ab4184835d06c6058414280d30d2e197434180730842134a525c725149620cc235883f10860e1c52880af0895294e21b843911fd294604a809301b203fa525c659106e292442b81a9054e292c527c0af0555292e1848a4a949b152c1c484e494970b240c385fb0f261e64333866b0de21a941b181e101e5292632c8837035606b43a68725109e)) (q (ReplayFast.packedGroup 6 0x62a021c037008509661188258872700b41c94299812e0a620c4c0950311075e01d81d6872b00b41ca41c38056070a57cc3e315f10e66016839896ff14543054b7d865626fa5bdc7af0c551e1e3d287868eff178c20785ea8ecf1dfc3b3497192e217da299c533091d1d8e3d2876296f305c4180456b8ad615b40334b7791f2187a5bac22105fd19fe33f807296e709241154b71896218b233dc0550e7219ea5b7c5430c212db6268877d8efa1dfc3a14b6b93c228a25b4c58f11652d5e5ab84608dcf1b9c03946578cae001a37fc7390dfd2d9e11282fe96cb15044584b6383460bfa5b0c4d509b208ac17f4b5f848a0bfa5aec275060d2d6e2558a6a96b3089c17f4b57894e18a25aac54311612d4e253846096a312ec3204b4f8a2a181a3aac5531699120e2418754969b172c3088b4b92de1de22bbc5790aed1c0e3ce870296932b5c284458380c601842c14b47892a18844cbc48b0912094c0a1891900cd245e3d38741122e184a3acc9970eb12d1613c822a9687127c24e8066968305dc1a54b3f885616242a185c8967717d44a0c9410a192cd615582a7029a033a51fc30f1125257e4af8039007624aa4afcb35147e191c4af834716751e1e3c385ee967b0e1c44f4b3b947e2cd41a48086936b00ec4da4b398b620d0c31e4b378a2e2a1259ac4c312292cce2d88b31868e18f2547c435151d2cbe1c38750965b14442814b2b88d2115a51fc647012e026402b8a71165618ec2f4851700ee1ffc4d5860308ba28fa595c6470ba22ca61688606964f0d0431e4b25904e021a591c17308cd2c5e26283490c7d2c3e0a1848e8cff1e7433f4af986e20f4257ac5071366139256fc029029a2672549c4690c092906014802d08b527c6328863a8edf1e743b7475188861d44274495d86820afa3a7c6430c751c9e50e884e8e1714fc30745cf851a173a352c97b107519be3aa87b10e7a2bc2332c7950e4d03d63ca874e80af03d433288570d4a2574233866f08da1c2c24a807500ae1f1c03c805b15be27c454980cf06f2290256fc0f512ba119c556c7c70ffe2be2549c46708da01d402b87c700f2016c4f883d1019e29064fe894385a2240618f82a88cdf199442b89ab01ea1a9423180dd0e16118424a8aad0c3619bc3d1c2b105511e4e3da86a18f2a1a82337c07500ae1f1c3ff807900b61d3433782ff02511d6e57a87b68e17199442b80f500ae016c252846912ba1182337c90106ee29ea335c7950e1519963ad866500ae016c33584a48ccb199433785f10c951d3603b80590f8e1ffc3a6466f8cca217c42d866f10a6026404b807700f217dc3c887930f4a1e543d187b50c1e184c29f83090bce16fc2c3862b065625ec41d853705fd245e09d84cc8eb703d43ad895d08cd1d6e35284950cca19bc42987c70ffe037455680d910661d6c1cd89170c362c3a48bc85f162e0b1c4a185f68eb703642f886a5092a03d423884608ccb19bc42986a501ea01d403c805b0cca1914549863f0c76161c2f987970efe1d6c283839b068229044fe466590b61a94337885301ea01e402d85f30f221e5c3d2877f0f461d6c33285870b52213c283839b0c1e119c2a4884b13e2135c3e387ff122d27c600b80ab14f5199607a885b0be61e443d287a30c7625ec332474d834e2404115466f95be03d42f987910f4a1d343e387ff12ba119c06e890113e219ba4aec7ff00f22572590c553143d1996332883a963f0cac3154b1d81560c0256fc0f50be61e5c3bf875b08c22b7c2314b0f855a0ddc0d0801a95bf0e6c3e387ff16391a9602b805b094203d43528b0f10ae2b7c42984610736118c33587c70ffe17d43cb877f0eb62c762838589109e2be606e890095bf2b7c57c4b09928e18a256fcb0f10ae2b7c352884701ea186c322885f09562c24335898895f32c3c42b8adf108e03d458e885f0c76161c58788570d4a03d457c85f2963b12ac58b8ac0961f1a9458789aa96371df40c3877f0e86134a58ccb030de52c5e04c80970b0e179c2b48b158b32213a589c58f126317bc31489310f112c3e56f864310be1924429861b0d4a03d458484610736211c255862d161e1ed2588c55314192c3e3ca87591389288e511897a961b161c3154b0b86560ada584c32b00ea015c198883b060204ac055846295ab162c56a8a8c960f0a342e64b05851a1edc2e68b038efe1df257fc7ff00f22bfa580c42b075d2bde03b807915ed27a62f989e908852bfe4ea846095fb15d404c80970c9214442f54afb89562b0257cc7970efe1d6c283839b08c12bde26a85ba8d030cc4315467580e61a043cf828b0cea01524f8c84f0a8227c427346838d0601ca576c9430be51a96423805700b61284251846b0d4a2bb4234885695eb1dfc3ad850695df15d453b4aed90662bb44298aef0f261e543a0883f15e710ac578c18709a52bb6576885f01ea19142f987970efe1d6c233863b0736161c2834aef8cd617ea576c833135f26bc3ca874115d712ac54c46a588d61a921a9c3530bf51a96352885f095611a442b8aa710652ba64db84cc935f1e4c2f946a581ea11ac234883f1066215c33586a50c8a17ec42987930856061c4d746a59066034431d8587030e17ec3cb87930f321dfc3ca87470eb61d04352850709a60eac0784ae789a61d163a387448ccb0d043324a298a86183a48dc017024e) (ReplayFast.packedGroup 6 0x2ac44b7877b0c220d3c2e544838aa6319c2414c6585a20ada631c03518c9120e2c78c690c52100c63180350c56120c0b28553183e198c3828a1308060d9c1d04c698aa6278a631cc630aa6319e56d877898cb24146304c638b1e154c2e483a71425120e2c7855304ce09744e184830b9531862018c5f82ca23c24bfc45708b205444bf4c5d8022004c01c4c5b8966273262cc465082e27525eec09101162f7262bc4b30c51315621a878712b5314e21a847a98a331243d44c4f8f421a9c23c4c4d86de0e52625ca39139e2a32624cb030b91307e0488c1e988f0cdc622c5970c5525d62bf89749887162c3154c41886a1e1a61fc94517692fce1988bf30c5930f61618bf8987715643074c398626184a61bc741122e2e543394acb9596183a61ac2c3030e0d82619c1950a1930c60e38508985f0dc41f18394931312ac4c44c2d8a221932615c6710cc130a63368794984f132c0ac84d2984b10a41ef85c8984711ac22b4c21892a115a3adc5a3073e1d6c4e64c1f811e1732405c091101530762ae855f1209306e16b89dc820b03642368104983310ac2e64c178c2e122260ac6a70e79304e5cf88729817302c2444c1188562d1a213c4270a8a1722607c10d08f530362cc88d4981705c42474c0983aa0ada603c6b10ddd30165cf8868980715bc3114c0189222ffe2338bfd86ea10441cb4bfb86720cdc4784bf986622fc25fbc2ed05e20a7c08a4bf594f22fce5f587b297e30c3c5394bef835a157c2734bed8f222fae4b7897a94a7249c1c3855d0356294c22147f987821c6c02a87f9000d2fa61ea84ca97cf00fc0784be580221c625f1c0110ed52f862cc88d297bf108426840e38042007c07180ee97bb0ed441e4bdb8d5e045233ec9110cf92f0e2578bc297b30a7c3294bd7816e03ca5eac6210c3e16044854bd3870e0ec25e8c4370872195a5e7c67f0d060a3c1c08672979b068c1144bcb88da2e724b2c0d112c92f264de862c978f022c04781e8978b19fc339838908950e0621b838108852f0e4d084ca9407280c4194bc1870e13b25dfc38708952ef621b85ee9777004c007803a977314a41ec852c968f00fc1da4a418aaa10a42e449978c42265c30e47d7892a188430e825314822d1c3eb856f0afe019c0a1814d091e116c587c41315f11f5e24a86210c3a094c5208b47161e05340338919091e02a43eb4b0f84a61254520845b07de0e540338371161d2ede2d0862a888311042744bb58b1e1a025d9cb3d08952ec62158b06975f10dc21c8652975b2ad444f4bab956a21ba5d4c331174f16643154ba5887a0a3a4c4c331058a26225d1c56300aa1db256ac54108562b525d0c58915212e7e2358b9d81b2118a5cdc1c9038e23ca5ccc18509992e5e2358454972b10942654b93851a0d6a5c8c0d905712e3e1468794960b10ac5824b8d91a210ac4514b8b8e8a132a5c4c66d0f752e1e3a084cc926316644984b858b322bea5c1c8ab051a292a5c0c9bd0ff92b1e3c389ee947b1664463484786720cdc47d482f88de279a415c11111fd209e048808d09a1208e4238013001e004437c481f8d4e1d845038528903715343c648178712110a409c9450ff9086e10d853c901f130c2628012901710a421188fa900f00f401c8464900721bc59f88648fff21bc2e788608ffb0cc431647cf8f9e1fce46b8549119d1f7e2c485268faf05c409447cf89ca233a3e5c54909c91ec63d888d10a9223222dec0810b791f1e015802905551f060d082a6804f024c01347b18a86154c46347a588b2053c22a479f81ba0ae23cec2ab0552093c0e14795830e0b0c1b1478d835a139a3c5c0571479006e3f5801a8f131f6c3c547738fe61e223b5c7ef0ee51d1e3fb876a8e731f9c3a347358fae1ce2398c7cb0e691cbe3f187308e331f3c39747158fa61c6237cc7df0e29021e3e380868dd71f1c37c40378f8a1baa013c027006d010e01380428083022c0178040810f1f0404340138026021a008c011010d003e00780868037208c00d478b9026006a3c4c82b00351dce413801a8ed720bc00d4747903e006a39cc80f00351cd6401801a8e63206c00d472f900e006a38cc80b00351c5640b801a8df31ffc00d46eb8ffa006a03ec07d003501ee03d801a807b00f400d403b8076006a03fc07f003500e601c801a80ab1bac02a40078dd6001a36ec6eb0db91a6e375869a8d871bac36146938dd61a4a039c73900e5196e39c865a8cef1dcc33b465f8ee6197a370c7730e310a863c682a0851f1e3414746b98f1a1ae234bc78d0d2d1a3e3c6868e8ce31e3433846db8f3e1daa367c79f0e291b363cf86ce8d1b1e7c34646b58f3a1b322f7c7950bdd1ace3d287308d631e9437046a78f621cba0cdc6f9033504fe37c813e8d0f1be435346858e8e1cd22f7c7890bdd19f63c585ee85431b6c150419b8d6a066a09fc6b3027d19e6358813e80e71a1c03946778d0a01ca02ac67d00a9198633b80548cbf19e402a40078cc2001a32dc65f000d0a3e32d8006835f023c14740bb804202ea069c023035d00c601880d2839b00cc0e643a1806a0e821c5c0250715010600f8040885b024421640b9804202e2501c46d158d275601e89d4874b00b45014397807a0e92022c02d072d00de01b8044886702642194431813210c2067c029019d0a5e04b82968537025c14d418b812a))) (q (q (ReplayFast.packedGroup 6 0x2dda4bfc00912fd265e0048996977700245ea4b4380122eea03ec00900f901ee004807a8073002401c407f801201fa01dc0090075201e0048806807b002401e4b3580122d0a2bbc0090aed15ae004856a940b002459a499d801228124c4c0091339242e004890a923b002448e40678012019a47cc00911f1242600489088fef0fbc1ca47eb80121faa3f7c24d05311fae23488068fcf0b1c64b47e3828604a23edc4ab17911f4e3da899319311f1e12282288f8b0e1c4f447bf8afa187a38cc14502551be61fd8c5e8dcf10d4255893083c700240d6876b0dd623e419381e30bf61e6c33685690036002401d803912ae0afc15d871906560b3c1468c350e61078e16082c70552032439841ad801200ec01c892a810f0aa415682db0385017e16681c280bb06b40d588fe805b291415c402981be0ae200ec6450c7900263e382cd00110036373833a80170a240d681e2801300a43fb802d00ba16942d187c70fce1f8c3e287bf001a002c00e800905a20b3c664876b0e621dcc2f981870f221e644b78745154e134c3078c7f0c2612c41ee831711f5017601487f70f8e0034005800900ba129c1688ac10ed501763e38cd900ba0ac4233839b0a0e24443cb85fb05a21fba02ec0290fee00b43f387e3001a002c00487190f8e33643e287bf003a017404281d7057e034406c8731030e0b44664876b0ee617cc3cb878f0f321e6c4888945133219b428485070c5618a407881c918c2077c5068c6d1839017666f80290fee00b43f387e3001a002c00487190f8e33643e287bf003a021c12b805d0e62061c1688cc90ed61dcc2f987970f1e1e643cd8911128a266433685090a0e18ac31481c518c20afc50680d10abe1574078890503be31b202ec00d01b23202016c00d001600243e38cd90fa60b44167876b0e6217cc3cd866d005a00a43fb402d98f629d2014ccd918f6003400580090f8e00a4168876b059e1cc42f9879b0cda12ec006800b00121c640c3879506ba0a3419587eb19be3254320402998f6003400580090e321be465387d313121f1c16882cf00521dac398823b0be630a43cd4029801a002c00487190df2329c67587c719b20b44167876b0e6217cc3cd866d00521f6c015c43513d100a63e9805f00ba00b4014802b19e533ae3e989890fce1f8c3e38cd9001a002c00484e305a233ac3b581c70be61e5c3648ced0e6933ae3e987c719b2017c02e802d00520034005800900560b44167876b0e6217cc3c7879b0cda33ac3c48cf388b60ab4194861b154e061c53a84a706ba33cc3fb49898fce1f8c3e3800d00160024168876b0be61e444cf84e70f1a13940d58c7b19ea26243fb4cf5801a002c00487c705a21dac2f9879b0cda1e3c167873119b200b4014802b12e21dcc1568ceb0f12116c30d8aa7030e129c1ae8cf3865618fa675c7e70fc61f143df801d086a0e241c18785053e0a3c330810d030202dc09f4989801a002c00487c705a226243b54ca78012003400586f9194e0cac1a08ceb0fee0fd43e387e70fc61f143df800d0016007400482d119921dac3b985f30f221e3c4b789450c5a18ac25a85a50cfe28342af855d0ce633c618b8612994f002402e8cdf02560024006800b0f8e0b44664876b0ee617cc3c8896f194d2d765ae81d699bf002c04080df19bd33be06f82be99db2cec1d481e499d70cfc19e808699d316c419e864093cb03444f249f781a227da673c33511f53396322863e99c716cc25f864099c3055c0ac862c99bb0ad42334cdb8c82174c31f4a4584f6075a3f3c7e70fde00a40158a4499ab25bc37747e799aa17c4016802b0fce336c29f851f0a05336e006800b0012335438c8cd90bea1e5c58187e700360a342e5858909aa1ce23f3c4d50fce0034005800919aa3364014802b0bf61e443c7879b12de251433682ab055a0b3c184873119ba1fdc2cc86810e2a332466d4cdd861233646718cdd19c1338e184832b14e53386005863d0c7e32542d8817519bf075c15f4cdd801a002c004864519b7184c3b94cd985821f1a66bc9ed0ef53356014802b19a70b341554cd184ce096c1ad4c7b805200ac63d4ccf89a60fec2164ccd8b8e0d8a665c30914e53326014802b198f0c7c1564cc5886a1112661c34305fd330611b835a997f16a43284cbd88d6116265dc225060d30ae61580409973100c2834cb7844a0d0c1834cb58b4a18c2659c279060d32c62cf867e995f027c0894cad895618b423d832b02120c02372c65f0dc932ae2ae860e99530da41df4ca7953e0c02652c32b16e3129c320433986722dc24e5c5951395328e1b0813b06b532862ca84af0c51327e1878610993b282c3084c9b8b5e130c31d4c998be61daa64bc18706ba1bc44c98a6c992b16c42d7808699272ebc35b80d2992311b416f860882cf0a340f14103820e040c0b38188991f154c215860f191b1eac3a28af099171eac3a28a98991305bc2484c87869e006a642c389070623fa641c413091d32061cb846682d705ac0c44c7f8abe0c5430a4c7d81960aa263dc30905591c1e38383b298f30c94193806698ef047c2474c758602091c1834c738b9224f649e85f484c309840ca821698e30c04182827716e531be4cf877898db0c5c0c0836298d70d0417f4c6987ae0e2a585c62b038a2c2a241c55f0c210d3e2a9858f18d218ac24185070eae) (ReplayFast.packedGroup 6 0x28ac26e84db018e1baa03bc78300b2216c26a858500ee214c3a0874d094e2b8a03bc099012e01dc03c85750bca17ac32285be8b0b1e0c3da84ef0d4a214c02b805b00f2135426b83d100b2216c538885f0caa161431446a58a6a215c3c185f30f2e244426a884f0b12141c1cd874109b2135c375883f01ba119c2538ab4812b05ec1ae409397da17ca02cc05700b101d6093830480b31a9403a884300b22bfc22a4075812602bc02c853510ae01dc03a807900b6025426a84d707a21224411810193e6331204ac53510ae10fc42589ed0f4e025430740938d4a14d442b8457012620cc08082c1059220dc15482ab061206a40df884b0c261fec3d3884f01ea0d9e2a484e6820314d442b895b00b21a94230837708c6024c4198457108601dc03a807912de1c9c37580ab0916208c1b3860f109602562a487fb109d024e02c80950d4a14d442b8093020e040416080d50bee1e444b7846106ee1bac393c4d909ba1c9c42546a580b21a943a6c4d709b21d321b3c43509aa213c29a88570132025c2fb8a190f221e5c057895312de244422186130c1e28a41ef8309048214fc42982ad09e606fc2f288370b0e30c4283836714851a963c986a48ff7136c26e86eb1096210c29a88570be61e444a987fb12de20ec0d48a9f055920ee29a8a8710ad1fee02c807700ea01e405780a9018e122c4218cc510451e4e26d84dd00b21d363758079072e1bf606e84668d4b212c29a8857109e19642a48a8080b314d442b805910be1a9442584a70c1a026404b834f0be62b4442946a58a6a215c42f84a71582161626a8b1480b314d442b85f30f2225bc38586fd10a6161435286370a6a215c25385f3154e1e44419896f12f620ec3098535012a024c03b805906122d8418082ff0a3a1d3416c80a9163a03fa352c53510ae026404b807700b2179c2d48639109e17cc3c8896f0c1e184c2a4830910962d84352478b8e3e10b23c1c53513da215a37ec53510ae282c514884f09aa2b82319c5531425161604c80970bca18cc2f54535907e14d442584d5109e16144298af70dfa217c3c184a70e9e340a3c1c6fd10be1614429842b0a6a212c26a884f0b121e0c02b8cfb10b6190c30e853f0b921e043a284d1030e2b1237ec58510a610ac29a884b09aa213c2c4805b00f2135c1e880570caa18a42e8cb8b0f71161629a884b09aa14442c2853f15fa216c26b8079072e1e0c23688330c1e1e9c3d087ab0d4225143a285d110be191c30382c1030e13342538b3708ce20dc0688be68ba3016c03c85351096135426b83d1109e015c2cc86550c51161604c809700ee01e42f285eb0c8e16fa29ac78308d2210c41f86fd10a61e0c29a884f0cb2249c3a589450ec216143c58a1710b5161642786fd10a6138402b805900b614fc2c2895f10be16643148527076e195229ac6fd10a61e4c3c185fd0132025c29a8a1b0bcd14d637e88530f26145c41b87830bfa0e1c02b87fb01121f0c2c385a90ba214d442f861d10b6285432a855f0aba18a467e87b50cca11b42258a53016e20ca3c9c6fd10a61e0c04c809708da20cc3c989bb0bca286e29f8569142a216a4ddc6fd10a6015c2c385a90a6a217c32a818713751e4e37e88530132025c03b8079109e286c50a885b0c92257c53346fd8f0620fc2158469108611b441986fd0e961d4c4a287450f26341467f85870b1e28cc42f479380ae14fc2a9885b0c3a188c321831f10be2ed441d46fd8f0611a4421883f0dfa015c04b809309ca13a4590853f0352216c30e86230c0217f4321831f0556082c42f883b015e20dc2c786810f26298a3c1c05b00ae28ec421845506e61e0c1ca4b5799aa0d7251dc9ab00f21e0c4258b5710a6192442d883f142a152442784dd09b61bac1cb8a3a9a0f061c5744b578f06212c4d58b57107e341650a8cff10b6163c321885e96af1e0c42589ab00ae01dc03a80790aa6150442d884f0c86137426d885f0dd6163c5ab89c512221edc340883b0c52129c255890d10452d5e1cd8a3b81ba11923c1c4d5109e135c4d58099012e01dc03c878310a61924323851110b6217c2df85e50b3214fc307839716ae1e82501c127091d1e0e26a884f1a0a26ac3c1860b0c86217c16a8837107e10ac26a884f0b12136426b86eb01361fec04487c3051a17343bd8777156225145328509151a0e741cf84b117351e0e26a884f0b12015c2778515107e20dc51d885b0c460c24146842b0b9a1e0c3368795140528ee28a883709e617fc26a884f0b12150c1468a3b1699341641f8d0390b6340659f877912de28a267fc42b070e172463784e499fb20fc28b88370e961d4c494872b1862141c2258a03073a290a5abc94516ad33ee59f87810e8a2ad267cc0af01e533de1b9839499eb0dcc3fb4cf38196115a676c5410a4d00b601682ba99d7005c0674c07980e0bb2664c2ab054e05346644cdf854e336618d831d00cd33261298066988b09746224ca78d0a1ee264cc46908a9325e1f8815100cd2e9621d8ba4992b188430e83231311320e47c83270c410e162ae838498f72e5426584cd084204ec47d4c798c562534670825f11e113b6012802309d9158602a876d0ac1317e2fa89131471317606380cd025530a6641848a8dc30f0437086ae983b20cc0088013001e1cc2004c00918f12f560048c5c92eb00244ba4b778012)) (q (ReplayFast.packedGroup 6 0x32f2693cd2706c124f649e8a4a905704344154dbf858a2e4a6dec143025936e62628db89b7719146bd4db989862a926dbc171060e2de4123822a803b16c400e4db583a60afa6d9c80f1b63074c15e4daf8dfa13146d74d9580260e8c6ca4daf8dfa130c0074cef869233ba6d6c2710bcd36ae2538da9954e21d25ebc00f00261d1a0c0c18117ad369e35c86609a4b349417f4da5851a2d326d1c09d00613686186880a9b3f194431f4991932236024b6c30f17e225b43774bd58b6216bc5ea4d9d8412081c12582989b3716cc3204d99859a34424cdca05019e01840e140ef859200fc2fd899b01dd24d6164803f1269365e1a382b69b2b203c2334d93868219024dcc9b9099d2a5e54b853c996316846584d91967218f42d78d129b1f17742eb82549b1b122c244811f078e019a6c5c46908c12dd61908b749b130b346644d87858e21b26c2c1d1007535ee4ce8d7b1b07187c30e849d001123fe17a82f1053a0a7c189831111fd2ae62cc8ab9149136061468c349aff06cc1534d7d8c4218746bdc57b001135e65058b6e94b329643da4d77860a05bc0954d75867a00426b9c6231ae30c8c19080669adf188430e832312e935b61dc88fa8b7b020c2de458584821612660c23d198135ae095806702de0c8410e82fe9a7317d44a3c9470d01325e17e8d3880af015c64b4cc980ae332266fc05719bd325602b8c948013015c0044bd580ae2f524bac05712e92dde02b8b7692ff015c4bf499780ae265a5ddc05717751f5e02b87d68023015c008400f80ae003a009c0570025203e02b880e966b015c59a457780ae15da2b5c0570ad52b7e02b8ade933b015c4ce498980ae2622485c0571215247602b891c8087015c021406780ae019a47cc05711f1242602b89088e330c1417f816f0e3135a62b4853c9acf015c24b849300cd3596065814b08ad042e330810b0d05358e1698b909ac3135c26c876a9abf015c004861f1abb09441564be380ae004c5f14b2580ae12fc2608b249ab7015c6ad84c50986003a6adc057098a130c008880f0ed5356631e8b43057d355e1f783f108b5336602b8cd89aab093c6a9c151065135461298251055d353e02b806712160f142444be580ae004c5f24d4d882a352e248893b091235260a28d149a8f0d0c17f82790c812de60bb8b789a8b0e7c21083b29a8718bc559cab30a11284e2c78a1313853506249848e9a7f232c45d88cf135e21aa0f1c057001e004c0f14d3d80ae004400780130e2934ee29e84dd1a7309dc1144d3780ae126424d800916ed320e02b8c830c3934d60a782a89a67037415f4d1582da3452698c1771a5934be08f83049a5b05bc2454caf88fe11e40af8cae9a5716bc31d40db81b601ea694c173015917a62f485e3083e14fc56584ca9a4f05fc4054d25841a14a2691c68113c2327a690c38715e9347e3c387b30c61296e52d8a1c9a3b0f941e84d1b892212240a281289a3301842524d17912a154c4484d15815604a2580c3871601344e02b800f17a919f633e8abc9a23074c15b4d0f85aa0c1c0d181d69a170d1c6854d0d898616cc31d4d0b8b6a18f2684c27f0b75341602b80110026003c3b94cf59a02231a5a1c27d154b015c5a145b9858a2a922dbc0570282019a02ec5b7010a16e2011c02300b92e6e0198b9a8df3024437c4c61806a3182634c36918d12f3613a8bcc89eb13d467a47c7833e1f1a4dac05713692d0e0088b429a0703740164cfd861202bc1544cfb802a06e450249e58d421b1c07889e503c9241e0bf8906999b30e44234be78c2613341208bdf99c231ea5dac4ab09952e2e66b85c896f70d0415b4b1d81b20b3c15d4b15940a1d3400a802c95ff005c0944afd81962bde16c82aa95c70b341534ae1833e070a568c31f0c451b963728318958b267c2724abf83a20ada556c5530c1d2a1e1958b710999299e1ae836304ba06ba531c96f1439294e28d8606948700540ce8a0494770e1c3194a33831e139a515c5411501288625789cc9437169431582670a11120e188848294272acc31744e395a618aa0f4c03f0586061c146842b09a21d043a186c70cd62c0c0f48b4709c6292a4f9c38913d1274e3c7894510ad26ee11d824106c5256e1ee84d290bf08e40d7485b895e2f7a42bc4b110a70cd4316484f8a92291c273884b861206a41534843833a070a41fc58b16f62a4241dc5690c3920de50081ae90670054094416182c223ea33ac2870ce9208e16285f88ff7068c18347c38ab6184411c85ca8f2706e4156478386661bae2d2862a8cb300fc16189d28cab06a40f24535862a0d6a044c3fb080e172203cc3cd0911016e146836280b3163c4df40578a6a215c02c885b00ae01e442f805b0a7e29c44298655157d01de66684d080b701dc425853510ae016c42185f30f22267c51040798a6a215c2f9878f128a19544c587990e8a2e6441f8077109614d442b805b108601e42f987990e8a1e444cf865500b202243e18927143e2e5432c823f0a422e8a03cc0790d4a119406c86ea8e9b0aac0538a048e4f05f426646eb9066195429a8aa710ad19562538077109614d442b805b108601e42f98791133e20fc49386550d4b0ddc1cb465588ce118455686588b0b08ec1ad4097859a080a02dc07700b633dc04b41f5857e07d415c40998be6244c274409780ee015c22d884b08aa) (ReplayFast.packedGroup 6 0x3aa613782549d4f28f45604ea5881a106c2f34ea38c8e2ce272ac1cf05012c2671e8b089c6f38f43144e0391a6237c52e88ca87c7122424583e3023e019a4c1c3210c4513fe546858b13050e663b1852880b7234402d8880872b089c1834045872a0e6402284ff07da114c6b38b5f99b22d7c1f444ff808a13fc234804508ae031c27f84f1073230bc72384b91ca913fe1ca804506f6380c22884ff185e280c28e8ea3035206cc71b4ea399a6147227fc4ff1d430e441f44e03808a115c0638807072a01141bd839915a233cc22b80cd018e13c470183e30912010c28e8c0b1d4212e474f4e0399b2019c17f821d0442380a750c51909fe0e4466f8cd900ce0b0417f8221043a1dac39a877300361ce421585890a8631ca74fc1b30022088c0e7829305fe0a8c1014a5d94ba1f2a73bca1b11f539564be82d11cee39525b7cad716dd35062c48da4872b350402284f1185e0e541f684691d3b396422b4e9b9cd200b274cce5918522be474bc0831bd53a5616882ab1d2706843ce404589e20112748c2ad054e0b740674e8f912e3a364bd89e193c21a02745ce3516a210641cb4e898c26183c51f854312f6225261ec89311aa220461e886c9d0f02140eb4e859136024c4714e838662222a740c5430b9539fe18480af055939f605780ec9cf702ac01c4e798e1e1e0273bc17502da12326a0c4f11a81057617982ed02ba045211dc5cd0476172273ac867171e21ea739c4bb0c7d39c6328863c9b4f369c0694e6f851a21fa736c1f51cd71374734c0a70071399e4578e619cc222da643c00f1a0a00446438bd69ccb074c1404123824601ea731c1bb054d39861a788b29cbf091c1564e578246395a72ec4651cb7037426e80389cb31224729848e979b2f3415f4e5789ba01ea72ac2b9056e00e40ea8d129ca705c46f54e51894e39426a0ce47073230bc1ca804500c6350468a81710a3a12e46da8e409ca317cc3c789451c9f18b43148e4d8b32390a725c331112139264888a489c8f30bc1ca83ed0911391619888989c870cc44494e41801e04a271fce250c26287451f4e3d8b1e16644684e399b1638e42324e3b84ee09c412a4e398972344a71bc72f01321daa71ac4bb08c138ce3278bba873313c41cc4639802e0f3431c4e31913a2ad44594e2f84e2080a716c7a70f42264c4a285f30c562382715c14f02a20ab26f7c3970106102c6f74991858e2642714c2cf0555389e0b9816f015a01ea712c97b11210e661cc8e2187da33da6f7c34b0c9636b613f8dac9bbb19344d547eb93f2139231cc63909211f4e042834a8c7305140b78128873313c41cc43e999b20ab21cccdef073218e47058e2107d237746988e1d065630bc711841b00261fac3e94e21867a18e26f7c3410c710e6631c83e91bba0e646f78a0309123884711841b00260112711c53d05fa123a710c37300f918e627886388fa7003c3e946399c4634c41a583e91a62388c47b80131c1618e46178e210729388e1f48c2f043537ee46588e11bf6237a710c0651a75086e13f821b1a751f4e3a384a70fa5387e2f98de90f1d1f4e3e9862c9c3b003c2098a029c37235c47188ab1a022372702c8d31c0a237a507c8e311ae238450788dc9c27118c70984609c33163c44a43e989e20fa2702c8a71a022362610c74d05751f26511889a81c7038c3e447cf91ae150c46e43e99c0a0fa46ee8c29024e0dc424482f90c461f3a539c64b0bce14623e7c3410f9e0dcc3f5437195f20dc403f43e99c0a34c419583e90c4630a430e83091bd6050c6108d150bfa30bc24484a70c6e0d2c13d846b05760b0470c862d0f6a1eec4c9866d0bf629cc4384e199b56238270bc4b90026003c4034e1591d6119a709c0dd1beb0e8c01e43e99bea38141f4864d0a32146c708c46905aa18221f4ce051a6237d41a5827f04e202141f485e70c962cac6f58c289beb30a40b78e0b097e0d1c009800f1be9383e4498891112e317c44a4e0d85b20aa21f4c3e90861382e61784889c13003c00d4e078ee6321c3a34e0586e60112701c7730ed61ce439785f312261f2a3e7c32b06f61f3a700c8cf11ae28e446e4deb815237aa6ffc8ed193d37f646788b91156238c3f98a149bf70d3c46c4df780c601941944ddd9bee37746988d749bef3774698801109b237da6fcc9e50f6937c63d88df1119937de26e8081003200546148df58252018c1ca4df386860d140084df191aa150446d47559112238c467889b11ae23741468589061e1d526f7c17702de12326f6c89b11220d3c44a4deb828204a26f4c945174d273e46688db147223523e7c4a70f9e2f2446988cb11be2e9c4e787ca8f9f238447185f312261f3a6f2cde5147a02645f04de791c227a445c4de58c561ed407a899309d217cc4654de3854e0ab416780ce9bbb136425c8ddc9bc30b6c1534ddd803237742444ddf900621b26eec3c30729376e327861c9bb30a9c15682d9019d375e19180669bab0fa41c94c87990e1cba697ccd91a5d374e0b9816d060d37462328463082e1a920bec17d099a058c0784dcf839237362ce850897af00445eb47bf864a1efa614cc2915f2123a6e5cc29091e2be422d4dc98102020c2dd4dc7853e1e1249ec2c5051a24f26e2c46b19e5370e2358dc10196115c1f68b35001230ae0dd82ae8dd306140c38c2a86771ba419d4dc18196)))) (q (q (q (ReplayFast.packedGroup 6 0x49c7708979060e12f4112800e9e470ccc7744b8997121ff2790cbf3112d3c7e26e81270ed52c7e7848b1f10aa20943f685a511e2241409984a509ba24343b54bef8aba284475448ed97de23b463f4f1d82c2147278dcd671b193c664ac80669e2f08bc0334f158f221e5c3c7896f1dee24444a28c7f14363bfa789c08d011e0d82788cd710ad2188a5f2c00f17c90fe61fc85069e1f0fe42654dd7899a132c670867f0e3a10b41c483dd09c92dd677d8b751bad3c3600486229e171c742164f0999b23bee18082ff023e3bea783c96f1dee3ba2782c32b066222345ba8ef09e071e643a28791133e061c4ad84d307b61392780c0d101d93bfe25784b111e233c44824efd839216942844efb8442019a77cc79112de33c277bc96f19553bd601a80330a193bce77882210642136c03a84dd0e5d3bc64858d8c9ddf0ccc3154eed878e0fca29ac2890a692ade1bd8ab700892b861228ae09dd333c46734ea9871215742724e85830a134a719ca630f21376e4cf896f109d0db6201836d07413696130852c9b1303440784b0b961614226bacd891bee2b8a664c5f512370b14163886082f71664449416182c205ec6ed8975064e38ca277c0c708b5123618f8ae282c31234470817b0aea246c26a851311120b1445585fb0f3619b43cc89990f2e2444386857509f6235c6e784ef0c4600241e984f3061220b43fa885d059e0a8c43a845b007e061c3ca88b91a8a06041ae80f105120582277c5750a261264485849b092a00240e087bf1bc6363c1568015002e08b47348ea904ee0afa246c4d5091a234c6d2889709de38f434087b50f6e2ac45818a49038a33240df8cd309b2255c26b8e68999323640bd8885051a172c29f8dda891b26f42778e3d1b4a05ec7278ed7094e390c742853f12ea15fc27e849b064e332415682c1028212342fd83b71aea1e42742c4ef02f6376e71980090932376a70ec8d1171a17226d2c4ef02f6246c4ba83231c65251e548888089df1354277817b0aea246c44b88d3066216645d387b50f722ac43a28a49038a3a1458e84a7153221c2277c17b0aea246c28985f30f1e251472784a709e63b7426c82cf17fa1a942448e13092a11c20bdc17b128e238447188dd09de06fc57184d5061235e446b44ef928e13bc0bd84d51112238c44d88dd11ae1f3c2c48d6096df27b43b2494789aa251c0bd88d90b1e237c4698da51c3a06fc16682a706122dbc7424da582f6251c46f84ef112e221446c88d30a86163c6b0c30f1b49251e6b0817b128e17ca06ac0d500713a6e15584d709b23a6a4a3c4d5128d3a164978edc9ac313bc44c817b0be622543c8896f09aa28a44494b6b8112100c3bd8ab114c9251e71e894682f713540bd4959819a2daa189c16302b203c20bdc4ef02f63a14470417b89de144c0bd88df11aa13cc1608e4512b105ee27785131dd2229c0bd889686230c4418982e51772211a0bdc8d30b32221442a87ed09e60b041678d6110e2026c340830f06621ed43dd8ab10cda3b1c524835d073e0e740bd8b9a9dd33ba42f944f389ae13642798e9b05553ba63c789450f2e2444774879112de3bae51f86129dd3166453286290736129c76e44fb89f601124acc959174d3b6e29983049893183c3d4842b18913b5e71e862a9c3b129c46c88e111a62a343db8b031dd12cfe5818b3e9aeb1d8c29344ef89de246a695cd6709152f9e70e890c96fb3b6c47a4aa1897e34aa48dc4d51235283e19f8d749237283c26b84d909e6246c5508746923713cc26c84d7141e246c6b08aa195a2331c24a8e69017e11c46e8491b89e6283c568831f054e0b042fd878f128a246c25384851542261248dc4d909ae2df4352849912363b5a5bec07f024e12445fe86fc96132b440e0890a941f13545f38b09141d278e4f1862a96d7359c22d4b0997ce2c2471e8b7d11b2237c4698d611dc20cac5b5862a96fb38f47758b7d1dc13bae26c8ed389ae3b4a584c4a716113ba645388d911be2cfc4694ee78916122408f83c500cd3b961cd8abc9dc7235455e88da9dc3049c4868c75060212446b381511d9f0f942524be789aa2f9a5f1c00f17c536b60098d1319012f9e5f388ab0a26235c767888911c217cc3cb89111b9e1e643a2879112de238c41687f510ba129c309860f099a15440bf8c7a97cf3b3c25384b9097a2f9c4698599157218a40e287b90e8a132c6b0864b083e34cc6d6800e97bf18b4314826b1ace184c266822f17bd2f9e2f987910f1e1e644b789450e8a18a42cc862d0c5209ac413881d0fca23544518be70c1d3b7e2d2867e9d9f135c26c8ecf1dbb1bf476b4edb879201fa76cc3c9002534660328d189daf3b2c2334ed588c203642384ed39d9600f42334ed186020c1413b822a9d9f2ff43e6803c9d9b1244093821d043200f41d18ec49d97135c764c4d900713b1e53288d29cf339e45a34ec5802604942484ea99d52075a6f1c0091bc53a3e74788e09d8734542334ec18856227275fccd91d213af6309830f11353aa613a8ea886070c841814ebb8b32296a75ccaa710e53ade2428c751acd01161b980449d6b04a46f587e300c2021a759c46f19e53ab66f88ead11b53ac625c84bd002538e62348e389d5b235445488b71d5a2332584cb091c0939961498e649d5f225c5f988de9d5b162c67f4b09961217ca755c6bf0399) (ReplayFast.packedGroup 6 0x3c9a04bc03702c2025c2f9878f128a18b47258161012e00dc0c141fb89b61cba04bc9bd02be00dc0fd80971e3a17cc3cc87450f2e24443c8896f133e18b419589c91dea2adc188845b09b639b2188c62d1c8a209c5ef42fd986e0cd433f415f812e3c740b08def0622057c6b383c705fa1374501845509b6117479742fd808a30bc63b856a82bf37bc0af41fb806e07ec78e80971bde359c0af83c709ba280c26d873482bf359c7848d2f00ce0bf44ac8edb0089025e01b81611e3a025c0af88ca8907074c552415f91be22d479088df02be1ecc316832b1e4a3c9a0afc8a70eb60e1c4cf895312de249c75484e5035208fc0af87b90e8a184c266844b061202bc157818705b221c20afc855104a1fb4314862d0b4a3ba204bc037012e057c2f9878f128a3914316415f812e00dc0b0815f07c72e04448415f812e00dc1f1875b0be61e443cb878f0f32267c4b78ef7122225143a289c914363bd4316882702be22342418ccc82bf18b44cf815f143d211e3fe888c87c7025c01b81fb9702222a04bc161012e22a445b85f30f321d143c78945119a07ec537823f10b220a429080370b821d6c31485a5172a158c3b4867f19c2133204bc03702c2025c0c1c5f30f1e2514316832b09ba136c792872e812f00dc04b875b0be61e443cb878f0f32264c4cf896f1dee25143a2862d122218a4135882713923bd448b8c7f19cd057e2af8f06812f00dc2f9889d107a20342e087910f2e1e3c3cc899f122225143a28a1b139a375a01bc1611e3a00dc46588a7012e234c0af88b50b32237c2a481831a46225a0c1c59911be129c53187b30c560cac77089f91ace34ac77383e30912116c092876b1b8216dc02183c31d3d057e46988cb142e237a04bc15f094e058404b8d6700f2122472383c71e31025e01b8f1d094e057c188889711be058446588a710aa20943f6822f0ada0a540dd8045095e12c46e0804310e2025c3d387ab01ea1d141c28847030627842698587083e058453948478ce6211c33f85a51c59025e6558c39096212bc42a88250fda376433987b50cfe2ac42d280970a110c466f78f1a82bf00dc1888897116a237c78e88a702c2232c42a88250fda0764239838717de28542af88ff1bb21e9c3d080f50cca2ac436f815e91ff0e1c3da87b301ea199455886b102bf249c2218c93086e063c0c885090c4e101c47f815f026d0c4601b88a702c2232c45a838711be2fbc50a855f06221ed43d980f50cca25bc493844b0c2606a473f4def8ada3cb26ecc4af096230e466686731dbe18aa58fc22100ea06c43b54311894e136c25784b1163e0f1c78f8490806f058478e81d908e600dc1888849103228f44508dd9118d0c4601b8f1d03b211cc188882910b223544548c0d1bb317cc6c6c7910f2e1e3c3b18911128a29245328ba704ce100c630839d02ca1a0c36786bf146a06540e64311862200dc78e8d8d0be5369618d8e629b1b1e444cf8ab71b1a1e44531879112de224c241878f128a1e5c488879112de213440e87e511263bdc50d84af096230e447d4097838a025a6c6c791094e298c4fc8d671a5624342448ee7023e049439c80670786004414981cf0366116c0658043012d27e618d868983762b8a188c03702c211cc34487e11092206451e88a1118e23342f987910f2e1e3c4b78763122225145248a65174e099c201839d18c21b34367860f0c2615442a78311077e36920fdc9f903f51a2601b85f30f2e1e3c3448911128a1fc4414885911aa22a445b8a4914ca2e9c53783871b191a263c88dd912de254c50e8689109a207478a4dd99c6622c26c6c267031e31845e889e897b706ec6ec421f80fe0f4201bc161006e14fc10f8a0d1199087e01b856b0ada14fc2538161043e359c6958489028230bc22d421f8be61e444cf896f0c1e07ea01bc21f006e05846c6421f843e011401b84a71e3a07647998def116e22a453785f30f22267c0fd823f0f2e244435883871132216441487f108e612bc25889e9026f17b421c8c93031e064428486270b4a0bd41768677026e2f6a799cd671a5612241e385b708b537be2f9803717da37ba0fec14f1c5607f41544def8fa2202441c8f149b1b23342f9879112de389210fc037094e3c7410f84db09ba1dcc06e84671bde07d2694c0c719a5087e78e85f30f2225bc0dd8a9f15c506c60d8821f04a9010602083b48e2b25ec445470b92f61c5201bc4a702c200dc29f856d1e3617cc3c8899f12de1c2c29cc8cd03f722a450f88b6806f058401b8f1d0be61e443c7896f128a233425384db1e5a184c1848d8d0a72089c112872f024e12444bc81fb161b0f1c0a7806683f73b84694800e806f3c742538f2d09b6363478e85f30f2e244477a8791133e27242538f2d006e07ec1008f33161a0f1c15382fb09212c360338cd9029e0aba29ccd2f05fe0f1c1958b0d0a7900de78e85f30f2e244477a8791133e27247968f33044a089c3258f1d0be61e5c4888ef50f22267c4e484a71e5a14e41e383eb0922179c2d580368a73019c29c811f092114e60b083cb0a7210c45394f33894e34bc1e384dd0a7a16ac2d68491006f049c0928d05006e3c52697cd2f00cd3cc612a8075035206c453787349e5b0c6c14a8f2c9e5f00ec4ab4f2d844206ec12a4f2b8012188276dccd91db53ca675d88d29e4f137426d876a9e4b)) (q (ReplayFast.packedGroup 6 0x176c1f9832717fa3b0c245478989320022191c15d0eb60c8c1908d4f006e242c48687471ae205842458489132e0bec17c81250a3a0f0c2e985dd1caa2f5a3adc15d0d6e1a3634686208d6f058448586890a391a362eb862286db00dc46b84950932242c24d80371172058446788e10be61e444cf8a4d0f3619b44a9822f05c218341b6868d06020c14195824519be0b041ae8187059e21d2346c161024e2f6c28e45b7843a06dc6c7436d8fea2174372813d0896089e1c388aa82bb00dc1b687a7044e05721f1c1c5130109de30988e2844f2a7c471415d844e00dc471836d0f4e3af2000c001053a06440ae422782c200dc1b687a7044e0f8c0b0803704ed0f8e486807909ba1d1a113c8e304ee25ec113889a86db00dc188c9ed11c109de47188e10fe62832113c4db044e137413b874707961f32113c125044e23fc6954227824a0c041828173044e1d1c05683038922053c767427789ba2f5c3a3822500e907ee13b83008363086417f4137892a2674072c83b0c3a262456f81431b95025e00a80ce806f058478e8037012e03944698137092a07ec2538ab9097a06c418180451852175c53e87e313390c0e0e2845508ba255a0fdc037026e12540b0848b0912265c6178bfd0bae116c0a08ec3092a2b4209bc09701ca234c78e88a702c2232c41287ed006e076445a8387026e07ec2538a6b15721ed43d980f51562249c2728ec7031e14fc2a6839d15a20c4444b41fb82c23c7404b80e5114e232c45a838711a620943f681d903f6225c18187b50f6603d4558892709ca3b1c524818f0a9a0e74188c0d319261adc5ec878686072ea444b41fb82c23c7401b809701ca04dc245811f13122b4209bc8b511a6229c46588250fda0764485822f03f60cac1988897026e121425c84bd06062f8a0fdc387174e37943da86651562110c524818f192504de24c8d7112160cac6b18c7505fe11c42438ecd08c103960b08097006e3c7407284a71d4e394409b81b1892a057e0fd8c94826f076409b85f3094e1e3c4a2815f0f22267c535836d1161057e53588a2826f11cc24c890b045e06c2072c097006e3c740b080e5026e057c46385f30f1e25147258ba682bf0b842f988c7114228f442484730f221e5c3c78763122225145248a6514d62e9c1338403073a318436686cf091228d41db8261046a149a09bc0970622058478e803701ca076423983e3026e16640af848b1c16265c22d85f30bae05046f587970f1e1e6c3118d151a6224444a2866d06123bd45248a6b038a363415e808d011e0b041b1415f88e617cc2cc87970f1e1c3448889451dea057c535413787c6025c18881611e3a00dc07281370916382c244845b17fa05046f58d1512c504de0ec88b114de17cc3c8878f133e251450f823f1c9e11cc09b43e3812e228c1888e831c3d0db650f853f15a10c4601b81611e3a025c072899703f7175c568415f9b1a21041c38bdc81cb076423984991216125411785f30f1e25140d880e5027328f42db40e58f321d143c789450f2e244430681d90b8211cc77a8137104e29ac31689cd114622c444980e517f504de3c789450f2e244477a813903f61e5c4888ef50e1a1e441c38a6f17ba27a40af8ef5133e27243588893095e12c409b41b18be61e3c4a2879712221e443b182e10362212451e88a1118e18ac284850714d612bc133839d18c21b343678261146906c63c789450f22254c0d88a6b114622c41c38a6f089606a405783e883631e5c488878f128a3bd409c81b103f722c4420815e83631e444a9838714de112c0d480af198d057e2cc8d8c827320f4451889d174e299452484af0962099c331870507420db41c189e8812f00dc0b0815f012e232c45381b103f6225c09c8569008a27847864139892a04e445a41fb8ad201143c489e10ad21e246b941b19e3a025c45381611196057c01b8569062222d40fd8897036204e61c388550fda148430685c1121608bc3fe87b50f661ee43328ac50e8a112c5ca84cd02722e8a0fdc68d1de1025e0af80371e3a058404b875b07c61e2478883c7140613740fd47899216121448b475b8f1215a4022875b08b617cc3c7894509b618b41958e6c8eb727e42f9878f128a1d6c42349f98f1217cc3c789450ad20114316832b16ea27861e383f30bb618723c4c90b090a17cc3c887970f1e1e644cf8911128a1d1448b89c91dea1e2248bc32111ff0884182409782be00dc78e8161012e17cc3c789451de61ff44484097862217cc3c789450c5a025c782875b8be61e3c4a2862d0c5216944e687990e8a1e5c4888ef50f22267c4e487fd1116287c537823f0eb51e26485822f0c5218b44e685a51d061d6e4138b951732339a346c2950ad2136c1908b1e82bf00dc0af8f1c8b6f392c31543118ad2011424a848b0912188c03c845b078e16dc72b83211bd5039634686db01c90bf6048808d09a503962f987970f22267c3cc87450e1a254c1c38a1f13d2112c2b1843900a210944ad83b501ca02e20afc4a70ad2057c0d8c489078e3c320afc4991216002434440978ad2136c7788321052a08840d88f3100ea1e2201bc161006e025c0af88cb1e52237a0afc097006e0584753815f137a18a431689cd0b321694426881d0fca228c2f98791132625bc17e855f150208f4308415f981a2b0204bc09702be00dc757418389de) (ReplayFast.packedGroup 6 0x8040f9845f05752c7e24a895895cb0c943444ab7956e22ba56fc3470c812b060c78b508253020c00b83c90252124255bc58919d929ee1278a738286019a534c4d51463007428c49f9921627b630d8688908f1a9423347898832353234dcd091b3e00022f3c4d70d4a0f446a5418389aa060c12a45398c7e09fc29c45dd803a27c400045d38be61e444b7822d8c1e184c1878d16826f0fc4244401d800212ec000814b000212ec11680010bce007404281370002144c2e98cda826f00042ee8645026d177611680010bba179e2f38cdb06922f8a2f3c34719b5177600085af07ea08b446f801d0a26221444b88a70c4a11cc5a8832b173e21c40c382c317e200fc37886f50d421d1407980f1099a05f404e84b700621a6c39d422d800212ec3c4822c8baf0d14770807a845b000425d801d000208b42ba8645064629c453b89151216126424d824d0862179c26b85b119b61c7c1e88c88845b000466d8001045200041a3801d045a144c2e9c001031e36b427984d9059e11c4709422d8656007428984fb0b6e359c116888711520b142fd87990f3626643368c13030e00fc1ae80f3038239fa116c01d09f616dc6b385d7045a07045138e3a845b007427d85b709aa282c11645b78916116c0b78dea845b359c30981c10612363c0c1c4d90459007600084bb0002052c00e406f863616da00ec06f0002060c2e98cdb003a2c922e9c06f0002060c32285dc86471914423418380de232c00081830452174c5a888df116a225c1878855104a1fb419588a70323184c3d380f51d521e8436f8665070e249c50a84430896157c2f6843705de0bb409a81910645060e03780010306177466d8b2513c316c431e45dd86920d1c5508be2830700042e98b51030601bc46f88cb112e0c3c52387a701ea0d9c0d487ad0cda29741bd80010c6e0cac2ee88df112e063c6e0887117e20b041618885068e0aac6f580c7008612441018ed91b09060e037800111a616a40c188470c7a01bc00083471649060e03788df11a6175c4f086ef008a00042d4806f112e2d4419584dd0306370426d8d6710e21dac5f880c705820aac0dd879c93c3225c5f588de933b0d046c88d5880df00041148001097600042e98d93000201bc114471f9c82004c53d453986923412114c4bb04522a8466d81fd8b6236b40c7c4bb02e605bc600406f800212ec03740ff8f8a22a2037c0ff000219140c7806f0002175c02281fd091613bc4ce812880df03fc000864500de063e2f9879112de38fc46a899f0f2e2444358895319b60cac45b8899119a20a43f8851d0e2a14e40ec8387124e15342258443035202bc2f68c93031e085428682ed07360c24233846114620aba037c0ff000219142f9879112de38fc44c88cd1ace08bc2eb80450b8218942398cdb065621643f8879b0cda1e643a289991b8221cc55381871e060b1c1ae836109a60c341fd865f120a1cdc36b871f096e10b403789c9862600fc0d7499d82de336a4b1c4dd00f925664ac848a863b003c009831c92b337ac22d4917897623fe1a08ae4908f16a431d483b919a249c45b47898002052e1a08cda81ff03fc0a5856b09ea07f20a5c0ff008a14742f9814b03fb01844ac414b808a00040a58065078e124c0fe87888297019c0dd8def09ba1e444b7814b09b634a418e40ff800216a407f85d7045312ec31d40ff8002052c2f9879112de08a407f84dd09b6147447b831d1076336c2608d99001d20ee2f98791107625bc18e8347001d20ee2608d2c863b1c2c3b94229800208a418e811f138108a607f800103fa088418d8c6a83fb01142d48067078e3bb471185db0c7903fe00080ff029719140ae40ff8002147407f8471029607f411447158e2a22a2114cd190b52129426e83c71a7614f46cc82288297052c0fec15103f9052e68c85a9094a13741e3853d044a052c1a28c971076124455084a7154e30720a5c4db1d1503fe16c88ff09b6211c0a7815102960abc0d981ff01aa03fa423cd1909b60b642d484a5065213741e382a71c1a14f442387c691ff23fc0a781511c1923fe16c85a9094a0f1c29e88ff054e0bdc5a848ff83de2dea423c0bf00f920ee31b8c9709211f362c985c3184e23c21f3c4950c42187418f800907de0f9c3c4ce5908b51ae65348ba68d6f23e424d868d9212188203ac22100e914ce24c8d710c3d0e16093807e86db126430e423f849e093410141cf91f2188a0b0c11f0a6634ba0afcb9d163a2e4425c84bd1369057669b8c8282930b342308a7d06ee137c0d08a04828f35446b340018002058428c40e5828e0524154403790c625ec4394001870a000424a868d01ca175c022845b0bba3c740ae803702be0a942778f0d01960a8c72c84b9097a010c10183c517ae073c01d40e5892a0392000c161006e233c78e88ab11c222e40ae83850be61e444cf8a1f094e1e643a28b9514de08fc3fa885d1732198435c86730d521ac40ec847302be034c44d836d00020c24346436d870a1e2435b415f870a057418f815f1216121448b836c870b00dc0b088cf02ba23842f98791133e2adc46784a7115623842f987910f321d14471899f070a1f346e08da88f9b25bc4a988e111c61fd442e88b917320e1c5538c7f0cc2379c225868f0eb710e405c43238ce62ebc6e3865282bb1d6c0ae800906461e242bd80450c3a))) (q (q (ReplayFast.packedGroup 6 0x3c940938979067a0cfc6434de588c22ff42444bcb81ba0cf419f8aa5057527d606c89f48d6f2f2c06c82d7172212e4507802c8a671adc2994de385aa136c26e803b0f3e049c06e833f12f226d415d403b807200ec15d4de188da2f2c06c84b90d4a11926a1c32b1a8537660df8de099ab33543ca405b8402016a6a0c87f119a35044634dd786822afa67accf51191063e17d818f091d33d64668cf5114137561528304907f22bc45988b9116220fc43d4161830e21d203ac31f02c201d40d6416192162b442b881609b9714446e3c6471651370e54888789b6f3364033811f1da136c666c8cdf0552070406480669613135418f82d109b20a9c5848975023e31c24aecaa51a2625726d4c4a71b25367e63a822a9b230b545bf4ce78856364264acce71929364633a85cc945f0b545178b7a97770d1431f436d8c862eec1b68d7086ab1d043bd85cd06aa12c42578e850ce90d563da877b0e82134431783550b99363e74289049b1b16244b1c2870b9514ce299861c89830d1426045d792c6049c65b44c1824a0e5404084c10bae36161e68ec492c7136c4b14d0f8572343c15f4d739cce22e26b5c4d514d1325e4a9896f192e1e1a645cc8b12f535860eb81bf0e99357e1698db093c30d1c32389e09aa716246944d518b1222c26a7c649166d35363238b369a131444684412f802a04ba681c0151a05352e25e8e168dd302343744d3782ee34da6a4c2d91b8531ee21a847e8eab17043aa4827904e31ea0b0c16100cd31e60478c78825f35ac0974c878026321a374c01f0dd134de0408db69a6b01946af4b5f80ca2d7a229c4531d31078e00881e29a6312ec6a5415f859e057a31cc63900f132a624a845487af0f5c654405784a6015a697c08d011e0d8a65acabf03a20d1c6ce4aa182fe13320aac15502291bf61998cb481ef2a8407b84d50df92fae4db86808dfb057453489f917d503de07b846d146103de07b86fd091612245ff80ab1d951bf607b848b09122fec1688e95055606cc0c7c37909bd03de5508d2f01f2063c16e861b121627e430582a7055206dc07b802c831f34bc550861b031e1bf2697c0f9165134b619886b89a53150467f4d098c922eec2ba861d09ae242c127824d165a37542f54ce78932126c48589890c3e093466dc5eb0efe10c20c7caa10c86063c4af8aa098a31aa408a4aa185a231420fec63b0c7e2a840fe4c5181f2182c2368c50999b1ed43d986650bde25bc64bca9f0fad324e0df8ae2991306a41574c5194f631442454c7782a605a40c54c6f919221ac0c384d308562282628c4911a320f946a98d3509492efe4938a4f177d30e616f887494f72fec15482ab1bee29ea5fdc0a90282033a37ec2d10df91f5e2f6890f05511bf6154814f019e005c37e80dd0f3e0e5c495827b01060d2a09cc3f107d617aa07cc0f902722fec3eb84950bfa115c24584550282011447c8e98986f0b4458a4bfb827203e45fd85151462180c2fe836d132e126c26a84d909ae340c38f4c2797760db40044bfb97f603e409c8a310bfa05744cb8a7d0932126c48581bb1bc5304e12882a6907f150441f4c0191ae15045488c6f09cd2fee07c81390a362e8e32487bf121635f25aacb5517452fae03c848917fa2f6e26e84670dfa00e259fcdf11c363ab43078bdb0f5223244508b3f118d2f7646d858f11c51c7e03d807f00fa1c7a3aace3d0b12235a09cc0f90eaa04e45ee84691bb92f7e0088e088eab03e43aa8bd98a2a0b4427947078e0e141a590ccfb00591d5609c8bdd0eaa238c5908ead17ba2f620c8c1a905a206423aacbdd027237b43aa88c9119e163c5ee8e8d119d2f7607c8139146217f40c7c63f09f618ec0c78d0d04fe36b2590c1390a351d5609c8ded0eaa37c459088d111ba16646914bdb9c360d3c7308a1511491d563aa8bd981f2137409c84db1c0e1bf406e8bfd072e24ac248808303de37ac66947558eaa29a407c4b7584960934156475581f204e45ba87549643154c1a788b9164222aa5d4cc510c1d2e8e6b0887a964337fc5904a4f8352293a5bac34f147e23424aac38705520a9c05781a912a904e607c85110272145c5344a319462118a534c2d109ba3a5401684db1cd104e609c80f90d37249434d8d8a947f298c51ec7570f6629245d381c513530cac632422988d226aa09cc0f90a2208a428b8dfd147a04e446a88a9119a39145d382d10f6a03d449381a903232f2c58a413981f214441148dfd147a38fc3d387a101ea2ac44a289a91dea04e40c888a31d062e9a0c8ca171126213451f8e43032128462a48a110f9528f645b888d116222bc45c851f0a92348a518c4610d372ff40c145dd947a233a28fc8b10b3222e2114c0f90c8e08a227dc63b09f618fa1b6c57f06d903e6000801d14d203e42ee87890d3513ee3c48d08830712246a4849081f329a451884fb003a000428f81831b922c7c3c485bb1a122d0c13c82730c7e03e4485861b0c2e06f412a4183803a060a28fc01d0a3d048e03c812309152c963b087769583225407dca9110ed03e6000848917fa122c5ff8e351a2a11c407d80f90286080c27e86228bcf10541e84201830e21b20f9c1bf19a5060e5348a3100022b040c1848903e62ffa0c1c0010306147a0f9cadf01ba3b6476441838c76186c30b849912162d440de8e3b09b2179c76e81831c26) (ReplayFast.packedGroup 6 0x21cc16385fb030e2a9c3cb87990f3624444cc87450cda134c1fd84250e8e141c2c3859d16a20cac1ae8361061a241436b89c911e11d1e1cd83ab0e8d13ee32884fa94171944241471f94161c7a5c9c2950376082a38fc4931ace125c71f86130382136426b8309155e1c7a5c6cb7d1ace2e341a084bb1b2631d42d885af024a25725c6c69b16fa125432883411ce52df625d848909162ff45c68b9308ce02ac0b68d1317aa2df46c9895909b230ba5c9cb8d097612245fe848b0d36119c055816d1a262df420a89f11b2613646178b1e923b0bec48e8622971b2e3425d8489010a2be40408ce912b10a461488b08971b1a6c5c68651097612240428af9010225641a1863e971b021425d848915f202044ac83430d6e27ea5c5c011044637cc17f4b7f868e357a59fc903118d2cde46d88d519da2332590c54117152c2621885e4960b234c465854911bd24f649e888095a7060c1e8819100c63452544c3e9063609141824a7d830e21aa34dc4bb1b1611a434d834106ee3a2a25fce6f10d61e5443f4385897e0f2c24884db0709239e53e8d1a828f11bc67980cb05ba051c23782dd11ce01143054a5f89ea01124cdc99b0f3904a62488489028a04a20c4c125068a28ba072c0e5031128fe73a88b2945f02044d94a0f95a618a24fccae1060927762c589209367367c183461586ce185210ec21d060920fe5c988888c2b2f0445140f79be2185452f80f690770b54688436d86da21ca403c52911a11c5626b84d900fd1c1e3f7820a8d6f243411182191dce01f22eac891113622541a7889886db21bc1a7886a86070acc0928ee1072a01ea159c081010636120fec2df16fd03de6f88d411191006e00d84bb01ee191c0fe40f7803612ec07b8303003612ec07b8de10086364c2c385d506823b8431f836d05aa0acc6f18abf1a22037c6898df116fa384c68c85fd0532082c0d48cf509ce26cc51745d58976190c241c3410c7d0db600d84bb01ee13641b684bb06823b84769443391ba154c467442f8fca207442688fa85371f8440c884911f500e601e803908cd006e00d8ba3053603dc25e84b9094e0b4421784330906378458a81a90baa393c6fe45d58f6a1ecc07a896f1c7e20ec38a448385a2144426c860b08ba00b2219c01b053603dc25c84bd1ad610be28b8483129d107628b805c83f707ec182429b85360c0a139c5eb0bc209cc14b43038d6e0b446818b15034200ec26b8e9515c22fec6ea429b8036145c20e829b0606378c6fe441d8c923252159c2b305aa2a242338bff05720744248833f136a049c6fa42b385aa34441598d4a85370c0c00d8d4f1bc2010c16a8d110a2e2cdc6f1860b14fa0a6c159846701be36b43a681a9037606cc6db8063078610bc067841d0552161c2ea83090412071421988af116228fc45b443388662d243094433919a22a446a892713662922159c2d51a220aca181c01b1a120b5468884d709b200ec09380dd0f3e02b419f8bcb17ce12e4181418f948210ac60c8387124e08ec1da84d103b61ba202ec2df13b9006e219818f003603dc383846d08ba017459f82d116411c1e0c78ddc8867063c326801b01ee12f425c82d503d2321c0e982bb08ba18220c7c01b01ee12f425c818f08ba10cc495418f831e0b44383851b0c151c1e1688bd90c15121e4458bb110ed063e00d80f7097a12e40c7848388ba255c219c9b512f9063e16a801b00ba03dc25e84a71a962dfc30481d3086638f471b87b51562141c1cd846501ba03644fc8c210366137c75a8379091d017626a8a69003603dc25e84b905aa017422e84830575017616a801b01ee352c0e984dd12ae136c06e803a8037379c02e8b3f031e11b402e864d1bce135c26c801b01ba07a4168802c83d30b545a7419189223474245418f9bce017459f814989ae13646e880dd100d01766f38b0914fa0524219846d00ba063c41f8191094e12e422e848703d22ae40e282bf141e0cf475884de832338f453e8707032203442338bff0d4a0ddc248848900fe047c24c81a11d7d265e1958ba6907f20fc195831f1d2a2fec18041919c7a2c144cb88a510de220c0c382c3007e03c434f899f0322249a4cbc541132e1dec07a819109cd2c1646888a310da22045c683871cf22ec24cbc5411aa6370a383c8c910fe21ac450803f030e0b0c2158bb10e0e1dec1cd86a10e8f3624233473584022e3426844879192231c43588a1030e10ac6ff44338e6a22e20c7c2d51a220a6c0c782b3897212f422e8aa515110a6e22f86a506ee2a240e8807e831f0b54688846d0086119c06f8d13031e0f0c1bc8d7100fe07440d38d9d060a17f42438996831f122420e8499086505266f08b091bce01740a48de5031e233c46e88890eaa30040d48c36831f38f46a5833d0972129c28d86a50c0a182c232874705662c140f486290f661d8c692862306420a6c14081a7031d349629f86191a4907a646888a310da07a44404b059192231c450887f160a2a326f2c46106ee201c0d384630a363794302860b0c360ac417f41499bc22c246f382d51a2205246a5c4b9097a00446a54d11867a34423a3c90b090a186c10c83048e6b233c46e88ab1aa6235a398c49b12160e944ba81bd0a05006e39c801b0e8e01fc03e807b0e621cd46d681870856129c6ffc4d1136f26dc5354de789ba135426d80751c0e)) (q (ReplayFast.packedGroup 6 0x6c462476b8c9a2a4a39cc1c100cd0e761ce839f11e508de27385cb146608dc0ed8da68e6318dc6d9405780ae360a38aca4f088d1ba63d786808d3725042f9457987e2128229bc8d91206234a000c01d000114be0d981d1040d12ee142832d1869041e06682dd08de3594083426d852e09b413882fe894b10d446243b58e52254c386873f076a117e37484d288630aa466f80cd04a2019a1e4c43f00350dc645c8227119d0c4e1ba88b483130624459428380262f7a10fcd13154a1a6a102c54f0aa219820d8c013001e004439c41378b1231ca00ec01d003604da0c4cb55116d060e7158e90826f12ec189818303120dc400e8ce30b660f2c4bc88f70862047468c84a5026e34ea0c1c21f0626237c0c48897036212ec1b8878916a20cac0c1893b1a620f2407c897b061e36bc06c82b1056a1eb43b588710cda061c5f8835f05860a0c44281b30409060e0c48371043e234c00e88b50626237c70288a7142e060c4654313831206c425d83130a5e0dc610f81b117c6037c352893a8627062425d83130a6e1e2431d80f90106007420883a30912239c4858617074a07042814313843e06c425d8be306e21f1a0c4c21f036212ec1a08d930c7e0c4c1e184bb0362087c1898aab03110c4e1a08d93003a0c4c4c1841508321224248893b121603645fd8b5e8313087c0d884bb03122f8a0c8c1250321087e25d8959043e2b4c3c489f108be060c76e41eb8af217920c1c4bb0f1203e404181b1003a10441d1840b1a36122424881831a320e9408e85770bca140c14b81f903d60aea22fcad30976256410f845f0a6f24ec06c8a3088bf1e245a889f10a6e020c20888e6884f22cc58888ae878716bc328421f884e135425d8959084e1c5426c80830362117c4fe8daf07860f2410f445f89762564213871501f21364709801d08220e8c22f8a3109121cc4167802c8e2b364c20a8714884f256425d81b1084e23d42974427803a256425d808315a6239c208842695a712ec4ac801d1b2610642134a31803a11c45184959897606c46d68349097606c45a885871b5a037c49d839b15d90dc60b9816f06e224ea0c4c125031200640c847c792b22d4229bc3cb0b66007421888f70922346408e856b1a7514be2d983cb0c76020c29788f7092214f430d8deb0f8e0ab2189c8f517c60acc1a2853706252aae1a08ce3060625724e8c641197e18fa47ac5b311ea18ea29bc125072a01ec29b89d091eb0f2c47a8ef10c2e088429e4a37817e07ca4e4c1bf0a05260e6c9834112b333942dd49239946349a38ac7150921245e122822a8e2b049c38a47e3837e0b6415347a38516151c2e54313868a190206bc0d706251c7e0c3886486eb229c1c388ca8363007400d81b109760d1c31f86410b6219420d8c1b109760074040808515be0d1c2da8b431a66346c38f8375084d1c7e0428ad303aa01f2297c52f182d109e76a893a836312ec18f81b0863b109c67341b1863a06c448546b78616241234dc95717c918e610084cc8baf3b04459437186e212422dbc22b18d507561a381d5057d12fe25f88c889f728dc43144c180ae3572226cad70a1910c604183cb1a350e161a38db486ff23543ef88da86e310441ba81908647372438f41b1868606c218ec6b719850a46634892307ad092e78680091ab904a61ed84ca8247162446440ab8ca2356200ec0ab09aa02ac25d831d0b52048c07c824b0d36007405584bb063a16a409180f90646125c6b384930ad604a41488be2864702ac25d81230c710c7605584d50d36007445388d9085612ec465831d092a237c2a987e317510c7618e808309761e8c055431d82460c740428370863b1a6c00e8123097602ac5f185b506fd048e00e84bb01561a6c78d85d7070a13ec2608be2803b12ec055869b024616a400e824b09aa0c72125c0830646125c6b384930ad6137421885e5049a092c26d8aaf00f50c76091844d015616a425d8639092e359c2b5831d0253137404283cb025201fc29e80c70f8e397a191c0791cae122a18ec1230be61e444b7844d0d36007405584bb0646137418e80ab0b5212ec2db86408c7301e472389588b6f18e41388e470b6e125c249856b16111c7e0b78640889b245c0554123897602ac34d844d09ba048c2f987990e8a260c4f8858709aa1c7c4528b1111411c7e2f9879112de1e5c581897b0e3d0dc605584bb09ba048c34d83711b59260e05584bb09ba048c518846b123b21cc4548af311b50dc63288d0c8247125409183708fc7161c4f8444d889a02ac25d8f1b0636019477d834512ba0e1626e83848f4701e4245839702da24ea38fc8950856172426a8d1689f712542b98982889b1a6c25d80ab0bae16d4040837f93e20dc624a8b1f00f213547234313859e0ae2055c69b0e3e0dc446f88a709762e3451880f9112e13ec235830f10e202ac6b3844d089e0c4c0e085790a050c4e0c388d311be215441287ed1196184c3d387ab0f5a380c07a86a10e8a19b41bf836709a613340d48421075a0aac66982c1110a0d8c18980f101e60a140d5809d11e502ae244848b17fa119c0b680ab1bd62f543f187a316a10dc625d8495091612245fe846702da02ac48e8b1f185e13641b8491d892a1224245811f123a2aaa38fc4bb171a28c42358b7d1ace08bc24a869b09f6170438f87f110b220a445488d51132) (q (ReplayFast.packedGroup 6 0x129445c41f985b60aa209cc6490a2215d409c86070c3a187c0a8824d00ce0fb41f58b2d03f209ca09cc5750a22192430e813919b52ea618f8cc7060a02a40a08580971b22042a4887e96fb09d40eb4b658f0e065c28647198e32219a5aac8a511463a0c6214b51865a0cbc1858da095532aa457945798c4215e430f4a2b864e28aa2e8c5d10ff92d0e6868d0b162f2c5c0074b25994e11ea591c4ab13192c7e68387fc852f0a5c2f244fd8c3e18844ba84fd1c552c260648adf859e0aa2061c0c300f51ce639c82a68dd31ba45d84ad7835227924a0c9410e812b4e27c845a817703c4079809d017516ae2d585ad001d0fe62c883f90b912aee66c82a308ae0fb422c4a07867a32ea3e9c0830fa513fe1c18389004a2ac421a89c30b1e27142f78ef50c52065c3d987b70d661d8c5818c5308f2307c05283ff051e1b4438b83c10a8213fc4908a0704b108de2ab823690272a3c4c68723102622520d8cc1303612abe3328a8e949f1d0439f866512de1dce6628cfd0c251c96312801b0e4a12ac45f808705b619345a7889f149e1dca392c6250036021c16d864d19222d3c3928aab914a22a41a788a08e4b2a944c6886f0e4a29c2552c8bf149e22ea538c8a5151e2322370c3f70dc128ae2c1861e94070d141a1800e92bb1314007494b95e62372486c4ab15750316062807a80f301e4486807a928f22e445685d717690cde2d283370c55250e627860e92673a3c46f490184a2070a413c60f11c5201e25588aa8ee7233c25588ba89db13b43f0472f82ee2c8a03fc58b11b101f645d88bd145622fa03dc07b00fe01f400741198232123a385cd3b0c81092e1678b90835b1bf4413418b859a369459a8ad083071a9c3d041538692003a067cd511165029e0c58152810f0c7c0678087018e0fba043c31f0e161cbc3218649019e01d40d681830656021c05780a7002a2fec12582d1125629a415381ef129e06a43b988c5119e27fc1b884350ea11dce3b984ab117e21a445688bb113e061c48047738c5a1ed43dc86650e8a132c26685d7030e112c4358719870e21920d6c075019e00540d6871909aa092a38cc31f019e02a41f7424b863e0c147688061049513be4ef84448497019412484a115a1021e03a80cf002a0c7c043806500c2128412541ad819e1cbc18f80c7155e0aa40e08601166a115a03ac0cf002e005400d894b121a280c2778075161d060e0678015063e26140548b5f010d033e39786490e160c7c0c18ad1035a1c6416882a9019e2fec2c1853106091c664a1818315a215bc18f8dd9035a14fc39786490c861c2c5fd830506020834195871911ba235c44487550a522c945d047199c7a18ac3d987b70ec62c0c2948947100d0fbe16882a8835b060c568831f05a210c41f78c9883071c2c18f894b0e32060c59a824514ad060e0c1819f048a06b449984d70ee524ce0d680cf09ae021a397c31f0c4224cc397894b892a006a499c31f0c3e18841f881f7002a1dcc5bb806718e202a469a477380c2053c043472f863e187c31083f103ee1c641248b3500ce060c0a7819f010d1c2e18f82dd0e160a9a2c0c31f0b011c2e60d80e503fe009a2c0cd7713f50a0e4a286a71959087e4ef8a8e83ef0c7c30f8621126625d42c081451c5606e476841e39836039458e81f7004d06c6192861e825322842a088a280732d9445740138a9e183a007caa5001e0cac68982be802304a4221400f94e22f8c10f8be5058a003c5eb85fb0f1e251401c400f94e22f8c00885f9001e1e42008c21f17ca29c41628be2801f25744cf8a7117c6004c008800f0e161cbc10f8be510461e5c58187730a7e078c27381b103522e8414186451afa38ac4c44773843e2f945388be310461e6c3368011043e344c01682cf183a2a9415f832b14e22f8c5f282c50ee60a0c6658a768ee7087c5f28a7117c6344c0088aa5057e00b419582cf13223072385ca7117c6087c5f280110026003c2f9870b0ee60b143cd866d1a262a9415f802d06560b3c60e8d81030e0a0c1ae864512952576682870b92ba29c45f185f30f2225bc0098011001e1c2a10fc1d9043d2a762aa83b494e3344c552892a939715d4538403980260044007862d094e00e24d2c609134a182a4d8c90b145a230a0b4c0b70889039616e8105172205a4072490188560e1c42288150fba272c4d8888f015e2402527c8ad1476230a4e5c42b070e26c426980b70e7e1cf456289450aae15544e58339188e23ea518c3bb0b36149a4fec96f12a610d4309860f0886090409e83df0cbe1a4405c80a10f0d27e6001809f18f6314c200c40107811416146842b007e061c26987410e861b1c3358b03153a0ecc2828c18828f11bc08381471b8233cc1f684a293e3018425146b7861a1ada4f6c8e30956230a4c1c2c312b3061c01f84cd0e821a844f28a4f01e525063358b46927705144fc47f38fe6238a497c8bb1186152445e490b91520e1c46648f788a2389a47ac517129d239e234803b129d00f64978d8a8077384401d8c9913da2cd201dce110bfe00ec59a861b1cc500ee2348e110c8614542ff87af01ba037c01e84611656033401d80090f8f398c033403b87de0e340228ad10076131c55f8085168100f6626836f13aa00f424e83ef010a2afc568834a8f5f11a462c892486230c441b888b90cca1e2622188b9086a) (ReplayFast.packedGroup 6 0x146c0068a9280af2a0c02b8c82807b121c09c84c5007a223c234817b10ee155e16a89a482f7226c25582d103c6218c4c1888a807b131444884870272226444d8557112605ec2a4860f14b61e9c2538ab10079155e26d84c509ba11a472e80dd124a12e41cb4487898a37b444c8487111e239c5eb4487912222546f68899113612ac2c786290f6a2ac43db8b030f721d1444d858f14821f4441c8809099a132c0c3818502fe108c4318675090e172c43b85571dfa202a262c88d0036223c262889b0c92218c2558187099a1d0439e8665128a2e6c5d54649898a192444c8ded083a0412324c4870209131600d888f1122222c26288951582218c4468387086a19242214ac1898a29fe53f8104898b224400d888f111a04e444c864711160e1c21a8a09088614fc2a4872311261a9c48f85a9094e18f423c83b704361312543c41d14ff29fc2438643192129fe44c8a7f0f4e2a1a53fca7f111e226407a8665155e224468b84e511160dec5478dc111192abe28a805c950f3a2426a822c890f082444d8a7f111e04e424387b51122239c4458aaf111929fe16f801d003611bc4d2846f00ea12546548e9d09aa30ba491cb03122217341d38abc82af223c44a858f090e055c3db448789562eaa09dc40704be19fa07dc3870aae0a2c562877914950036448889503b20a3409d800d1132345c07d8b4d0ef60c2407a8993131e208c0d48a57112d003644a828d03b218943e8883910121834321889710460b144c087970f321e6c0e281c9160626643368ac10b9a29042ab84231246003419583510dca0adc15f813d059e0344076886282af2c0c243413b912a16442c98bdf1122202441c88950c4a225c411879b0cda00343cc87450f2225bc1628587051a1f44556815714fe15542ab85c30dca04ec6518ca5099d055e40488390c4a208c3cd866d001a0c243cc874503520a9c16788631322061c543400d858a0a346df836302ae00325efc589112607645344bd794d201d25cdc4350886222c1c388910a2213544498c1b10c6061c266873d128a29ac6e3889a93f310d423d847913f2044c03883c0898b130c2628d3c969f02dc50c401399e2004c3398f23196218aa517cef71ced165e2cb8eee8e4f12c439349fd827a112a4dac95313fa331232ac07b08b50df62a1858b18910c8e21a803f0f4e1eac33286a10d8e1d14662844302fa02bc059837d05562e6c32a42378856236a029c053046d03de30680f6825705c4191400185220002063c121145d01ee063807a8237046c03d4117822e01ea090c12100f5037606e807a817b02f403d40c1818201ea05fc0bf00f5049e093807a815302a403d409b813601ea00bc0170255005600a812a826300540984189911a033c0c447078e0e131426189b50f3d1c1e3838b4f0f3f0ae43cf8eca97ab0b0c4f241678586059a282c2c30a092d3e1a489b48e0f021451b8cfb1ac228dc021808519f6118c01681bf054e11c45a78d4d0bfa1c1a51bc24b01b22c741a483471b2a13640eb8a3700f506d60da804304052f2e66b8a549783242443a4bb588d236425d5c6290ffa386201dc03b10dd24264328909175527fe21f89fe901f203c2304b83830e21ca4f3c4ab10f9242625588689027238c5ee89be8e4b1e7c55f807a823b047403d4581895638da0d2c14f166a125406382450b0105ae15d81a5005900ee236803b003622fc45988a502d6237425581051b222324392881282d705ac32189e682d700ec00d88bf1166236c21a88a5020a36444648a71070e19943a887a70352184c1848a56820b009c072403b921220bc16b846f01b22e7447487a5082e0e5c01d873102d6009c082403b921211bc3d2882f173a0b5c305816b0c9a041401d802695eb032c714490981b21eba190ca830642242459a861c9507188424f8b768ed711bc30446fb91ce1daa35ac6fb0e021ad433f865300aa0964256843d181d262e3058075003a30b430443f988d223d2148c01b003a01d46f882910c1e1e9c3d487a115622c0c4a283f911ae237454188aa87f337c471e8e1d06ff29ac5c18a64852301d46f888cd00ea0074471843f08e60dfc46d8c0d11aa262c62587b50f661edc558876316060fe4148437f80ea236c00e88e3181a235421f8473094e2dac6c5839b138a2bd43ab8ab10ec61dec148c37f0b9210ac1484b83894e0e6c6c5460388d226920d8c3250c0617f40d8407580ea006a2c1cb831111114e03185831e1901d603a8495193101d603a849508a62caa5d1c345001d0db61b68874963716cc2da800e95d710ac58d85c88413135c1044a0595e6227a4cac0af03e5082610484d503d2190c0e281390a2a017450288751156237446b894b132a240a502c2d50412074403d879f0656135447381390036145402e8e3d0c561ed43dc8ab10e8a281445f8aeb10dd281610484d5038a239c00d8a05120622f2502c20909aa071428a805d027212ac48187348413145402e813905aa010c1048d9d04e230244afcd3300f519264ef8af287d70eec6b6413982722e8c1f585170c92257c561808705a226ac681846913fe281444e887b111a219c59681a9066200fc16181871bf218b24cdc6a101e104e621f83eb0a2e04e44cd86491585266e1688b151a0606844cd4b2d895622b2056c0ad00f5129631e81770c750fae3248b2884e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d4455850511b9002e1618187007e1a7c36286ef0e121cfc0c08abb01e605f41d88b47099a02740188403084a1a5434c89050cee002c1338534928f04e447188b912a625bc00d894711891c4644488ab10ea00fc234871108ca362c06884a7030e2aec3508b868e2322244558875007e0e6c552837b0f5e03441d887110d0e2aee0c382c301e12a962348459015e22244558875007e131416889c7119e146c09c88e3030e0b0c079869f1bb629a446b49c788d213c42624247848e14f24a0c2ff067e0cf4007484d85a2376a403c7810e8a2bca3b5c07b05511d3e4518af310d91c66579886a8e2b254c332873f0f4e183c48e459188d22cac710845885bf1c542c3875505be1c6432c42df85be306c38a858910da164457988a28b231c542c4873f12de3bac38a82df0eaa00742c485930e821cfc4b788bd155a048c307855b0ab21acc332884d0fca1644170874f019e10d46788cc5088610bc33984ad0d521c4c23c836913f11c5616f89d905a200ec71e88dd030e161c38a88db003a22fc4b588b3114a10d43b58e890f4e1eac33287450886111453884d3075a02bc15581f303522f54441476b9b260d0422e897c8e9f25ac2348abb08d205ec22c84f905591c563218b2886fb267c4a9871509d10b7e71e858706fa0b7c38cc6430e9e18ce598895c8247048c463410385ba040a16fc71912820b7c28a80270b12220428280e510d90b7e38c851b1282196440385890eaa231c43682df147618cc067837b0ed632f44fa80d9173e1cc406048078b12201a4a0c5891145201e64788c68e33196471e858711a22374452801d0e3200345ec88c9045a285c18787a71166297407a837b06ce11a464c87a50352295c6fb84a28e330d046c9863d0bfe257441d84f30a3513c60bd84f108b1196646d858911a90df63aa88dc835b29fc26e832b13ae01e2073c1ad01ce1eac3a28b56835b039c45f889f0c1a11a45528a2909aa22f2073c46908da201c4a080e710ea1c64437886b06fa135443640e788d211b4403865911ba220c45984ab007e06b433286c7198a02bc16883ef05560c240d486130f421eac4a287450c5a133419580e7138e31920d6c7410f4e1ed4309860f048206b232cc46908da201c59186590e82252a32cc88908d222e433286c7198a02bc16886590555201e403889d10ca2a643a0873f0cca25bc4a3ccc50c2602bc5694941971a219c2eb887b1282251a5c6c43508861c8c39489530cca2514386873f0f4e2f04309860f048206b44448c1111b906b639384ab156a20843f481ac96af11b45e08a05940a22fa5a6c94b11552b4e18483ee844f00741134ac18b1633b24bfc4b50cfe32c462b41c1855607044bf82a88b2b165425989a294ff3c2426e83c70926123c51ec4db024d27ae28089dd966a0c944ee450193d625d4066832708b6140415649eb82f6116c1c88f0c8aff15fc4eecb35038205ec156457f95a225d42bf80cd15a60fa24e6c4d701b9266e46d89dd11a9256626d80be8fe7050448344a5894a2cc400747b1841a0c123bfcddb14791d1e2d78ba30c7d152623782d70c16145c0138102808b01144e64323862e25ca022c0450c1a0c8c3f940458c1a00744978045160a27ac2f987910f3225bc3a2861305fa0c5c2a4899b136a29fc6e28e211b8115263068045160a17cc3cc874513321e5c488877f058e061c5788aa70842129c25687470a9209a628682690a0d0c8e0228b050be61e5c4888ef50f1e25143c8896f13d61dfc41787830c26090418b854900d20cd477f862c82bf0b3c63e414b96ae184a022c15f0c1a011449789eb0f6211a42368a7f1336061c1688a4f099a0bf425384ab09521fcc3238d4d16522e34083814b064638fa0afc60d008a24bc3d882d1135623d43238b8d020e009c3f980e5095625644cd40458f62183400e801b0fe611a402283f9193211645c681071ace02bc26282d10c12057c4cd8187007e03cc35086f10e822fe4266800d094e01bc6c5837700f5011600d84690a7e01144ec4a93830e2802543c435192d2576261895c950715445358ba718c629923bfc55d0a9e231a2dfc5e30efe16fa2a4c549118e157c21745498aa2152414d4a7f9162152445749cd914615244504107939a29fc083888694ff2e344e68107858a04145824103819611bc0838102939b27345c682c31335273644382c310e5266e436854910d526563d387a1132625142fb862d09562302483c90702da0052483ce7b02da005a3e6c4cb099a0f7448345c38b22170c6c787cc90a727342d18cb8905f168c49c44b5896a214a0abc4dd00f5003641788951116055c00d800d14fe2234447843510c62bcc282874110ee260e3328995088919660d48658905f055c00d888f111a04e444c800d0a222ca4323889b09562e6c39189530cca251439f87a70c5a13341a8861282af00340ab86498a22131623489d882af22540ab84c5004e222c43b81470a0a218a0abc4c5001a04e426a807502ae226c3218bd9165113165da800c890f07cc0bdc4d9007b135c03d400d9122131401e800d1116353444a8e110c862a1c44c8c8f10c5003601e84c5001a191c417803d001a04e444c84c5111621dc43182c3030e00fc234817b094e13343a086a101e203cc06880af0f5e11620bdc91f124a38fc068899b0f4d003643b803d098a) (ReplayFast.packedGroup 6 0x202e06c8b7f1ab520262c98962900b06dc0dd82cf01aa00b2400c5510a9e022a3e6c3990ef11e260c2817f18a2022a3c2cc7f19e2022a3acc2a50546082a2c1c50f01151586202808a808f011c2c1402f808e1582005c047005e002a34fc0470d3d170e023802f0b851d5601780470f991d46017804712fd1ad601780470d690fae023802f07d504ee023802f02751cc6023802f145d1c4602389b4802700bc023801280a7011c02946b7808e1ada387c02f16a11c260178047190908160238204863b00bc023831c8df700bc0238ce686ab011c01783548ceb00bc02386748df300bc0238f228dcb011c0178efe8d8f00bc023882a8d8b00bc0238cb08217011c017810a8d37011c3724683805e011c40f467f805e2e9233dc02f18f1008e0178047004519de01786f88ce7011c6304663808e318a330c02f17a1197e0178bae8cb7011c0178bc48caf00bc0238bce8ca700bc4054607805e196a003c02f000d17fe0178656851f00bc147450f805e194a226c02f008e23c220bc02f008e1a0a202c047005e19fa1a7c02f008e198a17ec02f008e19da039c02f008e01ca14dc0470cbd07e6023867a80ab011c02a41ad808e1982047c0471209022e0238672806b230c46688b7086a242c3a84033808a2b3a017cef5006620643ae870f011e022c0178035035a0b6c406896917a620420d6c08f1dea00cc40c8757133e022c16881f912d206a44088927101900ce3af86cb011e022c019802f03d220140d681e5035207e656182d112d22c520d6c08b011e0b045ec8606823b0b4c4fa409193ea07cc26b80be8117022c047c825006600d434d408b811e20b40458819006600d40488821023a166440e850d027220a44168757122225bc3db81ad12f620220d6c4dd09b606b440a84ab0c5a0cac06e897c835b006c0d6812700f6124c5448d66823b04e44148033006a143c3ab89110f6e1a043158629001a0cac25588150036298c53f881c8123023c416808b103200cc1a7858f138620a448880870f6e1a04404408f8116206401980350c86191c4148821089a2ab2046c4170e620e5a045c08b100a023441686471042023c40085051019023e0458104811b023440a801b08d213142ff84d51315023625580331572135440e408b841220a402e882d037e2b8c24384d50612006c40e881509561664507405d8a2a017416d81bf090e01b63838c2080d704740564069868a0c045ac84db0241012e0418940809322fc09c88c0803f011c00f802f11f5011e0468855011620d416a808d10aa022c41a808f00da01ac034804b008e0124048896b11ce145428b8859107a0a6c428855318ce292a048c08d10aa022c41a88410036211441e809105fa21243a0873f041219944b78859198a184c057830903f102461c380490096022c04883b5151d09de4ee845b07220024156408b8116215416285f50f321d1417e408d935a0bf2045c1d90116216409c8851107a141408288308117023c046808b058620c413b86130f5a19b41af83118656092a13bc2c310620b040ec830914ae14cc0f3c19d1639022e0ec808b1a5e3c4c184830f065620e452b8c65033a075c04282751281022e04586f081d30b4474d408b8d8e1a84047808b011a2f1c0f381a9038a0b4449582ab01a202bc0748b1d106109ce4718c0d0a0d071e61881c70a1a10141d041fd999e133204ec6c511ba02740fe86fb1156145446788e711c6154c13b8adb0e7e2bcc61c89a483fb1b1446e8277013a076445c801b118a0c4413981fd119e22ac1b8842b151e282407d8a9c862321d41888277129e0272188c6c5013a1454188874116991b1613b88f5013909de4ff88b9013a09dc16d87410cca1b14471801b149e2312362c09d04120dc43c488b884ef22ac23688751172027400d88c504e6252c09c86c5061209dc3d38665151e243c0f988ce8d8b027416d89551bb2233a346ce7b08cd16364598553115d160e41287ed11e511be23785568a672c745228b9087cf06ec155839d89b601ea0aec2c710e9032621184a9099500ae01588e30192233c0ae84d50f9d0576470802b0be61e444b788268193238401588dd1622238a015c64f11c2237406488ab073a13842f98791133e0f9c45c83711c0200ac0ae88c487cf238445588dd0c9e03241ce85f30f321d143cb8b0300ae235c2a08583169a352443a439d913621743fa882d119e135461388d7118a0f9c3aa839d11722774260c17b08b50e7621a85f300562bb454a8ac70f2e12b414e829f12460a1c1ce43f193ba2e5a1f3cc27118a0dec01588b913ba0e447954321895a2a82128c3a107fe100c23c4249853a1e12113c4230b1a2c82064c64f044e235c299832111c2092412882c1058e0c7c1548875019215e2128c5330642233c13988b9143202bc2fa8791133e0c7c663861f035214fc2734249844e135446b42278c9e238411381f7119d089e29088dd09c20c7c515861f0c420fc403382510982092466f8ba913f60c1416083e7065617d462f8bfb0f36089c16c866d107d089e18482271172125431043cd8d1a187208cc151029a04641e680ac8d3f153c54146959dfa1694199875887632d2c5d0409d820a1c4445c88ab10ea222442e87f5105a027409c88e30762233c1b8894700150ec644488ab007e251c34f8abb01a20b4426c802c813b)) (q (ReplayFast.packedGroup 6 0x22a446d83b50182238c00d89ed131912964f68ab4876b11a446d88a90182238c32686050a2a2f744438bb10b7a135446a423783e600b20cec19d03ad08ce01f8aba8183030432382330b5e16c44ae8538846703043238c9b0949030600e80c10d6a08cc46d88a910e608dc0ff80fb100e172207dc0fb1be108ce45b891d13be26c20ffc2df01f711a40ff80fb07da11640e5c4dd073903ee00e8cf70395030646d88a9003a002c3f880c1116e10d4119826f119a26c450480fb12a6155439f85c2846722a446d801d0016030445b8435046e09bc45488cd1362242c50480fb0e5215545818bb10769030606088a9046e09bc46a82df11b6007400587f1119a37c42e4877b0ef21e0407a8ab10ec61d1459b892109ce08cc37584a712ba133c12b88348dd73b946c540c184de164426d84dd01811ad602e888710e622a428288da8c7f2ec45a586128b9f050c48343ef86120c3c1f7800d068227043f9897c8b97101440042dd807e12ec16e88448b672a4452a8878843b127c4c4412f893a2cd424a8d71025e08721aac1f90db10b7634b8416855f16243ef85291482172c35a8c6884d712ac2538c051159040e18a89bb12e103f600585f31181002e13588c3001603f408180490c86146c594426b801622fc081887d051a03f445d85530fba183c3d487ab0f5a2c0c3a2866d1522173c214826b055e21a2135c2c315320d546368c35062a023c1358676855f002c45f80fd1176154c30787a701ea0b744c781a9055e0aac26e895886ab335430842af801622fc07e88bb0aa6040c43e88bd05be2a444268778801703f445d813911860124323810310fa1f7444f82af001a26ac1aa886908d222b41c3897b12de002a1aac0490c8e2b0a157c04902eb191c17081750e8d050615482a715c20c140258bfb0282005400b80be8093012446182af0139039e0738ddc855f0b4408180fd11761dfc53488bc809302740f18087001a17c40248869020621f41988d81187e1bb2104c62d0dfa0cd420241ff99322cac3d783731cd5072e2348c990f4a128a081c1cb115a03f445d82db113e239c1fc896b118622fc1048af310d2040c6e080cb1d6607fc1f684a302a20aba104c5531595072e10488bf0a2e072c60d88688413082446180fd1176154c50a889e8413072c43485f10092227c1048643013a03f445d842b0fba163c67f846d0aaa0d543358b01131a0e6c5a942098396324443441cb8396230c043800d0be2012444f8209013a163c5f58af28413227c10484a70396230c04385f10092190c07e88bb1aa616cc45e420984121d040e588c30be22eb4024420981fa22ec16d80f50cca2efc44f41cb913e03f445d87dd041222fc6a6809d142a2fbc2af81cb0e821cfc39e8ab112de251442987850df2215c31585a50809072e50a855f17de061c1c387271532216c31f844b088602cc05b84370116143c20283330b4a072c559862a8c7f1c8c33289450f4e1b9437c86ea841303f451d88ba81fb227c31f8209013a191c45f80fd10fa09bc282886881fb06fc6c88851008603f457b48558b0e2dc2137c46d1b220412104c209117e144460d826e84130824312863f0b821932137c26f10fa21a41618209030e230c42a81a90fba227c26c803f05a200b44f280d10f4e1ed407884d519e2183c35188bd122221666e7869e90ab03a4137c209118614545da84d905b606fc5578043040e082c137885109aa2e4c45e81f315c6135c2cc8bfb01860c2419484e3065626ca428c1bf0a2a0b6c103820b04de1fbc52b4209810e00342f88049041221f444f86e90be2163c024463f958621a40f4863f1186227c2f880490a0a21f231fc1e90c7e214407389aa90a31444594482d830e2b3231fcdcb0c7d1d1e0068ea30e8e18ea31fcb4305be22fc428863f06562b0c434889f03d221f44168d8090a3129c4284175868218f420d89e1133a05d40b88d0e90a3372c0f4887d168622fc16f8ac3113e21a42158bb1030e2db22d9c91f1a1618ec2d9863e829f053c19382a890933aac20b415b82b60faa422c18705862aec6d180f28eef084c10883ea8b7b1dec3bb8ab1128a0dfa2d9c5bd0b66054a420c30704ea26ca41fc4d7107b0374016482190420f02389c7130115091e1238d3a8b7b16f41a5477d8efa295241cc6830eed20d60c2817f07d50c760c2817f06390a5e04285af052d20c603289f0905b2c645d8482b8366334a414c2d91855209e03d84568cd310ac3348a54904b129c2558a8b11812086367844c903f032c167846b0381054e1a38152903b222453c887690332a64435481582fe19d23e6c2b9057e0b340eb426393f6223a02cc05903bb163c5b586290f6a1ecc55887630a0e0ffc3ef4059937a2a345b7826300b2059420b86bf0b1e14a430787a70f522ac44c98b03149217d42e5819503ba0732131c58f102a1edc6218c4504c61f3474048158b1e2c0c48885cb04b6292203fc2df00fd0af626b84d9017d06460c8800e818f0af426d80c6857b031c00c81250102064619f89b28233011430740c7824a031c695833f18e9031e063817702ea3adc08c8c0a818f020c0c881771d6e049418380c703462de40928c2908b605d40bb82a3057901fe03f88d2872b237c52388ca823304941808c75078e0e5408c80669023136426a80c6901b0aec15c81c51a85) (ReplayFast.packedGroup 6 0x1f7458e824b038a0cac0a9898106ba0d6c2c283f502fe061412f8560877f002c46085f30f2e244446282c510fa2c7406c81c503a636e470a43ab8016230403488ad06120eac162887d15c606a4537889e875701a4456800b118217dc3c8899f00fa230c18488c5077e0eac44f8a1f0a7e155453b88be877f1e444a988ad027a2eca1d5c069115a002c46085f70f2203843ee8b3d04d3254c4cf8443089610e405c8691053608f412084ea80fb038400588c1115a1f741ab85f7062a0c5c3c8895312de183c2ae81ad0d1e2cf4221875b089501a600588c109c201a4461835700fa09a42fa8791133e0eac06583bf06120ab40d481c309d220c452843bf8016230403488c306ae25ca1d5c00b118201a44618869144a01a4461800b11820d5c134887d087e1f7418b85f50f3619b40c381030f321d144cc8ad90b723c0c26981ad00aa0fec34787210ae210b2134c06911860d5c21f800b11821f742e587910f2e1e644b7891113321d1456c8a1d0c1e184c63f855d06120c5c0d6808b00aa1a3c3b7872103de21a40c38aa70176134c0fe83fb075609a42d3850683df032c70641a197da172a03ec4e100d213744978605118501a600588c100d20b14163887d10d2108c48980fc80d3002c46084e1118a36ec45f85f50f221e643cd899f13321d143368069111e0efc166842310d2061c03e82a719a60c240f789f706b901f600588c109c206a40d081bb09d201f459a837b09b61952211caf5019606a40dd84e9166a29421dfc00b11821f7443e83bf10d22bd406582cf1d250efe0c38991171e1c3c26940699b760c7c63589c1077e2b846638c5d00d204aa1dfc431031507be05780cb0cba21a209bc5f50b1204dc3c887970852108c3b189110fbe14a455e890306d60efc0ca81ee85ef16a432282f70c79099e46284af117a16643158bb90a5a2994284826706d60efc36786728827137426d853b0826104434683048ddb0594202412f893e04ba375c143002915c601f80ba88630c7c00588c1059a2b8c21881a90ae201f2365c2cf130a2fec66346b59282173e2e783068b970d5c2e5446d92ee209a1abc00b11820d5c162887c8883289c153435786ae22ec0df800b08da23021abc00b11821ad445687dd0be61e443cc899f12a625bc3a28c7f141a154c2ae861305820c2418b8357088201541c3872103f91106221844b015e322422046b58016230416085f30f2225bc1638add10d1185642987308c0b002c50688c08c03173c17f43458fba2e641a245fd8c8a2ccc4ae8ce5122a054a2e5c00b0bea230213bc17b04ed0cee039833a87e305f42e543458ca61342157c7df14620ef4157434387220fc210ec21d1666356c672421d966a093410e81531d4a245217bc3450686003c2d78569122a104c29e82f70c3d172635581e48b87326c59c800f12ba2eea2decc411169132621284c90d6e0d722d1c1bf08db289c57143ef8b6a25721e4c0730db101e626e807886ff0ee423c43518b0a330454042d7830a2b32137c7570f660dfa0f7c28f0e2d03de0128021089103a63478416811b2a6401d405d81d2023402e864713550176046805d05aa182c074801d001610d41f786130f4e199422280af19a620ac0f7892b18ca03740a983470746203a02ec08d00ba146c4ec408d811a0174074801d087e09bc323860105ae2c540d483ef14d203da16bc0e904de1804323808d008617f465a805d003a002c21a843f0c1a0b5c1a08347069208b46ce87a7056a19946ca8445015e29ec05642d784de18040748647011a017400e800b087e183415c82b701be11740e9800f1b36011408c82df0e2a1e9c3d487ab14e203d458187450e9a38740d4880315e61854450426f81d209bc4f08c9b162d09be02e80e916860114046801d001610d430682df0e2a29c42228119015e1e9c3d482d1055603d458181a914aa139c450408d81d211b406c82d715860414474808d1739017613780e9087e01741688cfb107d087e1a082d50f3d03a604e83c900160b4425580e90c5a1bf425a8a870e7e13345e18351082e184c34784350f4e1e843d586650d4e1d14222847b15322e6404f80b883cf168c02440e78c1a039a0f2c09f026a044a074c7b50f661ee43328745125a13340c3871081831ecc35987b50cca111409a847a809312d437e844c806b012401380e500690126060821f009222a40f280e9119a079c20e803585a2079445b80c1043e012421a80e9121623341be873f0eae00d4610874d038a14341cd8467094e155e5c184cc806b087c0f280e9035200d229cccd314ae053404b851199d6137a252ca8f116d087e0f2801a83cf236c45b821f094907960f38873018211a45c18557110e0b0c4548511007e071429c875d0ebe266436580f303ca02bc1688a608a7311a4060855701d2238c2848a691819144623480c10aae221c0f38873115200fc28884a71b1624940688abb0d4624441cd80c11ad609ca288c1e701822e0c4718ae9135218b2262c6c5011511be4d084051e150ed623483b50a362b221dac4690aad079e0f380c108dd079e16b80e901962bd40f3879c81d30ed42888c1b10e60ed42888b8301d2131400d40e9818227b429c8887058622a401f8a990e8203a41688ad68a730ed428880c1083a21cc16a896b116e006c02489ed086a2a644c18740876b))) (q (q (ReplayFast.packedGroup 6 0x27459682bd1956184c63f8317011e079c3dc8745099a061c20e8866857b1e843d589450e8a18b4266832b030e09ae125886684cf00d402e821f115e22cc2a9860f0f4e2ac46b982d516f6071441d85090b0e25746c9421f8be2099c10f825484cf00d402e801b165a189401a805d04ce283c26a851e84cf0c246ec4263801a225a12ac09d11c108e61de83b90b05079e0f3862882830a5412a413b873e0c74269407d95c231aa016c2bb148600b203bc08f0f1501a65248013839a06540028a348017002c460801310d20b1c49b801310d2061c00588c1058e01a43ee894500fa0ccc03b88c30bee1e443cc879b12de1d14336810301fb03f42664077928a050403e832b00ee223c4c28263063e01a4009813b059a08e46638ae109aa29ac45e4239863e2fec62e808316f2037c4234141928a01f41958077111e2614131831f00d2004c31284a702760b340a086cb198e033462e890702c7020c4234141841a1d84494894515c21354133413b85520ae45fd816d18b901f60348857002621a403b862d0c56253409d807d118504ee0c3800b11820b1c03487dd0bee25cc4ca87990f360c543a2866d06c2097c07ec6e512b6183a03ec18700162304163860d0bee1e643cd89990e8a19b41b0835d04be04ec11c86d50dc61c7418c8051027a134c2e288370859004e00588c10282230c1678077111e01f46d883d309c203f443e82c500d21f7456785f713a61e443c787990f36092c4b789450e8a19b41958cf1178614d431680130dca165c0174141859e01dc447807d01fa058c0dc853280fb03f41678077111e01f418f815f028101f607e887d0016230445d88230f2225bc4cf82cf118601f4065884f0f3a137445e40fd81c201a400588c1057a06fc45d80fd11860d5c2fb87910f1e25bc4a2807d087e09ac188862c80fb01f446140fd857a06fc45d82cf00ee223c18f82a902be02bc45680fd0f22254c5d942bd859e01dc44782bd0f4e264c2e5848d11850af615e82a680fb01f430942bd80ee223c184831f0c26230a03bc0690016230403b82c710d203f43cb878f122225143fe828b894e097606c8b1d08ce071447541a180122c243e34077801623040d088c300d20cc43ee8077115a17dc3c8878f0f321e6c4e989530d6225143a2866d0d021ff412e828b10d20b3c1c4818507220f4c1ac835b06120af41544359866219ec1ac86ab011e08c45fb4391859e0024584873887130d741b084d306120c2c186813b0552022c05783db08950a2e19887dd030e29d41b084d306160c3409d808b084a227a12ec00b118201a403b85f70f1e25143fe86810f3619b43cc874513a61e4445683310fba22ec12e818714ea0d84185830d0276022c1c4895b15890976034800b118217dc3c789450ffa129c4348b1d038a036400588c113b62cea03bc1a11186002c4608069066210fc2fb878f0f321e6c4e989450e8a19b434087fd129a01dc45d826b0f1e25143fe86810f3619b419887dd030e29d41b0830b061a04ec781808a80ef1f744ee8dc5113e21a40c38af106c2132412f844c80d301dc46185cb0f2225bc4bd8069117601dc46188c50b961e444b7800b1182223c1a0825d10d20a2c3098aa70612129c63589c11b2627445fd8b5f0f262d12145c88f04ba21a4462834100d222ec03b88c30b961e444b7800b118205ec5af8613154e0c242538d4716c1097646280771186172c3c8896f153e0efa11bc17b09f23a8203bc0691176135c00588c1026e21a40c382c700ee17da0b3c9dd0722130209bc4d9057a0354167823680ef002c460879b0cda1e643a2879712221e444b788c500d222ec0b3888f0756135c26c809b09aa22f400483d306121f741b1835d04ba17f445f828b026e2af403b84290cc50eae462800b11820eac43487e310fa0b142fd88c5075621a43f1887d113e23143cc87450f2e2c0c57788bf08562ec426984cb02fe101c25b873b0b260d3a1d5caef117e0eac649887c8757002c46082c70bf61e6c33687990e8a1e5c5818187001623043ee8991171e0cac38784d110aa2c1a0b3c0691176231400588c1063e07dc2bf8645117e0d044e083bf17f621a42f981f30f26331c3cb887d03521b240b381c5068b0afc26b8e7a82c70c7c15e82ac80d301a400588c1075621a453687990e8a1e444b782c709c22314461897b15b22a6408c888f117e129c47f406980d222b400588c1075621a4536879b0cda1e643a289990f2e24440c382c7118a1f740b18309063e00241b1835d111e0f4c12e832b065e17f445f8b8f051621f416682b9056e03440e280ed0a1a0d1405b866282c7002c46083ab10d229b43cc8745118a058c29f8a771409058e034800b11820eac4348a6d0f3226643cb8b03030e0b1c4628423117e10c40d482ad015e03b4553808902c612dc39d8809069d10c60058a811181108e00588c10c8a35f42bc8e2b03522a021dfc2cf06822c244e0890705710eae03488ad001623041d585f30f22267c50f889e875723141d5853f07a615742aa88c3117e002453b43ab918a01a445683ab001623042f987910f3619b41df8423087217b435887dd06220d742c2878905de223c1a0824a885333c40c28b9911860d741b184d3094e0cac2e38ce5117d108e1df80690016230445685f30f3619b43c889530756231400588c1102e) (ReplayFast.packedGroup 6 0x7409481051b2603ec0ba822312b903ee1a0816d057e21041a0816d057e04146c98129003a042407d827505fe050c00b8085094e0e5c000834105720b0446f85fb0f221acc0bb89871d7105de00e800b18a622da07dc34102da04145938d930252003c206817705fe050c04e857701f505de0828d930252003c206834102da2c9c5b980fa82db04146c980d90002129c75c88de820b0d040b6810502ee32cc4d94177803a241c0308143168a31aa0b6c129068200740b6817585fe1bac183416d800204a413c800f0b5e106c505413980021942094c341003a020c040812902da1ad40d3819082530d0415f81051b2634dc0b887fa820b00041a0810482230004082c58711be0ae415f82c107c503ee00082b9057e075c0fa81f10bca1942063c0bd015902760008e70811b169c1a78774810f05dc0b98491161a02b203aca3d12f101be112833d1cc901762218445016e1c2201dc0010fda225c4698111021a08e201acdc107da07bc57e8d4919b23552015c31f0afd009e000802a803718cc31d400d8d8e11f2000c1e3020a0004006802703b20b6c00d82df00760a44005807500ba10fc473803501f60c3c64f87a70f521e843d580f515622c0c3b386a70e8a13b46ef8e1d0a4e14a41dd8211042a084c03788a511420abc272406f830e312457888c9099a297425683a71092142a02ec105003600ec16f805d113a175c4588867115e22cc0378af080bb009c082801b00760a440058087095a12a416d807505be0004006805d086a00d43218a2b150a18240d8806707a614e40d4808d114a2cbc464408d886a023407c8b2f10d61f8457987410e8619945818445016e1bea046c435011a21943ea88a31142139c3a587530ec21cac0b480e4811b33fc52a880710d5021e082801b05be00ec01382db00ea0a440438643150a02743048a2b0362019c1e9800b0002003406380f9025202344ef8a70825310d42158ab50e821cfc3a186650d662c0c07b8a8f18a611e460785cd118e043c1dd867481f304a445240c7886a031c43287d511462a64341873c818f282433488c8813b227445888af116615043344087806a37c402e8adb0e7e38c203ac0c7010d006e0138001001a04e46a683f9006a027400d805d165a2fca01dc02700862142016c01d0015009e0168075006a000402e810503120b4407c803b114a220c0ba8187007e009c234896b0de2146c3508cf9038103e603a8035020a0b7c01386f30dea2c0c3a285b30a861d3a03ac10502720b7c03a82d501f20272082c001001a07fc00d800b03c608a409c803500ba219c082830f030e353456684ab013908a600081ff03c613540438b430c8600d402e822d10ce22cc7608c8c810f006c005809d09560004006822917561ed43dc86650e8a021c538422991663b042e841ff83fe239c6b541ff845207fc32682d1018e00b20ffc2d10c8e07fc234860b09aa146c0d9839d08b2388422b41ff83960aaa0bec185102903e600584ab0002003431487b90e8a2c7c48440e58a521ddc29340c791ce180a013c2d1005a00040068027110605d401d88a5030e00fc063809d066229d41848a57035227943da8d6b1dad009e168802701ca0004006817d10f221842158187018e02742c786810f721d1426884a713ce006c07c896a818f009c07282d1005a0b54063846912d613c428d417d85a2009c072802d000200342f8817d10ca09bc12a826705aa00d4063896b0c7e13cc0ff42d585a2190c59484f314a5099e000800d06120c3c133803484df163c374426785a2190c59484fd14a505f61468001001a17c46c0879506560cc4184830f18ca095452b8035033a09f447e402d827200d408286490059041602e8001001a21ec44e897b0f4e1eac3d686a10cd61d14336810510ce0b0c01f8d45028f05f416e402d827200d402e8027000200340a3887b113a25ec3d386a101ca0b44016886701a208ca0a3c139004e051c00082d112d2191c04e82670dde09bc6b58c3c84cf00d4534804515b5087e43f886b046622820bac03b0586220a0a8c19f122d031e01a805d04cd021e26584cd08561c7a037c5410ef9000610f8087018e000426d84dd024e281c4bc800e80030b440a88087043e25ac4b48a5f1932359c4e3817506ee20f4037800082eb087c04380c71c72362c19e8eb682a3021c10f82d512d6145428b8000810f021c1a0815105aa20ec6eb82b902ea26cc4838061028616da0bac0870682054416a82f90571054618c8175010e0d0418e815118ca25f44838b5c863b0d0463589c1028a241c5be82be8633021c1a08c65063225f20bacd6b043e05d418e80dd06e6326218ec087068225f20bac08702ea0d0418e82bf03aa2d8c68781430256005218ec0870682319418cc1a30b9e2d8a073c6a90115021e073808700690be626d8e5a81cf087c073860d076a039c04e800b043e0be42a484ab013a011456d87b30e7e18a42ee86391d76027217cc0e7043e136c0ab859083d30be405640e78c1a0c6432681e901cd0c66324821f8632087c6b54319843e021c01a805d10f60c6418e817511650c7602e88b10a860ec45144319843e021c00d809d006a01740058b2d013a0174458805d020a219c15ec187099a1cf44a28b5a84cf21ec459889d0a0a219a10fc087006a0174133801b043e22bc3ec800b02ea)) (q (ReplayFast.packedGroup 6 0x5d207fc02d0bfa03fa088c95d02a6003c32080df0221007e256801e84f7069c0d1854100f100e601c88b28473069c2a181a284630b1c4b941798ec61acc2f6852b05d611fa0acc32f021e0bc4177835b06ba08c410a85ed053e05e40ac8239090108ee6688dcc82fb166c49c404188562c1c2e6828704760e7c13d84ad082e19c4269817d030e3094020423b885608ec58383b3075e309422f427b885613445ca817c809f2c7413d824a809b013c02643ab859a0f9a02dc29100b501662a18058826f135c09b439d88e6128a1cac473098d0e2623984a0802b11cc00a413188e604c200bc473002d0dfe23983ce825b11cc096400b891e002a1bac48b0015049e093800a86e7124c0054357892e002a19ec49b00150c76242800a823f047c0054125824a002a18cc49500150c4e1e2800a8607126400542fb897a002a17bc3cb00150b7e25c800a80a70f1c005404d809a014a0e3c005038d0b6e4098188818310d4060401d803a0efa16bc43506fd0b261648a0085ab0b3c29942d3804a1c22168c06515110ace2f9818883430b3c0d04297859a14ba148cd87034d0a0649f81c084df122400542698922002a133c46708160e5a132c0d905a60aea121c4d709b2037206dc8db0cce062206ac0cd01b5031e06a80c6800300045f0421d80020872115c0010b7908a60008824844b000440540478002011a111c00112650826000853683ff00041ba41f1800227420f7c001160907b60008dfa83c7000470741d5800222120e0c0010fd906c6000864e834f000446941a3800223620c8c0010c95062600088de830700044534177800211c20b6c001116902f60008870810f000428c40798002232a03ac0010a3901ae000803711be22d405e82550956002c25884af094e1fb403a87a70f42199436f8079112e24cc198830f010e0424248848b00d60f1c68c818d00ce04cc0b685a5089905b63558661022a027c22240878002225c17782f10bda0a7c14e8265088613540238383119501ae248896109160f1c68c806701860374035407980f2137468c8a3d09220f1c7848cd912f207ec4b08087001d01d6000803704aa12ac00584a711be1fb44bd861304c60c5403c84dd09aa34644658cab0dca095c03a800f060604941598086817b000445a803704aa2fcc131816d0c5a0cac510820903060f4c0bb83091df6092c26a800b1a7e10d405e4177800205da0c1c0010c5a0cac08287ed01160c540bbcacd030e092c438416d800222d408287ed0a4217043d987b912de1d1430786131532132c18a83dd005e09a42708312820b0c5c16b40bd8aba2b6c4a1873f17d101be53e84d2806f01bc05e8037020a135400e800b022603fc16689ef12de25ec543888c81ff233445b843501fd01be01b85a91b2601bc4ae40bd8002007408288df09aa232c01b800b017a225c4bd87a70cca229c54788b50227137400e82cd09b603740ab80ad05720aa40b78dbc817b16a46d480010b5202f42e1810511be364c00e800b12ba05b41128cb7061214f40848613076e060c23e4037800202f408284d50b5200740058037010a13740898641094e05dc11282ff0a7a0c2426d83b7079e32dc03281090152070c15582c108fa1ccc34289930f5617d430988de82ef000408985a9020a1904253824b02ea237c44b8c8b10e105d6553891b10e6288c4314113868e00de2d4895d0c8200dc0a98001017a13542d484110816147429e85e504860a5a01bc5a912ba364c4ae85a90c820414233832b01a2036415880c5006e044c5128898806f246c2fa879112de00dc3cc899906120aa40c38e7c818b0004442887105860312089c91b0be6288c3cd8b830ded039e0738112822f257466e864081b71fdc22d40bd817a2d0a062c00111be225c4b68870817b00042b584dd09b6036c0ba84c301ba13d423180bd015a050c0a2845b161211c205ec001018a02f423840db81b6045c06180ac82eb003c2ec853109b613742b6856b09aa16a41a380dd1cca0a0442180c3055a050c056416d92ba18dc5b341058ad2191417b85a90f7e187c64180090c7a0f9469d4035806a371207dc0d508cd02ae0008ab1132617d429b408381060d0400e80ab010203ec15f81d504ea0bfc18384df0286005a07dc0ab010a020c1a0801d0d6a09d413c8b7b1b260b0425380d901f600cc75c40fb8002020c055801d010a0d0435a82791b26036425388df160a21c456d8a9a815700741a080ab020a26cc0bb8600815702ac1a082cd057102ae000834105720b0415f81c5010600740eb81a316c605d4183830902e2364c2c3898111a62d241ca408382da0d0415f808316c631ac13a8b730456090c05580fb138102ae1a082bf03ae07d426b8811001e16bc6c9840d0bc9020e1a0816d057e020c0d1827505f626ca041c08306820c1c0b680ab070a03ee095809d001e106c20c84668157020c0b68341060e0afc00e812b02ea3a1c00083410155020e1a0830702da0afc00e818901f6075c4ae801902ea020c64040fb800203ec0b6830906820ae415f827d1b26129c1678a25105a21c20c4c1430aee0d0415c82bf070a07d40f6850312ba364c23385af13a905b60b689cc82ef26cc1158061120d05b61a0801d020b05b4111810482db374c0ba412993822fec3c94105800225746c9848301be0f0c00740fb8682) (ReplayFast.packedGroup 6 0x1ee43dd86650e8a19b42228b99027a12c4257835d06be113414282ca821f07bc12a81a7059e092c087899683df003451b80788387151c2a2808a82eb01543b68566821f17b466640bf8bda12ac59286288153135c093400d8a7e069c27081ef017e00340ba810f015217b4131825515a209ec0e18cc7015e068422241c384c60c7c21f84e1033e09f40a282e5059a0b3c0e1821700ca0ac41c4831d024e0ddc23342e5828a00540db82878606019a13dc17504c613840f7853f034e02fc006810f015209ec12a427d860a07ec0a8427b863e1f5c0d0cde90e45067e0408151009502a613184e1065609ec568831f059e27ec4c28145054e0aa45708151033e068404080a9002e0c0a13dc32b087e098c2708217863e27ec4c28bfb05520ab41668ae0821f13840f7817504c6003421f853f021e0cac125831f13f6053c57086cb1629043e0068217086e10e40d380bf04aa05d400086e70a9a07045d387b50f662ac43b1810f03aa30c42848507051e1b4438b82610a5a0ffc51a410f817e0954000810f09c207bc0ba82630a7e0c7c0a74217817e09540ba800d034e15342f787b5174e09540d38001126212bc25887870eae17bc3b286e7066611343668265042e06545244265889a1b3c2968a3506d6299212dc4c50c5108c642b86c50c5505d600681a7017e15342a5817504aa12bc25884ab03ae069c0e0833100022e9c3da87b30bde2ef43588763087208c41098247842a011a118c2ed146a0c34389421f85f60b7c00741db886a13bc54c4175834e02fc12a800104aa29ac3dc874502e9075e12a8001053a0b8414f85ed0d021ed43dc866515621d140eb84a7096212bc0ed80d90496119c3e986a483b702f40b484e10382022c16986570a1e111c77e8365015e075441584de83af0954000817582ea06ce54c80bc82eb095416780d9101905c62f681c10c3e002430e830309561ff401c87b280e305c4096400d89c207bc0b680bf0a7e003418c862300e205d422d8c2f04de002c0b8814310662bfc26f417584aa098c19881a7174e1eec3368001061203c4073845502ea0dd4253846b08ba02f453a82c1101905d60a68deb1a2a05bc15182b881e309bc729800a81cf2c3c57c8e9706e901c618c8ad0801b13840f780bf001a03c4038825509560ccc31787b90e8a098c0b68a9901ce02f2087c509038a0992073c31f02bd01c6078800d017e09540d3854d0a96043c0d384ab0c521ecc35983bb00e2070423c847d02ea10f40c280e682eb12ac4dc84210305043e05f82550956069c2a681c114d61ee43a2875481ff06140bf856081e302fc0008254801b02fc12a80f1017e095419882e10956069c2a6854b03821ac435980ff001a14940878174801b02fc12a84ab0382069c2a5854d01fe1d8c359800c81ff1acc25580fe82eb11ec01d8d1e821f17b423b82f4801b14b423c82150876003207fc59f0b42148c23e810f021a1582078c7b314f102fe27081ef0bfa09ea01dc263053a00ea01cc6b300720ef423c40398d661e1c629829d0d8d006e07f853f005a006c12b8347009e366401c811704f605d42c3827d04f2365c15f89fb0582034405f88d10fd221bc46488951106061c2fc89810a9a1e443cc879b0ec6266433680f103be0d841b1832f05ca0c341f5852c828f02cc16940bf84f602fc3f0886b112221fc2fd89910f2e1e6c581866d160e1c3c5c740bf828e150405f85f50fca220444987970f360a34581866d06c61c3c2e641758a7e00e408b83471b321904253804f04f6246c2fd87990e8a20640a384cc822f0d1c6cc8081010a00b42da84dd09b6037441e82bf04ea27ec29e837f00c60f940968623054602b200dc0ff003600e601c8df0812f21bc1878230807304e45a1401b92ba14fc016806104f6006c2c385bb0832103c20a80970072118423380d1022e2cd4786862307e60c241bd838d08a2137c415891b19921e5c3cd89110cda016c25f85410132051c441850903b60d8a08bc0f904f614fc03283251e1a053c2278cc9055a1e443cb87990352267c48889990e8a141c10f814709d20e9c269403984f617cc3c8879912a61d1401c4111816e01da01cc03901f22a3c38c8a70812f106406c8466803714fc030827b12ba00b400d8b1d173e071401c80f90be61e443cb895312222a3c59f8a708037257400d853f00c20444166814f0c360c9c3f78097010e010c3ac8d9d052e116c08b836f09bd025e0ba8097105505d626f837702ee203a0a7c2cd0c462b8c154814f036606ec59a8510828f08042a0818710dd048e30d87d6822319040a983f51b260cac13d802d01f2246c66487970f322c0c38689990e8a038c08880bf02460102088ccc90f3619b43cc87451332246c44a888310de00fc0a340bf8a8221b44c8888080c325740168b43017e136c26e815701ba02b43e6846702de054c1a08635082204b4030870a817f2d0c05f8b1b0c6a33bc06f82b9059a13740eb40bf92ba19040a98d9309ba136c06e846708c610440bb82470e160b5405f882881ff170401b85fd008a020c0f788cd11aa1fc444c854d0a9603fc21f817512ba04445cf85af10e6190445482c706562e0c2fd87e70f2e1e643cd830d0d6e24444cc866d05361b5c1b08691017600fc0d7859d04b614220bac0370bfa07bc0418347009e16c46cc8641094e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d1458180410b121d3a0f5c1a3034e003405e81830b122baa0decc31008d00ae198863100561ecc108839883732d6c12a415b92ce0c6431281b113ae1874310825304de0dd448c8a7282ab0bdc13741418a26272209dc1010311047e6bf807a8223137426d876a821f136c26e81268217014c13740c7843e09ba054c11f001500ee21a826e807306fc1668c20805710d419886310f661acc16b8038801b060c054800d00f200ac12a803b0346031c3c08745103e10ac0ad40c7834e068c2c48bb103aa10ac06384d9017a135c085839b0cde2af2085c0dd070a257423340c7844a2e7a01dc1a70152068c0158255005a00ec0c1816d085610d42c481c1045619f439f8779027502a60158255001a02a403640c59b820e3c2358dc119e60fb41ce8e2b028a06e406340a980f202a4041848703aa0624131897b0f5a19b43d3866b0d42207c05e80c5030600fc1978d4505b902a632289cb043a2bba036c02b04aa01b42fe818880db17040d3854f0aa218340158255005a05b421a800d00f20704041826312f61e9c3d586650e8a01b4054810b017a061c54c844509a612a4088410b89b20b52036c079026e01b2054c1d50c1a00b4041826312f61e9c3d587ad0d421d14336832109b20b5405e82dd15e20fec54c402b8056189401d800d00f2069c0e0853f0002043c0fb810b015206240c882390aa2153c289815504ae0a4c2f58141083e0c245078613095e1eac07f8ae682ab00040d3807903ee02a40c481bd02aa0c24271832b1ac626cc5fd81f2837b136403c4155992601e20a0c5130b7e178c13f827905fd02a631281750362144c26c8155094e087c53582930f661d8c05481eb067a0c0c30d8067037a08640a041eb8c46002c6b883b707c214b42f2820d04fe0c1a0aac4d90152144c1ba8269067a0c0c26b83d10bce019c204829503d5042e131800d00f200ec015810f03ee07640d380010c4a05b40e0868106621ed43d987bb177a17bc358866d0872088c30681af05da0bbc0aa8213046a08542a285ff051e042c35e84af039a2ae20d7c3091925055621c82ed05de084c11a82150cbe0a3c36a87690d5a06bc2b3835f00a205520fbc1a70dce05b2087c02b02da069c01d800d00f2043c13186e709b2135c41e84d909ae049c12180ad03b70a8c0d6c4d9015207ec10f8edd02f72ff413441759ade187c1818d70821f000400680790d02043c3dc80bb07ba1d14167815b95e202f2087c1d500f2070405d82cf017a1a0419887bb0cda082205dc4d9107d00ae01581a1017900ae05d8189001a01e4312803b034e14fc0158d8304c606c403c81490662061c35c8ba7061a1ee4087874512b5043e2e081c1021e09040ba410f866201e40e085c1029205d453a8235180d02ee00680790176207c05e40bb8c4a18340d38239001a01e421f81c10a7e061c0008149021e0c5c11181830176075428981da817715442a781ad0d1e00fc05d86a30d3a24444a2885882930b0c24381d4821f061c35c817b030e043c4db84cc821f0cc413184ab09b2135c12180a9015900ee00681a7021e02f401d825502b607540a481870bda01e40e0823106620ccc19a8263005607dc0c485430aa208cc11b873f12de184c372831704b508de0c3823309a613345e1846f0dca105c01f87a70d2e1a8442242338f661ee44b787450dca1332118c43f0586061c2f68079038208cc131802b03ee06242a1855102960c5c0d6808b00aa1a3c11887210f6a1ee43508745017600fc0fe4233830e07045d387b90f761d14336895b04130b0c0c389bb1b022fc41ae830d02e907de29f83d307ba0f642a781891ae2188c18c84ab099e305423c41ef8dca2a620a4c00d00f2043c0bb814882b700ec12a85ed001a01e40d381c10a7e056c11c85510a9e144c0f7816d037e140c1bd84430e46254c33289450e7e1e9c5e186f9174d07be006848700f1076e0df82370a05056e00680790312056c0df827683930cf414341c3824e02b20adc16d001a062401d82550bda01e40df8001091a098c34081f30f6a02bc3328444815700ac18f82a9054e2fec13e403b805a043c0068079007612b4254815b0156070c4f58188838700b42f681c3034d02ae0ad802d007612a4256810f017a17b40d3816d0156070e3068083018a098c14f829d12f60cb417380470f420ef4353847e8157075416181870bda069c0e081890bfa068c2a385450156072420282fd03861a6405b84450e5a1a1c07680a3006102ae0ea81a3058617b40e0820901561d5c37889531b022e3c22282e3027a1a6a0adc10f001a01e4243806d80f206fc166806c807700ec087800d00f2069c24381d5005a02f42f681c1030600fc1618187099a1d0439f87490d422ac4359866d01e608cc6e7847b08f226ec09a815a807700b408780bd030e17b4006807902da076c54c80af0e7e1d24359866d03e6314c23c81d502120b0c4dd803b01060d044c2410f821e05b40d0c46b01b237420b8c3430721043e006810f031207bc12a8079034e07dc0b88311034217b422280af174e1eec33685850582136415581bf05a907de2f681a707a60f641ef84430e4625143b08001174e1a04296832b04c608346b882fe82e3062412a80e100f214fc188827b0b8206c40fb817104c509ee2f681c10ace05d43b4876d0db6061411886dd0f6a) (ReplayFast.packedGroup 6 0x66029810f0015005600a8009093a371400a8009093a017c00c808700ae00b46dd801b00e217dc3cb87991606266407c837b08b602bc15282a3040e05ac068865d0109015e00a808100e2021c00c85f70f322664071879b0cda1e3c4a2879712221e4435986b100ae010c18f830902ce21d444d88ab11ae056400a8009093a0c7c44d857b1af605f416e881d059a05cc10e4071864e0c7c26e84db02ae037403880ac8103005418f8009064a015c04c8087003217dc3cd866d0f321d143c789450f2e24443c8876307a60c2404080d310ea226c45588d7065e0cb40be82fd0e6e12dc55340d3866a0ccc1988e4310c613ec0c389a700e61b4c7268a4904ca065412c40998af6127402984dd09b609bc06e82fb043e086410d8bcc81031e443c787990f361ac44a289990cda038c1ad835d02c233840c3818506b2218a02bc0150012017c18f8019010e009c0d885fb00ae1e3c4a28b5502b612741048d571b05012e27384e501a61aec37f8c6908f210f421d8606802f002c5878374802b012c00b8015166a15cc030404b802e015c00a81b1166a137424f831901020ab426d824501ba02b4025807180e2058c096404b8096250420982188103072c00bc15f002a277400b8dbb0032021c2fd87990e8a020400d82ad03522a0463740818032021c00a89dd002e36ec59a80af089e006c34485fb0f3226643cb8b03010202163ff8865085621ba040caa712ca197200bc15f010e005400c89dd166a1a242fd87991332038c117849f0632005c15681b701020b440cf818a81031e6c336879913321e3c4a2881d010222ac43a889b154e12b425482dc81031e643a2878f128a259c2558bc31d061bf45ca80ff0999005e00c8087002a27742fd878f128a0c64057801702ce020200bc44f093e0c6409781a500f60a9c1bb846108ca34dc158801706010206455809910e9005600a8c0309b6035200ac019010e045c6dd89eb0c42188c229853f02be17ec3cb8799122226643a284f508b61154057801501021cd40428a8103522b8c153811f0c6e117415f81c5120621bc4528a931105047e6dd8019010e17ec3cc87450f2e244439a80af0f3619b44cc8b03023e119c1cd8377072e0fd455081ce810302bc29f815f0bf61e5c488879b0cda1e644cc8b03005a129c25684a9010207ac0e7839b08ce047c3e08901054d07ae451893d11a1073e55e886f114a225416e8882823f034415886410b0e16cc32e886e810302bc2fd87991332057c1668ae3023e06a41bb8a8108ce21ac53e8f00802b00b44e08c6b010204ac00a8b72810b22844648a7d12a102060168085010207ec5c5818b802e137a04cc5fb0f3226643c78945119e061c16480ed01e620740688ae312ae06a40e2809907522cea0b8c78f128a059e2558e4e82b7056c2558a791c96390c56a8894822f188431184f50446116a00cc0870032015c0b38309063e186c02f861900c2098c12a8dc509b6055c22d80bd185e29d41148b8880c3045c03041678032021c0b381a30306057c05e89eb09b6035459a86890a0a075206ac62301aa073a0b3c18302be02f46dd856904aa188c0c38319166a12ac34484cd03aa1d0439e803f0d4225140798a790c5a02bc131832b16bd00660068019166a0c94344815f03aa02f40b381a3051a2aa40c1416780320c6459a832502be02f46dd825509560af40d3405f82ce002200ccdc503d6069c6dd8255017a061c043801906120c7c6968262803327ac311857d1312033406a82ad0552006402f40df89b6055c15640878416127416080df0466246c0c585011b76019400d80871b320a640b881a91502044e163886a810f037c119891b0416010c0c58dbb093a0b042808087052e0d041a483470226367426f82b51b2908760318234831708cc105818b00860b0406f891b093a018c1128501045608742bd8d7d02e608d6415845b071a037439280ad1c4e04b210cc5ab1ad105ce1528173043201ec1bc83f30bb6177c3ac421d8416127416080df0466246c2808225036218746ab82a5040d062e06f82331236082c24e8063063e062c10e86208467082c24e8dc484630b1444442078086021c0b8820703a61fba105c0df058200240af82a9054e033403381bb123505c602180870415037e06f8171029202f2104c62112320c7c07840df81be08c40ea8d4901be08c40ea8dbb005a0b040218209010e32d403d84db03d508c601682c3017a032c10440df80f20b0406f822b03aa05ac16180d9017908ae18c82c11a92010c112831f001208ac22d882b185e0e3406e826f0576074c10f422b854a03c40b9831300f5089616082a90c42188c111c0cd043b26240d840df8582082406680cb017a010c16181d515ca2cd406f831f03161f0415381cf023e31c40cf801681bf095410480cd0582037c15381cf035200342558a591c9d037e10480cb017a0b0c0ea825505820a94255817300f6037c11182ba81bf075412a80df043a0adc111c1c51572136c0d3421d856a38bc1a5417383a205cc55f421988a20e34236872503a205ce15d820302e609c41a5420985820aac154824f063e00241938b351846115c22d80bd071a0b0c0ea882b0e4a037447b812d015907de25589a281f300b42fd8791133e03e40fb88c900361faa07cc8a101f213920fbc5fb0f2e1c343cc899901c6)) (q (ReplayFast.packedGroup 6 0x14a201dc07f0092005401d808704aa098c19881a700ba2e9c3dc8745013202ec16781b28133129c04c407f80fe012401d8015014a039c45c88d70be610d444d85c10f221e5c3cc879b12a61acc48889990e8a19b42228321015e1e1c14f829d09b207cc4448dcf01e22a9c23c8c0f01720eec07440f191120c843fa84a905aa105c1a78875051e1c840c382dd070207f2073c5f3014a05c403f40a58076029407385f701fe08c2073c0a500fe005445c803b086a1e444a98445015e1e643a283210f3619b43cb891111ae1e1c35987f505c203fc18f87d7198e222413e82cf021221d46e78c5308fe05a41f584a905120cec61a40a585c201fc024803b0aea029421a8b85018e1ed433289930886208c1bd81411101031e255896703ce12d435580c70e7e1e441a984cc818f10d44a9811e814b01fc00a851f15f5021e043803a80ff029401d8049010e136400a809900ba0b546d5405d80fe15d464981f30282186c02e40a58076005409b8243010e0264253821f1c9e1ed44c985f70582246c0e982ba8133090c09b817708c5021e18f81ac80bb039c078403b80ba00540b6803b04aa01e4024806d0b8210d425581a7038200045ad8931141202fc3da87b30f72030405286650ec61d1440b8443146214a419084cb070601dc0cc820f008d00ee02e8049002a01b403c8255000205b401d804f043e031a01dc05d04aa069c024801500da00040b68099010e1ecc3b18527076e1ee43a287b5156201fc05e8a99087210dc00084a7095e12c401d861b0c2e053c0ea8efd0379031e06c8467073634840c14099802a017412a816d009201b40d3800100fe021c3da87b30cca17bc3b18527076e026405e82cf009e048c063409980ba09540d38049002a01b4000816d00f2021c3d987630a4e0edc3da85ef0a5206641068665102e05a404c826f05be04d4131821103ad04d618f894081330cf41818443088a019c1178146810f0954340862b0132098a02ec5f3002a021c45c88cf0f22254c02e8a8f1155017e3cb8911058e04ba02ec08700ba1e5c488805f025f21d405bc25d010b013c10f405d810e129c3cb891100ba0b1c097405d810e129c3cb8911025e021c46b801500920174042889b0bda1e444cf88b9119e29343cd866d0f321d144cc87971222264c3fa818701f204d44448dcf00460c340c080b709a60d8c1ae867903be078433b82e903361982011c439086e1e5c4888791133e022c01187030cbe249c0e34135802a021c46b88cf030e03e4070804900ba021444d807f0f22267c45c8a4d094e1e6c33687990e8a1e5c48887f50b82076409a830d09a608ec533835d07f61bb436a413583b2022c0fc865f0db2063453384df06120de40a7861700750216253879712220054042812f84ba21d2042c791133e22e44678a4d0f3619b44a987f5030e021405b8371089503e63cd866d0f22267c097405d80fe1e444cf88b911ae233c52684a70f3619b43cb891112a61fd43c3825d10ea061c0b4808511360a7c14e80f9059a017444440f9853a0a7c3b1895302460df413782d3076e1534108852a810b18341708085065603e2097c54d11ca139a02ec81b00b9047e359844503ca314a043c0870be503e61a8869b06b9021e3c78945010e393c04c862c810f12ac02485c1002a047c07c812f0be61e3c4a286810c56021c448412f895e12c400a811f0092170407c89bf06560cc41998085049601cc1a7889310c61b04369871b0be60b1c3c887971302267c3b189110026099440d826081f312c425784a70bba189c2cc85a50be61e5c488825d052217cc3cd866d06a21e643a2879112a60d3c390886d04023c0c1ae81fd01f210ba08fc8b11c3e0cac19880851119045e339807304ca1b3436786c104c2206c00940f9870e27f203fcd7d0f7e0722024c07f09aa012408f801502da068c0e0807f0a42009c03c812f022e10d43148b130f6a1ecc3db80bf014a03d43328ab109fe1acc58189c3138a112423c8a41009a065c07c813506d61fe208bc12f009201e408f801502da068c013811704c60cc43408a130f6a1edc3dc80f50cd62c0c3a2818f0305045e03f81b1022d04be03f81b1004e12ac069410b8606042a08fc0490346163c0134117879a0cf41818d7116ed012603f81b1004e0054069804916d22bea024c5f30f1e1e644a28745178617cc3c886b301a6215c53c84ab0202314c2e4804881a7320c19e830300122dda03fc1b1004e047c0d1800d034e01fc09781170f6a1ecc3db8ab10ec62c0c29487df152229540ee890310122af40ca836b01a5045e0dc8681022e098a097c015004e047c0d1816d034e01fc03c8d290305047e2f9878f128a1e5c488811f004e38f40d88681025e160408b8bab1126129c55e839b1db904be468889516b6045a08fc5f30f1e25143c88763004e38f400a8681025e056c08f889282b7009c3c7894501323b5a097ce3d0f1e25143408895010e18aa08fcca10b16310c08f868106560b1c1258862823f215c2cb844d0d9e162c5468c430d0212ac72581e307ae2b0208bcd6f02ea0cf44ba402b834e00340e0802a81ff0c7c64940f989660ffc23c40e586c2217c1ae40d5832e0732069c3a1039a1b0c3824099802a021e19580858496085a040c1c1001a069c2c480e480e32954157405f830e2a8a02bc3ad09c9) (ReplayFast.packedGroup 6 0x1b147778750805728540c1401d8be61c443c84015809e067458e400b843e05541ba8125001d0026448888d143e222a003c009006200ac0038015001200c400f81d50bfa068c016816d086a070400681a7001616245d082630ef61de400e86650ec612a425684450a52149c040821504260ef405a80468063002400a800702da01e400d802d086a28240c1401d8b1220e45d040078012001c00e802b8ade018200ec5f30012001c2fe800b005a1e444a9801d086a111405784d909ae090c056812b025a0c9c0a282ad09ee188a00fc2cd037e1c1c58e8c20803b1e643a287970e1a2c0c00485fd005a00543ec88b3019e010444e400b8012005418f8341003a31ac4e0812901561b2c0a882750689001e004802d002a001c01b803100161f8446488af112210d42f987910f2e1e643cd895316061d143368445064202bc5a1801b00c2202430c88f9055204cc58482cd00de12fc1858652801700c40048007005a002c21a85f30f22254c22280af1686018430c86170ae623e415482ad16120b34421890119de04c4053400b806200240038037005a0054459888d0be61e5c3cc879b160626643a2866d01922d0c00d80611502202430c88f9035204cc5848ae3055a219c51f891b015e061c5538f030616007c07940078012005401885fd005a006c00387e1119222bc4638891086a17cc3c887970f322c0c3a2878701920a7c0bc829d077a00aa003c01b005a001c2f987910f36267c336800b020202bc02481a909cd01267148cd3055a0c2402d400b800e17cc01684350f221e1c4a9892d0f321d143cb8b030ec6267c3c7801b0016092414f832102f20ef41dd85ff089a084c2ce85288017225427382270202002c0c980a10541001e00d802d0fb222c4459888d0be61e443cb899f0d661d8c5818911000e2adc2c48a91120611d43d18bcb1466012a003c5f30f2e2c0c6c68791133e28e43cc87450f1e089c3ec802d158e092414f817907720ef42ff8007089a1c04256817f12a20e2a018c009002a0c7c1a0801d042d00ae147800b9b1a0c8420b400980561354005807900120054005816d086a0954255802b0a4200c41318a790ba21ed43d987b9018219943598745088a110c40b8c5308f22a641c1809f07ee0f0405c86930e3500c60048015001605b421a825509560c7c14187230e7a111454c80af15be02f2005c0090056005400588b9086a135446787c51155004625584350f221e3c3cc89d312a61acc4a287450022110c23c86fd18b60da4410400b801200ac2908015001612ac5c084ab086a031c3da87b30f721994359874500221114221847918a60c8426583690dc20792005c5f30f1e2514255896706562a9c135400980561354024802b00da15a401882c100120194031830300a6042c005821f1a2a086c15c400980a2002478684dd067a136c0338689107900c60188049005609540368263066215a400a805f0c5a1eec33680650606188c1848a75017a0214054406580620954024802b00da098c198862d0f721d142b480091e1a0cf454c8067017a1a2406c82cf02d5017e2b484a700a2002478684dd067a136c06e806708c61a2416a817680a3129c08540318062005445c802b119e17cc3cc87450f2e2444024806d1136017c04c832b065e0cb40288b9900ca03b405f84cb07fa141a032c0a500ca16b410f40658ad23c34029806500da02ec54b82751ad10146036889b065a0cbc46785f30f321d143cb89110f22267c29085c10c1a129c052833d0606019c117808d0a0e100c3398405017e1b6c38e8051030a158c50f81fc811b101c046405f8062017c2f940998be61e643a287971222026454c812e8133233c2f9879b0cda0d44036889b00ba1e5c48885690b820264283839b094e136c5ed4099894e034c2f9879b0cda148426d8099067a0c0c30d8067016e097c1b0818710ea0b3c40282a6816f101c2f9879712221fd42d38771011e02dc781887480630124015806d002a00c4725806d066222342f987971222039c16380b710c5039e2f987990e8a1e3c4a2879712220cd4199832b01ce2e6407440ed8be61e643a28b991e1e02fa074c06d0ad2214c4d1858709b602fc786806500a62a5c6b484dd04ea257a05fc33d06063c5c05f40e78656189c4c081c50177137405d82be810f0d4405f4031810e01240158031058200ac06980490ad22f2425384db01320cf4181861b00ce0a9c0dd88051235026e2f98797122202da018c06d0ad217dc3c887970f1e1e6c4a986b11222251433680310ffa0ce402e8337129a129c226809909b61aac19e830300ce08bc05f87e109ba037404d8467022a195c1cd829d18660bd205fc4050d1617dc3c889530502196c04589f31e061d6a018c031112102ee26d80dc80631e6c33683510fa21e644cc878f128a1e5c488894d10ae1e0c202841709b602dc34b84dd10c6026c0c38f0300620d74076813d011502a618180a58ad202660858f0c810f00ac0368015115e22343ec85f30f2e1e3c3cd8bc91222251433684af09621e0c22680b710ce0b1c03fca751e061ada036c10f00da0c0c00c406d940e35c41808305067e0884007806705ee0cf4054405d830a0c341ae403b838e06ac537402b80fe012400a806d007605b421a82550956069c0008b5b005624c405f87b304c604243b1831f0f62))) (q (q (ReplayFast.packedGroup 6 0x146087804f859a00a4503805b001d01160228a0c809700dc0994049858e012a022c009008a007616684dd05f2136c08882b902ae07a200ac009000e37bc00c810f19b2019c18080cd06ae31da003c0150012007404d804900da013c40f8081059e01bc5c8832b000e01a44a4400783e602bc003404f809e026c00a8081002a002400e804900da018c04780e4809f002457a815f063600d44218b1c8093020c1a080d716360272010c8c90abe1cc200ac0150042289c3f14021803a023400481a101360084067807e804300740708027018e12ac08085f31792041402f8a2513a628340108333069a156c024401d80120074020c037010500561678014803b04dc00e403d896a0c5c30a401d803a01b404d83110fb5007604d80e10082007401e88b88083289c0af401d886a0072019c009021e281c5138032807b17cc3c8899f0f7a1e3c4a28797122225bc457889d18fe32ac417885714361cc437281048073032c0af882b19b200641b9845b002e0e3409340338012043c180832b067e2f2400784a700a5002601982c10012246c027803903e6324c0a6830900ca093409684d5052200f40288d79008101460f98c93029a33ac05381bf01820e4c0a04039809e00e42e9404f801200cc1638084807300e401b80450066002408980330582013a004c039146e002402880330ba601a2028c033001200e401b80f3141a01a2004c039005a002401a85f30f22254c4b7822d00a1002601c802d006e00d42f9879112a60024028401d93d2009400e408f886a1f1203fc0451419013e64e884b150100e60198039009e01a201cc033058201fc0ae8039037e07cc649814d00ca093402182030be613540e287971c920a4201cc03300fe00e4043c2c701d901fe09b8039022a009c2f983310f2e2f24488828a80a302440314039806600e40288069858a0182028c039009f00cc48d82c1002b00542204039807200cc1638085009e092c08e87d316820d2c02883770e5d00e6034809f010e01fc64981f3026e00e40a681d300ca0a54095407f8be61e443cb878f0f32267c4b78911128a1d143de860f1d7a38942af855d18b6286c03f408780d200cc01a82c710ea2fd44314069806601a4163809310c501a6027824b01b2087c1a5846702de05ea028c39701f50026022899f12de184418780088083025c44a403380660144043808d00de17ec3cc87450f2e1c3458180a5005a01040344087806601442fb879112de023c744405f8fd2007445940338066014401b80a100be00b404380610152021405c87970f321e6c48889990e8a19b4034817d06420b72054c051146e021c0198051005a018c2fa879112a604e4048c10900d1021e028801f00660244073808503b2014401b80a100be170401680630bee1e443cb879b01f2267c3b189110cda006c16684e7146206a41538309010e08ec1e48a6681230b64048803300a200b403185f50f22254c03480350211025662a8080806702540198051006e007c51185f50f32266407187450f2e24443c8896f1126218c44588770c260c5c01f401f890e007a04ac1370065017600e8866807f05f46e7803e8067014401b803280a3017402f805100da135405f8d38810f0cbc04a405d8f92014426a81370bea1e444b7860f0f3226643c789450f2e24440718a2311261e0c678869e80a3014409a805f00da018c04085f30f1e1e6c4a2866d066e0ce451080a900ba021a09ac5f50f22267c4b787bd1c4a1f243c8896f0c1e15742af87990e8a1e3c4a287971222286c429807f8c1e1b943aa4051826a029402f806d00c617d43cb878f0f3624444a2866d10a6286c19c844d00a204e403f808480a301b402f85f50f1e251419c879712221e443b181d901ba014209ac1350bea1e443cb89110f1e25143cc87450272288c4cf87bd12de226c448886314363bdc63f81ee8273005457a413583b217d43c8896f026a327c02280dd859a136c26e8157022203741d580ad0286019209ac1150fa2226c44885c1009504ce04680ce811f02345a14041968603c4020408982ca029402a808f0cc61db42268abd0aca0222098cd01034d04be20089f8809316540248560825b07440da4123842a0bcc23b852a807f00fc0914029867e00a2095c5770a2613542df412989b2135c121807b038504961ab806682470fc430740cf9a1a2c9c50183ef019d001e003813a818b001c062411f800e0e7206dc00701b5045600385d480d7001c0354083800e020a04ec0070139042e00385568213001c2524107800e09ca07fc007133503ce003810681e3001c32c40ed800e0db2074c00705b5039e0038b8281cb001c55540d3800e3b8a067c00703e103260038bdc818f001c6b940c1800e35d205fc007181902e600382b2816f001c0f640b5800e273a055c0071be102a60038e44814f001c6fb40a5800e1fc2050c00711a9027e00381908133001c0c4408d800e04e2042c00710e5020600388b680df001c46d406d800e238a034c00711510196003832880c7001c4664061800e221a02fc007113100661b9801880b7087c029c2f704d101460038853082e1afc1a7871b11aa30345ad8068809717d43c789450f2e244450d87911dee267c4b7804b0f3619b40288ce1066a3be41aa80e480a30c8c30a404b8abe184411e84e6809315645674031896a) (ReplayFast.packedGroup 6 0x129c0d48ae305560534057806501d62e4c11f80d103a207d4233807b0746054a000c0050006002412a800b001a000448640098012003c26a8017001204a4007400b89aa0026001800500f2002c12a84ab001201ac0078013002202f40c3809f05f2136c26e807b015a04842d58075159a17a41848b7504d9002e001801303aa095434a800f0016000c0028255001a000400a833513c50056001800504aa000400681a700f2046400487a70f5212bc07a8767089a1f2c29386cf07ad004e001800f00f2095400984ab00120074035400b801601aa009c003000a004405e818700f209542e082cd002605b403581a7001a000408c8009142e278c56d87a909620ccc39f87b30ece134c29383d508dd004e0018005001e0954005800d00022b6c3ab87b316150046001800f00f2095400884ab001201ac0658dc51b8200d41f68cd9023e24ec1f44011800a000c03c8011027205b403581a703fe2842008c003001e01e40018005007205b40358183001a2852007c003000a098c007825506620c3c03580dd03aa04e405e81870586052a007c003000a095400680011a450026001800504aa069c0008a5a800f000c0e040058132000e00480030022020a001c005000e021400a808100da003c270800905c20b1c53687910f2e1e3c3b18b03122225143c1800300de032406d80e909aa028406985090f46100c33986cd0d9e09845dc852d01120dac0098a3480070014036800f002a0204003808514da1e3c4a287830f2e24443c8800905c213540508a4914ca2e9c429833500e60d3c20b86c10e0a006421a8787032e0a8406a80030166028c07783a08033003c00a84d5002e002200ac015000e001404282c70022008200ac0090252003a002c005000e246c2d1800e800b00142fa879716061e444b7800f09aa00543e78023035e184200ac00f09aa17d43c789451dae38dc71e801900b21fa400a4019866617d43c8896f19e2003c26a8797160623443f28c3b0f86198c5764015803617d2002c0150bea1e444b7800f09aa0064003887519e2235c21f87f50f2e2444359895300120b8400b8435198a2b3c64b87870166200410282cd05421c0c444800503262d940cb893504a1006621f85c1001e002400b85f50f1e25143c8896f12a6003c27084350c26183c07b824119e228b41ef8019005d005e26c84d70486049c05680c30aee005c0ed883e802f05041d28016802b00442fa801511721f64458801b8646006a00ac00f0012121c09480070bea1e644cc80e30e8a1e5c488879112de005443a888911ae22ac191803e802b17d43c78945000e26bc00a401b8f1e25143cb89110f061a7c477401596b621b2008c4d5001f003c00480110105004e21a8b4e8023003c0258008801f003c03680150102001c0428a6d0f1e251400880a10036018c3c8899f149a1e5c48882c7014a041c05f8a6b174e19cc009881b1862198c3308b4e8027003c00a8007010a29b43c7894500221e5c488806d10a6028400d8a6b174e059403986c1020e19cc3678a49017e1e443b182c701aa0254009401b86662eda008c0090a42003c00a8081000e0214536806d0022043c007806d002a0204003808514da1e643a2878f128a039c4d388570a4200443cd866d0f2e24443c88953133e0b1c03180a50012286c202834f089a1c140278061007619840b48817011626ec3c64015801e018c00a801b0012012c0078063002a006c016806f000e021416385f50f2e244458187910ec61acc4cf843f014a028405580f1016a1e8c4818d8d146601c200dc06f000e021416385f50f1e25143cb891116061e443b1899f00120b8403680c90b2e25244e289c30c520cac33981c5009a1b3413080bb01fd005600a80090036020c003800f010a0b1c010c06d017e07da00dc00f002a02840318007010a0024170802d00da02fc16385f5134626043c887970f1e267c3b18911128a286c0838853174e059408b4015802a003c01b806d000e021416385f50f321d14255810a803300c404540158012005400c400f804200240418027004200b400780070a42006c48d85f50f2225bc30780250b19006e0048021001e17cc3c8896f00361844184807d01bd006e00d8020804f008402080088047222446e8ba111ad008603f80070042003c2f987910f1e1e643cd899f12de25143a2866d0f7a246c00380ed004e061c081878301f900860108521001e001c48d85f50f221e5c3c7899f122225143de8023159e25cc1208025117200f44574023801e001c48d85f50f22267c3de87990e8a25bc01085c1006622e444488cf10ea23b42dc81871e0633c401184d30f8a0fec03b40198032043c66c830515c2037a010c00f013e002400584dd05f2136c03d80ad023604842b585ab00ea1784133840d0729002e00c810f19b207ec182800b04420492007c009001e020c007802d0a420084012c43500120b842f98a2513d21e4418b8315004a254c4b786b3198a183c1ef805505361c6c3578caf06d204ba010c045001e00dc213400f80fe001c02480870bea1e444cf87bd0f1e25143cb891112de254c0768045018e002416680291a22003c1fa8051086a184c3078a2d169e090421983df096a022c01085970809012602985c1008a076400382cd0be61e444cf895312de1ef402e87731172012445740538012)) (q (ReplayFast.packedGroup 3 0x40168037034e0034041848704c6075464f830f0f521e843d687670dbe1a9c3368a3117e212ec3ca8159082e0a2400585ed024619fa005c0070006002c00783bd07d6043409f82f30162091a007c47f05d214aa005c003053e0a741738047077a11fa004c003000a000401b800d00f20024015816c8013000c0028007000200dc0418263061e003401681a70c1e1ea43b38a310f5a19b43d086a70dbe1e9c35080f500f200240ea813906ce02f416184bb0f2a056420b81e10d2e2112004c003000a000401b808304c60c3c006860f0f561d143d386a101ea01e40d38035059a02f40c3818300862bc4566836700ae) (q (ReplayFast.packedGroup 2 0x140038003030602dc0468d011686069a003c0010006068a000c003000a000401b800d005a069c003860f0f521d9c51887ad0cda1eac3a287a10d4e1b7c0b684350012020c00f8a3704c6075405e830f058612ec3ca81870642052c144800a800f000c0008009005a031405e8003000a001c0c380090292) (ReplayFast.packedGroup 0 0x280070006060c09884d50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464130 : (runProg 6 (evenMask 217) (s2464130,get4 s2464130 0) p2464130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h105 h107 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2464130 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3943,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R u7 Z1973 7),Z3097⟩,⟨⟨(R u71 Z311 71),Z4043,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R Z2302 u61 61),Z3384⟩,⟨Z575,(R (R Z1477 u89 89) u125 125),Z2586,Z3641⟩,⟨(R u32 Z751 32),Z1698,Z2797,Z3831⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3971,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1039,(R u48 Z2016 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z376 1),(R Z4106 u100 100),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1237 u26 26) u27 27),(R Z2377 u112 112),Z3434⟩,⟨Z618,Z1516,Z2700,Z3696⟩,⟨(R u113 (R u65 Z828 65) 113),(R Z1768 u43 43),Z2821,Z3873⟩⟩,⟨⟨⟨Z162,Z3993,Z162,Z162⟩,(R u6 Z1077 6),Z2126,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z451,Z4137,Z451,Z451⟩,Z1375,Z2424,Z3505⟩,⟨(R u70 Z664 70),(R u91 Z1573 91),Z2754,Z3760⟩,⟨(R u90 Z889 90),(R Z1875 u5 5),Z2859,Z3898⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4015,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3327⟩,⟨⟨Z527,Z4166,Z527,Z527⟩,Z1428,Z2541,Z3591⟩,⟨(R u7 Z703 7),(R (R u32 Z1612 32) u64 64),Z2776,Z3801⟩,⟨Z963,(R u70 Z1935 70),Z2906,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,(R u71 Z1988 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z315,Z4047,Z315,Z315⟩,(R u32 Z1174 32),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨Z580,Z1481,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3653⟩,⟨(R (R Z789 u96 96) u112 112),Z1710,(R u51 Z2807 51),Z3837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3975,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),(R u48 Z2025 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z399 65),(R Z4111 u100 100),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u48 Z2384 48),Z3441⟩,⟨(R Z627 u69 69),(R Z1531 u96 96),(R (R Z2722 u49 49) u61 61),Z3712⟩,⟨Z845,Z1803,Z2834,Z3877⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4001,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R (R Z2142 u46 46) u58 58),Z3301⟩,⟨⟨(R u90 Z459 90),Z4149,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1395,(R u48 Z2444 48),Z3512⟩,⟨(R u70 Z673 70),(R u91 Z1579 91),Z2758,Z3764⟩,⟨(R u51 Z905 51),Z1889,(R (R Z2880 u52 52) u64 64),Z3903⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4023,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R u107 Z2252 107),Z3335⟩,⟨Z548,Z1442,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3611⟩,⟨(R u71 Z720 71),(R u1 Z1647 1),Z2781,Z3810⟩,⟨(R Z977 u52 52),(R u70 Z1944 70),Z2910,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4083,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1193,(R (R Z2328 u105 105) u125 125),Z3417⟩,⟨Z599,Z1490,Z2684,Z3660⟩,⟨(R u1 Z798 1),Z1736,(R u51 Z2812 51),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3979,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),(R (R Z2059 u100 100) u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z422,Z4118,Z422,Z422⟩,(R u91 Z1354 91),(R u48 Z2392 48),Z3454⟩,⟨(R Z632 u69 69),(R u32 Z1538 32),(R u113 Z2733 113),Z3735⟩,⟨Z872,(R (R Z1823 u44 44) u52 52),Z2841,Z3881⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4007,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1102 70),Z2158,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z474,Z4158,Z474,Z474⟩,(R u91 (R u90 Z1405 90) 91),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3521⟩,⟨(R u70 Z679 70),(R u32 Z1590 32),Z2762,Z3780⟩,⟨(R u91 Z926 91),(R Z1901 u69 69),Z2886,Z3911⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4029,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R (R Z2275 u100 100) u112 112),Z3353⟩,⟨(R Z552 u44 44),(R Z1452 u61 61),(R u113 Z2570 113),Z3616⟩,⟨(R u71 Z727 71),(R u65 Z1673 65),Z2787,Z3820⟩,⟨Z982,(R u70 Z1951 70),Z3052,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3965,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u71 Z2003 71),Z3199⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4088,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1213 u96 96),Z2363,Z3427⟩,⟨Z610,(R Z1506 u26 26),(R (R Z2694 u100 100) u115 115),Z3666⟩,⟨(R u1 Z809 1),Z1744,(R u51 Z2817 51),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3987,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),(R u57 Z2074 57),Z3257⟩,⟨⟨(R Z442 u26 26),Z4122,(R Z442 u26 26),(R Z442 u26 26)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u107 Z2419 107),Z3491⟩,⟨(R u6 Z644 6),Z1550,Z2742,Z3756⟩,⟨(R u90 Z880 90),Z1860,(R Z2854 u115 115),Z3885⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4011,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1113 7),(R (R Z2167 u105 105) u122 122),Z3320⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4162,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u90 Z1415 90),(R u121 (R u113 Z2523 113) 121),Z3550⟩,⟨(R u7 Z695 7),(R u32 Z1601 32),Z2767,Z3787⟩,⟨Z951,(R u6 Z1915 6),Z2900,Z3917⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4036 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),(R (R Z2297 u46 46) u61 61),Z3376⟩,⟨Z562,Z1457,(R u113 Z2577 113),Z3620⟩,⟨(R u32 Z742 32),(R u113 (R u65 Z1685 65) 113),Z2792,Z3827⟩,⟨Z988,(R u7 Z1965 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3944,(R u1 Z16 1),(R u1 Z16 1)⟩,Z998,(R u7 Z1976 7),Z3098⟩,⟨⟨(R u71 Z312 71),Z4044,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z2304,Z3385⟩,⟨Z577,(R Z1478 u125 125),(R Z2593 u122 122),Z3642⟩,⟨(R u48 Z752 48),Z1701,Z2802,Z3832⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3972,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1041,(R u48 Z2019 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z382 1),(R Z4108 u100 100),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u90 Z1307 90),(R Z2379 u112 112),Z3436⟩,⟨Z619,Z1517,Z2703,Z3707⟩,⟨(R u65 Z830 65),(R u107 Z1783 107),(R u51 Z2823 51),Z3874⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3994,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1086 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3291⟩,⟨⟨(R u90 Z453 90),Z4138,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u32 Z1392 32),(R u107 Z2425 107),Z3506⟩,⟨(R u70 Z667 70),Z1575,Z2755,Z3761⟩,⟨Z894,Z1880,Z2862,Z3900⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4018,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3328⟩,⟨⟨Z533,Z4167,Z533,Z533⟩,Z1429,Z2560,Z3598⟩,⟨(R u7 Z704 7),(R (R u32 Z1613 32) u64 64),Z2777,Z3803⟩,⟨(R Z973 u52 52),(R u70 Z1938 70),Z2907,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1003,(R u71 Z1991 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4078 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1178 32),(R (R Z2325 u105 105) u125 125),Z3412⟩,⟨Z583,(R u32 Z1483 32),(R (R u51 (R Z2617 u49 49) 51) u52 52),Z3654⟩,⟨(R (R Z790 u96 96) u112 112),Z1715,Z2808,Z3839⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3976,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),(R u48 Z2028 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),(R Z4112 u100 100),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u48 Z2385 48),Z3443⟩,⟨(R Z628 u69 69),Z1534,(R (R Z2725 u49 49) u61 61),Z3713⟩,⟨Z849,Z1806,Z2835,Z3878⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4002,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u90 Z463 90),Z4150,(R u90 Z463 90),(R u90 Z463 90)⟩,(R (R Z1399 u26 26) u27 27),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3515⟩,⟨(R u70 Z674 70),(R Z1584 u96 96),Z2759,Z3775⟩,⟨(R u51 Z911 51),Z1892,(R (R Z2881 u52 52) u64 64),Z3904⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4025,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R u107 Z2253 107),Z3337⟩,⟨(R Z549 u44 44),Z1445,(R (R Z2566 u49 49) u58 58),Z3613⟩,⟨(R u71 Z721 71),(R u1 Z1653 1),Z2782,Z3811⟩,⟨Z978,(R u70 Z1946 70),Z2911,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3958,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,(R u71 Z1999 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4085,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,Z2360,Z3420⟩,⟨(R Z601 u5 5),Z1491,Z2686,Z3661⟩,⟨(R u1 Z800 1),(R Z1741 u100 100),(R u51 Z2813 51),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3980,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),(R (R Z2063 u100 100) u112 112),Z3245⟩,⟨⟨Z425,Z4119,Z425,Z425⟩,(R u91 Z1356 91),Z2396,Z3458⟩,⟨Z633,(R u32 Z1543 32),Z2736,Z3737⟩,⟨(R u90 Z873 90),(R (R Z1824 u44 44) u52 52),Z2846,Z3882⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4008,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1103 70),Z2161,Z3317⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z4159,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u91 Z1409 91),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3524⟩,⟨Z682,(R u32 Z1593 32),Z2764,Z3782⟩,⟨(R u91 Z929 91),Z1905,Z2890,Z3912⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4030,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),Z2276,Z3372⟩,⟨(R Z553 u44 44),(R Z1453 u61 61),(R u113 Z2571 113),Z3617⟩,⟨(R u71 Z729 71),(R u113 (R u65 Z1676 65) 113),Z2788,Z3823⟩,⟨Z984,Z1952,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3966,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R u71 Z2004 71),Z3200⟩,⟨⟨Z368,Z4089,Z368,Z368⟩,(R Z1215 u96 96),Z2365,Z3430⟩,⟨Z612,(R u90 Z1512 90),(R (R Z2696 u100 100) u115 115),Z3670⟩,⟨(R Z814 u49 49),Z1746,(R u51 Z2818 51),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),(R u57 Z2081 57),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z446 u26 26),Z4133,(R Z446 u26 26),(R Z446 u26 26)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u107 Z2420 107),Z3495⟩,⟨(R u6 Z647 6),(R Z1560 u27 27),(R u113 Z2745 113),Z3757⟩,⟨(R u90 Z882 90),Z1866,(R Z2855 u115 115),Z3886⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4012,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1116 7),(R (R Z2168 u105 105) u122 122),Z3321⟩,⟨⟨(R u107 Z513 107),Z4163,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u90 Z1416 90),(R u121 (R u113 Z2531 113) 121),Z3557⟩,⟨(R u7 Z697 7),(R (R u32 Z1609 32) u64 64),Z2768,Z3789⟩,⟨Z952,(R u6 Z1918 6),Z2902,Z3918⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4037,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),(R (R Z2299 u46 46) u61 61),Z3378⟩,⟨Z563,Z1462,Z2579,Z3632⟩,⟨(R u32 Z745 32),Z1693,Z2793,Z3828⟩,⟨Z990,(R u7 Z1967 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3945,(R u1 Z17 1),(R u1 Z17 1)⟩,Z999,(R u7 Z1977 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z313 71),Z4045,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1168 32),Z2306,Z3386⟩,⟨Z578,(R (R Z1479 u89 89) u125 125),(R u51 Z2613 51),Z3651⟩,⟨(R u48 (R u32 Z755 32) 48),Z1705,Z2804,Z3833⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3973,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,(R u48 Z2022 48),Z3211⟩,⟨⟨(R u1 Z385 1),(R Z4109 u100 100),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u90 Z1312 90),(R Z2381 u112 112),Z3437⟩,⟨Z622,(R u90 Z1525 90),Z2710,Z3708⟩,⟨(R u113 (R u65 Z834 65) 113),(R (R Z1795 u100 100) u115 115),(R u51 Z2824 51),Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3997,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1089 70),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3292⟩,⟨⟨Z454,Z4139,Z454,Z454⟩,(R u32 Z1393 32),(R u107 Z2427 107),Z3509⟩,⟨(R u70 Z668 70),Z1576,Z2756,Z3762⟩,⟨Z898,Z1883,Z2869,Z3901⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4020 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3331⟩,⟨Z538,Z1430,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3602⟩,⟨(R u7 Z706 7),Z1640,Z2778,Z3805⟩,⟨(R Z975 u52 52),(R u70 Z1940 70),Z2908,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3955 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R u71 Z1993 71),Z3158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4079,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1181 32),(R Z2326 u125 125),Z3413⟩,⟨Z590,(R u32 Z1484 32),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3656⟩,⟨Z792,Z1724,Z2809,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3977,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1056 u69 69),Z2034,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4114,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u48 Z2386 48),Z3445⟩,⟨(R Z630 u69 69),(R u32 Z1536 32),(R (R Z2726 u49 49) u61 61),Z3715⟩,⟨Z858,Z1812,Z2836,Z3879⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4005,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1097 70),Z2154,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u90 Z466 90),Z4151,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u91 (R u90 Z1403 90) 91),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3517⟩,⟨(R u70 Z676 70),(R u32 Z1588 32),Z2760,Z3776⟩,⟨(R Z919 u27 27),Z1895,(R (R Z2884 u52 52) u64 64),Z3905⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4027,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R u107 Z2259 107),Z3339⟩,⟨(R Z550 u44 44),(R Z1450 u61 61),(R (R Z2567 u52 52) u58 58),Z3614⟩,⟨(R u71 Z723 71),(R u1 Z1655 1),Z2783,Z3817⟩,⟨Z979,(R u70 Z1949 70),(R u57 Z2928 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u71 Z2000 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4086,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,Z2361,Z3424⟩,⟨(R Z602 u5 5),(R u32 Z1496 32),Z2688,Z3663⟩,⟨(R u1 Z804 1),(R Z1742 u100 100),Z2814,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3981,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1067 6),(R u57 Z2070 57),Z3246⟩,⟨⟨Z428,Z4120,Z428,Z428⟩,(R u91 Z1365 91),Z2398,Z3486⟩,⟨(R u6 Z638 6),(R u32 Z1544 32),(R u113 Z2738 113),Z3739⟩,⟨Z875,(R (R Z1825 u44 44) u52 52),Z2847,Z3883⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4009,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1105,(R (R Z2164 u105 105) u122 122),Z3318⟩,⟨⟨(R u91 Z503 91),Z4160,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1410 91),(R u121 (R u113 Z2519 113) 121),Z3545⟩,⟨(R u7 Z688 7),(R u32 Z1595 32),Z2765,Z3784⟩,⟨(R u91 Z935 91),(R u6 Z1909 6),Z2894,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4031,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),Z2287,Z3373⟩,⟨Z556,(R Z1454 u61 61),(R u113 Z2573 113),Z3618⟩,⟨(R u71 Z730 71),(R u65 Z1679 65),Z2790,Z3825⟩,⟨Z986,Z1958,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3937⟩⟩⟩,⟨⟨⟨⟨Z35,Z3969,Z35,Z35⟩,Z1035,Z2005,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z370 1),(R Z4102 u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1234 57),Z2372,Z3432⟩,⟨Z613,(R u90 Z1513 90),(R (R Z2697 u100 100) u115 115),Z3689⟩,⟨(R u65 Z821 65),(R u51 Z1749 51),(R u51 Z2819 51),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3991 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1074 6),(R u57 Z2083 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z448,Z4135,Z448,Z448⟩,(R (R u91 Z1373 91) u123 123),(R u107 Z2421 107),Z3500⟩,⟨(R u6 Z650 6),(R u91 Z1571 91),(R Z2750 u125 125),Z3758⟩,⟨Z884,Z1869,(R Z2857 u115 115),Z3896⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4013,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1118 7),(R u107 Z2203 107),Z3322⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z4164,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u90 Z1417 90),(R u121 (R u113 Z2532 113) 121),Z3587⟩,⟨(R u7 Z700 7),(R (R u32 Z1610 32) u64 64),Z2770,Z3791⟩,⟨Z956,(R u6 Z1921 6),Z2903,Z3921⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4039,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),(R (R Z2300 u46 46) u61 61),Z3380⟩,⟨Z568,Z1468,Z2580,Z3633⟩,⟨(R u48 Z746 48),Z1695,Z2794,Z3829⟩,⟨Z992,(R u7 Z1968 7),Z3095,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u7 Z1978 7),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4046,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1172 32),Z2311,Z3388⟩,⟨Z579,(R (R Z1480 u89 89) u125 125),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3652⟩,⟨(R u48 (R u32 Z758 32) 48),Z1707,Z2806,Z3835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3974,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z2023,Z3231⟩,⟨⟨(R u65 Z396 65),(R Z4110 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2382,Z3439⟩,⟨Z625,(R u90 Z1526 90),(R (R Z2721 u49 49) u61 61),Z3710⟩,⟨(R u113 (R u65 Z837 65) 113),Z1800,Z2830,Z3876⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3998,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R (R Z2141 u44 44) u58 58),Z3295⟩,⟨⟨(R u90 Z457 90),Z4148,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u32 Z1394 32),(R Z2432 u112 112),Z3510⟩,⟨(R u70 Z670 70),(R u91 Z1578 91),Z2757,Z3763⟩,⟨(R u51 Z902 51),Z1886,Z2875,Z3902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4021,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3333⟩,⟨Z539,Z1440,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3610⟩,⟨(R u71 Z717 71),(R u1 Z1644 1),Z2779,Z3806⟩,⟨(R Z976 u52 52),(R u70 Z1941 70),Z2909,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3956 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1008,(R u71 Z1994 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4081,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1186,(R (R Z2327 u105 105) u125 125),Z3415⟩,⟨Z596,(R u32 Z1485 32),(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3658⟩,⟨(R u1 Z795 1),Z1727,(R u51 Z2811 51),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3978,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,Z2040,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z421,Z4116,Z421,Z421⟩,(R (R u90 Z1321 90) u122 122),(R u48 Z2390 48),Z3446⟩,⟨(R Z631 u69 69),(R u32 Z1537 32),(R u113 Z2732 113),Z3733⟩,⟨(R Z866 u26 26),(R (R Z1820 u44 44) u52 52),Z2840,Z3880⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4006,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),Z2156,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R u91 (R u90 Z1404 90) 91),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3519⟩,⟨(R u70 Z677 70),(R u32 Z1589 32),Z2761,Z3778⟩,⟨Z925,(R Z1900 u69 69),(R (R Z2885 u52 52) u64 64),Z3906⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4028,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z2265,Z3341⟩,⟨(R Z551 u44 44),(R Z1451 u61 61),(R u113 Z2568 113),Z3615⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),Z2784,Z3818⟩,⟨Z981,(R u70 Z1950 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),(R u71 Z2002 71),Z3198⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4087,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),Z2362,Z3425⟩,⟨Z607,(R u32 Z1497 32),Z2691,Z3665⟩,⟨(R u1 Z806 1),(R Z1743 u100 100),Z2815,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),(R u57 Z2072 57),Z3247⟩,⟨⟨Z434,Z4121,Z434,Z434⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2408 u43 43),Z3488⟩,⟨(R u6 Z641 6),Z1549,(R u113 Z2739 113),Z3754⟩,⟨(R u90 Z876 90),Z1852,(R Z2853 u115 115),Z3884⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4010,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1110,(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨⟨(R u91 Z506 91),Z4161,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1411 91),(R u121 (R u113 Z2522 113) 121),Z3546⟩,⟨(R u7 Z694 7),(R u32 Z1599 32),Z2766,Z3786⟩,⟨(R Z947 u115 115),(R u6 Z1912 6),Z2896,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4034,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),Z2294,Z3375⟩,⟨Z557,Z1456,(R u113 Z2574 113),Z3619⟩,⟨(R u71 Z732 71),(R u113 (R u65 Z1682 65) 113),Z2791,Z3826⟩,⟨Z987,(R u7 Z1962 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3970,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1037,Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z4104 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1235 57),Z2374,Z3433⟩,⟨Z616,(R u90 Z1514 90),(R (R Z2698 u100 100) u115 115),Z3690⟩,⟨(R u65 Z824 65),(R u51 Z1752 51),Z2820,Z3868⟩⟩,⟨⟨⟨Z161,(R Z3992 u100 100),Z161,Z161⟩,(R u6 Z1076 6),Z2117,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u90 Z450 90),Z4136,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2422,Z3501⟩,⟨(R Z656 u46 46),(R u91 Z1572 91),Z2753,Z3759⟩,⟨(R u90 Z886 90),(R Z1874 u5 5),(R Z2858 u115 115),Z3897⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4014,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1120 7),(R u107 Z2205 107),Z3325⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4165,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1421,(R (R u113 Z2537 113) u115 115),Z3589⟩,⟨(R u7 Z701 7),(R (R u32 Z1611 32) u64 64),Z2771,Z3792⟩,⟨Z957,(R u6 Z1924 6),Z2905,Z3922⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4041,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),(R (R Z2301 u46 46) u61 61),Z3382⟩,⟨Z574,(R (R Z1476 u89 89) u125 125),Z2583,Z3639⟩,⟨(R u48 (R u32 Z749 32) 48),Z1696,Z2796,Z3830⟩,⟨Z993,(R u7 Z1971 7),Z3096,Z3942⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464130 ok2464130)
