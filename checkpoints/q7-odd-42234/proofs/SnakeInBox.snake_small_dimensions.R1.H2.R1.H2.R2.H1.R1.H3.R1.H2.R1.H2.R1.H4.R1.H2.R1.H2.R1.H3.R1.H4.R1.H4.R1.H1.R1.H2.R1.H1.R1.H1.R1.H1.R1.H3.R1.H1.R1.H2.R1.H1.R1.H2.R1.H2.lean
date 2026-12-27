import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2115163 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301910628) (lf 286725) (lf 286725)) (lf 837765199746654370) (lf 118761551593620) (lf 61030076833871)) (node (node (lf 1695903) (lf 12483493912) (lf 1695903) (lf 1695903)) (lf 136351858458792) (lf 53332555767837) (lf 1153058409375531192)) (node (node (lf 119309428007061) (lf 136353804124246) (lf 119309428007061) (lf 119309428007061)) (lf 1630279) (lf 7181475939) (lf 3195163)) (node (lf 1351717) (lf 7315529805) (lf 57731273498665) (lf 3440993))) (node (node (node (lf 172037) (lf 1523719) (lf 172037) (lf 172037)) (lf 12684992677) (lf 1108007568621101206) (lf 140203773452463)) (node (node (lf 10109185061857406386195) (lf 125355600674856) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 103916399665309) (lf 53332690034775) (lf 2105599)) (node (node (lf 120409073868947) (lf 128658296356966) (lf 120409073868947) (lf 120409073868947)) (lf 7896134315035445444742) (lf 15772442787) (lf 3309873)) (node (lf 125905692598437) (lf 6376005711) (lf 136904835915945) (lf 3244399))) (node (node (node (lf 1122313) (lf 16643981319) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 136903762026697) (lf 1153051262549885104)) (node (node (lf 83418980732527781374738436) (lf 13423296584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 13356277955) (lf 140202699579599) (lf 3449251)) (node (lf 12684894365) (lf 128107668906183) (lf 128108474179749) (lf 3391811)) (node (lf 127005338443943) (lf 8781650092566125297862) (lf 13355938164155175485482) (lf 3473785))) (node (node (node (lf 1286277) (lf 14630469649) (lf 1286277) (lf 1286277)) (lf 99517816152213) (lf 104575551798932480008470554) (lf 25233924200)) (node (node (lf 5838675991) (lf 128656283091016) (lf 5838675991) (lf 5838675991)) (lf 97926681079912863791333380) (lf 1585320401323032608) (lf 3244303)) (node (lf 6509830169) (lf 120410416455883) (lf 128108608643271) (lf 3490133)) (node (lf 128105521160329) (lf 5839151171) (lf 15906726117) (lf 11275378728)))) (node (node (node (node (lf 1204357) (lf 15704563818) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 52232641470535) (lf 16040943823)) (node (node (lf 139273) (lf 119856968712216) (lf 139273) (lf 139273)) (lf 103916399648923) (lf 121510733455565) (lf 17181802716)) (node (node (lf 7969822186296669536392) (lf 128657491050586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 56630151028807) (lf 6913024067) (lf 3490077)) (node (lf 55528894275619) (lf 13758980293) (lf 66527500738633) (lf 3391845))) (node (node (node (lf 1220741) (lf 14227767303) (lf 1220741) (lf 1220741)) (lf 11879702699) (lf 119311441764553) (lf 16040960209)) (node (node (lf 10403111059) (lf 17047027752) (lf 10403111059) (lf 10403111059)) (lf 12685058221) (lf 1576312102422495310) (lf 2105593)) (node (node (lf 981886983818403986) (lf 17047568490) (lf 981886983818403986) (lf 981886983818403986)) (lf 44535120453701) (lf 57731139018789) (lf 3506485)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 15638241449) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 10200743953) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12148170899) (lf 123709622395033) (lf 2023603)) (node (node (lf 117108525670547) (lf 15033909344) (lf 117108525670547) (lf 117108525670547)) (lf 15235342531) (lf 9371954918371161194654) (lf 3383707)) (node (lf 14832607389) (lf 119310502109321) (lf 1044961022799544484) (lf 3162439)) (node (lf 1035923583015338118) (lf 12396576851988690042896) (lf 130307900334283) (lf 3219847))) (node (node (node (lf 1679517) (lf 15301640209) (lf 1679517) (lf 1679517)) (lf 846777897163571364) (lf 122610245001371) (lf 141303956299961)) (node (node (lf 118207768879251) (lf 119860995244116) (lf 118207768879251) (lf 118207768879251)) (lf 117111747289283) (lf 141302345490649) (lf 3522835)) (node (lf 1335331) (lf 129207314784459) (lf 135805726941351) (lf 3424599)) (node (lf 8560118009301034123400) (lf 1744981) (lf 15906726117) (lf 1523845)))) (node (node (node (node (lf 1335431) (lf 2080901) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 1540278906820018198) (lf 16040911023)) (node (node (lf 1187977) (lf 128653061865496) (lf 1187977) (lf 1187977)) (lf 103366643761306) (lf 14832853149) (lf 140753327849660)) (node (node (lf 155033018785810) (lf 126458870415456) (lf 155033018785810) (lf 155033018785810)) (lf 98530627489893313900199942) (lf 15504023779) (lf 3227943)) (node (lf 55528894341157) (lf 14832771277) (lf 15638257893) (lf 3408231))) (node (node (node (lf 73735) (lf 14630838362) (lf 73735) (lf 73735)) (lf 16040452267) (lf 136904298930391) (lf 17248919785)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 499745) (lf 140202833862871) (lf 3162371)) (node (lf 4093878293) (lf 12101532530700077023300) (lf 13134550210374361710628) (lf 3473719)) (node (lf 1368103) (lf 14966989007) (lf 16712016073) (lf 3473779))) (node (node (node (lf 237585) (lf 1523729) (lf 237585) (lf 237585)) (lf 1482805) (lf 8265118743802991411352) (lf 16712130791)) (node (node (lf 117110136316053) (lf 16644522104) (lf 117110136316053) (lf 117110136316053)) (lf 46734143692867) (lf 1843297) (lf 3178765)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 56631493189671) (lf 3490121)) (node (lf 26940786647049) (lf 15101206733) (lf 1071986469458690218) (lf 1089543))) (node (node (node (lf 148439304372230) (lf 15704342545) (lf 148439304372230) (lf 148439304372230)) (lf 846777897163456660) (lf 122060489179290) (lf 141303956185305)) (node (node (lf 963857191810515078) (lf 128657088397396) (lf 963857191810515078) (lf 963857191810515078)) (lf 125907840344261) (lf 141302345441441) (lf 3277077)) (node (lf 11208532131) (lf 981897982156300482) (lf 9076870068535266394278) (lf 3391835)) (node (lf 102816082665643) (lf 1531274456545771540) (lf 1941733) (lf 14228168788)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 135804653068439) (lf 131407411994799)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 4094074925) (lf 14832804045) (lf 140754603131102)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 127008023060679) (lf 15772475619) (lf 3522857)) (node (lf 99517413499043) (lf 15906611405) (lf 16712016103) (lf 3391851))) (node (node (node (lf 1122439) (lf 15435874311) (lf 1122439) (lf 1122439)) (lf 3288703017) (lf 136903762043033) (lf 1153052362330144944)) (node (node (lf 46731190542357) (lf 126455917625396) (lf 46731190542357) (lf 46731190542357)) (lf 4765294659) (lf 140202699612375) (lf 3227907)) (node (lf 10537361557) (lf 12101532530700077006856) (lf 128108474425541) (lf 3350935)) (node (lf 6912532515) (lf 16040714443) (lf 9150634525732254580904) (lf 3375481))) (node (node (node (lf 9887797121271134814212) (lf 14227767313) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1387141674136010772) (lf 1794139) (lf 16577781975)) (node (node (lf 7822230220957683957892) (lf 119860189937736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 46734412161093) (lf 1585320401457348688) (lf 3293453)) (node (lf 1318945) (lf 58829979623499) (lf 108202919607636519910162470) (lf 3244369)) (node (lf 97318121824421) (lf 6107603027) (lf 1941613) (lf 1187973))) (node (node (node (lf 1302663) (lf 2080785) (lf 1302663) (lf 1302663)) (lf 136901614280873) (lf 53332555816989) (lf 1153058410315186360)) (node (node (lf 1261025489527685128) (lf 123159664394326) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8412634141899923931268) (lf 9445746397715736690848) (lf 3473689)) (node (lf 11476983971) (lf 5436448843) (lf 9076870067985174806694) (lf 3277151)) (node (lf 102816082649251) (lf 121510599237781) (lf 1941677) (lf 14630821978))))) (node (node (node (node (node (lf 286739) (lf 15435874309) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 120960574849172) (lf 201218077835342)) (node (node (lf 1695919) (lf 109961363914776) (lf 1695919) (lf 1695919)) (lf 136351858458776) (lf 12839352759550854397980) (lf 17248919773)) (node (node (lf 6789122479188201341064) (lf 17047404630) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 47833655337027) (lf 6778806339) (lf 3244315)) (node (lf 29139809902627) (lf 6241755205) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 303109) (lf 1523847) (lf 303109) (lf 303109)) (lf 15906218149) (lf 1108004270018969750) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 12685107381) (lf 53332690034767) (lf 17249067233)) (node (node (lf 837756402579759250) (lf 136354877866086) (lf 837756402579759250) (lf 837756402579759250)) (lf 8486430125394151096454) (lf 8634112179769926238370) (lf 3375413)) (node (lf 125906229469349) (lf 7449747535) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 16644104312) (lf 40134926082057) (lf 40134926082057)) (lf 797232803100295312) (lf 119311307448473) (lf 811091)) (node (node (lf 83418980840616371454885892) (lf 14228602964) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 13624713411) (lf 140202699579551) (lf 3482023)) (node (lf 14832378013) (lf 119311039013061) (lf 130307497435301) (lf 3178821)) (node (lf 783718705347707014) (lf 1712209) (lf 131407546245347) (lf 3506553))) (node (node (node (lf 1417349) (lf 14630920282) (lf 1417349) (lf 1417349)) (lf 103916265447589) (lf 12765570287955625000986) (lf 3080313)) (node (node (lf 5838659603) (lf 136352864600136) (lf 5838659603) (lf 5838659603)) (lf 97926681115943859833552900) (lf 123710025212121) (lf 3260687)) (node (lf 123705863954585) (lf 129206509478091) (lf 135805324288167) (lf 3539285)) (node (lf 6789194545579406164104) (lf 5839151123) (lf 1941739) (lf 12080021509)))) (node (node (node (node (lf 1335429) (lf 16643981317) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 52232641372183) (lf 16040943791)) (node (node (lf 270353) (lf 123155503644696) (lf 270353) (lf 270353)) (lf 103916399583387) (lf 14832853205) (lf 17181802684)) (node (node (lf 7969822190145161576584) (lf 136354072559706) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 56630687899719) (lf 6913024035) (lf 3359011)) (node (lf 29140078370853) (lf 14832738507) (lf 66527500738601) (lf 3457381))) (node (node (node (lf 1351813) (lf 14228185172) (lf 1351813) (lf 1351813)) (lf 11879702695) (lf 136903762043093) (lf 16040960177)) (node (node (lf 12013723795) (lf 12483723316) (lf 12013723795) (lf 12013723795)) (lf 12685058205) (lf 123710025195735) (lf 17249018081)) (node (node (lf 1946378261) (lf 17047683192) (lf 1946378261) (lf 1946378261)) (lf 40136939708425) (lf 59930162274341) (lf 3522869)) (node (lf 8412526037914533249156) (lf 7449862223) (lf 136904835899593) (lf 3359091))) (node (node (node (lf 110512261243017) (lf 10201735192) (lf 110512261243017) (lf 110512261243017)) (lf 12550824099) (lf 136904298930329) (lf 1859763)) (node (node (lf 117110136283283) (lf 15302344804) (lf 117110136283283) (lf 117110136283283)) (lf 15235375299) (lf 9371954918371161129118) (lf 3178761)) (node (lf 10805829787) (lf 8560262142083443769540) (lf 1062975421309026468) (lf 3211591)) (node (lf 1384489) (lf 14027448521) (lf 131407411765419) (lf 3416479))) (node (node (node (lf 1679533) (lf 15302008932) (lf 1679533) (lf 1679533)) (lf 846777897163571348) (lf 122060556427466) (lf 136905775456473)) (node (node (lf 118208171548823) (lf 123159530176596) (lf 118208171548823) (lf 118208171548823)) (lf 125907840311491) (lf 123710025113761) (lf 3178773)) (node (lf 2617548835) (lf 120410416439491) (lf 131407143297191) (lf 3473751)) (node (lf 8560118009301034107016) (lf 46734814781461) (lf 130307900350669) (lf 13422362629)))) (node (node (node (node (lf 1597575) (lf 1187847) (lf 1597575) (lf 1597575)) (lf 11879686315) (lf 1540282755446259734) (lf 17114718415)) (node (node (lf 1319057) (lf 136349643374616) (lf 1319057) (lf 1319057)) (lf 846779546229620890) (lf 15101305045) (lf 141304358953183)) (node (node (lf 155037179543579) (lf 128657893703776) (lf 155037179543579) (lf 155037179543579)) (lf 98531217785703672605851654) (lf 15772459235) (lf 3375401)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 136904835916005) (lf 3457383))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 16040452263) (lf 123709622509721) (lf 17248886993)) (node (node (lf 46730922074131) (lf 119858847760436) (lf 46730922074131) (lf 46730922074131)) (lf 401441) (lf 140202833862863) (lf 3187075)) (node (lf 6241361941) (lf 12101424440460528091144) (lf 13134568224772871192612) (lf 3506487)) (node (lf 2751782947) (lf 16040730831) (lf 16712016041) (lf 3506547))) (node (node (node (lf 368657) (lf 1523857) (lf 368657) (lf 368657)) (lf 169328817643556) (lf 9150593986187843240088) (lf 16712130775)) (node (node (lf 117110136348821) (lf 2080954) (lf 117110136348821) (lf 117110136348821)) (lf 55530236715075) (lf 53332690051153) (lf 3195149)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 61029808136231) (lf 3195211)) (node (lf 10920940892388331929636) (lf 15101206729) (lf 1071986469458493610) (lf 1106053))) (node (node (node (lf 1302673) (lf 15704662122) (lf 1302673) (lf 1302673)) (lf 319511) (lf 1810525) (lf 141303956054201)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 125908377215173) (lf 9445746397716005191888) (lf 3227927)) (node (lf 11476967587) (lf 1053955576194228418) (lf 8781695141208057757862) (lf 3490139)) (node (lf 102815948431523) (lf 1531270608053633044) (lf 15906676941) (lf 14362001413)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 135804116066455) (lf 140203773485263)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 4094074909) (lf 14832803997) (lf 140754603065566)) (node (node (lf 102815008776339) (lf 128658162139236) (lf 102815008776339) (lf 102815008776339)) (lf 127007486173379) (lf 15504007363) (lf 3162411)) (node (lf 125905692565667) (lf 1695823) (lf 15638257865) (lf 3457387))) (node (node (node (lf 1237127) (lf 15436144742) (lf 1237127) (lf 1237127)) (lf 1369121227708629008) (lf 123709622493385) (lf 1071986469257216176)) (node (node (lf 46732801155093) (lf 128654940913716) (lf 46732801155093) (lf 46732801155093)) (lf 5570601027) (lf 122610245099679) (lf 3260675)) (node (lf 12684861595) (lf 114912455614661) (lf 128108474425509) (lf 3440961)) (node (lf 10847144904496058220550) (lf 14966972615) (lf 1925227) (lf 3408249))) (node (node (node (lf 1286289) (lf 14228267092) (lf 1286289) (lf 1286289)) (lf 103916265447603) (lf 52233044189267) (lf 1144050661371723990)) (node (node (lf 7822230220957885309060) (lf 123158724870216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 55531042054213) (lf 12986944728738600452128) (lf 3326221)) (node (lf 2214830105) (lf 58829979639883) (lf 13208337187768711561254) (lf 3375445)) (node (lf 101716168335525) (lf 5704933443) (lf 59930565189709) (lf 10200743941))) (node (node (node (lf 1433735) (lf 2080913) (lf 1433735) (lf 1433735)) (lf 136901614280857) (lf 51133398294605) (lf 1153058410315055288)) (node (node (lf 1261025489527668744) (lf 125358687682646) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8412670170696942895236) (lf 9445746396616225063072) (lf 3490073)) (node (lf 12013854883) (lf 5167996997) (lf 1908841) (lf 3318163)) (node (lf 129204361715875) (lf 121510330671253) (lf 15906676941) (lf 15033171973))))) (node (node (node (node (node (lf 548899) (lf 15436128358) (lf 548899) (lf 548899)) (lf 1053944579064422562) (lf 990910679573102740) (lf 16040943847)) (node (node (lf 927837191354318982) (lf 116558433779736) (lf 927837191354318982) (lf 927837191354318982)) (lf 136351858360472) (lf 15101305051) (lf 17248788669)) (node (node (lf 7969714099905612644488) (lf 125358956118106) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 56629748359235) (lf 6778806307) (lf 3277083)) (node (lf 55528088969251) (lf 7315628109) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 565253) (lf 13422362631) (lf 565253) (lf 565253)) (lf 15906349229) (lf 1108007568553853078) (lf 16040960233)) (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (lf 12685107373) (lf 53332690001999) (lf 17249067257)) (node (node (lf 981871590655615122) (lf 17047535718) (lf 981871590655615122) (lf 981871590655615122)) (lf 8486466157489704943750) (lf 1876069) (lf 3391797)) (node (lf 125906229502117) (lf 5302214727) (lf 16712016101) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 2080775) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12550840499) (lf 136903762026649) (lf 24831082578)) (node (node (lf 99516071190675) (lf 14362820694) (lf 99516071190675) (lf 99516071190675)) (lf 15235326147) (lf 9371954918371161194702) (lf 3514795)) (node (lf 12684861589) (lf 128107132035269) (lf 1062977070778040516) (lf 3195205)) (node (lf 1035920284480454790) (lf 53331750412361) (lf 131407546245323) (lf 3539321))) (node (node (node (lf 1679493) (lf 15033171985) (lf 1679493) (lf 1679493)) (lf 103916265447573) (lf 122610379350219) (lf 25233924200)) (node (node (lf 10256777027746147745798) (lf 17047289928) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 117111478853827) (lf 141302345490653) (lf 3293455)) (node (lf 725166411895472272) (lf 120410282221763) (lf 131407143526599) (lf 3359063)) (node (lf 8560081976655523119240) (lf 6107586627) (lf 15906726093) (lf 12080685108)))) (node (node (node (node (lf 1597573) (lf 16644087928) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 1540282755446358086) (lf 17114718439)) (node (node (lf 401425) (lf 125354526933016) (lf 401425) (lf 401425)) (lf 103366643826858) (lf 121510733455517) (lf 17181671612)) (node (node (lf 7969822190145161560200) (lf 17047437402) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 56630687883331) (lf 7181459523) (lf 3391779)) (node (lf 55528357437477) (lf 15906480331) (lf 57731139051561) (lf 3539301))) (node (node (node (lf 1613957) (lf 14362001415) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 119311441764505) (lf 17248936169)) (node (node (lf 801725406134829203) (lf 109963242962996) (lf 801725406134829203) (lf 801725406134829203)) (lf 851282596235411612) (lf 140202833862875) (lf 2105569)) (node (lf 4093878299) (lf 44535120453641) (lf 13134568226422340206660) (lf 3359031)) (node (lf 8412526040113556504708) (lf 14027448523) (lf 136904835899561) (lf 3391859))) (node (node (node (lf 7379382255801213173892) (lf 11275477032) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12550824083) (lf 136903761928345) (lf 16510632114)) (node (node (lf 99516339658901) (lf 15436562534) (lf 99516339658901) (lf 99516339658901)) (lf 1017924579749298371) (lf 9371954918370892693662) (lf 3211529)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 1062977070777794724) (lf 3227975)) (node (lf 22542605918217) (lf 15101206735) (lf 129207851638955) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 15435874321) (lf 918828892453732484) (lf 918828892453732484)) (lf 828761849185206420) (lf 122060556427418) (lf 136905775456441)) (node (node (lf 711652314142883974) (lf 125358553464916) (lf 711652314142883974) (lf 711652314142883974)) (lf 125908377182403) (lf 123709890961617) (lf 3195157)) (node (lf 2885984291) (lf 129207314800843) (lf 135805189808295) (lf 3490135)) (node (lf 1400875) (lf 51132995510293) (lf 15906726093) (lf 13422862408)))) (node (node (node (node (lf 1335443) (lf 1105937) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 135804653084887) (lf 17114718383)) (node (node (lf 1450129) (lf 17046896664) (lf 1450129) (lf 1450129)) (lf 102816283967642) (lf 15101305037) (lf 1153061708850118878)) (node (node (lf 87421711769747) (lf 136354475212896) (lf 87421711769747) (lf 87421711769747)) (lf 118210990497987) (lf 15369789635) (lf 3408169)) (node (lf 99517145063587) (lf 14832738501) (lf 128108608659657) (lf 3506535))) (node (node (node (lf 319495) (lf 15301640199) (lf 319495) (lf 319495)) (lf 1071953480082866342) (lf 136903762043081) (lf 17248886961)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 175925887369248) (lf 140202833862815) (lf 3195139)) (node (lf 6241624093) (lf 12101532526851584983048) (lf 13134568226422339960868) (lf 3522871)) (node (lf 56627600613411) (lf 13893198023) (lf 15638012073) (lf 3539315))) (node (node (node (lf 630801) (lf 13422362641) (lf 630801) (lf 630801)) (lf 169328817643540) (lf 9150593986187843141784) (lf 17114783975)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 46734412128323) (lf 53332690051105) (lf 3244301)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 13208364209916567371846) (lf 3178833)) (node (lf 10920940888539839889416) (lf 8265082710607389065360) (lf 1062978719843958954) (lf 1187845))) (node (node (node (lf 1433745) (lf 16643981329) (lf 1433745) (lf 1433745)) (lf 20804059158) (lf 53332555817045) (lf 136904835801273)) (node (node (lf 1261025489527685140) (lf 17047388244) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 125908377247941) (lf 9445746397716005191840) (lf 3375385)) (node (lf 12013838499) (lf 1053962173398221003) (lf 9076843046387410583718) (lf 3277149)) (node (lf 129204227498147) (lf 1531274456545656852) (lf 15906676909) (lf 14362386518)))) (node (node (node (node (lf 1089541) (lf 11275395112) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 1108007568621101254) (lf 140203773485231)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 1423171020843745308) (lf 8265136760400524181660) (lf 140204243271902)) (node (node (lf 120407194820755) (lf 136354743648356) (lf 120407194820755) (lf 120407194820755)) (lf 127008023044291) (lf 15504007331) (lf 3178801)) (node (lf 125906229436579) (lf 5436465227) (lf 15638257833) (lf 3195245))) (node (node (node (lf 1368199) (lf 15704342535) (lf 1368199) (lf 1368199)) (lf 11879702701) (lf 136904298930389) (lf 1153052362329948336)) (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 6644342851) (lf 140202699612367) (lf 3350935)) (node (lf 14832345243) (lf 119310502125765) (lf 130307497681093) (lf 3522881)) (node (lf 96218610196643) (lf 16040714439) (lf 13355938164705535475786) (lf 3424633))) (node (node (node (lf 1417361) (lf 14362001425) (lf 1417361) (lf 1417361)) (lf 103915996995749) (lf 52232909905947) (lf 2039929)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 55531042086981) (lf 1585320401457348640) (lf 3162383)) (node (lf 53328528777241) (lf 58829979607107) (lf 13208364209916567142438) (lf 3391829)) (node (lf 101716705222823) (lf 5704933395) (lf 59930565189677) (lf 10201636888))) (node (node (node (lf 1695879) (lf 92369177608216) (lf 1695879) (lf 1695879)) (lf 136901614182553) (lf 51133398294557) (lf 1121531562716496056)) (node (node (lf 101715094462613) (lf 126458199326806) (lf 101715094462613) (lf 101715094462613)) (lf 8412670172895966150788) (lf 1859683) (lf 3522841)) (node (lf 12013887651) (lf 5436448837) (lf 66527500755045) (lf 3375457)) (node (lf 129205167055019) (lf 120960776315076) (lf 15906676909) (lf 15033475168))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15704342533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 1761367) (lf 17114718443)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (lf 103916399648939) (lf 123709890977949) (lf 15906611389)) (node (node (lf 7969822190145161576596) (lf 126458467762266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 47834058006599) (lf 7181492323) (lf 3440925)) (node (lf 29140078338083) (lf 14027432139) (lf 57731273269289) (lf 3375461))) (node (node (node (lf 1122437) (lf 13422878792) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 123709622509781) (lf 17248936173)) (node (node (lf 12013707411) (lf 136350717116456) (lf 12013707411) (lf 12013707411)) (lf 12685107357) (lf 52232909938767) (lf 141304358969569)) (node (node (lf 981886983952629915) (lf 136355146301546) (lf 981886983952629915) (lf 981886983952629915)) (lf 1646665) (lf 59930430971973) (lf 3473717)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 15638241481) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 2080903) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12148170915) (lf 136904298930377) (lf 2023651)) (node (node (lf 117108257235091) (lf 14631256154) (lf 117108257235091) (lf 117108257235091)) (lf 13624729795) (lf 8265145767599913156766) (lf 3547567)) (node (lf 14832345237) (lf 128107668906181) (lf 1062977070778040484) (lf 3260741)) (node (lf 1035923583082487942) (lf 53331750395977) (lf 131407546245291) (lf 3187075))) (node (node (node (lf 1417373) (lf 15033573472) (lf 1417373) (lf 1417373)) (lf 103915996881045) (lf 122610379350171) (lf 25233924200)) (node (node (lf 87421443301523) (lf 117661971955796) (lf 87421443301523) (lf 87421443301523)) (lf 125907571876035) (lf 123710025179345) (lf 3326223)) (node (lf 1008894837821505680) (lf 129206375243971) (lf 131407143526567) (lf 3408215)) (node (lf 8560118005452542083208) (lf 6107586579) (lf 15906726061) (lf 1523717)))) (node (node (node (node (lf 1204359) (lf 2080773) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1540282755446358038) (lf 16040911055)) (node (node (lf 663569) (lf 126454038577176) (lf 663569) (lf 663569)) (lf 103366643826842) (lf 14832853197) (lf 15839494332)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 56630687948871) (lf 7181459491) (lf 3178789)) (node (lf 55528894308389) (lf 14027432133) (lf 66527500509225) (lf 3359079))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 123709622509769) (lf 16040927409)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 499761) (lf 123710025195679) (lf 17249018081)) (node (lf 2214830101) (lf 44535120437257) (lf 13134568226422340206628) (lf 3408183)) (node (lf 8412526040113757855876) (lf 14027448519) (lf 128108474212521) (lf 3424627))) (node (node (node (lf 7379454313395251101828) (lf 12080783412) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 837768498751226002) (lf 9150593986187843240136) (lf 17114800375)) (node (node (lf 117108525703317) (lf 15704997994) (lf 117108525703317) (lf 117108525703317)) (lf 1613893) (lf 9371950412022486253726) (lf 3227913)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 1892455) (lf 3457353)) (node (lf 26940786663433) (lf 14027432137) (lf 1071986469458690250) (lf 1105925))) (node (node (node (lf 647185) (lf 15436226662) (lf 647185) (lf 647185)) (lf 846776247694688404) (lf 120960977551514) (lf 136905775325369)) (node (node (lf 963857191877664902) (lf 126458065109076) (lf 963857191877664902) (lf 963857191877664902)) (lf 117111747322053) (lf 123709890961569) (lf 3227925)) (node (lf 10699552938607316860963) (lf 129207314768067) (lf 9076870068535266394310) (lf 3539287)) (node (lf 163830185680930) (lf 1531274456545771588) (lf 15906726061) (lf 14227767301)))) (node (node (node (node (lf 1597587) (lf 1187975) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 135804250415303) (lf 140203773485287)) (node (node (lf 1712273) (lf 12483625000) (lf 1712273) (lf 1712273)) (lf 1548349) (lf 15101304989) (lf 140754603131118)) (node (node (lf 120407194837147) (lf 17047486560) (lf 120407194837147) (lf 120407194837147)) (lf 127007083520195) (lf 15369789603) (lf 3457321)) (node (lf 125905424130211) (lf 15906480325) (lf 128108608659625) (lf 3539303))) (node (node (node (lf 581639) (lf 15301927012) (lf 581639) (lf 581639)) (lf 1450033) (lf 119311441666201) (lf 1153052362330144976)) (node (node (lf 29139004497941) (lf 125356405981236) (lf 29139004497941) (lf 29139004497941)) (lf 1597507) (lf 122610245099727) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 12101532530700077023240) (lf 130307766132963) (lf 3277117)) (node (lf 6912548903) (lf 14966972619) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 368669) (lf 13422960712) (lf 368669) (lf 368669)) (lf 169328347742228) (lf 9150593986187708924056) (lf 17114783959)) (node (node (lf 7822122132367603810436) (lf 117661166649416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 55531042021443) (lf 53332689952801) (lf 3260685)) (node (lf 999887088878043286) (lf 1663051) (lf 13208364209916567371814) (lf 3211601)) (node (lf 10920940892388331929608) (lf 5839167571) (lf 1071985919098699946) (lf 1089553))) (node (node (node (lf 1695889) (lf 16644186232) (lf 1695889) (lf 1695889)) (lf 101716973658265) (lf 53332555817037) (lf 1153058410315186392)) (node (node (lf 1261021641035644936) (lf 119861129461846) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 7822338331541218279556) (lf 9445746397716005126304) (lf 3408153)) (node (lf 15235063971) (lf 1679437) (lf 9076870068535266164902) (lf 3211615)) (node (lf 129205167038635) (lf 121510599237829) (lf 1941709) (lf 14630469637)))) (node (node (node (node (lf 73733) (lf 12080701492) (lf 73733) (lf 73733)) (lf 15906250925) (lf 999917878962077846) (lf 140203773452495)) (node (node (lf 5570207763) (lf 119858042454056) (lf 5570207763) (lf 5570207763)) (lf 103916399665325) (lf 1826911) (lf 17249067257)) (node (node (lf 120409073901723) (lf 17047519332) (lf 120409073901723) (lf 120409073901723)) (lf 127008023109831) (lf 15772442819) (lf 3244337)) (node (lf 99517413531813) (lf 5436465223) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 1630343) (lf 15704580202) (lf 1630343) (lf 1630343)) (lf 11879702697) (lf 123709622493337) (lf 1153052362061512880)) (node (node (lf 83417800140907063963435012) (lf 17047126068) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97322144410151951708749891) (lf 140202699612319) (lf 3416479)) (node (lf 10805813397) (lf 128106595147973) (lf 130307766132933) (lf 3547567)) (node (lf 127004935774371) (lf 16040845519) (lf 13355929156955920744490) (lf 3449251))) (node (node (node (lf 1679505) (lf 14362484822) (lf 1679505) (lf 1679505)) (lf 103915996995733) (lf 12765570287955625001034) (lf 25233924200)) (node (node (lf 1677910035) (lf 126457259802696) (lf 1677910035) (lf 1677910035)) (lf 97926090784102505085681668) (lf 1585320401457250336) (lf 3211535)) (node (lf 6509830173) (lf 12175256455500821782594) (lf 13208364209366475784230) (lf 3473749)) (node (lf 101716705222821) (lf 6107619411) (lf 1639370194860736556) (lf 11274616837))) (node (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 101716906541208) (lf 53332555767885) (lf 9445854497302006923448)) (node (node (lf 119309428007063) (lf 128657222615126) (lf 119309428007063) (lf 119309428007063)) (lf 8412670172896167501956) (lf 6913040483) (lf 3162395)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 57731273498697) (lf 3408225)) (node (lf 129205167022243) (lf 120960776315028) (lf 1957999) (lf 15301640197))))))
set_option maxRecDepth 524288 in
private def p2115163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ec12a4a67869e215a532c2db0a5a27341f74a6385860e2417e4a618d1a1a2c24d85ee87270e4c1c78544945b25e41b8431f863e28b252fc39914bb125c0364a5b872a0bda52cc65900320c742b785750c22070a52bca5711b610c446b4a57886a111c47c4a55872a0bf2529c8e50b1a247a528c5f110d5293e2bd802b005a1fb42c3858d149b201440085110a91292e52488df0b1a228a524c57f0b0222624a6c4911299291e1e984fa948b10b42114a438b3615c2520c3d306a528fe3dd865e8e9f1ea43a74a2d8c1e15ba515c4a109b9284630685709413271c3dd4a018ec2198436287c2936f088403649a584f619ea3f9c27b0cf11f7e3648765081919fe40589a514221f8c37387db0046008433f87f314122804328880304ae1c9439387290d7e1b0c36287150f161d8451686810af626dc3ff85ab0b5a1fac51f87de94031b9c3ed8a110fc619fc3f98a09140219e2504c023004209f43ef82570e4a1ca435f86c50e2a1d845048a2d145619da516c445145928ee303897c8cff28443f186e70fb6008c01084390ca6290433f8a3b04ad290632986e70fb610e450887e30046008413e87df04ae1c9435f87150cee2826011801f0af628224d2c9a5101528ee51d8726947f008c00f81b70b0e07523b4c7bf0ed128f64ac840c94731f343b24a1194221b9c3ed827b134a28e4407864f140319ec22287ef14021d7c51dc6c30f16281a51cc6791457193c4074a0994120752508c7f30ca61b9c3ed827b0872284433e4a1f931e1e1a503c57b0b3216945038802942316cc3ef857b0046007c50885990b4a07544018a2b0ffd281e4db87fe8dcf03843734a038bf20aa434549ed861615524f5c5130c991fee245868e8df3068c2d485130bc2151a373c0dd0df2202c37387f30ff6195c40747fb8fe60094010801f0cc61eec3e087c30d7e1b0c362875d0e9e1bec07d815902c21fec40784b113da27ac3f7842f07ea1fac239842509ee0c041e183328dcf1be44058021003e198c3e186c50df603ec0b08a068d7b01c435e86e693d7195c4f68a1f0fdd1be607086f89327192c2e847f782c203ea38bc75d0f961dfa37cc7f30ca60094010801f0d521be4218842b0ff61fbc0b080fb0e2e203a37cc6a90fe6194c06e80250042007c37c87ef101e27ac3fd816101f61c5e37b86bf0eba0fd423a89e10fed1be63298021003e1c5c36186f901f605843fd89ed101d1c5e32986770af6108c1808025003e1c5c3a783350fd6264c5014a3785820c8a515ca2b136d28d62f9806c8e331b1c38c4a33939e262a4dbc025004626da518c2f30a8917be2fb85ee945f13fc2ad4a2d94021fba515ca1b0e2928a61de863e944f0c642b74a258f86198a4eec69713ba1a62511c6c10f01280e011801f0af616dc5014a218f961c9250fc99f0fee12ac21049938ca610d44c98676943b16cc33c4a1b8f961e2250cc7850df526163298984942f16c433b4a1385de0ff24c9c9931425285636087bc8dff1f1c37f4a118b3216cc50888029427200c2db8a11836e1f7a507c2970d19283625c846c9417091414747018f921c02504c1b70b32200a503c6ad0ff52816151828e940707543ef4a01804a00844ffc3d707e527f6361871693f719144fcc7230f9a1eaa4fbc65713d927d6306869693d7194c21889ea933f0094010899e93e7166433b49f18856108a4f7c4350ced27b621389eb896210824cdc99b03a927a6151868a93cf26d439649e593ae1c924f1c6c70e55278625c869893bf183434a49dd8986185404249db87e627663ae89d78d7e1eec33149d58cca274e3dd87cb0e4a095a4e8c6c50ec1273e1f989cd8f161ea43af49cb8ec227263c28728938f1f2c3ae49c592be1c9a357c4310ca61aba4e1c5551383263c3dc49bf8a6226f64b68664937712e421249b9861215524dbc4ff0a6126d636489b38f72198a388c7b70e2126c62f8868a935f008c0108256935b0c644ce499b93361c5a4d5c2f306a91d463628750935317a434549a78d5219da4d2c6a5101d268e187840d075615523a6c7b70e9926862838644894f0f7c253830f0819267e1ec83f2933b10a4211499b8d861f0433249998d921ee433249978c1a18fa4cac66512d725ac39246af8d5e19da4c9c659063210d421149918e46263e3e6878e931b0e54036498b85b614c24c4c4ff0a5d261e1ec864492f30e2c4bc4985885610824c1c5490a8e0e5c2fa806c930315242a3839705ed25fe328864c92fb193c352869492f7147400d45c18a0217021c6c38d043201b2389c7cd0e2525e61c6868892ef0a24236497583e20a424b9c6a10d3125c61f78301059e0b324b7c6a10c261a524b6c78912d71f2c3dd496981c625924b3c7a90f2525960dc89339266001a4b1c6a10d2d2586090846c92bf1b0c3c5495d85b60fba4adc40f07e225664a7876492af178c2e74955897e12f404249538caa146432649518c8e173a4a7c6c90eb524e6003819112712536247806c92970a9c2f649498ba2175c112838d00d9251e350868a928b178c34749438d421a2236fc6df0da7016435b86d292831ac4003493f8a3e0dbc2ea493d817a24ee003893980b21ac43e386d0926f1f3439645ef8bf201b22f6c5ef0bda01b249ac319083924ce03886b50f921b7a498c6df00e124be3d587cd0f7124b616282c30b9d) (ReplayFast.packedGroup 6 0x1214346466b951e19aa4ddc657137519ae3358877052e02bc04f884f13ca096254ac9bd0a5d1ade04a80910af6162c0f5884c8cd703cc057809f10e6140403b805f00b61f64335885f0ca610ac4ff885b01b6035c12f8015002e02941b98a950a661e2c361875f07e60fd41ec84730d6d2a562928097012a176435486410b321cf2335c0f30a4a025c04a805b0fb22a542ec86a90c8229fc335859907f2036c06b825f002a005c39ec5230c991b1e363873c952b03cc3548a949533188c31f4a95813e21cc2808a950af614bc3c386c90f1e16c442b8a990b3221ba54cc57b0616156c2d98a97836e213254ac4070a4a025c0488077102e017c02d87d9152a215c22080db01ae099400b867905fa1944192834e952b027c43985010a5614bc3c586c30e4e1cb433c8a838c9e21ea396c297015e099412c884e8a5715fc4cc886e813f06042958877013e1cb4426818f109e214c12282a304d1275e3ad87778d921eac322409f90a614ac43b8873013e1afc3978777109e09ec4258279109a1bdc0c082451506217c07089d701ee03d4021816110ae111c4334a8390e6027c35f872f0a5621dc3bb884f048a09ec4258279109a1bdc0c08431086a219c42b8161008603ec4ebc0af129f0a8c13747778cde19d433981810a020254048818f109a09f40f2884b036209d4070885f10f610ac4ff885b0d3202ec25c886307b2261c1f9894f0f551cb604a80910b6607aa295c9d7013d064e2be865e81870c2c2ad409f8326213404f818f151e213a04fc193109a14ac0c7884f0302027c42580d104de02e61228852813f02e443b809f032621342c586650f861b1437d87b90d921cb429583e9031e06143d688730a02204c3ea864507c20f8c0708275000e1ddc0e680c30d611dde07b80f50086215c21d816110cd1ade23788628a5721cc04f85010f5a2a0a165c5d904e31ab4344409f8326213405c88770b16063c4278185031a1e243ae88730a02217c1388437085a10cc165885710b6219c2ec85db0a5619943de86c10f02027c23986b5951e1a3a04fc8130faa021c1fa83ef013e0f6c1ec80070d621ad435986b70da21ddc02c815f09c213741e284a884e302e40c9885f050a09c2549c5d90d1d2a460db855a859710dc216885714e6216a138c193109a02e443b858b031e213c0c2818d0f121d740c0887310261f5404382cb109610dc216843310ae216c43382db151609c405783f507e6120439dc3db07ba24ea138ca8f04e10b2e0c9884d017221dc0c7884f0f121d740c0887305961cec547c2a310a51cee13883f9084e1a32165c0f30b16063c4278185031a060442d82cb052e2a2c39d88170fb202bc059826d056e2a36123824900352a2e28085db05ba14b239dc58b012e024c39d88670d5a10bc42b82db07ea0fcc23983d909ee12ac431473b82c2199c3de87c30d821b1439d86fb056a074407d42cb80b61f6413482710492035a05cc193109a06140c687ad0f121d744398501059602e442f8435087210ac42b884b10b6163429685d90bb629fc23983f507de0f6c05940b990e602e442d844110ae163443985010a5a176453f848b10c60f7c32240b98a0202e2536c097012a29b2544c99710dd0b2e3d688730a0227fc42f82cb150f215c2208a8390b602e61eb86448167204c3ea8087016602e449d42cb93fe0b3c0c9884d031e213c3d682db10b610f442f807700e6017c02d8a8307be218c24586a90d1a100c151825f0196048c237846d06e61334165864f0c992a0e43985010c892a062cc899694ff1aa434449ff886a10ac42b82db10b5064e0c9886f0b3a26664cb887a8e1f104419580f682b7056c05b80f48dbf1f2435a455982be154e36f8070841b03842084209841a082415a40c381f21acc0ad86eb018514a607082748327064c213c6a110f5064e2a7875d030221cc2808097012a024403b80750a52109c2ec85dd0bb614ac31e86410bfe188c2d985b510ee1a2c344819303c606c42ab89990f1d064e14b887710ae1d7429481cb0f5a1c9428086650f721b243c785570aaa05ac185830510be154c245842d10c6212c32288130faa021c1f380070d621acc368870f00b2064c05b82548aa7215c185885f0cae0c04239885b14fe0fbc1ec842510c603fc24284568a53060404a80910af615f42bf852903d621dc42b8279088210d4226884f10b6217c42580bb13fd109e3c488730a0214b4439850103020b3c541885705b6216c2ac88770cca1f0c36286fb0f721b243c7876505a6109c2ff887b0aa6156c185885f0e63195c34b45538aa621ec30085ff10261f540438a810d36195c24f885f12d2104a213c5550aae0c2c195830910be109c216886710961cc4542c16101f11cc640987d5010e037c4b24559812e0254048842b088a16cc42f884b0c7e079418585ff036215643c980e10d861cc413a4a838a9e025c04a809100ee01d440b85b50c7e07941a785ff03620c042ac878f0d921ee43328877086a072400c8324950317fc4b14997812e0254350899694ff0b6c185885f097212c4431886707b211d41f74a7d8da2016253dc501012e02542ec86410c1a15ec2aa886e94f310d4226885f109629de1eb8a7581760fc2539c58905b614b2538c9bd0a592506359894094df0c2c2064a6b94d61f0a536c5d90c8129ae4e883f094d3)) (q (ReplayFast.packedGroup 6 0x1f640ba81a68173216c42f884b08a22a5c05c884e952f0f5c53c4a7b87ae09244278a7994f629e2399c76d0f0a1cca077c07300ee133c26384671446127c23980ee8d87040407f80ac8b571d9c3e587ac81df193442f8073102e2b0c43b869f0b56254c288885310d6036c05682890cf203fc07742898af60a222d5c4fd10b6217c1eb8077102e1f644378ac70a2a145c192801b0b56215c228830b081a1d943b586c90d861d6c3c98a9d015e02b407f86790af616b454b855a8b57025c04a80910b560d3c29e8640958f21bc42d885f10d62b2442b85b1158d2b261eb830b05b610344ac83ee958f025c0488ac505920b141a74ac5812e024403b881700be1f6419282fd069d10ce34f857b0b0219e44268aaf04fa09e4219884b0176213a561c85b10be198c560c4fd07ae2afe3bb87b892f7177402c4853902e1f6428d897a899f216c42f83d7093e11cc049809109c6214c26788770cc61ee43dd86c90d7e1d943ae8a9d015e0414519884a950715ec31f86410c1a17c4437857d10d5288e42d885f099e21dc429849f08e6219c049809112b6212c08280af0cc6282454e495b82c2198c26e84e594461ef2267c07700e6133c272869f0999133e4ad867b00ee01cc32784cd090a133a4adc85310be216c24f8473012602444ad84e5157e213c560884b020a09f4057884d1506216c42f8ac310d6063c12b87290d8a1d8454e4ac387ae16ac2c9885710de0c2c51eca3d15392b0655f8ab9109d2afe1eb827b04f2212c42680e1081e1d943b586c90d861d6c3c98abf15072a0c33b4abf957e215c2d2895d10d52afe2bd8097012216ac2cf886b10de13fc0db83ef0ab60b3c180834c92b7214c42d885f07ae127c239807700e6219c266864f0d3e19dc55f884f04f609e4425884d01c2058420787650d921bd407c804312b52afe33b885b0126024402d87d904a22ae4425810504fa02bc06c80a7109a2a7432687610d8a1ca412b8255031e0a5c43585370d152ae61eb8ab581762ad24adc5b110ad214e42f885b093e11cc03b807301ba256c43384cd157e21dc34f8ab9109e214c42580bb153a1d740b086bf0dee03d255fc85f01ba2af61eb8abc92b7037442d885f07ae127c4ad8877157b103c4dac9b50ec9256e42d8473093e139455c884f01ba217c1eb8853109602ec4ad485381ba216c42f83d701260244039881701e2005405180a90156043413e884d10a61ccc362876d081d214e03a805d04ea06dc437887b10a6194434b82950c2e080a55cc093012201cc40b8ab9157a21dc077827b02192af606e885f07ae025c049809100e6205c20787650d921d6c3dc83ef059e03bc08682770cca21342bd858f15770d5442b4ab981ba217c05783d712b52ade51c87b895671b243b28ab2956b29ec54e4ab387ae28ca53dca7b0eb52ab65568254955f025c04a8607150f178c31e46b790e6140404f82890d6e14bc3c386c90f561e3c43d8097012a1a944cb863f10de17fc2aa830b150d2aae3bb87868cd70a5c129428990f6027c4398501155616c442b898b10b619ac14483df10c52aae3c386c90b62166442b886f15560f5c1ef885b0512218a536c3d707dd10ce21985b110f61a7c43d8aaf0866110442d83d7013e21cc2808097012a0244536852f0f0e1e2c36486c30f1e1d7c1f982cf069e0c044cb863f10de17fc2aa4aaf90f6193c557849f15631a9434c4aaf8af621ec32784330882216c1eb844d1096027c35289970cf221bc2c0884d04f2213c0708257081e2ab651c87228a570c041a7443390f6215c29583df10c621cc04f843310b60a2632780db0a4a01cc02f805b0fb21a9424584030d1a0be416182c5002e11bc326828902452a9624584028a5721cc04f843310b614ac335c66b10f529ee3648aa48cd710f4433866b013e21cc04b80950c9e1a9433c859910de0c2c55586c90f0e26242ec863d0bfe250c53d848b0f26218c36184a10ed61032555c30b0d4a193c43985010eca1e3c2068555093e17fc34a466b813e21cc2808097012a19cc33a8a6d0c7e14bc2ff87870d921e3c43d89970cd514ae2bd852a954b1d94519c0e1081d10ce2808a3281b7027c4398501015e036c4258aa510b610cc21c844d10be215c519c3d705b60fcc3af86c30f1614cc4c5857b0d6f1aa4536443390e6027c06d884b154a216c057850110ee1adc43384330892217c42b83d70b120b6c51946b790ee21cc04f80db10962a9442d85010d6e217c21b885713b716244de898a8d6f134443b8873013e036c4258aa5080e113c439809f01b6212c552885b07ae02bc0808525012e0254048881700ba1f64555857b0b1615f435b884d10de07a40b881ad018a006c18b834f059e276a555c85b0a02197c3dd86bf0eba1e2454e852f08e62aa62ec8aa7928621ea552c0af0a021114068844307f221dc42788570b1219943dd86bf0e4a1e2429785d904b22a8e14b868e954309e433c4a9d87ae0fc2335c9ed10dd148e4398501152a15ec2be8a8881b721ec350852501e619ac43d8a9d10ee21cc280805b0fb21a341fc885b01b6035c00a80170492148c32686570caa217c43783d7153f15f4497c645125e1992291c6470a46265c306859b0d2a138c22b4a9d80b61f64327869f0d1a0fe406d80d7002a005c124864d1502148a533c097012215ec2c68a669537) (q (ReplayFast.packedGroup 6 0x5c00c82c515952bbe4e2825295db2b9c2fb85d907be100c167802d0bde2bac1ff813b08de2ba44838a1f861615fc50f4aeb85860dca574c90b0882236250fc555143e14b2573c029028a17ba571c6a10c2a181c306891d106e200448c891b11da193c28389430c4a17bc33b813b0856110421e88fb11ba243c1858ae315ca0f7c482895592aa11b2572c6450b561032571c49f094211b44824765805200b420147138e2621bc3b2887a95c3062c3c9c29904a51d9605389708e272b74213848b10b60f5c55d887710d6204c04387d508e615f427f87130326277c3e087b905ae1ea43e687648e272b74180842709162aec203848508e621dc389844f10d613fc2be885b07ae025c04a80910326277c3dd87c1059e1f2c3d4834f0f121e4c43d86a1155e16d404f884d0a5e176431e85ff017d27361f789cd0a611c4e435885b09fe15f41eb8813010e1f540c989df0f821ee416782d70f521f3438987658f261d944d1855b12d2104256fc64f0d4a19da389c09701220c041858712951b1f6440b8a8c926b10a449a4add90be2b7443d47358e7e1cd2368c1b70da12b760538adb8cae25ca53dc57d0b0621ac42b842914f517362e6829495b31f6440b8a8d0c992b5e0b084e0926b196449a4427814e109c56ac87b12e31a844b84ad386162b1e206855512ce1daa511c0970122205c03b835306aa0b941924427957621dc4378a2310d613fc2be8863084e2b1c567885f15a3195c43d4acf87be24ba566c7cb0f5a1912565c24f0c992b1e053869910f52aee05386a9138621ea4f9c65113e52a5e42681b70086075253dc57b0b0626ac42b4a23884e29ec51149ab812e02444d54a7b94f62a46303887a9463169c5184a898be2025c04a86a90b4a190253dca7b1507183443d4a7b90e601d403b886f0c46141c2f88097012a1a8432085a510ee16a4426857b0bfe199c3e087a90f2602fa4e4c7611392095253cc6570d29288e2f88097012a18f2500c58905b6277e50083ee9387193c34c49b1854626c24c0c2970d1525ee280852e92e319544ef46e18dc201c23dec7cb0f5a261a3d5c9c30cbd1e3e2c885448f070f7c2508a328efb17c44a34731812e025454144e582c2137427286668e5b15ec2c18a888e4b1e143c14713869a215a37dc5cb06e51b16049809104f6111436246eb82c228cc26e8a390ef91b462da884c84cb1834303886f0a0e21ca053c265014e01dc039848b0926131a364c64503aa1c4c3d546bf89fe2a42132c2650d7d1b16068810c8d83025c048857b0b122aea35fc0a700ee01cc245849309951ace28385548a4702bc37543418f1e155c2ff869684cb12c405388670cae127c2398097012a1a845578341128e190431e85ff0c1a21bc43985070af6148c43b842b0b4a16c42d9867b10d6099442645238a0e15ec40987d5010e197c3dc87bb0f7a1b2435f86c10f1e1e243c085570aaa136426e839f02be06dc42680710b6a16a436e885710d61acc19483c70da225ec2964341814e12c43508aaf0bb217c4435873110ee148c433849f08e6024c048834112b6212c08680af01a2213c33187bb0f7a1afc36087250f02095415884dc8a47027c29143418be221ac39888770d422abc43985010bb2029c32b809701221cb41a089970bfe21bc2be86610f721eec3e186c90d7e1b143c787890df615542968301059e0d4c211840110ae037407e80af065603dc425475d8502034414247318d42029c32b842b0cee1cb6312873084cb0994427818f0e5a1b243c780be8e5b1c8c3c385310e5a1bae167840084cb017c3ec825b04ca193420082c505f11ac60c78988814f017c02d80a710f612c425c849c899f10e44d24341812e025431f86830c750a2604b80950d52166431f41758bb214b20b4c16109b904be05d825681df13fc05fc1b70aad02e60c78253138a262a055c5190b9d029e43d885b10be0f5c24f847300ee01cc40b87d9099e219c2638a2308ca119c05386470c92193c43b844f08a602ac33187b90f7625c436486bf0eca1d742078a9d01ba02bc05c80ad02d2006a05cc25101e60f5c40987d50f721eec3de86c90d7e1b043b2875d0f02103c20683ef153a026c15c80070d621acc37580bf025e1372055c87707ae127c23980930122198c3dc87bb0d921afc3b2875d081e2a7406e80af02ea040a053c07300ee133c263846510b6217c511849f08e6205c3ec80ef0c9602e443b844f08a60d040538249003625c433140a790ee192c24f84730126024440b87d90cc625c400d82890156029c081497187ae1ee43dd86c90d7e1d943ae897108190a2643b849f08e60a221a0c4cf1446114c42d8877089e01cc42f849f08e6024c048881700b61f6400a824701b203c408182898cc605d61eb809701221ee43dd86c90d7e1d943ae840d07de0c04167834f0b6a0a0205cc85b10be0f5c2398093012201cc40b805b0fb21a7c05c8175002a091c06c884f01e2040c4258a7908a105d634f86790c96217c23988170fb2169443582890d2e185c4378ac910ae0d042268347059a212c53d801a8173192c42d885f00ea205c33a80b9089a1fcc13e885702ea26040e18a9710d62b0e2f88546952f0f5c56482db10de0fbc2ba875b0fbf0c043ef498190ae192c42f885b00ee205c3ec801902f60c844c0857510d62b24437417580ba) (ReplayFast.packedGroup 6 0x1f24376471b8f8e1c6a374c7bf0dd10afe3e582be82df1f2c0b7470d8f961dc2371c7cd0dc5028639f80a08dfb1cfc37e41378f0a04da385c7850ee51c263c2876c8c8b1ed432247078f661912374c7af0c891b963d88644857f1d0415f416f8e1a05ba371c70b02dd04de38481368db71c1c09b40a18dd20282038c6e500e11b5e371807080b31b6c02c46d58daa016235dc6d700b1001e35d80068d731ae400343418afe0d0252cc01314b125a6019896892cb00d44b2462989fe18a22f5c5130bd52bae13e8afe93eb19544fa4a05848a2812358c5810d6108ee350873081cb00cc072408d811a08ea060c021018106ee01a81ba862300dc1884313806e0c4a170c02505c10b7e01282de85c700941714047803e011a022c01f00890f2604783c88093007c02449f1812e27c251bc03f146d2abe3508aae94b700b452d4a55805a29524d6c65913590c9601f8324864300fc1904323807e0c8a17dc02d05f5013e01c804e87ab025c1ea40d58052035206bc02901ad036601480d884870254121416581260592026c039009903b601d80ec838f00f40e341c3807a070a078c03b01e10bde01682f6835f00ac0d741678126059a0e2c03d0389072601e81c885fb00b417e42f9805a0be217fc02d05fd06b601581ac835300ac0d441ab805606aa0d3c02b034d298e1c48aea934300b453147ad8f961eb44d047a98c720ecc320479b8f521e6a18fc659063d289e32c8a269627196432647998f961e62588c6550d2d2c3e32786968bd717ac2e783890a892c360a9828e961707dc14646dd8dba01c2584c3950a952c1e32b84b10d311ace18586b295e32bc42a646d980b21dec36c4b0587be1032581c0e104ea1ccc20946df8dbe001a4c9c99305192c0614b80af04a91d163ab87c90e892bfe2db844d0d012bf6101828c95ef03844424af5842a0a320dcc1b90a16155a579c1ff051919f62db867c95e306041294aa18b5a19e2532c3df11d12976178854492930a54146813b129128d62fa8a3493ff1a3c318868c8e3b01c436e871c8e931f1c3a449dd89161a344e0c46d08d6089409d897900d9261e2c1830b0cbe2adc209496f89361264036478b892a29723c4c4a509be0e7c206476180d201ac15646298afa19844e0855a869300b42a4434189fe299205cc9dd0172207c32986a50d2e0d0431289470546208a1a0c6a50ca61a5c2ff89ff13ba20ec05c881f0692209c524881d0b0e181c41f8507036e155c3c887cb0f5a1e243c5896f0d3212c4314807b068219dc2158761105617642f88987106d29262d98aa086530ca426c4987930e14b416d88d893c3065c2a34761928e190415482428683194c35289e08173194c35289e104a227fc35283490ca61d8405c89dd0022004c3e988370b4a17c433c86770d12251c21584310292296c1a082a5093a1cac1c881a703be19024eec65312de1e2c35289dc93ff194c35289f48ec3194c35286070d2d02e6329896f0d4a0d243c58aed0ec210ac33b8a490af616cc14b8a9701722bd23b0caed0ca625bc35283490f1627fc2ec868908e62a5c57a8827106220ac16d83d907de1d844c387850f6527fe329896f0d4a0d243c589ff152f185434b496f898225ba4ffcaf515da20ec4138831105615fc4ff4a57847e185431f4a4994c22836014802d080125761ec895c8693194c21a8a1686830d0434383490ca61a943c58a570c261854303860d052e28340318221152e004c41d883f0a0e292441b85a50e5619dc1fb8a5a9493292405c4a978ca62bd205cc653007600fc41380b9103928361a0814904a20ab24fcc18f05b62732395c5a50a990d0632986a50f16295c20389430be2189433b8439086227841a043498ca61a943c58a570c26094420385b30cf219dc13e8435086218a454b82250d0e17c4156813b141a0d0632e83490c0e183414b872b06822464482888d123602ec283898713f209521a0c60d052e0b6c1a089071222223c1ec8475017627241f74a978d1219040a48955843a0ab2314c62912a9295e35286530d2d27c62fb83d4817302e44f8882a93ff0b6c4c3852d12be1ec24aac3d507221a223c5c6a50ca6101c56e8a89155e250c346886b052e1a5c2ec88730a021a94329860d0c4a21bc33c8677087210d44ff809f1096215c2bf85330f121e2c3e587a90e2a1c9c129884f04f22a5a1a0c6a11286189433b862b0bb218343038aed052e1cac2bf82db017214b43c3878b0f9a1ea4393825504a602ec0c0881b0fba21f402681e503620d02395c943052e18543f68a57104e220c2f780bb027609544aa872b11b21cfc1ec84750ec60fc2577c18f15de1ac21a4c34915f21a8457b894315ce17dc30a861307fe100c01685ef054e2bcc2158af115f7210c0424af3805a0944579890095f3193c32b890095ef185430988e71056195c57ac08515e3130c34c4ae3802e0064565434995c60d243f889430bde0a9c46143498c1a181c1a48aed89fe14044904a1f827611ba1a4c94315ce0d2420145ab8c8a16ac51943498bfe1834303861312862bb4573862b0bee18942ec86a1059e00b42f782a715ea287c1a483fe8dbb1f1c36e4349805a0b3c12886450f621ea43c5852d0a6616040c0834911c60be43278af0869311042218349114e0a0c0f54af5805a0944491864f0cee2bce22082f915e3)))) (q (q (ReplayFast.packedGroup 6 0x94443d8811112a03845f088d306a21bdc5f288f5008203d4158825486a322545f0825110f620444e38a2104aa0a5c345868d08e60d4453b88f486a310044b7813904320a4a07bc549123d01061eb87230e5228e450c841101ee0c04185804106a223925f2c40107fa04e44b78be3851e085c14a4be1815e02ec20088f497bf068c2a34bdd955614b25edc8670022003c3db4939831224e25ecc50515992f5e01b86d317a9272e12a89cb07e12f561d3893097a70f8418184108baf192c2eb4bd18b1619825e7c2ef17512f36008801300752f2e30285709793108c1dd8a36978f0bd43c7446387b2118a5bcc6ad0d1925ae05d89e48cff25ac12a4021816a1ae200fc021003e19fc4d78b790fb52f1637e876e867f0cfc16082f889f7272c1f944f985b20cc2053c0a709f11016014802d0fe2124c20240a78126025c05384fa9787124c1ff44f98126025c27c40318dba1b2c0184bc1890a12ac27a4bbf81760fca5dec30b0aaa190c2064bbb88e62a8a5dcc50b036a155a5dbc3fd176b0b0c1c482f8976704e42014b098a262c24289854b0a8e18b42d38bb1925a0bda5d7c30317452eb60af813309b92eae0578402975310a41fe4ba7885a0ffa5d2c48b07fd2e8e1f0840c97430f7c5664b9f87ae10325cec29704a92e565ca846a973717842a24b998a961f3c2ea4ac38b2214445614b97924e140448e4b9582a611ba5c9c4df06fe137209cc139014a03525c8c5e90d1d2e3e2f4854a971b0f14183833697170e1c1ea4b8985b20ce25c3c84f001e004c00887a286670f141838332970b12944984b8389fe160429849e593ca09525c0c0110ee52dfe00887b48ddf1bbc060409b81360f8c2074b7d878a137a373c021003e1b9c07b4b7b85e615325bcc729143203da5bbc18312752dd61ee80b507e12dce4b386e496e30ea42064b6f8d1a1a2c2fe894c96db166c5134b6b968e29d45b4c3db07ba1b7a5b3c17904012d9605e80b514fa1b544a08b638d9e06d401881d496c30f5c4814b5f886e0c6421142d58cc61eec4e386dd0dc224c453e8b4705aa1ae45aec3dd016a29aa16ac3db05aa0fba5adc3ef09fa0b3c2a54b59951221aa5abc2db07e92d56226859e83eb14840fa85d096a70f5c2074b3989022ce2374c3d70dd12d4605e8254969f004c007803c969b0f1c0218338969714442c88546932b26541294b1d831e14d24e0c68d13821a224eec5ed0d1520be245868d0d1208943b289dd105e17a42fd806d027605142378403143f0edc531482f89161a3434482250eca277450f814500da25e423780a5105d287e112848b0eca0ffc2018441072e0be403682c3143d29ae535866288f711ec58e4b498be2152a5a3c48108fe1b4a1f5c2570c860fac298473b8306062c39d4b4587b60f744a04b3588fe2cd25a1c50d159a1e7e1f386b880b3177c02c879e907321b441c85529683063c2914b3f8b1e2372291ca1b144214c429182568a1b143459ec3e515992cee0da89329673057c26e47438dba1d0a59bc477166b0f1c26c4b3383021532598c5f10c6d2cbe1c983d48fbf198c3ef87b8965b052424e4b2b817611d41f84b298a2617a42a386890d1608844b74ad38a0e2b4a1dec3bd06412c9e2c8856e800f030400386f08b3f19442cf4b2581820952377c6ef0da92c8e2cc86788b3f167c33b408b811e022c26f4b218bc61a22431c8630026003c008876c93671ddc4d94b1f8bb21a2258ec2dd07dd2c6e27f8acc963322cc25088b0962f245c48184a112192c5620082c1084525260ff894895ff03842094aef82a6049252cc07700e6132a423c91f0b1622a2421ca3500da0bd42a5483f846208cc0bf483b83fe17b42e848378bda173a3ecc5a70a89175e2eb87d9040120ce1dd83b7059920c601f803b084520be0a981229057036c43548278f621dec35fc5010a590d2601583488993247c45486bf1249131626480810989208e03e80790999207e31686310b9d20760aa80f0809b0244026481b81c2222240bc401028e0ff2406c0150492203240ac03f007a15e23e7c1730f9d203606587f984da09ac11081a88fb3173c10c85d68fa7058415a47cf842a069a3e6c18d131110ce32784328f97160457747c98a3629623e3cabb14fd006e3fa801a8f7f1fc43e347b78ffa1efa3dac80d0f6d1ece40887b48f6320243d947af8fda1ec23d1c7e50f5d1e763ee87a28f0b20143ce477b90021e123b9c7e10ef51dc63f487728edb1fe43b840858fb202123a9c7d90ed91ce63eb87528073009c01c402f8fa200ba027c01d0e710136013804e8093009c0264031811200c2022c0890089011e0448048806300c4023404580620112024c031009102163e980848027004c042401180220212007c00f0109006e417801a8f8f20ac00d47bf9066006a3dbc84300351ed6423801a8f6720fc00d47b1904e006a3d7c81f00351e8e40d801a8f3b20ec00d4785906e006a3bdc81d00351dce411801a8ee320c400d476d902e006a3a9c815003501ee03d801a80f301e400d403f807e006a01ec03d003500e601c801a805f00bc00d47398f9e006a03ec07d003500ee01d801a80b31ce402c40718ef601c236bc7a30dad1aee3d186ba800f1e8c00347478f461d1a35cc7b70d711bce3db86f28ddf1edc37746cf8f6e1b3a3a0c7c90f391cfe3e487528ddb) (q (ReplayFast.packedGroup 6 0x10c450687f117e211cc32982510e4e257c079800d00160024355867b0cee09fc2bd85a10b6e1e143f684ff05b62c7c2964bf18862194c0798251001a002c00486ab17ce19ec33b80bb04fe15ec2d685b70b4220043f6878505b613fc1fa875f0ec6257c4f1852d04aa17644c044fb831e163427d4bef83161b4a5f6c5a90a992a96016802915491cde35d8736880b0024006800b0f7e10fc2024beb89fe2b925f3c00d001600243df843d08092ec639a82749687109421483228f27003400580090c8e19543c98784904f12fc23545c5801a01942e283728f2700b4015857b0afa1524400473f801a002c0048473090a1db41ec83f086f70df41bf8a6c850f04d40988a9c84030a1c100435f8c42021212dc25b10210d260c8879284b71a8412d42bb83fa174212dc25b0c921a5c408425b90220034005800904b61ed4324864b005a00ac30686150c26181c3c280851012141c15d854b100215f433087bb0d3200340058009098612fc3fa8ba10ed90aee3038809001a0024005860d0f0a096c3da85ff0c9617643128349100215f433287bb1436209c006800b0012096c3da864b069220042be85070cca1f044b385570f76286c4c4816b0aaa1e643eb87d1003a2ec42de82bb074a0dec49886e10e7e2d0c1af4bb1801a002c004825b0f6a192c1a48a9f10012ca62c5818f15292c8e34b86990c2a184c25a80849607053c34c4ad381ba05640814ac78c2a2faa556c56f0aea18440e14aab8a0614144a044fb85b6262c12b864309f5096e12d8aa18172204250bc9c907e91fa621c866d84fa19ea2cfc5030a0a24ea271c30b0e0e1c24106425b8cda1fd4324800d0016002435584e304b619ec225879d0d1a167c3f282450fd1167e14b87650fe22f9c337425b8cda1aac271868d052e1a242ec87650fe21fd4324800d0016002412d87a31762127c55588010cde1f74225827d0cee1dcc2bd818f0f96094c40287270b3e257c3f682db163919be1eb80bb155a28ca271c66d0d561924006800b0012138c3d78447142d138e33686ab0c9219bc33b84e30d322042337c7f50cda124c3f88aab100211cc550849f0cdd2a8655086750af611cc3fa866d09261fc43558aab1002192456389f310092b1e1eb82db07de1d6c4c784ff061615542ff869510212a8633686ab0c9219ec2718bb08cdb19b440847178e2e1372337cac915a519b63fa8009001600345f3866f08e6192432580610052009c032869f16521fa412287a3103a19b455087f1093a2ae425e84bf0fba02140a78697020a188433a844d0f0a0d243f68ac910012a8633687f50cde0024005800d16521a7c5f386490c96122c5068441088a1db433a87ed0f3a0f7c1a480e1146620043b7873504ea06c434b85ff077e0c842ba8785061613fc2bf8ac68cdb1fd43f4866f0012002c0068b29103a1a7c5f386490cf219ec2bd8b230f0a19b42458441088a1db43f6879d07be0c2c58181b70fc22a84400869709fe17fc563466d8016002400682450f4611cc0308029004e01943f8849d157212fc33687dc96471a7c3248b2297d7184c0424be7893e2ec64088b298d4a192434c4ad38b322012555c64b005a00ac2d28548938b0b7416b893a8cdf19bc408498d95a62022417c3b708dd19be34f868d052e1a242ec87f50ffa1d943f883d70c920184006800b001220bc3f482450f461a6440e814f131a1e740708161146619bc3b7498d8c9600a4013800d0016002408281030cea113413e83490fda1dcc400818f149e0b6c12989c50a6920be34f8649093e1a62337c00d0016002437e80f501761f941228770829f053c0b3466d82ce040a334c19112f50ace0db850904ea038c35c41d7836e03841858587008608343b5876f13fa1bf40eb82b301f1134e186830f12650bc615482ab00d90106345868905520aac4c640318ca2249432989030cda19a4337864710f6204402082cf17ce225413e88a9036e20bc018891f09a6239417885f1136f1a2c3448547029226da269c8f5059e0c9c185858709a6156c2ae85070bfe24a42f585e91761134e1eb87910f2a271c3a8870914da0cc420684730786134c555482f924a22a40db82cf10f62044417890d07be00c448f8b2905e624a447285070616161c56687910ab52f9e0208653120619a407082cf17ce23d41eb80bb0e5e0fcc5f4c7630dfa0ac407a4be790f620444698a6117cb0a94153896f00da0e5c344482f905e122c3468689054a0a9c1cb806c97c31044566876696cb04f41474b2b87b22caa555c49f09e6245a397c3d7017627241f946b185820c9211ccacd0e5d03de04682b4806324942928879108a22a40db818f0b022e0c3c3878d131e24dc38c84c904ea0754185830f01c200c2020c8d30c8e19b402088a901ee194449281b704a2194c481866910f621e44228811101e1ac434586890a8a0a5c15282a708e609fc48f8253129a1e2c4b7806d01e616043938729162e23d41bb89fd13a229b456481d3153a0b5c11c8b648d6301044548651124a21ec40885d90d620a5c15387cb146a247a358c0410c8e19b43288653120619a4324887b10221a343588a6111e9010632889250ca6240c33686690cde192413e80408d6317641eb8251124a21ec40888a917c2247c27f8aab0d612f862a48a350f9e0d4609e829281ef06040c780f68083) (ReplayFast.packedGroup 6 0xf5c0148027094a1e245698b52805b1f841af816300ae113c19387f50ffa003400580090f6a198c3dd87f107ae1ee43e1872514721dc43eb87d1003a0284071827302261034180802d0f0a134c2858acc805b1ff40168027001a002c00486550b460d3c1e184d908ea1db44b884bf097a0c0c04281c10aed044e33187c50d8e1f044b387bb1442271c12d87d70fa2018c006800b0012127c250840b170a1db41838a6d0226201432a869d0606188430b811f04060a52089c7d1003a044c28582bd0dbd044e2af855b0bfe1e4c34e40a186be1fd40b187fd0cc61eec51083b307ae1ee449b87c50d8e28e44e387d70fa2007413a8b53082212845c284a50e021b84089874d01420c1c53682b912ca0c4a183c7d7003a13545a382e3853206ee104825281831f5c00e825506fe2a72050c0b50141015e1af87f502c61ff4006800b00121ed433187b9126e28e40b287dd0fae1f4422187ed0826015c00183e301c609d42078411094a0c2c0dd86e080af0fa433187c50d8e1f0c39287b914721f043a787bb14421f5c3e880570d9a2e144988045078a0c1c27a8b8d0666136420680c10b120e0c1f086f10e8e0b8a02bc3e90fae1f4437680c109ea1c7402b40c182be0ac459240578dda0fa43eb800d0016007400480570182095414c86d3154a0f1c3b684a109bd015e02b829b01ed104e004800d00160d7c3fa81630ffa1ed433187b90f861c9451c81650fba09443eb87d10052009c0e58281098e2e14498830709ea2b4c20944c784a2072c1408009001a002c1f4835f0fea058c3fe87b50cc61f0c39287bb14421bb427584c7053609545d684a1154a1db2275c009001a002c1af87f50f6a198c3dc8a39126e1f4400e827517a606dc0d988050dbe19541f1840f093e183434e44c786be1fd40b186630f762884004800d00161dc40b287dd04b60184014802701ba038c08180c102ce052c12a8297051d12c650687be86bf0d7c40886570893130c4b94405885a10021afc35f10210dfe14c8b4686bf195c3508ac70d2d0c0e30f835e82c7058c40841bb8e2206ea0b1c009001a002c0b1801b05a3195c25886a30d31058e0b188110c9e1a9c591418783fa0a520b1c4050fe2003400580090f6a05943ee816308920dfc33287bb14420ecc3dc8a390f821d3c3f683d704a21f5c3e88029004e061c3668931060e103420883a101ba038c198833705b20b4402281cb0502040c27884ef0606283c12943038fae1f4400e818b83162dda0c3c4050fe2003400580090f6a05943ee8163089220441bf86650f7628841d987b914721f043a787ed07ae1f5c3e8801d06061b2c36786dd060e103420883a101c60cc416c82d10daa1b7c14c818704a50ece14d8b50860719943dd89c70fae0074181829705321b4c35184c686ff1fb4016802b0af616242c18a4c860719943dd87c114421d3c12a8253016a1f5c3e8801d06061b7c0c18187008a0eca181c7d7003a0b441818a6d06620cd41bf8bef008905b63e8801d04e605ac0b644c785b229b4239868c87671b4c1bd8b8882c709440b287dd080e131c140800d001600243da81cb080a1fc41eb81650fba1f5c3e88029004e007433187bb0f72288449b8a3902c6041406e866f04ea103c2088297074e095412986e1016a05ac38884d30375058e006800b00121dc40b287dd02c610143f883d704b6018c030800b0012204435183b3024a0a54275869b0462021430d820289d700b4013800d0016002424f84b309d61034042830104620d3458887ed06161e121d9c6a3090a12b4344846b09e61a6c1d985c48deb1ab454d466f880e096c006800b001203c40a8828f0ee110160b287dd07d21012263c029004e0024084810d029b0534078416d97a61b7a0b2c009001a002c26387b50cde1ff40b2847302da0a5c5bc416d801a002c004896b0eca1efa0b2c00d0016002426387b50dea1fc405d81650eda0f6453541658cde1ff4004800b001a131c3da86f50fe2121405d80f300c2198c4b58b5d14d61eec14b82990536190c1eb83db138e28843cc877100360fd412b84ab08da11ac08f835702ca05b43d7842f0d5a2f020b6c7d70fa200745ab82d910021b545c886b90d1e20240b685d90b7d1bd633787fd09261d92337c0090016003426387b510221bd44ad849f0cde1efc552876d09422b6c00d466f8fae1f44006800b0012131c3da86f512b6058433187c30e4a13841d086d70ef21eec4e3866f14ea0f6425446f58012002c00687711022131c3da825b0fae1f4400e806508e61d943f8866f12d611d423f848100360a5c14c876d0da6195c25c828d126211ac34e839b0df513d62528b7c898f00340058009098e2a8400d44c789ea1ff412d806300c200340058009080e19bc3df8aa51022193c34f86990d2e1dc41df8aef098e0a5403f8607040519be07081610fae007405d83d701ea1bdc37a89c7144228e453b825516a6104423f84810b5b0a645eb44f5801a002c00485ad0fea03843558be701761cbc337872704aa1c3c24f84730e521ebc50c844701ea056427a472f8b5a1fd45f380bb01c22c7c5f4873e8e1f02ec1eb872f04aa1c8c3948a3914321c3a393c0bb139229da2d6c431141a1fc45f884730176194c0798251163e095439388010b5a1a9c40845ad8cf619dc2d6827e963f0a5c355868c8e4f))) (q (ReplayFast.packedGroup 6 0x188c2a7835f0a6e21ac0068077013e115c290851f0c4a1d4a138c5370e2609c20b5c53710d6003443b857d06be216c32f87c112ce1eec50d84fd064e20043ab852d05ae05ac2ff849f0c8e21ec350869482d7127c31184070a6e21ac00688770afa191c27e88130faa15542ab8301074e0c440b5841d0e96027c36f85210a3e02643a948018a6e13f4006887710d615f43ab8a948fdb17644a147578a6e1c4c554462386be216c29b886b001a21dc2be885f1582197a2e4c4fd1599170e351868c86bf0d7c167800d10ee14dc435871309fa21ec11d89430bb229c2192cba906490d7e29b886b0e26100c1fe80db06be178c138435f80e601d403b835f10c614dc389840310d60ff406d85210a3e1d4c0658b87001a21dc057851910de064c3dd8a21057a1ee451c80a30132204c04387d510ce17242e1885f07be1284269840c8b930d7c29b886b0e26100c1fe80db155e29621afc5370e26100c43583fd01b6148428f8753001a21dc03b807500e6032c5c3851910de064c3dd8a21014a11bc2e4835e8a6f14442898537012e025403a80770be218ec32086a10c4514de00688770a2221bc27e8097012a15ec29b865f0f82259c2d38857154e2b7418585550bfe21ec35bc6a10c7919ce09082928ce30b6c42b46258c8e10dc07480848b87147c28c86471685078e0e481e285131d5c1e4400d96b20a243f6800d0d6e217c05c887a801b00343f68671012e0254543800d0fda19c455d85678c4a1a22006c2890fda159c42f86b71522025c04a800c8acf025c04a8567001a025c04a85c30d5219022b3c2b9012e025403a80770d5202e454c42b98b322662144c5250fda017c15c844110ae1f942bf828910dd0ae62bd85250fda025c048805f0ffa0a24437857f10ae10d440042898af614943f68647012a024428e82890ace1594533884d057219cc0f44801958a0b241a747fd858a0bf23f6c6a90fd91fd6090846e8fe307240f247ed90f6191c33b857b157613f402f89f30b4a16c4437886b10ae1f941fe885b05b61a2405c85d90c4a217c296869507ae1e1c24f8a3914dd1f9616282f888672a0443780b910be2a2443584330d6d1f8616284ea8573017452481ad05711f7624584268aef191c2bb47d793b20fba3e8c0d107fd1e7e15182450519059632a81648f3b07fc2ea478984da09a40a287888f270a7c150806c8f17091c28b826d04d2151c2a48145072e1e26112806c8ecb192414782950292085c036474d8a2e152a3a3c399029201b239fc3e50f3d1cbe39384970b8a15ac394c2a50d151c9e3468689054e15aa38ec3d9125d14d627a82ab0d1913ce1e9843b09e507062ce81c10ae1009601280230a691c46417846c8e1f212c0088013001e1e7233ac34714b50ae604a809103ca19d40f1404185722e8a004c00900811c060048be485e3002417846fb80122f3237bc00913b91bc600489b68ddb00244e046cd80122dba353c009169d1a7600488428cdf002441d46218012252203dc00900f5187600488228c37002441b4079801201e201dc009007501f6004807c807b002401e4619801220c201fc009007d17be00488148bdb00244b745c7801228d22e2c0090f1516b60048a608b47002452f456b801217ba2afc00912990e36004838c89f700244c1406d801201b227ac0090bd913c6004894a822702ec0b082bd022603ec5b586cd008d13be0a4813d0521104e324864b082513ae1cb82f889ab110c06a44c788860412258c38906e1080610b8200894b04ec09144138c2e15e2205c5190caa15e21f1c26b04de09e40d443838d461a221bfc2dd05ae24e21afc48b0d1e2c0420143338a3218142b9430786060c1c16c43138b360d3a16cc9890f9a0b62183cb3b1262074c10586d28607063416cc18512750af60c4825684e7038407a425b94120fca0ddc0bb02c505b628c86190575059630b869682c70b6c4e784fa82270a640c8825881830c2c050c3df09421032042c323084901961e1834e80c7058407a406192820114182833480af0f7c250840e805b0f5c208402b88d60efc2e740298ad61092013c69d0c5a1a6200ec513171d00362f1863a801713841d083c88013003400580090ee200743f2825b005200ac4a7401d9022058c004800d00161dc400e802d005205943ee802700ae040c082844d04fa1dcc52787ed088a19cc1af87f50fe20f5c327800d0016002458786990bfe0efc24f8061060602143c2861d1319018612d806300c2002c032807f097e054c24e82950d12171c1014057803a193c004835f103a2ac2016c64f00c21a7c581401d805a0024006800b09620024006800b02c61ff43da835f0fea198c3dc89370f8a1b1c51c87bb1442271c3eb87d1003a0f5c1d9805704ea2d4c20880a1170a030418380b514da05b416c85ad04a5015e1af87f507ae0024006800b0ee2058c3fe87b50cc61ee43e286c7005a1f0c3928a390f7628840b287dd04b61f5c3e880610052009c00e80dd01c609cc082811302b2059c0a5878909ba0a3c498829703762d1a016c35f0fea058c3fe800d001600243da86630f861c943dc8a3902ca1f7412880570fe200b40e58281057a0d7c3fa81630ffa198c3dd8a2115c20ecc3dc89370f861c944e38009001a002c3b887d70fa2007449882d5168e1b4c00181b306f609d408984d8857b) (q (ReplayFast.packedGroup 6 0x6dc3e0896710f6195c0ea86970c6207320eac5ff04ca155a0e6c097012a1ada0d9c1e9085e07220cbc05d10d60254048819702f607920d6c5910ae103c60bd81c2813f2ec43cb405d813e21ec02e864f01b70034326405f84fa287202ec09f15760174078825f1526017443d809f0c9e017c42580db0d4a269206dc05d048e01d407882610366070c42680af00be212c04f86c510b62a34122887b0872113406d885f10ae0f5c2c682db07e61d7c4af852d09fe21bc30b8413058e175a078c05f1096027c02e827b0492024c04880730206043421c80f080bb027c55d887b0d3e1a3414b86890bb201dc03a8073170e149402e805b055a092c0d681b3109a1f2c540886e8367027c02f884b012a024403a827d03c607aa04fc87b0d42027a0d4c173035106c6151868e831b1cdc14e416b83fe174204fc87710f608ec04f40b381a209ba04fc877016621bc43d89970b36215c04a80970c1a18f42ec8aaf10e6140429287130cca1eec50d852d14e614bc167885b013e0ff2059c87b155e21cc28085250e26025c048865f0f761f0450d89670166215c34485d90a5a14bc167809f04e102ce43d8aaf0cbe1eec50d88730a02149438986890bb214b453982cf031a216a02fc0b312be1f0402f886f02d6064c43b416b90f61494389816b01661e344f1805f10de01d403980770d121a342ec8297155e06c45c382530f96027c42685b315bd06c60b585250e262a3c346416b8166257c3e0805f10de21ec0c986a510ed02ce059805f10de13fc43d85250e262abc35086890bb205ac42b857f0a5a0b3c0c6416b90f61a8429287130d121764557886f02d6027c22088770afa26220b5c16b10f61a8429287130d12176443784ff012e024456f8355144621dc1678a7b0a5905ae292871310f62abc0d986a10d12176443784ff012e024403b857b131214b404f82cf064a0d32059c5250e26029c433885b10f6017c43784ff02d621dc2be86650f8628643e08967155e21cc5458097012206c442b8aa9131214b404f82cf05ae0d541a685b5060221342ad87cd030a073405987f68363216c43d805f10de13fc0b588770fda29ca0b5c87b155e1f1c21985d915be15ec2d886710a59017e0b588570b360ae40d8816b10ae21ec32a80f30a4a1834053800d012e024402f856f144e0c5c22982fd06a906ce172818c83630ae443b816b10ae06c422586630f7224dc13a418d87fa20ac201416b90f61a8443d8a8110ee18340d980a710ce0c9c0d886550a4a003404b809500ea017c31f863d0b3a17644268043066a15e44de81c3003205ec33282f90f761f044e389fd0e9e07540c684d710b629cc16d8b4d02d5135e292871310f613dc1fe43358602010c0d980a710ce06c4292871310f619943e087b90f8627f43a78a391432075419b8335031e135c16782db109e217c42d831d07fa2a3427bc953013d06ce43d8589150221da0d8c87b0caa00340d881b30af628420d9c87b014e219c27b8857036219540068a830af215c4180859d0b32213443b81b3008619943e087c30e9e286419b8335078a0b4c5428813010e1f5406f893289af038457f84d701f113de006887b036219543068a428897037407089ad10bd084600b80d48417082c10882b488630e141c084e0885f025404881eb02e207a20f1c5a103c5109e1eb89de8217024c048805b021a042c05180d886bf0eac5b84313833a09ba0b5c6430a06141405983f2814f1ab4053416586de11aa053c87b02d621dc18985d9014e0d7c213886b047619943dd8a1b02ca21cc04f897a884f17c4189435f86262944437816b10ee1cc418985d9014e19943dd8a1b13122abc04f416b814e10f442d843110be112c425844710ae0c4c04b809302d613dc24f8a890bc621ac16d85d910e6027c280853315661e1a189c16b0d110b2e05d884a82d71214213400d86be216c29b886b02d6215c16d800d10ee017c3fe82cb0d821c4c27e86670f76286c554852c82d70b2c0b5886f00be14dc1af87fd012e02441aa856106990b2e0b5886f05960c4c24f8ad4859705ac43785190a6e21ac04f805f06be1ff442d800d10ee13f404b80950122276c42b82cb152a15ec1a785650d5a18fa165c5370e260b2a189c313109614dc0b5886f0a3210bc435809f06be216c00688770c8e13f433187bb143614ac5af88570b12262a295c00d10ee14dc0b5886f0cc61ee451c805f06be1ff442d80970122217c22783d70b3614ac206442f82d621bc429835f10b6003443b80dd01d22af442f431382d621bc02f853706be1ff40068097012203cc229845706320c4a0b5c5370e2621ec3f6842f10ce14dc435800d10ee15f41af885b0c4a197c3e286c70f861c9450c87bb143605ac31184fd1026021c3ea852d14e6262416e82d710ae027c21b85210a3e212c3a98099167205844ad82d904120fb436a80fb0d9e011a217c53710d6003443b857d06be216c312865f0f76286c311871309fa10bc42b82cb14e5189629b886b001a21dc2be835f10b61c4c27e865f0f76286c3128857155229ca312c00d10ee0d7c29b886b0afa197c3e0896700be1ff427e8097012209c61aa834d06021b442ad416b893e188c29b886b001a21dc2be854f06be216c32384fd00ee197c3dd8a1b02d6215c4c58a730bb21d2c20e82710c491d2e16483228c4b) (ReplayFast.packedGroup 6 0x1f463c688c5146622023e6c50709191f2e21586188f8f298c161807c8f4309dc1354345868a0e3c1ea4789923e24a42808788894b1294347479d868a0e3c17f479787aa18f20fcc1f902fd030e4818925018623920bdc17b0c99096e12d865e8f27141c2ab478d918a0f5c46147898f1222fa3c5c9bf123d1e2649588a9123e063c4df47878a3a25fa3b2c1c702fd1d76576891b0a0e24622b1c56302fd1d5e28089be8ea7196421144198232194c324846d0976106420a800f08660a3c0078039052e106c0a08145170e0ffc08287bf12d61c3a3a8c06d06d214d23a5c50117b91d1e18583d706621d44383473b8a22108c21083bb0e951bde00886f684cb0b6c50d89c71516262c5ba83f504ca0fba39bc66f0d191cc6122894e8e5f0a8c46947118e22298c237472d880602bc4f247278e2211bc5318402845318f431b8229042616a4121472194da0fbc1ec88f68e3310b43e847178d421ac2389c61512c51c0639080f681ab100440b80d4863b0c7401f46fb863a15e237bc00f00261eca10fc63f0c6e087c12146f18026003c008801a8ddb147428d803a895f0ebc1904335895e0cd2366c60b047e18ea27cc249048e1eca1bdc37b09f11a1e34386cc8da30a8c0d886cd84d6033427b46c58c6a18c411346c187b211d453546b788da11ac08c836900d91ad6329842b0839170e24985c28d63140c337869c8d4f11042d88ade8d3b1a2c344849905e119c634686890cdf17dc17843bd8ae20ef42ba41fb83f60042334c68f0c4b0a9c311c2a500d918863468689054e14ba30dc6a10be6140c30bc2a50a6517ce35085ac8bdf09a43ae826e8b8b1ab42e245ed80da175e15281f30519003600687468b8f00343b245c5801a1cba2d6c00d0e4d168e006878a801300340044577801a1c02178c00d05e115ce00686f68ad700343784565801a1bb22b0c00d0d99157e006869c8a7b00343374537801a188229ac00d0c3500460068010801f00340074013801a004a299c00d0bd914be00685c68a5700342e24505801a2b9a281c00d0b5913ee00685a289ef00342b544f5801a157a1c6c00d071913c600684fa80930034024406d801a01b226bc00d09e9134e00684f0891b0f5c4d94489801a016c0078013002200fc0f4448789fe15f4296447f8bc6174a229c00d091a1224036444b82860ffa111c00d05e21a2c111826e886700340098b7e885f003425e84bf15f50e5e00681a317be15241cb8788883700343c94417801a13d42e84365801a01b42af836508d5104e00680131701102e23889bb08d604f405442af814603b20e9c1b70b0213fc0c785310f1a1c644f181d3055e094a1f9c3ff080610ec17c437f801a004400780130ee10d7e00685350d110d5600685f114ba1bc21a9c1b70b0e156a1a6c3b5058e0dc219ac00d06d201b4243811708d90546126824b0f4502a60a880a8864b16d4320423d847a18f2181c501125d0b2e2ec83c30c6d0ae61d68b8a853b0884146428389421362054c0a9024509c6006800f0df509961ed8189127909860b0871714e9018e05d8062847708cc02dc00d00b508062ee866883d315dc2b941e380460c0a0eac02306fd073601b84d28383008c39d41b38bc22c220cbc0351675042e401883881b717cc5e340a78b021f3204bc6110381025601b8bd4812714843ce40918c2e102a018c64f0061021e1178b6680ef14f43f0407582fa0802039c00d0022003c009878480bb00340078013002217ba02dc0110d4d00360e6885700ba21ac2d381cd10ae0174435800d04e221dc02d86630f76271c510809110b6021c21b885f03d20b3c5368473047601dc03a807301b62e1c02e886b0302150c130409180ee01d403980db170e09c443b86630f7628840e6885700ba21ac00682f30fba15240c08bab04ad021e06d82710506212c03b807500e62e1c43b86630f76288402e886b001a025404880bb025e06042a481eb059e021c426405b933209c402e886b039a215c4d5809701220d54167810b00ee01d403980db170e21dc33187bb14420b9c1a980950126016c35880a70506065c08280af01b2095c00a81810fe1065e00680e908361d4c0cb864c821701dc03a807301b62e1c43b885b0cc61eec4268281010e042c16540a780ba21ac0e688570b5e025404880750365021e51089c700ee01d403980db170e029c4338813010e1f541f983f508fe120439d825681b7017443581cd10ae169c0ea885f039a215c00680970122036c1aa834f082e0c5456c40db83aa217c0e6885700ba21ac1738a8d15a2036a0eac1e30c9209c443b826503aa216c1eb86630f76271c0f482cf14da0fcc23980af053a2a3c137429d80ba21ac2a186b483c7099402e886b001a078c02e886b039a215c00682e715b109c602e8b5883ab017443581cd10ae0bcc0ea805d10d6073442b800d0fb1099602e886b039a169c42b41cd83aa0734167805d10d62a2443b887b12861cb42398add0fba109c42d42619546094a12fc68f052e265211dc1d50a8d07360e681e980ba21ac00681e383aa15120e6c05d10d607342d28876839b01744358591039a217c437830b0af6017443585a9109a199c0db88130faa1f043dc8967126e28e42ad855d0c86141c285835f0c060acc3d041d580ba29420e6c05d10d6169443b857b0b2221bc33285a9109a))))) (q (q (q (ReplayFast.packedGroup 6 0x23ba03fc0ab004208d40a681010a82006416184f5002e124400d8471024601fc32d81bd036624fc10b868a837b150429c8205072a06f43ed86c50011040601083950a8208d40a682c305ce005c248801b08e2048c0a580a9090a0b0405584250fba192422b810101b216a4081c04d020504061788100847b227447e88ff036e1e4a11ac5410156006c01083950b4e1f5417b82c108e204f408f806d054a1584319862d038a1b12118c1b7113508a6114879112ce271c3e0866714da23ca114c2290d66238c21388d48453249c21388f0828b1f641228215028907fe27f89ec838f181c49641c583e2205a00dc01b035700841ca85a50b62122c17f401b838e008423384f5003607140d588d303f30a944ba41c5838e008405584730389071e010848509ea006c25e84bf0d420d14009861504790716167857b1256240c21388f4837b196c56541af842e207c34540ab8916008200dc02108ce0e5423982cf0af6053433a85c7104613d424580ab035e09343df87b50c32109c00d41af849607cc14a41ab896e12ec0094075848a1932010ca7f00ea0b0c23580750586005c010846f172a1292015c529110900862f98075058611bc08c81ab03620b1401582cf0af600842ce8788830f22bc0c7889a804301d4161846f023206ac0d882c500560adc167857b030e0ddc174868f052e1714495875d093e19843dd87c314361c9443c880f108a24a447a891f117e245c3c58b390402062436a80210cfd061e03a82c308de04640c341ab85d6061e311868e823b0474362414588360a3208ec1ab0519045e00981c5046904361eb8a6e81870ec41df863c80572e540158231002501d653f8074815714e43264075829a030c08b8145015601d440a83890fea11bc145810d0ba501d6055814d0186045c0a280750fe215ec08e4145812611a40d7411d852e04740a287f50f6a1e8c3b9883b0ef5051632584690b99047608e83890c4902ae03a8117093e030c055814d059e15ec0a78145102a16d41c487f5172a1ed4027873900f61e143d7877b00fa19843e087b90e9e28e43d984b9095a1bc43db830b130e2ebc3148331078a25a20a7c24b15e505160558075022e030c0a687f10af60b3c0a28187029d0516167814508d20a3c126814e80eb030c03a8b90828b1fd43d940758a72045c061814d0b4e01d408e838908d21f540d7811d08d2071c14a81bd03ee055403c806d028a02b20e3c24d0f6506f608e8469005627ac14a81f703fa172c03683b70832051430e84e707fd0476237828b0ba901d629c802b029a181c25f84ad030e174408e834500f601d44f58693045106be12581fe830f12fc1268121030e0eda08bc46b0712205408b87f10186053435b81f708da047c235836d01560b3c2bd81af051a264c0d5862e835f25844bb8221029e148429b883f0021053e3da87a30ef61e143b98667031e20aa08bc14d01861adc0fb85390ba2150431780c3029a11ac1b6846d023e1adc0fb85390ba208ec2a0896112ee20e429c85d1021b181c3d940c38156250c0d7810d0eba05342bd8117143e11bc5ca814f0b6a0bec347857705161714316863502fe004425b80c3125505fe0de8234818719843dc8a390f82259c4728925101e21e424f84cd1206030c1cd8987175e25a20a7c943021a1fc42bd82cf0f11045e0a681af0496175c2b1410d815605343f885390a8206bc00a824b0b52169c02681170b8a1a3c14b82a5054e157c2b1814f0faa03642378b95051605fc0e3824b099a0a0420a810d125622fc47a896b1129045e0a6824b0c9a045c38884bd095a1a4c1a281f88e23092c235856314c607cc04187648ac711ac2368389023201b20d7c14d0f8e287c3fa85f30f6502ae0d785910b36167405541af829a1fc42bd85910b3616745da82f90e221fd403581af0eae092c28e868f0c9a0a2c2b1483b831e26523abc2cf0ead20e60f9817e9023247c45481d3117d075e49288a911ca240c0eb88948eaf1ed43d1877b0ee61d5c3d841ff83fe0a523f8c14d048a20443f8839507f6114c20d8af50fb1204640887f0882b1054235410184de040413441c78106071a0fcc01103f220fc115863c83f307e400847f18362053206bc26f04d209ec06b414d829a20e424587f0882b105432648399286234a41bc3bb064513a65b088f489cf13a4273822984521742418c0cf07fd00ae1b6802a904f23f4519888e822f12fc040882708da0e245318607022d1f8e4d787e282070a04081482f86160d4a406c8ef11ce29bc46a408b8116219233fc67f0cc11fe6051803a898f0a143fc42318b9e08c42ea41fb82ce131a08ec52103f6174208bc117023a2034036482b92da2e0a055cbb50b721814055480d83ea01e20a6c82b11a50426086880d029a0422415c9431047122c52a4757831e1d5a0d5c245035520760fb85d4902f0f0400948158b5216d417c48138cb21934126824b0c3106ae12581aa8fb309143ec48118fe22952404c4f5054a158233ac3f70ce9201648b88f5117e098444a480391e6249c480892307ae29b428389d6900323cc44988bd0176285a3fbc147029209ba3f8c5a714b51f86461878d13bd1f7620f80a908e115e627e85790eb91f6e1788aca8c5f18bc11347d9883609ba3e3c9610f8e11aa1dbc00f076e1fd23eac38905860bda373c6e70fb5) (q (ReplayFast.packedGroup 6 0x268c2ee8552835f08d423984f51406197c3e1872501161ee451c87c112ce27f43dd89c714361d7446587e71042233446488c50fc2230c3c6889711562ce416e82d716ea268c1834179829616d40a682350af604ec3ae856509ea280c46588c3112e0814455414b8012053411a857b0cbe1ee451c81790296127c0d741bd923223b408688fa8367250c33789fe835f233446288c10f1a29ba0c1c5ff0c2a01cc008800f00261bc43d781ff0ef5052e004814d02f216e411a857b0cbe1f044b3813b0eba159423984f5040e17e4501817f029617fc0c1891911ba27b447d41838cbe1eec51087e30f82259c0c1848d10ba20b447f88b104ca235a0c1c8ef11ce07fc46a417f8c261a6a0bcc4b90cae009a0b2c16104e5053e46588cd09fe06ba09dc5e30275052e27a848f04821e5a08bc1170295053635080088277002409d814b89ea250a09dc0090c0e1a8434b811780ce181c3238417042e251a087c0e90075026605a81d4811f13fc047409389a61a32047c98903aa14b203fc22f02f20722030c44307f900860cf806c801324ac004848b13fe0a5c03086310042023c39688be80c3122c09d4009801216d447281cb00fe127c04c891f124a13fc4958845101e21e42bd88f505b6024c48b89db0cbe1eec3e087c314361d3c3928a7316722cd41078a7d0daa1b3c04788bf03122d1412d80b501760182047c08f11a5024e47a849f0956240c3328ab70219002604c892b00fe16e408b8917064e22a424f891f124a13fc42288790af619843dd87c10f721f0c3e28a1b12ce28e450c87250d8e002404983e90916100c4ff8ba907fa02bc14b8903088622540b087d31726137c07d81d1039e14c42ab804107461d0c16f409391a60264495857b0cc223d40478093117d023e03f82a3029a13d42328467021e17e404741178d5a097c4694093923e22a40c7892509fe071c3dd407f91a601fc04c8925012601fc15382a506ca13d44b087b30c4a17dc01082a3013211b40a5846b0aca0a2c08f85b906c218b431a817f0ded024e31285f7054e0a941b284f512c21ecc04982a3022e171448b407f91a61bd448b8925013201fc087814d022e140c318868e822f22fc2bd891f125224ac33087bb1436080451084ff108a203c43c88f51516045c2408a7d029e16d447282db13b606245a2825b016a11ac4a083570379053e45f891f11521e240c783ed04ad045e49589290af619843dd8a1b123e2a2c45f82010f861c943e0896713fa28844e384ff108a203c43c826516ea045a0a6c1b10c6216b2087c9290132247c49284ff1256211440788790af611cc245848f09ea121447a8207122e197c3dd87c10f86286c51089fd12ce1c94545810f117e2d74132811791ca16d44548789031e0b5c0a78117060d043e50589250132247c47a8207125615ec32f87bb138e1f044b387c30e4a286c5458251029a13fc087857b0cbe1f0c39287c112ce081c422880f10f2053c2a9815f026e02bc0a2414f8c0215541d381b2829b13fc422880f10f215ec0c68b39050e04c40af83f107ea138416d83a1079223943aa85b50e922d140c188a880ff178c0a684f500fe18b4345414d92c205940a787b280ff07dc03f81f5029a1eca12fc4850b5908f60f8828c846b122c281813b96421a2427b850502761c9a114c01317b508160c78a3f038f286c51083eb15990716126864c811f0a940fb881d0c960a4a044c08f011221741858336837b0c1415f411d8bce06f206ccbb50805024e1b4809280ff147c1b780d9023a01fa0dec29f048207dc0cf822683672ce426c86d3073e24c20d7c8ab1652225a0d5c00f082506a6178868e82eb1f0c39287bb1436058421884e106fa121a004c57b059e05d40044197842a06a20c1c005036a0c442ad4117817a0a6c12c40998be2026446940ab8a160aca054c53f0011026601080990a26152c08b80a90a2616a431687cf0ba102a64048688813315ec2d485a70b8a02a427e86470c96145428b853b12561ecc04c81b10e6211cc24580af0ff2031447a8a6b08ae1cec27440999256239433387c112ce1ee43d98121117e22a449489250f660264422880f10f20a540f680ab036e0d4c3c983a9060a24ca054c0210af6152c0c08117117e2494494892b0a0e02a40cd84f504bd02a62bd892b0b5200842a58117117e199c3e08967115224943e781a704421a3c2b0814d08e6122c319862d0f6623d45ae80a91066060a054c7cf034e08840a680a90f65060e15b880f10f20e6c1b583c10602065c2ad414d849a19ca08bc1b1034a13d2054c1a704361f3c054811f022d052e229840309aa0ff2054c7cf0152069a091c00f0865047630582ba82030a740d34085802609c404240d986da18242e740ab830606d437140a984420a4203fc013023e11c2010c021091600241ca807f0b360bfa03fc591001306ac004401b854a251a004c0ab00122684010839505fa006c248807f067e0bfc1a387dd09ea1ff423980a9035e24fa054c2cf0af61f84401407f815600244d08021072a0bf400d8471023e13d415282ff0f3a0cfc2da868b0c5a071408e4009835608d40a682c10586005c055801b004211cc248848508e202a4091814b00fe102c173844f002e0b3c2bd85a9038e1a844a3804d0d36002414b85ff01b2041440086670f82259c11e84270452) (ReplayFast.packedGroup 6 0xeea0b4c4e90012035606a83a311cd03561d18a648147221c0b488f880bb194401d860f00b9005e211841d02aa005a040c42b0146020406a40ed849607ca06ac42b0ca62f244c240818856005c0408155146e1ad200bc2af01da0ffc00b849905f1028e329840101aa028c00b8985106e108a29cc5890cc10c2649281b704e909660c08258860b0c14184893282bb11e40ae45378d161a24152852a8a1f143c56644f3801a1a7225fc6510b4219e225ec64b059912e627f8a94885f0e6424e43a387b20f5c47b40658f761ee43e189c714721c9453680a109b20b3c03241d791ca225445486510ca624940eb89030c86027a1a3c3d91219058e0c789cd02c602d405e859e806309e445f8031134d079e2db827903cd097e28186270d1d08d635684f283eb144458941cf91ea07d448f41bd8b2e2f7a0bcc88114d222aa09dc013001e00443d840098276002206bc7f701ad02a62fa863a80771444593401b801e00ea004c01b0cae00244b94037938e28841d183ee803700240bc8037003608d201bc0370036231201bc0a90036002412f803707ae1a840e78662806f06f400d88c2805b00dc019802d1059096e16d858913b6096c0c082bb815e1cc20fcc967145d06b628881ac82cf1e94301411789e2068403640a992e200261d8800880bb164c288823a8013002425e84bf00ba01cc2178229037a12f425f834709721bc40088167001e1ce4027802f093e198c3dc8a3916a606f41a386630f72038c3dd8a39015214da02ec009097e12f432a842f037a0d1c25c86f1091a13f4306805c8013002408b871280130ec425c81f9118a07e411a8663037a14e400481f90d42230c1eb81cf8f721eec3bb82bb09fa073a2a0c589123107e60fc85f28a7f26d45cf453d8a02123229cc6550e2514de1eb8acc83f313d423381f88a63244447588db021a23e2294c42907fd1356306859b03d1018603084d48a4706743a644f98a9615ec0c089d489cf0c5c16644d5976611b219bc509066d134e0cf81e4899b1e9c301438d8afa160c46e428b85160e343474487832625b424344b18b12162c44c44ad85321aea225c2450fb20a7c10a829282cf12f425f8012827f059c09f844a83a313fc1a9818f03a112ae222827e894b11143364489813e0c2c321820c813f0c2c0db80e1013e0d4a1f0c59907c11216461878d1182232c46782db0e950f8630684888777065c149429587760efc2b7422d87c20a52115c22d045615c21b0c8f506c2240a234c1f70bce17420f9c1f30525119612587868077004c008803a889f146c28e803a841f1404107423b8aea08ec2b743b587720ed42b7443386162faa139ca4b04e62372218c8fb11ba246441788a084e709cc48c4427900e20f44388552807700fc01d84248837194c21a867c8833190431b822d048510560d0854688271a1431283690fe9102e175854487db0f5c51e43eb80ce069427843e197c6080a1e0c27f0cf10d161a2827e82bb057426e43b780c62f145a943b18cba08d40d7c6a9035e16b21d1c09904a50e5e39b894286db144c5cd4235846a23421b5c67700621a021b2c63f13e218e21b0ca7711290d5e5198894868f003c009834686ab003c00980110f5d0d1e00887be800f094c12a8189000d08d611a88d30c9e12f425f871306fd017e354805e868b16c42268ade811f2dd4047424f802e0064127433787c20c34572433184ea15442084307817a12041f842ff817a0fc211ac23511a102a632180a8804b160401241fb809607ea094c01502510bf62d3835485f71ab4501852b0ce10b662c08306804b009416c41298bda04a2174c2450da1088e035822282ff1a840bf414580d60512141c47505050b9e323873a85bf148429e419b8a2e066a09dc4ad0275036e28880da82a309140a842d7858612c2006c22500190b2e27f8a9e857f17c434442bb8eba2b32032c30100c90ace32087a907a9073e0e785f10ad507ae57b88e683cf068c1cb854905ce13e20e4c1a304f2168c0f581e7047e07220ffc3d709fe2dcc1eb84ff0dca257c16d857f03fe1d1c29685ff05950a76472828789fe0a0616d822e84f70e641c8864084e7161c45042659322094a12fc009046b234c34f89c2845f275c1f7420f917e239445484e913f108165b989ec83eb0b6c472414f801e053a084c0d104f6111408441d18a461e420e7c5fb091e1a2204cc0bd013107363748900833717f40cd854a83670ee41b9413b890a1a8c2b240a98a12142c36f81cd170a1032004c1b30276169c00480a9097a12b421786150be21a844a1894709ea123c10e8796837b1a8411a41b38276169c004857b0152127c25e84bf097212b42f886a11286251c27a848f043a0f5432f863d0f821ee44b38a390bfe1854378800f00e600440098bbd0f5d02a609d80a9001217c44a1894709ea08842a58647004d00ae4778231005504ee004801b027506be27a85f90e5104ee09d88d0822f178c08b41798d42181c2f181170d290226436808910a9053e00880130ef5053623985f28277002409d801b8be613d42fc801a814f1774053414b837a237209dc009029a04ec25684850ac904ee004814d0276052c2da8179093e12e42bd8235035e06cc32f87c30e4a022c3dc8a390f82259c3dd8a1b0eba232c3f38821119a233c46488c511861e340a78b391516))) (q (ReplayFast.packedGroup 6 0x21e32985b713dd0216456810d116101f6064803e80f7142459e4079862e0196172834a80bb0a5411d404b884a108418c8456807f01e403e807b001d00f62f186050b3a00f431c82410c6e035c28c892b0b9e0e1c15c806d16da019201ec59d0c0a14642f185d10b9e00f4042856f037e0b1c01f804b00d60714043404b8b3a178c28c86050ba2173c01e80850ade06fc04b83b5001e04c4163803f00d2019c08a834d010e1244209846d049a2c3201ec5e3007a01a446986250d1e04f42e3403d8bc618142ce80d70a32173c02582b90c76090411b86cd11ca1964481892b0ba201b43a885eb07160d9c1b1890d162e131448f868f0642003c1ef8539052e01743dc87c5037e021c51c86c7007a0a2c15a815902ae039c1ab404b81ae1964481892b0bc6146430289170b3a01940a688950096048c48185e30b9e24ac036875107120e1c4868b17069e0f7c3ef414d9256178c2e8814d0d1e085c3a8890d136a1e0a0a6c5e30b9e0e2c098c06d024711a446940659206019c032889501c2048c347853309ea23d458b8abc824701a4077406580ce01a4025866300ca1a3c077c62511a50196481891708e614cc27a88f5121a2c5c03240d78d5a167430280ef047e035c00783cd0bc618da06bc0ef048218142ce81310a32048c02e80d712ad04c62f283d10c6d048e07782410b3a181428c85e30a5617442e786370d22021c1c3862481df167430285e30c71035e19a834c814b05a4481836112b20d5a048c6110c1e003a042c519179501ce443889d11ae239c0dd88fa80b7146429a403981a210fc5e140358312000c15e825302621bba019c033006a09d2017c5370a5e125c153868c804b144c2f4801b8d1215141ca856a802b1a5c1df869880231aa400882a30d161a341cc89b1048a0054009806d14160294111401380ce051c1f1401185461a2c34683991362091414682190a6601b406b814702e60f8a007c6f70012218c0088013001e00fc012807300b6024432a801b035600e409184d50c1a0d5401d85790b1e1dec33287bb138e2884350802f170e19c4358847312ba1efa017c6a10b1e1c740c782530f7e0a5c28140258dee09c400488630072048c00d81ab0b0a004c008800f01de1dec33287bb029a0f7c37883d90f7e27dc1148657007e26742a78085093e2914387835507ca0f9c3e1872514361ce4017895b166e057423987ed004905360098011001e03bc58d877a81df0dfc077813b85461df2077c0110026003c07787bf0012218c1ec801b035600e40918585039208a423a89df059e197c3dd87ad027617a4289814d0a960dc403581a6829b17a42898b9881df004c008800f0c361dc2027c9c716b62b3200dc6f7009e1bc432b803902460044009800f007e09c4168822906fe03bc3df8a4500361c3c24f814d12b503be01c81230dee013c37882d10012198c3e187250452195c431847501de0ac426e8125893e25ca077c6f70012218c1ec803902460dfc02786f105a203bc33187bb138e08a423a83ef059e0fc451080130022003c39c802f04a600dc0c0814f024a05442e4854a82a314bc2fe85e9054e2bf2092c64b169103be5c3800f02a228142f18125027a06c2027c6f70072048c004886307be013c03980ef1365013e37b80130022003c01c81230012218c1ef8739009e00bc33187bb0f722b3449b8a390a12142c25389310dbe038c1984151802600440078b8702a208b4092806705422bf20c1c507157d03be32a84fd0022004c007803f00b602442ba813b0b2e14043bd405d8b3a0cca01cc18300ba0d5401c86a70ded00e637880110026003c01f803900ba0d542a482290f7e0f5c0ff844d0e1e1bdc004886308ea03ba0ffc05d06aa16c456f86f6830701741aa85b10022004c007803f0072152413884350762107c56f84ca80bb1bdc02e83270026004400780090c9e0f8435288630f9601cc37883df0616140c3588297170e07fc3bd857f09fe060c38784a503560d4c0c7826483070c9c106876b12ce060c34b41ff8d4a1ac432785a50be22b7c33c8689087a1114299849904fe090415940ef89421baa02ec0110026003c3df80ef0b320ec4431805d0ef601cc35481ff08e616b43b841ff87b20a1a077c6a901de0ec443180130022003c02e877b0f7e0b6c10f807309fe0f6411781ff08ea1bc43578228843f0f640088013001e00fc02d86510aea292427e8b870cf209f43bb870f0eb62efa077c0130022003c07783b10ed903be0098011001e01743bd81ab0b1a1efc16d832707b20724114821f08ea17fc1f7875b131e1bdc1f080ef00e507260088013001e17143b8405d8022004c0078327007e00e402e85a5057e2e1c0e485a50d5217c413182f7071e01ac20c42638a8a1534323867904c61a2a15fc55308e61aa415f45538022004c00787bf007e01741d8886307b201cc2d286a90be2154c2b0c645045e278c167854d030219ac34545538be2004c27e85070a8a04ec52d8b20891306dc07084890e6609d22a4c4470a9115462498b208a9316c452042258b86124c1128382877717c44a1421f86ca0eec10f44cf8ca6133a2a3c39504de1fdc1fd849c89d30d6c30085bc885721840048878825b057c09682b487770f5403582428747146c1608aac872f11cc352839683e7091435485ad05461a2c27b87f7027a) (q (ReplayFast.packedGroup 6 0x16c42cc85b30af6006c01587ff106a21a445b88a111f624640a5830b0ece1dac3b783ed138e28843a789670e6a02f41bd8ae1086202ac36a402b8d5200a42d68473001a16c42e283b101aa16642d9857b05b61c843ad875f0ec628e44af874f13c600b4044802b14de02140e9889c8057003450382db076216642d9857b0d5222e44518b1d15c217640b18377029d00a61d880d5001a16642d8801b1196231446084331199004e00685b304fe16c435480130cf6193c0eb4013801a16c42cc85b3003600a422880d50b8a230400988811196233427f809f112d00a600685b10b3216cc00d865d087a00940148ae911ee227c4448489120d00a646283df008d009635480290a05004e03988b0801b004c354800d0ce2017c33c867700560244354805f0cee19e40098025001a19c42d685e30bb209fc21c88d300361aa434b860d04e61212048c0130d520034338805f0cf212ac33b405f8d5200342d6805e80271aa400685ad0026017e32788d2803f02b401f40138d5200342d688d30d52017c00686710b5a00943468505052e17dc2f1801b00261a9c00f4047918a232c46688c9118e23042508432803f100c27587e515c50056389810d12e5004e05c81690d52006c34b860d0eba19144f181791185003601286a9001a18ac58780250bf214cc27d8047003e234a006c0250bf214cc27d800d003e234c01285e30bf214cc00d84fb001a007c07786a900be02e40b486970c1a1d7456687670fa2127c4e1400d81de004c3548679008e0d140778047002a00942fc85e3001a13dc2ec80b9003609cc2998713090a04f4277828f02fa080a023c0250bc6006c07780130d5219dc2fc853308e602441e08439008d024635486770cf200ae226827e802b03bc00986a90cf2009427b8143027a17e427a84fb04fe19dc33c843916aa03fc015864b002a11941268aad007e0c6c1b2860d012213140ab40479152247c47a892914a6083a015c02b0a361932015c64d0a3a1b0c01f40158c96093c06b83bd0ade08cc07840138d5219dc01285f90a6613d400d85e309f6003423984f70bee004452487f311a602e400a816908a2004c1ba864b048e092401f802b0746139a015c75d0c8a1c1c39a89d10e122324462802b0e42011c1678301097905de1a388f480271fdc00981770c9903be01284f7027a00343278649051e234a012c1af0ca6194432786a90d1211cc00d80ef00d6123c24c839101aa1064012891f11ea0a7449240ef835e193c35480ef0d1506be35486890d16052433b81af00da087432084ed056611041d8814e835f1aa40a4806b092a12641c88419003e2924156401b8d5216942f881af0036191c33c86890d16052410e806d072a0e4439581df0831006e2f885a50d52006a0d7c5f10b4a1aa432081af0be2169435486410c8e19dc344868b09da09ec0a482b300da0d0c110872a835f0e4c2b541ab85da152a0b9c81d08d20ee416b41658d1a10bc345415d9632002445f415985d6152a0a8c2ab0a5d053e3448b2d0d150536288878e828f090c31d4131848e092401f4115822a0aa4155852f026104563518114826314ac1c141238a8e1a3a08ac68b0d1a17f4295410d896612d400740f9818223aa073c24d007d035e19084af14510296304860b001d02662c086d516c62712043c2450525011e20684110942206a018c0cf02920ffa014c6250d5212642d640258b6e011c45f802511ea1104354836a804b16dc02388bf004a245c014827d0062225421a890301c2234c1db81af162d00a61d8841b0b6e011c45f8025162e00a2023c5b704f2106c48186a9097e2bac3408679124a225422084470c8e05a41d881e7162e247c27f85aa80530ec42db88bf004a00a43548aea8053243448b847507d2035a012c6ab088e0daa00fc6a9035e004423980290b66021c06a810d003e23e4073827d15d612fc46d89110a622b243b3890f0f5a0094489401f821a06bc23980110052021c2d981cb022a11cc0d7801101aa007c4588261110d007e0d7801101aa11cc00f887f116603843c18161117e1d9c3b7876915be1c3437e878108a203e426d83270246011c45d86cf0eb2117c1bc835b0791007e0d780d508e6197455c801f1112212440c80a506d61144091889102622234280870713a22dd404c413185fa17c427e856081331404383822f0eee274438582dd0e460fc418384630132044412984ad0e09048e2f186070d1618dc1e78624822b04340d78473002200a404380d50b6609f4575805f097e193c4728903124a29bc5648767123e1eb40128928821b06bc23980110052021c06a85b3039622bc474810d00be193c47a410d91ce23ac42c8829110a07ac51981610ece1dbc3b4836b0e1a1bf43c0845102ca03e40ad84db064e02c402386cb0dfe1b74088839d08c1021e05c88f50172021c06b408f938e023c54e85d9130200da047ca1b138e023a073c8b511f22ad444540d7921a0f6440240c98986003a014c1af005223ac47484a1012f23d405c88e68053127c4e1849f035e004458b890d122e22fc1ec8087112a00a459540878ca61fa2014c76313c61bf448b808708e62254024806301ba04bc5348181052e1a2c27b8147027a176404388e50ca616cc2f88679123e0d044928097063e03240ee802906c903260f2862b0ae1025e32580ad089d) (ReplayFast.packedGroup 6 0x2aaa0c6c01503190706019873e837f00cc00a81e2837700cc00a81d4836b005401982d8812b005404a41af80662da20d5c0331689069e00a8b46834300cc00a82d4833700cc00a81c0832300cc36f418780661ae20c1c033128105f60198015126105ee01980150dc105e600a80330db905de01980150d7905c601980150dad01c6019801500e1058e00a86ba82bb005436c4157802a1b520aac0150da5053e00a8a7c829700544b44125802a2592090c4b1167e2282085c2a306a20592062c5b50695022e098844301a2052a01cc0d309ed00c621f86a3044a124c2e1803907fa00c42bb82ac804b0c6421b80248067003442089e7006501be5bd81a10a65015628b85150241014e0ae88b4802b00540a7405181fa100c17a82ed05e2031200ac66300a2005443c87c30e4a04940454015802a21e2028c851144a01bc02a805100a61c9443c842b0cae195442e810b02aa055c351853682af2194250808a82ab0f7c165886900de015402880530bc2109c0c18662829f003443a414b85ca10020a1cbb9036a28bc1d483108017002c26e413d85ca084420041238c0202fa049c2f104de02bc4ec83f48097196402540278126185c013409381261a22090c0890801046e026864c821b01ac1cc84188213146c28e803e81ff149432e88470afa00f449240fd8a660aa407e40c78a2e031a07ec49b0a6614bc0d280fd04de192c0d5813081fb14cc0d2849b0a5e0fec07f401b8036091407e853309161a0c0d2812304de03fe2a5819b018d03f62f881b081f30c6428886590b2a15d40bd8aac81e3003445e40ef8a3a1932074c6a113e9019618a806481931304064405d871a1502012c6590ea61074075802500b9039e120832481af136426e83810ab102ee3568550808b0b6c2c48643137e29cc0c7819103122d143658a7d070a0e041fa83390176011206ac171034d031e28a803e813f009c279835e8123062404f8bd88057233c00680c705a2231400488c707be234435183d30122043430a80d51196035c015889681af16d452b40d58b4e2cc2048c09112e2230c3e688cc818f0b44460800d11a2002446388cf118a0f7c0638493070617c446585010b1224ba063c00d11a2031c065c6550029031e46188c10012231c46788cd0a0e160c38e40c5826209ba05cc2e10e8a0f22056c5890a7225b435f40ab816a095a04fc643038d026628d851d0ff101ce2038072812f141c274405b8c0a016a048c493046900fe065803e811f046c01f4089818e00fa042c0c5007d0206090803e80e7209c2078a6f01c2220a02fc3d70fad013612580e680871a3c2a6829704b100b629982150f3d00ae2c58302805313fc2c08b40804f1a3424d8572804b03a437640118c96091c008401b8c4214cc2fe8728802713043098a788023092418e8aac801b00440148025118a004401283b1118e004400685b3003616c4026802700520424009849f004a1aa425088d3119225f42498566802300ac00883b1001a16c42d9801b11da2354474889b09fe025c18583530f2a230c38485c501f100ae008800d0b3223bc01285b111be006c01385b3009a00a4084805e805300ac013c011001a1664354802700521ac44774029804e1aa43588011001a16c42d9801b11da235444d888509fe027c04b4027802200a400685b10b3216cc2bd80270086009446a889b11de22140c3823109fe00b2021c00d0b62166402188df00bf01cc4924043804e0044014800d0b6216cc2bd84ff0086235444d8885030e08c40164043801a16642d8801b0102009c27f80290b66010c44c889d09c621f2021c00d0b3216c400d8081004e13fc01481b70086235c44180e1047209d2021c00d0b62166400d8081004e13fc021887f013e22c2021c00d004e13fc014857b031e22040db802d80861b22013c011001a16c42cc85b30036228446e891911da2234040848911f50046008864f001a16cc00d802d03e6004c24f8026805b00b4008805f00e702e4014800d0b3215ec00d8013093e25f451d85ff0eba231410288cc80bf00b4008864f005200342cc801b0d520e5c34b86070eba0a04465402d802200342d888c1001a16c405c88d7076223642d9801b0b8a07cc46d84a10025004600685b111ca00b400888d2808f1714469402d801a1664492801b123e00342d982db00362042014c3b10052035405c8176805300941d8800d0b6216cc02685990af6006c01484450056231408483df0026241446c889f1166241c20481d080571114006801b0d52194c267867b0026127c4c2841d01fa0ffc2008499067d00a6354800d0b62166400d85b3004a0ec401488c50d62020200bc41d0846005c0aa82af080100a632183df11b2227c444809f120d004e0068599002602e4492800d0b66004c05c85b10036234c01281cf1021004e00685b1002600944608013004a006c4658013004a23140098025001a1664466800d0b660ec4009802500520c2c27f8353113e0f7c219402980520f7c46340298f2a1c245374013801a16641d885b10b6615ec00d80d50026239c47688d5113623bc40681b7061607e43b540138d5200a42d68473001a16c41d880d5002603cc2cc85b30af6006c01588250fd6237445688d71132215446f81d309fe27ec16e818f15c20ecc12b808f016a1c5404c402b8d5200a42d68473001a)))) (q (q (ReplayFast.packedGroup 6 0x70c01d8083045618ec0bfc33b165d03be10b80810d1e14542058624815316a405580a90232020428a81e70a8a045c1ca8222815316a410f817f0432080c0f38373036601b41d6824101510376310868b04061892055c51713c1026628a82ed0a8902162888597082901560558224809719640d8824501de193410c82030a3601b404081f100aa021404c81530095018e06e806282a707fc0fd800e824f054c09341578886284a0a5c51d102503c60af803281571a8405580eb001a140a055c0ab0c2a184c0a5800f01ee2be422440ab8d4202ac24f8a79030502ae35080ab15f21a5a055c6a10d2e04fc116847507b20fa4350812d0bb219544a18947011a05245648231020a0e4431b85b5046a055c05580f08297041c280814b174208b20a5c13f045a11d41ef81070a02052c293822e82971834046822d080e060c3b38b05061a0f7c20784a70f2217fc280812d0296155a11ac6a10bb21a2c15182268107187c01d83af037a16441f5808280a703a4004822d00a60f64457861b1155014e07888b900a622dc2be86610f761eb445d405380a622aa119c5070c0226e2029c8b90a4a03c42e286a10776186c45a816508e622bc45880530cc614fc187830b00be1f0c186872501721362012c59b004900162c0800480231924008423188b21272114c45906e9049e22c812683d711bc0f5422388d607aa10fc46d03d5020604081ea843312440f5421788ce07aa08cc11903d5047e08f81ea840f122c0f54203891e07aa0ffc4bb03d507ee25b81ea82870dbc0f5403586d207aa002c005028500060008034806f00dc4e541dd83ba132208bc5a9022d014607e805081730df405c418b8afa12e2086c3910219008e011818a83e301ac2254065885201920d6c60d0359078624c8bce81db092c076405d864e017207fc0ff044900f6004803c837b14440de41dd908e08920bfc47103d50036006817e825700340954183801a060a0e6c00d098d012e006804a838300345cb403d801a00f20dac00d0399062600685ee82e700341424157801a229a09fc00d122904b6006880a820f00344934105801a238a081c00d08a903de006890081d7003447940d7801a224a061c00d0cb502360068922810f003448e400787ce0f644ca818903821c7c07b815f02c2001a004c5e3128e1a8459080870bc607fc303800902920ab410e82170186105c28f8a2d08fd021e2f186a10c0e1a2c10182f080ab0a7c0f8808680372254112880f0036247c02a88bf011e1eec51087990692023405780cf03ba095c15e825509ee22a40c0829705361fec34781eb0a66087c10c892903da140456683e70382088c0ab85db0b7d023644a808f174e04a4046408f8cc60892046c895174e14cc1038405059e11cc2168ba50036247c11285c5122e203c3e18725011a19240268229162a0b94160892901d6239420e80ad093e132c1cd80d6811b1f1436387c30e4a1eec5108a15112a2e9c2998207085a2e940f58405059e11cc02a88bf0036247c11285c5122e203c1f4808f056e0b14172817311ca24a42c480ad0a02176c4978b41006a0f9c0e081910e3e055c088808d0536057c0968bad0db5023e44a8ba701da1014167849b0932015400d85c5021e0be400f89ad011e24940fd881080ab1c6406881450a65006e2e280550546006a02ac225085a22fc33187bb1442040c0578b9d00a9040e00685f1036a17142168ba7080a126424d82ed009a03b408782e7003e023c09f8107020a040c0f0811680ab02bc067852f0d1e0fec02a84f90a8908b600481ea8237046c0e186fa8453192c02682c31039089e00688d0818f031c0284225801a24aa111c35d06b2011210fc2a503ee086210dc2970c5a26a210cc241044d04ce5c984dd029e04cc14d825483e71df40f985a9052e2bc2028c40300a20bd42a181a8842b0554144416b8a4205aa0acc64b026209740ac4211874205c2107c6a10215083606887a083d724340f580e9120d081634782970e5907ae48682050a0e231c006890b0d42059447b861b03d50816463890d03fe2422101c69712f225420ffc6070d42178c4a386970c4a0a9c32389790a6905c625481710ef107e615c863a81db126c07641f38d4217c44a385ad072a18920f5c48d11d1018624f8b1708a601820d6c6550359077e169852c826f0a6c09b41b58886077a0bfc1b511a1030e061817e836b185c2f941658cae2a5c0648698821719c400489b1054609144a381650d0e042c3fb8277032d04ae47983d90f59010e20180af00850446251817c81570cdc27f8beb031e2b3437286450eee08bc187871512be278c3ad82dd01560c1c0da409d813a04ac08841e78a2a0b0c2a241e3848e0c4a094c49b09ed03b624c85330916189409480ec83bf0bcc02a8a3083bb063c4e98bd082031f3c080417782ee1332037c5af093614bc03741d781a6051e27b868e8107020c30981468347068c5f640ef848e03ba0eac6831062135a0e9c68f044e14ca0e8c51b09cd019e03380a9043613c20e7c5a716f5072628a8517010904862bd84d30241060e48a890112561284004890a808b060c0a7403382f2053a00ac033002a011206bc033002a035a01ac0150069062e00a80330315071e0198015060900de00a8033006d001e019800680b3005402c41138066005408941c58066) (q (ReplayFast.packedGroup 6 0x2dc171814e809b198c3dc8a39124a23940608902809300c448b403f800e00042f8820700531a3c31282f50409009e46980010b2217c404c8ac301b6003c312804d0d1e14cc07680850201001e00788be8003000401382268003009c46580010012009c00780290062000402988c9006a198c3dd8a21135e1f143638a21069223342be822d07ca1a842818297132a063c00340358eba26ca014c0e90001009e30d8000803303c42708479006500064698001001e00c445f8225122e023c00c81e10852006c31280f3004e00d423985330936256c09e8029009a2c2c4944035844a006400081e10c4a10a45d4868f07fe051c16782e50bb201f40a5806a805310a43e286c70f76288450d8225123e203c24f84a3126a24942be8069040200a40be850d0f5a001c14d8154804f00d401f4019801e00c448f808f0f861c9450c87b914721eec3868a21122e22fc00089030032016c49480ad120602841ef880f064e0d5c2218027069211cc515804902be0e7c10a837908bd016e1ef8051923e00f62808acc8033240c0188917101e003c45f83e9040e006401e889502c203841a4815b00a100fe214800f040e00f45d4803f07fd00f6221815707fe18940678146806b081c2f1868f00ca189200cc207001e127c10f8119028e0a9431282ef00c100064698001001e00c400c88bf0036016c49485e31252089448b88e502c2198c3e18725002e1eec510891f101e0d2401e892509fe01a402e86630f76286c079817d0e8205542ef80b708f200d4039403d8c0a196428c803d02da05ac08d405b8062000400d8019001e016c45f406988ee05d202dc225122e198c3dd8a1b11ca247c2c4820102c21f0c39280171442203c02d805d82f204ca02dc225123e140448b86630f721ddc3dd8a1b11ca162410081610f861c9400b880f08ba116c56b83c702fa055405b8136806b01740ef40198002003c01883e9040e006424f81ff02a600d449488bf044a203c00d891f122e2394331895b02c216243dd87c314361c941008051175a04d433f4035840e07f40dc85e3006a19a2028c4dd1726050a00cc051043e088c216813901b1000646980310002081c2998019044a245c47289030cc61ee451c80c1124a181428c84688033000410380190449000601880010bc61a3c31282a7044a019433187b91472245c4728903015a03041ef89250c0a016c0b5806906ae2ed4044840280d3147c1b385ce80cb00d40f580458102047c0524001844a24a448f88e5120614042c48acf1252003c45f80310cc61eec50d891f11ca16241008903122e203c3e187250f7228e451083e900ca051c14b862506ee095405783ff0806040c5da80f30446000424f8baf175a026c0224065823200b420183fd019e040a018c493008e170c1c186a309ee0504018843b148d00c602386a3160e02ec0188065008e1714007849307760e0c2e185050bee232c2ec840307e60b3c03b8ae3090e1954466406581ee041406b80e1045a041c1ef80d501960232013c02702ae07543344051976e088a01fc1390059006648f88e5120624a42c483df0605005e1e284a309bd003e38b872f0e2e003c00c8945001f1c5c00b800f011608340598051032e00e63cf88d2801f00e4007807e8073003c00b8529002e003c028825f13fe0ffc20182e5067a04c4137826b02e606540ed81e901861cf2016c1eb143e087a007c0170072075c46983fb040e034c0f0806d08520914076802d047a062401f85b5062a01941e58229001e0b345868647083900e60da866311a60bec0eb820707f20fec24c8473002e0914076802d007e06242da80390186193416480c507861f0c3928917009302b426c403980f2058c1e58228803301a446940178e2e00e4299801701a205144694017807203f424c8533003201241fb83fb05f2027c1608649002d012601c804900ff01fc469409f84de0664051407f81fa126429980ed018d012646980af007206d4249820701fa04a4024853308e60914076819d005a027c01f81d3056e01fc090891700e6139444a40738cc61f0c50c86e70e4a128c472891f112a24940b08ad701ea03ec06f832d024a18a200cc03901fa1264299807307f60be400c80c711a5028e051826e818f09143ec80a3833e0732039c1b5007211cc249820700e6040c0248401013e234a039c6630f721f0c51c8725122e02b405183df00e502b62508902813f0914084864d025214cc24980ed033a00b401f81890b3a07942b6856903f20b3201cc9450e2e01440da868f0bb2247c4728929015a0b3c01c406b923e121c49240398072100a034c09f0d0a14cc122811d005a0622028c5f101fa06a402880c70d1e01a403582670abd06e6052847e836b1c5c11241b38b2215aa0b1c2e503a1050e24181630ee9020608c814305be02020a1c1430a3e173a0d6c1b9035a14240c341ad8372071c2aa4055844e171402a419d84260a320bfc2cf02990356283830b17c101561128055010e00ec006c00d0ef900ee083803b011a141c112822d00aa1a840b28067827e03ac23a83d9011a03dc0c181b5045e0cdc3c08ae505060c2c18780b8807701540438511044a19542ec819d0b222d2c0d6860d0a8a00ec03383af02fd019e033863b03b203520cec055010e08942ec8083837a144432a8591169606b43068545033a) (ReplayFast.packedGroup 6 0x2a00ac6630f861c943dc8a390f761c343f7816911ce143c25080a100ae136422f80e3073e0d740c8817c8023000c006847307750036001800900061a8400688cb000608b4000801111e2198c1ec87bb159a03a43ae401185f6002c00186630f7608b41ec803c801b19c4151824513d22d9427b400b8002198c3dc8a391186000447580030d4208b40858165110a1e0c4734003844a0044001800b0a260034023800111ea245c45f83d90cc611d43dd89c714420fbc167801d06da06042d385a904a6086c0244011844a000c00586f9001a178c2dd8047000223d448b88a907b2198c23a87bb0f821f0c4e389670e4a0fbc167801d029a0db40c089250af6169c0db88e513360cac197855d002a1362005c00d0006011c000800b044a16ec40788f5122e247c45f808f07b21b0423a80ff0f7602f405a803713be06ec14c82dd00b2053c0e28a9480170894469800d0006178c0238001054606c41228473001623d448b83d912b629ac44a80af0e621e840cb828c8017000c2f181b108e60914151800d0b76011c000880f11ea245c48f83d9015a128c07f866313be29ac50080170f861f1416e80af124a1c94363873104d6002c0c0818b00b2082c01c8161032e09dc44a400d91a6000c2f180110006178c0228625052207dc006868e802b0eac0bb401184060192006c21900d9000e0018224800b0f644e3805a8007000c00285f1008e000447a8929122e0f6423a86630f761eb44e3892502fe0fba001c92911a6000c2838643002a00142f8800d0cc61eec4e38a21124a22fc32185f1158605340c082cf04a62eec1f7400d836211cc10c820314d600340364003802a001402389170cc61eec5108011004222fc1d9806111a6101c49286630f7224dc3e089670f7628844078025004e22a42c2830915c202fc300817d02f606840d386f312b6000c0724027808617c405485a9015603bc013868f051e0864101864b022d009e14b868504a600b45994025924a127c01288a90b0a02fc1d58170804b17c40544021800a00842f888d3048a0a8c0d88217051d008646980050be2091415181b1015211cc10c820300da06943988269012605cc16781c90a95004633187bb144200142f8800115861644288814d03020b3c00888bf04a60a5c34784730432080c02f8117120603e43e48a5a802306f4030801103e9005600088f4800b0894331800111ea247c49485010f761ef4002400b82be002c0bc8754800b1f0c39287bb000223d40238917123e24a4407804d1672001445f8015124a15f450d803f0a0202440354015800a22fc023800111ea245c02687bb123e00a402887c30e4a2ce450c87c10e9e1eec51089c71436203c00a88e5004a22540b0812f02262e4c0cd40058002011c48b804d1252009c492805d11a6101c3dd8a1b11ea247c2be8a8b04a21f0c3928b390f8a1b1c3e089670a02203c002823314e6096c2ee806f01e201a2002c4070f76286c47a891f0afa2a2c3e1872516721f044b387990a02203c0258161112a008445480a7029e05e438d87490c0200143d581ef074a1702025c7bb143623d448f857d151609443e1872516721f1436387c112ce140440784df00c601a40918214804f0004023804b004d0146028892880c31234481404d923e0184492857d0f76288450d800111ea24a4280880f009a22fc04883b3007e01ae0d58acc809b24a4030805d009a01ac469406f87ba0f6c3e089670f76286c0a781bf0e9206ac4c5800480d7247c49287c112ce1eec2808047122e000447a880f00d6225401081dd11520e9c0db817d007206bc0f6818502dd008612282a304ee1e841748269019a080c010406b84a2101c47a891f124a15f40b080630f76286c54587c50d8e1f044b387c3101e01ac0348155039602540ee40638f8a1b1c3dd8a1b00c501ae0b08725090208442704069831a0574380404d9252013448f40638bba08244c4405d8002017448f4061893e1f0c50c87c10e9e1eec51089c71436000447a8047122e247c4948501101e018432c8acd00d222fc1d9801511ca0c64012842500c62252034c0470002012e02588d280c3000448f892900bb14043dd81691599016e38683f1013a118a026c501157d00fe545803e8097012c15184f70232282a024c5e90ba2173c3e787d50039010e31080dd043214ba01fc201029d00c61ec847d05fd00a6000802791ea247c481853d1251006e1cf83a10a7d005e32c851900e9003e1ec847a801b069415d40078f76232c0c988cc80030004003800d044a001e0038001001e0eec3be85f10a6608840e7400f8062001c000800f002e195c35083bb0efa004c2998499043a0f5431e8615019225ca007c0070062003c33187b91472006c464822d1182231406088cc803700042888007002e1a8406d81b2802f17c4000400f8c36001e4698007000217c4007801705e628c42d381cf0c96145c33187bb1442010c0378100802f00fc00380270092013433187c10f86259c50c8725101e2394492801b0b06058400b802900b605ec03881670359016e05880df01e900a60008027000e00fc024804d003617c402d895b08e600a202dc027124a001c01f8049009a198c3e1872511ca006c2c1880f0f8a1b1c50c87c112ce1eec2838161002e288403d87ad02f20f9c22d812515ae156c1e3832d01f6))) (q (ReplayFast.packedGroup 4 0x15ec27886410a9a14541e98a5a801f001c00180090d420004475802f005500164908475138e267c1ec850d0a1e06440c3870302220012003c007001e04fc043800101d6000c0058053045a005c004803b020e004c3bf808d08ea0f641a084ff025a1b943228011045e1e6c4f182dd012e0d2410a80188027003c0018009020e005c116800102560232008c0bd0536272a007c0030012000400b800f02d200d2007c00d0005001e0018009000608b40038107038201540058053000203ac1ec8087025a004404687770dca1d6c391879b0062003c04b83490065001e001800900060b44008875d000205a42e28acd000d004606580028017000c005800d8d420592005c00b01ee0bec0c1800b05f604fc001822d000203ac23a83d90dd6035c11380030002083a005c0030012198c01080250006006c32b822d00160f64008800d0f76271c1f783f1059e02bc00e86a10efa0eec2f8801303460aac1788159021a19342d3853b0a2a0c8c1368173021e007c0938424804b000c00681150be2020a00ec1e302a2148a00dc021003a000c116800b07b2004400685250cc61eec3dc87c3138e28e439283ef118a128405082830652010400d80b88043003409d8002803b005c001800b001a045448988f90f9a244200bc0e90005002e001800d022a) (q (ReplayFast.packedGroup 3 0x34046850700cd002e0018005000e1a840178226800b001c001877d0776052423982970be2002400b800b00a608b4000800f09a208c433183770ec21eec3dc800d144228e40b4801107662d7400287ad04a607cc47f88a501420c340114011802a23c2007c00f0022001c00183bb08e61df414b85f100121a840058053045a004c3dd86650af6160c2c2801912262384452852b07a6039a00cc3d90a0e08bc32282cf13c62bc2009c00f000608b41ec8007077611cc3be82970be2002c0298a2104a606040274011800608b41ec80070efa0eec0a484730be21a8400b800b00022444017852b12aa088402787bb0cca) (ReplayFast.packedGroup 0 0x70a4a000c1168001000a0024083800b01d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115163 : (runProg 6 (evenMask 217) (s2115163,get4 s2115163 0) p2115163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h25 h27 h28 h31 h32 h44 h58 h59 h61 h62 h64 h91 h105 h120 h122 h125 h126
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u32 (R u31 (R u27 Z1535 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1539 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1540 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1541 27) 31) 32)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115163 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1051 u69 69),(R (R Z2167 u105 105) u122 122),Z2818⟩,⟨⟨(R u71 Z312 71),(R Z4018 u29 29),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1423 u91 91) u96 96),Z2342,(R Z3104 u122 122)⟩,⟨⟨Z569,Z4129,Z569,Z569⟩,Z1746,(R u57 Z2493 57),Z3443⟩,⟨Z845,(R u6 Z1921 6),Z2651,Z3760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3951 u29 29),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),(R Z2219 u105 105),Z2850⟩,⟨⟨(R Z391 u25 25),Z4041,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1513,Z2383,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z625,Z4153,Z625,Z625⟩,Z1794,(R u121 Z2532 121),Z3550⟩,⟨Z884,(R u7 Z1967 7),Z2682,Z3821⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u120 Z1202 120),Z2263,(R u120 Z2911 120)⟩,⟨⟨Z443,(R Z4078 u29 29),Z443,Z443⟩,(R u65 Z1670 65),Z2425,Z3333⟩,⟨(R u70 Z673 70),Z1833,Z2583,Z3623⟩,⟨Z931,Z2005,(R Z2726 u61 61),Z3862⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3997,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1303,Z2298,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z484 27),Z4108,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1716,(R (R Z2461 u44 44) u64 64),Z3385⟩,⟨(R u32 Z758 32),Z1880,Z2623,Z3713⟩,⟨Z997,(R u57 Z2078 57),(R u120 Z2780 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1069 6),Z2181,(R u120 Z2835 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4023,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1460,Z2360,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z577,Z4135,Z577,Z577⟩,Z1752,(R u57 Z2502 57),Z3456⟩,⟨Z854,(R u70 Z1938 70),Z2661,Z3776⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3957,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1139 71),Z2251,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z405 65),(R Z4047 u63 63),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u126 Z1525 126),(R (R Z2408 u15 15) u63 63),(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z631 u69 69),(R Z4161 u63 63),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1800,Z2557,Z3569⟩,⟨Z894,(R u7 Z1977 7),(R u120 Z2686 120),Z3830⟩⟩,⟨⟨⟨Z164,Z3979,Z164,Z164⟩,(R u121 Z1252 121),Z2267,(R u121 Z2938 121)⟩,⟨⟨Z454,(R Z4082 u29 29),Z454,Z454⟩,(R u65 Z1682 65),Z2431,Z3341⟩,⟨(R u70 Z679 70),Z1840,(R Z2591 u122 122),Z3642⟩,⟨(R Z950 u91 91),(R Z2034 u56 56),Z2732,Z3868⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4001,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1317 u122 122),Z2317,Z3085⟩,⟨⟨Z504,Z4114,Z504,Z504⟩,Z1724,Z2467,Z3410⟩,⟨Z792,Z1886,Z2638,Z3719⟩,⟨Z1002,Z2117,(R u126 Z2784 126),(R Z3912 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3938 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1077 6),(R (R Z2194 u44 44) u59 59),(R u120 Z2839 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4027,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1478 u95 95) u125 125),(R u126 Z2365 126),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R (R (R Z601 u5 5) u15 15) u29 29),Z4141,(R (R (R Z601 u5 5) u15 15) u29 29),(R (R (R Z601 u5 5) u15 15) u29 29)⟩,Z1768,(R u121 Z2516 121),Z3501⟩,⟨Z863,(R u70 Z1946 70),(R u120 Z2674 120),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3962,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),Z2255,(R u120 Z2896 120)⟩,⟨⟨Z424,Z4053,Z424,Z424⟩,(R u32 (R u31 Z1590 31) 32),Z2414,Z3317⟩,⟨(R u6 Z650 6),(R Z1820 u44 44),(R Z2565 u58 58),Z3577⟩,⟨Z898,(R u71 Z1993 71),(R u120 Z2690 120),Z3839⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3987 u29 29),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1269,Z2271,(R u121 Z3027 121)⟩,⟨⟨Z463,(R Z4087 u29 29),Z463,Z463⟩,Z1695,Z2435,Z3372⟩,⟨(R u71 Z723 71),Z1849,Z2610,Z3658⟩,⟨Z963,(R u120 Z2051 120),(R Z2748 u125 125),Z3897⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z4005,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,(R Z1321 u122 122),(R (R Z2328 u105 105) u125 125),Z3095⟩,⟨⟨(R Z526 u91 91),Z4118,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1731,Z2480,Z3417⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),Z2642,Z3735⟩,⟨Z1032,(R (R Z2140 u44 44) u58 58),(R u126 (R u120 Z2790 120) 126),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3943,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),Z2215,Z2845⟩,⟨⟨Z368,Z4036,Z368,Z368⟩,(R u32 Z1492 32),(R u126 Z2372 126),(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,Z1780,(R u121 Z2525 121),Z3515⟩,⟨Z876,(R u70 Z1951 70),(R u120 Z2678 120),Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1174 32),Z2259,(R u120 Z2907 120)⟩,⟨⟨Z434,Z4057,Z434,Z434⟩,(R u1 Z1644 1),Z2420,Z3321⟩,⟨(R u70 Z664 70),(R Z1825 u44 44),Z2570,Z3613⟩,⟨(R u27 Z913 27),(R u71 Z2000 71),Z2697,Z3858⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3993,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1295 u28 28) u58 58),Z2276,(R u121 Z3039 121)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,Z1704,(R (R Z2456 u44 44) u64 64),Z3378⟩,⟨Z739,Z1860,Z2617,Z3691⟩,⟨Z978,(R u57 Z2070 57),Z2753,Z3902⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4013 u63 63),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1416,Z2333,(R Z3100 u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4124,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1742,Z2486,Z3436⟩,⟨(R u65 Z830 65),(R u6 Z1909 6),Z2646,Z3754⟩,⟨Z1041,Z2156,(R u126 (R u120 Z2794 120) 126),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3927,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),(R (R Z2168 u105 105) u122 122),(R (R (R Z2830 u23 23) u56 56) u63 63)⟩,⟨⟨(R u71 Z313 71),Z4020,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1424 u91 91) u96 96),(R Z2354 u62 62),(R u126 Z3198 126)⟩,⟨⟨Z574,(R Z4131 u63 63),Z574,Z574⟩,Z1748,(R u57 Z2496 57),Z3445⟩,⟨Z847,(R u6 Z1923 6),Z2655,Z3762⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3952 u29 29),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),(R Z2220 u105 105),Z2858⟩,⟨⟨(R u65 Z396 65),Z4042,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u126 Z1514 126),Z2384,(R u126 Z3293 126)⟩,⟨⟨(R Z627 u69 69),Z4155,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1795,Z2537,Z3563⟩,⟨Z886,(R u7 Z1968 7),Z2683,Z3823⟩⟩,⟨⟨⟨Z161,Z3974,Z161,Z161⟩,(R Z1210 u96 96),Z2264,(R u57 Z2926 57)⟩,⟨⟨Z446,(R Z4079 u29 29),Z446,Z446⟩,(R u65 Z1673 65),Z2427,Z3335⟩,⟨(R u70 Z674 70),Z1836,Z2586,Z3632⟩,⟨(R Z945 u91 91),Z2011,Z2727,Z3863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3998,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1306,(R Z2299 u61 61),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z490 27),Z4110,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1718,Z2462,Z3386⟩,⟨Z772,Z1881,Z2629,Z3715⟩,⟨Z998,(R u57 Z2080 57),(R u126 (R u120 Z2781 120) 126),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1073 6),Z2188,(R u120 Z2836 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4024,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1462,(R u126 Z2361 126),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z578,Z4137,Z578,Z578⟩,Z1754,(R u57 Z2503 57),Z3477⟩,⟨Z856,(R u70 Z1940 70),Z2662,Z3780⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3958,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1142 71),Z2252,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z408 65),(R Z4049 u29 29),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u126 Z1526 126),Z2409,(R u126 Z3302 126)⟩,⟨⟨(R u6 Z638 6),(R Z4166 u63 63),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1803,Z2560,Z3570⟩,⟨Z895,(R u7 Z1978 7),Z2687,Z3833⟩⟩,⟨⟨⟨Z187,Z3980,Z187,Z187⟩,(R u121 Z1260 121),Z2268,(R u121 Z2943 121)⟩,⟨⟨Z457,(R Z4083 u29 29),Z457,Z457⟩,(R u65 Z1685 65),Z2432,Z3351⟩,⟨(R u71 Z714 71),Z1846,(R Z2592 u122 122),Z3644⟩,⟨Z951,(R u120 Z2043 120),Z2742,Z3875⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4002,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1318 u122 122),(R (R Z2323 u105 105) u125 125),Z3086⟩,⟨⟨Z507,Z4115,Z507,Z507⟩,Z1725,Z2470,Z3412⟩,⟨(R u1 Z795 1),Z1889,Z2639,Z3721⟩,⟨Z1003,Z2126,Z2785,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3940,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1086 70),(R (R Z2195 u44 44) u59 59),(R u120 Z2840 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4029,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1479 u125 125),(R u126 Z2367 126),Z3243⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u29 29),Z4142,(R (R (R Z604 u5 5) u15 15) u29 29),(R (R (R Z604 u5 5) u15 15) u29 29)⟩,Z1769,(R u121 Z2519 121),Z3508⟩,⟨Z866,(R u70 Z1947 70),Z2675,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1155 71),Z2256,(R u120 Z2902 120)⟩,⟨⟨Z425,Z4054,Z425,Z425⟩,(R u32 (R u31 Z1595 31) 32),Z2416,Z3318⟩,⟨(R u6 Z651 6),(R Z1821 u44 44),(R Z2566 u58 58),Z3578⟩,⟨(R u27 Z900 27),(R u71 Z1994 71),(R u120 Z2691 120),Z3840⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3988 u29 29),(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2272,(R u121 Z3028 121)⟩,⟨⟨Z466,(R (R Z4089 u29 29) u63 63),Z466,Z466⟩,Z1696,Z2437,Z3373⟩,⟨(R u71 Z727 71),Z1850,Z2613,Z3663⟩,⟨(R Z973 u28 28),(R u120 Z2054 120),(R Z2750 u125 125),Z3898⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4006,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u31 (R u27 Z1339 27) 31),Z2329,Z3097⟩,⟨⟨Z527,Z4120,Z527,Z527⟩,Z1733,Z2482,Z3425⟩,⟨(R u65 Z824 65),(R Z1901 u69 69),Z2643,Z3739⟩,⟨Z1035,(R (R Z2141 u44 44) u58 58),(R u120 Z2791 120),Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),Z2216,Z2846⟩,⟨⟨(R u1 Z370 1),Z4037,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1493 32),(R u126 Z2374 126),(R (R Z3261 u95 95) u125 125)⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1784,(R u121 Z2528 121),Z3517⟩,⟨Z878,Z1958,(R u120 Z2679 120),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3968,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1186 u23 23) u56 56),Z2260,(R u120 Z2908 120)⟩,⟨⟨Z437,Z4058,Z437,Z437⟩,(R u1 Z1649 1),Z2421,Z3323⟩,⟨(R u70 Z667 70),Z1826,Z2571,Z3616⟩,⟨(R Z921 u23 23),(R u71 Z2002 71),Z2700,Z3859⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3994,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1296,Z2277,(R Z3050 u91 91)⟩,⟨⟨Z473,Z4105,Z473,Z473⟩,Z1707,(R Z2457 u44 44),Z3380⟩,⟨(R u32 Z751 32),Z1866,(R Z2618 u59 59),Z3707⟩,⟨Z979,(R u57 Z2072 57),Z2759,Z3903⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4014 u63 63),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1417,Z2334,(R Z3101 u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4125,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1743,Z2487,Z3437⟩,⟨(R u65 Z832 65),(R u6 Z1912 6),Z2647,Z3756⟩,⟨Z1043,Z2161,(R u126 Z2796 126),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3928,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1056 u69 69),(R Z2169 u122 122),(R u120 Z2833 120)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4021,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1426 u91 91) u96 96),(R u126 Z2358 126),(R u126 Z3200 126)⟩,⟨⟨Z575,Z4133,Z575,Z575⟩,Z1749,(R u57 Z2497 57),Z3446⟩,⟨Z849,(R u6 Z1925 6),Z2656,Z3763⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3955,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),(R Z2222 u105 105),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z399 65),Z4043,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u126 Z1516 126),Z2387,(R u120 Z3295 120)⟩,⟨⟨(R Z628 u69 69),(R Z4157 u63 63),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1798,Z2541,Z3564⟩,⟨Z889,(R u7 Z1971 7),(R u120 Z2684 120),Z3824⟩⟩,⟨⟨⟨Z162,(R Z3977 u63 63),Z162,Z162⟩,(R u121 Z1249 121),Z2265,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z450,(R Z4080 u29 29),Z450,Z450⟩,(R u65 Z1676 65),Z2429,Z3337⟩,⟨(R u70 Z676 70),Z1837,(R Z2588 u122 122),Z3633⟩,⟨(R Z948 u91 91),Z2016,Z2729,Z3864⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3999,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1307,Z2304,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z496 u15 15),(R Z4112 u63 63),(R Z496 u15 15),(R Z496 u15 15)⟩,Z1721,Z2464,Z3388⟩,⟨(R Z786 u96 96),Z1883,Z2632,Z3716⟩,⟨Z1000,(R u57 Z2081 57),(R u120 Z2782 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1074 6),(R (R Z2191 u44 44) u59 59),(R u120 Z2837 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4025,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1476 u95 95) u125 125),Z2362,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z579,(R Z4139 u63 63),Z579,Z579⟩,Z1760,(R u57 Z2505 57),Z3479⟩,⟨Z858,(R u70 Z1941 70),Z2663,Z3783⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3959,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),Z2253,(R u120 Z2890 120)⟩,⟨⟨(R Z417 u105 105),Z4051,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1528 u96 96),Z2411,(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u6 Z641 6),Z1806,(R Z2562 u58 58),Z3572⟩,⟨Z896,(R u71 Z1988 71),Z2688,Z3835⟩⟩,⟨⟨⟨Z189,Z3982,Z189,Z189⟩,(R u121 Z1261 121),Z2269,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z459,(R Z4084 u29 29),Z459,Z459⟩,(R Z1687 u105 105),Z2433,Z3352⟩,⟨(R u71 Z717 71),Z1847,(R Z2593 u122 122),Z3645⟩,⟨Z954,(R u120 Z2045 120),Z2745,Z3881⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4003,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1319 u122 122),(R (R Z2325 u105 105) u125 125),Z3087⟩,⟨⟨(R Z521 u91 91),Z4116,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1727,Z2472,Z3413⟩,⟨(R u1 Z798 1),Z1892,Z2640,Z3722⟩,⟨Z1004,Z2135,(R u126 Z2787 126),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z2202,(R u120 Z2841 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4031 u63 63),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1480 u95 95) u125 125),(R u126 Z2369 126),(R Z3258 u125 125)⟩,⟨⟨Z607,Z4144,Z607,Z607⟩,Z1774,(R u121 Z2522 121),Z3509⟩,⟨Z873,(R u70 Z1949 70),Z2676,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3965,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1158 u95 95),Z2257,(R u120 Z2903 120)⟩,⟨⟨Z431,Z4055,Z431,Z431⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2418,Z3319⟩,⟨(R u6 Z653 6),(R Z1823 u44 44),(R Z2567 u58 58),Z3579⟩,⟨Z902,(R u71 Z1997 71),(R u120 Z2692 120),Z3841⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3991,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),Z2274,(R u121 Z3036 121)⟩,⟨⟨Z468,Z4102,Z468,Z468⟩,Z1698,Z2439,Z3375⟩,⟨(R u71 Z730 71),Z1851,(R Z2615 u59 59),Z3689⟩,⟨(R Z975 u28 28),Z2059,(R Z2751 u125 125),Z3900⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4009,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2330,Z3098⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4122 u63 63),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1736,Z2484,Z3432⟩,⟨(R u65 Z826 65),(R Z1902 u69 69),Z2644,Z3746⟩,⟨Z1037,(R (R Z2143 u44 44) u58 58),(R u120 Z2792 120),Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,(R u70 Z1097 70),(R Z2217 u105 105),Z2847⟩,⟨⟨(R u1 Z373 1),Z4038,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1506 u29 29) u62 62),Z2377,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨Z619,Z4150,Z619,Z619⟩,Z1786,(R u121 Z2529 121),Z3545⟩,⟨Z880,(R u7 Z1962 7),(R u120 Z2680 120),Z3811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u120 Z1193 120),Z2261,(R u120 Z2909 120)⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,(R u1 Z1650 1),Z2422,Z3328⟩,⟨(R u70 Z668 70),Z1827,Z2573,Z3619⟩,⟨Z925,(R u71 Z2003 71),(R Z2721 u61 61),Z3860⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3995,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1300,Z2289,Z3052⟩,⟨⟨Z474,Z4106,Z474,Z474⟩,Z1710,(R (R Z2458 u44 44) u64 64),Z3382⟩,⟨Z752,Z1869,(R Z2619 u59 59),Z3708⟩,⟨Z982,(R u57 Z2074 57),Z2760,Z3904⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4015,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1421,Z2336,(R Z3102 u122 122)⟩,⟨⟨Z556,Z4126,Z556,Z556⟩,Z1744,Z2488,Z3439⟩,⟨(R u65 Z835 65),(R u6 Z1918 6),Z2649,Z3758⟩,⟨Z1045,(R (R Z2164 u105 105) u122 122),(R u126 Z2797 126),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1057,Z2170,(R u120 Z2834 120)⟩,⟨⟨Z315,Z4022,Z315,Z315⟩,Z1459,Z2359,(R u126 Z3204 126)⟩,⟨⟨Z576,Z4134,Z576,Z576⟩,Z1751,(R u57 Z2499 57),Z3454⟩,⟨Z850,(R u70 Z1935 70),Z2657,Z3775⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3956,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,Z2250,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z402 65),Z4045,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u126 Z1517 126),Z2393,Z3296⟩,⟨⟨(R Z630 u69 69),Z4159,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1799,Z2553,Z3568⟩,⟨Z892,(R u7 Z1976 7),(R u120 Z2685 120),Z3825⟩⟩,⟨⟨⟨Z163,(R Z3978 u63 63),Z163,Z163⟩,(R u121 Z1251 121),Z2266,(R u121 Z2936 121)⟩,⟨⟨Z451,(R Z4081 u29 29),Z451,Z451⟩,(R u65 Z1679 65),Z2430,Z3339⟩,⟨(R u70 Z677 70),Z1839,(R Z2589 u122 122),Z3637⟩,⟨(R Z949 u91 91),Z2022,Z2730,Z3866⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4000,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1312,Z2306,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z501,Z4113,Z501,Z501⟩,Z1722,Z2466,Z3390⟩,⟨(R Z789 u96 96),Z1884,Z2633,Z3718⟩,⟨Z1001,(R u57 Z2083 57),(R u120 Z2783 120),(R Z3911 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1076 6),(R (R Z2193 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4026,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1477 u95 95) u125 125),(R u126 Z2363 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z580,Z4140,Z580,Z580⟩,Z1763,(R u57 Z2506 57),Z3488⟩,⟨Z860,(R u70 Z1944 70),Z2667,Z3784⟩⟩,⟨⟨⟨Z88,Z3960,Z88,Z88⟩,(R u71 Z1148 71),Z2254,(R u120 Z2892 120)⟩,⟨⟨Z421,Z4052,Z421,Z421⟩,(R u32 (R u31 Z1589 31) 32),Z2412,(R u120 Z3307 120)⟩,⟨(R u6 Z644 6),Z1812,(R Z2563 u58 58),Z3574⟩,⟨Z897,(R u71 Z1991 71),Z2689,Z3837⟩⟩,⟨⟨⟨Z190,Z3984,Z190,Z190⟩,(R Z1263 u91 91),Z2270,(R u121 Z3026 121)⟩,⟨⟨Z460,(R Z4085 u29 29),Z460,Z460⟩,Z1693,Z2434,Z3353⟩,⟨(R u71 Z721 71),Z1848,Z2594,Z3656⟩,⟨Z957,(R u120 Z2049 120),(R Z2747 u125 125),Z3896⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4004,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1320 u122 122),(R (R Z2327 u105 105) u125 125),Z3088⟩,⟨⟨(R Z525 u91 91),Z4117,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1730,Z2474,Z3415⟩,⟨(R Z814 u25 25),Z1895,Z2641,Z3724⟩,⟨(R (R (R Z1025 u5 5) u23 23) u29 29),(R (R Z2138 u44 44) u58 58),(R u126 Z2788 126),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z2204,Z2843⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4034 u29 29),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1481,(R u126 Z2371 126),(R (R Z3259 u95 95) u125 125)⟩,⟨⟨Z610,(R Z4146 u63 63),Z610,Z610⟩,Z1775,(R u121 Z2523 121),Z3512⟩,⟨Z875,(R u70 Z1950 70),Z2677,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3966,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1163,Z2258,(R u120 Z2906 120)⟩,⟨⟨Z433,Z4056,Z433,Z433⟩,Z1640,Z2419,Z3320⟩,⟨Z656,(R Z1824 u44 44),Z2568,Z3602⟩,⟨(R u27 Z907 27),(R u71 Z1999 71),Z2693,Z3854⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3992,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z2275,(R u121 Z3037 121)⟩,⟨⟨Z469,Z4103,Z469,Z469⟩,Z1701,Z2444,Z3376⟩,⟨(R Z735 u95 95),Z1852,(R Z2616 u59 59),Z3690⟩,⟨(R Z976 u28 28),(R u57 Z2067 57),(R Z2752 u125 125),Z3901⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4010,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1415,Z2331,(R Z3099 u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4123,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1741,Z2485,Z3433⟩,⟨(R u65 Z828 65),Z1905,Z2645,Z3752⟩,⟨Z1039,Z2154,(R u126 (R u120 Z2793 120) 126),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3948,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1099 70),(R Z2218 u105 105),Z2849⟩,⟨⟨(R u1 Z377 1),Z4039,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1512,Z2382,(R u126 Z3291 126)⟩,⟨⟨Z622,(R Z4152 u63 63),Z622,Z622⟩,Z1789,(R u121 Z2531 121),Z3547⟩,⟨Z882,(R u7 Z1965 7),Z2681,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u120 Z1196 120),Z2262,(R u120 Z2910 120)⟩,⟨⟨Z442,(R Z4062 u63 63),Z442,Z442⟩,Z1661,Z2424,Z3331⟩,⟨(R u70 Z670 70),Z1828,Z2579,Z3620⟩,⟨Z928,(R u71 Z2004 71),(R Z2725 u61 61),Z3861⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3996,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1301,(R Z2297 u61 61),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z477 27),Z4107,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1715,(R (R Z2460 u44 44) u64 64),Z3384⟩,⟨(R u32 Z755 32),(R Z1874 u5 5),(R Z2620 u59 59),Z3712⟩,⟨Z988,(R u57 Z2076 57),(R (R Z2777 u56 56) u62 62),Z3905⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4016,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1422 u91 91) u96 96),Z2340,Z3103⟩,⟨⟨Z563,Z4127,Z563,Z563⟩,Z1745,(R u57 Z2490 57),Z3441⟩,⟨Z840,(R u6 Z1920 6),Z2650,Z3759⟩,⟨Z1048,(R (R Z2166 u105 105) u122 122),Z2806,Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115163 ok2115163)
