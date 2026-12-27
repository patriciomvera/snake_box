import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2467416 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372022478413690945710) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 121510599237829)) (node (node (lf 647185) (lf 17114718399) (lf 647185) (lf 647185)) (node (lf 1333091880732491784) (lf 14362001415) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 869299194305052832) (lf 68725718556749)) (node (node (lf 7822230220957683957892) (lf 3375401) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 102265856147496) (lf 7449600047) (lf 7449600047)) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3424597) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 131955623329876) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 131407546245291))) (node (node (node (lf 1597603) (lf 132507191877809) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 1187845) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 1540282755446259734)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 2080775) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 16980353229)) (node (node (lf 963853893275631750) (lf 3424565) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737416605737) (lf 116560312827956) (lf 35737416605737) (lf 35737416605737)) (lf 119311039013063) (lf 129757741613220)) (node (node (lf 12684894365) (lf 3342685) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 136354072559706) (lf 106115288604825) (lf 106115288604825)) (lf 7449731143) (lf 13429734148748914294828))) (node (node (node (lf 1122439) (lf 2040039) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 14362386518) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117051) (lf 136903762026697)) (node (node (lf 5570256915) (lf 3244303) (lf 5570256915) (lf 5570256915)) (node (lf 1053937981860438178) (lf 14362001425) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 14967038111)) (node (node (lf 101715631349909) (lf 3162431) (lf 101715631349909) (lf 101715631349909)) (node (lf 7084346957107568115856) (lf 126456320278586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1663051) (lf 128108608413863)) (node (node (lf 6375858207) (lf 3408231) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455803985946) (lf 16913350780) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12396576851988690042896) (lf 139104396091565))) (node (node (node (lf 237573) (lf 136904768684216) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 2080901) (lf 127004935774371) (lf 127004935774371)) (lf 1441187619047702560) (lf 12765570287405265141786)) (node (node (lf 83417800140907063963435012) (lf 3195163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 2080913) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 14832836817)) (node (node (lf 50029859659795) (lf 3162439) (lf 50029859659795) (lf 50029859659795)) (node (lf 33538661834773) (lf 17047224384) (lf 33538661834773) (lf 33538661834773)) (lf 1053955576194228418) (lf 132506789388489)) (node (node (lf 10625473221738958618640) (lf 3408241) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 5704933395) (lf 132507192090831)))) (node (node (node (node (lf 286739) (lf 62129722499121) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3375485) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 990910679573102740)) (node (node (lf 647215) (lf 3162371) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 15301640199) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 14832853205)) (node (node (lf 47830433718291) (lf 3522857) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 117659019165736) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 59930162274341)) (node (node (lf 6241361947) (lf 3359063) (lf 6241361947) (lf 6241361947)) (node (lf 4228177943) (lf 119861129461846) (lf 4228177943) (lf 4228177943)) (lf 15906480325) (lf 130857723322538))) (node (node (node (lf 172037) (lf 132506789224625) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 10201636888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 14564384967)) (node (node (lf 663569) (lf 3178761) (lf 663569) (lf 663569)) (node (lf 1342097980676988962) (lf 11274616849) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55530505150531) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 3359031) (lf 18143619768341) (lf 18143619768341)) (node (lf 91880723694654925561987088) (lf 126455917625396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311039013061) (lf 61029808365607)) (node (node (lf 14832607389) (lf 3277151) (lf 14832607389) (lf 14832607389)) (node (lf 864792845361676440) (lf 15705342052) (lf 864792845361676440) (lf 864792845361676440)) (lf 14966989007) (lf 139104396091627))) (node (node (node (lf 1122313) (lf 1892567) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 140200551866527) (lf 14564270233)) (node (node (lf 10403111059) (lf 3391763) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 15301640209) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 140202699612375)) (node (node (lf 101715631349897) (lf 3375425) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827363070096) (lf 138550948364346) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1486237360290627659) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 3539303) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 17047617648) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595533) (lf 9298240007368016167084))) (node (node (node (lf 9887797121271134814212) (lf 208915598770236) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035920284480454790) (lf 1187975) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691421881) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 109961363914776) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 122060556402896)) (node (node (lf 10404368998033204142098) (lf 3375433) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674136125460) (lf 125357748158536) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 5167996997) (lf 128108474212521)) (node (node (lf 106113677910169) (lf 3359091) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 6107586627) (lf 132507192058031)))) (node (node (node (node (lf 1204357) (lf 13577312605488510795824) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 3473789) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138605) (lf 990910679573102740)) (node (node (lf 1695889) (lf 3227907) (lf 1695889) (lf 1695889)) (node (lf 101716168319113) (lf 1916935) (lf 101716168319113) (lf 101716168319113)) (lf 5570617411) (lf 121510733455565)) (node (node (lf 2080563219) (lf 3260715) (lf 2080563219) (lf 2080563219)) (node (lf 12819226791) (lf 15704850472) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 1603340847750348836)) (node (node (lf 4093878293) (lf 3490135) (lf 4093878293) (lf 4093878293)) (node (lf 170428463366166) (lf 131955757547606) (lf 170428463366166) (lf 170428463366166)) (lf 5436465227) (lf 1941613))) (node (node (node (lf 1220741) (lf 1085498367919390896) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 12482723845) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244511) (lf 119311441764505)) (node (node (lf 1712273) (lf 3178765) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 12482723857) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 1576312102422429726)) (node (node (lf 1261025489527685140) (lf 3506487) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 132503030849709) (lf 138550545711156) (lf 132503030849709) (lf 132503030849709)) (lf 128107668971721) (lf 1612349146651181094)) (node (node (lf 2214846487) (lf 3228003) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120665752) (lf 17047519332) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040714443) (lf 130307900350669))) (node (node (node (lf 79791760605864921497911300) (lf 3080313) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 1917061) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287591070) (lf 1794139)) (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 1916945) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 140202699579599)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 117660629778496) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 128108608659625)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (lf 104466222637210) (lf 14027432137) (lf 9298240007367613317292))) (node (node (node (lf 1417349) (lf 139104127525053) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 12482723847) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 120960977551514)) (node (node (lf 117110136283283) (lf 3178789) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 125354526933016) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 122060287901856)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 136352864600136) (lf 103916265447589) (lf 103916265447589)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 10805813401) (lf 3506547) (lf 10805813401) (lf 10805813401)) (lf 68723839311917) (lf 51132995624981) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 132507192107217) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 1105925) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472861) (lf 52232641372183)) (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 128105521160329) (lf 16643981319) (lf 128105521160329) (lf 128105521160329)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 87421443301523) (lf 3244337) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 17047027752) (lf 1450033) (lf 1450033)) (lf 1477224663142154248) (lf 130307497435301)) (node (node (lf 10537361557) (lf 3440987) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184565) (lf 125358956118106) (lf 136902151184565) (lf 136902151184565)) (lf 5302214727) (lf 68727060930637))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 13422862408) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 119311441666201)) (node (node (lf 3422724115) (lf 3293453) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 13422362641) (lf 129204361715875) (lf 129204361715875)) (lf 97926681115943859833552900) (lf 17114587355)) (node (node (lf 88520954929301) (lf 3440955) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 8560226109437932765320) (lf 16040927463)) (node (node (lf 4228112411) (lf 3457381) (lf 4228112411) (lf 4228112411)) (node (lf 33539064487963) (lf 138553901154406) (lf 33539064487963) (lf 33539064487963)) (lf 8781650092566125297862) (lf 139104396091621))) (node (node (node (lf 7379454313395251101828) (lf 16712016089) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912532515) (lf 16644087928) (lf 6912532515) (lf 6912532515)) (lf 35738356260897) (lf 12765570287955625001034)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 16644186232) (lf 7315365933) (lf 7315365933)) (lf 1630279) (lf 14967087265)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 15705047104) (lf 3959840803) (lf 3959840803)) (lf 129206509461699) (lf 136904835915977)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 8855378520966094717072) (lf 1648379043718479918))) (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 10920688686960707141640) (lf 13422362631) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115288670369) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3211559) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 136349643374616) (lf 7449485359) (lf 7449485359)) (lf 118211393151171) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3244369) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 119860995244116) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (lf 95507501207548606221221916) (lf 1531274456545771540) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 286725) (lf 1974385) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 119311307415701)) (node (node (lf 253959) (lf 17114587327) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 14362402902) (lf 97318121824421) (lf 97318121824421)) (lf 869299194036617376) (lf 68725718556701)) (node (node (lf 7822230220957885309060) (lf 3408169) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 105564391079976) (lf 11879702699) (lf 11879702699)) (lf 8486466154191170060422) (lf 59930162520133)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (node (lf 4228276263) (lf 136353669906516) (lf 4228276263) (lf 4228276263)) (lf 14832771277) (lf 130307900137643))) (node (node (node (lf 873787397950718084) (lf 132507057856721) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 1089553) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 12617996332616565440534)) (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 2080903) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734143692867) (lf 16980353181)) (node (node (lf 963857191877664902) (lf 3473717) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62125695672361) (lf 117659824472116) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035271) (lf 1062977070777794724)) (node (node (lf 14832378013) (lf 3162463) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184553) (lf 138553095848026) (lf 136902151184553) (lf 136902151184553)) (lf 7449862223) (lf 13429788193594314162220))) (node (node (node (lf 1237127) (lf 2040023) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117039) (lf 119311307448473)) (node (node (lf 82814444134824463330082835) (lf 3260687) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064430763) (lf 14362484822) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 17114587343)) (node (node (lf 119307817394325) (lf 3211583) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855234388183685070992) (lf 15704997946) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 50033081294923) (lf 16040911047)) (node (node (lf 86441664369572614550798358) (lf 3424615) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584825526706189451290) (lf 2081002) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12396716465226540220432) (lf 139104127590605))) (node (node (node (lf 368645) (lf 2072701) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 139271) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779502624) (lf 122610379350219)) (node (node (lf 83418980732527781374738436) (lf 3244315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 98966247473176) (lf 11879686309) (lf 11879686309)) (lf 56630687899719) (lf 14832836769)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398221003) (lf 132506789388457)) (node (node (lf 10625612834976808796176) (lf 3441009) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 33539064504349) (lf 6107619411) (lf 132507192090799)))) (node (node (node (node (lf 548883) (lf 1657386792662171728) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 120960776315028)) (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160359) (lf 15301927012) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 14832853197)) (node (node (lf 2080579607) (lf 3162411) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 119858042454056) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 1603340847750594628)) (node (node (lf 2214830101) (lf 3408215) (lf 2214830101) (lf 2214830101)) (node (lf 170428463464486) (lf 125358687682646) (lf 170428463464486) (lf 170428463464486)) (lf 15906611405) (lf 1071986469458493610))) (node (node (node (lf 303109) (lf 1085498367919587536) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 11275378728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1564735) (lf 999917878962077846)) (node (node (lf 1187977) (lf 3211529) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 11275477032) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 1826911)) (node (node (lf 13745439023113) (lf 3408183) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494582086001678942224) (lf 15704948788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035269) (lf 56631493189671)) (node (node (lf 8117414157133615939732) (lf 3318163) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120764072) (lf 131956697071716) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 16040730831) (lf 132507057873101))) (node (node (node (lf 40134926082057) (lf 139654621610198) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 15435874309) (lf 2751782947) (lf 2751782947)) (lf 864796144299262110) (lf 16711884953)) (node (node (lf 84672462880915) (lf 3490067) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 15302008932) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 122610245099679)) (node (node (lf 119309428072601) (lf 3408193) (lf 119309428072601) (lf 119309428072601)) (node (lf 434227) (lf 17047175226) (lf 434227) (lf 434227)) (lf 113813212455107) (lf 132506789404901)) (node (node (lf 14966595743) (lf 3178861) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 138555109113976) (lf 103916399583387) (lf 103916399583387)) (lf 14027448521) (lf 8855504637150434525356))) (node (node (node (lf 1286289) (lf 208915598639164) (lf 1286289) (lf 1286289)) (node (lf 1035923583082487942) (lf 10201653272) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691421873) (lf 122060556427466)) (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 999920078052524192)) (node (node (lf 87421711769747) (lf 3424585) (lf 87421711769747) (lf 87421711769747)) (node (lf 1387137825643986964) (lf 126457259802696) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7315497035) (lf 136905372803273)) (node (node (lf 10805829785) (lf 3391859) (lf 10805829785) (lf 10805829785)) (lf 35738221977645) (lf 6107586579) (lf 140203907735759)))) (node (node (node (node (lf 1335429) (lf 1657386792661942320) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 1761367)) (node (node (lf 1302663) (lf 3260675) (lf 1302663) (lf 1302663)) (node (lf 128105521160357) (lf 1917063) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 5838659603) (lf 3309867) (lf 5838659603) (lf 5838659603)) (node (lf 16040452263) (lf 131952670539816) (lf 16040452263) (lf 16040452263)) (lf 1477224663142154308) (lf 130307766132933)) (node (node (lf 6241361941) (lf 3539287) (lf 6241361941) (lf 6241361941)) (node (lf 1396149972701069334) (lf 136353804124246) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5436465223) (lf 68727060930661))) (node (node (node (lf 1351813) (lf 1085498367650955440) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 12483338298) (lf 125905424130211) (lf 125905424130211)) (lf 4362592303) (lf 14564384969)) (node (node (lf 1204243) (lf 3195149) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 12483436602) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 1576312102153994270)) (node (node (lf 1261021641035644936) (lf 3522871) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106114751783081) (lf 17047126068) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013001) (lf 1612345298024710182)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 15705358438) (lf 1531963) (lf 1531963)) (lf 14966972615) (lf 130307900350637))) (node (node (node (lf 110512261243017) (lf 3080313) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912548903) (lf 16107044869) (lf 6912548903) (lf 6912548903)) (lf 1144019321196232862) (lf 52233044189259)) (node (node (lf 29139004465171) (lf 3277077) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 1917073) (lf 7315267629) (lf 7315267629)) (lf 8412670170696942895236) (lf 9371950412022486253726)) (node (node (lf 7969822186296669536392) (lf 3359043) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 483379) (lf 119859653066816) (lf 483379) (lf 483379)) (lf 129206375243971) (lf 136905372803303)) (node (node (lf 12819095703) (lf 3162479) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 132505178579145) (lf 1957999))) (node (node (node (lf 1679493) (lf 16980476124) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 12483354682) (lf 22542605918217) (lf 22542605918217)) (lf 106115691323553) (lf 122060489179290)) (node (node (lf 99516339658901) (lf 3195173) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 126454038577176) (lf 3288719403) (lf 3288719403)) (lf 127007083520195) (lf 120960776274080)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 138551887888456) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 9150666052579048063176)) (node (node (lf 12953329821) (lf 3539315) (lf 12953329821) (lf 12953329821)) (lf 68723839311901) (lf 46734814781461) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 132507192107185) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 1089543) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971885) (lf 1540282755446358086)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 16644104312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 14832804045)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 102266661453876) (lf 35737416622121) (lf 35737416622121)) (lf 1477224663142137864) (lf 129757943210180)) (node (node (lf 12684861595) (lf 3490139) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 126458467762266) (lf 101716973658265) (lf 101716973658265)) (lf 6375989323) (lf 68727060930605))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 14227767301) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893935505438) (lf 14564368585)) (node (node (lf 1812127763) (lf 3326221) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 14967070879)) (node (node (lf 101715094462613) (lf 3522875) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 131407277777063)) (node (node (lf 6375596059) (lf 3506533) (lf 6375596059) (lf 6375596059)) (node (lf 94902964506261946789871642) (lf 17047535718) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1712209) (lf 132507057823949))) (node (node (node (lf 237585) (lf 16712016057) (lf 237585) (lf 237585)) (node (lf 6912598055) (lf 16912449541) (lf 6912598055) (lf 6912598055)) (lf 35738356162593) (lf 104575551798932480008470554)) (node (node (lf 46731190542357) (lf 3490073) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 47833655337027) (lf 14967054545)) (node (node (lf 32437539397651) (lf 3195205) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 131954281152576) (lf 3959840787) (lf 3959840787)) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 5839167571) (lf 1648378493358686254))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1333091880732508196) (lf 13422878792) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 7121298999747529801888) (lf 51133398294557)) (node (node (lf 6641530511650192507012) (lf 3227943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 138548666662936) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 6913024067)) (node (node (lf 120409073901723) (lf 3342673) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 125358553464916) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 9150666052579047833768)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 1531270608053633044) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 548869) (lf 62129856946257) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 121510330671253)) (node (node (lf 385055) (lf 140203773386943) (lf 385055) (lf 385055)) (node (lf 101716705222823) (lf 14630469639) (lf 101716705222823) (lf 101716705222823)) (lf 869298094524989600) (lf 12839352759550854397980)) (node (node (lf 1237015) (lf 3424553) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 109962437656616) (lf 11879702695) (lf 11879702695)) (lf 8486466157489772093574) (lf 59930162520101)) (node (node (lf 2214830107) (lf 3490133) (lf 2214830107) (lf 2214830107)) (node (lf 4228276247) (lf 138552693194836) (lf 4228276247) (lf 4228276247)) (lf 15906513101) (lf 131407411765419))) (node (node (node (lf 1089541) (lf 132507057856689) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1187973) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 122610110881991)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 10200743953) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 139103053717709)) (node (node (lf 963857191810515078) (lf 3506485) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614601) (lf 1892455)) (node (node (lf 12684861589) (lf 3211615) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184537) (lf 17047437402) (lf 136902151184537) (lf 136902151184537)) (lf 14027448523) (lf 13429788191944442740780))) (node (node (node (lf 1368199) (lf 2089191) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117023) (lf 136903762026649)) (node (node (lf 10134659219) (lf 3293455) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 14630469649) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 17114587295)) (node (node (lf 119307280490633) (lf 3277119) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497320592) (lf 131953878499386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50033081278531) (lf 16040911015)) (node (node (lf 10805829787) (lf 3457383) (lf 10805829787) (lf 10805829787)) (node (lf 11584834533905444192282) (lf 136355548954736) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 114912858317001) (lf 139104127590573))) (node (node (node (lf 368669) (lf 68726792364093) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 1187847) (lf 127005338427555) (lf 127005338427555)) (lf 1441187619047604256) (lf 122610379350171)) (node (node (lf 83418980840616371454885892) (lf 3277083) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 102264782405656) (lf 12685025453) (lf 12685025453)) (lf 47834057990211) (lf 14832771233)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 117661166649416) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398212802) (lf 136904835899593)) (node (node (lf 106113677910173) (lf 3457393) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860085) (lf 5839151171) (lf 140203907735783)))) (node (node (node (node (lf 548899) (lf 1657386792662171696) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 118761551593620)) (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 15435874311) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 16980353243)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 125355600674856) (lf 12819226795) (lf 12819226795)) (lf 40136939708425) (lf 1603340847750594596)) (node (node (lf 4093911069) (lf 3424599) (lf 4093911069) (lf 4093911069)) (node (lf 170428463464470) (lf 126458199326806) (lf 170428463464470) (lf 170428463464470)) (lf 8707854109071898132676) (lf 129758144315562))) (node (node (node (lf 565253) (lf 1085498367919587504) (lf 565253) (lf 565253)) (node (lf 88255274414894044227608580) (lf 12080021509) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4362592315) (lf 14564384981)) (node (node (lf 1319057) (lf 3227913) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 12080021521) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 52232909938767)) (node (node (lf 18143619768329) (lf 3424567) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645491191824) (lf 131953475846196) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906181) (lf 61029808136231)) (node (node (lf 1302559) (lf 3342687) (lf 1302559) (lf 1302559)) (node (lf 1116998273120764056) (lf 136354743648356) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 13893198023) (lf 132507057873069))) (node (node (node (lf 79790579942186610048679940) (lf 2039929) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 15436128358) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287689390) (lf 136903761928345)) (node (node (lf 1220629) (lf 3522835) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 15435874321) (lf 7315234859) (lf 7315234859)) (lf 125908377247941) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3440961) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 109964048269376) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 136904835916005)) (node (node (lf 10671579287) (lf 3244397) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 17047683192) (lf 105015911211163) (lf 105015911211163)) (lf 132505178595529) (lf 9298240007368015970476))) (node (node (node (lf 1679505) (lf 1711436585126035516) (lf 1679505) (lf 1679505)) (node (lf 1035923583015338118) (lf 11275395112) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421857) (lf 122060556427418)) (node (node (lf 99516339626131) (lf 3244321) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 117657945423896) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 122060556402848)) (node (node (lf 102815008792731) (lf 3457353) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 15705112648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448837) (lf 136905372803241)) (node (node (lf 12953329823) (lf 3424627) (lf 12953329823) (lf 12953329823)) (lf 35738221977629) (lf 1744981) (lf 140203907735727)))) (node (node (node (node (lf 1597573) (lf 1657386792527724592) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3539325) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 52232641470535)) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 101716705222793) (lf 16107044871) (lf 101716705222793) (lf 101716705222793)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 5838725143) (lf 3178801) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 136350717116456) (lf 16040583343) (lf 16040583343)) (lf 12101424440460528091144) (lf 130307766132901)) (node (node (lf 6241624093) (lf 3359067) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703145) (lf 138552827412566) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 62129722662989))) (node (node (node (lf 1613957) (lf 1085497268139327664) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 12885426181) (lf 99517413499043) (lf 99517413499043)) (lf 4362592287) (lf 16711885015)) (node (node (lf 1543675923) (lf 3244301) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 12885426193) (lf 129205167038635) (lf 129205167038635)) (lf 97926090784102505085681668) (lf 14967070935)) (node (node (lf 1261025489527685128) (lf 3359035) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769540) (lf 1612349146650951718)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399027) (lf 131956831289446) (lf 34638710399027) (lf 34638710399027)) (lf 16040714439) (lf 139104127639757))) (node (node (node (lf 6198790635083801870468) (lf 3080313) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154436131) (lf 16107217008) (lf 3154436131) (lf 3154436131)) (lf 1581121) (lf 52233044189211)) (node (node (lf 46731190509587) (lf 3211543) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 8412670172895966150788) (lf 14967087321)) (node (node (lf 7969822190145161576584) (lf 3457347) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 417827) (lf 125357211287616) (lf 417827) (lf 417827)) (lf 129207314784459) (lf 132506789404873)) (node (node (lf 14966579351) (lf 3211631) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 16174948557) (lf 62129856897103))) (node (node (node (lf 1417373) (lf 16980476092) (lf 1417373) (lf 1417373)) (node (lf 26940786663433) (lf 12885426183) (lf 26940786663433) (lf 26940786663433)) (lf 106115557171377) (lf 1810525)) (node (node (lf 117108525703317) (lf 3227941) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 15704719384) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3178833) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 17047289928) (lf 101716973625493) (lf 101716973625493)) (lf 7315497029) (lf 9150666052579048063144)) (node (node (lf 12953329817) (lf 3252619) (lf 12953329817) (lf 12953329817)) (lf 68723570810925) (lf 51132995510293) (lf 140203773485263)))) (node (node (node (node (lf 1335443) (lf 132507192074449) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 1106053) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 1540282755446358038)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 16912449543) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 16980353237)) (node (node (lf 118208171548823) (lf 3375413) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 105565196386356) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614661) (lf 129757943210148)) (node (node (lf 14832345243) (lf 3539291) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 15705260122) (lf 136901614280873) (lf 136901614280873)) (lf 7449731147) (lf 68726792429645))) (node (node (node (lf 319495) (lf 203416228479026) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 14228168788) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 16711885013)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 14967038159)) (node (node (lf 101715631349911) (lf 3178813) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607917) (lf 119859250413626) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769480) (lf 15638257863)) (node (node (lf 4228112407) (lf 3539301) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455804051498) (lf 16108044400) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62127843434569) (lf 132507057823917))) (node (node (node (lf 368657) (lf 16711884985) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 16912523388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779502624) (lf 12765570287955625000986)) (node (node (lf 46732801155093) (lf 3522841) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 56629748359235) (lf 14967054497)) (node (node (lf 50031738724379) (lf 3227973) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 128108608430249)) (node (node (lf 35736342749209) (lf 3342703) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 6107603027) (lf 132507192090855))) (node (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 1333088032240467976) (lf 14227767303) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 869299194305118384) (lf 68725718605901)) (node (node (lf 7822122132367603810436) (lf 3309863) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 17046896664) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 6913024035)) (node (node (lf 120409073868947) (lf 3375445) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167217803412) (lf 126458065109076) (lf 101167217803412) (lf 101167217803412)) (lf 14832738507) (lf 9150666052578913616040)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 12544200348022960848916) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 286727) (lf 62129856946225) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3219847) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 120960776315076)) (node (node (lf 647199) (lf 140203706269886) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 14630838362) (lf 97318121824393) (lf 97318121824393)) (lf 1597507) (lf 12839492372788972978204)) (node (node (lf 1677910035) (lf 3457321) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 116559507521576) (lf 12819243183) (lf 12819243183)) (lf 8486466157489704943750) (lf 55531981545509)) (node (node (lf 1946378261) (lf 3539285) (lf 1946378261) (lf 1946378261)) (node (lf 3422871575) (lf 17047388244) (lf 3422871575) (lf 3422871575)) (lf 14832738501) (lf 130857723322570))) (node (node (node (lf 73733) (lf 132507057660081) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 10200743941) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 14967054551)) (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 10201735192) (lf 1400875) (lf 1400875)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 1253401) (lf 3522869) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 125356405981236) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3244383) (lf 14832345237) (lf 14832345237)) (node (lf 136901614182553) (lf 126459138850916) (lf 136901614182553) (lf 136901614182553)) (lf 14027448519) (lf 132507057873125))) (node (node (node (lf 1630343) (lf 2089175) (lf 1630343) (lf 1630343)) (node (lf 8412526040113556504708) (lf 15301640197) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 16711885001)) (node (node (lf 10403094675) (lf 3326223) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 14630920282) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 122610245099727)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497287824) (lf 136351925076026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1486230763086635074) (lf 131407143297191)) (node (node (lf 10805829783) (lf 3506535) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 138554572243056) (lf 105016045559979) (lf 105016045559979)) (lf 14027448525) (lf 9298240007368016167116))) (node (node (node (lf 630829) (lf 208915598770268) (lf 630829) (lf 630829)) (node (lf 783718705347707014) (lf 1105937) (lf 783718705347707014) (lf 783718705347707014)) (lf 1441187618913386528) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 3522847) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 105563317338136) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 14564335777)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141674136125476) (lf 119860189937736) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 1679437) (lf 136904835899561)) (node (node (lf 10805829789) (lf 3482023) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 5839151123) (lf 132507192058063)))) (node (node (node (node (lf 9518817198302440767492) (lf 13577312605488510795824) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3441021) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 120960574849172)) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 15436144742) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 14832853149)) (node (node (lf 5838675991) (lf 3244331) (lf 5838675991) (lf 5838675991)) (node (lf 16040452267) (lf 126455112319016) (lf 16040452267) (lf 16040452267)) (lf 44535120453641) (lf 1603336999258325028)) (node (node (lf 6241394717) (lf 3473751) (lf 6241394717) (lf 6241394717)) (node (lf 170427658059798) (lf 15705227350) (lf 170427658059798) (lf 170427658059798)) (lf 1695823) (lf 130857655943338))) (node (node (node (lf 1122437) (lf 8892402629997261095088) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 119311441764553)) (node (node (lf 1450129) (lf 3293449) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 52232909938719)) (node (node (lf 18143619751945) (lf 3473719) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 136351522422836) (lf 106114751783085) (lf 106114751783085)) (lf 128106595131529) (lf 1612349146651181126)) (node (node (lf 2214846491) (lf 3514795) (lf 2214846491) (lf 2214846491)) (node (lf 1116994424494424216) (lf 138553766936676) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14966972619) (lf 139104127639781))) (node (node (node (lf 79791760533807327459983364) (lf 3080313) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154452519) (lf 1916933) (lf 3154452519) (lf 3154452519)) (lf 1144019871287689374) (lf 9150562459341049888920)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 15436226662) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 140202699612319)) (node (node (lf 7969714099905612644488) (lf 3522881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 116561118134336) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 128108608659657)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (node (lf 104466222637226) (lf 17047715964) (lf 104466222637226) (lf 104466222637226)) (lf 16174948559) (lf 9298226494919463764140))) (node (node (node (lf 1286277) (lf 1711436585126035516) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 12080701492) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 122060556337312)) (node (node (lf 120407194837147) (lf 3490121) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674136010772) (lf 131954818023496) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241787981) (lf 132506789159081)) (node (node (lf 106113677893785) (lf 3473779) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311925) (lf 51132995625029) (lf 140203773485287)))) (node (node (node (node (lf 1204359) (lf 132507192107241) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 47834326425623)) (node (node (lf 1695879) (lf 3293443) (lf 1695879) (lf 1695879)) (node (lf 128105521225897) (lf 16107233392) (lf 128105521225897) (lf 128105521225897)) (lf 97322144410151951708749891) (lf 139103053766861)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1477220814650114056) (lf 128108474179749)) (node (node (lf 10805813403) (lf 3391835) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 17047404630) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 62129722662957))) (node (node (node (lf 1105927) (lf 811091) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 12885991488) (lf 125905692565667) (lf 125905692565667)) (lf 4228341807) (lf 14564384921)) (node (node (lf 1812111379) (lf 3260685) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 12886089792) (lf 102816082649251) (lf 102816082649251)) (lf 97926681079912863791333380) (lf 14967070927)) (node (node (lf 1261025489527668744) (lf 3391803) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (lf 7969930299079227113608) (lf 13208364209366475784230)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399003) (lf 136354877866086) (lf 34638710399003) (lf 34638710399003)) (lf 16040845519) (lf 139104127639725))) (node (node (node (lf 7379382255801213173892) (lf 3080313) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003266595) (lf 16643981317) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260913) (lf 51133398278171)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 16643981329) (lf 7315234853) (lf 7315234853)) (lf 8412670172896167501956) (lf 14967087313)) (node (node (lf 7969822190145161560200) (lf 3490115) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 417811) (lf 126456722931776) (lf 417811) (lf 417811)) (lf 120410416439491) (lf 132506789404841)) (node (node (lf 14966841503) (lf 3244399) (lf 14966841503) (lf 14966841503)) (lf 104466155389082) (lf 16174948553) (lf 62129856897071))) (node (node (node (lf 1679517) (lf 16980345020) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 12886007872) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171361) (lf 51133398294605)) (node (node (lf 117110136316053) (lf 3309861) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 131951596797976) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3211601) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (lf 7315628109) (lf 8855486620552901755048)) (node (node (lf 7084274890716363292816) (lf 3375481) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 1531274456545771588) (lf 140203773485231)))) (node (node (node (node (lf 1597587) (lf 132507192074417) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 139269) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 1540278906820018198)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 16912539772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 14832803997)) (node (node (lf 711652314142883974) (lf 3391797) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446959) (lf 109963242962996) (lf 62126769446959) (lf 62126769446959)) (lf 128106595147973) (lf 127558718357668)) (node (node (lf 10805813397) (lf 3277149) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 131956025983066) (lf 136901614280857) (lf 136901614280857)) (lf 6375989319) (lf 68726792429613))) (node (node (node (lf 581639) (lf 2089209) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 14362001413) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405471) (lf 14564368537)) (node (node (lf 3422773267) (lf 3211535) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 17114587351)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 125356808634426) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443753096) (lf 15638257831)) (node (node (lf 6375596055) (lf 3359079) (lf 6375596055) (lf 6375596055)) (node (lf 11584834534455804051482) (lf 16644915320) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62127843418185) (lf 139104396091597))) (node (node (node (lf 630801) (lf 136904835801273) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 2080773) (lf 96218610196643) (lf 96218610196643)) (lf 1441187619047702576) (lf 12765561280206010400794)) (node (node (lf 46732801187861) (lf 3162395) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 2080785) (lf 12684992683) (lf 12684992683)) (lf 47834058006599) (lf 14966988961)) (node (node (lf 32437673615379) (lf 3342661) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538661834789) (lf 138551351017536) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 35736342732825) (lf 3375473) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 5704933443) (lf 140203907735787))) (node (node (node (lf 385041) (lf 17114718431) (lf 385041) (lf 385041)) (node (lf 1333091880732508168) (lf 14228185172) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 869299194305118368) (lf 68725718605853)) (node (node (lf 7822230218758660702340) (lf 3326247) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 7896134315035445444742) (lf 13060754226330580041762)) (node (node (lf 837756402579759250) (lf 3391829) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 15705210964) (lf 103366241058964) (lf 103366241058964)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 3422855203) (lf 3473785) (lf 3422855203) (lf 3422855203)) (lf 106115557187765) (lf 1531274456545656852) (lf 9372026984762097385646))))))
set_option maxRecDepth 524288 in
private def p2467416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176c6e9ccf10c3930560828ac3019a176c60a4dd19a6e27da6e3cdc713ed373e2ed8dca9b9b326c6dd4dcb821e18726e4c34b06d133c667889909b8f043c45389890c3936f66de83689b8b0c9c4064dc38d721bba6e0c5db0bed36fe3e9872e9b7b34dc48e4dbb8bb617e26dccc7b0e1936de3468876929f158433948a5914a253a6dac10f1b670d4c1c64bd797ae26da6d8c4e30e6536be3e987309b5b12bc3854dab8bca222a6d4c10f1b4f10b41c64da58f2221ea6d1c2530e65235e4948a1711ad36865328a210142034406d8bf69b3f187c28681329b3b077c06c8130911b281c44648bf917e022a6cdc4d90c3d3666087861e9b2f0b5416784669b2b043c1c74d9386960e326c8c0d906d1330e06e8cc29b1f0f6c2304d8d869a0f6c1b34d8b8f22312a458c8b100d1362635586ee9b0f2f644fd4d858bb603742fc4d8389621c2a5fec42b079d222e4458bfc9b03138c30d4d7f909e03746bdcd7b140135f65098d7b992217e26bcc3ef10d535de06e83689aeb12c438589830bed25c650289708847126c2bd84d48843108c03a8420996f35cc64a87bf196d35ce43b88750d4e3402681c5d51a05325620c8c949adf35bc6b8c6a10f8621ca6b7ccb91adb21cc43a86a3192935ae61a855e9ad3162c03d86a30f9d359e2c384ce9ac7161c26a4d5f9abe1f0c3e28d629acb357c3e087bf1ac7301c03d8d61883221da6afc87310ea105c6034d5d809604da603c699180d356e1d081f502a9356632486f09aaf10541bd4d558d7a1ba26a9c1f502a1354633a887699d7068c2c58cea9a9f00ac0148d149a9b20d46a5c309105535066a08a3a9a93097c1504d4799ba213a6a2c9e712d9350e3c8871a9a83326c6674d3f8996184269ec2e900f534ee44e891f18ad26364fe898c9a73302c30d4d37942e262269ac327050134ce62889b29a43043c6904d31918627644a24d2f847e1d8c38e4d2d89c61cba695c02b005234a61a58c929a4f08fc3b187a70e393496302837e9a43348451f4d23872a334a651c395194534864238a5e934728144d14d1f87fe0de2463c395067e11ea44dc08b1136231a68ec3e5077d346e5258d07148d346641d85fa9a2f12642804d1586960daa689c40b10f534460be83d69a1f1eec03d4d0d882a21da484c8a5121124164fe89049a1733fc4354d0993723132683c02d005631da682c4cb0e35340e3dd88349a031efc6754cff97ae248267ecbd7130133ee37a872e99f31bd43994cf799da240a67ac311013d33ce46d8cf1914624f6500885287f724f41fd4cef941a247a676ca0d136933ae3e0807a99d32804673c9af11b53396265871e99c71a6c670c4c70c0d337e4948a171291337644f89fa91bf281446f4cdb93f627f44a64cd983ae114266bc3d910ed238650388e099ab1e4c6254cd3867e120a668c40b07a1333e0168029198533363f58ccb8b9e20c2664c23f0ed21c72663c9ff18521cc2662c4cd00f5330e2ed85fa920f0f7c43548a19142241a660c83d123a285c4f44cbf8d8e32f62ad8672997713043034cb98f8a01ea65bc6a510e532d642a886b196727e4658ca0d1415316e016802918b532a649488a7195132be5f8891c995b11045f44cab913a2702632cc6504f932a6480827c994f0e2c652cc711251328e19f8484994330c41b34c9f8d1219b2493c8a5124d32762fd8c9b92fe326644e8c9793f2214a64ac41700f5324e42a89f9141a247c1b54c91914626124dcc5fb130726e44f38982991f2614646c9af1249322e506897e99131c3c643cc1d12453216633851699071e4c5234c818e5e31fe62889f698fb1c3c63dcc3310a931e64fd89fd13c5225644a816898ef1bd43874c7592da279c4ff4c739116242c15448fb93ea23ea49ac8a7126931c64538c6f93ee2152636c34d18d700ac014836a98cb31944834c69914625ba633c96d18cb2284631c9ff10a931863d7887498bf13a430d85a30e5d25964fa896498bb178c35684e90c35316e2ee85fa98b318cc35f86f098632154488cc31123d2256472889512220aa262bc34d07ca0d9a62ac6fb0bca20f2629c34b04a60dac399891d18a3285c4df4c4f8b0e01ea626c4b10e1d312e37a870c9893104403d4c358afa30d2623c71f0e3a16243de807a988b1c7c38e8589099d30ee2da8c3a98870af43c74c418fba1e3a61fc0cd187b084c1bf4c3b862a027a61cc57f05c201ea61bc57f0ce130d62bf8872986726d4618ca0d13f130be08a811317bd30b61c58731185724bc614c9e71389309e06685f8984b084c3904c2387a2075c3364c2182fa19b260fc9ff0e16307645089b89837043c1c64c1984a60e2a60bc0dd182b18742fc8c0b98162622609c58b0f0d304636786cd013d303e44e891f06d1303606b85f89817229c4be4c098e421c6c3b3824297eb003c1128bf4980f1a5c03d4c05881e2fba601c7890f1e0bb42bf807a98030c441084bff8fee1fd404f48bf917e22ce034888f911e22ca5fec889001d2fee2ae878c97f3037c5fbc00f17eb01a44448a0511612fce4fb8bf1942e24a25f7c7b70f6a01ea5f6c55b17d71b343354be987fe0f425f3c79317cb0fbc4344be389de2f862ab849e97bf096412d8bdd801e022c4468a07117d2f6e45f808a97b3219c5ebc89f141d2f5641e885113d2285c4fb4bd389361e1a5e8c23f0e3d) (q (ReplayFast.packedGroup 6 0x21e62028e8d10f13ab61098eb09d4f3ab40298a3d0c9207d40ab8ea708fd3b5e063819902013b56029814c9da7165c40a4ed1841e0f3a767c2c1079d32be1a582a50546084c1248367195e0e3a766c10f15d53b2e024805315d63b2608781349d4f03147534ec785ba0f3a762c34b071d3b0e124838e9d83096437e87309d7f1f543eb8d31811634c421d4ebd857a0f3a75dc33f17013ae611f8d1e9d6f2e1c75ac84716ed3ace37a89f913fe28344f389b513ca2714386880d0e62084c18c8eb184920a6a757c1ed02f60762756c05303ea19240aa4ea19d421cba755c3d910d13aa63c9886893bf1e4c74e49bf93be26fa753c3ff08060402752c559093d3a8e2f18b789d4320dc30f4e9f8bae20ca74ec80d10d232c44f04e9b89921c6a687c3d7079e066c60147c98f7a343a3e3c7c700f21f224b0ca0512c13a6638687110dee12d274bc07700ea1f2a74ac69310ee27ee336866b05da066c61a807a889f27ec6cc444d889e02642264e9389c6213c6e886209d230c3c1604e8f8d4e1a9403d4e8d8d421a8c03d429185260a4429f4e8b8b26186a744c07700f2107a63fc85118fe1cca743c37d06f2069407e4e8596863a0e1ef8b58988b3114740c0350e3d35d637a8d749cff0d4c73ec42d071539ee50685dd13d727ac41e4e7989622d9a73bc2330e3930b61298c2c99eb011467a4e75866a1fb44194e73806200d43064e69844639a46f84e719536027a737c83f108e2e4a736c6f5176539ae0cd86709957138c41e8cab0e5d22f650288bc9cd3321c1b34e6789361582699c72f1a661c2a732c031034a34026eec83d1bba186a731c031006a183a4e9ca0513a539861a68366930717dc4c1870e9cbf390430d4e5d8f2e1c3272dc79110cd3966193881492ff1a244bf4e578dea282a72ac2530e69228e06e88a314252b4e3d38ad29ca725f40878a171312187a70bc7931c2d26064fe89809c2f12c42fb8bd997b226026efc80b1c2e27824dbc9fd136d25be6ef896e92d727f44b54e51994a0e42727ca0f125a0e32499c9511265393611f829a9c971bd43c98d829c931f4c3c44e4793821e4c70b4e458d1a25fa721c42b08c93906614898e98e331c44df4e3f8cea383a4b6c9e712da145a71ecc99120d38ee2f18d809c7333c430d497f92fe01ac71bc0b1015a1bc271ac9e713c938ce28882809c631d84682497f92fe38b67168ac2991b08fc3a8871e930b261464683689c5f12842fb4e2d908e2b82715c4b11c53326c2fb4e2789c633ea6ffc7af15a527ee6f0838c92ff2b844bf89fa9bdf2fc44be497f80d619d46ff8e2112fe2afa532c761106925fe5638ae10d5e1ab42f1885313f227fc4fb8a0d13ce285c4bf89c5125226246dd85f714ca37ba704c7510e352996713842b110e1f4c532861907130e2439a4a6594ca0284510861f09c6139c55d8649154e03445ef8e089c4f29940508a211c4e187c1c8838d09ce0d5c5ef4e2794ca02845108619021e2a9c3248abb094630bc3998e2590720e2a62ac85513f227dc5068a1713d624a462a8e23871a30bc1c548c19182022a710cac715c2178c31d863f154e2aec42789f7142e26244228e1d159d387e271861e9c3b138c6cc4c819902213a6ffcdff15c138463a5871a9bff2b1c2f1885313ee285c4c4861b1bfe192455d84e31bdd37fe4fb8a17131237626f7c845159d361e3dc8874956f007c0be894e956719d46c34aab993235e2505c7930e1501ae708806b13f720fc56c48a78bc6372a44fcd0b06cd22763c8871c8dab19d4435406b9bde2b0c6ff8add00d62adc36a8aa710a627dc4538989125227ec44f8a0f0d5619d405780ad1b96043c41d886b071a0f6421584808dab22740358ab7155602b405580f7072e1b540ab489d955e01ac55b8e110cea37fc56e885313f22274505806d1566110405780ad10ff375c240406d87ca21aa035cc991bfe2b74708867501220234036806b120e2acc433886b0f220f645698e1d10fe1e1c2af801f0302220c1e84e1d8cc621fc3c34e15816202bc70a4e1b909e1e446c34e1984a60e3a70bc89d1416219a70ac8331c271f7c5694e119bde2aac048808d0d121b4a707c8510f26361a706c3d91969326664c8a0a9c171bd46d14e09871e20e43984e07942a249c1b349df942e277a702c7ff0f0d380e07b81569c03361c4284dff8d3a2aaa6fec34b06cd37ee1ec879110e936fe26c8dbe9be703346f94df981e20dfa6fbc3b106f937d61d580f7076137ce250860c9be3088c6254aab955637be35f8ae09bdb1e443854deb8bee31444be4de981ba0daa6f3c2530e61379645389e9069620f2655ccab13d524b64fe892c938727f44e14de384460d9c6438c4c9af735ec42a4de19322377e4d789309bbb262c50689ea95571b545554dd99b962a9a6e3c5db1b8d2aae55f8ac31ba62b6455585db0d5619d46ec8ddb954e371c4294dd9815a02ac0a780cd1b99375e1ec886a9147228c4c28dba9a7334e46dd4dd3907e2b8260bc253182b0c9c13f4aab820a2afc56185db0d562aac6e98ad895572afc33a86ab182a2abc0828ac30bb62aac60b8aa695572abc0828abf1586176c05680ab011a29a4092834b018a055c1d38aab1bae24c445189910c39375e1c7825310822b3a60ac0ad015602345348c151bae2b64091839f02ad375e0828ac31bab) (ReplayFast.packedGroup 6 0x2a1c011499b94d2008a4cbca670045025604a80228127024c0114047808e008a022c045004501060208022806f00dc01149479432008a04bc0970045010e021802280d3251c034400f928e003a47fc94711fd022e4d5808a912f26ac44b48af935622ba45bc9d9116d22664ec88989127276444946ff93ea1bfa448c9f5112123d64fa88f491a327d446848ad93ea22b2486ca07121923ce50388f2928328144a0490b940a242a473c9fd11cd265650689ea818728340614991941a265a49bca0d126d233650b88cc918b285c4624951942e26520e1c9510385230e4a888c29277254449d48dd92a22372464c9af119122ee4d788ba92af26bc4cd4955935e264224bc9e7092d20f64f9883c92a727c441e48e793da20f2466c9e91079232e4f7883c8dff26c437f449792aa125a464c957092d23164a984968387239c0e140c39192030a461c8cd018522ee46580c28117231404548b79186022a034c8bb00d122d645a8068913322dc034400f9132003a44bc897001d224e449800e912322440074d338dea34ca617c03b185d2f7e01e8bde97ff02b45ff48898056222263fc6f518fd3ac61d38eb0822f00ec08b432d814e0cb2195c0a70655078e05281e283c302940f040e38052038a072c02901c90ca60538328845700ac11542278056089a116c02b045908a6015822884bb00f412e44eb807e13aa276c03f09d912de01684b6896b00b425a44b9805a12e22e0c0a90b81013e013804e809b009c02645c38152170a028c02700a1038601480e09e2f0e6468f4eb9872a3ae268bc0471a2d359e01a8d669ac700d46b14507808e141a27fc04709fd140e02385028a0b011c2824501808e1402269c03509a5016602080588bb302c42ec40fb806203ea07fc03101fd03f601880fc820300c40804343815e0d0a1a0c0af06810d1e0578346869302bc1a441f7815a07da02ac04100a9015e02080569877011c61d411f8086047a091c04302450486021812084d701141354267808a099a092c0430249133e01a84ce820700c40814345815e0d12134c04504d109b6022826c89ab00d426a44d1806a134226bc03509ad091e0198246848b00cc12242438066090a76bc0311dad399e2bd8e66884700d42114f15846208ec16048898dea1bec37e800f0452222450288f09e2720e41aa82270e193c463d8871c9e1f014c0aa4f0d8ab619aa785c55b0f193c262e285369e0f10146db4f058dde1ba40fa864e9e07156c3c34f0183de121277fc82d0b5620d277ec55b0fe21e1a77dc0e7035521e643c8441170d3be6029853c9def156c2dc4edb80a6055a490c9fd12413b0e0cb847e9d771ec43c3857b0e353ab60e883d099d7178c5bb4c118baa1bba5ffc87519d621da4f2c5d5106127163d587ad00f526d65f7887493130ad41e748bd917a022a494c54f0f0d236e17082c090f32e1c76f8b8311b62d8c43c83a1072a2bac5908853069627fc4fb8ead13ce285c4e28989108e2ddc087884516fa247e2718ea090f33b7c5c188db136a2c8442889f913fe27dc50689e7142e247c4f289291312211c5bb8ec306320ccc19c8ebb108e2ddc1a58455157e28f46088813101a16ec3c88bff10f22e125ffc79114fe2afc51e879316f62dfc76d81ed013e2ffc36188869db711fc1ec840306ce01ec1098edb17fe1b1437785870e4130461d98c11108a2df2761c34b14fe2afc51e847d09060f640fa836715d6015c109810f1d860a6a76dc7870af61c824dacedf1706236c53f8abf147a0ffc75c847d08fe2dec19f8333170207d402b88451db61dcc4da4ef587ee21aa779c30105fe0e2a778c0d907ee0da2777c19306d13bb66e5883b071d22e603489ab11713bae2f1861a9dd320dc3854ee787b23b9664c88689dc72034770cd4713c53b7e41f8b869d971b9c41a4eb7905a16144194caf8942144a46dccaf07462e0c1d08aeb072a2c8413784550a12236c5c34eb583e61202759c6f516f534c619f876f1d3d236e1a583b3157a28ec53e8ead1d6a043c42a89ff13ee28044f38a17135e2714494898911b60e3c1c682fd108a2df47608ea109d2139c75981b31a613ace09a813100a2033c455888d911a003a756c7d3110e211c42286ab16ee2df4087885513ee285c4948989071e1cb4310488f865201a4447891692bb27d44ae4ea785ee0bd41c54caf957e28f475687691d722c841a58caf06723acc5c1885513f2283448f8ea707b2100c1b3807b0426132438f4ea79d6e3a9c575810f1d5a3ae4590834b0ed232bc19c8eb3170621544fb8a1712520e3c1248333157e28f423f83d1079e076c0cb8ecb00f60a8426482330e361ec41604caf9d5a3ae45908ea715d63adc087876908fa120c1ec81db195e3b2c7598b829d9721546748eca9dbb03341b44ead96f63adc7538aeb021e3b745c1885513f2283448f89f7142e24a450089af11b63ab419f8b811db60ccc18c898913fe279c4f28455076620345c387d3108a221c5be86ab182220ec6e5495b940e256a756c47d09060f641ff81db16423b2c1a583671d5a0e3a76ec7711d67191c43049b596fa29fc55f8a3d109e3acc4fc87d3141a2dfc4da8d0f18960af4109826d0541304653f8abd14fa2afc3e988870d5630445bc85e30c3a186c08a872d1d7e0e2a76dc7910f262e1476cc40510e93ac63b8864d10c1))) (q (q (ReplayFast.packedGroup 6 0x41ae2e586f0a0d31a3435a86eca0cf1704034897aa0cb318420c8d6ea0c707b4240506194d62e6282fc63b0d123f7282ec72f106e186a82dc3e910d541661f390578f3621a282ac2f905fe09fa829c2d710d141461298f3e849b1bf41268730a02f405c3c4504f893615ec268504d92b622cc1108e98a09719b4824d0090c1d40b68168512a08f17742fb504589b640ca821c4cb0c5e181a08bc0b5022d410637a8bbaa07f18c430542f785ee09fa104c209055140f6658892aa0771c743908765099d40e667f806ca06f33fc1b4503589961832819c5e50c350c8e191879b101940c624a8546a05f273c3d0502d9a6e25a2815c5db0c3540a66c883e11165409e1ed8f66a04b402433650238b5a1582805d00b0cd540863d3871aa03f0b7c3c4501d996601b280dc721203329143c65017948a1c7280ac1b10719404e4298bcaa0230a9c1de500f8a8e1982806c04b0a2d402e0e88670a013066406380fa97e7094c4288bf31e7d0f8e1a683e2a00f1ebc43d43e387c63bba802c7af0e4136461a683e31b21400e0268518a0030a9c3c44fff87ce21a416683bc9ffb1e7c50b4ca784a6329a7fdc4ad0a352abe5578017003600644f54ff9836e02ec0b44ff7809604d27fac2fb0551267e3428899133d3fce0c98ff198620da27f7c01913613fb600c89f29fd7214c54c4f5b9eb6038a7f4c1fd05960aa27f3c0b50bce18727f2c33d1069348601480271a4204ca7f1c4cb0e453f8628d8ab89fbf249467381329fbb132c3034fdb9cc20f847ecc21517ed3f5e2f380bb0c393f5626286069fa73b743054fd181ae05a2606c5e118193f3e61488ca9f9b1bd46f14fcb8b42186a7e1c8bd1f862f6a7e4c87710ea1f146034fc7820a36ca7e2c0b507193f0e45884a711193f0637c86f711193efe2ef85e111193ef610782be9f77176c5cb4fb9930a36ea7dbc8cd13661c327dac1590cd93ece17c82ff04f53ec624789949f5f178406b8d7a894f177c25385f69f5b337449c4fab8bee12843904fa989621c426ffcdff15953e9e15987889f4b176c30e4fa38bb6239a7d0c34d07c63e7e06f83689f3b072c2404f9b8036005c0224f99809609fa7cbc7a71f213e563d987209f27012c28d4f918e961c727c7c2231862398274ac2230e2127ee43b89fb10e535b67a386970d3235b2735c69310ee21cc1768e631d2a39ac3d787c300f6066c0d286710c1e3e362d78e669cd71a4c43b887305da398c74a8e6b034a01ec61a8671018e3c72735c2ed0d26398c305860f0c821624268807b093639aa7c5c4b1163d3e2637d8f878dfa2f727c2c6771e893e0e6308bc29f031ebc5e143e1869a0f827bfc36b0be720dc2f9870e9efb177c2f0888a9ef717ac4484f79959a2a3445f4df399da33bc3878df306d53dde2f489949eeb09441268bdc9ee7084c6c649618e3e1c6c175824287c30f8410f836692b325844ac4f6d8f5e3db474788729ee317ac2f4816317b93dbe19388129edb1f1443a82e905be1c843c4878d098a16c46b54f6b8bf60dac25082130e3d3da65e187af0e3a21cc43a82e91d1d3d9e193845e9ecb0e944304f6390a62e827b0ca5915b23d545df4f5f86a6239a7aec16517ed3d6e46888b49eb315dc4584f57885a2d827aacf470d4e1a946b6cbef1ad93d4e1a58994958f2b1c00d8017003226aa7a8c32714493d3e25b800f12bd3d3637a8b9b0fde2e727a5c35313293d261a6899492cf1bd437c89669e8f21cc43b841917dd259e01f859909da003c4b34f45896617da7a1c6f513293d062f1861c94d70f6c5354f3f86a60e2a79ec2af0f153cee2d485b30a793ce621683df08bd3cde15e8d0e9e6b043c57a4f3381f2104c1bd4f31821e1882797c1d103013cb602582809e571f2403d84cd0e413ca6187831304213c9e15e89c50f113c964e287869e4702742d7878f14ba0afa790c1d502453c7e2d985069e3b07440bf4f199e322ef2740c0331d01382e5d88b191c162eea78dc1d50249016605580589e331e4c5d44f13821e2bba551c60d034e181a539c06b0d2229ca54fc34305ce2a6e16d8788952f126c2608a7e94df00745374a9387ca1e4c53b8a8f99fe21a2545c07702fd2a1e37a82531507265439986178c2e0e3a53fc78714ba1f4253dc721148b08345224a778446315a539c6630d2a297403d4a6f81e229b61be837b05d20912535c34d04460d9a534c42d08bd299e2ae849e94bb1e1c170878e948b0b741214a2586a610b4129838b143b337c22f4a1997a613342af8786942f08846254a0d86963c4a011ca550045281e5208a06940b28f450249fd946e27f24faca5d13e927ce52c89f293e329844f849ef94a227ba4f6ca3913d927ae51789ea93d328a44f449e7949a279a4ecca4913b126c651589b0935f28cc4d749ab948a26aa04fca25013d266e512899a932f288c4cb4041805e010201bca1b006d251e012894680b300bc02c4055805e015202bc02f00ad013e051804e809b028c026405181460142027c039009d013601c804c80a300e4028409f943a027a00dc01b013d006600c809e802f005c04f4023952e008a503ca830045281653f802293fb29dc01149f5953e008a4f9ca9b004527c6551802293df2a4c01149ed94f6008a4f5ca6f004527a6535802293cf2a3c01149d99516008a4d8ca6d004526be53980229357) (ReplayFast.packedGroup 6 0x2e1c2648bcf09420d2c1ae88411776216c42e8ae114c20fbc7278afd074e2c641298c89019a037c8848213148a0d9c491891d21f222845f882c706420e3c1c5807b04f20414215842d00922d2c0a7819707ad442638e87a7178543e62ed8adf1542297c48e892517e234dc648838f0716045421985f70cea1a044598bdb0bae13a437486ab0c3541c63d3882a99132e5c2ed8c889c9f176c06e8c89930a17ea06ccbcf11b212841a588411776210c5cb885d0dea09f41d183a716c22bf41f78c8901b20da44918c1d1c9e1c2a7efc5d70a79393e5e78e4f1082210c5cb88d9094209f41d18b61074e2bf4087834b07de21745dd8c8901b20da448e8bf1218e33bc4a5892519ce34dc112821d04de2b7c5508a5f0f3a41c47ef8b7509c636646ce85e721f13f7e4208843172e2364250827d04de14240288fde9c9f1e4c72751018932141a7efc84110862e5c46c84a104fa0e8c5b083a715fa043c1a583ef1fbe0da2509c5d70de50366112821d021e0fbc37a834b15be2a8452f80cd01ba03640678b870c1644045098931138e43f4863838d0f3a10d445a88b311222f6c2f284e70e5e16742d18497131e188a880c10f0dea2b7c5508a5f21f243f450789b70e1543fe2f188e6a1fb19d443750f992aa1bd43ce88b5116222442f284e70c4623242cd90e7210f26544954c89979e2d841f78bbb0dea12841a58c8906cd41c61f788ab115a22cc48c81df0656119a13ecbbb0dea1c041a58adf15422c64129822318ee26cc4de8c5117e224247058731071e09f427184e91de60454087907091b30d2c1ae88411776216c46c8bcf22020e9c1d28b1916c2094c87c83ef06ce248c48e88a118522fc41c5842b085a2d2c8438bb10dea39a43c8879304f61cc45e483190fa620b2843c71f12c208dc52283cf07ae3e0e0cd842891b30d2c4208bbb10862e5c42d885d11b22c6412990f9210e2d2c87e879121fe3e0c5d88e691be20f6c4d98b6117e20e941c79107821e2bf287fc79104a60d2c5708a6107b20d9c734891d17622fc465c838b08323d5a87ecb1921f22eec129834b10ea1c6c1ec836712462284614827d21fa382a843cae114c2421c43a8873081a3a32843c8d916320d2c4208bbb15c229843c8908707b2103c7348cb91761421e46c885d10b621044218b9715c2298443b9087170e2a8c4da8bc291b321045dd8843172e216c42e83a3074e23645b050878f22176c1a5835d17762b845308b1921fe2ec437a90871be143fe38f8cb9148a43ee0ce83d4a1f3084c111910691b30d2c1ae8ae114c22bf408790f922122d2c88588d912560e3421590fb170e43fc098845906d1442e57e90f906ba2b845308c8b19de0da41ec887510ee19d48858d85170d442e3068e8f20120b841ea5109869610b41ed8c0f871a303c49551078e3e2ec2880c85d15fa43e44218b97021e0d2c1ae88411776216c5e79101123a43fc5f88b87071e0e343068aa304a610ac8048b190746440c882cb61085a2d2a881c3d107ae0b7c21451018696216c1b5836904260fbc38f8b6117620e8c1118b18a1ff176c48e89251a6e339c30f813321fb136427180490a762dd287dc60d0c0e402474790f787a20b7c1eb4e4f869621045dd86f510ba2b7c5508e4f21ea2c641d183a716c22bf41f790f70e16128487c83691242283c5f350f9819a03743068b86a1ef26f460e892714220da443780cd01ba19d43058b86a1eb0d2c37a8df11cd2094c4d983ef18a22fc4398838f071606f475f4e4f90822eec7278b3307320e74879cb61163243c61ef8f509c9f0d4c4208bbb10862e5c1f28e6916320e8c1d38b6115fa10b45f3810f1c9d3b86770880aa1df071437550ed87a20f5418688daa1d708fc38e504d8b8241344bb50e987e6077c23350e7871a431c21a88bca0cf21a443383f307e215bc83350e5936e2484871c70d21c320e41b350df839607da86ec4b10bba436e843870aa1b308fc3d987b106f20df40d2807a97eb08745fa50d787ea1e7c43450d58df20d3c4ca50d3807e22cc86550d18c5a181a647c3e50cf20da464785f8a19f0e5c68f50cd839a047a865c59f219307045ed50c7871a0bf41c750c58bca136c30f50c3819e0d441b44cc58c1618340d48cc498933ccc62450c18ed2014c29d50bf8e2a1c5c2c650bd8032006c02150bb8c9218ec57550b983ea055a85bc031006a18426aac5cf1aa942d62668e109fc302a40518fe0a167175437950b18f7221ca857c5dd0cb942b619e8830a15707d423f50a98bca2652853cfe90779429606e8ff0922324441b450a3840208a244ec2131139428606e8132a13f1e4c405502f917240ba84ec93b1429426e6488952a1330c7c22f509783ea1bb284ac5a50bb1424e28f849909a14246344860aa11f12742d684fea11b1a8c43b508b8dda1bcc2d485d8a0ef323c2fd4e818c8e01ac3b28e811ade1a8c6b04fad9f5a21427a3cf470d4641da844c6c10d7a3e6a843cc1d11954216111827ca10702a4053881299731f0c65c4e379c6e2e745288d5ea10306c40f1507f833e1bca832c4ad0a2538de83287af006600d4390406b80d638da83ec031006a28f434e861080d702b4058806b0de541ee34e860aa0f313342ec50779e8e26d420b8e8ca0eb1a7443b5073807e00ec30f5071917a41be454804ea0db0a0413e82f50659)) (q (ReplayFast.packedGroup 6 0x226449f516189c6457e37a8ddca0fb00540098011140a18f483e51498d02219a85cc10f01ba303a78dc64b217111a61be846906fd31560088013002a315441f89f3108a211c4f38a411e3621544fb8d370d56005400980110d7226ac2f18dcb1b024524514515b92660e3a70ec5e317a9315670e88870026004400a915b13d6110c222809f0b1e10ac1a58a231436009441f8845108e27cc4f38c551481323e2ee8c8ea2bb11c4376515b806200cc1be837f08d2221a70ece1d145e00540098011107e27cc4238a41006200540098011006621141be837f13ce0e541cb83ff136227a4519885304a6043c1a9915993ee455e5f8838e87f3226449f83f89c3b005400980111c3a452e4238a06a21f1b3c3354073802a01cc3bf85609c3b443c8ab80150026004441f89f3088a1f4c362884513ce21544fb8d3722962814739863f0c7627a470e8a38a29721544ff8c291d8227dc69b8bf1140207b4309834b035a288c50d8015002600940089159229627a4090810f01ba0764863861f02b222ec46c514b806200bc3248a3909c6187c39a810504a6452c0a6515990aa27dc69b8bf113f2322c1a58a23143600c401780250dda19d46bf8c0d1452053c08290c711b2187a647c0dd191d455e3e9910f035a20dc511801500260094008883f108a211c4f989e71482179c2f2885313fe30a4397873109d22f7a888c8cd13ed443e888910e998f094c6638850a2ab0ffc1e7515386120d0a8a8c0150026004433a868d1356453e2ee85f8a29b3a9c409514b874228aa8a4c9ed006200bc0fa8649029d0636232818d08bd451e2b6856f1b8145168a18461031e062c6dd5143832a06446dd51418bba35fa89fc31f1de6203289ed0d30c3d42560fa86ed0dde192484a513b87ca3b9289cc0d706d1442601a8033221144de15d8788a26b32c43818866a26717bc4ca51318e0e17ea897c5f506d51c0e64589950e0617da896c7a714a144ae0fa8484a253213c4f95127844636e2892c6c5013d448e37b86f9111541de11184b1189a0dac41b9076a24326142ff511f864e09ea88ec25304f5446e41b85faa233138c02580dd0bb6248c48e89251a8a34dc6488ce70a3236042fc8d5d0b761aac33a81db0ddd2a3e5478368a22f0044018802f02ae44560a981eb024929a61938a68a227254c4aa8d989b7b176c06e8dbd1b95260e2588223130544463fb8a50a21f027c3fa8a50a21b1e4c011510b896612ac5fb51098f221e4c3908a48a1fb233450450f98b5e19c280bc79f07e221ba7c1c62d0c153da63d987b100f53c4612986fb071e044c4484e8181ee0dea720c07700ea1f3a69ec3d906fd313e30f8e410e65116e129810f09c6012c6cc898f1326228446e893304fe04d422d8390930f1dac29f48d989ce13a45ee427d8836107403d427990ea21cc20d841d189d03664208843172e216c5708a6111b2128406c827915fa0e9c13e8bb1130e2f0a512c87510e61c740d48d3c930f1ebc63088730e3a0ba4746427981b223644208bbb10862e5c42d827916c2043c250834b144a3a045c385db01ba393c2fd845992fa261c5f888dd071a11640984e8197621bd45708a6119122e942f18e6b169637bc43a88771d1e1edc5e14def881a103c6f74e6b885a421c1c64def9d1e01ec2c48872991339ac349887710e61034207858900f528962508ae114c228947b48b86944b043c1a58ae114c2176c06e8e4f0bf60f641ed897d10ea21dc5a58bf1197206741c6896f88560f4213cc843172e036446c84a110820e8c4b78b7504fa3a045d840d991b212841a588411776210c5cb885b10ba2f3c06c8bb104f21e4438e8a2515fa043c64483a312de2c645ba825309960e3c5c3892b0bb6037464585fa99132bf410984a106960d745708a6116c20ea41f78233047a393c1b38b87123a132c26684c51a6e2dd403d89f109c6366407785e30c161a545d24a2581b22ec442d82790f221c741098bcf06960d744208bbb074e0e9458c8a4516c2094c1f78367123a2fc41c5842b085a2d2c1eb83cf05d23e0a13cc0d917622f3c1a588411776210c5cb885b10ba2b8456f8aa114c2297c13c8bc91912240c495894b13c237bc1d383a516322d8412983ef064e0e3c1c58bc3144a09ec406827f08ce04140898115085610cc5a58213042a1f4c3ea804903b6343c38e8f111e6e2f6c0a782e1111a01ec24380e713e137be644892b01b22ec45e788d909420d2c4208bbb10862e5c42e8afd021e0e3c1298b1907462d841f78def1c9e2dd42658b86991303645d88bcf11b212841a58843172e2174645901715fa32245b0896f16ea132c6618b8699130fbc6448e4f170d405e6588bcf074a2f945b0427981b22ec45e788d909420d2c1ae88411776210c5cb885b10ba09e45ba84e312de2d846f783a71632094c80b89c1138e322c6448c6912aa2e1c2ed8dc10a26186c33a90258b761aac37450178e6a1f4c5e187a7202d37be1f784e306960d7457e810f1c9e2e1c644898b0c3e3cc42f186ab174a4244344902499130fbc6588cef21fa3f4a4b7c843172e21045dd84e311b212841a583a507462bf458c810f04a6012c1c7896f0a2d09e606c8bb111b212841a588411776210c5cb84cb170e176c13c8b61074a0e8c57e8b19021e0374129838f1bde17ea13cc843172e236406c8bb10996) (ReplayFast.packedGroup 6 0x1c45178031006634f40088013002a315451b842d135e2984215806f1ce6295452887df216e221c22c8d50a16f44944434e73802a004c0088e6313e6315451b8071145e10b44d7918313ea44247724daf8bb6116a6c4c1db1b1129665308011002600540388a2f1ce60d4c4d7918313ea20e452c8675216e28f433c89ab0d7246141ec883f13e6214c4ff8a03185222948bb842b070621144438daf13cd45de35c9176a30b01c4517803100660dfa8bbcc55146e45dc2305183806200cc8bec40b06fd29660388a2f006200cc1bf83d910d6283c66e88531cc629628bcc9e92253043c1c84e73802a004c0088e731cc627cc62a8a37085a26bc530842b00e228bc01a803100660dfc30683d9081628f442a89f513f232c489488870fa627bc3ef802322123b8443785bb0cea1ba2894c0150026004435c91811355449636191249ce701c45178c55146e00c400a8013002200cc894892b125e24b44998ced191630a44a68a0310a629641be837f073a0e7c1ec89b113d2118422f831b064e0c840ee81df14aa45f442089e722f2292437a91831ce628128c1ca231436009439987310b422f6c45984b318ee1c2c10b85771f7e17da8bcc03500661d7c38f5129802a004c0089179129a3374894917d0715460633c886aa2f30e340828071145e315451b8031005e0054009801100660dfc1ec846103b6053c4f4810f22f145fe2ee86790bf145f60388a2f00620054009801100660df41ce89b104a62104526517b87d60d9c8b9c2cf08bd45b61658bf6a29718c4306511791ea08a283ec94b1ff732c46bc407180e2298266bccd708c13cbe18a845080e3004400a8013229601c4731c83f14c1354615d844707ad116635c8f2e843319d437640719cc628f422c8a290696315451b8015002600444f980710c9228e442a89f913ee280c6778bf1114a363c7ec821908663a9c23281e111d623b44568d509fb30d2c21a81150719086662a8a370696398c51e8015002600444f98459145201c4324885513f233bc6c789f71a6e27fc6a28a390bb60d745118a1b006200bc10c88ab17b6137c30d861f0b2a041408985130a3212b4251804d04de0eac0a686e31fb245cc1b34fd99446286c0128f9f843e3f6210ccc55146e0d2c7318a3d002a004c00889f308b228a4038864910aa27e46778d8f13ee34dc4ff8d451472176c5118a1b004a354445488ad117a137c30d861f0b2a044c28984ad094622d444683eb04320d9a6c7c3ed1f3d354642a89f91916288c00a8013004a00446c783d907de0fac4fa8d511165363e42a89f913fe33bc6a2836906ce035c5118a1b004a3fec4468215043201346c74ffb9446009425184db1b82144c28b856f22da01326e8c85319b611826a8c4ad1aa237026c7c8b3228e3fea038c35d18aa11645148613222e0eac00a8013002201c44f9409f9ba23602038c26f1cc628f42ed861308b228a41a58a23143600c401780250022214c4fc89f71406322c6778bf11a6e22948bd8071029e0414092907d218e0e3c30e861f035a0f642cf836906ce230406b81fb11f6236412e407198aa28dc00a80130022076c0398071135d01ce2168d8e80e3116451481eb03b6398c51e85db18aa28dc038806f002600448be83d908c210ac530807303020f5c8bf8887061e027c3fa82c0a2ff00d401780150026004435586df0c36136429b88451472138c4f340738d1a1ae4439866b0dd2221c2d58072a2fb116451481eb03b6398c51e834b18aa28dc8be8461071a0e2c8a2846507d6044c08a8ea714c2288c50d806f002a004c012801110ee36dc33a818107a2111c04f858f108a3f0c12c89e6a2fb01bc008842b07a236dc0c0517b98aa28dc7318a3d10a6280c45289f71a6e2fc44ff8c2913f233bc65885db08b228a41a5835d1446286c038806f006200bc00a8013004a00444fa842907de0da41b380df01ae41f40a781db08c2119c6cb8433086a298442289e71112317c5ed88bd11662454340832b0f3221ba83ec6130696315451b8015002600440828125039a0e340e9842d07a226ba812c9f71a6e27fc6a284e31b0240942894e6388b228a431f8e7288b341f400880150026315451b834b08b227cc8bd89f522ea281433a8e62a2f7004400a801308b227cc83e867519ae0d2c00a8013002242947318a04a0fb0044009801508b227cc83e8a3d01ba35ec2ed9179940e211c530517587de429283ecc55146e004400a801308b227cc83e8aab13e941f634e8e6288b30d2c00a80130022210c520810f22f641f406e84591b7a26141b48d9f0d5619d449289ed19ce191c8bc4459908629048bd907d01ba043c1a58c55146e45d422c9150a2f7210c520810f0696315451b8015002600444fa83ef22f618f43238a3d1472367e06e85db1c9e0da448e89251a6e339c6cf517b98aa28dc0088013002a27d41f7884314820d2c01a803122f619d44c2860d1409261606e89851b0945ee62a8a3707de210c520810f069600d40188611147a03746de83690d5624946739179826245de0ed86eca2eb0054009801122e70f641f7887713e945c63c9886e98ab315453048d78266235c1c7516f8ed621828b6c21f11651b561ec86d4a2d71e7474a857310cd45a605b8166a2cf0fd482b516582160e328b1c8531ba2187a896d12d006a00cc3b18722927f)))) (q (q (q (ReplayFast.packedGroup 6 0x343a4e2c01113893a1e0088e869ae700446b94d69802235a2680c0111a0132de0088cb69abf00446af4d6f802235ba64ac011192935960088d64980f00446034c39802230e2623c011188d30260088c0880f7004403d4c038022300a5f7c01117dd30160088c04a3071bd44664dc3816202b46e15179835206741e951778b1213428a8c57b0abd44b61728344a24b066c0bf511b899a183a864c69d10e542de16e82bea0ef067c2404f59882a3d6443a503986963282726c3951c993f0e2ca90c89eb327bc4cdc01113361edc746801113362fbc7a3c41d10ed3a761bd837f073a0912731c0111e8d37de1f7886e97eb12cc2558bf49b1307dc37748c98fba1d222a4cc5f09ce1524464459f8c3e167c30e4a519896285c5284c5584a23ecc3984a61821a18740da813094b318746c4813094ab0884528c21717ed29362ed85fb04462924255836b06de20e41a891430e1a224416c88b4949308741a7836a9483043c098431b81ba0c6a51ec76d10c128e636f8536946f40e462b4a2f8fe644da515c04b216e3e4a4dcc8190ddd0c6e25889b9063528a609784649447043451141c382c610c40e14a238d5e3e92190c321044209ea50dc4e309624032038c04b00e126ae1ed8521869a39a2257c6791c510c6e11190771072313213bc4a50dee1c3a13ac5111029077e2e7882a80e3137428b406f8cd600d62db87868067128c2fd4031864e0fbc74e402f9962252a012c67510cd004e17e8012802b08140fd836680270bd422f4011935629540178a49002244b45154011802a0044009803513ce01c4517803100660dfc1ec806f1cc627cc62a8a371446286c012885713fe27dc5018c2917e2229422f846106420c6c129838b10720e4439987310362298413b85a1031e15dc45f4035805e29244d58a55006a00cc3a5871e805f005400980111cc627cc4d58a5500de01c45178c55146e00bc019885313ee280c5f888a51472117c18c81df13da37dc52084af0ede09d41528249073645e2257cc55146e01bc00a80130022398c4f98a5910a6280c4528a3908c2077c4f68df7148227dc5f88a5108be14841698d3713f2322c4d884af063628f45268f590c9228a27acc5db00de315451b8a231436009408781dd1b960e4430f859f049622f47ac8fc29bef18cc52c4a5180de0054009801114b20d5c1c68107022628a431c8a06949b005400980111cc627cc52c8853140622944fc8c8b00de315451b91450c66281a519c3570be717844ca4521802a004400981df13da315451b806f1cc627cc52c88531406229451c845f063226ac52a8277049209d44d88253149a1d544f787dd1dca1d244fa85210f5220ba257ce6314b201c45178c55006200cc3218df684eb00bc019876f053d077e62a8a3700de005400980111cc627cc4298a03114a28e422f89f919da26ac13a827705ea17cc0ef84af0e221c2c0fd82710dea0974195891991f624622f9c0150026004473189f3147209d413b824918aa28dc03788531406229422f831913f233b44d58a55005e00cc1678321189628ac5268757053d077e62a8a3700de005400980111cc627cc4298a03114a28e422f827504ee0bd423089f919da26ac51180250be6063c459891703be0cac51e82711f5109de00a80130022398c4f9885313ee2fc40378071145e3cfc4d78ee514a109d600a80130022398c4f98c55146e01bc4298a03114a28e4230845f13ee2fc44ff8d4513f233b40388a23143600941698a33031e15dc45a88b111ea09d41c8838b036220e41ab835511221294387822704ee0c6c28d85170b2622f213aca23146615dc0128c55146e01bc00a80130022398c4f988531406229451c845f05a611840c788b312ee245c4ff8d4513560bd40ef832b147a09d425891098a3642de28b85930b8528ce62a8a3700de005400980111cc627cc4298a03114a28e422f82d308c227dc5f889ff1a8a01c45178031006629842f984af0ae21e7428d89f504ea460c515837d14660e6c1a989e9025a0e322f9c0150026004473189f31472298462a8a3700de214c50188a508c2117c2f981df1409298600a80130022398c4f9885313ee2fc44fc8cb100de01c45178f3f135e21ac528d18313e9077e511802503be22cc48b8031006601c4517837d1356398c52c8c5505ea0cac137863f0761077e52c8c55146e077c31f8a288be7005400980111cc627cc62a8a3700de214c50188a5147211844fb8bf113f2322c6768a231436009425885ff0bee062c41d85e10bbe17cc45a838b03f6224251cc071145e00c40198d3c9357005400980111cc627cc4d589f500e228bc018803306fe442477349ab802a004c0088e6313e6315451b806f14b201c45178035006200cc8c1837d06fe28cc42b83d906a627e44ff89f7140633b46458d4517e222941c6845f08c20c9c515839b13d2043c094812d140e18b43198a3d147226ac5268c8d149212c422c88090a3526ae52c80150026004473189f318aa28dc42b89f9191601c4517918314660d4c03789f717e20e34018803306fa0dfc1ec8a03114a117c1938a2b073627a40878a070c5a28f4230812922a218cc51c810703be0c9479f893704b229442ee83bf135629840ac8e738d7219b2528c0150026004473189f31446286c0128d7b0bf615cc2518bf688b312c488d8d8280df) (ReplayFast.packedGroup 6 0x1bd43854101823604040ab4a598696176c08780dd183624ac4988c8b19ce25542fc867514b148e603580190036005c4fa52378a0e48d629d853d0b021352919c4432461472e1898f9b80d63e6a6dec34b1b791fee035819900f51fe63fc809d0ff54136054904ca32b20e48ca4a55805629525fac02b17e9236601f88d89eeb00f47ba454b8a96472a647c34d191d3de65258f78a16b1eec85a4967892a259a791c5b71e453f0e0548fc2a19700fc86542cd8c5a41ea06cc83f01b1082616682089f7b0c2c7de45018b5a140285bc20d216d433606490cca46301ac00c80170036279a917c06b0032005c00d89fc99eb01ac67a4f9b80323e6a916c2430e41342e6858dfca457101443b52298996183a913c353071d489600e82391d0d488e1f78dfca443322c6e0521f819e0daa90ec2132071486e52283cea433007407d521787b240e290ac3e5151d484e1ef8a68a42303dc907c39b06f948361f28868a41708fc904c39506f1481e16a82d104f548161058266a407456c4e4520199622f928ffc5db1c2d321e1118e95190e398249fc20d04890ff649f83fca3d7190c30551e7857a1e228dbc113071d43d607b837e9c0f322c6768e069b6710b46d950578736190c07b8edaa0671e4c87a500387e221a27f3c6f903f61c32774d1b70fb5396e1ec837a9c5b084c6dc4e2193f21bd470acced0e1532a6654838e9c270d2c60d4e079dd217da6ecc987220214f26e9c4b31c513726455804e984b1bd43984ae187b22b66109837895871e5c4584abf84460d2c1f78e0717c9140624e8500952f1e44612497f831e1182058c3ef1b9102b64e988b0811b131454b406b92fe02c405686ef00d61ae4570406b811a2afc035862d158618f47108ad892ff02344bf8abe993706f430e4add87e62b4e341886a959f1a0425685f6959712842fe408d811a2b8255dc3f120ad288618f9032815f1e6c192880c815703840f081b51fcd028664d8dc0811b02840468add015a02ac0358e2d0c9619242ed8ad9157628840578e29109e128425889f913ee2b2c6458cb11a6e17e40668845159e138c30f810515a605326d0c8a920052b4e72d871b0e420a4c3bd4aa78cb2219c2a087910f0d02be5108e2d014201ac3258ad90c922aec2ed8e15015e2b3c3a58e2b159502be51080a100d6192455d8e2d1c2602ba510c08d15ba02c4056867523ce1bba057c0af016220c43c885db1aea2b4c56540a18142374c8f540a19ba6023456e89f91962376435580b1015a1bbc33a8e2d0bb6322c55385f713ee34dc087861f091217e406d806b0c2617b40508a210c9e142443588670aea0b640348da112be0d548fed135096d37664fb8d371c5a176c6ec51fb913626b435851f987e21e6c7724fcb8b463f2a8edc23906fd34d60258d349a8712846a14cfd99fa45fa898cc992301391633c8e009bff0f7c4344ddb81fa0dfa6e1c5950b46202a04fc213189502468988de8811f1574335408d95c221148fc8dff1ba62b645678e2d011a023c0488e451b862b1c2f180b1015a1bbc355806b1bb618ec04f8aba9bb72b3c37a8e2d011a023c0488e451b862b1c2f191f90f2202c405686ef0d5601ac55f8ddb0c92476c55d4ddb9ba62b64716808d011e02447228dc3158e178c05880ad0dde1aac6ed51f99c8a21ca6d2c40b1b4947de2588c7c9a33429406e8d18a3eb0b4c22f51f389c6178c6cc51f18f5221ca8f7c17d07a947b60a38102a3d7213c56c51e98bc6027e04f884ea3cf023c04680910cf21ae456351e58bba38a28eec79323b9478e33c8866a3c300bc23051df82fa19c28eec70b183a284443351db89c612c430d870b23b333b44c551d7932a24ac60d51d582aa055c0628124a3a703dc30551d18e1e20e41b551cf8a7a440429f51cd8a0e12743c351cb8f62130c3c385b5093d472619f882ca38f102c1e746179076185a8e2c1a71ace470e00f80fca3830af43c651b986fa0de40d291b8a37f0de48dec407081201ea8ddc37d06f21c7438f81a50b1246e6176807aa36f226c4ee4c018efe0bac6008d0ea36b0aec3fb8788a3670aec1e783150f1146c6433886b0f320fa445851af87a20f5c0d482df00f541766288d3720b946b61ce839f00a93b8e1938ee29ef7162c0d4807a8bd317a47bd51ab832e06028d4c6bd0b71469e8d286a31d1a34042068874a34b21dc439840f1a01468e2ee8bd49e8f3d1c5f751a18c1e1c641bf519f8bae18ec3744dad8f3a36b28cec33f1069466e3448f82a3332d7c73e8b48a32f00b40158710a32b28cc1aa8890a3271c14870519181e203e40c050f9a1f219b28c7caa70032006c00b89e8a2bf0d2c8af518d86960e2a8c5c1a501f546268c3838b071a094c0878af2a30f2e348288b3aa30b14b46b35033864a22fa13cc489206500460088278991300446444def802237ba624c011189109f6008827ca113004484450bd802242f265cc01119713da60088f68936b00444da4f5580223d5286cc01121b128960088a24998b004466249fb802227ea7e4c0111f9135b60088d6c9f3700447cd4f2b80223caa7b6c0111ed93c9e0088f269e6f004479b409580220252792c0111e4929ce0088a728127004404940438022010a04bc011012d01160088044808f00440234bff80222ffa747c0111d1d1f2600887c89d1b00447464d0f8022)) (q (ReplayFast.packedGroup 6 0x2e6a9b7c4e30bb6144c634895298e331c4612536d886e10e45ed536b847e0e541c0508d87ca2d2a6b7d08d1add4da636086bd26cf006499753658b02161c37953638f2636e29b0c33f0eae0a8a9afc41b0f8221d29aed0f91cce19c29adc60f019a3fc29acc6931f9221cc3d78cb9033606949abd0f90ce2399c3075355906220ac18182db0ec60d029a9cdc10bee17745c452fd80f64be497e53518462495a9a7cc9917cd4d362c392f89ab3175c6ac534b8ec64aca9a0c63b26814d261ad88cca68f08ec1c053458c62474a8a5c0f722953d760ae8f5ca68701a44e887a4a6831d3c946509da13a0efa99fc62f25194cf6199829aa67713f40235339803627ba998c3ef08c14cae9959330a66f325443e5335860e20c2999c5410cb14cc60eb85b7062a4cbe00b932d803627c2995c5b703ae0c5400c532987d2223a993c83310560b9c1a0532591ea22d2991c7e5110d4c861718378a63f06840fb531d8036005c00c8a06a6370f7c5a84fb5920e0efc33a8fb4a633069c07e531780aa14f298ac07b099a181a674c04b10ae33a40994c658096319272dce5b10d54c4e17183428b4f169c27f53118c7e4c3e951860aa61b08e41be530b80b20552984c24123721c820adc6bb02b54c1e19a882e9aa70e846a953058b164c069808481034601ec981c2e1079d4c062c582e700f606741e85065a28e419297fc5db22c54bf6079837aa5f719e432f52f98826104403d52f78cda19ac0ba855500f508661f7894d141e11846bc81db04314bd649688e70df6388a979c40d1311437e37990df0dd14b966b992e510ea21cc978c6a504f94bbe16f82c287830f141e0835906b60fa41f38bf6a5db10541bc88751a1a0bac2c587caa5d71a7c4e252e984620de2973c87710e64b963df827c998329ac37a8cc0a5c7015429b52e18f223b9296fc2b900314b766188d8ca5b7100c200807aa5b30f646fe52d790f64b56207840d00f54b4e43b8873081e32e2672c76919c94b468d28d73081a3a3a6fac3791bea0dfa967d19106fd4b362718ddca3eb0b648fa517385aa45ca965c2b1079d47ae3f087e3002d300607591ea80d701ac6004f7b80d63dea8d6c06b235946be03591aea37301ac8dc51bf80d646fa7a3c06b1e8d469e03591a6a34b01ac8d251bb80d646ea731c06b1cc500460358010991301ac6444def80d637ba13ec06b04f942260359088997301ac65c4e3780d638da7b4c06b1ed126d603589b49eab01ac7aa50d980d64362512c06b144933160358cc493f701ac4fd4fc980d63f22795c06b1e553db60358f6c9e4f01ac7934f3780d63cda792c06b1e4900660358018802f01ac00b401b80d6006a747c06b1d1d1f2603587c89d1b01ac7464d0f80d6343a4e2c06b138939960358e649ae701ac6b94d6980d635a2680c06b1a0132de0358cb69abf01ac6af4d6f80d635ba64ac06b192935960358d64980f01ac6034c3980d630e2623c06b188d0156035805480af01ac02b4c3b80d630ea03dc06b00f5300e0358c0297df01ac5f74c0580d63012964c2d907f14b1e2ed8bd4a58b177c2f08bdea587089462582d906cd4b063aa87e709ee1d2295fc06b0d2a1a4403d52bd86fa08c402152bb83423a0295cc34d17a9312607b8c48a56f0ba412352b585d60dfa7f6c06b00363fb2738c06b0d9a1b3c73852b380d608fc875871f0b1246e2958cc5117e2368c41c838ea55f1bb437885830bb146f603591bc989301ac740837d18920ba40d48424a55b0bb41758380a55700bc6ff52a981e60e5c1bd52a790a63fbe2168c729d5b01ac5f78788937b01ac00d8fee823f031408f490983ae3ab21fdc2530dea088c38789b3137a31445f88909124e3094399838b071e315413d836706d616840de82d108ae064445e83faa05b40b430f52a58c16183c31d84d0a54701ac34d869f00f54a868ca88b4a53f1a44338529d80d6005c00d899aa5371e343c3830f057d4a660358019002e006c4d7529791021e1a94ac42d1c454a4e18682bea52301ac34b869904fa26d2947c06b1e8e21ca6b6c06b1ad94a3603584cb1fba1c6c38f8aa30b160bac03d4a3d874628f2945c5ad093a157a461c0210ab20b020adc06b0aaa01ec347816f0cd90356459888d01aa056c46152898dda1bbc31985d8a47f073491f5287833e07da942c4b10a254a0e0cb86eea50305d41ea527f856a1e2293ec7d711b149ee1a98e7aa4f3094c12c8226a4ef06ec1e2527587e20c9422f486f940622944fc8cb107e625fc4375273916222d445e88f5141a44fa938c1f50de131ce50188a513ee2fc44fc893719620f7c1a989071bfe416479f83bf077a15dc0c488b10026080c63951698cbe19640dd9168a4df1dbc41a526d888a110c557526b867a1212934c5db22230d4c8885267941e26046e052658f2216ec4154dd99bb2498e035829500a949861d38edaa4bf0464049525d905a496e16d8340a4b301ac36f81f3138a20c205fc0bf02cd495e13082a0a4ab0ba41e7525380d615742aa817502fa01ec6008094a4a30994108524f80d61dac2eb864722de1ba41d283a300aa261c29e84991ac54936258924b89c634ca6bac5db1ae949261a98b1aa48f43f4433524583a6112a921c6730cd606740bf5241968a1e4c59f523f819205fa91ecb2d16422ca47258b1ea17b01ac00b90bca477) (ReplayFast.packedGroup 6 0x4f1c99784c527aa501ca0493f9012e4ffaa04d407278e308497b866d012e0ad41e4878905de207c39c87fea80f220ca04532f851630049e38a8b0512501ca0681d727f24cbc25f89f0a65f50340eb828b278e501c1448d210f0e16dc997540da80e0a2c5458289011e502e61089f0a80f220c5458449051630049e38717051210ac250808f184219ac50280970aaa3484422884720761da49188a071fda26c42ed8ca7193a0d2c0668aaf21f346f41bf4c01a80e43e49ea8a8b281630049fc828b0512503425e89f0a81b413c9958786a80f1ae4a054c01a1f22a2c1458289062a10f4a038787209e14b42958c010c1603bc86f53a1a7422f22a05ca8b05160a240478c2113e20a2c5459409a5ee4cb615a88810f1143e6545828b0512108c87c91df0cd6501c3c388850b6e4cb2a03c31517a60252545d3d505164f1c5458452a7ff005c4f84a8ba7fe4f541458a8b0512132c26686b9278e19b4786817f00ea065c949878908a619ac2ad87df280b176437753ff85164f1c14493ff1e46075c00b801b28071ae44f853ff85160a24047938927f93c367868016a7fb34849fe84ce95174ffc9ea845305120a2c54593d50d725006335866d209e4f749d853ffa78e0a2a488cb4b166621441a689109517108c87c93f115163c8c3354a8b88462a2c33853fd80f24a6a9f8c3150f0d0a2e14493f105154fee61093ef0cd54fe600b85af23bd4ee68ef89ee851721cc1454df9a5f237e2145c28b17854e1e5a58353279134862bd849b099d0a2e69093f927721c5c2159387099a4d740ac93dd107e4fd4145834b16554e1e441866b1cce15ec24d85a5270d461e8c38b08a7eb4be41bf4d21a7ea1132513cd21144d4fd635c93f4a7f3026c73390f8a7ef0d341ed83be98db31b45185175970e2d2c5b08b3315fa2f341a69174a7eb19b433581cf1cce4fce04e844aa7734ee414493f1a6ba05f49f793d51786111c5f59338a7df399c24d8096a7734ee45e153ed8db620c29f5c49909fd4ee635c93b8a7c70e6c1bd53b9a7c64d740e793dd0cd615ec24d93b8a7d3005c0114a8b8036005c54584d4a7cf005c4f753e588da1bca9f1c42327c319ac9efc6b917854f76063873aa7b73c644344bd797ae37fa9ecc52b0b02135a9ebc07700f210926d8c51f0932134a144c28927aa00649e38db0a78b2d541f78b26a70708d41774db19b620a249ea93829b630a249ea80191b621c5c9e246258c4a13fa9eac1d7039e19b29e9c32716a94f460f9807a9b634f1c04c8db1004200749ae817f0e7601dc9dcd3b109a136c614480211b624ee438b93c3279e00640bd81d70cde399c2aa82bd099e1e243a787610ffd4f3e18893cd856e08429e1c447089200629dccdb10512108c9e193b8a7973c645e053c383ae00642239396a7734704337817b270700642238bc29b630a249dc852b0a5a4f0c38b8db11cce4f1c9c18018a78f0c5418687889b6336c49e381d727894f2658c8bbb194e2f329e3c66f02de4f1600c8cf5061a08429e1c02109aa108c03b8db0a78337fc5b053bf90a22f329dec35321b54ee601084cf00ee15ec6d8cdb121f3075c0e7866e9b6300740bf86708e7706640bf428981361cec04e828908a50b0e5cb8bbb1b622dd2144d3b90e76027404d801d0d9a2fb433590f90a9a05fc03a81990336065c1618289276314b43054d1d869a34729cac3e5190d0a2601084d10e2e4ec4422883f05121dea145cbc1272a27e449b8b2b1a3a2d0a144c21105160a24242844aa77300849dc854d0b4a16bc9c3d387099d4eee5c085db17214ee639d809d01362fac22953b796fe17ec9dac5db171d4ece59d85db16714e6e366866e8e77027439d90f9079a4e6c38b93b18ec61d2c9c553ab9cda1c3c59593a584462c429cdd3ab274a4e6a9d7c46f10614eb61cb8e80a73700849cd866aa75700843668beb273715349cd53a9909e2eda9ccd39916654e9e04e938aa7332f3458c8bb1044631f239dc09d0e7643e41e6884127321c5c3b3938aa74b16bc9cb53a3873a4ba21fdcbaf153a2b6c5dc8b1716620d2c1fd53a195be2a8458c8bb1177640cc599539f89c62db29cecbb509c62dba736ce6d17514e164db9384a71709ac108473ba716026c9cc87170e7643e426584cd079a0f240ba821100f61cfc9b982ef0e830ce43bd473b8d6e4e649c4939d0e2e4e2c01084cf0e8215ec8e0866f0ff20f3439d8210a73b1c5c04e80210cd619b4424854d079a133c108876904d54e6601090f927321534334939b8b4a4e1c2685399a7164e5e8e08bc2a72b213c5df53938d6e19aa9c8c37906fe0e6c07e538f9c522efa9c5c6cd271e20fc9c5538fa71e153496b538f8cde0f2443d538ba7161c5c9c790f9099613341e683c902ea21143bd821100f60a24177538fa7161c5c366809d108a4e3c3b4826b04220f34336538f8e2e1104010842b099e1dec2bd8581238219bc1e683c904220a2c1bc86ef2663076c5958bc1177e213c50188a526622d629c6c34b194d1d0638b8021099e15ec2c0866f0b720f34281874104214e2e36688450ee64e2629593878a5a1ba29c2c70b17514e0e35d81c90dd54e06294937f8b02133a9bec175034a0f529bdc2531b294de65ef838aa6ef01ec2aa8f24a6eb1e243d589c5250346f49405373862211420e6c1cd019204929b8cbb90cf2))) (q (q (ReplayFast.packedGroup 6 0x3e3c80584230c161aec3368199247e18ac4254f8fa76a51dc3aa8f8f0fa61f8c8f587e1003226f49188fed13b251fe1298c709f1f4ed4a3b943f0a5a51f4263860b28de156c7c7547d88461e1aa3ccc3318ed3e3e3c4947925be51ec1578f8f247151ee03d82bf01de0252a3cc0f901e201ec7d389f0a8df19aca378670a8ef413c3bc87dd0f0d3e3e00b89bd25323fb455789d9284e3e3aa3acfa7012551ce9ee837ea8e32e545dc8d8116e549261a59248a8df07449ee53b5a87e2f0a88acbbf276a3272537c15714de4452a36d04f09a2161c33554638d26358aa1fd43f0a5a14aca31546b866e20c2a34c6cd0d9e5062a33c01702fd518e35c93f10dd150865a48b5f085a5082a30c66b2802026c733543fa09e13442c38c018d7219aa3a0c42d16a90eae1cc837a85130eac1448c010e82504e41f8bc294e71adc2dc42898e820eac1448587137629cca0987170e9a40ec95f883f270d504e14493f18b0e1a2426a4a738512161c3a08a730e2e4fc2997c01913dd29ce14485870e8226ec1d586750942135426886050d261dc43ac8a73237a216c1bd4a73a7960ecc99783fa93771d7c3b584d08e830a243468a731376131425f871707563004a09849909360a242c384a1287e1a3c03d94610e82518c5df5465861a0c1c17754638cea51223a0c6b50ce60f341e482ef060e21243a08450a8c31a3c00f842b088e1104a31801b0ce60f341e482ef068e22049c885b916561b845df885119ba2f0410c8b58a87f26ec38b83ab14e63004a09849909360a242c3868f00f650fc33983cd07920bbc414946093770eac5398c0105121a244dd4c0189361e349e38bd3079a19cc0eb8c0093770a2434689baa8ab2dfc5c780a1177d26ee1d58a7328260a242c393d928aa126424d867509424f2ca32868f00f6519c4dd932f179d26eea33867307920f3442489bb087a006c39c85b89377114418382ef04264f2c5d489bb0e21519e223801b110216e2a32cbc328c7111c366801aa8ab51543448288a8bf0ad43c654558512161c26b8755075629cc24d849927b2517429684a128be19cc34783cd00f62feca2a5449a8922e1aa30c2ef266a207c2dc801aa8ab0f241e6945524e2515c4255455977e212c736945517520c1c177821318f9517e1d58a73093612649ec945d03ae2f0c9e38bd30fc2006aa2ec4470892006c36687eb0b7129ce144868914e5282e5d88bc914162f3aa2dc7630ede1342a09c1d728254f26599834b279151664fc8ced2755515e866862aa8ab11440e981d70c55514e5ca8b311c262bea77bc6cd0fea3bdaa28cbbf2796513e42889f91c2a2ea2a25c7df0f1129ce14483ab0b0e358c6b3874f0ec229cc347807b270e2f0a9efc2b113dd4e1e9e382b50f121e34998c55b0ffd4cb65958d7916b13c8e603840d1f9129ce1448d631ace1da429587170a5e0eac2c38a730d1e4cb403d4a738b0e1ae43468441085629cc99886f094e711048de91bf06fe0ec40a086f087570a242c38a730e2e4f7c9e38f2327e20eaa791c02127fe3c8c0eb801a87570a243448289075629cc2158d670e9e1da49c3544981422e5a8c2c6630f0e16dc3ff452f8c0246121d5d3df14e61c5c14485870a5e4ffc1d593f18d1240ea297c663110a1e1a1d5d3df14e61c5c14485870cea128442393ff0d1e1a243468d67230a14bc295874f0ed201ec9e3842b2892512c0e981c9088a0eac0aa93f1284150765a3806d165d4fc6a0e8a0f2242214ca1793f1289b241c5a7544ba78e10ac2258f0b24e24a5c2ad926d263a005c8c78a5914095126a23844b25f250b41bc544783921bc2a22c0a114094ffe00f855d27fd510e59994419aee2bf2a1fc6b70dae4cd400d543d8d1e01ea9f8c9f913ee322c5f88dc1230d4f7e9ef93f0a82f2e142ed8b94a7e30a249f8801f282d44865a38b2f07ca4482a1dc06d165544865c18b4715f22cbc06e834d224150e6507943799ba4efaa1acb8501422e52a19c1a703520dfa9f8c2890d124fc2a07c09b281d50c6595806d168550ae59d810f15c94fc653987170512161c6b39185207614ac3a7876927e250aaa17cb39276638a2a16c4710de150ae2159386a853084404a53f18d1a161c81d868f27e2504c9ee86731cce027422586f103ea11c4236837902054fc62c388470d1e01ec33a9413085612845e0942b08961bc423881f508da0e049f88b8317262cbc52c8af8a7e3214ca1489f913ee322c5f893f0a85710ac186830705de0f64a14c86b2813507450753f1a30e370459583e5167130062db801a94e7300414494090cc64fc40eb942908a6221453954299ac60084791801aa8130a243449408a8232eb45db86f528213c2e1598f0b0031509e1f283df163950960658092a847329c580542196922ee45e58bf3162d507e59f890716a950764968cdd10a22d1c58a9051176d300614486891801506e97c837aa66b0c5499a5419803600649f3541789364ffaa0ad4111517325c9e58a8aa827026c0e78e670ce550465d68bcb23ba2f12a07c09d08a526ee4dd8c1d192227fc4278b831b822e4a600c2891ac6108c6008bc2a81b3a1443554099ac6108c00f93ff851619ca997ce6d265d4e165c28b9501422f2a997c867270a283a600c01f05161ae43394a8b9962219c5e0428b833a073c0bf428985120a2c5458c010e2e) (ReplayFast.packedGroup 6 0x4f63448d66818b14bc2c386750e2e128428f84cb0ed2512409e8e190d6a4be4a22862b034e03141bc813b01f938665e786b50c560414924885313f227dc6588bf1292a2c0470c8b40a92b01b459954458b0e4fd209ec52b0a3e14bc33a94450d6a04f431581a7018a03f409c86f0a88b21444fc8cb11e162f3a09ec52b0a3e14bc35a862b06fa0ec409e86f0a86b2d3c0508b50a71f094c73f512183d20eba785c86b284e533458d4ef7819214bc2c38f8f0e2e0a2425086891ace211c28f852b0ed21d84785868917062e4c2ed8bcb0d1e01ec35c8675286a49c437881ed22424e3c97c837f292a3bdc00b80fca86b1a245c18b9317962d1c33a8b5d24cf499c4834f0b8b0e1a3c03d86890d7219d4250949f286a1bc4a7b81ed285e213c4fc8cb11e1652dca1d94730ce53c2ea4a8ef71e164c7400b9444a9ef214463989f701422fc48c354f5a8423264a06549f8d121ae42c3867509420f64a7a92f924e2214c4fc8c8b196221aca4f54f5996a5082064c873019153ce4148482a9e318fc8e94f93831e119a63ac84f18ea3e4aa77c6b50cd553b61be847506fd505635a866f0dd218dca0a54e5a5f24822a6acadf14be2d2c5e494d5179d5376295851f0a5a1ad4375862b03e648fc3365115a22a2dfa9e8d2870dd9443e51394da9f771aec33740c98192443c5e14df99f762e1a064d4dd1f1e37e488780c90e2e4f42a6ecf8f1bf21334a3e80c8a98f1b7c24053d180de531c9e854b98db652e29e8c06f290e1e249b389f127a20c0c157860b27da3cac0b9866ca98f1f8c9b354b9a6aa1e22a3ec6bb0cda51d40e293fd903a1bba6fccf8f01921d8469084cf27fa1e1c3c685810fc2533c96f40c9a21e3e3c38b80c90e9e3bf4a5c84cd29da3bf4a7285ed0ca21ce43c49487054e37e492493bf179e2f344fc8cb119de24dca63924915be2d2c599947d07ca01b40c494dc9bf337e44f854ed9f1e032477e874f2972133435d866d0e7251d2a72d4e5179d52e669084cf29721604a6754eba4924efca69c9f9126e51f2a67c6bb0cde071437740c9a21e3e3c0649041099a533ca7594d30cd953ae9ee919b109553a607a931080df156c037549b855e0cbc17740c9a21e534c9c98f8f221e212c264949b0a3e14b438b866d0c56032402194e7a5be50a2a72cbcd29b32b7ca6c40358ab600d2a71c66d0dde065ca0a54e185ca109aa6fc1ed0ddd5376434886b0aee267c3cd82d720722cb2a6dc3e3133d410669084cf27fa1e1c3c693b500ee0074820809b0ffd536652f8b4b29aa2f22a6bd311076153569538b60a937026ca4d86cb0cd9534e35a884aa99f4e4c35d949b0cd94e4e2ad9392a8531e248e594290ffd532e33686710d9a399aa61c90b1fe950165c68dcb15e54a0e57b939d1b310b4e40982d310153fd61e18ff5077d443e94186cf1f1e530ca6588450132026c38b910f0cda15ec0e2817928ea024c3c2938b0ed25012a65c6cf0136399c33554c38d9e026c887866d0af6399c3ef9474a5073e3c14494c3099a132c35c866d0cd6532ca678bed0bb25344941817ea9a3005c0b9949500f5533e35c94b70cd553361f78b34a9971ae4a5b94c98fbe221aa63cc6b14593b0e0cd8ec2a98b138c6d1518796762d442169186a9871ae433593891a4131ce55e8a3b16722e045a7947b18e541de0d29076a983037464e54bf968e2c545db8bc521e22d72a5ecabd14762e045a794bba54e2ce2a5ccd2127fa4ed400c54b79cce522c3668886a96b4c9411354b3885a2d6aa58cc9d032638a29e9d3d3161952be08988d8a95b31bc69b94ab972e2e1c6e78afca9530314021547b885a2d3a7c7cf8f28c7518c439529f876229b2877c39506f941060bf92df0b6e19ba7c7d3f11f1e1aeca36866d0a5a14ac8774f8f9f1e52a494f8bcd094241029e8d3b50aaa521c3c482af28f54ed63c3830f0f194a7e9da94a929561adc7c793f127a24a7c3be852d098e4d9c3f994870f120abca3d860aa9574fc43359401084552a69f886b928da19ac336852d0a56108c37581c52801410642789f919da282e5d890411415529e15794a30129529663d8e56a947097c1084e57802e395aa50d4870129395e91c92310032276472b8022a93f2e545c28b3119862beaa4ec22f0421526e04c87ff28e9526604c87fea92f2d140368b2ca92b1fdca49c2af0f1152460bc8092a91f1e4c906548da54e2d5294fc75d1dfa4f4482784d128da1e1c94f80770fe60744a3353d19dfa358c26a842300f21e3480592df25354ed67c793d1276a2f0aa30c23b06f1505637781c503ed0a4e1bd829306fd4ed625093b50cea161c268875d1cda50529dad3b50d7251829e8d3d11785522e2d88e66a7a33e3c3be852d276a4fc4a30935d0c161b3c9ee53b59ac6108c6004f8fa76a3e3ca3191f09f1f4fc47c793d12016413c296948983da284a9e8cf8f276a4f44a2d876f067e01dc2bd84d328da19c4a378f1d0c1647ac9f6547d96962f3c599943f87ca0f0a9e8d43f276a4f443f187e126cd4f469da94770a5614b47c7947d098e284c85693d0a90f4b7c3c44f8fa7e23e3aa42c2b30f193e3e9da8f8f28b61dbc03b80790af6134ca36867128de402c78e801d23d61e2c15f860b066a4fb2a41d00b0aaa51d4a40c6bb0cd951d60b7817928ea01ea7c7d43f276a51dc3aa851f0a5a)) (q (ReplayFast.packedGroup 6 0x19b40bd92f7056a1e248e587d3058e30841ec94a7293a50a47f69231155e00dc4f6884710a2281c4ff89f709c640e46148d37123e1cbc0898888a7c34454062866b0ab619b40bd92f7056a1e248e5871718424c343f793890f121dec9dcc7df13e149561a08830a22b2f0c9dc93e1018a0a24a65817b27f644543b7904f17d600643f682b704be0cd418b5115818a4ee49f0930d028a0a2492a9469056e44541e753a78fda51aa92ac0c505124fbc1589255274d4fee06293b927c24c3414486b91cda12849f782b1079e1034a2853a7818a1ae433593ef1cce0ac49d353e1a7c22f0a9f7c66b0cda15ec0ba807aa7c303149dc930d028a0a2460094cb02ea07e438b8701094215ec733807b013a163c16382b10fde4e2c1e7824904de1da41ec8401177e21444ff89f71a8a2fc45958ec5069640e401d838b045206f44788fe1117a10cc5ac53b9818a4fec7c693b8a7bf05ec1eb53a5818a4bdc9cbc40d10f54c3696580c505124c3439c8f36a61b4b2c0628a2f108a3bf4144930d270215ec33483d107ae0b7c03d81a526ce0754a125381a3be27c2986c0c5108a502a965c845178544561ec86269d8f012c0878ca893d34f3413280188fdf0ac4108477d97762c645ba8b9716c2116c57e4627977e2cac5d493a52071052e15e83d6828b031414481450296161c30292bf06e746f476390f8829705140a5863d212203c407c8289107e03141b98627209e542a313c4c7237a01ec96589f086e71c5c266885b237d0d261ff93ac829705140a5852d018a180c1a4946d209e402c8ef86b70c4e1ae41b9875728ee2f0a1b9c3730ef9189e0a280c5029614b430183490c5a53c482791df28da30049cb86ab0c4d0d2638b84cd21f10d165b68b8f15ea376c588414b828a182c07880f9019a474c0628289068a0d240a587550eae413c268946d201653bc2c087ef13e627b44f489b1140e376e0878ce88fdf1adca878019066e437a0a5c289018a05141a4860b068a03c40a5904f0efa51b480586b90d6e0dce4f8823104c24f321a4c60b068a03c48e983490296413c3bc805728da402ca7786ab0d6e0dcc313c9f313da27a44f38a07021e3a4a1b9c23100320adc12f8335079e0dcc14d414b8c1603c407c84c702950d261a280f101f21dcc26391bd00f60f3c15a82b113e21ae49fd434581e203e4266814ba37a01ec9ef83ce828b031414481450b0e358c6b391bd07a205f4a314145851203149f791df222a14b49c084d3099e1c5c03b80791bb60d140a2874d0e961d4432783491f76189c4f7814b0dde1adca87414b8286052c98646279dfa1e1c3f79508868b189c3354145a22a14b42698717018a0a249f791df028a217c3258e86828b0a2406293ef222a14b426984cf00ee1c5c03c9381028a4f847dd91df238253dc04b9508828b53bc327850323be376c3bd839b241e05141a289ef1f7630043fc8a730032544612f93cc868b47049da8045068a0a6aa87c01904ca0adc39c8316aa1b27cc04a80970126529288ac0c505124fbc88a93d923be541ca85d39713e13eee0bd8fbaa99f033464e5115818a0a249f791150ebe1d348ef883f282a2f0a88ac0c505124fbc88a874f099e16044228717018a477c37494cf0d6e1cfca8553cda79a0062a85c9f1279a4d9aa84d3b526cd4456062828927de4454a848bc323be47044f855098ec2133c2c095069bb70ffc8678ddaaa0f1ae437454f78fbe4dda88ac0c50e2e0a249f791df0942518c3bd84cf1d7201dc2c094f7222950568e080972a094456a0a86e921be1adc90780cd222a54163c393b50ffd53de062828927de3002a31c717099246f487c83cf07a21fec9efc2b527bd4fbe2bd8423237a1c5c1e783d121f205f43fd82b505624fba062d04128c603129cac35316854c86a37860a8a3f216ca7f82e906f5031606294f70c7a424482093f10a3e1dac990451f818a53dc31e909120824fc428f9321a09e51ba28fc0c52082147c250877126422ec45a58bcf17922c649ca8b32827b2c64599813d16c14c86a7b84c7018a18f4848828901f201eca82839925f24c8423e5505818a53dc31e909101f241049f891d32a0714ac86f54f7818a410426987590ed6108c6b1851f09422ec45a58bcf17762f2437a879306a653bc6fc90daa08353dc9ac9040aa032d2c5dd8bc916323d445b054f7a0821a24a7b54ff90b60df2a7bd041099a03143b287670e9a1d7c28f94f729fe540431e935d0c15540631e860b108601bc06685d90de607d49248b9717762c645ba8afd04a6012c08788d6a9ff03143b3874d0ebe147ca7e535da8de4d74733809b27b953f68798bcea9ef410426680c50e2e53dc1cc94f9a5f20de2a7bd041018a1d343af851f29ee3814a7c54fb96b22ecc7a88b10a9f3402ca7c4e05a76a01bc70254f7818a1c5c3af876520821334a7b8e67013616bc2d294fb0c06217c1be54fb8c16474c07c81f70dd543ce5a58bbb21e62f22a7cd35d27ba216430554f78ab6176442c860b23a603e486f5041818a1d943a6875f0a3e359c8208bc2a72b1e4c9ca54cd844628daa4fcba7161e2d5c5358b28a88b2c348788b549f1f10b45ab4ef7885a2d6270cc91d13572fc49c7451f907e031209ec793135503261bf8379073e03f2062c0c90d1a03247c780c50e9e04f2062cef7179a3bdc0648f8f018a) (ReplayFast.packedGroup 6 0x32aa8bc5db1c3d44de3f19136aa274bdca1ec68b2879543e31b9270aa13156c3f08786aa0310f4a2d54b98d12181aa52c24121f10cb645e8915065951662ab8096a85f155c00d532d9d224d528bac3d107aa0c3416050cd9122243a820c637212d2a2e17484288eb327ac4f389f3271a26c21e9c85113f2322c5bf8dbb171d0a2617483d2828b031414481450b0e1a243ac4289818a2114144452d803605ec33942c599624cb45e04289828a1a2406281450cea12844249448818b05143468289107e14b4a5281450b0e0b14144950f09aa007c21180c50ce61a3c0bf809b2a1114b6a5281450b0e0b14211868f2a410a26a5282c5028a161c26a801f09ae14b49ec8423018a19cc3479041028a161ca5282c50512211c54550938fda221a144c1450b0e529416284d5018a1a3c2118673003e135c29693d9051241060bf81c50de10a26a5281450b0e0b141448a8b88461a3c03d945f29710d1e5ae83ef165d0a260a28587294a0b1421180c50d1e01eca2f84d70a5a424c33a8289094218ac1a38a8b17990d1e33990cd0ede2efc5d48d5902720dcca2c8852858b45d441f81450b0e0314a5287172a26410424d84bf22ea543c3b38021003e0a24339819d02fe01ec04d8099038a54141628347255e217c23f82e509050d1e1a382ef07b254029c2c859255d499e0ce8672a2eb051434695132082126c00f94a5018a05142c38675051219cc0ce817f00f6026c04c81c522ea211ca8b952317f60b7c16d848109424e14a178b83168e2d749338b92aa471ff44435517aa2641048ba8847028a529433a84a12a2e51528bad5132082126c0628673003e05140ce817f01365424a89904109360314339801f028a06740bf81c5294a161c03d84bf09321c5c33a828909421d8c8ba8bd317f6207440f82df0de21204a919385285e2f32a91c6750c6e4714a10837f28723c2a8bac673033a05fc04c809b100245d4425542fa85e38f4a1a51758b0e067403d923f0c561b8431b90ad10624714a1082e506fe45d2a89d523107e548ca5281450b0e0a2425088472a561a3ca89807aaa5719d4a2a552985b611f2a90d52100f5549e6fc877caa4b46f40645523828a161c144952300f605d48d7552385120514a898bc2aa43517c5e1551f8dca1202a8ec253160d546e5c98b2315562d429cfd39f0e6929ce2e78a72aa3308ec1be55178fbe2f4aa8ac7eb110d544ea2f866721ed1d663a6875909ad543e3af876b09ad542e16f878ca9cf4b6c1e940c5818a20fca7381450cc64fc4a3b93b51785539e062874d29ce051433186b72a1354145e154e7818a05142c3875f0ed61a2426b54cb966e2c145b5938f169952e633a84a128a926ae4d589f6818b529406281450cea128435a9454a94b1a240a240c5818a051433193b528ed5126a248bcca93b19948d740c5828a161c1448665235e0312a41c63d0dd951e607e8a6ca8ef1adc35d801aa8e70ffc1cc83cf060611f2a35cba916da2c445c78b2b16fe2bd4a34c5db0635516e19b84809e3b3b0c78e49e9869639a20a2c145093627a43355125a24a51caa28c2ef10521bbaa14c57710d150966ca8aea8e831d0459f5403909e4fbe4fc8cb11d0a21a29dccb2104462c1a4f4c6b913d14e961f78de2a61b043c76251158bb636024f4c14509362f0c364d00b00de4ed400d41458d9220fc0a28bc2937718f430541458d92031488a8145184219ac33692f702f60ba441f857b1376156c06289f113d2539a0a2c873222a1b2441f8289018a50949c0930d051203140a2857b0cd2108c82792db0a5a182c0d29102a61b0a2406286c9028a1d94a148d210af619a41eb92db056a216488181a5198944560628289222a262497b51158d9220fc14480c51d7a51da364d115261a031414493a50d924ee49f784a1285215ec96a942527f64f84a8653efa61a1b249dc8289018a44549d2942509424fbc8ef887d2a194fbe14480c528a24e929dcc289018a44549d2942528064fbca2d857b23be19c41e593b90f154fbea018289018a44549d294250d924c340a293eea84b4704334814aa7df1284a14866907ae0aec3c293ef29064fe2a01d3a5222a03141448ebd284a516c2bd91df2805509698686c9274a4454062814505121284a3b93e127dd1b269d29115261a0314144806f0d921d8ca3494290af61ae49fdd4290cd2052c1eb82b5057601ec0d289f127f64fe2364c717274a445498680c505125094a3587610d920af476882108d9301bc3649477a8a24e02364c6ab0fbe1b3c36493e1290e281c4f989e7136227b4271884f13fe27dc6148d371b4620dc6c0546ba22a509403793a5261a031414494698d72518ea8294518cd20f42a12d3a5222a031414494250ec250a42bd8d21285219a41eb82b50f0a01ec20181a52972182aa14c67107961e32a12d3a5222a4c3406282890ef614b429584c900de1ae4a82866907ae0ad403d81a10de54fee0ea80caa7c31b3c0be8d5127f14e9688a930d018a0a24250866b0cda4bdc9d2857b0ab60ad49f093fb28b60f3c15a817b18420ba4a14817b236a52947f653fba7c2051488a80c525ee0ad4336817b0cd6156c986828909420f3c61082e927de3cdc7948018a7df27cc4f589d913ce26c4428822328f14f860a29115018a4bdc15a930d05121c5c9f087630ed20f3c137866b0ab6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4be423e55b38f560514ab355b184b63092ac9c7ad2b2556be2039460a21334b45c74d198f3a21945688a4f16da2dfc25886831a3222cc4558977009a4422ad6d43d2b431bbcacac1970cd951f695f86650cd615543fd860e9e1b54247868018a86b241ca1a95a109622d3a786c7e3290d381e03c8689193e023ca3e93dd2549273611782b305dd1e8e11d833b00ea01e41ca92f92b4656a4a4d83811e1a03f22f0ca5b153a2ee45b98b8516621bd425891f7109e38a410e89f913fe17842ef88911efa322c7038d45139a22a42ff87a301ba5652ad5c04d0a3547ae0f686e523d620c2ad4c3a12255569e2ae8a5cab4b2d044838b56ab4707b4651544da89a2ce2ad0cb37120e2d32acfc5552381567694085550f19566e2ae9509226e14b2accc07b237a069c1c05281a50201eaacbc24918e1565602685710a35559e2ea9566ab27101c19d82b504760bbaac8c27d10ed14861f28520ab1f0d2c473558da3823af4ac5c55525b5562695f92f6a7070acc9c15587986603129d8d2bf2a6a03e49d855859bda1de2ac1c35b11b1560605280a708c91cee336808f2a92183ca3a873aaaff005c4de557d8b261cba2e9c5550ba61632abdc27d10f5416e341905aaaf346f4ab4c3d1079e05d4ab455778daa1bba801c79f200555d63e98de6aae715dc3855571814e028cab7c25304fd55b62eb956b0f5a42b2ab5c07b03e654aaab4c2b500f5559e3d585550d1616324bfca03114a27e465883f312fe21aaab2c03f007a1ccaab1c68d23e155862aa858c95a70fdc56954b990a227e467680c51bdb18eca5c40c5894237b4062493f85ba24faaafc683228621aaaaec4b30f3a1c2aaadc68d25cd55660fa8d58aaaf101443e5555838a554e0cb81f6aaa3175c31986e8aa9f183c3219008aa9b257c25a53c98d12467a984c07926114b762ea807a905320a46af8bcd10524cb45b08bc30f5e4f243908b4b0426551496e8b32aa9303c43075545aa8a09046039006aa8b0ba43d7823904fa155494d54d586a64fdc6d381b701762f7a650c7b90d1a21ca414cca1179e20a45a58bcd265a5354aa28bc32a92552e1ca9542aa932ccc9df8a9713f155164148b4b06a632845e68bcf17922eec5508a5f15be1dec58c8851194e27e421c843719624164aa287d5117a46c482f8b872a8f1a0c34088b0aa8b2eec1298b4b06a621444fb8bf1071e27fc6148ca7086e10e452f8adf1d821cd426c9545295e2e5aaa2c1050d6a18cc31555398aba54e40478673033a3da2aa1c23f21b21c82aa0c7150f6246e2a9fc0f3070132a637d872e952f33bc658920d152e315a1c4c4e30712247a650c829265a1d8c3b08bc30f4e2d2c58c8b7519421c84109824104724a6c2aa855d00f627c40b980ed1952032aa9ec4e325fd32a60828bbb10960d4c129811b1952012c57e4ca1979e2d2c3d3932d16660d341f28721179a2ccc1098ca0aa6b03e4a9a539b913625ec9cd5521912626a29fcc1bf27f154561f2834d0779518e460945d8dfa3c42a2cc577221d0bde12882f6a7f306d409a539b8a2e14642b685c2a71b1a24a785339a9e22bca996c71301894c0e5a183e5165520a69e4871517861ec47b4882902ea46f4a19930290534f245e18f690f661ec45e6817510524b6ca1e93038ce21e0c1ea48298f2220a2900c1a10ddd2fae2009302905321444fc8bcf16c248045994665a57e19b22a8c66527920514390938d04721544223844910524fe4610482997d64ce22a8c1450e424e3411c82410cca1d849e4939b237a0ffc9e4855107ae4cb42bc86708aa305f40bd83cb17d61d8c13493390fda025418b8551105242fa9cdd175079e05f40ba82c117d601ec04a8551093e211c282538d828a1c843328763279229149c682432a42090c00e8a4528b2111c22083c91fda0d049cd87eb0b4a20c2a2cc20b07ae05d40bd8a8b27ce00643669514a7cf1fb419b8316a71b1d8c52293c905d208dc8f78beb24363fb6215844708923fb25f5d45917d53fb69188fed271a26f292ac019058119963328bbe98771fac4184665828a1c843b193c928c6090411c9255237a0ffc2c1857d265a213c4ff8c290cca111c2248341106230ec3f5945d27cd19963b0876307ae05f4332817b110e211c3e987ed0fd62e3c4de923104a64e7a92ad17502ea199403d85832a7a111c220888124a954f61e788870fda0b02a31d463279154861ea83cf02ea111c22093c300f60d043f585c98b9220c2a31c763148a50f417182e923de0f3c2158447089233344de9231271b4e345574f239e4621ca9fdcd130482301a9e4c14527922f0ca31953913e2548401a93fb278e075c9b3553ba37a0f42a31d1c1057a54dc2aa855b0f1208dc03d87ff02ea4f1c0a553fb806a54142ae86630aaa4feca31552182fa54bc6108673270e4f1c2aa855b00f6548400b55398aba127c3c385b52a0954de8e082bd0422156c3c483130ffd54d695f860eaa6750f433655318cda19ac0ba855100f554be0be8c212a5b43dca1e552ba87a14c25f1cbe3012d14c637785310dd94f260a287631786542489b93670d76542489b936702f64f243908241047219b433985550aba01ec8d7952113e14f26a84913726ce05ec9e4814b2a554f2621593c8aa571c84144ca450512090a97ec39725f954860e99520aa47005c7f65521834e) (ReplayFast.packedGroup 6 0x1dd45b08dff203a2d2c0128ffaa20f452c3d1934d275915268838548a67b097c99e511180d21a1e4d08686a20f131c6f645498d1253946f6854929b9410615e8210a03b18ec344938d2122181c07c95029ff7308431985490cda10840ba91bd27213a4e0cf81a106f529365728ae7120e2bea2a4c23b046250f4a98940a88431a2c2e886e885870b0c9ab8bbb0a921dbc5ba8bcd08422e1c35586b51d262e5a2a4c829179a0b0c58c8bb110aa27e42a48d6516c126ae73288728a93556c5998cef14d6578c5a542c38a921dbc5ba8bcf08421aac4148bb1179a2eec35a8b971d262e1c1618b4b13562154344876f16ea2eec35a8b9709c61aac4fc89f719de34dc6c08621107604145268b3307ca40741b48afd019a18fc6a942c38a92108435b86bb26ce0cd43b78bcd0d6a1aac4148bb117761bd44d58855087a2dd45dd8b9709c627fc4fb8c2920ba0b0c3e98249062e0aec5e14e9399e244524d5c54908421dbc5ba8bbb0d6a2e5c5e68bcf0d5620a45d886f516c226ac749884f13f227dc6768d37018a360441d8df9149a2ccc1f7935a949b2e5ca7891068a932f3c2108829179a1de458c8a4d16963fec5d88bbb0dea1ad435b86bb0bae4d9c82094b9172e2eec5508a5f15be19445c38df910aa1bd44fc89ff13ee28046768cb1132a30a469b8ffd2aba48ec1ad8549095621b41f48a509ff729345a58bcf10521de42108bb117761bd45e68b61286e21441ef8a0f13f227fc4fb8a0110d621a46768c291a6e1e7c06286b51bda2e5c5a58bbb1542297c56f8651170e37e42a44a4d949a20a43bc8421179a1adc35d85d726ce0cdc8208b1917622eec7fd8b3318f637c2820c3370f222f0c3f188309ff71adc35d9367087a2ec45dd86f507fe561c42984d913fe30a47054a4d90521de42108bb117761bd45e6885113f233b40628bcd10a227e45b08bcf1bda1adc35d93670d6a2e5c5d886f5170e2f0cad98a4d237a4102526cbb119da55746778c8b16322a8452f8adf16664e647fd85f514994106ad982bb07aa4a0433481751e7926ae35b86bb26ce198c347943d1e7a2f0a213c87d090a07bc6804421884e359421047a38c86474a213c7a313562d2c5e7842110522ec45e6868927921de45ba84271666407484b8afca03b0d341f2868917761bd45508a5f15be21544fc8ced19de26540628dad2586430c6c88c5706d222c410e80cd111618242f2862d172d109e80e842717854076ad18ca303e631ec3448bb117761bd4062954902fe327a3d1d01d170e26ac5a58bcf084220a45d88bbb0dea2f3432891110ede2dd425887a316660d349a49041172e5754782534996962ccc1a683e5170e429457e47a390522ec43288421179e26ac5a5901d22222f345dd86f518f62e1c5d8876f16ea360c5e187912b661e8c97c807b03e6328a888cb8717622eec37a8bcd1542297c56f8779163214c42eb81f50dd22bf43198b971bf221544fc89ff13ee28046768c8b132a30a469b955d1ffa0d642a494491b7612ac06d91eb1161152637a899506b20d6c676955d0d0622c44b8873b0a92222a80ec9ab16962f3c5e6867522222ccc80e884ea3d73df49a4888aa22326ac210868b287a4be419e91110ede56a402b91eb1785444621089ab169620a45d88bbb0dea2f343bc85d7222207d4371805510aa27e44ff8ced1852031429b84d91c154446378863310a637e488849ab884226ac5e18c212bd2023c96d89f11c0f1eacacf49ab8cea2f3c5e68e0d2bca2f0a210c4212ac62f0a39dc4ab0bde26541ad835911151b569c78b18884320a45d88bcd17762f3ca1b8a0f1c0e0f645e186d527ae26ac210886b10d219d43c8808f0cd6051439d860f2a921f4c3c2837713e2565c10846d597861b54adc82ed2a2556e65e1808f184227c415e8f0d0f1205ec40e83d703921bba36ac6d5179d381ea1b8a0f179e2d8441495e7169637fc3c88bc313560514703947c935720a45d88bcf16c250dc5078b4b1bfe1e7c3ce83df12722eec37a8bcd1542297c56f8651170e2b7445888b511be23d44d5877916ea09bc25891f7109e27e44fb8c8b2bd656e411355eb80120d640fe83bd078610c40b449ab96c21dbc58c89ab10a1579ea1b8a0f2bce2f0caf4cc21011e27c415e8ebd07aa073c0ba89c51e19579e5e78b610cea2f0c4838b4b2bcb1a3ca1e89c52bca0ad43f087e326ce05ec1ea55e5856a566c7d391ef13e1578e34691a4a403208c9008d009f3b075c7ce55e1861a0f42aedc54d2bb61632aefc3370fc64962aeec2eb2371576e40b85b8abb30ab41e755b7867e56ccadb8ca32b4633d40f995d100f547aea1e833f0d1e27144e695b7194657449ff91eb00894d5e3498d7323e221cc6808e6503364d5a84bc63f212d109ead98c9f25b64be40cd8427138a381a971c6dd03ea4b8aac3c4810dba07d402a88552b0e14daaebc5d70a621ba40e2864903ed57562dd936e9e7b27143f18f3caba74b6c21e84809eff33b46778f7f132957461ca823b0535573e3b78b6cab5722acad555cd86c63272ae5c3db08bd572634486070c1e03e44e2807b0e760cec9f655c78d1253bc827868921a1571605480a31582138c28c55c389c63cc2ae0d2db2ad156fe1cd8af8ab7b16842cb9284ab7736b441b8aceab732b4c10e88b11efa23341b185faab6f56ccadac33f072a)) (q (ReplayFast.packedGroup 6 0x35146c190651a324442313d5970ede4d5c313559780e64d5c14c86b90d1219ac8278bc116562d641f7959586964d6aa8dd51b16d1189e14c8bc116562d641f78626ab0f1ccc1c388ccab0b09641c54e2380e6388cab6c6b92ac71a344fd551b974e2dec88a8b8aa9eb026c04e87eb0896221a4a7d4670036253aa1ad42f0ac1388e14c80731c461dbc9fe867529e94ff635c85310cda065caeb4e2380e6211c9fe86b9053239b442789f913fe27dc6148bf11a6e50d45dc8baf16922e145b98b950bb6317c71387d31c4550d6039884f13f232c435c8299281a19d4336807305321ae49fe8847109e27e4658940d0cea50d4443881d0fda1faca8386ef0c9e065c0f59466a86b05645a1893708563a14a00c353077d4ff603986b90d12327c9e4866b209e183c9ee81cf038a4ff44434e2395b62a7452d88870856388a854c5f50e1d388e1a990a91c454ec635c868f252f07cc37752458742120a600c6951801365e2238f3701290a6614c80730d72365a7d6d42710d13006336816f0bc35004739429980e61f7c14c8c0100e61f7c2f094b90532051434486b91ce719b49ee860e98031ae44fed27f2b11178603986b900e640443ef8299110e4f1c94b87890aba1a2498d45d3802e006c4fe4299853201cc2e98c010bc20cfcab18fad1ce5404603b95869ce71f7ca5c86b9199a221c924842b088649b43c4929924720f9480845e1aac61782414d5851ce517862e9876f053201cc3ef8847109e27e46588c0104de200c35c95b3110e4a5c3c493c70aba20a422592452636056c33a82c71f4e27f406580cd276217845d753b19962322ca8d941f1b764ec2364c55d0d914ec6a1a8b38980301cc3ef8c01088255b2600c0730fbe55b422387df0d7256ccacd8789056a50f498d45d380e61de42e98c0127621f7ca5c8f0d0f124a4cab6c6b9110d300603987df088230043c394f70aaa100cab445d3aada174c739cc0710e5174eab68779028a01cc73985d300f61ae42eb95a09ce719d414c885113f232c47398f0b284139ceab68073287a53dc0ba8e72ab0b01d43ef8ead05be21d2ab6c0730ef24ec63ef85d7153620c2600c0730fbe49fa14cc073053255b44e287ad0d2a54d49d8904f180155b614c81452ada5614a9ac0752a6956160a280732b0a561e03c94f6ab0b1f7c03d95932b9155b60a29585053127f64fe89f4a7cf110c9f35423a8462d02a6ec0f327c552e622286cf110d27f64d7890713f94c6e44188290cd94b0e08d8042a0d30914a1945f387b221ac91c429980e61f7c35c95b3110e365ca8493c70f1217cc22092f92ada42dc3bc8379053256da6cbc823138a1eb4ad64911ab2a54aa2f9c7df0d72211c443955b252e4f1c3c4855d105219b433a943d0be60ad45c28b4f1c7a2ce2414d475079a112a2f9c2a70856556c33a943d05be0ad416e837f019a213c4fc8d7b126e20ec2ed93b3077a4c6c5ca4549985238d43eb8c2505ea2032161c2b523de2fec4f8409181ae2fd2039c82917622eec37a82c3179a2a8452f8adf0a921dcc3ba868d00e641a46868afd166621444fc8ced018a37b45c38bc310c61944a6e879117de060c0484073978620a45d88bbb0dea0b0c5e68aa115be15243b980730f222fbc0c189111666214c4fc8ced018a37b45c3868706a217ca488ca390a9101ce5b0868d028a37b46cb8b872af62ccc0398afd297203745a583db122101ce5e48b6117761a340a28d972af62ccc4298a03114a27dc5f889f919de33b46f68b8717622a8452f8adf024e52e45a5834d07b63e84961891101ae1a1c3ca88b311d601cc6d3956183620782a81d46f0c1d537634681451b2e4cdaa5cc68d028a365c96b46878dea1a1aa24cbef0d32301443b468798962fd4385409190a227e46778c8b01ba1a1c41b883901211a1e42889f9191633b46dc870b044a1a1aa1bc4351c451a1e2598bf500d21a1c60651ef856a47baa05c69725aa21d29ebc30b041e09b2834c3a100a61a340fa86490a6241a435d91d4a7331a5c43952918dea36e293ec0f5212140765f7887a9c5b1e447164ffb8c920e6c07981f11db5365e2e8956094734a449474a0b94ba56222a4cbcd109e0b0c5e4882917622f3c3c98bbb0dea297c56f865113f233b45058cd51ff62f3c4148bb117760b0c5e489f919da335450587930dea2a8452f8adf0ca20d742a48455196221a443382d5032a15cc39d899e8a9315245cb8bcf10522ec45dd82c3179227e46768cd504261bd40628a03114a280467389f71a6e27fc6148e3519621e4c5508a5f15be2f343b985090eea09bc5b08dff203a2d2c5c38df92aba317c51c8afd15ba365c7d2861b021a04249cc80af043649f29ccc8b1116622f44bb87d70b823b826cbc5090ca21aac9a682c71b2e076ca95534d916222cc4d188ab0d6201449fc4a3987361924029934d0d563e9430d810509b228e40aa534d8c920e6c21091bea69332c44348add132a0fc445a81ff11ea089a2a4c82917622eec37a89f919da2f3c1618bc919aa282c3c98a5f15be19442a48ffb96660894658886910ce0fdc1af85732266267a2a4c82905861dcc35a8bcf17622eec5e48ced19aa1bd450587931542297c56f877506ba3fec22a8549170e557439dccb110d2219c16a868307f21cec4584ffb90520b0c3b986b517622f3c5e48cb10f26) (ReplayFast.packedGroup 6 0x1c8485b82410f1a1554ab549118c122444996809905321eccae2491180e6182405695a30ef6573c99695d51ed21ecc3478910abab1c843c38789053215542ae82dd246654caae7c7f50ab61994ae4d43d0cd53c0e3fa8f02ab8b50f40ad866aab5b05bc33755a38c124cb49c48769287a02b49c9866b0aaa1764ad6807aaa574cb482f94230ef55346339857d0cd952366a0884f13ee2fc44ff8c2913f2322c5388b0116720934963914328fb3c4445a543b96762a5c5915423a8fa4e2611e8f94a693568c5d9531b90ce1e44390823f286148cea4394d10129189e43387910c4e1c8243fc8670f221c8412094308ccb156c52e4627848250ec92494228c1302b403987730c12189c5dc8665175d189e03980ad0ee61dd49199389109e211c304826f13f227dc658862726364d243fb918303da54ac29883390cea21fa98dc315088a460a313c6510c4e4c6a8c1d2992462006c00c931d002e28144ec83530bb6460a9c4c7f50b624f2c42789f91962219c33a866aa46701cc05687730c121dd41378887271248cca46884ea4674c6ca5c9232a91b27e46588ced13ee211c32886272972110c00d92990032005c8868e57140a27641a988670bde460a9c4c073108e02b43b9860926922fb4345941a8c131a2464f93890a6207143044665909e27dc37a88470cc9507e1ed8ff0a837156c53f529586a64a5298dcbb5174e2d5c5a08793193237fa212cc0305be1092313c73b13f227fc6148cb119da189a39dca4715922eaca468b3e8c4f1bd4683931b2aca189c738879319aa48ec6ff920d0ae62ad439d8b4e8c4f32c498d8b45166a2f9c37a8cb119da2d14558924119aa21a4313923aa7fb507c98dc86710d649043c983df16b5443600b8019221a27627a5c395283539c69dd8f4a982715546094c018cd61554336808f0bc2183c30394750ff6190c17594e52011282e22184452471253e19c847a8ccb2d245c28c01172918263448c9f0c764f7430445518b1619aa162cb85172a361459840ad80e60b144a78e7100e602b44a78665058a1d8c50585510fbe1e9c98d4a0b858a282c039531ba36a566c3c49523057a27f24a7c0730d72253a7f6d38f176d253e1628073015a4cb44a78bbe9e471fb4650c443110d26c69c78c2b1b45253e3ef9451110d0b16056894f0cca0b1435c80728ccb1ee479142c5815a253c33280730ec21d8c4d882c50aa315443dd87c9102e2adc0ba88871fda4f0c8de90ec858b01cc05687630ec2253c33289b10fd6221c2208551109e1c543e489f902ea19b433a9433058926c63ef87a7236a566c3c49509057a211c4fe931d002e48c44278997006e27b44d88947140a138c12989ff13ee176c97f8c2917e234dc6c081bf1b461cd441c86fd1e223bcc2d188c093fb1124a9780928ccb199479180730cca27f42a846658f7a1f240ba866493fb1f7c3d389fc929f01cc35c80ad194202b4996807327fa221c40b881d103e1f7c3908bc1110e1fac3ef87ed28ce50f498d894f2aeb0ba4831531ba636213aa33c66d0dde50d60e2819728cd44861ec95750902448423e5401838a4f729fec0ad265a01cca288bc100e602b4996945127fa211c3b09401088a110c4a78f050cd617542e79434929f50f4347868b0f7a0cf4666894ea8034cb4a28884708561d8c42789f9196224dc950866d02b2568c5ab8b4107be5002adcc54d00f556de59c951d1e7d568e9348b111072329aad0cb7d2a3a5092abacaaf07ca4a62a28c7df0f4e40429fec0ad265a499e3449266a63727e465892a18cea5032933c66d0c1e073c9ee5011a78e0a663c490b70e4102b614c80ad00e64044738ce71177e44dc4e281751aa140460568073202202b40398299088e1124a918a0b977e156c950926717d920a62ad8a0a853302b414c8073177e1ea44144299815a01cc14c93fd088a110ca9185cf27624c6a9fec6b920214c6e5df92a1938a542214cc0ad17962d1c5db8bad0dea01cc5ae86b9108e2e4c14c8b830bb6388c808c8870fbe2efa711c3df08560d4c4738939141e3ed214cc0730d7202b414c8bbe9803176c1a988cc85331f7c5a38bcb16ba0f7c4438c01085627143c48787278e4044153855d26360d4c1de86751276285443540ad80e602b442382991cda1ae47118441110e1f4c5d98b8f109e27fc61492a11a5a573c5884e2380e6388c4238299269339b4934cb7f171e213c9348b42950727dc5f889ff185227e4129835315054a86aba88869c4701cc056884705322ea45d98b8f0d721a249e4866b16da413c42789ff1852389c3e994b9110e11047394823959a571455c46278ae60b540ca83f9133e17bc9a440ad80e6388c31394511046211c14c8e6d10062ea45d98ad11522293c5ac8b7f171e213c5e085db13f227fc4fb8ced196230a469b955d18be02b45b6876f27fa2c4433a8ffd28aa12ac56e92a1258d02b62ed84e31c4e12c46c1873305fe1f64a58879f015951469af8c072349208e3138e2300e61ae43448c9f279253c4335817b02ea1de40fb86ef104620742bc8887237a01ec1e6823b28a1565e08a88d89a33006400d89d88c4f01cc71182990c4e21444fc95e327fa19d416246278c4e01cc4238299100619443bc826f1cda2ea45d98b2b15a2293c5bf8b6d171e213c8fb84b10bb6138c4fc89ff044a5154a588ced1916))) (q (q (ReplayFast.packedGroup 6 0x1f0c9cc49f3a4ce221a44ac5d525f11dd674194b88ccb0d4c304cfcf1b45030630480c1177d031611e82ee818303049968609168e02b45e28bb7018a1ebc6af872116ba551459783db24d23d4458a40c58c12030499680730cca023c5f6866d0cd6155406287f72a4605e40b78894818b01cc332866b0aaa19b45f6808f018a18240608c131ed205bc65095228ccb03143048bcb01824cb45a380ad00e619d433287f50fee548c3ba877b292e57543908b2f042628da3bac0c500e6182433287f50fee548c0d687d30cea2d1c5e580c1265a02b45e28bb71532295c328876928462dc45c195731726176c271954b165e50743ba834d141e28242de898111ce41743588c0d0dfa1beca9047758bb62d1c56b8a9914ae2cbca0e834d141e28444c088e71c6a36ec5678c0d0dfa1bec1698bf88ccb182406280730cca1dd4a5c95228eeb328403946658cca50f2062c0c1265a182403987750fea1fdca9180c5011e19b4335817902de155444ac9f300f608dc7ca47758c122d745e58b4700e603140478bed0cda19ac0ac8555213a1e4460940c581824cb40628609179602b4a5f40c5a71250f2060c609177e03046b680c100e6182406287f50fee548c0d687d3176e2eb437a80ad0eea2d1c5e28ad714ae2f2c3c98a39011e19b4335817902de15543bf89f3108e01ec0fc8b9306720d4c4e683d910d2283c50889c3112a239a51cc609175a02b45e28bcb0f262d1c06280730fea1fdca9181ad01821f4c5db86f50eea2b5c52b867510ce283c50889c314722cbc6038b83108e2e4c7d185490e5e0d64ac14c07976e02b45e287930cea219c50789b719aa084c34894e4947302b45e2879310ce2edc50789b719aa01cc0d6834d043a211c3c98867141e270c5088bb70dea2b5c52b8b93248e22562a4872f0bce2362060c609177e030451c90cd0182182406280730fee1fd4a9181ad16ba2edc5d686f5015a1dd41378773168e2f1456b8a9914ae2cbc1a69573172622543498c0717060b1c2ed8fa312a620f44ca88cd21b6278c4aa8927126627044d984b31f42317c939489596ba2cbc1ed834d0fee1fd4a9181ad0fa61bd456b8a9914ae19b4335941102de15543bf81f900f605141638895085a3d7c5c18c0f11b234cc39784ab096627044488cef1f4222d2866c0c114724332a08c08f292219b2866c791028a18245ae8bb7175a1bd40568773168e2cbc1a69573219a19b40ac889517063e8c216893927ed43363048b5d018a03045979573176e02b45e28b93168e0f6c1a68bad0f2e1f4c37a86510cea1a4c5c18fa30bb61c0c2168fb9127225344e093f7077a303c06f8ec1035d3d7e18f825b08be30946288948818318245ae8bb7175a1bd40568b47178a2f2c3c98dff07be283c50489df136e24d466a80c10e15031630480c5177d024606f8090981f044c06b8c0e982751d49199522818b558c0624c019bfe3d7c507446d88861114a9140c58c122eb40568bc517961e4c5a3877300e6304c336815906a642745ae8847018a2cbc44394b908d903163048bad015a2f145e58793168e2edc37a87730eea483450789b71f4603146008b82a13b0d4c1ef8dff085a4272609c609175a02b45e28bcb0f262d1c3ba8bb70cea219ca088a0f141226dc49a8cd5042655d48668395182653e2866cbcb175a2edc5e289b719aa2d1c37a8b5d07be277c060ca9914ae0d4c21683bf077a239c0fe8fe9091a0304866557597962eb45db80ad178a1e4c33a8867141e128437a8773165e0d346f68b832ae63e8e7d18b92aae7211c03949df863e1f5c4ef554f84821c82a95c42d168553ee42b89f717e251f45a1548d976a2d6c9c78b12a8fb2ecc5ac938f162150ee65c887b0e420ba420f5409971e306c57a53f38136007c2ab817f0ce54d260cd807aa4d31ebc9c48d5f0e42301c11f90072243107c788c19b0cd91826ab18608912b553c30341af88be118417981af112932662b9957292232c9c37a8b2890ff10b491746278dea4b1a304c9111782213c03980ad19321dec31386091222417c9f9884716863a0c3e9932d13f227fc4fb8a01177a32c471a8c2917e2339c82c9083171e21fc335866d0a6216c40cb81f502fe007c51385610ace3c445d98a9116222dfc934824d0d0620e4a3e4f1193fe30a45c78e35177a420c4fc8cb120b227dc5f8934910d60ed41f48bb315222c4493488b5049a3c4243fc67510fe50f2313c073015a18244888c990ef64484996943b110e52e4215846d0cea50f4a04862688db19b429893dd08da11c41bd543b815a244464c93f396862ef474294faa2432d0c9969120a63716d42d8849f012d3a0e04d80990ff932664888bc10c1224449968b43224208fc64c87210cd61e442bf91b9072a3a0c7725121909e27e454b8b2a993319d464c931a937b026c9f9491180e6182405695a32b9e4cb448887f7137a48e4a4b872126262204ae29575284126f603989110fee1f4c30480ad2b46573ca95932d108e22044de94972b8a1c8416382dd05c608dc1208bfb0126214c924817913f219b4658943b0cea21ac890948c937b006c94c9231002e006498e89bd132e251c427835304a62a0c65389ff13ee1bf421b843918522fc439a94af071d525e7b4877f0d1e56b2a46c85313fe38d44fc8cb1292e420c433879910d65694a13948cabab) (ReplayFast.packedGroup 6 0x176c4668995290626cc48e896913162704a6a955d1a0e208c8398c5f24ca4db45829029163d4e965c68b29161e2bcca348b6aa227210ca538edf0182444c5a08b3f27662cd437a94f30c960e7c1d389871636492458093a5166d53ce59a8b3b1682030457294f3166e191c41f8dd8a9e712c4271845b1b322c044c5839d1916330c58d51139826444c866444f8c8e192c2278b68a227529ca7991132a4320fc5cb51138dea3b7c06085db22260e7c1d39249132a24ac4e0898724ca532a4c3c5d71ab21ba40a489870a7a12649f851138dea030441f91131bb3175c37886e9034650f40fb809b01323764a8cc83510661eb440054f38c8e53963259498a9ab176ca66c6f523ad529e06088610c8e18d43258057294e2d0459c8b3f15ca2cec9d98b370dea138ca668b3516825214580810f04a6313aa66c8610c8e2cdc31a8b3b0c962b9402b84e30dea043c6cc845b189e262c58093bb849233b49dd82a09d97378c584436d81ba0f941a685db119a25f4504891d19864834384836c84170cfc15182a504164adc123848505d63b2aa53c83f177620fc5d880c110c2192c3238635293320fc37a9112a90b0cfc15182a5041609b4189831110661b9c24151139bf22dd45cb8afd09c6444aa41c6f515d22bb42ed8fcf9f9e4992a21cafd01ba0da448e8df911994eee1098c4ca65b43f45f352ed86a6421c9c752af85d201ea932c5db0dea232c60e84b11c4e4dbc38587d324c94806063819901f9309e41d8c2706f5314e37a8c5293071bd42588982a233162c2c18834a1370f946f14f118826069c1bd45e196522c845938b231aea2c7a060c0c10bc21a346db88731e2232e2831cfc9147209f22f0c0c10bc21a346db887324020bb450e8e89083e1f2c0cd81a10cde1bbc2ad85310bb128766db868d192a30d43354983a13617da332cb3316ea2c646fc89828bc30304295c68d1b6e21cc13e857f0aa10a2eaad839925d90306060883f1776030441f828a853328748c6428ba7760304145932d28222f3c14c80c105161d9c3b280590cca14ac2f094fc8a5749245998b4b170e14ac5cb45e18c9607d41d292af01364752295c3e528862dd458c911915f90a2e14590630d1237b429586ef193e07142f053f3885a5352831c28b01821a24a0885e1209e402a145c0c1107e0a2a785c10f1b3d2f5e00b89d885170304785877117ae1a2c26b828a95272a4c5a54bd7853219940608843179e4924998906317ad4cc65d886f50f262e1c5ba8df90962436a831cb9117022eac5b786f5096239c49b781f50b761bba785c2990cca2f3c5a58bc915272ec458c8a93166504f65e48bcf169604f45d8428b978619d414c86650182418c3b888431e160e8c8318665053219d4060877110863c2c34793f305153c2e5d886f51e162f3a5ebcb4b17ae2ec23bbc09b29310a2e34780c10ee2210ca1e866506720a2c2ad8667270a07b40fa93670246040c06589f1045e529a145c68f0d1650f433993310eee0bb4145523d8dea2ec2785cb4b1e16283c4db923d069a37e4473523da47a2c9a162c2c515f54e8e2c587d098a7088c06e8c52a7331e4c2905063853219d49cc428b8516418c0bf539996662f3c5a58bb1299a2c62998c67314fe05e43bb82e705da11f418a84528eef54143c6940f05be54a214cc0c105321ddc99694108eef4e64060877705321994a4180c1073a1dc43329331209e51b40a2866b09821f4430292aca66303043b88843073a1994a9a93f329ca27c411893a310b2181c34892bf25f246e4a53948526621092a72d54901e2546495f53f394ce4fcc2825445a88a2cfa3bbc7770531520e3e3814528211dde33287770182520c0a284c70fa20bac42d91b8a9070304a08c689280318f43034299a7320a629f4c01927d14c2697c8e9308fd0a6614c8bc29a6716942bc85d88533030442186651a6603043b3876500b24cb442d88592a724c24aa0872104724a6c2ad8555053201ec04c80951d2603b40b991d50246032a14cc7ff053129b6a548a6ca77b12c45ba4d339a664eee42180c0a7570b8c172837e9a670304699939d907e2f3a699cd33273320fc0604d339786030469990cd907e2ec2227c4e315e2043c2274d33818220fc6994e71968a2e449dd939d15ee3664738898a97af2f243c98b8716ea2f5c5b04d338cca2d2c0608d330ee21bd45e48793170e37e45ba84b127793d7e2aa868b0cd534ce060883f1a6526fe6e289bf1bcd34ce06086650eee53f43238399084255ac97c8379046a0b7417582e317f61e243c6847d090a27c418a855b03da005a68cc0171a3130063c98c0097af2f5c725466581821994609c83f177519960608c1301821d7c332883f17621bd45a5876b16ea1db458c8b872b66210c6fc8d331ebe2cca699cb9709c637e45c38bb10dea2c648668d3294df03dc1cf864514dd49a66f989c0a4cf2c24591834d1bc5444e1a99112a19b0e6497c8d089d8f2c1ca8e93b91d8e2baa7d1c76b0eda01641d281f50c96055437891d503a653ca7afc34d044623344d98c4c9d0707d4325815523aa074c23f4d0989620dec1bc80cd04263422699c9b116c1328625893aa8ccb03043b6875f0ed6210c3328c138d12327c31e94832802182a332cb8f176639b45bf8b6d1686176c27186651621301e17182e9090127ee34989fa9473)) (q (ReplayFast.packedGroup 6 0x4db4089839304b634740af8bda935b2e0c5c985db119a24744c38b712ab235dc57c47378e6e04f4ab68bcc902319240f586ec8e6f04f439b8bcb16ba04f45db8bbf0dea2d1c5c98b830bb62a6456b8a570ca24d7c5e2872701be1a0c6be8adc8e4f1bf437d85db1fae1e6c1929059141e2844504898d1c6a24d4393861f0c3626b42d18595102126b60df86b1134a26b4470889b1ff210bc9fb47278e4e02ba7ebd3590d023f5a9acc3db069a176c6bc8a0f141226044c68935181a2244471890f1fea3fe40b481bb0c393f5e1ed834d0bb6404444c88b1123a2484472890b111624d469b8a0f1fea3fe47eb859f26b14d7e09e8bad018244e67118bcc9df319242eb8ef8a02322c489c888a9c471e9c3ef888710561e1c80885d71a411cde09e8b5d027a2e0c5a38bcb069a2e4c2ed89951316232c614883d1276233450483db176e2a6456b8a570ca221a44838add0aee388c8b3889911622394485935f26b213a42d1859f0e6e3fe4a1f82031fe94d661ed8869120e15dc1a6935903764de621893f6a6bf0d342ed8995131620f449d8fa51ff210b49fb4e23827a2d1c5c18b930bb6388c5e253598d6226944d688b3113610bc7ff4e23977e2f343ef8e23110d4c1606f85f8a3631e5c1128c4aa17341648d84ed9869642e2438c8711db14aa620992a8a5f7177497d4f6da6b23db26b8d35f1d1a4b9a6b7cd6f1ae23252939c38d022a044c9bc4fbfa32e49ca06acfbf01a929468cb8a50a09b465c82650678152419a72bc01b1cad3a668cb8e98941b465c50652e38dbe4b8a7d1cfa3089d0cb6053832c90e321c498252538f06494a958c253256101ae15e806a84af1bf412b510d80364432a4bc6bb292d51ce21e947286e701e41b9535d8c0a4d7294ec019253948561a69214a94f0d2c6d3527d8c7e49f279ec0751e79365e3fb8d96a9330ce4ae853e1a7c23082a41c7c1215950fe1a6943ea7ff4ffc04753698d26181a312c5b30c494cae35f93689187027446151c58c0a4712442c885265546ae0e291aaa2a3126c8a84f7b85da3deaa22c8b311622f6c12b888aa84f04547d2539d8f5e1c7212bc7d704ae1cc2998c7d517b54c5e37a8bd4a4cb04f45df52618f4e54228ddc0b71fe93b7e3d7871b1dbe1c72890cb77169e36a45754ecd972e2d2c57e8b611bf20d4c8438da88a5715fc3e5413d827a1a342958db710e60bb450e9120874f3b345bb413d908604f210cd101047e0a94150833304d904f609e80c1074e08641cc844f10c2191c8dd92f90d1619ac690857f0e3546ee1bc837b04824804a994dab8bce36aa880c23923753ee639583929147228c0364219874e04f49ce9521107e504c5a58b3301822e1c92483e5089e086457e84a101ba043c38d8fb91b3e3da433a8b7503e6191c3764529889e1e9c7e795090e36191c2eb91010a524c5a8b6c64d24c114a651e833f0a5220d210ccb871666086457e43a7874e4e727e7cfcf1e15444e32591129c4b094c7128de6874f030409e83a7107e49948b694fca4cb20fc06090cd1a86549c8b6c23f073a46ea6a1c64b073e2182549c34d170e350c57e43a7874e20fc09e941316962d845dd8a93172d3b5638e8c0f842637f2549cb33018249243288b870bb6509c6a18f5f01b22f24879910515fa303c54987910e361c74119823d287a01ec94d866d03e2348476b81cd1da92a4ea138fad242a42745078a09142a037c4738935114a1bf454983bca0331bbcaa9866e874f0e9c09e4f0b8f4e1c6c38e8d2120310e9e060883f219a2e5c924916d24263b5c0e68f0b0c9621841d38059029e07c40f587c902fe1c6c00f8d211ace19aa909c66d0ce650f469087bd0e3545b63d38fcf1ebe1c6c38e84cf148a2fea785d16d166a2d3c5738b4d163a509c785516da4922d2ca138b8715ea36a44958cef1aee2caa866c6470bae218437886e91bb207c4a1e8c470f920b8c41a509b8f4e1c6c38e8d21048208e494d4fcf8f4e1c6c38e8d21047a08cc94d4f659a421c6a6a1c0dd1c9e350c90a4c458472311276fcd211ce34ed485b878c952749d40d7413d827a4e724c3c5db0dea3f3a4b4c64710c2261c6ec413d90864334839813d1825113e3258f6484330d4c1f28e4e827b1bd409e896901820864a72886107320e949248e71107e4cc210cc6f5027a25a4060864710c20e641d19249107e37e4599883d1526249c53b8b12827b3b7c09e8ba71716176c10c8b3f06a61d04227421992d22eac5d380c110c22d5459f944506a61d041d3839d15e22c9c60d892d043104f609e9073907e2d2a09ecedf12d241cc09e8a4b151a2b345da8b57171a2dac3c985db096247fc6ff86830d02283c4db89811f521c2c2fd88390dee1be46ff8a09126a0f7c216909d077a02dc8b6413da0e625a406094990c9604f2839c9690182426c8398bb516ae1e4c6ff8a15114a191c9098b0f22270e9c430413d90c20e9c1cf883f0279426e4b49073176a2d5c5c68af30f260f7c4348a0f125a36a61a98da8a0e7548484d86f51dbe25a4839839d107e53f2839c83f20e5426e32380c110c141ce2ed924911ce283c7d68d078f262f224b4c0c1294e3b7c889924f07320e8c1d28843249225a459f8b8b164e2bc45b4810f07ca367a4b4d249274a25a49d98b1b16022b9418d8b3692d31bd44b48b651646426c58449698dea) (ReplayFast.packedGroup 6 0x4dd43f0801902f60f5470391bc9a73176c69c53c38fc60aec9ba509b9aa200649e1909a93fb1f449d18c368d9f1b3c4fe54af8f763a6aa21c07700ea1f32a0ec2392081502e03a8241188d46161cf93fa8a971ec42aa93b52a0a38148c2854b0ce605f4a0a53fba37a46fc1bd824101e601ea9f2c7b125014d7e3d793fb26b31c840a2871ca61343dc16052e388660c7c2324ca989ce32a2966c75f204148f621988d8a2db05d41eb4fc9996237da51ccfc914724b5289ec31f101943cea058872a1e348e46cbc44921352f5e5eb909b1a3235466cb817d1aa1426e0bd814b21352f5e22393c30892006c5eb509b81321b3c29689fc9f9f111c224922e8a5b15742964d978fee0aec6cb855d0f1d357e323876510c11b5609e86bb0d6e0e6435c875f0daa218484d86dd0db6357c19b8483062a20ca6afc80108a6357a145c13d0d761adc35c86ab1f9e4d9c1458bbaa0c71214183847e9e3b0454a57428b85160e645cb8df9179e2ec45e48f1d0dea0d4c3c98647143a265446690db10c22c644c589c1136612846e58e0b1bce33545e18afd09b21f4c1098a67255253fc1bc8c0301d20ae44f84fcf827a1aec35b83991f9e48c47eb8bb29f9f04f435c8b87027a1adc1cc86bb1f9e4c745c78fd7866e1f8caef848525f256cc75b4fcf827a1adc36a86b90d56176c78ecbb116ea1bd478e4477827a1ae423b8b4a8dab1dac76644779f021b5483184769d9b191c2eb8861235a473a23bc13d0d721adc35d8ecd17861c043af847721353b36a7e8c01873a1d9c95946d5827a1ae45dd8f81027a1ae436a868d251e2f0a36ac13d0d722e5c09e86b9247a3f3c2ed813d0d721b545e48b61179e30045d846d59f9e04f435c85db16c23b341a98d43132a1db449586d49f9f04f435c8b869f0304f435c8b329adb08fc8808305854a0a84182826c9abf1d7c1cc882b0f764c243e4428b9abe35b41454f1d86a64b326eecaf11baf372c6f08da88e6f322c65889951bae309a393cb5121e22c22294c73706da1ae45e6436d8e6e1ae41b68b4b0d721adc35d86ab0e4e14a45dd4a1d87461dc4430452986ba44f45c386fd0df61bd441b8b971542297c56f8bcf26ce2ec45e183e50a522a4c5ba91151316322c6778acf143a37743d88f690bb207cc379864b1dab36f457e4ddda76a1b242aa903b042643826b2c1f50c964752549c6470eca499a294c5291ac91c9e35c87270d1a21cc5dd86f51f022ec2393c6b91776194435586b906ba1bd45498d65170e2e5c5508bc914be2b7c5b08bcf16ea4454393898b19622b726b2cbb117861d7c7e74a938dea1ae435b86bb1aca2e5c5b08bcf17620f6c3b28a931d6243ca6b2c6f508ed14ae323876b10c2175c6a688350e3a0064171828d048511de9b38bb117861e9c6a6436d8e6e1ae45dd87370d722d2c39b86b90d560d341b6868d10e621dc1768ddd1abe35b46b28c950a5616242c28b7f1daa1adc32386f327ca11dc430877125c619c4283801f1e393776346887310ee0bb41ec835d083e06840d28b871bba37e45c3834d119a20f448e89331fae45b21d4c3a910c145b636a8b609faf0d348b694409dab2e3c2ed895312aa44545b64d078c8e284a1b6c7370d720db45e745299cd21dac765436d8d761adc35c86ab1daa2e1c1b685291a0e3f5c6eecddd172d3f5e3b28bb09a0f113c6834ddd869a176c6ee84e316e9341e1f2834d288514a61a68df9119a2824683920c86db0d7476a8b87069a39a41b68b970bb6254c4aa91150a521d7c3b58b688a533b2c2ed89531bba2554271951b0a522db2765c6470bae28f402a91ce9cd3113c0fa83a50c9619349ac436d87ca0d34734876d0ed60db45848de316c90db61a685db1bba0db42718ae89cd31c041f2834d06ba3f5c98e8e6916ca015c1058eca9cd3191c6a68a3d0f2239a45844fd7869a176c4c388cd141201b490686750f222dd432385d714263f5c8b753598eda01648ea420b8746082c51e4ed5970e3b545cb526781b2218276ac5db069a0d745e783e512a623344aa8a09123a44547d693670f222dd46a68bc90f262ec43b28ed49a9b1dac2eb8d4c951f0cd45475265a16e1e2289ecd5f1ada39b2326c3a50c9a45ba89ccd8515f93c0e6e58afc9c6f005c00d8e369c3338645354e55802e006c00c89ec9c6f00645024d7d8f4e4f1a5fccb6507b6499a547c76d105926b676288a38e56187a39bc13d01822edc39b89ad17f2194437a8bad1c6e2f2c5df86fd0df62f345e28b4707ca2e4c5c185db1532295c1ae86511146049c0fa8d7d141e25ac4c689c3151e1bb437786490b762dc427191150c3e14640df81131122222c4d388a90d6201342d18e54951f1a3ca1e8f691e0611b4603871c91470f941a68b931706176c56b8a5715f203746bb88a3021e36f476c891d0d021a0c54784371a6e1e6c89e4fd788f220d25fcc6f5175a44e45df4a1d8cea50f42fc8c0d058e2fe24d6c737027a26b45d68d6f027a1cdc5c98b83179628745df8bcd168e0d342ed88cd123a28241f2835d1aee2be46bec1f510d250743c886751e061bb437786491ebe176250ec13d135a2eb4060913924c926b639b813d168e030450e834d17262e0c2ed8bb715322b5c52b8bcb07ca233441e88cb132a26cc5048933127630a44c589ad178a1e4caae91b110da1a0c459868718be)))) (q (q (q (ReplayFast.packedGroup 6 0x38dca348aae951f192c6b64a07a0320d024f3c09b2bc22002370c32f0eda444c02b86e10d6e1aec9b3833513ce0e7443082a30db60c4c41949e7865e1db488986e10d561adc35d9367066a015c26b89e71e5e4dcc1868a8f1d6e0a7c175807b02ea0f541ec8a9e93cf469c4f3424785d6091a4f3c3350eda279c5478eb7140e440c1eb82bb1c811b86197876d2226015c3708099066a34241ce82a3054a4dcc12f823b2a5e0254a1e95309a130cbc370833501321db4889805709ae469c6848f2f26e62a3c75b829f05d63626a1e92f70f9d342619786e10eda444c02b91a7066a1db44f38a8f1d6e27b4503c17500f65484aec49eda35e19b24f3c099013a0c3c8e583d7079e0a7c0ba8a8a8dc30cbc3b6911309ae392c1ce88610dc21144a978e87047608c4a1e953113b2281c50289ed13ce362437a85db1a111b8604d817b0cda50f4370833b2a31392e197876d2226469c725845126ce173ca71868f287a0cec77f82e1242754841e74e4b865e026c725880102f61db48d395e50d1e50f419d882d05c254841ea4ed78f5a544a725c32f02f6026c3b6866d2b8a0ceca8c8e058dc235b643080d981b22cca6a5d52f024207640f3910289af0cbc3af84d70d6e1aec6b68e4b1b5e38146a58f2f060e0c34681882d0f7a4a026a5ced702ea48043e4837300f617546a58d029daf0f441eb91bd0606340a702c6bb0ebe0ea436d8e051e5e3b5618388329c9735b426b86bb0d6e0cbc3af8d431e1650647028f2f060e20cc681882d0dae1f240ba86711a42158401089609c0b469c7028175188e2a2c90d4e05a2060f5c34782b70ce234844b04d6d89ae1aec35b832f0ebe444c02b9367066a340c70281751ada0f64ab14d6d865e135c3af911300ae35b43558a9f970e2e5c76a8b3289af0cbc3af84d7153e02742e784511c963b5ca71868f287a1f2477f901985b60b941e74e4b8b9e1d7c88994e30d1e50f43e4833b1dfd2a7e19784d7153e392c76b90191b5e484c345868f287a2adcafb521398423624ab582390482484a912cc21056e0ab4909d531012936268de84090baa36226d7d22f263a395471b9231231e36bcabf50199dae1d7c8d393670752484c0ba87c9188e1c6c5458a451a420f3c33586e126693b5e02c875f234e192c6a1921302ea073476b87c9188e053c38d8a8b148a34841e7866b1e5e114418386e51065392e3af911300ae4d9c19a8d031c0a1a3c0ba866c9c0b0cd43af87c900f62a3c11e91cb053d2a7e96687a71a42566c6b384cf0baa1ba4325901889af1d7c0bd9212865f2134197836d08ee3e0426b866385162d2a26bc84d06da11dc7c08399027a1aec35b941b00ae48946b68bc309ae198c54f8307278e12140f98f68953f11fc23e81f306120c0c7b487888cc7114c3ff8a9f08f9135e97c84110aaa1ec494d432f89ae1adc35d86631c0a1b64345943d26ce0cbcae94e0589ae198c355922b1c9638145e1541b889e0e940fa864b23aa1d9c02c4d65874a3592702c6630a964b6c7028f1707323ae4a39824126260dec03d924d833e1212702c66309ae152c96d86bb0d6e3814ae08d210cd210f41ea8019056a57b2741c1f3035536de1d28e828cc7135c3558db70d1a392c6db943d09ae1a3c3318bc323b30ad47b4878c9b6f2f0c6db84d70d565124725cb87179e2eec5cb8df916ea2f245d88d8123b2392a6dbcbc309ae1aec35b854b1c0a176469086692bde10ac22893c72ac63da41ec91bd03422e1c5cb8b331b6e3b6457e4db78c961bca42cd5e70e3615fc03d44d7978654dc6db88592be61a2ca1e92db09ae10fc21e9367170e4e1c926941a89af50f48f78ebd09ad57ce42c8b872a6e308404789f12be610fc21e93670ab650549268c42abe7308404789f1057a2e1cac68d0f249b1e443e9924cabd70d2c6bb4859aa6e152caf4808f099e53942ad85d90dde1ba40f988592bce01eaa72c08f18425054a72866eabd3152c347943d1ed20ad49c3945f0cce539aa9bcdb72bd657cc5e195370d1650f415a95f91e5e11449c395e924a629faafcd569235e3dec333878caa6f3084335939325ee135c00c806b23660ba4a9b55f39b6e57acaf98bc2abef0904a9255f3abe611449e395f58f66544aaf9c54b2a5e55a4abc95f113e2052c0ba8f69151640eaaf8c55d011e50f47bd945e89af27c42ae808f0d16135c53f8a6726361412926cbbb172e2dd49268bb0abdf052cabc90f707ae57b63c18c08abd705ec336868b287a46bc5e195e9a70e0ad47bd83d4abcf1c7c175871aabcb05eca4055e3869640daaf0c52d02f654bc0a580928a5b026404d852ca1e709041bf4db78d1a36dc879922b081e4b542c28c350dde1ba47dd864b03ed391e5e48bb11c8e382aaebcbc92bab1e4c5d855d180ee01d43e855ad86261e3a8f6c17d002e032cab181a523d9568e5278a9115a222faac1ca4715122b2445f55758b161f32ab9c26d054521c6438922aaad703240ba9563abc20f521fdcb85175e2dcc25883faaab70cd41515553848e0c12aa0c06912be12daa9cc7c90e355236a468b44aa672d549c78b0c9adb1d9c1ce8d6caa53364c5904103834a040aa90c2ed0851546e2c484d6a89351248794e059c0a53943385037a06e21aaa84c93f079d53ce2ad8670a9cb05d47b454d5984254c44f7537586ae2242703c2bd2786) (ReplayFast.packedGroup 6 0x14ac3de87c9287a05d468381a107a1040e07e80c90ed6175c08f810312d21aec090cf2f1daa1142081c76b219a1aec081411f81fa191c064876b10c2175c090810312d21adc8e7811f04bf0ea40a48d070d16527208fc76b052a4d9c3f18832820749843d3852a8193040c0648bc32892097c08f82b7237a1f4403a91ef1b110ade34585551f763cbc228830d0f1d097e2a5811f0f6650f494082bb0f063eec22840c984be040c15b80c9237a2f0c345855523be0cbc3c88bbb17922d845d88b190dea26fc3e98f3713e2023c26b9476865f15548ef959f0d9227c215bc1031786152cabc425f820603f4105c6470ee20e74430411fa78e4e1c228943d0d764bda081c3b301fa040c12f811f1d6204f4346887710e64b541e48c36823f040c21580fd023e082a12fc103085628e412f8299979e0a2e5dd8bc916c22ccc58c83ef064e094c14c425f947203f4081842b1d62082e5e78b87172e2d845998afd07de3b62081c3b301fa040c105811f027a040c07e820b023e2e1c284865104de2eec5cb8a5f15be2f245b08bb1179e2ccc57e879307de0d2c72789852bd636f425986831246249460e8e3519ce46c46e1934c8417040c1d980fd0416040c07e868d10ee21cc75883d90f222eec5d88b3313d22c62105ceb1027b4e845e7411f8c8e1a3443b840f25aa174486f410381fa191c3b2811f0752047c51c80fd0eca04f404c8123041605f406581032ac5082e04c809d0416025412f82332799082e25f95e7287a54c43558b61179e2ccc1f78a9e827b03f408f8a390eca04f410593670d6e54bc145832f0466510c15b871f1da213243f7807a865f39dc14542b7a8865482145cbe3097e025a105ca390d7605ec6a5413d82424d9c35b828a82431aecaf0411f947203f43b2811f0242082c04e832f027a007c0be956321ee0f5c2148077287a15841e5413d8a060adc1e783d7027a05d4a90871c865f027415d84d706260cbc6888502865f0cbc75e450392c212fc04a432f827a4f32105c7651472048413593670d6e54bc105854b26ce55a435b855b272657c47bd952f28290a2e2ad94e50d1e4764a1e420b85160cbc1fd84bf09921c64105809687f7486c38f432fa4361c72145c28b0e3e1c6ca218a8a851712fc2648097027a1c74105c7ef0f9904f6522916d151504860bd952d2bc9047e3b2911281fb213419780fd06da04f423b8f810d6e1aec1cc86d505164a647eb8b4281fb0cbc07e811f1e2e0ffc1cc837b0242082c02b920107aa24fc3b683fa8417113c6db876d00b104861cc8121087e0ffc78b941b04720904900943d22ea19c469092cc82430ffc5f4847f03ea480208fc0fd065e047c215843f087a04841058059102e342437089ef0b9e14b43f08ed70a06134a296cb2b171e296457a41218ebe506c02b83fb02421adc26985b10a5a3bfc3de87c9287a07cc4dc4121824238da269c5cf0d6e20cc19e8473287a1bba090d18f263a39549188aaf2afe043c06e804b0696094c46b411f865e03f409080991cd2047c10589ef09a61f4c3f18e6d16da279c9d28ca11366314488444d3865e03f4090811f0416026473484d328d529ce153831693cf2e2c2ed8b8b174e279c59343cb879619c208fc3370ebe047c681830f140f4b6c1e749ef96420d2c4f749e7869632aa090c32f024203f4503820b00b2205c37089e71a121f84a354a3d97162da45d394c51619281e3af844f00ae0fec78588010d6e16c42968d031dfe4b6c75a87c88a5b0cf4ae44121865e03f408f820b00b20484296881728d527be5bb8b7d16c63b1c5bd45038b9e42b40a2943d2a621bbc28181f32bb601ea40bcfa30d763592296d5b32b81048608f820b234e113c370952f102e04847578d090b9e20cc415833d287a1f3ca98854d0a59205e37095e11a12173c76b882a8dc31adc35d8d0884171db4105911300ad047e3af844f00ae0fec08f85d525b6205c90d86e0902f175496d87bd0f92209ca1e81f302ea41dc0d546e18ebe1c7208fc83310560cf43dd87c9287a4b6c0f9817503561bbc379847f290203fc08f86b723d90fee1d19485147903f619780fd07f64f0c5e140c987a20f3c0ba817d127e032226bc2bb1a1d134e15d878922da271207ec6e109ae0cbc26980fd07f627bc40e881708a254bc539868b0d1e46f4a849524902f205c0a2881d0136279c28288010392381cad98a670dde46f404991ef287927be19784d70dc20fec26980fd140e17542e78a8f08a2005c00d80192af227ba547d1bd02f657941ea868f287a24fc15a8ab70191281e5478c3908a254bc5038a7310621a2c347943d1b130baca924c39813630e40e486ef0de21a2c347943d0c96217c55b9525046a51e261cc17b140e0f4487b83d710621024a1e8c391f752a3e70395b31dae46f4abc88312b3611441a091ef01250fee19791a709ae1b841d983fb17762e1c5ba8b6117622ccc58c83ef06963f32539d4e30c961ba2296c50314e5134e35b86bb26cd03f637084d7065e469c54780fd08a2026c0bd8d89100214b470384d327aa024cab3943d237a47ba6c4d3270baa46f41ea925d05c2362207ec32f151e350c37084d7234e54bc5038e4b13ce36bc2e78eff0fc2538c720943d01fa0dca725ceb7105a46f4abc87cf1c820bac0644a8f8dc22a3ca934d09a31e55fc68c931d1caa)) (q (ReplayFast.packedGroup 6 0x3ec35c866b0aaa023c5f68c9f1ce632243fb8bd6991303ec3448bed0d7219ac2aa85d928cd2f5e9198f690e3205cc89249eb81f61ae433585552b1255e43d994068eb31a4c07d86b90d12023c64f88450eb203044f58a9fab8a05e43d98daf012527ae42286b90eb2030407d86930d1219ac5f689fb13d61fdc3bf923925322abc38e8853042634ec4fc49eb8d721a243358759193e4f74848863f0d26466c42280c113f603ec5f685550bb2023c2f6865113d62a7c42789f913fe28046588cef1a8a339c4118bd7002e006494c8aaf00464164036945924192f5e42789f71a6e2fc44ff8c2913f232c42ec92330f223da49d88fad14622cdc5a28b3b15ca392c59a49eb96922e5457d9239109e48cc4fb8f6917e24ec46444759907e1ae407d86930d12023c5f68c9f108a56246a893e102f6426c15a87b3246239544cb89470f12211c42887d3263a27fc4fb84e31a8a30a469b905d1d421cd46548389185e1d642ca8caf28451a4e07d868917da1ae433585550bb21a4c04c8d9728cd1b3e5da8b291682523c5d346938d7203ec344808f28da2114ae3866b0aaa2fb4349938d2a9234444278d51213655e44ff89f72462395498e918f0046265c4a384411c9e3f3a349c6b90d121a4c68880fa8d2720fc42287732b8e03ec35c8689011e2fb44fd83b32b12354434993e121361b3c5eb82b51f3648c472a89eb263a44344cb8947006e008c1a586f5109e40cc6dc89f913fe27dcabf821319da30a45f8829f1cae389c17284a50faa0f3c21592729b13023c335866d0aaa05bc4e294749a23023ca368e729a13499438e4acd84823e52349c6b901f656246a886cd0d2643c254fcbb516522d045dc8d1120723b9410987910f261c745d346938d261edc9cb482196aa427459f477596ae2ee484e8b4088e341640179274828f2ed45668b4081f7211c41f8bbf153e1ae4344866b193e211441f80fb015a3c8c23887750fd6522ca1a94671ce61754410816f088a01ec2408411028d1dd6344866b13e6221c2698e6688e33c8c220817d02f6221ca178d8881f71ae454f86890cd627ec64f88450bda19443ba80fb1cd24f7431f8d091ce615eca5b8e6725f216941bd84710ddd34265e08b4315a22ef4595884f07ca40e489d89f914020b5c3cc8cb119de339c887943081f71a243358c9f088205f444394b70b621ff4303860f244a0c2431f83cf07fe03ea54fc83f177e1ae4344866b13f6211470380c1153e3a1c6ec85d50b9e399ca9a89f300f61f4ca058d0910a13a1e5e08b43149e2b445de92a716b12a7e70386b90d1219ac64f8a9f1bb2173c73389f30fda50d4376863f209139a6344909126ba181a703cb6d108a1ae47038a9f271a2ecc5278ad1171e2ef45ac8af5109e27fc4fb8e4f98522fc469b8e4b89c6043c6cc90c5123e20dc41d85e70faa1ccc60d8e21886a2f7a703cc9f02f61a243358dd90baa173c2b0942f088e424a6eccc9f0d12541c377863f2aa92a7e6ec88451766293c5688b8f16da2ef45958b5910a60fbc1a589f913fe27dc7f88cef18522fc469b80cd1fb2424431f940915ea0e2408790c30faa431454f4dd98d7227ec5e04dbd9fda36a4adf8b14854b0cec11d82a49a1327fc6148bb3171e2db47138ba8828f4d5c33688870fd650d4739860f0c0e05bc80481471a1136de44e8c569b5f08dc38e4d898fd64cba6afce21109d352e97c90f29a4b0e6c9594acd94962b345ab92a71771344659483e51771342623f94e1090532f66f7887699432f1c58b8dc516bd32266d48b5e828b1c4c0a242b7856e006a61cc3ef1fe130de279853497c7098c3a44be1a1f2101c16e83d4956f0fbcaf14a9f97be3b12414c0cd0cea182a366c6cd0fea20a24f5c0170036010246bc6f50696368c11192688d9f354436789eb155e05f446b4a8f83fa02dc0d7487f90fe4a6252cc0eb0c1928e67bd82eb1a4927c6827878e93df0e74ad749e98dc220ec22d49e7a93e2d024b4cc8926d103ee83b80fa91af1b3465e48178dc2138c41b8d988dc3138c129810f2406368a36acda915f5198e2ae92428c9b1fcc3c7454ba6120f5a296c84101f914ae59385039716384c5784477972e2ccc7098afc8293052402a43fb970e44e45cb43cb856a1eb43c443c999623aa21b6c09d01361142197c2b107a90c6e5b08f6716310ade27d8be0852b3ea45b6425f86962c9a09ecb8716ea2ccc58c8afd06362ec2090c4c925a903f641f80fc823f138c8af410380f21a2c97b40fd9086032642680fd01920db423b8f810732357c33140c981fa191c064810322de19343b585d707323b2c35b924f285a047a081c0c901fa191c50e81031e2e0ffc1cc94732626357c242837b127e07d490083d48207032478380fd0c8e28741d98103027a10f421f86471abe048435b9366824310f421f942d22ba172caf49418820703f40648647143a21c408183b30279040e06480fd0c8e28743b2844f00aa040c08f86b70d76473c2e886df25b612041e7830305b6495208fc6470eca287421092db13da0fec1e78175097e291403d8beb2075040e2a595c0819303f432380c90ed6175c430811f02063b346a186b71bb1047e09086bb288d040e08180fd0c8e03243b58861234e175c08f89690d6e1aec8e7825f0ed60a549b38833106a0c3c7209212823f1dac86686b70d76) (ReplayFast.packedGroup 6 0x4a640d694b92b8a1f4c1638ca91d82557c1c988b11f5a0d5c445415f82be0aa41e04a0b8d7221144238a7502060304ab680fb170a2ee45a48b9516be282c44387d30fee3d7c91c81ad03da5714163884f13fe30a47608ca913ee34dc5f889f919de322c1a985db153a296c56d83931f5a3e84a588b3109424be4af38481175e0ce437a8de7162d29d6ab6810308aa211407d86510175040e401956d0d7227b40818a7e88e3006c9f44393a28e348c77040d590a627e44fb897f196224dc5f88d37120e3ffc34090cc8177367c05d8b51166a2ad45a78a75146a2d5c2ed8353109e27e44fb8a03196226545f88d3720b23f3488486fb0dfa222c08992ff01aa167c1c940bba1e602ec1a98e868177214c50188a513ee2fc44fc89371d5e0f7c21684711cfa369c4bf83bd077e080c05d81ae9d5f43cc743ca3114e22ac459d87fd1681367e5dc8b9516be2e1456d8a5b153a2d242ed884f085a0d4c4fc89ff13ee280c64589371c6a30a45f88d37114a45148cc838d04b6096408a811311b240ac8fd8fcb1b8632a47438d238aea15dc0504a8b8ea243aa1e2cff9078927b607d8d51108a426c6cb92391c6e006c00b9231245e265c4a380370046211c98e87fda3f23aba269cbbf108e27b435c87fd108a03042c7910301f62dfc5c78b4317662a2c26983530bb62b445488a4f177a213c4fc89f7140632c44ca8bf11f9a416488486fb0dfa222c08992ff01aa0e4e395936d07252a2e07d87fd13da440c35c8a8a89a71fac26988869517218ca7a8f1c8ffb211c88189ed15162e3ca0c8b431d8e21145d994b90ffa1f4c1a986b91a462c44129885513fe27dc6148bf1273e0e3caac8f349a47506442294b90ffa07b42228b4306a603ec5bf86b9067e348c849930316562bd44c2810f0cea367ca3385d716d93b1e1a98b59085a214c4fc8e858d723b1a4f6c84713da2a2c35c80fb283244ec5ac8441110e54bc2d88e850cd6100433a83cf28aa0ac4250931aa2772a2c4f69419108a440c89d8bbd23f22ecc5de80fb16fe2e3c5688a91149e3abe42989f71a6e2fc44ff8c2913f232c47574e858d723a1289dc6b9015a173c3f5882b10660b9ca1e86ef0cd619b40cb95b8a2730c7445e510f9b863a2c4054eaf9d5e44263cc91489d5f32c456e85db116a43348ca883909ce3aba878c11507213e068338e589d0b50f43358f810cd927b635c844902f653444f64a8b908e2efc8818a8b0d72211406090f1177a1fb479188871d0a0c1c970882ca1e3440c54580fb10c61ae442282f110063c7422188870fa62dfc5278a9115a22d0c5c78bb306a6176c42789f913fe27dc7108cb1126e26546148bf11a6e41647e686fd12163b5c154843924ed2a2e5df86b9088e221c18783cf07b2211c07d8a8b25b60ffc345866b0af21ba4782864916fe2cac57a834b21492a2e88186b9088e221c18783d7079e066c1ec87ed10c6213c4fc8cb110d21e449e5935921e22a2c11c943d29a9440eab68bc0a1e728ec55e94ba9e3b3c7451f8ac116762e445a892a717293c765bf8bc1109e27e46458ccf15a23c745de50f185d21b32866c5db258e1bec37e8fad010e50da849c1e9248940664aa861e9f9f1ef441743bb869a0f6c1dd4fcda0b2551c85c4ed786a63b046548dab1dae222c12d843702260e4a637d18318dd3ed63eb95b084cf0d4c98b420f841e099a743c353071a044c4498fad11ca05a47434ab39566214a7d6c8b51162224476b8113218d3e060ba95b89e3b2d649538b4285bb0b741604f0f847e3c2e1cd83789e0f420c667880d1016451c5104ed986964b1a76bc8bd1116044c2cf4ed5807e00ec97f8a809da303348be4ecd89623272765d27907153b1e65889371d6b0f7c7da46638132198c04a4eb1988e08f403d4eafa2c60e1c3994ea989ce13a46de8c2f0c393a1e1ee845f05920eea739c7d7184939a64278e218bb627e44fb89951a6e1bf48158f1d1f49275e44889d697f32fe45914dbd8bce20ec710927294e70c645394be38eba2f8a0bfc34b1fe103ee07d817f0d724f22657c481028211f25f6cb471b7a2d725ebc053053d29fe22095c082ff1ae407d8c9f0c7605fc063909093f721444fc8ced247639a20bfccaf0d72327c07d905f13f61a245f6808f02fe20fc5eb84a114fe1ae434480fb0c76327c0e286ec94ff0064422950c82ff02643fb8a7f02fd39a639d8bae9c9f49248ac422f845e0a7c15083390759381e2818b269bdb3dec95a4dd9972a2bec9868b309a230eb414e417f813235440bf4a7f80ee01d453f87d10aba5282684cbb9165244ec5a04caf81f61a2435c863b0cd62f5c7338c898b961ba25ebcded01f527ce1d08f0e93d708e439046cd888e5762349c4f3093d140e3a0850281f703ec4f587df0d9a1a4c35c883f0d12327c7af8bed011e36244f9952328da1e9c9194a9f88861fdc44349eb8d7203ec3668f5f0d122fb42ec89eb0132519a4f5c0fb0d721b347af868917da176441f869313f62f2c64f8159011e2d1ca9187f713d648cc3c88f69213a4ec45ae49eb81f61a2435c808f0d9a51b44f946cd8d2603ec41f8d510d9a1d666cb95228d271ae407d8845107e1a2464f8bed011e19ac2aa86930fbe02b46c487591a221e9c9198d088eb30f2cac4469381f61ae4344808f193e2114349875913d6030454f868913d6))) (q (q (ReplayFast.packedGroup 6 0x1d764e1898d125a392a368cbbb0b8b094c762456384461e4c872453789ba13845ee4523916a52d44ae800d096913c6625880d1fce0b3c13894b489770d2c8d1445390ea21cc2068e8c8847448c3d0426d967642745a842199f7a56b208dcb871bf217ea08cc4f3097e14e2021c6490086014c6ad40438742014c324811904321da43b880730a46441c08d8a7f04da10543ae804309e2355c1bc813904760a3c03d847b0976108c2b1853684db246413684238a46047408d811904321dc4039864914fe06041d08053108e108c199831105365264118807b008612ec2a984f1093d108e85e845309ea0ffc1ea82b5057a01ec02184bb1e1109b648c8649043204642918769220e047408d876f0742014c3e3826d0086171411893d91b62108c99e90bd17ee1b449384bf78ff246a2136c64914fe148c883811904321dc4039876900a6008427885630a6e12ec97c807b04765264a32826c94ff0e8407981ef1db5158e9ec849f0af216942b149198a46047408d86490742014c48c85c509e214dc2e88649074229fc76d81ef104129fe1d080f3027229fa2e2c04304624cf485e84f50a6e1714a7c49198a46047408d81190742014c48c813903de2fdc85e88210976010c118933c97ef027495e8021097609b454dd49900f52466291910704321da46d8811d0c920e840298edb01e629fc25d94a904624cf485e86bd1231148e324852301ee18343d185871e95148e32483a100a6148c0fa91d480e702b40394523843219241d0805303d2075476d80f31536148c9384bed970e2f3497f8b969537074c53f8a9b295212ec2e885369537074c53f81d50ed2008448c49ed8bba176c5c449198ba214dc6b186ea8ebb08c420a93908433046432483a100a61d7404d811d03d2086482b8919004248da48cc64907421d740f48edb01e6047408c80530136473c182823b0ba201ea3aec64907421d740fa8eda8ebb046432483a100a603dc07480f302722464a54875d0a7613c40924919804208c48808d490032049427a92348ebb52a425d92f900f60ce44f641198c920e84029875d14ea046485e84f7123203a4424812482331d741d0805326a2192408c81d303d2024c76d84f301e614f429d858114ff4be44a7807a94eb098c19982a294e313dc2e285389417283c4c0935293db55cc04e809906660a8c67a847a92330e840298edb0a7a14ec0f7858110434be49a3807a8eeb007c092475986a2487a367c74f0e3516ae2d585b70de11ae605c819117ed198e07c80750c7a4c3a313c7650c824a32299c0f9073e191495d81568a5317745d244d390ea21cc236c6a104f90e761ce80d888970dec8df80f905d601ea17ac1fb05ea0b3c12e891906510f065fa85fa82f30fbc193907d08bd057e1f78679130903ee7b48721048208e494d857d00f503560d9901481832e1c9de8bb081772f0c056c83f0d72134cae780c1015a1ae42698845108e03ec05d8529165e3d7c2368a9f0d9e548a060c0ad0d72211442380fb2ada02ec2948b2f168e0d4c5e580c117062e4c2ed8bb716ba10b4742892b1fda2fb458a92b3175a1bd441e88e71276283c75a40bb815a134c6a88758815b134c35c95cf09a602ec35c8845108e03ec06a8a9f02be1f7c05694c9297211047118c6e82bf1ae454f8845108e03ec5c08b91176a11c46cb844503da2d141a995c50206301c9ac86271755035626980bb02f21ae4422815f0182211cab680fb01aa1f7c4438e2307265714a1e94f719ea112c336830d278e05640b987910cc61dd4108884f042627e46768c4b10410e4e3d68a9b105903565c08ad5152a294c5ad8b91176a2d14a59835301a905e635c84d3108a03ecab6815f018202ec4238651178e2e1456d8a9d17722d245ca8b5f28421f7c2ed8353110e214c9ff89ff13ee388c2838c2917e234dc5d78da91b4e466437a8afb022a096c62f8ef923f651c20afd56d0d7227b43ef83cb2a25040e17382ed090102ee26980fb2ada1ae44228847020603043288a0b01763d7c54f839307821f4c440817902be571416386cf0a66213c76a9249035a1f4c32889f913fe32c449b8e351852420c5388a3f16463f3476083e51fe22b4c46f890b1fa23fd2538c7d313fe38d484189f71a6e2fc461489f91962322c0d68ccf1dae3f32299c80310a614cc4fc46cf8d7257140f68a9f108a03ec97c848108fe0ce417182db05ce53b41cb938b17f652a490081d88a6733bc6588d09165236dc367415f8036005c00c9231263a265c4a380370bb60d4c42789f913fe27dc6588937132a30a45f88d3720b23f3488486fb0dfa242c4458ed7010a10e40af417990a227dc66e8bf1141e134c07d956d0d72194442281030182211c05d8a9f1c6e5714505839302f219d403688671c1e2c843c88b7b045f090438e417989a603ecab686b90ca2200c42281030182211c05d8a9f1c6e57140f6839306a62ddc7af808f201619b4a3386ed212a05e42ec853324025684a128a051e96092411743c194160e4c35c865101f62114081956d108e02ec54f8887297210ac9ff8e37002e0064918931d132e251c01b85db06a6213c4fc89f7196226545f88fcd0df61bf444581131f724bfa1c9c6b90ca203ec42281032ada211c05d8a9f14162ce45188a7115622cec9d98b41109e27e44ff89f7191632c46148bf11a6e) (ReplayFast.packedGroup 6 0x22944fb8bf113f233bc9b380ad158e17746bd80190036005c43f89f50a960ecc253846108be062c0da804722e60c946fe913b08e1011e9b380ad158e177464585f71322152c00d8019002e265c4a38037008e095445888b511be22f48b48ea709164652023d367015a2b1c2ee801b0032005c4cb89470d5a166c98e916911ca011c44c84ad1ca9129e1d980190036005c43f89f5094e4d9c0568ac70bba440ca918d7b0322214c4fc8c8b0bee27dc5f8887f0a96006c00c8017132e251c01b899b095a095472a86ad11c3011c98e44a787b20b1c746887684ab177464585f71322129c2b4865f22d202dc0dd88e311c222445ed919504aa0e2a4cdcd7b0322214c4fc8c8b0bee27dc5f88997128e00dc1fe88b1069646347d78995040e123c445487fa6ce02b456385dd2206548c151922f0036006400b8997128e213c4fc8c8b196226448bf85f715ba241c433886b05b215d445888df12e245a42458eae8a974d9c8a4842b26ce02b4151801b0032005c76789f5135a21fc557801b0032005c2a58cd1133606040ce8d12935b0a8c9178433086a26b245dc8bb08a526b69b389e926ce006c00c80170696440ca9180ad158e178c4cb8947006e214c4fc89f7132a2fc469b86fb0dfa31745ed888d022626b28b7d1031862548a767c2a310fe0a8c917842b086610d48b7454b8032005c557854b030201d42048ecea2df0a8c91791032a464d9c42789f71a6e27e44c88cb1015a2b1c2f180190036005c4cb8947006e21149188c5d117a45bc1ec83f107e60f4445881590cfa15ae32f856b10cd45be00b80190036440ca9182a3245e4d9c0568ac7109e27e46588cef22da2abc4cb894710d63b9433f867d0f2222c48fc879f08e234bc68c516d932e251c6bc834b07de2f9433f867d06ce0b5c458515f9a6e2fc460d810f10760d5c1aa88d90c3d45763e9878a9caf006c00c801706960d4c5578cad135d393611f90ee85470a8c3f2d31d108e4d9a023c0190036005c02390bd0c664cac31545238bae1dbc29e42a3a206548c00d8019002e265c0208947006e42f49b380ad158e178c15180230a462abc1a5885513f227fc4fb8cef132a30a45f88d37108a48c437d86fd0fca14e41098e551c9a463c0878dcb0eb2187c86386af11b139363248d5a8fcb4d9c00d8019002e0a8c2918aaf069602b456385e32206548c42a89f9132a1f9437a89d88fcb4d9c1518523155e440ca918019002e006c011885513f20d2c0568ac70bc62654881952310aa27dc69b8bf113fe30a42f1801b0032005c4cb8041128e00dc7cd86fb0a7239543b482a10742463c08789ac8a7331742f18d8109c6387c3578f868a47006400b801b004602b456385e31f3609bc8819523132e01044a3803706ba3d641ca9239109e27fc4fb8c291a6e1f9418c8539054221149188c5d0a461da472a8d8109c6387c3578de99f0e33c637d95868a4748c491c91032a46006400b801b0046213c4ff8e3513f232c46768997128e276488687731cae383c66a8869102a14242b681950cf20b542914539a206548c42789f919da006400d8017042608fc29c89d88fcb005c00d80191eb248e48819523109e27e4676839500823e6c726829b13b2084c29cccd513d10a8e9b380ad158e178c85e8f9b2206548c00d8019002e010419f82a30ede1d5c72a923109c614e4557839505361f948c78cf11b311f961ca81f52b520ddc0a6453985461d5c918801b0032005c3b189d90dea440ca919367015a2b1c2f1834b17a90a8e19f9367015a2b1c2f18f9b2206548c00c801b002e011c02082a3053e0e541d0918f021e14e472a892524621f943a445398bae14e441a8719048d24966788e1e91931d5c4644919869637a245dcc05123104261a685e302ca042406790c311762492660c34d1981397e72f8734a2b30e3c1c8835706aa48f24f4c8452461116e4f4883708b54526423931ca27735c45575103907e4d9a40bc2530696043c40b8de11d89433632390cca1ff47c4a0c50e58d3a47c2866c76b1fbd426e07a81f1029d425683a869d05da21ca83ec74910953ab603a82b51d59415e3d9927e918f2fa41ff8181235601dc0cc88c70abe43e449f87a70f0d3e1e0898c2f0e6a1ccc3eb8f86a02b06a43544fff8b02161c3774ff99b3e411c5d14feda5563ce27e8c39525653ee607c91a09f43210c22781f51f46359404d93849ebf473c04d8f3b1eaf1ba437881a303ed3cd606680f70bf22e1a50ec64714393c767bd81a90e42161c24d950b00f53c261ca95ae9dab1b249c04ac5958a02b456f4ec79962322c2ee918110ce17dc16c81910aea22c444c806911a6257c4e88ec71daa03841b0842313293b5600580b923f93b1e64585dd0bee15d425887a09d6b002c05b92fb215e3abe2cd85469d470514a084e8783aa0552742c63d212139f65e180ad173938de910898a9bf337e40568d229c470f541e781cf1e5d375e21583cf2209348e69189ed16ed36c679f942b0721369e7898b889b3f2dcc2588bae9b2f0e9c1c84d5196c22e5c6fc8afd1bae2d2a6a4c67916fd348e4f68ea29a132d7c33c8b4e84db09b45ca4cbd9eae3cfa644c6bf0dd1138612984e10faa1cd2637c6b719112fee34e8cbc97ef2d8459980b1179d2b0ea30807a94b3191452c4a7fa1fe2e924c6c7951585246643b87b71d19)) (q (ReplayFast.packedGroup 6 0x1d40d38e9c88e3102c43a887718c232e43e2819d286608e48ba4389a6ce006c4f44037a21222ca011c04b2735006e0099366802f18ec7ef4013a206548c0568ac710aa27e400985e32291004e881952318c6006c00c80170046276437a83892472265467680132afe251c01b88a1185211c463b8cd50dea094c6f3835706aa315467c85a10912275c3ec44718036006400b91030046276437a80ad158e0e2491c899506962abc67680132afe3ff46588c8b132e251c01b8213042e11c450283531bce26bc3e984a71bea0f6420391bd10d20d043c889e52219129e00d801700320d4c4d7834b155e02b472b83ff259d11c633c917f2aba17dc25587090d7221b21c4ccef19da006c00c801700462764009957f07122abc1a582231be237ec1b34389894e440ca91885113ee2fc41c491032a46004cabf8017003600647ac922f271e26bc205917d1a2637d406686751af628121c4c0190046004c122832b883621d2121c7af2035008e12180190036005c01189f511765062121c0ad0036005c00c89af004627d48819523002655fc42789f717e24e3c9178d6b28321ebc63084172535008e8819523002655fc00c801b002e008c502884f13ee2fc44fc89911962322c0568ac70bba265c4a380370cf245fc8c088671c52064416c85751166090c4d782531e7e0edc9b692fb0b361972121c0190036005c0118a05015a2b1c8819523002655fc42789f919624604645917f032219e443382d9128e265c2ee8e290aea22e44e788b112e2237c45a895d13fe30a44c88701076645a424584b70f4213842a340238046006c00b8019135e440ca91884f015a2b1c009957f132e251c01b9149008f27dc5f882531e7e10dc21c83531a6e3174a318a828047440ca91884f13ee2fc44ff8c29015a2b1c009957f0036006400b8997128e00dc1299419008e008c8a485e304aa1f4c3eb82430856329c1c8883906aa0d5cacb958684ab27dc5f8825313fe30a43988839071e0e2c0de86fb0e6a093469b88a10712043c08988d9111641bc17b4243a832440ca91884f13ee34dc2f680ad158e221c42390570d564c7495185e31b02372c72a90bb1fb9011e05680130036006400b87a70fbe28643c483cb0f0e1c842af857904864d5422088c68083322c7d54013a6ce211491891032a46214c3f289f717e201042a582a3245e463412d8d3713f233bc65893670036006400b80131a32011c50280ad158e265c01b8fd918ba22f48b689f51eda5062020c0190036005c0238a05002634649b380ad158e440ca918aaf047e2114423921124624c748c785e3021e24946728e548027004c9b388450dea48c2009d367015a2b1c00c801b002e010491c82a3245e440ca91884f13f232c40098847263a178c4a38ee507e2152c4bf899710ce19f445a88f519da09bc506899480270a8c917854b2206548c0209239109e4d9c0568ac712fe005c00c801b04aa280c45289f717e227fc61489f904de265c4a380370f3a47d43c988b5116222cc48b884524621bd4009886506560d54ac2432b8dea274c47a8991044e17a463e899506ae222c244848b0e661cbc32c825b0b461f62009c45f0656004c17c873084ab280c45289f919de32c44cb8947006e0d2c8bd8aab07de2f944bf867d06ce464c45a81b7843a17a44ca40418032006c00b8047140a41d400d8019002e09541a582a3245e440ca91835d036e213c50188a513f233bc380854b00823e6c1ec92b7225a0da4230829b019a0eb40ed801b0032005c0238a05008242f431f814e84ab11c412a44a7a53a5062238c019002e006c023869d140906de00c801b002e011c502869d21fd011e9b380190036005c0568ac7008e19e44fa8675036e0956557928f283106de8819523054648bc4298a03114a27dc5f889f919de322c9b380ad158e011c33d86770bba152c137801b0032005c4cb8947006e0d2c8c68d9322f622d447a81b706d617ec0fd822917ea12c408988e11ca906de9b380ad158e011c33d801b0032005c4a389970cee152c151922f2206548c42989f919de280c452834b22f622cc47589f717e2364c33c89f50cea0374ab08cd6808f006c00b8019036e26bc1a99367015a2b1c15191032a46011c2ee854b132e251c01b885313f227dc6458cb1132226545f885f70ba6197432c8845091e3cfc2a085692462081c37a8f5d1a32506416387af253506de151922f2206548c0239367015a2b1c2ee826f0036006400b8947006e0ecc12a834b06ae0d546bd8853019a27e45008c8b1962264467385f708e2197432c89d9030e122c25891951126222c47188d31152059c070805103ba06dc09a42558036095455791032a46011c9b380ad158e177400c80171af6214c06689f913ee322c6588d370bee11c44ec84b11caa129c4fa840b27c6463c6e588e0894f177489a4471955e08fc8be85f306fd09568819523054648bc12a8aab247109569b389e910c64d9c1d982a3245e440ca918047015a2b1c2ee854b0036006400b8997128e00dc8b78d8f10a627e45018e29132226544528659091e1bf48bd856913364042023c0190036005c9b380ad158e177488195230a960a8c9178997128e35ec42989f913ee322c5f885f7008e26bc6d983531e7e06fc05a8995108a123c9188bdf0d5a4522023d1032a460a8c91788531406) (ReplayFast.packedGroup 6 0x17ca228c3d5079e073c2284fbb90fe2f0a74bce9710e93e6e224844707113dde31e8c1f0c163f547adc0ef012530860478c2101253b3e5dd8b6116324e3c5a54e9d857a0f5273cc6fb1eed006e22284430035367e27984bd0a690c5e1c4826525be1fcc18b4c1fa5464c523adc71d0e360904266807a8e7b03e434f860a89fb0bac12244278ea24aca04bc0970eb6113a04bc2b725f215fc1ff8f7b07b202540218097084e3da43c884fd0e7929d68cb8a4689fb1e4427e8a75183e51bc73c4c1f97962ebc6cf8f9b109e20dc60f4a758f2213f40668e7917962dcc5d7884f13f233b453a4e798f2213f44348a0f136e33744278bad16e229d67d4821321dd1cf61ff92f90ace0f64021835d04de1cf401484fd14ea213c4fc89ff19da32c449b8e3510d22b6c54e8bc716e62ebc5d18d9f1692360c7d485dd296220e437b86f9296a0b2c16783bd0786203440a816302ca0c042de8bdc94eb2f2c5d085dd1d391cf61ec80430e7a13f42ee8ba11dca2e8a39ece791f363b945c144fd97063b945c242b7872a29d40748ecf1eb629d404a8043012e109c7b4951b0f2213f424e920905d64e8c422874310821e3c39e900b28de0aec15b473d84261cf27d5c1d523a939e67cd8e9d109e32744fc8c8b22fe39e27adca7501d202540218097084e3da4a8d83951eb60de273cce7917313e6e5e58b851b3e32727adc2eb04621f44049857f093d3b3e1bc823101253ade21f83ce9d571fc43f9838894eb0e541bd473d9a461cf453a4e9d978a2eb46928e1716e1355e33c8b88861b4a4c1868c33887e0e2253acbcb16e62ebc5c2884f18663ea239ecbcd174a2e1c06084ae884f01dc03a841301e64dac3e84097812e109c39e896f17dd109e20a8395067e340465181a3084d1cf604b84151a1a162c39e81a726d63a5a39ec07b067256a204bc415072a025c1ca873d255a3a34686473d812a4c6468640979aae0de407682eb012e01ea04acac30b16343404a44fb8eae0cfc14e4095812a0f644208791108a2f3442789f9196221a45e74095958616242bf839506f60de407882310126127c39e84fa8127024c04a44fb90822b0c2c483951d0215fc349858b06f603c41bc8231093e4cec02b8a7509f60e2442284d920162f3457e8ba5172e043c2f191629caf23a40f14ac3872a3ccc97c8ac2812f162c6864095812e02541c44dfb839e11ea66fc867179d25be03b827d29b923263ee87ab105e209e2bc87868b4f39145c3448782de19c2142d17f170d0a0e33c8b8683cf2e1c022c679155500963ab87dd179a011418c833f06760cd45b0828700f600941c484510b9e20ac3c887a9179e3fb45a5819910a627e465881e70dde16cc4648be5050a0a0c8df8b3283cf07c498f955507a106665598bce804b011419d87dd0eae0a1c03d8bcd067e2d8418c8199119237ec0f387870f221ea44138bcf1fda2d2c4298cdd090e283c01244878dde3b941ec8908850f1eac2ea882a8333011419f833506761d5c3ee8261050a0a0c14381990f523a343c48787105621f47de857925a906665e6831916c209245e781991696214c4fc89f7196233bc5f88d37090e1e443d589c5104e079c4b78b330b4e37dc5cb867521121bba4b7c1e70812566448486ee8b4f2ccc5fb8ec5019a0414087814d15f9121e6588bcf035a026c3ee8adf1542297c3c3882b0af201ec0c18849237e3e440ad8b9716662ec45d2855f0bc60d2c6bc90d721aa121c33e8fac83333ce466f8cbc808b1d5c3ee8bcd105a20cc3c887a70f5227142dd85cf0bae2ec45e78e9d071201143d387a9179e1eb44e287910fba27c43c7815b174a213c4fc8cb110d2219c1ec86750cf22e1c30780f903322ccc1ea908c808b1d5c3ee88330b9e20b43c889c50b76175c3d38bb10f522f3c74e838916ea1eb472b8045119221242d3404583ce2f3c12482611f7a01140b6885313f227dc6768cb117e225bc6c18b87254603bc75581aa9caf1f743ab882d0f06271441985cf0f2216ec2eb87a717621ea45e78e9d0712079c5ba87ad1d6e008472b82bf16c205b442989f913fe27dc6768cb119de35145f88d371d9e09244b78d830e161c345c384a104264a8c24f8fbb09b213f45d28b970bc62f946cc8b331eb3484457e496f907221a41c583d912dd3b3e46484d909324a145c392a30c1e033407c8bf69d3b2dd413188c91092136427f93eb093a213c62089f913fe0aec6588d451696219c942920d0cea2e1c59980f90c1d395e04c82bf1cab4b6c21f84809bf7056c9454ddd83ea19244f94d6b970e19e45d24d25970619e45d047e78fd21f9c1c44d198dde1bb42eb864e9a2315bc72c4ce596822d5c6d48af297af2f5c6884cd785b60d0a669cbb528fe2c4a668c35316752fd607c807a958f18ec7ee4aaf86a6202c40685bd1d4e4db48b28bda944b1afc4434a058d5a4db2291c64900a6148a4fac67d10d927a683f90de93cb03dc4ecc63f20f5275e2ee9246935f08740048a4906ce06447ad49ad8ed234924cdd2bf2a05265e01d803d1d89251e1d08cd2921b243444681651fe9238e3b48d0491c3178c65548c788a632e4351840f10ed224e1cc88608a3f350ca7880f70a3e4a8a43fc7af0fcb21cc38d858714491c2640384668be721dc35189b48ba72d4c8308b0a8b372e2c5aa8ddd167d152e38c8610894f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b207fcf6901fe210407e80f91d090db696f864c81ff3da442080fd24fa3a1405680ff0c7a3a8c6b640358f663da40ba803506da14b495f927d1d0a3ddc077918b1d390db6afa86ab006a3da40ba80ad0f661ad4a1e86bb0d6e0e2415d86710aba1dfcab18d0f26fa0f6467a8bcd16662e5c2d98093019604140918dd506da2e1a2d9d21d27990db631f9090806b3da40ba87b306da1e0c33987b306da1e047b481750f6246f4ab180ad12120e2465f803529e616cc75c8f11286648141cc871520f90db69f2959c806b02b401a87b106da55e261bc4bf186d17be41b88670bde1c2a683c3072625321e4ff89f704aa30a45f88d372562368c08a8837107251747e58ef3118129be26c84c1093d296604a8a8a8c8b1bb437986c30bb114ce3e9924a838f210c1d281f51aca3a1c7d0415381ee0e7c02c853302a6210c53784cd1d024abc1be415382a60e7c3228e03038e29648a58124811b413c04691770f0d2fe65fc8b9e98270ffc68f9473262612125fcc0ad17912c1604c845093cf235c2068c051d1e21ca46bc8770d4e26d23f2c44108fd1d4e3f3874886230c4413545d391762f0a2b1cbe707de158c50741798cf205e2121c3ef1a1504f63fa87f7071100467b680110485032646b89e7027a174c064876b0ea61db43f28843196e2dec5b18b0716ee1bd42718da31382469c7318d71249226ea4f3c0c90ea6304a30ac847170d04f62e980c90ed61db43f285ed107e185409e88d701921dac3b68059108607d41d28d650c963e8c20b81d5232d1856064861511ad26ae3718416930f1a8464a48d7907e35c42e980c90ea61db43f291a71479174e4c385d31a46211c2944615873210548b788748ba74b444c380c90ed61db402c87530fca32dc4f38645108626ac53785e30ba62e645858b251736185446b49e781921dac3a987e50eda4b4465b898713ce210c4d5cb5117162d945848b8d16764e3c4d592e51645279e41d88370bc62d9c5858aef0dc22e6a4e3cb970bc62e924ddce6d132926c616f8c028ba7210c2e949ab925e30a4450892b19da1bd41298da3044642142868c768ba7261c064876b0ea61db43f289ab25a249242e98b6916ca2d9c5b594cb0bc61bd484345d393564b4406487530eda1f942e98b0d167e2e2c5aa8ba709c626c48728e6c8ba726ac96880c90ea61db42e98b3b16462d445848e191719174e4d592d1249203243a989870eda1f942e98b2916822e6c5ab89e71f1e178c1ed891d126a254446683bd1cda0a9c8f887a90f1a19d499945d38fca03243b6898713564b442e984e30dea368c5858aff023f178c08f45d3938233bc4dd85e3164a174c59e49bb938e25546c049aba34e261c69180c90ea61dac3b687e524922c1468389ab16762cdc8b08b409357348c4d589bb1a46341c9248c870dea45845fc8b50990f12c49248b2916ae2c3c4f38f8f07b624746f18c87126a39b43c883bd0fbe4002683cb3f17162da45d395331bc23602582c7e501921db43a989871a4628f65998bb116962d8458c8cc1177526ee5b48b1f166e2c145a68cc116d526ae5bd8b39160e2df45908cc1169d261e064875326ae03f2465cd730d3a26ac83d485d9716166c2f18b988c83026c04c8800819319047028d01235621dc0d08e6508324b9c8d287a90f221f944dd9249108239b441f884301922e3c691883d132a232c4938933138230744f38d07299628f43868987277119068898e050f5246ac8d2883f25ce49243f287c110ee399432088411cda210c0648d23107a249c1ec91ae8c83210430586410c1e2174322805722ee0084aa951df8196024a8d7d24916562bd46bb8b7ea35738143e087a90fca35a28d4c4450901468e5a5834d166514a62948b869c0b21cc350883f10e621d40d4807b04fa0b9470288348fcb1ee43af87e4a3431d84a57519b866e110c24151998b163dec9804417882e3a328cbc1f514264c2a20bc41724d5463e0fa86490de5081637e8995040a1cca81dc39b2a7d3a5e20e8e968487090c81d4c45804231128c1c4c300f545be20a8d01104a49341bd44718f8a106c20e8cb901f73a34439401188e21ebc9478c61002206a407d47c590ea21dc3e28e8c81db03b4049516d8f8a08ba28ec51d26fd45263619148a2cb11fc2428307068540ee3d78c6110e606a403d82e91e3a40ea121c7b510e630d42c38242a2931b141c4513b8b6607541c45019a032254a896c63d24cd0c6e5b083ef0f221e9c7b48bc917ca2854452831b08563af40cd814a826f04d409b80b501c9443640e86f303961ba23f0c7e10fc60e2287fc15b201543be31d86331bf142ee3ea957d101530b637a86f904b900de4a68a0f24ea2b7401b44a9911a12a445943a38f521f7c5e787df0fba1e9c3f187e1071242ec0e481cf10361e043e9879108562ec45dd86f521de43fc2268b4b06a60e8c6518c2d16310e8e5a5844d17762ec4599852116320e8ca1c920ca1ff1f8c3c087e10712073c85d83d4a1df12141ea844ca17b0d4c8438f3ea17707240eb8f7b137142363c485b10f1942260eb8388a0ff335467b911ea0df40241e850618b0e18323b8c0f50352182a0a9c645073e03dc0a9420b8ee2082c80dcb330c8e499a808c2050dea19dc33d84f12216404438744f1a3621e5c2785011840a0d2ca5a4fed86a6260a7efd28f08da) (q (ReplayFast.packedGroup 6 0x13c603384f0884717946de4005800a108a505c83928b91c9e3098726937f1bd485d46b980521ae24b0c0ad1da922b637a89be858702b4161485f815a54120c0c69d233d03c60568f4c812703c4049417182e2024a0b5c16b012505de0bb809281cf039c04940eb81d6024a074c0e9012505f60be8092818f031c04940b38166024a00fc01f0301007600e8180824b00740924715961e2bcc5b58bb51a6a2d5a1d2cd0916a50c6e2ee8677095a38a2024c7af00920b164238bce80931ebc5ca815f1796012457d80191746178c3d38bc717722b6c52d8f690f22404c4fc89ff13ee322c71a8bf1179e34dc62e8dcb021e249435586af0c3e2dcc1d28b5f0e2a0c6c16247158fa61f5c443842b22bd0b160f989ff1c6a27e46458b9515b62a7452d8791101609542dd8b170dde19d47bd81a726d60b121d2cafb021e2b6c54e8a5b03060c6c8ac8b850e5a3c1a18dc69f158d01263d78b9500322e8c5dc815f17961e9c7b487b10f2201241d2831b0c922f1c4278b9517722dcc27185e315b62a7452d89ff13ee30a469b8cf10a710c6e082845503e22f1c56d8a9d14b60c6c6ee8b170e2a05441cb8855166227dc08a8253069609545f8838b008e3afa38acbc710aa27fc71a81a7179e463c2dd85cb102a006c18c907686371c546a981a706351c565b984e315b62a7452d8b1707f7321c42a43a58f5e2e545e583a50c7e19245c2953d16e50e967b481f10f5e2e545e5801917460e9430c8b8507f6213c4fb8d371f4a2f3c35592710dda172c7bd801b08fd186607a869f1a7d0fee1cb83a110aa2cc458b89f70696094c8ab43a5972a178c5e5892516e501260f88b950bc62ee40c18791074a03d434f863f0c22132c5b984e300920414492404981ea18fc34f86110942426c0248c84874b2d7c5e38b951772213c4fb8d3718ba2fc44ff8c291c6a27e46458b850bc62b6c54e8a5b04863c1c3eb88c1115a0e941fd92ff0e5a45621fdcd3718ba178c30c8de8874b2ee442789f71a6e2fc44ff88a1170a049c5ca8adb14b63e9488a94710c360414027864909b23aa460a8b1700a643040a784a1299d090e357942682bf00643d7879104da056c1d28843107e2f3c3b3815f089e2ccc12182130e3e12845d28b8716c219e45054243974a2e1c5b086790485057e1fd8a1d16662e1c5d28b9715fa2d841a5815e87f72e1c6918bbb174a2e5c33c8b3316ea2bf41fd84e31ca50e960ad876704da18f441f8d6c853306840cb8e9c83df03348bf415b8f5e006441f826d0f22056c14c8bcf0c4e07ba14cc15b053220fc3d7801904da3da43d887a70f221c545e781ef97762ccc5d28b19170e19e41a58867207a30620adc3a503de327c639842b053220fc1368f690f5e1e440f9815b0f661ec43d392db1d7a12044b0834322a60c0c690878e874b07bc64f8c7308560a6441f826d0f663da43d887af0f4e1e440ad92db03e612041a1830322ca45e442f831a82b7056c5e741ef993e016421582991ed207bc1d2847f034a3c6a64fc6470eca20fc1368d6c98e7189c14c8f690f621e9c38ac69f0c7a0c6e0f9908a85331ebc00c883f04da1ecc7b487a70f2205e414c910516662f3c18d871482f32f240bc8bcf1542297c56f8bbb16662e9458c8b610a522e1c33c834b156e10d40188433248e035c3ea8f8882f32f3c5998ba516322d840bc8b869417282c6fb4a679b022d9a3c0c16d02951df633a86108e4f501430e8d81021e2ba238ac69f1eed19365ca8b8d0e4e2cea2a5c1a1033e0dfa292c239042109b641f852504da30043d8918500aa46f400c87b31ed21ebc3c888430a96348c312842b1bae0f4415d87fb02da0e2487c87190e2a1df432385cb0a7d18965e78bbb170e2e9458c8afd172e043c1298679072240f4433454b81f21a7c31e854b21f114961368c010f6246f47b487a707323c5c749836c890f4dc45be426d9ed21ec43d787a704da46e47498c0129fa4be41b6c4851a0e11fa136cc010f5e1e9c0b9c39929f9056e5a58b8715fa2ccc06e9214828b50f487f40cb82e6024a047d10101da0dea01ac5930e69006601a80ff015a006442540358f6650f47b487b10f4e1ad49c9866d032e4a2200cc0ff0f663da43d8808f019600d42ad87830efe0514424801904ca008400e80ad287a08440928715179a2e1c3a48b970bb6136427f878122c61aac33687fb032e043c57e86490dd614940a74145806a1ecc0ad4035811e00743d780ad01fe1ecca1e8035028a09b43c782a7216e0db404d86b70cde056489294ea86db402c00c426d811e1fc4a4b8018828b0ae432640cb811e1ecca1e8f692726032c24380ef86da0062065c7b3287a4e4c7b4927d20be023c010815b0f061dfc00c82650196181ca9a904b0c4a1d2438a821081971c64108408f8f6650f401a8f69011e49f40a2809302e603bc64f8f831e42032a0a2c55d098a266a047c0ff0f6650f401a8cbf0126023c2ae94770d561ad433882190fe605641368a67028a1d22136c0350f6602b43d787a70f6213646858bcd0f22214ca5692fd04da16cc6398b849a1700d42ae864d015a1ebc5e69249054e534c4294cbf8f6650f47b481730cda03fc05687af0f222f3405686b50d5605cc42889f919622f3c43483d9295a07c477d478189b22f345c38b970b67176c71c40ff8f6650f407f801d1eee) (ReplayFast.packedGroup 6 0x36566ca8b968387178c5c7410d821a070a765c0ad179e2d2c42889f717e227e46588ced015a383c82c879314ea21a490683e917760d4c66a87d50dea2a8456f8c99116622d49b688f51d9546ee5a58bb1179221444ff8e35210630a44fc8cb119da297c5e78bbb1fde383c82c87930dea3ed464c880d10d2379c99451af8fba1e228d5cc232ac619b433885af0711308e0bd8c22a3530274a88505387ea414c8704cc586fa0904662837aa34b038c00491baa32f136c24790c50256145a8c5c6ad0d5e23028c2c21318ed45e62628720986330c41b747c380f21f0c916515f91762caa8accaff22be2cbc8c28b2915c621448bc89f71a6e2fc458e8b2f04a62ab4516918b1646043c2f1916322de45628c5c847166546164228b32a2f32c940568b32a2bf20fc5994563979e2d845d885631791455e6a48b9c8ac7158c58c507d8cfe22d27c7c7d726613c662f191d69e2b1e4c6ff4eef83da0e2276ac679120d38369418b9099131c9c5c7494796522e6c5be8c8f15e51ae657780dd16f1167635c8bc2884316745df8f191dde2db4093842125961e44421876b0bae191c41a886124c63d7a35cc9470b3b10845ac8e0d259639b4527907d1e32200c5e180ad173a455c76a8b1110aa27e44ff8cb113222284614956522be32245bf86790bba46044838e291af6265416c88b111be274c8b4848b0d7207fc1268c550b3a1f62644cf1510aa27dc69b9157178602b45ce8eef16da383483e8f190bae18ec8bc86750dd232248a48b8f05e231748b78f8ea2f33c545e192cb08422d6476a885513ee34dc4ff8c29114227e46588b1122ae02b45ce884d1c1a39b483e8cb51af20f645958847171e31748b78f8f18aa084c6fa516f8bc61abc086861c9e2b455c8af92cb1cda383442a89ff185255944fc8bc3015a2e747778b6d149e3c644018af522c22dfc3218f14a2c319e465f515fa0fa01f403f80811f1d3c562108b5910aa280c45289f919622f0c7778b6d1e321e442eb915f16560fbc6bc86750dd21bcc8a481db0fda3c54233515fa2be19d48e9515f81ee3c647778b6d0bae4b2c76a885513fe30a44508b111c1a39b43c88cb507b20dfc1098de704a61f4c13d8f15863220c276acf191dde2db43b78bc3015a2e742108b590f22175c73a8ed5105645243f590e307122dfc33c85dd15562cac4298d7b13f20334658886b281a0f6422483cf1e2a0dfa8abcbc3015a2e742108b5922a70fcc33f8cb49ddf2f0c77792cb28262efc7068e6d108e2e3c892c84f09c627fc4fb8c291a6e561c70f4eef9dde4492897c73305fe1cba892cb8f0bc639f2777c847178538ee8f0886a9aa7504c5df4421978610844a3c83f177d108678c87910842251c2eb8eef1785251e2108b6d109e27dc69b8bc30d56383405686bf173a38ec5c744219e3238349658e6d0f222f0c0568f23173a10845b6884f13f227fc6588c29128e33341c4801b03da3c6c44383d90fa621ac8c08d2d0cea2dfc6a98b8e928f3834210894715ea2db442789ff11423c6418c833f1622012cab74421978602b45ce894715ea3c6422a8e0d259639b4527907d0f22175c87f8b1110a227e44ff8c8b196222848928319067a438c5bf91810cf217742108d7f132a094c1a9827f01464b22892cf23199a0e240f695771e3543fe19f8efa88433c648718b7f030601ec06d8d070bb645fc5c78b9d0c661082871d2a3233d3bee2eb926e9deb19fc77a4e0da5962eca4a3cf1903ea3bec5bf89472ab242ec84b833d0cea438c87f8e0d2b5143fe965884d1e321e443bc8cb5105a20041ec83150901438e77d8b7f1e32251c84b863f24e2173c33a90bb067a3c8c1c48e0d1e35251e0fa8f19109a4b2c3c88bc322920cdc2218947212140f685692a29df73c643c880bb207a175c3248efb178540f65b6903d173942ee9519096a1234e9c3f685d70ef220b2842cccd07113f063628fc09fef043c7fb507d8f3a2ea282fd18116fd412e3f38cf50e9140f633c85dd1c5212c45d44801905a3bfc4004fa3867a4a8a0efc7e703be3e8a7e0c44526453e8e3f383891f430cdc41644fb846213ea7c7cba90f3e568a2e4d2f908d617227c4c64914253e1e19e807a9eff45244434f4d8eaa17344154f1b83da46a277dd2711ddf4e9c8a44ed5867649ba763c7bd1c613a4e03385770ade12a474a95aa9d0f12c441b8c7d1b06088c112821d1efa22a445885770ae217fc28d80dd00993a164278cb315a53a061a583f71dde32d2729c757239138e631f86109c331bd46768cb1132a33541af88689c0b07d44a34e0387de46026fbc707225d37a621a81dd08c9378e1b683809bc3378459e48d791ae4bc49474de1815a2d2a2ecc8390e560e3a2d4c5d9013616a49e84c85843a321486a4dd78bae374e3b78e7493631f7c8f886a31d1a26c42f94dbd859a17cc43981a517dd35ce64c8dd29ad319d48f24d658bba197432c8eb502ce021c2a34d538c5a1bb2151c33f0bae1dbc69888350f521ee43e08d011ad24a5c0f985b71f3a120418a82a29a7f340c3dc8c951f2221f4685c23d1d19341e3418cf181b635ea1f5c79707d608948714cbf99163b1c8bf4c9f86a2035c1b54c85906e20ec7bf48fd91fa0972254cfc10e1a1c2c10e84a898e73da43ad427984f212da075c63f0c163f540754a9daaca511250ec1151f0d))) (q (q (ReplayFast.packedGroup 6 0x2b426ad43d178608f426a450d8a1a4d62290d36d0779147e21e93b50aaa570211bc2370585143600c8bc28a0f213c63c881489ab00649ac44a78df20d661ac88cc893723dc114444f8f5e318443f900510e63c743b48d668777226445a88e51122122c8b443aba92a2d2a1d4c021094d0e7e57b8b5b1b522e42136c5d1099214fa0e3d0b7013a45420c2d39d0f5e39c438d9151099212fc04e90b7094d05e611b807a82a703dc66240d987ca40da008cb1901b22dd40c28841177600440a98afd108609b2008c0d916ea2c640088bc9030a21045dd80c9179e0164599912d0ebe2ec41118843172e138c0bc8afd038e382c5b089c119de488a145c50d1c1506164208185170e00445e480c9179e03645dd80fd174a19e41458b3310860e7c5d8875f24cd0e7e5c386f50cc90a2e421801117922e1c0648bcf01fa2e9433c852901b22dd458c8bbb172e09b42718afd1a861d7c0608deb1c15061606c8b75163218d43258afd02f321041368bba82b72ec43a68d6c802303645ba8185176205e431e88411776210c5cb84e310062f0c0ad8011179e2c6402c8adf14be2a84129826d15fa054c599926706963a8c5d289c70c121bec37e81c716c253f4193828b085610d4219839f09c21cd45ed87d3111a1e1c3c48f3701660ad424d8c08873f0fbc4e089c9196224cc4528d791416119c33f839991da07820e3c63d038d09b65cb8399106e20ec3704179908637e406c8b7502f22bf458c826d07332e5c08784e304a636646278993107224cc6ca4179978606145d8801101b2016432588431082071c5c38bcf01fa2e9433c8b75172e2eec2718df916322b7c52f8aa116c205e41cf8399075224ac6458cb11e6a396a1d4c83904a6282c60c8435086623048c587d51cbd0e666d18737138105e658c8b6110062e1c5e780fd174a19e45dd8df9172e2b7c52f8aa1166605e455b8d790f321e6c06f8a0f116a24b4505958e830b2f0c06c8b751632016452f8aa107322f3c45d8e630be63f7c8398b6107b22ccc193822314d6248c48e8cef183a22845f88935129609dc69a827b15fa192c4219105172e529c125824f08ba041408981db029e222c44b81a511d2244c20f9561058e061415483ba873303645ba839910862e1c5cb91ff0cf214b45d2439981b2200c3c9886310862e5c1cc808d89421c045e18b75108202342998bba8733200c38080d910862e5c5ba884128022eec33a84e31c8d09b64208bba82e707b472a414989421c045ba82bb13e21f4c3f9924b177503664208bbb1632141c5d886f501b21dac5e48bc302922ccc1298fdf179e1e4c0b9839910862e5c136907306a60ea407e8b870a522e9453f8679119a283c43689b307b22b6466a43a98a3e2bf46ca892b19da265438589c709425042136c64707323c5ca3983ff182624fc1d583d51d6e07d4900919107121a24637417381b21dac5e48507176205245998bc31fbe2f3c3c98b1910822eec323825316c253f4456907f0fa6084c42d94ff237e0de40d285d118060af40b9851f0d36437a0b9cbcf17862f245dd8b1917621bd407e8b87174a05cc33c8afd23ba391c07484a109b2154c24f4173970e0c9c5e787930dea2b7c5508ba50a5219e466f91dd248e283c50a84b309560d5c4db88a521d229420a4c0d90ed62f0c28388410c8e0d740b9856304da22ec1d4814882e703643b58bc31cc62f242838bb110822eec58c8bcf2732135206cc8411776191c06c8893089e05cc59945078c8e1d9454991e501b105ce57e805516321c940b983b30ba613543b5912d219a2a4c5c384d918a62ec226acbcf06ba2a4c9d041738e4a191c1ae84d5179e03241368bc31526398c0b9814889ab1c9443184d523de53f226ad073163213545498bb10a424e643c88bc91a9a1dac896932b249d13565cb825306ba468c8398d95102e24ac5ba8cef152629dc5d844a78f121e342d8855e875347bc41f8bc3166605cc3b284cb02b61c6a0b9c83f17622eec58c8b611786158c34e89e71b7a41cc4e38cc0829314a451e40d98c8e20fc43081730292134c06c41498c8e21040b981490b96174443091ef107e0ea407e8689178653f406c91bd184646cc1c443a98c8e210c42081730292172c2e8886123de20fc5e194fd01b246f48d691b30ffe47343c391510a7505ce0b9864723fa2182136c96901f905ce3c881490ba2191c43091ef107e09b442083a910865644253862702b603f43e681730c4a0b841768bfc894f1f1c3e8807505d60b84176837f29fa0f3c711845107aa4f3c52e8099018e494c00f426d9ef601540a485cb0ba2191c8f788410752210c136853b0a0e127425395e702b61f14aba44a780423dec41f84a709fa01ec1bf82e123861a743e38a5d1c4653f2136c8411ef6174441f8f3b1ac61fe413685f309aa28e49d14f3b9ef6008425f84bd094e13f48e1837e9ac7210479d91ed08e2358a79dc5cb0ba23cec313815b01fa510c3544f3b8f8e4e8c9f8855f14b905263238861107e3cec37881491082210c7af8d4301b13cee32388611e7646b441f901a9e77191c79d86471082210c8e751ef8c8e1dac43091ef23fb350c41f80d8a3df175c3b5864700aa21044218f5ea3db1a74a00907509a6162413e51e591262cca8f0c09d27d538de71b902a9c2f2d945ca8b771c2e2e2a072c0e51481) (ReplayFast.packedGroup 6 0x244c49b808305f70f941a683bf287e0bec7f4408399624834677852118ae0b5c1f2886b07c624dc1a68c6b0aee01b444c88d31172244c1b485ed234a1e4c4cf88f700d2257c32b89950cca080432a8f5d097200e4041465587ca33bc65882190a42483462b82d710d60f8c49b834d18d615dc036889911a622e448983690bda4694861865511ee199442989ff1a8a1e4c066848d201a4a9c5aa864716991956658920d19de315c16b83e510d60f8c2bb806d069a31ac45c88f70cca00fc2498fda8a43158c10c8b5d085a14822a1c76513291486658852f0ac602b49068bc50f262eb45df8791126e545415387890f1a1fd48a88a968433211c1e18563108a2edc6778c57015a158c1e18ba11726178c1a6899504022efc2978bc514ae2a640368991126e32c41f28e79043221b416b8799121a3d741df8a050cb908661e18563015a2e845c985e3069a265437a8bad19de0f941b480cd18ae084c1d986751a4a191c5b88521013a110c3fb860f12ce454450c8af900ae29743c782190e26205c181829f162914862b183c317260f940568ba10bc60d344ca86f5175a33bc62b8369019a34943238b7109c614bc5e286751cf2080452b8a9900da24dc8a4909715f2183c861810f102e1284446902d111216f41658520878714bc056806d132224dc6778cb107ca0d346358c5706d203344ac9149115a21144238655152a2e7c5da8b911cf2178c4ca82010dea2eac1e187f5110e10ac3a695151a3a1e4416589f51eb90f0e5cf85e3152a084c1c481ed12d221b43c882d70e4224348a8878d054e0ef41e1936d1eba1ab42a1865892d319d433c86ef0dda2e0431d90790c1d1a163fa83888cab33bc1a68c6b1962459c03683e510d648342bb83e300d226841b48c57015a1954542868517122e6c06b8ed90df63e7c3b2465587ca33bc658916710d60f8c49b834d18d648342bb806d1132234c1b488b9122646048d290c3024e22d462b885313ee2fc469b89970efa265410088911fea1bec32a9404915b25648a48cef07ca0d34658852f06d2033462b8c6b015a01b449b8bbd173a2a449ed920d10d6459c2bb867507c6455c45688b50c8e430c3be8f8316da26545c78853040227fc4fb88911a8a34dc8cb495999de0f941a68cb10a5e0da40668c5718d602b4036893705e225645de8b9d15224f6c906886b22ce46042bb83e322ae226445c88b50c8e234c489877d16da3fa48d28995078608043b288531eba012c4ff8493091a25b24acc2f1013a33bc1f2834d196231ac056806d10c61fdc4228a9f108e1aac43589590cf24dc47348b8892cf07d431f93110c1a040c50c49598a5e02b465883e5069a483443587910cea1e1c8a8935b152e248e5c0879316f522b633a9157212e2bd2297ccb1241a1e4429788ac91db466c8a448ad915a32c41f2886b241a15dc401806d19de0d344ca8c6b07c6414c8c9902e915b02b44568b530bc6211c5a848ad99620f94435920d0aee01b449b8cef069a22b46c68c6b06d20f8c16b85f1133e22d453e877c915b17b44238cb107ca21ac906857700da24dc677834d1b1a31ac1f182d7133e22d42f18a810ef9224e393940510b71bd45c546b99532295c5ee4601910e006c66685cf067a11cc95186ee8a5f02b4036893719de32c41f2834d0a5e18042ce8b9d1522293c5d48a7710da315c588867d0cfe089445a877d13761d5c7e081de8c0302b42b18991126e33bc1f2834d06ba1f7c3c385410e9a211442394c91efe180435586c3274e0cdc8a886d70db642441b48607074237e435c8947132a196437a867916f51d3621590012a2918063ef94c91efe577c8cd452f99de0f943a68601088a110c1c49149199a173c3f5833d08e620ac37786f125461d84390852f1a42207624c85b88c03218c42d8f232992221c3f594190e421c740f68fff015a207c40e8f1b0dde1bc4300901490b73e4435f86c322921fb49d385d70dae1b6c39080ad0ac612848a88787177e2e745c78bb316da178c81288548ff31d8c8e447cd8b5e4544390477d8cae17a40fe943e836f33bc1f2834d1b1a464c0db4563907e158a3b2c2d7264a19922b1c5630eca32c45d88011241a1e4c5e4876d2259158e2b18cb107ca20fc5d28737a3022e1a1cec76d073a21822b1c8410ac633bc1f2834d0e6e03f23b5c1c313291d966778cb10eca36dc90647658ece20fc008475f810a05a23a6c2131cc11cde31e8fd280db01b4382cad70dc320fc56f406d99de0f941a68edd00d9192e3c9850680db01b455e8cb107ca21ac33a860b0c1e128442989ff1a8a18ec7f0406d9962192c03646658e0a428a325c6791589191e265863b0c19020e1f2834d06d203346bb90c314ee36448148fdb11d629f45448855010600ec01f89ff1402351467381350a2e29e426581e30c76189e3be8d78891b12347d846258aea15cc4364609866e07d489584831ef64cd22b4c07900ea1aa2247c48f0cb240ac2b489670b3212dc4ac84ec8b6302b45e4868d179e02b411b8bb10ac638fc5e645638d1214b229dc39d0021143624f91de89ab574c1c44237815a08dc5b0868d09aa2f342868b330cea02b45558bce89ab02b426a8010846f08dc286c0ad287a09042864533945e0e2211bc0ad0a6600449df89f9196202b433a943d0d1a2f3c1d584011786006411b93588a67)) (q (ReplayFast.packedGroup 6 0x6dc5998073003208dc36482c700f20cf497c82a927062e1c117819928de031c2ad866d07461f8c41643a38d760e220ccc15f16962ec437a8011179a2c6442789f9036e2ccc1bf821318fa0d4c8998198855301e458c8011179a1b245a592f9275a2bf41a9825310a227dc5f88d952706024c30780790c160dfc317824109a108de3448236833300445e68a5f15422b7c1a98253194e066465a8c7118fe10dc21c879d07d2168445f4237846e2ec40088bcd055219d400c815f1696297c56f8b87109e27e44fb8cb117e2219c43583ab0f3a1e7c1ec83e9116208dc5d8867514be2a84a1e833d073a328c2408b1908560d4c79f870304963df21cec1ed0dca0bee3f0883085870e5c89542a9846e2ec433a801105522f3200cc791003219d40cc4097941e337404b42a99c1e2f2204bc011277d00660af8b4b00222f340dc8097138a104c00c8bb10f5a1e440af8b4b0ca20b0c17d855b055205149b342a980222f34427833705e22e1c209818314be2b7c4fc89f719da32c449b8bf10bde219c43484a70d020f9c45c889903e6244c4728481055210ac1a983c507190bee04b89c508260b0c0088bcd201619ac355939329de0e247eb839729590b0e00c8bb100222f344e287912a6a03e4250884f13f233b461e8710812f006400888630432025c9c986710cda27f42aa855d0f061aac35d86b505d60e2416192a50126494442542c385d600445e694ad072e46e204bc15f16960d4c10c8011179a00644318a5f15be4e4c16187d1028a01dc2aa85510b124f741c4923f29de1aac1788b9713362e1ca56884f1c420e5c0fa8bbb012e05a2161c15f043200445e682eb05c210441618395072e214457e89f717e20dfc5a5835328de4f742ae809929220844124826b10923652161c2e708224ab49ee81ed1bf508660088bcd02be082e5a581b9966606de0038c96833300447008bcc82bf057c3c88011179a066415d843d1dce0f3a0ccc15f036e06648cc95c118421554338947702f906660db815f0f22218c0088bcd087e4d9c2ad81b90f1e0f1c1e68199235506e62ad815f074622143399513041605f20dbc15f057a06dc62181b926ce1f842d89392842b08c490441b9887e4f7a0dbc77f0ab630cc79b415f82be56348e0851f087e156c9b3415f8372057ca1e817d036e562c8d5420b8aba569c5f588850b6219aa0dcc4010585057e2ae86c928be50f20adc3951a3d03fe07f867f0cfa22e207fc86b10ce0fcc3ce88b881fb18ec671408d80f64a8c6704011811a082c008408d81fe06e45e7808d00221d9c0ad8b8716ea057c889863515fa2e5c4208c01177603f459984e3174a03746cc8c0b22fd06e600887671f75056e296852881ff02340608bb1170e2dd4008884310822e5c6fc8bbb01fa1bd45d280ff0eda2f245e18149179e22ec7ef91a326de32ac40290dc829319e43c98d7481ff2ec44208bbb011a210c6fc8b970a762e1c00891130dea2dd42718afd00ae043c6cc8c4f2776262a046c0ff042a2f0c0a48bc90c7a2dd40088843108214ec5cb89c717762184271876717621bd40468b331bca0d2c5048cab12a61f4c4aa87870f1236648278afd0c0e1a749518bcf05be0b6c0ad408d90822eec5d886f5042a2f245ba8843172e138c07f89c7029218f400884d3179e1e4c0dc808d06a6181c5a589ef2545085631e839d0021057e29d8860829321045ba80ff1792210c5cb89c702be2ccc5dd81490dea138c38087910c7a00440dc83531696174c4f793a30fa208262c48606837323344a989b312aa1c346cc82131eb1057e0a48bbb0dea138c3c880111bca0d2c50490db12a612844aa94011b321a749518f7b15fa2f3c173815b97ce56a45b041498c7a2ec45e18f6902be198c0ad40ff82922ec40dc80ff178506e6008868926b208cc11e8f7682935044344863d0e0202ec82793932642402ca779103172e05243c881b7a382258205bc5d91b31020e3e487bd29d1001601588b9139e22c410a8f7d01ae26540028f9e80db18ec509400799de32c41f2886b01060f8c1a6806d1a7600ac65883e510d648342bb8765132a0b5c45c8913126e33bc1b485f1133e02dc32b80071fe9020e69d8cb1241a0b5c1f2886b0aee00ac041806d19de29dc1f1902e816f34ec658920d05ae0f944358577005601b405b907c82d305340a8864900b1020e67783e51cc206dc49b8cb107ca158c041916710d648342bb806d0cfe00ac45c891305f6059432b88f71132234c0b485ed0f2633bc1a689950cca2f345508bb11fb60da44288493091a03348d289ff0c8e35148068b74836f05a42f68cb107ca21ac906857722ce01b46778d3b0056536a0b4c1b701062e1c69d802b19620f94036893719de0d347e688df12160bec1b48cb115a60f94435920d126e0d342f880d7132a05a40dc95151a3a1d7c10441b799620f940418736816f32c41f2886b0cfe48342bb806d126e0d343be8542810701b449b8cef19620f94431834d076602b42978219241a21ac2bb852118d6315c1b483e305ae226445c88e51226020c1d282fb016e06dc0b49181297906de04284311fd25452041ccef069a32c4297821918d60f9443583e300da48342bb8c5705ae01a44e888b50bda267c0418a9516b606dc3d0408399620f944358cef07c601b41a68c6b241a15dc62b82d71172) (ReplayFast.packedGroup 6 0x17442db85b10c12463c2be858b0c9207d49b286f100f2049441585350b5644ec369815103aa1f7478f81d780424a6a0eac37725de19042798747042203a2092c3970c5e198c2e8918f0d3607d432486f10afa162c33a80430ec2075c1e980cd02a207543ba812514d9075e3c387e1103e075c24145b7872e182431786630ba207d432486f1231e162c42683ff08fe10fc1c485b71e9a212a331c64925f24eb400c81f50a12198c509856925f9198e1cb885301764fec5d28bcf170e2f245d886791c1d02ee4fc8b9700b632c452f8ba5179e2e1c5e48b4b0cf2460488480a120b2383c1a983e9091a550200cc0190176398c5e74655879e0c0c23d401980322f0a304c64903ea175c3048a128c97450c964462f882a010c1cb81f50c5d18f62e8868b0dd518d60fa88ed2ab118be6b888750ba7121417391648b6319240fa8a1324e2182423f853b2292503c0eb86d28ac715a48b245518f2215043c5403f83ea0e5c376803f231e1af42e8838925f2418a2a1c6bf0dd914ee2eb92710c124caa297c1f51f1114b67ce86f08a433d6c0b581aa8a3f102c83a403b80762a344228aa0883f18fc84a869d20ea279430387711bde107a28dc33f0eae34fa151c5d70ec241c201fc6c1102100f61ca805d0ec608fc2098c46807700f401d803f054627fc4fb8c2917e20e3c41c873288a718bc81a42a385463faa218caa3183d0c267f1823d1d1d0a8e41f8aa0846f20fc008421986aa4dd20c2c63b254603f430586f300f603d4943416d96722d248c08b3c82bf2e2c6cc8af0828b0af415a817702da154c03d40c98f5221d40648bcd192a1ea43ef8c350f0d028e3408f448103043c1c78391107607046e5403980b6009c01c88be80b7016c382407f81f243e203ec69b2165017e3b785d71cea452469890ff067e1fac1c481ed1e363dec377405d847e0de202dc08100fe01f402f805b00ba028c10c8f79028a2ae456f8ac51562211c56085e302be2ad4056835306122aa442889f9132a2b4437a8ac90ed23f440c28aad07862b6a0afc42d08a5051628f807d00fe0174040805b00be05147bc40a980a60e840fa8ddd23aa07540e990bb0672424a053d0ff054602963df8c948147028c2158453156a110456f40a382be147c05183091552029c0528d47129a119455a885313ee28045f88ce70a422a9402980430c92356c55681051b25028e55c83091552029c051808100fe01f402f805b015201742298ab510e22b6c42989ff13ee280471a8d4517e2339c2968aa51c0a2b542188237102a420c5568ac90a3614643c8834b09421c6c1c587510e5a3de2296c5210a3f2b044238ade88a7214c66d9580870b1da4946415f99e6057c49e417182e201ea0afc08100fe01f402f805b00ba3244634895515be2b14423884515823de42908aa502be114c56d88230bc60c24554808100fe01f402f805b00ba147cac186f5046e2f5456a83850ede366c77c451f86122aa44718769157a1c6c33c8e2e892719e46e0415f8bc60c245548a63010201fc03e805f143e016c02e879102be20e41a58355070a0d5c556861f1c3e139c55c8897135a23dc28f958282bf1e4405380a9262e2b24249815e8a43028c0528ec88a3f0c2402e885513f22f546768a0c89a318fc98880f5183d12e61d090aa828b138c0a244938f4e2b42218c3091552010c56f884f13fe3514422884710450f363b18d02874b03dc908823b26210c263708ad7109e27fc4508308874703746ae430980fa01fc02e808100b6017c10c95711ef10aa625e8606846f029c054864a8433211456f42158f4e46ba0f2d39d03ca45b43d7871b1ce206142bd8d211d1e55ea0f2d35f2a8906e62be878c83330b7c746415f8a0e2b520a2c0a30152319c28c40739bf201be1a98bd4803308640398019046e1b240af814500de08ec738855525f206e2037c237003205140378073072a1b241d19367276a155497c8381293603b403d414580e6006411b8231028a4e4c0cc4145842a10440a24199a90e3ca49b34073803208dc0af8b4b10c600445e68199179206dc59982a900e60c240f28bb11d9646ea184c2a90332057c00c823700222f345a581b716664e4c3ff8309061e1b2442f855525f20e941778f2903710e960088bcd02be2d2c0cc8bc9036e2ccc1548019046e1ddc9c9885f0aaa4be43ff830f239601cc5dd86c904260f341d28bb1045e06e21d2c213055206640088bcd17920e945dd43cd80222f342928bb1074b1bd49b142a9803208dc3648011179a057c5a581b716663bf415487f307120e940a283a3046a0f163a28210875720348879138874b006477e82a90fe60e2435d82370f0a19aa154c0191dfa00445e6815f169606dc59982370d921e1c3c4855525f20aa41d19367055e06e21d1d49129010aa67d3814525bd07963c3855525f21e24364871d045e08340dcc07b01da0e8a0ccc15f169600445e681b9033200643ee87891dfa08dc0f282af07121aec6c441e58332006411b82a90fba4ddc3c3855525f21b240f28f0d0747032c74141998332006411b8011179a057c5a581b7166601cc15483a30aaa156c0f293670fc23e821d1d00b1e1a1f843c582bf060620b20f2c07b25f205bc0f281aa8553006411b815f0d9251bc2aa855b00f61fec076866d1e1a02641d1419980222f340af8b4b1776)))) (q (q (q (ReplayFast.packedGroup 6 0x2b2e0668aca980300b401485fc97fb00342a3916893070d2c4c146a78d4e12da4f4cb1f01ba2ba22d4c0dd138d017602e8c8d09924be22c0c9e90b0216a25fac97d123a3daa5f5c17707a12f9e25986771b810c2e2e0806912f5083e185820e943310cc38148fd81ae037c50c475f8ebe23f25efc44521252f764fc89f71cf22fc445c4bdb84aa21525dfd285100a360a27cc4f91d49082634e81a505da082403d4b6590720d3c1a8870f001e55322e6c4f70b9a14f256fc2231925189e1f7836f21c2033438784a10c4d2b5e11b8f62808f08dc5d08b9915ae2d4c0238ba3192e2de40fa8b9f046e2e843c9839719da322c658886907b20db41c080cd08b200645b34adb908a2e6a023c39703ea011a56bcb9f161608dc5d088511406229456b8ad907b2102c7b3842d16792b662f98b9c95af2c2c11b8ba1173e21444ff8e3513f232c46458ced17322de45218ba30f26371472c859710d2419c1ec8fa9187e116256ac4d71efd05ce41885cf0baa05cc1c44ad19cc62e72564cea7111d26d658a8af91cde27f45b8446da51e11b44da4a679076314469b8a66958b07ac92f814e8dcf1b9c1b64ac1aa9613345614abd826a1c0c0c58e568d4f01a44af43098ed21a9c65c830895730e6c9a34ab58126182a558d4652bb12abe07b839b047e0df2549c4cd15252ab66d48b64955301d47e782e3188d2a967798968954303e4aa7807a953f39c43904a9d8ec23f8a54cc87310ea1a9464a4a9781ea06aa54ac6430c212a4e3dd8722843f087c1fa903882b708c40ad4a91a37a558a546c1950ecd2a262ce8866950b2f345d88c7117752a063eb913c94ff00fc4664a7d8472433a438c44110e129e6760878519f529de41c89f717e209543f18ef30e0929b64fb8d3713fe30a4533d5870c3d152e697823f0f9250cc2a586ee94c70acc03d4a5da3a60d2407b9061189129563a2870494a3299c5cd4a3d99ca2e3251ccc190c11288659185e31649287e7598b7c90b7216c5c64a1d98a22fc47124a198e6e18d2505c4b1189a1c2c16b893c940b1c0c31a45c5821e17124fec4e304a6043c6cc8c4f132620e48ad49f5856a0eae8d984508433043c2ec403b8076086202dc03b00b60eaa07fc05b01fd001601d805b00091ae602d86b88ecb016c3b249ef80b640ba1ddc03b00b60eea4f3c03b00b63a1a4e7c03b00b6462a4e4c03b00b63a4a4e3c03b00b645824ddc03b00b63e3a254c05b007612a24d7c03b00b6321a4d0c03b00b632fa278c05b09e1267e01d805b2021263602d898c9337016c4d7403780b600da4cbc05b00763e7a29bc03b00b614da4b6c05b00762aba12ac03b00b6095229cc05b007614e24b4c05b00763ba24b3c05b007628724b0c03b00b6442a1e0c05b00760f02011c03b00b6008a3aec05b0eb9256602d8e20927b016ca5a442380b6108a489c05b1d51243601d805b1dad23b601d805b1f59236601d805b23f5230601d8f06917f016c7e647fd80b600ec3fe48bd80b6392a45cc05b24e522de01d8daa916b016c54e48b380763d3a447c05b111d22c602d9342915b00ec02d8a20913700ec8f5409180b600ec048489980b64442343c05b00761a1a1fcc05b07f1225e02d803b25290cb601d832c9123016c9f9488d80b600ec9b6488b8076016c7ae48898076448a430c03b00b64bd242fc05b254d213602d8fee9087016c964484180b600ec7df482380b64b121fec05b07f917a601d85e8903f00ec8ca481780b642e23ffc03b00b629523fdc03b1f851f9602d803b14a11f8e01d8a0a8f43016c01d90e68f17016c865478580b623623bec03b00b640ca3b8c05b21a51db601d8f7c8ecf016c4cf475f8076225a007c03b001d1d3601d888c8e8f00ec02d8f708e8b00ec44847378076222a389c03b00b62f6a382c03b00b62302381c05b007622f2370c03b00b6226a364c03b00b622da045c03b00b6022a331c05b1131192e02d88b880d3016c034464180b622d231ec05b116518d602d88b08c5f016c7ba4609807622222dbc03b00b63afa2d8c05b185d158e02d8bde8a77138c69c43a987fe3ada0dcc675047238043c8859d041a06e41d4432b86562eda29ad2a317ea4a921fdc05b0076138c1fd4529a5463e0a195cb4716ba4bb458a403f86a62d1a00cc01910920e5c00c83b703ea18e4021803f0d6a18f497c836d06f100fe1cb8019076e0cac1ff803e891f334c5d543b783ea18e429d8a128657006419592f9007f18bc0fa8639220e010c1cb8563007d0cae317801903ea441c31c80430ba231645e7832b0dd61aac42883b71ad632d21dbc9f913222c645d28b4b177614a46b5865d06a60edc653432b803218bc0fa85d118b22f3c03c8043072e19d465a83d922c9011e20a91650ba60caa00cc62f008e00621e9c24f04b62c3a0b6c0ad072e0ffc656844103aa3b0c0f4801f003a03a41bd41258606335a023c05b007602b40928d2300860e5c28481f50c9218d40ea885307a627e44fb83d925f232c44c88d370ba205b4938918f06a61aac33a899510d62e8c58b8b9514b62e14023865d0142059424743d3815a45941b685d308fe15a4a3291490dd907561ff87e4824b03dc32193ad25f2131c30640bb80b6333c32540198c5e198c2e88079003207d402183970a12463c34d812522ca214c1ff80ba824b0e5c00c862f0cc6) (ReplayFast.packedGroup 6 0x11841a689f919de0da40c5917b1b1a24dc1de8a8f27ed164e37e874488b31a0405088530aea3f244fc43c1846e2e8442889f90f2633b465885ef1486116459283f706ca088c1a58c8b1af60f042c98a3288b32d4c16a8237174221444fc845916ce1e4c6768cb10bde322c521835d00322bbc68380a30c6a0fe41a98bd50e0e22242fdc0d10bf511663c98237174233b465885ef1916084c2f68a43159e21a425884591b060f6416a85f7296203341b286f90dee2c9449e87ff0702009c0688b53072e2bba63cc9f71a6e27fc71a8fcb1b863a2c7704c6f815a08dc5d08a4310bd31ae1ef82371742290c1938cb510a2009c4fc89ff140617b46588e35114a416440f89b90ecd0df605682371742290c42388451712319c1a9837d0016329c428843912772a0c12a87d514ed0df6056823717420e54aa5823f15820df42508b791bf2533a218c0ad046e2e844018a4318d22d4c3fe885316f227fc4fb8c2917e234dc218823f074a2bbc45e893b11c62d9a218c0ad046e2e84521800b07f609545b387d3099618ec82b843098d3110475c83ff22aa0aec09286859efe3c6c3424c67977602b45cd4bf5973202b45d84965822a0e340e08dd489db17eca5880e089134d043a78509170e21246fc8afd172e043c59980dd00222f341a5872517ea2fc469b847718b23c0c2cf861f03821c144b284ed09123272629c47f051a1202119c2330ea2495a61dc7dd105d2a9e303860b098e3d6c03d4957867e11f465191c903921f9a4a9c69d1e8d24ee3c88f690d4f3b9407c8d3c8ad719f42b545519962264455342a7907a254c473893b12ae283c1de865910da0a9c2a8400b961602b458c400180160004353456b9332283c2b54c2184b610cc1c54c15845a08dc7728ba09577280c45289f717e210d406a8460845b08dc5d08b791486218c432822d090e1ff40428a9b908e2e92116c22d0f262e643c882371742009c585875121d640e4592422d96f21a0c52186810f36190447a8793046e2e84013822d0eca08a41a78c390be22f52512c807137606ce22f81b308cd25de05787310c8207ec88b459596f21a0c3408cb1148626543b288688b271a0c3408cef191617ec1b583691bee08041fa91170c810d7e5bc8cef123208dc5d08b7901ba322c52185fb18a6037464585f90d061a046588cef22ce19044ae88f50c7a23ac31a835f06d2430c0ff873686bf214c5008ce701ba33bc64585f90d061a042fd83ef06be26546fb8201096e08a46ae8527a10233a2191c5cf0baa56d497c8ca3039207cc67a8a9a825b27143f0882b215a149c03d854f0b7102166ab8b768067094c728402780660c9c4288a03114a26e44ff8e35103e228401389f71a6e19d404283231ede371431a863d0b762194475897708ce076c0d981e10b2a04b46b58679144a164c2de902b16ce2e2435f86330dd5289651287028b2b25dc3fd8595144b0bf47cc85c0825b0c9c4288a03114a27fc71a89b9010a371443284670366207c4508027064618f447581e103b618d47b789f71a6e218c6b58a251a462ddc30d861d0b2604b438182fd182928962dd86750d7e1bac4228633090e2d8c2de804b05ee1c0a4dcc3f31f25021642889ff1c6a207c19388a1004e10d4042481f8f323442013c02700560a02042c30110a227e465880850e062aec31a408590c61f5424388451ad500ce4288a03114a27dc5f889ff1c6a27e4658832708be49d40c6846510ca371472c856f0b2e00cc51d8f810c6a18f44e988eb137202140d8839104a61f6a019c85113fe38d450188a5064e117c4328dc51cb2165c2b783ef08ca063493a89f717e227e46588c8b0cf2290c7c0863d0c8223ac46889b903ba035441d8357103e038401949b990a227fc45089f919620c9c0f089ab05fe3e624d5c8050b2e21a438183f10c69251e0f084668a8718dc0fa8542907f1e6c903886882072be45a38b831742323c59740a58b1626ac24080a5015a2e6c2c589ab09023dec4dc87ed144a2e342f18f230d56040c3c8883f176e2ee45d989c509ae41dc209894716822ca49888007131650124dcd14913723dfa4d5c33710363dfa4a3cc97132232c45cd8bb916fa121c6e690af10da03340ac83d90355162e2208443088a162c5a0838903e611cc2e7835318761f244e28e6d107e2edc0568b9b108e319a2c5c44116820d4c22184450712173c3f580ad1736452421586ef0de211ac2c592a30d3e18fc31690ad0f9227145798b8d1cda3c62235c443088a0e242358f7b1875162e221844507121fac2e791490dde30845dc8441168202b42c58b0f19460cfcad489468b1702b422184450712173c8a486ef0fd63084220883f176e26ac2c5884716820d4c2158bb90d5206dc0d38b2906f60e5c6529188935720fc5db8b7d088611141c485cf22921bc437787eb08822d040568b9b10624ebc23589ab10aa2ee44fc81b719162ca48bf80cd06f5319e70e8b8c98b30d2c8634c578bae18ec9d3914921c61bc419e81ed2109314e1a5848c989b1d84265863b0bae30f429f823d00a931263c88e01187f19d45634c3d8c764a8c7ee4c2fa5aa401c685939c98470e847804c21a9063a32609d1271621302e19f95a8981347d48b99290980708f47f146bd86a65022189c78924b620c2188c3890b9e1af4a87426b84d209ac18883131e6d)) (q (ReplayFast.packedGroup 6 0x2bba023c17116a60d7c8a4804706fa175c6e9884516162e6c1298ad713ee2fc473f8896923f08dc5d0817116a60d7c8a4804706fa35c45d1891f12b311b4429491fa292011c1be889798662cf2442c23717424524178827317121aac52188530b66375408a8845173625641aa821a88db280c45289f717e227e449b842d08d918860b88c6f16a50d7e5d2823717422e7c1398b890d56290c1af8b6710ae27fc4fb8c2915b634dc82284e320ba18843ea896686bf05c45a98b9f06be2e8c0138b9914860df456b884d167a221431d8fdd2546415c5ce488586be2de45d182371742290c5cf817116a62e941398b890c3721143fe8b9a86bf08dc5d0817116a62e941398b890d56290c40c884517322e6c37a885113fe27dc6148bf11a6e08245bc8d230b66317c273889706be2cf2104d075219218ec104907a88db0d4c1ef8e7f1e720ef41248a7284e71afc5d24047974a08dc5d0817116a609cc5cf89ab08561aac52186bf088e2e2459e80471616186c5cc885108da27dc5b38d37208a221456d48c3883e348a442c85113ee2fc44ff8c291c4e1f5444b461b82e22d4c40c8c6f174511b611b8ba102e22d4c59e818b164a2e240138851174627dc5f88da915de3fec2368b9c808f08dc5d0817116a62e7c0c58b2504de31ac5d1881910a227dc5018bf1114a36a47b38aef07b241d40234273935610ac11b8ba1174a111c59e835304e62d9c2eb8dd3108a2c2c6538b9a84e708dc5d0837d13562e9435f8b89110a2e642238b3d06a605c45a9830705e210ac3558a430a1221544fc89ff13ee33b46a28c2917e234dc73f8da91b66411408a811304e6186c58587571736294471384e31172096445b85971b41186e0b88b53046e2e8459e89f717e236cc08981151b5239fc4fc8cef1486092c5358737164a23a46b88ba307be25fc0f08dd084e7411441688330f2216ec64787370e8a22a438284df0c36146441b804d04e61c32442cd7d1739206e2eb876110650df61be8ba4903305c45a98471118e1efe592818b16790d7e45d8b9c82e32e941af817106fb45243fb8b9c86bf08dc5d0825d17362e940b887d306fa2c94521885113f227fc614835f173203c46388cfb173a211c09e8b89035a32a4274834b0ac6179c4ca435f82e22e941be8b25046e2e844618b9f04ba2e6c42889f91ade2e8c4238b89173a1fd43fb8389035a290c3e98255161627fc6148ec1069632a44fb8d3717e238d46778cb122ce3a041af8b671a5a247c27188370c36259c47687991b850d7e0b88ba506fa2c946b78ba311862e7c4238b89173a1fd43fb838903da32c464587bf21de18ec324835f15dd1efe6b78ba306fa2c944618b9f22ce290c37683850cea2de46dd910911f91a8e40c881b0f7e340464a86a303e6120444286ee95a3304499b48c391862e721e6c33f0799230e0b887df17490f0e2eb8761105505c65ce81711cc62e8a0b8cba5173a2b4411b8ba106fa2c947bf8ad709ae27e41e18b3c828b0aec15a81450712153c4618170904f16144134c3389ae2e72568cad11749305621e8c3295a3110459e8ad1046e2e841be8b2517460f0c4fc8ad6935745245d2437d86fa2e7c4d5823717422e946318b0b04ba2e6c129885113f227dc6588bf11a6e323464886ab0d7e45245c487ed066e30541618aef1b4e3bb2648d4c91739323621584411e7e2cf2634c5cf0baa0e2497c8f2308860cdca634c63974a2b6c1be8b9f174a0cfc4d58237174221444fc8cb1173a1f7c6318c150b9e006c60e4c63846e2e844d5837d173e2e9442889f9196200f45cc86f5072a0cfc3ef8831182a38b41bc4c1d867e0e5423e4c1587b24be443485d50f2220c21e0c79d0c790df65d2837d1739035606a81e280bb0e5402e437d87822e64401837d18d22cf21e0c237174226ac22a885113f233b44228b9b19aa1bd411b8ba110a227e46588ced0f26290c707886919320b541e08a8c93572b445d1495b8ba2463a47fccbb1569142e0fa863f00fa4be49d643c9867e44aa10dc1130f09009e11b8ba114861e4c4d583c9004e214460e8e3518521bd4006825906aa27e44fb923b18963b0467c8cb117e2086c1c584351376256c6319171182a326447f85ed0a1612d2631c3f308ae18f42b6881491ff1e4c11b8ba1135638d472c8b0b102a307462581ff1fce1bd447f8b2504262e9456b89f717e20e3c1c58457182a48444238da6935708dc6318ba091ff1e4c10e8db891f310d438943c9973609764228ba4804f08dc5d08ba510a627e46768e0f004e326437a8ada804f290c11b8ba110a627e4658879317ca2c9443483f107b2383c0ca89ff1c6a27dc5f888ff227e33b431e88f9004e312c1e4825d0716115c21a880d135620521e4c2371742214c4ff8e350f26371472c85970791009e22a802691ff08dc5d0885313f232c467687931072383c434870d032a32321e4c2371742214c52183c907de23fc5924c8f9fce0d541c548ff9c1e214c1e483f107e60fbc1ec89f717e227fc71a89f919da11543c988ff10720d543868c99004f24f4109826f1bea009a47fc793227e1f6c4b489d513ba10d431e88ff0716207c7f3825c991b08dc5d0885113f233b416a8793148620e40ff83571c1e1c2c4b08c9915190f261e489f8990f06441fc4a8f8dea0e145cc418b885a0f6c56b8a03114a) (ReplayFast.packedGroup 6 0x2d4c00287950966213c05089f913fe27dc33a856f19da38d45f88d371cb2202c385871116163f2c5ce88390df2084c113901d11e240ec78987a0804f08dc5d0884f004e2c2c09a80ab00fe2c940288ba31e8e2e72013c237174205c45a98005109e280c452802700a22e8c7b383d915b103c63868d8322e60c2a055c2371742004c5c4817116a60014078884f140622944fb8d3713fe22844fc8c8b173201fc0288ba3004e290c8a281810cea3a340508dbb058e12ac31e864111d6234409a8b0b064e119405580d1025e1ffc140413593f2322c0098b890cea36ec0668051174601fc5928e8d0d4227dc5f8817116a604d411d90f91e2636cc59e418180a221cc5d141358cea3a346dd841b019a2ae2078c07f164a01442388ba28103401c33a8e8d01421284566407f82e22d4c11b8ba10026009c0028b8910a627e46458a03114a45144fb8bf119de33b40288ba303162cf46c98e130696044c8bd807f0ace4b54040956111d61f140784081846e2e840b88b53000a214c50188a525c60202078ca4317321e542544081802608dc5d0817116a600145c4885313f2322c03f914713ee2fc40138d9302263f6450188a5228a33b40288ba313da20645cc87950d0e31e44b48ee080ff004c11b8ba102e22d4c0028b8910a627e46778a03114a009c1a5917b13ee2fc46c981131c263f6464591451a6e27fc6148051174627b4521863d11d6078423292e3115a3f2c5d28819173229e456d4051846e2e840098005148605c45a98b890c362e92023c1bd03823e92013c17116a6009c5d1807f008e3a34206841b0f7d011e0138ba3002608dc5d0817116a600145c4885313ee34dc5f889ff185238d421589ed008e290c5d28887103221cc3e98b990f22211440680f118f22e6c18f87310e5e10d4028407f804e2b645d14027802608dc5d0817116a600145c48853085617b4023802707b20fcc1f883df07de115c59e8b2500fe08b404087d3110e2e92040c9ff1c6a2034002407f802608dc5d0885313f232c4645842b014236ec5ce80cd1d7a0f441e7814510ce128411b8ba1000a214c4fb8d3713fe228471a8a430f221e4c3cc8b990c7a19044ae871b0e421e1c14982130fa62c2c13d881305020bf43fd851104f1009e11b8ba110a627e4658802710d5014646c8912804f0014009817116a617b41168868800b2e7c0028b25174a009c5b380510b7601fc54d8b8880ff08dc5d0801310a6290c56d85db13ee34dc4ff8c291a8a27e42719517135e08146cc85130a32044c251804d0e9a22aa028c02716ce2e9411b8ba10026214c4ff8c2913ee011c5218a9b108a2e244f68b9b124a138c4d7958716161bd42a58b98804f2e946b88ba3046e2e840b8801310a627e46588c8b0bda011c2eb8a9b171227b44228b9b004e19d42b480a11b7621ac43384a1019a0f643c8837b06fe06e40288d5907620a3477d40518bae1b8c0d1829100f6468412240278a1208dc5d0801310a6280467389f71a6e2fc40238a430dd21bbc32481db15de3c4c5208dcf01a2458c2cf813509ce1764963835500761d344d388ab0d6201441298080800b05c45a98b9f03162cf400291a7174500160b88b5307de0d2c11b8ba1002617b44298aab1dca27e4341868119de02c46fe85f105ae00142ca401382e22d4c11b8ba11486004c592802717460fbc81c834b15563b941398ff0804f004c5928b7902e22d4c11b8ba10d3a41d41ec818b167a2fecaca401396f22e940098b9f004e2cf43108ba32192254c5ce402780fe2e645bc8013173e05c45a9851f004d01fe0098b9f174a11c45d18621167a09745cd8885174610c45ce4013846e2e844298b79174a35c40098b9903022d9c5218185167a211454d8b9b1712138c4d78b0b0ec608fc549807f188d06164fc8cb1174a35c45d1804702e22d4c5218184802708dc5d08ba3174a011c0b88b53148621444fc8cb100262cf40c2c3df120e06145ce842b2991004e11b8ba103022d9c42889f717e227fc6148ba5008e05c45a98a43108a2a6c5cd8b890dea389c27187d318fe29b444384230892111c2c78012804f009c5d147eba37a133439083770c1d13a63168c1e88430c9c74a82231c6639620e4c37f06f608fca6b418593f2280c0c28cb1114a47d4434418593f225fc65894290ecd06065bc825d173606145cf8ba5008e06045d182370bae18ec5d0919f21c61bc433a81c90fda1fac3ef801303d62bbc76384211c01072602386f103b619d40b88b53110e10ac0e48e3b1eae0fbc59280f7275637b44184185846e2e840b88b5310a227dc5f88ba509d2211c5c48185167a062c6d4938f164a2bbc1d28b0a830b1f4c5ce88970892111c00985cb112e11240b88b53041206145d19057004e2e6244bc63b1e6e343c15a92a3055113a65d282371742214431d8a4309d22a3c5858255110913a611b8ba102e22d4c42889ff18523b045d28a0119ce27dc69b8bf113f214245218c811bce1cc4585825b110a32a42748423132a0d2c1ab8b250f0a1d341d288ab15de01449fc8dca910b211c5c442a985522a9a1bec76918050d7e1548ab4808f2e9411b8ba110a608dc5d0891f164a05c45a98a4313f227dc6588cef1a6e011c5d18885244602c45558be504e7064c2bb82d70ecd011e1398b89008e2d9c3558171108a2e6c52895c31186))) (q (q (ReplayFast.packedGroup 6 0x17c5aa86f506a607da0a1c35302862d5437a81f7932a27e422b414386a6175c3928e3d175e1bd497691d7162e2bec09fc76f00a619248e7411f908e02b4002811f0cea050c0fb813f167507de0d1813f8bc604fc09641a986a605720d1cb951c7a2d420aec6f51c39050e11b8a57007e2e4c5b88b5d168e2f2c5d685e309c60f7c37a8995119a239c15389c11366282449c86ad0d5e44bc6d6886d077e1c0c3cf815d0c69047e11b80ad000a047c093814314ae00fc5c98b7116ba2d1c5e58bad0bc60f7c37a90bd05ea265446688e704b6096408a8113129626cc49c8dad077a0efc0ae81a311d218d40f082c908b9068e48587371fd209da0a1c11f027e04b42f18df9172a2ceca7881b7144104fe392883910b61bd4523884f13ee2f7469b8c5c825b04b4892806f166d04b66688bd4823f040c11b883b0bc62e4c5ca8b3b16a221541ef89f9196a24dc32b83be820708dc0818bad148e166c59f8b8b10aa1ab41a98bdc820708dc37a810313ee214401f8b9323ae2be2081cbf11a6e23346d88cd106a60e1c70f8b36814b08dc02f87df108e053c04d86c30b9e53d405286e90dde040c08f81f70c9e4a1c03b860f254a413c40e411f8fbe1b0c02f94f503e204fc0a18f27138a3c942b4855923bd040e04d8649024607dcaaa92870532477c2ac84ef0b7102963ef805f0d8653d41e591a70b9e163c04d8847029e02b400292a31bf202940d381a3033a06a43788e9d023e1e1c2dc87910206356427782a8820708dc0d481a70cea193c08193e320d1040e08187250bc221544fc8ced1a3627e4392834b17ba216c4ca411f846e173c361805f29ea469c3ef83cb254602940ce81a907aa3a740d388471bf219d404e809b0e4a053c0568005100615643c191df106220ac189810502461dbc147920f024e047c5b88b83175a260c597411f90aa27e44fb8ced19162fc468d952913423fe2052c7df015a1aa42be8f2480bf2114052858b088a220c00d811f025a017c9758c5680bf029422287df110621142c5801b023e04b433a955900be173c220842b029e211c6fc82af10aa071c15c8288825b173c374929702590ae62e4841313890abe11b803f17262eb4a668af8851310ac42a89f913ee33b46458bf12b6e17e406681c704d211a41bd82131b164eba134cb3f20a22c320e3c9f717e227e49248f430a55047e11b805f014a21142c5801b0b9e1f7c4418441029e211c3bc882b10660e4c3c889c508de11cc94b8f110de219d495181a7249237e43278169020a040c42a89f913ee393c4ca8d370e56187c42d4103846e2e4c5b882891705017e11b80a5108a162c00d85cf1106211c02f833f199a27143d681f3252e1bc423592a31816193a052c237029e398c3ef8845108e02b400294c915aa3dfc35595df0d861b1419b919b0902040c79e878f0f0e3c9415c87911ef602942099077033649240e384a104d20ebc02f811f10aa27e4676923b175e2cfc0038b26823f08dc5c98b71165e047c5d642698a5e4c44a8d41c7846e02b43078df9038e0ebc2978505093e477c082826917262dc45e58b831a4a0a266ba8bac84d321544fc89f7132a34dc30e885a838f0e8402f81230a0a1432081c7df1efe5324aef919b066e120436186ab15aa053c7318845108e02b48a881c7138a1eac3c18f7b082641dc2af93e72492183c01082691bf20e8402f8102838f08dc19b86c50d5602b49d3882d27da175c63486d70ef2492430383a11bf2040e081885513f227dc4ca8d371125040e11b81031795053e3ef80ad0f4e16ec3c3814f0ff2071ca648f7f0b5e1b149d3915118d229ea0e3c7df029e0a243d38787078621142c5945111061804690414f8fbe1e9c3c385bb015a4d542e79151029e35f41c4844928a1053e11b87df0f4e16ec9aa85cf0f0e02b42ea855f108e0f0c422854115aa221c7bf89b10d561b7c36d86c5055e071c1f687750ec637e402c85f117262dc45db8bcb1706349429d89b5019a053a2f8cdf9015a001442a89f913ee26445f88d370cb2532c8c38d81090d0a262dd87df0f4e479c3c38145015a11043fc8cad29920a243e641c78f4e1c740e390208b771e9ca254595894238522b4c789028a1e1a2a5c1bd0b6d147e3ec86e113b913ae11b9012895317dc2fc80db12c1115e11b885116b9112e321928c85eb0d4c735427184e20bd216ec0ad0009083610682dc886300ec3204423892a1d121f6c78717a6154c551807a8553048c8ef4293827a3cba148d1bd08950a36494807a84f341cc5a3401180222f32139ce8f055109764b2871284773ecc4b440b981723f12116c8471a45089e41b870719390816320896111a213b20dcc4a12475062e2ec861e830b0d443a241818e621cd437d84ea82e31b244d4413587fe0dfc1bd8395048904464fb8bf113fe30a41298da309ba1cdc1ab8111071d04be4288a03114a27e4677806507da363c06f8c3110760d3c1a88c9d1af612c4251818f0e6e119c4788327045102ae42889ff1a8a27e46778c8b19da0fac25889e72982327471480d71392226203fc2b51d190146109823b0e1a3a346d240278b7a1f54405400595360012009c1dd021604c2002c07f164a01445d180051732009c2b3827d046e2e840098b8901022e72002c07f164a01445d180270ace09f403382371742004c5c489ed02e2) (ReplayFast.packedGroup 6 0xc66298884706311b862f1844286330b745918a2d165a1b8418c842b088249b4924858f17ba1caa298c08516550c6618c8e6316550c6618c8443908e2c8a18ccb3113ee34dc4ff8c291c6a27e46588a2d05ba1c1c22188870fa621145948ca90a722c7c595813d03da0c641ec886910d646043c887930cea2c8459385311a090c660f68b3108fe3c6c6298319052e20343c887930e3a2c9a383ca2d15fe1c1c44387d304aa1caa383caff22921c1c395c84516511c1e4fb8bf1145a094c12a8b2b0fa61f5426b8b1b244e2a0c371c11514ed110e8a482dd0bc61aac199844307421b8a221d14908860b742f186ab090607d4371cae31b96255450086e190a60a2236dc5dd21fa46022b8c80d0ae2204a0a1c1f10d1e1baa032c8370285018e032806280070d3c00140bf907602fa361c7570d851b5641c8a668da7138c4d7410d83ba04322b4d1e70ad11aa603a91d88ca3194436946718ca21aa200ec6510039007e328801e8abf19442af45658ca21592002c671000919b6336800482fb05f400240cb819600122abc55700091a4634880048d2b1a5400246998d320012333c667000919a6334800482df05bc002417582ea00120bdc17b00091a5e34b80048d971b2c00246bb8d76001235bc6b700091ad635a80048d1f1a3c002468d8d1a0012345c68b00091a2634480048ab7156c00246c78d8e00122a6c54d000915762ae80048aab155400246c9805625da0a1c83902850eee01483ba89e319e46b2406380c613c2001c00313351b0e1ca89568b0347142c046b9907228e2247c48f05e902a632180a8843719e475a412f822a086a030c061025d0436357810c8d43214c1534147828e06e2339c73b0345047e08f83ae811b18ec046422d8ec63ac2056c0ad045919be1cb8a5c8cd700a447e46659d6e2c1232bc02b132d193e01689608c4300ac49e461b80f22f8230cc02d116517363aa85cc8c0300ac3b245f9813246a22f8c6430c3117863a78c368b930e5441041198e9e04622ddc63f2135051615e81448b730b5c332422f8f6608ba012c0850049166e6a083ae8b1734ac1d7451d893214722acc4bf2181153e33580048a7719bc00242038ce600120d7c203035d08de03d80ed27ea3d2c12241c9846e0722295c2371509143611b8a7e89df08dc94f4487846e26d201fc237007d11ce11b86b888db08dc68c446b846e2f5a012c237004911a611b8bec868f08dc1a3445d846e3c1222bc2372841111611b94be87db08dc6fa43c7846e3d821d8c23707610f0e11b8b14875f08dc52b43ad846e2d721c3c23707590cae11b83ae85eb08dc5e242c9846e2f2a15cc23716e10abe11b8b92855308dc32742a7846e2e0a144c237165d07de11b8af8839708dc42541c7846e1dea0dcc237176d06a611b8772834708dc5d6419f846e1de20a7c1b90c0d04b611894a2823f00b451d80a1147d02fe32c865f037602fa072c7850ac610cc1c840a589ce32a489787d8810b08dc0a787df015a0014423805f1362021456a8845014a03945ae8b3516aa06a45a840e58fbe053c423805f1362021456a8845014a3dfc056800501ca2d245ca8baf085a178c37a811f25da175c6e98b1681cb039411b87df029e211c02f89b1010a2b5442280a51efe02b40028b93168e2eb42f1842d0dea047c6eb832a81cb1f7c0a7884700be26c40428ad5108a02947bf82f1015a0014401885313f227fc2368ced196230a45188b3b167e178c37a812d0bae374c58082531bce3ff463f85a10fb203fc4ed40a5846e3dfc5db8bb916ae25645a04085810a10ac02f8847015a001405288451f36220c5258bb9171a2d5c2e7819f038e27e4500886f034632c4673834b06ae21a44338b2907e219d424386790cfa53c433186ef15e6234c0ed80e4838f08dc9d441a3977227e44fb8cb117e22f944338c1b165219d499c8486833f08dc0568005010a1f7c42380a5108a2e342f183cb1f36173c02f8bb7029e2e9c5dc8a4b088e1e443cf879d23ce1e243c38831062620ac1e385590a9e0a5c14780b300f60de44298183165227e431a834b11122652052c08500be21145ab8237015a0014042884700be26f44228b8d0bc62d041a98bb7029e2e9c5dc8a4b08560f7c0528389035a214c77289f913ee25fc3cf879d17e234dc4ca81438dee1be447640a5810a21145a08bb907be08dc0428bb717724b849e34085846e10ac02f87df108e053c05680050e4a02947cd89b1023e175c042803f17262d745a38bad0bc61bd44ca832b125636a409f8af8810b1f7c0a7805f085602947cd89b1023e175c42380ad000a02145188b4916762cd459f85e30dea214c4bf89f913fe27dc658899518520d541ab814310ce405c3c8879d0c6a20ac39b876f09ce2c04ac38032828710ac0528f9b00be02143ef8847167626c45a4814f023e02b400286750cf20a2459c863b033d02163ef814f00be10ac0528f9b1362047c2eb8847015a050c5ca8cd10346329c33a80851612467c6e9914882871f7c0a7805f085602947cd89b1023e211c05680050bc6050c33a81f70512067c31d885513ee2fc489086790da9067e11b80ad000a178c2eb842b0de61ba486f81cb263e1aac8a4819f1ba64cd41d8879110ba21444fc81c719da027c1c042898bae192437986e903e245244e2933483ef02b400285e3029e)) (q (ReplayFast.packedGroup 6 0x4562123c27d0c0e015c1c3887b0f2245dc0108247109206a4182915916c22ec45ba8bc908422c6200acbc30d4a09f434e885313f227dc5008cef17e234dc6738a2707d6401c1ec8b3316c22bf45ba8b9708ee430c087834b09be0e3c8628693002a1d321f5c27d10a628046738a2713ee34dc5f889f919de33b435289ab16662d845d88afd17922e5c4dc847707d645bc26f810f08664b543818d9d0ace18d24d5c27d17861a9434e901d10f6060c3c888531402339c51389f71a6e2fc44ff8c29114238d44fc8cef19da2ccc5b08bb115fa2dd45e48b9708ee10841f588bd22de137c219884112d216fc770485796662d84a0f8b4a8d4b09f4352885313ee2fc483a88571371235e0d2819b1362183a42bc69d25aa30d46f7904900091a9634e82cd0d6a4024336427d93ca09f226fc85713ee34dc5ba8b9709be1ab4775441da9662d1213ed07504fa1a9420e840b1356134c46b85851686437c316885713ee2fc435ecef70d7926e65b08afd169636a45cb49b598f61c424d8c0051f1a19b247ec449003d155e2ab88fc935f2ec46af8bba935303dc4d449ab91ae354a4d4c4c71529106e20d8ab8934f07d431f807c93372c645228e491edd07060e08c9a91f302e40714693886623e225ec4bd0d2524a6439887705da153c3368c35269116be2ad854e8533173c7938c43057a0a6420185af21f61bba242c0211e4e310c03b855e853b1a2c42c92f9067a1eb41ce848485370a6c14e876f00ad22ce97480928d8b19e44eb45698ad22fa231cc3ff112e28bc60a838902f60f420bec1750ba23c9c0be45d18aba1e1a2a1c79f044a1c32202c4051c09040616e805303ea192476d8101116647540d386710d8a174493841018c9207d476d8543034e18e40298101125103be44b8555253600142a781d101dd199e15a945f182a199ca7348e18ab63052147ce6f108a06e416e8441236a266c23f848322921f4c96d88e11ffe1bd40d189a7051e1c824d3d1b50882452423f92db13433ffc38d499ba36a11047bf45379d8214dc37d87448a6f3b04398872f04b614da4cbcec10a6e1cd24acc9591eca153a062c33908020ad4062498783ea244c60a89870802253a4c3c1f510b2260c2aa92db01ce01ea4c1d3b507121aec2a749138ab61aa4489497982f6076244bc7f1112d25de4b08786846707d4324823292cf1e1c1e589618aaa01ea4acc7751cee21724abc70b0e221be416a862088330cfc20c8d0092a702146a9494b822a044c23940d3875e1c0c23980d30c6924f60668e3881cf05d474e81ab01ce1574002455985a221a2119c0531db627cc11994a909e61562494c63913e5106620c8c22923f01ec0ba866c92272164488c55b11fb1adc2a748ed983e03d429448d98802100c60f48c38aaa153a202cc950832101468089870baa503c99a908915a122ce0aa8fab0dd9226625a854e912f156c3c3489382ea00121bec689158d0c266a9837d061248a426587690e3e084c5e880cd1a522caa1becac7112e224c5e78d530cea4a8c70d837c912f1da42658bd091270b7444288970386224a44bd3411765224e6a988850222112c1a58b8f15ea214408789f717aa458c5f885d888971da422548858ed24cfa155c0930e7a14941558c1e91071d144bc48758d1a153a437c675229e1a3242ec17d0cd90c1e1838315105914863ba852086b30d6444d48598d161a3c03d484b8a7a16d48e7483183da1f9a410c74b03bd0c3e19b830f1061207600f80c69033348442c480b82f61aec33647ed8b9e1adc37747e982ea460c0be47df8d1a344a16dc2db066211423e6d50107111efe2eb8a648f7b05bc29d449d893a408a3c1c6ab0cd91dee1bd837f047e0ec228ec7510fd2098c19a8749105e147438d477986763f3a3bac4c50e351a6633a85f68d2f1a6434b473b82fa477a370d17901251a5e34b807a8d97007c00e80e88d8f0f54ab1820c8ccb02641068664896b1b2c3638388888721d4439869719290c662f4864082232114006c73b051221444fc8911001a49244ca86e105b900368af873b164e2cac0428b2d16621e4c1448319163a2ca44888a2d05ba21447078db913f227fc33c867d0cfe33b46588e35185215243858869137e0fc431e86350e26003422181110c41110e39d8289164e2cac0428b2d16621e4c4888db905ba07fc70e8442801b19044ae8f81096a0034310473b8a621cea2f8c7750be21f247184775989a30f43de8a9c8e771dd4598873b05120c6458e8b2d165228b4428877916421ff4221477985ba110c4fb8d3713fe30a45168ca904aa14e457f8b1f070b18ec1c24775965a2ca459587c507b2231c58d8319163a1ebc7b680fb05d23d442278afe8e771f4c595873b0ecb1ebc07d901f18c11cee144885113f232c4598873b165a2ca43eb87d505120c6458e8a2d05ba280c452884716461abc38987651c0221a433e867f07e218f23b2c8070f361e6431e83f3137232d239dc73b0885154633c85dd0aa11cee39d82890eca192431d884f15c6371c59047658e762cac3e9828905ba1d943c880491c8a3124590476585121e243b28b21109e27e464582dd0ee612846e086750cf221cc59847738e361c843b48a448ecb132c1c28a7a8e772ca458f828905ba211c8f48b228e572234653470793ee1bec69b8c510a71172e2e5864924e1) (ReplayFast.packedGroup 6 0x11c5dd89ff1852297c25191050a721aca030cb97002a2e1c5e48b75109e27e464589ff1a8a2f0c05580471776138c83289f71a6e545c88a81bf1bf21ebc50188a518522d8452f80610942348408d8e292962144c28b8787016a04ac33a85bd0fa6401c4568d2d19520f6437e84630e8a0e62030cb97002a2e1c5e48b75109e27e464589ff1a8a2f0c05580471776138c83289f71a6e545c88a81bf0f5e280c4528cef16c2297c802871b0426071c11f938916663a340308d8d200e2d2c1ec86b309da117a023c081220a2e5c00a8b8716ea213c4fb8d370102011c6fc87af140622944fc8c8b16c2297c359831b05fa38a4a588675200e344c1ec8b331986137c456832188ce078450c88e885fb2e5c00a8b8716ea213c4fb8d37008e1c943d789ff114238d45b084a1200a38241098b1909be0c9c13d828105fa14444b4881281032e5c00a8b87109e280c4528b6106423b7c5a5875116323d9c81383d901022cca190cb97002a37e45c38b75109e280c45289ff114238d44fc8c8b16c2297c359831b03f638a4a588675200e0f646e8845f09be12f445641fb8f5e00545c38b6109424014704821316320c9c7b3828107b21444803834f133502ae190910506422d2c00a80c117622e1c5e48b75109e27fc6148d4513f233b44fb8b6114be2f0c0558bbb135e1bd48fb877f172e201c67d8c2509ba07ec4678791109e27dc52f87cb11362ccc030898c900f213c4fc8ced13fe3514614877f172e1e4437a8a03114a27dc52f8807177e572c26e8b330f96233e2ee94b106b226323e5c68d08421554abd477f8dea389c2718bbe81570c844248b4b002a03045d88b8717922dd442789f919162d8452f88631bf22e5c08d877f015513b626f88ac815752c44278a03114a27dc5f889ff1c6a27e464583531b5202e44b280ab10ea137c45684a71182572c3cb8204815752c442789f9191602ac5ea84ed1112233a3bfcb7517622e1c4278b970e4a2d2c4fb8bf113fe3514ade836586a63bcc4b28968864300540608b8717922d845e183210efe21241b28321002a03045d88b8716ea213c4fb8d3713fe38d44fc8c8b16c2297c6fc8b971c5652c402386750e5a10cc26f89bc86cb21241b2477f97622f245ba884f13fe30a452f8bbb135e1bd467d8c250f221e5c3ca91f709ba1fcc31a821303f61db476680cd0cd645f4599436586420ecc00a80c117622e1c5ba884f13fe30a44fc8c8b16c2297c4318df9172e046c71594b11c4e19d45dd872d109e27e46458875140622944fb8d3717e227fc71a84df048622b4460845f0f2e0ff4032836523ed1cb63bf87ca864300540608bb1170e2dd442789f71a6e27fc6a289f919da2d8452f95bd06421cb442489af0f221e5c3ca87f30c7a1a4a45cc5dd29811fce03094b1166617743ef472d86022e1c52f8df9172e52c402389690e06263491d432196ea00540608015170e2ec442789ff1a8a0ecc50188a513ee2fc44fc8ced16c2297c431832110922eec4d786f518121e544038bbf08be0634396918d07f916b64e987da86432ec45c3884f13fe35146fc8b971c5652c41908bbb135e138c40292848643213c4ff8d452b7a1f4c1d98a03114a27dc69b8bf1114227e46458ced14be218c39287cb10ea090c456896908be3bcc17f834b0b5a0c841fe47cb9d5a22e43e586bb0d6e103c0ba956307111fc613781c68eff1fcc3f889ab0efd26f6381898d118126ae35d838892ef2304456879711970c2c40948b98d1a1dfc75687b48eff1fcc3f8838902f614ec2aa877f25ad215e4c6885690eb17747c248578b8222b440a47cb97de25da3dac68d10ea15542ae92d500f621740ba8e9c8d671ebc489868d0a06260c2aa92d48d4b1ad434684210cda15540ba92d5203916b641c834b06aa326450545038d1a21ea25ec6af03623752217c67b19e1108635a8874883f00ec382434f9d1a21bc1208ed08263033c0838130830b0d3c0c2440d82c64de21f5c42f21310c161008609001e1d3419389d1137620342b887a4859b39b45ea427d97222ed420e8c5d1cf222e2139c5ad0abd091e7da8c2b184105c60b886b28413214c4fc8e6d1ea506962ae84bc8343154c3c3417d8aaa0014081c17d02f61f8200ac015108e040c872841f1aa600544238103234e09f434e90b110e641d4732885313ee2fc470387910c1e12846af88451479040e10480150d3a21cc83a82dd034a0eb415785e31aa621145f787af180a1ed40dc81a104f21914216863f0205069634e801510e61e4413e811120ea091c4228bef0f5e30143da81a50342214432289f70c7e2fc451e85031abe12843074247883e09f434e885313ee2fc412392d324922d0c77b9408848f005483a83d904fa044434e8873212a1f2c2c49594802b004400a827d16660d2c5e1869d13b2033407a901d07b23fc20bfd04f0f19005600880150c7609f434e8247059a03345e1817f2492215a123cbc3002a18ec13e869d10a227dc5f889b90c1605fe804817f034a103490c827282ff407474e807504e5005600a91a7048e05fc00842478c5a232a0bfd10504fa214c4fb8bf108ed0056008869d0d4a2f0c00a82cd0c5a181c0bf90070f5e3f5426681a500f60b7c3c6908d0abd05fe066805704fa0e1c42889f913fe33b471a88a1048e0f640d29219256e21240d4830502fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333c51f407f869a0f6c8538d8c80a312b425183590c69011e2ee867b260900ce0088033002a011c5e18d7101be018c0288b8717762ccc0958bb080a335c43d491a718c221cc03f8e8900a23a320ccc78d0abe0ba478e412b8dea12ea06fc03317861ea43ee878900ff47c40cc85f280c71a3435a8928808f00cc5e187a91ae2011c8d38c6110e63a24746868d05be0146174908d0f1a3c742af4047806635c400a805110a627e44fb8a0319da322c6778bf11a6e2294023910524922d845c38bb11bf22e5c5dd8b3322f61bd44b28d73025501460198bc31ae2014442989f919de2d840128bb116962ccc5358b1880a31f743d48a2f07963a3443e92d50baa0a1c3ab8312808f469c019c01100a2037c882884900c649240198bbb194e2c62019c063008e00cc5e187af0ed20b4c9ce83d9042640e45994063808e00cc06f8051178621240f2876910a227dc5f88ece80a300cc0238bc30f5e014403f80630eee0a4c0fd86b305fe401c9798e8c85ff4b5420784c90f8600740a542d390f6342c38e41fb8f5e1da474d8c2e82e3451c1854121802a2dfa06fc0110066011c5e180df16c2214c4fc89f719de2fc4090874f0ed23b3a090cb4b03ca4e747b98b3281bf00cc5e187af0e02011c284801510c61acc03f805117762d845c38bc9172e2ccc428834b13f227fc4fb8c8b19de38d45f88d371b1e25946108c5d0e0625d44e580630fa623040cd87a50b820b4a031c7af1d5a1e2474687730242401a030c34b1db239e437e87450226062a028c0330f5e01fc023874f0d9e4e7426492d5185e29141d5403380222d840198b4b176200545c3804700c221444fb8bf113fe30a44fc863306a636cc082805110922eec37a8cfb09b218ac73d86b480a32f0c030801510a227dc5f88033169639fc6d98bb1170e2f244248bbb1d9e1bd43ea8b4b06a6297c4fb8bf113f224dc4ca85df0bba208c448868d0d6a108433681ad02162ccc2aa93dd15fa25bc20d807a80672ec406f8bbb0dea2f0c03086a5002a2e1c42889ff18522f24019852b1bce3b0458c89ff1c6a27e467680630dea177452f8c8b132a28cc1a5899f09522ccc57e840b00a23c2a019cbb1008e2f0c03080151792037c5dd8b870d4a184c284885113fe30a47da86f50bba297c50188a513f22654519834b06aa2ccc0b8843503f62c641938033036211920fdc40b1402339c4fc8ced00a245f41bc80cd0736004c57e41718faa17744ff8e3513f226446458ced137605c4033874d0cf612ac32e81870bf9037e424806180c2004400a8bb117922e5c5c3884f140622944fb8d3717e227e46458df901be021c63c87970f2a04ae5a5801116c2297c882914506a6019496340df9762018406f8011002a2f245cb8b87109e280c45289f717e227fc71a89f91916011c2848b4b00222d8452f9105228a0d4c4b289770f2a230206fc011002a2f245cb8b87109e280c45289f71a6e2fc44fc8c8b19da37e47e580de80cf1c0c0fd80670155037e5a5801116c2297c882914506a60d944b28ef3181207ea030c01517862d845e48bb105fe00445cb8b87109e27dc4ff8c2913f237e40308bbb0dea3ed409540618766004400a8bc9170e213c4fb8d3717e227fc71a89f9132233bc6458ced16c2297c023850900c2090c43a80df12ee1ab463c859f0b661e443cb898d02261664272807f00ca237c39b8b3302ce087452490a90cb5037e0308015170e060c33d8bef1b7601fc06f8b3285ff00445cb8b87109e280c45289f71a6e27e46fc8fcb1a6e2fc46458ced14be0bfc5dd86f50fae04ae69b801114be4b1c76c8a3306aa1b545998785048604aa17fc3b310c61c94030824310ea25a418f843305fe3bcc22f818d231a20e41fe82d51cb90bf62b888ca83f71c4c381863d131a12cc91d419b8aea15dc6e0412b88161a343ef901d0f6e05d43da956312121adc1c441298dee19aa055c97510ad011e023801080ff102c689807f075502062d8873480c31a343964047978600545c3884f13f233bc055804700c204a40408849220a0f643d78b870d66102c96a85dd1666530457e812b181e4012095c6371a42130c3c393b52a0a4704961932b0b6a18aa094c047178602ac3d7884f13f233bc25090050e36084c42481c7271208fc7468b3325b2401a030c047178602ac3808015170e2f245ba884f140622944fb8bf113fe38d44fc893719de2d8452f886300c202041ec8f67163221245dd812b1696066c2ee8c9d02522ccc8d18d8d081a4ae406b8e7922f60c12094c0cd07b208fc6d9920f08c204a457e419b8f5e005434684210d6a1f2c3368d21033650ea095cb61002a2e1c4278a03114a02041ec87af13ee2fc452f86b30fe6102c2ee831b1666530422f8461064a198c47795611b2502063d790071ad2140a030cbc301561ebc5e48b750942401438d821300c2071c11f938916663a3490b900680c312848028213002a2e1c25687af0e02213c50188a513fe228471a89f919162d8452f886303f638245a58b19064e3d9c140818d07ba14444588814808f02ac00a8b8717922dd44278a03114a27dc69b89ff1a8a27e46458b6114be2f0c6fc8b97008e2eec88a951709c606fc83280610102046c71494b10a26145c09586750b7a401c45683d9064102060308015170e2e5c5ba8bc9109e27dc69b8bc30156) (ReplayFast.packedGroup 6 0xac08883c705ba19e47078bb50dea044452982cc878f00545dc86f5002a211c76c8b9481572114015cbb11666048442989f9191633bc65890d7015633b401582cc815720e441b86f90dee028c055439986d233fc436439392a60042104c20912a60824008430b909e27fc6a289f917aa43541a8824780d218d44bd87370b86129426e8512841308241238b86850f0fdc7f98cb484130a1c18582dd010a04442ee820886cb02145d9434f8cf2047c0644325810a2f02185c30b1761040e0ba89c502050c8635a955086170a1c599812114be2eec37a82cd90aa27e464282cc860b18cc2eb95510de6577c99542cd909e27e465890d719da3a14aae86350eda2f541a8864f2b9a31f2064c0c9109d0a1e0958953002204ae4228b8710922ec40908b330256214c4fc89f7191632c45f88d3721ae2b4c5cb8df901460d2c76c818792ca0192094c3d925c1048600a8bce81e3214c09580c9938e27e2053c54f0aba217203fc403064101ce3ee87550bae3a7c1438393066e01ec42c81f3252e1fb44d5405f802a2f02019c17b101643dc42c4015806600547ef8d5300e635c400ac01500be0f1c185805f802a398c07880151cc6354c192805f16222ea48d3924916fe2cac5a182230bba21444fc8c8b19de32147a4887507c204a41b54063842e09ea02fc0151ade0c1403180151ae201fc1578b971646017c65b8845069637e4166407f860a04842f1807f1786469c4229249059a354a03fc015014e032465b805f00fe0d3a090c2dd030d01fe00a81f5080a302a031c305108e01fc03180150ec621fc3dc87f90a360d9203fc015082a2ffc6514063802a0c1403f8cb700c501fe00a81f508320e8431b841721664cda031c849060a005405381211aa639b4031885513f233b45bf85dd073226543c8807f04bd0e6664580150bba265412f92492aae19d443785f7096227a21b2c015067e1a8c400919d062a175464a951f266d0d3e5998b87018222e457e4325802a110c3e08d010d2e3582190cc1509010c1600a8e6301e3354c039c015030e0c1468688451ade3f7c078869d1cda2d0c0398847030d0c1600a8d6f06090c6e31d853e862739b46094305830e04441898bab06960c145da86f5177a061c00a8f55108e37e45ea431386160c140c3812102220b7442a89f913fe27dc6768c8b185234dc4238b7f008e2ea45c78bb310ea317412191b11f6a568a185c187002a044454c8871249241d434e83d9192a16249ad4305908a061a17fc4c501950bce333855b0d510ba624e889285c312d416fc5af0cda05ec1c442d38a9e19b4280945684fb2e342f1940484670d4c2ee8165020e03440614199874208ca0c3c0151cc62f0a0b1cb2d176a0d2c7a141219cc6005207dc5dd19d501fe41c834b0e163e2c59040678bc6043c49240339ade0052014c63d0c961a4c38988f70716093c114401580ce00a401982dd118e1f1474480fb1aa6325c00a807f00660b742ee8067216219d46c383d90f7200a40888cef1bfa084c020407f806600540428120802b00a4019811100ce0b7400a807f169e177446387c5166a0f6442a834d13f226546458cef21c22d64109818680ff01fc0b140fb8f5e1d9443980fb0fea0b7c0cc407f80660b742ee80670f8a0f6446380292492044442990a513f2322c677804706ce084c03f81878f5e401443984a10d3101fe01480330222214c4fc80670f8a0f6416e88c724922d0ca95807e82c7019c01987c507b2231c0148187022200545be8b8116723d4481c8b070426113c5bf407f926e0efc0b183bd19de214c50188a508c2117c0f082f311d2242c03f4247810a2dfa0edce790b262652055c66b044e0daa033c03305ba005403382a70bba068c1d683af005204441a580ab010a211445d82f5037209e412386f5119a239c21683db1366247449c83691cc20ef46c780d71fd21a1c485898c8157354c033c187005200cc08882dd002a019c04288bb2492211c42a89f919da346c4fb8d3717e237e413e8a03114a27dc69b8bf113f224dc4ca885b01562e9c3a08c5d17b902ae37c86f70dea2d5c5a083db085a02ac73f41bf943e2652033c033108e061c73680290066044416e80151bf2019c8d3924917a9019e42a89f913fe27dc6768c8b1c6a35146148d371a362dfc0238bbd17522e3c5d9877f04863ed462e806716b1061e422803281e335c474b82d2805300a47ef8d52805311c401440b988663bcc41c80f080533f7c0148ba881570d4c1f58a69077e05943af402996b200cc16e81211ae23a5c1698b4309a61e4405c81bf0bba38ac4298d7b13f227fc4fb8029191626445de8e35094e17dc43a90af0956061c0b2816311161cdc19280ab0a0e165c40641bf80660b740908d711d2e0b4c5a184d30f2219d433d867703b621dc35f83d90bba214c4fc89ff13ee280c6768bbd1c6a2fc469b88a52a562e3c534845f048631e41928840817300cc16e81211ae23a5c1698b4309a61e4435581db0bba214c6bd89f913fe27dc0148c8b1c6a2fc425385f709562ef46e1952b06a636cc05c913f037e29520edc0331ae23a5c16984d30cea564443b858507b21bbc0ed885314062294a95846085a7134c16e840b10ee3a341708ded238e0f54224801d103907ee2d1851e83cb3194070402b805a00a401591d1145904ae2c58a2c81bf)) (q (ReplayFast.packedGroup 6 0x545984419802a2bea20bc0151709105600a8bc6881f00545dc440b802a2dca1fbc01517290fd600a8428878300543e74399802a1f421b2c015175d0ca600a87c6864b005458b4313802a2d22054c79f078101b600a800300da291c5d78b27174e0ca45d5885113f227fc5018cb119de30a4452916706260b741f58ef50c82198c31e88ef01522d549e28be5144a0c945c585e3195206145ea836703b61804861832704bf06cc4a340a9802a0c4c16e806d175e2c9c0018ba706522eac42889f9108e2e2c2f18a471962459c1f58ef50c8227dc69b8bf113fe30a4015825f17aa39e40ed87e30a72044c5868b690bb202a40af43518d120c6416f85550576281a194c06d062602140018e6d04be0c9416e8e1d17150c96423831286331a242a7431380da2ec2185c10306162384002430b82fa040c96d83d085af0fd443482d720710a2e303860d0cea03341cc4271932a317c052818484473bcc12d852a82fb1a443d5817c8327040c1e89563182a12d42ad820282c7185c63f406d80da211c64b828b00da09c401580030222088c16e85ed19da346c0c98b910bc6058c3c98e18851701b4001811104460054088834b05ba4c5c2f18847172909c603680030222211c64b808504461bd416e834b0ed5091e00a83248447005416e8bb914960d945da8851269e1e4c70783eb13f227fc4fb8b570cfe32c40038e3517e2435c4348b4117660f64220834b079e102c15d82b504de08767bf83431e3604f2036c003005617b4090806d166621444fc8ced1a362eec5e481938dea21444fc8cb121ae33b43c98e0f1c3233544348c99043a065418c8a8c80db0484001802b0bda01b418986f510a227e46768cb119de346c1b78b3316c22f946bc879d03263a043b3419390a227e46588be50f3a1bd4676836f19de3bd432083f7172e18b4313821d04e101b6090806d000600ac19f8bc306262ccc111868903262dd41458b9710aa27e44ff800718522d2c713880b02061f4c194422396660c4c5e1806d024200ac64b8a5f0dea33b4677800716960b9c1fb8b970c5a088c5ba88531b5a27fc4fb8d450616150c123430b95fa0d2c77842478dea200c320830b21aa26541a88185048e129426e854511890fde1fb8854861720ec18543f793ee1bd42f18de486df1e7c43482d50e190ca6336800524b21adc2aa84d48627000c5dd430b8bd208746f942e79816269c96d428b8c5a1a2435a9097233e0b4a138c5e91ea5088e18292eb21fd064e31d8d3129121f82036cb3305ce0484001802b0bda21444fc89f719da32c46778d371a36435c5dd8b190dea088c8b58cd500da2d841f78d790c4e0d9c0c9862d0c7620ec3b38b9716ea3174185406d90a227e46768bbb1632088c66a8bc91be21e4463b8cb122d6001c5a590d71a3627dc69b89ff185222842f6845500da3bd4138863d172e245c13b906d05162dd2036c68900da202c0cfc19f025509c6676822319aa1bd462a8cb122d6435c2f18ef5132a18d413889d318ba1f62095c7e1105620b42e7812a80db1a24405919f00da1adcaef838885cf04840018b2b0b3a0c4a13bc30525461a6c3d6833d04ee0e7472a87e084ef175c81e830484e31bd46968ca916c9082631d87550bae08241b792a305da0b9c41987e703da14b2001c845002a1c940158b3300062f3c5d8934f0f26383c42889f913fe27dc6768cb1000e38d45f8916710d20fdc13b856f0ae645ac64c909f102a1c4441c82f904e20ca448a838b1d8a25040de843a84ef00545e7885113f232c48b389f717e227fc71a8cef19da297c7078675269e1e4c392863504ee0d2c205c40b15922032205c64b13b63bcc4478ed30fb509de52f82231d2a449c250883911122b7c3ac827687d71e6433e8e008007005452f8bb117922f3c0018b33005617b4344885113f233b4658800721ae2d2c5e183eb004a1e4458c886908163802206c8970a6504e609c86ec881745ac54644058fba02421f5c7dd112e174451791e7135621721f0c55d0f1d000e0018bc907bb00945e143db97d60e22001cbb1002a2ccc01585ed179e297c58c822310a227e44ff8ced1962228477a90d722d6192c320891b12ba000c55f91271c0226d474c906d107219d4250804b15be09de49e8afc800700545e78b1910a227e465890d714be33b48b58ef50c8233bc111800316c20fbc313919306ce1c3c0c284a50c762dd2001c015179e2c6442889f919da2f0c5e487dd0f221e1c2a08cb122d6435c52f8ef50c96246c4ff88a1044617b422a906d00060dbc5ba400390a227e46768cb122d6435c77a866311ca19044c88cef036e088c13b804b030a000c56f83670bd221948b4436f8eaa08242eb8fe525450c6e3aa85d70635064e0c9819506dd01fe0f9807e878f144482642cd832a1c3464c82d50ecd08263aa863b0a5e522402a87e70b9a3a7c095c337071102462eb8755105500ae104802b034604ac00882f5002a0b2415382dd0cf206e437a8793051247744338a0f136e260466a8091002a0b2416e917f054d04ae422802b002102ae2ee81da80570054104802b16422dec5c28b81269e1e4c5a7812b143e449c5838879036e2ce2015c209005604440558bab108a2e9c00a8baf05ba19e452385dd1c0232d442887990f360fdc4fc89f7108e19045f88d3700c22e2a055c2090156) (ReplayFast.packedGroup 6 0x72a078c033176a2cb40bc885113f22c4c03680f114a60d2c653842b03b206745c041d98c6e23b446c8989177905e60198b2d10a627e40038b4502f221e40198b2d14a6214c4fc819d833a2fe20bcc1790066214c4fb8d3700da2f2416e88471722178c1c28e0c82f300cc596885313f2001c5a28a53024e07d41d08bc905ba11044e3847f09062e042008333229242ea073c3a103ea261c3d98f6910b2100c07341438c96190447b81428297192c320863d11ee042c0a1c2290eb21d12085c2591d820e3c08589ba823b143c40940f1836e2d12045c6791f5e02aa03ac691099a1554413858c806701d44a9803280eb01d4422803280eb00cc042805f011600cc298808505ba200c03a80fb01e22dfa03ac08b0066021416e85130be2047428985f1011600cc04284d100f201d411681399766293c5c78b6d07f62c4208ecbb300cf2e3c5b6806715e903c633c8d7f01e1022e4238032808f0f6c59040338a2600cc023852b1785011e1ee8033802200cc2898047023a04e40908b330e02200c5dd8a5f16c22e5c5ba83ef0bc6138c4278cb51dca27e44ff89f70cfa19fc6588cef185234dc62e8d810d5e050c3828713011618f44ed905304e1050e897905313dd04e602380330a262ccc2f8812103ce2d8208ec047006604845998b6107de214465a89f90cea19e46778b870c5a182c06684d2808b103c5be804516ad011e02381ca81070fec5ba40238046012c12890550e69011e59981210a6600cc023843f00fa04745c38afd0cf24502023c513006614cc0418b751666048409c8b870cf2177442a8d7f13f22bf46458cef03ea05e41888047159e30342fb8b192a02128c1a583d90cae0d9a09cc1390296050c5e1419d991616a48bf411d8d8207b431b811d2a1e1bb40ec85d5033a141a03ec6c103da18b403e86ed1f4639520a5c62d11b235543058389182a0cdc657814a827318b446c876305ce04e46aa860b182a41ba041c20b0ec2020c11e826d00aa0edc13192db08ea4462136c0830c6617c43b085d70a7a09b427a850707120cdc03f4263aab207d4a80932a847b020c31985f1079a0cfc698850703e616ac03f420b83da175c36086330de1050e34f87c925461f8485685cf29260e2209cc62d25460cf434f87c9025620d44168eff100204e437291cb062a015c2418c07053e0caa09cd2a30a3636bc3ba88351dfe4b0c36b8d170c5503d62968120810718cc2eb8a130dd207cc99587c9066e1efa019c0110a2604e43a580f5010600cc35d817b0286202c101868905b5050e0bd86bb0136144c2eb880b0d161a3c42c87c90406050c02a8405023215820a1c74b067608f461d8e670e4500ce041874b0fce050c01986890d1e21643e484f706620e22019c14300ae1f9c019874b04160e24183838704c614ac181817511ae558a131c2632ab5082e3a585cf0d6e116433690b502ea2aa403d41438fce1d2c2eb846b0bae1f9c3a5814300aa04648d0852b155201ec0ba889305e619b20a1d3410fce050c1c4851d17c61e9c3e487bb05d1050e96086b70aae098442e408380661d2c041820b0d7605ec0a1880b04060b6e3478818828707ac0bd86bb01361d2c2eb86490bc2050c37587c90d16216416d8c3b0ac2080a105c0830e961f9c10584f707120c1c34788590f920cc6198882c860f1f9c3a58389066a00cc424830302ea224c84787492096083c1eb43038e961f24416830706620c0c1fa83ce89ef1d2c2e786b708b211ae554885885b70b9416d44598cda153c0ba8818866b1f9c424874b066a0e24131851d0ea61f24847868f11250cd63a585cf0d6e0cd43bc8858866b1d2c4ac866d02ea1f22105c7e7010600cc3a585d70c92178410591a1155214ac42c807b0286224c179c6b70ac1082e32485d70e96148c02984f70a7e0e24131851d066a1c642354033841610fc019420b8e961f9c10581f305e5082e3a587e704160bce3e4882b105a17547c3420b8d1e100c3f687cc82f30f3496d8c0a82970cac23e40f584160482041d0b50d1218fc041860b1f2203ac07a81788273004429981390a262e1c0908a5f1666052c5b083ef05e62e5c22c885315563b9450186750d0622945e187910e02200c4898983226e27bc2aa855d07120b1c8fa86bb00f610ac3c0885c85e7325c35a812116662d846588d790cea19b40818bc28297052c5e1413f8bae04fa0a5c7a7122630540a587e110161a2c17988588a67048410580108a5f2dd45e187610bae1e9c09587bf03da1aec19e88590ddd140635a95510a021a3c3e445018d6a55443df833d10b104e628981cb0d1217c43168f830d6a0b4c2a78501027218aa169c6890c5a1ad4169452d90a627e40038b4a82571e9c095452b842a29147cb43db882e001c59c414b8206052c3c4878712ce174415d855b08060f6a28fc69500f5146e3188aa32a71144e036895300da0042146c3cb051906ee344880b12223aac1c48c1509ad04060dd8658802b00540804507802a19c2281c0152ba113b600a866e89d7005470b44e5802a1932162c0150589135600a8d0889a700545fb44bd802a505a25dc01513f512d600a9452893b00546ec4147802a051a238c0151941118e00a8a4c884b0054212445f802a13aa22bc0152795113e00a8456888700547204429802a296a164c0150591108600a8b5e8837))) (q (q (ReplayFast.packedGroup 6 0x2e5c2f18127008e000c2f6934109be0d2c4ca81150e263bcc8638ea7049e016c089827b02ce195c07184951fe2219432f4143966607d4044804702f200cc5e48a5f172e2c6442881b713f227fc4fb8b4b191632c467788a117e234dc1a58e8102c22dd40de8df9170e0674567823d12ca1c4c4d290c71d4e093c3588142837b06dc0cc8b4a82c300cc5e48089163221444fc8cef1d020d2c658916713ee2fc44ff8e35036e2d2c0bc8b9714be011c001850926822e1c11e8965033a1c4c7798160833b05e45cb8df900662f2442889f71a6e011c2c7859f18f2305408287911786103435d897881132ccc0448047000605e40198bc915fa297c5cb885313f227dc5008c8b196233bc0038bf11a6e339c8b38b4b091211dc5ba834b021e3bc462c819d033245bc1f584df140906765cb8df9170e2b3c0e0859f007242820ccc1bb17850226599804702f2000c0cc826f00662f2452f8b970696213c14389f913fe27dc6588991000e38d45f88d3722ce2d2c04485e307d6137c70e80b50c7a01a431a897311be04543898ef3218e3a9c089880d02ce2194818865e830b1e642df8e010ae631d20c0ceaf09e105e6424804681bb037429383a2823b3bcc8a6411784a627e44fb8255132a2fc43ea86e3071d03c670e870710a9011e0198047082a103c20d8117083221444fb8d3717e227fc614845502f20ecc07883f7023a0b742f1916f069612d446685b7021e17647504179808e103c20d8117083221444fb8d3717e20c4c1a6811d05ba211c1fb85e3119a127408788a2822f00cc0238415081e106c2148455022e0c9442889f717e206041d9811d108e0d2c0bc83f6830300cc02384150836045c4288325081e10a41898121069a329c21c884712760fda08bc033008e1054207841b085201b408e82dd108e0d2c00a811707ed04760238120822f214420589f913fe27dc73c8c291a6e14e2078c047058900561d083850029039e40b865d02ca1cda044c0e71785011e02381d8810f1e6c2ac880c808f011c1d9806d01e211540198181010e292c5c681bd0bc62eec220834b022e214458789f913fe27dc10f8991132a38d44508bf11a6e0fac143863d023a045404486ad1ef205841e9831d0a1209ec40681c71139022652581150cc625144728641161e0d2c2f18185011210ec6c9838b0226092c0b384230cc10616525863d161e0d2c7bc816107a60c748638143a08a09ec0898656822b1abc08a8f40823b1f4c7bf84d71765045e0438047177611040de818101e209bc1a58b8d0bc6292c42883eb17aa0a1c4fc89f719622fc469b91670c7a02d41ec84b915e650140878e1322c6431c3c540b5a072180443440878302011c1d9806d0e0203c422a885113f227fc4fb8cb119de26446148bf122ce06f41f58ef51a9e18d4320826312e2045c2f18ca9030a076c4ca80870fc600246a78641030a198c469864b11ee18f44a18229033a050c1b580b504e1045e42889f91962459c1f58ef519de353c31e894308aa0ecc4fb8bf113fe30a44508e35172e0d2c7608e7904da2e3c09e81ad022e094c71287350876022475382f7023a058208bc6410e8a0d2c33188d30c9623dc31e894311aa08a40a58d15193e045c138c8f9218e10ea131c1bd008e060407887d304da178c42889f919623bd41f5916713ee2fc431e86411376098c13884411efe135c588834b0fc62652138cb19022a1b42131c0f113761abc8f487d310a227dc69b89f9008e01b413184411efe135c5b68243061221e2136cb97171e110456a41618e260c7417e40878bc6021c3578161201d098e3e98bc313761abc8f4855116ea0e1443c41bd85ba06040e5419d8c96190447b8185258e1bf4335822906d506064238bbb008e211c0ce8613076603c422a885107d627e44ff89f7196238d44508c2917e2459c77a826316321b4452f82530c7a0d2c1c5894312c606f421d85b701123a9c17b8735023a0602131c85113f232c477a916713ee2fc44ff8c2919de0fac423806d0e0209bc52f8641069639e40a58afd04c6022c5c342638c6e2364131414b8696052a131c5ed04de1c040938263108e10ac52f864b0cc60d2c47b88d3071623e412c82291a29098e31681f50742253c476419d85ba06745dd424d8802199c75e885c833b1ad402382dd076603c422a885113f227fc4fb8a01196233bc6148bf119ce459c0ce8a5f16321b4473e82530696329c7408105037a10ac2db83511bce093439a8b870df61364884823d0c5618d447586370e6e03540988afc833b03c442889f91962459c4fb8bf113fe30a4677804705ba01b4380826f14be0d2c7408e7d01ce067457e8b871232442411e864b0216126a11ed16722122b4c31e4047808e07660068b32808f03c422a823d008e21444fc89f719de001c5f88c6d16822c0459d924902f3094c65382550a963b12023c23d00da03c40ec817910a20fac4fc89ff13ee49246588cef000e30a45f88d371cf20a1c8b38c6d167614e432085e3166e01841c28046847b21444fc8007108e2d2a0ecc2dd0a5905e60db8b4081e300cc5da8b2d02f2214458989f717e203c457b81d90b8a2e42116c80b12220e220ecc033108e2f220cec689158e0b4a078c17901e200cc5c88bb5165a21444fb8d3713f22c4c529819d18ba178c1a58ca7132a070453b419d85ba) (ReplayFast.packedGroup 6 0x20a47f8400380062d8400ac845001b00cc001801505ba003402282c9075e0eb41a382f503720d2c013802b054e1c0470186790db6283c5088a15156e227c37d86fd125a38d445280d70e6e1d3447880490dfa018411486b9009a00c2030d275015e01363ea869280931e643cd866a804f00540068045069606e401982f500060eb41d782c905ba033c15785e30092068c0308a0f14222484496896b1386239c71a9223016230847ec86fb0dfa084c04582b909c61d7402680270e0a252c47a87e31d8a08a439480ae809b0ae410981a303720bd416487910f321e6c39080b501a6128447b84e10b7a22bc026851481173f641a58c21075e0b24265871f0e421da43c883c300621f8c3ea870480c3011400a800d0592000c1d6803305ea06e41a582dd019e0abc2f1804903460d1c1d7916717ca35e477a87910f32190431a88f500c20ae4271808b0df61bf43a28113016a37f448e8bf11a6e1e843568622816b084c11487f10e39022e4738cab129a001a030c045002a0b741648003075a00340198d7905ea06e41a582af0bc6012461f81a280931bd49964045802a003416e808b00920114214840f082e214c2ee834b13f227dc5f88d371842033c1fb8c5d12ca018438240458092000c00a800d05ba038c022404980da005400682dd006602d4214840f082a214c1a580cf07ee017c2f180f10092045c20588e30649033e4238014816b005400680e30696033c04583ef00da0b74019885307d632d481c8c39050e27e433a8213019a32c45f28f830c8e1e445c68e1d0e3a1fc405a40e3819e0054006808b07de01b438082dd10a60fac65a89f913fe280c33f8cb119de38d461488a522ce2f946a7863d000e23ac1a58e7906ce038c193865708ce06cc86181e081c7180436440cf802a0034019834b14a6022c1f7806d0e020b744298cb5050e27e433e8cb117ca0b5c4f7408b8006005400682dd006610845ab8b5b146a21441a583eb13f20a1c65891670c82033c0458b4e819f00544238015001a000c210803316b62d5c42889f91962459c4fb8bf113fe30a4677834b050e0b7473c83eb146a01b43808b510bc603c408b8b4d1606052c2258ae6811319f433f86351116530a01ac6f521fa3c5200ac0110066000c036870102422ccc5dd8bc914be2d8442983ef069627e44ff89f714062aec65a9039050e32c471a8c2917e222948b38be518421e6400386410c7a3b0447a87130452094c01a8f6e800f1c24512818f0c79000e0a188450006354c0018143000e110416e81b9022a211c15785e305120b2401980d901120a9c33c80cf03ea005408491490686038c24081c708064b6c7b489a082131fdc26b40e38c9207d416e91490686172c376927100fe160c28340cf854e0d2c15781f71b0a043c4be8bf11a6e062c466401580060a241a5844103ea0e8425c801508060ae47b4828e8113001c0a1844100060364144834b0372045442382af00664a8c04480ce81b310044c440cf85ba178c0dc8161158e264c2438933027a1342044c14300060b24144834b05ba211c15785e300660bd41d78455070a022415c92a309a205840fb898b1326043c6588e79132a23744998ec522ce3bd437e8729019e19f407140cf869618f432088eb0e8a035409840078006354c0018279037204540848007054d011e76080ce800f000c144834d05920f940a18847055e0b7433c898503ee001c495803305ea0ebc36d9181146e011c37d86fd141e282406b874d126a059c1e18253183210dc21c89bb01b1059e37e8003075e1bec39b88f10e9a0b24144800713c200cc17a826f002a18242dc82b90596009c44695148213000c0a182c90512001c4c5892b07ca0d3416e81b9022a211c15785e3075e00cc0b092a3027a07dc087810918363164762843904b21e146cc413d8f6606e40fa813d078630642158c070e3a1c8426581c6827b0ce45ef95a9027a407a0b0c2dd0bc62b1c15c84e31b3207dc0fa863f09a201e43224115800606e401581a30066000c17a81430512045413c86f505ba211c15785e306960b243c990db09421df41e1844102c2239c507924710d219d41ec906f0c1d058631f84b907b20a2a08ac2c90f261bd416e83af069a001c1f2898b1382211c15785e31f6e239c86d883d044a283c2508625124e21b41b4867507c6033431e86110c7618fc15c81151376389a0a1c00300210456157916f03ed038e3cc85bf1bbd037634587b10aaa244c4c140d9925a270c76280cf825e1cd2062c6b5014201e435487b30aba156c60a824c81431ad442c88c3123d02263d980c4808f0d3406c4003800621140234003824200cc0238455000602240508b3317922bf452f8b1910a627e45008cb119ce033c5c3823d1d0a23ac06e848916e9033e0198bc9166605e45cb80a115fa214c4fc8cb122ce280467389f71a6e27fc6a288a101122c640db8b4b14be011c001845526822dd40c2819909be3bd48b7863d11d61c4c0f1831d1aba3cb406783630cae465c70e40a19666050c0bc80331792297c5cb85e310a206dc4fc83eb191632c44c891671dea01a4331897311ca038c5c3867922fe4604050916906c212342a386ad09e1038e52f80331792022458c885113f232c48b3814307d63bd433188e50c82234431e863513ee34dc5f889ff114238d44c881b702f2)) (q (ReplayFast.packedGroup 6 0x26b4a7d404d8032000a01ec015010a00f45d94023a2de008a01ec003002a013400d803d010a211c42a89f717e22d0c57a810996222e3c1a9937a809b000c093801b007a005404280190212013409c4109802a021440182dd10aa27e46458b7f18b6032200dc851002a021400d859d27dd03d659d8b370bc6449200dc855002a021400d8e6d05ba27dc07380fb272a2332073c8470029035e59f927b16f5006e00a80851766000c0068455002a0214736859d05ba006c4288e0113f227dc33a867d0cfe33b46588bf11a3621a404183e70c8223d406b850b04d248ec62584a10c0e18b406fd2791b61035e67683b5132a39e42f58ba90fca2c4200dc003001a0cfc1ca801508aa0214736859d05ba214470089f913ee19f433f8ced19622fc468d886907b211f4215801b0b1e020c1f3864111ea035c4238db106a62f7493c8c4b1715035e28580028107003459f836f07f10056090808329b2000c041801517762d2c8828353194e2c646938bc28107048400a8bbb14be2d2c06b8083179221444fc83eb1962264482c80df170e19e42ee88bf20b625c432083531cf22f5405586fd02ca039c75792fa81bf2f0c5dd8bc910a2297c0388b1906a6009c5cb80b18bc6045a013c0030c5a1cf463980d3004e071a041c00301ae2d2c52f8bbb002a00f458c8083170e19e40588b9710aa2f6c36987d317860a8c5ba40b19632094c5c385dd01622dd402c885513f227dc6458bf1178617dc91387a709421c84082821301be319457e40b181622f0a041c003002a00f458c8a5f1776022c5cb85f10105035e5a58a5f1776005406b8bc910a227e44ff89f7196230a45f88d3720b20d4c07a8b8720b6442445f863d02122e5c4b289bb1219042606b8b4b17762f2442889f91962005407a8b8720b6297c82c91090c8218f445f835313ee2fc44ff8c2919161c040848b7502222c64270872a82231ad4088868b11862f0a088c00325f2482a084c00312ba297c284801915fa042c3b68bd50df612dc2fd874481eb000c1be868929e20b4c0e540e398f205c206bc0031696297c5dd8015007a2c6406b8b9710aa1b4c29740d79632094c1a9880314be11542808b7500b221544ff89f7114235146148bf11832489c21b8439020a037c57e80d718c9037e00181f5072e18dc0aa40d79f32041c02582cf065a265c2d085970a31034e26680790f620234001875b0e42033e11f81c6817b037c51d406d80061334262871700d902d6001868903e6104c07c81ab0c1e476c17f40b18ec2082c09540af80f23da42aa929a815334840eb84ce804f000c2659043004e114a045c0030c5a1cf460f8079082209043e4833d22f20bbc9eb93f505562a8499586051aaa3bbc37640719582000a036c09327e9013600183970c62054a013caa10cea386a00ac121002a009c5dd8a5f172e2d2c5d88b610dea214471e89f913fe27dc6768cb1185234dc64c8f151bfe0dbc0268df9170e129c3418c5f015218d44ea80a51135013600a885116962d8471e8027009901861ad8736809b000c4fb8bf10cea0126a7889b8802b0054090403386a6043c42a89f913fe27dc4ca8c2917e234dc2f38c1b244e431c21c82590f0a1cbc0fd8f30802b2ec400680271776297c5cb8b4b0dea0d4c42892c713f227dc5418b8719da32c449b899517e22c641b785e70bc617940b18259116e1d14478890f24f2312c3c8859d0f3a005431a83d910d606247fa4029800618ec1af4027976204840149105004e2eec5c38b4b16c21bd41ef83530db621444fc89f7140625fc6768cb1126e28cc5f888a506de0ef41df81af1e7d00a65d8802717762e1c52f8b4b0dea00a41a988510b3a1e4c3ce89f913fe2f2451989951a8a177435a8049009a2dd40608afd00ae47dc0198061163100ce001859d072a0cfc191829d29be00ca031c00d2302321c8bf4061842e01c44418a2a809b000c35a81f5072e18dc14e86ec8093000c35a859d0c66175c10583050de200cc23c829c808b177433c917f094e034425440298dea21444fc8ced2aba380433c802880671e4417d859c805321444fc8ced0dea32c41b789f71c0221a491d83e9151a12ac31a85ef06b1009e09080270c5a21444fc89ff13ee33b44508c2917e2346c5dd8ecf16962ec458c8e0b006211541a986f504a63ff460c8223071e379c4ca84390b42124405e832d0e0a018c3a24027824218b45a5802710a227e44fb8ced196224dc5f88d1b17762ec41a986f51cf20dbc0188bc9005232f45b0825907be022448340319c1e1e4c33a814e8053000c428850b067e27e465880290c0e19d49518e01151210443c8839d194500a6001885113f233b419f83950dea128491d870f0f22167410990ff0536413c12493d722ba31c2013c62d0d12181c25086b510a227e46768bbb17ea48ec3c9831917920c84827401580060e541bc8ac30aaa39c2006c35d0007000c00688450021000e00181111665000e001800d108a0482001c00d108a000c019885113f232c45f2879119de0fbc65a8675002a003407a8b8703ce2f0c1a5840d112e510435d81eb1306204469986ee802b0054018802700da00349a085ed00060fbc3808a5f172e213c1a58cb5050e40e44fb8abb23f23b945f887990ece387426f8201005100c60068033005721145e4402780060fbc316834b196a) (ReplayFast.packedGroup 6 0x6c000804500ce005416e8127135a039c6fc885313f2322c65880bd0162139401980830cf23b54ad28b0306a6045a058cc8b017a271c5c04083822a2df2019c01b000200cc42889ff114227e46588067168228c459a8b3916022b748848c1704a620fc037c63d1b9100ce5da8b45083a2fcc589400180060114033801b002a0b7422a806f000221544fc89f71402322c6588d3719ce289c01980b1108e37e405b867922fe46042fb8867019a0f64250879126d6071c38d403385ba2e042ee88471c190006001806f008a1c04033801b002a0b74284803301be211c6fc885313f2322c6588991017a020c82c80f50cf235ec884918120b6219c2fb80cd07b201a4320879100020dfc4af8e710256150405583b925f503d642989f717e22df45bb83a706a6458c2ec8bd48107115404140df80660054033806f05ba2d0c42883eb13f2322c658905916fe19e42ee8c0120b6190457a8bb306a608cc0ed4033802a006c033806f05ba2ed45a28a5317022bdc2ee88471722043c42a803313ee035e5f88d37031501be001801508aa0114033801b05ba0e5c0fa804d00de21444fc8c8b196202c442380bd1bf202dc33c8d7b230203341ec936b1bc502de5be8b6301e22dda058c01b10a227e46588c8b00ce005416e8083967200f433c879b1c0101be0018015003601340fa8397008a019c16e8bb517022dbc42a89f913ee322c69b884722fe2e4406695171c9a04140b4404580ce006c00a82dd008a21444fc8cb127fa19e426a8b3916f63c545c04045808a115400d8067002a0b74037808310a227e44ff89f719da30a469b8d1b108e37e405886791c1e38a42758b69094614e45d340b186a606fa037cbab176a2d145c08b6f0cf217747f6404588aa019c00a82dd009a01bc1f5808310a227e44ff89f719da322c6588bf11a6e346c82c88471bf202c45d38af3008a2df2058ccb120b233b405886791c1e2bc406b8b8b0432057a058c0df16f501be00d8067002a0b745d58bb5168a2e0437a85dd00dd019e00d801505ba019c05b885113fe27dc5008c2917e234dc67380b10212211c51e8a2701ea051c4268b5101e30d4c078414795d22ab45a640f5966a2b9459b88bd167502c6001801b00ce02dc42889f71a6e2fc4058801505ba2abc0e380592996523407a815509ca178c0a38e1f28fa04142dd8c7282ab000c0588aaf0036019c42889f919624d1401392a081eb006c03380b710a227dc5f8948d299602c45a08a3116862c0401386d309c902de0588067099621444fc8cb1158e000c33a92a3159a5032058c01b00ce005416e885113f227fc4fb8ced196230a45f88d1b27fa19d433e867f016219cc06181090f2603d482c80b71e2a0d4c31e864116ae042c37a85e917a903d600a801b05ba2d0437a84bb01ea052e25090d0818753c400140b1802a0b7400d806710a227e465893fd0cfe19f433a8ced1a3627dc5f889ff185238d4284802903f219cc06181090162416478a864116ae17a41334109968a211c1cf40c380064ff433a87a2816f2b9c78a8af08163003468d8b41167e2cd492086f5137e33541b78f810c41019e058801b002a0b74084814f10a227e44fb8a0119622fc469b8ce701860fac05b9059108e289c0338af3171a09f41a9916f021e1ab48638f790e0619fc40b40678006053c4288a0119ce211c51389f91962416416e83eb13ee2fc44ff8c2906a639e40a5806700e2071c639818308261a7c07c86350c7a3ee48ed810b0eea02cc39b414b95d203c457640b7802a21444fb8bf11a6e053c16e8b4115ca211c07a8b3b285620dc05b40c3829e030c0388bbc8213000c00a80b101aa0e1400c885116862bd44238bb313ee2fc408440d58006132c5668c3c81872ed45a28af716260d4c9bd814a8163003400a801b08aa17b416e885113f227fc4fb8a0119da32c471a8bf119ce346c05880c307d6020c82c814f02aa2e9c5798b6b0f26383c1a988690cfe18f432088eb12da234406a8ef3026e012c4ab888f04e9055600a80b1029e006c061885113f232c422a808320b20b741f58ced1a3627dc69b8bf113fe055442380df171647cc5b440df801a30a471a87931c1e33544df867f0c7a190447a888d01bd055657881550dea0d4c3168e1d15d9053e001863f01ee0e5c0fa8157074a0162061c2dd17562ed45a2835302ba052a058c00310a227e46768d1b1962005422a85ed05ba142400c814f07d6020c82c80b1174e2bcc3c98e0f06a621a433a867f07b200a431a864103f225742f48e9917aa084c37b888906fe222c08380cd018502c600a8851029e27e422a808305ba33b468d8847000618ec4fc8ced01fa00c45618b8b161a0d4c058415580622bc2041c01b002a0b741f5885113f233b468d8cb116822cfc92086f51c1e21a433f8082829f000c00c801b13f233b468d801517562ed45a28af70dea00cc0a5c8471721050e4288cb327b504f6664800282632d1471e8b5a8257322c5be83530bba17dc24684b681534a6c38d857b015104a600180f70c8640d2088ca5301922e0201eca31168a2ce4884806280370054042805f007a0054042801b01ce21544fb8bf10d7a2d0a011c4e318ba008a00dc01b002a021408880e70272000c11f8763188e43ac094903a822b2c1ca3d8bf282274d2c0014111800600f400d8015010a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f46588a03114a27dc35586bb290e2d2c5b08bb1170e35446fc80b312fe37fc8fa879d024e129c10240e7800617443c385550f12039c03d84250566031c1bf40e78ba205bca4380ca8093000c014885113ee2fc400082dd10921a24024402985ba005c00080ef01ce03b40788791138a00a40c1801710aa27e464580bd1402339c4fb8d3717e232c4676886916962ec45c38b7516322bf45cb83e72b76360c0258dcf27f20192078c00301de005c00080e701da21544fc8c8b0fba0b743c387890aaa24fc97c837f019a030408d40ed8006005c00083950eae0cfc46492f901da1eb4605805726c24d447de8c410aba08da076c7dd1ca5039e00187dd008a037c3d589c50f5a4be407c86951222183c95281f313e2008415f830d28b5037e001801b0f12174449f93f501f2298c049404580061f7404a8e5280534aa40014017800221145e18001002e4d04014804501de03ec42989f919620a0c43387910d9e128406f40458006000400b874f045e00a4882885313f227dc6588bf101ce1e4402240e78006000400b874f0d9e1c7426484bf047201ec07680cb23be3f1c5a54017802e01764228000802f00a400b867310a227e46768bc90f2629d45a5885f16c100a60008845000600a402e8791002e00644298ee513f227dc5008cb117e2339c4338a27032a03bc5a583e7172e2f246fc8b8715fa31e4340810f06a618f44b290c70e2500a6001805d0f22005c00093410a060ca44288e0113ee19d400c884917e200a404682b3046a08441248b4b15fa0d4c6ca405d97860134000805d01ce03bc07d80f10d9e12842578b8681e3005c06d40ef90920002073c05d009a005c00093411092036e42889f71a6e2fc44fc8cb114be2d2c5cb8bb117922bf42f18e0f07d6043c1a988a70c3e19fc863838d20b21dc205fc00301fa2b0a02ec0030002013402e874f0d9e1c7411784c9097e08e403d8849019603b48ef8f210d1e19b202ec04d0002017400b88531402339c51389f717e227fc71a89f91962322c284884916962e5c5d88bc91bf22e1c57e87930146416463c8d0702e20d4c31e811d04b9017600180012682069400d863b0a6a1a241af82b3046a0f143c4401b80f21a4407740178002211400d800101b602fc3c880170b4e000c2eb801b002e000405f864901ce1e4402e87c90bc207c4079868f1dca0f640d591db0195039e3c885a7138a07c434786f2817f006c00080bf01b7214c4fb8bf1109226e205fc001003610143aa80bf00ba035ea058002817f000c32480011092006c05f8405002e175c3aa805d234238447c885e100f6128411c80d701f6036c33a80df90a627e46458cb10bee513206dc00303e203a437580db068220bc3f3925f02d605441b881aa81b7027404c865081af216406589b0817f006c05f87910162500a067c0030bae19244d6839b00a60a9429f8589078102fe001801b00022a2c058805c816f000c2eb87550c920e6c029852326a2173427980b701d22b12058c0250001005e001801b00024d0405880bf002e110c067805507620c6c26395dd0781033e00180cf05d60bb487a40cf80064a8c4d4807a802f000400d80b1017e4d042ce85d70eaa025c02a831b002e131c0678743105d033e00180cf0006175c3aa863b1b3e4d0429a40978bae1d5406b882f0fce036c5598003005208d404b90f481b7000c0f5863b254626a4375807b03a22a5c04bc3d9012e21a206bc00301ee4eac98840cf85ca0b8c1f640bf800618ec39e89c5080902c600080b1178502de3f39307071102c600185d70eaa18ec6cf80b10052024c95193ab1bda30ea058c0032682098411880fd04220acc29a40ab90b21aec3de405d8b3a500a022d3c11695006e00088450006000400c8849002a175c42989f9191632c400d805d00aa0464022879110ce19d414180030eaa502c8d0807b03e6212400a80830fda1f9c1c483371035011600187552816468403d92f9011e07cc00a81df1c223e44250823906ea05ac0d5867510b203ec2fb8b868037000c0008019002a214c4fc8cb1003621242ce8a891dca19d41ec804500aa02446a4808281231d543f381df1d3e110c19b833d00f60e242c48a70810707b435d846c80e708841fc4045800634c44188ca2803700543ee807301221e441418866802b000c104809521fd0006000801b01ce0fdc00a80450625019e27387850c5e39ca022c41905ba178c207810f06a600ce42a89f913ee035c4ca401b8036000420a840f062610a400a82dd01ce0fdc01980f1081500ce001801500360004207831300660b741a98045082e214422785dd13f226b44ca86f506c9011600183a5089d00ce20a842905ba0134423840b01e20fda000c0030036005416e8067008a00cc42889f9191632c40738df90156006c0008067002a0b740588082815719e42fb886709421e4439080cf0e3500ce00d8001008a019c00a82dd0066020c0738df910a627e46458cb1132202f405b86791af617dc8c09109281a118cad2886701b60344250879105b2198c3208a9f11ca02ac2a092fb077202fa05bc06701ce006c000803310a627e464580bd140622944fb8d3713fe38d4658801505ba020c2848b4f16fa2ce45bb8aeb07be04348fc8dff120e0fac62e80070cfe22b417e40b1a1e62d3a041cb810cf204c2019c0030a12) (ReplayFast.packedGroup 6 0x14ea041c3a5000500a600189110ab61a3c3458029040501765dd8bb116ea1dfc5e4405b80061d5c7fd80b7138a033a022c00304c213ea020c0030a160cdc19e802110b2011444a845c80431adc4d540098e1a2ea2000c001108a002409040178082000a004c001108a00240108017000201745e1404181ee476c075401b80061d4411f86a718e50026a6c8001108a006c42989f9196200243c8886705062f0c00487910036020c01080011ed2212442989f913ee322c6588bf11a6e02f45e4803d00822d2c5c38afd1bf22e5c45f83531b9e31e44b2805193461ac2020c00303e6104c1cb85d2807b000c3a88fd08013006c041845510a227e46458cb100122e1c33c91811c020b6401e8003001a005c0108001151621444fc8cb120b619e4700918105b2322c2ee8c0113ee26445e48799102e25c43208b1916ea2344714917f0082128c028821b042602d43a2400980060024041802100022a2c42889f71a6e2fc44ff8e3513f232c4645801b0e4a21245e480bd16962c645c38df9172e22fc1a98c7912ca016a004cbc30106000442889f91916006c5e487990f3602bc432808907d2212405e8003001a006c00b802100022a2c42889f90e021c9432088d116322dd45c38df906a638a46bd89950082128c37f8213001202d610381e4811321444fc8c8b003611540008849011102be001801700420004545885113ee2fc45008ce713f232c46458059003611544358675109202f45a58b1916ea2e1c5cb905b06a6259433188ef03c602bc7fb8afc815f000c0008849172e2e1c1cb81f5015e053408281cd0f063752057c003019a03cc08d84a113d62b34057807a8037000442280b50f2200840558001002e21545008ce7144e27dc5f889f91962006c70088690cfe19f442480c080b72a9402d40b58002211400b8021000202ac42a89f9196202d4434801b1c0219f433f86751402339c51389f717e202ec7c180c196960f9c26f863d15fa2e5c4468db48177000c0558a59019a212458c8b7515fa376c5cb40b58002211400180210002005c0418a5910aa2f0c00180ab00da133405a92a3238a352a05ac003099a12844ff88a1015602d49fa8bc904262c645ba8afd18ea202479640b58006133497c84c501f2180c049807b04724e0c1bc8479211501b600189eb0e361c8456692a30c1e181c0498aa106ea0ddc2a9806c8157000c1cb863f02a5006e001808305ba005c010800114b2006c3c88e0110a227e46588869016a3da434494f11402339c51385ed16960f9c5468bf915ea2c640c28b748037000401080b505ba006c5e1406d8dce42fa00dc0030eb6006c055807b00da0acc39f85248157000c5668aa10a3e183a044c00d167202ec59d40838002211404480010042005c02e808300c2000400b802100ba020c3a580890f221c6c2508d49109203ec7148b86810721444fb8d3713f232c4010801700020224060805901563804434867507b2212402282a9010620843e481f30dda1aaca5540ab8112000400b80210e961e4438d8d210e961c6c06b88210d7607b40558fff00f5032e006885113f2322c65a8c870bfd0306001874b1fa102260018001004242d497c874b01ae01ec04487911c0219d47dc4089800642d497c874b01ae01ec07c91db10424a8c0f9852080bb1d2c06b87dd042a3e5c8108fbd216e21248f087488043017401040619a923802024c00d0b3a2ea45bf8b6d2b76032a022c003072e0b0c0fa8337067a1fb423f838903a61aec0a6845d01e64b72010cbc300ba008442889f9196201140248b4a804303bc02280850042005c42889f913fe27dc65889371a6e297c5a58b6117622dd45cb8e3d07be37fc2f1879f094e018437b84a509b64114329849680c319fc33e863500c20222022c001108a03bc00b804510a2030401040458002211400180ef008a21444fc8cb100422f24aea886907b24eb406d40df990629d2022c0ef010a008400b804510aa03064fc8c8b01632e1c0608493172d0116001801700020114077808508aa008442889f714022fc469b8ce70a162d2c5ba8b19172e2bf42f183531b96043c8b7804b0d5a33a48638abc80932d845e48f151761008601082dd29b20b74010801710a227dc69b8bf113f232c467680ef00921e4453a886910ce065406f8b4b07ce2f245d88b8701822e5c88480b081bf000c06f82dd0042005c42889f9196201243c8886907b2219c6768a750bda4eb46f083e7151a2f245ba8b19030a2bf206fc003001a0b74010801710a227e465880490f22219c434819519da0004137809517922ec45c380c12212255a065c4b112ad012607782dd0042005c42889f71a6e2fc44fc8cb1191633b402480bd16962f245d88b8701822e5c82c91090f26416c058c70b06a6061a024c00105ba008442889ff1c6a27e46588ced0bda012406f87d317622f247078793213e021c53a88690ade2a32024c0030002006c5614029a4021722010c02905ba005c058885113f2000465880ef00921e44434844d07b227dc5f889b900062714347891103e203cc0d580cb004213f41bf40cb938a05bc1c487dd09fe032c1328317104a1d22024c003000200a405887dd112e1e242e8893f01ce0124336943310b21094159837906fe03a41d84049801a0b74014910500021f742e8889710a227e4645804901de)) (q (ReplayFast.packedGroup 6 0x26fc31e81710d26323a0e7c16b01b6010449186790bba049c08887930f321e6c5238853196a27e44c880e081b7000400c804102da380416e80190d6a000431b867500a6202c37686e903e215e42d2812b00f60e2415683cf26e62f0c05380db208105b616e879108ae028415a80ef075505ae0208019000203dc041903f0a5219d434d816d02aa24fc700845702d605740e782930f1106463c8840d08ad03860938d7b032201a4320897311a2086c070420b96062c1c58787fd16110826273803a801b00344ab400393d6000a103cd2f0005081631c80028403393400141fb8ad2000a0fcc8b3000507ce3bd8002825b04b400141eda1ea000a0f5cd27000507a6787800283cf1fac00141e591fe000a0f1cc1d0005077e4d6800283b70d7c0014135826a000a0ecc6c3000507260e4800283af2f4400141d5884e000a0e9cc690005056e0ad800283a313b400141cd955e000a0e0cacd000506fe8aa8002837b13bc00141b7a3b6000a0d9c1d5000506be9fd8002811f023c00141ab8752000a0d2c22f000506766628002833332b4001419398e6000a049c093000503a60748002831f1cf40014137801a04da04ac0950005062e545800283132b0c00141879e12000a0c2d53b0005060e7dc800282f30a440014171801a18820b7d3ab000505b66f6800282d7186c0014169984e000a0b3d41d0005059600683f882c7564c0014161aa86000a0aec3730005055e907800282ab43e4001415387da000a0a8d2f90005053697e8002828f4ab4001413f801a210a098c00d07f904ae8de8002823b46fc001411ba202000a08cd0d900050456799800282273ae4001410d8826000a07cc0f9000503de07b800282132fa4001410586f2000a07ac00d045503ce1bf800281e30dec00140e1801a0382077c407000503b6204800281d70ffc00140e786ee000a06fc2410005036e11a800281af08e400140cf847e000a060c231000502c61ca800280bb0e6c001405b872e000a020c041010a017c02080850002016c42382dd1006049c1a78b7e80b7000c07b94f1262237b41b993ab1f362204665404182420004020805d0032200c093805b14be2c645ba8851016203245c380cb172e1b4c0678bba8163000c02d8041000202ec0588bbb0e96035c62280c081630004020805d00b621445ba8b1914be1b4c5cb8bc30006037408180b10141030606088591c22010c3f489b0819f000c3a5940b01ee42d48de81c88197000c31b80f7229623b426694a48183000c3d387c9081205d407991db21d90176001839b0225016e0208803024e04a402d800100821d8406b805d012f2164021405d80061d848d0940b237a01ec0ba80f323b645d2020c1210082006440181270002025c42889f919da322c65880c114be2ec458c8b6116ea2e1c5e18add019256ec021805d0d1e2eec4e287dd12cd0306001801910a227e4658800101ee53c4001867525462a242038ded13e902ee001868929e1025e40181270176016c0018041003202ec3248803000203dc04b885113f227fc52f8bb116322d845dd8ced1962228461486f51ffa379c70580ff0b42276c060869b21f21f641098c548183000c07b89a90c2243e42509184812f000c07b80c3254637b4202859d012d02ee00180011786040c021868b10b202c68de8089856a0f52021c0030206010a020c121000601044018127074a016e52f80c9170d0106000804100b2017a020c0410006000402c859d074a09bc42789f919da32c453a8a8916fe2ea400686811dca06544ab85ef052a12ac2fa822705aa10c45ea40598006564c08188590087001411685551521010600080410b3a010a029c6b50a9d010e02d8e6d0ede014c32485d70a7e1284a27404180061dbc1cd8053054a3fec03d805b0142040c044813e8033000c000816d0242000c1cb800107fe0dec06683490032213c4fc8c8b05090066001839700020ffc00c837b14fa03a49fd81f50d16202c2ab8c150caa0e2200cc0010082010c026801902410136001839707fe0b74656844122aa24fc092838108f603cc0f486ca8033000c0208001069211540938019009a044402c8b86809b2ec400180410086000400c8349170e213c4fc8ced00e601345ba407381be294a026c00d191633b4add84b11962115400083b3009a1a0c058859d27b601cc14a40b1801a322c67695bb0962115400083b301621e4c7728fa900e701cc4ab40b1800600346458ced2b76115400083b3162601745da86390f223b940398fa880bb12c467682530dea31dc63f8a3309ba1ffa021c00300020ffc02e8121000600041ff804300bb110425c4049991632c40314043800601040218001069221e422a81270092044402cc6790bba00041d9884f1c1e38a44fc8a4716d212b46458cb100c61e6c8f14049800601040218001069221e4137884f13f233b46458cb100b22a249ed8683009101660018043008200041a4884f13fe30a46a289f919da21e402c80b100ba2e5a058c003072e0ffca3080a080b3000c1ff82b70c71013665a8e0105b200041d9879d0962032a020c003000205b40908003000202ec0b68349072e0ffc026805910aa27e464581f50586540423f843f062202c402040bb800600041cb83ff079102de00183ff032502d63708002815f000c7728ae11b71022634586b70a9a) (ReplayFast.packedGroup 6 0x22940658325022211c472c859700e60fdc09082dd00ce045c08f841717ce090c07b82210475047e020800b082a006421080cb064a214450188a506ca27e44ff8e35022211c472c8597064e33b403381171ece0f640c688a10bda07b410989b5050215b41e34117886610d44b4406780160064020885113f233b44fb8a03114a032c1928111082a10844ff8e351cb211c42cb807307ee2fc461483650852094c6258117150e33e410b843506ae019a08bca17247615b407b41118016032c19280190082214450188a513ee2fc44ff8c2913f20d9420a842108521e543cb80f7024210cc21a8845081e1bd412982c51bce33e41fb87d509ce107c54340f78032002c2108041082a0c9c214800107663d9c0c681308197002c015807301960386422840e8197005c00583f70bc6010442889f71a6e27fc6148365082a10a437a8fb5119a0d541ab8083082e090c05cc7850da901ce423802b8016048200bc00b05ba0482005c00b01960064093801700e603ec088802b1c8a166c5a788531c020fac4fc89ff13ee280c33f8cb11c6a34dc452886907b20fc4331863d11de02e45bd81e901c22c1a05cc00b0032005c039802b1c8a2d3c700867f0b3604441f5885313f232c443483f10cc623bc32088fb11ea18f431a8a03114a27dc69b89ff1c6a032c07d8127017203866e283271cb2165c349846503c206c4357861c8173214c4fc8cb110d20fc44fb8bf113fe38d46768a0d17aa44fc4448c2d236d01ce00b8e010cea030a015c0170016032c7228b76802f005c065801900021e440158073017221444fc8cb1132203742cd88450016032c00b80730bc61e6c3cc8b87050603848c040dd81ee02ec03c80df02a902ee0e492a303cd02e60208017108a575a039c845172d00ae00b80410055002e03980bb05ba032c00c812710a627e44ff89f71406322c6588e351a6e229405e811701723804434819501ba44245b0800b172e37e41f88dc5064e198c31e8fcb11de1a4c23281e12ac206d47d240dd832a2d3c583881f07e21d9a05cc1170172032c05d801900e6214c4fc8c8b017a280c4528cb100020b7400b81270f221e643cd8b8716c2002c5e18add064e03742068663025606b40bd88ef07a2078472140b9819602ec00c807310a627e464580bd140622944fb8d3717e227fc71a8cb119da0b7400b8725022e047c09c8e0110d244245fa8b6100162e5c6fc868307e23b8c72c86351f9602e42d64139822e01cc05d8019169e28ec5838b7b10a638044fc89ff196238d44349003103e2a32039c01700ba075413780bb05ba032c00c8073022e04e45fa8b61172e297c6fc884f1c0227e44ff89f70d021a0c77291f918f233b471a8bf1001a190442084ab0076259209cc0bb05ba2e1a08bc2dd03e101ce00b805d03aa047a00bc0cb003201cc09c8017022e04440a08b4f14762ddc5838b7d10a627e44ff8cb11c6a09541fd87d51f01050608b80731c89045e08b801780e6000407b863f0282380433a80170c22133409541418c7e03dc09c807300320104700867510a218444fc89ff094232c4450886907b207b410989b517562e9c9e9911d161904e6039826f010604e41088083022f032c08b413980e6086206dc1ff02e101ce06580db00e6214c4fc8c8b132202f409c80fb022205bc3cc879b196a03840a0406f95ba01ba0a0c0190082036c039813902de32d4065885313f2322c05e8111041627fc450812716ee2df41fd81ce8273032c03981178032214c4fc8c8b017a0b740f88b6118ce2e1c3fe8b9682230104093811080e7036c03980cb008204a40e38139034a134206dc0730f22032c000805d039a033c0ef81af02ae1c8406684a10986348442780e913f2470464593b680e7047c06d80cb00320104093885113f227fc4fb8a0319da22846148bf1114a01cc09d87930f364f4c5aa8b8b174e2c342f183fb182e094c08b804f04f60d5445588f301e904ee676807319622eac5ad8b13176a2e44247879f0f3a03fc54386f504a6276c39985a109ce1f6401d82f906020634320411f80820b74aeb40db8196006402080831246036c16e8679023e04ec3c98b5517161ff45d3413b8196049c1a740db8082575a065c00101b605ac06580191c02214433a89f9196221a41ec813b0cf2185209dc6370d6a04ec029866d0dda15fc0ba81af00f6050406f80f284333b9c0f4416b908e049c00080190082036c3c8813b019604443cc816b10a227e44c88c8b02de32d416c8b870bba300407041f180822f220e7c2d9169e28ec5c08b0716fa0fcc3cc806f80de305a0b7c0190082049c33c867d0cfe13544328a3b17022c1c429879b064e280c33188a511de097a0b5c0010032036c3c8813b0196017406781e903be06bc0ab83d90e42130c69080e9238244c45bf413b8c6e0b7435a816b0d16216409581af01be2ac40aa845102760ac43158721093203a20b5c6b50c6e014c336880b0dda1ba40ba85790b4a04ac0d7807b0712050406f82ad02de0bba06dc84901b605ac00c8041039e086470088510cf213540f889f913fe28ec5c08b7b143e2df41938ced196238d44508c291cb21c2ca8e89bf04fe14448334219839e036c0b5826f042338040f8c041003219e433e867f09aa28ec5c08b7b0d42287c5be89f913fe27dc6dc8ced196238d46148bf106de))) (q (q (ReplayFast.packedGroup 6 0x6540b24023808600a4021800b00462bf400b805316c221444fc89ff13ee280c6768e351a6e229468d8031172e45bc58c8bb11776575c5e483271ffa37141f589bb21d218f2029c0430016008c57e8001002e0ecc22a885113f227dc6768bf11a6e346c0188b97179245bc58c8bbb04aa094c2db91288063008c42889f919da18b45d88bbb00622f22021c00b00462bf400b8043172e213c4fc89ff19da322c6588e351a8a346c0298b870bb6557c0308b6116322ec45dd95d717923ff450d80e31cb101860118043172e005c42789f9191632c40298b872abe176c6768d1b00020ecc22a8b1917622eecaeb8ffd0146059443440538046213c4fc8ced1a3632c42f68bb11776575c37a8869059a3802021c0230002010c05086b502da03bc15a8e010cea0eac170805300d6029a021c84f13f232c4000805905c219d443387910142036415a908d1829008e0118029000200ae081804310b203bc0444029805a2e1a011c8030002002c00b8055005621444ff89f7114235146148d37005201845dd83b100ce19d4011806900e71eac0bc402380162c6457e8b9700462dd2034c63b0bae076c8f387e1221a212a030c17d020604ac03083d4805300ac00080170c5a063c4e2826b00ce19d47c186070052410415e913701ce1142033c0170002380465a879107b246cc2288061927e054a015c1cb002e00040158e010f220182015c6750c5a00aa030c07d04ee067a015c0010c0e182c07c89c500523c9c15e81ab0fc100a60f281db00f60ad40bf40178056005c16e80290b3a0182014c01705ba00a4016c5dd0cf200041d9884f009232d471489f907e60fc40168c8b196226448bf88670aea01a4331897311ca45a42458180805300ac00b808505ba09bc0058a3b15d62e044918b7b143e2df442983eb1c1e36e44fc89ff13ee19fc6768cb118522fc41b7863d02e207fc0854017802e39b42ce802b04de214470089f919da322c658886917522e1c0ca85ef01460dbc6dc80db17a9005e014802b04de002c033884f13f227dc6768c8b19622fc469b8d1b002e2bf45cb8b870bb6557c0398681021e11a42cf8b612bae3b941f886410c6a23d43d0803b141a139c5d34073909e27e4658807280cf00ac00b8b8710a227e465880670cf201ceaeb886680cf00a400b885113f232c4000806710ce19d417082bb0d6a04b4053406782da000200bc02b1006005c42889f919da322c6588d1b170e19e42ee918110ce0b644e3804922fe411c56e80d10aea27bc2548355226900a6015800108aa21e40148e6d0b3a00041d9884f1dca27e46768cb11a362a24341868100cd00a60008059001600ac43c8455009208b401088590052305406c4049909e27e465886790092219a033c16506de2ea202cc43d057606fa024c5dd0cf200041d9884f196a38a44fc82d9005a15d4024402b80e60b7402c802b04de019c73688511c0227e44fb8ced19622ea433f867d0e1a0dbc0b881ff03862332033c07305ba019c02c802b04de002c042885113fe27dc7008e351a6e19f433f807715e22eac5d38b55171645bc8fc8a8118ba560a03bc00b10a227e46768d1b05ba380433f867d13ee34dc5f889ff185232c403b86f510b62bcc5da8b5722de47e4032407785ba380433f867d17e2002c386836f02e218f40ff88cd0bc62bb45c8810b171901ce02c81ca80cf01cc058802b1cda019a039c001031203ac058815b008207e4260811500b2154c24f81cb05ba066400f809b01fa141202cc847005601cc5d880010056380433a885113f232c44348077032a33b413780a50cfa0162052ccb110d20f6433a800105c2558c15d8e230f1e04b433480a680ef056c0c480410126079430185530c52127a039ce6d175218b470088510cea27e42ca860680cf02bc5d4405982960032015c59d001600ac3cc879b0f262bc45238ba700b22e2c42789ff13ee280c6148bf11a6e2294aea82dd0bc645bc62e806716aa057c08785d909ce00cc1aa8357116a1e1418f90e880cf2e2c16e85e30002002c07580b102b606240cc8441008206fc0fc815f028a29ba02cc02b1006211caeb402b8b3a002c01582dd010a2bdc5298bb517561e7c37a88471722213c2f189f913fe27dc4ca8cb118522fc469b8c5d22de01645ad80ff13b60294087835506ae039436a405985ba2e442f1800b000202c40c38115011a3832020c187026900aeaeb81cb0b3a00ac5dd80010b3a21444ff8c2902c61e445d886f500b2010403b859d0f2219d4316808d03ca181c82791c080b301ec07c8528808332d41ec852900020eac15e80930982154c0d08dbf093d00ae000816301d602c40ad8189026a07e426084f9182a078a00cd5d7002f0164000400b801604840708073022227dc69b89ff114238d400583f7002e00ac0338019008210542108429024e2a04065832508e21b4c60b87d501d2102a065c00b00ce0174065811900bd00ae005802b022203dc07041118016117a07bc00b00e60fdc3c880cb064a005c0338019008210542108429024e27fc4fb86d304aa228469b840b0fae1f5460b80e98252013c20b88a904861c0a065c0670016000402e80cf03be07340d7872102ae105c2508d210986161c06680e9193a17e42ee88990979019e005801900821054210836510a227e44ff89f71406322c71a88a11a6e) (ReplayFast.packedGroup 6 0x442408786350b3e0142014c0010016006c1d88023005203b407c81f280533da40c9807b0e7201d200dc01b0f22062a013c0eb01b24a8c01381831ed1009e07583cf0212051475e803d00da1e1c26281771d55006600c8000804b00f410a874b0f4e1f741079021040a1e1c3a48ebb17a609ca00acbc3039621444fc8cb1191600140058001005a00c400a8029170d005600a8031000a002c00080270c5a0094067888501de3e542c080f2806300545e48001000a00b41f58bbb14be21444ff88a113f232c464583b308aa044c58c802704a62e1c41f8062805b031405080ef056a388c82b4017960e002c575885113ee2fc44ff8c292a3a331c76087350df61d1408385d8802b005c00a8851000a00b45e140138016077421a801308c20f6406681f2805b27e46588c8b001600040158029a3020f640f781f2802f005c5e140258c5a063c274402380f2037c08e4021819e1d8c1038a930f9203e40aa401783962e1c00287a703d600540058001076209ac0b3862d031e067405a80df09d100565e18015000211544018017016e072a00bc00b10a228046738a2713f232c46458001076619e42ee9181019238048238d070aea04fa00acb87000a022c0e5400d80162bd2004c5dd085d001600288450019001600283650012048416e840f0dea1054005841910a227dc69b89ff185210a442383f70bc645bc5ea8fb506aa0d5c05c400d800a0482004c00500be00140428120800b00144228008800b2f0c0028029001a002c0048005109e27e4658801500420ec400b8ee510ce0f6433a8001005a0004005866d05be153c9008a2f0aaa051c1cc4017801a00840058015076200240008791032228bc0bd8017196a0f6422889091d3a0ad405380f10406069c4b040218002002400cc84f13f232c4010400d8016001442789f91962005400c93db15120654011803113ee2ea42ce826f1402339c69b8bf113fe38d46768b7f0d0217bc00685f515fa2e5c5e48b6114c231e41f888408033001401480010012009442789f919620064772886707b219d4053802d92123aac11682bb2ac619a43c740258182098482040238012001442789f91962000422a887900922f0c000802180b208143c88867002f19d41164005978600540048725001600041d98849000a008400b88511c022c645d88a5f15fa2e5c5e489f913fe27dc33f867d0bc632c471a88a117e234dc7728c7922de008c0b2806508aa0182011c2d50476021a010c005000200244248015001609bc00b802110a227e44ff89f71c0233b46588e3517e234dc33f867d10d22f245b083f117622bf45cb85e318f245bc420402181d602c40ad8189012a010434d81e503f2180c2a981a10e86127a00bc0152bad00160008009002a001400b885113f232c443483d90376000400583b102a624fc71183ab0f1e15540bc401780120004424800b0d12202c1168eab02460aec09683e101261cea002c79103220814517817b000a1a4434a812b13ea01ea002c2df000a33642aa8184802b2f0c00a8029001200043ee83cb012d005600080090fba0f2c00a800b002e0ec4039800b076200043c391e7037a091404985530239005e0128008802b115400a8017004201245bf40218016005400b802100aa00242ce8ee5109e27e46588a89032a19d46768a7513fe228422a80010766202c5bf868102ca0b4416a8091052a2bc45868f2d16d1008600580090b3a3b9442789f919622a240ca8ced14ea00040758455076602c443c80450d0205941639175240203c200bc009002a00043ee83cb0052025a00ac00101d6115400483b3002e167401180150062213c77289f919da32c453a8a89032a008433e8165058e00b406680f301e204d449f80eb0d8e19940df87e7003a10f4237844302e5008633a800101d600b406680f30c1e24fc82781bf0a9e10f4010403190920022016c00b0689008e00080eb012a076200bc00100121f741e580170f22271470080f90cea04d418582990909005e1e581fb23ce305409a80f90519002601182dd002e00c4016859d1cda050c4288e0107b227e433c8ced16fe010c0a982130011010e021802d8062008c16e80170016014c034885113f227fc5008ced196238d46148ce71a3600b470088690cfa19fc33c84d517022bac5bd8b7d160e0fc44df923b1cb2152431e86411f02144438988d103ba04da016c02d124501a6000800b00cf03ac0cc84412402036475e813480a700c4000802305ba005c00585ed109e27e44ff89f719da32c44508bf11a36014c0338e0110d219f433f83d9108e054c109893f079e01a42158af1161a2e9c5c58253225101a60058001076601a41f8864112ba312c74c85090e2901a65818b571ffa0592033c0170016014c42789f919da346c50188a513ee34dc4ff8c29114200c401182dd108e019c5788b0d174e2d545d58b8b27a647e41f5916f18ba43a4ac1864104ae094447a80f5223d019e00b802300a6211c42789f9140622944fb8bf113fe30a401882dd0f2604ea029c0170062000401182dd01d6066422080591d7a036409a834301f2024c78d801e8063008c042859d002e002c736803108aa019a011c0231cda167400b800b00a6019e5d48061876202ba029c02300871154018cba910aa27e46768d1b196239b42ce800107663804772836f1932)) (q (ReplayFast.packedGroup 6 0x1cd412d8038801f00140008003002a06e40d180110f261bd416e801d054e19e436291dd10ce0d5c1aa84ab0966283c5088a09001e270c71a854912a225cc4df84730a8e007e00186790bba040497d401d8002354c00a8001003a06e40d186f500160eb400f82af00420f0c19382530046084c0a9812b01de03b434d808d01860ae422d81f68047000c00a87930e1a33dc13d402180020054001800500220b7400f82af0bc606e40d186f50f26002c1d6826f010607dc08780210572138c3ae9019189e253450786d5070649d407f89b311ee2832010c001003a0044005863b0106063c04682b501de1b341ea83cf229255548358f9a803b00040018015000a004416e81a30f26002c1d681b904f200fc78a83df085a427401a8a0f142228244ef89b7138638d449a8c4b137e0ef40fe8746803718f417e87fb0b22196200bc001099618ec6a981c1031e0232005c0011aa60034000800905ba06e400d83c3003a007c15785e300160ae40e389fd034a07dc02d811b015607d40d9814d0f6202a2005c001001a0abc38083c305ba142400b82a7004207dc00580eb0882016406c821c8017000c0028001002a043c33c85e304a609e400592270dfa1bec495892f1262322c1198e3512aa37043a68a2318ba18644dd8473033615b418e880e8043016c0fa81b3004204340a884c912b615f47b48a9e804300341b68104803f211c004401d800206e400d83c304a6002416e81a30dea211c15785e3003a007c0fb810f00ce002a00fc015001a0004001800905ba06e400d81a30dea211c157801d054e19e42f18793009a016c01f850d1f6e2824109886d07b2041200ec00105ba178c1e18253003a053c243401d80020b742f1863b01fa063c0e8807b03ee043c005844101b1006e004801b0002000c03882a705ba19e406780b1020a08041ec80cd19fa21aa00dc00d002a000c00081b903461bd43c980b100120b7442382af0bc6006c15c81a90292138c153808303ee015c0878d99189e262c1248ced013e0a8200dc015000600043c980b105ba02fc15386790d8a219c01f8a0f01d626040b44017801a0e14265863b00da07047b492a301f2184200ac00d00020bd2009cbd9208d003600083928017000413c803f210e489a004c0010021001e0008d52800b00041d740038592000600488450002001420a840f00161064001885313ee34dc5f889ff185227e400482dd082e1774214802507ee288c62e810f25fe176401984e714660d542b1874d13761cc2002c001048e0022001c01b00be000600482dd0006000400a800b10a227e4658905f07b200140f980cd191645fc5bf400180060054000800905ba0014005808510a227e44fb8a011406322c5f88ce7114a001c0f980cd24020f442158f9b0b1e211c05e917f16fa2bac5a78b811b2e454c00983eb24ea096c5024007802a0024042800b10a2280c4528a0119ce27fc61489f91962001400182dd00020f64095918110d621a42b387b116fa28ec5758b4f170219fc3cd8641000e005c067813d0e422d8c69084c3002614dc8e080b280070004004801b002a002c42889f919620b74002802703e6008c07c80cf000611242238f9b250e4524006801d065e4a8c03d85c70ddd003607c80b50126007c876400380360054010800100120094002800b10a227e4658802700460c2400682dd13fe2d648a98a0119ce289c06781f301f227dc69b8e3519ba0f3c1e893d702b22e3c2f1872722de38342b586ad23f218f438982f100521fbc03d84cd00061e445408bb28053236c05a402787b204ac434869b0f22079a010c001000a0084011812b0f761a6c0f3402380020014004800b0762008c16e81f302a603e406b80270d8e23f4063402785ba0f3c1e882c1018e026400f4025908e002200dc015001200140058001010a00640f980f901a6064c7b4807b01be0ad401182ef052e054a00cc12b01da034a00ac00100120b74002800b01d606642208113037e015400a8125003248040db80f302ba006c1068e91013a0264423807f01f61204443801f00f6215435586df0dba1b642b289f7217e473c69b8c88803700140008113001211040df8015024a03ac02c8684803300140008113001211040df8015024a066407582dd1e3612040cb801d003e024c0ae92a3223601ea00ac001001211040df819901d600140058085002a48040db80f302ba3a441068887013a0cdca8086df00fe1f249d34015801202140008441037e066416e8005002a065c0e287c9003a007c0e9830f0582024c0ae401581d61204a80833d041a03cc07c8f2a801304845e1800b10a228046738005002a289c4fc89911962322c00083b310922bf45cb80190bc600245b0915300362e1c33c91811c8a45fc82383f10f22066c06884a10c6a0eec36788df12e2137c5fe401b90922e5c0058afd00024d0400d8b7507622c64025810f004604cc06681f301761ec409540098032001400a800b15fa00044288a0119ce289c4fb8d3717e227e465883b308aa00945e483eb004e2e1c8c08e45001204fa013c849172e002c57e8001021e178c7818025007a2c649a0802716ea10ac86291291836093c01d89ce8033001400a8849172e002c57e88511402339c5138a03114a27dc69b89f91962000400c802b00522d845e48b871bf23c0c8fc801315ba) (ReplayFast.packedGroup 5 0x2211400440018006000400a81b900160eb400882a700260ae400680070012001416e83c30cf2219c5078a111302241471a8c171cb2144482340058002000c00780cf001a0044153800905ba177433c8867141e2604002805d02ae2b2c0b0400580060054002800100120b74006800b00220a9c33c8867141e004c15c83ad037207dc3ae8e6e801b003400a8003000206e40098011054e003c00583ad0f22005c1e18009038e0c9c12982dd0e3a1c6c33c8213094209ec4818c8b208d005e0018001000a003c6a987910372004c15c8011054e033c39084a11a42002416e86790f0e1f4c42382af09c6411c71b897d0d5a314469b8ea119520202009c0011aa6000400a8003000a142400882a700160eb40dc80130786094c00482dd108e19e4157801710ce283c508892d138638d472c8dc51502165c00c87050fc61b1410487328033000400583ad086a43c200bc001000a000c00a800b0012211c1578011015a0b741d683c3064e06e415387910f361e6400b801b0c6a007400c8a1d12fa24044a4917f1452305a00ec001002a0044153800b075a06e43e987d50fae1e1c2a08703003e37a4452899c80370054000800300160eb41e1832700220a9c56e802f21d1005e0008003002a00141e181b90016002442387990f360abc00880ad05ba0a9c1d6801700322874504890100dd006600a8001000a06e4129800b075a0c9c2198019125a270c6f38735008e176200cc0010006001400a800b075a10cc00882a70cf226644f18a0f10262b7400d40178002005400287910012211c1578011015a06e41e182530fa61f543eb87870a82005c00c892d138621841c8883906aa04bc39940198002000c002801500120b740058011054e0eb40dc8999006e007c4dd401780020014001801503721f5c3ea87990f36002c1e18011054e0eb421a86930e0618f44548add009e283c4828c168027000c000800f00220a9c3b4813d03ae1e44250800905ba19e400940118002354c001800d0002003c0058011088a005c0e38193034a03e407681c8802f0354007401180020034008800f0016033c0e681f7070a0ae40048847055e005c13c801903e6041407c819301a63da403d8297139a02d200bc005002a000400181b900160eb43ae8a0f1bfd00460008003001a003c00587910022111400b80dd0032071c1d881930eea023a008c001000a005400187990f361e44007800b075a06e406781cd027a1c840fb82b90942002416e8847055e178c08784e30eba3664816894d131e202440285bd1a8a30a46f490e90a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467416 : (runProg 6 (evenMask 217) (s2467416,get4 s2467416 0) p2467416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h112 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467416 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,Z2154⟩,⟨⟨(R u7 Z287 7),(R u123 Z3255 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z977 u28 28) u52 52),Z3959,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R Z1637 u128 128),Z2346⟩,⟨⟨Z472,Z3508,Z472,Z472⟩,⟨(R u7 Z1130 7),Z4034,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1795,Z2541⟩,⟨⟨(R Z628 u69 69),Z3710,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4119,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2730⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2895,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3900,Z858,Z858⟩,Z1529,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z315,Z3335,Z315,Z315⟩,⟨Z1001,(R Z3977 u63 63),Z1001,Z1001⟩,Z1693,(R u112 Z2369 112)⟩,⟨⟨(R Z524 u91 91),Z3566,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1174,Z4052,Z1174,Z1174⟩,Z1830,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3749,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,Z4137,Z1418,Z1418⟩,(R u7 Z1977 7),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3920,Z889,Z889⟩,Z1564,Z2263⟩,⟨⟨(R u1 Z386 1),Z3385,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1053 u69 69),Z3995,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R u112 Z2415 112)⟩,⟨⟨Z565,Z3606,Z565,Z565⟩,⟨Z1210,Z4084,Z1210,Z1210⟩,Z1852,Z2630⟩,⟨⟨(R u7 Z706 7),Z3786,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1452 u61 61),(R Z4160 u53 53),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2033 u48 48),Z2794⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3104 u122 122) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,(R Z3938 u63 63),Z928,Z928⟩,(R (R Z1610 u28 28) u64 64),(R Z2302 u61 61)⟩,⟨⟨Z442,Z3443,Z442,Z442⟩,⟨(R u70 Z1093 70),(R Z4014 u63 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,(R u112 Z2472 112)⟩,⟨⟨Z593,Z3642,Z593,Z593⟩,⟨Z1275,(R Z4101 u63 63),Z1275,Z1275⟩,(R Z1901 u69 69),Z2685⟩,⟨⟨(R Z761 u48 48),Z3827,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1486,(R u57 Z2074 57),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3873,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,(R Z2165 u105 105)⟩,⟨⟨(R u7 Z297 7),Z3317,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z984,Z3965,Z984,Z984⟩,(R u1 Z1644 1),(R u112 Z2356 112)⟩,⟨⟨Z478,Z3515,Z478,Z478⟩,⟨(R u71 Z1146 71),Z4038,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2560⟩,⟨⟨(R u6 Z642 6),Z3716,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1339 27),Z4123,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2904,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3904,Z868,Z868⟩,Z1533,(R u123 Z2204 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3351,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3981,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1699,Z2380⟩,⟨⟨Z528,Z3572,Z528,Z528⟩,⟨Z1184,Z4057,Z1184,Z1184⟩,Z1836,Z2607⟩,⟨⟨(R u70 Z679 70),Z3754,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u91 91),(R Z4148 u53 53),(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z1993 71),Z2781⟩⟩,⟨⟨⟨Z141,(R u123 (R u121 Z3039 121) 123),Z141,Z141⟩,⟨Z898,Z3926,Z898,Z898⟩,Z1576,(R u112 Z2267 112)⟩,⟨⟨(R u65 Z405 65),Z3403,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z4001,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,Z2420⟩,⟨⟨Z570,Z3614,Z570,Z570⟩,⟨Z1215,Z4088,Z1215,Z1215⟩,(R (R Z1876 u5 5) u53 53),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z720 71),Z3792,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1457,(R Z4164 u63 63),Z1457,Z1457⟩,Z2040,Z2801⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z948 u91 91),Z3942,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1614,Z2317⟩,⟨⟨Z450,Z3469,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4020,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z602 u5 5),Z3652,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4106,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u6 Z1912 6),Z2689⟩,⟨⟨Z771,Z3833,Z771,Z771⟩,Z1491,(R u57 Z2081 57),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2883 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3877,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1518,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z303 71),Z3321,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z991,(R Z3969 u53 53),Z991,Z991⟩,(R u1 Z1655 1),Z2360⟩,⟨⟨(R u27 Z486 27),Z3522,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1153 71),(R Z4043 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3722,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R (R u27 Z1347 27) u28 28) u59 59),Z4128,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R u27 Z1347 27) u28 28) u59 59)⟩,(R u7 Z1962 7),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2909 u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3911,Z873,Z873⟩,Z1537,Z2253⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3372,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3987,Z1035,Z1035⟩,Z1707,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3578,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1193,Z4061,Z1193,Z1193⟩,Z1842,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3769,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1426 u91 91),(R Z4152 u63 63),(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z2000 71),Z2785⟩⟩,⟨⟨⟨Z164,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z164,Z164⟩,⟨Z905,(R Z3930 u53 53),Z905,Z905⟩,(R Z1585 u91 91),Z2276⟩,⟨⟨Z425,Z3415,Z425,Z425⟩,⟨(R u6 Z1071 6),(R Z4005 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,Z2425⟩,⟨⟨Z576,Z3620,Z576,Z576⟩,⟨(R u57 Z1226 57),Z4092,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2677⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1477 u89 89) u125 125),(R u112 Z2048 112),Z2805⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3204,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3951,Z952,Z952⟩,Z1619,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z457,Z3488,Z457,Z457⟩,⟨Z1110,Z4025,Z1110,Z1110⟩,Z1774,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,⟨Z1306,Z4110,Z1306,Z1306⟩,(R u6 Z1921 6),Z2693⟩,⟨⟨(R u112 Z778 112),Z3840,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1496,Z2124,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2888,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z850,Z3896,Z850,Z850⟩,Z1523,Z2188⟩,⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z997,Z3973,Z997,Z997⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨Z501,Z3547,Z501,Z501⟩,⟨Z1163,(R Z4047 u63 63),Z1163,Z1163⟩,(R (R Z1824 u44 44) u52 52),Z2586⟩,⟨⟨(R u70 Z664 70),Z3737,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1414,Z4133,Z1414,Z1414⟩,(R u7 Z1971 7),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3916,Z880,Z880⟩,(R u27 Z1546 27),Z2258⟩,⟨⟨(R u1 Z376 1),Z3378,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z3991,Z1043,Z1043⟩,Z1718,(R u112 Z2411 112)⟩,⟨⟨Z554,Z3593,Z554,Z554⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,Z1848,(R u123 Z2625 123)⟩,⟨⟨(R u7 Z700 7),Z3780,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1434,Z4156,Z1434,Z1434⟩,Z2005,Z2790⟩⟩,⟨⟨⟨Z190,(R u123 Z3086 123),Z190,Z190⟩,⟨(R u27 Z913 27),Z3934,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1590,(R Z2297 u61 61)⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u6 Z1077 6),Z4010,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1746,(R u112 Z2465 112)⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,⟨(R u57 Z1234 57),(R Z4097 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1890,Z2681⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,Z1481,Z2060,(R (R Z2830 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3208 u125 125) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z972 u28 28),Z3955,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1630,Z2335⟩,⟨⟨Z466,Z3500,Z466,Z466⟩,⟨(R u7 Z1120 7),Z4029,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1783,(R u57 Z2497 57)⟩,⟨⟨Z619,Z3691,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),Z4114,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2697⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,Z1502,(R (R Z2140 u44 44) u58 58),Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2158⟩,⟨⟨(R u7 Z292 7),(R u123 Z3256 123),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3960,Z978,Z978⟩,(R Z1638 u128 128),Z2348⟩,⟨⟨Z473,Z3509,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4035,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1796,Z2547⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,⟨(R u27 Z1333 27),Z4120,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1946 70),Z2736⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2897,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3901,Z860,Z860⟩,Z1530,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3337,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,(R Z3978 u63 63),Z1002,Z1002⟩,Z1695,(R u112 Z2371 112)⟩,⟨⟨(R Z525 u91 91),Z3568,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1176,Z4053,Z1176,Z1176⟩,Z1831,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3750,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1419,Z4138,Z1419,Z1419⟩,(R u7 Z1978 7),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3028 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3921,Z892,Z892⟩,Z1569,Z2264⟩,⟨⟨Z391,Z3386,Z391,Z391⟩,⟨(R Z1054 u69 69),Z3996,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,(R u112 Z2416 112)⟩,⟨⟨Z566,Z3608,Z566,Z566⟩,⟨Z1212,(R Z4085 u53 53),Z1212,Z1212⟩,Z1854,(R u123 Z2637 123)⟩,⟨⟨Z709,Z3787,Z709,Z709⟩,⟨(R Z1453 u61 61),(R (R Z4161 u53 53) u63 63),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2035 u48 48),Z2796⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3158,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z3939,Z931,Z931⟩,(R Z1611 u64 64),Z2304⟩,⟨⟨Z443,Z3445,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4016,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1754,(R u112 Z2474 112)⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,⟨Z1277,Z4102,Z1277,Z1277⟩,(R Z1902 u69 69),Z2686⟩,⟨⟨(R Z763 u48 48),Z3828,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1487,(R u57 Z2076 57),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2880 u52 52) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z986,Z3966,Z986,Z986⟩,(R u1 Z1647 1),(R u112 Z2357 112)⟩,⟨⟨(R u27 Z480 27),Z3517,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4039,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3718,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z4125,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R u27 Z1344 27) u28 28) u59 59)⟩,(R u70 Z1951 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2906 u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z870,Z3906,Z870,Z870⟩,Z1534,(R Z2218 u105 105)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3352,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z3982,Z1031,Z1031⟩,Z1701,Z2382⟩,⟨⟨Z529,Z3574,Z529,Z529⟩,⟨Z1186,(R Z4058 u53 53),Z1186,Z1186⟩,Z1837,Z2610⟩,⟨⟨Z682,Z3756,Z682,Z682⟩,⟨(R Z1423 u91 91),Z4149,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z1994 71),Z2782⟩⟩,⟨⟨⟨Z161,(R u123 (R Z3050 u91 91) 123),Z161,Z161⟩,⟨(R u27 Z900 27),Z3927,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1581 u91 91),(R u112 Z2268 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3408,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z4002,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,Z2421⟩,⟨⟨Z572,Z3615,Z572,Z572⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4089 u63 63),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1879,Z2674⟩,⟨⟨(R u71 Z721 71),Z3810,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1462,Z4165,Z1462,Z1462⟩,(R u112 Z2042 112),Z2802⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z949 u91 91),Z3944,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1615,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z451,Z3470,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4021,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,(R u112 Z2483 112)⟩,⟨⟨Z607,Z3654,Z607,Z607⟩,⟨(R (R Z1293 u28 28) u58 58),Z4107,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u6 Z1915 6),Z2690⟩,⟨⟨(R u112 Z772 112),Z3835,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1492,(R u57 Z2083 57),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2884 u52 52) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3878,Z845,Z845⟩,Z1519,Z2170⟩,⟨⟨(R u71 Z308 71),Z3323,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z992,(R Z3970 u53 53),Z992,Z992⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨(R u27 Z490 27),Z3524,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1155 71),Z4044,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1820 u44 44) u52 52),Z2579⟩,⟨⟨(R u6 Z651 6),Z3724,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4129,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1965 7),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2910 u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3912,Z875,Z875⟩,(R u27 Z1539 27),(R u112 Z2254 112)⟩,⟨⟨Z368,Z3373,Z368,Z368⟩,⟨Z1037,Z3988,Z1037,Z1037⟩,Z1710,(R (R Z2407 u48 48) u63 63)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3579,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1194,(R Z4062 u63 63),Z1194,Z1194⟩,Z1843,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,(R Z4153 u53 53),Z1428,Z1428⟩,(R u71 Z2002 71),Z2786⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z187,Z187⟩,⟨(R u27 Z907 27),Z3931,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1586 u91 91),Z2278⟩,⟨⟨Z427,Z3417,Z427,Z427⟩,⟨(R u6 Z1073 6),(R Z4006 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1743,Z2434⟩,⟨⟨Z577,Z3621,Z577,Z577⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4093,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1884,Z2678⟩,⟨⟨(R u71 Z729 71),Z3818,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2049,Z2806⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,Z3952,Z954,Z954⟩,Z1621,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z459,Z3489,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4026,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1775,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,⟨Z1307,Z4111,Z1307,Z1307⟩,(R u6 Z1923 6),Z2694⟩,⟨⟨(R u112 Z781 112),Z3841,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1497,Z2126,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2889,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z852,Z3897,Z852,Z852⟩,Z1525,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z3974,Z998,Z998⟩,(R u65 Z1673 65),(R u112 Z2366 112)⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,⟨Z1168,Z4049,Z1168,Z1168⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3739,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,Z4134,Z1415,Z1415⟩,(R u7 Z1973 7),Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3917,Z882,Z882⟩,(R Z1558 u63 63),(R u112 Z2260 112)⟩,⟨⟨(R u1 Z379 1),Z3380,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,Z1720,(R u112 Z2412 112)⟩,⟨⟨Z556,Z3596,Z556,Z556⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,Z1849,Z2627⟩,⟨⟨(R u7 Z701 7),Z3782,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1449,(R Z4157 u63 63),Z1449,Z1449⟩,Z2011,Z2791⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u123 Z3087 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z916 27),Z3935,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1595,Z2298⟩,⟨⟨Z434,Z3437,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1748,(R u112 Z2466 112)⟩,⟨⟨Z586,Z3633,Z586,Z586⟩,⟨(R u57 Z1235 57),Z4098,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1892,Z2682⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,Z1482,(R u57 Z2067 57),(R (R Z2832 u53 53) u63 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z3956,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1634,Z2336⟩,⟨⟨Z468,Z3501,Z468,Z468⟩,⟨(R u7 Z1124 7),Z4030,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,(R u57 Z2502 57)⟩,⟨⟨Z622,Z3696,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4116,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2698⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,(R (R Z2141 u44 44) u58 58),Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,Z2161⟩,⟨⟨(R u7 Z295 7),Z3257,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z982,Z3961,Z982,Z982⟩,(R Z1639 u128 128),(R Z2351 u48 48)⟩,⟨⟨Z474,Z3510,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4036,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1797,Z2548⟩,⟨⟨(R u6 Z635 6),Z3713,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1334 27),Z4121,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1947 70),Z2742⟩⟩,⟨⟨⟨Z35,Z2898,Z35,Z35⟩,⟨Z863,Z3902,Z863,Z863⟩,Z1531,Z2201⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3339,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,Z3979,Z1003,Z1003⟩,Z1696,Z2372⟩,⟨⟨(R Z526 u91 91),Z3569,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,Z1832,Z2594⟩,⟨⟨(R u70 Z676 70),Z3752,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1420,(R Z4139 u63 63),Z1420,Z1420⟩,(R u71 Z1988 71),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3036 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3922,Z894,Z894⟩,Z1570,Z2265⟩,⟨⟨(R u65 Z396 65),Z3388,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z3997,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,(R u112 Z2418 112)⟩,⟨⟨Z568,Z3610,Z568,Z568⟩,⟨Z1213,Z4086,Z1213,Z1213⟩,Z1863,(R u123 Z2638 123)⟩,⟨⟨(R u71 Z714 71),Z3789,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1454 u61 61),Z4162,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2038,Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3178,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3940,Z937,Z937⟩,(R (R Z1612 u28 28) u64 64),Z2306⟩,⟨⟨Z446,Z3446,Z446,Z446⟩,⟨(R u70 Z1097 70),Z4018,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1757,(R u112 Z2476 112)⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,⟨Z1286,Z4103,Z1286,Z1286⟩,(R Z1904 u69 69),Z2687⟩,⟨⟨Z768,Z3829,Z768,Z768⟩,Z1488,(R u57 Z2078 57),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2881 u52 52) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3967,Z988,Z988⟩,(R u1 Z1649 1),(R u112 Z2358 112)⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,⟨(R u71 Z1150 71),Z4041,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1803,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3719,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R (R u27 Z1345 27) u28 28) u59 59),Z4126,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R (R u27 Z1345 27) u28 28) u59 59)⟩,Z1952,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2907 u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z871,Z3907,Z871,Z871⟩,(R u27 Z1535 27),(R u112 Z2250 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3353,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3983,Z1032,Z1032⟩,Z1704,Z2393⟩,⟨⟨Z532,Z3575,Z532,Z532⟩,⟨Z1187,Z4059,Z1187,Z1187⟩,Z1839,Z2613⟩,⟨⟨Z686,Z3757,Z686,Z686⟩,⟨(R Z1424 u91 91),Z4150,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z1997 71),Z2783⟩⟩,⟨⟨⟨Z162,Z3052,Z162,Z162⟩,⟨Z902,Z3928,Z902,Z902⟩,(R Z1582 u91 91),Z2269⟩,⟨⟨Z421,Z3410,Z421,Z421⟩,⟨(R u6 Z1067 6),Z4003,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1736,Z2422⟩,⟨⟨Z574,Z3616,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4090,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2675⟩,⟨⟨(R u71 Z723 71),Z3813,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,(R Z4166 u63 63),Z1468,Z1468⟩,Z2043,Z2803⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3183 u58 58) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z950 u91 91),Z3946,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1616,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z453,Z3471,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4022,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z609,Z3656,Z609,Z609⟩,⟨(R Z1294 u58 58),(R Z4108 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1918 6),Z2691⟩,⟨⟨(R u112 Z775 112),Z3837,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1493,Z2117,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2885 u52 52) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3879,Z847,Z847⟩,Z1520,Z2181⟩,⟨⟨(R u71 Z309 71),Z3324,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z994,Z3971,Z994,Z994⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨(R u27 Z493 27),Z3545,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1156 71),Z4045,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1822 u52 52),Z2580⟩,⟨⟨(R u6 Z653 6),Z3733,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1412,Z4130,Z1412,Z1412⟩,(R u7 Z1967 7),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2911 u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3913,Z876,Z876⟩,(R u27 Z1540 27),(R u112 Z2255 112)⟩,⟨⟨(R u1 Z370 1),Z3375,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z3989,Z1039,Z1039⟩,Z1715,(R u112 Z2409 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3589,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1196,Z4077,Z1196,Z1196⟩,Z1846,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1429,Z4154,Z1429,Z1429⟩,(R u71 Z2003 71),Z2787⟩⟩,⟨⟨⟨Z188,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z188,Z188⟩,⟨(R u27 Z909 27),Z3932,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1587,Z2280⟩,⟨⟨Z428,Z3424,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1744,(R u112 Z2462 112)⟩,⟨⟨Z578,Z3627,Z578,Z578⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4095,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1886,Z2679⟩,⟨⟨(R u71 Z730 71),Z3820,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2051 112),Z2812⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z957,Z3953,Z957,Z957⟩,Z1624,Z2329⟩,⟨⟨Z460,Z3491,Z460,Z460⟩,⟨(R u7 Z1116 7),(R Z4027 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,(R u57 Z2490 57)⟩,⟨⟨Z616,Z3689,Z616,Z616⟩,⟨Z1309,(R Z4112 u63 63),Z1309,Z1309⟩,(R u6 Z1924 6),Z2695⟩,⟨⟨(R u112 Z784 112),Z3854,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1499,Z2135,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2891,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3898,Z854,Z854⟩,Z1526,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z3975,Z999,Z999⟩,(R u65 Z1679 65),(R u112 Z2367 112)⟩,⟨⟨Z507,Z3563,Z507,Z507⟩,⟨Z1170,Z4050,Z1170,Z1170⟩,Z1826,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3741,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,(R Z4135 u53 53),Z1416,Z1416⟩,(R u7 Z1974 7),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3918,Z884,Z884⟩,Z1562,(R u112 Z2261 112)⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,Z1721,(R u112 Z2413 112)⟩,⟨⟨Z559,Z3598,Z559,Z559⟩,⟨Z1204,Z4081,Z1204,Z1204⟩,Z1850,(R u123 Z2628 123)⟩,⟨⟨(R u7 Z703 7),Z3783,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1450 u61 61),(R Z4158 u53 53),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2017,Z2792⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u123 Z3088 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z3936,Z921,Z921⟩,(R Z1608 u28 28),(R Z2299 u61 61)⟩,⟨⟨Z437,Z3439,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1749,(R u112 Z2468 112)⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,⟨Z1269,Z4099,Z1269,Z1269⟩,Z1895,Z2683⟩,⟨⟨Z745,Z3825,Z745,Z745⟩,Z1483,(R u57 Z2070 57),Z2833⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3210 u122 122) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z975 u28 28) u52 52),Z3957,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1635 u128 128),Z2337⟩,⟨⟨Z469,Z3505,Z469,Z469⟩,⟨(R u7 Z1127 7),(R Z4031 u63 63),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,(R u57 Z2503 57)⟩,⟨⟨Z625,Z3707,Z625,Z625⟩,⟨(R (R Z1319 u89 89) u122 122),Z4117,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2699⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,(R Z2142 u58 58),Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2863,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3868,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 Z296 7),(R (R Z3261 u125 125) u128 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z983,Z3962,Z983,Z983⟩,Z1640,(R Z2353 u48 48)⟩,⟨⟨(R u27 Z477 27),Z3512,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z4037,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1798,Z2551⟩,⟨⟨(R u6 Z638 6),Z3715,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1336 27),(R Z4122 u63 63),(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2901,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3903,Z866,Z866⟩,Z1532,(R u123 Z2202 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3341,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,Z3980,Z1004,Z1004⟩,Z1698,Z2374⟩,⟨⟨Z527,Z3570,Z527,Z527⟩,⟨Z1181,Z4056,Z1181,Z1181⟩,Z1833,Z2606⟩,⟨⟨(R u70 Z677 70),Z3753,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1421,Z4147,Z1421,Z1421⟩,(R u71 Z1991 71),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3037 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z896,Z3925,Z896,Z896⟩,Z1575,(R u112 Z2266 112)⟩,⟨⟨(R u65 Z399 65),Z3390,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3998,Z1057,Z1057⟩,Z1730,Z2419⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,⟨Z1214,Z4087,Z1214,Z1214⟩,(R (R Z1875 u5 5) u53 53),Z2639⟩,⟨⟨(R u71 Z717 71),Z3791,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1456,Z4163,Z1456,Z1456⟩,(R u112 Z2039 112),Z2800⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u91 91),Z3941,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1613 u28 28) u64 64),Z2311⟩,⟨⟨Z448,Z3467,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4019,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,(R u112 Z2479 112)⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4104,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z1905,Z2688⟩,⟨⟨(R u112 Z769 112),Z3830,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1490,(R u57 Z2080 57),Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2882 u52 52),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3876,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z302 71),Z3320,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z3968,Z990,Z990⟩,(R u1 Z1650 1),(R u112 Z2359 112)⟩,⟨⟨(R u27 Z484 27),Z3521,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1152 71),Z4042,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1806,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3721,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z4127 u53 53),(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R (R u27 Z1346 27) u28 28) u59 59)⟩,Z1958,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3908,Z872,Z872⟩,Z1536,Z2251⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3357,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,Z1705,Z2395⟩,⟨⟨Z538,Z3577,Z538,Z538⟩,⟨Z1191,Z4060,Z1191,Z1191⟩,Z1841,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3763,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1425 u91 91),Z4151,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z1999 71),Z2784⟩⟩,⟨⟨⟨Z163,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z163,Z163⟩,⟨(R u27 Z903 27),(R Z3929 u53 53),(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1583 u91 91),Z2273⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4004,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,Z2424⟩,⟨⟨Z575,Z3619,Z575,Z575⟩,⟨(R u57 Z1225 57),Z4091,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2676⟩,⟨⟨(R u71 Z726 71),Z3816,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4167 u63 63),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u112 Z2045 112),Z2804⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3184 u58 58) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3948,Z951,Z951⟩,Z1618,(R Z2326 u125 125)⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,Z1773,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z610,Z3658,Z610,Z610⟩,⟨(R (R Z1295 u28 28) u58 58),Z4109,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u6 Z1920 6),Z2692⟩,⟨⟨Z777,Z3839,Z777,Z777⟩,Z1494,Z2122,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3881,Z849,Z849⟩,Z1522,Z2185⟩,⟨⟨(R u71 Z310 71),Z3325,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z995,Z3972,Z995,Z995⟩,Z1661,Z2363⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,(R (R Z1823 u44 44) u52 52),Z2583⟩,⟨⟨(R u70 Z661 70),Z3735,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,(R Z4131 u63 63),Z1413,Z1413⟩,(R u7 Z1968 7),Z2766⟩⟩,⟨⟨⟨Z88,(R u57 Z2926 57),Z88,Z88⟩,⟨Z878,Z3914,Z878,Z878⟩,(R u27 Z1545 27),(R u112 Z2256 112)⟩,⟨⟨(R u1 Z373 1),Z3376,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3990,Z1041,Z1041⟩,Z1716,(R u112 Z2410 112)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3591,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1198,Z4078,Z1198,Z1198⟩,Z1847,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1431,Z4155,Z1431,Z1431⟩,(R u71 Z2004 71),Z2788⟩⟩,⟨⟨⟨Z189,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z189,Z189⟩,⟨Z911,Z3933,Z911,Z911⟩,Z1589,Z2283⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4009,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1745,(R u112 Z2463 112)⟩,⟨⟨Z579,Z3629,Z579,Z579⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4096,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1889,Z2680⟩,⟨⟨(R u71 Z732 71),Z3821,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2054 112),Z2813⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z3954,Z963,Z963⟩,Z1625,Z2334⟩,⟨⟨Z463,Z3495,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4028,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,(R u57 Z2496 57)⟩,⟨⟨Z618,Z3690,Z618,Z618⟩,⟨Z1312,Z4113,Z1312,Z1312⟩,(R u6 Z1925 6),Z2696⟩,⟨⟨Z786,Z3858,Z786,Z786⟩,Z1500,(R (R Z2138 u44 44) u58 58),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2892,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3899,Z856,Z856⟩,Z1528,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z3976,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2368 112)⟩,⟨⟨(R Z521 u91 91),Z3564,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1172,Z4051,Z1172,Z1172⟩,Z1828,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3746,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4136,Z1417,Z1417⟩,(R u7 Z1976 7),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 (R u121 Z3026 121) 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3919,Z886,Z886⟩,Z1563,(R u112 Z2262 112)⟩,⟨⟨(R u1 Z385 1),Z3384,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,(R u112 Z2414 112)⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,⟨Z1207,Z4083,Z1207,Z1207⟩,Z1851,(R u123 Z2629 123)⟩,⟨⟨(R u7 Z704 7),Z3784,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1451 u61 61),(R Z4159 u53 53),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2023,Z2793⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3098,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,(R Z3937 u63 63),Z925,Z925⟩,(R (R Z1609 u28 28) u64 64),(R Z2301 u61 61)⟩,⟨⟨Z440,Z3441,Z440,Z440⟩,⟨(R u70 Z1091 70),(R Z4013 u63 63),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1751,(R u112 Z2470 112)⟩,⟨⟨Z592,Z3641,Z592,Z592⟩,⟨Z1274,Z4100,Z1274,Z1274⟩,(R Z1900 u69 69),Z2684⟩,⟨⟨Z751,Z3826,Z751,Z751⟩,Z1485,(R u57 Z2072 57),Z2834⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3254 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R (R Z976 u28 28) u52 52),Z3958,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1636 u128 128),Z2339⟩,⟨⟨Z471,Z3506,Z471,Z471⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1794,(R Z2511 u53 53)⟩,⟨⟨(R Z627 u69 69),Z3708,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4118 u53 53),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨(R u1 Z800 1),Z3862,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1508,(R (R Z2143 u44 44) u58 58),Z2857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467416 ok2467416)
