import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2476683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1157563659344150720) (lf 155653) (lf 155653)) (node (lf 11342749859) (lf 10201735192) (lf 11342749859) (lf 11342749859)) (lf 140200686117039) (lf 1008928926708908190)) (node (node (lf 1433745) (lf 3309863) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 13893165251) (lf 61029808365607)) (node (node (lf 1253401) (lf 3424597) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 5436465227) (lf 8523735119)) (node (node (lf 2214846487) (lf 3473789) (lf 2214846487) (lf 2214846487)) (lf 9224227824150619963546) (lf 122610245066955) (lf 17114816699))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 16644186232) (lf 56628003266595) (lf 56628003266595)) (lf 1441187619047702560) (lf 141302345490653)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (lf 11879686309) (lf 14564237449) (lf 9076870067985174806694)) (node (node (lf 7969714099905612644488) (lf 3342687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 16040714443) (lf 7449944145)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 68725718605901) (lf 141304224522429))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 102265856147496) (lf 57727112241161) (lf 57727112241161)) (lf 7121298999747529801888) (lf 9445746397715736690848)) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 6107521091) (lf 16712016041)) (node (node (lf 120409073885339) (lf 3359083) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 22817767492) (lf 2056419)) (node (node (lf 123708011454623) (lf 16643981317) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 139103322218653) (lf 141304358953199))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 15906660549)) (node (node (lf 810733705035423876) (lf 3342661) (lf 810733705035423876) (lf 810733705035423876)) (lf 35737416622121) (lf 6241755205) (lf 892973)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 33539064422427) (lf 136354476007576) (lf 25233924200)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 4362592303) (lf 6376087631) (lf 9445881518900173848766)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 12080783412) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299262110) (lf 1843297)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 138553498501216) (lf 7315234859) (lf 7315234859)) (lf 1035941177349128326) (lf 13208364209916567371814)) (node (node (lf 18143619751945) (lf 3359063) (lf 18143619751945) (lf 18143619751945)) (lf 837768498751226002) (lf 5302214727) (lf 8523735119)) (node (node (lf 6375596059) (lf 3383707) (lf 6375596059) (lf 6375596059)) (lf 35738222026805) (lf 9224371956933029675162) (lf 208915598770268))) (node (node (node (lf 565253) (lf 3326217) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 17046839422) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 141302345490641)) (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 15638143113) (lf 66527500754985)) (node (node (lf 7969822190145161560200) (lf 3473761) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 7315529777)) (node (node (lf 35736342749209) (lf 12080021509) (lf 35736342749209) (lf 35736342749209)) (lf 95507501207548606221221916) (lf 6510321693) (lf 1153060609606779068))) (node (node (node (lf 9740061023700435124228) (lf 3522835) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920940888539839889416) (lf 126455112319016) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9445602264933327044768) (lf 6913024067)) (node (node (lf 1946329107) (lf 3350935) (lf 1946329107) (lf 1946329107)) (lf 11879702695) (lf 120410416439491) (lf 7315677227)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 186923151294484) (lf 1859763)) (node (node (lf 123708011454617) (lf 17046683653) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472861) (lf 1135028616763637916) (lf 141304358887615))) (node (node (node (lf 1679533) (lf 3211553) (lf 1679533) (lf 1679533)) (node (lf 32438747488291) (lf 136351925076026) (lf 32438747488291) (lf 32438747488291)) (lf 8338874188302428700867) (lf 15906709669)) (node (node (lf 2080579607) (lf 3342663) (lf 2080579607) (lf 2080579607)) (lf 3288703017) (lf 14027432139) (lf 8389500973)) (node (node (lf 10537361557) (lf 3408249) (lf 10537361557) (lf 10537361557)) (lf 1414163272302936090) (lf 52232909840411) (lf 141303956185273)) (node (node (lf 12013838499) (lf 14630838362) (lf 12013838499) (lf 12013838499)) (lf 69823350956063) (lf 69825364451359) (lf 141304359002305)))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 12886089792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196232862) (lf 53332555735073)) (node (node (lf 927837191354318982) (lf 3326251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 139653412798566) (lf 4094009381) (lf 4094009381)) (lf 13356277897) (lf 131407277777095)) (node (node (lf 1261025489527668744) (lf 3490135) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328817643540) (lf 7449862223) (lf 140203773452495)) (node (node (lf 10805829787) (lf 3506559) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 1810525) (lf 1711436585126035516))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 783718705347707014) (lf 105563317338136) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744825) (lf 141302345474257)) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 1044953874094915720) (lf 1908967)) (node (node (lf 50031738740763) (lf 3359079) (lf 50031738740763) (lf 50031738740763)) (lf 4228177943) (lf 12396644407632502292496) (lf 1657385143260282928)) (node (node (lf 53330676293661) (lf 12885426181) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 8389369885) (lf 69826438225983))) (node (node (node (lf 368657) (lf 3277077) (lf 368657) (lf 368657)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (lf 5033730115) (lf 1892579)) (node (node (lf 3557007381) (lf 3473729) (lf 3557007381) (lf 3557007381)) (lf 12819226795) (lf 1679437) (lf 1630363545496207434)) (node (node (lf 981886983818403986) (lf 3457393) (lf 981886983818403986) (lf 981886983818403986)) (lf 864792845361676440) (lf 22952001558) (lf 16712130791)) (node (node (lf 8265006124671624741008) (lf 1187975) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401632412) (lf 53332690034767) (lf 140204310388959))) (node (node (node (lf 647185) (lf 3522851) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 123158187999296) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1614019) (lf 129757943185572)) (node (node (lf 2080563219) (lf 3342667) (lf 2080563219) (lf 2080563219)) (lf 106114751783085) (lf 14027432133) (lf 1957999)) (node (node (lf 12684894365) (lf 3506553) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 1558297154224209946) (lf 1153058410315186360)) (node (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 123710025195727) (lf 141304224751841)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 15033573472) (lf 3154452519) (lf 3154452519)) (lf 35738356162593) (lf 12986944728738600452128)) (node (node (lf 401425) (lf 3457327) (lf 401425) (lf 401425)) (lf 11879686315) (lf 14564335813) (lf 9076870068535266394278)) (node (node (lf 119307280490633) (lf 3440987) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447603) (lf 14966989007) (lf 131407076245678)) (node (node (lf 10671579287) (lf 1106053) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 53332555816989) (lf 139105067180253))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 136349643374616) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 9445746397716005191888)) (node (node (lf 12013723795) (lf 3391803) (lf 12013723795) (lf 12013723795)) (lf 3154468903) (lf 5302231115) (lf 15638257833)) (node (node (lf 10404369013426501156891) (lf 3506535) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 170428463366166) (lf 1008921229322190992) (lf 2056439)) (node (node (lf 87046201075363972919820304) (lf 15033171973) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103916399665309) (lf 123709890977949) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 15504007331)) (node (node (lf 99516339626131) (lf 3457347) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 7315497035) (lf 1630363544824922154)) (node (node (lf 4093878299) (lf 3359091) (lf 4093878299) (lf 4093878299)) (lf 1116998273120665752) (lf 16711950553) (lf 25233924200)) (node (node (lf 2885984291) (lf 11275395112) (lf 2885984291) (lf 2885984291)) (lf 4362592315) (lf 8523620447) (lf 9445881521099734106334))) (node (node (node (lf 647199) (lf 3326245) (lf 647199) (lf 647199)) (node (lf 95669055742114) (lf 139650862661696) (lf 95669055742114) (lf 95669055742114)) (lf 5302181955) (lf 1892455)) (node (node (lf 711652314142883974) (lf 3211601) (lf 711652314142883974) (lf 711652314142883974)) (lf 864788446912544912) (lf 15906480325) (lf 909359)) (node (node (lf 14832607389) (lf 3375485) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 122610379350171) (lf 17114833147)) (node (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (lf 96114251527134608856825886) (lf 140202833862815) (lf 1157564759124410592))))) (node (node (node (node (node (lf 548869) (lf 3162371) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 11274616849) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 1144037465621479582)) (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 15503777987) (lf 56631493189671)) (node (node (lf 18143619768341) (lf 3473749) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 5436465223) (lf 8523735087)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (lf 9224218816401005428890) (lf 122610245066907) (lf 16846119099))) (node (node (node (lf 73733) (lf 3178761) (lf 73733) (lf 73733)) (node (lf 6912532515) (lf 16912449553) (lf 6912532515) (lf 6912532515)) (lf 1441187619047604256) (lf 123710025212065)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (lf 12685025453) (lf 15637979273) (lf 1908841)) (node (node (lf 7969822190145161576596) (lf 3375457) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 14966972615) (lf 7449747505)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 68725718605853) (lf 139104127525053))) (node (node (node (lf 1630343) (lf 3358995) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 105564391079976) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595545776) (lf 9445746396616225063072)) (node (node (lf 1220629) (lf 3195197) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 12175256455500821782594) (lf 7449976931)) (node (node (lf 102815008776339) (lf 3391851) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 22817767444) (lf 2056403)) (node (node (lf 106113677893785) (lf 16644087928) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 1135030266232520908) (lf 141304358953183))) (node (node (node (lf 1679493) (lf 3244315) (lf 1679493) (lf 1679493)) (node (lf 3154485291) (lf 119859250413626) (lf 3154485291) (lf 3154485291)) (lf 13624729795) (lf 15906660517)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (lf 3288719401) (lf 7315497029) (lf 8389501005)) (node (node (lf 6241361941) (lf 3539315) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 1794139) (lf 141303956299961)) (node (node (lf 10699552938607316860963) (lf 12885426183) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 4362592287) (lf 8523604059) (lf 9408965512754617893054)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611218085) (lf 12482723857) (lf 11611218085) (lf 11611218085)) (lf 1144019871287689390) (lf 53332690051153)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 139653010145376) (lf 3288703013) (lf 3288703013)) (lf 14027382981) (lf 13208337187768711561254)) (node (node (lf 1261025489527685140) (lf 3408215) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1482805) (lf 6375989323) (lf 8523735087)) (node (node (lf 4228112407) (lf 3408255) (lf 4228112407) (lf 4228112407)) (lf 35738222026797) (lf 9224371956933029609626) (lf 208915598770236))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744829) (lf 123710025113761)) (node (node (lf 1812127763) (lf 3359031) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 1044953874766020804) (lf 8121032745)) (node (node (lf 1269787) (lf 3490145) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 1712209) (lf 7047094321)) (node (node (lf 53328528793625) (lf 12080685108) (lf 53328528793625) (lf 53328528793625)) (lf 95509714830349899919622172) (lf 68725987057741) (lf 1139548160517701820))) (node (node (node (lf 11342651529) (lf 3178773) (lf 11342651529) (lf 11342651529)) (node (lf 10920940892388331929608) (lf 136350717116456) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 9445602263833815416992) (lf 6913024035)) (node (node (lf 3556941843) (lf 3375425) (lf 3556941843) (lf 3556941843)) (lf 12819243183) (lf 113263389532354) (lf 7449894987)) (node (node (lf 837756402579759250) (lf 3375473) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 6375923735) (lf 1728691)) (node (node (lf 7084274890716363292816) (lf 17046741118) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971885) (lf 1135030266232406172) (lf 141304358756543))) (node (node (node (lf 918828892453732484) (lf 3244321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3154468899) (lf 138550948364346) (lf 3154468899) (lf 3154468899)) (lf 1613893) (lf 15637979301)) (node (node (lf 2080579607) (lf 3162443) (lf 2080579607) (lf 2080579607)) (lf 4362477613) (lf 13758980293) (lf 16980484301)) (node (node (lf 12684861595) (lf 3424633) (lf 12684861595) (lf 12684861595)) (lf 1414164371814563866) (lf 1558297154291458122) (lf 141303956054201)) (node (node (lf 11476983971) (lf 15033171975) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 8523604047) (lf 141304358969569)))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 1585320401457348688)) (node (node (lf 1187857) (lf 3457325) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 138555109113976) (lf 7315234853) (lf 7315234853)) (lf 14564335815) (lf 131407143526599)) (node (node (lf 119307280507029) (lf 3539287) (lf 119307280507029) (lf 119307280507029)) (lf 169328347742228) (lf 100949364644900102929465414) (lf 140203773452463)) (node (node (lf 10805829783) (lf 3539327) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 6510321755) (lf 1711436585126035516))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 119856968712216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691323553) (lf 141302345474209)) (node (node (lf 12013707411) (lf 3506487) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 1044953874766020744) (lf 15638257833)) (node (node (lf 50031738707987) (lf 3408231) (lf 50031738707987) (lf 50031738707987)) (lf 20804255782) (lf 14027448525) (lf 1657385142991847472)) (node (node (lf 53330676293657) (lf 12885991488) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 105181121531399715726917660) (lf 210015244632158))) (node (node (node (lf 630801) (lf 3326229) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 105565196386356) (lf 101716168335497) (lf 101716168335497)) (lf 6644342851) (lf 1859779)) (node (node (lf 83417800140907063963435012) (lf 3506497) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 5436448843) (lf 1630363545496207402)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 1116998273120764072) (lf 22951804950) (lf 17114783975)) (node (node (lf 8265006124671490523280) (lf 10200743943) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9298010295745849426076) (lf 69825498701915) (lf 140204310388927))) (node (node (node (lf 253959) (lf 3178789) (lf 253959) (lf 253959)) (node (lf 102816082665643) (lf 126456722931776) (lf 102816082665643) (lf 102816082665643)) (lf 13758931139) (lf 127558517031076)) (node (node (lf 188435) (lf 3440973) (lf 188435) (lf 188435)) (lf 106114751783081) (lf 14832771277) (lf 909415)) (node (node (lf 14832378013) (lf 3539321) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 122610379350227) (lf 1153058410315055288)) (node (node (lf 24741763391523) (lf 16643981319) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705567) (lf 140202833862875) (lf 141304224751809)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 15435874321) (lf 56628003282983) (lf 56628003282983)) (lf 35738221944865) (lf 1585320401457250336)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (lf 11611234469) (lf 15638077637) (lf 8781695141208057757862)) (node (node (lf 119309428007061) (lf 3490139) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740197) (lf 16040730831) (lf 139654017433774)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 6241869901) (lf 139105067180221))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728441) (lf 8302034753247350751392)) (node (node (lf 14161207443) (lf 3440955) (lf 14161207443) (lf 14161207443)) (lf 4228243499) (lf 5167996995) (lf 2040041)) (node (node (lf 120407194837147) (lf 3539303) (lf 120407194837147) (lf 120407194837147)) (lf 170428463366166) (lf 14698569923) (lf 2023651)) (node (node (lf 123705863954589) (lf 15033475168) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021045) (lf 139103053766861) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3490073) (lf 1417361) (lf 1417361)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11880144576919061954627) (lf 15906709731)) (node (node (lf 99516339658901) (lf 3178821) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 5436448837) (lf 1941613)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 15101272217) (lf 25233924200)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 35738356244527) (lf 6510338079) (lf 9445881521099734106302))) (node (node (node (lf 647215) (lf 3162407) (lf 647215) (lf 647215)) (node (lf 102266259734699) (lf 123159932829786) (lf 102266259734699) (lf 102266259734699)) (lf 6912794691) (lf 57731273482279)) (node (node (lf 83573018345606) (lf 3342673) (lf 83573018345606) (lf 83573018345606)) (lf 864788446912512144) (lf 15906611405) (lf 8523735143)) (node (node (lf 8117414157133615939732) (lf 3391869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7010609527555859234970) (lf 121510733439179) (lf 16980599003)) (node (node (lf 10773096719422698307588) (lf 17046683655) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691405487) (lf 140202699612367) (lf 1157564759124410560))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 11275477032) (lf 11611185315) (lf 11611185315)) (lf 140200551866543) (lf 1144037465621381278)) (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 126458870415456) (lf 3020251173) (lf 3020251173)) (lf 15503843527) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 3490133) (lf 13745439023113) (lf 13745439023113)) (lf 12550824099) (lf 6376005711) (lf 8523735143)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 9224227823600260169882) (lf 9224371956933029675210) (lf 2072701))) (node (node (node (lf 172037) (lf 3211529) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 16912621692) (lf 6912598055) (lf 6912598055)) (lf 1441187618913386528) (lf 141302345490649)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 15638143185) (lf 8121032807)) (node (node (lf 7969822186296669536392) (lf 3408225) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 16040714439) (lf 7315726417)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 6510321741) (lf 1153060609606910172))) (node (node (node (lf 1122313) (lf 3391763) (lf 1122313) (lf 1122313)) (node (lf 10920688686960707141640) (lf 119858042454056) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (lf 91277957943850287122169894) (lf 120410416455883) (lf 7449976875)) (node (node (lf 120407194820755) (lf 3441003) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280873) (lf 22817570836) (lf 2056371)) (node (node (lf 123705863938201) (lf 16912449541) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472885) (lf 1008927827197264028) (lf 141304358953151))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 3020251171) (lf 123157785346106) (lf 3020251171) (lf 3020251171)) (lf 14161600707) (lf 15235326117)) (node (node (lf 1677910035) (lf 3211591) (lf 1677910035) (lf 1677910035)) (lf 4362477615) (lf 7315628109) (lf 8389500973)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 1414164371881812010) (lf 52233044189259) (lf 136905775456441)) (node (node (lf 11208532131) (lf 12886007872) (lf 11208532131) (lf 11208532131)) (lf 8523358271) (lf 6376087583) (lf 141304359002361)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 12148088997) (lf 12483436602) (lf 12148088997) (lf 12148088997)) (lf 1144019871287689374) (lf 53332690051105)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 136354877866086) (lf 4094042157) (lf 4094042157)) (lf 14564253893) (lf 13208364209916567142438)) (node (node (lf 1261021641035644936) (lf 3424599) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661720085) (lf 6375989319) (lf 69826438291535)) (node (node (lf 6375596055) (lf 3441023) (lf 6375596055) (lf 6375596055)) (lf 35738222026781) (lf 9224362949183415074970) (lf 208915598639164))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 98966247473176) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 141302345490593)) (node (node (lf 1234000593027235859) (lf 3408183) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 8707709976289488486564) (lf 972891882010476680) (lf 1621361843598311464)) (node (node (lf 50031738724379) (lf 3514795) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 6510223439) (lf 1657385143260479568)) (node (node (lf 53330676293663) (lf 12482723845) (lf 53330676293663) (lf 53330676293663)) (lf 95509714816837451367415836) (lf 68725987057693) (lf 1153060608667254972))) (node (node (node (lf 6198790635083801870468) (lf 3195157) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331913224) (lf 138549740404776) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1597507) (lf 811075)) (node (node (lf 1946361877) (lf 3408193) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 119860593524939) (lf 7449894955)) (node (node (lf 981871590655615122) (lf 3408241) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184537) (lf 22952001606) (lf 1126035161941164210)) (node (node (lf 8264866511433774596240) (lf 1187847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971869) (lf 1826911) (lf 140204578824415))) (node (node (node (lf 253969) (lf 3277089) (lf 253969) (lf 253969)) (node (lf 3959808043) (lf 139650460008506) (lf 3959808043) (lf 3959808043)) (lf 5167947843) (lf 15906414757)) (node (node (lf 204823) (lf 3195211) (lf 204823) (lf 204823)) (lf 4362477609) (lf 14832738507) (lf 16980484269)) (node (node (lf 14832345243) (lf 3449251) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 1558297154291458074) (lf 136904835801273)) (node (node (lf 12013854883) (lf 15033491552) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 8523603999) (lf 141304358969537)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 14630920282) (lf 2751782947) (lf 2751782947)) (lf 35738356260913) (lf 12986944728738600452128)) (node (node (lf 139273) (lf 3522861) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 139654620758136) (lf 7315365933) (lf 7315365933)) (lf 14027382921) (lf 131407143297191)) (node (node (lf 101715094462601) (lf 3359067) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136010772) (lf 14027448523) (lf 139654017630414)) (node (node (lf 12819112095) (lf 1105925) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 53332555817037) (lf 141304224768237))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 1035923583082487942) (lf 123155503644696) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197744801) (lf 141302345441441)) (node (node (lf 14161191059) (lf 3522871) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 1044953874766004360) (lf 16712016103)) (node (node (lf 10404224882845128286226) (lf 3424615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 20804255766) (lf 15101206735) (lf 1657384043480219696)) (node (node (lf 87045020344130017658339344) (lf 14630469637) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472891) (lf 123709890977997) (lf 210015244632126))) (node (node (node (lf 630829) (lf 3375385) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033746499) (lf 1859747)) (node (node (lf 86321931657363) (lf 3522881) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 5167996997) (lf 1630363545496010794)) (node (node (lf 2214830107) (lf 3506545) (lf 2214830107) (lf 2214830107)) (lf 1116998273120764056) (lf 188022797156374) (lf 139654621749478)) (node (node (lf 1335331) (lf 10201653272) (lf 1335331) (lf 1335331)) (lf 9298023808193998979228) (lf 53332690034719) (lf 140204310257855))) (node (node (node (lf 385031) (lf 3227941) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 136352327729216) (lf 102815948431523) (lf 102815948431523)) (lf 1679557) (lf 129757540286628)) (node (node (lf 253975) (lf 3440975) (lf 253975) (lf 253975)) (lf 106114751766697) (lf 15906513101) (lf 1040495)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 122610379350219) (lf 1121531562716496056)) (node (node (lf 29139809902627) (lf 16644104312) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 123710025195679) (lf 141304224555201)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 15436226662) (lf 6912548903) (lf 6912548903)) (lf 11806208975238779502624) (lf 1585320401323032608)) (node (node (lf 1187977) (lf 3244337) (lf 1187977) (lf 1187977)) (lf 12684992683) (lf 14027366537) (lf 9076843046387410583718)) (node (node (lf 101715631349897) (lf 3342685) (lf 101715631349897) (lf 101715631349897)) (lf 101716973740181) (lf 13893198023) (lf 7449976913)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 8389369947) (lf 141304224653533))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (lf 141300197728417) (lf 9445746397716005191840)) (node (node (lf 12013756563) (lf 3506491) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 6107537483) (lf 16712016041)) (node (node (lf 102814874558611) (lf 3178857) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 14698569875) (lf 2023635)) (node (node (lf 106113677910169) (lf 15435874309) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021037) (lf 139103053766813) (lf 141304358985967))) (node (node (node (lf 1679505) (lf 3522841) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277955) (lf 15638225093)) (node (node (lf 702645114753925252) (lf 3195205) (lf 702645114753925252) (lf 702645114753925252)) (lf 1450033) (lf 6241787981) (lf 1024109)) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 136904298930329) (lf 3080313)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 69825498701903) (lf 9445881521099733975230))) (node (node (node (lf 9961593105864873607174) (lf 3211559) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102266125508770) (lf 126458467762266) (lf 102266125508770) (lf 102266125508770)) (lf 6912860231) (lf 57731273252903)) (node (node (lf 86871620378758) (lf 3375445) (lf 86871620378758) (lf 86871620378758)) (lf 864788446778294416) (lf 8707854109071898132676) (lf 7449927759)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (lf 9224227824150620029098) (lf 121510733439131) (lf 16980598971)) (node (node (lf 10773132750418740527108) (lf 17046757502) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115691405471) (lf 140202699612319) (lf 1157564759124213952))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 12080021521) (lf 12148056227) (lf 12148056227)) (lf 140200551866527) (lf 1144036915530023070)) (node (node (lf 1433735) (lf 3424553) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 136354475212896) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 13208364209916567371846)) (node (node (lf 18143619768329) (lf 3539285) (lf 18143619768329) (lf 18143619768329)) (lf 12550824083) (lf 7449747535) (lf 7449927727)) (node (node (lf 2080595991) (lf 3359103) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 8191345281055680184474) (lf 68726792364093))) (node (node (node (lf 303109) (lf 3227913) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 17046683665) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421881) (lf 123710025179297)) (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 15638077577) (lf 7047274537)) (node (node (lf 7969822190145161576584) (lf 3440993) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 16040845519) (lf 7315726385)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 8389402717) (lf 1153060609606910140))) (node (node (node (lf 9739988966106397196292) (lf 3490067) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920940892388331929636) (lf 123156577386536) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 9445602264933595480224) (lf 843875)) (node (node (lf 1677893651) (lf 3277119) (lf 1677893651) (lf 1677893651)) (lf 11879702699) (lf 120410282221763) (lf 7315677259)) (node (node (lf 120409073901723) (lf 3457387) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 186923151294484) (lf 1859795)) (node (node (lf 123708011454621) (lf 16912523388) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 1135030266232520860) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3178785) (lf 1679517) (lf 1679517)) (node (lf 3959791659) (lf 126456320278586) (lf 3959791659) (lf 3959791659)) (lf 14161633475) (lf 15906709701)) (node (node (lf 1677910035) (lf 3227975) (lf 1677910035) (lf 1677910035)) (lf 35737416605737) (lf 100344827939109294114947140) (lf 8389501005)) (node (node (lf 10805813403) (lf 3375481) (lf 10805813403) (lf 10805813403)) (lf 1414164371881811994) (lf 52233044189211) (lf 136905775325369)) (node (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 69825364451407) (lf 141304359002337)))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 12148121765) (lf 12885426193) (lf 12148121765) (lf 12148121765)) (lf 1144019871287591070) (lf 53332689952801)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 15637995717) (lf 13208364209366475784230)) (node (node (lf 1261025489527685128) (lf 3473751) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 169328817643556) (lf 7449731143) (lf 69826438291503)) (node (node (lf 6375858207) (lf 3473791) (lf 6375858207) (lf 6375858207)) (lf 68723839311931) (lf 9224371956382669815962) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 102264782405656) (lf 127005338427555) (lf 127005338427555)) (lf 106115691389089) (lf 141302345474265)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1044949476048404616) (lf 16712016103)) (node (node (lf 50029859659795) (lf 3539297) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163456660) (lf 6510223437) (lf 1657385143260479536)) (node (node (lf 35736342732825) (lf 12483338298) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187765) (lf 8389369933) (lf 2089087))) (node (node (node (lf 237585) (lf 3227925) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 139649252048936) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 811043)) (node (node (lf 3556974613) (lf 3440961) (lf 3556974613) (lf 3556974613)) (lf 11745452199) (lf 119860593516738) (lf 6644391979)) (node (node (lf 981886983952629915) (lf 3441009) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614182553) (lf 188022797156374) (lf 17114800375)) (node (node (lf 8265006124671624773776) (lf 1105937) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 6510338139) (lf 140204578824383))) (node (node (node (lf 385041) (lf 3391779) (lf 385041) (lf 385041)) (node (lf 3959775267) (lf 119859653066816) (lf 3959775267) (lf 3959775267)) (lf 1459208065340948484) (lf 129757943185604)) (node (node (lf 2080563219) (lf 3244363) (lf 2080563219) (lf 2080563219)) (lf 91880723694654925561987088) (lf 15906480331) (lf 138554371571884)) (node (node (lf 10805813397) (lf 3473785) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 1558296054712582170) (lf 1153058410315186392)) (node (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8523341883) (lf 105785658228184424664121374) (lf 141304358772929)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 15033171985) (lf 56627600613411) (lf 56627600613411)) (lf 35738356260897) (lf 1585320401457348640)) (node (node (lf 270353) (lf 3440943) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564253833) (lf 9076870068535266394310)) (node (node (lf 119309428007063) (lf 3391835) (lf 119309428007063) (lf 119309428007063)) (lf 1387141674136010772) (lf 14027448519) (lf 139654017630382)) (node (node (lf 14966595743) (lf 1089543) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 68725987057755) (lf 141304224768221))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 126454038577176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557171377) (lf 141302345375905)) (node (node (lf 10403111059) (lf 3359035) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 1663051) (lf 136904835915945)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 20804059158) (lf 15101206733) (lf 3031138)) (node (node (lf 87046200935750735069642768) (lf 14630821978) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 139103322218715) (lf 210015244501054))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 123157382692916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 15504007363)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 6241755211) (lf 1630362445313294378)) (node (node (lf 1946378261) (lf 3539313) (lf 1946378261) (lf 1946378261)) (lf 1116994424494424216) (lf 188022797156374) (lf 2039929)) (node (node (lf 2617548835) (lf 11274616839) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 6510338127) (lf 140203773386943))) (node (node (node (lf 385055) (lf 3309861) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 138551351017536) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 129757942939812)) (node (node (lf 87421443301523) (lf 3178833) (lf 87421443301523) (lf 87421443301523)) (lf 797232803100295312) (lf 14832738501) (lf 909391)) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 138003676373211) (lf 1153058409375531192)) (node (node (lf 29140078338083) (lf 16912449543) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 140202833862863) (lf 141303956119745)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154436131) (lf 16643981329) (lf 3154436131) (lf 3154436131)) (lf 1441187619047702576) (lf 123710025212121)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (lf 15906218155) (lf 15638143173) (lf 9076870068535266164902)) (node (node (lf 6789122479188201341064) (lf 3318163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 14966972619) (lf 7449976881)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 6241869853) (lf 141304224653501))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 98967321215016) (lf 57727112241189) (lf 57727112241189)) (lf 141300197630113) (lf 9445746397716005126304)) (node (node (lf 14161240211) (lf 3522875) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 6107553867) (lf 1908905)) (node (node (lf 120407060603027) (lf 3211625) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703129) (lf 119860928987282) (lf 2023603)) (node (node (lf 123705863954585) (lf 15436128358) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 139103322218701) (lf 141304358985919))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624713411) (lf 15638225061)) (node (node (lf 810733704834072708) (lf 3227973) (lf 810733704834072708) (lf 810733704834072708)) (lf 26941189365801) (lf 7315529805) (lf 893005)) (node (node (lf 6241394717) (lf 3473779) (lf 6241394717) (lf 6241394717)) (lf 34638710399003) (lf 16711884953) (lf 25233924200)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 69823350956091) (lf 69825498701855) (lf 9445881521099197104318))) (node (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (node (lf 102266259726498) (lf 136354072559706) (lf 102266259726498) (lf 102266259726498)) (lf 12027736546106338197510) (lf 61029808365639)) (node (node (lf 86871553228934) (lf 3391829) (lf 86871553228934) (lf 86871553228934)) (lf 12550840499) (lf 1695823) (lf 7449927727)) (node (node (lf 2214846491) (lf 3441021) (lf 2214846491) (lf 2214846491)) (lf 9224227824150620029082) (lf 121510733373595) (lf 17114816731)) (node (node (lf 99517145063587) (lf 10200743953) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 1144037465621479630) (lf 1157564758855778496))))))
set_option maxRecDepth 524288 in
private def p2476683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d72649c75d19231b74552caa512d5323e1ff8446991b157c5008c8b819e150a644c7b5190f0f5c1be4c858ab2288255fc805157d320e2ad8a0099031d64067897116da150a63fc39f0f1931f6067831098f7099c137856d0ad604b409984c1097a2af2559cab3098523ae4ba88ea98f31e344bc8821130e2aba63bc0b901f12dbe1e48b6e98eb13d4278866e98df31bc639c5bf0dd61e92637cba118dd31c60e385c10c7931be3d287a70b822dba636c7d90fba100c5874c6798c61bac3768c6698d726fc634c6510ce5319e567806b18cb0f243d44c638f4a1e9c1e38ace98c31de43bd8a950ba629fa567c5bd159d317e3c88c5d92f2316e41089590e6d31661a481c9024d315e1e2832898ab121434b4c53933626543898711012131462388672987730ec1244c4f902e249430b4c4d92d21d6a625c98d18932f043ac4c478db619ba622c04b024d310e61b8b929883173c30b4c3f84260cca61ec3ef17d130ee3ae8b9318732d8c4b44c37920a1d6c40e8970986b0a9c0354c3380960492618c3e50f6930be32282130d3130b61a3877298572d8c2a44c29904224242a64c278f1230965aa8978849327041248c21984226a2611c6bb0eed308601380250626229c40e89051725307e36d8730983b20844c38be8983717646084c1987ca107a608c3e50f6d2f665f48b5d96661532442c96d1219092607689a1068e009c0118b5d1362304460b86a318322f643a889bd172623fc40b88850d7a269410e8248983303b42af89a0982f157c3bb4c1595b61532609c989121130465ae89b101da26841a387f70fda26e44e485d90abe302c3a889bd0df62e4c56987b2981f157c3b94b5d8d7603b44d0834716ba27243a78c0d8abe1dd25aec0ed13420d1c1f28c0d0eea1d444de8b9316ba23f2606c55d13722e4c5698be898171aec3ba4c09907a25244634c078a5618fa461c977118530161c78c038dba1e2a5edc50517b52e7e0148025173d300617f83af064d210603e881510811c8e3dc84230e46186a5ffc5cf0ad92ff6410898717f71bd43d94bf991fe25f44924bf782920e125fac3c50f511c3638687b2910f25b44434bf38d821dd25f8c78d15472a8c4524bef954624025f6c6470d112fae41c870b00f92fa62ec87b697cf1c443ec4be58f662f8e5aa892297c30b540484ad395a6261a5efc8a311992f762ee861b17b7141c3d94bd986821dca5ebc85b103a2f564b8875c914725f44514bd3977e1eca5e8c11112e22f3e496885a96bf2d7c54e4bcd96621ed25e5cbbd0eb52f26382868e978f22ac5e2c98911952f0e54e8bc1903225aa5dfcb571539217e4ba885e977b25ac4b688ce9777068c2074bb98f020dfa5dbc7090f692ed603e8137107221864bb8860976717645d8c7050f652ebe2a6850f0f652eb638087b297570eec1bf4ba98ab219025d3c96f15e61a22444c38f0f19206e40d8888974b1cdc450898912b12e8e35d876e97431bb40354b9f8b4e15225cec6b706961dc25cdc7610f1a2e664b48b9792fa25ea5cac597102e25ec3c64b93805200942a24b9186821dc25c7cab511412e363c083ff15612e2e3bd85889713205c4994b878d822d825c2c6c10edd2e0e2e987b6968f2d1c4444b8186662d0c4554b7f8de21a625bec82116f7261c3da4b798d821dc2454c81f11512dde5b988fe96eb228c5b9c81716e325a43ae4b6f878e01aa5b6c81d12092dae3f9877296d30c4c5b3c90516cb24b44534b6392fa23fa5b0c3450ee92d7e4b38b5d9042261c5974b5b8ec22d663da8b5792ce2d564c4898696a71d843438b519642259a5a7c733169b25ac4b6894e96971d241934b498b2e1e325a3c95312dd2d164c38b4390422d064b3875c90ff259443f4b3f86ca2cf641088b696771fa43d24b39804e00941894b378d5e1dba59ac47d0a9a14443434b33921a2cc64b6898c91cf25944734b2f8e0a1ed2596c5e108fa1532595c6510d621a7257ecafd11452ca61e2844a964f1de43f483c50f4d2c961ca830e9647192439b4b21931224c258fc74f0fd615743b94b1d8dce1ba402b4b0589da2c1258dc2b104e12c6622884d5098611bc475897511b52c3e2928b0e962f1c4c2928090962b08ac35b869c96271d443a64b1192f225064c48940961f0b640484b0d8cb2007a585c27707092c263798a84960f091c498898911052c1627787a486e71d2c1b98588960709cc1c04b018a8211dc235846895ff19543a64afd92fa25a257dc0f501e62bc257cca35019e295a57bc3330d122bd64588af392a624da578c223044a2aae555800a95df030c2a14aed861e2bae0f8867495d30f8403e4ae786fe068c2c44ae582921622571c3fd06fd2b86076833495bf08741994add8aa2150c56dcad312112b663d387c10e992b5e40b88a306212b5640480cb100e002a569c82111f92b4629e853b003d2b3e2dd806a959b0c14183801e959707c40f74ac990722b1e02b8ac5901220b2561c6f30d112b0640280cb157f200c0054abd8016015c401897510552aee4ba880295730ccc55bc967156b26244554ab391d625d447b4ab185fe0ebc1bf4aaf87de1ed2556c39f0f15120624084c908d12aae03e880712ee20e2554c83900f92a9e06180c0954b1e24551c81912fd2a864ac898912cd2a7e025825a953b1a943ac4a9b841a19ca54cc6a514b1) (q (ReplayFast.packedGroup 6 0x113c0058803100a212c069815b0c2d201e0808a210b9a16444e6899b012627444cf875d12ce25a45808821102e22ac48488ff0aa215342a0854301c6029c07a844f08fa030c57880c10666007c0ea880d00162834403837f10120ed441c8ae91421112603f80830c3e18042ba856314322b7468385cd0b2227444cf84490e9234b45108561116e352c181801f16021d726a5c10114421d242e6859113a2267c3ae8b01159a352a580c96712d2208440b890911fe2c042a64d4b944217342c88a0d0eba259c4068d49904225643278736916f187c56e85610202288403f80830c02158c50c85cd0b2207541828301141a1d74406ca09139a266c049896712d225ac4108817103222dc48488ff124e15442a685410a86029c07a844f01a2002c401880b100a20344338863026e352420981b50c2d35265048a1107b2351e1c483669a5b164469687e51a3d34b62af8d2c9a8b016c4cf81e9042134b65008d4514120bfc1a08d2c9a8b34346464d3d922224b44594d1f8d761dc2224cd071a2e1d34322807f0106187c300857915ba17342c889d1133e347c69e8a1d0ca6195400f844914422dce39b8b7312b5112603f89d100b2267c224834d068203f407080c088931fa4050809f08921dc41eb86bd140a08746a1c7370666256c4be88ac9a83316c4b34d3f80fe274407f4d3d8ca21d3269dc90b12fa256a68fc74d1422347c51086511432020c4e886530912028c04e855f0d76280425781b308d61504627cc4f11fd34e62a68adb0a81347e3ae89d1133e259c4b48821102e242447f85510a86038c06180c10caa194c00f4b0d93a2267c32b8b0c8c3f187c56e4d17810601fc02e80590aee17243bc860695bb345c5108add0b9a164468f8d37940234d63ae8d0b12cd347e051809f013a0484061854311fa23fc4108817121225a42a6875f08ee1a8c2594d17810601fc02e80591a2e188430287e50b95345e04e8add013e345c0938a010ee617342c8808300fe1cfc3a786050c0e33ec2db8909144a208447e89790a86347c699c3870f19345e56e85cd0b22028c04f809d0106274402c899f1a2e18846998d351402048406f801b0d761dbc3a884890965305660a85429a6b34cc6878a089a670d1c1a283411402281450880ed0aa2244440e88b30d761dbc3a8874f143a28a410e83e5067134c610e82ed0495345e56e8d070b9a1644041807f00ba016450c86010c0a172c3bf874f0fca345c5048347068228045088d2f81da06cc2a889091042248c30b4d178ede027c04e8059133e0c2c6878a010242030c06f80b30a861d34482881d114e0c441c3865b0f4d344e0d9861695bb038c2e68add144234262a88b439686242256ec5910b9a342450480e31a2628040678adc9a27038c051809f013a01fc4e880ff003202bc05b80b902520d345088d1311662074488855708ee1aec2594d138102016c19a83d707ca0f645148a0d0f023442684c09f013a01fc4e88d091a26288407e83470251344e07180a3013a1544484882111fa259c2a0846b0ebe1a8c25a4d0980fe274405780fe9a0f028c04e808300fe274402e8059133e15cc2e486070b8a341c3f3861f1a32342468b8d129a47304c4b34d138146027c04e89d1133e348c5008121016a344a691c74b0e861734050809f1a46111c1bf8d2d9422349c5064d2b8a9a34a623b84ac9a4f33ec48880ed07b2207445983349a471d0c3d385cd07ae348c692c911103a22cc5704d23814602742a68477095a199c2594d2196ee150a68fc0c3019e0ca45044d098ae6017402c85c50c3e172403f80830c0e1f9c68387470e7a17342c887a31a12280468f877319f62884484882111fa259c2a0875f08d61a8c3374d1f99f6242441088fd1a3e322c5044d1f863e242441088fd1a3b150468dc46b0ce9346603f8059017e0532688c27907093426051809f013a27444cf8d091a22048468bc0bb1a27007c23284610959342604f809d00fe2744689809f013a030c2a1832111fa049c41080e31a11345604f809d00fe2744689c121017603fa688c059133e02d406f4d0f819e150c686c8fd1a1703b44108d0992121542680cd010621341e00e80190ae614fa682c3bb0811340e176872e9a03304c4504cff8a7a052a67ec6f10fb133ee076855099f30e1c3d54cf7868a1dc2415c057098623ac4154aa18e6e2a843af4cf58ef616dc3d44cf38d4612ba678c4cb0b1d33be3be877b141a28545c1c3df170533b63bc87a491ab2dd418b481f903e2352675c7050d0d33963f28ce499d3169c2a18bef0f21339e3c087da99cb28a4671c6f519c317643d94cdf8142027c040807f0ee211243a7841099bb1c143444cdb866608ec20f4cd99926289266bc0ed19ab0f6419a4cd3943233462d38788999f1b6c3d54ccd956e0cd25bdc3e516f5332e1808303003d332602c899f064e0cbc18180dc998f22ac4c48854998b1f943d24cc388ee12ba660c333179b2f344574cbf801621f465ec977100d32ee0d9842495932b2403e489181da154a40ac891098620544784cb985220a2c2124cb781da0cda65ac3e3196703d419a4cb1835a0f8c2114caf868a097a656c0cf0a8932ae1c4842099531bc4653c21d0d1132961c4830e99471c146184ca18d72096264fc82b00ad32762e6863e993700742654c99873e325e3c68c959732) (ReplayFast.packedGroup 6 0x261e3f187d907fe2002480c96d12d61d72455c477112118be31788ab014602744e88083199518be2c88449115618bc2ba85b712022862486c0e3023e2802480ca1d0102020c38c86f31bda28a42ec87b3131a261c4b689891202243449185510c2e157c5008def8206150a6f6c7e50e9e369a6f5c2ed0e6937664bf87889a53028c04e8d2897531d3c514462f8892028c04f805900ba172c5d488ab014602744e880830c5e332e35d84b5096611c42444c8d933e27446654c838f122dee5f78540960325b448048ab8d6a22ac3a8876f0ea222ac5808a250dba017402c85910b961e243f587f712f228a450889890dea2dea580c575014602742db8a190ede1f9451486f50bb22c02455c65100ba22ac02c85590b952b46488892d13221eca455c5750d5e16dc50c87510102020c45587e514521c6c2ec86f50d2e24163d9847716b922ae3a885750ef61abc3b8899f13a224141a388ab0ce60c6c1038ad10e9922ae50080ed0102020c2c8846b091a150434b88fd0e3626246ec88ab066924162c884490ea215d43bd86af0102020c504855f1402033c6468905125a229c6f58673091a1a5c38d87dd07ae320a6f5c1f1062521664b688589bd31fb43b94de78366379617684229bbf377c63f4de387ae35f26f0c6470e0a329a6efc97f1bbb202419a4ddb931a1ed245ac8d7116937661eb85750ef611243ee885b0fd228341ec8a1081f30f5c050809f07de0f945068a11076a110408b80f890b7112442d87dc9baf01fc02c8dd5817a052a6e9c0cf0a9137466488a9c9b9f32443ad4dcd99d6287263bc3d70f6903e603f89d101f231dc05b837e99e3006c05b8cf09b971bd45ad4b018f6626344b6890d160215326e4c54d0d0e371e579890e9b8b1d646e1cb570f65312e62587b69b830c243a64dbf8eb636f64b5896d131a2ec26ddc6fb16631cdc3d98b3112b936e640387b29b6f1ad43ba4db58f1236ce4bf8db192da24342a64daf824228026d6c3e50669368e4c489871b371bd43da457580b201742ba85c891ff31244bf45759b46288450a859111fe28a43ae85e312ce26242ba48ff91fe1124051809f00b201746cd85c49b571ac450e4da988ee15326d3c7790fb136964c7873312a3254c4a84da391fe1124051809f00b201746d186410b89368e02c805d0fe217126d0c0810106194438c4d9f8eb230e42a04d9d8d6219ba6cdc7e70c813666181874c9b1b194410686b30ce52d964828b65062132161ef87b491ff363447f8c849b2b03b467d83e51a7a0cd2594c0a1013e0d045944d938032007429f4c8381da033c2a18335126f2ad447e48ff9b1a18bc224805900ba16446c985c9142a178c51487790bca17843ae896912de259c4be8953131223fc49b88ab1212150c6ca8a1d0ea61f741eb8c829b2f1acc3374d958d4a320c1eb87df0de236542a583310d1936564e680931336154c23d855b1402031c578833699070cd40768c8296471d7c4b4896712fa26244ad88ab16462a9619a8afb066520ee41d807c8fc32a943ac47df8fbe1ce43f04d939b1a1d742ad8d9192ce26244848d8f99f628026c6c05900ba17126c5c75d12ce26244848d898b9e33ea6c3cbe30c2d361630e892b925a24aa40bc81712f635326c0cd790fd628845128d1d8b22324a566c75d1441216e02e805910b61f943f585ca90b7288442d87810b22020402d8acd0e761cfc3a9837d143a098413c86f30c8e079c6c08a250f3a2a744b4881711fe34726c0c6dd0f1235ee58886d2961b08341ac4acd90b61e04224808100fe016c02c87e3159a0df41bf8b0d029a006413c4b0d8afa0524586874c959b1e0422487e310b6020c04089d100ba016c4cf87490e962b3418283071b021f9c6c287190dde35ea6c2c781010201fc02d80591b09360618383050f0211243f1885b010201fc02d80591af21e746c08d85829a360e13c83809b030c144e8899f159a1d2c3a480830102016c38c8d7b84f20e042bf8d7a9aff120c2344d7b88e235ea6bec0e3066935ee337869108d1216e3d083871af61fac42d8a249af71e846bcc05d00b2172a6bac01b029233c2586c08301022c3438c485b9aea288240ec81d10b635de076810a9aeb164464b4d7384f20df26b8c6bb144135be36e872e9adb0d04050809f08821f2c2254d6b872a1e326b4c5911a99359e40b897b18fd359664a87889ac7304c4914d618d461d6a6afc64714392aee0058abb10cd357659089789ab7261c4a5c9891295356617f837e9aaf0c1413c4d55984a1e326a9c789184a1eca5e1cbc312fd35463558ae89a9f2fec410c987104225e46a6c6dd0f11352e30b878d1a5b2e5c4924d178de6191c3434d078de61a1a5c4c4170c2d2c0623b84b295d325643ac4add8eba25665fe8966926b033c18948b7843a1cdc3448b8912b522be1f28c1110330ccc406c98d101325b44574807931a20164b689348c3f033c6904575922a25644c3856b0e6e1b2c3d94449810601fc224861f0c09112602e80590892172c2f985c88893345c68385cd0b22020c03f89d1133e187c50c860115ba158c2ba857908921cec39f874f0ea61f545108561143a201c3ae896712d22c044108817121223fc2a8854301c6030c40280c103aa007a402c30b020227344cd896712d225ac41088171032242447f89270aa215342a08543014e))) (q (q (ReplayFast.packedGroup 6 0x27560768a3293a323d42cb8952939f2a8c3c549c7805e00b419749b780860104350499583ce26524cfc6ab0eb526661ec841e932b0a6c108498987b225f610e8977866625d65e3841e92db08741258cfb008d25963fa8c6e92c71e0c6ba401f9366007a4adc9c712b5254e4dd89529293270c4a4492d939624b248fc9ab123d246e4d1891a922f26fc48b4915934e2452488c9af122123d64db88f492c31df45d5495f8ea22c52048c99f012123ce4cf88f291db2674476403d805600f2019c9970065232601088c892bb0b1c727404d80560132023c095008d012604a8048808f00d40234049806a0122048c9990121005e00b8090802b005404840138026024200fc9e5003d256e4fc801e92a727b400f494993ea007a496c9fd003d247e4ee801e9237275400f491793e2007a48ac9d9003d24464f0801e91eb27a400f48f393a2007a476c9cf003d021e043801e810b021400f40438086007a020c041003d00f601e801e806700cc00f48c9932a007a044c089003d00fe01f801e80af232402b400b9192002a43cc8c910f120a6464882890a72324429407d923e01f2408c91f102120c64a4883090272524409480f9292203a405c965101521d64b28874909f2594427482792ca209a46cc97711d922364bb888c909b25dc426488b92ea222a43dc97510f521be4b6886e91af25f44ad41e392fa078a056c97d015922fe4be8916917325f445c4835931220d244cc98912290a5e46b82969087235c421483f91ae20fa44bc8d7117d217646b885c907b24b441e4895925a246a449c92d1221116e4a9845a858b254c162484592a6211239bc9630e6d21c64b0873690df257439b484992be1cda289c8f50a25139e47984e688b7236422d42c591320b12423c89705890a5e44a8296908b224c14b41e390de078a421c87103c502b642280ac907f2124056483d908e02b241ac843015901f641f807c906320f403e4057906a015a417c82f00ad204e41880568017204c00548119022002a407c80f0015202e405800a98131bec6044afb806e2bea578c03915e13a7e3ae8a8695b31de456c4cf18a7a33c26bac53d1ae931b60218c6c9007009c401485b8f02216a5e4c64717913a763be87a89d371de43d44e51869e3942720c34f1c812eae17f8baa98e31fd46384b1780862c5a0dac097036906e604b81b8836f025c0db42ef81320bba0fec02703f907ee01381fa844f00e4113447f807611fa237c02908dd2c660148b188a63026c2984b158cb22c52023c023008d0126011804881a7009406943738e8a0dca729c7f31ca53a661a08c009c9f028474c4e27867a389a594c7f31651122602184888a73028c29c40dd805a037206fc02d01bd0bde05082f685f7028417d42fd81420bf20e5c09f0395074604f81d0809b00f402641d3813e074a58dc2831635073604f81cc961f010c58740fd807e03f207dc03f01f508d602082348463010411840ff807e03fa070c02d01c10be605082f8839f027c0e74233808208ca11bc041046d084601782109c4b027c7124dff805a393a6f8c4eb1be137f66ff8dfc90071924325800b03f6200c4ba88729d330a6417c4e978366108274ac1790b963a4e03483d4999b03b4666875c9d231d745e0898d1b353a3e5a287b49d1b0d2c5bc4e538efa394a745c04b09652d6e1eb8b5a928f254c4a34e8988e231a2743c3f50f693a1602581289d07084c23b869c973b1d445ce4e8188ea31a273fc5d915b922964b688a49cfb1b7473b496b8eba25ac4b6898d19c139ee1058670928725f44a14e6d8ea6339a58ec75116f120e63a78ce6905b39c4384807d107225dc4168b1d1cd939e623a86769cef1d744bdc97b12d139d60ce837e906f20dc03e4e73853e09e2738c5ad1cdf0e9c3c64e6d8f161e241d383a50b56015a735c2c305820cca734c3f70bbe1eda733c16306213996624894e9067015c48f88329cc7178c2a64e618e960dfa72fcb97121539760718336997b32f40054e5b8b2e3532562c2ef00ae2b1444d48df92ca237a72cc2b505660cca72bc6f10e5d3956045827891bb25dc46e4e53876a1e9a728c6c1182d393e058816901bd3936025811e9c970df416782789c930df4723c29b04f139160f681eb06f9390e23b86969c83012c2af81269c7f165c3c44e3d8b22185a71dcb3319f538e6076810e9c6f25b4452830e9c6b30943c5497b92fa25ec3c54e338446192c3444c098dfa1bfc03e8c0907f138c627786ee9c5f174c5d84e2d8b9a3712715c1f1061d38a6238866e9c4f08346004e258322059c0e6494b870e1e2a498c94b1261388e397878b1c432e5c4a64e1f88ea19ba70ec3af0881386e03e88371045386636d873491c725d44714e1787de0d9a5e2c585055605ac582806a881b121434e440b881a022c2054909836633ec2108bc5121138564bf89270b5a1e340ae86169c270fdc708c5ed0f6d383e5238a8b14ca0bb41ef841e9c1b0b4c13c4e0b95fa0c3a704c5bf0b8201aa703c5d70c363816281854c9c07019c03483ce9c030cac193817501b937fe3bf878314d937f6541878114c537ee01886729a0b0f146824df987b20cca4adc95b0e6d37de100867097c301045f04df593ea02426f9c01b003a3702233c5890b16119c2654d3b8e6e34ec67d483792ea20da6f8c45f0995332e39b8d3b0a99) (ReplayFast.packedGroup 6 0x3dcc188836706ca032c5da4c638ef6318a7c8c0cb0a893e3e02b8f8d91c211ba039c6f500e52c565aa8b149f131bec5394f838f4e1e941c38f818b223ba60678311114e2db464540738bb201ca4f8c77b0b7a3192039c9f10f6626344528f271dd20fcc3d98073131a262c45c88090ef63e0c7c087a89f071ecc4c688a51672164476a4f81870e0d9c0c383349dd30fbc2b189f10f6626344c588b91326207c77488a51ee62ce47c08387061e0c441b381f5019604dc43188651f123e0c4e68f8b9ef2202a7c1cf65131a22947b98b39133a204c2d28f829f13283c4f188130b4a3b527c0c9f10f6626344c9881f1dd2229459c877b0f521e9c2c8862f1f023df27c3c34d182d3e162af8b369f0726344528b391f033d944cb8ed49eff1cbc39682e31d513df64d98f7b8dda2b3a7bcc64d10dd27c62ec89f09eeb033c74b8bdf062127c637a89f09edb264c40f898b11722634452838907be158c1878f6f1eea3db27bbc3df1eda1eda4f8c9f107e61ecc4c6880919653dbe1c481ad084127c63d9898b11723dbc1c8826713e13dd61c889a7140a1dec142836518ce0f7c5214f6d931a22947b9898b11720f7c1c4836706ca0c3c18880a91ed93dbe3d9898d114a269c502877b1ee63dbc187838918ce290a7b9c3931ee303441884f6f931622e44c688a50ac63d9c52183df07120c441b3836501963db60ec8f6b826e218c7b4c87503f53d9e4d38a051ecb1dec6334f55832e111a36cc0170026010226cc4d90c9a3d5226cc6d309b21b627b1c6991e5719cc33781e51e553d860da86189ebf28846334bb5857a2ed25e2c77b0f521e945e285889ebb147c6f84f5b843a22ba7acc6b118d13d5e324864b15553d563278cbd1e822aa27a9c6f5155d3d4637d8a849e9f2c0423585449e9b193c55f4f4b85ba1cca7a4c5a90b4a2b1a7a3c1e504613d16229846e9e871bec5574f4187e23cfe38587b49e7b2d9c2a4435f86be0c425b4c0cf16d2322a16fc13302620b7a79dc1e70ce90b7e22c898b117e264c63d864f097a12fc3638cbd157e327c554839103f20b7c14b4f398d5e31a279bc6af14e53ba640488a51dd13cd62c98c7a9e670fcc3db4f31943627bc5644f2f8c9a235a796c6730cde3cae15482109e533c145254f2787223c960fc830e9e47238c46d4f2185da32ea788c8eb193d3bc64fc8ed5931a264458088851daa21ba76bceaf1e223bc454a8a8b139227ec5418ed714bd3bc67888eaf1da63ac452d4ed39d5e3c447788ed31dde3a7a769c9f9131a26445808885178221bc495854d0eba00ec4e08ed29e3f30a44b34f179256184a769c5931da53c467578f1115162a0c52f85930d763c5c3238ccb11ae316c23b890b124a23f42a886130c2e150c2a0852b020611ac255855f14793c5e545859313922a443a887711e2e28f4067854311fa304c44c8c5b0a9a15442b5864d0c9e039c75f4f17944e27ec4e4834d14f20f641c48f15160222942a08f17061d3c5645d891918f60d92788ceaf0d763c4452b8a550b2627e44c6898b13222c0444288bf1256150c2a0854d0aa215ac2b68617014e113c25e812d020611bc069885311c13c467578f151e223bf454286510ea227e44c68809110a153423b869d04263c761f783329e2b291477e8a7d0ea21dc478a8a33019e27e44c68b01114a3c6e2a28f1986263c5e23581f118d13c561ad834d14de2c5466dc3ef071226344c988a51012207c66d4f119d5e3bf47884f1382f21712788ceaf1e22224c4c889f89e233c443a886510eae15342a8847704923bec34e86f105ae1ecc4c6886f08ae08c416b803b03aa03cc65e88e50e3613fc23f4f11937a27e45ae803b0b2627e44c68991160221bc4958ed29e1f2cdc786cf09151d3c2e40f89929e1327e41f7821d10313c1e56f8a589e0b0bb420f4f03869a1dda780c3ef06693bfe71d89f89dfb191c6dd4efb8ca21abc3a886969df3191c77bc6b115213bd64cf8a869de71b845634ef19d6229fa777c96716aa27e2776c98b17f53bae328866e9dd30f7c1c48cdb99b60c3a773c2e30e653b961f983f115913b8e08186169dc3203c4284b378ea22cda76fccfb14793b760998abc9db70f6453c4ed98136025c30d4a15942a005c009801511e93b5e2c9875d12d2259c4b88b6311ae304c76ac92b0a9a3b4e76586129da30bb44c4400b88de002c4704ecb88ae140c2a185410196136c7654ecf8eba29fa4a0c899128231ec3694ecd9016218a765c46f11b6238c55f864b08fd3b264fc8ec791ae262a762cb0508d213e427b87a49d8706d4760c81310d93afe01d850908fe002c4744ebd8d6a1dc275dc64711ad23be40588ee9d7329942e78a629d6f173c52a4eb590c22aa2759caa9109a034a5eec61717ba16945644eb1968a27e2757ceaf0bb2178c53d4eaf9516173c5414c6198c22a1a756ca870b2e29fa28cc5190a4612ca755c3d9071e107a754c52f0a5a2b22753c19d02993a96545859715053a8e16982d703dd3a8611786a09c9f068407e4dfb93f228ba6bac523091133763238cdc962b27e458a4d3d952231be37986d09757020c03f8604962b304453049fd805e37ea4fcc3ef0f6d27d653389f187de0d924f6c08b0c0927a6017802d0655180e180874c8bff180c04685fe93cb34f419b49e1834203fa4eec6570d2d2766006800f0611)) (q (ReplayFast.packedGroup 6 0x2fac1894c1d8dbe3dfa1aec0cf0eba3f5c4b4897116c6228c5e78b39062607d47da8037006a0432160c35d05812cfe3ae8afd1ee501ce0398b3f183a297a144c3970f160a241b24ee78e063b9a801c3f307e22aa2800c3ef15c13ffe30b8613036a137c7604f4d8dca1e2a55cc6a9043a2ae43ad4c1d94ae0fbc60e8f4c9ff70e3c74b4f4d94ae0fbc2d38ffb1e9a1edc4c689911602202449586171bde0cd27feca090026005c00a891e9e9b295c51f8ffb0b4e1e341cc83970f120fbc50389db1352177c2ee8f4d0f6a26345808809066a0ccc072821504323b5a7a6ca570bba177c50389db13523d327fdc5a70f1a0e641cb88890f120fbc50389a90bb22fa44c689911602221449585410aa2185c271881310da06040da4f4d8e162aa43718ac6967f01cc59f8fd29da7116430b81b51e9a219a59fcb3f1da5159e4b4896711722d541b385670f6d3fe62cb85d31ad63fde61287b69feb061c05581369fe7063c7f8c5d715512dd65ba83109f930fbc7e44fef802a24527f6c01512913fae1ca8c029fd31d744f94fe793063f9649586169fc7029c2a84bdb958e2f6c5544ec38e1220da5edc5dd1f062f6c2d58ec30c353f86012802301da04327efc8a7179e04327eec30f1e4e3f6e0fa8abc9fb302ac2a84fd796ea3c9a59fc073167e3f4e7e98a8a9fab06d47034fd38b4e35ac4bf8bc1114a2c041ca875d061e2a540f885411fa321bc7e7c46b1f9b19147e3c6bb0ce52cfe03983ef1f922cfc1ca85ed0f6e26344c5888511720d9c0c38550967f291c2b18b3f142e26e41ca870b1f8e1ed259fca47142e26e44f58563072a2cfc5db8fc7931a262c4528b9711723dcc7938d6b06ce16bc7e3885f193d2cfe1ca8831106e21947e68d6b0f1616bc2d88c9f1e4e0a2459f88a09f9b25fc4bc88a5167a3f1c1b34fcb86ca1b143da4fc98b4e35ac60ecc1d12f10c5606883149f8f3dcc18880cb026d3f1606585429f872bcc4244baf8bd62eba7e0c50f0a992d762f58b5d0e193eee417880b1f2f193462d4f838bba3e5a76bc8371f062aa2039ced700e6297c52e8a3f07de3eea7dfc7510d413ef637d8a589f3716447cd4fbb941226ac3bd8c671ef60e1c5298a570bb21edc4c98fb9903e3c127bdc77b0f523dec3d34fb5906e2aa47a48d21019a031c7c1cc9f1f0632f25eec5d90aa101ce76b807317ba2a227d9c5cd15b92f765458a47142e26e44f5835b17ba29c41ef83891f6a3ee418880cf146a3eec3da8fb313253eee7d0875116113ee61c483df1142229c4518b3d16aa2db4466836706ca1ed43db8421083e062415e851102aa0b9c41b8867193e06dc0678fb78a8613842a24fb597ba29c41c4835b1d3e25cc7d9c81f1c1d2f763bd8a191376319a039ced700e62a5c5ee8a3b1f630fbc2ec8e3b17d13ebe23586729f5b1bec7d5c21d19813e9e41b8aa91076202c64f8f491f053e96405818710c604da5eeca4d17ba336e53b83df19b62fa25eec563149a2f74549834d0bb21aec3b887511e193e760798abe97bb288c4fb875d12d2228c5ee8a7707be3d9e5f58ca497bb2714511841313ee04041ae83ef05811366023824486bb1d744b488a31e4e3dcc4b8892b12ce2d540fa8beb1f3a0fcc1f887b117b901ce76b807306ba136451e8f671f3329e476dc3891ee913661ae8a4f1db62a5451389fb1392158c7b38a7907123e647b98f27061e0c440fa80cb09b23e84323875115213e862af8ba289b30e244378c5b1176233c47e83671ede13627ccc3891142229c4518ab5167a2db4466833506660d9c7b78421083e03cc10a815505ce136626c81369edb2d942a14f679452272c7b24edb9452289c4fd89c913961dec2b1875d12d225cc5b188a31172207c7b98f2718ce29e41c48ca5062207d406584d906ba3dbc09b836689b3218c432880b102616947c1435d9452272c3bd8c671db501ce03985631eda104c7b38fa71ebe1d744b4896712e2228c4a18b5512562ce47b98f27061e0c4c06580cf1f4a3e8416083f307e20d745ee85dd0f6220dc26c8c9e97bb3e640da8bdc85831d744b488a30626033c0658f271ee62ce44b8892b12ce2d544b7881b11721ed43db85df0bba0b0441b8aa910ce327c7a481b50a5e1872160c2b7057a0b04122836b026e218c41380469f53025404c824c9f4f158c01381f503f23d7c3ae896911463dcc7d28fa11f3a2fac1f983f10e123df63ae896916c63df27d0c77b132e27346334beb8eba259c5aa87b70bba177c3da896911463dcc45c8b6303ea009c7d081f9004e3d245f54fa58ef626740498c669f433e547d085411f47114c46b4fa1901e202c432883b026e3e827afc77b13863d7a7d0c2bd06d53e7e09583669f3b1d744b488a31ee6259c5aa8b630f661ed42ef85dd07e23df641b883b1552327c7a48f831f2a202a7b6c0731eda17647be4f95819634827c1c46d0a813df62b18f950ef61edc1f983f107be29d45088a0f13c626c43ae896912e2228c4958f731e4e2f747cc81b5019e3e0c1888f7d1f370e1c3d44f9990ce21a441b8f491f2f2f6c3094f95931a2f047c9875d14e93e4e4c688a51ee62ce44c9881f131622e45e083df07123dbc20f836706ca0c3c188824303b2032c3ac813713e63e2e7c588629edb158c50189d71496290c1ef83891eda1d743da87b712d2177c2ee88a31172) (ReplayFast.packedGroup 6 0xb7c35d876f0e761ce44fe89650b823192078c0f1149640e452183df1d2140e60788a4d00e61fd45258add134e281452685e31eca29127b3c46b1ebf030c2a24f29813602643994ba18dd62e82560cf6706d50b7e560809f0146112432140f19e5240e407882df1526178c7af8a7e9aa3032c099883c9583027c05186408a8f00ec01b855285bf40dc4cf42439046011a078d03901e2256416f40f197f6262c0398d51143e27cc4e08609114622fc46b8bfb131a263c4c9888512a23d7c53f86f51ef23bf4327903d207e1b1c25e84bf0d9e090c397872d05c614c407888f901a2167c2a342c58a62015c47d42439ee62b0477280f1048608fc162503f8ae215ac099812d0b362af281ec39103f20ba413386e1052d0c561c9831481e32b1c64f88e515522afc23f80f10aad2b067938f7306262b0464f503b87be400c78587b6a07301cc81c8f2987de1bd43da898d13262f0440f8f28a0731fd416f903792ce2d547a94f29933e29d41c48f2885bf267c549407385be297c52b85d900e516b62d68f0787321e32039c07305be3f3c52f8a571e0e28fa81ac6e905d21cd2818c3971e993c1e1f787b7131a262c5808809172e40c47835033910a2c046f78550a0631ad42d387890db61944817c66f205b11ac2a0502b931a2644771cb01110a24ac2a18ee30aa136a6149878a80e70b7c52f8a5700e629747e787f30bb236a2814cda50f6936a65298a5707be1edc4c9881f147e0bb421181ad083e0e2c1c68fe7131e25444c68885110e281c4ed89a90dea40a435186a714b21d4432888af042636a434e50298e6614bc7548ac7104a011c10c824a9fcf06cc21142178c96085c3444fd785d23f4e370872e9f9f0b7c52f8a5b1cfe295a16fc0751fa60b7a6a4c5a71ad52cfe7f38d6a85bf01d40398a9705be293c3f98a7905da0e2459f8a4f0fe629e41c48a8b144e27ec4e48fd7119e232c580831101963dcc18781f11e4e352462d8fcf0a8140962358fc69faf293c7ddc2ed13313d86413882e967f228c466899885bf01d454b82df15162a543ae89711256259c4b48b6300e62cfc3ff4ef98a5e138c3964b3f949e2cfc7eb8413144e27ec4e48ef9019e032c6a48c5b0c9e193465e880b10d220bc2978f458c3a06140da4d499a9240a277cca27139215147a2854285bf01d40398a8b149e2a543ae896712d22d8c451896f12a225c44959025156a2cfc7eb87ff1df2164416f8387061e0c440fa80cb144e27ec4e48fba9df3104c51389c91d82185c309852f102621b40da818306690b7e20988bf16c62cfc4fd89c91df22a0c2c9856d0ad63f1416f8c5a9df3104c51e88b911462d8c59f8fd71452289c4fd89c913961dec3d586db0dd61bb403581c31df2030c065817b02563eec1378f6106d53eee81486130a5e3eea814c5a51f75409e326880a9ec31aac51389fb13920fac1f68f7f0dee3d8277cc31303e215142358ef89def3bdc3395025967e3f5c51389c9019e15143558c811e8b169441788df1e8a316a811c0f310153be662d86451df219ca810c2b504953d9e36785709b470fb455449a59ece06da03ac9a500e601d46d18f0d1511407e4528310a03b14c4398501b8abe302a707c6e70e59368e1ad87f314e20f7c1c48da31c1d3c361f78f0d1b3540665cb88aca02f2e5c6014fd18d7619c2551caa31ad53dde55183108a8f2c0446e886f1e8a151a4d2c5d913493cde17486e90e5d34b66b58d2d0c253cd604d8ea8934b26944fc8f0d9316336e5cb8fea934b01d40398cdb149a17643f98a4307120f7c4eb89a514061edc4c588b9117e0d947868f3514893c36521856307120f7c3db898b11720d944c9881f131a22941878f6f050a3dda66dc07500e63cdc66d8f530bb23f4451d8f0d202b0d346dbc7511b6d404607185509fa326344528b01019e0c4c0f88fd10a893cde3f98f369fab0f7c1c482ed083e368e6d188ca9e6f3cdc6718993103e40442ec8fd49b6f157c6db4fd5931a22947b98f2713c6283c4d88f091fa9403e22b847e9ec32aa44188f4910da3d8279bcf53131a264c40f900f0bb2033c4528b010626151423581f110de19143398efd1e6d40461ef900387123c127c9c3df0f6d333e1c38ccf0e5d3bd636f8ac69da7400c2c24b998b4e1d745cc8d6a80eb3d4c4c68bc100ea3bd452342df82623b4a03acf53168a287c4f989c11496262c45f898d114a3dcc7c9807514fe164c46b856b05be15b27c9cf53168a17645258f932021404e29786129f27404c52586790ac63e4c4c688a51ee63c9c50f89f313823f564c688851316153476a88d71e92115c7ea5013931a229458080cf062607c4328854508d61ac433950078b32401a7eac86911ca11fc4c8892b131a221403c8fd49d83185c3098181036a14bc76050119e122a32807c3df201b0e2474b500b968a3d4a804cf53131a20248005007825a15b2802c705151d400e0ce858c9ec33aa47b04fb5836a3d9e418886c85830b043ae4bb5917223321f8c31106ce0d94065818917690b064b8892b1db101d62e985df0bba26d44f38a13148a29fc03a8fd70eba2cfc160897107e20f7c801892b10623d2443681b51d52187260ec3931ccd0d762728ac680eb17742ef835d07e201d2160c75d12d2228c59c8f6705812fae60e8c9e80eb033c2ee85df0eba0d744b480751146)))) (q (q (q (ReplayFast.packedGroup 6 0x176485d50b38022003c00686b10d7e42cc48b50e38e9227f635189fca1bb0044007800d219a25a445190dd13961fbc3f389b312b60f6448882ff123e0e7c855c0cb06210dce8668967182615448668967156a0cd487190dd139642ac3a2873f07ae17343f186f10022003c0068fc71292164c2d3860b11ea256c73287e90db626cc3d583d906e62442855c011001e00347e38949219a259c55a833521ba272c7ca90ab1356256c17f87e9135e0f644d950e38c1243744e58011001e00347e3894900be018c2c885cb1f2a1fa44d589b305fe0f644d750df8b9e154286ed0dd13660f940798ab7956e0cd286ed0df13760044007800d0fea256c866896912ce25c45cb8c1321c21e243c58591070e43742ce88f521c617340798550a1c71d2c3a28589025603cc41e50e18e9200c401790a8a1bf0044007800d1f8e2524866896716aa1ebc30487f90ffe428c3a28749006200bc86e8d210b221eac36d86f50ce61a8c732860b17f5437606580c721b726ac4d190d9867e271a86bc3f51cd61ed255bcab7219943561f2833286db259c5aa8c3086330c641b683ce999b1d1439f8011001e00343ed83d721a20cfc666891aa1570044007800d1f8e25243a48031005e1d744b48b972155434e10c8aa8a1a30ffc4ec50cf904a011a866c011001e00347e390cb8eba252284ec1a3033a0e0284bd097213a073a0c9c00d005a00ac0948125032603fa864c0e3034e047a666c011001e00347e38ccd1291431e12d825f05920be2862c2ed048d430e821810c939f273c18850c18fee42fe2ac876ea17b1af43b950bb8fba272a85ccb37137d34060678d0119f542de2f18c10a16b35d42564c4f8366313c64550b3843a2452858c2d9081242be0468718a15b0ffc3f687dc96cf2d9c2a04fc78e9200c40178fc6a1571e24854c6db0ce9303e1a68c0ea14f157c09050a593560bfc48850a3801e00341e283b5061142860768335213f22cc4498cfaa13b06543ee5097832e073a846c3cb0f521eb43a282a9064d41f610e864920460cda82bc47b08fa2aaa7e1c3cb079a01aa3b2c75115221d9451e834f149e087432386a71f86415a61ac7a70f4a19c40bc8c348ecb1d9483e87630e721cfc846909714f1426e47e8907156a217419a8417021542661ec90810669425e23580ed1452272c0678b650a8a0e1c1c488fd0f4e1ea45368ab5174205b419a83d706fd423607687650ea22a443b187391452272c1a58a4f043a0cdc4568b6318ce31945418a8b126f164c6454765a0fa11ac3a88a91152e1d9451e80ed211a0d2c49b8a4ea12b033c849cb630a89423651e846b21291d9639d876521261b6c33881f1152e0c2c3a88a910e721cfc1a7834d149e265453c821d073e0c3c4508ab506660f5c1ec8a6d070a0df4153908ca12b29e41cf8b64a12741f423587511522424c53c834d069628f452780ed126f033c10e8337126e1512849ca970ea22a441cf864710de25fc3c550918b9a15325b2c0cf16ca1512847c45d0911420646b88aca0fb0c2c3a88a910eca1ce439f873b20fa2a5c840834f069a293c53c821d20fe0e7c18788a1156a0ccc1eb83d914da19cc7968205132a0df41c2908d82d60f5283ec751152241f4845ca4f2113087432388d70d4e1bcc4998688a0fb1d943b187670e720d2c1a78a79147a03b4067908910ae22b419a907d0216105c1885089947a033c5b188a306220e1c3d485911915421e19a8ad795ae22b2840c767147a033c076876520fa4202842ca7907b229b2841c7390e7e0dfc1c2829d07a942063b2873b062641fe0f88672a0fb22844538c13179e154c0868477008a12c283dc37f053a0e1283cca79149e41de1c78ed09ccb399439650758572077413850739ab20e0c1688e72a0e30834338506f85da1aac39941af874606bc212506d866a416c1f18836858b1e2c3c483a307421374162506b832e072a834ca19002a004c4a9506780762b1c82f5065956a316c19a83330c9203940748af0a0c70e542ce8f6ca0c30cfc600505f8a1a41760c78aa8a0b70cd415f8336a0b31afc02584b0a0af2a44561c64715854156334866b09f9414e00a8017007d41460e48128a09f1a8c6e24b75819e2dd257ecafd0621413623f8552a097076c0fd4b7d96fa25e2824c0cf0219411e36e8e229f9722ec4c68fca9fbf0094011824916723f7c4d0504390ba244a820c64910dd1dce786877295ab3de43278ad49e1325e444c856a93af225c4c2477380e603c47848a4d0ee615644eb503b96da21c24ebc5cd0fe20d6c4eb90410bc629127eac2e5083d275e37a83ef0f6a263440483350fe217342f180ed148a28ac2db81c90c791dce3b98a4307120f7c3db898b11720d9c1b28993103e263445289d70c120c441878421083e055c05481d9050a05fc17280cf10de06dc401886710f6089c457477397f6263444287730aba33ec515477387de2fec4c68809066a1fc40768a2b069a1dcc3a88efd14913c2607880731e1240ec8218fd514ed410e2ac87f106b617348209042a08b2df446550438bc63f5453750418b6e1dec31e87a50f5205c415583cea07731943fb8559166e2a3c787c3ef1f593c2607880731e1e3c2481d8a769e131564784503d8b821ea2784c7f1166e40ec7848a729e1f03c40398c650ab21fdc78750398ea21dba632c7f70ab2) (ReplayFast.packedGroup 6 0x1e2414a8ffe9e73100c008800f001a1d3c3f687dd0b9a06840cb90af123633ec48988b501da00ac01783370426438c018802f043a3ce44df50af805a00ac1a6811e822f1f4c201805f0022003c00687790f021ef43bf87cd12b6054447a90af13a2045a699c0cf20c527a618c802d005e43aa21cc319005a00bc3ae8b9912d226ac5cb8d330659045e006800f002226ec016802b0b9e045c21c81a501c603ec2a8812911260d344b890ca88730c640168011001e003401781bd1236343c4d5832b08720cb208bc00d001e004418c802d005e045c0de891b0ac2343c87641178632018402f800d034a03ec08b89e907a61112857c77f00be00343c081510f9a1ef43bc87d30806018c0e081a501f633ce2e490e4916f022c85747d38fa61c4c16682d7002200340078917005600bc67988b70cb609648448914916f0044006800f122e00c401788b70ced33ce008800d001e245c018802f0ce622de35188b6974f08745d3899e8fa701840188063005e024429385250a361c443e987410ef2439a3e9c011001e003448b8cf321d21f4a679c031005633ca3e9c011001a003c48b86470de200c401787d30fba1cec33986bf21e11f4e3788011001e00341eb87d315ee269c7468aa112912bde10e8af6a1e70c64016802f078a0cb2878c011001a003c48b8915043a1a2449d8af3116a25bc19983d70fba1d3c3ac8948a1db26ac875c341065543a6008800f001a01840188063005e1fa43f686ef129219dc35288b7916e1afc4d350e3934e0d2c360825aa1b30ebc1be50d18c8e433662d8967153922de3798647116d428e16682f69edf0f5c666c5cd0fc5271e1ee8f6e86e716442a14319938e43a40078011001a333400f90a3219a259c55a8373066a038c199831916aa03d407689a321b243444e58bb721c6268c0078011001a007c4ce8997005a00ac0d38fb5023e08641a489a6a1c70c640078011001a333400f90e9214643344b38ab506e60cd407689a321b243444e58b550e8a438c2c887a90fea2fa44dd50e38632003c008800d199a007c87490a3219a259c55a8373066a03b44d190d921a2272c07189711256436c4dd85d90c2d434687487450e7e1fa486887dca1b700b401581c90ab604824e3d0cd12d22d8c71e90e9001e00440068ccd003e428c8668967156a0dcc19a89691146436c18889ab138e0cfc870c0ed1235436e06880cd21b50576211815d083d3336008800f001a438c866896f12a2259c55a8ccd06e60ccc109802b005e4384396873505ba0bb44d382590d661bcc48b50b38fce369a666c413219a259c55a8373066632848668967156a0dcc19a80f5199a25cc40f8c1312d22d8c4ce8997004242948548c9f106e141470250a989b613742a050a59c7a10840af815b0a8538f60b281610a8532861098061005600bc1578219044a0be44d38ca1137d33361b990cd12e6207c17590a5083d27662e7861286e7003c006801106e6272c87483190e8a1cfc1eb87dd0fd226cc3f186f1219a25bc4a890e30e9200c401786730cea1afc36d8d031229143e38085dd0f650dce008800f001a43344b78af321c61d24018802f0ce642cc3588cdd122d0c66866896716aa173418c8bfb13950c663a48031005e42a4871899d132e0084866896f12ce25cc4a88ab5103e143c1b983d70fae0cd466689b306323f1c39787350846107c283818102ba429441b8f3510ce03b40db43198fae33344d990cd12ce2ad41eb8333042643a43a2806100be00ac01782dd05da269c12a89d90b220c643d449d9805600bc8668967156a0f5c199821305ba0bb44d3825505d6396419a81a312e224ac2e680ed13460d0c4ec8405012217dc4dd86170c2606c48754ccda1d243448518ccd138d0dce2878011001e003486689711256259c6098ab512de2bcc4a885cd21d2438c3a2873f0fb61bc4397872d05ba39641b989bb21da43cc00f90a321e21ea40d38e3ca1e743344b38ab51cb20bac87550f1a1e243a2876d0e90022003c00690ed034e06c400f90f1a146111a1b9c5270de21734008800f001a0dcc871899d132e00842fc80910e2615442a6891701ea38cc82b450fa19a25c449585cd21d21fa43f389b31376143c877c1b121db16a430b450fa1c643344b7895112ce2ad487487e913663f1c3f389bb12e6207c609896916c6143c17587350a5a4294212861100aa17344ce89970aa2153407a8aa911ba1504227846ea14b0044007800d07160e6c852450f8022003c00690e3219a25bc4a88967156a43a43f489b31f8e1f9c4dd89711256173487586130b26143c47a50eba19a259c55a899d132e0084296852f1e6a327c07a906c9f8f0b94735872e8a1f43a43f389bb0022003c0068fc7129243344b8892b12ce304c2e690e3133a265c01085fd0bf6024415785510a9a03d47548e650c26143c7a48aa8a1d31d24030803100c600bc873c6ef0ce943962ad863ca1bb1d1439f83ff0fde42ee2f987dc956f1c4c048437381e60dcc4dd90bb21ba2ada85dd0cd0022003c0068967156a0cd41eb8c1312d2228c5b189732176272c1f783f712220bfc48f80cb107e1514189831102b20a441c38fc50e8a2674008800f004200342c884e1193e1ea442f895b0b3a04e285dc7450e7e1f742e6855086e7438c3a2873f06e643344b38ab518260cd41eb85510b9a)) (q (ReplayFast.packedGroup 6 0x45c4e583f113762c8c4d18c1d8abe27a2591cfb1135d27a6016802b001a0d340948125037a03fa4e8c55f134516b655a8ae087e3003c006801121e6247c3f989af07de16b42ae83f1123623d407680cf19ea0cd41c38ad68b5b003c00680110512246c2d6883991ae22b457045ad8fe6159e32390b887e326bc1f78011001e00342ae891b057b178c8504289869a0a220a8c9af022e054415e89ab07e227a44e143f1822e0af44d589cb0eba25a45e08b9707e110e62d7878887e30fbc18c802d005e0cb41c38fcb0f150af64e58011001e003415e8949072a0fbc4ce89970eba25a44b38b97114622e45aa8d6b0f6a27e45db8567183a0fc215ec39513960fbc008800f001a0af42ae891b07a703b40679086857b1fdc18589cb057a0d2c3b942bd8eee0c2c85e89ca851300b4015905082a3045c4e589af07de26744cb8011001e00344dd8151123e3fe41ca85a71ad631e44bf8979114a20245aa8b3d1cd22edc1b38365057a2aa44308311066a055c7fa4151822e272c4d783ef063226744cb802d0022003c010800d005e27a41968949070e1d744b48967172e22e45aa8ab50f1a16b414483651cd22edc19985ab193e0ae441b4117863200b4008800f001a00bc08b81511646256c1e983d707fe100420187d5012210e44d5843b8656109c1964439801a004400785fb11ea17dc4e88523135e17341ca899d132e008478a880910de0ccc322864704261a844df443788a2130a1e9c151001a003c0088b2312b6045c1e98949086e1fbc7ff89ba886f003400780111646256c08b815107a625242e684370fb61f444f0875f12d2259c4b88c13125610e44dd85a72196184c48f800d001e00444ad89bb0b4e2d8c4cb802111ae3b2c2a644398b9a33ec41c44378022003c006811702a22c8c1e989490b9a0c64030802d005e1e043bf89af04fa10ec4d5832b065a0cfc21b891b087217dc2fc809105b603b467d821313c92cfe45a833688730034007801112b626ec4e8843888771e044d78011001e003408b815116460f4c4a4895b08761e0459189af001a003c008895b072a05442e689e11a0220e686d89a287a70034007801112b61734030805f0e9e1fb44f488390fb6247c4d783d30efe0e5459f90ed1a02246a59fc00d0022003c47a89e9123e256c4dd89d11a66268c1a68445034e2cfa87ac74f0fb542be473847e9647045c0a8800d13c21fa43bc8011001e42bc4a48b230e7a1f6c2008403012217ec29f50af8fd21de42e6805f00c61d3c3ed83d70802100c04885fb0bee42844d190af0b8a10a43d44b23801e003400887e90ef2054408b8b2307ae1f6c878c7530fa2245c873c75f21cb3aec4b44cf3a0ae192c46b4b238fd21de42e6831916461d343ed86450802100c04885230e6e235c66588b512d20ccc3af82130d4619f434f89be964717344ce89970022003c010800d0ea61f4448b875f12ce2ad46098333066a089411180f501e6415c2a64151822e00b40158011001e003401790e50fbe0f5c200840302a2256c6f68da712921d4c07f87d1122e08dc3af8967156a0ccc19a821d01da269c4d1834904aa10cc08f4151a1ca1f7c007800d00221004201809109fe0f5c4ce8997004205443a787531292245c3e88b2282a3439c4dd878521ca1f7c1ff89af001e00340088151123e017c03187d90efe23d469989a3039233ca876c34d163d43ae39e87430fb1439e87287df07fe26bc007800d0022054448f90e713861d3c3ec877f11ea418c0678c0f1345439e304843aa1cb003c00680110fde1fa43f689bb12b625247ffc9fd0eb625a479ccb9721c51f4e07a855088772e644dd4151863200b4017832b065a10ec21387de822f1f4c08b815113560044007800d1e7225242018fff21961f742e68319005a0044007800d005e0cac19f8d351235432e18c802d0022003c006802f0ea60cac48b833d067e245448d875d043a03b44b38ab5066d3ffe21d89aa907b204c46283a888770c64016802f065610ec19641518022003c00687d3022e3ce44a4883d02a227f63518031005e1a9463547d18e7627f20a8c00f0022003479c8949080605f4378899d132e017c01080630ebe25a44b7896716c62e5c5798ab51826439c87281510b2217146408fc50bfa268c3ee81bd0ea6245c71987d1219606923e8ce33037a05f44ce8997005a00ac008800f004200340cc8147023e26bc1a48915043a1a3419983eb20ad05460078011001a1d7c4b38c1312d2228c4dd8403011a104c18c805f1ffe256c3d48387076a0c4406789a3037a43a487588f502a2173c2a88c5b01c619140d287d10e9943ae2fe8584a1d3004403184ca9fff26ec0be8011001e00342d38b99190224447ff85fd028e16227ffc00f002200344dd88f50b9e3ffa872cb9713760044007800d21c9439e4dd84030022003c006873d0a7e17f43ee90e58fd2256c871c5a71a9920f63e981170022003c0068f391292100c37887ef0bf21f7439d8753122e27f43af896f15e638cc4b38c13156a25c40e0817d133a265c008800f00420034871855b123603ec07680cf034a416c2a9812b107a415a871c75f12ce304c55a896916c626744cb802d0056008431e859119023f144d181212197038c82d90570aa53ffe0068011001e26ec4ce802113a21d744b4897117822e5c4958e150f1a) (ReplayFast.packedGroup 6 0x245407889b30616018402f83e51fb6256c1ea909f0f6a432c85e8332a19722b45cb88d70d862ab285ec011001e003414489a303260d3c48a8215133a265c07889b307ca427c5db8e1315520e7c016802b00420cd44f480f3024232f40d384211ef2233a84fc39f07ca26344c988a51012207c18783330476426a7fbc59d0bc63fdc63f4fdb8b5a1fc484f41518022003c0068289134616b42ae8193069e245407889b307c20b8410c83331012233c7ed89cb2136256c85e88f50b6e054420f50bd801a003c00880f113660a244d18193069e245410c90a18bc622ba84dc39f083d3f6e07889b307c20044007800d0512268c2d6855d03260d3c48a82190666202446782e1055e017c016802b00c61d3c3f58fdb024203fc4f0819f0c7a1f743bc877f0b913f6e3f5831900c2017c008800f001a069c0df841d070e0e7c1c4895b12221de467a814d04f20e0a2d6c2891346156c2d64f8183f23f6a7b8c39d1ee12ef63ae8bbd08412ee63be87aa8b5b0044007800d12920a244d180f113660c2c4ce8997005a00ac010802f03260d4c2d6873d0e8614fc5dc89cb07ca1d744b4896712e62d8c5aa8ab5103e0cd419990a501c603d41098121034e10842118387073e0e6c16e8e5912b609642db86a30f561b6c5db8aa9158e42a437a8e6497730c2c07889b30632018402f8011001e00342f98bb907ae0f643ee87e312221f9c1ea8e0d06f92ee614489a301e226cc185806100be00b40158011001e00345dc87e70eba256c1ea896712e60e7c55a881f084227a4695c1a702412ee614489a301e226cc016802b0022003c006875d12ce25cc55a881f066a038c09081a708420e1c1cf8cf512b516b618580f10512268c0c983530022003c006894904720a244d1899d132e00b40158021001a1d744b4896712e6228c5aa8ab51826207c2d68bb90242038c07f89e920b60cdc2a8855302fa0e1c2868311061e20ec06581d710fe415c1134bb981e226cc008800f001a069c65589110efa2ee2655c3d919552ee614489a3037e069c07889b30632018402f800f001a2ee41c3842107ae0f944e587e71f0205341c28d2b1c1a1f7a695c031005617343158d2a9f031f9c2db85f30b0a18e43ef851b21d12ee614489a3037e2ee47c08d9b13953e0618c806100be003c00687e719ea05341bf8383080a09e25dcc0f113660c6402f800d07ae0f941bf89cb029a1f9c67a45ad81e226cc3ae8973103e259c6098ab512de2bcc4b488a3172e0a244d1830b133a265c030805f005a00ac008800f004200344ad83d5073e0c4418780d1019627a409081a7084232e41ec83e507c20f8c48889cb0f0216b43a987d1122e200c59a8aa9158e16bc373879293d303c44d983190022003c00680e301fe066419a819f07b20f944888bb9139516b614489a301e226cc18c806100be0044007800d034e06fc21083d707b20f9448889cb06fe0df40a685f31c1a1f8a144c00d0022003c07889b3051225242d68f8112b516b60068011001e03c44d98289129227a44dd909b0b222dd41c489110efa0e1c3d487e7139627f41f2875b0b5a259a84dc00d001e0044144861f12913e061cf8b74822f0e7c06785a7022d3076753809105a60e12144c289137627a607680f1136606cc4ce8021019e042c42b885516c6228c55a8c1319160c4419a905b0aa2154c2d285a90736419a144c0ed05121fc406789e91a023ba418885cd0b22229c5e785590216069c31e49e9819e03b407889b302a2426c1b942898ab203c44d9800d001e00444ad839f1f0203c44d9839f01da033c68083110b9a22844538ab5179e0cd408583e5034e272c3f5863c82a30044007800d070e0e7c1c4895b12221fc474e4117862222944bf8c7e81e30044007800d005e045c4e580f102a2270c74c891f183a256c3be83b50fe61ea42c889e919ea0a2447a891b20a3322c2f18d0c93d303c4006800f002230744ad83b50efa05444e187f30f5216440178e99123e045c4e589bb214227a4828891aa14326ec1da877d0fe61ea42c8800f001a00440178e99123e41444e84c1d82a2270c60e89bb0fee427e018802f0d761564339873b0edd3076007800d002200bc078815113863a6448f8c1d1236045c4e585a720a317646874c1d82a230744e142898aba0a227ffc7f71ff315643bb415181e20c64016802f02a226ac1d7832c9eb308c43504151822e272c008800f001a054448a8031005e3fe47ac89be9ff331ac3ad896f15e63782635c031005e1a8c3548c6a9f630fdc19a818d0f6d392e05481349a470e947a64c818eba26be691855287e3169c4dd415182a21e14030803100c600bc35f86ef0ced05460788011001e00344ad815112360d6c20989fd0eb625a44518b63019e2dd4189829107e110ce024811087e3033c4ce8021190215140b284e10756095640988c482a305444fe875a82a3003c1a480f1076a1df418c8061005a00ac4b38ab502a2047c12a843305e635ca12ac00f01e20ed43be831900c200ac017825504260ccc1eb8e4a82a3259c55a834901e20ed43be831900c200ac007802f01c60cd419b83d704260df412a82c704f103c608b89af02a20fc40784c798bc6427a078c00d001e00444ad90f30022003c0068949123e272c1f78031005e2d7c07889bf16471acc63443f1801a003c008815112b6))) (q (q (ReplayFast.packedGroup 6 0x6cc4ad87dd084a0fc42e68fe511a5252e07889b30022003c006800513560c64016802f06560d1448a82ed068e246c196838701da25d419a47d1834e3272144c98d01da202419c4193863200b4017815187760cb2015c005135603c44d98319005a0044007800d005e00ac1ec891102a20cb41c383bb12b60fc43c68151000a26ac0068011001e03c44d98319005a00bc19689bb070e0cac4bf89851782207c3ae89c3068a0d1c48a8f211235054607889b300560f944e5800d0022003c0a887e712b61b74008800f001a00c44a4875d12d22e5c00289ab063200b4017894b06590546008800f001a00ac018894901e226cc1ec891107ca272c3c090f1183900c60068011001e03c44d983d912220f944e587810e9e1fac60e402b800a26ac07889b3063200b4008800f001a00bc0158809116a233c4b9875d0062270a015c011001e003419a802b119e2f040a88949000a26ac18c802d0022003c006802f065603b44d18343122a31ac3ad4151866a00144d58319005a0044007800d005e0cac1a390e080c316743c6402b866a038c00289ab01e226cc18c802d00560044007800d005e0cb41c38421034e0484870405f8b3a150a018c32b065a0d141c38f05122900861c3832c800b03c44d9802d00560044007800d0512268c00289cb07ca017c030833501c604840d381511326207c0108cab006224420a8c0f1136600144e58151183626ea030c151137600144e580f1136620244c68c1a80bf05444dd8005139603c44d98011001e003402f828913a1017e4a4875d12ce2d5460d40318022003c006877d0f06256c7fb88f4800b054414489a3061603c4016802b0022003c006819312220014018805f080e018202fc7d101e20c2c0a8800d0022003c0c98911000a00c414489a3005a00ac4c4812100be047a4c4c7d101160034008800f032624443c081992179017e3a787810ed6017c3ee47d181e20c2c0a8800d0022003c0c98911000a00c414489a3005a00ac030c0ff214d017e3c0831900c2003c045819d1a2100c63a787810632018402f81cf032a064475390968043054414489a301e2017c016802b066a038c4c48120800b05444dd8011001e00344a480f113661d744b8892b12ce304c55a828913460c2c018823906a626fc00283e104320cca002c0f1136605444dd875d12d2228c4ae8f7112ce2ad465a897112562d8c0068011001e064c488899d132e00845548f7d1e922b1c002821521520ccc19b87d10c2526fe016802b0bae381c864855092bb0e6c79240318022003c006894901e226cc3ae8967156a00c41f08ca1066500c64d380f1136605444dd8011001e00344a4875d12d2228c7b88967156a32d44b9881f032624443c0831900c200ac0178031066a0ccc0798213012227840eb8223061e26fc1c386b904b2257417c89e9880a0df24f0c75d12ce304c4ce899700423df42eb854d20ae11e465f822681230e6c18780638516107a018c15101e226cc4dd8011001e00344a4875d12d2259c55a8cb512e224ac609819312221e044ce899700420f5c4f480f306621f442a68477006233cc48b4031937600c40158011001e018c00687530d7212bc29586130b2623d44f085fd0bf62adc048822d0d3d27863a987e30e2214e23e8c3d70eba25cc40f896f15e625a44518b630f020c644ce899700c20044007800d0b9a173c2a58ff311ea27842a087d1137e1d4c3f18ab70e26051c68847d1932e00843e8864b08a632f23e8c68f0d161bc43e887e293d303c44d9815113761d744b488a31ee2259c55a8cb512e6207c6098b63133a265c01083370aa2154c2e78ff30bae218441d813911ce20fc4f08541089e2bc423f49e1933a00843068f49073632e4187483f819620fa4c4c1a7039e06540c889e0832703c44d983d902a226ec14489a3005a00ac008800f001a39644f489c30326256c2d38ddf1fb6038c6958caa83270044007800d0512268c72c819313d2270c1a7891501e226cc1c487e505da262485c49e981e20c2c030805f06b60f3c4d9838907b20a244d1802d00561d745de8967034e2ad44f481209cb30a244d18e590eba157c4e14e598512268c2af80f113660e244b488a3061e0f644b38ab50666075c1098cb51ee225cc40f8c1302a226ec4ce8997005600440078021001a00bc4a4841f05ba0a2c72c823b1efa269c2eb82590a9a1ae423e8916a17b0c64030800f1a21278607889b306320044007800d084232ac1c389e0a16b169c63f4ea786fe1f941ea4d678c8a21ba55bc711156d2bde6b388cc93c30dfc48845ad83be159e43f822682a30a244d18011001e00342d6855d03260d3c48a815113961d3c3f58ea70ef230744f0856715ed278614489a30b5a0044006855d02a2272c3f58031005a00ac4f08121166e18ac85a4c1d81e226cc18c805f0022003c00683d707b21f743ed89110bee17e42f98c1c95ef15743f5874f0ede1a8c6d386f115ee42e2753c5ad02a2272c3f5874f061603c4030805f0022003c006895b07aa42f407889b30632017c008800f001a0f5c1ec89110f021f741bf85f31d4d42f607889b3073e16b40a889cb0fd6003414489a30aba00b40158fdb0842069c09080e313c2377c2c8863c9fb700bc46788cd10de2e5c3228aad0db63f420a8c1510022003c0068289134616b42ae8193069e) (ReplayFast.packedGroup 6 0xe1c04f809d071e0f6419a8a2501c61de409080c3063a36042c88d20a213441c15f8a290eae104c1a991050ec225a45b1838705fe1e0468a88011b03028c04e87ab096a11ac3368f5f065934563c082ff0ea619446c0874d0f3a34541918670a20b0e1c051809f05be1f9c512838f141a44146c0863aa20b1e0417f82df013e027403f80590f9617cc1bf814d01ae02dc0904f198106020403f910706863ff404f809d220a038c09080c30eba25a45b188a31e3236ba883c09f013a01fc5a15105814602742598477190136be04f809d0a8a030c0678dae8d3f1cec34f4dbd8146027c2e685d90c7628625a1c127025202bc07f42bf857e2874051809d0d6212cc25a847708d62d0c051809f0a9a17342ec8a190c7634a62c8870f96ee150215fc2bf1b7a1c3c3ac42bf8e1e1d6415f89668e1f19e4051809d01061a8c88042bf96422d542ec8a1900fe020404185e3142a027c2e680a30c7616dc51285910bd617b44e6809313361d646cf896908d62d8c5cb8d290a861e243c6816109c60a545638aa90e1e1a3415f87b4a20708ac12c51018966423c25a50ff87ca1ee270ec0a1013e387287ec3bb21f70bfc1be50f99bc229b287bc3d913322ed65da83649e7f0cac19381751e7d43ce17f832721e30edc1dc806aa1db0c0432a832b064e19c4339817509f23cfe155806a856b0ad479f50e98d6e2d82870c7890f1a1b9c1cc8c9ea1b71ce439f837f070a05e414e806aa1970d141a3804ca1930ecc0a0817aa17b013425750b989f605e4035509788061f72846c7e90ef21c4c20087daa0bb1fb45ce42b78f6a2edc18c82b71551414e53b8df914d53f9624180429fb703448778bf997f2150a7e1ca01002a005c009891a9ef714bc2d28ab69ecb28fc52c8a531da22942792c2eb15913bbe227854c800b00147e14ea7800a414a5d0c005174130d60028c34978b00145e24e59800a3dea631c00518c51b6600286d8810f00140434085800a021201fc005007d02260028088808300140204043800a010a4dbc005136d38260028e089c1700147b24e01800a3802633c00518cd2596002896496df00145b74acf800a2b3a035c00500d5377e0bc816d0701370e2f187b29a570a8c17c4c1d9202233a55ec16b02951e5e323886e839b00143cb81cd0fd224b43f98949078a02140438089157a244420883ef1b8630743d585910e361bd4557898d16022f04695874915de0ca2695c005129201040218d2b0eaa358434d4d2b800a010402186a1153a245a60ec797039a1fa449687f312920f1460e8d2b064d370e002892d0082010c04380890e821ce438d86a11b8534ae0028797039a1fa449687f312920f1404388f3183a0aa4194820d17420bdc0b78440957b00143cb81cd0fd224b43fa8953078a23cc17f877d18020ca455e898d160234ac3d5907302d22e82695c0c306e52af63be82ff157a1eac002877d11e61bd45fd87b50ba60f5c47a837d05362b3a55ec77d05fe1bd455e4797800a07343f4892d0fe625241e28087067a0cfc21889150d561d844b38b551ea6244417f87970efa0df473987aa8f2f001417f8961010a23cc3cb8bbd02da05341be8acf05360cb25dec17701b9073600283c5010e02240e68d2b06820cf44a482f7054a1e9c3a087390ef21df4496871b12220fbc5de4dc396be245a695c005039a0f1404388f31a56370c3a287a7054a13ec17b806b02ee08341974dc3800a021c19382a1041a0bda695c005039a0f1404387a9211a1d1417b8d11841a0c9a0e6c005078a23cc68881cd010a021c6508ba10f4d344600281cd07ae0f14042808711e600cc47688c900ca34442258341067a0cfc4a4891512361aac6508bf50b2238244a987591a4225a44b38971018e2ad44958333066a3cbc10c821501d2040c40586170c3a141441d4ca18ef23282688c3c5085e05cc0b787a919e71d1419441cd878a110c2238341067a0cfc4a489150d5607340b989f1038e059c3d488f512a625843bc8911125a1d842e98eee839b00141e2808511e607345d08cf511ea1e9c3bc892d0eb61bd4676c5e31b8532863be8410993b05b40a64c899c161d6a635c50520b9307600282ff12220fbc39f87490f5e021c044871b177b1bd44db87b5177e245a55ec005010e39cc6444ab78bb2184a551c7e719d91e4e1cf879293fb154c286855093c303ac2a8818502151f462a887d1021527462ac8b36939730e42a249c395462c924dfc5070a6126ee2f18bfa93671fc485f49ab8b9e15324d3c0eb0bca15424d1c70519091c362f5870c933b178c2a849978366042a4c4c39b05ca3cd24bac3e91591252e2f187b691a7169c2a0489d8fe61dc2394c4770ab212c21f8c5a70f190c660c181850f6d064e29084ca81e30bb41cf8e22805f2e5c466402d8de61cba015c6bf0ced004615f80108043075c18740118566107a007c87f113900360538abc800b0044007800d0056252407889b3004200144d58319005a00bc4fe832b065a1d841c3896712e62ad440f8335083e0bb44d3834321c1008600289ab063200b401780210022003c006802b129203c44d9800513560f6448881931cfa256a018c729084900ae0158005135603c44d98319005a0044007800d005e0cac1968345068e1d9c3b58387122a246c176894b07ae0f641f280311222272c4dd81930f02)) (q (ReplayFast.packedGroup 6 0x3ac0395137931a22142a85135a2661d3287dc78321f544ce29e853b11e544c6050809d04be079412e51178ba63042883c5a711111c8e1f28913110a207c493898d0e452bae36d8aea8aeb057c2104105873e0c42075c0eb0ab6041216fc7b703161542082c5751422041416f8a2897571aac50242df85be1fdc5d5457581d6156c2ba50d387463c962d8878c8aeb0414514857517570afc5104575820a28a40758575144a028c04f862f0aba18ec2e68bab068e441a5d5c08100fe020c7fe8129069e281484f8c108253027c04e80590252049c05780de820b03ac2ba8a250146027c0828591175636462ad863a99b32734049899b14130b9479249218dd20bac3974105820a1fac510857519b10416075855b05bd03ae0758105159903ae2ba8a2501d625a45cb8d910b9a028c04f863f0b222d8c500854112ce304c0768553089e150c066809313361e343c484e3052a3e3a082d11701d728042ba8a250cc2020403f8059010604142d8859d0b5e28544908a210fd61fdc5148a11081e2b5c50480eb070e0e3c506878305fe0dfc1be814901ba0cb419481e70ec623cc29d874c81d70f940768661139a024c4cd9131172e1e2c36d86e9158e1aec8388a0505da107c46788cb101222145d7833901d6434a898c3e501da22b4466890b083e27f4175913295af033c1cf8ad71a6d44b62ac8774924315d451281050b5e16c450089cd0126266c3ae896f12ce25c44a88b55156a304c5e780ed13fa24843c3912d074244c2899c093139a266c898d06d193d44b607689fd0c1227340498a110fde28a4075912d051a44bc41d88411062209c47d886d0a6206e439a810f0d560122897c7031d0d44b64e680931336015c56388fb155214c438182b50e6124862ba8a251cee15d436e8a248bdf210449085eea2570e843748e7681d703ac2f68550a2531ba43c5828d0e5d3f062888fc0975f304c5aa8baea24f14f40a487830b1136f6103832c820b04146de8a290fd62b326dec1051b7a35c635187591ae136f6051809d0eba288431785591b7a12d42598dcd88d611dc69c4105940215d451286610126266c4b4896f12ce2d8c5cb881b15e6304c2a1854119161e343c480cd08d6138c50482950db6015c47086750cde07c410686a3140a041451486a308de1ac4229844f1b9904163f78a1105da09342378105089e154a892c98d13162c045cb91238a8244863c4911f88d6311a6ebc6610b121d3417f8dd6a23b0e3c3c5511b81ba0cb2888c5050a221cb22bac5750fe228843f391109a6f0f945704575a22e15d4051809f0c7e0b7c2ad8a210b9a34da88cc2ed0849445e2ac82dea22b364c57f511388c21d32888c7f5142228a4887c6f507ca3a3a886c0cf140115d62db8574a2171aac68140318062186a884c28f083d44161f28a289eeb1b6c38f87ab070e107a78ccafb0aa13aa681684ae9caf05241c146618cc2288432890d1143936066708a289757020403f80830b4e167450c85f314292dfe5cb86658b3a3532330c0a3013a020c3178b7f0ca2194c2ac86bb09122864257846b0cc219945d58d81144a36862d38c829b031d0466246659b02194450e86bb01460274329808316fe122425786610de63684332846b0c5e1d1c2ac8a190abe280402e84cb0e820284040807f0b0a28542c98c83144a37b43d287ab14521dac3f983870f66097c5088993140a207c7904c838dba320a6c0cb7f0ab2286402e80830ca6132c31787470e82020403f8c198b9a173c60c4d798b3a1e22647c02f084130662c28a1496ff195432988f300ba020c2658b7f0c5e1d1c3a080a3013e020403f8c19144a1b746478a190c761fdc3f585cd142228a45fd898b172e1e243c5859d071e28545068d1582921632647cc19144a1aec3288a1d0de6195405180a1013a02042d38d4d12fe12d425988050cca11dc6478a05046e0962647c6450d4e1a1a60cc73b16fe1aec3ba8651143a18bc3a08645014602743f987f10fca284450c8a29191e281435382ed096a12cc33084770f5633ac1c3893b103e3062647c6550ca218bc3a080a1013a020403f8083068a0d3c11b8ffd14020f9412c8f750cc633e25bfc73b1745216e050809f191d0fc6763894a863b391411840bb8106020403f9107063a284419f8ffd1e32281415f8a290ea62734050809f013a024c4cd87790fd20b7c355899f143225a44b789671146254455a80bb070e111c1eb83ff06660cd450682130432038c07a83910726048475480c3062608ec399865116fd02ee04f809d00fe0c4406181210ca203fc05d80b90e990c7678c8a05057e28a41f886ab05da1d5c883841306a61de418e87530ec225a44b98b63103e107c4cc83d7141a0eec17f885b1b010fc618e8a2507e20c743ab91071e32104c1a98a05057e28a4051809f010201fc04182df05da267c4b48973172e207c7558a0d1a2a18ec2f9806114290fc65128a190eba25a45cb83f0863b3c6450286ab063911260618d20863b0afc5148757220e3c642098353220a28641c38a050ec225a44b7896716c62544609831d141a0bfc3c09109089228946bc809f013a020403f80830b4e3484061812101c603fc2a890df017602dc2e685891429112615f8a290ea636043d3844905da1b6c72b87d8863b441c15f8a290eae3c6420983530ec2259c55a896916c6) (ReplayFast.packedGroup 6 0x1d9e31786bb063632ec80d8771140233246828207144a24346868ee286371aec051809d01060c6c3a8876722010c6e0758a19068e28040d986bb0c5e19846828a2500b23b8c36d8b630ce22494103831b1bb1341631780eb1432020403f872314521de43f287a9070e0eec6828a0d0fba0f642e689088e4703b40d985d90e462f72016c6db00593d8e33086731ece0caa771c0eb1432198402c85a70db640ba664c66100b601743388cc90f3e1bba700c019040e38026ecc0eb14321984040807f0106243430b85a70b26289450a877b226924360758a190bb224345144dd7873e0c3a6d5c0c30a9134fe182874c998b1de43178cc49a331b7402c4d07943a1d4c34b4b3b96c61502486c0eb1432020403f80830b9a173c50a877f2266375a42dc77916751db6041808100fe3ff40758a1912d22d8c4b38c13129e249c48c88cf00b22894330805b0a82150c23580d11a0e28a43bc885b121a284439e874b0eda283469f86bf0ce608048998279142a34642e790df0ada15ac1c283830c26061c25e850107ae0e1c66c841e9a7f198450286ab05da1cbc37886f3143a1ac47b14d07931a323e0758ce31431243602c8a250106020403f8ffd12d22d8c2a0846b129e249c33080a3013a216c508876d141a341c48686470d7e28748b49103191d341e3308081140a1aac176872f0de21bcc50e875322c645a2669c96f103625a45b1809313361aac1768deb049a42a4867490d92d22d8c2a0846b0cc2028c04e86bf0ce608044868a1d22d2323e18388f3090612ba486c96916c61504235896f15e6028c04e86a51986341a3b6c8a307121db446b485b81d628644b48b630a8603442a08c8b14023f144b38ab511462734050809f0126266c20987e90cfe283446b84530eda0e1c1c8844b088e0d241eb864f140a0ccc19a8cbd043203d47f88ec08edb11ac330830f03e219cc3238daa8cff1fa41da885a85c325fc6a6405980b2454c510405981d628642d3866100b21d443a78a1d14521bec35d912519c1016602c867f068203ac50c85a720361aec50087710fda28a43c485d912fe3b8c4c140598eda25fc5e08acd0cfe1e140758a190b4e34fc508876d12fe2c04442897916aa260c4958985103e32ec1708207010201fc04185430186306c514805906520d1c50080ed21be28548998c8e80b3081c0758a190cc2027c04e808100fe016c02c808307a20c7c3c0874d226628542e790df19f6243265dc0eb14321d3c60d8a2885c345bc5028a1101d6286433089cd0126016c02c899b19a60e1c1e88dd90e9a40941958347140206cc65d85430a82187430b842105c20b9c06684db158e31aa812c059064202d480d80dc9bb303ac50c808100fe020c3c087831452445c50a4cd395de0cb23c8c0e317b919fe33f8b0112fe1db233fc0eb1432169c33f8dd88edb03ac669467f8f2228348a98a210106020403f8ffd1a7e03ac50c85a70cc227344cd88a5110a322c2a185411402030c235902522e61db43a687510e9e287451485d91b6a21bc76a867f19c11db6041808100fe3ff429e91550cc2027c04e807f069a284407f839f02420c3c3b6907ea2e703ac50c8661013e0274040807f0106285486f80e3023e04841a7876d0ece3cb48b8cd930e9940960758a190b4e27344cd878114521e246da89791306316c4958ecb156d1e468a98a210106020403f8ffd01d628642d383950f2225fc58088a5164a07c40758a190b4e198481285409a7f03ac50c85a71a7e3594510515381d62864853c5a71ac934fe0758a190b4e020403f80831a7e02cc18380b9060628347fe83950f2225fc45290a718fa2802853c09f013a429a69fc6bb01d628642d38d3f05fe28343c48985103e25e45aa915301020c041188a050e7e19846a28a1106821dc43f68a29155e1bc437d8699143935161c78fba9a7f454c0758a190b4e1984040807f01063ff46a28d3f1402033c35d867308d63cf433091531a8a34fc5008083010201fc7fe86bb0ce631f41ca8a0d060a11c44794d3f8106020403f8ffd01d628642d3917114221e4c4bf8b011a7d45c61a691549a7f016406f91531a8a03ac50c85a70cc2027c04e91551a7e04843b6902d0ce5455602c80df22a9454e0758a190b4e028404e808100fe020c35e916f1ffa45c4508834b04be07c43c4897f114a24d48a98a00a2e3020c040807f22de3ff435e80eb14320e7c556897f114a45c41a78117140145c6050809d1c56097a8a9c05922de037c04f809d00fe0d3c8a9516f8d7a028404e8caea2db32542c88788a2071acc050809d0402440a657c20d195d45ae1ca878aa2d31d4c3c0874ca2cf41f4417516585220a341235163a2be45863588698a2bf07b4118515d81862f3c0884b3f967e24ea8adc6af0ea21dd28acc34f17e5455e2af8c2ca2ab027c04e807f22a703fc08f515187761eaa12ac255075938761ff8e1c9adb25ec3ad4c8f8efe1d3c330874d0c5e323c6eb8d6d142133361eb8ccd0c2d323e0758a1903660bfc506838f07b2323c3c5514f87fe1f6a8a6c34516f1452e3bc87e917e9306623b80eb1432020403f8083091215342328463183145261eb8338a28f1dfc3ec514591ae242a8a1c3d715c1450635a889ca27f35543da4db58bb2169c6da4e5f9cbe1e2289ed08f096544ee14782950849433e56390cea273))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c502831b143a339459b44278106020403f805d1ffa18bc02d809f013a2294404830f062624d41c3838901862804506855f0efa04843d480e30fca441419a431b80b60bb4353821d005a091c662888314522ad486a405980b6020c040807f00ba3ff40758a190cc201641cf86db0ce207c42d380f997e20c3a02dc083010201fc02e8ffd01f2288435d8a1101d62864330805b069a2804067831b144a01642d386db0ce219bc0f8846b1e7a24d218dc083010201fc02e8ffd01f22884508805b069a280418d862f0fe619fc506890d070e109c5b4874f0ef21f742e68d0096d3017489c490d81f2288450887f30c5e028404f808100fe1ea465084468cff0ed474e405b863603e451086bb1422028404f805b144a1fcc66f83b50895016e041808100fe01747fe86bb0cc2016c02c8ee30db6241c33888a903e2084449a801922aa280218dc0f9144228441a580a10d76027412f81f10106020403f805d1ffa03ac50c867f173a1d443f9901b144a28042d38b6881f303ac50c8a110636281435f8b77144a020c040807f00ba3ff433080a1013a24342c88593142a1dec3ae896912ce2d8c4518b5501f207c412f8673069211ac6568a0081f3020c040807f00ba3ff404f8313061e24d4061838714021ea41a481290fd2393451486f501f21ed2486c6bf0106020403f805d1ffa1984050809d0eba25a44b38b63156a24340f8825f0ce60d242358dd3140124364518083010201fc02e8ffd0142027c4868313061e28040618387069239346f1844096ef03ac50c86bf0106020403f805d1ffa028404f809d00b2169c36d875d12d2259c5b188a3156a2ddc500834904be09740f882130626030c72e8e4c96ef020c040807f00ba3ff406789350a9207c4594c46b0ced19fe35f80a1013a020412e9131046d0c6e18d867f16ed24364518083010201fc02e89351ff919fe18d8a110cfe2834041808100fe01747fe8239121a2ca436d87790fd21aac330876112d2228c5d487a9070e0c3c0f8867308d6020c040807f00ba3ff4451831101963dcc5b180eb14322734049899b0a82169446b864d1fb92ea65e0805d0b221db2594c6610cde2b3442d490d80ba1d5c0758fce8cff284433f8a2901d6286435582bf857e1d6a479c6ab0c8e2e9a18dc99f12ce2d5418d8c8f14510c6e041808100fe01747fe86b1143a03ac50c899f12ce304c55a896911461a8c50889cd0142027c049899b043a0cdc19983d703160c6c51287e90cfe111c50683871e4e0fac644831103ea029c0688f7d20ae1d9e2eb854c8637020c040807f00ba3ff43588a1d01d628644cf8967156a087419b8333031625bc5798969172e1a8c4e6809313360164374831b0dce302410b8ba71ce2459a18dc083010201fc02e8ffd01d62e6450c42bf92ce2d54671405d81d62864330831b1422017459486bb0682289477188fd16aa304c15f854d0ece11dc3a886970ee21bc43f68d808ecf017418d8a111652289435d8ee311fa304c15f866100b21b6c33780a3013a020c84784b30abe363a15fc05d0d76198418d8a111652289402c86db0ce2081c31780eb143217645d4890c80bb01743588a1d0de60c6c508805d14421a8c3b0896f15e6259c15f8ab50d62287435f8a05139a024c4cd8217043a2e9c346907d08fa0cdc199818b01da20ec50083eb067e387450642bf8d621afc50286a31442287451486fb1abe2e9a02eca2106362844075805d14520afc5d584710ece158464688f3067e1d741038c391ec52eae0758a190bb22eac574405d94420c6c50880eb0cc2028c050809f013a016c02e8c19096a19bc37783c50fd2158419f844a98330c6c5088acd22962dde5128b771dc52b362358d288ecf288418d8a1101d6286404f809d057e1d742b08967067e035c6098791023d1a2e061832886371d9c4c68bc1159a306439c87450ece26345e08d71100a22143178cc919de2874345855f06362804700890d19f51a2e8b78a05043a028c04e84b308ee191c3454c1999762884664862f0ece26345e08d71110a2c040758a190146027460c8ee3096628942af8a011a0a1c8c5d44cef999228748b786a7140933263b3898d178235c4580875106363b8c80d8a251a0a280265dcb450ecd2eae3308673041a2eaa61fc0eb14321de46778a288ecf1d9c51080eb1432198461f8cbb144a016460d875d0db628a44b4896f0ea62d8c40d8a1d1dc61a8c35f8a0505da087412381f10cea11ac4694cbb987e1ce439f873d0ece28840758a19010201fc0418cc90eba25a44b7897316c622e44a8881f19fa11ac2a085450b22164c0618a1519760cb41c383bb1be228342c683d91f3d32ee106866d1976281267ec0eb143219843378673041a281467182ed0d5628a40168753143930fe68c8a2519921d9c51080eb14321984051809d0eba25bc4b38951182630fc3378673095e1b6c106820708ee28142a68ce305da1aac2e6890d14521cbc3cc879d19f930fe0758a190ece28843ae8967156a25a45b18d19144a1984040807f00b6020c23584710a8215146468593018628543bd874d2266081c19683bb141a09ec1ec8c3f03dd33263b38a210cc21a8c35f86b10ec2281450e896912de25cc176821d16c6254440d881f048e00b40f8867508d6127c15f8541145216443bc8cbb8f560e1c1dd8fbb1419) (q (ReplayFast.packedGroup 6 0xa3c15b815f06b945e629d853d122d2f7e20f8bdf061d242651c8a7f14ea29a454383d90b9e2422835c64320d618e2006c39f0f6a26344c58993114a20245cb881f06660cd463f8aad01220c44010816309ca00328bbc77d0e990a7614e827aa2eb1aac73251418ea245028b9c2010ce536e63828db919b912b602684aca2df1c4c3ed516797421eaa8b1c383033605328aac7e30d621c628a9c3b3076201aa89ec6b1010544e63d59135877e0ef403551338f521e94898c3bf1741443625e8ac8a2130a5488440638522018a882c21521a9440e13a837ca1fb1f6c3ee82d30a4e004a85cca870b2629fa016c02d2171432e01690caa1b700b486d4f3f805a3cfa879c02d21e542f601690bca1db00b48764005805a00125d0c02d174130d60168c34978b00b45e24e59805a3962631c02d18c500560168014802700b40094017805a005a704c02d1c11382e0168e0a98cf00b46334965805a2592636c02d18d92dbe0168b6e959f00b45674b17805a2c5a026c02d00992c3e0168b0e80d700b403550f1852a20f264ec38306fa066c64e50cf890a1a6a849c02d00b6004c00b801500861a6a83fc7790ef62a0a82fc6590cae252282bc6530caa25227f6c02d002e3fb26fac02d0bf617f46fa502f805a0834838867309f23cfa812c21d15093fc667c875a9fdf00b48784fcf82f20f427dac2ab05520cba7cfc02f22393d9e01686b5095e12ac2af804c9ec733e43ae4f3d805a14ec0358acf098e1612798c02d002e3fba771c20d06553b86710872c9d831e04202837d05a61f8a73ac1a31ce93afe39f87490d3a2774753c2d704613a8601680150026005c4884e5d87b22a92725c177065138761a58bf29bd31d3c6f44de38cde19dc25a8655009608426ecc01d04f1374e3a886b70d3136be1008ea29b1f0c1c182891e9b031c4c3f14be183322f826b8c1a303362e2a6afc1410705346677080d29a1b21ec4394d0787420bac20f4d058392190267ed0751116327a67cc969172e3012677c56f0ad606247254ceb869e3a12672c98b155d337e07b808499b31e246128c1099a740cc30b4cc984c21b4a662cc85184a447265dc22b04b532861f78c8f91ae262c3dd4c8d8dea297a635c2a706f9315688e8c3f984a3e4a61ccc5d0f1130ce5298a51071e3d9260cc58f0b0a05b40a54bf180ca172a5f0c0b702952eae1ec8ffa975300b40098ea6974f29645428a73022e28da5bbc6f314b12da62d3859d14f528a616e8256944b13b42654a21943a163c2c2816d09e6172a50ec51509d214e24cbc0cf132d07460e781d102de30ca50ccccb0e6e11f423d88b515492846201840714ee0e245354a0d85b21c62502c0ed019e06cc5708cc702151f4607680cf15c222b44598b63179e224c2a185910fa128060168015002e004c4ad49cd88d612c24cdc04b04bd1dce0f88a9e8ecb0b5c02dc02d00b51c5e11c87728e2b1ebc3b24075861601d234fc02d02d201aa34dc69f0d35171e38a808f0e2d170e2e180670b8d243676c8ec08ee71ebc3b9481d8d522e9a3b6c03b20ad1d96185877280eb1ebc03a46d9812e3ed2330c9bd1e610c6e22a8ebe861b191c6754129813631aa075c03b20bd02ee32c8ea081471df487e40a18e9e1d9204fc02d002a004c00b8916813b148c35a8696812700b400a8013002e007a041cc5500fd02060168711162e017434e407f805a004c00b8015136d01760168be080b7005436c405997ba2a5a016c05b0cc2016435186bb0d7e1ac45108a05143a0bb454e896f12a2206c016821d048e07c433a846b093e04a202cc059144a016c2098083010201fc02e8ffd01d6286433080a1013e027418d8a2101761d744b4896f12ce25c44b98b63114625445aa8ab5182624ac40f8c3f1ee220740808cb5014611ac24685450a82030c2c885a50eda19c436d8ce31452024c186890d0c1a18442a880e3023e0d4c12c82130666106439a87310d4a1bc4683490d80b603ac50c8e0719b21092049c083010201fc02e8ffd00b603ac50c875d12ce2ad465a896911463dc44b8892b182625bc4a889cd01420274049899b061e0e6c6698f49140a0964109833307c2105c7038aa88edb020c040807f00ba3ff40f8866d19f20c3a051c083010201fc02e8ffd00b60c6c51080eb14321d744b38ab5196a25a44518f7112e6207c6098bc10cc22734051809d0126266c339866f095e07c436d8477061e1db42a6839b0b4a3d242eb860d19b22aa41f08422903b017418d8a010106020403f8ffd14421d744b488a30cc2033c49a81f10ce611ac84940bb86362884041808100fe01747fe8059144a028c04e84b508d61d744b48b63103a02ec07e8dae903b028c04e84b5010644f2094c05b0106020403f805d1ffa28843ae896908260d4c849812922190c6e02d805d0cc2028c04e831b03e219c440e8a010abe04a4259834f08ee2814176890d143a1a9c01689311a2d243640e8a0100ba157c094834f0cc20c6c0f8867101d6016c02c8a250106020403f84130ea22cdc3f287950f3e103c039871b141a0c7434c481d8cc20c6c0f8867308d6020c040807f00ba3ff402d80eb1432033c0d980ed0a8a18be085842790ba241a18dc0eb1432016c02c8a250106020403f805d1ffa0c6c50080cf036624d440e88a68637109c4c6894f01d6286402e855f0252) (ReplayFast.packedGroup 6 0x47de38d807e886b2a548fb8a4a857f0f5c23586a3057e127c24d843496a32d44561522594d62a5c526871714b94836205816f08021dfc8f5865d08d61a8c912920d0ea61d3c3ea87c50b0a37c428a849f0d7e18e48e291df0eb225a44b78b6315e648b6469922b950a481c523522987820cb2912c74b0a7614f4900845f12b600f401f92250d5e1af404f90891e61489623586a31fda4894913c5f32387470c83452258cd611ac351858723b2052c0b58167065a127c24d81210c764792906c77f23d611ac90685fb0fae17cc00b8013140201fc83489170b4e488e3239211a0761502205d211081548861b38a68a43f0ab4035521b9fc22682908c6bb24221f5432e91eb0bf617cc6f8877f0f961e940b7846b0d46486c3a6858d017a4864204521d99f628ba90dc53b0a7a254e4ad89532386252290cc471010d485e54692158c8e3b1c5975213965e29ca908c16f0efe484429d853d23fe021420452118b1216140cd8df1241f023c204520d8e9a16242c280bd08bf37c422f8088a4172a3c51d870515c220343dd51eb811a47aa904c34306513d6635b87511eb1481e10e8ac2a40b17ec901c585240314ec29e8088885710ac3d551d9816247628e2d1c5152547fe29d853d010d47f6033806907a147ae0d1819b23f905be0b791eb0caa19ac8fd8015028e068c8fecdf10b0d47ee18282d523f309dc0f751f3880a101c00a4807965e201c6f051eb8cba05bc251849f08d61a8c33586b10d7e1aec6f891eaa3e329a45ba8a2ea3d70f5c8f591f10b9a068c00a805d05a207bc3a58745060216340b581670f5647cc8fa87b7131a2f043ad8a4b14d247de38b8a5aa3eb293c5488ab9152947ce0d184010be60d4c5a191e523bd47c62c3813b002a017416881ef0e961d142c251ef8eb62a528f5d1eb23db068c0cd85878b0e1d0c2c551eb802a01748f582d10e8a07ba8f5c019002a01740a582d10b1a1d2c0f751e9811a023c20851d982d2052a1b7c7530d4207b43a6416f86de023c046846b0d46195433591d9096e148428a851f1fa2127c25186b10d7e05bc20844358c7210d431d416f82de18e43f78408a3b729245338a7320062962823ca8d149629d454982ed0de6411a42dc9cb0eb105be8ed885b0811037e092812702de037a8f3ca8514ce29cc52c900d146d476e3bf8019081203fc11a91df23b61d2c39f83010b121f646ff8431024a47968e2875912d22d8c8f1cda123c32be42a251db83de09848ed51df9526293454791dd8de623ca8edd1c50eb225a44a18da1150a191c36e86d6a04b409452351d986de023404784110cd619541b7808f011a00643bf85fb23aa16140a5874b00ca1ac435f91d784f646aa8eac77f0bf6162a8e9c08f011a103a8e8ca95152e470c54551cf868a0c9a8e6ca970bb22a228e5c5d91509470632c8b1286df1aec1b751b1952229cc5428a49146e338c7858de6a35708d40f7436f86de1e0c1eb846b0d4646ac2f891b90d620afa8d5c36f07ae11ac35191b1093e123c24d86b1238246ac15fd1cb152e2a4c15f8a88a39747143ac896912ce2d8c5aa91c723931ed45f48b08a38f234c54551c59b422a1a8e1c5a71b3d47062e38528a37f07bc35f8234a35718e431d8435235546f62ec8a86a377263c4a886f50e5d46e63d587a5076a1ffa8d9c327065a0d0c06e436f8bf646c435d836ea3631e0c8d884c5227146c63c1858b06e21eaa1b7c66b0caa17ec1828783011e0dbc5f386bf046a07bc1bc858b0b121484875436f8cd619542fd83ff060a023c1eb86a31002127c24d86b10d7e11d431d8235034e07bc1b7827500d605bc0e2832d236246cc8dbca93151e2ae452651b3a36646d65469089149546ce3ad897112e62f3c40f91851462033c6bb51b194a6296c51f82ed183a108a8d7caad235b1e242d38a7097cf1d4c5f351ab898a41963c186bb22721fea7abd06518b60fd47ab51a995e20cca6afcfef1abd06660cc80b701fd469e547859d14f92b9629e8ae49b470fac6d1503d841a0cf419749658fea40f44b242e7802a0b9a8d2c4f109ee190a0a8c2ff02a1468e712832ca34301ac1e08d0c83ff07fc65d519f8e9a0c041818042a33b1d24195519b8ca21a5c35086b3046146662358d8ca32f082419751958fbe1f8c3bc8800a327194435986989dbb04b476e519185aa08c289ec6512279463e3558a46a31b275c1b3518b90b646263d483c91741461e35c90cf8e22433a831c0cf14c2418c53b5185873e10828aed15d12e10b9e00980171259018e03182e704992b2e1308acaa30721d4417518185da388a8bfc6ab149145f641b882300912f2e3558bcb1bcd2e561c78ffb172a23328a3c25d04b60a8417c463585420bda0a7c125023e059c0e7814f0c6a451a5f2ca91149e363452f435d83ae0ae4142835c8c332f9430c4e2586060c044964d5785920bda3ccc4fb0f321fcc6ab8447088605cc1a6806b053e0e041be8e2503220c1c2db814c9aaf13ec3cc82a500d605b46ef837f058e355a8bdc34b0886111417a817300d53b0e3858ec2a137100c3ed49af935e1d62686c0db06512e262ec85a7192a1e343ae896712e22d544958b8917d10f0e2ce856e87830f0c1e0806a8d030e7c008841f061e024411d835d844e34340fd400d87ca1a04324800c856f0e7c467897f131a426c2108aad18fe))) (q (q (ReplayFast.packedGroup 6 0x29b483c8a90a56b476c959c3d914e502ee35d80baa52f4a5c54752b1865a0c9c1a380dca1771d2c2c68ed31ba92cee3a7877f0fd642ea05dc6a301761ac435f8b3b25624ab454a4b3b81764acc35f86b10b2211ac3519247256a29a45468a4b14ea4aec59d88ac987f30fc4444c2b985625a295dc21d1bf14ae63c6924314a231fc5304be1a4862f8452852b78606252295ac5911b3d4ace05d846b0d464ac4549859119054ac62c8846b1b3d4abe7c98f890f6543e60af8424817702ec35186b10d7e4aac87c92ad94d20fbc40350f98d621afc95586f50d461d644b7896715e62d5455790f8a5572a5454891dd149d4aa653585a714c94a9e53383df14e546f68de8a94a54b29b454b8c0514f14a866028a74832317d40c88586a3a347143ac91d112de259c37a928595e62d54670922a8323064431f515585e20ab2823c5d914c93d960b58dd4817719740b7877f0176491c3d287ab1546455482391f102d637543a687c30b0a13ac00287530d46127c25186bf1ec947c63bf85890b1a17ec6f84f65870e3d940b591d90332073c09091f125421d845ba8973145628c440f8fbaa2ab1dfc05d87a50f56491c32e816f0e7a14f48aa8abd235617ec3e3848f00fe4a12951ccfb146d4a161c3849f09461afc23a8005250a29a4950ca4b151a3b4453a528581fe3d941a980df16ea4a0651b9089145548b68688a84a3571dfc3f1928d0b1545560b79046851f1ccc147872c817705bc82380baa23329cc88c8a48a08f17f4045808d0efe37c42c2873d22a92f861cf8a6084ff2ce44d440bb8efe19ac32e816f017617cc13f873d0a7a1f743f187ef24522f842c585210d621afc0498f311d42027c83b8a0097c3052c0b3849f093618ea13fc0bb0be61dfc33586a30d6216248ec849f0946126c35f92810c761fbc0b381cb17c2375409291df06a60cb41c38e7d208d02ee0b7827f0a7a1d2c39e866b0cba11ac35191ab0bf6123c8e2843f0eb200544b4896f1d4602ec5b18af30d7e48b48ef51ab8a7a1d2c39e877f0cd619743f1928d0b16052c03286b10d7e48a438c827b2356481292acac3150948a63a58ea323fd487e76c8a1684ff1ac43bf816f08d61a8c8e2875912de2bcc13f873f25221afc92a91df23cb169c915443f8bf6487c4ad427f82de4a8423591c50d461d644b8892b12de2bcc4b48b970d621dfc335865d0e9a127c25186bf08ea477c9158c03070e4a146f892a5011e17ec11a858923b2066491492a300d6052c00c827f055a10fc09091e4a54737c40478065027e09ec0f7845ea50b0e1c3bf85850b1a4a142e687c3033248a495181a70b4e185a951c44502420d5a950c46b238a1a8c3ac8969172e1ac43bf8801254a16142c685fb25421cfc05e87db0e32021c35f830123be30cc36e91aea54311ac8e286a30eb225a45cb877f0cd64a8c24f84a30d7e4a848ef52a59be24a342fd87dea54316349428199065a0d4c09292a0a5470e1c35f8c0323bd4a863ac89691d762e9a94fd1f114a14a7640488ba936f216c0b18d9e80ff01fc05d89b6a537089494cc0f30ed92bf657e875a815f02bc01f52978b4e2a1294ac6fb252727e4533527b94ba32b451d4145a4f6051404252918fc64a342c2528f8ff618fc0c881caa51b14846f8528b87ca2982944c39506d14a162c292850b194a1e8ec832ca50b06748ec528387de29aa940c49f093618e293fc23304fa0b6a93eca6b07be29da93dc013029549e65358a7707b246da93bc341065149d616882cb055949ce207923d834648f2938cae11475489e17f9226a4df4994549526d9b3e3fb2935c19f1751201e54a8a4b100e2a32934d1df1b3e4992933cdcf24cb292c5468a7514b61b7437980f0a4c709d4930cd9f129130ce6198a5c98cf1fcc633525f94be497663e8a3ca4b701cc53652599516297c53c8c4f1479495e2dc806aa4ab17cc929cd9f2389487e043921e887710ec1e080dd067e0c9a911d223151949460bb81790659493e0768a2ea49b0f0481e524985b21f620b7c66b0cba05bc35186b10d7e4922925c42f08621902924cfd10b2211ac6cf91b4a48f1dfc3f48c669a0b1fbc6825241a4820b82922c45f0b1d490e1ca838f14a549064048bc10eb6292c56f8a8ca47f29ac53b8a8f1da2293291ec08d033637c42c7523b9b3e2a4a91cc16d0336052a913cfef0659487e0098fed002e489a15fc19b010a14f42c4416f857e1e0c0b791eb8f56312e1de83bf08ea01aa0b7c6bb02dd10ae4968915100e245a0b7c16f0cd60afc90f91eb07ae1a8c21592390b9a470c2388949189624b291cc78315ca48dc39e853b2402252449680430eb2259c5aa87b5165e1bc48cd809ea46f1e0c572845f0b0910ae1ff842aa43f1e0c04782d1059647fc6f88d150b1a021c1b8814108e6487a8e1c0130a3e34563c1853d1a2910ae8f5846b080a10ac2fd85f31bea005c8e18a00885710143c191eb07ae11ac572845f240a16142c3809314023fb43a583710eb225a44b3897310b6228c55a881f01860cb47fe839f06663aec205c0210d010afe20582bf0ef610ac3d2523594d22a4c7f58a5a857f1aec15f5233951e37845265231949e4224548522fa41a1c5490bca6721122902906ca3f2112296215fd20d08160f5c35182bf0b9a1ac435f91f51896485a15fc6b1057d43e653390f91481) (ReplayFast.packedGroup 6 0x23cc48b52f98d46164492b875912d2259c5cb8b5517f635348e640eb8d7e03aa97bd2eb0da14bd629d92f38b1216140a084c700d54bc636e8d4d0daa4bae2c884b70b0903ae37a86a3111a03ac32287470e92388c0a49265070a0dfc2e68261070e2fec4c68bc10eb635ec5494e239c46415a932c14915ca41ec1bf858f24ae05e427685ca9c4719543298645122e207448a40eb8d46223421f80eb028e19d44ca857b060a0e12446c6f516b64ba2075d2eb0d4610fc9328211060a07544ca86f506b60df41c392f1143e2a345258a9318061b74323897f12f2388c6bd880516aa0ba41718271093e2fec3da888d01d54bc61c391df0d46405a932c9950dea171c03482a1054e08149768a9324ca4ba4581837d02921d2c4a4848125df08cc16d8016a5db2d6c1be874b060e08cc3ad82db12de2bcc2408f311bc2027a240c48101114bae21f8674a5d30f5c40344a58c7e129431e457b932a15ec10851a1867e46827f6c0131fd94b9e3a58384a5cb377c2e552578b6a495a635cc6b042149b62648088a4d3132400b526782920dfa5f8c06917e12b663ad896717822d5456c52458b1e13b47f7923b9ab20e0c1688278a427415c3a686750a76081c4a44ad9a4261ed47de8b2f143627bc4de82b7151d1a7e5468a4b14ea296c84f8b2e8cbb0a9c1ea457b854e0e0224fc30d1519123e29d8017028e163a21fc6b1007d02ee53a839f14b500fe01f8471017505be1f79084807f1aec0b7803f093e2b3c2948783087e46fc2bf848e8a531e0c3a5857d20f5123e2bd8471093e1e0c21f816f0b1e0524247873f060a1f8c044849b810e1c62247c49b091e00fc56783bd0f06197421f84f70b2205bc56c837d0a5209cc922449f8af610fc01f84f702de11ac351849f093611c435f869f0b2249a492991530f0616e403590dd0fde34141be83570532110a2bdc6bb0af545568448a468cd73fbc17f92b08af71e0c335843f007e13dc2c8816f24762b3c2de85b7077a39643ff9155091e126c2e3857b248b11c43c1846b0d46258c936523b8f0610fc01f84f702de48ec035814102f20dfc3a58305060e491291dc783087e00fc0b7848f0936171c91d857b8a5215ec2bf91bea47705bc01f84710d3e1afc03287830cd610fc27b859108d61a8c4b1923b24ce4554936d26d028e4b8404252e385460b6a968d22705fe0a6c968526187b229aa8dfc58f25c241ec183845e9b7f295c5b28a3498c72a445278a7914da481c57a92ba9607454c1c045778fe6318a21fc6bb087d15ce1de8b02887f11c401f85790aee15cc27b859102de11ac35180bb21b610fc56791bf25c20c1c930443f89ee15e486d85770ae6173423586a3237e1ac418383051b7e021421f52e1860a09d41c252df8a4e1c6a96ec5f10bea005a96dc2ff0e9945568a9915500d54b6655e9286a2df1d4c8b752d799f628d296ac39514b54b4e3ad896716aa371496487b6a5a33fbc1be52cf8b9a2ba28aac27322a900fe238803ea59b0f9453a52c98e0a247a8e8c74f0fb946fe32e874c807f1aec01f4dbf929236fc48b403f81761e0c01f865d23a20c143a686b1237e1d52946c7830b0a1624275814100d546fe05d8783007e19748e883050e9a19ac358816f08d61a8c8f88147237e16142fd85f30f8647e400a87a51c8a08a41c391c5202e477a8dfd1f102821974182866b09d637c4035808f04ea46fa8e8c0bb007e48dc7ae8d1512921ac448b85cd0d4647446dfcdbf1259474601f80bb246e1e0c23586a323e217f40a4814108ea10fc8e8806aa4c7051c1c251d1877a1eaa8ddd1bb17f51a8629185270d4146c6182865923f208bc00a51ab84ea07ba89cc73f060a440a88dd11b152100fe35d803ea237247c8d84d7b8dba35ec6015103810e022404291f6807f127c01f482b92d225bc5cb894312a220aa564cd2315914196813883a92a71bd454b491f87ca29ca01fc6b1007d18be076862e9057300c6a686dd02ca1cbc36986d5051a1934415491b92861b4a2c0ca7309470e7c601443d8e961d1c964403f81761e0c23a91390a7a02ec0b7846b0d461afc23a84a3087a00fc4a480c310b5128e29e846b12a611ac8e8874b0e7a1e0c25185810b060dfc88d838489471d2c39e87830fba261c400928d0b16050403583b1220500fe35f84a30a7a1a7c23586a3087a252448f803f10b6033c48d812103920d4c06f443d88ea1afc3a5866b0cba1a7c05d878302de1a8c931843d0be217d42c18b0b002910f624d874b01761e0c0b7863b0c72419421e81c72355498e3a5873d0f0617cc3ee87e30fde4a342c5814100d609d41be81ef070e084c9318a93151e2d465a88a9ca4c7499480bc75b202e25a28d5d10300d51a7e05d82ff0f0605bc23586a32356164427b8fef0cd61aec1be8d59065a0524931869ea5970cb408d8326a593005411491f8a58f160c1c252c3828e17d42c351ab8d764b0a88dc37504ee46ac8ea911aa58b47fc13c52c38d624b0a8fcd1f90029446e2fe8014a0c30bfc1d7906122354b0e05d816f2586345433582ff0f061afc23a8fef244e0df46ac869f04ea252448a91dd122d4b0e17f878309d63fbc335837d1ab2489c0a4869f04ea117a4f6c08f13d942ee3a290baa0f341e454b52c19aba3532787c71514b23c3c51f52bf87de206640c8aaea57b29246818a72a0f3)) (q (ReplayFast.packedGroup 6 0x15328f2c75b12d225bc5cb8af323ca3532479c8f30de6299a32fc7490cbe0c9a637c64718dd4bde97b8788a64b059c67f532388f62bea990c63716854c7e0ca819f024d4c76200840314014c6e17a8440a633019c27d8cfea62f322c52e5315a5762a32989c77f080e02148ddc53d23754c4695d8a3ea61f13b42c752878e8e197c9438588a61b4c1c51c530b898a161234fc3d70d3d4c2653b8a8914764c1e0d98d76a60b490c3c553038e7e0ca2980c4030bfa1f7a97fcab914854bee4868550989331244a252f9830206da979c8091a6d4bbe41488e0a5db0f8c55252e999c629c2966c5d921fd4b263fa8cf4923b131426384888b67015c48e85b286db1bec1b68a9ca55b0f9415b49a394ee268c53552ab8b6a14dc31c51ab860a46aa8dbc1410b1a147c8db4f5583463d528dbd1b706fd4a3e168837ea50b12dc2c34cff8b0a33fc2c5526f84e60df2834c01720d149b600c80dca4cf0e2420f52658136025c30e524594a23e4c529521386920724225520594ce22245394d5f85fe357c03551f5800a1ea28ddc30724c925d61f38974a36f0fec1fe8feca35f025c04c8422a303004c7985037800a1eaa2bac973103e25a45cb83a30aea1e32792c4e30f1139861d38f2492eb434c4ba4b518f062d42664c5b11c7a1e32286c167039503ae35f92ab01d61e0c3518cc901d61afc35187830a1903ae07586bf255538b6480894e900f1afc52540eb81d61a8c4038cc98d7e4ab2403c0eb1c5910ee04685f508cd03ae35f843b01d62e841df85bd02821bd437586db0d46398454686471496201c90383d715b224cc5818943199139863ad896716aa1bd46e28d9b0b9a0f5c7308b8a88771afc21d92aaa04316c42d78c9e9caf0e3c8c0443b8d7e395c351843b2559395e21d8e2d8d461afc2864e2381b60cba6e5c6490d0d143637a88f3206e1d6a186d1110a1a253c402830c91e7299c4798a4095d7228c5cb916b15d62c926ccd1791b32245a446c39506c9086e10d9020807f199c01f469f82564882269c7b725921eca21dc4d301d619a435186bf08761a7c56c8806887710ec377806709de13ec68a906088770ebc17f806900ca0a7c1d888ef08751a7e34f86ef00ce13bc27d84f525561bd471692ab0dea161c72b875912de4a144b3469f85fe0edc14f837d07ae372c95544d381d6199c32d86a309a61afc34f43b1876220ae14f837c8d3f171c36d92ab111a1bd434f86ef09a213bc27d882b0b0a17345fd898d100a2f043ad8a8d240e292a415d1df0ac61d2c8da86f50eb637144b48e23172e250c3c5838702ca310c2f5837d04c246bc503882aa35f0e94827c6d50da6116432384c314363c4234fc06907620a9414f88ef06fa2c0c3a58305028e120411992ed05b63fb2269c0eb0cce196c35f86db06b61a8c26986f50d3e1bbc03384ef09f613d49378dc50b9a161c72b875b1b8a25a45cb91cd1cca35348d7860b14ad395e3fd86390ab64a3a34fc2a5053e0aac34f44d3952a2a5c52784d30eb51a7e2e392ab0d3e223437a8ad907020df40a3830525d9388e4b4896f172e2bcc3c4923295b34b3454a469fa3ea46dc56c869e9a7b05041ea4c77a4da48125adc80906652b9600a82788aff0ddc264858e89fb0ef456740eb8d7e4aac07586a309fa1d242bf90570d7e05245468c7723722b3c974907a8aff1afc27e80eb0d4615fc8dc8acf077a1bd45ad874924ce388a2bfc6f50b6e1e943fa857f0b9a4b4a2bfcae51c4513f635f84fd151a03ac21f8675102a171c351899518ee46e456782a7040a396447787ff0afe252263bca4b0b6e1e943fa8cfd14e913f635f80eb087e19d440a86f50b8e1a8c4ca8d3d040a079456787a523721eac3fa83bf05fa01ac3ad853712ce13f45aa84c518ee2d4269ec675102a265437a85c704220a9c3d58e5911de16dc3ff92fb0aff265410882a711de14ec240857f07fa0fec00b4cfd843a378457a90d496a30c141c282db028e0052477c3071cad20568a8820f159d15fe10882a1132a15ec0a392ee893f3fbc1bf40eb8d4603ac54a8a97093e194c32a892d189a2a4432386dd172e250c6a68d3d0b2212dc68a449f86b62a5424f8a5f087e19d410692aa89a72a4437986470dba2724513896912de2e5c4a1895115e635346018d3d0da63cdc344816509ae33f224fca910de6191c36e89c9144e1a8c24f8b97128635346018d231a7a1b4c0b284d71066223c83a8b50893f1a8c62640eb8d46158c37a80eb0afe191440a85cd17f626344c5898f100a250c4a8904f138227cc5468a9320ae127c6dc86dd014a1b44369872d0a02134c22a84c303ba23ba827c5cd0dea413a40ac74705fe1bd440a8a9320ae1b749328ae507ae1644613cc270f69205617f86f50d461afc3a3875b12ce2d543da83d724ca388a2bfc0eb0dea0d6c21f86a30ac619d4106857f0b9a2fec4c6898b131e20145e0894312a235845468a4b1526127c10b86dd0c8e46ec36886d30e5a2c6c28084d308aa20522bfc0eb087e19d4103820f05fe1a8c97c8a930dba15fc39e853d242515fe54992fd12924bcc97e894905fe1644922857f0f1211a44bf8477100a127a97cc6f50d462d6c97c52fd85fe05249228ae4a5f3081c10686f525f214ec29e917911e6245297cc20d040e0bfc932820f0dea4be42c48585028201ac26392fb922a) (ReplayFast.packedGroup 6 0x191c847c6dd02893f3e3bf8a210e8e31d429c851b1ba93cc625984b5211e14946eacfeb0fc535863a79319007e157c3b5933308be1d1c3a5853d0a7638048178089010e007c042838f1da23cc222fc77f0c0600fc99b8fcf1ac21d241818dd500ce01940b686ef08be16127e7c5890b1e2fc427685cb1f9e1bbc0bb83290e920c0c22fc45f0cdd4cde3bf808d116e1f8c0cd923d0b12163c5f884ed0dde132c99ac6530cdd4cce9219331a65a300a997c3d914614cb63cb897ea6570d3c80d53198efe3d927fdcffb178f2f1c66b5317807e4c563a787eb217d3c0e3fb855d1e054c4636e8cc4a6031d3c3f5876ea5e311dc29584aaa47f29dc5448a6b07124bc451d834f247d4bfe5358a5d15124bc61ec8eda9c97163c5f884ed1f9e392c2e552d9822e28ba95ed08125754ad643782b6a50f033c80fd01f056d47f646b88ad1a6d33fe94b8cfe9ac3476c194832b23fa3582942cec71f2549fe450855f247331f451a51db816205a406e51d994f228f408b8a5ea3af317495c4c3f8bb230fa67fca67151e2a448e58c3f14e5162e0b5817108ce162c28a863e93e31dec72c87c50009064667a85b70ef627c45b78b0509ea064467f51b580e6299a8c6c77b0fe216dc67a87a5000a13bc27a819126313ed61548fb5231a0c9a01fc6bb007d463605980dca163253c39950878df62a5a80bd3171475180e32a86029ecb1d3c8e890b10fb13b86523907714e137061808e009ae33b843c44cf19042338a64dc1e5008130de7de8a5e91e730dc2a147c58dd616ec3d247c1916e4c0201fc6bf007e46d232fc6df193d196e801881f0e6d12b6546931515ea481a254c7371092225c4a38d4718de04ac94244a587b229d224dc0f30196421a217c8bb06cd0afe20084031fd905162d38c38816f0e3c88e83d9231900fe217803f016e1d1c0a288b70936053c56784a5202e081c9148718829f1bb41028674828b02dc3a5873d0e8e10bc075920f248e00fc3bf90eb0fc605140e784a9057e2e8433486eb0f3e053c196858708ce036c50e851d09590afe29d87470cea081c15f91ff081112a63a390eb039e1dfc39e87e30e96491c1068feb0cea1bac3cf814f08cd073e567879d041e19d20a2c0eb0efe02dc39e87e307ae10bc92386a30eb2259c4b9881f0d7e05148ed40b7885e03ac923877f0d4602dc37888b70d7e073c5e28b8b0b0a1f0425b84a90f561b6c3b0896912de250c4a886d10c8e4af2254cf650e9a19145b944a581d610bc35f92470d4612920e7c6bf01d61dfc217803f016e22dc92386a3159e16ec37684a5041e0f2c33a8749039d1296479876112ce25cc40f8c5b0c8e4ad213ec3d923b5073e329832d032647642c741458c8e316a05bc42f01d6491c01f877f016e2f145c585850d7e12940e7873b0e7e1f140a7879f02d60f2c002867505fa3cf42628207046609f416d8144829f1eac5d08669029d073e3bf8585096e2e2c09592470d461f8c1eb8d71039e3d943d586db0ec225a44b788b912862544479836b18de2dcc5248a730d9a340a0e7c6a30e9a4a1c1c3876112d225cc45c881f039d12963bf858517162f14923803f0d461d844b489731172207c252873b0e7e1f14254806700ca05ac09d813f05fa1eac334865b0996023c8eb8c768cb7007493f926889532e843d58675054e0f3a252cb8b02561dfc2c292470fc60f5c6b88feb094a1d3405e8dd50612019c64d44a58cb61eac1c381cf86ce29047828a60829f05a419640b7885e03ac923803f0efe2b3c37686bf016e0f2c10786750e761d2432986550cbe1f8c1968359094a035c04240b781d610bc907803f0d7e2b3c37685bd0b76491c351876111e625bc57980b70e7619d40f88cf114e6481c52140b786a600fc075877f0fc63fac29c80b72472163c265801d0ca6370205bc0eb0efe1f8c00d80b7099612242c784ad1bfe066c0a781cf0952048a907c77f0fce16dc57588b725b21cf429e8cf50fba2af49078a0ca5b316dc3f38bc4a41f14842c3449b8a7a14ec900849a82cf059c0e74feb811a483a6b4c47d1a2d1326046801b0992052c2c74d61854e05ac0354cf192ce2ad44b488a3194a4c4452c4aeb8b6e1f9c8758bc4894b49d4204442f8d7e477c67886bf01d61dfc21788b71fd62bac3f78d6112d212945cb873d1ad21f7480b8a0c894b03ac35f842f19e22bac3f7877f11e622dc37886a312d225bc4b88b97128625445e78f291ad216142c484a5096e14840b381c90296006c052921b09961344648903118061b7497881650da231bc1378c9f0c9a27bc55f4aeb91e61bc4351875b12d225bc5758b9712a235bc60184152483434453950178a7a1d2c29092010b0e081c96c4feb8d7e1a8c479875b12d22e5c7f5920c885f33c435f80eb0efe1a8c479842f0e7a43ac3f187ef07ae1d6c575c969172e1b7488e92ff14e510be0758cf10d7e2bac3bf86a3202e1fbc3ef87d926020f5c2178591248110be2c484a523b210a42179302a02f03ac35f88f30efe1a8c3ad8969172e250c6a685910b0a12dc36e911d18de29ca575c6a311e600fc80b873b0eb625a4575920ca02f1dfc3ec87ef2486405a994c5250a4211a4044532794ce1b7463751e590d206da84bc7ef212d33c635186bf23ca477a05bc0b719e2163c2768588895b15842564ff38c92192c65e876d1fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x2a4451e8a790c8e42029a1ca65145e38ee2ec8e3b19c542068408cd6a683299c6b08a6496974cfc7b28ec7155d206613e829d007e2b3c3d0879d10324d041a3820f169619c29a0c819053a09f43ce87a1159e1fc43bd803f041e19c433b87470e92473c193832d009a1dac8ed858f143a37c428e84b2a67f36fc536518d9d8e32126dfc9c913f6289c51e8a5f14f2229c545481984fa2b3c14e879d0fe21fcc705803f103236fc92d8073236a29845208f998d4e33f26dfc34f04164cec33848199c160a7413e879d159e16443f887f3007e3d94039820b0ce2191499f429d84fa064414e458b8d4e36e20c8c77b0b6e463467a87a505560644701858b079d0a76705827d0ef600fc9a087a5178a1ea43a3873d0e960e1c3b88c670f8a27c45d0816b08ce023c900829d1f420d447b2820102de19cc0f7846b042636fc7cc86f510313e6651e8f9914bd4d06705827d0ef600fc2c885bb0b7a319c4f88ba1186a191439d876f0abe4cfe7b2816f11ae316c4c588fd2392150c51e80cf14bd3d965328a6114da1c8c5174e0b84fa1f943bd8e0b1ec94cf65d28310a67329945308a51140a28ba99bc85f026d48fe91f8a5c9c6319bc71884689fff43b4106825f04b60bcc11b4aa5a5762932510d2bb148d09f601f827d154a0d047ff8a20995313bc3374a21807e2a9413e8341262e32a45478a89152e473484387b3131a2c04442880500b22a242a6847b08ee27dc4e2830b19f603cc51d901b0abe1cec39e873f0e7240bc5108a4d09561a9c10b846b157e15042a2884b0b52034a94ec6a7148d32a699b803f04fa2a941a08ca92672299494e933b8e76406a99cd337007e4ce4542929d187a19147635339a4fa4cda876c20721d932a699c8a6714ca32a45175339a6722a148e592a3166630f299cc6fb155e2634442880910de191494e8a3507de03b42a9868306754cde01f827d154a0d0498b91fd15213896106902f0ce611c4712532789ee19ba98bc74f0fda1dc2917d297146e2d966b58bef19152a9613e803f0ac62d943048f03154a29ac54789c51446297451d80ed262e2a5c9418f0107a622b41c8839316c6322c7d2d27b09c216ca5e6cbcd15c12a96552803f1e061fdc2b1932714ce29b45288a2f1d76033c0768fa5245e485442b810b070e0d2c1eb81a708894c9e552803f264e00fc3fb8ff91e1d4c9e3fb92311ff30d2c7fc4aa5807e1fdc5524b6584fa2d945479317152e473477e53178e9e1fb4988ce8d1de342245264b6596ca3bc294ec5a70bb2449494a8ce099d7157c6754ef19de23f3e7e78a669de33bc48fe927d8dea3b6a8fed31915152d9613e803f0e9e1dfc3f691d10fb21dc47468c6d08020d340268719241a146c257846b16ca0e5490b4b65869a2d949404ef1937a27bc94b8a8514b22a442ec8ef09f9f29945368d618bb23bf213ec03f04fa3f3c5358a8f14ee47f498b8a97210e32144c6880919ae4aec51d8a4d0aba0d1c6b08b60a3fb3f3c13e8a7714d629741c48a8f13ee4c5c1ec849b152e268c38b898d13262294437881f061e0244401445f8aba117a7e7c27d262e3f3c8a4ca6714da29841f292149f9f09f498b8fcf14e629e47c48eda9f9f09f498b8fce9fe72e1c1a28d618e7635827e7ce4b1f961bd461f8c849f974cb49524faf8aba0d1c3bb4317819e2c044528cad1f5e0c5a7d2cc0312fe26044bc8b01128e2ebc6568b19264d3b6e61f8aae9c972a4437a93108a1b18fc2868586954b1d3c85f445f869e1dda13ec27d14d62a3c53b845f152e473493e8f93131a2024442854d08f611f451189f7138a2a9222fc45f04fa00fc3a78a8914ee29ac7258caf87b206cc0768cd7116620245e788cf021e379c2118045149a0b746574e4b9c0228ea22fc27d151e29dc54489f7138a29ac2b18a5d08be2a5c8e6927d1f2626344c58ed5110a21bc45c85a900b219243258d4701563e9222fc27d14ee29ac52e8a89144627dc4e2803f0e9e48fc3ba88a708bd33fe7b6841f019633fa453c3890366033c76d8c7d1eda0f741ed88a1114e228c609892b119a381c2128aa905d63d2267fc13705ca3ad222fc55f147509f622f929714e648144c2881f12fe202467f874f14ce09f466b8e01146d09f65398a67174e406c1a7827c9ac31cfc8174c3f9d76262a58ad32d18fd117e22f8b1514ca4aa453685d914c21b7466c4b15807e117c58a8c3f0abe0d1c3ba873b0e7a1cfc39c902f1c9604ac6b08a711516291c1c78e17253a4aea6b0cd611e63169c99688889c97392c2c44d618b4e29e48928c3c987f117c61f8d6114e22a2c32391fc9ac3169c61f932d111229e4654c6470bb234ea58ac45f195229949548a6d2572176458a89789953117c921932d0f164ae42d38a7115160f64323886f1f9530fe51a8a31147a169c61f445f8e9e3584654845f1c030d1c80d445f807e1d3c7e792a90efe28bc076845f0e8e1d2c29e853b1222081c7008673068a432c2358a411e62150410e876b11fa474455a914888bf00fc3a78fcf0efe3d9422f876b21963cc2654cd6114c229441cf8a652552277c50589ad0efe1d3c01f8fcf022e3db451780cb2036157c1a78f311482011435382ed043a092c4bb888307ae0f841f18b2118261f8c7f98ca89ac31dfc3a7803f1ac2302c7e78f3121964cca7d7c1f11f5d2dee5bd92b8a633) (ReplayFast.packedGroup 6 0x303a675c3510eed303e53c92bb149d2fbe675925d174b05bc37d87ba853b0cbc0f085f30b9a0a7454b88d71316421c94187ba853b17cc2e6829d0d761fdc7818ff9072a0c2c38a8ba524bd229e0508776853b0c2c7708c5b12f21b7498241e1865e17342b1829d0c8e27bc54289bd14ce2fbc6338a730712229c54892a71f263f6c4c6898b110a22e45ee854d06ce0d9422b8fd91fea078476648a794ce319c5398a1b137a2a144f7874f114d2fbe3238a670b9a0c2c5478bef181e46d46df922e981f2a3c3a787ed181e48ba5f7ca8f150a299c18585a725722dec696897f00522c044428ecb0a990a76197829d17de299c5428cff1f9f319c5474bef94ce17345398bef1ecb4a145484bef8e9e299c5398a1b137a2a144f78cff151e229e3f288a71f4228da14ec32f053a2fbc7e78bef0b9a3d941858dbf00e53d9646b890b0de62cc476f4bef9eca37a45178c6714d64aa436e8c8b17de1e227b2cde90b9a319c7b28d3b14753d9646b890b19fe4b5a6f4c34d0abe37a258acc8b14790a7619785cd162a0a745308f65265e29b437d8a0b135a0f9487f898d1012221465a8333066a1534112822325314cbe535923f8e9e4cba7b2cb1514d63d942e68a2f0ef61f947cd429d865e0c2c91f80731b7e0a72968c021215536fe2af804b0d82146430281a1032e390214ec30b1b7e1bec14e523f962a4b443a7923f265f1f947d0523f861648fc80d52d1865e2c543bf85cd25a21f9499d8fdf266627fc4e9932f14314cee5188f9b9a023e6c687533387123402968ca8914ee271451189f7114e28ea93fc34f16f13b8653b9285152d2c563c28b150f0a0c2c77087fd00e64b4493f834f265b1af43bb4ee18e9e4b4467f901b069e3b8297ac4f50a712c5653092a916294b46185924318b633fc4509238a4ff0c2c9218c5b19fe49fa91ac47b19950cbe13e8a8d0c8e0cba911c3370d06154a197d223065e48d4948c77b12c948d613e8c5b12f248d2943c2f50416318a91ac30b246948ee4a38848a44709f45468647065e488c13e8a7514d22a34379920f10de2a544c68c84a453156c0df863ca44709f454686472445144628885050e6142ae64f90ab157d488e13e8a7504fa2a4c62d8979094548861ee8d46865f09f4546864704fa29a41978a87151a481e67f8a93248e2a548de8dbaa3f303442a1432f84fa29a4185832ea3cf0e7c943482d8e1620b283ec64b20f946de3c191b6a1c340c48705139860e44e23ccc7991ca5470e3c192f4a37f1e0c8dd4c738d4e481a4b2c7f512ca31cc5b751a9866a03d407991a89eff3ca47bf42c581360b12718c6531c6146de1d991b6801b00e40064ecb80763b2a8dcc783237d46363be91b8930f1e044c34b5d88fa2d7289cc74922711e8e17f923a86df19641b747998f461e627edc5a91fb541ce17f90728e2f0c2c38b42218c9608820e7c1cf13e112069008480891f1e0c247516180d24b428a8c30523f13afe00e8ebe93b3164c4ec40818ea6020284bc5f9212d357e3c18d5e98ef1dfc63b45738efa15ca846d1c3224d40de32891609b5f19546d74f3d8ef63cf26c0c7531b0105be1ad816e829f19540a74aeb8be62baa3e2c77b0f8923be3c188ee98cf1dec6334f458e8e48a2705c77d22a110de26a84369b1f1d4c8464d4985fe363a016c2ab005933fe2d38c5d1ad5318e1a4899a9787322c7a2861296973be4237489781a216a42a144a5812e0264212432f894a0cba40cc0d10b523db234fc5db0c1b06b430b42218dfe088434444a98dfa2aa2252c27d14b62a343238c5b114221bc45d8a750712158c44b877b061e07c430686db174216f425284a88c1b09f401f86770ce211ac39d8747244616442c4869f25210cbe13e881904fa0cbc5a5860d24592d2e53b933314e518363068a5914ba0e3c5e18c02865f2a1c1978a5a912f27044f98a8d150e296c53a8a95237a0e241ef8f93131a262c4c8888510de22e44958bdd0c92192c91090ef1fea3f6476647078e0e08945f6481994d229ac9548a6119322942306c32f1732162e8688a8e865f2a34549932d1a910a768c68a710bb22cc213ece0b065e206413e829d0fe21fcc01f860d068e225c37a858b14ce26f44f78a1b150a29cc95391cb155e26344c58991110a22e44958bdd0a9a3dec87780f501e643b48bc8b8b02560d9c1b5838b04da09bc417866108f2202a2c5c03f04fa382c14e87f30fe20cbc30688970dea0d1c40c901b0e761cfc8178b4b14ca29042ec821d0b152d2e557898b12860d1c3bd901b0e761cf42c284b718de1b6c70f9036912f27d41a3889693eb2a4463186a7149d225e99d8e248c1b09f414e87f10fe6382c2b1860d2682158c705829d04fa1fcc3f8860d0dea05bc557898d1316229440488b9112e29cc52c83890e2e0ccc187835d13e9225e14e827d0fe61fc4705856324fa18365488a6d139227ec5138a791516421452f86470712286462d87370bae176c47e88cb112e429465583670c1a33fa197c27d053a1fc4705832f268629b2197ce0b04fa0a743f887f302de4d148e4898d103200fc5a5888510121fc43f991e7065e28da8f3ccd701da2f74538432f8fe628c495d8a2b041a0d141978e798f3e39e4002432f864e0cbc3a591db17152d2e0b793452392264c40f86f523ce191c5a5534794ae28b40768bdca68b)) (q (ReplayFast.packedGroup 6 0x2a5c8e690fe90f308e47108cad019e06cc43c88fd120e2c84609885d1152372c2a38fe1132e0444073804910462afc325868903ae24d243cccad0366033c11c8879121e244c579885d229132b65d98a3c90f32e4c11c9107019e06cc6458cad0b4a21e449c8bcf022202540248d85104a3bbc903cf490c160a3a43cc1b3019e08e46e58d8508de0444470885710f2228c7198c7d126a0e6c0fd5107a59a28f2710d043240e242c487891316c62bcc42e9107022e274c7105207a086481c483885d2419481e821920712722f3c906d0b5220d481e82185471b96388408b81b3195a441c5118e071696215407688db156a41b2710cdcb172628ec71085a711a638cc7e2800aa3af1d3c99551b581c611dc1a7804b0abe390482c84b303a211d40468538833346b423585410a8a16440cc51ad8096416425a851718ea14e26e5c47b1b9536fe4118c9f008e07e4126419981860d3c995804b1b7e157c39e8b8b033204928a4cc8b195a04442d291491b0b0124977846e92ab2afc46d800b169614bc6c28954a2af03cc19b514988f6114c3434c3782820e12006c00d186d44863fe8e50a23f17f420387dca20f28ec0679308a1032e5c3c950438fca3fe672c8fcf8f8a44d2710c6e70a5e16ac3968e210f253f2e1f291c89f27265c82185508c5f06cc34f8f35019a18bc2a14f6585ca1cba27ec7830f4a13f43d34c2598fe30946704e4b8dba2c646374dd99012221465a8333066a4a6c2a64c3787ca4ad2611c7830116051c2c4858f09da3a545f883831bb2132a605c559184512b613e87f70ab2303c906427d84fa17cc8a4827d0be612b461b8c0b14e6392c5474c378fe227c2605c64704fa1734764827d0be63f2a4b6c559181512b652c864714a609f42f98a5f07be173461b8c8e865f0cbc5468647065e12b454a8a69237a3b22256c4ad065e2a34323896c9dcb169c5b18b972242234a759c20d0d7e19cc876902f08e24ada4b6ca87248e423c54944ad865e29a42568a75152a46f45468b5d1f26263440488850a9a11ec1ef8a8d143e27048d44807841a43b459844ad865e2a34323832f14ea0a7452d8a8714d22a344f98a1f095a00fc2e68df5055e25b440344ad94d212b45258eb3210228e2256ca8d0d4e12b2759c20d1b770d0c876804b1663097c12d82c9046d205e0d98cd7198e35da197c29d04fa17341978c671b760d045989297151e2f74548881713164a4a598c32f053a191c59849e5949e28f476f821d01da27926ddcb310c8e2962598cb31150a319c8478a8e96632cc46338d2d04fa17346dd8a89138a288c54b90870f662d744c68885100a016467d854d01ea03cc51d847b15e236fc34486a7149936ee696827d0b9a1aec6dd8a8b1d66169c7008c3924221cec88f4eb39a7628f2696c34117bb1aec98b4b3194ae319c8478a5c865f09f42e6829d16623b944f78a85137a286c5338a7314b20cbc5488f93131a26444c98809110a24ac40f8bdd0a9a3dec877845701e634b452491051f76202c1c5882e865f29642e685fb0bfa027c157832f150a29cc50d89ef252e2a3c902897f13062c04442892b0a861544877869f0c26185c053852d03663aca772c647166130ce854800a966309f42e6829d1662299c5398f65150a29cc533827d0b9a1d3c52c8d27186628dc54787e522ad2cc614e8b3114a229945308a0b135a09f42e68ee514da1bec1f287b9131a22144028bdd19f61534517847d08f636fc57d8a410d4e1a22772ca6104fa17343a78ee5065e4aa2772ca651a5e38045174caf931a22145ee4b31853a2cc413e85cd195e3b945458a71204a22ba772ccaf053a09f4598816f0b9a27d42698b5d131a2644404888512562f742a6921f049211ec8d44ee198e6290a657c29d04fa2cc46578d2d868a09f44f686bb041a43b411b82571a560be419382a50e9241c2657c5cd14be3b1c9224b3184fa17343a785fb0bfa2cc43f28caf14ae45348aa4caf995e45348ab8d2d1c3742245214d2d9a4e27fc4e98a2b1f860abc4b64cff95f62b0a657ca0713b6294c7fe82af12da28fc6938e5114592cc613e85fd0bf61d3c2e68b309867169c62e888896632cc45448a2313ee29dc52e8a01055e25b46198a4c92db1a9c17692bb116222cc404881b15e6224c4678b3512da32c470d4c3395121b045c3855f195e28ea598cb311866380467f4b3196622e1c2af8cff9a76316c51a8a3112f2441a598cb3114ad315688e91ac9663169c8eb432f8fca27c214ec32f03c22a3414e8647151a17cc54a85cd1b750a760f08a8d0c8e07845438a69151a481c0f08a69065e2a3453a89f3143e27042e683d91431078619781e1053a2cc43238a66966317cc598864715221fdc2ac8715181f0d2c9964bef8ab21aec4534b318be6173459887f119ea0e1c3238a91255e1c544c688a518fa2e967288a36966317cc2e68647152229cc54792a718aa1edc4c588b90d922232006c00d21a90a7619781e10be6173414e8a671522235c4c58ba51f9e299c1ca8a9118b625e446b898b143626f44f7916b16621e347308d230f6e13943808ee4974b3e4c539429d865e07842f985cd053a36ec53643cf972e128a14ec32f03c217cc2e6829d18ce1fc43bd85b70f4a1ea4155838706160f3c0b881751749229e453876e974b316c39b88d7114222d44c58bef174a) (ReplayFast.packedGroup 6 0x51c3c192c30c7613a421d44fd8f061fc42db8cf509fa19fc1df913509ea2c1431f8639258615740e541158eea045425a50bd87fe1f7285ad1db0659308e0468c22960713ec377448f8f0602340458147010a123c13c84ed16051e663f98798944329945108a70954b29ac5528a769a7f195469f5043a51e0e0a81dc5a714ed406e25984b109e214e2802c3351e024a2a512ca6514e228d452b838918f91ee694a89f925161ee2496c6bd068a201a48bc05b228d05d62c78a250b1103860ba80e0803f0c1c1828915125a007c7cc89169fc324c46394fcd8cde1eac23991349f3b16f45678ba11cf538866aa84d29ac30aac1ea4d1f9eee1e325eed03b19152b261ff87ed0f331e6433f403180622b241a08bdd0062319c3ab832f1592389c74c8207041e0d0417f83af06521e0c3d181491ac2030c68f91550b4e150c58082e09ac32a3c4e28a97239a288c526895b16ba3584353844d15f636e2564c757065e00c456487ed0e9e0ffc3c187dd0b9a319c7108a59252e343c6f48a369c4300c456487ed0e9e3a348aa803118ce2b243a787ed26324c42564c03118ce2b2468fca8515222a3c94b8cf0959300c46338d1f14ae26e44f58a1715162a2436e8647242a3bf44378c3907ee0fd42f5897f0b5e16c45644d61a26e2ec268fcd6123fa2a5a5bcc34d2035205610691ce8f971e0c88f43259a3e2a42144c5fd262500c61448e21064a1aec32a86530e8e1d5c1978031102a3e743e58b79068e0c840348bf11a2a449c28f84ca96f3195432987470eae0cbc17f8783233a0c9c87980d7076e4bf423a8d750cee13d485e47cb82921d3c17f8783239e0d145bc83b725fa17ec2fe87cb00260e1416382cf04ad3e7632a8653007a0104656834504b50c9671086550e8e1d5c1978031051220541068325195b1954329895b122a007c6568916864b083c3a78757065e0bfc3c1814925fa1e8c2fe83250182380407e4e218eae0cbc0188289102a1d3c17f8783182e1d3429e8d85040e1aec6f14d9980ce36626f1c6710ce613e43358d9980ca1bba6c2c53d0a76256c48a8d99195a007a5d9c5a71a5d0c8617f878325fa052472787a30642030243ccfef0f0601ac0a087a285131d5c1978031102a0bfc3fe88791766446c1448d1f94f22a5c5278cad8dba240e37986a718e624c4681428985fe1ff443c8bb3120629c41f2828897670d1460b873b1a3d240e43c87fd0bb22fec4c68885100a240c39d8d1f068a446c67d8c731455240e2ec8bfb131a221437a88790bb2240c67d8bb3146121e63fe887885132a2c8128a3505124722612c34713c9305e35e8345205d2ece2ec92cd1a5e262c51d8b218d763b924f2c2ff1fde43cc194820f01b601aa4cbc6bb182d240e3fe92970b4e29dc84391cd132e26344428cfb147621e635d8347182d205617f878313e20eec82187250f3a16ec2de8acf102a4ac4879853d029223bc3b4896104e61c9e93986768e4b0eec3c18e0b17421bac37681411abe25848398277081e068c0468466843f19d421f8670806300c43ab832f14b2087c8218a8f150a4a5c539839f0f1a25fc58088d308d62294187886f03e23f3210fca730eae0cbc54886f515222a1410f8a8f252e309210fca910f0617647ed8a1b13de26f496683e5131a263c4c8899316022294404888512a224ac40f8cb506660cd42a68f7b012203cc4178725043e0b94405867d089e1502392ca1b137a20bc2a689ef0cc23cd423c8e070c26202c33e841b004119f62c8841f08460e1c3088c1f0f5500c637980308c5f401454b40318eae0cbc3cb897f131a00c4538862f21c629da317ca712086338c53c40318f2e26344bf803114ae1d5c1978c311516410c2518a88833341ec13c40318eae0cbc01890430f2e25fc3928757065e00c482181990f2e25fc85a8ef08a970d443b840318f2e26342a58797006226344bf8ce1216a2a5a018c1990f2e26343ab832f259a293c353898d259a293c17689fb1392253c49388cf1a061ccc0188a3d13ca06cc305868f227618ba018c94f05da1ccc2958d030db6233c65886bb0f0604042af867d08d611d489a87ab159e00c4140860f0d1e10941ce8f348063253c17687330a5e340c794821d1fb600c42a088fd12062c8455a881b1b9638cc19b8f9d1b7d19f66f1866f0cee12d4153829b029e194c477803c80631b6c49388cf0b2218443d58387006106660cc879712fe1d5c197867d20861c968718a5c8d1f0f8417284228cfb06643cb898d0a972ecc52f419990f21e5c4bf8927119e1d5c197819923ae410c3ab845b1fbe274c4ff8a3b073e169c3c988190d3e1c9439386e90dce184c20f8ac70bae0f84554419990f21e5c4c68199195a116e0d980cf01da35dc7c98855156a304c2a5855283331e5c4c68199120e22a47b88b3911fa304c2a38ab5196a2c8448188790d7a233c6c285d70bb2289c995855f0e7646b4323846b0a961a3c2a9822506622bec554809108b612ec563454b8cfa152c19b4d858d7a15348da855090f31e5c4c6897f129e249c3ab832f10f2475c6c288fd120e2c8455a8c131152372c6708cb51ee2289c4e485470eae0cbc1ad85630c8e2b0c59a8afb044a2bc4418883f10ca04e26c2c757065e1e5c493894f12fe263443c91d703334b3435e932b0abe1cec6c28199152d36163c29120932f))) (q (q (ReplayFast.packedGroup 6 0xbb44bb482b811e023429d92690b090b5e34e869705ae1c6a3b2c01f0cb2195c3a38783224e161491b8043143a3d9a393c4831d7d19ae38d8f588c671bd454545c78f061a6411781eb24c6424a274c783224e161491b8043007a0c8650e84ae84ef1a743b28696846f007c35786510ea20c843fe91bf0ee209dc20684851f4208dc4af81e51bc60d4213bc01f0d5e1d4419087fd0ee246fc32887831f4209dc1a882ff162614ec215c6af0ca21d446f18207220509de19087fd003e1d448df8fa10d5e19448a6827717e22c0c338866f040211c48814277a37e007c35786510f061d44151814721fe09dc1168d3f0b0a1a7423180868643007c35786510f061d44190808d011e10342568485227a146c274842b1ece449c23a8237226a3912274c6511f3a08ac90144ad8a42147434b442b8f0616ec89a831c876f46d4898866e8643007c35786510ea20b4456782a90a5211c489c917685a31e0c1518141174247ac33742a38b0e119c2758ca8803f007c018827d8e9e1fac2ac8ba28467163c0a4837709021d320f0c5211a7e163c0a48481265106ee182878316a20df41c282a31a79007e0188757003e078413e84ad0fee08ca00fc031003e1fdc0dd82338682302a0ddc031003e06ec1fd83fd07ae1fdc2ac8c0f18160b442f8823285b73eb404f42d187f60ff41eb924b0a6a08ce00b80150026460404f86a7085508a63c18bf6837700c400f87f70ab2303c3c186bb1e061dbc026873f037617c42fa91010a6e18ac8a9844706fa0b1c14c8ae4837715643fb86bb0ede1cfc39d8c0f0f064aac8a990db06fa05044ca806b07623f4200fc01f046606ec0188d2b05b636641148fef0dde19ac14f88ee845300c400f81bb04660b6c36d8d2b064a06fc35d83d70f06156426885b50a6e11d427784e90956345420784770452023c39e84890b0a11342e682d085b734ac35d82ff0f060b6c39d87470caa32b4700896d02920c841db820f20861c9a168cd9b131a262c4048885172e38d43c481651d7618ca119c1bb003e1e0c01885590d7634ac2e381bf05a21cec16d88210a6e11d425a804d04660c92410c2ff1fde20ac37742db8ce219bc103820f08ea21e2119c2d10e7a1cec35d878300621564612834700ce01a426885b50a6e11d487682fd21e619bc25582330b0a1b6c23b8d750b9a113496e82db04c21bd43d9898b172e1e2c3c481651286263444288090c5a18ce4de89ef143629cc52483a1220a155c318d023105d18b632386d2887b1a9c68142d18d760bfc3c180311c0225b411480190a7a052483d8320845300c469582ff0f0632b43a68d85040e378a0dfca8f152e29dc7cc8a4c8377007c17f80310ab22e1c39d8c1681c3221467d401f803e0f5c01885590d7634ac07081bb037e117c6cd8591131613a45cb840f011e0b4436e878b070e23bc656862d003a47ec244843d040a0504035853708ea12aa0dfca9114f2297c527839f05da25f20ddca8f152e29348438faa81c300c469586bb003e0f5c2ac86090ac606fc0dd863108be1644274840f01fa0b4413b8229060e052447780e1018113a62fa819509d118c653c8a5f147a0e7c1e9445f9042366a21ec783208623bc182808684ef022c04791ff040210f20ddc9c5152e288c53b8a5d147606ec570839d073622b45b18fa5202d06fe2ac804b069e4c7c207808f037d08d637986a701e106fe2ac86c10096117c1a79321220106ee53b83e52241007e01885590d7634ac0df8633009a33ac00f808f220218c4314912704ed007e31981bf006234ac35d82350376007c87f4633837e00c469586bb0f0618cc04580fd045214f41838149018203848214229845224763298655010d08a6045808f123a021c114820122a12476238866f05521b6c92b91c30b9a247453c8a9714be0e7c88f491d89a6446c4c6898b110a2e5c31b8aad19f628b231bccfb146116062c08a588c6700c40df8d2b0d761e0c0dd90ff0be246fc240823707aa08046cc83750ce6391423a91ab00d51206329865501110f566fb823686eb36646b04237890211c404441bb9a561aec3c185590bea051c8df80fb034a06ec841876f0c6618dc21d92c308ea247425541bf806234ac35d8783046e06fc047827700360c1c0a4904320f60e141ea806724ae132c1ba42778f0632b4316830504ee0df41c28c37028235843384bf7860e2fda316d2191e5906fe2ac86bb1a5606fc11a862c9a5716dc7e7462d8c5a007e2f891bf0f0632b48e7801f236a11c423a866d1a5602228dac6731e5a26548da401f8cde19c42388995003e0df28e7d1cf0ce619bc6cc865ca39f11c423a801f011230dc3388d2ba3561bba61bc783132a30dc32e462d85ce027c8c08f99012506fe2fa8147037e46fc2748cad24ae14a48dc82a8846f1aec3c180310ab2012c22f834f0fe208dc0458b430c5a46fc07f80de846f451c11b82011c8a34ac12f43758f0609dc1ba92c50b1946d6182837c9c6b38d43db4cfda302024c67e809ea35b495c8e1514981da28c289bc783220e4b9c2c450db8e7a1e0c86d85888143028452f512194ba0f4c51d511f94be340451e511b94ee0f949055107a24e09dc13991c3010d43fe0498a0105ce3f0c56b8ffc9f9f1e0c3f88fcf0f5143ce154866f09de01aa335c20f0cd50aa633982a90cdd30c637a8c3089d3) (ReplayFast.packedGroup 6 0x42fe32891689a571ac4634903703ca1ac432890371a5644f20d5c1ab1e6942b62318d74a107138426d8612a047380c3d54fe58cae19640434f599eb2299a7e8c64924692ca61078b289f9f29cc52c8d4714cd3efe32a82050ce13e965d0806b0f560a9c3384f77868640ba7acca731ec62a3a7a2c7530efe368275fc651095a37c43378d9921e53a6632b86590109199e5268d0314ed10fe333843e9d2b37e4538457f8ea6195c2bf4e93845a464a5e3ca89149a29ac5e38a3a9c6b120c255430981660c226f1c1b10841277623189dc9bab0f645e3cbc71bcd36863888dd49b0b17ec2fe80169b070e7c68f4793873e3ddc3c94bab978e2eaa59fc21d167d35863bf85fb17cd3556200916e97471fb43bf85fd08064742589c30316252cee3f8876e8afb335c51d41918fe20642144c4ad08c609da11bc71b0d3503ee00f87510f0602742be808d0bfa101c0a387cb215a2cec3f291bb05120c141bf8237077234f407d4289828e101c2fe808b011a1e0c14481990a760bfc2c4823717e2360a2bec01f0d6a02742be85fb003e1d442e38ba3002610141148651085534f61a38db68b8f1964182801523e61c4c2e34ba3813a15f42fd8783003e1d443288041184609dc5d18017162e117434c8d2b845a3cb2654c713010e120c4ee457d86ee02743c1801f195a15f435a8ca88afb007c3c1809d195a006429e8149224e004c2c78711098a37b42be4cad880a3602654c01f1952196404e8751002a1c440414ca9813a1e0c00f87510ca22fda612c4f30a712fde020857f0cd6360400b457f8e22121c34b4377803e1ad404e8b3b0f06007c2f987eb17ce10148f9801700261d44328804080bb15fc02e83770d3515fe2bf90930d36021c16782288aff4b7c1698229010d027600f865101390b360458085060e06620e9cd550f6502760e982cd0346007c04e808b011a1c6c3a883050afd0b3600f86b503a61e0c00f87510eea47dc335842b059a1d2c96342cd803e1e0c274801f0ea2074c3ba82cc961f0f9453b47758a46149c34b457f8d6a171a04ec01f0d6a15fc04e81d3003e1d4416b89ed003e1e0c04e81d30ea247dc0a381a3090644e40ccc199070915fe00f8751013a074c2fa82cd8cd609dc8fb842b04523f92164c2cd05921a62215c2cf05a61a6204ec01f0ea2074c293809c83a7007c32881d286eb021c042871b0d6a424a0e9c01f03a60dd435a842a89fb2b8451e44ed8a52495a215c7f70afe007a1bac01f0d6a1dd400e8019003e074c276808f011a13f43c18751081a07942078e4508560dd4338497d823a01323bac77512c71ad400f477583a6007c3c184ed2402023c3a8840d095a163c0a48089090e1a5c28d82310ea2156425982530ee913b60e9801f09da19763fb89d08aff1d4485f44ed803e1ad427683050f06007c3a8857f0cba46c404581470e360e0c0f586988cbb0c140f281e70d320ddc1be457f803e1d4427682d703a6156400e801909fa007c21583750ce219bc102865d0916495c0b8863a89db007c35a801f0ea2308c16b8fe504eb1e0c0a48963224d08de74a846700ce3a4a0e9c783003e074c04782750e8e195c32c80890292449c2c784ed046e15f65f885cb04f205e4477423783a61e0c13a8747003e196432b80890292163c89384ed011e023411b913511de39cc729840e84eb074c11b83d7003e15fc13a8b0f0d6a007c047808d0ea2103411581e51d32121404186f10a363d9c235901512fa1ed44c68b0123c649ea13ac57f060a007c3a89177161e2b942be83050f0616ec567913504ea0e0a2bfc1d3011e007c3a8857f0a4212b428e8f588aff08dc0e99201003e1d442bf87830b0a163c5f88141029201ac0448473090e11a2587c23723a6074a2bfd2010f062fdc8bb857f0111074e60581d292c74c3c4b141d3803e1ad411b8b0f03a6007c3a8866b07fa1ff43b7837705ae1a6424681e518d12c3e11b801f0ea22c3c1fe83fb23ed2c3e00f86b503a608dc00f87510cd60b5c5878c238a7614f40204b0f828e1e0c00f8ba31846163c23191388cd709dc02e8b0f0d31074e00f8651003e1ad411b801f06ee1d4434c805d028e074a1bbc2d90e35074e00f823703a60c143c181eb070644d42dd82a283a71d445fb81d30a76440a0e9c75117ee074c3c1917706ee163c88184630cd60b6416a8fbe97ef14f4183917683a71e0c3a880410a7645dc1bb858f08c60b5a07dc0fb03a60692020c04100861a72274c305238108de3c1801f046e1e6460584e9184a2fda61bc4851ecd30960478bf10ea21abc2068b030ce219bc0f284f704f24b92605c651003d2fde274801f17ee1ad4182801f0f061d442e3871b05a60e142be91c097ef007c11b8799237e1d4488186b50ea2120c16b4ba385fe2c4a3b2c7f3173913a611b8783003e1d4489384e9174620ac88187831056449c00f87510d5e103464d8e450ce611d48a944e9803e1d1c32b86590eca1adc2744ba3803e2e8c29d8751224e440c11b8ae50e961e0c357842b0546171c5bc81410e363d14169820506fa01ac1c384750cde1b6c5fb8a8b14be2a5c51e80cf19d12fde5fb8c0312fe25e4452888516aa2fec2ec9239268d2fde8e68a3b1a0229725d1d1270f06007c3a88585174644e48e0910297471d4423186af05ad2b963f9867e92fb2a2c6d08a9690f3)) (q (ReplayFast.packedGroup 6 0x11ec78c4d8581722cae3bf87531b021c4c16a903686c70e2c20f828306c517f68d78a09158e0e2c20f45fb87162b1a05cc5fd0bf602e400a8d850026010c595801f0f871d3c36cc6af0f85088654e86a512d225bc4b389711b3e2d8c5798c1312563bbc84185430aa2153467d8fe30c2e03d423e815b0db208840054b2b817217ec2fe8b2b013e37d46c285fd0bf6004c00a86a5153a25bc57988ed119217344b38c1322712bc65788ac2965702e42fd85fd1b0a21363a9882180260054021805b1655171e2d3896912ce25c45e08b63182624ac70a85430a9a15442a386130c2e140c2e3457380762a1423e847b1cb902e63bf80b90ae6007c3f68d548ae702e42e6856310422134546832f0ae621e65498a87238a1b74871897f130222144a3854d18de11f458c484d9042173442688791b771a9468aca85151e33fe64a90e290f31d644b4896f12ce25c45798c13125615442a6921f10f132a68718a8e90f32d8c5c98b9710f2438c547864719fe2a3a426d247017115ce3f48401076a15cc74e48218172363c3a985fd0bf617344268a8715261b742d3878912fe2214410484d8eba1d4c2fe85fb0b9a259c60988218a9a11dc35887c38ca209da2e3c18102061b62190c57914d1078e6938a2a8173078c00f87130e9e17f42fd877f0d5e194477d83210cd61a648b7822d045e1f9479691ff092212343a68ca908ea456c05c80bd01660d448f8812102e6172a2c1cf351bd50c8600f87130e9e0c820f1c5fd0efe078c2e3884d151a0cbc20285831b761a8c3538d1514961cec3e1820d0ce219cc7fc8475104136ee3bf85c7109a0cbc2028583151a2a1c0f185fd0b9a34ac5cb8d150f863fe48718a929a2b0bfc3bf874d1a2a415a426c5c703c6173442686a30d4a1aac5248d75841a1d744b38c131b764a8a426c5c703c60abc2e6875912e224ac90f8d750c8e21326bac5c70b9a1d644b8892b243e078c157899a9a2b05241148961100243f24cdc75912ce304c2a6855112d22d8c5c9896f15e633fc426c75912e224ac4b38c1312de25441858a8514e64a8c877884d0a5a1bdc837873314920b7410686bf0686266a426c75912ce304c2a880f301ea33ec2a3854d155220ec42688e701a611fc777885a99ff2cd423d8cfe8b8f171c0f14aa79d2a29922e3c7130ea60c862fe85fb0efe194481b86b1045e09dc8ff8483233d078e2e38aa7150e296c53a8a8d0c8e078c8478a8d0d4e292c351877f065e10142c18a7514b62a1c54985730642012c22d8a3886430cbc3bf8ff90f8634fc2fd832108e2194c7e692f5174212bc0a090ad0b190c861978d751292052468a91f10641078e54686f30c8e173450f89f313820abc6e48d2b16c6078c2a8890f1226254457988b5158624ee23d847d20da088c65a88db0eda2d2c7c841e396c61bcc3238dc908f611f450f89f313820abc57d80f501e62b0c3b68aa9127224ec40288dd125622d44a78b4b03c615041328f489a571bcc3238dc908f611f450f89c1121624cc67f855083c711f45b18fdb196a03cc3b68aa903c607dc7a48ac7185342a43094aa78b8e2a9c6148a990d4a1aac4de89ef14e6299c1c4875d12d225cc46b88a3103e1934327830f0622032c55f887303f60f640484c29954e171c91685cd0eb225a44b7896712e22d8c45c8af3182624ac5c9854d0aa2151c90f8c2916ee29646e58bed08fa2bea614c8970b9a304c2a885631a5629cc533838918b62bf422b864f0196202c4318ff507b23f3a553c5cd0b8e1dfc202858318521a8c54c86a5137a286c4f78a8514e61d747ed896912de259c4b8897316c62e5c4518951156a304c495881f0b0215342a88a8f01c615cc7fc87c31a7e45cc553852d0dee381c30985a501e645dc04883330cfa327c20d8021157d45de20b8419061e1cc40f886db23d619da614c5c70b9a1d644b7896712e22bcc609892b243e45dc4d48b7714b2372c6148bed1e3311f478c4aa7889a113c55351778b8e17343ac89711256487c4b38c1312de2bcc4b48b63172615342a8887922ee46ae6958a72a2ef1d644b48b6312ce304c2e685510a9a2e4c4b8892b243e25bc5798d2b0eb225a45cb84a316c6225c4b38c130b9a15442a68547172625c4495921f12e6207c4b7895111461dfc2028583151e3fe43e1917322ee14b437b8e0708f2184c399828f0836169496851778eb225a44b38c130aa225cc40f897112562ad44b7895111462d8c8b9852d0dee381c3998419066545ce071854d0a8e2e4c1578d3f22e611fc2268eef154f021c2a28149060e2a9a8b9c8e511d2210434f818b01223d2243cca8510f2495289cc54d0aa234ae561887988fa4c8a2e3c7530e26171c6958a5b14d229d41c49037042608b452583d910f134ae2e387130ea617f42fd85cd0efe1ac481b8651042608b4117827706a61d748ff8ca912ce2ad46098d2b0e9a124424680b301720ccc092921d07b218da585c6f720dd171e3bf84050b061d4c2fe85fb0d62171c6548307217d15e678f875c8ae72b3c2bc85728b071d2c2c18b0b23fd118e231858ea263012c12c51218d7e45ca40bc0c3102d447e35886510551118e28e846302e931161a48c448297019c26380850295446e202926e93d31dfc88389e891df082c35f82a90cee1954329802d053e23bc4ad4b3f967e31ca87fd1dd2301) (ReplayFast.packedGroup 6 0x225c554883b10fe0bec2c18a490c6246541eb83330122089c7a48f350042187420d87348b0725742c146318e7a1cec35f8f9d224e162426cc3d502822e8217dc6c316e50b465c98719055a00540098017013e3ff447686f30c8e345c6e58ac3166a089416842ad8efe0ab2168cafb12750ab60a384070fc61cf486d85bb0b1107f692381fc84f70e241ed826d176a400a11fd1af0712271c6a3926718b62bf405482e50c9a193c55541fd8c620b445348a7507b22a1c50f89f30efe02e411487531b422fdc11f830b13e23a7417d8a4b05da07f413d894f129a255c40488b9103e37e419a841f0846084c0718387034e3f343e481a5025604ec1b58ba104c21eac567820f055909ee534865109b21ac434e8483233e1d2c611820703de19c4376827a89b3292c17683d9042608c40f681e5066622b44048b63119e107c6f3867d070e28e419680c301b6346c2a441fd85da0f643bf80b904522fdc0be86f10df21bdc7e6883b042608c441388750666075445888091036233c20f8de7071607f426c423f94d229d41ec8a1f13e627040be8a5b1e2e0e24525881909360bb4801865b12ee43dc5ef88d10c9a193c13386cd047e254455f8bea8c631dfc05c822905a21d4c6d08bf702fa1d744b7896712e2254455a892b16a230ec4f189b114e2283c62d864d0c9e26dc1998335042603cc7e6880b157e1bc43188e9d14861aac10c8fd710762fac29685d70b52184a318cf170c62086452149b78eba259c62d864f0c9a283c4d889e3182625bc4a8817d0ea61dfc1eb83eb0fc61bc43188e9d14861aac72e88db1fae2fac5a589b69cbb20dc55f80f313f918c63ae896718b6193c3268a0f1362278c609896f12a225a44518b6302fa3c5c5298a43112e1aac7938f7d1efe27f436f863098770b443bf80b904521d4c6d08bf716a20f643ae8967156a19e46fc8335042600e461d8fcd0de23c644f88e9d0f923cf43ae8967156a0cd40718df9007225cc40f91af12d222e42b9826d1cba1a3a79ec75d12e6207c8d7896f12a225a45b1918f11ae291c85280f30c9a193c7dd8d0310160e2c36f882e9e331d744b9881f0cf23c5c78c875d12ce2ad46fc803912e6207c8d789691172228c2b982191b0a28fa78cca572006291a5a8c2d116a229825fbc6510ea6004c00a86b117ed346e5d08d1a96a308a43bf82d101721d4c6d08ea102fa277c4d68a650eba25cc40f8967156a25bc4a8896916c63cf4852833304262d4474e8a410d5608647e686f11e313f363a9903696a31d744b38ab5066625a45b18973103e42940be8a0b13be26b460988a314a23c5c0488a41043208545a88fc11ef93cf60be89df135a25bc4a886510ea61dfc1eb83e10fc61bc45a88e9d14821aac681906f0db61b84358866f1e6a11ac4db4e9d8ca21acc7ce90711d3a0a8a5a8c17d13be26b44b7895112d2228c5b18a51112e3c5c5a88a409e2f19443598f9d054604ec5d090231f493a7609d8ba09cbb0dac0d3812b034936161c48ca520060d741b24d81807600dc4d742d18ea608a416884071ff21f2489e43b78cb2020a16ac65904561032168c75301721dfc3f1871105aa1d1c35882d10a522b3a16ac7530efe02e43f1871104ea34fc358865125b639740208471076d08a6114801f0e2602e43bf8d8105aa1d3c81b4d2b828a29da43cca6507b229c2114c2af0ac608a46c28d2b151a10de5498a87143e27cc43c91c521c61b742eb85db130221044a388f1086e31ba68ad0d11a293a5604791370b0a05046f890f29a5708a46c28dbb1a5537263528a849a5708a46c2875912d22e5c75d8b0a99533e446fa4b0b99522a1217ec5db0fa508a66c2822905fa0cbc923924085fb02e46c28229055e0bf45398a71141e278c4d88a75153a1a9432386f312de259c4a88af318262cd468b8dcb235624767c8855085fb10143bf87e9076a1f7439f8e9484533614114832f05fa434415789bd143627bc533875d0ae7259c55a896f12a225a41ec8df9066a235c07980f50c9a193c65e887d1552089c2968b0a85fb0cbc5428a9d12de259c5798ab5150a0cbc3528a65142e26e42b98d168453104c6c2808f0172101474e8a87151a0bf41698229123a34ac3538e5d149534ae2028229123a3cf454682af011e34ac2ed8e5d149637244998c729b93296c52589f313822d8c451889705da1bcc639895d100a3cd48584d2b880a08a448e8f3d14b6191c3798a1f13e62704157808f1b9234ac7ed847d114639745258fcd155231cc4ae89391e6a3d2478b4fcd996a2bd46394f3d85fe0eec74a4e9d880a104c6c2808f01720bf41698229123a3a7435286ab1cba292274ec4050172104c17e82d30452247405186f11b0a1d644b4896f12ce2d8c4a88c131726151c74e90e71e793e462ed8841155223845a592071b3d3cf6157808f150a29642ed88971cba292478ccd0320de1b8479a4e9d8eb225c44958d85080a25a44b78af316c62e4c4b38c130a9a487c05c841305fa1bc416980a3045224742a38e9d1bea2fb274ec75912ce2ad45428a59196a1d644b8892b21de25a45b18b9312de254445182af011e39745248b5192ba3cd483742fd9ff21014047877f0fc61cec39e873f04ea3a543d083bf0f3e0ef4883928d1e7a19d404381e516a2080417e4e958efe27a488d8ace9cbb1afc7ce82d09beb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304c495854108d6363452686ab1fae3be42738e3d02ae03240ad8367197a381c6d144e7905e327c4058e5d01e6416a26cc75309771f8c201913c86bf02e43a98229130e0ebc17f8711055a28020feca8913ee271451184130ac629743ae896912ce2d8c45188b9156a304c44b82fd03fa29ac62d864d0c9e116c2d2848f01e6032c056835f0669123e55f880b193e218c1338391026e0da222dc75d12d22d8c44b897112563e542a08abf10ce30cc5e141fd8eba25a45b1877f01721d4c11483ff130e46ec3888a01028e3a6417d859117e22c0c2a0848f08d60c140fe42fb8b120a8c2c384670e9610fc277819903fb3cec1c241e183c207f401f8a8705f6242c54680631526169c2b190e312fe260458089471c9615020f0c0b9007e07f45438a7505f622b454985a70efe116c1eb84bb06160784534838f111225fc4bc8b01167a150c4f989c119ae0d9c1b28f7902ae02a41378d18897700fc33c81fd150e29d454985a705f623344568a5b18fe25fc4bc88a503c20eb4534445b8ea620043ee43ad94ea316c6fc83d90c9e1a0217dcf3915250ab63bf8147080e0dfa11fc207184507f601f81fd1b7600fc3ac8969172e07f45858d810eb225a45b18b9312de2bcc4a88b970de6345c15c847d151229c436e82c50e5907f601f880101721dfc33c87530fb21f7437881e103fa1a8c355823f055a29dc5308a431732169c529919919050ab611f822907ae19e4156875d12d2259c4b98b97114622e455a881f21c6293466b8a3b1bf2012c1098d85228e0d0c52e42ad99fe29aa11fca8914ca3d8c53841fd8eb225a45b18b9312de254479481fd12e6207c4b38ab5172e36048718a6b14ee316c2b9864d0c9e0b943478fc720b61ccc30886df01e6002c92941fd951229947f88a7083c31dfc01f880101721d4c5f382290f962fda01fd247007d01de4f88591159e1e745948d9e807f07f401f832f151a29d4543823f10ae22b4466890b126625346398a4b00ee296c17f83bb05f501de5468c7314962a1c17e80b9045201dc27f8a75143e27cc4e081e1120e2c044548f71055a1a8c22d8a3900960eb41eb8333235202441128f3515523d2456386df08da12ec27343ad8efe18c48ca85210a4a146c26c84af159e3e7429491b902921202156c6f304661c1c79a8aa91dea1cb20f0c2fd09fe02e444b82ad0d4607841eb8333066a089411180f31f4e0bac1cd841e855b225c17e86f30cb60ab217dc20d02a20c9c061834326190b461068343064d0ab637991a90666001c0048dcb044a3e9c402894f046508fe75d8a8c80ef1c641568fec80c711f43b3403f83fa02e42b18063007e08fc3528dc9137a286c4f78a6714e64acc5b9875d0c9a193c4b4896712e615cc5b188b9156a207c03b826d20b642941b580f31d9a04da11fc7591b0225a428e823f05731d644b789510de63ca4323896718262bcc59a8dcb158625a45b18b93057108fe3ac896916c62e4c4b9881f12ce2ad44b789511172360450d8a6714e615cc959833300f61be4172868f043208fc399860f149235d452c423385d63f4a031c1fd04660bfc1dd80630d4a1aac6e48a7314921d74106897102a20c9c5e780c306864c1c51b4063846607f43b08c4312d225bc4b3895115e6304c6c0851d00c629cc50786f30c8e372c5618b35044a3e444cd406398861d844b4896f15e6259c609851d12a2018c3238b3505a1018e621876112d225bc4b38c130a3a25cc40f895116c60c2c1ad8785045202e450d82fb05fa13fc03183ad214a160c36f86e104aa282420f43ad87760bfc1eb865b12c2054c0d88e3d0292446410691b280c71d844b38c1305fa286c4b9881f156a25bc40d896916c60eec17f830b06b61e1405c86f10df22aa441d88c3104e20641eb90a511a23c145e583ad008e018a468ca49041a0c9c5708343146d22c655a8332903325848ca81410e762e847058591205a073a28ecebb15090b463798f2911a108ce0fe875d12d225bc4b38b6312a22bcc6098b930a8e48b41198a73141e1a9437986471b962b0c59a82b9844a2bec48e423383fa02e43ae896f12ce2ad49168c130a8e25a45b18b9312e6207c4a88943114608a43bf856305a21a8c35286ab1532292444b82fd05f613fc318823303c20f5c19980910a3a0b9400882b90cfa0e1c2a0846b16321b5436d87ab0cee082c567451d94361d744b8892b12de25444b488a315523df43308f351e92008436f8731083618720f0c77f0c62465429084d90b222b3c2a0852908d6078226cd1270b0e120426c423389fe292450d8b9301721dfc37886f90fc62aa441d83d710fe28141998091146e089c7a4804b03aa15048bc846b0466287428e84ae85f71c64156809e85a307f405c875d12de2bcc4b38ab5245a304c2a3896916c62e4c4a8822905a213fc17d8f29103222c452c88d19a2e372c5618225195122c63ae896916c625cc40f896f12a213fc4b38c1311461dfc8528f2917260bf42c180910dbe282402b8733084619f4470860f0a823bbc5a548199e522e4c17e865b0b52225c2a18a590192372c578465b9e522e4c17e83e11552160c36f8ef28b073ca45c9872f0e5a42a450442fb817208a40fe875d12d22d8c4b7895115e6259c55a8c130a8e48b416884ff172625cc40f89711256228c3bf86f10de61be45bb8a1b196a) (q (ReplayFast.packedGroup 6 0x36140f08abf1096034c7db42d3807e1f9c0dd85f30efe1d744b7895105a61bc43e487112376280474c8147087e0bee01f85f30ea61f9c3bf82fb1d7e13b42c7443f8d4600fc2f987e71402051c3bf91bb1d321d4c3f786b3087e0bec333925709da1b6c97092db0af619d232dc2ed0432269421144b791ae30bc19942d3807e1d4c3bf85f30fc60f5c3ae8967156a0ccc14ec213206d09d6323803f0be61dfc1be91530b6a161425b886f128a31ba0ddc77f007e17cc0dd861104ea0b4c32d8a8d053a29a43238a5b18b625e436e908918064474525838714ea0bcc19e84010885196e0dd803f0be61dfc30882750f0a0b4c13984010fba1cf41b186a5189a183e36e803f0be61dfc5cb89431a9a4bac6374363937a286c4f784d914cd0b4e13a877f007e17cc0dd8611080a1f743ef873f05a60df41c3836326622a321b1c1bb04ea00fc2f984050efe1f7439f836284eb1dfc01f85f30376184413a860f0b162a4a308c7530e261f62307c03f0be62bac389920e84eb06ec01f85f30efe101465687dd0fbe1cec39e873f0b02477c01f85f3011e09d4202877f1b5e1afc0438e95235a11c447745818e7a00fc2f985b7178914969218a5086d319448cf41ef853a296a0ddc1ef007e1f9c3f781bb151a2a4c53a86470dba0da45348c5d22390da60f781bb151a00fc3f38a930c8e1fbc53a847d18ba0da223eca8d0c8e0bfc4378a5b12fe128a0ddc1ef007e1f9c3f781bb04e743447ac41bb807e1fbc0f781bb04e60d8e36e836284e70bfc3ae8b7312d2191c5cb8580837700fc3f385630c121fbc0f781bb0de20abc3d78a23138a27dc5478a770d4a1d743238b5312de259c23e8af3156a304c2928cb50bde37d20ddc4050efe00fc2f987e30e7e1cf43f391bb03760b3c1be8273054e00b415586ef09de1612153c73b043d09ce01f85f30efe326c15391ac837710143bf803f0be61f8c39f87e723761fbc0478273054e46b492b8087220e081c0dd42a7854e446a22dcb730c92192c273807925d90d8e3ae8969172e00fc2f98e7706c61e221b4c03f0be6353460183638b220e1c4f44273880a1dfc01f85f30fc61cfc39d808b011e454404391ad223609cc971422992d225bc7328b9715e635a416241ef807e17cc59540b986c60662041ca6525b2294201fc03f003e194435780fb0c1e1dfc05c874f0452196c0418ba30d221d2c61181ef06d21644151812b08b640ec538445ba552194430886dd016d0da601f801f0c1e02e435782290cb6020c348874b0ca21d3c61181ef174603ec1b48c4708d6116c6418a7688b71b7430843698efe02e401f801f0452196c0418ba302fa194435780fb0c1e1d3c2b1868113c626c45388a7714c234ac62a8c831dca25fc4bc846b124a2cf422d836914a51a0601f801f0c1e1dfc05c86af0452196c04186910e9619443a78c2303de075407d86790c221e244bf898516022294404881f0d261a0422d876788d6320a340c3d91a8a28fc34083328d27194453288d308d631a422d81f11bae2942308ca6b0c2229341ec8d3d05da29741c4897717be43dc1098aca805f0e3c6a2802f0f1d07be328822b0402448433881ef09f20a7c37740838ca21abc3a78083162e1b62348c03f003e1d3c30786af1d7e194405c877f0b0a163c5f88b0302764c9c035465b8e9e03ec00f877f1ac21fb46d046318d6e33da308ca6b07b22f1a0bad2512561052e00981751832004c0a584ca8c1f00fc00f80b90efe1f948e88be70c1e066c35786511cb21f14151802d1869183e307803f003e02e43bf87e517ce1f0a307c03f003e02e46f6877f0fca2f9c8e8874f0d262c5c348819b0ede123488f8acf054515ce23585488a532a3c6b58a58886f28845424363803a05d2197d031204243820f5c1eb046107f610e824a83c30cd4079880f09ce219409b8362807f02e43bf803f03c2104c0fe8a87086e0cbc5348753238a11ac54985a721c625fc4c1892b12f22cf444286dd13e627042b182fd028a19141b48a5b0d62116e3378ebf18d20aa45818207184616121b4cb01112e0da221bc1fd007e158c22d8a8d15262a1c8e2843721c601ec4c089471c95116e3bf803f017207841ff91bb03fa2a4c54385a713e6270420982290ea6417c3f191c50de21c4436e90e308d63fb44bf817d028e2c045588a5b1916225c7e281451ef2193c55f886708b606d435189548a4b1a945f641fd807e07f468a436996023f149328f790c9e123c55f852f10ce2f0a0fec1fd06d233fc4dc89eb142e299426cc6dd0eba2dcc73b896912ce19343278399072e2e5c55a8c131a9a16bc27383ed19650da60fe80b903c21d4c01f89870e220ffc3288cff06d112ee00b882088b70bec33782a916050da611480b90efe41a40a386dd22da0bea1afc75d16e625a4326864f16c6228c45c845b112e169424780cb0a8a0c441c88f8e83fb00fc05c81e1151208a40fe835f14d613642c885a50b5212ec3788711140205f44fb89c514461dfc3ae8b7312d2259c326864f1172250c55a8c1309ce099c37086d5096e3b4c2c3874b0a7614f4095895b06d2081c1c38327065a0cfc8ed44bb8efe02e40f08753045212ea26cc03f0efe02e40f081fd06be29ac544822909b21bc43888a0102fa27dc4e28a230eba2dcc690896912de259c4b8864d0c9e2d8c45c8951156a) (ReplayFast.packedGroup 6 0x1b5213ac6a30b9a1aac56e85cd007e293c3ae89671826153476f84771d15017633c85cd007e01744e089f3143e2a5456c8a751fda296c5fd86f5055e26344c5898f11ae33047bc88a5101225443278f71066a08cc07988111016220441782270dbe340a02ec75b12ce304c55a8b5512de25444b488a316c6173401f856317f627245138a7914be32d47b8805d0dbe1b8402b85b311c2367c101ceef08dd017601f89fb00ba1a042c1405d8b9a153423b803f05ce0abc51389fb0cf21bc47e0883b11ce11fc358844d0d3608bc02e40b98eb625cc40f896718262ad44b7895112d22d8c327864d1cba202c433883b036e1bdc340913b040500fe13a803f262a02e213ac963017109ce10786708407139c8548e6509c613946cf41e18d6641c20ddd12b087d02e60f080b9037635841398a930dba2a343798647007e17cc101886f187225144bf8591054e119c875420383c202e40dd8d6104e62a4c36e8a8d0de600fc2f9877f040629d41ff90dd0fba1f7c39e85210b0a09d42c882611a9a2c44316420383c2270450f80b9037609cc5498d61040509ce6b0803f0be60dc490741bb83c2270450f80b9007e1fbc53a87e7152606ec101ca8d0de6191c36e84ff007e182475d886f187225344a2897f0b6216bc3168c03223a0a9c16283a124021cc464f81d511162c6a0aac17f02aa26920ddc75301721c4404681bb0d620edc05c857f007e1fbc3a9877f0be61c443f18feb03c206ec90089490292118c8cd40b983c206ec7f680b90a1a29a421d8203151a191c437897f15261f04950420383c206ec7f680b90a1a29a421d8a93007e17cc3bf86790ea61f643ee90970de229d41c786dd0f1625fc4bc898504062294404886f103e335c32283ad1f7628e452d8a4b1eee36343a5923c8173078401f87e715261b743f78a75017229a488e897f04e60ab63cb8a8c84e7078405c8a690cf2078401f87ef14ea1f9c54986dd223a261440f897912fe202445283ad19ae351452d886f1472292c1a186451d6502e613981bb03c23fb42038147007e1f9c54987ef14ea17cc3bf871908fa1f8c39e80b884e7078401f87e7152606ec7f682ad0efe17cc20391bb028e1b743f78a750ea6417c3f186f105f6080e4c089510d46340c35c8a4a83c30784139820308b635841b1d0d106c5119e28d8521011a00fc2f9877f23aa4c9431f445b8406119c0dd827308b61dfc01f84bb0e7a13143e09240898b00fc2f9877f002e00540a544bba482425c2bd446788b61dfc01f81bb0ea617cc13981e10fb2080c29290971d42005c009801518a623b401984d888b706ec0f08203007e182420984ec887f1d744b38c13156a25a45cb843908b50de61d78e4920c1080e0dd81e104e6080a153c03f0be61dfc97b4203887e1dfc01f85f30a1a15ec101924107fe43743ee87df0e7a14842c285b524ae454c1d8837d05360a9a101c50d087e15ec3ae84130a1a00fc2f9877f12d22e5c6a684a3180616441c3908d105631dc6a4846721d61f7c2c4860f0b0a05041bc8a590a2a13146af863f0c72080c96581ca88cf00fc2f98466887f14343a98d61097509ce0f0843f04e600fc3f785259362278c5308a0f09b109ce21f803f0fde07843c281bb04e6149401f87ef0be63d12292c03f0fde1824276c6dd0f0a39dc3ae912b07460e3c1cf896912de259c4d689df14163a842928b63172e2544609817d087220bc64f884f09da1bdc4fe86810d5629041398d8d08d603b407980d30a891a068888e050e5913b636e8a09106e1be4240c2c50e610f5635f83d488731b9c21c445b972e434c22d443f83c213b421f84ff007e1fbc2b1848114e6283c4d886dd0c8e1a943798a9d16a625a423d8b97128635346018c6f0c5a16c42d784c3050e3c42240c1e10dba00fc21f84ff09da17cc3bf85630eba44ac73b8969070e0e8c1cf8b63172e250c5c98d4d0b2216bc4158d4909021bc43e4837d04c2413a240c03f03c210fc27f84ed0eba25a45cb8d4d0b5e1b7473b83a3225617cc3bf848107ae0f841f187e30cc21cf43074481837610fc04681e10eba25a45cb8d4d0b22423463b81d50dba39dc1cf803f0be61dfc4158d490c1213fc27685af12ce304c2a38b63172625cc40f8ab512de25441d1838722561e148d7882f10fe120416286810d461a943558a991492081c8d98d9920e11a0673287351bd61bcc37c8a09044e03d419c44ed837613b421f458b858a37aa2c0c1b7084513b63888753011a44f221fc03f037617cc3bf843f0e3215ec203814709da1f8a2bdd0d1013d10fe0f081bb05a61d744b48b97055b051c01f85f30efe300c6a683870b220ab43a5858885a71d4c25d41e183760b4c21f81e08a1b00fc2f9877f080e051c3e584eda1b61cf42da858883c3162c01f85f30efe158c3a98d610fba280498e840703c110fe01f85f3087e483c21f803f15d606ec38c8371807e17cc3bf85810fba16dc575852123aa0dc467a44678a42146c286855b0c7110fe21d803f0b6e06ec2f9877f1ac23fe40098cf5157a161c5828466887700fc2f9877f0b021f742db819b23da2c1421d42d3807e1f9c2c581bb05a600fc3f387ef0be61dfc2b181e194d61d4c33c89f7138a288c53b8da107b228043ae8b7302fa25a44b389730c9a193c5b188a311722ad4609881f19ae335482990a501e6))) (q (q (ReplayFast.packedGroup 6 0x2d547434381951214cc3bf417982f217221bdc3810e8a0dea55ec5a7152d28867cf8eaa93d31d443288efb139b3a9c34e49b7841a19b402684b4934b1cfc39d833d205d266e27b92510b89261e1998809131a2fa24bbcd9503c63d6c51b4957947a29e46938a6c893f1ce439f849e92ab44040468519039718e43208173039525263fb8559181d24ee509803f144d21465cb8b6300c21e242a0829502c2138c64f881300ae2144470894901a63cbc49d4949800e11ba49dcb631f8a145455f491d8f0242f2477c26d06c917ee1c685fa91a303ec7574857952e174c540482b81f62a0a410cbe3222d20665388a3519ae29923e5c16f151629e454b8a3d1ff629b23e1c6591d323f9404490928f833a9454b477f947629dc54b8a810366174c6c391168e4b17645ec471987ae0df40b7d08502de4a2a349c3e514dd1a462ce8a768d03099c14b465f82de0cca312c4270221188654b90870f65183e60883e50c0337744c645f394f2297c0828a968bb72abc94587b48aff36b4538457b914a31f2299cb691502164c54445258efa1e9c3d283bd1c11145632788d68a1b0e7c80f44ff95c2331c98344f188ee273225dcd031ab62aba256c4ad099512e62418471095d07fe0358ba11c3d03de07b81ff00d612ec25c447d8fd2100c22241cd81ae073207bc0f70692036c0e18e4c88cf11d425a42098c0200fc30241ff84120bd435f8c62822713ec2e240eb807e03aa07fc47d0a8503de25c81130692012c35c84ed01ee2ea4242846701ae03fa07bc6b90692012c0ff811301ee067c0de80851d0a120c06d84b3096213c41e0931b00d5044e08984c5097113b611682f304b913662428533095d131692684bb88ea3632110c5cf044112e602583490d7e3ffa23ecb690b262a02233c34900963a1425984b1038613c41e0919700d5118e01f86010fbd0316062831288b719446ce444d843a2c1c653443f8fe21e9c3d285bf000910ee36083451c490f561ea8609267d0f568a0801e851729e451e81b301da289c4fd828b013a29b466b8d27116620242eb85db179e233c087868f1bce45f2145c09d2109003e0eb82b30516089c00782ee876f089c43e8881197a01f42eb84790a990d7e3a8903686770e7c1768af7083d0c7601f8a6285730f948f341ef90120ada0d2ca6322d6295203bc7c70f92069202ec05d00ee2a4c01f8a950b9a2fec4c68805110a4a4415c803f152a17345fd898d03de0ab215cca5b078a0ae45468c731496083419e83270e923aca15cc5cd007e194435889ed25be153467d847714721a6c19f83b721da08c20f7c03f152a17345fd898d1ef22644495898b117222144048b0125222a1c50f89f31382158c32886b113da4b7c7bd8ed50a9a15440f788d7112e164423b80f30c9e1a5c247873d0e7e29a48db8ba1231907be0be83f701ea181419d852304261a6a03bc05d0b9a00fc03b929103dd01de2e6803f03de017403b86a30d4a1aac7d9803f1522293c32882b9067a389215cc03f14be1d744b38ab518260c7203bd2cf06be00fc4fd8a8b057200fc3ac896718260f143bd85cd0ca21ac44f692df0a9a01dc76f84770f560cfc34b8ba101b64c0a1afd2cf007e27ec5458a5f23de259c55a8c13063a0ae615c8a90863b00fc5458a2713f627243bd84130b9a158c32886b113da0bf496f854d08ee1a5c34d873f04260ccc1eb835f14da0ed473a837d06fe0c747228605029239cc1ea43718306060419a41ef95ba2a5a09bcb450f6502e61fb8cb280bb173401f805d01d602e454a8a93151a134c4c6898b1326221440288b9103e31cc52581370be233ec51c855b009644043148ff913e207ba09bc8a5007e2a5453a8ad913e627042b187ff150e3fe472c89f114d20e1c52d8e1706ca3dcc188830f138e02a409b81d91f1502e602e80b885f71bd45e940b98b9a00fc05c86a515222d1426940b98b9a4b4c01f90e7152101762e6803f00ba2a5c56e8a9280bb19e42e6803f00ba02e44e089f3152a2b6453a8a6917f626344c58993114a202444288b9103e0bec3ff86090be217d47f68cfb055e0cd407980f50dea33047bc8ec90c9e2044407888110da089c13ac2ed02ba160205cc0b90d5609d42f885f50cf2173456e803f139227ec84282e70eba2dcc15789670c9e193455a8333066a089c0798cbe84eb00fc33c85cd0ffe27c456e908514f229b452f875d12d2259c4b988a311722ad440f8274817300fc33c85cd017227044f98a1f152a2b6453a8a6917f626344c5898f1326229440488b912a2207c17d87ff0be217d47f682af06e10ede1a18eb2875b057439985030cb50dc64048ec91ef2193c37a823321aa0cd40798811157e220411382ed1a06057432f42fb94ea00fc56c8e5913e20e1c52d83651f760c3c153c35d066502e633c85cd007e0a9c4f887ff0c1217c42fa8ae9007e17344e489fb144e421453c8a6d05ce1d6c6938b73055e25a44b3897316c62ad440f90a5066a03cc07a80b8854f1d6c4b4896712e6228c45c8b55156a207c5fd908514f229b452f82759b0a0cca02ec5cd007e0d6c7fc87ff0c4a18a431086090be217d4392805d04ea27044f98a1f152a2b6453a8fed14b62fec37a82af131a262c4c9886f19823de445288091286207c32780911ee20cd465a80f3102232f4405888f155220bc83a86df0972) (ReplayFast.packedGroup 6 0x102173c24f18d10a6e01b8039066d090e3d982c30f6d08de35e931684431df42928ba10b820efc3d441e786821fdc3bb417589ee30d206ec9ff1406394450f40b18e3e1092049cfeb0fb6149c3ee401982ea037400c80430fe2079c0ba80430fe2024c1dd82ff102a013406e813d01622e841948e0b0ed21dac2e284f309ee12d20f3c2ff07761df41c187a300ca01a414f85c51c1505d602187e501390496877859313b21a7c2b6856b0a0604d422a90af10c5037602182ff07760374194876b0249037606e8e0b0dda0eec17f80fb0086024c3be91db0f4600746e087630a7e2bfa092c09307760bfc40a804d01ba382c021877d065205443b48763040e19b433181250e9a119425840dd80861f9404982ff07761df43ce809d193a05d40f3829b024a03740bb83290ca61da43b191130cdd037609280dd00d60ca427b87692669024e17f83bb0efa0d1c193832901f6036c06b8093053601ac11087a709f61ea2110c2ff07760d1c19480d7064e03ec06d809303ce0a6c3be87f30fca395417f814d2086103c6ac41258112021c042812481270bfc1dd877d0125052e1c180b9a086027e0f38e468127458c051407f910a3622021c2ff07761df43d387a917421bb40b69251040e1e8a019cba10cd2388a00bc3cb0f4d004e019809f002e004c42682e6802704947f6875d12ce2d5461881251fda1d743d780130dea02e4019809f0ca247da00ac439158d004e0928fed0eba259c5aa8d9b00261ebc38d40138026005400b8033013e010c8cd8015002e004c7fe83d7012601fc6a48739156208dc0a0837880ff005c00a801312220fbc00b8013002a04947f6875d12ce2d54019809f00861ed43db86f10b9a178c47a822100fe1cf439c814a8443005c00a87410e8e052a10dc6f3087900ce0928fed006643fa10bc967156a087419983eb07da304c5968d4120fa20ea02dc967156a08744b78af30d521a2419b8333031619243468217103603b4079876d157e090c10d4033802a005c009804300b6088417382f90066027a17cc75305b500ce0928fed0eba259c55a803306660cd4609896904420b9c00b8015002600fc50a88ed11922cb47978afa85b71acc328869c85a70a9417c42b98dd6001201ecba10dda0efc6b94033807a024c1f083e304420b9c0928fed0066027c1d68b72806708841738017002a004c0928fed007e285447688c900661d744b4896711ae2ad460986490c962cb45548cbd01e6488a11bc017002a004c7fe8d490332053403283b91ae50886110896716aa00f404983e5046e0ae2110c1250eba3fb201ec2d3007a41a411082e7024a25ac7f642d384421bd417342b9965e027a110c22105a6027a110c03f142a00f48348413024a3fb400b8015002623240198593044100f60928fed002e005400988ed007a23245d482b905ce00fc50a82db1ffa0ddc3af896912ce228c46b8ab518260eb404f864b06ea07c448a8fc301da33ec062855320b617943b649158ab631621d6c7530c8a005400b80130086016c359869c86ef04947f68015002e004c021805b0d461a9404f86510ea61a721bac1251fda1a943af896911ae04947f686a50ebe259c6098ab5002e0054009803d00b61afc12d83491f8603b491142db802a004c00b805b007a0cf410686bf04b50ae60928fed002e005400982b912b608dc04f82fb0bc64a4447a4237802a005c00987af0086016c35c823685731afc0928fed0eba25bc4a8896911461ebc00a80170026010c02d82b905ba1c6c37a869b1ade1a9404f42b9802e0054009803d00b6097412c833d069207c47fe89351f85049648a82e715e2024c1f280150026005c021812523021aec4f482da824b04947fe8af1002e0054009803d068a1af448b4125922a0b9c578809306ea41a400b8015002623b401e88c900662ea41bb87f114020eb428682b901863f0c1a7855d02490eb648a82e706ea41a41bb87f114022bc4049918107ca427c6cd437795e2024c5839181002a004c00b82ed122a0b9c1ba906911da00cc1f28b0b0dea2bdc7e1855d0ede1a8c1bb8a150bc6252c8508ad1131a263c4c980f5110a254440f83ad0a990dde0098015002e0dd48348b07122a0b9c1bb871512212c2e48a82e715e246043a8809f0d4e33f2583c30b122a0b9c1ba9069002a004c00b803d17521bd457b8fc3069e157406f4af7922a0b9c578809307ca2f3248ac37520d215641ba90690fd6005c00a801315ee24543a78b8495ef0dd483487eb0e9e2bdc0768fc3185a3ff43f587af17dd2bde57b8b3f013d2bde1ba90690fd62cda578caf106ea41a43fb80150026005c021803d0d763c0c3bb8fc306960d048c08ffd01da1dbc3a8809f043a0cdc25888ad08d64252568c99d0bc62b42578c3750ab241a21bac375007e28542e7874f0c12005400b8013008600f435d901b0abe2bc47e180930b261fb45c88d0f1ff92bc61ba803f142a164c2af8fc315d7173c6974375802a004c00b82e706ea027c37d82e70bb21ecc4c688850c12005400b8013008600f435d901b0abe33ec7e1450d87ca1432574c809119e108a565c5e30df636943d9477f8d621a6a05cc96716aa02e42f587b28173259c55a80b912d23cbc4b987390e7e004c00a801711da232401988d70c9e1dfc5548cbd01e60cd478083d712220664095883e8eff)) (q (ReplayFast.packedGroup 6 0x12fc8864be387b2350a060c0c101092f7e018858d0b12147c26586571be52f6652b8eb714a6349c5164bd38fb6068c6d34bcd8bc629f20bac1750f492f1e3c0874f0fda453a5e1c7dd0806004a1d8c4fb005a0ec25dec1c90ab6190a4e6c9cd0d2d220e1ef8b831e163f9a412c3431c451a7e01f87ff13e117f61ec82ed1246220c46589d90d3e14b429785fd104a2aa40238219048922561b588950add06ae30b81ab0c251136353844c976b22fc7764ba9878a2e963fa87ac82271ea408987a697473adc2ec803f14bd2e666578ce2970b07b45884b6b869a22725a9c0ed15a1097e3288345041a078412f82a5041a431a56dc6bb1c021cec39f827311a20f3456d46038ca208340f08ba10f3e388a21fcd930c050ae63f8843f057222f25a8c7a51e261e9a551c65504210c0e180830301090f2e5a883cb079a2e845514b518ef21f9c45e4aa39c122a8a4cdc99b0f552d2e01f87e70b8922f63d387a90dda382206cc0d9010909ce37682728bef17dc45e4b3f9b2634fa59ac3470aba456a599c77912c92cbe3bc87e5116f474445b87da9657149c1044b298bc61eea58cc7f31d192c2e39d873f182d2bfe3fb8b9095e312e424185390a363bea56dc3471a1924b6222844b05960bda468c6bb03fd22f62fc8012914f1abc8794895912a22f2183c30701091da63b48c6515151da66338a830b9e164c3f981250ed2293c3a88a9118e624e44498edf069a265a3b4c6bb16f22e4457845c39e121e2200ac8cf12fe341c869801489ff29545298a5f0bc6167466c448985fe0e0a207cec718210f562a685530b9e2752145c34d16d5074652f80190c12255c1458eae82cf164c54141258d82049452f818d1516059c1a7834b147a29e406784ff01da05bc4688f9282cf1b040928a5f031a2a2c0b3801f013a36dc1ea41678d82049452f818d15162a0c757859302ce29e43f98e510ed104963608345024a1dc439d843a824b1fc454587f3068a049475780311b6e0a2a092c3450fe600640928957009624b20b3c41302ce007c54886c114be063420780df01c6154475d890a81bf157c02586c101be390400d81d1011a122480d440f95062a2c2c99258831b1fc42ac88a682cf2c746db87f11516049492c8593150602741ea41259b6e00644ab40e181f6170c0c687e501c200642c88eaf02ce49642078eaf15b6049451a8c8b11fa2d543198dc2824b0d6c57f898d131626445808885117e24ac6458fc50a9a28c477e812495ff252c1f28376881f28b452b872314a5059e1a78db701f6170c0c687a10fca03843be932b0e7e0d3c360804b0abe2bfc046808f081e2d0c0b3837e95ff30948804a198df6370a1bbca531a1e28c20c6ce5106ee063407080fb0b8600643be859115ee2bfc5168a31146626844e98b0714321da2583ced5222d286607d85c30032274c4ff89a10b222c1c58583d70c8e2862585c0fb0b861d3c3be91d119ce22de29388b704112c1e52c8d0f146d0dde0c680e101f6170c00c877d0b2219e43a886b7163a0d3c1bb8b071cda47448b787110412067458583051623364c8e04b0b8b861df416681990cae120c3a5869d1d8a094c29c84b8960f101c20280130e220b545f3852323352bfe7cd8d2f14a52bde52b8d0f14690dde07d835b24b22b6c1bb8a5720a228d21bbc377182226344c58991110a22fc495856d1fb204942a64adb94aa29bc53d8c4f146526262038405002506362e680e101f6170c00c877d0b2223443a78da70fba0b641eb840700261c440c68a850c8e1cdc45a8ae11ca228d20c6ceb7031a39442e78a32831b04040678c8b15b623f44838b6303662ad442e881f124a042c14d921b031a3a5c30e8423073a262256dca73142b191c5ee40e181f6170c00c8591076a394c3f984fb22f60ffc0708a551d5e39446878a3281c303ec2e180190fe62e7472984fb076a45ec1eb83ff142a038454586fb1d5e30fc3dd40e181f6170c3f98e5309f60ed48bd83ff1d5e2b6c08080fb0b22170c00c87f31ca613ec1da917b07ae0ffc070898d0f6e2bc63b48a5e95b703ec2e180190fe62e7472984fb076a45ec1eb83ff142a2b6c51e85d31df92b6e07d85c30fe6394250aca8514fa296454885d30f6e2634580893717490ec61bf83b102da01aa500c01f14fa41442c88ae5234d269686185508c431884547495b8ca231a433884f91e7d245e2cb8f091c7d245632488d6845f19641178ea30d31244600982310d4109de32886b10eea09da40ac6b3102923d63c48a96834306845a148ed87fa004a044c0f70111232603585c505ea484a0e6c7490cae19640e68c5681130f1419e808906063442426c699081a1c6a044c3c5207a02245de86b3067a2fd43a08745205d022635c80888a7714f429d8084811326943f4833d01122056328902e811336342388088900f34d451e40898e920c041819102810f1fcc5c84085810a022404380128edb07242ad8c448ed32c5456d8ede8ec7167454146898b3a29fa334c5e3150114fe26e8dea89e7166c64f43ed94ce29cc66b8a36877f1fbc6aa429985320bda1dcc97916aa26ea1d6c94b166626721bcca79007e29ba1bbc5d906ee249c442863686ef17641bb899117f50dde51885d90b26185c5b688931bde26721bac89912f101061a1804b0d7e08347bb90ed100e31a439f830308e2) (ReplayFast.packedGroup 6 0x11ac22d82a90ce61bbc58184f503e207044db84af14ea158423b82ed071e10940d381030212153c12285cd042618fc3de90368e4310d454a877915261b7401f86890f12261440f83b90e42351453a4721886a2a543bc87390d463afc3a183b90e8a0cfc876895b041e468423a845b16061c823a1c7430e8211c46bf4721867e19e43bc8a930dba00fc3448789130624ac4bc88991302251c4bf8b0114fe27044f98a1f014a258c67983c109ea136454385cf13b224f448b8c7b0e420c6c32786d289b31fbc5de41c1886a2a543bc8a930dba00fc344878912fe2214351874114720134641846b055219cc37784f509b226dc25782bf0ac21fbc58287cd162e070431f4b058fbe173467d4ac191322cf494486cf0add2a964058cbd1076368c477493d8b9e36ca25bc689187110d63d786a307721d0425b8a4b086a24f43bd827314fe07fc37a806702a60fbc557898d131621bc7bc88b9117e193c55286f5155e264c40f898b117e26344428809138227cc50f87450bc633ec51c91a114ea3eec6fc838b04322fac81f4abd841e11d48d0493d95260ee44e089f3143e1bd4557898d131620247bc8b97065e3b1c3278abf01e63c0221ac435077112de25b8a8d0df63b6c1dc44b78d460ee439c8741096e1a7434b82130de24afa43dc93d0d5912de33c82390d460ee437a86ad127a21ec242823907de2abc4c6898b101221bc32784b6954b17a40988ac0896f19e43d78739096e330438d82af044d189663785650f110ee6534878314fe1e0454a877d15261a24166c3b91a9905363f2877921e9050e3128542827b050c1664085827a02120a1c1430109035606a808481af035c042414982920212059c0b3010902fe05f8084816b02d404240a5814a021200dc01b029927c62ce8a4493db35344ee838f0b3a298a4eec69114dd268e5188a2b200628ba306c5930c191f4e2f287d2930f178c6a948579502173c544462190ae18824b1c0c300bd257e5228fad14f9255e540927118f228ea275cf0f09d6294453188e38b3a4142453cb0f152d220e5248a731f76299a3e2c3d917291f0e5328a711a4e28d2392c63b0ed618fa346c68d152e2a445418a4f147a03b410e859d067240643c4468d8d1a1bec3da898b131e2e5c4a887250d4e10f43338d7914dd1c965268d7914891a365478a73234e2f3466c46358d4e37aa302ca6714fa292451b8a73150a0bb444145c7868205bc83c85c70c0a469c2ce8a450d4e29145318a6f0df612ea302c789184e26147c4881f0df6299c6a28a488593112c16484448b8f2a3c552880d134515de3538a448a7b2af454545218a4229b455e8a3d16ca297a290c5a70bb21e244c1892b12f22d544bf8cd31bf5096612c8f84827f04fc04244fb8a061a32275ca2d0e2a28ba183c6ab149d0c161828306899311c471a44ad83923642248c3c517ea1e9c0bb8ba0881b13ec222844302e60a94035435f8ef2452c27d87a685af0c4c2a28eef1f010b2e2a685410c2e184c77781b50a06219c471847e85930b2c31a42a392ce171c5aa824283df07bc1994259a02a1ff211fc3e51fed068e1a681a2845f0ffc22241a38abe068a0e8c7511d79068e35a8776832f0adc1cf8e368327068c335419194a60f9452f416b8ab205aa09dc98d1ea502f60e88a8a813b04ec2dd85b70b7a2b3c00f8751007e02743bd86af0ca21bb43378fbf0322308c3a68193184600fc05e845d09920b5a05ecc23095a021405e858e832727b496f82310d3106463288f9c8277007c09d81910fe2157459b41918276007c3a8803f013a1dec80a8d3d265605bc0398a6514c2294452089ad13be496c6cd86f5131e264c17685d91daa254440f867c82d71d44874413b82d61fc409d853d003e1d4401f809d0ef61944589874d017a16345c58bdf1eba019c453416b82d604ec00d801f0ea21dec3d286af0ca227c43e28ba10ee212b412c835082d704ec29e801f007e1dec2bb87f30f522f145b78b0509f213d47698b9d186e2744302413b98ce007c27581930ea200fc04e877b0d5e04ec5d090bb1f4a1eac338874d047e380a09dc01f0d5e13ac0c98751007e027412c82c9003a04ec3ba840d0322161c10981ed193605a40b5816f065a496c4c38b8e827700fc0c9801f05921244357875109d6096404e877b032e1614151874b0276004c117820702de01cc99c41978326007c27582c9003a124435785210e4a00fc04e85cd041227b40cb813b25be05ec1af816f12ae030c64d87b718d23d3c4c64725803e1abc01f816b0f3e161c33889ed03ca4b7c1af4521803e064c27582590d5e1d444f8854a8923007c16ac7f113a10b2635784eb0ea21dec1644259803e1abc3a8877b007e0964164cc230b1a3b4c2c2816b0eea39643f8820884b31abc3a8820105aa08ac4af91211ba6124438d82c904b113ae32b865901090a2623b87248327007c3a8803f12c6064c03384c7010a196427588a68327064c4ee87c30959064e290871b0326022c7f28288963b0d3c58e4c3ba3a22f9c3088407002530ce30d8d6319f530c611080e117ed30be7d08a32985b1fc41104c258cf2294c51f8a5f1f7a0f947d5437586ea15b24d1c9a3151d306653b92ff1475303e5188a5320c629ba5c7ca25171e2a9a5fbc77d22652fc651b8a7d150a24dc52c4bed94c628bc49b8a5097d7)))) (q (q (q (ReplayFast.packedGroup 6 0x2c242cb86f314f92e56071812b01812e461a09316956f191c95e471d8bb22adc30b871d206625fc6684b8f8de629ca5c5ca55145a2dee6928d8896d71bcc5484b1f8de62a3a589ca8b0c662aba588c6af1dd52b9e0a38ae6961f0e946d4830e960f0f141648326855b1d4c3f78d5505592c165f5856f0ad604d42f38eb486f3173c2ec8378960717842f2883a8e031c042f38dc484af29e407d8257131a268e37a85da84af20242ec8a7101f629843a8912d068e400451841038eba25a44518ca503e2259c55a835b07120c444b9881f0eae0d541ec8cd5195637e4933810304260b744d186bf04ad2bd63c08384958303ec00a4a9f95ea2b7a517c7af145d08d611a89f112631b743238c38864b0c9437a845f13e227748d382ed1ade24c46f0445f88be247c1f292c11dc128be6128a58846b1b7411a44a98dfe12a24efc78119ce1f6420285f693af0c0458849b7951e1e148d38d4c92c7033c519495b8e2a294a122c2451ad524f66ad8dc2905b25fc4c68e691059245e2cb89170d9630e21dcc59d0771168e2d18e6e90bb33b43ae480d901a30f2428c86519dd050e067814285bf17b416f47eb96c603fa3eac5f70fbd159e3a8801f0e9e2a4454791a70dea2f346a94319863206e21f8c3a71cce2e6a18ec5e907d21eda11ec39f00c1065e2988734802b0fc435a83f10ea200540cb831d1721065e3ea8a2f249e065c1f886791416277c52880cf191623f44838ab518262174454833720b627f408689e1126a075c41d823d0acd0c763ea924f002a1fb43fb8a6d1732299200aca610faa28bc0cb83f1063a29943f587d5249e2144535819707e229b40b780150ca24492428ca610faa28bc0cb83f10ea20c744d98a648fab0fc43ea8d3d14a11f561f8875110a229ac5b5855f07e21d444288a6b111a29845328197135a277c3b787e514da176458387d4911b157459d485187e240541f886510616065c5f080f903e219cc235819706162dea3f5c7eb13a118461f181a908450c763918aeb063907960f28210832f065c30485930faa4aa20cbc3f10ea229940cb86b51a7a156459d930103ce29ac0b78a6d249e00544c68809110a0ccc2a986511d05005653089ad1416277c1f383dd176e2aa46ee8014884f1514213810c832f0fc435a8a6507e2065c32e8a60832f0fc43a885591676065c53544eb8bd62eb20cbc59d14c600fc536841314a20fc43a889ad1416277c0b781ef056e065c8f3821310de07c451786450d321bc43da909f14820d3c54f43f194ce007c53186bb09d616742c98a6b14ca1564632930114da191c0b783f089d7007c531861110a229942758927110a1ee62e7921c89d7007c531885114ca13ac53086110f711c862e98d870e41214627586bb14ce15649808a6d0df621440b785db131a202456f8ff3148121462ac86bb260229b45338611145e007c5318a510f23322c5698a1889d7184435d801f0f221564632930103ce252453584eb14d91e46308801f14ce29943c8834106962fb452088fd156a21423c8c611145e299435d801f14c6299c98b8a6d1d5e40ac50c46118d761844781879114c91846308921690a3087492783368fab027453147b9945e06cc620428b8abe0a2a3c8ca67003e1e446f48a6c8f23298c1a686fb0ba61ecc4c58997172e1fcc3a1ce5b14d518463a191d70c211d0e3a191d714d91d0e535874314ca007c531872113162e5c72d461194da1d0c532801f14c61c844c6888515b618423a1c01f14c6299c3c8874314d61fc472847438aba0d3c2ce87428f230d3c58f474394da1bec5f9816f16162f8489f47218ba61ee2308c55f0c1245641a7874f01be1e4453644098ef225943f387790e4229a430885f7081214d429b8ea10796434453386b10ca230d43768e090f5248a41c3929e881318443908a690bee1f9c3bc90d114ce1d4c35886510fba10240ca863f0b8216fc335cba1186918463908a690fce1de433586110e8519ae3908a690cd629043f387790faa45bc3a147d58fae1f547498743a1a2299a335c08b011e1c8453487e70ef2267c4b490d111ae299c32287530d6219ac8b747218fce1ebc1e58bef14a11b5e5aa8e68863b0c7453640cd819a348225bc75d12d22e5c2d78f250e1d10d68698439193e25d476187b487cf0fa470843dd8e060f9c3da43b996c6214402f42ad8bee1f7213dc881044d09164eb888c83831bcc31641798daa1b5c37c86f720c9042621a8a950ef22a4c36e803f0d121e244bf82ad086a2a543bc8a930dba00fc344878912f2226459e897f110a2c0453f86a3077227044f98a1f021212dc326864f02f217842f281c114b640b46c641c18c9e193459e8395158204cc5524179938227cc50f87450e8233ec2b6856b147204c409984bf1eee4b545524109886a2a543bc8a930dba00fc344878912f222644bf88a514fe0ee44e089f3143e292c0848a5b16ca0e5451c81c102f215b42b58133025a130425e8fdc82f300fc53f85cd0b9e2a1c3f7855b039218f432085370a6a17240bc82bf00ca1f7c851844683830e545b286dd0f12261440f8979113225fc45289c113e6287c53a82ed067609ec4ae8f71084a0f745f583c30ad6173c2f081548213292c21a8a950ef22a4c36e803f0d121e244c2881f12fe22144438b010d460ee439c87410e4228e40268c830a86) (ReplayFast.packedGroup 6 0x34f48ac922484b30f945be84a2831b02f40c686090ba6164c12c8d4f1dfa2a3a0c6c0bd031a0a262ce82cc831b063405e85290ac6157c35d8a89138a27dc5118a5d1e0629dc45387b5198226344c58993042622944048f7910de2e5c45f8ebb103e02447b883350c8a193c4db8751109a45641578cb501e61c5455f84f31609063605e86bb1c0234f41a38b0b132e06345448f03037d063636e859d1a9a159c22f897f0fee20146398a46824b08e404e80bd0a5204943f9818d05aa1aec3498cc112be084c3a8865105121a7216ac09d024a1fcc0c680bd0a520b542c985d309a626344c58993114a201445f881f0ad631cc4de8a1b13de247c5398cc105da086465880911ee22faa16ac6bb0b2602f42e9830b0472027429487510ca21c543d98015131a1df459f8b01205a3cb20c6c101017a14a44dc89eb14e20bb41f28cc10f6a08544c689931d5e22947bc881f0c1e3dc421192f901e62aea092c239024a3e140a2d1551509049605e809d028a174c0928bfd11f9051611c89971f0a0d34349895e824b02f429485d30b261ecc4c688090536045e5c98ed4817b10ec52f8117013a1aec0c680bc822f045c21d8a5f05aa045c304843b14be2a5c0928985103e25fc40488a514f20e7c2bd8145149e0bb421285f3196a056c56a91e4828b04944bf843b14be29e454b839f0af628f454b86dd024a25fc995886f0c8e159a08bc117149e10ec52f812512fe2c0429e814526562c520a2ca8b152e1b742b386470289045e21d8a5f152e1b74092897f160208e408b908b0acd045e29e8a8b152e13d453c87fd022e3e8451e44f596f22c5221dc43b149e04944bf880509ea1d9e6398a9089eb10ec3b48e01009a28f435d84f50ed204944bf8885150633ec0768eaf0aa6156459d8477152e12c42ce876689eb1da47008a3d024a25fc40480fb09ea0d040b78ae089eb1da47008a3d0ca22e7404e843b009a1aec092897f110a2c044b691c708d62c4415486ef09ea22ac257443b8f82302c21d47c18ed22e1c2ac86bd017a2a5c36e8a830ed245340928979144e27244fd85290f821ff471380151d5e2504322843a8ed304944bf88050e761d445488c730876293a16ac7f717dd049616a86bb0ed21f2c05ec1252462049405e86510ea22a2c0b38eaf24b61df459f8f2d122f37344e640bd8ea20c2c0438d3d01791f2e54590e3152d1da616a8a8b21c62e7216ac7cb152e1da416a482b834e190a3b4c6b50d8248c216ac76905aa06340928a5f003227d23e5c6dd0f0a1e242ce8a83003e03ec32e92a48a531bd4290827d0f961e1436e89170a5220ac47a452992fe2214290827d0dea1bc435d85290df21bdc3e5891714f22bfc52f875116121a5c23b8b35112228f2584c6510a512bfe13e86dd144e27ec251839f12fe273c4048cb515522b564e489fb15aa21ba48bc6f50a4209f429487510d761fdc57f8bef191920ae952859d10551f2e37a852104fa14a416a8a968a4314a43a886f50d762e3c3c287cb1612245c29087fd1ca233dc8ec4521922e1bd42948b8f0f0a1f2c36e8b090ea214f447a897f163e2c04541854301f6030c2628b790a41245e37886bb0a522e3c3e58b65069e00fc58486f5122e00fc3a886f1178a169c5d58aeb1bfa2f7a5b2c6bb0a521f2c01f8b09171e1d4437a86f116d22f1c5b2932b0ee21efc5e685cf17be28ca5e3c6bb0a521bc401f8b8f16121bd448bc6dd122d2d9601f8b690ea21bc49958bcd0b9a173c3f18a33175637f2584c7cb171e14a43198751007e1bc482e932b146a03b45b48d4d12fe2024584878110311f2e5c785290d761bc43e586dd16ca18cc538803f178e1fb45c88a7b002a3e1452b8d3314692fb646e846e96cb2e3c3c285290dea2d9401f89c913f6158c49d853d01f623d492d897f130234f45808885128e21bc51e854305fa193c36586cd018e05e25b2cb8f0f9614a437a86bb0de2245e58f8a8314de2f1c3f68b91002a3e1452a8b6916ca28ca3e5cb8f0dea1f2c5278a47007e29142e786dd122d1f2e5c785290ea21bc417687cb007e1b745108015206e1e045d68b3f04612f7e07681b31a9a25fc4c18ddd12563332584c88516112f366978bc58dba2c7c5194bad8f02023c045820919591f2e5c784130f0a14a437a86bb0c661b743fe90390abe2c7c41587ca971f1bd45c78b9d807e027454b4b8f971e14a43a886f50d761bc43288efb206e1214241814d024a1da45ce830b24b63cac3be8b3f060a11d43a680bf046244d48214b9d8ea202f47008a5e829b1d446f6819302992e3e37885291502215c77d84770a66153448588bf0ad61b2c6654b7b94762bac53b4b1f8b9e245a584c5511ede3772441c65120e114a637986f516d614a458f874f0d761f943b7855f146e1bd45b5803f14fa1bc42948b1f029a0f5c13e8b7b161114a637a8b6b04fa2c2401f86bb0de21e145ce86f314fa220c5e38b91002a14a44bf8885171e362451b4b8f8de61bd45b586bb11061fb47c34883971e1bd45b5827d161200fc5ce8a7d11062bac51b48838dea2dac3a78bad2656220a5d6c6f516d61d3c35d8b77068e3032441ca490df22e3c37a8b6b04fa2c2401f8b9d0e9e1bc41cf8c7f067625fc4bc898507ae229444c881f223206c40d68a4913de286c4de803f14fa220c3c0895d0fc62fac2e6856a973b)) (q (ReplayFast.packedGroup 6 0x3cbc62d864f0572203c26a885083ab010c3ae896916c6150423588a314be075435186a5152238ac63441d59ff229e4021875d12d22d8c2a0846b12e6207c4b78951117e297c69080d11f2a2a0c5fb835b144e27244fd81d5226a00b426883250572193c55043258466116c5b543178e922bb20eac9431146010c52f8ff90efa2a0c5fb8a791516289c4e489fb0f4e044c36d86ed02da07543a4830f1d7607c477b41d586fe410c1c183d704f2098420f842103aa0b9417581ad17d605e216bc59117ed0ae6409882f10ca202c2288cee853f291452a871714c508d614f863683c71ecc15c87b4839729dc51d88a70f6a03b44c68ad110122a0466b8ac0824b02f435d80870142063409281cb03c6095c75785331a9e08d212bc55903cd08d65268a3b15022a3c2f18cfb1b8e31ca0f1c0a1024a0d040e586bb21da02f437a865d1d5e24144f441cb8d760494050834121da021c0c680bd003e03ec328865d22b600544f48477091a311c0e58a3b1c762a220e5cdb5201228d2092c0a10396007c07d81250029072e043818d009a028435d80bd0396095c32e8eaf0a66353a0e5c087031a013405e86f501421aec12b81cb14aa1b742ce898683971c5400a86f5250228040768ad121122912092c0730396274208eca6f046a29f2050c0a1024a013404386bb017a1bd408e80fb04ae078c1448a5484af2a044dd898d1602221480b927b1cc614cc235872883c7078c4ee8a6f20a228c20f1c235073e128c4bf897916aa078c6e18a3283c72c0418b8c8b0ca2469a08ec0bd0dea0054912895b24860472092c0a1010e1aec05e86f5024a03ec00a8aaf131a262c4048885172e078c602857c83c7007c12b8636824b02f437a8087014204945408b531475049604380a1017a049430486f503c60ae43da898b131e2e5c4a88665148a26d42f586dd14de0bb424042b98bc61a4a0f1c0bd010e028435d8bfb131a22144c58b970c6e35344f885911326207c4c78951009a04942ac86f505da1b74601843d0e620e1c4f68567234e0f94295896d0ca2108c25981a7090a1c943038193033a022c1bd81eb1099049629983811d5e353a073c53708cd02860c68087817a1aec043809d0dea0284757812503c60ae450b89b913d629ec5238a3514ae2be46e18ad10b36167c4c680e71602229444282d68573164c4ea8b98824b0274050808705720c942c98a45024a295215cc0a1010e0ae4192ca47024a295a15cc55f013a028475786bb017a2fec4c6899116022214495854108d6184c978854c822f2634580811683c73abc02681e314f628d452b8dc315a6322a0f1c7b315a61ecc4c68991110a24ac309854d0a5611dc75440a18d761fc463280a0810f027400c8adb0d76078c39d87410ca2021c15c80bd0dea00542ed8605131a20147708eaf12ed078e35d8019017a09cc46883cd03c619cc235847106060cb419380c3068205bc6cd898d160215120f1c6bb04e623441e6815300ce07c419284710cde078c22f82b900322b6c21d445f8682021c3f98491260510ee05e86f5087600520f1c6db017a1aec00c86f5002a2b6c02687390f2a021c0508af10c0a3abc70d81e30d4e12ea192c0190d7609cc10388d1079a054c56d830301b249dc22f8739136605bc0f88153017a00547578d9b0f8626344c88b5510b22214495921b0c6e151c19285931dfe28ca22fc1f1017a1bd400c8015057210ee0b78eaf1b361f0c4c6898f1322264c5aa8859110a2544495881f243618dc2a383250b2619f41768a44864b3abc76c86170366078c2fe8a3286471c9c18142d5802a0e5468f41cb8fee01ca08ec3df190a1c544c98fb9147d02862ac811d0a6e02843b7873b0e7230d40e5429f8bc629ba0e5c9d1003e09f405e86f513a2047429581cb14de291453e869305da1a9c81441cb93a20474295829f14ee293454782ed0d4e072a14fc5590ede2744050811d0a6a14dc3bb829f145e0d1c2f18dc3131a221431b83470e721cfc39e873b12ee00547f786710cde081c107832308e201ac042849f208649ac060429f84fa15643b787390e7e1cec4e880a10616178c6e1898d10120a7c4ee8a4314e619c47108adf132a0e1c38c429f873e427c4f885e303a5072e49e87328143072c2ac87771f5e09f44e8876f014209f40c68a2f185a1c5400a41cb8db6047429b85590eee09f40e589d10ede33ac39f873923ea007c37785c70d1a0a7c1558c86839704742ac876f19d61ce44e882b90a6e007c6cc85c8823b156408e804d09e6072c04682d4823b09f40c685590eee047431c864312fa0c9208ec88d0e72047401688bc823b15643bb827d0876047431c86410b2225f44e8876f0e761ce44aa8faf186a117c0df411d8ab21ddc279804d219604743218b370ab21ddc13e84f5111a149405080150e2a28ba27ac27d0ab206fc2c887770ede117e22f80a089e71564192443b8ab21ddc13e843b096a0134865811d0c8616442df89d1037e117c0508fa08877019c2ac877709ee469431c906b023a0c9628c82d58ab2274488042cd811e022c303418d831a0b340c680bd05aa1aec80a8f03003e2da46788a7a85ab02f40c6852905aa0c9469e86dd087603ec00a8cc512b510ee36e8a6f04b213fa192c01f064a15dc53e42d5a6561d44585801f14aa096453742cd8abe2a0400f80fb0ea2) (ReplayFast.packedGroup 6 0x1da42628a0e8b8f1c6433044c583fa280c2e381fd1406026404a809701361d7421d89710d4a2f3c50d8111018613123b4c3fd0426026404b876914160f645748df88ed30bfc0fe8a03041a1b6c04a809701361ca450d86b30ca236347bb84f913fe489c8ae875c8e531a943798e648e4f173409b472587fa084c35c83e516b6233a35cc099012e0f9421143fd87fa0b0450b43fd83fa280c38c8a1b0d72026404d87270de20ff4046808b0ca21c6c3ae896f12a21cc436d86dd144618363bc87e702ea116a1fec7270e4a283c378871914360ff40fe8a030132026c16d8477162e289c71687310dba288c948860d0af11c9637881fd14061c6450d86b90e52004c86787248e531bc438987258e4a289a393c71914360ff481b472587ca41148d747198d4a2a744b789510de63ca2382c705168a2aba346c6bf041a0c9c3a4868198a20c0a1fec07100de01b4029804f00a20ff438c467f99b62dc21fec3fd14161d4c8058a2687fb07f4501867f07ae1c9c50783fb07fa0ffc0098a270e4a286c35c84850d3624043788dda8cff1a0433f868c8e4b026404d87248e4f30748d7468d8eae07f45018099012e24043aa88cf124e1ebc211893b141e1a343ae896712e22ad45e7865d13fe012c2ad8d7d18b119fe34087531d22289a1d8c3b50e721cfc33f83b10f4d1c9637d86a5169e2a72340cbd717aa01c4037806d00a6013c0288681144e1d4c38cd0d10cc114963f385248d1b285c2e7921e8d0324ac04b809b0d02285c33e861a8d030f94507868114461d744b48b9711461a341c383af0f16281c36d830f03e21cec0fe8a030d7e19c2346c3e5141e1a045118d1d03fa280c3408a231c4e1ce439f837f0e7a1a341a481c908824c6c1798dff0e2e284c8648ae700d6004c2f8930a8e2f1d7434fcb7f12d11a3604a80971c7227fa340c7390e7e1fd41da852507621ea2160c2c10cfb173c2ec893a8c2b1bac5d445c781ee27fa0fec615143e01b4037805100e2013c02985c70cc21aa43ad896f103601b4037805100e2013c02985c70cc2185450f86a903f9197e3f28a268287025404b859302851856036806f00a201c402780530b8e1984353865f0c2a253a252c39f0949197e04c809b0a521cca30ac88700da01bc0288071009e014c2e3866103fb026404a81fc8b8f171c11c86148cbb025404b8e388c87283c1cf8a068c2b026404b809b024a14a43d7827d1276285c2c985cf0c2a249c4948b0112a215042358c1f08b518362f18a128b8f287c35886510b8d181607d8a128bfb1ac433845f3942e289c2ec921e8b8f026404d86ab0b8e267c0f8896f0ce2254470c45c78d56267c5a38fa88afb0ad4177457b99b631322bbc7f10ee1087e3a8821e8acf267c54a44f5804a16bc27a882e8a7b1d4c3f782ad09761c4415f44f5a04e235a279c9f313822aaa25dc7db0fb210042fb44918526460c82541938eea064a231c44705ee428c047808b08c50b5601f89e6841701a403285c8839f114c2b5854d09aa14240a7c46f1e4611fa075c03f039e2a4407582d5152e1dec2db8acf0b7a12ec0a784f30922007c107820b0e92194c54a8a4f1572496c1eb814920f503ae01f80bd01d50b5601f80bd0b2200fc0e782d515210b5e2358daa85ab374454a41cf807e073c16a82d703a9124656784bb05510b5e01f82d5152a164492b911f08d61c3a16ac03f0179087e3fe8630839f194401f82d5039e02f410f41cf8976073a10fc03f060e19442c8803f24ae16dc1078a97043e1b6c05e82d685ab00fc52f84f5147a14f42c880cf05aa027424842d5807e2a5c18380fb05a914f62c8803f0b6e2a5c6498519817a2a5227fcc91133d13d601f84f5017a2a5452786ab23de25a45cb84ff060e16f425d8ba108b513fe01f85910b6e353454b44f5807e405454a86b30ca23e7454b928724ae2a2c3ae8ee512d113ce25d8ba10ced12ee01f80bd159a2a520a3c783028e2b8a24fc52d0ba2184a248c1d50922030c0678a5f060e0f1481e8a4f018e2a543ae896718262ad44b481011516289c4e489fb05fa201c65b88d71e5e175c10c81df155512466908a948903039419b4307952e1b741834467972e398222fcc951c7d10ee3ac8381969a1cd21a0c66f05521bba16bcd65152907560ea82d7060f2a5c54a875d12d22e5c29e878885af075436e8a9683af1ac407541d583ae0c2c0ea8a6d14f21ffc54a8a8b05ae2a0c0b38341000a0e042e2815302ee4344548865108be11ac21d8d9f03c20c1a22fca9108be1b6c22d445f939227ec5488be50ca21ac435582ed133e19cc4b7897112e607c44a8892b1a0637ac19286f91e6a0e2c340443b8cda11c48d14381800a0c2c53c91f50e8a1eb436d83810d4a1aac5f2866d08920cb21c0c7390e8a1d644b4896f16c6254440d854301860cb40f8820d149e0bb410d8d03048e2a4414ec6f105390d06375847508b60ae2192c5d50c190b5e34f81d783aa297c92d8a6d14f22a543ae8969114632940eb82b9a1a22a420ebca6d14f20e244b488a30622032c4b38ab5064a0ae40eb865e85732ad44e489fb05ae0ae2192c973103e2f04172801107b61be4136884685af3e5c65e42b98cf208e443e82270cbd07563ff82d706b629e454a8a27139227ec7fc80431506297c3ae8f951a4225a44b380d116c622fc2a081d50736))) (q (q (ReplayFast.packedGroup 6 0x272454b88f502322e6a01cc7f50071025e2ad804503920cfc3ae89e500bb259c4b48b9716c6025c02e80e30246030c55a8b5517262ebc04d8a6300be29aa04dc035009e384c4fc90d70cd220dc1974097809e2e5c4e48a83152e29b42ce806108721c3c81883991f463e3a02ecc13156a3c044ce8a62808b156c0e4805d01360f04964860901ee1d744b38b55008a051c00985350c76056404b8e1301d505660e4805d0ab6026c19f89e4828f0f040be809705fe051a04bc035009e1d744b38b5512de25444b48b9716c605645358a6d135a29048978baf096e1aac4208aa911f614c4664809682b3013c01a8c13156a2d5445c856302d63c0486b83ef02b22aba0b5c04f006a2e5c4e48a970dba10e45b990310f121e2c797864f02ca139a022c55b0392017404d83c125920cfc0458b43008a07242ad809b0c1203dc0b580eb095a129c24e8b730c8a0d020b5c04f006a0cfc1e081e3055e1d744b38ab516aa25a445c856302d6079c78083ef155e3ec40accbb71062219462d86cd06ca0dac0ac8ff483cf013c01a82af0eba259c5aa896f12a229ac5208e13175e12dc355884111f614c46cd83d70f623d2c220416b8eba259c5aa89f903ce1eda02ec75700ba173456e816a83cf0f5c3ae896f1036078c2208a4105ba342435583310495078e1fd90fb058e11020b5c7570f0a0cfc2fa85cd0ab6072407b8a4f0ace25a44b785791a122d8c579847701c631cc0918a91018615140eb827708d6447c876873d1c62035a0a1c04f0eba25a45b18c43096e046671e90f0812f40d45634039878a03dc19f81c900721d1404b40dd8b26348204dc5370b6a18ea04cc6b10645025e3d3803b88960a944964039839203dc19f87f5160d00de23886530d62120c63a84ab023212ba01ac035006e259a01acfe9006a00de55a829a806b025c4f786b5006a00dc42a803913c600ec12b8f0313b641244e9403b8072278c47e809713de1ad44f5803b007e2e443f689e713b624dc0d189d2807727ac4fd85d9007603742a64039807200dc04d89eb066e22cc44980370076155486f85d90131026e13e809b13f504465c38124813700e486a88b31126151a04cc2d513f5025e04b89e7006e00ec04d80990aae037648988b50535026e2a3889312e23fa204cc5e30b9e02f413e89ea812f00fc4fd80390076151c4878af3179102565498a970cd215e2038ca6b00c2298a037cba314ad01b60f180fb0bb5014e5448b7b1501014602780231ec20122027c2c1143e05ac027801f1425013e027809701360ff41608a1f0ab20254511859d0582287c13e8a270222013c1608a1f04fa289c0769051075a281c1f281e7141d013e04a8a2300da01bc0288071009e014c0b586610582287c0fe8a0313fe0d3c00f8a130b3a037451385e30286285c2ae86fb0132074c3518bf316163c0c32141438582287c0b589ff003e284c06e8a270bc6025451181fd1406026c4ec892716022214360855f0096234c278854c81bb27fc1608a1f02d6007c50981fd14060d3c04d874f04fa285c33e89d9124e0374442855f170e1fb40a141118d460266036806f00a201c4027805302d6198404c809b159502561608a1f03fa025450787f301ba02545078097013604441fec4a5142d04461608a1f03fa252450140958582287c0b5801f142601b4037805100e2013c0298661012a044450b827d144e178c3238d3a822302541608a1f02d6007c509859315d502561608a1f012a281c00c841302d6007c50981fd012e044450b85930e42197c06e409588260b0450f816b003e284c0fe8a0301360c2c04a80cf13fe04441a78a170cfa276449388850287404406f40958582287c0b5801f1426026c04a8111142e164c5fc89d882230b0450f81fd0fe2037204ac2c1143e05ac00f8a1300da01bc0288071009e014c3308095012e050c0888a1710aa09f45aa8a19144d05ae1fe87af02d6285c2f9867d17fa248a0b5c2c1143e07f450184c502d6281a262c577141e131451183fd03fa280c1608a1f0d6e170450980fb1416336c1ca83ef13160f4c61e89ff1e06285a2e0c577141e131451183fd03fa280c1608a1f0d6e1d4404b809b0b3a178c82889ff1e06285c4ec8619124e1bc4442886f1cc61914721457787fa131451182c1143e025c1f29185119a232c66d8b551416252c30244c583fa280c1608a1f098a1adc3a8889d141e15dc50b83fd012e026c33e861b125e207c35c44c587fa07f450182c1143e026404b834f069627fc50783e508464bcc46743fd83fa280c1608a1f012e026c513827d142e0ff451187e5163a27fc252c67d18650ff649d82c1143e289c13e8a170b2e0ff450781fd14061d44575932b13fd0ff651382c1143e1fb41608a1f0ea207f450186b719ee281c513827d142e24ec0a180dc870300fc26c85c111910b06036806f00a201c402780530b8e07f45018651070207845038095012e0b044ff875d019e2f42160c1fd140619441c081e1140e0ff410982c10eba285c4b38973156a207c19b80e30eda283c3928df9094a289c505852514450e061fe821303fa280c04c809b0db613145038381143608b43ae896f12ce25c44b98951156a2f3c40f8731066e1bc407182c10cba285c4ff876d141e1c942528a2714461d4c2fb90b287031b6c04c809b0d4a0e0454e44c58db6) (ReplayFast.packedGroup 6 0x1d4427a89bd150a05645fd44f58e9e02f404b800d1d5e3bf211ac5fb046913365cb85331a99112e0798257042d08d6006874f031a29743a88a57017a1cec7de8ce11642262a0c6c74f012e003475780bd0ea21d5c0c684d3131a2c04442886f0896154412480df046a2fc41f2864b0989037e05e8eaf09a62634442855101c602841a780de8897006456d8015012e1d3c0068eaf017a1d44269898d110a1cfc39d8235182e25da14dc29b10c90ec656f814685e70e746f1418d85e60034290818c85e71fcc3a780bd07ae0fbc1d88014831b1d3c04b800d1d5e02f43dd898d110a33ec3f982f30b220632179c73923121e920c6c98d0fe6025c00687390e7606345a8806700d223420c6c7f30ea22e8437586ed02ee05cc0b6818d06960d34940418d805a2214580874f012e0034757873f0e7a1cec206844b125a0bcc07086bd082247a40cf84cd0a9a150423b846b08d219cc10080c0801b00343a7818c857b2ad456f418d92920492006c2bd012e1d3c05e818d14de00343f886fb1f3229147288a331a6e20244c6806c801b1d3c05e80970d2629bc4da82bd0e7e1cec540800d09ea2952006c2b7101200320c6c0970e9e02f42f783e502de30b44ee85fb14a641440c68a308bf71d3c39f873b09e917ce12581668bdf1d3c05e9215057b1d3c05e875114e6247c15e8a370bde1fc472880a08bdf1d3c05e8751012e29f439f873b151e3fdc52c84f5982e049215ec0970ea21d3c05e82bd14f90eb61f280ed15ae0eb452a44438416059a027c2dd22a6110a01ac035009e13d2279c04f09e5124602784908b8f00d402792ac8b8300d40278b02822f00d408b43b9806a013c1dc44a9806a013c25445b3806a013c4164583806a013c5524179809e00d40bc4577809e00d45f541ef806a013c0f74435806a013c21a4567809e17ea0d5c0350355157602780351f01016e01a804f00b50ede01a804f076d143601a804f0a19123e0278035091d055601a804f02a9139e01a804f09cd155601a804f1f4d151e01a804f0bdd13c602780350cb5136601a8582865f013c19741bb809e00d40dd44c5809e3762257c035009e42aa005c035001512b60278ac48957013c6df400d806a013c00644a7806a013c50444a5809e16ca24ec04f1079111601a804f12e90ff602780351b450e6601a804f1db90ade0278035056d0de601a804f1d850dce01a804f1ead0d0602790f084ab013c12a4129806a04a2198c04f006a41b216ac035009e40fa163c04f20cd0b0601a804f17b50abe01a804f1dad0a9601a8f34854300d4408429b806a203a14cc035197909de02780351e29095e01a880a849700d455f422f806a013c5544217806a013c41d420b809e00d441b41fd806a013c42041e7806a013c418407d806a013c03e41e3809e204a0ebc04f1065015e0278056839b013c417416b809e2b1a0b3c04f193d056601a8ed4828f00d44014143806a013c6044119806a013c63d40f7809e2bea075c7231459026e1bc8a70812f1d4400f40718bc63bfa02ec33d0d1901165578a6280730c0c0384017878a2c1c496803b0e8a005a019c0f7067e00cc01f8045078a00e43bc87e902261e9c0e1803a808b00cc07b833f0202011402e407181ae0ca202ec75d12e224ac4b488bf172e00fc299841300ba01c404b83af05fe2e341ff878102560df404a8441034e185c2b68a7a812b0b1c14c4071807e215c3ae8969172e2d8c01f85330616104c3c68789087203aa02ec04f12d22e5c5b1853306b601c402e88570f1240c41cc86e71726025202ec35b00e225a45cb853300ba1e24818839916c62e4c02786e7012b015c470809a80e325a45cb853300e21e3442b805d809e00d44b8892b12ce304c4b488bf16c614cc5408a4d138a02545444045809e00d401f80f7067e07242ad87ef008a1d7402e896912ce0e1c1e08b97117e304c29b80711a0a13642e6859111ae1e345408a4d138a085c0e7870e80bb00fc49682c90076111410592750bee18f2022c3af045d00ce02e804500661d744b4896716c63cbc027803516aa2ad486b8e1318262dcc5d78b930c9e191c420883b11d2202c079904c81372d8c2a08fa309c611ba019c09b0eba25a44b78b6315e61dec1e280f7149e0cfc6398a91039a04642c887ab006609cc37583232341046607b833f0eae2bbc62b81d70645026e3ab8306812f298c3a18a6480bb011407b809b067e0404209809700ba0a84600409b808a3abc07b810108261d5c3ae809700ba259c17b8b5507f60b1c0518bfb060d0176757833f0202104c3ae896912ce2d8c5cb8b5500ba0f1404b82ff18ae030c06d83730efa459a04bc04f006a1d744b8892b12ce304c4b488bf16c63abc4ac89c9149e2a2c541816714da025680382fd042e0b2a02ec7570ff20c1c75887b707ae110c1c383af00e1011607b81c90ab6011401c809700d2134429b8095095a173416682f7067e0c2c209875d12ce01745aa835b075e0464220809b07ae1edc3b141198eba259c5aa8a8113762a5a04dc75d12d22e5c5b18118812b00e404b853709a201142ad81c9067e0c2c20987570b2213dc3ae896900ba2d8c5cb835b013612ac23b809502331e343c480eb809e2e4c08c409b86b61d744b38b5512d22e5c5b184130d46026c07586690f661ac431740eb8f12050c5cd409b809e)) (q (ReplayFast.packedGroup 6 0x2644dc85e5035e040469e806f073e0cec6c1842507c225740ad81550aee15ba0d7c0b701321794082846301361b746a6898112a2086c25886510d760bb42888985103e1ae40d789b90a8242a423585310ce623dc47c81f1041605ac1d082631089041605b8099020a12c4323886f0dba25144bf8624820b041412fc20d0d6e00345b0825f094231a2082c5290d6e19e411c809b00de1b741cf84a312fe26044528809128e375c0828b39089a1b4436a835d0c9a193c142833703f6029c1258872889b07c405b809901361e1425f85650982317c322864f18d219c46cc84f900d60a040fd88730496029c19842bd819603442f940b7816e1e1401f87fc816f003425a8463089a02dc2588647057a005404d83d9063e49fc41c8a34896b113405b84b101360af483b801489630c7c5424463863e291a226c0bd0a520af400a86dd198a026a05bc03f013219e429482bd002a1b7404d8f8507b2447405b8a2112fe26042b4813305da0b9442c8809128e486c36a86d104de1934199827b854209ea15ec6dd01f6173475782bd063e2a143238b6918710c7e2ec85cf017a00fc04c42bd8f0230ea154c6a900b61d7a0cec3e708690476413821681ff00349954099801a067404c8a6f0fda1fcc3fb80bd150229ec29980ff023a389c52a8b7914663abc64581170f662d8c492871c823b067404c8a6f0fda049207fc0ff033a026453787f30fee14cc54087ed017a3abc092805d070e14a40e940ff802a067404c8a6f0fe61fdc53d8a810fda02f47e48a548133067415e80bd063e2914176800d023a2954700804d0d7609f43f280990ed60aa423584b5096203fc28b92f50c8a194433b8a7d0a5207c422642a9936a067415e80bd0fca2a0413e8a7b001a047452a8e0114660c7c52285330a820bb40d9890716c6207c4928f21035e1844347861d07420a9207fc2a90cde12d463a86ee8133118c35d82bd017a09f453d800d023a29547008a33033a1f94299831f148a2a042948ee50dba3534466894d12fe3c8421e8b01070e29f404c868b01fd118e15e80bd033a1f9418f8a45150219143288a7d11ae1b744a6821a863f003408e8a551c021aec15e80bd04fa29ec0ce87e51502104c5c38345041a3704346831f070e12843398677233a1b6c0618ce8823b067415e80bd0fca09f4299819d057a02f43f28a81073e118c4bf88a5061e07c458084130a8221bc23586450ce61af4357811c88c7067415e80bd0fca128c54042bd857a1ebc092438f932a31aa18fc20d0d7a0d1412f8b30857b0af4540800d136a4cac18f8a5512c6143218fc00d265628cc15e8a810f5e0d144b6868d14f614cc75783870366352a15ec00d057a4cac0ce87f114f61c8c51942bd8f5e104c050419d88c629bc0ce80bd07ca148c15e8a7d0df61ed44ea8600857b148c519819d017a118c537872313a229ea0cec523033a1de454087af1bfa118c537827d063e29ea0cec27d14f6118c537838f0a4628cc0ce800d23a229f41eb82bd148a45345028a54857b379c15e88ca8a4700347d0438f9f0a06748e88c3b002a0f5c13e8a7b1466118c53781b3001a2b846ea8809148a233c8a68cab14a906760ce838f04fa29ec3d7846314de1de46fe8a811f0a0c7e5d58a32833b0e3c0e8800d0ca21abc0c985cd04fa29ec2318a6f0fb62cac7c2819d13aa28cc18f914d0a450c7e51986af0ca229bc52283511baa00546ac831f1fde31a427c8670871f17343d78a7d0c861de46fe846314de2a041c7853d1da22912321c5cd14fa09f453d846314de003432f83d70a7a291415e88cb1bce30ba29ec27d14f6118c537800d24fe453451989d50a473e4c52a446388c600347468a451f421aec5198b9114aa148c3bc8f9b2112173453e8be723a231b420186d88a4709f40068a810a663ba468783950b9a247400a4463801a3a34092440d85fe43621b7c08f0116082215fc7790fd21e9c3d486431b1e14f427a82bf17421bb40b9836f0fae103423180890692296c7cd8a3886df1d4c01f909b0412148c8cd8d9306dd0afe3a98be7057e1f72321c7e90ef21ea43d386db0e322ccc1ff8a69151a1bcc323803f14fe16444e084f5109221bc4a389190c851c663bc89650fd2103454686f30c8e00fc53f8a870e32296c19f833d1472292c3538ca71272224c6c447198fd210342c88a8d0c8e42245ee8a4b069228e2360cb6f17490d2e13682670aed08de1a582368d7328cc2e78a348d0f239c10b467d80ae2382334c2ed14b22ddc7f08d6e8cbf003445b465d91d6059a32dca9f18e5190e08c862c8c37003413e8b2f0fca18145068bd281d703ac5294619946a03b42bf4605801a0824009924923a117ee32b8d7e8a132364117430d87320daa159c2570b8108d652a80a314c5000e35280030c8e1bec18687b3131a262c40289430d0e142463740038d4a2efc5fd8c490d4a08d45af818f03fa23c411786fb18de18b447f878b0f12059414384d70aca05ac00184c2846b191c37d82b3131e366c15a82bb046a35ba159c6fb12a22bcc39782b319b90d4e329865501ad094e0fc83a51911048e091812104a60d4a2f7c1590f6d148637286e302cd13d654391bd0b9e00fc53f4235923625320d6ca931d5a347c52d418d88062f845084097836206b499b8166801b00340c6874f012e14cc11a8eaf017a) (ReplayFast.packedGroup 6 0x4d200fc01f04fa02f40068559024a086c99581050222026407d80150dea01b44c6898b1012336c5298cd714590446006801f04fa02f42ac81250436041499585630222294c1d68a2c8223238c11f8a30820b00340884077823a011a00fc10503a6007c03b8031022a068c00a4105820a003470041d3820a34b41ae4115820a0d7417f8031007e007c2d3800d1c021aec08a85430a82030c235825f03a63ce448541d38b4e1e140e984cd1249097e02690cb1dc5074e309852b1986153208ac115003d068e2d381a312fe22245188d3b0c8e29ca0d1c809110a0fb47988636827b28ac3e28a42820b041403b803106ba00fc04c801f001a04f40e981a316f229ca0e9c13d020a00c4080835d007e026400f800d0346074c5bc89b083a7169c0e98b63172e22fc23385411a4610e42b58451046319f423741d38b4e242c49281d30a862c044bf8e151a464bea0e9c5a7124a185c48590df0302153423d80d101964bec0da83a510ce09a4325824a8347169c3c28c7f073e13344bf8269121624945808486827b041403b800d03a6294c9958a59147e1a9c334410580ee00c41ae801f0b4e041409e8a59176633ec0768377122622d411b8a3f043a0cda09ec10500ee00c41ae803f0132007c2d3893711fa304c50a92a2820b0414516807700620d7400f85a7046e0ddc2508c7e820b01dc51b803106ba007c2d38647007e026451b89a1145a28ac10e8fd111ae1cdc4378c5b2422242c48c88fd05fa15ac7e2889709aa002c2ae884304d609942bb407786ba1b740828077006200fc00f85a719a225fc4c18b01110a24ac2a0861308d614ac7b3847707a90456580897f21c5041603b803106ba00fc04c801f0b4e1adc328823704be0ddc18e8c7f12fe260c58088851256121c437407786ba0414006932b00ed04163f681a280ef00c400f835d0d6a157c01f80990b4e003403b87470e92196432b8d4d12fe25e44c18b01113224ac2a188d30ada2764061846b025614ac08a80c080ef3e1428b8031003e0d7435a8d3d096a00fc04c85a7001a1e1408287110e26004c11889cd090604f466f8be1257225e444c8d4b0ada069c03b423186ba1e1400684b50d6a3e1428b81050e221c4c0098031003e34f401f80990b4e364c274874d17c24ae48af897f12f21a74442889908ee352c2a7856d034e038c03bc12b00ed041601f81050d3208c48af91708a2f00c400f835d0d6a34f42d3800d0e821e043de8697257211dc6d944b586ba00fc04c801f0b4e00347c287bf0f921ad49958031096a1a6c34c8d4d08ee120c3a387490cb225fc4bc8b01110a22642a1854f0ada030c5ca44b5970a4642250c97f0f2e2e9a134c5a700c2352c4bf897913062c0444c892b173e150c2a0856b0ada127c84180a908a205fc237800b11b6217c105844d0df209a46bd44878a9a2e4c76589d8889b02a40ab81348783174c5168a531042344a1b7c6c30f650d7600f80bd0062169c6a7433b8d1a363423a83c0863b28b4772890b19f5007e00689b90d760d7452b831d017a04949958a3515f21434538801f0062342c170431d86ba295c006803f16d20c7411b932b14e22be46c1431d8dba291c01f809916d20d7452b89b9063a074c5388793073e0cec01880d101f20f841f185c303f215da18ec03f16d20d7452b8af9063a1e4c538435d801a38041b7803f16d21b741ae436f801a380435d8785024a453410683450d1a1ff41e08e81003d0d7651a80311cbe33ea1a6c29b0269074e0068b78803f007c04c859d03a62a2c18ec6bb172200c457b41d3946a2a1400f80990b3a1ebc7a8812500621e440e98a57070e0172086c335198e0432180c4c1097a099c2f942e191fa228478d42cf80a600342ac86bb1675090e18e8243045d06fe0df81b684c71c0c10c8cc0839707f447d41bf83ce21b20d7c80d1e010166298805711f5014e02981af0d762a5c0068125265628ec07681bf03962a2402c890b110a2d8c4c68be92506389c07d8533202d06fe51d8053152e29dc453825f14ba255c1e980fb071200520d7c053001a06bc9958b79037d06be35d8053147603b40d781cb1512007c02c8885131a188210dc00d1c3a04920e5c00d218106be0298a970c5e072a029c00d007e09f454488570a66014c9958237147634bc53b405380a63bc4547405380a634f435d800d265606ba0f5c2cf03d5014e13e803f0a6609f401f821b0fda014a10dc27d007e14cc42b8f8514761aec13e8a89007e02645758d0f14ee2e4452e41af807e026413e8533149a2a2452e89c5001a2de47d08a7710ae3f6c0d7846b0a82484469c88fd120e115c3278ab5182622644548cb50ad612f44ae84e6835f194401f800d1e563cb463490371b2607a43de874c82ab00742438753233504161b787e30fbe003440040b7860236f2018c785016e3abc082806f024a003401886af1d7e194407d8883182e36346cc830308e6172c85d4105816e3abc07d80151e1a02f205bc0b7001a173401f87ed123a2da400a8d4d12fe22940aa806f072a31f4082834d0d71055669680b6820b02dc00685cd0fda247400a823708c6336c49981d118e612c205bc0b716d20b8405b8b690dba026c082846305da14a46a6898112a21cc418f810508c6026c36e8d4d1302254410d84b105da14444c2881f12f222644528b01016e))))) (q (q (q (ReplayFast.packedGroup 6 0xb4e51987ef2286111a164cd57206d0ab616987ef064e0ab410681c905910b4e3a987ef0e8a068c1df9097058f1c4400942ad94660c9c194820d01860b240d3827f93aa042a128c241013229fc20989b504a229f45508265813229fc3558a4504bf0cf419d42518dba2a7435287290de625a44b787e1103a2e5c4a88af309ba1e2c818872f0e0e0594256424184822a02127c967156a4002120c7f5013229fc4b280430e8a41fc128820f041a093c5228067234209044b3899e84a3010c1e2809914fe0c9c19f82411681093e0358e090c29090655a825e8457078c436421b9e82082c1974041841a086c02041d987c608ba0d6c5f7100105fe1ec8389033e25cc40f842112d2228c188815b2006024465288b906ca351c0ec817f01523daa0cfc0991d9d066e2d7870f0eba138c8408968832b0eb46a6418d818e15120a6c967182625bc4a88fc1222238147324123841a0cac19380c3070e151423d846b1b1a29f2090c0990eb629fa08fc03f0f5e37f453183ff055a040c08dc03f021b02648688a7e82072a4401f8a7c81cf03d419a818f1a1103563ae8967175e082c25b816681671d744b38ab516aa435c4b488a3172e2c3c7308335096e32041638d0880131ac451e80ed14be033c05e8a950cf20b8455a8c1309fa0cdc82d8edf13fa154c0c7821710fe239c23f8009089e089c213824110b5020e1a480d5023d02063588651007e1d4c04187cf0102100c20380b315360834838843f08ea11c4181874d016a0cb400282ab1b320f42059c6510ea61ac40c980830102101c20181950e221f2416c83d7047219e405980e704fa0d54081821305b6451c24b84950c81040e199810d116622d444989730aa603b4081410d866622b445988b51146235c449897304fe115c08180ed13fa11fc47288e91052012408680c70c9e0a62081c75d1471039e01f86b101ce1d5c04c801503a22f647ef810308ee0be4109824f066631a4456846b16c647842c9854082072f640818ae1103228c435c83d50b260532081c8ad1166228c44983d51449039e01f80e708ee040a073c561007e1ac480d82f904a2084c634846b024502ce3588651010602042038403032a067c38887cf07ae066c059818d0ea6012c203865102360804184874c81671d4c99586b10ca20204201803f03261f243e7819f032a012c07384070e220b641eb931f203602cc34a913105a619c2073c6b10ca248a42ad80e7024205dc33585c88337012c01f86b11b26063405a846108ca12e401b90590ab614e20c6c7532656012c01f86b1023e04842ad80b318d211ac24682f90426048e5c090b9024502ce0f8824f05b611dc13280b30eba270453f90b909ea296c53a854d029b0e244428276816725a44518f1f00de329404d40838ca21ac43a98193007e0f5c8c986971d2644f4109822b090a120c0cf8195080602cc3a580b521d60634041932b009605320c6c6b10ca22a6c106907108d6122c246832d0f3e00b431d85330247150445888fc81671d4c749913d032a067c0cd86b10ca21a5c24191930456064c01f80b315360c0c1b4846b091612340608c170ef21efc0618641035902ce3a98e93227a100c0ca819f0d62194434b8483090a464c1158193007e020c99580b3031a11ac23a848b091a048c06180d50b9218ec0d6c5331a4247120c6c75323261ac432886971d2644f40cf81950806121404180b32656012c23b82e7018631a40f8824f024e156c0c68a5b00de15e20c6c407007e063446a81ac85cf0b9c08f40b380961d4c995848304561ac432887790e9a02cc0a6c11f0246093c2468c688107101c20187530d2e11dc0c9803f01060534859810384ca2f640818a6f14e2026c51885931a1d040e1c4810284cb3ae41904103a53e040c48440838806101c01f83d7010609f41328a5d147628441e9426597c2099494f875d12d22e5c66d806114a9020e0418523803e014a041cc0f0a663064041826519322f621bdc37b06fe1ce428bc42b04f108fe19e823e840308043598cba89ff3f0437c822e89d345bc2fb44d58126186a266c56d0ad602a426084bd0ab912d64378276846308345d080051049001e522803f149d000600380010461089611283e1066512862ce89b50b5e05aa23dc6dd013229fc4bd8a9c88cf25cc40f8967156a0f8c1b8842083071c7c254841f03061092228cf6903990fb60678b63136a15147d180cf16c6150c2d885af172e348c0e688df019e2d8c2a185af08de15121d6c5a70d56267c176896f12e6254440d881f00460fb422883ad083e341c3c3816b1a0637ac47c89be875b0bb44cf8973103e25bc4a886ab08a20eb46b74451874643e21d6c6ab133e25bc4a883ed05da206c0118973103e25a45cb85a7075a01e40c184250f0e162a1f6c6e70a7d008e011802704990eb6161899f12d22e5c37b820b02ce0e84601435d933e25bc4a886ab12e6207c176841f0f0e340c6f5850712d22e5c2ce89b50b150c76434826b836e1092134c6e922ca1e2a132ca3914d229fc6998a5a84bf28cc8008a62847f0834340902e84370d4c8ce41d394e6007c54781d3247e28da0e9c27d150a06cc01f801f151e1f943bc8a7d0b260034258865f0c2e313c1eb892f14b2207c8a68de71491068e39f87450975047603e889e822b13fc5244111897a166c2b5410590c2) (q (ReplayFast.packedGroup 6 0xb2a0d4c09914fe00d40868a7d034a17fc3ae8967156a25a43a98333042606a420182090d42191446b41a98352026453f811b14aa00d453d810d14fa06942ff875d12ce2ad457089711256304c4b7895112d22d8c3a987e90ef2068c20989b50fb61bc43558fd7032a164444b92fa8353043453e8035034a17fc08d8a55013229fc53d875d12ce2ad419a89d501e603d41998c1312d222e445187530fd21de44da8a45069206a43ed8b2b037a11f41c383b50042298c47783b68353043453e80350bfe026453f875d12ce2ad419982130806461c10441a5821a29f40cd8a830346026456e8a7e834700d40868a7d0b9a3abc0cdc7790fd2363c3a98be7178506563bc87e9231504862978e0e82370484132811a8243026453f803313aa00d4090896718262ad44b48a7b05fa0f544fe8f2f1d76416c343847e824716ac37187e0823b1b941cb8e76823729f404c86a514fd042e5318dfd1a7d01160d480e9021500d604c8a7f0eba01144b38b55032a00d40d18a80806b011404c8a7f006a29bc30489b50eba25a44b3897316c62ad440f90a51a0e046c52a833503360fb48c2822b25f1046e04c8a7f006a29bc3ae8969172e0114304811b148a0d746a6411b813229fc4da803514de1d7467c8a6305fe046c4b38ab512d22d8c02281230686275419c8c81042611dc0dd82f914f9046e022803514de026453f875d12e6207c683896716aa25a45cb8a8307ce0f7408e40458236026401a81a50ff61ebc5408a7f14de1d744b48b9707ae01140e086a30d561a945228a7d0ea61b742518c03223a29541c389ed1bfa0bfc441843f06fa3b0473941c1813229fc01a8a6f0eba259c609818f034a2a044b7895103820b941618d6e831f062c0c78550838302640d28a8114fe1d744b48b971a9a0694540811b013200d43fd87af14fe29bc3ae8973103e259c6098609136a1b742d7814d045e082c2a3886719f616c425384a1074209aa0d2c03502361f9c0e0411b834a2a0408d803503831a4c54141a5813229fc01a8a6f0eba25a45cb83d7008a26d40d283a3074210540e085910dba16bc25088f903de1bc437b87df088a2a0a0f7c967182625bc4a880450c121cc429586390a62156c4ea89fc838302646498a7e834b026473e8a7e833b2ebc0ce41959b362a0a08ec09914fe26d486980d4808b04740d28a81013229fc01a8a6f150617dc022822d19f2298c4b38c1312d22e5c2e68cfb0af228cc23b81c113be18a40f78195148907be2ad804b0d7e12ca0e0ca81013229fc4da803514de04745418753037629f20d2c11d1506068e3f3811a823b02647d98a7e808b1bc401a8a6f0c12026453f89b5008a070454185f70e2629f4352811b15021b74114875a823700d453783cb044229540bf8a6281670e7c20581ee808b1bc404c8a7f0f8e1c9c5414035808a068c01a8527059a1c6a022c0350346026453f85f70e26434453e4035808a2a0c08d80451506026453f803514aa069c83f8dfd0cfe2a02022c04515021b740594045808a026453f803514aa1fd408e81c9146606943d6838716e9069604c8a7f006a295408e81c90b22258c690411d806a0a7c3fa809914fe068c378811d1c120f1c17a84470eba0f5c5ac411d8fea011436085370c7d0116022819e81c704742be40458db602cc540896716aa068c37889650efa0112059c09914fe068c378803514aa104c30489b5034a1aac52280b30eba07242ad804b0eda0d245a189671cee038c0be8ab5074e0e9482d80d48167026453f89b513aa02ca0d2c09914fe1f843ad896912de259c5cb895116aa348c3c583a70349070637885cd04821eca0d1c1a315020b240d18a810382298c1f782c683832ccc54141a5813229fc4da87b30f6a16bc0b581c111f201ec15a901c8347026453f803514aa104c4da86dd0346067c37a896912de259c5cb894312a22d546918c031a9a366c5fd83a7034a0aec2d781c1831e059c0b5820b113604a428891750af9069636986d50c9a135c285865d0985068e36e827f006a295454187ef03461f541168969172e250c66d8c03034a37f41c38e6d06fa29f413081c0845b026453f8a9d04a2267c53e822d14890a7e14f82c98efa259213fc27f15060f5c163c0991d2229fa156c3fb11d909fe1eb83ff08061004531801304fe1de40d38a7d0cb6291429a87ef07ae00d452a82ad1c1216fc3e883c7070228ca156c4010bee1fbc31f84291d3509fe01a8a551502336c45689690666084c128c09914fe267c54e8a4514fa1d4c8c9424196ae067a08fc08506f500d6120830b082600d4541811f14fa0994128809914fe090401a8a83023e29f4132875b12ce2ad45aa8969172e26d41f78bb71f62086a128c09914fe1d6c4b7895112d22e5c4da86f50dba300c6a68d6f1cca059414684dd0939047e04c8a7f006a2a0c37d8a9d12ce2d544da8f4314c6389c1548a44806b00d408f411b823629f201ac2410dba026453f82510c8e193c53e82650eb61f844b48971172e2f3c3c59031070e0ab419f80350592069a0dcc3710371069e3a987ef077e425c16384ba806b28cc0b28241034e09fc063803484ff09fc51942c9813229fc12082650eb625c45e786dd12d22e5c3c58387055a0cfc19e8967156a1f842c887ef05921bc43e68c071cc90b263a987ef05a610b416482f10fa9) (ReplayFast.packedGroup 6 0x14c3f287710d6a037a018c03100fe01b4080801910f22064404898d033e472405e419f806203ee00f80f781be014a018c07f00da29c400c8015001a038401887e50c6221e452b838907a500c603f8053006201b408080190f85038603f80bd0032005453883df00da04046cd898d10122062036c07f001a28d4995807f146a01b429140df803200343bc87e509a9029e4c685b319c100d6542929d2455006629180a701be01fc00c8035013a2b9456487990a5200142c880bd1d5e0f5c3dd898d13222c04442892b191e121c0a240a781be01fc0538035001a29cc00f8a711486014c770865b15e60f5c4c78b2f19c602f206fc07f00320c2c053800d01f6001406f809b021603da06fc07f01c22b942914019803201fe00f82ce8033029c03f8a530032148a03fc529001a037c05e8523013a00640028a571b860a2c4c6807f1459037e01a87810fda0ffc32f40a78eae029c28c801f00a6006400687e5082630c435d923f0a95029e20980350f5e0f9400f8053059e027400c91c91d5e263458080df014e2fc2086c0690ad5021e72d8d5d18e501b691f8086806b007c02980350fca30c401a801f00a61f94564801902fd00d600f8053010e02f400f80530a52006416780fb000a1d940368eaf131a262c01a8809021604342cd859f0b2626e452b857f01e614541cd8f790be505fe7c2835103a105f63c0808108e20c141be411b90de15bc0ed811388b2095a086c0bd000a042c6088993103e263440488a507ca043452b861906660c3c06f834f042607c420f86b7145104362c980048217164c538403581f600141ad800d0eae042c01a8a5726560f02085c00d01ef4cac1bb40359822183c20788af131a262c12481df114a22fc2b6856b0156061c22c825710c6113401a8134814f19e405e80a7122a262c26940a79d5e02f406f84d3131a2c0442c8809110a2fc490d80a70aa22d7407b40a7a1aa452419b4099a28a154204bc13110de10ba03bc01514d101a626084bd0be5011637c8f64806b0e7418840058236001434982c6800b0014540809914fe01a452a8035023629bc4da85330eba25a44b38b63172e2ad460990d311121e343c48a63070e0e8417f804501860ca4196820d06b204042a084e302ce073442780d3014e27f41984045813229fc01a8a7b0eba1fac4b4400580d229540228a6300ee00142688387013229fc01a8a7b023629bc4da875d07b225a44b3897311722ad440f8cd506ca0d9c210841f050602ac04b4077a0fe2a0c03b87490e7e0c0c085811b14de026453f875d12ce2ad44ea8cd4821700d40858a45041a20945d081130f5619d42398b4a8217026453f803514f6046c53783d9136a0bb44cf8ab912de259c4b98a7d12a22ad440f8df91f7632c40ae821304320e2c152906f0de240da03bc09914fe01dc51982d1148a1aac3b0809914fe41fc03b8a3305a22914355811b14de0bb401a8a7b136a25a44b7896712e62d8c4a88ab51826207c1ec8cb11bf233547dd815d04320854079838b054a41bc39a8f750b223f041574077806a29ec08d8a6f00ee29141068817065901de08d8a6f006a29ec04c8a7f07b22f2a022ca8300d229540218099006a046c1dd82ff06b641fc5378a7f0eba25bc4b3881b1826011451982d1148a0bb4355810b03e2081c1078077048e087453e8753175a153423b919b0f9209e411a410b87760bfc19680db06a62e844cd867480ef026453f811b14de00d453d875d12e6207c1768cb10d5625bc40d81f1048e042c10c85d700ed042e355824c808b026453f8035023601a452a83bb14de29ec3ae8973103e0bfc1ad907f0f0a26d408081b302160114146842307ae35648ed8151161a0ca2085c11b14de00d453d81b30202026453f875d12e6207c17f84211e420f5c5228d59041a42d2022c0450b52169412a40458eba25cc40f81b30d1e25c44958bcf12d22d8c30e852d0a5e09540b08549008a3e8c5f6822e80d32a0c0868a7d0ea605f4540811b14de05fc6fe81a900d2042c5d08153023629bc01a817f14c6067c4b9881f12e224ac4b38ab512de25444b488a316c61d4c0d1830f08ce07c40e081a5012225741eb8a45175a00f43598e890609070608d8a6f0622032c01a8a7b00aa14bc2d286130c3a17340e0833307ae10643f186f10e61070601a8a7b023629bc4da80210022175c2aa41a3806a29ec08d8a6f033e25c44958967156a25bc4a887530736069429785a50c3a105c20d8333053a1cc2034c11b14de043453e8a8302fe05f45408dfd038201a426881a3073606920d1c11b14de067c4b488a30ca20c3c0f88671034a1acc4ae8a4480d3046c5378099006a05fc531819f00d225a445191350f4e1eac5a587ab0f4e377c0b684050f920e0c0d1830483832a0c08d8a6f02fe043453e87530217364c08541bd88d6116a0d4c6e10dbe06960cf896718262ad40d2896883471d4c0d1919a834b228c08d8a6f136a14547978cb51ee2139a0d1c75302aa119422e8013217e0c5c2038387213a4652034c035175a09e40348065077a1e9c5a587aa82fb1e1404c8a7f006a046c53785331931046e01a8a7b013229fc08d8cff1501046e0d280350bfe043453e87530fd21de40d483d70fb62cac0be809914fe046c52a8a7b0eba25c44958967182625a45b181a3082606542c88cfb112e))) (q (q (ReplayFast.packedGroup 6 0x2fdc3d3829f22690d5e0068efc86ab336c67243538caa37da1a8c6510d6639ea1a7c0e10f490cae15e832a86970ca41938347a3b602e21a2c04101fd0cee37086df02cd045e00680fb0a32067c5fd8591022d0ce693680b6865f194c3a6432b853e01aa05cc0b909110c861ef832113162e0a190c8b9117e04641b2431f8fce0c7a184c57901250be61848a5d00da021c17c8c92863f1d4c18f4309861202a452b82f30ea61de43f38081063f13a43ee430986121b6c0548a5705e60c5c36e8a5c862f1ac4328860c861301b451f86ab00620bcc3288a530152295c3a986b1133e25a44b78967172e25446098d031bd61bc42838697061211dc84890b2861326a41628a5c8153021c036875d0b2625c44958ba312d22d8c2a09083117e0374797851501510c1e23f80d310a623a217cc59d14b90bce0ee8a590c8e2a8403642f1874205aa04cc5930c9a193c0e7890b0132437c165c8e501e60a620e7c64f0c9a2d8c45f85430a820444054c56d0152002a04cc90b124a26ac24f900e80df164c46b8c5b013221bc485892511fa03d448c9007059500c617889711256259c6098969172e2f041798a57082626a4043806f1b12437c0e78a5d006238fc70a878d052a2432179c2f305e1073e04381950b2225a45b1854112ce304c45f8c5b1d7629640cd85cd039d0bce5998a5d12d22e5c332808685e31d7403642e798ba018216dc75912d22d8c85442d98e5e137c39942518b9e0942151c5d905450906032824080071b7400141558e220552116c7e904590b4e2b18606859f158c2e442cd8ac6171200dc56300350b262b18d92858f158c26740058b1a0012161c58500090afe2c4800482930524002413f827e001215ec5bd000905060a080048577131c002429f8b76001214ec5f500090a2e2f88004850716e4002427f8b6e001213ec5b5000909ae29d800484cb1dec00242638f060012128c593090d009601284cc8047008c255424987ea098a123c8f3012509061558fb4807b1df401e4155811e055211bc025057900a61a18602801700a400542358eb2024a013c027092108b61e2835e84571ac426442298d7e4a1a10fc6b10971082632a912080830d0c02041e18ca207820f7cdc901f507b63c08cac83bf310c07b41dd953201b20eac47120b1074e2c3800483a3163c002400d801a13d20e0c00d057d06ce00681d4835f003418341ad801a13ca084c00d021106a60068ad88177003405d41a5801a47120d1c00d24f1067e006918c82ff0034630413d801a0d62092c00d0ff503fe0068a4a81f7003454340f7801a2702075c00d14e9038600687fe81bf00342b040bd801a0d5a050c00d0ff1024e0068a9280ff003474f406d801a296a029c00d147101460068754807f0034546403194ba165c52b401f950a2a3c2cb92048033003401f800509ea2a4c756856a802b00fc73e800d0d12320a008c00d19ce06b43f1400f8476003a006c011006200fc002800d046e2de435d8b91003e014c0ca8591003200544d48a2d1a7633ec327864d12162d8c45f85410a86044406f401984fa00442e684630336422425840158022007c02981950b221d5c7ef8779046e1fb401f8005001a3e6c51592810ca20054485854d08ee27a434e81ed2229005600c801516c6228c45f8f2f0a2a150c7938111057900c60928011001a2c6429140118032005403f803100da028411c801114a6026c0708a3101da340468780cf0b4a0e441c980511349004605e8019002a0f64049880906661d5c008851901d621bc34181d281d700c418f8db0817b006400a83d901d6024c4048333042622941c480a10d6e02f41a78773061d02f63ab80110a32028435b8019002a0f6404988090666084c01f8031110a00341ea84771ace1a72049c0310032005403f87570022146401f800501d60e241ec80a1001a22ec467891912fe0d9480689c705e6107c17582e51692014c3f287790126181418f8bd30de203dc58e89a1023215dc13782a50b2a02f425384790a2503de3ab80110a32006401880eb002a0e2401f800512fe2d2407b40e181fe0282008c03101d6006400a838907b2028411c8757063e30f40d7898d1316264c12480f501e622bc45c881f00220d940ee888501c103ae0368019002a0f640508031001a1d5c0758519007e4cac5c540eb80da0284018800d265603aa070c4c5076d028607080fb01410386050801f00a61f94036817e81bf031c00540bd873215c2036c00d1c0201b2043c03f000901b603686bb001a0d148a6868d041a39e4291406d817a01b404380df0141021e0188019002a014c050803f000a021c09e40bd80da00c400c801514e628dc6ea8a48813b1b4c1a586d080db148c03f8d3d00320274018831f001a1abc328827303fe019c1e6806d0fca1de4049863123ea275c29c804d139a164425c8477014a153460a8ccb1a7222140128453124e420c327800a80db01b43468124813b00fc04e807f043e0492036c0bd00620c7c00c80150eae0d141a3816f13f206bc4c689911326092407680f516022024442892b103e15345188a2b214a3b247bd91051f76115c1c584e68063038403f819f003200545388031148e01b408088191012233c6a2805301be1de401f88b3112603b44eb85530d5e11dc4f4419f833e00c4036810106a1067e070800d003e) (ReplayFast.packedGroup 6 0x92c435887d06760b94158d10b044d00a6887875d12d200a475d8a908053443c3ae8967182625a445f88a316c627241ad867907a21f4c28a802914be2dcc7b88f2f02d20abc077c0ef097e17844fe857101e60d32077c3e101de0762157c75d12d2228c7b8851512ce304c3e98973103e2ad44b78951128622fc5b1833507aa024407986df097a04442cd90a90daa178415782b10e6105a637c8fc109fe03be10b829911ce03cc8078552805319e43ae8973103e259c6098ab512de25444b48b630442182418582ff077603bc36d8ba10052442c5278be5008211ac7af816c8053054c1dd82ff0de21be47e0820b10ce00a41eb838312c205a405b816d241202140f584830efd00a627e8101005206dc6f28a4e87a31ac4110827f030e00745d0879f14be00240a081c502f6030c78d4075923e3a3a00ec27f0efa0bfc1dd83d100ea0dfc821801d20e5100e27084a4830f061c625845a803b1bac5dd91d3003a132c0e9438d8a0614142bc418f871a10940ad815f11e506060c7818108450b96172868f02ba4be21f9c2d907e5100627184e50a810fee0d487b4853b06a46cd4013853a004a1f9c0590e650fb629884a70e690f8e2f680f51a11061e132827f0f5506062f281811a1103362cf80cc815702ac0c3817887ab1d744b9881f12ce304c55a896911461f4c28a8f2f0122139a096c77d17421e7c0a0812c87a30edc03a43cda4da476c83943c99116059a04ec0f7004e1bcc04e43c1826248821dfc3db1fa906c60d8859918810ef6797824a876f05045d043ad9376297a1c9cb4513750e0e1eb80a302dd0e060b78d9b036507661f081d88603009c07b86d106021b4a1bdc02701ee21244378c8f128e24641f986d3013a167c08c4377994201da1b7c0fb1c5e1462007c00f0665086610c8314859f167461c4127810e012c0e4855b0fde3a140938b4302ee0b3c2fc85371a090da60a4838286bf16a42d283ab03c623121aec5a51df215221a9c6511b2d0d3e8208256825344bc3d981290f690ca60e4855b015d0c865aa8baf1c2608ba160c3f507ee0b0218ac0f501e606b20eac83f0531020e359804b0ab613b410092f50026087c66f8082815f012c7428c45040202bc24181d4861b084c3bf42f58e263a4a155c2f50556484a161cba10792070215acbfb1a9e26344c585b1110a3de45cb85150aa2348c07985f2851f1cf416141a18bbe17743d88733051e0ad40714127824e068431e423b879207fa108c141000907a635386a501fd06f66c4808682ff024c0068d4e82fb09f4141806a8277033c99e412d86fe1d2c15f411f8c9a05fa03ac27f1c15009e08f80750c1203dc36d86dd012604b407585250a3206a46cd898d1602009c03680ef9c16164470485bf041e2bbc91340279b36264c40f898b0a2a263440488a50dbe1b8486a833511ae3cbc7b88237067605ac189824b10d2009c11d80ef01ca1602096c11f0dba024c3be80750db60ed43fa87a6823f05f403b807501ee1b6c36e80930dc21b7c4b28b3304ca146437a83ef023e2ea42c8812d131a2ca208fc07702fa01d436e8093166614641f7896504ca1fd436f86e101ee01b409d88a1023d05fe327823682772cf462d864d0c9e1b24186411f87de1b7c37086db1ee60cec08f83870f5a164409d812d9ef221bc32786c90d8e0e6444a411f8622032c0968f79023e21ba096c8bb131a04b20bec07700ea03dc36d80eb07b205f403683890dba024c37086df02fe146437a8d9b198226344528f791ee60084257417f80ee01b41c483d901ee0c5c01f8647257a316c99e8d43114203441118451061d04b61b38365026204b4362826d02ce1eec2f3820a82fb01dc07583d900ea182436d86dd01261b8436f83cb0a32366c4c6899310123de440f817d03c21e5c01f417d80ee03ac1ec80f701fe0bb4882900513320574211856702ce21a412580e525f1047e327824a80eb01d428c8087023e00fc32386e10dbe05d20abc56b0ada13040ab417581f6164c01f80f7001a21bc9088fd11232316c2b688fd0a86055e23781570cf905b6194832d041a04f208fc0750a321b740498779023e01b43288753010e03ec36d816d0d660d4c1a886710cde145c0f8846b02ea1fa4075817d00ee0e24187859316cd05f635986510cde11d489a817c82db01d428c86dd01261de408f806d0ca2021c07d86db0d62116c338846b02ea164c0f885410fd2241c07588a9061e0e1c1c487ab02da01da08fc0750a321d4c04380fb0ca2164c36d81e1023e0034358891708b5047e36d8651040e17f203ac35d00ea01b40bf800d0db606f42a0811f11f905fe3d780fb0db616442d38593012609943d583c5069d01d63d786db00ea01dc36e8117012505b63be86710cde26540ba84f70f420b34032816d042207a41c1411f96aa0dbc62d407580ea0d7432887af01f603dc36d81e10d6601b436e80930cde047c07580e102ea1df40bf826500ee164c1c48320823f0d7436d86dd01261ebc0f0806d023e045c03b411f8db60d7436e8093023e194435986710dbe07840368d9b131a22940f88315131622e47bc80fb01ee0d7c5cc80f501e6164c28a848e8107070c041411f86a21944359866f06a60f5c359865108e207fc1e483ef00ee0c1408f435f81f603dc00685ee86bb0d5c01f434f8db616441a7435984c6)) (q (ReplayFast.packedGroup 6 0x34e2c980990c1203dc00680d3064a358c17e40d38b2602d4456890b124a139c29789d8816b2d8c0698fc5053502762c9886f10e2484448c892716da025e2c985430c1203dc006810502ad008601680eb003a03ec3f3822100ee0f643bc88bd070e021c01b82f9004200fc3238849267a025c4a380d10139008601680eb003a03ec3f3822100ee0f643bc88bd070e00dc04382f901ee0c5c5d08153093602d44568cb50216166c01088a1114a2cf462d82770c9a193c08f402180aa0f6424d80b5115a32d46fc8cd5119a0f4c18780210262193412b824b10d621cc97c81fb05da1072098c59b242221bc25a846d1176047e2f08582821703dc1ec849b016a22b465a890b0216228459e8c5b06ca1934327826709cd042e07b83d9093602d44568cb51bf2335448588cd07a60c3c18880210216193408f825705d621ac97c841c821703dc424886f128e22ec180836509fe0a140b540b587b2228c45c88bf1e5e145446b830f06ca095c14286cf04da170416a402d806e007417c802d01370374043402d805a4904016922d003a021c3bc87e7117a0e1c01b82f90eba2dd44b48b631146235c0c08311019600743bc87e7117a0e1c01b822105f21d744b488a3061e076c610808708120f6404d402d803a021c016875d12d22d8c4b8892b12ce304c33c80b500de29c2077c5d506e2185a06ec75d12d225c4495896718262d8c12888d6816b0074043875d12ce304c3e9801d010e00dc17c867901471d744b485151e5e235c5b18b930302259c60988bf02d20abc1ec80ee805b00743bc831f07ae1f9c1108037117a0e1c3a980870812194417c83170dda2e840168171014625a43af86a3032618f431f84930932020434e81e50ce5028e5b188a3117222fc46b8b93061e0c441b2836703b6032c14281311e5e047c2c185e10221026e45c836702621d744b9881f084206dc1de8866813303441ce8f6c80df164c24f85410b9e26ac7778105029d00f617f813d069500de00e808700de026c01b807701f6164c075800d1a5e014c01e803f156e0d1201ec06f003a021c04d803700ee03ec2c980eb001a34bc029809901fe00f4326864f039e22b44928df919aa127c10c403d99964264438921117c6113c079892b21060854005403780de03ec00e80870b2603ac0068d2f00a60eec17f82d101fe009c01b8903007d00de03780fb003a021c2c980eb001a34bc02982ff007a42fc05182c901b602d401b82cc81370f2c00e409983c21bac118406f80de490404c801d010e042c185875d12e224ac4b48967182643940aa409980de00741e5922c80df007404383cb0cf2054406e81871362298404d80991a7601ba0c3c01d02a2042c0438b710cf20c2c3ae896712e2304c495815596c6150c2a085cf093e3bbc0d840dd803a021c05180c301b9054600e83cb14e226e433c808702161d74690896912ce25cc0618b63156a207c0518a6510f22a9c8528186814719441e5877907760bfc5d6916902a202dc05c809f017e055405141879e5e250c45f88b90a2a235c0c3838b039604cc098839906c201a436f8178839715bc367836a821700742c883cb010e042c2c9875d12e6207c4b38ab512de25444b4859b0396439454241cb803a0f2c4dc8679007a299443c81cb154d00f6328801d07961de404383bb05fe382c5d691690dda2e8416487a3007a02140aac1551311072e00e80871e5e22e43bc851511ae061c1c3838b0ace1eac1cc887d0db60dac13686cd056106c66c489ab21be06c40798306830f0efc7dd8367026609ea082c5a51851034e5b180d281c31d24714830481a722fc2a1844d0ad9007608280d3007e007407581b30dea038461f8186835b43bc0b385a52025061e1b78c85031e01da069c187132224ac4c78951131a22144528b01131619e400e81b3020a1bd401380fb01d600345cc8f7b21de15340d6894301ee1c8c079851506361b44326829904ae002c125893f039a151442586ad12ba034a0d6c0f70466011439682fd0549061e082801d053a06ca082c105168a00741c0410586b6007407081b3035a2fdc02185910eba34844b4896712e222fc5aa892b1b860eb44a581870c661ec47ca80d107d23e0c12181050ad906b600e80e1031f2fdc1ac82bd1741061e97481b28303167c8fc4107898206b202cc2ed00b2063c0c0843d20de0b641f991090a620f6c0e540598dfe1d744b38c13165a1a944b9881f12de206c4a8896916c60bb40c781810416219c47b805900aa0e2c1f68425052606dc12690c5020e1a144d7405982ce00a42008634805342a402c401d8c1200a407585190352007403b80f71b36061c4c6898b132601b44048f790a2a207c66a8cd701ea03cc029824b0082219c13a80fe803b0d6c0d4851901d603dc3048785004e1bd46cd898d1316264c4048885117e250c40f818700da00742f1811119f6014c02080ff05da057420f842304aa0a1c36a84bf21420dc427841879b36264c40f898b0a2a263440488a5196a0cd486a8ae11e5e21bc7b880f304960a84323886711020b940db8de5044d00a60148a790dea1d744b38b551376176c6cd8bfb04fe08841eb85cd025a061c92040298c1200a40b7910f139229b43ae896912de259c4b990d118b63cbc5b1851512a22ad4609881f214a33546fc8cd701ce03cc0b482570532) (ReplayFast.packedGroup 6 0x7400b802101fe1fd4844804b007d00ee00b806d006e008400e80bd00ba2e840e3801d006e25943fa80210f3600ea025c04b0f590176029801d006e1fd43d683870276191c01f804b803a0f1c01b89650e821ac411d4043803a1fd40108bbd0ab614d463882d301160bdc7aa4037802e00dc02e8519004203fc00e804300ee3d4c4c6880518e600fc32886b104e60c8c0ff8067001a468477f80528087005c07d8037008601cc28c804b02560194063810a80cb164c2e98bb50ad9012e17f877d003a0f144b080b90862300201bc04b00ca00740ca802101fe0704161908916de0f1c01f84f70d6200da039c01d076a0702032c04b0a3201b41ab803f0d6201ca01bc66f154619da010c01d002e00dc28c80871666065416181c116de0ed426884f700ee0d4c01f80270c8e1bcc010826702e900de00b801d0dea019401f80890d66194403680730fea2594110873904ca01dc2f183ef0f7600dc4c64073802e1ebc07b80fb001a338c5cc898d13162d540ac80f501e603b47bc88b90a2a0b842c985a50b52014c061848f00ee029408b4065802e007432383570fea259411082650bc60dda02ec017003a0f140e0402d855a111a00bc01d005a2ccc02e801d005a012c116914b0fd2021c1668173002e01940a28d8b25010196025802d003a452c593822d010e0b340398177078a02dc032805d0fd2363c0cd875305ee3d5448840738e92198c928405d803a00b4025822d164e452c3f48087067a0174166806b0556090202ec01d005a012c8a583c502ee40f2025c02d003a0654599804b0b220be4043875d12d2259c4b88b63156a304c495851d0b9e184c2978413126e06042a0861701de06d443488dd0405012e3ae802d010e0be400e8b33032a16440cd85cd009625c4495849f1842259c60989690cf215342a885151e5e0b2c23f404b92ce304c4b489b90a2a3cbc3e980ab016900b603f805d149e1aac3ac896f15e61d9c00e804b00661944039826500fe0174527802d0d561d644b38c13009628f402680df19f603b42e689af08ee1ac4139901b09660cac046808f143a146c147913c80e701fc02e8a4f005a1aac3ac896f15e61d9c5458a4f0d561d644b8892b12ce304c4b48b630cf201ba02ec01d00ba012e03f8a5f005a2a2c4e4801d020e0374132804b149e01cc92d86ab133e0ed44b4896f16c6228c5798c731522194435880830186029422d87ab0ce20384238832b132a08141b440a5831e00741da8ba10f3a070c0a0817a81070074209878506262bf40f881f906be15cc634404b81ba0994083807f14be00741a4875d12de2544579808315222dac3528ac3042608a435f804b0656096c12e81f105ba333c644408380fe297c016875d12ce304c4b7895112d222e400e8107069203741328a8b139219e432886b30452012c0ff823b0656080427682fd02a6070c3d5826b015e1b6c041808d023e29b45b984111e5e14540b4844105ba1cc4295852f043e0294247411f84ca084428f811e81bb01fc52f802d01ba2a2a083c07f0eba25bc5798107149e31cc0048a90820f00b403f8a8b14be28f43ae896f15e625444b488a316c6272411c8c7d019e24d4148800915222dac3528e3306ba07ec43b889703ad01fe083807f00660072063c01d067e2794375829f033d01fe5a28ce300fe04c4132802d148e04f44cf896f12ce2bcc5aa80351b3604b432883d7033e0cac35880e11f7e0e3c338407f9cfe04c4083802d003a08a4195807f12ce2d54063819f025b063c5fd8d9b0b9a0f5c096413d94ae1c5453241318262174c56e4131805a18cc42e4107805a1d744b38b55182604c44dd81070217099400e83c50086042c17f843106fe476c0a0916117420cac0cf41318eba259c5aa8ce3005a1e14098405d878a0172096c79d025904c63ae896911462d8c6108a350c66295c8f0885d019e31f449a85431c7a0a44201411f803a0ed413282bf076e2ee2083cf53020d042e00e83c50efa0bfc600834718ad041e823921c818f2c4c5324017803a0cfc00b4099867e072400b402d813200b415c40ad8266039406380ac813300b400e87f5044229b44e4896504ca026452f80ab0ebe1aac527800901a70d2419440ab92d2259c4b88b63117222fc4a18f2f0a2a2ad460981810fa602741258299067613fc03485e1097e1b5413382d480d3092c19d829904ae160c10b83fd0722416c136836b00d202aa04ec0f31aa1026600e802d12ca1ce43a08089149e1aac3af8967156a304c3588033147a03b465b8e830aa50226044801c81231aac52040379012221478e8e831cc500b600e896507260992010d23b0da5007600e803705f2021c01680eb0042164c04c80f7012201dc1c483d91eda032c04e88cd124a271c1df841f093e082c17585cf035902761c4859316c622e445f83c106ca099c137826d023217442aa4091805a007401b82f9010e03ac010835b0b26026407b80d31eda032c04886470c9a193c01f825710c6041c4928325089a0272083c0f716c6228c0858541061e257423581f1164603fa04ec5930c1203dc0068bff016a2464485892516020942048c59301a63db4065802701ee21244378737013a251c467892711520c9424f830f01220a140fb83e1020e05e2069c39b013a193432780d282172d8c45f8fc50a86095c034886319dd)))) (q (q (q (ReplayFast.packedGroup 6 0x8e402b8609082644bc2758e130416219c41180ed0092043c664831880130394010800918421d744b48967172e2d5406280a081cb008406980568137332401b405780ae029c04c809b0042015c04c8145021a1d744b38b550dae143c897821711ce031e33c8151201e2dca02bc0c70062021c3ae8c2112d22d8c5cb85a31a4610e45b9859d0a82015c2298f8c818f0514209875d018e0a8c52b40c78eba259c55a8b5512d2228c5cb814501532ce48978fb109d6031411740a1a25e0c8203dc09d153a259c5aa81310112031c3da4021804201e6868809c80430bcc054835b0042182420990d1137a03940748a910fde0ffc09080a1149225a44b789670d56094c45f88d712a22ad460980670076015c0b588e9024e01e403d85e101c501ee4de805711d201e40f188c710ca073452480f500f60fe419a833301e6085409a81130ae103d64de816b14921aac071407980f2179407a900f0aad049e4de81670de239ac3ef85cd0dee193c32686cb0cc2092c09785708243434401080e9152203940bb8a37022b0d2409340e98726039686880430206039409b85ed0bd603a425b86610dd20e9473b40e9968a44ba072c6f50205038e11782e307e501c654e8969172e348c4b38b5512de25444518b3900e1031669184391cc205aa054c2f3082602a4050896912ce228c66d8ab51672299c520821d03022ae2054c0c501521a7c54e40a98472104c05480c58cfe299a054c0870d4a2a7401d896912de259c5cb88a319b625445aa8ab51a462ce4536870d1f6201c437d912f01c60b62050c99f153a2922038c6a50df644bc094406583ce085c4368827037210ca027c5ed1e65008602780a7013a008454e896916c6029404c8065126e021a032c09d013202840a2404f8042104c032804f14ae26e454281ef148e409451a8a9d0af6094c55c896912de259c01d8b9715e62ad419b80e901ca050c6538e330c92095c0e686e70f1213748ba404f80ca008402789a90152077452c8a2d14be28fc3ad82fb043a259c2ef85dd156a12041b9404f80ca013c043807100ca0564027c145009e1d740f486fb05f62d7c610896912de177c2ee83f5172e254401d822f1a4604840b54065804208e40328087006204544dc8a8503de28d454e806712d225bc4b3891500762e5c4518af3156a348c0eb81cd02d621dc09181fb018a095a091c2231c660cdc07484a8822b0194043807100ca021c2cb8dd080cb0514032814504720084209875d12d2259c55a8c13022a2a1451a80ed066e154c34188d6822b1d744b8892b12ce2d544b48b97184239c4691850f022a28dc8e5912f1cd206ac2d58660822b1d744b38b5512de254435286fb16be04841fa812880430454010808323ba027208ac0210826048c018811513722a140f78a47204a2a7455c857b12ce2ad40c0c3370316050c02d41158042048c0438597022a00840918159810e165c0f48dce8247051409189b91ea22a141548a468247048c7de896a8247013c050c6fb12d5013e524899f0d56092401d896704a62d54734850f02461982010c04f010e00c40c0804f010e0404010404f8472104c0a2804f017204c40538099013a1a945af875b07ee0fd46e2896f12ce17744a88af316aa08bc0d08e330c163e5486686490531013e0a2804f00cb3ef44b58a56809f104c0808159014205141a4823900ca26e47a88a8503de2d7c3ad83f507ae25a44b7896700762e5c4a88b551a4604a4268804f05b104a60b584ad02521cca032c065028905660a281590312031c0c7cb5f013906260a281891ea20d545324189828a19fc610875d14ce25a44b7896712e21a9437d8b5f172e25445aa892b0076048469182c0830f16741ba87888303026404e86a5153a2a844b4896712e22d8c609892b04a105fe872809c82ef167430f41758b3a32620b9c75d013a26f40b940658eba308403241739782171a0b8c47308d1056652c870514a1055e0c4856a82ab165c5ff415386f23a1c1054017802e05fa093c017024d054600b8308803f005c00f414f802e498200cc0170031004600b8010828b005c0d7413d802e091a09dc01712a504c600b862e825b005c4534125802e1a4208fc0170ccd045e00b8d98821b005c8e6410b802e08d2083c017034903be00b923281c3005c95440df802e068a06ec0172549031e00b9282817b005c37740b9802e271205ac0170249028600b80a08127005c04940af802e29da053c01714b9029600b8a3a813b005c5474099802e2a22044c017152d020e00b8a4c80ff005c5354073976236e44c59075123501c654286dd08bd019e37385a10fc101965e080a6803b071c00e405d82d60c82014c75d12de25444b48b6312ce2ebc0148ee7006d012e3ad896716aa44bc4b48b970f1625bc4a883e3175e00dc105828d11ee065a021c3a70b62034468f403b874e2e6c0b18afc806f1d744b38c1316aa0b7c06a402d98262ad45aa84b7175e0b7c0b590d7045d00863ae8c21077225a200ec3b30059005e010801d006e1fd401d8099003a00dc3fa801712ca088413280771666146403880528077007401b896504ca1fd41108b33002e01b428c80770dea00ec2c88e0905020fbc07b85e306f61eec327898d1316264445288bf013a3dcc086403b8076012c5d0801d006e25943cd86ed1666010c132404b806e) (ReplayFast.packedGroup 6 0x2cb402080590105010e34f875a805b2ad46099222803f00b4010801f014a0274352876112ce304c0de8098805b1d744b4851d0eba25a401080870b2e007c5cb88bf1c7e2d2414a875d12ce25c46098bcf005a486c37385cf13562ffc6a0856b254611543258398803f007c01880090082037a00fc03100760084043801f153a25a44b38b97156a396c21b403b8082002200fc021010e325400f402d8f722992014c969172e35e2010c07b057200840168a6714e601d43ae84b707c61c243858029023a1982016c02102de2d7a010c07b005a29b45488a9d12d22e5c01089c9206210e40e6816b12ce2ad44b78af316c6002446f86a5139200cc51e812315421924237818d04ad00b6805802c80570024106802a806300cc004402d80621d6c4b38b5518260b7c4b48b9716c633244b78951135a299c0168037a25e0352018c6a514cd00b637d912880530f7c2ba4025849e1d72010c5b11e0d003e18580098042024c00480bb01d601b407b80250a32021c007835b00c21674021897f12f226146c180f91012226440f80cf019600a43048cb5005a03fc1768425036e219c435885f089a046a016c0210126009428c8087001202ec030897f04723de4010806d0126002405d80250a32021c2ce80f905ce076c075806112fe202465a80290c12360c06580cf130a207c02180f70532092c4348873036e32e40fd40298012008404980bb004a14640438061130624ac4bf8885160201b407d825105cd003e010800f004a1464043800901d601b4049867900ee336c1ec88ad119a400c2ce89c3054e0912012c0210f5e0024075806d01ee024c00786790352143415b88a5101202cc65a88cd11962e5c5aa8aad18fe348c27583dd0dce058c221402180420be452f800914a6029c4d4875d12d2259c8958b9716aa434c1ee803680430084004875d12e6207c4b38ab516aa25a445180af16e632d47b8802909d60f9469b8c1b21aa13c4012402980120084057875d12ce2ad465a800f0cf202240518086804b32d4007867909d60f7486a85ad042d008601083cf16e100860048021024a324a010c009008626c40438a790eba25a44b38b971a4600b2007c009001e021c1798021012603dc07580bb007e08f42ce82e7008625fc4c089851b0603e4324864b101222144a8881f0196033c1a7824b053221ac439802500521a9c33d814706660cdc65c81d900c64be2014c64b006207ec1d8802901e100c6683892100531bf40ec40258dce1ba411b402180f2008400782f302ea021a010c009015e29cc3528a9d12d2250c00782f319b625bc5798b971a4626c401d808700ce059c44586f30dba18b43838e3304e1003e004800f012601b4075803f0a321bec12c400f8012003c0448a5f1522272453c86a5153a0e7c4b4896f12ce25cc2338b9b191200ec5cb895115e62ad440f8d23155a08943738025039a05ac7198875045e07ec10e84fb20dd003e004800f004200a453989b11f122a7402d84b7008601c2014c00f06da05ca012c0b10306057c0b540218012005e096818e801f002452c819116bd0026004806d0126005c043802100521fbc0d386dd0e821e0403b83950b3a1e3c4bf88a5164a0c440f880cf00a60094359800f0ce231a427c80bc804b002400b80210052069c03680930f0201dc1ca86dd010e16743c7897f114a0c440658f73164a25e444c8b3d1302251c66d88ad01ee03fc01281f50bc217947bc80688053005c043800900da024c07d85970dba38fc4bf897913062c0444c892b19063f140068019012e044426083a5001607dc07c4021801200fc00b808700da024c010908901fe04542ce8a1500a5008600b80870012024c07d8597126200fa00bc0090a32024c1448009002e03fc28c86f500420d6c0368093005217b42f5824900860152014c0090a3201b407b80490125005e00480170062146437a80930dba00a4036405581ee024c1178861018a04e44bf89851ef221bc327831503a900a60498043047219e430480f70826034c02980cf01da273c1d280490bda17ac014898d10b2202482d8064805303dc049912f02a621ec01440499a9e16bc15a40218012008428c4031801201b428c80930dba00fc32380f70126010c75d886f18723bf44c5897f0b5e17b42f581531a46059a014c07d045e227c06282ef130225441f9402180da024c1aa8076802f002407d85190126169c00b40098042002402b81a70f0200c40438029017201fc055875c80530024011c717010d003e15583508013002404480a70042104c01480830e2a2dcc4cf896716aa13ac55a8fb1225e085c4738c130cf2403c44886ab133e25a45b1804912ce2d542758ab51f6244bc10b88e7045e230c105896f103602e433c80c70046015420082db0756399421d8c890f62003a024ce3d01a22bf2011c02305d205aa014c0210012022405c867904721d745b983e312d2259c5aa8ab5175e44bc117807d11023cbc3278299044e455a004c0090092297c51f899f12d22e5c5b186ab1352015c30484b7199200a4374804a809301240048a4f133e25a445186ab07e22e5c6918967156a25bc4a889c900ae182406280e7014208bc73580e281430024527899f0d561b740a640498eba25a44b38b9711462d5455a80a8801303940048a5f145a1d744b38b5512e22f3c4b48b9716c6)) (q (ReplayFast.packedGroup 6 0x1944044826301da26bc23b8d9b07ae01d48ed8141016e02b4035826b02920aec0b8404180061d7c4b38b55013a02240208ca3015d0106001875f12de2bcc044801500fe03ba001c0250eb625c45e7921b12ce304c4b7895112d22e5c00a80670006010451e8a7921a61b746018045029a0e1c023804313c1010600180250eb625c45e7921b12ce2d544b48b9716c601045fd860900460f9c2f5912b0869008e012921b16aa00540338a31175e33241f181530a42219c3c58319070e010c6bb40038006005403380250eb625c45e7921b12de206c4a88969172e2d8c1ad84130046012451e8a4f01da33244d78477180610e40078f3704d21bc4186404988261d6c4b38b5512de25444b48b97002a0d6c37a912909d6384c6018d4d02a60594460806c808300944b88bcf2436259c5aa8969172e2d8c02083dd2256026a001c75b12ce2d54012801500ce012c6cd8bfb07ae000c02880650bc6098c03a8141009209ac197814880971d6c4b78af312a225a44a18b97002a0d6c4e48a910dba2dac3f0878b158618b4637912902ca41d426b83c88007000c48f4047841608bc29087e11cee16bc17840438186034201ec4e3015100de0968d9a8063098c033904300260afa014c5e907ee1eda012c01500ce009401480b10d5600f40414029804a00540188029015e010c4b38b55216e02243c08037013a1d4c03390bf008e25bc4a8803d023e1bc40418deb0a560b24609896916c625c4495806f0132019c01e90370ab607ac8c8822b017e0e1201bc037008500a60128031002a019c0438029011204b404180550196063a023c025006202bc05c8101002a0d6c01d808305da00a4021896912ce25c44b9803716c6304c495881f0fa6100403786e1008e029c0b5831c808f167c71e813d02b61092021c025021500de012803b010600a401880af017204044b7896700b6206c60986ff0dfa34c402388230fa6082a014c031004a02bc1768101010e042c096808912ce25cc5aa881f176e02bc044812d07ba0f9c60d815d037e108a012c04b0052010c3518037004a005436d86510cde19c4235847508e2018c02c80a3017a01ac0e280851a5205ea021c043009700dc0128031002a035402e86a30ca21d744b4896716c62e5c5aa8b9300f21b6c3c586ab1486012c00340798cde19c423a8063014605f403c806a80bb035401280870c1200c4080875d12d225bc4b3897316c62e5c4a88c13103e2e4c36e87e10f16059421c805d14f2001c1d0910b05da078c0b58fc110da076421181b725f206142a8405d802a00c406a86dd0fc21d744b48b970f1625bc4a88b63172610e40b2896716aa035c1ee83a100b9035e1ad8a43001e1bd479b4079828201e40e2817a81ab00dc00a8067007900de01b80b1008500de01880870eba25a45b18b9301ae00c401d875d12d22d8c5c980d512de2544058803722563e2479b40d794f206ec081403792d22d8c5c9896716aa2e5c01884d3199217b401b40b1807600ca012c717004900f602a80ca804b005401e80670ca200c404381b301ae1a8c35580b10049035e36e8031010e06cc3ac8d6d03be25a44b38b63172e2d5489790a714e20e8404d403d8e2e00f206aca430376292201ec031010e06cc3ae896700822d547e54009807a0022069c3cd001103460b68008819f2a6c00440cb902a0022063c40d001102de05b8008807300e400440c586460022060cb8d001102f606b800881770c0c00440b383c20022058cf770011003e007849c815b458400440aba44e0022054c00f0681029e007825481473fbc00440a1a1da0022048d07300110236838800880ff389c004407d9ab2002203dcd8d001101e606d800880eb2ac40044071864e0022036c00f075101a6196800880cf0bfc0044065875e0022031c20f00110166103800880af0834004405586860022027c33f0011012e1d0819c80830a8c53840338d4a45fa00fc651003d00965218b89148d004e14580128047002419e8814803f0024359823e802b00240118087002a01fc05c801f0cf21d744b4896f12ce25c44b98b6312a22ad4609892b103e01bc3e9851516e63cbc0b48025014a00cc02080af0106053c176906f0d563f5c852838d07e500965708cfb015a0fac1594023802a022403f80b90eba0f8c5b98eb112d2259c2f58b55156a435c7808f2f0c9e112a00ac0230029008600486db188e19c423a8471041e081c09f806a802b00543ae896912ce2e5c5aa89a301b9005600f80210d62021c3ae896916c62e5c6bc8651188e11ac00a87870a810086004804f0db6007c12f80330eba39dc4b4896f12ce25c45cb8951156a304c5e78789243605940108609004a29b452783970d5605342d7816b01ce13fc071404986720022012c75d12e22f3c90d896716aa25a45cb802500920242012c75d12e22f3c90d8969172e1e242d7804a80431d744b38b55028a03840128020809f1d744b48b970cca0024018801f0ca21ac412f845b0ce20c8c23a8471041e081c035826b01b204fc0608e4f01fa02340458df11e8e074439c884c8093013c275821a805b0024358845b157a19c2014c0290eb9008651e8c3d1469007e1b1801f014a027435280ed0ebe25a44b3802d11ad007e00483630042007c04e807f006202bc35280b90c12021c085896f12ce25cc4a88c13103e) (ReplayFast.packedGroup 5 0x191c04380050dba0b3a009c003000a00fc28c86fb002e191c93e807700fe03fc0f48de112662bcc4028b97131e253c21c8789225e3cdc00940178006009a009c005000e16c400a81d7111e004c0394015800a001c2d785b102d5004e2f685eb045d001e00180f6800b024c001c01500061a8c00280070d561944041808d00ae01ec27c80ab08d6030c4e5875c800f001400186a30ca21d744b48b63172e001c2ce9122800f009400b8013000a1d744b88bcf2436259c6098b5512d22e5c5b1865100061a8c00a8263000e2ebc77282df0046002421a83871e99004e0128413002a0d6c3ae896912e22d8c5cb8bcf2436006c2ce80610026017a00dc01500ca006c00384b70041001e00b80030d56001a010c025000a39dc209801506b61d744b48b9716c633244b88bcf2436003c146865100061a8c772896718262d544b78951175e0b7c0a986f5003b23dc80e401b802a098c00180050ca21a8c03386db0042052c3384017802a015c00280b300f613e405580c3004a1d744b48b630146045c069805f04c5004e3c4854102c200f2002c003000a1a9404e4005800a00cc0014005800a021c00a806700ae1674480897f00c20e1c2248068800b000c00a8005013a0224354808300fe005a002c717000600cc02b801b004a0054131801d000a164413e8283014602ac06980c300561d742358c2a800b0054131805700061a8c0128067000a028c05591db208601f4018801323a61d1c0e98df10ce5001600a826300061a8c23a80cf041200ac3a38653029213bc002401d800600cc02b801500ce07bc2d3875d192e429c4b483870db62d8c03482d70055006e001801500fe00ca001c025002a019c001808700361d4c85f80290172029400e80af0ebe25a44b7896716c6254455a8c130592269c67d80ed0b9a17842a981ed08ee466c06686f109b20cc419d402980060054033801b217e00943c08087003a1d7c4b48b970592300c1c380d10012476c04880b2803b000c00a806700361e04012806501820ffc0d3837d23b602dc0568bad04f1006e00d817f0ebd006e00a8003010e006c012875b12d22e5c601838700ce03440618b6300bd006e00a80030f02021c012806700ca03041ff807f018e013404a91db016e01a4056809f1c1a023c04580290fde007422387df003601ac31586270c460b1c82a91008053005403f8003018204ac043875b12d225bc45f8af302aa00d2001c00301121d7c4b38b55006e009400180a50ebe259c5aa8089225e25bc4a880b9002a01fc04180410e020334014820b045e04ec19d8fd70e5a0b6c0b54041802a01940018025014a1d7c4b38b550082))) (q (q (ReplayFast.packedGroup 4 0x1c007859d1a9a25e444c8981128e01dc61c864f0d961b3400d83c3026605e2010c59d0a81007600a8009001e005c002878101820ffc09587e30b9a061a00ac0090ea6004a007c0870013000c0028519051200140108003002e003c07585190dea06a41fd898b172e300c1d08c27002a24fc2d380fb070e331403b82631326207c4c789510b2202d400e86ad04720bb400487310846156c295882a803b000c0028007002e003c07585190dea06a41fd898b172e300c1d183a1184e16bc0b3888b198a14542d3898f12a2250c6b7872d16360b1428086d4801f005c01080030046019c13180650a321bd4007897f130225e4442894716aa44bc2758e130f6a07f41eb88e906fa0984369864d0c9e403c18a8552801f000c0028007002e008c1ad84130a321bd46018d4d21c610e40b2800f050e0a3400e86d50da61934012898f12a21cc42808ab30a6100960018519225e13ac70985090985007600180170a321bd44a38943131e25342758e1302a60072011c0050006004c28c80771ea6262c5cb8c03070e008c32886b1018a4024029804f005a01c405081170cda09ac01c90f30bf5008e00f8012804319e4009c003000a00fc36e864700260b3c0434013800600fc37986470026146476383fa803700142ce81570785004e001803f0026) (ReplayFast.packedGroup 3 0x1304395813300160e5c0f982968003001400780170006005400980090b3a35344c08951002200040338781217e0b2400e80eb1a0603fc17a807b0102066423880be803b00240098003001e005c00287810182069c095800d030d00060078017000a000c008859d1a9a25fc4048077000203ac72b801b99ae03fc01d80528003005c0098003000a003c0038077059e193c2ce8d4d12fe3de40088d71130225445808979003e03fc79b801b09b6002c1cc800101e6032441a401b800a00840074011801e002400980150d6219443788697090a120c05d801b0f0242fc00e8989059202fc008842b0709006e0018005002e)) (q (ReplayFast.packedGroup 2 0x19c85f82c9001627342428483131202fc0cc842b15e9002e0028013001e1674816807a800f003c0028017000616746a6897f101201dc00380eb005e006a003c0130012000c003800f000a005c00081090b3a35344c1892b12f222644bf8b01130a007c0d380ff01f6041c006801913b22ffc08280970232) (ReplayFast.packedGroup 0 0x28003001e002400980150ca21ac42ce8d4d12fe2c040008109000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476683 : (runProg 6 (evenMask 217) (s2476683,get4 s2476683 0) p2476683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h25 h27 h28 h42 h43 h44 h50 h53 h56 h58 h59 h61 h64 h91 h100 h107 h114 h120 h122
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2476683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3316 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z875 114),Z3980,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1569,(R Z2430 u107 107)⟩,⟨⟨(R u71 Z302 71),Z3505,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,(R u100 Z1773 100),Z2607⟩,⟨⟨Z527,Z3710,Z527,Z527⟩,(R u121 Z1251 121),(R u7 Z1962 7),(R u56 Z2814 56)⟩,⟨⟨(R u7 Z691 7),Z3877,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1478,Z2313,(R u121 Z3144 121)⟩⟩,⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z911,Z4010,Z911,Z911⟩,(R (R Z1610 u28 28) u64 64),Z2464⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1095 70),(R u100 Z1840 100),Z2646⟩,⟨⟨Z575,Z3757,Z575,Z575⟩,Z1307,(R u71 Z2000 71),(R u56 Z2865 56)⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,Z2337,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,Z4034,Z961,Z961⟩,Z1634,Z2486⟩,⟨⟨Z417,Z3598,Z417,Z417⟩,(R u7 Z1129 7),(R u53 Z1869 53),(R u100 Z2693 100)⟩,⟨⟨Z616,Z3801,Z616,Z616⟩,Z1414,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨Z775,Z3933,Z775,Z775⟩,Z1518,Z2371,Z3242⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z4077,Z1004,Z1004⟩,(R u65 Z1675 65),(R u114 Z2573 114)⟩,⟨⟨(R Z473 u106 106),Z3641,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1168,(R u6 Z1923 6),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1436,(R (R Z2272 u106 106) u107 107),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1539 27),(R u43 Z2393 43),Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z3984,Z882,Z882⟩,(R Z1581 u91 91),Z2435⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z4145,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1798 u107 107),(R Z2616 u59 59)⟩,⟨⟨Z538,Z3716,Z538,Z538⟩,(R Z1263 u91 91),(R u7 Z1971 7),(R u53 Z2820 53)⟩,⟨⟨(R u7 Z701 7),Z3881,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1482,Z2325,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3359,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z4014,Z925,Z925⟩,Z1616,Z2469⟩,⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),(R u100 Z1845 100),Z2656⟩,⟨⟨Z579,Z3761,Z579,Z579⟩,(R Z1318 u122 122),Z2005,(R u56 Z2875 56)⟩,⟨⟨Z745,Z3907,Z745,Z745⟩,Z1502,(R u42 Z2342 42),(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3410,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z975 u28 28),Z4042,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1638,(R u57 Z2502 57)⟩,⟨⟨(R u42 Z428 42),Z3613,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1142 71),Z1889,(R u53 Z2707 53)⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,Z1418,(R (R (R u42 Z2143 42) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z784,Z3937,Z784,Z784⟩,Z1523,(R Z2380 u106 106),Z3246⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3470,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1015,Z4087,Z1015,Z1015⟩,Z1687,(R u114 Z2580 114)⟩,⟨⟨(R u27 Z480 27),Z3651,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u56 Z1176 56),(R u70 Z1935 70),(R u56 Z2768 56)⟩,⟨⟨(R u70 Z664 70),Z3859,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u25 25) u61 61),Z2291,Z3096⟩,⟨⟨(R u65 Z826 65),Z3962,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1544,Z2398,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z892,Z3990,Z892,Z892⟩,(R Z1586 u91 91),Z2450⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3525,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4157,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1829 100),Z2626⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3722,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u7 Z1978 7),Z2849⟩,⟨⟨(R u71 Z714 71),Z3885,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2329,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u91 91),Z4019,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1620,Z2475⟩,⟨⟨(R u65 Z399 65),Z3577,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1113 7),(R u100 Z1849 100),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z596,Z3784,Z596,Z596⟩,(R u27 Z1339 27),(R Z2033 u36 36),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z755,Z3913,Z755,Z755⟩,Z1509,(R u42 Z2348 42),Z3231⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3417,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z980,Z4049,Z980,Z980⟩,(R u1 Z1647 1),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u42 Z440 42),Z3617,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u71 Z1150 71),Z1905,(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R Z631 u69 69),Z3829,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1422 u91 91),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R u121 Z3027 121)⟩,⟨⟨Z790,Z3942,Z790,Z790⟩,Z1531,Z2384,Z3254⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3486,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z4094,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u114 (R u100 Z1722 100) 114),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u43 Z487 43),Z3670,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1191,(R u70 Z1944 70),Z2806⟩,⟨⟨(R u70 Z673 70),Z3863,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R (R Z2302 u41 41) u61 61),(R Z3100 u122 122)⟩,⟨⟨Z845,Z3968,Z845,Z845⟩,Z1549,Z2410,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3333,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z903 27),Z4000,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1595,(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3540,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1086 70),(R u100 Z1836 100),Z2642⟩,⟨⟨Z568,Z3737,Z568,Z568⟩,Z1296,(R u71 Z1993 71),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z723 71),Z3898,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2333,Z3192⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4029,Z951,Z951⟩,Z1625,Z2482⟩,⟨⟨(R u65 Z408 65),Z3591,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1122 7),(R u53 Z1855 53),(R u100 Z2683 100)⟩,⟨⟨(R Z604 u5 5),Z3791,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2061 u120 120),(R u121 Z2935 121)⟩,⟨⟨Z763,Z3923,Z763,Z763⟩,Z1513,Z2359,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,(R u1 Z1659 1),(R u121 Z2529 121)⟩,⟨⟨Z453,Z3627,Z453,Z453⟩,(R u71 Z1156 71),(R u6 Z1915 6),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u6 Z641 6),Z3833,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1426 u91 91),(R u100 Z2266 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3946,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1535 27),(R u43 Z2388 43),Z3258⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3496,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4101,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u43 Z1757 43),Z2594⟩,⟨⟨(R Z521 u91 91),Z3690,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1213 u120 120),(R u70 Z1950 70),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u70 Z679 70),Z3873,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2306,(R u121 Z3132 121)⟩,⟨⟨Z856,Z3976,Z856,Z856⟩,Z1558,Z2418,(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3317,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z876,Z3981,Z876,Z876⟩,Z1570,(R Z2431 u107 107)⟩,⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1775 100),Z2610⟩,⟨⟨Z528,Z3712,Z528,Z528⟩,(R u121 Z1252 121),(R u7 Z1965 7),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z694 7),Z3878,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1479,Z2315,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3351,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z913 27),Z4011,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1612 u28 28) u64 64),Z2465⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1097 70),(R u100 Z1841 100),Z2647⟩,⟨⟨Z576,Z3758,Z576,Z576⟩,Z1309,(R u71 Z2002 71),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,Z2339,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3401,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z964,Z4035,Z964,Z964⟩,Z1635,Z2487⟩,⟨⟨Z421,Z3599,Z421,Z421⟩,(R u7 Z1130 7),(R Z1874 u5 5),(R u53 Z2701 53)⟩,⟨⟨Z618,Z3803,Z618,Z618⟩,Z1415,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z777,Z3934,Z777,Z777⟩,Z1519,(R Z2376 u106 106),Z3243⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3445,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u53 Z1008 53),Z4081,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u65 Z1679 65),(R u114 Z2574 114)⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,(R u56 Z1170 56),(R u6 Z1924 6),(R u53 Z2761 53)⟩,⟨⟨(R u6 Z651 6),Z3841,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1449 u25 25),Z2276,Z3085⟩,⟨⟨(R Z814 u25 25),Z3953,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u27 Z1540 27),(R u43 Z2394 43),Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z884 114),Z3987,(R u114 Z884 114),(R u114 Z884 114)⟩,(R Z1582 u91 91),Z2437⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4146,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1826 100),(R Z2618 u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3718,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1269,(R u7 Z1973 7),(R u53 Z2821 53)⟩,⟨⟨(R u7 Z703 7),Z3882,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1483,Z2326,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z4015,Z928,Z928⟩,Z1617,Z2470⟩,⟨⟨(R u1 Z379 1),Z3572,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),(R u100 Z1846 100),(R u56 Z2665 56)⟩,⟨⟨Z580,Z3762,Z580,Z580⟩,(R Z1319 u122 122),Z2011,(R u56 Z2878 56)⟩,⟨⟨Z746,Z3908,Z746,Z746⟩,Z1505,Z2343,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3412,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z976 u28 28),Z4045,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1639,(R u57 Z2503 57)⟩,⟨⟨(R u42 Z431 42),Z3614,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u71 Z1144 71),(R (R Z1901 u69 69) u117 117),(R u53 Z2712 53)⟩,⟨⟨(R Z627 u69 69),Z3826,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,(R u43 Z2188 43),(R u121 Z2944 121)⟩,⟨⟨Z786,Z3938,Z786,Z786⟩,Z1525,(R Z2381 u106 106),Z3247⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3471,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u53 Z1017 53),Z4088,(R u53 Z1017 53),(R u53 Z1017 53)⟩,Z1693,(R u114 Z2583 114)⟩,⟨⟨(R u43 Z481 43),Z3661,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u56 Z1178 56),(R u70 Z1938 70),(R u114 Z2796 114)⟩,⟨⟨(R u70 Z667 70),Z3860,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2297 u41 41) u61 61),Z3097⟩,⟨⟨(R u65 Z830 65),Z3963,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1545 27),(R u43 Z2399 43),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3997,Z898,Z898⟩,Z1587,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z315,Z3531,Z315,Z315⟩,⟨(R u6 Z1076 6),Z4165,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1830 100),Z2632⟩,⟨⟨Z557,Z3724,Z557,Z557⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),Z1979,Z2850⟩,⟨⟨(R u71 Z717 71),Z3886,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R u42 Z2330 42),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨(R Z948 u91 91),Z4023,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1621,Z2477⟩,⟨⟨(R u65 Z402 65),Z3578,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1116 7),(R u100 Z1850 100),(R u114 Z2677 114)⟩,⟨⟨Z599,Z3786,Z599,Z599⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R u100 Z2038 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z758,Z3914,Z758,Z758⟩,Z1510,Z2353,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3420,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,Z4050,Z985,Z985⟩,(R u1 Z1650 1),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z442,Z3618,Z442,Z442⟩,(R u71 Z1152 71),(R u6 Z1909 6),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,(R Z1423 u91 91),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R u121 Z3036 121)⟩,⟨⟨Z791,Z3943,Z791,Z791⟩,Z1532,Z2385,Z3255⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3488,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1032,Z4096,Z1032,Z1032⟩,(R u114 Z1725 114),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3674,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1194,(R u70 Z1946 70),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u70 Z674 70),Z3864,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,Z2303,(R Z3101 u122 122)⟩,⟨⟨Z846,Z3973,Z846,Z846⟩,Z1550,Z2411,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4003,Z905,Z905⟩,Z1601,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1089 70),(R u100 Z1837 100),Z2643⟩,⟨⟨Z569,Z3739,Z569,Z569⟩,Z1297,(R u71 Z1994 71),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,(R u42 Z2334 42),Z3193⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4030,Z952,Z952⟩,Z1626,Z2483⟩,⟨⟨(R u65 Z409 65),Z3593,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1124 7),(R u53 Z1858 53),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨Z610,Z3792,Z610,Z610⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R u121 Z2107 121),(R u121 Z2936 121)⟩,⟨⟨Z769,Z3924,Z769,Z769⟩,Z1514,Z2363,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3437,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,(R Z1661 u41 41),(R u114 Z2568 114)⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,Z1158,(R u6 Z1918 6),Z2753⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R u100 Z2267 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1536,(R u43 Z2389 43),Z3259⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3498,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4132,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u43 Z1760 43),Z2598⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3696,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1214 u120 120),(R u70 Z1951 70),(R u56 Z2811 56)⟩,⟨⟨Z682,Z3874,Z682,Z682⟩,Z1475,Z2307,(R u121 Z3137 121)⟩,⟨⟨(R Z868 u50 50),Z3977,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1562,Z2422,(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 Z878 114),Z3982,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1575,(R Z2433 u107 107)⟩,⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4141,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1778 100),Z2613⟩,⟨⟨Z529,Z3713,Z529,Z529⟩,(R u121 Z1260 121),(R u7 Z1967 7),(R u53 Z2817 53)⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1480,Z2323,Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3352,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z916 27),Z4012,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R Z1613 u28 28) u64 64),Z2467⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,(R u70 Z1099 70),(R u100 Z1842 100),(R u56 Z2652 56)⟩,⟨⟨Z577,Z3759,Z577,Z577⟩,Z1312,(R u71 Z2003 71),(R u56 Z2871 56)⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,Z1499,(R u42 Z2340 42),(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z141,Z3403,Z141,Z141⟩,⟨(R Z972 u28 28),Z4039,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1636,Z2488⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,Z1132,Z1880,(R u53 Z2704 53)⟩,⟨⟨Z619,Z3805,Z619,Z619⟩,Z1416,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z778,Z3935,Z778,Z778⟩,Z1520,(R Z2377 u106 106),Z3244⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u53 Z1011 53),Z4082,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u65 Z1681 65),(R u114 Z2577 114)⟩,⟨⟨(R u27 Z477 27),Z3644,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u56 Z1172 56),(R u6 Z1925 6),(R u53 Z2762 53)⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1450 u25 25) u61 61),Z2278,Z3087⟩,⟨⟨(R u65 Z821 65),Z3954,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1541 27),(R u43 Z2395 43),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z886 114),Z3988,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1583 u91 91),Z2439⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4155,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1827 100),(R Z2619 u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3719,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1286,(R u7 Z1976 7),Z2823⟩,⟨⟨(R u7 Z704 7),Z3883,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1484,Z2327,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4016,Z931,Z931⟩,Z1618,Z2471⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3574,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1105,(R u100 Z1847 100),(R (R Z2671 u36 36) u50 50)⟩,⟨⟨Z590,Z3763,Z590,Z590⟩,(R Z1320 u122 122),(R u56 Z2019 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z749,Z3911,Z749,Z749⟩,Z1506,Z2345,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z188,Z3413,Z188,Z188⟩,⟨(R Z977 u28 28),Z4046,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1640,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u42 Z434 42),Z3615,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1146 71),(R (R Z1902 u69 69) u117 117),(R u53 Z2713 53)⟩,⟨⟨(R Z628 u69 69),Z3827,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1420,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z787,Z3940,Z787,Z787⟩,Z1526,Z2382,Z3251⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3472,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u53 Z1019 53),Z4089,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u42 Z1698 42),(R u114 Z2586 114)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3663,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u56 Z1181 56),(R u70 Z1940 70),(R u114 Z2797 114)⟩,⟨⟨(R u70 Z668 70),Z3861,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,(R (R Z2299 u41 41) u61 61),Z3098⟩,⟨⟨(R u65 Z832 65),Z3964,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1546 27),(R u43 Z2401 43),Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z900 27),Z3998,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1589,(R Z2457 u44 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3534,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4166,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1832 100),Z2639⟩,⟨⟨Z561,Z3733,Z561,Z561⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1988 71),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z720 71),Z3896,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2331,Z3186⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z949 u91 91),Z4024,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1623,Z2480⟩,⟨⟨(R u65 Z403 65),Z3579,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1118 7),(R u100 Z1851 100),(R u100 Z2681 100)⟩,⟨⟨(R Z601 u5 5),Z3787,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R u100 Z2042 100),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z760,Z3921,Z760,Z760⟩,Z1511,Z2357,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3432,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4054,Z998,Z998⟩,(R u1 Z1653 1),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z448,Z3619,Z448,Z448⟩,(R u71 Z1153 71),(R u6 Z1912 6),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u6 Z635 6),Z3831,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1424 u91 91),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3050 u91 91) u107 107)⟩,⟨⟨Z792,Z3944,Z792,Z792⟩,Z1533,Z2386,Z3256⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3491,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1035,Z4099,Z1035,Z1035⟩,(R u114 (R u100 Z1731 100) 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3683,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1200,(R u70 Z1947 70),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,Z2304,(R Z3102 u122 122)⟩,⟨⟨Z847,Z3974,Z847,Z847⟩,(R u27 Z1552 27),Z2412,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3337,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z907 27),Z4004,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1608 u28 28),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3547,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1091 70),(R u100 Z1838 100),Z2644⟩,⟨⟨Z570,Z3749,Z570,Z570⟩,Z1298,(R u71 Z1997 71),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1493,(R u42 Z2335 42),Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z4031,Z954,Z954⟩,Z1629,Z2484⟩,⟨⟨(R u65 Z411 65),Z3595,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),(R u53 Z1860 53),(R u114 Z2688 114)⟩,⟨⟨Z612,Z3793,Z612,Z612⟩,Z1412,(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨Z771,Z3927,Z771,Z771⟩,Z1516,Z2365,Z3239⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3439,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,(R u65 Z1670 65),(R u114 Z2570 114)⟩,⟨⟨(R Z469 u106 106),Z3633,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1163,(R u6 Z1920 6),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R u6 Z647 6),Z3837,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,Z2268,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1537,Z2390,Z3260⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3500,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4134,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u43 Z1763 43),Z2604⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3707,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R Z1215 u120 120),Z1952,(R u56 Z2812 56)⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,Z1476,Z2309,(R u121 Z3138 121)⟩,⟨⟨(R Z870 u50 50),Z3978,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1563,Z2424,(R Z3314 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z880 114),Z3983,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1576,(R Z2434 u107 107)⟩,⟨⟨(R u71 Z309 71),Z3510,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z4144,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,(R Z2615 u59 59)⟩,⟨⟨Z532,Z3715,Z532,Z532⟩,(R u121 Z1261 121),(R u7 Z1968 7),(R u53 Z2819 53)⟩,⟨⟨(R u7 Z697 7),Z3880,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2324,Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3353,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z4013,Z921,Z921⟩,Z1614,Z2468⟩,⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R u100 Z1844 100),(R u56 Z2654 56)⟩,⟨⟨Z578,Z3760,Z578,Z578⟩,(R Z1317 u122 122),(R u71 Z2004 71),(R u56 Z2872 56)⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1500,(R u42 Z2341 42),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3408,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z973 u28 28),Z4040,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1637,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u42 Z425 42),Z3610,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1139 71),Z1883,(R u53 Z2706 53)⟩,⟨⟨Z622,Z3806,Z622,Z622⟩,Z1417,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z781,Z3936,Z781,Z781⟩,Z1522,(R Z2378 u106 106),Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3469,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u53 Z1013 53),Z4084,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1684 65),(R u114 Z2579 114)⟩,⟨⟨(R u43 Z478 43),Z3645,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1174,Z1926,(R u56 Z2767 56)⟩,⟨⟨(R u70 Z661 70),Z3858,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u25 25) u61 61),Z2280,Z3088⟩,⟨⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,Z2396,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z889 114),Z3989,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1585 u91 91),Z2444⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4156,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1828 100),(R Z2620 u59 59)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3721,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u7 Z1977 7),Z2824⟩,⟨⟨(R u7 Z706 7),Z3884,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1485,Z2328,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4018,Z937,Z937⟩,Z1619,Z2473⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1110,(R u100 Z1848 100),(R u114 Z2675 114)⟩,⟨⟨Z593,Z3764,Z593,Z593⟩,(R Z1321 u122 122),(R u56 Z2025 56),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z751,Z3912,Z751,Z751⟩,Z1508,(R u42 Z2346 42),Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3415,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4047,Z979,Z979⟩,(R u1 Z1644 1),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u42 Z437 42),Z3616,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u71 Z1148 71),(R (R Z1904 u69 69) u117 117),(R u53 Z2719 53)⟩,⟨⟨(R Z630 u69 69),Z3828,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1421,(R (R u43 (R Z2192 u41 41) 43) u44 44),(R u121 Z3026 121)⟩,⟨⟨Z789,Z3941,Z789,Z789⟩,Z1528,(R u43 Z2383 43),Z3252⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3479,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u53 Z1022 53),Z4093,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R (R Z1716 u36 36) u50 50),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u27 Z486 27),Z3665,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1184,(R u70 Z1941 70),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u70 Z670 70),Z3862,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,(R (R Z2301 u41 41) u61 61),(R Z3099 u122 122)⟩,⟨⟨Z840,Z3967,Z840,Z840⟩,(R u27 Z1547 27),Z2406,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z3999,Z902,Z902⟩,Z1590,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3539,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z4167,Z1079,Z1079⟩,(R u100 Z1834 100),Z2641⟩,⟨⟨Z563,Z3735,Z563,Z563⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z1991 71),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u71 Z721 71),Z3897,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2332,Z3187⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z950 u91 91),Z4026,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1624,Z2481⟩,⟨⟨(R u65 Z405 65),Z3589,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1852,Z2682⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),(R u100 Z2048 100),(R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z761,Z3922,Z761,Z761⟩,Z1512,Z2358,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4055,Z999,Z999⟩,(R u1 Z1656 1),(R u121 Z2528 121)⟩,⟨⟨Z450,Z3620,Z450,Z450⟩,(R u71 Z1155 71),(R u6 Z1914 6),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u6 Z638 6),Z3832,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1425 u91 91),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3052⟩,⟨⟨(R u1 Z795 1),Z3945,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,(R u43 Z2387 43),Z3257⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3495,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4100,Z1041,Z1041⟩,Z1746,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z501,Z3689,Z501,Z501⟩,(R Z1212 u120 120),(R u70 Z1949 70),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u70 Z677 70),Z3868,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2305,(R Z3104 u122 122)⟩,⟨⟨Z850,Z3975,Z850,Z850⟩,(R u27 Z1553 27),Z2416,Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z909 27),Z4009,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R Z1609 u28 28) u64 64),Z2462⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1093 70),(R u100 Z1839 100),Z2645⟩,⟨⟨Z574,Z3756,Z574,Z574⟩,Z1306,(R u71 Z1999 71),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,(R u42 Z2336 42),Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z955,Z4032,Z955,Z955⟩,Z1633,Z2485⟩,⟨⟨(R u65 Z412 65),Z3596,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1127 7),(R u53 Z1866 53),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z613,Z3794,Z613,Z613⟩,Z1413,(R (R Z2112 u106 106) u107 107),(R u121 Z2938 121)⟩,⟨⟨Z772,Z3928,Z772,Z772⟩,Z1517,Z2369,Z3241⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,(R u65 Z1673 65),(R u114 Z2571 114)⟩,⟨⟨(R Z472 u106 106),Z3635,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1164,(R u6 Z1921 6),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R u6 Z648 6),Z3839,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1431,(R u100 Z2269 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1538,Z2392,Z3261⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3501,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4137,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R Z1769 u36 36),Z2606⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3708,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u121 Z1249 121),Z1958,(R u56 Z2813 56)⟩,⟨⟨(R u7 Z688 7),Z3876,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1477,Z2311,(R u121 Z3143 121)⟩,⟨⟨Z873,Z3979,Z873,Z873⟩,Z1564,(R Z2429 u107 107),(R Z3315 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476683 ok2476683)
