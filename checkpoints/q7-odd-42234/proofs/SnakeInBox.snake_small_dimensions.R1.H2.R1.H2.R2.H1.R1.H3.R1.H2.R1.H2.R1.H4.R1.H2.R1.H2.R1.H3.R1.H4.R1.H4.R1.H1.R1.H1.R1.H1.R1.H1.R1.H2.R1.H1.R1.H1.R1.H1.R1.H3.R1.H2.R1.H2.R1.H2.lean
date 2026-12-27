import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2473860 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040943823) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 12544200348022960848916)) (node (node (lf 647175) (lf 7449862207) (lf 647175) (lf 647175)) (node (lf 101716168335525) (lf 12080701492) (lf 101716168335525) (lf 101716168335525)) (lf 532543) (lf 51133398294605)) (node (node (lf 7822122132367603810436) (lf 3178785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 117659019165736) (lf 4228243499) (lf 4228243499)) (lf 55531042021443) (lf 15369789635)) (node (node (lf 981886983952621714) (lf 3342663) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996995733) (lf 7315497029) (lf 16712016041))) (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 1540278906820018198)) (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 15704580202) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260897) (lf 139103053766861)) (node (node (lf 711652314142883974) (lf 3522857) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8781505959783715651750) (lf 105565599039546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276964839556) (lf 13134568226422340206628)) (node (node (lf 14832345243) (lf 3375445) (lf 14832345243) (lf 14832345243)) (lf 1396146674166186006) (lf 5436465223) (lf 130307900137643))) (node (node (node (lf 581639) (lf 141303956300009) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 11274616837) (lf 125905692598437) (lf 125905692598437)) (lf 95507501207548606221221916) (lf 136903762043033)) (node (node (lf 82814444134824463330082835) (lf 3178765) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 1187912) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 6376054815)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912512144) (lf 138551351017536) (lf 864788446912512144) (lf 864788446912512144)) (lf 12101532526851584983048) (lf 1062975421309026468)) (node (node (lf 4228112407) (lf 3178845) (lf 4228112407) (lf 4228112407)) (lf 66524816023605) (lf 16040714439) (lf 59930565189677))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 783718705347707014) (lf 15301640197) (lf 783718705347707014) (lf 783718705347707014)) (lf 139101174472885) (lf 12765561280206010400794)) (node (node (lf 46732801155093) (lf 3277077) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 6376005665)) (node (node (lf 10404224882845128286226) (lf 3309885) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824083) (lf 128657222615126) (lf 12550824083) (lf 12550824083)) (lf 129207314784459) (lf 1108013066850189478)) (node (node (lf 35736342749209) (lf 3457381) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 5704933395) (lf 139104127590605)))) (node (node (node (node (lf 548871) (lf 7449976913) (lf 548871) (lf 548871)) (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 103916399648923) (lf 119311307415701)) (node (node (lf 9961593105864873607174) (lf 7382745150) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 12886007872) (lf 128104984289447) (lf 128104984289447)) (lf 4228341807) (lf 68725718605853)) (node (node (lf 1237015) (lf 3195173) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 136350717116456) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 1859747)) (node (node (lf 4093878299) (lf 3457353) (lf 4093878299) (lf 4093878299)) (lf 846777897163571364) (lf 13758980293) (lf 61030211084363))) (node (node (node (lf 73733) (lf 2023603) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 119311441649815)) (node (node (lf 1187977) (lf 3326211) (lf 1187977) (lf 1187977)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 96716463925156082222497824) (lf 1135028616763703500)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 4362477615) (lf 119859250413626) (lf 4362477615) (lf 4362477615)) (lf 12027628456416746422278) (lf 130307766132963)) (node (node (lf 12684861589) (lf 3490133) (lf 12684861589) (lf 12684861589)) (lf 4362543157) (lf 6375989323) (lf 1071986469458690250))) (node (node (node (lf 1630343) (lf 136905775456441) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714816837451367415836) (lf 1117012018962530456)) (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 141300197695665) (lf 6376087631)) (node (node (lf 119307817394325) (lf 3424567) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857203) (lf 15301640264) (lf 3959857203) (lf 3959857203)) (lf 58829174317131) (lf 16577847529)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 5436465225) (lf 7315693645))) (node (node (node (lf 1679505) (lf 1711436585126035516) (lf 1679505) (lf 1679505)) (node (lf 57727112241189) (lf 16643981317) (lf 57727112241189) (lf 57727112241189)) (lf 139100905971869) (lf 121510733373595)) (node (node (lf 83418980840616371454885892) (lf 3277079) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 1585318752055590944)) (node (node (lf 102815008792731) (lf 3440961) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 128657491050586) (lf 33538930286629) (lf 33538930286629)) (lf 129207314768067) (lf 8121032805)) (node (node (lf 2214830105) (lf 3391851) (lf 2214830105) (lf 2214830105)) (lf 1116998273120764056) (lf 6107586627) (lf 1067481769849749676)))) (node (node (node (node (lf 9518817198302440767492) (lf 7449747505) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 3449251) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 118761551593620)) (node (node (lf 1302663) (lf 17249042680) (lf 1302663) (lf 1302663)) (node (lf 128104984289445) (lf 14228185172) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405487) (lf 8389369933)) (node (node (lf 5838675991) (lf 3211559) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 12080185396) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 57731139264549)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (lf 846777897163456660) (lf 14832771277) (lf 13355938164705535475786))) (node (node (node (lf 1122437) (lf 16712130775) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 1089543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860061) (lf 1108007568621101254)) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 11806208975238511067168) (lf 1135028616360984732)) (node (node (lf 31338296188951) (lf 3178801) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362477609) (lf 138550948364346) (lf 4362477609) (lf 4362477609)) (lf 14430036163) (lf 125909316706469)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (lf 4362543145) (lf 7449862223) (lf 1071985919098699946))) (node (node (node (lf 79791760605864921497911300) (lf 141303956054201) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 589829) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 52233044189211)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 15302008932) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545760) (lf 122610245099727)) (node (node (lf 7969822190145161576596) (lf 3359035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417827) (lf 117661971955796) (lf 417827) (lf 417827)) (lf 12175256455500821782594) (lf 16577798311)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (lf 106115288703145) (lf 5436448841) (lf 68726792429645))) (node (node (node (lf 1417373) (lf 141304224522429) (lf 1417373) (lf 1417373)) (node (lf 26940786647049) (lf 1187847) (lf 26940786647049) (lf 26940786647049)) (lf 9298023808194401632412) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3473689) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 128653061865496) (lf 15906349229) (lf 15906349229)) (lf 15235342531) (lf 7181475939)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782356) (lf 136354743648356) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 66527500738601)) (node (node (lf 106113677910173) (lf 3375473) (lf 106113677910173) (lf 106113677910173)) (lf 34638710399019) (lf 51132995625029) (lf 1957999)))) (node (node (node (node (lf 1204359) (lf 1657385143260282928) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 3187075) (lf 12013887651) (lf 12013887651)) (lf 855787295844155546) (lf 52232641470487)) (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 14630838362) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105565935485086) (lf 105181121517887267174711324)) (node (node (lf 87421443301523) (lf 3408169) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 125356405981236) (lf 16040452267) (lf 16040452267)) (lf 954875284410613892) (lf 59930430971941)) (node (node (lf 85837127663781805736280084) (lf 3162451) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228177943) (lf 15906611405) (lf 131407546245347))) (node (node (node (lf 1105927) (lf 206716307046456) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1089553) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 9076798002144061472918)) (node (node (lf 5570207763) (lf 3178761) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 778331)) (node (node (lf 10330428900450345598984) (lf 3375413) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783081) (lf 119859653066816) (lf 106114751783081) (lf 106114751783081)) (lf 57729796874311) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3359067) (lf 6375612447) (lf 6375612447)) (lf 8120639529) (lf 13893198023) (lf 7315742797))) (node (node (node (lf 368657) (lf 1153058410315055288) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 14362001413) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021037) (lf 52232909905947)) (node (node (lf 46731190509587) (lf 3522835) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 122610177917086)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 136353669906516) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 16040648871)) (node (node (lf 14966841503) (lf 3309923) (lf 14966841503) (lf 14966841503)) (lf 136901614280873) (lf 14027423888) (lf 130307900350669))) (node (node (node (lf 253969) (lf 140754468700348) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 10201653272) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4362592315) (lf 6241869909)) (node (node (lf 117108525703317) (lf 3195163) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 102265856147496) (lf 3288719399) (lf 3288719399)) (lf 46734143692867) (lf 7181459491)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447603) (lf 138555109113976) (lf 103916265447603) (lf 103916265447603)) (lf 5436448837) (lf 7047028777)) (node (node (lf 864779649745649808) (lf 3482023) (lf 864779649745649808) (lf 864779649745649808)) (lf 11584834534455804051498) (lf 1531274456545771588) (lf 909391))))) (node (node (node (node (node (lf 286725) (lf 16040943791) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 3424627) (lf 3422855203) (lf 3422855203)) (lf 105016045559987) (lf 1531274456545656852)) (node (node (lf 385055) (lf 901214) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 12482723847) (lf 128104447402149) (lf 128104447402149)) (lf 4362592303) (lf 68725718605909)) (node (node (lf 7822230218758660702340) (lf 3211553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468971) (lf 119858042454056) (lf 7449468971) (lf 7449468971)) (lf 46734412161093) (lf 15369789603)) (node (node (lf 1286173) (lf 3375433) (lf 1286173) (lf 1286173)) (lf 99517816152213) (lf 7315628109) (lf 136904835899561))) (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026797) (lf 1540282755446259734)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 16643981319) (lf 1400875) (lf 1400875)) (lf 35738356228129) (lf 139103053766813)) (node (node (lf 963853893275631750) (lf 3162411) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1450033) (lf 12482838586) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 13134550210374361710628)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (lf 1396149973103722518) (lf 6376005711) (lf 131407411962027))) (node (node (node (lf 1122439) (lf 141303956299993) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 11275378728) (lf 125906229469349) (lf 125906229469349)) (lf 95509714830349899919687724) (lf 136903762026649)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 14227767313) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 778319)) (node (node (lf 119307817394327) (lf 3522869) (lf 119307817394327) (lf 119307817394327)) (node (lf 864788446778294416) (lf 14227767368) (lf 864788446778294416) (lf 864788446778294416)) (lf 12101532530700077023240) (lf 1062977070777794724)) (node (node (lf 6375596055) (lf 3195229) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 16040845519) (lf 68726792478797))) (node (node (node (lf 9887797121271134814212) (lf 208915598770268) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 15301910628) (lf 1384489) (lf 1384489)) (lf 139101174472877) (lf 12765570287405265141786)) (node (node (lf 46732801187861) (lf 3162391) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 5570617411) (lf 6241787937)) (node (node (lf 10404368998033204142098) (lf 3350935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 837768498751226002) (lf 136353804124246) (lf 837768498751226002) (lf 837768498751226002)) (lf 120410416439491) (lf 1108016365787725990)) (node (node (lf 2214846489) (lf 3506533) (lf 2214846489) (lf 2214846489)) (lf 136901614182553) (lf 6107619411) (lf 139104127590573)))) (node (node (node (node (lf 286739) (lf 7449976881) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (lf 103916399583387) (lf 121510330671253)) (node (node (lf 1302673) (lf 7382745150) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 589831) (lf 128105521160359) (lf 128105521160359)) (lf 4228341791) (lf 6241820749)) (node (node (lf 1677910035) (lf 3227941) (lf 1677910035) (lf 1677910035)) (node (lf 91277957943850287122169894) (lf 138549740404776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 97926090784102505085681668) (lf 15772442819)) (node (node (lf 6241361947) (lf 3490121) (lf 6241361947) (lf 6241361947)) (lf 846777897163571348) (lf 14832738507) (lf 59930565173291))) (node (node (node (lf 172037) (lf 1859763) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 3383707) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 135804250415255)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 58827831861283) (lf 10200743953) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568176) (lf 995415378645057692)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 125356808634426) (lf 35737416605737) (lf 35737416605737)) (lf 12027664488512300269574) (lf 128108474425541)) (node (node (lf 14832345237) (lf 3539285) (lf 14832345237) (lf 14832345237)) (lf 3825639465) (lf 7449731147) (lf 1071986469458690218))) (node (node (node (lf 40134926082057) (lf 136905775325369) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187765) (lf 136354006220952)) (node (node (lf 12013723795) (lf 3326221) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 14630469649) (lf 3288703019) (lf 3288703019)) (lf 141300197630113) (lf 6376087583)) (node (node (lf 119309428007061) (lf 3473719) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 15704342600) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 16040927431)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 5436465225) (lf 7315693613))) (node (node (node (lf 1286277) (lf 1711436585126035516) (lf 1286277) (lf 1286277)) (node (lf 31339370061863) (lf 16644087928) (lf 31339370061863) (lf 31339370061863)) (lf 7084401006900703232156) (lf 122610245001371)) (node (node (lf 86321931657363) (lf 3375385) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 117657945423896) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 193520355377184)) (node (node (lf 120407194837147) (lf 3473729) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638464533) (lf 136354072559706) (lf 31339638464533) (lf 31339638464533)) (lf 981897982156300482) (lf 7047258185)) (node (node (lf 4362346525) (lf 3457387) (lf 4362346525) (lf 4362346525)) (lf 1116994424494424216) (lf 6107586579) (lf 1135037413930401964)))) (node (node (node (node (lf 1204357) (lf 1657385143260479568) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 3473785) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 120960574849172)) (node (node (lf 1433735) (lf 141304157634752) (lf 1433735) (lf 1433735)) (node (lf 128104447385737) (lf 14362001415) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 8389369885)) (node (node (lf 5838659603) (lf 3227943) (lf 5838659603) (lf 5838659603)) (node (lf 16040468655) (lf 116560312827956) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 59930162520133)) (node (node (lf 4093878293) (lf 3260747) (lf 4093878293) (lf 4093878293)) (lf 4228325399) (lf 15906513101) (lf 13355938164705535475754))) (node (node (node (lf 1220741) (lf 2023639) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 1106053) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977645) (lf 999917878962077846)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 12080021521) (lf 129204361732267) (lf 129204361732267)) (lf 11806208974138999439392) (lf 1826911)) (node (node (lf 18143619751945) (lf 3211569) (lf 18143619751945) (lf 18143619751945)) (node (lf 91880723694654925561987088) (lf 12885491776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14430101703) (lf 130307766132933)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (lf 4362543129) (lf 14027448519) (lf 1941613))) (node (node (node (lf 684626317392527492) (lf 136904835801273) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2751782947) (lf 1089608) (lf 2751782947) (lf 2751782947)) (lf 103916399665325) (lf 51133398278219)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 15704342545) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 122610245099679)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417811) (lf 119860995244116) (lf 417811) (lf 417811)) (lf 12175328513094859710530) (lf 15637995687)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (lf 106115288703129) (lf 663629) (lf 68726792429613))) (node (node (node (lf 1679517) (lf 139104127525053) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 1105937) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298010295745849426076) (lf 120960977551514)) (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235375299) (lf 6778806339)) (node (node (lf 102815008776339) (lf 3178821) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363446580124630417428) (lf 138553766936676) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 57731139051561)) (node (node (lf 106113677910169) (lf 3408241) (lf 106113677910169) (lf 106113677910169)) (lf 34638710399003) (lf 51132995624981) (lf 909419)))) (node (node (node (node (lf 1335431) (lf 1657385142991847472) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 3219847) (lf 15235113123) (lf 15235113123)) (lf 846779546229620890) (lf 47834326425623)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 15301640199) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015844126878) (lf 121510733455565)) (node (node (lf 118207768879251) (lf 3424553) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 128654940913716) (lf 12819226791) (lf 12819226791)) (lf 1026932878448541828) (lf 57731139018789)) (node (node (lf 10805813403) (lf 3195219) (lf 10805813403) (lf 10805813403)) (lf 11437260579666500304918) (lf 8707854109071898132676) (lf 131407546245323))) (node (node (node (lf 73735) (lf 25233924152) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 1187973) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311901) (lf 1108007568553853078)) (node (node (lf 1812127763) (lf 3211529) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 12885426193) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 6376087583)) (node (node (lf 10330428900450345582600) (lf 3391797) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751766697) (lf 125357211287616) (lf 106114751766697) (lf 106114751766697)) (lf 44535120437257) (lf 1062977070778040516)) (node (node (lf 2080595991) (lf 3391835) (lf 2080595991) (lf 2080595991)) (lf 8120639513) (lf 14966972619) (lf 7315742765))) (node (node (node (lf 630801) (lf 1121531562716496056) (lf 630801) (lf 630801)) (node (lf 11342766243) (lf 14362386518) (lf 11342766243) (lf 11342766243)) (lf 139100906021021) (lf 12765570287955625001034)) (node (node (lf 46732801122323) (lf 3178773) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 4765294659) (lf 122609909481630)) (node (node (lf 32437673631771) (lf 3195197) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170915) (lf 138552693194836) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 1108016365787955398)) (node (node (lf 8191210140627843104918) (lf 3375461) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280857) (lf 5839167571) (lf 130307900350637))) (node (node (node (lf 385041) (lf 1153060608667254972) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 11274616839) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4362592315) (lf 6241869901)) (node (node (lf 117110136316053) (lf 3244315) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 105564391079976) (lf 4228259887) (lf 4228259887)) (lf 55530236715075) (lf 13060772240729089523746)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973740197) (lf 6241787981) (lf 66527500509225)) (node (node (lf 864779649611399312) (lf 3506545) (lf 864779649611399312) (lf 864779649611399312)) (lf 11584834534455804051482) (lf 12544200348022960848916) (lf 909359))))) (node (node (node (node (node (lf 548869) (lf 131407344681134) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 3473779) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 121510599237829)) (node (node (lf 647199) (lf 901182) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 12483354682) (lf 101716705222823) (lf 101716705222823)) (lf 4362592287) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 3277089) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 125355600674856) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 1925347)) (node (node (lf 2214830107) (lf 3408201) (lf 2214830107) (lf 2214830107)) (lf 103916265447573) (lf 100344827939109294114947140) (lf 136355080077480))) (node (node (node (lf 873787397950718084) (lf 203416228479026) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 3473789) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 122610110881991)) (node (node (lf 401425) (lf 3260675) (lf 401425) (lf 401425)) (node (lf 32438613270563) (lf 16644104312) (lf 32438613270563) (lf 32438613270563)) (lf 35738356162593) (lf 139103053717709)) (node (node (lf 963857191877664902) (lf 3195179) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737416622121) (lf 116560715481146) (lf 35737416622121) (lf 35737416622121)) (lf 47833655337027) (lf 13134568224772871192612)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (lf 1396149972701069334) (lf 7449747535) (lf 131407411765419))) (node (node (node (lf 1237127) (lf 141303956299961) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 12080021509) (lf 125906229502117) (lf 125906229502117)) (lf 95509714830349899919687708) (lf 136354006221012)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 14228267092) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 778271)) (node (node (lf 119309428007063) (lf 3359031) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466419) (lf 14362001480) (lf 1466419) (lf 1466419)) (lf 12101532530700077006856) (lf 15638225095)) (node (node (lf 6375858207) (lf 3277149) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 8781650092566125297862) (lf 68726792478765))) (node (node (node (lf 1286289) (lf 208915598770236) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 15704342533) (lf 26940786663461) (lf 26940786663461)) (lf 139101174472861) (lf 122610379350219)) (node (node (lf 83417800140907063963435012) (lf 3211543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 105563317338136) (lf 15906218155) (lf 15906218155)) (lf 6644359235) (lf 193520355475536)) (node (node (lf 10404369013426501148690) (lf 3375425) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 1108016365385072806)) (node (node (lf 4362346527) (lf 3539301) (lf 4362346527) (lf 4362346527)) (lf 864792845361676440) (lf 5839151171) (lf 1135037413930598604)))) (node (node (node (node (lf 548883) (lf 7449944145) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 120960776315076)) (node (node (lf 1433745) (lf 7382745150) (lf 1433745) (lf 1433745)) (node (lf 128104447402121) (lf 1105992) (lf 128104447402121) (lf 128104447402121)) (lf 516143) (lf 8389369941)) (node (node (lf 2080579607) (lf 3309861) (lf 2080579607) (lf 2080579607)) (node (lf 11879702699) (lf 102266661453876) (lf 11879702699) (lf 11879702699)) (lf 97926681079912863791333380) (lf 15772442787)) (node (node (lf 2214830101) (lf 3539273) (lf 2214830101) (lf 2214830101)) (lf 828761849185206420) (lf 15906480331) (lf 61030076801099))) (node (node (node (lf 303109) (lf 16510632114) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 57349) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 135804653068487)) (node (node (lf 1450129) (lf 3416479) (lf 1450129) (lf 1450129)) (node (lf 10994520702001000833058) (lf 10201735192) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568160) (lf 1135028616763703452)) (node (node (lf 13745439023113) (lf 3326251) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288703017) (lf 128655343566906) (lf 3288703017) (lf 3288703017)) (lf 118211393151171) (lf 130307497681093)) (node (node (lf 14832607389) (lf 3359063) (lf 14832607389) (lf 14832607389)) (lf 3825639449) (lf 6375989319) (lf 1071986469458493610))) (node (node (node (lf 79790579942186610048679940) (lf 141303956185305) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 12885426181) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187757) (lf 136354006204568)) (node (node (lf 12013756563) (lf 3162383) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 14630920282) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 6376054863)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 16643981384) (lf 3557187603) (lf 3557187603)) (lf 58829979623499) (lf 16040927399)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 663631) (lf 8389501005))) (node (node (node (lf 1417349) (lf 141304224653533) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 16912449541) (lf 26940786663433) (lf 26940786663433)) (lf 9298023808194401697964) (lf 122060556427466)) (node (node (lf 99516071190675) (lf 3408153) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 15235326147) (lf 193520221159456)) (node (node (lf 102814874558611) (lf 3506497) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (lf 1053955576194228418) (lf 7047258153)) (node (node (lf 4362346521) (lf 3309933) (lf 4362346521) (lf 4362346521)) (lf 1116998273120665752) (lf 102157552558725185994768402) (lf 9298226494919463764140)))) (node (node (node (node (lf 1335429) (lf 1657385143260479536) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3506553) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 990910679573102740)) (node (node (lf 1695879) (lf 17249042624) (lf 1695879) (lf 1695879)) (node (lf 128105521225897) (lf 14362402902) (lf 128105521225897) (lf 128105521225897)) (lf 105565935583406) (lf 68725718556749)) (node (node (lf 5838725143) (lf 3309863) (lf 5838725143) (lf 5838725143)) (node (lf 11745452199) (lf 117659824472116) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 59930162520101)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (lf 4228276247) (lf 14832738501) (lf 13355929156955920744490))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 139269) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977629) (lf 1108007568621101206)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 12080783412) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 6376087639)) (node (node (lf 10330428900450345598996) (lf 3260721) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 116561118134336) (lf 97318524526761) (lf 97318524526761)) (lf 963883583311200390) (lf 130307766132901)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (lf 8120705081) (lf 14966989007) (lf 7315742821))) (node (node (node (lf 756683911430455428) (lf 1153058410315186392) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154452519) (lf 14227767301) (lf 3154452519) (lf 3154452519)) (lf 103916399665309) (lf 51133398278171)) (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 15704662122) (lf 4094042157) (lf 4094042157)) (lf 9445602264933327044768) (lf 122610177982670)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063694914) (lf 15235342503)) (node (node (lf 12819095703) (lf 3539297) (lf 12819095703) (lf 12819095703)) (lf 136902151184565) (lf 663625) (lf 110016824868412175078228012))) (node (node (node (lf 1679533) (lf 140754468831452) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 1187975) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298023808193998979228) (lf 122060489179290)) (node (node (lf 117110136283283) (lf 3522841) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 1017924579749298371) (lf 6778806307)) (node (node (lf 120407194820755) (lf 3195205) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 136355146301546) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 8121032777)) (node (node (lf 106113677893785) (lf 3441009) (lf 106113677893785) (lf 106113677893785)) (lf 34638576115755) (lf 46734814781461) (lf 7449960527)))) (node (node (node (node (lf 1597575) (lf 1657384043480219696) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 3375485) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855786745484361882) (lf 1540282755446358086)) (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 15301927012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 139103053766869)) (node (node (lf 118208171548823) (lf 3457321) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 1026937276495052932) (lf 59930162274341)) (node (node (lf 10537361557) (lf 3227987) (lf 10537361557) (lf 10537361557)) (lf 1396149973103820838) (lf 1695823) (lf 131407546245291))) (node (node (node (lf 188423) (lf 206716307046456) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 10200743941) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 136903762043093)) (node (node (lf 5570224147) (lf 3227913) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 12886089792) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 6376054863)) (node (node (lf 88520954929301) (lf 3424565) (lf 88520954929301) (lf 88520954929301)) (node (lf 797232803100295312) (lf 128655746220096) (lf 797232803100295312) (lf 797232803100295312)) (lf 12101532530700077023300) (lf 1062977070778040484)) (node (node (lf 4228112411) (lf 3440987) (lf 4228112411) (lf 4228112411)) (lf 35737953542185) (lf 16040714443) (lf 68726792478821))) (node (node (node (lf 237573) (lf 1153058409375531192) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 14630469637) (lf 11745435815) (lf 11745435815)) (lf 106115557138605) (lf 12765570287955625000986)) (node (node (lf 29139004497941) (lf 3195157) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 6376104017)) (node (node (lf 50031738740763) (lf 3244349) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 119861129461846) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 1108016365787955366)) (node (node (lf 1318945) (lf 3391845) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 6107603027) (lf 139104127639757))) (node (node (node (lf 647185) (lf 139104060407996) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 11275395112) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4362592303) (lf 8389369947)) (node (node (lf 117110136348821) (lf 3277083) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 11274879016) (lf 7449485359) (lf 7449485359)) (lf 46734412128323) (lf 1876195)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973740181) (lf 7315529805) (lf 16712016101)) (node (node (lf 1335331) (lf 3539313) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 1531274456545771540) (lf 7449960527))))) (node (node (node (node (node (lf 155655) (lf 7449976937) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 3506547) (lf 2886000675) (lf 2886000675)) (lf 103916399648939) (lf 121510599237781)) (node (node (lf 647215) (lf 770110) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 12885426183) (lf 97318121824393) (lf 97318121824393)) (lf 516155) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 3178789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 128654135607336) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 1859779)) (node (node (lf 1946378261) (lf 3424585) (lf 1946378261) (lf 1946378261)) (lf 103915996881045) (lf 14027432139) (lf 1925227))) (node (node (node (lf 1089541) (lf 2023651) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 135804653084887)) (node (node (lf 663569) (lf 3293443) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 16912449543) (lf 58827831877675) (lf 58827831877675)) (lf 35738221944865) (lf 139103053717661)) (node (node (lf 963857191810515078) (lf 3244331) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3288719401) (lf 117660227125306) (lf 3288719401) (lf 3288719401)) (lf 47834058006599) (lf 13134568226422339960868)) (node (node (lf 14832378013) (lf 3473749) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 5302214727) (lf 129207851638955))) (node (node (node (lf 1368199) (lf 136905775456473) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 12080685108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95509714830349899919622172) (lf 119311374647448)) (node (node (lf 12013707411) (lf 3260685) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 14362001425) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728417) (lf 6376087639)) (node (node (lf 88520954912905) (lf 3408183) (lf 88520954912905) (lf 88520954912905)) (node (lf 434227) (lf 14630469704) (lf 434227) (lf 434227)) (lf 1663051) (lf 15638225063)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 5436465229) (lf 8389501029))) (node (node (node (lf 1417361) (lf 208915598639164) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 15704563818) (lf 22542605918217) (lf 22542605918217)) (lf 139100905971885) (lf 122610379350171)) (node (node (lf 83418980732527781374738436) (lf 3227927) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 10201137176) (lf 11879686309) (lf 11879686309)) (lf 6644392003) (lf 193520355475488)) (node (node (lf 87421711769747) (lf 3408193) (lf 87421711769747) (lf 87421711769747)) (node (lf 29140480991253) (lf 125358956118106) (lf 29140480991253) (lf 29140480991253)) (lf 129207314800843) (lf 1908841)) (node (node (lf 35736342732825) (lf 3359083) (lf 35736342732825) (lf 35736342732825)) (lf 1116998273120764072) (lf 5839151123) (lf 1135037413930598572)))) (node (node (node (node (lf 548899) (lf 7449944113) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 120960776315028)) (node (node (lf 1695889) (lf 141304224751809) (lf 1695889) (lf 1695889)) (node (lf 97318121808009) (lf 14227767303) (lf 97318121808009) (lf 97318121808009)) (lf 516127) (lf 6241820701)) (node (node (lf 47830836387863) (lf 3162407) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 105565196386356) (lf 11879702695) (lf 11879702695)) (lf 97926681115943859833552900) (lf 1876069)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (lf 846776247694688404) (lf 14027432133) (lf 61030076801067))) (node (node (node (lf 565253) (lf 2040055) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 1105925) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860077) (lf 122609976533143)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 11274616849) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779502624) (lf 1135028616763637916)) (node (node (lf 18143619768329) (lf 3359023) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362477613) (lf 136351925076026) (lf 4362477613) (lf 4362477613)) (lf 13893165251) (lf 130307497681061)) (node (node (lf 8117414157133615939732) (lf 3408215) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639541) (lf 7449731143) (lf 1062978719843958954))) (node (node (node (lf 79791760533807327459983364) (lf 141303956185273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 12885991488) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187741) (lf 1794139)) (node (node (lf 801725406134829203) (lf 3211535) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094009387) (lf 15301640209) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545776) (lf 6376054815)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483379) (lf 16912449608) (lf 483379) (lf 483379)) (lf 58829979639883) (lf 16577798343)) (node (node (lf 10671579287) (lf 3473761) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 5436448841) (lf 8389500973))) (node (node (node (lf 1679493) (lf 141304224653501) (lf 1679493) (lf 1679493)) (node (lf 31339370061861) (lf 16912523388) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808194401697948) (lf 122060556427418)) (node (node (lf 117108257235091) (lf 3424537) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 125354526933016) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 1859683)) (node (node (lf 120407060603027) (lf 3522881) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782372) (lf 128658162139236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398221003) (lf 66527500738633)) (node (node (lf 87045020344130017658339344) (lf 3285391) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1531963) (lf 1744981) (lf 1135037413527748780)))) (node (node (node (node (lf 1597573) (lf 13577299093589848621104) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 3539321) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 1761367)) (node (node (lf 1433759) (lf 17249009856) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 14630469639) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105565935583390) (lf 68725718556701)) (node (node (lf 84023517438318590189256710) (lf 3375401) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226795) (lf 119858847760436) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 55531981545509)) (node (node (lf 6241624093) (lf 3457357) (lf 6241624093) (lf 6241624093)) (lf 3422871575) (lf 15906480325) (lf 13355938164155175485482))) (node (node (node (lf 1613957) (lf 25233924200) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 1187845) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311925) (lf 1108004270018969750)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744829) (lf 6376087631)) (node (node (lf 10330428896601853558792) (lf 3309873) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (lf 44535120453701) (lf 128108474179749)) (node (node (lf 4228128799) (lf 3539287) (lf 4228128799) (lf 4228128799)) (lf 3825541145) (lf 16040730831) (lf 8389501035))) (node (node (node (lf 237585) (lf 1153058410315186360) (lf 237585) (lf 237585)) (node (lf 10846892702916925472774) (lf 14228168788) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139100906021045) (lf 52232909905995)) (node (node (lf 29139004465171) (lf 3326223) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 9445602263833815416992) (lf 122610177982622)) (node (node (lf 7969822190145161560200) (lf 3522875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 128657088397396) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 16577847495)) (node (node (lf 14966579351) (lf 3195235) (lf 14966579351) (lf 14966579351)) (lf 101716973658265) (lf 14027440272) (lf 139104127639781))) (node (node (node (lf 918828892453732484) (lf 140754468831420) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 10200743943) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1564735) (lf 1810525)) (node (node (lf 99516339658901) (lf 3162395) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 98967321215016) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 7181459523)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608667668) (lf 138554169589866) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 8121032745)) (node (node (lf 725166411895472272) (lf 3457393) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638576115739) (lf 51132995510293) (lf 7449960495)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 1540282755446358038)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 15704342535) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260921) (lf 121510733455517)) (node (node (lf 118208171532435) (lf 3506473) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 12684861595) (lf 3277139) (lf 12684861595) (lf 12684861595)) (lf 1396149973103820822) (lf 5436465227) (lf 130307900334251))) (node (node (node (lf 319495) (lf 206716307046456) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 10201636888) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 119311441764505)) (node (node (lf 5570256915) (lf 3293449) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 589841) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 778327)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 864788446912544912) (lf 136352327729216) (lf 864788446912544912) (lf 864788446912544912)) (lf 12101424440460528091144) (lf 1044961022799544484)) (node (node (lf 6375596059) (lf 3490139) (lf 6375596059) (lf 6375596059)) (lf 35737953542169) (lf 14966972615) (lf 59930565189709))) (node (node (node (lf 368669) (lf 2072701) (lf 368669) (lf 368669)) (node (lf 11745419427) (lf 14630821978) (lf 11745419427) (lf 11745419427)) (lf 106115557138589) (lf 12765570287955624935450)) (node (node (lf 46731190542357) (lf 3227925) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 6376103969)) (node (node (lf 50031738707987) (lf 3277117) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 125358687682646) (lf 12550824099) (lf 12550824099)) (lf 129206375243971) (lf 1071984269831225510)) (node (node (lf 2214846493) (lf 3424613) (lf 2214846493) (lf 2214846493)) (lf 136902151184553) (lf 5704933443) (lf 139104127639725))) (node (node (node (lf 385031) (lf 1153060608667254972) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 12080021511) (lf 97318121824421) (lf 97318121824421)) (lf 4362592287) (lf 6241869853)) (node (node (lf 6641530511650192507012) (lf 3440925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 116559507521576) (lf 3154468903) (lf 3154468903)) (lf 55530505150531) (lf 15772459235)) (node (node (lf 981886983952629915) (lf 3227975) (lf 981886983952629915) (lf 981886983952629915)) (lf 103915996995749) (lf 6241755205) (lf 15638241449)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 7449960495))))))
set_option maxRecDepth 524288 in
private def p2473860 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x286447b4ccf883e12b2666ca0f142225a2660c3b3000a00ac0148cc10275332e0ec8498998323cc4598a1511da22b44d188eb116e2514084802f005633042408cc9910e0e7441d86b3104629a42ff8831180a2952660c1bb073223bc45789691981331e0448163119e23e650d88f8998b1d9c016802919870cc413e4cc189620be402e8a35000228b444388850b6232fe04488cf113e23e435c8162997b11dc65dc6bf110d32e62b48672996f11dc44340058222001265ac457082d32ce1c3874099631b1c4434caf8ff62212655c02f005632aa656c51700ed32ae2ed85fe9953109c433491d91622472653c6d10ace19d2652c5110c19328e3f18076800b00140dd8ca180ba28d40008a2d090e12340b088f9113e327e4678089193b1b0c64a4c9b8f0232661ef8856992f1a343014c958ff2220a649c8f914362392648c6b31105323e4338c83941a308e5108a1e800b29646118a69000a04c46414c8d8c7a216a643c63d10b1307e017802b183d320e6408a4519062904643839d1042208c0f68a4d07aa32343bc8a50991b20c4017802d005600a413c8919115a268c4ee85ff0e462954530863d19171df442d4c8998f23012643c02d0052251445b891704e609e44078884990b0f5442b4c8399022914418802f005600a43c083d918b2215c31e8a5514a207b4526888f14da175434686031346269445688af130a288c4428545100e218a640c02d00560d1c1b98c7f873a31f65d1893898f7180c36f8886984700140988c2298ef1ae44434c4b8d6618d2611cc4b1482308c016802912ff25fc13c4c4198822472638c6d30c75312e63b834510420d1c1a78a45149207b452683d108960e241218a6118e2312a63cc6b3110d31de1ce8c3f987e251263ac7f10eb931ce636836e800b04440024c578ad219d2613c373128722d44a14005800a29641cc8c2714d21d9c1288a5118ae1dac5304c279066309a635cc6b1345309e1288c730ece309a639ca6118e31dbc5284c6f86e631b649d8c6b915a283441d4c5b88c601da627c83d141a0e5e510893b06e5001652c800514820944098815902120e5c6278a690f02316a634c8b31351319e447885898cb17fc631c9e113f2269a630c37318bb26a44e9894098b720c40ee8129146e28bc017802b0052009c0f68a4d07be014c528829f067231745308c5b148a316442b863d111e295453685d50d1a1514301898518bf28844d14c5d906228dc51786fd10b6215c3b084bd0a6618940ed809c98b700bc016802b00520dcc49d893f115a22c44c289e10a821c8c29186ef0ec131661ec885a98af20c46134c5586e61c8c629cbd5127d31463e38a60989f00bc0148a51107a284c4588989189b17542a24c4b805e00b43918be3107931265078c47942227d2622c67d10cd310e4c48c4193f2284a002c111000930fe45b8a0b107530a65048912800b001452c8251184629a44188767073230a261ecc3510ad0016088800498770fe461cc8b712a130de30e85af110530761a48c17805a00ac1b9497f983a2472451c5410bf730bc48f4005837604241cc8255182e29a45288a591066017451a802f005200140008a2d1862022446788d1113e228c47c897f0bf6058a61ac3d506e62912619c77d10a930c63fc8884982f06ec098825514a2305c51a802f00520014516808911a2228c4bf883f0a5628542a08c2f9166262a60bc131182d30b63eb887698571fc44464c2994a21dcc5308c278dfa1d74612c7f11109308e3bd8a50984328244bf4c1f8bba17fa60bcc17131230764588a131079306e41e8be197c224ea2fdc52b0a82261445689a3110e00bc01586b30dbe196460285fb14a9305e0178029182d306623084d6982f15042d08544982b23f4494c9ef1251304e1a4842d06dd30462ca8076981f141c3914c0d835a1abc2c585990f5d302e3e687cf00c5302628b8609071e117c22e8076980f17744124be98b162fa2602c63d0c69300e17b82ac9803263c50c897297ff1cfc39e85970a312fce2e08bf297fb0b043d84bfb8de21ed43c94bf984b61e043b04bf7905e20b25fac6f10f7a1e424f3ca2b13cd2fce18f809c97e31c240124bef82e205e40bb8bef004a0ad415d80770ab202725f7c17102ee15742b18077056202725f6c58d05ca01da5f5c58d0ce52fa62c6887497cf10243374be5856210625f1c9dd17c328845064b93972600425efc0d10bf92f7610f874097b7105c0ec866e97b305e43374bd794261c7c5eac8b113c12f4e088839e97972f2c4d64bd1915a24ec1b84bcf8e0a20b25e6c89d00212f2e45b89a097931d0439d8783048d2eae008822d17552f1e3508076978b116c5cf4bc386be0d840124bc18f561ec4178858d00ed2efe18d821c977b05c45cf4bbb843e08725dcc8cf176f018c5dac89f11852ece44c801097631c2c2b487ae975f1c2c3868024975b00445d5c0631753226450c88c0974f0e745d2ca0b174728ac4a24ba18ed21c825cfc7df0fba01da5cec3590896105a5cdc48711092e663e38b97886e21925cac56309e92e4e044889d1436233a5c8c89f171f233c0444b8d90c62e2e4578a22971313b427587a8970f1da441c4b85846a0e325c1c0fb0c212e061da883a96ff2df45bf83b9076a090c57d4b7f874e0e245bec3af076a2c3a5bdc033018a06740bd808b00ed) (ReplayFast.packedGroup 6 0x215c3b38859190234145284cc5805a00ac1f083e3149a29041a383731276250445688b3123226a46628c81105e2152640c64319e130d60008a3d0c8220c442c8831000228f43208639148a00b401583e107c62934520834706e624ec4568919198a21524f0ca6913c2320431c8a45000228f448d8a4d111e29b435f8d29105e216c61a8a5099db288448c4c818c7229140008a3d005a00ac1f08845109e29341a38373127222dc4ff8d0b090218646408885104a09443f886ef0eb927865348639148a000451e810914b219044f08cec986b00b40158347072e30d2676c831005e00b401580290c6e216c291876714a215044c288ad1276341a4f0c001147a190408483e1149a20c46868634936328444d8463999da293431c89e1105e33224f0c001147a0f6c696864314aa294468789e09a5b20bc42b4d2b945626b231ccced149a18e40008a3d07b6042451b8a2f004e223c53686bf1a5220bc42d8ceb8f02294402a815502a6077407d8ceb14a934a63218a5514a232ac3468d278baa269466086e49a1f268c4568c3499db18e448dc481197518e652c8831000228f41ed864110b2216c084891b149a223c53686391a1e295468d89a3115a30d4528491b94b220c40008a3d07b6190442d876710620424016802909021e04520833104fa246c48f88af116625a44c5888719da12c2692c49d11290006088800092b7286c4ad4d218dfe20b2000cd21000229a41e38d23805a00ac637c34718dd33862d18ce09a4300045348a4514b2042441983bb107600ac0148a13142a22c4459898911e604ec67688871106121c3f98a4914ca347e1ac8bce9a3b00bc01487751899346e017802b192d34661ac844b0711345e42f889099db00bc01486b30dc218ec2918cec9a2b0e6425848d7811222ac46b4d13911612c4688c8110dd5000608880009a0710b41fd4d018baa1baa02ec82b0f55000652c8109000204c402e83b3149a20c46808a450786326c5204d01874e20c442b8767076629346808a510c7a2954017802b0052340c3018d05934622b44c28c4c9a0719dc3468cfb14d934061d3883110b1017602e863d14aa294467583b3149933ae017802b111e29b434685d519cf339c3014c3d934628844e5405d906200bc01583b3149a223c536805d14aa1a3430189a3115a272c451cc4b0dcd01761d38831005e00a460286370d66216c291876714a217542a086eb1982261a000ca5900020424681805d0c7a295452888a3187a12045264c3d93c2268c4d488ad1166250461e49e1946e00bc016802b004e180c33b868d14da21e443a841f08c2119423187b3148a01dc1bb87e10bfe24fc530881f116227843924c89904617fa61ec831186a215c61e83d5191130d64c28c3499130d1c52248a38c7a29545288d11149a20c4017802b0052228c6448603134622b44c288870d661b84680853e991300b401586770d1a29b443c841f08c211445228a4906ee0d2463dc93d07f622bc4aa48a3805e00ac014813b11da22b44d186030cee1a345368879083e1184675405d9a0629640848d05149a01741cc8831005e00b4014863710b22154528852307be1d9c52088a304f101764188cc9148a0d1c017802b0052322402e8a551276250445688b311da26a463d813a9a2300bc015802903da04ec47688ef115a22bc4d189690c0612b433b868d083e21e45364d0d8d66342e24088869a0729644188109005e00ac0148d0b1a1a18f452a8a51090229344478d0314d93436685847714b220c4084802f005a00ac0148d0d149a223c5368d0f14aa1a3430189a3134a26a445688af116623b448c8a23128204ec433886303ba107c3e38a611a22216c26687670f060c8c13e8a409a2300b401583d5148a0e541b94d0f906200bc0148c050c6e1acc2918a510baa14fc4c388af139a1b9433b860d09d228bc0138487110629243f98bc3179e2992686c4811a1729644188109005e00ac0148d05149a223c53686390c7a29545288d038d1a175430189a3115a26144e5853f1a061b92684c6b30c7518e6418802f005600a452885d5191229543468603134622b44c289cb0a7e1b9429186b30c71341e1a383729a0b29644188109005e00ac0148a5103da04ec47788f1115e22c44e689890baa1bac29f8d038d663406291863a99ff175435986ea99fb05e420e4cfb88c221e2490c8b5124133e6508891a99ef33d443340018222000267acb8b127933ce5c589a499e332ac52a4ceb99d62912677ca35123133b629f8a5099d700b4015802902760ddc00288ec99d30c6c04e4ce7934a33963768cc1915e2732650c00512cd000652c81bb19822934650800099c71b0c3758ce18b4a220a664c3d510b10016510893a800306ec0008004987b00b40158c3c986b00bc014876718990176418802d005630d442c400580ba00140848cc9076e0eec5208a691062326a66cc985146b28844ee4a2d9746245a02ec1bb19b2000602e8a35000228b444388850d861ae41838cc699b300140848cd899bf04ec66eca1519b7274c4794cd9805e00ac66483bb14d2223c5368c8914aa1a3430189a3134a22b445789cb14462214376880910c532264188c88999300bc0158029027623ac47688f3116e22b44598945134628546644cd790623012660ccc114b133564a28a2b12c9334e4578a0e99a3)) (q (ReplayFast.packedGroup 6 0x36dc5588223045208ac50f89dd043e2b543788dd1158a376c56e8ded8f7a37b26f7c68d10c5377e33b887c9bb727746238db71562087c50f822b0452088c5648db91ba22b1455a89a3155a2ac456c877115aa1c3c56085071bb619dc6ef846107d9377e03480671bbd37465568ac915622b6455a83ed0ee22b040258ad51bea37bc30486071b7a141427d8dd09bdf1dc456a86f1071e37bc56e87bd10c61c7c6fdc6771bf313dc3094def8ee22b543788def09ee181438f8df78f6621f26f7c08f00d2184c6f7869d0add37d620f84611ba937ce1d3883c9be307b46a24def94ea28ec415835b06ba00946f2c53109e937461d38a71146e027c30980d1107e285445988f3027637440f48bac9ba30e9c08581369b7336dc5588c4715b21dc41118229143e277456a86f114e228dc04f8dd115ba1ef438f84f71bd62ab41e78de51582012c28284fb1b7220fc4318063142a19dc46088b30c26226c47980d1113204dc08580109bdb363c5604deb8c7e37965608d8f158937466db8ab1188e2b643b8822b156a088c11489dd1346087c56a8a71146e027c6e88aad0c7e2b0456285071bc2379406886030bfe1a3c6f4c5df0bc22eb26f2c0ab015205341c8838d0212118422b8345157a2ae41dc8479107a2e941cf4dd19b6e2ac46238ad90ee208ac55a89dd043e1c3c56a83cf1ba2379420f846108ae2af455c8de783da20fc50788af08f225a42564de580d2019c1c886071bbf1fa443e4dd182521dc41158ab5044608a410f8ac51bba107c2308abd1bc2377c53a8a3b01a237441c684d91bc70d6c1ae80249bc31bc43df85090e3d377e3b883cf03da20fc5078a15115e22cc4b488f3096609c409d4ddd80ca28ec1c4839106ba04026edc6f10e3e180c2fc87bf1bb5311e6db8ab113ba2b543788c4715821dcc6dd4ddb8bbe37426ecc945145623aa6ebc6f10bb6372c2ff80d10719375656e8dd38f7a2192623cc47158137465388a37013e035406f8bac9b8f12041cf4db98d26218a623cdb71562141c5628643155a012c27d85051b922b2438e871b04562ad41118229143e280410f8ad50de217546dc8dcb188e371c1c48add1b9f115c55c8dcd869e2092623c3d5188e07b455e4dcb868a20926e3c82510ca0d1420f83889b73190c5568ac914e228dc04f88230bce004444c889b1182018c0f483b7022204e447588ef116e22bc4a289f50742099440e4c47874e0f5455e8111066204e440e8c4711dd36de500821f15aa1bc45388a37015a02a404f8db715b21e0414d82a104a20e9c1ef83d907c62af455a8aad044a08b41a387b51b8e37245648111104a0e8426f85e7128a004445b889911d62b0444d8db90a0a366a6e4c63d1582141c5624dc793ba1c7c6e2c76b158136de6db8ad513ba36f26e1c76f158137064418dbf8fe21d6a6dec6f10f6a1da438f4dbb8f6a1c7a6dbcdb715a936e60f380dd026936de6db8ac0913b286c44e4db78e3620dc50788af13ea1c746dac5d5179b1fcc409489f913e14045e64bb9977202226d9c5230c4136c62838ac0925b0b34100830111570ab426e85750d861ae44968551115626526c3cd870f2936be46d80e89b5b04441d04dab868e0e7a6d4c7970f2615dc2a84da783ca11fc2584da587b20a826d1c0dd06e1368621084ac9b3f0f041a4842106dd3676359866e9b3723040314d99875e20ea6cbc4771109362635986b91b1136566be8866971b2e345074d938bb6364607085fc9b1f1dbc6c6c5070e3d2e465c888c29b170f1c41d4d898cda2b326c3c303055936164428d8388ee10525d9c89b176536065c689a49aff285463485fc9afb288c6bdc8af141e20ea6bcc8631a7b34f450f4d77886e219a6bac0e106e135ce38f8b8d13bd25464ff895107f6209405f816297532ea40084d7198a61c826b7c47b1111263e50c898e88df13ac2c4851e88db11bc038846c9adb032c0904c5b88ca316a6b5c5930b1e1cea6b4cbe90ad5359e2ca85189acb165428f4d639ac62bf43b68b489ac71de43b58b049ab7355c3f087e31ab535863b38035006e294c3b98d5f94c6357637e873e9ab72f1c03b8d5988ca21e26abc87510ee118c5e34d558786354e025813a9aa31ae45b54d4f8cea19b431d80c90d4605ea5e3c6a3178d3536230838a99db33b449d4d4b8c7e18da6a4c6b31a8f1fc44414d4588f212b26a1c3c1107535065f188369a7f0cec1504d3d915a34ee50688369a73334c41b4d3793f2262269ac7b30e7534ce274860c9a6309443b24d2f890e32ea694c7551059343e62f8a0c9a0b26a441c88b3142933c6176807699d712044424cc58dde09443ae4c8187b6216261ac3db10ad2786382875a8c7329a431c89e1105e000451e8c3519020e9c42c4c818ece00bc01486430c8229545288a591a0a32aa61ac82f074e215a4f0c63914d227844178c81075630d2640c3a7000228f46408a4d111e29b46628a590d7e34a442d4cc5874e3312640c3a7000228f46628a5910b6320452889a3115a272c2ea8cbb0d7e128c3754cc5800228f4320885a93c329a44178a690c720e9c52289e1198a293442683a7000228f40848a37145e009c6754cc594d218e41d389e1076230d63c08a4093c3000451e885b0c82296448d8a4d111e29b435f8d288c7329a44f0882f000228f431c8a45186a2964662802f0052) (ReplayFast.packedGroup 6 0x22c2733cd470f5122c635988b09ccb1ecc38f48b19162398e56c8ac11cc31dd472fce5b198220da458c0ad0156342c4438abd08ee121c44788b09cbb03841b94e5b8baa1b9272cca111291395e115836f18a6303a72accb709a5394e0708c6b98d617f2728c0e11afe20f2727c7f315aa1c143d44e4d88f6221a725c3cd107526a603480650d6122ce4d48951116627ea724c067147608441234e47936a39164e9894c9c8726bc5108a0097e329d451d870717e139060aa8aac9c7f20ec6878e109c7b0f340f68e3b90761b9c660ccc1141d38e620f88669c6f112c24d4e358bb6038445b8e109c670cc413d4e31811e022c36d4e2f8ef620f2716c0d101c20e2c55a4e2b8e762b4245bc9a1022222dc4d6861e9c3f387c1b84e2986622052713c5070bf13896088861e9c47176c2fc4e2198fa0e7a70fcd2b1271387634e866c9c3710240bd4e19958235063b78d41181d385e30b86449c1b0ddc20f887c92df25bc6e28e0c9c2b0f6442b4e138d7e1b92708c5db0bf9383656a86f1070a1c844ee88ad13e638345604e0f83861baa706cdb515a9382e6a087209c131da4703c83f17c61c82702cdc315b1380e3f98e0188f622126ffc7f3110537f60f68d009beb342c55e4ded877620ea6f5c56d0cd9375e2b686749ba311ec63b4dcd815a02a43b3877105422ac24b7c7b515a922d645a896e9b972b54623c7f30e35212e3f8871b8d7e220a1c2cad5043e0e1445688ed128e259c44c8ad91b962af438d8c47156208ac55a884b06b20e341c480d1083e115c6eb8add15921ef46e68dd1155937363218ac51582176c283868d0bfe33cc434484b8de2087c6238ab104562ad455e8ab9109603446eb8ac91bd62ab43218ac51582176c28385ff134222dc4ff8dcc9bd72af45588ab9109603446eb8ac91ba30f240888dd09baf19045608aad03da012c1e4813a9097087c05580a9071a0e441a2841f076211e41cf839d021209940a684a903da2ab238dcdcb157a226456c8385115a26144b3894711da087c1d388531096375c55a83d907b62ac4556871b157211e41a7839f073a0444128826904ca099c5648dc9158215040f68523095204ec3b0841f01a220ac1c7471b91322b6456a8385115a251c6e58abd1bae2ad41ed8aad07b22ac43da83a713e623b410f83591bd62b240888dd101a20e3c6f6871b066237ce4a88ac09bdb2b543da86f1083e115c56e876d0e3e2e2c6e94deb870a22b44a3889915b2372c55e8dd7156a0f6c55683d9156226146e48ac10ee631360258c4c9baf214c1d3821f015a02a41158ab1053609446eac3471b9f12041ce4dcb91322b646e583df07aa2ac41158ab49b97226456c821f188e2ac43b68ad5070a22b44f987b50fe6204c6dcc5d5158136de0888aac9b5f141c6264d45869e0e7a623c0ad01521e041504b8b9716277a5d4c5d5102525462ea881c91330e144568a0d113123de1da883c918311dc24388b189a6114455c4899843e22643248ab0913302b405488370ece0a841d3883a8c931dc441b438595aa1bc44ee8a1f1b6e2ac41158ab5188e2b643b886491b9e226420f838511622af42308add0f7a1c7c6fd886891632b545008a1f1b6e2ac46238ad911ee373c44c8951155a08ac55a841f0ee20e9c41e8a131162262450788af12d2088c11489dd0de2374c56e8457157236e46a286f114e228dc04f81e71582012c4604951883e1dc41d3883d141e22bc4b48a0b116e25141158ab50de237541e98abd06f2107c1d3821f12a2115c4118ab908f223ce1ce889b84ca12aa44ccc4715b223dc6db8ab10ee2373c1d3883d142622c44c48a0b116e2514324822b156a088c1148a1f1402277410f8ad50de229c451b809f11322ab407d83d3071e2af4560834506b2372c55c85e70bc611e45d48acd073e0e7456e861b04ce1a746fc85409133311c56c88f71b6e2ac43b88dcf074e20f450a88b311e6282c45b89450c9217bc1158ab50446280410f8ad50de229c451b8deb071e0d146e585e50bce04441d080111bae099c44c8139113606346d74deb988e2b6447b8db715621dc46e783a7107a285445988f301a204446eb48c19bb6004444c889b1182018c3df8de78a0a1c7a6edc4fb0a4a15025d4c6f10f7a1c7c6e984fb17521bc43de843b0e3e218c2bf80629baf0e9c6e8c13700962b026e7c649188e2b6447b86171b6e2ac43b8822b156a087c6e88aad079e20f45058a15116e22cc4a288f31b9e0e241c8834501a204441d08267026d373e20f821f1b6e2ac41158ab511ee185c3248dd1155a311c56c8771143e373c2308457157a2ae41e58de69ba302ac054808b14ea03ec1c6814d06ba049a6dcc5e71b71373e6ea8ad48c9323dc6db8ab104562ad450089a3043e2b5456286491b62375a324cad5043e27746db8ab104562ad46238ad911ee1bc45008ac50bb6372c6e78add0c2e25443244dcf958a1bc46f64db986ae20924a8c14b1b9e0e3a47bcdb71562311c56c877104562ad4111822913ba268c56a86f1146e027c5648db9074e374431f83d31bd62b1455e87b30f7a1efc38e8df315ba282c50788b7115e25a46ed86770cf21a3c03188c110fa226c20f845711ee2ae41a784791a161b144a84ddb94e228dc04f86030bf202e42ef80111132226c460806303d6064c24084ac9ba32b246dc8c4715b2))) (q (q (ReplayFast.packedGroup 6 0x2b744568ac9106218d479287a702362fc441647a7956a0d1c4188635021202340458067147629d40478069155a04841d680c90f4e0e7c4a38a21143e398c4318867110a2ae43d9841f0fe23a744ee8e988f4f023c03487a69e4b3b4c4d4889915b222b456488310c6a022c53a8e77024235b441886350192023c0348f250f4f11dc24387a715713c964188f250c611e9e74e841d105a1e9c33a4f25906222146a785311e0d3c361a38d7707523c32791c8230bf93c8650889869e3f35f44314f1d88ee3a6a787c18f0dcd3c365118e59073d3b1e07a838a91332264564494f92e2253a74cc82d0f521eac2b482191d8d375e01080c91bad2266769867711321a7456e8ac11e1e3b4c44c8e99158217543ba869d15ba18fc5568605106a02b4055867710661c144168891106e28345078a211422287c4e6886310ce1bb43d987c7083e07b45688abd0e821cec26b837b1e193c6e23b84d2913320cc44c49dd8cea1e9c20d4899935222644ee8f17910a353e3f98baf8e0a2b524eec82b1da602340338a3b14ea11dc243848115722af42288417082a05e410d8baf0589226678b882d115a3b4c31d810913523a6405680ab011629d41a28d6d028a2b043ba8837141a282c5108a2b13ba251444c8359156a0ebc1cf847709022af422884cc913318ec08480cb14ea022c6b681451e36008c5608775068a02b40548ab91a9e0d8c2b4889915a2121c1cf83a5077209445588243052d3c6e1a28a3b14ea2f0c0128ab906b62ad41d78f19890e0e7a78bced313522b144568a3b14ea023c03485230a62146456087750baa20dc509882d13f22f0c4c4853d0a0e2b447838f150cea15b43eb873b0e821dfc7244f1581160194789c0cd02f53c463eb8e889e1f3aa456a4f0d8efe0faa784c833004214c4090863a9e071f1c4314ef78fe21eaa74ccef715ba3a6445686771e0620dc41986310a6228345058a211456287c4a28e9f15aa1c1478483af1e0e2ad2785c5070c053c2674f8ad50e0a20cc0848a3b14ea219c20f8f07156a398c1a38ab9073e2f0c23b84151dfa0b0408d80249e0f28ec53a8de310593c161ee84cc9db7288476d4f03915a3c02720c3a70776390277bc8ad1dee3c0641986349def20cc77b4eff9b2e133277bc8ad1d3220dc5058a2b128a02b4055808d011628ec53a86311dee0e9c1da83b907760ebc55e8ab1155a2ad4230811b099a126c68c8359046a20b427880249def042477b839f068a39f644287f31cf93bde23b848709022ae455e84511dee3bf60458a751df704846b68ef98192105a77bca3b14ea046c2988bf11deb2f0c4164ee383da1bb276ac8331da93b4e56686771dc63b4c56c4e839d060dca778c36310593bbe767896a9dc73b8c7788acd0d723bbc55e8ef3910e230605680ab11813bc6771888f1dde2af2727c7f11c9d3bbe2408c7715993bb63e38863144628445078eeb8ed220da774c14f15593b9e12d875c9dcb1fcc6754ee380ca01a43574ee186b2348276fc8050eb93b763be875c9db7287c4314ed98d8e342a76bc6b91a153b5629886309da72b0435c8e609da3206c767c9f913ed3b3635c8dfe9d971b1c6ff4ec98baa14f2763cbc305853b163ba8ec3906e3b0668785f89d7f0d744164ebd811e01a4011820f0ad61eba75dc6b911053ae637e82431d6f1dfc39f4eb58f6a3aba759c111076638942408eb19c8e0e7a60cc0ad01560f5460c489995aa1ed444c8eaf8de21c82756c77f0e753aae46880889d531dd469e8e9e9d4b1dd47528e5a8a7314e43724ea7890e221a672c1ed19c93a96660883e9d472854750c6ed13a3274c4e84e9f8f6e218a74ec02102f2375a74dc109073d3a262b48bb1082619d2741c22b156139de05580a907b6190c7454e69880e1eba731c42d10cd321e08480ce915f34ac4e448ad9c6239a44568e63115e2b64458c831190d22be73188ad11622b7473486b30cee3a344578e890c7e39dc55e4e63915a22c456e8e690d6619dc7418e62915f39fc5688833115d39fe5c38b8d8f8e2e32457c0ad015629d451d88871a1611dc2438abd1572134c20f844b10ce2ad45118347115e24f41b880d10c2214545e18e7e9d331dd45604e83906218f442a8e831d2f1df45684e839a163a0c55e83d515693a560458a75027e030c0904e83868e0e9c05680ab110e342c23b8abd09a60f7c20f8ab110ce08ac6faca2912860dba456c8b10d66023c04586d90cca199c4568ad9106237d4741884f07be023453a8883110e37fc3f8848715aa2ae4382875d17fa0982741c8871d0611dc2438e93973a2ae2748c359082d22b6047808b0db2199c33288b115ba39a43598677106a224c7468e910972130441d808d00ce28344568a1f1106221c43187f1090e1ecc55c8417083220ac1af87a905893a467348e8d11622b743598677107602b40558a0d115a287c44388671d1f11dc20f84cc9d1b02ac05483a7075e0eec55a8aad0c7e3a2e07d81569d1302b40558e87996e1352742cb8d10713a0e05680ab00ce019444188871bfe1fc423b8ad5099a1c143d884731d03101c4164e7f9bfe39f65e78ad49cf71b9c4338e799846272a73bce3d155939d61a3836e9cdb03447364e7381ea0e3a738c4a10dcd39be1f380fb07d939b627b86108f471e8c20e4c818c823202735c243054139a64d488b18cee) (ReplayFast.packedGroup 6 0x3ece3db88649f5f19f45a94987813a07cc323494993ee27e44e748cd92922d4438d894916a21afc5a183df04c61fc43fd87f90fe62d5c41787810e0a1d6c3ae852304a209747bd8b131f1a2ba44c388cc9f1b0d1c08883ad0742391c3114987958a295c2278e8117812336382882f0baa2a445618a55151e2b1452b8ef50252148c382852f09de02743d481b103e61ecc04484cd119a0c8c50c881d117227d40268a11130e150a7bdc359105925261ef883112923de63c088569ec720c4320885893bf3d8c40949499f5e20c41ef8b430baa277c5898f790c82213457483ad12913de63c08f7692932a445628a5700a62c4c1a38b430baa252420f844f089a131403b829f0542096c10f824d06de1bf449f882d13f22f0c4fb85131a6a204a4a4ca91158a295c0298b430baa131c19183390676206c4fa8a111292220c3598f7910562f0c29887610c76094408483a09ef33e3441644c7853e3de4266825d10562f0c26385310eb618ec0e68f7a9f631a4443149df911e2d6c1ef83591eea34645aa821f0f8e204c4fa8a1113be1c84377882c9f5f1fc44188a9114ae1fcc5ab87810e0a1d6c7d6c5311de93e3638287091f19227644e80109f5734244414bb58666018c5da893280bb017420a4977941225da7d4cebb16a62a445628a570f661ed45ab8fa9057232445e3866d17de19ba7d4c41517622f0a7d3c2fb05f20e727d2c2bf08293e8e20f8fa181a20dc27cfc8231c4925d650d89749f3b2d6c7cdc45110ed3e663da8b569f2b1fc44408f949f2f03140ce81049f2b188c291875e9f27083c1264f9183ba13327c7c217042a10527c6c2c508293e2e3f88f898a461d6a7c3cd470eb93e1633e886298fb0d1c150829f043e09441b78c7d07413e0e0888ae89f03288450f88649eff0b8420a4f7d858210527bdc5c301393de620b8f7109993dde418885a9eeb090c68c4efb88961342263c1c9098e3bea77cc3611df13dce35986309ee3071c0cd81f69edf1e0c42b4f6d883e21927b5c7c710c93da62b284f49ecf178c5a94f65902a3d8e4328f61984627ca7afc41d082a067c5e04f5d861e0c54266844f17813d6e3d9881c8fcf1ecc3d547e58fca01d43f34f5986660224795893092f728644bd4f578e421c9c379850a9eab1db47144f53869e121c1fd4f5180e601c43f44f4f8d3a21e4602c66f0cda0bc40cf8be900ed125e0ea81d91809125624b809709293c3e51189cd0d263c3c4334f4d891e3d2e36788869e932f841b74f478d4e1a9403b4f458cf238f635c8e3c9e871af437585a10c393d06039807508d53cfe1c683890352040279ecb2d084e2cf25ffcbff1e7700dc39f4a019402209279cc507168d3cde11b873c99d3011c6744f35806600dc3084f338bba389a798c63d0c1d301e2838c070e3e2f545024f2f83aa18ea778c02100463bc2796c19f0ce53cae50c88cc9e53314c1b74f2789d615b2721c8251c861872792c033006e184a5c6cdb115ba226456c8ad10cee38145c688369b63226456c8ad11b861e9c769869d158a176c44c8ad90cee36c47614f1786920dba631c5f918c61c8a77ec7bd10c53a66198881c9347044431048999da6226434e8e990f4e19dc5688ac50bb6268c5604de3947629d46f1489991323b4c41787a70cee2b74382808d00ce28ec53a8efc9d332264769882f0f4e02340338a3b14ea3c5c56e87d710961c1474c4f1791321c14769882f0f4e02340338a3b14ea19dc77ecac10d7e396c4e58a21143e218c44187b30fe23a62722c7c71c89269650889a49cfb104c4164e458a0e36066c085f89baf204c76d89f29347141c2fc89a31442272c35f8e5a9b93318c38f4bf18ed6218c5c58720935328444ef48999b961e9e456808b14ea2b2444c8ad9106226a432087a70c762fc46b6882c97e322b47698ac911322b6441887a70c76023c0348bf10e0a375a3d3cac911322b644d48ac10a461e9c37787050dfa2b5456885d51b921dac3da853d19b21c7a3d3c89915b23b4c5648831115a28ec53a882d0f4e19d478a8ce58a622f0a3d3ced315921e9c44c8ad9106220b429189a91582190455680ad015602340458067147629d404780690cee13bc2b68bc3157217547158e9910e621b43eb8ad1093637243b584d30a7a2af467289869c571fc45cd48ef942223ba4d4c8ad1da62b2444c8ad90f4e20c431886350d3a02ac054808d0116019c0328a3b14ea01a44d48abd09321204722887110da38ac73e80cb1ada055c082835906b62dec01284ef0ce938ae08483a7109e3bf41cf8f170a462b1451d80690a622b0428c85d51e4a1dac7154efd868e0d3c55a8ab907b63bf2792c94b13f2262429e8f170a0e38aa722c8ad1da62b2444c8ad910621e9c34e8ac50c6a18c429189a9157a1204084885910aa0e9c3b387450efa2b044168ad10baa141c1a2853d13170e7c722898a9353022c53a808f00d2223c42c83e1024235b45e78dd68f4f1e9c44c8ad915920194034863d0d611e9e56e8ac911322b6441888ad00ce019433b8635021226a47928ab50f4e3c9c2398ab91cc6288c5088949068e02b4055808d0116121c24d8f0d073e2af41d384cc9e4f19dc769889915b222b456488310c6a042431880ad015628ec53a8bc309de13a433a86110812103c74a84cd157a27762408f0c8f4f19dc769889915b2)) (q (ReplayFast.packedGroup 6 0x9860238260824f01140934519806e1462083c033020d0cfe056833e849f00d412741f9815607e228fc0370a3d146e01b851a8a4300dc290424d806a0932124c0350491092e01a824a848f00d41234f7181563dc27cbc0331f2d3c9e2c48f2688df00dc2374fd78f06216a6d9c3a3073e09444118db30ec53f5611a823f05893f4e4108351045e1c827e8c2df067d3f1637f87d90e793f060f683bf09593eb60d686b100ea11d27d5cb571deb1fcc4424ce58ace19b2263c5330ec904ce0998477098e221263ec5670e0a20043d4493b8e0a1d92263c1330fe62d5c3828a91158a1244249809d08ee131c466ccbb16a1131e3f98b570fe211dc44386b916a6329c2b384110f6104ce099876715222b1452b88cd12762d0c26383390eea1dac5ac8b5507be20bc7b7885b098a31f47e04c9b89d21d8263ec6fd105e190463e8099100a3eb439e827f0ec233946904c7d905e02742e18f091de9131e46684c710663f02263cb4302663f1464d8b4302663f145a181330ed62d5449d88cd0ece0f7c7ba8b13098e107c7e0885b15222b1452b864115d2014c1d6829f18fa1d640848faa898f04cc1ef876710b623345488ac514ae3f041ef864100a6131a4f5c9f913d53f3e4a2883a9f5b1f6c3ce87d910023eb420c4fcd891a22127e5c2510a461d827e4c24105413f1e3ce873c9f8b1dd45ac4fc18e362d427d6c09d02d201da5f7c7a10ce524ee0998bef127524f6508893c9f0320cc4164c0b84821cf24f4ca2113d12fbe46681330ece2a4452b8b430ed62d5441786fd0eb61c6c7d68b50978709fc3ae4b91833613424fbc6bf1f19233e4178c9a918709447ca47c59eba1ff404488cf1436230c5e187c50f86018a466c7f1026623343f98b570e0a24ec3b38a9114ae20bc3ae875b04fe2d0c3b58b551dea13a46ae48cd919a04cc3f887f316ae1c142278ac514ae113403b876716861dac5aa89878fb21ea42c4873a928b3e0450648cd8fe21fcc5ab87050266233449dcb590eea2d0a466c1330ece2a445628a5707be20bc266875d0eb6097442d8ef50a6214bc4c3487b83a6105a142c5e316a104ce4668b59168621ec1ee8ae907a22c4c6c58a0b1456251450989f913ee2834510893b074e04cc13182851815287e5cf8876941f0ae420a4285919a2d645a1887b07ba2ba41e88b131b16283c50889cd02662b1452b87f10fe62d5c3828a1f16b611445c88295050a1d74414887710f2105c0d08b9e9723114426981dd0baa2fba50fc8cd16b221ec1ee8ae907a22c4c6c58a0d1442287c5618a55151e26263fc87fb131226b45c88bc29f6f06544334f2b9e56022243dc8cd16b22d0c41b8a0b145625145078a11139a284c4fc89f7141a288450f81331586295454785d51f6e2c4c1a383af10f6204c40d83231f4e133c26a845103ba2d6c37586c3131121ee4668b59168620dc50989f913ee17547db8b13141e28444e68a0d1442287c0998ac314aa2a3c5628a570fe21fec3fc87f316ae1c147e08323067620743d987a913122d6c228887b09a2069c2c58bc70d5526264d68f5d13113f0626a81dd17dd3ede0998a91158a295c22584cf09a20c8c19c833b103620745ce87f10fe61ecc0e3819b16ae027403b87050ab61ea27cec2e50589302e1a38ae9093a2b0c52a85d51026206c3d982d71f4e0ccc4998a1b11863e744688c0a9f6b07743764fa98a86151426d850e9ebb1a4c21f886697872194431843f087a1a440314bbd86120c1c1ce49ad891e244e3628886826723345ac8b4317860e9c1ee83d109822ba458983471b16282c5158945135a04cc5a881110742094448949899722302a489c11116b22b1452b88910e361afc3f887f31cc238943118b570cee178c291870516a61d94414887d177a105a099c8cd16862f0c1ee8ae907a22c4c26084c90265234606e843f06e104ce5ac8d8b141628ac4a28a0f1422273450989f9131227dc5068a2112762b0c52a8a8f158a295c44885d502663aec40d881316a60b5c3d98fa916aa21f433b8bc71cb61bb412082f303721b0c0f482b916ae22143dc848d177104ce2ea8347074e2b0c54787f10ff61fe43f98b5710661c145f781e301122344504891302661d743ad82510a460e84097854282670d1c1d38263151e0a2c3bf876516aa148c2a1812f02660e841b9822504ad377e0ca83709a2f389441183a0978723345ac8b4317862d4441b8a0f1422273450989f913ee22442ea86bf08a23f025e1cfb7119a2d645a18d1716b611442ea88371426283c4fc8a1113ee27346ef8a91158a295c3f887f316ae20cc382875b17de1d74299853103ba3e3c7ae809d17863ed27e1c20f08293ede4668b591686345c5ad84510baa20dc5098a0f13f228444fb89cd1f6e377e409881b0f660c8c26681dd1bbe1bb27dbc8cd16b22d0c41b8a0f1422273450989f913ee17542288fb716a21afc7e0ce610dd619dc0ee84cd064637dc40e4fb78fe62d5c38287f1119a2d645a18837141e28444e68a1313f227dc2ea8a91158a295c4198bef03ba13341918339051220743b287b30a6614c402e809d17863eda7dacfb5082d2fbe5488ac514ae1bac37686b30d7219dc5a9866d0cde15a45f78bc31ebd345e4668d169193018c4e388c89f7f1b1c7dec5e30c393eee40f871e9f7334e44fa4fb7882e0b047dac1730049) (q (ReplayFast.packedGroup 6 0x2eda83bc48b09122ee283ac3c5107541ce5358ad920d22dd282fc64320bd41c646f88c4a0df17542a1506d8176198a835c0a701461baa834d05d0d4e1a94833cb9f18b621da832c47720c141464ce865d20a2196a831cacd003a006400d89bea0b7297454b8acb16062dac11583c510764134506453789ca16842fc85370af2416a830d037110d417e1f08858a0a3187430f90510376267c0b0834b114223ea828c6f520a1417643a887908ca2e7a82dc50d12e641664bd8528a0af239c755505584a209ea829c1ef11522412828c0410b4e14a4008c0111301413e2fc8507168941361a48c5f000a267c1b98f170de61bd407180db08522ecc6cd904b8d16412628485f8a08f40dc7535045920207ba821c5dd0cf21b943738ce1118e24140f78185031a19742fe89a5137941065c7903f9322154a81ec6e719c61a2c5dc503ba0760f2c1e08af6a0772bec1e28b0ea0730ee41d78af69503108454050378d721afc5ae5035869e0e72819c2b30f5940c633e8b6aa05f40342788636a05b1db457d502b85823d7a814ca6915462b5c57986e70dca07a40f190278ba617345dc5025965a2cf423c83faa04727fc50189d313f22e04810cc831ba5407e07e845f071540760888622a0370eec1dc8adea0330f3c025827ca02f07340fb501584be1d92809cea7165d404604d85bb201f1ec453782c2a01b01240228636a017075c09250098cfa2da2801cea72005401e0e9817aa00b1ef438f50039a162c82800c9f913a63ffe378871e9ffb025c36c4f3b806a3cea7fdc5d50096150a7fcc0970db53fde01a803307193fd638686d786b620b236ac6d701321b527f9c09501221b6a7f8c70b10593fbe72383a09fdb075c0934feb8e0e1d6a7f4c76d0eee2dc27f3c35b105a084c1c44fe587160e441ad824880ab02a402a4fe387620ecc56f4fe18f6e1f1c5b74fdf94d62b6403b4fdd82222bb27edc023043215ac3d84fd99fa61abc3064fd38c2206ac3064fd1867a0bac16f87aa9f2713ac2888a9c951b007c1ae8a8c9adb1e143ae4bf9885a1f1c5488aa999ea2192552c03500660e42550c049008e1d9230dc61b07412a763d48a6f0fdd2a663a08a2f841e28ba54ac77710712a461158c12951b03d4544c38d07160bb41244a858a361832540c349077a29f6115836e94f311e41d884aa94eb1bfc28a8a738ad213d2537c7a905ca1ec2519c1ed079212ca517c2e1048d28ae66a84aa94432e2437f85170ad61ea250dc6e91292207250cc3471fa5009652d8024940b295c5024a03949e280a500ca6f140127fe53589fe93f3299c4fc49ef94a627ba4ecca4713b1275e51f89d693a7298c4e949c79486271a4e1ca4b138526fe52f89be942320bc5fc409d947602724ddca3b137526e651c89b8808700c40214039946200e24b1c02712c5282601a8f92940f0c346b6405580620152029c03100a5013e050804e809b0284026405181420142027c03b009d013601d804c80a300ec028409d9466027200ec01d0139006e00d809c8033006404e4025952a0092502ca910049280e544802494032aa401249ff954a00924fccaa1004927be546802493b32a0401249d794f200924e9ca9d0049271e53e802493872a1401249bf953200924ddca75004926e653980248127024c012409181220092024c0490049011e02380248087010c0124039807200924b1ca2f0049025604a8024808b0114012406392c6018a008c963002102264e38088914f271c45348bf938e22fa463c9ef118d22a64f788a8914b27bc452499393de264a49ac9ef1269232e50488ca91432824450490b9412242a473ca0911cd237e50488de917b282445e46fb94361bea46aca1b11a926d650d89c29323286c4c8492594362492484ca1b1211237650d88dc91a7286446949239432248a487ca19121d238e50c88e2932f28444cb499f944228024ceca211375254e5108952925f28ac497430b94560c2a4b8ca2b137103064b880c092af25c44ab48f592e223d24cdc9d3137d26664e989b48b0b27e42c24825940e20924cbca03104924be4ff882491ff281441246fb93ae1bea46cc9d90df517b64cf85ec91ab266c2f648d3933217b2465c99d0bd916164cb8584861724bc185419991fe0662060c8d90181022646a8088918f234c04440639196018a462c8c500c522a64638062802322a400848a7914e0042452c8a500212286450801097fb1c345fe4c09806e302272bc7731cad2fc63e38bf09ca30f1c7284f09803a3c224c3c6ff130d3af61098ebc99331e0c64c4cb586b232d2691c3af1a45045e01e811683df028c0f740e78056039a074c02b01d10cce0528332845f00b41174231805a08c212bc03f04ad14ae020852a8a530104294450d805e1432285c02f0a15143e017850e97f31c245fc404f8052013a026c02900990146014805081cb00ac0724f9385c23e4a24bc831092d3e6e4478f9a9eeb0f5468c4d6d815a3f426b3c3d11ee930664478c189acb00dc6b34c03806e35922ebc0451ad902be05785d68a6b012429a451d806e147202ac04300a9176605785d881ff00cc07f41038066040a080c033020104160198104867b02b419e4341815a0d021a1c0ad068507ee05581fa80a7010c02942cb8596300a0fbc0ab03ed2fce0248bf2824301140904125808a0492091c0450245) (ReplayFast.packedGroup 6 0x1acc443847b15f641a46ff8b06918313944608b5b16163a9c35986c50d861afc5b288310c7a234c66b810921a61df45b950d38ece0eac5368adb154e0d2411590d31682417c57a848717360e7c4a380051cda0dcc37986f501a6227487dc7fb171d434e1a490d291830d2432788c1158a295c57f8ac3151e419c35986c50d861afc5a88c050d422f1c87f90fb16aa356c3f18b3508f6108487e888512d2259c49e895306e20fec1fc80b5030e331e1818cc6a2030dc41fd84ab1f8212b405a8185064a039c46f8eaaa1ff20c41d383c310b2190457450fb958a295c83386b3180a1a8c35090fb12d243f45cf90bd16ad43f652b8ac510ee107c62d8b3508f642b2602c879180a21d287dc22b14ae2b144d4893d1e2e107c43b88790f661a8c5cf876d21f33abc5ab506794ae2b147268b351bfe2d5c779d05d0d421a8c83348c187de1a7443c887505e243c403488c11e623bcc5bd8d9ca1e31a7443c887505e23c947a790f10fae1f8403b819f035219cc30990f78b763c9a460c69d10f221d417883ef00ca2b2423588c1197543c634e887910ea0bc47928f4f21e206a403b8be90ce6031480350f185e21a7479286130b2e146c03b84eb1e593bce1788f250c7a3cc430681a90b2e11ac779807689cb139486b50938ef62c42823c6f9113a411c5c7505b8d024122823c4890ffe22123dfc22b209913961a487bf208e432427283c51d4e1ae436286c316a6297454b8acb16da416c5b3883b141a285462f800513a2424c5c78eab1e562404878899f21e643d46c885f90bfa138407180db176e22842bc82050dda367c0f750f58d1e1a2c5db50f3878a42ae1a490aaa1e32d4c5658a9714ba0f141a485df0bc222841108d9f06e63c5c07180e10be610a40f78bb70dda43be2e78b46a0b70f1441d8a0d000a28d441a834904561dc482d90ed86e643ae40f85f50e4543a633d8bb698ab20e43bd8b4289cb43141a486171d4e1ae436286c316a6297454b8acb16d631545b39093171e3aac79589751842439c57683c301c243a487590e31b22089c4d089a7135624bc69b894306e210ac6cd8b470096140c2e7853f09ca14aa875c0e107860d2436f868f0d16366c214822706ee24e44a0892f18d2336c2ff8d5509c21432874c6c50d720d242ef85e121d243aa873c83121cd43ae54b8a5d113a088447c8acb06920f0c07083731272250461c8c6919b62d1c3018d550a0607a45db816308523d4a849c489110a1fc43ff909316d143a64188acb152e297436f85f30d1e1a2c86a90e915da439e3208c32a1ab08841138de891e334dc4784c5590621ae45658a9714ba1b0c36283490456315486a90e315da190442c83a707c22e6c59c84871502108449c8ba3187224bc1cf8bbd07f61bcc37a8b8f0176227286acc55045620c435c8acb152e297436f90d515da190442c83a707c2413459c848712ce368286ac22b15962a5c52e83c301c2413447690e698ab20c435c86b3069231548758aed0c82216431a83a707c24352875c22b078603841b9894118d23ce43014c55903e08ac41886df0be617c48758aed0c82215442c8767074e3152629cc5306e543ae11590e987860dcc4a08cdb21cf35545a350e598ba180a1f9c6790bba0d241e180e11b2226844d58971128619741f98370a1c70f0c630c0e118c23642870c6771cb5437e2ef85e11765437634590b2a1b71df459d4e278bba19e471350d98d66042466b47bf8f7e435e8618b16a19b393458750c18f662542854d0c1133e2b362f588a094bf175458847bfa152411c3df90cd21ae297c5b98ad114c62d9c5b786b920d2393459d4a5f878a1dc441c8a0d000a2a0475386b914be2b345b68b6920d22ce286bd0d721862d9a86bcea706921acc35c8a5f159a2db45b58b690c7a20c442c8cd720d20e9c86ac1091672434e23d8e21150143460258eab0a86151461090cf89b614aa866c7bf16162ac45218b03160e1ae483490cb9c9a2bea3dfc7bf2193430c58150c78916221a3dfd0a90f7e411a862cb6d21871ae475347bf86921efc75386b916ce2dac378822b0c7a20c446988590ece0e9c73689f3168e1ed46da48d38c7a20c442a47bf869217bc30b83c51d4e1ae45b38a5d15961bc411587711072283451a8005133e1c84391836f06e602e43df87c109be10ac4698d9a9cdb28d400287231cda0dca85ec7f3173542a675390a90d721b143618b03162e2db45b58a5f159a427c5b483c515962a5c52e870f0bde2d1c41d8a0d142600147678d370baa1fcc85e50c18dee17a44cf50bf83de1bb285ec77b06920f1440d8813065a0c9c3dc8f2b12e6366c7d4842b04e20dba85dc63f0c1942e641c90b78ef62d3a85ac67b2167173c37250b18e7e1cec857c2ef048d42b619884aaa15710a4113836ea153411c853c63d106230ca852c3311465427e3eb909f1e8e21d2851c5d5168d42862ea8b4aa13f1f8c37f887705da0b8c3a087ab0f5e14542de8d68a13b1b9484dcc3d0bf1424e37f87d70f5221d443b8be9212542662439034a12f13dc10f8d5ca12b1bfc3eb887510ee1cec2ca9093835a1aaa848c023041a2ffa847c0e10cf217f2846c3251771422e19883bd095542262e08534a10f148c842cd4721071bf43be882f0eb5420628a84f4a0ff40e441d507d8dfa1cea83dc327103541e63908b8f0f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x220c44286c50d861224888cf2b1d562e3c6cd90f509fa44f445048f3a1b6193c888911d0d661b1436188f3167e2af455d8a87149a20ec50691531102455c8979154a2af001451a834904561dc4876904ca2ab20ec50680051836254c1a4887710ea107c33b83fb07f244f466351539076283400290ab183628544e88c5f149a2a1c55d8349110a12247958eab171e24046cd90f509fa44f4450822106e603840f786ed0b9e2cca89ec5e101b631aa27ec5df09fa17e2479c47b0842436c88888f3227a3c5a479c64f21b6444488e86c50d861afc23d88850692108488d88f3107645461a48aa315ae454449c8ba318720e7c82b80bb07f545461a48c1b06e2036c8a848f39416285c5d188b511e545465518ad720ae45444a35057873e2ef482b8116a2a3254c1fd8cc707f1453e2fc86ef226f13dc3a0511d8692221c245848908f62cfc55e8abb150e293441d8a0d142a28d400289d1183642ac81e914b03de038489b8371223a453620f8878a29724044818f2b21ea452667086e4a26f29345438abb01c20dcc1109136a2230d243278aaf14f62c2457d847b084220ec4428887141a1b14361800512a6306c1b883fb07f2036c66350dba2220eac86d51419396396a89dc873178e0bac267512196c23d8c57850dba2220fbc5cd90db22763a9c35986c50d861afc44091212282226456488311a9e19bc78a882ca2830d241f7914110f2107c78b8939187245328a0d1310f6619dc8a08a5b1ec628fc07090e306e6207c49f8bd51ac21c828a0c67722621c3c3d98d59228203848718373103e24fc5ea8d630e4145065cf87f10fe62d843508bc7173e445c5785121869221dc43a9121083e118c33b889912722f1c5d18c39004e28c451c83fb07f20c0c4638eab11d20e7c1ce80bb022e094c45085df21c544ee8888b9b21b60d241f7913b1d4e1acc4409149228225544b4914b10f2107c8a6c3fb02b219ba8a5c6a322861084856514987de21dc43a841f0d463c5c235800505c6259c3f890ad0fe62cf48a3c7050f5545162838726a287293c5cf912aa28326a449e8f17083e108488e8878a1b7087c11590db226221dc43a846311322f1c01b8a630efa1d0a86dc22b07de3a9c359913b0d8a44bc86d513b80ca019c44c846b10f144be899912f0fc62f1c602512fa2663014351912ea1b708ac10f913b1676436c89fc6fd0e7944ee43b841f110244ec89ec00512ce42b289dc877083e089c11083490c9e306c1b880db06621fcc3fd84ab12ce254c1fd83f9182b058c60a82aea27337fc59e513790ee21d420f867701c20dc44a08c6913a2364430186e70dca437c0f485791b3544c6899913115a21f5c89ac7f315a944ce53187d70fe6299a898cd591ab644be5cf912d8fe62dba895c7f3167944a65d489eea24f1bc45b0512581c23c2a891c641147d35663518d58a24321dc43a841f08c622641b88bc701c2447e52d8a3f1ec70f847b14327902a204c1939026a23b1ecc3518a4f178e2e7c3f18b3d16761bc4115876d0e4144465588a4322221acc35f8b011062301433b86a1223a0e9c42c88570c821d9c56f8afd01c20efc57d8d5b1e9e316c58288770a0e17543d9860310263b3c4d3511d9562290c88886b30d7e2c046028bc70d461a841a483ef17361fc44408f4f15f6108488b8adf223703847e0911999420dc288bc8310c8218d4318811d023605ec33a85b909de15b48069115973e444e38682b70f55444644190cb1e9f290c55887f31e9d443e2ed861ea21b0794256510b8852290c5588349045a0b3458283f91ab611ec57d4f4f9de62c1a60dc3490856038c1b848c189ca23047a78c1aa173073426950b7803a00640234c1b96f22c2c753812da16e2c2c5bc8c1b0d7e1b0c36283c52172283400290f314162e8c5098d3712a60d245cd8881025a10ac884c371030e0fea096c7f116ca00145858b79078a29b456d8aa722160dcc1cf839d177a02cc1288b8f11ba2edc37e88330eca039c5a78523025a442246ac8d5133d442e3f88b0b16f20f145368adb154e0e745de825104ce2e3c5db86fd10661d945a785232213173c2a15079809609ea823d0790dee411a83cc7930aee1e5a60dc6bf16ca1b0c3628b0b16f20f1485c8a0d000a43cc5058ba3146a29b456d8aa706922dcc1158771183610ac5cd87f1110241e45bb870510660e741288d6ca15f1cfc39d820d215d441e47c8925055e0ffc882c0b502c5440637f87db0e8143fe0258544a0cf283450b800512a622d48694f4f9e9e419c5ac50f98f92174c40950798de21ffc83c506795fe0f145478ac314ae2b1483386b30d8a1b0c62a8c05141a285c5e38a35000a254c45a90d3166a118c6ad887716aa1ecc3ef822b0ee243e2869c34908f610848804f4f8d3a3c948698f4f078a0ef456c8b3f20e63014816c6b31bfd3d3e869869d10f221d4178841f1e4a0fbc81686b31e9e19bc3368069011e2b645bd8c1b0c262b443eb8f26a05b434c34e8879083e21d479283ef110e11ec81690ff183644146ad87d71bfe2b52882c69d1e4a2b4483491039bfe2dba60dc22b0ee2306c78b50ff9bfe41ca7efc7b309ee165c39387711fbd40b634e887910ea0bc43d98f25157a2cfc2358c05033e06a433986130b7613dc793883b0fae283459d902d146a43f61158726a1a71a747928ab1180a) (ReplayFast.packedGroup 6 0x1a347318a1d110e1b0c3628885085a0d2461c83f906060fec51389d1144624f44d28c230c9e346c8bf912f155e29ec4638b8f11fa058c07183750bfa08048ba512f875644ba8a4c0e306e944be4d2917f110e1b144428303197624f41a48f17183642ac1b8822101c244bc8ac9148a2fb1b0c362868d1cc6288c669917d20fe2c228bec64f0d1a398c511893d134a0d242168d1b22fa0f145518ad7171e23e48bf816301c60dd42fe822122e945fe2f080db0bf945f63468e631446269468d8a2713a2334c49e8349085a20ec78b8c1b21560dc45518ad70442036c88b517b8d9a187a61bc6cd186d45962d7861ca2932a4c5639116a25f2aac53b911789ca17d6361914889cb3cac8b28b8e81b30fbc27285f5156a2c7c06c90f11625036658f8af701b22c742439117225e0ec45875117a22e221a8bcc82f0ec945c63788b1aa22f2ad452386b30d7e2c546028677178e44bc587911715c207b4442917110ee107c256896d13a2297e52f86eca2e31f7c8a6c7f31635445e55a8a47180a2f1c35186a107de38ac88b512f956a291c7798ef51635411e33b914c9bc321e443b87e3178d036658f8ab314fe291457b9171225e1dc441b8a0d1426282c62f891d1746221444385b10d8a378481d9047044608a406c8307206903667958b8f21ea45d463585f90a1214046cd80d91139411e5598a7f148a1efc5c790471621378657b9171163e1dc44428ab5148e37843ff8ef31635378641b88870d8a3782897cab5148e2bdc58c8d5b161e40ec41d8a17116a221444386b3225e21dc20f90aca2e32c7c55a8a470916122423d8b0f1ab62c643b888371bc3283451a89e91bc1459e7958b8f21ea459c8ba8c6aa2cf037c06a91659b3613f444e4de1956a291c6ad8b19156629fc3278d571de61ecc58d86f10fe636f46f087911bfe14042d4855113222e3a44fd0db125e1c8c1aa889ea1b71bd4379889c91831afc88745f589ca23042fa8b0b21b62bd48b38b7901c20f0c5368adb154e0d248b283711272250461c8c6922e208841138ea70d8a1b0c8bb8b8f09120fe41818884a2ef43d46c891758bbe178444e517181c20d241e1864f22ce2de48b283711282336c49c8c3915b62a9c24383fb07f2221c44281bf06061b0c5c788f922d635545a7516b837e07a436f81630bc2438a371c94119b631a449f8d3717aa0384025850722c635543718544a2cb45ac243916504562dcc3be821f0bde45c4442517389ee1cfa8b8c7f122d945be37f873ca2db1bf4841853117fd45ae1e180e106920dcc4a08c6912722e8c214842b14da2b6c5538487110e221436286c3073e0e745de810b04a645a67958b8f1d5622846cd90f509f9459e07083c315b62a9c1a4864f1b1628340028373090e442a8aac2150585436e58583ab16160d2432790db16f245545a0847b22b62a045b990e722cb32ec5b2515b800a32ec5b29159906219048ab51558c9e2c2c86d915516f1455e4a3839f110e312e0848c4aa2ab3d8c89dcd2f16c9436e56d8aa71076283400290db168211ec88ed10b1b3d436e5368adb093a2a9c094903d090e09ca81ec83b141a00148558c1b142a2744110910b223a122c2448881207917d646085f509c93566210911a91e724bc4ed87208beb436c2fa88f320722c22479c5f5074e436c1e283bd167e23cc6ac8884a08f1dcc2838a3518be458c39387cb21e923ce23b88f31106356656c8a6b1ab2355c5cf8f4f8fe62dd2479cad914d61acc602913b1aad17d686d83490c9e23cc24e8f4f22b617d441d8a0d1426285400289e9123a274460b8c1b21563c5c1b9841f01b603848ab915522b209cc245848907e240f436186bf11023cac5c789011b3643d40f790470dda173c5a4914b985a299c6ad87a710f140f68a581ef207909ce1a4883b141a00141b980e101b642ac60d8c17142a2744509891d12a6221444386c50d8609cc7958b8f1202366c87a81ef0ba61bb2139c2fd06060c1c139840104ea058c3bd88fb117a013a8abc349000a305c3b8915f22ae00ec01f8278a2bf0284052827c8beb121c2fa504d854a0ffa2fad15b110e221465d86b30d861b148af904d0bea24fc5ea894118d22d348b1c5070ee617e440f8c0e8beb2b5c551834906e6036c07085f5128e415a3dfc2fd060e09d22fad04d15ae2a8c56c8a6b14d228d42fa87bea2bf2b5c5518a69069219dc347868b0cde05648af893918720fec200842922c30c0c5dc515f95ae2a8c53490ab22bb43d487d515b893a0d24327802d04560884113904d1076283450a8c5f000a274460d915522b2447488588810916122481e914b03de03848888ce10ffa1b9434590d5119223664cf85ff09c22362888c83b141a317c8885159946229c46ad8a9aa21720ec44386c30d8a221450680051836254c62f8221005a0d24885895318be089c110822b005a0d2434590f521aa23245c7899f0ffe0c0c46c84e107f20db42ff51559472027c6ad8acea21744f488585df0bf213844cf510b914a228447e8eab02c64552826ca6b15b2356c5b84f4f86922abc5588a41148629ec5848d5b160a20ec5068a35000a3d3c1b9904d0beb207c2fa87250f66355a7a7c83b141a254c5588a431ab62c1453d8a41155e442c1128f4f223945561818400a2a73cac5c78d9b21ea1424301511d907628340028c1b18be)) (q (ReplayFast.packedGroup 6 0x148bf90ab06e6088488b51c381c20f0c1a48d8b217e283450a8c5f000a336c60e83730442459c01e803b026d47067308b42a37f0a8c3d551bd910e11ec24583c5217e435c83a8a0d142a00144e88c1d0dce1b940f789030ba62eda8c2c0a701462b5c81ec6ed198241d2139c3c5207a09ca86bc3c510762f8460d50bf878a461206cd027217d002600480d921ad46ee217886505a20fe28d8c1bb1ea543263fd907a9523122c2448b8e87fb1724293854281b3002406c90c916260ff454891b11d4d46e667085af0a8546c633b86b30d7e1b7c36e8b15106218f466b88d31e6218c442c860d02121d9c0688523074e04fc27b8ae1162204d4478853c952343245898a911446396475386b30d7e2c54418863d19ae216408483a71e330d3c78c51af88f646ba548ca911d4d0ff60048b1d01b246c41fe8ea6a36f03cc0d751b5910e1224245886710c61b942fa842f0afa2ee21fecaf7079e20ec509891d141a254c611864f156629fc52286c50d8646d43488693236e22148d98b8f11f22edc217886505a20fe41fe835702c546ce1e79093236546de5598a7f148a12245c78bb7085e219416b82db2126406458851b58d861b1457b83cf1076284c69b891d141a308c5598a7f148a219c431842f0862424c243888523662e3c5db857d0b0243fc58851b385fa0c1c13d804b162146c65708b1d21922c4c75391618d661afc58a863f20720d3c243883b14162e8c780c39f02123c025d3cba71071432657b90c9076e432457b916107622c3c2438ae1163a32ec7b18b14a2c340e4864c68d156629fc5228af721922c7424391611446308c4d28e59197622144438c31162a1b148d48ae1069e0e7c81a8bbd0216094c5c78eab22ea228458884f90bf146be21391ad83da12b28d4c8310c820d3c8ab5161890e4584443518d956a006400e801b13b145863468a9190ce10c42178863090e221436186c5156629fc5228a90a1931a345598a7f148a20ec5068a151846274443388630bea10bc21890c9110a221c3628a918ff62a42873c5f51e56465c480857d217d43265598a7f148a122c2448a91971e1f345db4009801243241d58a909f5f1a347d74a918012432400480d9090e442463b8a5d152e2b2c8c3883b16d62a444a18a292352221a548cc7715962a5c52e910915222d9c87391ad15d9439e63b8cbb21ce2d72822d06b0bea1b9c795818d208915ce46880d30d7217d43728b8f176e22742b985e90cb538865b58d7d15962a5c52e8c6d1af646326a8c68d1cc6346e5118cd3107635444434ced9afa398a273c5ab09ce2e4a0ddc1bb0176058a5e8c1c1036e04e2466c22721560b5c676827c8013346c32780d9090e002457f88cd17a2221a61dc01b138d2f461d386bf160240e44588b08919b221c8848a7b155e0d2421686c50d8623345118a1d127a30e41b883fb07f2221405a8cc6919b1afc58086c30d8a1acc8848a7b14822abc1a4842d1cc6219433b86910dba232c41d8b09106218f479888d30c1a18c4068876709ee148c1b88afd127e34dc29e48cb8692283400289531e2e0fe444282db22c100261d580088f1f006c4ff4009919a193c1a4842d221246445e88a23143a24f461c8c171e2e42ac1b88a9107f60fe465d8885110e088405a83030d8a058c47d88fd11be24a407382af0f1e265c465800923562b1c8538ace97a3221c003ce630cee20d41a4842d0d7e30ec0038ac7106218f4798915701a22f4261dc6391c42305a003c6c5085a219461d8e630d2244241a491a91152001c01e88fd073e058c4a3895307f544261a4842d221146463278349085a46445118a1d127a334c61c8c171e2e42ac1b883fb07f232ec4428887044202d418186c502c623ec47e88df1252039c157878f132e232c00491ab1b162b5a8c8c64f1cc619dc8c88887235e348c53451afa30e46a441d8aa2919b469c8ac83bd07862cd45748f63119945661a4842d22b244267ae8a23143a24f461c9108a2b3221c5478ac314aa193c1a486bf235246ac5a88c2322b22ba28d6d1ab110d23467ae8cf511a146ae36186c5069210b48d48a23143a24f461c837107f60fe444280d3198d46a636186c5085a398c432869118762edc6578b8e98770d2461d5071a0e2039a8d3cac314aa193c5ac83c51076461e1a4842d141a308c00289531cc63d741fd88870d221b148c351a5944e274437350b38d2242ca8d1cb8b10c9468605985e70c3d465e5db9197171d467e068860ea33b240c5c781ef2337172437551998c7a190c57551978d8617d4670869120a61baa3c5c78b055d46560158029000204da8c9c7fd055d46461a4842d15ae2b0c05080a71076283450980051a6e0dc4068861309ee2afc3bd8544a31f250466d8136a31b255473186911eba12242458349085a3c5c855918704422edc46483ff171e24ac36182af0f8a220a8c1c47b0912122c8c1518b84422eb28c1c83b141a00148558bb7171e1b0c8c151898a2a18328c3c34921560dc445480b511fa058a2f6c00b001e17b28c1c9cd1206460c5c7518598da43ca8c1cce103de1baa7a1c1ef1e85346e06c84871a3546061a48a23143a24f44cb8c3907f60fe4105878f055e017c113816301b60dd261dd0ab05a230ec49c4d1b869210b43468e63143a30e41fd83f9110a221c1818d1b22f944be3c782ae9a37) (q (ReplayFast.packedGroup 6 0xf1c4a986b306921a74337815908020fec46a80a3014204ec1b68abf0ef6457a46ac3030d7e1b0c36286b90bde1ddc3f98c7b171e2494157800b001e082c46a4c7b808200ec8378a8a98ab1a74792860d0c1e19bc33680d1033a03140bd84eb0b120dc404c808b083e15b45cf887c854b01fc0048891054a19dc35f86c30d8a1ae41a48c55206e2a5c5658b0315da18fc1e290750c1e28345058487173603440028ba320ae0e7c1b98bbd0016003405e822b0df72e3c4cf87f30df5315633b86bf0d660d241f7866f0cda056463d83c520ea31545068aab158e00144a9863f0c1a183c7a9858901a22dec20f837310fa08ac3f18ace98f71acc33781590cda3c9435f83ef156240e45808adf107618fc506860d0c1e254c7a984eb0b1203e4077841f02f621f404c8b9f0ad931561a483c520ea282c5d18c55078a41d4506800518f6254c85f86b30cee19bc0ac86c30d8a17bc1a48487110a10041818b8f11ba24943f982af00160884073837298f70d246ef42a58d7e1b0c36286b9069231ec1528a9716060f1483a8a0d1416121c8c28b9a854b1afc3598349054a2c2c57a8b65078a41d431f8a0b1746121c78042a598f61acc34e866f02b20a9263dc0a7014640f455742a58d861b141a482a5148229ec81c883b141a282c50a8953174627445cd8bbd1ea6231c210842b085231ea152c349078a41d45058ba3054a315601e803f07410a961e29075141a001460e8a1513a2254c85f86c30d8a17bc1a49067090e22141fd840108560c0c4638c7a81030d241b883fb07f2036c0df8cc680ff0d2462a807f110e220c245848908f602045578a7b16062c2457f85dd0cf237fc3fc8a911322410c1e38e528103221c244848b110641fc1e1808114aa2b0c5478b5916a6362c85f8a0d142a00144e887f91b462a445db90270cf61b92040c88707e60a945b5868f0d16020283fc887110641fc52a8ac3151e2d645a983c50eee1fe441c8a91141a0014879915d0cfe43a28aed1c116b141fe443907f0cf21a3c3458a5d152e2b2c5b583c520ea334c8c1507f910e11ec244848b11060d2483f8b6b15462b5c6ff87f91522435e4c890438bba410c4e689cb134a265c4ce85f90cb613842ba8552a0ff41d48de8273942a2744835407f8d721b143618a5d152e2b2c5818b5316d601fc85f907521ae09cc50a848908f62a444e888c721ea31ee48280d898ab315463d8ea691b31f5c43e408181c20f0c44384890916220c1a48d8b217e283450a8c5f000a274460e837320d608ac11091c3119202043fe90d511b1377e2158dde98f719dc1a486b318f62c2457f866f02b229ec5208aaf0d861b142438885209a2554669907ea09b10041fd82cf060643d45c74c7b8dba1b0c36286b30cee0d2482683c318f62d6c52a8ac3151e2d6485f9075141a284c3378a35000a254c76781591b461ddc8ae888508021fc43f987fb05462d5c5c78705124a2edc3d582af0afe1f5c110820b0e462d528aec8811522204c8a8c583176d31ee1e186df01c231ec0508ad70276337483a4c7b87861b0c36286b30cee193c1a4807f14d22a8c3378159090e22143fd8b8f21ea10a463d90aaa09b1b0c36286b30cee0d248268ac3151e2d641e290bf20ea2834505866f12a62e8c0ac8487173640d45de84010fe6094c5c78925055d413636e86bf0d66193c1a4904d01422b5c56383c520ea121c5098a0b1a6e2e8c1cf8109106618ec55f877721c7148c2a1504d8d7e1b0c36290e314d22a8c24383ab17364544214915c98ab3a9c1a486c50d861afc62a8aaf148229ec5848aff207220ec2438b9b227a28345058c5f000a2e8c82b9035177a03846c88b8f06e607fc8ba4c558d861b14327834918aa0f0c8268ac3151e2d646c590bf090e2e6c5068a0b000a254c5d18da3073e40d45de810b04a62e3c47c89250fe6058c1578400a09b0f0c36186c50c9e0d2407091c700fe2de45348aa3090e41345cd407f8d861b148e1848900fd315635f86c30d8a0d248bb8ac3151e2d641e28487173631545068a0b230b00145d19057073e2ef4005800d016602f45c78373133e1fcc11586faa2ef461435f86c30d8a193c1a490e314d22a8c24383ab17364544210842b08521fec7959027120207bc88ec6ed139a269472c917f20ad438e1a4907514162e8c2438273205300f401f83a484e70f1483a8a0d000a307488e8272854b0f0c44384890916220c1a480e1238e46fc5348aa30ff22a4447c90290852089c85590e3127217848ba8c39054a0ffc02f8162a0532a8c53483c301c2471c0949029139a269449e9177239308841b951bf878603848e38d8b238628544e885f4a2a71f5c3a04da3869210ac6d1504d8ff641344d2893d22fe42ac60d8373044213926acc3491ab14136359864f078603848e3807f14d229ac56c8aa312aa1b143618b8f209a1fc41a487f316ea1c148a9818308562e7c8b5d1bf07f1454e5ba870515460f0c07091c7171e23e44e6895514d2193c1a490270dda442c1b9916b1282100463482a322a61eac3eb8b70a217249447c834904560884157917522ee10044d08163125e003437d407f81c20f0c36186c50692362c8e18a0d00fe00148858372a38f029c05180a10dda04ec47789cca09b0d241648429044e2f1c871866f22ea056482651c58c9a18d288bc34918be) (ReplayFast.packedGroup 6 0x1fc04080071d4d24a60029156800f1afc36286b9085a0d2449484870756001c8848a23143a24f472c8c3906e20e7c1fd80b5022e324c0dd510b865a1f3c40a50ab805600b41ba49298d8a1ae421683490786234424380071446287449e8c3906e2304c85583fb07f2034c110816311fa24a444287fb0fe60aba883c0a7204d432e31189659a56260a1f9d06b120a1baa06cc77d1eed020603f8349001203645858aaf14f6223c57d847b0842259457f83f30d721b0c35f8b011062356456f86410752455c0028953183602044424d59877e35624b2c07f01b22c2c1f789650d661ae435f8b0316021a7431e8cd70cde183c0e780c904e603e40bd496581b2002403f8b0b07e7223c86540d980fe0d24004896501b22a9c56d8b5b07e62d0423d8421077a356457a8e4d0d721b0c35f8b6522b620c43208c1b1736455c4a98080919b19047bb43f3919a2db433c86b9093a2b6c55383f2a1af176c30e48cd8c9e12745368adb154e0d2475386c50d861afc4668af5090e0eac5cd915b0ff642ac60d8b8f204e43d4482911c919b1afc36186c514da2b6c55388cd110a1fec3f98b8f11ae26045a785d50ef243144c2800512a6442a862c04b22f9233636186c514da2b6c553848911022a445a785d50ef2431206cc349111e0364466847b08420ef419884ab12d2259c49e895306e23c5c85583fb110e22146188187044206fc35c87fb0fe62a5c5659107171d233659a88cd1671354672d8b32919b19e435c8a8715760fce1a48887110637fc245848907e61fe486b8b8e81b3233406c4c15a2ea267a06cc64f06923a9c35986c50d861afc06c847b08420ef4198888509561fec3f9896912ce24f44a990ab06e23c5c1fd83f9016a061c1108c1481b30d2459a8a4d15762a1c5728b37106219042438b9b0c6a1fec1d581091e562e3c8ab839f120200144a690ab1836274487a80d8919b0f0c3278349119a221c65d888518621b143f887fb0fe645dc49e8f212156368c60b8d51084235645408f1716a22d548c3c21f22db1df48b64d51966a2aec5438b331e56366c81387791aa145de4aa896922ee2cd45268abb150e2ccc46b8b8f009617543bc8981221624fc69b917da1fe150c88bc4f90a55442e07083c30692306c855910b06e544563d4886d0cd92336245848908f62cd45268abb150e2ccc2ea8779119a1b0c4408a91218b43143bc85d501c20f0c4e689f510360cb487a86ed03d2445c5db89851aa123363bc85d500960f0c44187f915222334862c93d1e4244546a8c50321fd23363bc85d5139a27d472d90f5065a233440e496592ca354486251158786368c8558bb6a1a711ec845c42121153c063f887f30eba3a6e3828b3c9aa301fc1a48d5108f610841de8331110e12ac359903712d2335c72c8e9a9aa3002403f888f07de2ce460ec6b920052dee37590b51317078c5dc496580fe121c5bd8a6d15b62a9c2f78349110e32ec4428c310d661b145b288310c7a335c084898b15ea0eac1cf915722b62e8c4a990ab12ca434c5a083e11aa2216c3fd87f30efa2e3c5b98925045639b41b986f521b60abc05a8400931732ec5b2863d1062221c359863119ae0d241e1852302122d3c02585d50ef2262c2a14b7b890e221403f83ef0fe2307434e8f25110e32ec35991990cda19bc307860d0b1213ac13980f901de2dec0bd80670132024488a8f26983b1a74004807f111e04a460e888719761acc4658b36983b1a7460e888702b23672710c5d5169d35463bc8b4e91973cc4139866e912716e42b645739e0219b203fc00900fe217c44988cb16120eac21683490ae6121c5ac8d510d1a398c50e8c3907f60fe44428e21110d15ce56b8aa314d22c2424e842d069246445b590310d7231dc731848b0912288c50e8a27127a25c44e88c1306e242ac110857320893886181917c919740e403f8e2114f629045578487110e30c4362883b221210b45068c231cc6219434888ca9c4301fc6768e21090e31dc8d38b5299db1a346764e2180fe3a9c35c91911c4220ec52e8acb230d464624391090bde121c8c851c18e8246fe51787aea37b396c5a651b98d1e038c708518592460aba89bc7b3226d460e5ba86f116e145de23d915d88423f02879c5d51cb6064437550e9974a20e2867c5d10f72204a85fc70d105941fe20f8df6a0cf150c86790fea0871de487f407f80fe3a9a81ec2730ce53c060e98672920b07bc46389049ca71bac2bd86e698ab1dec02591b8854b13dc87f4273833a031407f412d84e620ea03fc07f06920fbc35986b9025a2c245bc8b6b14d62b6434e866d0cde05642438885054a307459f87f316ea15842b48c5b10fa23645cf851b033a184a60ec34908423f041fd88d592a6259a152c6b916d61afc5b186b315e60eac31f8c55000a20cc8ab412d80fe17bc152812d16150a9615283c7107628340028da3183a284c76789530d861b1435c86b300fe0d2446a8aaf14f62c0c34e866f02b22bf4729888508020fec1678303083e10845c7808910fa2edc49b87b30b9e0ccc3ba881c9ca729ec55786c30d8a122423d8881011224dc2ea87751026206c16b833291ab0a941e3883b141a00146d18c1d142a336c5098d37123a1afc36186c50d7201fc85f8487110a235454b8acb0eee1fec8138eab18422d1c6efc04b198f150c867854491ab)))) (q (q (ReplayFast.packedGroup 6 0x1dc2cb8874a4a343c434e887910ea116422d859700ed423e2ee908ea49f05c4339524d94462192925c41705c61072924c813248f312441c524585fe081c15652439d22106c18b8f9ca483090c39e523f886e0ef41159238a47b20b4063835f00913d567aa91eb946a27ca75ac6f123d63ad291dc43b03ce12ca91cc9a9127a1c8491bc82106dd48d62ba850aa46747ac38f523184861f6c3ec8389071a06a403b4bab844a2eaa917c43d245b1f4c432522b8dea0d2c4cf52278082489a914c8310c7a18c2913cbb7243d48961e98d18a447073c09052218e0e1c244fc521f8b5a07145c7521d873e0c141d045258bca1494310521b81a60d341b84cad8c1e18440d68caca01f20ac80752198ee220e290bc01b003a011290ac4f70c19484e05380a10a8a2afa364c6c9110548462ee865ca33f08ac8cf8372a41f482c1fc520d81c2362c5f0cbe106e1482e10082cd055d48263b48b04a40f081411852058eea20da31cc02b005218e460b918f1479480e47a89b6a4031f1c40e4a91976e2a428ffc7c7102541de343868920ed47f650e89710cb5255e4ab8a28a3f731a441251f985e211aa8fbc4e90a3547d68f88b8ea3e71db475a489f8216227a8f8d0db125d30ce4178c32a3df13bc2dc85349d6b08ac75a51ed98ba17fa548cb8f152232ba8f5cbd511fd47a67678812a3cf00ec01f8a9b045609e28f2c0a7014a206a8f1c489195d328e3f08ca2a3c3457c1158acea3bf26a439051dda1b6267a8edc9f31025476652d8ac91ab62d728ebc041007a18828d4c5090f9243f262ac6f11b751f9e67085ad0a8509ae62a8343000e2acc53f8a4515ee3a9c35986c50d861afc58a883116221de42ea8487195e3cac46b91d51302288c5128c231cb23c8476788850fe21fcc58d87051bbe2b848d486410c6218d41a785310a66042408e811b074a46344ec826b057a1f9c40e51d5a38647446cd91d38d221f3443151d18d2610c4433498b8baa396c85986eb0d26262a287c50f12ee23128e3c32d1039470e21791b38f9e219288ac4f71c45433637290679cf2218a62ac34310be22440044343800e00241f78b1f18aa223c587847b219a1acc35c86c50d861afc58b8b11110a175457b8779162a20c44478b0f06622acc53f87f10ff61fcc46b8b1b13021c1488a882d0ace15a48338ae10c82125431a80cb023a27648c68219042e0c843d582eb0685419e8b0804b12d23c848335161879207b42584c55800e2c7c5598a7f148a2bdc58e8c551626470c3bd8837141a282c50a8a1712a62e8c4e888b522c22c3c81d847b1c9a30c44428cbb0d8a46cc826c34f073e415c2f080b30176413463551b388f607b46f884b1084a108c1928b8f21ea2edc2e786eca2c32c745898af70ef620dc5058ba3142634dc506895318be2acc53f8a45093a458435986c50d861afc58a91b3090e221481c8ab314fe29141a7839f20ae178405980bb209a17f28d9c5d5163a1dec094804b0c9a150c8d5c523230320cc31851618baa1dec41b8a1513a2284c48e8ecf21ba396c44388830d1e46043fc9077065a406416d881c98ab001c58e9039000e2c7457b8c5516321dc48e18837142a27445058ba3142634dc5068953156629fc8d985d52356458473085f5238d46ae2ea812921fe13dc75386b30d7246aa8d9cb190ee220dc50b88b5142a336c509891d08f63934618888519761acc35c86c5162a2c5c34e866d23662b8431f91cf8c1a473627591cb8b12146a8d9c5ef156629fc02581ed1be246cc09d8139084a2e3c05988dd01d1470e0038b1098ab001c58e903918a945860038af70eee20dc50a89d115c229fc8b0918098ab001c58e8ab314fe2bdc0048c55162220ec5068a0b142a254c5d189d10bea470c44b849d0baa39848e3c6ed0d661ae43628b170d3a19bc0ac834f17362ef47a9818f1209470e41d8a131a6e1dec09485d51cc243fc35986b909ee46ae58b869d234f19bc8c8c2730c2531560038b1d14fe2bdc62a8ae1162220ec50a89d122c239342ea9180a2c3001c8b05181910e220c375848b09121fe40c883f298ab19dc38785ef156629fc41d8a13142a34dc66d8b110ef6012c2ea854321fe136c27b857f0a1e25d430980d102761b7c443888318aa2a428bece790dd145de73c86eca2b722d44ea5159971214628a4c5dd0bf144262928c92a157034430950298166045a4c4c63f0c1d234634e860e8f1715fc87e420b84161e2a040d0db0e4101fe49e8370800f0d24040885f085a001c5578a7b00fe2bfc3468e63144628744d28c39090e31dc1fd83f9110e30c444281bf06061acc5c788f91606056457f866f0cea162c358818322fe058a03fc007010201fc2438a7b14822abc1a48887197630c444286b30d8a2c043fd87f3106218f43188cd71d562c1c298810918521c1441680cb138e07f412b83a51312308c4a34007810201fc003848718ee10b41a488d1110e1b1436186bf22121a347318a2318463964442902921562aac56388310c820eac8ab50ab8692287461c83f906060fec511893d215602244638b8f125623f48c085e122ea058c1109148a21331dc5a983ab22b133d628c874091a310b41a4888711a21a346ba8cf51cc523461e191090692234463b8a55151e46aa6bac3c31ae9447667a8370a2132b0c34680e1238d324e2f2861c800f) (ReplayFast.packedGroup 6 0xe7c258881b036a46a63fc905694fb08ac51c8a31004e46a453e8c0ea52f1bcc37a8bb2a4df20a41a28928a1ab08ac1a28c5321a9448e62e8dad24c2295c415926f224621345298f3b0a0e298a891c013002a005c4f7926f0026005400b88b3140231746d6926114ae223c52781ed01c20efc72b882b00de00d428385d514c6448c67a89fb0f6644cc409526f8026005400b88b3140231746d6926114ae223c52781ed01c20efc72b882b006e01bc01a8a530baa49bc5318cf50e7e1ecc899884d1026448c4fd526f868a36b49308a570026005400b88b3140231744478a4f077e03845298e5724de21444269295138e1b8e11586e306e54a560368031006a4a4e14e82a1061e0cfa937cdad24c2295c0098015002e22cc5008c5d01c2223c52781ed068a0efc52985d519ce1a2c3478e57105228e451880272246278c7948225045a366c86f85ff0902317c8ab51239052336c4e8813518961baa72bc017002a004c41587671e76298c3b589ee98bb36b44148c5d10aa005c00980150c82275c42b926114ae20ac79d8a63074e03844598a0114a6141c72b90d514860f7c52781ed068a1754673867710f2107c240911aa1ab294c1a2822b1ac23ca262ecc5d24dd325e51c8a31004e0dcc60d90d498bb36b430b8c5d223e448c1e18c96a247294c6d6926114ae185c62e911f01c2141c3b38013002a005c4598a01068a395c9498f298a0e303c1b9881f23d931765278c5d1b5a20a41d383bf2246216262ec78118b9395e1a289e313ca31a44a18371208e180a62eca4f14a636b49308a570ece004c00a8017116628041a289c704560cc462e89e5146a250c4f9836f083e430443b4c5d8456141c1a290fd181e1ecc40f887510ee19dc20f8c5d06dd22ce00b8015002627bc94b8e57116636b49308a57068a00cc018929914c63ca4427868d252a038451f815703ba1f1c2ea917710c53ca66d6926114ae4a645318507252e395c45987670c2e20a41a28017002a004c42c8f29086e280c88f83df01c2271c94a822b10c2314c3934f299b5a498452b929914c6141c72b88b30ece0d1400b801500261f1c3c089c704563ca487e529b8bae18da94cc77d11654a5e72b88b31b5a498452b8345002e0054009864114a6275c070868d24de4a5628386031356250c1b992938456325a72bc8b30756325e3c08a42916736b44148017002a004c45983a710b619041d689d6916720ac79d8a631b5a498452b8a530a0e22cc4a08c691cae325a93ec81f0bfd395e52988b3127a288c49f8bd510563cec5318dad24c2295c2838829068a28e45188017002a009c00980e101b6038c51f864110b60f841f18a4f138e10dc93e8d6121fa395c34a87d314fb1bcc37a8bac916720ac79d8a631b5a498452b8829068a005c00a80131166038451f864110b60f841f18a4f138e10dc53e48b390563cec5318dad24c2295c28383450062005c00a8013006a0dc41b984370456280c52183df05420c8c34686030f8e1dac45952919d9e2542901d203026d2aa65548370a31f463c1b9528b866229e2943c66f02b23d4a70fc5db01c2387c712527784561db4198923912d212aa6edc3db147d36b652d882900d600dc0198031002e005400992770cee4a1c50086bf1b5a376c42c8611111e21c452b8a4f154a27649498a3f24eb055c0a981c903f1376e52d86bf24ee19dc6ed8a570bb6294c72d89cd13621874291929120834a2c9468a629bb7296c0098015002e4a1c50092770cee1a7432189bf14a6275c93a85e30d7e28e45188017002a004c94887670efa1e0453189c70baa396c64a804b139a272c79089b1133a43fc6ed861f0cb632ec4418dff0a0a043c1849040a5231afc414882b1b8149d652d8013002e005493b928714021a744df85e313ae36b435f806b0a6a026404d85c103ee20a41a2882b00da005c00a806f00263acc501888f119e499442b887709ae1df47e887e89b5b296c0098015002e4a1c50086bf24ee20a41a2882b24ea1a7479a8643137e214c4eb85e31e764a4453189d91c4a26bc4db899f129e1bc44fc8dad0a4614d4400875d04a23e326d6c853074e20a41a2882b0ec209446d6529383da364c947cc3d0dcd49d652b85db0d7e19dc00b8015002649d44eb928f06c64a461a283d51d66293a947c017002a004c1ac8e3513b14a362ed85071a4e17e2945c70f24dd49d61f09274a50f296c93b867714a64a1c53187c70d7e4a268338e5aa50f20ac01b8035250b1df439f52838a0e27ba62ecc5d0bf149e62848501175949de93c9276a503246c52d527d802e00540098ca913860d646bb89d8a4f33c9452b8013002a005c93c8a010d1a296c4158a31006e00d424e927d10c649fe3d987c70e82298a93ec6bf0d1a176c5118a27134a26c44e88e111c4a3d3438d87fb208949ee4978a1ca4f349dc447926510f149de52d92759236293a939c1f9038e4974337527183ba1b9a937c77d14c549b6400900ea4d716ec3395269948e499e1ac89c2a4cb0054009926388c211441b152618c7a3cd292fca3b002e00540098111073e25344cc8e25221e178c50290f1137d49760e681f8a4b71afc8014eaf845a3aba92cc7db0fb201da92bc0fb07151fb603980710fd94956233846900ed304643b887508ce11a46084cf190ee21d439e81ad19e1494e22c845b1e8e)) (q (ReplayFast.packedGroup 6 0x28fc0a692dd1f4e0cc42538a4307ae27641b781ff09ca16c435e9249022e1ecc96b88e4a5bb4ae494f8a0b1746284c7678e57068a20ac51c8a31006e009c01a881b103a2ef42d887b3171e4b5e3a08bb70f92298a934cc9f25724a7c50b88b5065e49a425552c1a4fe00dc0198017002a004c79a86130d3a19dc4df86ed0dca07b435a92c0a54328544e88a131d9e206c25286ec993f005c00a801325724a7c50a89d124fe12342408487091e280c4e1835913b2327c33b92a1140a3cec95f52a1a5724a7c5068005146a282c93f882b147228c401b803525421fe45c78f2b25ae298c8998740a5af0de41a28a391462009c96b90db0f961f244978d9b22ea038c1128372a543327c33b92b9253e28544e88a0b14263b3c506800518be28d472b8345105628e45188037004e00d496e874114c617d487c8b8f1e564b5c3e592a101c6366a96ed2b9253e284c7678e570f66204c894c5d514a5327e93f926525724a7c5058a0d146a28e45188f2510fa295c3d9912925ae327a894d27f10fa1ecc00b801500264ae494f8a131d9e395c8999128a5b717544f752d786f2395c1a28a31004e4b6a26fc017002a004c93f882b0d6637fc4fc84df25ba21b496b8e66a5bb49fc00a80170026343450192650d664ae494f8a0b1bfe27e45068a3506f2395c1a28a391462009c7928a5710fa23643d98a6318f21234243848f13860d644ec88830ff22e3c96dd0db125e1c84112917489bf1acc4438017002a004c93f86b325724a7c5058dff13f24b6c3eb8a630f66283451a83791cae0d1451c8a31004e1234243848f13860d644ec8c910ff22e3c75590db125e1c8438f84df044a228296dc017002a004c3598dff13f249fc415887710ea499496b8a4f0f52120461552d9880e0b0a96bc01700de16ec332856aa57349fc00b8015002622cc4ff83a725720ebc5018a4724ca2a92934c017002a004c211843324d14b561948bbd10294b4e00b8015002619dc33c92aea4ff005c00a801324fe2802968c7f106414b3e3668c94a59b0974965c339064149fe93f8017002a004c45989ff1cae4ac46bc52c9885a3f3a963ca530baa1bb21bcce57002e005400988b313fe0de41d383b5075e280c5238aa5083e4994500927f0df734f44324379802e005400986fb0226042c0128a3f06f24b0e50292bb8c7e3cd21bcc6fb021628fc05980bd02124aec00b8015002622cc4ff929f141a00141a2806b006600c463586770cf21a344df8a0110f2107c932837124e6291c1bc814c8df7005c00a8013068a4aec94f8a0b17460e7c90e86fb13de005c00a8013116627fc94f8a0d18be17549618a570bc2141c76285ff0cee1a3406d8a01148e33ec962c481149d4b0e00b8015002622cc4ff929f142a274401b80330c2619dc3728f3b1cfe280237dc017002a004c94f8a1513a2284c7678a0d1cae20ac01b8033006a298c3a087b314a6175437d8813140a184c33b88810dc91bee4158037006a298c3a087b3002e005400988b313fe00340058e57068a28e451885e12492123c3fc86faa58328fc31f8024a4ff20ac01b803524fd4aee00b8015002622cc4ff8891112e499495d83a7075e2a9452352bb9166224400b8015002600dc019929f142a274495d8a050c263cec33b92bf9cb627ba95dc017002a004c45989ff253e283462f8891112e49944158037006a178495f85ff18d619dc43e92bb0f6644cc531873f11b21d9c53392490dba37fa95fc0db01aa4af65238a3f07a62a9295dc017002a004c94152b9802e005400988b3076a27fa95bcb8f256b12345de8884a53328e4518802711020c2478792990dcd4ace15f87aaa563005c00a80130cee1a34957cf2514094ab634e8612a55707b44eb52a98d66400a953c34504a2373a952d0a90aa14a8e2fb83728e27317c4cf87130bf14a861b9871d0c054a7e00b8015002622cc94ec83b13fd4a660db8bb89def3bdc4424e078ee208ac703526f83b2074c20c50c583aa053279dc0370066005c00a80131b5b184c34e86b9137d31763598ea6916722cc52383591496004c00a801718ba2a9479d8a0308c2280420f8dad24c2295c3468867143a30e4037806b0d623a9c7a986b30d72056433789be9e77317424e8f3b14861e0494a4f3b9166291c62e8aa506b2292c23c841f1b5a498452b8617068a28e451883b1066212ac4b489671cb23c844a9839f07f62e6c61889ad23c602ec82b8eab1842294c6b085d5218931764598a4706b2292c6d6926114ae20ac00b801500260f6c1ec83d513ae271c527847918ba214c5298d611e76298c28383310baa458487f9123985e25b262ec017002600544598a4707b6275c6d6926114ae0f5452781ed18ba213c3b38359149611e41ec89c7074e0cc4258896918663c845318a530baa141c87f4c5d9b5a498452b882b1e76298c4598a4706b2292c1ea8a4f08f2005c00a801307b2271c1ed89d706621db452991610baa012c283896914fb3c842a248b39b5a005c00a80131166280462e888f224628fc320926f109e29f4529526f80d600cc018815702a6435608e81f894fb36b49308a570026005400b88b3140231742ea9123147e190472b888f149e185c4148345105628e45188f3b10b6298c1d383e3138e08ac198848121aa036c071926f06de10cc53e89db13ca28d45d188b513e6) (q (ReplayFast.packedGroup 6 0x1054162809d185a05f42b38a630ed2005c00a80130e0a20043d487b325b62072273c01500260024228837900da01ac018806f006a0a5c1508251073a11dc20b841502fa0c54162809d0ace20043a98a530bb233fc2e24205942a27445058ba307ba002422883af068e0de4036806b0062005c00a8013006a04241cf83a108ee094420b8415052e073c186812702fa0b1404e86d10ace19b433b820503ba499a102c379006600c40ab862b179d002652588e90012081451f8017002a004c4ff8a01193e27641d784e7111b121c51c8a31004e20ec5068a0b12a62e8c65d84df110a30c482644e7802a004c00b8c9f13b20ebc243834f006600c4502800707ba30fc1cf810902a618fc65d8a5a840b005c00a80131402139c1028a0489cf004c00a80171402327c00b8015002627fc4ec8037006a139c1358a630efe3572273c0e10776121c1a78a391462009c6c58a0d141600145d183731d4e2214618839f073a07fc0e18bbd02162e3c86d8c14840b00dc0198017002a004c6d68ea68013004c00a801711d22804525888f193e276400488a5075a10ac012820524c22812102c3ad0d72121c1a78a391462009c33c85dd1b2231844d08ba312e224bc446839f0cb608145de810d0216139a452c013002a005c4748a010012223c51f911f07c20bfc3218a5314ae19e445240098026005400b88e91402327c4ec888f00120eac4f5c8cf148500260098015002e23a4500888f147626fc8788a57193e276452584870012038465d911e914f21e433b88a59a5a1afc820442b9496121c1a786bf24bd0bfe019803100260f847b1815702a607cc0934009911e00540098017193e27644df834f05fe28fc88f85db14a600244a38c5f000a17f4823837080130f844478c9f090e0d3c0188035073e0e7408482511cae10ac2618297001110ae35f888f10f221dc33b888d251a44c217fc88f002a004c00b8c9f13b2121c1a7837908560dc420f887910ee19dc3d982ff1b2226845d1892f073e1bbc08880250a9320c441642ff869e0dc421483731836005c00a80130bb600944188a5305fe251c62f86030a06141c64b8a631932290a17fc5e10bbe0d3c51c8a31004e0e7c1ce810d03fe45d486f88a5114e366c47e892b0a06173c0dd86031342269c61c858508020bfc9058549171d10ae44780150026005c64f89d9137e121c1a78379147228c4013893f127225044f58ba3187231a41cf839d021a044408580251062294c41686ef125e177c676841f085210ac43c88770cee1ecc30185030a0e231453191311142452c103879299db177c51c8a31004e0fec1fc820705fe45d445288a7171e23f449586c30376223402f919292271a5443148e99496121c1a78a391462005c00a801311d2276463b842d000e4ac47318b9b1446287449e8e59187226b465d8c3107f60fe40128303171e23e44898a6b07be20c467683ad147e190493fc78110b533b61b8839f030e06ea489c91319d923a65258487069e0de451c8a310066005c00a8027002600d4474838d071e27fc1d3841f107628345058c2312a62e8c43391d123760fe44d68c31073a1a446cd82ff1e5512d61c684b5071d49a626e85509fdf09447f74ced9afa33b2837c1150c3d33b600b8015002633b47318a050cee3c92220c8a912be11026afc767006e00d43b48d5e9e7719b44df4eb58eda3ad272bc03300620f840a648e986f200cc01a88e89c2f24bc5054e0f883e3f3a64fc379006600d4552c461071d244e1bc83a7075e3fdc52348e987aa0e32459c44b0829137e2458912894f0f1c9064379868a005c00a801325724a7c5058ba3193e0e7c41484df094e042470b80250c760de40da8523154a0e745098d371cae30c4934812f20de294a1bcc34525724a7c5058ba3193e0e7c50a89d11166294c61885d51c1e0de2459c12909be0d1400b8015002622cc95c929f14162e8c64f839f021220a470b80250c6a28544e8927f14a619342ea8f3b0dd50de61a292b9253e282c5d18c9f073e385c5098ecf06f2395c51c8a31022e415c4748a53118e17547d3881aa4d328fc00a80170026280c51c8a31006600c40ee8905029a09541ee8a42a4cb1fe4366888a9c2f327c65d4aa5a5724a7c50a8aa5031e065c4e892c6954b49fc00a80170026129c5019265068a4ae494f8a1519b628340028e1724d2295c95e8371148e2a941e883d3138e275c09d804b14a54af607180df257949a600b801500264ae494f8a1513a200dc01986130cee499e96d86ec9c2f4ae494f8c9f141a254c002818d030a005c00a8013068a0dc452383fb24cd1af6258818f0955129e00b801500264b6c64f92b9253e285c45a8a131d9e49fc72b84a70cee1af440e907f09551af603584a70cee12740098017002a4b4c4df927311664ae494f8a1513a24b0452b8a39004e49a487a88e514162e8c1a28c9f073e04241bc803300623e9c35e86eb03ca07b451f81171c2e053a35ec4a70cee005c00a8013116627fc95c929f142a27449608a571472009c93490f5068a282c5d18c9f073e285c45a927f1cae28c40e186df171e12b42d8841f1bee4922253c017002a004c45989ff25724a7c50a89d12582295c934834514162e8c64f839f02120e74506800518be0de472b882b147228c401b80330062009c01a86ed0dca07740dc81ed03d6) (ReplayFast.packedGroup 6 0xca4272409d947228c400b8015004e004c33c90f5137e18dc31a85bf0da6027417a8c31171d18ae00492c480df004c00b801505fe00949308a5701c2002452781ed068e0ea409a806f11d50bfe0048a4f068e005c00a801305fe281447489bf0bc61ad475942ff8222002452781ed068e0ea451c802701c2176c09a88ed11d6317c0028ba31a56364c1b8839f243a443c310868b0d1e10cc913406f9746371a036c371127a288c6bb40378bba364c36388b6801300240098015002e01bc500845100da29ac44788791f3600d47ba89d9006e00cc31582ff13ae18441d686770f660d1c1bc8017002a004c52b80e119fe0094418885910aa20b41ef87670e521bbc4e38a63045635c41b9462b88a2223c43c86771f3600540098017006a3dd44ec834706f218ac012911f106218f41d68a5714a60384416865710ae0f7c4e38d610dc61bf453146e381c21b8a32bc6ef0f661d9c3948a630a0e3724301462b88a2223c43c8677002a004c00b80351eea27643158a3f07c2190c52b88a714a518ae35f834706f2005c00a8013075a044467f8a0511d226fc2f1861f135e26dc4a7839f133a18aa037c0150026005c004806d14d601bc5028f25002a004c00b80351eea276479a864313ae0eb431e8a5b0d7e044452983470cee195c4f589c71ac233b44e68a23216617d44338cbb0e3610f494c4ced80961afc0888a391462009c4778e591e4226c409b8c15074248741fe861f0a4a02e41298b9293d700c401a83df053a09446768e5a8caf0de44268847105a1bbc4f5877d14c608ac5f840d9826e37641d0406f802a004c00b8035001201b45358f7513b203644eb83ad0cae298c2f7885f00d601bc34686b119fe00944188d5f1a5a27ba6afc06d14d620c41bc8017002a01bc00986b30d7226fc3368d210cde15b491185b90c7534b634680150026005c01a8f7513b20d1c1bc8a391462009c6968ba3135a220c5de8e5b1396308c3e28d2113f134b634689c91cb533fe35f8e3481b3195c53180150026005c01a800900da29ac7ba89d9068e127451881290d1a03643208a5b0bb61afc4d68cbb091a33fc4d089c9208a17f267fc037006a24bc377928481b301b453583e1002600cc018815302ae07cc06c812699db0e845d189c88caf195c5ea8a250f8e37ba32bca530a0e1f1c3b5871f103e1a3472244e784561dcc794406d80120de4019803500da291c225838e86171fcc5fd40c184c21d92036c009002e0054009806d138e0304531830b09ce2802285c7fd1e55139e1d78347147228c401b8017002a009c00980350a1620e45068a131416308c7678ba3193e1bf43a08a530f6630fc43188650cee10fc27387f9177a2e3c5db8695255d142e01b80350a150c2e00b80150026271c0608a63006e00d4185850b8ece3572185c347075e005c00a8013138e03041858a631072283428587b319d9142e4f48a6308a2142c67689e90cae267a676c037006a299e37e87408caf298c00b801500261f5c899886d14ce1e4444185470cae1acc79d450b94c60de4616887714ce44cc3c988850546360a185ca63006e00d437787410e7e1ecc899876722524922060c3ef01820c2c4e08959120208ac3b883af068e127441c8a0d1426282c50a8a35000a24745d189d106e60dbc0c9844700c20b5416e827d1c0e43f43798c9f0a164064283853b03de1bb437586b90d31142e4b988b9009e0384285430b8026005400b8a0104561dc41d78347147228c40138839141a282c002899d17460dcc1b78c9f0616381c40f86f50de62ecc05a80db0166281490e88e91e5626fc35c88830b56198a185c193093a28e401382dd088e25843e488c8818308ac3b883af068e0fbc51c8027107228345058a17146a308c0028ba3245e0dcc1b7843f0e26366c6688c9f0616034c0b080c1103e1f1c7034c9f891e0e7c0e188868e271f4487e857f10c50c2e115877106161c4a64bc0b502c11c4e1d78839141a308c9178027068e00141b7843f1472218c3e888c511be282c1b98a1513a22e8c24e8a310e26039c059921d21cd1c4e51a90eb0e250c2e1d7822b068e1dc441c8a0d000a0dbc21f8373184648bc50a89d114162e8c51a849d147228c401388611c0e43f437a86f30afe2ecc059921d232d01b603692b1061503061a38a31004e267c91586f31766042c06980c0987f10f48d94c15891e04341cf4a3b8a0a15ec29e44e78eea28e451880271106221440981c5091a172c2e88bb8861701b41d78037002e005400980351cfe298c5298775107228346118e9f10c627e43d986ff0e8101b61318009002e00540098a0100da275c0098015002e28041d783ef093a357c41c8a1513a20c2c2738a0491d300dc01992ac914b1ae4443862b8cba11dc0ac841689cf005c00a80131e4a19dc34e89bf0d724afa185c3af1abe20e450a89d119b628340028c5f14160d1c51c802701c248341b982d909ce0c2c347868b09950c2e4d682d90bea0c2c45c895900a207a422340518dda04ec2ea805086172e8c51c8a31004e437c79581ff040212347d38bbd0615139e0708a39004e39442ff81970afe132e22384bb9152257a036c3af00da08166af883880db005400983dd001211441d7834706f201b403580330062284c5058a151d9e2e8c4e88205029a07740f984e7064612ec19c84cb082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c6e4c359093536ce4e98769106e00244e98769008e01245068a351b66270c6978b9b004a1fc43828dc790661d926d9c46906b236cc1e88249071e06ac0ce8879097232d26d9c35913a6346480f821f140a4a0c3934d858012024c7ce8d849757280c5d589d30fae3b944fc4bab80121dd441b8a0b1746284c7678a0d13d2254c51a8a03106a011c024803913721c3c5d589c308f638048f18887186232c43f887f30d661b3c4df89f901121c143af89150f0a19bc1318159069e0ed481a8dad8802368610382569757002450187b3137600e44dc896307de2eac40988150ba2172c194832f1b4202245c7892b176e060c5cf89f90de22fec390820105953686367848511152eae0048a030122024c4dd87f313f22e7c24c8481196a32c40b889be90d710dc43541b98a1214045d5410f821e187c0dc8134975b08a41118bac9b0708941a583729ae3044409a4d0f9a1e17fa6b0c5db01c2139a696c70510064aca65fc7d308722192632cd2b147d139e3b9850718ca139a52dc6d30c69295e51a8c0e94a71b2c4434a4fa06e220a525c89109a1139e11584e71042303a523c4fb0de61c8a521c1ed026928fe2f186b50c3d28e63468e229463223c42b462b8bb618822fbc66d0857170c3d44379836e06e444342f9866210dc7b2420989562194102cc2312cd00d66118b9680630c140184033841207fc1b7403185f212aa013c6ff22a5005e1a985e1133d0056707838e8027141c93e8d8e8013005c00a8013040a27fc0048a4f0c5617dc0138a47006600c401a8b811416285c5d188b506f2107c25584ad06460cc40ee81ed148628fc1eb814d052e042412883a286f3009c5238379006600d41c74205802e004c00a8027148e0de40198035071a0f6c4eb820510a20e3c2fb8d2d1402115c518842b14b528c60138a4706f200cc01a838f0026005400b8d2d1402115c525834f0012293c240838d07b6275c1ec89c7083e17dc51c8a3124c2295c52981ed009637c44b4896711de39644a98139027640d464f83fb1862221c08580df04aa32fa696c009149e120400b8013002a009c5238379006600d41c683db13ae0e3c20f85f703da34b26afc111221d34b669684ac94d739644d88db2840b004c00a8017004e291c102834f1386357c50085f70012293c1bc8033006a12041c6838f2562107c4338a231452334c45a883b095a29ac0f68dda9abf0de4019803519ff115c1c74ced8a0217e2102c009149e120410285f7804e291c1bc83a71fed08160138a470012293c1bc8033002e00540098035040a39644a78969142e20ec67f4205802e00540098ced12d2334c2fb820513fd17de6768027148e002452783790066005c00a8013006a0e341ec83db138e275c79a8a531ac217dc52b4d558d06219a2fbc04b12da27444b48f2111de07b409d85d521fe17dc3764d2d92ce308c958886699ff29ac1c6838f07b6107c8d689d699db0e7c0848027148e00245278379006600c400b8015002600d41c7841f095a07740a792aa999f177434185fc804f00245278027250127ae19885d510352236219836f00df0b4c255406b8d1a398a013c009149e0ea40378a3f2576295c00b8015002601ac32089ff004e20ea035c00900de28fc4f5811d00d600c4019814f24ba18d40378a3f13d6047400480310066053c0e381cb03ba4aec52b8a4f07520de400b8015002620c44ff8481111a20ec4e18a17082e22d46674a638c7e18424f5c06f147e005c00a801314c64b0a013c009149e120430b806f075226b44428c3113d6002452783a914162e8c1a38bbd141a0014240806f147228c40139057171e036c87a843306e1298e0048a4f090201bc51f8347075228e45188017002a009c0098a630c8227ac4ff883b1416285c5d188b5135a221c4428c310dbe2ef42568b8f086643d2531c013002a005c0048a4f090201ac0fc806f147e0d1c1d480330062053c084839f129e285c442929d06f2005c00a8013106220b43f9870513f127ae30b8a3f068e28e45188017002a004c32089ff107644f45058ba3135a46a4442489b921608c21cdc3470752288c514893d1cb222d41b7889b073523b6614825691d30c7c24c48b7927a396445a836f073a0994453c437095511fe1a383a908fe04541cf48a3844e462a394c83b199a12b2366c6cd0a4e187232bc3a908f23682272c6f311410fa60ab826d8392049a04ec7b30f2901be00b8015002601bc4ff8365001204a41f48347149e0ea4018803503da362c5058a15142e2e8c66d88b5013a2804315839d096209441918297138e09b409d80e1140a23a479289bf0cee38f217fc6b51c49027600b8015002601bc4ff8009149e362c50b88b5086e12047e0406f8012293c240806e80db10dc070868d00d901be0048a4f0026005400b806f140210dc0f683470752446c2568a0512d2498472c8bd314b501be0098017002a0bfc012809d14a618ac9308a5701c2002452781ed068e0ea4037911b021a042c20f8433086a195c43c86770baa13943764657949e005c00a8013109a214494a89c7066235542588cdb12d902760048a4f0752004c00b801505fe00949308a570c560d1c88d84350866038441881ed00de0424086810b013a228c272c3470012293c1d48a391462009c4e689d5134a24f472c88b506e60e7461884b103fe) (ReplayFast.packedGroup 6 0x260048c10a1530024928509f8012494a834c00924a94176004921699470024651504d8012496250fc009143d411e0049068a08b00249184cf1801233c2656c009195940be004923c980b00246024de180123782779c0091de5355e0048d56a057002485b500d801241727fbc009213d3fce004902a812700240494f5f80123fca048c009012101160048044812b002404a40478012011a7a3c009201901260048048954300245504f3f801240ba79ac0091e8d397e0048f5e9b67002479f4d5b8012356a62dc00918b52f1e0048bc697db00245f64bc980122f2203bc00900ed2f060048bc0973f00245cf4bc580122f12456c673115a19d2684c1ad03421062444c009008e0124414882b0ec23fdc79a8db311123424321884d1e9221e430981a91cbd41068f48a129a1300244ff876711121ecc414882b008e012441b8a131d9e27bc2ea8d089fef3cd46d988890c1a3d262cb851a9e6b00246d98889105220ac02380491e6a184c39987609e6b00246d988890fc23cd404a87d70ada26ec6518091033a19cc36c4f35801236cc44489bb194620a4415804700921d8439986130012011441480490c7600946d9882b033a19bc4df878d1ca1397e1c080fe9b6736cc4f74ddb9c2e20da6d9c009111226ec7a387e313a61a744df86770f661dac6d980250d6a00242ea88291056011c02486e5139e3b3c684cd09102536ce0048829008a012431d8ddb0d66397c4ff4889801220a40228049111219dc6d989ff1e6a20dc50a89d11e92009431d86b3257d3d266d989ff1e6a222441b8a1513a21a744df86770d6a4afa6d9cddb1b6600926edc0091052376a6d9c9ef0012222434e89bf0d6a19dc414882b008e01244dd85d51cb6273c76787610eca1d9c3be87810fe2206c40989d3138e1ed419889f91406223c8344889905220ac43e9263140636cc4df878d09021ae44444f458b1215aa79dc2e325b13cd600488291056011c02487670ec136ce004887d24c6280c414882b012236cc359878d1e4b12044454ddb8c7a40326d9c66f17ce36160cf817a9a131fc43b24bab876a35ea1fbc7770ed2271c12189d28597002404880931b0a270c24d82cb07ee24ec5d587051c561eaa49dc2e105851e360048dda87ef00246c289c308c224ec0228049071220a46978ea71a120092165c93b08c21e341c4800912760fdc44789ff08c2024c4dd80810f1a0bbc1c582cb13a6090c651833d034613326c2c93b08c20d6468c838b00120d6404889bb1b0a21f40d58f2513f236cc23b8cbb004a3ca63828f809b6700241ac8cb5082a36cc0be4f25801226ec3f98dff110a1ae423b89bf082a36ce1708bc69b0b0d640408d850fe627e249dc00907ee118404983d3097224ec4e183591b66105443e80811f3936ce0048359196a02444dd8db3034205f420a8bc705c20e3a49dc009008e01246978b9b004a1fc43f98833127627e26d9c009012206ac080869d137e05f46d943f78012118404983f71e4a0f4419e82eb10ed3c9600483f708c2024c4dd8cfb10ee02041758599067a01dc3f481ab04860e4271fc5071d850fde2308879001211841fb84d70cee26ec7928a1f0122011c0218877194616643f482ef052e0e241c889c7105203440fb814901f633248068a0513fe00941dc8e3e87ef11841ea83f713fd3c962308e5709ae0f544ff8cfb07ef0fdc43b4e5788c2069c43c4db3996a36ca728c6c7110538f60d381f69c1f06840be4db3a186270a1abc3af068e3d2441c42cb93f21fcc3d980391372258c38786f10ed21f946ff8885038a36cc41c9249141a284c6708a3513d23b3c390871f0f222fec40a82010af2137418088d701122e3c7558995125622742a882cb06ae42a26d9c9f90fe622142438481075e270c50189d906b211446c2478d86b2270c24380810f190fde04083f706b2270c5d5c4870f1b3bd44fc43f7801221cc2cc808113f21ecc4dd80391372258c1fb8ca300ee274c17786f10ed21fcc1c483a7107249245068a3513d240043908bfb0f2237fc4428d8519c215e4100830109ba07144e188d71d560fd44ca92a487ef21cc33b808113f21a9c35181a1035628144df92430716177435c89c3074e20ec5068a0b133a484432d888711061e341fb892e810300243d989bb0fae1f7c5cf8469010227fc7078db31756280c3538bc7035628144df838b071e3d1412483d713ad2eae00487b30fae1f7c4dd8b9f1b66280c6758009010227fc24e87f1008e01243828765106600945d589ee9c1f0024415882906b2270c24388851bb71fc45504dd987160e3c1ec82488103002402389bb173e11a43ef87d70f66024c0218db314060cfc24080811bb60e246ec82489bb7274c1ed83d913ae271c198876d22c227bc6b4d29112d5020600487b30fae1f7c4dd8b9f1b66280c2348093012a0d1441483590102270c1be83db13ae376c43c8bc7137e35a435c900f0fe235ba6edc00910da2144806860f004a281435f85db1d6502060048345008e12043ef8093093a0cfc4dd8b9f08d21f5c4e987b3008600e44dc89631bb6034407b838313ae0a5c0f683b3138e0cc43b6916112d225ac4d488ef1cb23b3c09a813b25aa30541ce8c3102162e3c13380809bb7002402380431fca37663c0829e9b6700242348091012636cc4ff83d5111e21e40d381ab09a2)) (q (ReplayFast.packedGroup 6 0x220c44387fb0ff207047064d898eca1d6c14587849a9f2e3c0ff889c92df0b044dd44f19b1213c438286fd15a20e144b78ac51a9e2b643778e18a41b1ed47054c89878e48340708c88975f078c37344f18dfa2ebc56e8db109e125be37e8069239225ba96cc83717c61c8a4b7cbaf15ba1bf46d88ad10c1a1c144b74ed38d3a3b4a5d7cbaf0dfa2e326e2c17908352ebe6e2806925b21bf45d752db98be34ea5d7cd4f15b21a345688dc31a72288c5d78862a3e31ef43904baf8f7a2eba6e2c6fd0e0a37127dbc7d110c538160028c23087e3edc1bb4dc59b8a2b446a78ad90dde2b541c287bd1c1537165688d4f1c0935ce3e38d729b031edc6c04db78d06218a6a7cd4f0dfa2b426a7cdc51b6e47c4377863d15822b143828ad50f6a353a6dbcdb7159147c644c806923e24b66562860d09da1bf428d52d7840a12b2969c6d90c6947c637e8ad10dde47c4560876b1a9f353c8f552c78d1a3a7a6c6c76b1b1936266a7888289e3209c046808b011e01a435986bf159218c431a86b91b1213c4831856d0cde1c3406489baa3e31bf456891f111320234045808f0f8e1ed456e8ad5111e1c343858abd1376353c7008ab911061acc35c92c597b2418a960c1790ce547c637e889900ce01a48f88add10ea1fa438592c1150a2b12960cad1104e215444c91f115ba21d43d98d4f0ece1bbc56091eb8baa141c40991eb0e3d47c66a78ad1104e21543b388990dde01a43e387050e0e2b5428d8ac10c1a1754562881323d636328e4c4ed0a3545662768f489ccb3e3c1304e41819620b2699c0ab0152022c95f4c9586964722366cd330d9a1dfc55887671cca04245608a71015602a404f8a370222045408983b9155a20fc0aa814f141a282c0688005174634ac72086bf221232547418b929c830ee47204e83891a1fec4454e41811a022c047835104a6373c55e83d323924632366cd330ece399408480ab01520234045808f15a21afc41b8a0d000a221c3668823072604446858aad157a05540a783d307ba0344741918c8d9b34cc3b38ad1106e282c35f8ac11cca34ac443888306120704538809f0d9a38365c78a71146e044c1ca91f09a6734cc6dbc7051b9534ce5608e650212390441d8a0d18be185c0478db715a22e3435f8e0d158a220c3f891591a6614d28acc6bf021202ac054808d00d21d7c306851b0222342c0118aad157a09841ee81549c1b042405580a90bb6141c9634db7958239940848e411076282c6958a0d184629c404f808d146e383456e92c10d7e221c441847703821fc41848db70f663f3c431841f032e456456285db0d2a1b3430e8b8f0a462edc3af843d085e10e455a8ab9157a3e3c6b38260a2b3462435f8617011e14d43af860f02223a9c5568ab901de3e3c4dd4db78d7e185c0478dff15aa456439d873d0a2a14d43af820d1376183c0778db6a2b301a48ac873aa5834b0c5604ee989ee1cea706ce0d0fae372a706ce650212390441d8a0d000a317c046808b011e1cec39e84f7043e4b148c68ee9158a4b04068860b1c193ba605580a90bb617fc06880e11dd14b1639e873b09ee042405580a9047a4b1456285db258f17fc068814f1b6d4b1628a89bb01ea4b0630788d11da5390605580a91c8134d627b8d3510c5399673286170d7e4b1430f86230a464b1c50588831746221c96092d304a2186a969c7f11f2a1d8e4138762a58f185c960883aa58b2b044cc8a15240939965608e65258a2b14961860ca58b1d9c2ed92c49ccb39943b392c58d7e187c4cc8a15106d4b0e33b90e18d7e3982732c6bf0ece20dc50a89d119b639942ed8ac50a2a1ccc3bf86fd1582220c6ff87f115aa1eac96190e10c1d4b0e55880d125862ab41e7804b026d4b0e07d80ef04d626ec1608ab89ccb1d9c0348ad1171a1afc41b8883141a282c3f88a351a56187c887881f158a1fcc56a860d09ee146c7328b88a58302ac054808b074e0eec55692bf82aa055c0618126a57b19bc83152bb81f6183a95cc25b05354ace391882106e54ac63ec85130f52170427a52af8efe1fba955c465173d4a9622b835908294a7e3da87908c37208c30d51cb9712472a94ec1ab1aca29e6010810091ab11e41a78a7911aa0fe294cc2c10f5d4a161c6838903524a1294ac35907124a46229845500ed4a361ad8703071a0e2439e873f0352165c942c2f100ed4a0e35f88830c3a16bc29452818cfa1ae432f4bbf8e1a1e6c1778bbf1cbd49f617d8caea4d71e0462c526790c6219c3e684311b35498e4148417083a06b41718076a4c3113c0b881aea4bf0c7c24d8099100936363da8d8ca4b31c0c3a052558da605d433752538c7a1832566c599035a01da2f4c5e9159949461ac9256a47b066c0be4355933a196c90888870b5606f405a81870612231c7558b8f11fa228486d816106aa267a918c45910ed485e5cf846910f146ce3098739071d42ce12e875c9bcf1f446f345c9a1661b9437385c9031e2ee28d6cd7d10ce1ca636f8728a3272214618837905fa2e3a8c5c35d0e0a20a41ad8aa106b2403c2c684eb09de1d941308eb90fdd454e017802d0e4d452e5c38be31b7934c62438b9b073a1fc4698513381ea03f40be5131a4d619ba4c9c553132623f2894caad0036007400c89d6a23f0d1c1d4839ca1cf174c3458e12a16f06a407f4c93865e2ee2608c4db1925) (ReplayFast.packedGroup 6 0x1fe40f18d4f0e412a161378ad9155a138c55e870f1b621da441b8a0b1a56283451a806700d21fa4542846118a61c7c393881f1042087c803837d10662b2435f8e2486fb13c475f837d1fea26ea1bec0ad015602340458ff10c260d641be929b89361332803cba308c213c43048391071e0e9c41483591bc62ae42748d309d0f28d438f4d338e1e36c443e4c538e1e36c46fb4a858e1e36c41378ad90d9a2b2430680690a3613a4425c08b10664a6c992426f95824c9c562889909c62af4387806500d220bc4258a850c1e4cb4447826f15ba03fc3e3876b18a6185c1f08d3298a7023c046808b231a1c3c44c8ac91e62494c06884f726220d1c558822b21fa0eac629426f9582138c55e876b0baa223c56e87c700d21c3c44c9327158a212c41783d51cee216c55687811562012c7438ac91e62494c06884f70a3643fc2988985131a3c8431b8a3511ea27d4084872712a209bc09b4e8787aa02b405586bf1d0e32f42664e8788963a9c55c484ba64e2b142718abd0c7a2b2474383d5109602b4055932e90974c9c562863d1592372c2718abd1d0e306456e87c70d7e2b04046808b011e212c29a871b0fe24a24803867d20c538de05680ab011a022c26a8e3709ad3a1e9938ac50c7a2b2435f8643155a20bc56084e3157a13c405680ab011a022c047918d2662148c42588cf156208ac3b983c3009604441a3933304a21d844298e86a6670e84516827890974c9c562863d159220bc278884d10961d6a998d327158a18f456486bf105e2b042718abd09e20234045808f2662223c4268add0f8e4a2438d867d1b961fc4831875b200e14d2998d327158a18f456486bf0c862ab456084e3157a233c5588773009617542a1896592ca4072997ccbd09a94cb682f8cc901fd2a160108a84a657008407f53299ec60482993c4e3157a4c9c56e87c70d1a218c51189a9134a2b0405680a90a0e17e440f87250e3e087c3b3877315620f7c150532789c62af444788cf1562023c046808b1832463405680ab0eda4c9c26b845104d62ae2993c3a707c22ab41a386e315814c96278882ca6471dcc02583c903da0cc42ea86eb139a273c67c8f211d9e09f487f871d12a13b6e35f85db0d1a3b6c30e5321811a022c04786b30d72418c83f866ea63f0b5c16e84b2a63b160c2be86eca3371b0c8cd53198d8a4c4e2428886a11b4c4c126507f8ad236e278ac71b15913a063de86f11ba61c8420f821f0711344e3e58d9a89c733ac3878d131b62023404584f1011e3b5c83184e30de2246c6858ad515921acc6f9c8330cda19bc2b492e71059138e68987f10e1e36c483f87f315aa3c54689882f0e1e36c42718ab1011a022c278808f231a09ac1158ab91be61eac740887c9be72ac43b683310f661c8451a89f31be541fe56c84e315620ec43b88d130e1e36c4046808b011e3c548c6822b1c0e41fc1ab4f15811602340478ed720c6246c6858ac90d6620cc78a4d138902344c77a8ad49a27022c046808f1dae418c68984810e1e13c45c688850fe2393c3d585691b7236746854d1395ba138c55883b1090229c404f8a370f664c6456c8d13141a285c61188b510c621944d68d0b1862065c34886df08724234258531989c62ac43d9931b26322ad298dc3b104560d1c21b8df5172d4c6644c808b011a023c76b90631236342c56486b310623c52803c89909e2019401085690cda1ec43398e31200e104c2a45313815a02a4150820d053d36e604580651b72007c160817a9b73023403389bb02f20b0a689cdc31071138e27188332625138e131848114e2027c51b8db915b20ed45c38769141a282c50a8a17146a2e8c4e888b51862138c0f68d13095a12c416a83291e563aac5c78907185233ac4058a19073e373c085825721b607fc70544e395b20ed45c38a131a6e1da424084e3158a221455684811862098c538809f0ff6246c564863f158226b468585d51e561acc45c8631009a438a271cad90bde138c98acac90c8a1b32271c2630c2e138c5604d1389021b140f28d1289c72e1c6188a131a6e283462f8a350ed2175428385450a7a013445c88bb12f614ac283809f146e1bcc2718a471b1e17e416d90f49b731c3c98a93131b722ab41f1864124d64bd26dcd3130e1e4c54562848114e2027c046808b146e023c0f683b31a161acc36186c50d72418c98c8969139a12b425882d506522e3c87a8db90dd94c66094889901163c8456085d50ed6141c29e85230c760484064866ea62f1fec40d5315a6224c4e48d8ac8a623226403492530c7a3cc428d84e90c6e3a5493f530f8d7e2f4c723901ca61b1acc726530b832212b2984c0d106e203ec55a53078d121a1c5db4f938a2a3e4a982c415090e2ae20e0c1c10c3d4c0e150824326030ebc8c64edb9db626ba97fc5db1d854bf621d92fb8d2e219a97cc6950a0617e297bc8311a654bd605580a900ca055c0aa80c30209324e1948c92a5e71df442b52f188ee3092977c7fb1f994bb621c87cf1f9d4bae3e7886505aa20528b2c5b122c930de6958c36a5d308f41c74cc38ef2012c1e48cc299e733cc667496f89e2220c6ff87f115aa1eac2b4896e9e2b13c4337882d06b23c52973c0cd1e2a4b961af89baa5c7109c43252e182020e3a2d1c5a30b62204a96fc48117a54b762b4866c9c330b0c3d84e0d8bb634ac30f8a71013e))) (q (q (ReplayFast.packedGroup 6 0x212a5c6c4791a89212e7dd85f88c5b0d1c1d044e58a0e1a346b944e3821a04e21bec6f503fe1c82137c7690de24832028c26f15b2370c3168a0d000a023c046808b06fa46341378ad910962ab41e38051156208ac271881f1046381c1b7841f18a61f1c56e44e3811e0234045837d231a0144558822b0c5a28346118a3514e2027c51b84e315ba3d74917871324562314272834d1142291c56044e5946e027c1378ad9011e0234045837d231a212c55683c70c5a283461184e315ba48bc7ae8a3500a22ac438988c5245608ac0028a7106e6267c06984e489c71c3c5c6826f15b2023c046808b06fa4634028800715722ac4115884b155a0f1c3168a0d000a28d42718abd00ce01942288d3306e639740688ac510fa3f7c3094d3389c62af41378ad9011e0234045837d231a01440038ab908a22ac44258aad078e20846298e0699c71a3c6cd405184de2b643168a0b00a2338c4258aad141a0014047808d01160df48c683c71b46137c1a482631746254c538809f090e3a9c5cd839f206a1ae45de8b8f1d5623e461481bb1b59338e3618ea680a32ae464e826f15b2023c046808b06fa46344258aad0c5a2834611805115ba48bc7ae8a0b1746027c51b8d330fa22edc1e38a71013e338a699cf5d078e29c404f8a3710c61a445db8ce3868e305495b405184c6023c046808b06fa46341378ad910962ab41e3862d14162e8c5098ecf141a00142718abd0e1e36c42288347182a014406880e101a62b14629889f1a6620546718dc9845a0b541b74d338c5a282c5d1808f011a022c1be918d068e09bc56c884b155a0f1c60a8a0d146a29c404f8a37177a2e3c30990db1d2501463168a0b1746023c046808b06fa46341a3826f15b2212c55683c7182a28544e88cdb14263b3c506800509c629c404f8a3706e60dc41168c53113e338c40a881d177a409c755818f032e22f40284ce394e2027c7d38f58913f17343fc92489097138c55e808f011a022c1be918d109634cc1a38ac5025218b450a89d114162e8c5068005146a09bc56c8a71013e28dc1d789ad113e0f74558822b06e6038c06d90eb133e436c4728903022e07bc90e8ce3171d227e1378ad9011e0234045837d231a0ebc2718abd068e18b45058ba3141a001405680ab0152227c10f822b15620a5c128839d074211dc08484cd1f460532699cac50d7e18b47068a0a9097023c046808b06fa46341378ad9075e212c3168a0b17462834002808f011a022c1be918d04de2b642718abd015a02ac0548347113e087c1158ab1052e09441ce83a108ee0424266814d083e4c2244fc347015a02ac054835706e6107c06884cd1e3a0532425c84b0c7e2b2435f826f15b218b45058d2b158244242f78129142a27445d18a0d000a023c046808b06fa46342718abd14e2027c51b83dd156208ac1a3835706e6064c8d080e711b623745d98253073a1234247919c909718b45058ba3141a0014047808d01160df48c6826f15b2138c55e86cd15921e9c746834710960f748cf8ab0909702b405580a902aa055c08493091d1e0e7a316c08f011a022c1be918d04de2b646c58aad106e0df41378ad909c62af438780670ece1dc455883dd211a37321bec26f15b20df4506889e870b10bc916437d84de2b643168dc306fa2b7456a87bd0de237245628ddd0cee28d41378ad91c161c7c1c292148c5b37742718abd04de2b641be8add11221da43e38e370c5a0e9c3f892490dba220a316c4e3157a022c046808f06fa2b746ee867d20c619dc4ce8c2309e202b405580651a661ecc432841f1c5a1ec4339866d1b721acc7188021110e05ec23b8359099a20b41e986270c5a212a749c4f70e3d38b6611837d15ba1ecc432841f011602340478ddd0cfa418c27885690f42378c4168e2d08ee4c12716ccbb10662b22699c4f10f521eac6999321110e3a9c23b8e929bbb308c1be8f0315b937261378ad906fa2b746a7c68d1dd934ce0ac808d0116023c2a3928120fe418a542ca2319a6227e9028ac086fb138c55e870f1b62118443e826f15b20df456280ab09c62af423080ad150a13341d3883b141a317c1e88ab11b922ab4538809f00ca28dc44f8d330452088c6ee838f0202031420b8ab91736137c6a74ddd9076282c5d18a0d18be29c404f8a37068a0d6460a8ab91736353e8f187f922cd34ce3d9826f15b20df456280ab09c62af423080ad150a13341d3883b141a28d43b491451581227e2718abd0f6609bc56c837d158a02ac23080ad150a13341d3883b14162e8c5068a350ed20f446e48aad0e1e29c404f8067146e087c1bd82491c16083c40f8821082a26b455c8b9b090e478c3fc839f113e2e3a542cdc9155a09bc56c837d158a138c55e84610e1e36c42788a851a661ecc67d84b91bba38b43b4821f106e382c506881f105a317c6a785fe9a67138c55e84611a6537261be8ac509c62af4230870f1b6209bc56c80ad01560f4c2668769150a0e2c0688df704de2b6441b8a0d18be28d40098ac0950b02340458dc886fb138c55e8461015a02ac046808b06fa0f4c928929a86fb138c55e84611a662ab42718abd08c2314c3878db100ce01a43f48a8509ee0df427b90ab1a9f09bc56c8769106e285466d8a0b1a562e8c5068a3514e2027c51b883315921afc0888c1107763894741901d110604d440f85e70c36) (ReplayFast.packedGroup 6 0x1cd47498ad50d7e1b34322864b25863a5c8c68247000e007c55c929912de3af274bc0fb0c253a4e6238ac89d1b1d9c0288ad10efe2ac427887410f6631d456a8fb9150931d60288ad10f661f5c63a4e6b803e03fa054c05115a202a4724c77d15b102a60548cd3240931d601a8adc815320d42ea86170f4e02a43d98c75112e21d456e87b70f9a1f3c6f98ad498eb02a43d98c7515ba1edc56a87cf0f9a175463a8add1be7185c3d384f1011a022c0478dad0d661ae46f990629b5b32744e68a71013e28dc78786eb11062edc1bc90fa98eb185c3d3805115a2217c2a488d908c2114455c877f0685152630b87a7011a022c032808f00d22b546ff86b90d66418c337866d10fa15b4228802102f502a64fa85d50c2e1e9c3b380351026207456e87f1015244d40288ad109e2023403387d70f5623643a0820f08a20b0a054c05115a22af4198877f156100d60548ad9006a152498a4a858ef236d22a4c549150a00d46f78ac4815302a4554c4f117ed152656c80a909e215221cdc68d1e3d02a601a8ac50d1a0234045808f07362b64054918d075e3c7a054c035158a1a340288ad1015a02a44318a2319a620ec41b83a707721d9c7358ab090d310b4554439b868a00d4562868d011a022c047839b003e0084063836101960d7455c918d085a21a4511893d18ea2ab46d2c0e1075a0dc263ac05115a213c405580a900ce05340a783e310a6091c5ff439b80a22b443be839b06b22ae46d2808d06b6098441484f118ea2e6a6bac42725150e6e6d28035158a1a340288ad109e20234045808f231a39241cd8aad01c236b439f84f721ca13c46d28e4900a22b44558839b155a00d4562808f011a022c8c68dad0e7e0d144148d75085a2ae41af89bb04c2326a6d6c0511d2d0e6e047808d0116463401a8ac50d1a36b455e886b144626941cd4dad87c236b21cdc03500ca04146d28e49011e0234045918d15622b14346805115a213c405580a91b5a0f8455e843710d60e6c0a7864110a62b2488a873e87370424240839a9b5b019408280ab0152022c6d64da5806a2b14346805115a202b4054808d0116023c3c18da5231a3a4c55e83df0542087c4318a23127a3c547468aac9e2b0d1474ac3ad1cb93a4e047808d011636948c6805115a21e0c1a28035158a10dc5cb8a23127a3a4c1d383e300da2ab2749c345015a02a4150821f07520dba746c0651b4a041405580a901160f8c6d6d2f51b5a053271bcabd1c6e342a6d2c05115a21e0c05680a91b4938c63598cb69c1b03ec6cec3d70719366607d864a8a730144568877f015a02a411b92b8806b00d429c8e0d1b3a0084011836300a22b4429c808f011a022c01a8e0d231a367428a802110521dfc7188409081e3a4c5118e8d19a638dc6cc8ad89d27023c046808b231a00d405680ab00ca2e5c4318abd0cee133430983dd01fd38c60288ad10a72023c046808b006a38346ce8515004220a40328e8f1d1a218c33b867d0c1a184c83180ff0cde18fc7184e8d80422b040288ad10efe13c45118cd311061fc43ad85311d1a481456c4e8f811a022c04786b30d7e1ae43d392bc9b3b4b9c6ce8ab906c24b926cec08d0116023c2438c7720c632ec44387a71b3938360288ad11bc6145475c4539806a0144568877f0a722ae47068ad91c6e3a9a6d2c2431b4939de21688649c1b00d40288ad10efe02b4054808d0116023c70683a72605383601a805115a23f3c964841f084e2ad455e824318df0f441c44539806a0144568877f015a02ac054808d0116023c29c8e7715923a3456c86cd0c96049c70682a1029a087c12180d1231a0ebc6374e0d811a022c04783a707ba0f5c7068fce9d1b0144568808f11323a343098515137614d45084e8d80a22b440328e8d0c86182475c80fe9d1b20bc0288ad10efe01946e18c5907c603fa73bc4f11f0114e62788f810a71395679880c319ad14e60108ac100a22b44046808b011e2b2436d85350d7e395473b90630bc614e48428ad88a732b2435f8ac110c6288c51389b119a6274441b85390c3939de5ec889925862b6272ac08d0116023c33b867d258900d601a8ab10ef22b0271bc8990d661afc5648f310c7a3ddc74a8cd69c5b120488f4e0d957a10dc8c64db1842e098201ac03515b22ac41dc883914263b3c5068c2310be29c405680ab013e28dc43189ad10ca1a44349841f1122227c9778b8f176e0cb421c881d157a1b7472a49658c36389201ac05115a236c43be882f09e200d4291875b0fe218f478a4035956236c4417805115a21df431e8ac9158200d4556804b09e21afc4b2854109ee1cfc10f83b7203a26cc48e82790e3637761288c7492cb1afc4b24dcd804609826d8c05115a236c46e1c77d105e216a6d8c05115a21df41d38ac1156200d4556804b013e28dc2ea8db1157a07b41988e9913ea27ec4fe8cf91e42274445a827b04fa43fc2a186ed0dd612cc258923b060a0b642bf92269b6302341ea8ab109e209ac55c8db1108a130425c8dc30fe239943ae4dc39582175401a8aad1132204c38d89f515920a9679082a524a536c60288c3315a1322e97b885a806b023c046808b1cee4634321805115a22b042ea8035157a0f8497b8c8a806b3a6401a89f29b5b19040934da3841e09226a2c45710f912ee25d84489a670b043d54c5381f60e3a425cc5f146a)) (q (ReplayFast.packedGroup 6 0x3dc1e98fe4a2cf20dc5058d2b118228544e88a0d1846317c66986bf0bb61a3438d88631d8617f43738f0f110e219c2c0812b06120b748cb51598d1a3bf28aac007173e1eaa61dc007003a30ea89ac635222b030c090487b83b221ea87dc82910561d847f590e5863a0982855c69b0ce5429e3d787a906320b0a84ec0070036006400e89c2a10b1ea484287aca11b237447250858e1a420618b82c2a0ff001c35086a320d2287a82ec007242e21d2779c007111e3bca828c82f24fd40ae2dc84ef0ad5409e01185650589406641787810eb940561b0835f13b1393e0e78e4ea0231edc58d500583b24012803c6c5171d40160e8866e9fbf05c420d490f921e241a7edc439065e12aa7ddc5d10a0a14f27d1ca17116a282c5d18a0d12a6308c213834f19524b8c8e1903507f60fe42c1818b0f6e366c01882072309325e330865b037e325a7c9c1d5019d3ac6243834f1d613d66243834f07493cfe2ed8e44823304640484f3b83ca441a78ece0116193c5612d829c823f047c0ba80ce9e0f1bc48024edf90962612769c34f16193b262c5856c9d7b1ad43724eaf8bb63a5e93d88629d272cac1158af89d1f19d433681a102f53a3603886b09ceb1f1c5954e4f819205ea724cb0f15c22c3471bc3b3235d387e3b585071d91386e003801920b9381e23786750cda37ce0d085950d61378e0f6928f1b21290e07083bf1485372e0d484749b73001c00d801d003228026d6c7b30f523f826c6c31d0157001c0554d31869e34c229bc81f0a6d33a6131826a8dc70f0c3714c8f893a496a568c70b15a1322e1d992de958b0d1c5624c758f823aba3b1c8271e7d1d7e003819d00ed1ab63b1875e8d531aa403986ac979b178c8284bad8ed647aa56ec3bd24ed13963b584e48dc71dcc3714ad9805a2eb20dcc02d03712b561b2826a95a3155c9584ac9878a381a562c3ad1c3d24160518904958313b47c94abd90563f6a55cc6f1253d01b61df806c956b170c8084ab18ef64062556c6f11b192aa6020921e94e31c2480a4a378e1a4a62168c4dd2469082e168820a93771c04840496f862a4552396c72d22b124ee10c8f3a915b083c49d48998192488a3d3c70524411526003801b0032007450144f1800e006400e801b15410d0e0038ce88157006c815409f991e20fa047c45110f102363468c608117107c068838a800f001c5604067803e08f46d94065886e01461d48e74806b0344301400780a22b44003808b0a2a0d0c05584f100ce019401a8ed310fa21d444b882f0efa1cf44168f07042211ac1b089ba80d30d7c416403580a22b44003808b0a2a0d0c0478069006a15ac727808c806b2b743d38ad5006a1f3c3e680ab112a01445688007011614541a185d509e202343f887ab1b723a3c04f8ad9240a334c6d6409f80a22b44047877d2106234c29a408d81162b740558895011a2b64441805115a21afc8538ac8811b00d43e787cd01562af42ea800709ee027c51b8775240a22145098cd309064a8469b8dad0d26489c29e408b800e01a428c84eb00422b141a180ab0baa13dc278808d0116023c2a4906314e22b543d38add113222b44b7882c915b022c0328e1b1159226643e88771132225a538c08b011a023c00384f70baa2b141a180690a3213ac2a49063004613c403387af058625bc4168413115925be4178833262a2b622a4c6b90bba19e484e4343956231d4034800700a22b44046808f100a0d0c0288ad1000e1ccc0558e368687146427490828157001c0288ad100ce01a41a185490a3202ac63a87330fd62b5444788d31d251e9e3db8034815b274429c40ab8a920144568834309e21df4417873d105a2264055888f10e902ae05680ab011a022c03380651bc6084412389bb07be0d84239929a8a9301445688343000e13c405680ab011a019c01184eb12de15243d3888f15ba00d43db8ad50f5e0b0c79d877d06b2103439e824707be13324b7c00709d20d0c0288ad1011a023c63a896e8f4f2aa41a1454980460144568834309e2019c3be882f10ae1cf41ea88cf048d0d0e56c8aad068514e635c867d0dc90d0e56c8343156a17549028a1519a6274429c854915ba00d43db87cd0f9e2b546d686bf1be62b222a4c05115a2118446c85488a7319dc70987a686872b641b28a7115ba2ab400384f1011a019c0348549179a1fc43d58b890a323b4c43e845115720b0c29c8342979b2ab438d8add0f4e21f42288bcc8a932b542a48e9294e32b6401a8a71013e28dc9028a0d1426334c6118ecf1eba17543e687cf0eea32746d68d9b0d8a3cac60cd27d262d2f365cd8ab88d9b3c9c336400789e2014456880070e761b34558cad9155b1dd42ea8c7515aa1ecc9028a131d9e2f32366c6cd159220c4278805115a2001c39d8c750e7e02340478aad156214e46e58531137620143ae828110b62b543f9808d0116023c03486251bfe2e6c35c8ab91d3a418a558c83109e20144568873b18ea1cfc046808f2162083476f4aad80ce01a4278805115a2001c39d8c750fd61ecc39f821f0d9a2b2475c8c1915622af43bc833112a227d467c8e49155a19041ed8c8a9c93012c1e4827c9b970144568808d011e25be40290828d9b13c40288ad1000e1cec63a8dca800f014456880071c9102a6429814e800f02a4564805115a213c4046808b00ce023c41a877f1d1a) (q (ReplayFast.packedGroup 6 0x1b329d9cfe127b6288c4d48cd30e4e4eca9f6c4e90a694fae5968b2b22962cba9f4c3d7071503063c0882f01814f9e6ff89f8a7cb2df41d48b3ea7c739646d553e1908220b29efc5db1d694f1e06293c6a69f0d1c9a74d8196b22de45b185db1b0136ee5b98dbb16ed4f6e7f08864a7ab01cc03a8470880b1014802801b27aa4f6a9e9c7030e6e4f4a9eecb3b086e2c629edc4051e4e4eea9ecc6250a694f3e7f093cf16e54f5e59590bd16dd4f5638693cca7a70d7c18d93d1857608729e7c7b516ed4f3618f83170f554f2e9dc93c9961233a459753c7833a05ea202c099080a4f1604d849aa78709ac5984d038692340a687cd0f106d4f0662d887ca77f2c9c2ed8b24a77b1a345aa53bb9c6219b29dcd03910714ede1e99256a76b32ec5b153b3906e2dc2202c35f275210129d8c3d925c94ebe1ec8388a75b1afc5b253ab8d7e2d7a9d4c70917ed10161af84050e061cdc8988411105a1d4410e53a796ca311c5bb4d8196ea36045ac4405804610142ac851aa74b1afc5b14405a262101443e841106be11dc27b8a370cda1b443b387850e12096c10e821f274a4e7c5bc53a5a7463f849cb8727188e2dba9d1cbd5142620dc77a8b74a74321f443a8451112d4e7e5bb826f16e54e761c4838f07ae04029cdcdff16ed4e668f98afea72f2d8c5af8dbd16c136063468d80a72b218c3468b34a7272c7458d8b1916fa452a3c6c78d0fe61e9a9c8c35904e54e3e4198636a71b05c40d4841a9fbf48547ef538b863612629c4c1cf0192049a9c3cb9b16614e1634f8f30a7071da43da93818de248ca9bfc07300ea11ca9bec24307a20e429bdc1e30dce4de60e18138a6ef1f1c7054cff86b233fa4b2c9af128e25929bad1311e4e19ca636c61301a231b41b853738d3a378443a87d71946067c0d491310ce63c9c30953719c4617e42ee8b5c894701dc8c984a29e2b08d478a536f905a0d6c1ae8048a6db20ac1c6533f8dfa096c99f536b8dfa1d6c3b2877f04c14da637e877f046e2ffa9b3c4f71d714d963ba83cb0662491a9b1c35d06b64d129b0c63f25754d7e31f935b01f6183c2ca8f3520d24d7611f8390a6b703ec5314f3b9e7612c2923d24712a14d663b286ad0dfa1e129abc6fd0efe1d72856c3cb21594d5618d8260a6a7046c0675351941a284c6118ecf1eba30fc1934f55a3e61ed47aa508b840a422a7fdcffb15e94d3e2168e77269b255c1fd534b885a3eca9a4c6111fa603fa9a3c21b1f394d162988048a68710dc25653419b1a1d8299fc77f0ec14cf64e886eaa67714c43b2432b80de0cac13e53399006200470d53379216231299ac569214d4cc6298853300320122997c01d0032006c012532da4f613c43a2863aa64f06ac08042e7853e0a74173833ea64b1c243838044a64336cc0808071049133761e7804b107e337409b497f879e012c4bf53179e92184a98ac0550c8a054a562c21704220a6a521ce3502223974562868d0d1e1a2c521822d0995390e2ed8e42a6231664447931109a6133c0d383e100ee0b947b88418a623166417580771a120c3419e4e7187be133c268833b034e01da285c7ff0a15128e07b838a893f1afc34684a310ce127c41d8a1513a239c465d449f893e32ea251c68d0d7e288c5138cd313a220ec65d84a30dcd19863418660a327117c22e8076921f3cc492981a90b2e01da132c66f0cda05c42b08076806310dc01884ab06de22341328257121e08c28a8c43712d2288c45384ad172e35dc16b919303224542984c4ab19420dba507c459141d4c1e1dd83b515c94c1643b88750d4a41a284dc6790a0e426c75e530392a23d8497152f799f60bbc2cc87e8a5eb351c3d552e7911e411a8b0c33122c14b9611a8388a5bf1ecc5d45077941a308c8f192df20ee1b263fc86c8a0ef122c8e190771e56499a96fd1e3141a308c8e1888718621b2c7958b8f260e499a7d1c4791f450af615e801aa58b0ebc58a52c399d22c0295ec41b03a205f295cc44f089a01da95bc87d08b7116c958c45900ed4aae43c887508b6328a2a6c54d17714a8681b8d0aa53f0e24737838ea5372c043bd8b44a1131d74844876080df0b64037529987620d441298dcea52b0ad420a529188224202947c67916d5001e00392aa977f001c5df4acd800e2b32931c00724c54a160039284a51b001c94a5281800e4a32004c007001142a600390a8a13f001c84f5069800e41a2651c00719454136003904c943f001c50f5047800e411a822c007208933c60038cf0995b001c6564c05800e30126f0c0071bc1450e0039142a1e3001c8784d57800e355a806c00720193fde0038ff69fe7001c7f9401b800e006a00cc00700310076003801c9e6b001c79a4e5f800e397a6adc0071ab5316e0038c5a978f001c5e34c09800e30225f6c00717d9014e003805297e7001c5f94077800e01da5e0c00717812e7e0038b9e978b001c5e2527f85ba1102707c41b082a07447074e178bb6385c41d527b800e02ac00c801d003601243565277800e1a7c34d8076a4b703ec0d3860e82b723140ad8eaaa3e31bc48f8523585da0932916c00720d221dc911c2ef071d1e3e003801d0f1d48860038f350fd5487e2cb85990c25485e003824324821cfc2cb92849f470ed47d18838a42b001c948520d85da47ae0d68470a33f0bc41778390a33b46bc10292e2a30b) (ReplayFast.packedGroup 6 0xfec18082aea95310dc59054a78f1e006c84e8db90a92258c4dc8fa2982f305c5224b91833e2e42a52c2890999528e1f3814ca94301c40b780930585527e0708d0ea93b1a345a85085a80a4214a49801aa937133ca4cc4d307ba3dc2a4bd2d90e3e1f2ca43d337045d520668781951d853bde2788a711541147e77b94252902147a5f0cbe110713ace1a78eb2a83b21d49e08896a7df030c022474788f22cd228fc51f1dee5094a0e86b30a3a21f4a43937510ea067c44b8f1302f61e1423084630982131400f824d27de20cc31f882d00a61d1c14b549587a20e32a3bd4930ac251ec3d582b328ed524e3d483190f5d52465cd8b2a9def147c77b425984b20872a47c3af06e152260ba809098071f1c73b451f98fa1c1428f91cd0a36519c3d490ab00e6200c0e98e308a3f1c1463e8c030a3e11bc03a87af0ae60af4853546da79e522277bcef709ee51b4a0e548d847e0e22a36c6b327361d9c809946d106d4fbe75393eea7274f949c9546d941a51b4443548b8bb648caa44cd811a7620dc5068a351b761c7c9de5487a83a4dd4a37860ea90b16f47934f07944626a4783548389022c82a40d1cd0ae551fe21683fea8fb18dc0618f46a8f71c3415e87aaa22705ac0ba911300ed51e638d8b36a8ef01dc16180f3012551d6336946f0ce5444e8898090a8e74f1c1c74ed3868e3b4aa38cb6128c632eaa37c1d3278d51b651a8f06a8d7121c5984f07890e3c1a136c157151a09b40a94ba596622de45b28af5069e121c41b901b174a2f4a783cf07165551a65978d2f16c53c1e7838b2c892b12545955467a39a146c2ca866c991f2d046478b64a8cb2cc423d8b40a8c72cb423d8b3ca8c308ac58f54258d3a300a718c01902f531a68c993b71ee2134a24ac47916751016a1888671dfa3cf2201c495080631a4a1484ed09d213ac011840527a6007441780c1105a170c71853d3863e0c6e18d9178a7470f541c55397a45220c49e986369c63103c33a44bd86b238c2202c495080a11dc20184eb272e1cdca128bc708b2378444b84bd05e610449d154378f6e2cf2a12d397080a165424a840309d6145423b86b102e24e8e63c8674a72f12542018c6909da13a4202847709ee1d9ca12860528c24e8c4434c6989da13ac3d793cd1712104433a81d9286d31566348c5516aa2d646de8b5698ab31a49cb941f25fe31545ba5461a88a4602a13cb7116ea1bc4a13545f8e3e28d44f98814a8bb103c416543f875e2c62a15c2b90f5d100e201877f2855100e20284b5092a11dc2018491092650ac3959127287e31f465d932ea87f221c44287f3285b1afc5b053d38da2386a201c405287e49dc25a84950b2a50ac3958737224e4f4c15c8d2d0f560d043a484031a414f4e9e9849928530764a1453d38136025c9e986db1d3a024a893c833105a0d841af8f46a067449c5af4e3186be092a366c3592065100e206840305e51256202942d0e5638c49e686cd0efa1252366c0230d9a2ad40ec801c896b18146b244959c6250b439593cd0e6e101423b84f70ece35943058605092a126c0ea81cb096a1dfc02a826b2796053c57c8b2314262b8c69b804b0a8232ec291938f164d12d6a2a88290969516e38d8b26a8b32cbc7318b1ca8af0e241c8835d020151564168ff506ba0242366c0210ad21b32a29c88f1ab5514672d8b42a88b076441986d10686007418f87649c6338c4a22544ba8964ffc431544f96b6176c5b2544d90520d6c1ae8f46a88b1014a22802109d61b32a25ce631d3e2c6aa24cb5b25fe2d92a23c1ab035a0e3aa22d42d080a5114a1f53c581324f12a22c60b0e6e1cac2ca84770efe125492f9413281e12d4414835b1541510e593811115c551068c9937ca87f3594202543da79209aca1dcb25277e3b0aa1ccb2515aa2c4aa1bc5c3003950d62168427161d50ce0678090a8632cac6548b3aa85f464c1c5542d9c6210142ca91cd285a146a9d1d3a30d7e4e5aa16c0210d9950ae2028ef78b2a146a69dd4271a764f3c77b46cd8d9a19d2a14c09903a23c9c33a542796e235cc5bc5425880a508e2ca8520a843223c7b1541f96aa4bfc5b84c6993c62f546348a13106e2d647118b629def28d461188631b751b360d081d102f5101623b86cd080a3bdc3958c7904ca19bc15c840f0f56505e3a48d20a39750143365033a42a0e3a77bce31283910168198405200a1b343958e31279a11dc3378ce502f601c48408ef6999b33348564ce599ca0062842d405282e1462819d0330d9a4014a0e91cb004200642e19084a39710143669005239a19cc0bd807300e247248535085a396421428d541da39a19b2819c6cd063e472c819541b907250661dd8aeea10b01d4842541780ea429a819c31f20664212a0acbd927f219b2019c0190b764b02018c03300614d2e5978b7516f24d2c58e541384d6504677a8b2ca81f464c739c35d1ce55036433868d1f662d5aa05c63b0c62190444c54098bb21712a03c80509e150162c484eb0a31500e8c9838ea5874b0c593540181e2033a8cad19514794ffe3db8b2ca7fb4efc5938e2515c54fee1a4842107f54eee416866f0cda03349fc46cd8d9a10149ba817927764fe679384eb01294fde95d860f222a03d49fad345271d4fce7498b0ca7e32d245b78a851609336666c90fea7df2cb46238b268d9b401424d8e310136))))) (q (q (q (ReplayFast.packedGroup 6 0x4c6c41688330d661d9c6c08837141a317c9e5cdff17494c6e414835f18d14976416875125c24f9a811c9ff13b2274c4fc83af22953dfea308b0a9b674c6c92e4c69812602540489406946f10dc7d9484985821072423c46d08060d646d988470b2a182c93b92151efe1b32423cdb308da0d6451b884918d2182431e8853108e4734a33838d105a4b041098f5e98d311b46d98a37109235141ac84f70ece183c95d80f50f022fdc9d489c70e0a27bc4e98a0113ae1f1c2ea8cd9200121261ac872b0e6e145c4168849251928de2368d451b660d642018a370c1231a48e6851b28ce4b0403a93f72796024c50082c5082a107c2259022a7970d6438493cb0c961e1411a8d9ca8db0d6422593b6a7ef15cc63e870527961b6a634c7370a2e1b3251bcdb30c1e03f495d840308da351463480f528ce405c35991cd0ae6146c85584f7146e02549fb86da946f1e141ac8709046a096c51b821d1122102ca5d8887071212041d39425967e2cec8a58b3c98d303f41ac87370a2e1dfc946921500ee39bc44884151d220b7c634541f9a162cf29e8c9f9205b40b4a0a4db39aca36ca870c6b31ccd36ce2368359080643846d9851d0e564f2c322884710594f2e9e5866c9b6736cc28e537f8d1a2d5a98dcd8128da20dc3788a0d18be2e9292ecb7316be4ef4a0f4db388da100c87092c106b21cac39b931b0f0633d47ba805500e620b433685731062212492e92bf1b654c6e395846d080643846a28359263613dc870872b0a324b0439b807323561d9c33686b3224e360441b8a0d18be342ca58531ba82e1ea2970d3d1003546ae1ac844b244a4b82870c3590b1211bc90a8737082a3a4436681790ebe0ae415a93f888db11b4870931b284a21d443e888f23563d0428d51ab88da4c6c870942510ea213443e90690b1246aca3a88d0a6374384236840323561e048e6851b00e601d42ca94a926fe4ed4426864310a64c6c26784d1067a025c0fb531b84d62cac57c8b311cea2c3498d8b20a97b09aca648b2b15f22c3459087f31ea952a68e6851b00e6165428f8781276a182442993a91511529ea3594599dea2ddaa26cb21286b246c5934ff981363fe29dad4750c1d46ae28e90e18efa11b2845d47526ea3c9c71cc099278d323e1c7838907b6040228fc6730ae63c4a236c46d0a3e1a746b2451f88da12d42ca851f0e6e1cac3bf8d650c16323c5978e39297a09aa71ccb2f16122de433b8b3f08f64ed44198e3928b2422c58e4c8f8a3e11b46b2860b0efe12d42ca86770e6e1cac27b8767191e43841358b2315f22c3483a85d51cc2284c35986bf1a6e2c9c8d5853ca1c352a4a07940306b6009487089ee991f1dfc33b8767286a1dfc33b8767191e20cc71cd44d1059323e6478837141a308c9dd8e3918fa529aa5ed40f28060d6c4ff54a9a89a500a69ecd3d10cd50d681d8839141a308c9e18867286a2c346bb8b20a8ef50d4a548b0ca777219c43187b71e7911b628f846d10ea21f49dd877f112e4f042308589299240b433653cb8c4e20b29ddc51f08da21d443e872b112e4f042318589214e1ea43d782190e9220b28e5c1111e3142e6591847b16652e965bb8b6114722d5a236d47708da147c3b38ba5239642e43bf93caa17342e439b872b1066145ca0793610242532c35993bb181218d289ac837188643fa85cc7370e561dfc85c8833297a4d841f690030d664eec1c6860922694f2e9e593c304d653245098b2315f21edc7678a84a39753348e554cf8f6e2052a61cb9b29062212a5ed4bd27852e965d2877f210a1cdc39594c32992311c96154c3a99a4eec28b9403278e4dd29ddc82906b64eea5d2c77f0a3201cca0290850e6e13dc3b390b9298620dc5068c2329961acc33893c71e260e3c1c6841f1749533635994cb9d4e37fc59654c9965a2b5458d54c781920112a62cc2f13f5530ea1c93c30d1a50f2a60cb310d1a2c92a3bc46d28ed52fe0eb81cf0ce151de04c8f270ae5516e50593599a564d4675393fc974b0f4ca068ba4a1732cbc85e8b74a10b51c43f98e31a8f23804a2d446d8a3e1cdc395876708da1dfc63e90850a2e52fc85c9351105a20cc3a486db0f5651ec718866ea6a31d9c3bf8c7d297e20a49a893cb2792282c81c8ba329821eaca3d84f1062a38c4a3b93590cde4f6430754c190061d2c698909ca6a320a4a078ff526de3bdc71589c29c63528403b94b51c6142e63b3851f0e561cdc236877f18fa100c8428517297e127427b81b1112242e43f8874928aa4f2c9e1826b141a284c50a8a4915062adc5918af9161a308c7678d3713a217549a8910b1eba4bbc87f87cd232d42e604b91131fa242e433754bfa94e4f0c9e494bda07609ac5868b21200610dc24091aca94f529c94f54bb94960a5426954b998ba270aa5bc0f90c1d17de2b385f6a96b0acc19bc33705e510ae2b3842aa9671afc593446d8a3e1cac27b8767083e11b424e877f18fa421428b919304d64f2c9e193c914922a0c55b8b2315f22c345068a13142a40e42ea8357184634dc4e88fcf044e219c7ae90ff135a4bbc2c19196a10b50142b99084a7ab0ebc5f0446d8a3e1cac3b393d508da31f4a53882d0e921eac1718077033e4aa433754a790520d6c1ae94550126529aa58cb35168228e459b54af87f206f40b154ad96c2389457842d790360b5c40954ab87fe) (ReplayFast.packedGroup 6 0x49dc28a846d224e27fc3348db3057200924ffc29529de1454236872b24ee1cdc16386770cea50ac0bc931b29521d449fb8a011d5227faa1dd43b2a0b20e45058ba31a61540e4198c70aa032cfc21b8b1ca9471afc5a85245906218ea768c055294527b641b8ec3142653fc76847d59192018c49589ed132a49143ea85510f2d53fe2ea8b42a6534ca45b054fd8d7e5342a77c2950b2a5014163867503421ac29e5c1931b354ca65ba92ff16ad4bd6366835905c24f2a754c9ef1d5227e2783c049008a18ca6d9c6751b66492c1b093f8804b49dc3d786691b66492c20c836125ea1afc0124ba585c61eba163cba5058e0a542ca8d498efa14825d2c2950d3a18141638ba50da620c433386650d66165433b840309ee1d9c6a491f70a364724a7786370042524c6c09329112a53ec9e786b3110e51ac7838862a9f74ae420c5329a6525342a7bcaff16ae2d5459a8f551625355e4478d56974b0a542ca8d490a423fe414a85951a9247dc1639277174a008c27694f729f353b406054f7852a49dc5d282c709da100c5c48bb108561fc415c82e305be1b6c0e694eb9c625126269884f09992e9614a866708062e926a4c77d058d2e962368db324960d847af44b589a638c2163cd49058e100c14a8667174a2f1c25a94f117ca5332931c83729a931560a384cc858f0a54a758d490cee13dc3b38c55096a0a545d294eb1a9213a401185950cee100c27b876724c60b1c44b80090efe50f2163cd49052a2e947fc94ed09ee100c2ca84b5004613a4a759263058e1cdc5e386770ece316c6ad82f306761324a1e838910524daa931cbc70cce498c5f294ed26d52f9622c8be4974b53ac6a484b5052a199c35985950cee100c27b87670d6206b45d294f10ece13dc5d284ed09d2532c20c8d81862a0c646e34ba59b02512441b8a0d18be308c74f8ba4a9eb38d457954eb852a1a7425a85151a9219dc3b386b328cf4f3c9cd8d7929a9352625a8d49171112d614a840308da165428c85950cce498c25a92771b66492c1b094669b670d7c15a841c852b0a5401084eb09da36cc6c294eb0cd953ce40280c09b0b21f443a86730ae64f842048d84a9d753ac359829509d613b442094caa9bb4f3ca6e54f18da21b4c00e54ef8da64e5e31e9396a9db170c40254eba9d60a5427584ed10825362a75c29509d619cc0b885730d6613b44208db329d653b404d86db0f0220c4a7193cf09da13dc3b3882d06b253bca6ecb77169e2d6ca6e8b72a9df440ca738bd5144a37fc9bf8862a9db00742e184ed09d2008c06054eb852a13ac33981710ae613b46d984e9004653ac00e85c30181539ea738fff163553ae27684e90a2a144403b878129d30ac4417882d081212f41798313061e45e2a73cfff21fa2c1aa72c415061a133a6b0cb4b160e2d8458d8b571ac22bc2a71c7370a260cde95c833700ed53868c99473071e0e240b583d3020136ce14a8db309d619b2a39cd8528e536ce14a84eb1b6613b442094cc9b674e846d954df8f6a537637887f31759536e2408b0ea9af2c4c1158afea56321f428892b0a93704443164db3852a13ac27688410ce615cc3598db329a14f2e90a84149b671d9c27b81712796535c6d9801d09da100ca4d840908161e14416825d06721d24190549b8ece13dc0b893cb29ae36cc00e84030f0a0ce4a4d54d78a221acca6b92b929a1535e0b8851100ee4f2c3c2840329ae536635994d0a9af0ceca4dc89129354f2e359802109ee1d9c39b85150efe144c03b93cb235653429e5c6b3279653566ff8b74a7971acc9dc8a0d18be53449e594d3889a0cda9e5c01d0da24f2aa68cdff283d4f2e35993ca866f0ac419b54bb89022cfaa58cd0b167550ce59b8b351abe2b9294ac3b507722bea800cd0b168121062b985f72926007214ac29508da50cc94a8841282a2f9c9d44841a52a50cc14a846d21ee4b043398409200221d4420884d2752519aa54c72b105940062368295252a50cc87b867308124ea48005295a8660a54236840310fa52a4a0a941706be4a52a54d0f70ae640041af8f8f082a0aec10d801b0b7e170c8bc5001a1ee4b0427b876713f228043db877d20021e0451a89ef138e52664f98a84984f27941a383ab184d519e7a38f5ea8c3104c3d7543388da0a54a1991cd0ce620bc3828e7d9cfa1ebaa19c77d05293df61af8f7ca5eb101c97a54258ce6102c3d7484986be21226d9c6d11b65505e336866f0b124f460b88076a767120459e484782ee107214ac295108e1c148e690e128cd49761b0882c908f0a54382846d0806211c1af94171fe5211e14a846d1a5a1c1463e8403108e1acc73385890cd649744148417083a0b8c03b844f03524ecc0eb9432a7671acc9c9cd0b0a914976690836117771e344414847852a11b43828bd904ca012402282b90f561fc43a4863b0e36009214ad25d08da211c20184f70ece4dd40bc93d106be1c243c2825b28ce1acc9d093cf273622444438481284a0c8c9c98295083e102c5dd93b2852b0a54267539396664e4c59f8b3d0baa1fcc92454259bfe2dd45a588371892254214ac3a7052a5264a1253e78b7e170c3b252e186be1c24970825f00354976236872b0e6e4f9c9ba851702ee05e40b88077263620b43a8925d27ef0ad410e525da6360254a0a86b324b94f9e236872b09ee5014960866d2742)) (q (ReplayFast.packedGroup 6 0x21f20bdc0990042158c0bd8674ab83236433782ed2b7f067c03b55bd8ac21ea2a95c57f2a5556ee2e085bd09ea0252adcc72b0cdd56de1708bb0aa1715a496e950b266956d655b8440ab671a7c93b904d22020b843d555b18ace29baad7c567153956b65e082e308e13e8e5308acf16563e8c59d55ab839607540aa55a99e0650c2ad3c01900361f1c4e955a587a208d41c8542f87a250baad1c33b099956862c58674ab3f4634216909cab3b006c00e89d293db199c4f6559b804215b28acd37f16ed101620294c1277a4dfc3de92e322b22cd2420c70b0ad22102a74c07129d15666414838aab270f5cac98152ab2f20a407b93e8ab2b0f5c0ab959385260e42ac8c11b0089563e3e48d9b1b060dcc86f871d0bfd06e606d81b8ab1b1a7443c887508ae41a42cb858d2b1751d43095589973e1a8cac3cbc510f15616307860d04e64dd2ac1c2b91b8956063508874aaff1afc792557d973e21f2abdc4f70e4d55e6230838907220d6c230887d0fba2e7c3ef957701e251d42b482caaaef05c45f78fdea8af0f44230869d178e1a8c11f9456a0ff41fc82e535382f20d849a95575a33e49daab9c3af1b5555c6160821caadf068c0d2838a817302e4073556d86be106aab5c317082d55a60688e10aacf279c4ed55659c9e18eaab1d2b90922134a876ca35000a43b44cf5561803e0402aafc3d1047e0a5aaaed49f0099556e5e386650cce116415c942b1056106aaacc3671a1d555e35f8b44aaab2e6c5925553814e028c3765551a5721efaaa7cde7103e4be2aa6c3670bfd552e63a8b8b245d4d4e07793529bd3180c2fc80e31bd15526229823f06b20e22aa3c8631cee530299ac0230e164cd2119c233056e0bcaaa2c04d0a89550e385856914dd3e4e3468a049cfb0d8473e8f93003155067ef85610f5d3f7e1ac8fdf00ed4bc697887aaaa7f05e41b08e7d194e107436982bf00313fce386835f1fe554f61b08e7caa771244249878eaa7349dc1325537809e09f2a9ac359242a1efaa99c477099d54c605180a5096130ee00c8c3aaa5f41a443e47bf882e10540b8952885f71efc44282fb060a09d2539c70b14e554b636186c5171e2edc349843b10cd54ae2c1871eaa530ae403b530b942e22d45068c2308764c2c4335527978e0992a92c5610b35548e2c08862a5f710fc97d4fb78d223edaa90c3790dd5368e1708da2aa3f14243e8871eaa3b43d40f586ecaa3716a493455198d7e2c02740ca3518463a02746c22b23e12fd64f48c231dfa3a345fa4adf87960f3456f551781ea184aa8ad515048a2f1c46c551585da1f5c37f823d20d215848535513964a380459a5511a142204aa87c6bf166d543634b86951b35542e33a81a12099542607b8390aa0f1ecc6f754f59122133a8c8d42724ee4642a77c3af162153ae1d78b12a9d303f481154e382de19baa70c42d06920fe29bcc37926f1079e0f38bb8a9530ee457c51e990c628942ea91e8a8cf5364336545f889a0b9420a543d8d665352a1dc89109ad509e93b866ea7c71a345a1403380662f629c1c40f0ac619d2994c459178d37161b08dc4a62b35141228bc6a357485420b5023a4ee184a7d2c66f0cda05c42ae80769d1b19dc2a3866c9cfb05e45ec924b082e19d493b81ad0b161ac26ccc0250e810b1e51782c7048d128e1e984a28f1f00643c74d3b9a121ac260bd3cd1f4927fe3068d990c2527b692592768fab158c00e472b80ea3a32264ce9108360c5c162440395a62a7c532915116ed0b1e1768418852b3bbc74c4025804a0a542ca8d490d3e1df48e682c70cea132428d802102f6071c04b80992392008c8fb922924ee100ca798b8917621fc417182df29d51326012882f052a16546a4877d239220b48e682c70cea146c011869d24ee182c8fb87810cee100c27b87671cfa53a497a84bd0812104c9e780c105e61fc419184b510c62ddc5b986f128bd12d65118a2513523b3ca7393f088db00740bb8674804b0a54012869d0b2a148414a80250d3a12d423684e90d460b1c27586751c9e00840bd9503038e025c04c84ed00462f1c2ca8677080613dc3b387370efe50f40049069112e5384414936b0fe220145d882df099a220c1d3943b274912d614a80250d3a16542908295004a2f1c22c83ef05921a74351885f058e165433b84f70ece193c387872b0e6e1dfc6f085d9280a146444b867528560084274849d29c646ac0bb801d020a16742e287f10e9252a41a2841305e60c8c26484b526524e2498a87d516b22d8c9d294f516391f569dc8a131d9e206c62385d5168912d626c863b1e12042409484b515462d645848b4d163a17541d5881b13ea27ec4d28e5927c62744301921d091e1bb40718904896b4ee45098d37242640e45068005182e282c5d18ecf13d2317c40a881b13da53fc40f86030baa2c4431680e30afa1f52012c2c7052a1654201802523ee27fc236802109d619d40d08e4f02f601dc0e395031a762e245d887f105c60b7c44884b49a7716548fb84eb0cea0684727802102f6540c33b84f70ece34ea4ffc025239a27fc16382950b2a00948fb86052302100c93b860b25ea19dc27b867502f24e0c27687050e12408a9c1c767285634ee69d8821103e509ca3393ab27063bb45bb53f7967e246c5b14ea9a75652c24ffc02528460a52012c2c7052a100c39594ef0c0a) (q (ReplayFast.packedGroup 6 0xae482687aead7b014c15056bbad6e1cec2c68076979301d42c68bc89b4b0d1c6d256b9984a1ec2b5bc73f05de1ceab5ad66102ee54f44248090acc3025c04c9660ad670f8c7eb56b181325942b57c07300e21fba260c4c12ad55ab63208630ad57299454f8ad317715aa65308a9b159e2ee24ecc5990fd5011602480450c75275e50289c713de274c4eb86e313b15a9e58f8347163e3a5457a56a589220afc20c56a38132025c0bb809108da0b142c594fa90e7223c439808e80d31c0c034556baad6106ab50cb3315ca2bec59d8b0f0dc70d1c371569f90ce21948ac87bd27795a76a058674a17f0d7c85f569b81c204ea036c34700d95a661ed88ccad2f0f8c4665695966a36ac5895693964627ac57c569181560b9a764c6751d9219bab47c66d0b8a1a842ec568d96962bc49918b06ad170ea41d88af6ac6358c459d4dab875236aab44c2410e855a1e07080d89b0b361443e855d08b55a1639d887d0a26116ab41c6a3178e328c605568185da093ab3fc2ef049d59f6189829e97d70bc45f555898b2e1482994d5892651556e1af83611e8e15a4aad8b9f10da493aaadc8412ab63a22b35d66b285559ee88e88669fab3f546d14e719ce221ca521c3470bb638944d789b7000a23d452156798ace19cab3bc91b168159d61a988a0ab07368c12482ed1b8955de1ac84572aee560c50780932ce955de5e38d450fba55da5f5c7ef2bca2faab3ac091093159ce03980710fd559c690a807702e21322b37c359242a4a341c5824501ee01da7efc7d91fbd4c5637f87d7262a59b63a080250e7959ae334841888fb492c162432988fa0ca425855818baa324c40d404f9172366c027822704f937866f0958108b559a664988b50961599e347966583d21b9aa8ec9cd13ea206c19484a50d8a1b0c5c7951d192512964fa89cd094a1baab31c1e50dd5129644584a510354ca643a932910ed59862b4846cacbf15a43d8565d8e565792b2dc36110f6492c6e580ceacb3342c59b5657962a595648d8b0eaca7221c44184770fe23fcab28c09702ee19bc33a858b1f5a1cac358841b035639f4b28856d00460b12b28c5690582024269acb5112362cd251cc68d18be308c69a8a38ac9f2d94a358cbaac9b39e472d564780320074b23564b8032007400d89eeac930f8c7b7564780362812ae8c02100460d8aae4c0e30d1e17f2adac0e30bf90d562ee83548f8b1ffc3e25267a386499aa22d5d12b914c6e1b0931a92ff1dec4bf531190664c42439c8731f35461622f9184977f0d7c5df53738a6251129afc3d726bd19862ee8660921f2b344874ff7a6e63fda8dad06b2369563e3e5958e86ab00ac1aa4a43875a290a2e4d06b0b9112d66b184b4864f47941935167893e459aabbd57700ed39f60bc8e7ca137176c84d511b877e446a7abd1531ead28ae1d48a2a9433454c50c54e5949256d298dc82b26354cb624894e489930d642644cdd8ef63372923c775248d4c4670d932c90e721cc988522d80ea48b28c2c07123092efe1608bbea4870d6492155ff86ca33a2ad3c01d2b4d56ce37f95b2aba35744aff52f580ea4bd2845c60b211551163839444a81720c4a05536980464da29bbc76926ed3eee3b58fbaa1f7008c87d4ebd8cf23af2434c34910d142567fb9094aabf0cecaaf54a182e25282a3fc34928fd4ec61ad93b0921f0bc448752218b32488264ac3c51929395e25f8e56ac4f1274b1355d38e06574aa8dc69d0c194f962ba951aa7b30d949f2529d8b7e4f62813c09b204d49a62ba9268a47b182c94e501586b240520e3c1c724793d162758f44959b0bc4566564581460294259516f8fae45bab21c6c103ca1b9aa55c0b52955401e87a9006ac831bfc3eb963f8e76586c39e563d88420142b1dc6ff0fae545439e563982222302b1bc58d0fd158d65a89633988e2d5ab18cb3d2c5a2ccab17c3e10c8d58b63da8bacac0b191c42a51afac0a2c527c1cf8316a108166548205235d58ae26282a0ac53225442b5281847a4a0242ec3e310b9589eb0883b315c1589610f8390ac471fc440d562181da0e2ab0fc92113f9587611e8bfeac375014b0cd493115a1eba8b9c21f22e5585e380873aac2b069c0ed56139cb24542b08c3a9075a2b92b07c4e5103e391203fc07f22a158361768076ac1703140ce8100ac132ccc8928ae4ac0f246c5905605964e2d4459b8d5915d53d565af8b15166e2c047aa8b60ac072c643da8b1aac0321640a68646abff3784ac09068abfb2cacafdcd2f16bd57e659d8b2b16322d54577847b1ab157de07081ed19cd57d65918b1121722b9c6ac8b32a3f747ec2fc55f3aa4a54baaf6c2ef233e57b41c455f196ae23045b055ef86624c22af6c0c7020128ae515911eabd72e6c58655e98f062b52af3d4c50a8548ce2839232a8cb2cc45ad8af516822c7ca328d58abcb16643f746d78e061b5aaf1c4cd1129019e1ad8066abc34fbc544559d80325672aefcb6f188e2d7a136c0fb07b6190c13655dd841a011a52bca571309576e0108120abb3121c5924d059a0a3842ac0c7e12b01575e1d58b1c8373038c0dc55d593ce27c2757c68d1d5d4d361a7842725c611e49a655d38fc608ec3a055d1978e21b4ae7c2450e81573659a8b0f1cba2b92ae5c5bd0ad9572630994e9194632ce659887cab8f2d845e98af0ab8b0ed459e55c39ea2) (ReplayFast.packedGroup 6 0x20bcb4787d50cdd16dea9e882f29ee597433692dd0f363fcc02245b3897a54f4417877d00d21f549a2866f0b660c72082c0a9097a54f44f7882f020a1cac2db809901362a84b678d3b06be35842e08781067a5b64a248e3d07c24f842674d61897a3e3c12d96d89a7727bc4178c691c0e2e562978b949543026c395882f0efa170455089d90e7a1cec1068595058a34ea550c82f10023fcc841852f154127be37e89ee8b6f5b742db80a9097a54f4082872b13b230149e78677105e31a4b51801d1f8635843c094dd2bbe218c51384b513a25a0c2838b5129fe384a6b0d3cf105e0c7429182bb29ba577c77e8d612d053f0e1ac8bf69ac3288c4d4824d1ac2358c25a91f10a0e535a6b0c3df04ba0ce414c4c05905e1df439e873b063a13a42ca931b00924ae47e145b7820a02a425e953d105e5ad42d9965d1ac116ce25e882f0efa301482681711a121e8433a44bd90e6099644788ce820b02a44178bd9029e0994082960118d212f49a0867102e236cc3f2931b105e14749ef87812db23e3c20a82b500ee166c2db85b322f15b66a6e95df279e107c225969f096a5a0c2839634ad072d146238b4aa7bf17047c792b90b3616dc2d9875aa683026c41785bd2da615642dc8781257239948bc44bd905e1df4b69866c829f1bf40a742bb897a2d5a132c0a917b220bc336866f02ee0994a0382bb26364ea463444bd96c23b6c5bb42bb857636cc4178fa509de113418e96c7082a1df425e87e529a509963378177015236cc5ec882f25ba09942268f7d008e01243b0877d03f136ce447808e815320bcb4180a927be36cca9e965d1c0e4d04b6d8c7d2db15b761af93a8adb720bc0548db32a7a4d04b418e0727be5974a7b96d9ad1e5b5e1af8bf6ad1f1cac634934509ea162c3588d091b020b12a7bd53d2d6a34b477cc01d003601126d9c0a927be5a0c41786a108b636cc29992451df24d04b474db38d4220bc6d987051d3a4d026d9cbc70d4220bcb35882d1d3a0d7c98d87d5268a36cca7b831ca7bf2f64337882f0faa4d06383870900891f56417882d06be4d14a0540a981521f5441587070e1202540bc953d17b2492c5e347d581525a0c9a096cf2d1e54f43ea852f00924c6c9d447d5ad065a3cb67809b01324f7c3ea8e0709e95a3eb67809b013220bc3508521105a0d7c1b0931b2b7614bc3ea968ead9f31f4b35965ca68302a441781052682580604d80990faa19b2721c347163134d69d58d0a820b2f6440092dd1fe60252054d683020a54f44f780a8980b54f4b5a8d2d003a006c0248c0481535a0c08280a92cba19dc72194dd2bbe5344aab876b1a6a3914283881f1ae5390ea9e9683105e5ad46b0cd2d003a07e218ec7610eb60c7440240a9815214d4277866c81530414b418e43112a20bc9ef8fa5105a19bc038835924e605dc9c48f97003a5b1c02a90fb1ac202a4b0056c7905e1e0412e8760a7bf20bc9a0d31b1059390ea9e9683105e5ad496e81f8980b4d0477b41f98a6a3bdc40196472c964cbc6dc959d0d1a3cfa082d6832d9a04120a7cbd913dd0416602966b105e2f1c416931b06be1a8c3508e9d2d06390c22d96c7020a015429093df29ee1d4c3a584ef08da19d404b82b1271207e419082eb10ee21340a78d60a9ef2f1cb3584f50cd22f94a7953df980a59ac4178bc7105a4c6cb418e43097a0d14350845b2d8e5b5c87d846d0a4653dc3ae87f127bd53de1588677061e0bcc3d993df29ee5a863f98b56a9ef358c3f98b4b16de141c76f8e1ea7bf53dc6758b3715f62c3c59d93df167930164178be71c865a0c6024847905e45e477b8215108d301602a8bd9105e20b4602866f2d9e0d6442681712712213c08281531ac35a843f98b3d1fc63582b50d4f72d42246c7aa566b8d42116c5e386a3173e0ae4b3556cf905a19b433796cf26352f9e416952717ce1f7c43e4e43ad06390cb66c70513de3a743508bd893df1c2438386ef0f4e28144e989ef2d0b1fccb164e438f025a0c41796850d461a84290882d068a0d7c1b096cd2da2390cb6bcbc709de19a43ad8be51009390e3c0882f08da13d412e85230eba1fc47219631966a55fe59d8b3d0de258c2721d6d71c8655fc5a84e43adb21bc4b168b452aae390ab6cd57f16c15b5eabf8b5eadab387c5a556d1973e3a22b42c781105e2f64b42866d0cde5b3e27781772d3b1d846c6875aad0b1e04417853514225b32b41c82f0dfa1df4b418069105a0d8402293450ec21d6cb4e90fb04ba16f42b48804ad071df437e882f2d062254b42809b0b825b4c3be882f10ae30cc323866d07b659247d68e64ad0b5a0c44a953d2bbb1df4417885718661bf432383db2c92577401190b1105a144cb6855dd8dfa14d4aee8bfead071df437e882f2d0a1704b69809b2d065b3c33656d38b7a16e43ad56cf8d42116c73245c18eba17043b056838dfa4da4b418bd90cde19b40b8856727f25aeab42c77d105e5b3cb42877d0dfa20bc3508bc7105a5adcb68c51927da43eab42c6fd17b219bc0b88ca30e7a1cecb4293ed2bbb57743b056cf8efa1bf441793692d062f64b668fa50fc65a12b66c535008e1d82b65c55d0b355b26ab58dc506be024a67ec36119f935866b08b6ead8f0d64748841502e205e46d18c8ead8b33ac2a456c385de0932b60c02321610aee5ec82bb05623e9404956bf8dfe)))) (q (q (ReplayFast.packedGroup 6 0x1a74ac68879215242dc3094e7d946a17548ed4d4986ba2fda69dc803216533f640095ae997314d4b4e451997fe42c412380750a3130165b08f3f16952ff6591877915f12faeb6984ef2d392f0e6a4802493df20bc29896ad1e1113969908a8889832c949df8b2316562cb42839380896f1ecc39d93ce896b200c3d844118092011c04985b30d5a1c1440243198cea19b40d0817a850f2d045858b4f26462bd2054c6f12c5900ce05482870e0e1c24382803302ee076418d403388220a1c37e87050dde02a435980330da227bc00c8491097a53744418dff225a5a842728b4a80670c643c08411050e1bf438287090e0e20ac0548ff91ebe05e4019958308fa19dc7ba8477096a355c2288f9d1b890c6620882870e0a1c24383882b015220bc25b86d106320124312933102f22154260885a896f104414387050e121c1c41580a9105e1b6c7fc8f5f0b7e170c0bc80330d5a11f413083df119e28c425b872b1cf9211e573968515e119ae5f492c088230a1c3828f8e86330c641a18d3b0d590c6618c927b0d5a024c18a8cfc863353b418c8cfd01250c6e04b809106c211f215dd62f10ad0a1e054831b03b205dc15d8849197212f4369882f050e1df4416836127c23d7a143c0a919720c6c0ec8177057621245ce81cd03ae1b4c41784111a420d847af85690ae60a1c274873f0e7642c48268acd07be3424266879d17850a1e25e882f0ec243ec27a83df0a263f5c95c86b10c8e13340d5828702991046054831b0da632e415d81d9097a026435984110a6a13bc2b9872b2bca399a208c0a90d6620bc6e042bb81520c6c3698cb9057602640118535108d0aee65c80a90636076425e81cd0da6025c15d87810efa5b64937944905be0b1215dc0a906361b4c04b81d902ee11f498d8361197212f404c86b3105e0c7429184ef0ae61cac4ec8c05279e37fc15d431b99720c6c77980a908221df45f5866b17fa006a335c0a919720c6c77984110efa2fac3b3882f0cd613c4b238db92c961fc434695a723d119ae779877d17d61e044179372882320bc6c2969d27be1b6a18dccb9015220bc18d84bd1b661244333940729da10442df80c11b090c6eb6e90e10efa1f940128781197202a4359882f29ba19ac98d8c6902f24f343689407063655ac291841f2d3e288c7908dff26510c6e18d9340a79b1b6c7fc937384c24f9a335c021172a007433593450db54d069e68cfc8cd712449e684f50cd61574a7d50e1adba20bc0548d8517e6501c7d68cfd27053a762408b409b0b16fc2e1875a99735b7441790e124ba3a740548d8502ee07640488f8f2cd632e2994c5b716ad3616417882d24ba02a49a08d8526521b6c426955a9b0b02a4417925d268231a4a0386db268a4dcc9e68d8517ca10645e393dd08b53616417925d0cce19ac6c284f51a93165c6a453dd8aba19ca9a0c82f27054386b6e8fc31d3a02a441790e10ece1e043be8f8f17d64f740bb934101224f862b485732cba1ea4012874b14e54f7e3128531224d2fae6968803057e1ec4335856917d65b229eec549231a13c46dc8c3b0fe2569c17c53d396363b94587431b9a760c6a9e6c315063245e2870ce9d015220bc44a90e1105a0d849c186d32bb94e0e36d93452d39438674e80a9105e3e3c87086db2d3a2fcca9f9344a1c33e3c7e180a9105e05dc9a085b30ad215ccb2e90e0a683075c0ec965aa5c3218c43387c727b911f623e841ca09f0c4c187875c9f5b0c5418c875c9f1f53640544e9d815220bc04d93e70b7e170c3ad87811b6220b273ec2c51b891c961158afc86cf26a43928367132d211e1af8023003e025c2498805108d37ae3f98b4a829f2d042409458820b14d43ad40a9820a026c0a787070e121c1404a817917b219d42c580a90e561ac416281ad1b8902a6082814f0e121c1c04a81790cea2f642c5870501360264054845b1b8a3e747cd849897fb159c5fe44b5a79e5374aef8863096a5a0c443850729452ff64008bfc829f5b5c0a7441186be1a845e3845b056a106a0a7c0a9020a20bc0a7424f8a5e13d20fcc09b013212620a7d25d105a4e0c04a4105820a1c144f7814f02f2568474e4105815207e408284930922006a082c1051cfa1df43c081f91f1e0d7c0118fc308224b8412780750e5637aa7c7ce7d0efa1e040fc810506be3f0c208801b25c259fc6964e7d815207e41af8105105e2fcc24984119f8659420fcc0a9105e1044249849117e607e4a034411815220bca2e80a91f1e07e469d86750cde162c2b684ef063653ca0fcc77d020a02a44178e7d02ee05e420881f925ba59745d84e7d8efa0414054882f0cea19bc2c585692cba1ac49e681ab1cfa02440fcc04503f13e3e08280a9105e2fcc7c7831d02ee3f0cb58867509de4c6a7c7c1771f1d2fceb4e834317e61d727c7cfc3105e19bc33a8fad0b1615a435885b303560d846b0d56b1cf9041608286fd2d99041605496dd020934ee18f8804820b20bc92e8105105a103c33786750d4634ec63484ef27a653ca69dc40d1de65b448aa809111d1041641785b3105a041420786a30cea5b44277831c95431a3476d904e8fab59dc5b245b3808e01243b041058cda19bc0bb969d09de0122054c0a9097a54f408285b3013214cc8c092450c8204822d9d6dd0b6516deb6a8b6e8b6702a425e81052a7a27bc2d985b71c0e) (ReplayFast.packedGroup 6 0x19dc43e8ca30fc61f840b8967109462e7425c8066913f20dc50a89d114162e8c5098ecf299637fc7418b57153e2c6c85094a321ba0ebc1a386eb0cee1a3c5f2889f27421fe43d989052d56207416a84a697cb06dc0da839e8a1f1acc9cd88dd0a1e536244fc5d5240a284c767881329961ecc9d0450f8d661bf444f850f0eea240e6ff8b4a913f1a74230944510fa145c28a90f726ea1ce4651940f059615cc0b8835b28e5143e37e869d0e1e37fc5328a9f15a62c6c1d788391426282c50a8ecf1a6e2e8c4e894cb1d062d2c85094a308a24e8437587b319461f840ee81912a22227c40e817124c246dc3f89375226219cc07c93490ada192c26c86170dd60d1c287853d0a4614ac6e3898104a2235c0db839c8a1f17bc27b850f05aa31b2287d6c90a1d237635994d50d664e6ca6c92d12b421acc88188dd10661b4436986b3120637fca6589f90922539a481c8dd0da21b4c24e86b31bfe2d5ca6589f9163620dc2288491141a284c50a8be5146a3b3c4e882f515a629945a590a12946141c86e868f1bee1c9c40e90fd05a62ed246ec49d0d6620dc5068a0b142a317c69589d120d6532c6ff845116ae2dbc5b095f11d06176c7128113022a52b44818b1b07a60d6443d8d4d0db603442ce8d0f0bfa141c34788dc9207176c8738a65075e46e4b4287cb176e5aac4818f42ad0b2a7c532889f171e5aac86d822d1c114b46ad086b329b25a1436886d32e5a5a14419869d107228345098a0b142a28d47678d3717462744a658dff1d064e845b789f90f66124444f92d129cf0d6465a882d02f25a8a968c69d27421ecc5698a9f0c2e17bc24e864f16360d1c9688af1182a2e3c7558089136a308449b8b4b2142528c375881d1bbe07a419980610d314b4624888330d3a4d4c31f87a72a3620b427b937529ce104ca88833904ba4b42b42c49d2d0a5cb61dd83af299637fc578946d16355a1634e8839141a282c50a8a351a562744a658dff27422dbc5b087b3113e3d346ff8b6115a62a7c5328e83171e5a14a8d84f70e3e207c86d81130c3d5a16741864b153e04a4b4190a12d095cae24781152ae534460f28d111b4d5ca6b778b58a4672d6c3b3877d279e5ad45b99233169d5c9e1d98af2ae4b091439e57238efe4902b90ceb916555c7e5718da5161927e600e8019003627e2b8ecafb079e2b92489c7cd122533164cf8cc507395c6e3b38742a6df1bf49b757198f023852b8bd447191d5c562778534ac5f2d5c5aa94ff16861dacb178ab8ae2705dc764571196b63bb45aa570f88ae0d641c5570d89ee180ab85c72b2bca4cd23a3c74722b954365958b3129823bb277cc0191df1499e8e1950d24cd5c2610a8260a2bb2cd4589915d15d12f9eb358be6ae0f0d3c59657058de21da46ed507b8de20ebc83d5703969e02a45b9570182c60ffab7fc70915113cee35e8f3aadfb0b8416256fb84860f5c1c456f9865e1eec40a56f782e2328a83dc3471c2d1fde3fb907a8c57010401e862b15255bd63dd832d10295bce8378b2cade31dd43bb8afcabbb1c2412d85c0a413141c6874fe99fd2482458455a1abba56845a656ef969a141c5b856ed8a46387ab75cb331c3e2ceab74cb111c3e2c62b73cb251656387c59155dd8ed25772837cb23155a2caa360c6c120dd5b96a988c93176e108c25556e388462edaa71c7050f56455443694e2aa6f0cc4a9b56e18efa1bf4b4e56db8e0a1e0469d4e118d1a176c5068a0b142a334c62f8d2b13a23c3c70890d7221e475c37286e70b425b6a6ccc7d71b3245bab6fd2e31649069626784d52572464c17881a508e55b6e0da812b120923762ed8837141634ac30f8113022a38948eb90d7171e3aac46e8c2101ca14a46088d0eacb7175429389512cb61baa8fcc87923f221d25f2cbc70cce2f928dbc16f236d5b6609c8aaaad9f5b3c33a56d7956647845575223959a488aa4dcb6515ea2c7c1e3949aa7b34f645be8b1cadab0ebc1dd8ae0ada3031c4444f719ee21332b67c5b909de3b2292cc23d24b130060f683b31ae1078e0f1910685a30b446009268ad9b54bc8349222ad9315fc2bc86e4ad6b2ddc3788b72ad631da458c56ad9e8221f2b51c7070e12024a880c24522015a4637f96b6ad1f3cac8ea5685a1e60fca7e4c33b1f9159fe381823b0e7959f6651807710fa0bb439e440b88162fb443e5673976a2542b2dc1e51925594607d8390ac8f0f5c90b51f99ea247e284fd09f10f158beaea881282eb05d4764562d8dfa5b4c793873b2ce65aeab00d307107557763ba8b48ab431dac5b8558d8ed22dcaac1c7070e120242abac73300494f369e686aca0831ed48208836aab714145dc553f8e0e2e5400e553d86be2222a7bc6fd0a2a01a441683610b653c160f98f04a9e709749ab54a396ea39845a5545d96e239845a450a9909e009485487e4a8b3097435653e183d612b29efc3590d9a114c170841aa7bb13bc7f553cd8e0e14d2143c28716e54476383882c90d710dc4358347075244729c0c6432d654d06457901ca6531db46b953218042008c1b18ff0a6375a446c6967ca3d303bc3084b838c864aec07d83db2aea190c1ed8b83004a216a7c7ca23184626c44b2901c9c933b4c5118a29127a22d47c78e48a3b747343d690e1a39a1cb43d84cd5873e33549a150b38e5a00927ced0a92a353e3e21b836e9ebf)) (q (ReplayFast.packedGroup 6 0x2edc3e9978990ca0b544a857878ede20dc5058ba3141a308c62f8a350032006c00e89b912c600e45028f930a0e553c6f788671d86180c16e841f1046177c2f080d1032643ac6cd821f06da2ecc8c681ff07220e9c1e88dcf0a915e1600c801b003a3e4c77657838c1a199427a5781a672597a803d19b090212b425882d50652175437590070dd90a1e3ea8831050e5d84019946524d60a1c57a8b5b16822c2c44a8c33169e2dccbaa9322850f1f54bc08b0b0c2e2d0457a83b309022a9c536889522c2234c61989690ece2d3c14385d50d860042bc0c82f0f02225442a57498c22165479851498a46407277dd75522922db2317c8330c5e075cb4e4de39b0a5a740eb938e92fb2c4459985ef15ce57d40198b470bba19e435c8de28b4f19e42ee8c8110625c646b186171df629845678b4915de2c142ea86b90096396c4e689cb139e2694790899d1d9e43fc2a1865b0a0613e42d3852b12fa26442a98a850f762edc06f85fc9df719e42ee97490cf2320457386b92f021b9c0f68b3307aa07b459981dd0d723a9c4438b2308ee3beabc0c6b915162afc33c85dd139a272c4d285f90bfa14041aac35511055dde33c85dd2e93141c2fc8c5f139634a266cc5070ee6175466c8aac990320c4640570f86b6175c9a29748a1ab18f41ed925b01f65ddc0a98157111e4352991c5d50eda4c8c87f898d1e4222d44fa9161110227aa548c83115962a5c52e83d90f02233442d8aed0c7a2d1c5a994df16d21c146b48a3116725d4c0f68a910d1e1a2c2578fc316512a462ea850715962a5c52e8a9119ce2ca4068970e9ad32d4c5b697332c1d12be23d876b1862137c8f18c931e56366c21187cb1ad212ba548c76b0baa141c67386ed01be272c42587cb0f9230c426f8a90aeff20bc37e908321cb43943b0534790564854366875f083655ac3cf9346aefb20a441383d1242d46ce41480fd23655dee2ca838f288e182c35551ab905246aa5d2cacd035a1c2c3a0859509d62e9403b55498a2a184c56687408cc30f44aa4400d801a02d433092112ef316a42a957779062190c92d8b8326b64aec2ca86aea49b48e49265775a10614c437e877d22da08341408518aee701c4357577196765dbe76b8b66adc71094b71576d8d722db2ac1d02b0f5104169ee927b2da6041293dc7092b065a8c04a927aaed7246c59c4a0386b22fdc9d487071405004602581ed11de396479081392532150c87f8ddf0216136c0084f9f9f3e322abb4d0372ecf5d4c4435763aec62cd2bb2cb9b16515d8e76b8b52aec32d0476b8b6caebf148c987575d8d8e435abadc41b082a074447455f188ee1054a414f679ece57c45a857598fe2530aa41c48729053f767ee8b5caeaf333c2ff9755969e141c5b9575389022ce2ba8c6b30ce240da7b3d5f11ecd50063238dc282cf0d740b39400ae9f165403b497992e625e479580630b5e0b5a6e5d24b1b96105aba6c86310ce15dcba5c18924fd5d260eb8630ae7f2b14b9ec63d1062216c1ef903d912a234a72ac887091a172264dcd0b161d2b1631e88312e7e223c3c0969718b22b1464d86a50d3a395438287070e12472430893ef29b2335a72ac63d106220b472a8d850db2075c9c785310a36184406393489cab18f49148cd70a62032c28d93489a531ae472d4c9b958a1e04b4b973f0c7a20c442d805318b2223c9298f31239a40f464d968909d214cc28d807300ea03fc72a80c70db2025c19f8d2905355a2631b863103ae5cf264dc2812d12146c8e48c9aad1301cc03a80ff003e0932562c7812d2e5cfc31e883100a6316444796890dfa145c28a974b1e625d2466b938f0b7e2b14120823700ee03cc7a34ac58a2a1bf48b7873d21ee328c3f1903d01e6240c36c8f47158a025c19f574b9e6a21b46055749a7de445411b95dd04b6025c8b7880526ad5a263c0973f24a63cd44369688ae8f116ca9e8416ae8b19dc9295743a91a01daba0ce5b164540f6468869d20795cfe3c088d2ae7b4454090860f00421a9428d51e98c8647a2b9dd2971a271f246894df7883e26944d485ff0bf20db433b8df7228954f61b0953cae7308ac3b687c724715cde2919082accb19fcb32573596aa19e45b357339f5e2db433c8b5a80ff10dc03f5731959a4c127bcc82f1ef13eaeaec8faa93ef2c9c58689f715c50c96b69856c83cf12ac256832503cd5cbe14f829d06760932947cb59251e57c42fe572d905613d2b64c0ed059546965ac8b6b16f22dc45b187c7251e1ad48d28f84ad0b1664355567187ba03dc09e95b6abe317742ed8b5ca73b08d41ad8461273956de8c995a300ed539e12e8339053d535613f8760a947464c9ae8076a8e70f1c1a680d306e5511610f96190dde1c8a457c8af0c3d50f61ea901ea4b703f41ed864324b6055aa07c461111e21da992c11b264a4d146e3539b86b20e2c94680fd05de01da55ec21910562af43d5858d0f6122de21b84811aee454445b8a28a5a30efc2409613191546de31e9253239a4ed2881c217105220ac2e0875d10061e6c2b9801a85ff178c17f50dd8dfe41343a08245047a429c2c580769e871a7435c8b289ab756dc99a49038dfa3e02287c50f2879237612886ac913f1b4441986250639143e359939b0a1e2374a6c889f0eea240a44fc6b3113e240e3598902913f356c24e889f08c2532c6ff83592946) (q (ReplayFast.packedGroup 6 0x26e44b1803901561fc43568dc70ece4cbcb958347177a18640228713245e08ac7028373176e366c46291a1171e237c94b85af21da40740734045808613c41b287f10e0a006c00e801900923bdc414804508221e3c1fb80ab1b8e186444384771cbe28bc61d83c5068e4cbc2a48a0d2b3a5e3c70b899f140a178c51089bf0e821f64aa8461988221e3c1fb8a0b17460d1c9978a0d110255cc30c8bee89e346a42a48045231a112c00e901508221e3c1658db9091a270c278801d008a40544028d21059636e4208878f07ee284c76784f10fe2010c61d80ab0036007400c8049008a201438287610ece442c1dc83ef141a308c4dc896313a6569c77688652492065c2bd844089e300648c6801b003a11dc2a48045089640541f784110f1e0b2c6dc83f7141a308c51a80491372258c05586ad0ece386c278936b0dde1e9c38289d3082a0b146e98efd0592065ca9584409c3700748c6848d0a920114225901508221e3c1658db9138720cc8b34045803a006c00c80448f1b0dcc1b7819305ba132a165c78d09861fc40218c3b08221e3c00c801d00362f9c2a482cb231a41d4506804901561c146e3932f068e09ac36d89c32f22549c83185e317df5e3c4cf4be789023e4c6754bd38fae1bfc8e04bbb98be453c4cf4a4b8efe1bf43b04a0185d60cfa3dfc3c122a113963ee95bc838f309435640438086071c3f893930d661afc5dd41c7ad8a010e272801d0036006402187bf1386359c4e98365202a112c0e384110f1e0b2c6dc83d1110e5e1423b901f03ee292a3dfc4110f1e006400e801b00860b2c6dc83f71416071c89483bb135a2e8c5068c231372258c01c834f17362ef43fc968e838f006400e801b038e011602289c2838f010cb258019003a006c1658db908221e3c6b3946d2f0e274a021c4110f1e46341d7918d0086071c3c6c88309cb1acc35f932f10663be20e3c1c709871fcc4fc41c7868e007400c801b008a270c0e384770fe210443c7801b003a006402480ab0f1a209c41486ad1066397c3bf932f0db60ae4bc589d2838f1fc4208878f1076282c5d18bd3265e1efc443404597363a9c6978bee80874634208878f10760d1c00c801b003a283400280431c3602ac894804507ba107c1b78371043e034414b84c30299011600d801d00321394500804522520f748c681c7137e010c055931129722e6c4e18415082e52845f38bc7058a01dc46c8b9f2e5e00940579524a973006c00c801d2622071c4df87f123521e343f98487104e27e44e18e5f1a96528420b44e589ca4c4623b91a9910a3e4e65d888717df1fc499787bf8d664c42272c4110f1e20ec5058ba3141a254c002918d003a006c00c89b900720d1c64f84e51386567c3df8b9b090e34bc1b880b523511396022912907ba007400d8019008602ac20a84e5058a2f9e19d82e1052d1efe00e801b0032270cacf8f5289cb1e1c00d801d003201148c681c7137e127420a87bf0ae215843d382b908221e3c00e801b00321394a9c882d10661b6a272c3471076282c5d18c9f141a308c7ae8a1513a226e44b18039140a3e4c1cd88670f6610f43d491970fe23f32022c019003600748c681c7137e10443c7883b14162e8c5068c23093a20ac1a28829008a0d8c5f3817129723d7464f8bef1df21392a5cc411003a006c00c8a011a9627e42878c471e8f3be49974d4bacd655f2022c4771052007400d80191976221c99786b300892f9e41483450032006c00e918d038e26fc208878f107628544e88a0b17462834611849d00720d8c5f38db91eba327c5f78ef90cde4cbc33b86bf197617d4373848d12092fbe8948a1513a2006c00e8019009200e470d86b30db6220c4438d4b06123e4c9804be7883220ac42f8be70a1e59ac5f7887c97cf20a44158be71d91071e208878f1076282c5d1849d003a006c00c80430072386c32786b918ee1b64441847706120d1c64f8ea713863d1c89483dd2972280422881c7082e20a43c641c7838e05f40ce814ca9731ae450a89d1141a308c33e8f5d260317d448286e69e8f10443c7883b14161ae444187f11a560bfc5ddd311265d275e33c85dd18c1104600d8019003a20bc20884e5a65e1afc5dd44118036006400e804910623d1c98086412f2a1044b70878113ae13941ac94b91df15e56980885308215e4e4e689a5211d104600c801b003a20c42085301803a20c400c801b0092386c31986b317753d1e4188f46a5a30d1c9684f478c7a3d1a783c48107520d1c03f49c78db23c1a1fbc83b106e1d9c1d3801d0036006402180ab0772271c14e83f72601288600d801d0032012405586ad2aea1ccc51051dd82260e548ee579180e20ae48aa578b875e20ec505891b17460d1c35f8883177a5cac50a89d11a56006400d801d0072592cbc58a010ff2175487995270dd6418c17f8904af1f207c00e801900360ebc99787f1009202ac35687671072282c5d1972b068e2ef450a89d11a5600e4b2587f90baa1afc48d90f30dd63894482578d8e364cba8b3d32f0e361fc435f89ad0032006c00e89b912c600e402480ab0d5a1d9c41b9167141628145d18d2b276e44a471281110776407441185e50bce0e842d78b8f11ae22744c082530a52271cbc5877f2b395e2e3b788371426006c00e80190ff632747678a0d184626e44b18039135a3bb43488693171e) (ReplayFast.packedGroup 6 0x4d144ff456f8efe1e041ae835906b620a41e891931e8e1f947a887e910be2224a51833b01f6014caaf87532e5a3e4c2b7850f28ae27fcab2866e9f2702649e281f709993d1e8c9878106ba0d6c1e8819b01fa03ec5cf807700a60cecaaf825d0ea6011cb9685650032224426b81cb034934fe5b58b2f16c61b1c753429d83360e0c1ad882901fa2e7c07d80f50e0a0f442d98ef9053a34fa77ec79b0eb53be62cb8d3f80ee22b60298d3e853b20a43828d3b00ea16348c584f50eb2014c14e419b8e0a066c77b88291a7622b490f8d8c9def0f441c5942f159a3bda6c6c3d1233e51043f748ad83360f448cf87050fae2e7c00387dd1e6a35341c895992b4a4e6c1ae8889115a184c27490e10ec2200413f8d8d03e2395e0d781d10999066e1e8919f1cae066c7a38b9f000e1f7479a8391035e4e6c14884cd03a2126a72bc77f07a2467c401825d1dfa467c38280070fba3cd4acc876523ee184a0cdc77f1df20f4400c88011e8e2e7c0038e571a9a066cad28e9106ba22242b2900e9e8f1dfc1e8919f1dfb579477b87ee9df30f448cf81f1173e528caf28ef78b2e184a74dc07320d2565a2c3c5870f513a360b586729ccf4ae424984d29cbf065cac74e5596b21a0c5b54ca7994e159c368866d034220043828c7d14de2e7caf24e1b9e9a178c3638cb1147e3a0c8ee8b8e9c2f2d9c3b68b029c1f2dcc3b68b0a9c0b1da45aa4cfd85be0cf2276c4ed004601d42cb90a68bef473433685730db617dc2cb8cfc9ba720c49298f31105a47346dcd475272219ca678c34f164d323e35c89ad1ca9312e6258f18987b08341304c3b96761dbc5994bef844a002c6c1836f032641c25f3c96f0f612a363b78836944319b42b99382940b49dcac549f9807a00fc31649c3905221624dfc78115a926e63bc891d1a6e38cc7e5854092c71bfc3eb88750e7621162ca8cf08ec7202c259461987aa319a264c51b0c210ad62838ae680cf0d6430c8831105a1bf430c883106b2019c4168615003e1d8c22b82b5108a582c078841b12c61c14264496380ea0b943558d44908b1854033801f06b2115c6ec807500e21aacb6642b5856a019c41886151372223c1ac84571ce618f456284971b46126420d809b01924b4a30cc6150c32419415a472f9dea2d8230cc0670dfa352230ac0670042007c4dc888f0066271c5ec92c12a2e55dc87b42b580ce007c1ac8457196a031497a8dd880cf26e4447876306b2115c15a8d450c2a019c30c872f07160404b058f51083655ac748879f0066126443d81d5108a210c4164845a54220c431a472f9372019c30a8033056a3514447835908ae0f64422872f191e01cc038934710591cbe1ac845705de368c12492a508365d6c3e18023042607440398f5109321ec404d856a80cf1cbc15a8d450fc61f5c22b861513721d8cb0584c900461c0c033823d109e2ffa397c45706b20ad46a289b9071633fc422872f1059185615a8d451372115c4b18ca30fc203f49cd8cff10a21ce430a496392c60ad46a289bf138635144fc87e91407165c30649f9973e03f430749d381fa2e7a4e1c9b9111e281c3b1835908ae214442683892736014c1078da30fba0b1418a829e937f26e44b182b51a8a223c1ac8457254a106c0e889bf07164e6c899858d0b2e19b49298ff9093126fe1ac841b10a21d7e306860f0b2e1d7a4b1c2b51a8a26e41ac845700ea01c417287e327361f0c42888452a36472441642b593721d8c1ac845710da271c70789bf1e6a0b8415a838912c6211488e49bfae2e083c1708963138606ac4df838b0e02211441649c392c6040403b838b1bb2165442796169373115c43c89c31372271e34e80329387115c43b88790b320fdc1ac801f137e287c03b9243018a48b24dfc071035637624dcc45710ee21e42cc83f706b2383c1728f3500ee5c5c0d5820f1bb11d8e1ac845707b649441c4838b006603dc07687c305c201dc3b188770b3221e23b1c35908ae0f6c1c580ed0712494401980f70f86083c4b182e100ee223c3b190371372025c1628b9f0abe1c2c73349b986b205f4ab584991d21258e04a8093012210423b1c35907b60e2c07680f724a200cc41886410ec6025404889c68ec70d6441687630e1604740be84c88f870d6422b89be8c33223c3e1896316721ae430c86771a8a26e44e1807300e23d4407e86cd2ca609224e1c88f0d72450c44149bfa57a4a924dcc35908ae0f649d8948d07164e6c07a80fd0fba490c0be809703a20b14952496388ae223c3e1835913720f644b1838a9373223c3e189b910a22a3450149b9911e23444b1c0f51405186622b888f0d72258c30c8d5092c7223c35c83590bc62cdc418882d1bfe3a6a3e1cb3b00662cd459c86b90a922cca3c7c971114918661ac89cb133a22922a4c67909e3396c261cc3d1e650fde1ac845710ee21e46168ca30fc60684a23823d09910b2e65187352a1102ae3e38f848093119c43b404396921ed45a5401b9f322d5200ccbe708221e3c1658db907ee283451a8043187613c400c89f9009202acace801b0dfa501a055c7711d19012600c84c280731a5400ec7c310c5006600c88830d66007401c8f46808b244c5db403980321c6a00ec019003720ccbc640198e0a010c61d84110f1e13c41e282cb1b720fdc5058d2b174628340028c23146a006c00e80190092))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x467c1c8937d07165664ad296371ea256241ae8c692e5a0a349a282930c8a0fa4ac9408188de21b41e8816717960254230809301ee03b49ce80811946562442f8155051a20a41c482ef2c6e0a5c921874f0a1e19b23a7c7c302fa025c7ea4297a8ea274a146c155012220b41ac814709de147c4e9415590664d140a3c75b2b760c72040c09302ce03dc651958901da4e74048846f10da0f445e5809508c205540408833268a13d42c695b72ce2052431b40818126059c07b8ca32b1203b49ce809107a22f2c2308081071220b4177874f2c6e13d2040c167012603dc651958901da4e7404883590102026404d953f13a502061c1809308c202540b383d1179611bc43680f701da4e740aa828d0102006419c84cd028e0a5a040c46102ce024c04a83d1179611bc43680f7194603b49ce8155051a0d6441481f32b4602044e9428d84ba0a24782801882ab03b404880f707a211dc25f81551a320e2492f93c5105234fc3228ef70eca0a34ad583429def13bc28f90609a7f4d146e38e57068505561e88293070634fc0aa8f810c8934fe1e8814103aa3e0495f446f82ce11841e8846f0efe3d4469f835919f61664a5180770676135c267814703e64f141a1955e9a7f11bc3bf83d108c24bdc1c44bcb90561c1c38496c91a9911be0b3846f05de090c5e587e888df11841e8839101ee33ec2cc807706760a840a384d682cf11841e881671a7e11ba747c75d0b822012237c46f02ce11841e88e8f19f61664a2b94a3034e41942684e8f82ce024c9938cfa88df02540498e8f1dee19342374ef79066059c230809307a233ec2cc932707220e2cad294a310564d140d3876104fe135a747c16708c20f4469fc35d1a9a0e2407882ef00ee2f2e2cc8cfa849f20cc8e24167812a024c1e8824f0c9a059c419846f003e00841ae8d4d105a1d14a3e446f88c20f442378bcb071208d49fa4bcb90660d6c9a2863688df20cc23083d1024207540e484cd05225c3c1c44167812a024c127877f08c20f440b3846f206e1dfc1c583591a7e516c2b7446f81a2582c5e5416782ce093c436809508c2217c04983d108de0e44b05866f2af2143a237c77f05de08d4141808190da217c237866d2c6e15a43d0879b29c60202237cff90a1e1c1441693e706ba006404885690ae5059e04a824f00a61dfc436846101260f4441487512b321d3c1c4955f01a2582c11a8bcb0ce619bc2c6846f2c6e3fe42dd900b00ee29cc0b3424f90da0254230809307a2093c41488332b325df41c480d12c160bbc11a8bcb0ce619bc2c696371ff216ec80580770ad2059e00c816701012f2e7478af316c64a3c5b58bcb05fd3a3e81b856f141634ac4438477196a121c9fe456f9dd63a3a127c46107a2093c2b78fe71dee20ac1ae8c69268a0c7404c8d851e113bde23083d11fce02540498d4d105a582c383924327de53348e2456f8e0a20b45cf886d0ade03c438287d70fba024c1ad8081268a1d6c3cd852109e9395e0ec8f2e8adf1c1469d8b9f08c20f441c8838b2b4a0d641ae8081268a22b43b081f104fe395a127c86d08c20f441278705173e34ec2b78391071656941ac835d010222b40f881af03a205ac266903704fe3e1a2b7c24f0e0a34ec5cf886d07a2067407881a30ade0d6c1ac83830102048cabc86d5206e22b465b81da9d1f506441d48ad8e0a00645f5926c8adf2f3c127c24f08c2024c1e8856f115a386e37e9216915b3ae4415835906ba22b49f6831c915b20ac04c96d31b0a3a3c4e9456f9ea257b43f4424f8b2e16343ee88ad0ade20ac1278c688adf01d4456809b0fba577416287e10b1a024c04a886d07a21ecc2b748ad81261f843ee858d00ea21b43d988ac98d320ac1ad835d18d122b604a83d100a63c54a7382c5003215bc1ac857313a515be2308d4d0712582c10f841b105a51d437790371a7e5684705973528b9025641787810b65024e1e880950336165c2c685992a2e15bc2308389046a024438384f50c1a4d1404989ff105e16ce4478c8481270f442309257012515be04a819b0b2e1664a8b8eb90b1a0f443d9856f083e112c456825b046a1c241c6821d0fca1e7480c9475105a20cc2d948ad8ade112c20f80950336165c75c85990b1a024438384f51dee4d1407d838700a61fb43d994750b651fb61e8882f0f0258ac64245b39a7e568441b8a0d1416308c695886514da2b6c5538b7316da2d94a3592651c3515be04a83d107160e2407a82350ade0242049c7810c95024604880928adf02543838bf7012a066c2cb83d124ae163438385990c1a0e2c07a8389046a13d49a2864a853b568441b419b87a2407c8c99742812b0f44415882906b60d7404a85b3053a066c2b785150b2e1fb4a5180fb07063be22b7c19b012a0a7475c87e48337025414e882906ba0d6c41585b307a228c40cd8eb91ea222b43f494a305de03ec2b748ad8b1a16647a3456f915a1fa20cdc3d10a2a165c7a887e929460bbc07d8ef8812b0d6441483d10efe02542cb91f70ade066c7a894a3211603ec304968913a740dca65419b93a6066a2b7c77f0b2e146c3f292af1582066c3a680fb00a6557a04ac77f0f020d741ad8829105615bc03a858d0b32184c07d838300a63d1c3f287532e5a5154049c095012600623a9c77f0fca0f443a9874b052e0ce48c54f4786ba0d6c415888909ea) (ReplayFast.packedGroup 6 0x40dc6ff4499883610540e8849888ff00cc70d847f2ec514362c5902a88ff00cc70d90372ece00cc33b8e1b206e11fc4e58ed71aa111fe01990371c3659644ce8347006619dc70d8e210d523d9c81b886d08fe2cf44cf865b0dde151c3d487f11ca111fe1f780330cee3d9c81b83a918be57248bf8e23195626741a3899f2422196c27085750b3e273472c89b108fe27e430e81610a1a149c4c9459fac861b940b0859f13253be676b8b329def2da476b8b3c91f73d4443b450d933a267c90884e102c223ec4bb88a124561432710c0330d523de41f18e9b1c42386c0338677110e5d4c2408b33161e2b94bc98e5a9d3700cc70d97629c4300cc7108e958d722d4a738c5d51dc5388601986a91c36019c33b86b9206e2c5c36286c316720ea41a39753168e2ce454b8acb14ba175471083e315da03840f6911b1dc6339c21a89d50a0659a2710cb47167220c442c8f6f0c825dc457685072bed386e01982650d51386695c888f1ce136de20b945f034201da6c6c0f3012135e695c84169a7f114420a4cf3868e3a52672c6c52d1d31be96e8bd9012131566798db697c71bf46ae873d0b2e4a125ebd56f03ed2a46160956c94df19f44e9d1fd1f090b9e173809726350c860e481ae84bf006412f82bd10060c82317d38f0c5e46024a4c73d0e76091428b8076928b1fcc57848ada6e600623abc5c30db11d4e17782488b973614b4e45498efe386a237c76916cd0b4e382809b100238620afc15d0e0a20bc3c0815f27620a4c1ff8fc305a50ffe382858d20563bf2169c15d02be4ec41e88781105e216c382809305a6165c1ff835d012213d4298864687ff1f6403a807327621c146ec8d4902010c5e5a98309a1862c92169c15d02be4ec4149808101260f446c682d30712411417787ee85a70344b998781105e5b6c3d9835d201e0e0c08087f100e21fbc75c84f700a60a8419182d30c06269c4d28ecf14460c248518818861336dc710881885a72d4c5ad94ff053314e44a48818852720bc3c096db0e0a020404980331a9220b404888ad0ad215cc2cc93271b19057e0ae87050102024c3d9845f23262b34225904d0b1a057c225841f05260a6416686b915210b3635c8b6685335ccc14c8865144e2744753974085332d3c5b98b6d0a922d6a149d0372c9e219451189b126a10576382808101261ecc0b3904d008e107c8c98acd089616340ae882f0f025a5c1499037149e1fc43ad8523110e51ac4328a231e423a9cb7342938e0a057e28f8bf682bb011c8c9858d08962b3420f80930102059c82687b302ba147c0af428da2a629820afc7b30526057c14c947505190a66ad08b7916e65d545f1829d103e2f5a0afc7b305265684068828d16f22d3c5b9829d141a28d40af428d8f660a4cad08865144626a4669829d16e22d340afd145043e52520aec44b232615c420f836504c60a3401582932b420a6414e8a0d142628d461189531d9e219456d8aa7169e2dcc5b697551662363c8a285dd2902208437986f5290e0b3416983f907fe205440e815d02be0c242e58b9285332de45b585dd08dd0a3620f8299052617745b5828d16d90a66ad0875317c60a345ac429396b22d6c146c9450539011e1e8828d01da011c048835b25c9011e023828d01a2024c0408167209a562438287b30a6213bc14c82ef0706579418b8bcf105e1ec4149857328ea1d3e15f953e8527087c1498f670eae1d3c09947579ece0a4c3a78ac3151e29545ac8b53164a41dc14e43178e0a1d5c4164299808e14bc27785310102059c82683d1062e1fc4401874b0eb2006414c833b2bca15cc527431787a22f2c023828d0e0a274c3ae831707111d4e3a78be2862f13bc29780230e0a02041e883590f6229bc80783170ea60ce462a49d3808e13bc011825d18de0d64807474f88de568441b8d0f141a317c6678ce4808f0a3407680930102059c82695890e0a0f443a7880113a62f2c3b2825b008e1594b9683888e9f0a3407680930102059c82695890e0a0f443a789d317961d6c3b2878104ba0a2400c81f32875339679c8b6697c72de45ad97551a1d2f2e414838893a70bbc11a87ef0122163427a474f851a03b4049808102ce4134ac4870507a21fc43cd880300321d3c41484f5071208d4048474f8e0a0f443a783892e5a51523a7c1f30e0a0f4477f829185225352147c49308290a3638283d10722566414681f3051e0a0c24dc80107d3200c00c428f851a07cc0ee83d10102059ca51858d0722087c826919f2bca569404987b3051e026c400852f0a6616fc8c5809119ca37648d29733052656846bc428fab4a0f44acc801907d20ce4b6d94f4851b0f440408167294616341c8904d233e5794acc8705051a0ce4148827f051e1d743b085c1029a055c3f88019297e18a452742838eb60a0c3b2446f96e239547228b4c87d31c1418b84b500310a361e884cd2b4a0a341c54317a1020c5c14bc49300310a4e5bc8b4f16e62d6cac6883717c64512146c4770e0a0d6484096b883032db43638b6482cf01cc038845f01ee4df43f7408187a211840b38bcb01021f745cf87df03ea3a6c07b84a3072256941ac835d01220a3443681af0526133494881d1093606042b484b485270ce4148828f115a073c0a6428d89ae134419c8291051e4314456408187a2059c5e5809508c2024c237886d0102)) (q (ReplayFast.packedGroup 6 0x1b6c802847c8cd7271c0198f9d10f2190c22d866b1ebd391e1f18f789bef2d845788e472b8d318e9558f350fc648c2273c4e716662ce4bbb8b3a89cf358c27386770cf25cd45a38b1716065d4c28383a9068e08ac1989309083e37dc43e89f52181139e6b1976f2d164bdc2738ed7162d139e2738ed7168d139e1158331237e10d42838df709ce3b5c63189f50056036c54b8acb2e762542134c48106620eac1a38617086e41c445391bf145630c44428969043e00fc13487f119f224f472c916d23c20dc464f905701b62d5245bc347077a22da8dfc34709024c22838c3bd173210dcb9c8a22a0c33a5444150078ff60b5a784cd910bf20ad45774ec995c22b545714e498e8e55fc724970316ed392672493ba9b53494458c497d92fa2d0a6b5c77d19431f5c173883122de32846b5863d10b634841bd82112da254f44688f989ad71bfc3eb873b22de5904a028067237d328637f87d70e7645bc28a851309d6590403390709793081c6d44a11ac4e584458742e7958a20c437e82e724ba28449b4809094230b9c0338ac510621e0c23f86fd2d2e008c2988feb2d8e1d6437e90610fae144c6b58bc90b351d66a76880501323c22173c6fd106242043c19697158a0b9c84196c714225904a76863b0eb2390404847599e12026418e42e7958a20c43c196970dfa14c45ff821f04861d642998edd00a60b9c1d387471da659043f88ca12b9a3b2472e95ea9d932b84b1e8ae299431fc4650936f167932864a08cdb232a00144b389d10e8e38ac55b8a8316462b8c0f690068e8f2cd45898b2508421d1c6508f168eb32b1437e87830a622ffc121821f26d202442999697106209443ac828114623f5c31291c1106220b492e8345019a3b249b9938318be00149c88e9529a14e469c88dd115da33cc58b539196522c94571908f16194e0e4a396271b9d4dce9a88b20a6df37fca6186b900662ce29a8d12b173543461ae934521c9153e3bc89850baa30c4868454d8a9e15329a3c53509de008c8078ff0a65f149c29e531b91de04e2988ccbb16b94be631886372d12075c88a8610a5ef3b5c58152d396ce2d1c5818b1715da1b8c5a952c19dae2ca295fcb2d160e3ac457852bd8456275a950cb3908f62ca2067c0cf01214a4e339866f0b7615b43838ef0a5235c7c5925171a2e22c6246ec52311b94a3e1ec838a908b211443a4eb38d8e3aca936c35908ae33fc20d80c5033a1f0a928cb11155a2c4a8efd1df13e948b628a87409b6f16645668db6998348146608d0086d70dac2ff42b5856a2ba290fcb2b16464c8c57c51fd95f2380c58350b9969642e477a50dd8fae1bfc0138d9921b94396872875aa0eb0d6c83a41e38dce078c37251dd90f25a1443b48fb88d223ea8e0c98720c1411635f8b149d6304441db8eb11c492e968228ba4a3530f8451851678a46459a8d2c6fd07b2090cb9182a105d6469218cc8312c510a4e1ea80330dfa5a64029918b04865c8c75c94e705262ffc8b6940529da0c6440251a584864a4a8c6c53126dd462e01187032c39459e3f890829e8b5864b698f44a29f1bf41219723194621bca84514386b644ce1ae8090a25353fc9244ccd999a20fa86ed77b10f900261fb87d720ba30b400481ad21b903c60788090a2171f8cb9250e18dfa42c4bbf85190a5e4fb2862d60b071527ae3bc89eaa147170c36d5081911e3262723ce4705fd41d61ac835d214e13ac0484cf583460c4626884d706220cf25d2c6ff0fae30b443a81ad00ee0bb45d28cf4a0e31bfc3d79619145e116c23f88d8a0c31c143be964122de1f5c033845b0e7621f4a02847f237d41163ee887517d216545e950158efa5aea805c36101213f56011870921113e6637f873b0e7a58645178f939e8a16f43d54f878dfe42fc69090b106c214540484e5fa9ee42c2074c139027602cc0744c898b821d8484493ed2d810aee3be82bb18651c766c58a0d000a317c07083c70ed21f2c38e8d0f1912208c72f471d81c20f1c6c1871d28e60ddc0cb92789edf1bd412b404592d2288c7ed92fd00893d1e58b8b0f1db22c5227fc89d09fe2eda797c35908353c163d585bd0f5d131e40084c69dff1eac3d8858d0ad53bf6139841684eb0cc43b6827482a7190c1ed80fb02a53bee41885331b0a48a274dcac12a8649dc9294e218da21b4c312931b28b2006270dc4772e8d1876af68048811727344e589a518465d5c0458d54859b11fc01983ef1c3612741ef8db3059a1e0c6b388cd148a2acc58b8b1f16222b842ee86b91cb627344e589a5184617f497c88631aaa037c93f42cd88fe36cc1ef849d00660fbc1668b47169e2c445a485dd06b2112c055838b144603444d29756859b0b3430e8e5b0bba27344e589a51846267477d8f33183e4be44318d550cba2b3cba542cd8d720b3270dc8310066386c68586b9162e019c1ec88951ede0b365a38d690599386e58780670d530f6444a8f788c3b35a45b3447f80661aa40338e1b0c3a3a6c01986a91c4221b470d80670cee11fc77e9767006619dc35480671c3638844368e9b08fe3bf42ee8eff1b22342c5724eff98be272c72d897c9dfb1ae459c8aed01c21e0477e860309ee25f4785907d16cd3bf662f89cb1ce22d1a23fc47f1aa30f8c320905093273b5c59a447f80661aa470d806708fe187658b859f9dae2c3a23fc47f0066) (ReplayFast.packedGroup 6 0x87c01980c901862cb45958b3129821bc45f88b228187041400f835d098237640618b8501924f3c32394dd0b6a288c4318b9b0fe64dfa2dac033090e532c5cd86b32d4249142918bea8983032441787811c2a22541ae8157279e0f64019841f070e131402994dd053e21941288a23143a26a472c8c3909822cb48378b2489833d4c7ac8159190d11c6a6586bf02f72d8485e8b2682af041406483d900664ebc1c681a908e2014c3f6410587b220bc3c08e15019208fc082835d275e0ba4b5e410580e201d408094a31129032608280c9178e055c0bd866b08ce130411f83d9275e0e441ae9326898304140648bc702f619ac26081570d4620bc01985b5210a1d5430e863523022264b67461d88ce214c426861c8b6b041401984c1210a05ec335882f0b6a271e41587e986b643422dac105105e20b4377817b0982055c01985b48eab1304a6c417b81921a843518bc7020a20bc019877d0dfa1f8c39d967f105a05ec6c2831d09d235920bdc75509d205ec18e4755864a024406686748cd713040ab8105006657e43358b2d11122c92335c755098203240ab8105006657e433b866b0fd22224a7f8ae922ba456c77148898fe602a4afa47e995e22d5c6ac8b1a8eab0414260912b2c6119aea31847b0fe658c2260c15701921a845e38d57111e316c17584c107aa055c4478105119e514c01987e88983135c26781cb1c79055e06486a1178e041441780330cd6055ca298d57111e50845188c6718b61ecc1758e470ece135c0a4919f0981055e33580c9178e055c2338755105658843d3475581922f1c0ab8467020a20bc3358fe7105a3524634888928461d54320934523021994b9648898efa442a423cb4516be537c5b04157820a00cc0ab8d51210919ae082803307c20f8c1ed8157a906504a064c0c9020a00cc4238d5102ae1df437e89032d3257445ff82110a31055e08280330192211ca10815702b7520c77a4157819204144238d511ac601540199421290619044178b3d165a2dbc5838b571696213c1d88e010a0e455ca5e87f90ff628d462f895307b619ac0ad85ff01a249cc0ab415b965a29945698a9f103e177c2f0871f0e461ecc3e587c9044621f4450841f02b64092423c1050192211c7238033111e4212427d707069e2c9459594df1645211e08280330eaa514c6ab888f1ac61ecc67d84c08eab0414019908485db3bd4a3840c9820a271c5ec8b8507b21e04064884f00660bb4444882f004231a46a486ef00a6191c9b98e210cda19bc31d8547018a148c3aa928f053e107c1919483108e006cb50962e908f4f5c4238beb12d20ecc2554beb9e423bd42db4bd985da213c44489c71a92041401986ef0b6b16d4a418bd91f562fac59d912d1c012fae4238beb29be2c1a5f5c5071dea4c8c59e4bd99dea2d2a064c2ed109e0324a6c866e970b20bc93549c7909e519c427810500660bb4010882f138e15b42dd85b90cde032431d81050066520ca7e91ae938f1634b56488985da041441780330dfa352441680cd0ce619bc94990f700e64052427c1050066514c44788cf19f61fa613585b5965a2c945718b2b15f2336459144c19da609ac26042ed820a0bb42da87e900461e9c3be882f105a08445ff47e98efa1e9c41780910ae619b42e58d850a621b6a2dac2ed0b6a3d44796887c8f4f1c1c38480908cd701cc7a8952e8b6b0bb4082882f0066147c2da911d012116d617685b48c2b520c61545b5820a00cc28f93a888d702bc2da866c86c30f645c242ed820a20bc17681470aba02441b0887d0066355c7a08c6927510bb61b08875109e04143be878110fa355c41782ed2a5e11a42ae810118d25bfc4164361820a20bc2c681470f021df43f48f5105e221e442795ed111e0bb608280332979051e0a393dd24f60c9210bc5311fd5051e2de88052b96025cb518bea820b1a741b090f1042e546c92992ad0c862134421947505da21f40a38ca30fc603f407991911ff253b408241478d3a0d8410b92ad28ea0bb443e858d2a36190c0a3827308d63e720a3c2172a36190c1b090f1109a1a74176887d255a51d42c687e905de21444219517250a3f9c0a342ed842e546c321869d06c24ab4a3a90f1109a223c43782ed0e861854a8b952f070215749d480908c2b1a74a3a82731f3a3d04235d1312b350bb60d482ed070e11aa10bc36121e21a74845937511a23cc44268843042e1a741b091cd0cda43c444794d8872f246c5b042178d3a145428b86fd211259f4416821702de22221b0c69d1b660d8459e8397188e2cda1cbc69d1b660d8459e8615161e2b1431e92531e622bec33580d101f2271c59d822b184e47ca1b0c69d1b6618541b08b1b17b2190c30688d101a203e44e38b6f0f4e20c45628b07077a08ac9d98347072e455a3d3c69d17b2190c306937502ee23440778361105e5b743d38091282a13a47fc94f90b952f661b0869d1b661854335863d16c21afca0f466b8d3a56121b0c66b0c2a1a745ec863d0c86210c7af92ad234e09cc7fc91310db640141b080ff216e3e74038841900d20b121b0c69d003e0d827cec0ff216e570a7afc66b17b2210c426863d0d3a4dd40b8817902ee271c8e6866d1ff21b6ca7685bf2dba3fac0484bd98d3a1834b6e902c938f145c65192b6828f024438392ad028e13bc6dc436182f20d845ec91311ff2))) (q (q (ReplayFast.packedGroup 6 0x5c43d98b130c4e221c23b888910ca288c66988830fe21ec415f84771b162ba419e8b3507823f3a19ed2b9026607d419e84d2911305c420f843708322cd415f81330ce60cf40d384d28c4f15a43d08a07196e1072265c5bf209a05c43ed84ca80a310ac3eb85bf209a05c43ed8b7900a22d6c265d2770ce644c42b487a1140e107420d938d1a42076465686270db5014656d8aa7163e29b4359818300a20ebc41d8a0d1416285450b80051746274445a8e8315a219dc34584cb090210cc7928c3121ea34445c744cb95b629b41f781831682222416c84ca91132c7c1d783472d4e0dcc068888895a30d1c37386e517ca1734883843305b233cc48240518d662b6c5538a6d03060d1c1d78051094e20ec5a08af5141a282c50a8005174627441b88e8301a2222433b86e70dca2f942e6890480a30f0441d8a17116a282c5d18a0d000a12041a380511d06447c61884ad111a07fc0f291108b7f41340b885bf152206b433745bfa09a05c462b8a070fb61f5c6378ad101222b340d58d60885741340b887db17b21e8433a87db17b21e7482681710fb248541ac956b10f6006421596790b7e359ca238c3d0e6a1ab25ecc6ff1fbe5502215c6ff08561f640fc953495a331bc2b38675034205e403b8ad101212e562ed8c3694b7176c760883a940f0d7c80547c383563cd434e80f505c21f0a2f8c81f10c617c438f49ef8b32134426781a705d601da480d33f26d516862468bbd111507be86b8e230dce1b9460881ef0b424164480497d9d063842479c6fd0efe0204920488983ea4982409c18f032e1b9a1aec0932e4509b62c4967c82a703e434f860e824f03ec1ed864300aa496c74581530392204c427812704da0d7428b92572c1a0e32427d0d51901204e0a983db0c863a2c0e491e926b6049a3f6d1cd15823d243d447bdac26447a3d3c75908b22f1479a88748eb321e43538a1e8eab190c064869d11a203e4abe4747868e08ac479466b905e30ccb24877d0dfa190c61a90e12122322230ec82f25e516d632083e1105e216c08d8dc318ce051c9a996dd224e4d144f7938f272e5e0c6c080252f021f9228fccf706dd046e3d3874502364e3a262cca1019111c6298862e8807008c298977e867f1fc475d433590621904b59814701fe329cb6d801885d31edc6eb423f81f649d20e3c1eb0dd504161ef889481ff047c064882f0f020d84238863d00a603fc70a83d91e2a4f3c3f2889529ce071c150821f047e49dc082841f08960e1c30984f7294e0cd417495fc866b577c126d1a30e4d0416082835d1d8d04160aa823f24ee0244082824d0c2613a433694ed0505093693b80fd0c1201dc5ca80af2d95071e19d84c524ee0554747827f071239cc1c88c69020a36e20aac82b1d8e1e9a07fc82f0f02047c238863d06c2014c07f83df0202096c128849d04c6071c150821f049a0b2431e80c9279e4e9c18981552bbe0ba63b5968282ab18f40aa87f3066a1c6c5af41558c7a2b4c5328af116c20ba435f81110e363e3c31687fb10c63d740aa869117690cd63f991f117aa28d451289f31bfe218c36e8812838f047c238863d105e1e041b0805301fe0f7c080825b04a2233ca73832306761314162863d0626071c174c3ad05d10c4e8a6871b1629071e93b863d01924f3c0e382e995e2311c8cc41c7868e05541ce862d090e0444a218b611b8a37fc04886b31f4905564a58ecf2d0617544a888190ed644b2080cfd52e5d03fe08f836108e218f43c0882f0192100c3ea8fd500a64f3c174829b043e282491a824d00e203fc41581c709323b4c080815505db2cdc895871a81ff1f543ae90890ec21fc401084e901fe184c33b93cf10c6288c4d488852d06220c9d993ab0ed647c20e3c09b10561c1caf88535038d0ba6174833f01360c4c9e6904e85d3281c19a82e91d1e20ac24c95f105d9100e238811f06c2094431e9657019218f43ea8a110a3e20d41a3863908062a1c55d8b3d15ca2cdc35f8f8f1e9a1f12201c63d019237544a38e59184610dc4328d0b0902100c3de93aa8a3f18f4675947882af055c33a93f9269113063c0973e88e31e04417885520a20f7c064889486c3190c0bac3e320a1051e320811d14b5047e0618d51019200cca6e95df279e047c3789159180a2d5a08fc84f1f563abc4234107966a2c94b508e0082032c3c8a68f1c8187040406180c9279e00ccafc9465080a2894767897d0baa1dac40996a1229a2514036912a820304043c083df02ea051c1b096bd07be008400f80c30f0200cc064824d00ea01c4395856d020e147c02994e7023e00621b0c17507be040400f80c30f02032436885332816014c15095b9049905d61ef8101003e030c3c0882f0066032419c8ed308e205d402994dd00324cc4b9786d10c76502c12881090cde19dca258a23135239641d28f592de657620bac6d302af008404c817482ab2e5c21b96271be90406080814700461e9c3c0882f268a085cb638758828f00cc23841018f4e02440648781105e577412d875d100a0c4c3f880c30066014ca6e829f05360e9c1ef821f0e8e3924afc888926fd030e3c08b8501861e9c080889f0c8d0406061810102aa19d2080c781105e051c08280730202055a0aac0c32c16055c01187a7170a1e040648e0702aa191a0abc82f18d20d8404841058aba051a061c35d02ae) (ReplayFast.packedGroup 6 0x584042855294b720ec5068c230d2a548c52d4d918f9610cc11692371741362e2428f4a89071fec24188849ac30f045c38c831731355e73a88629a931b141bc86e6975f1b145d74d118a0e212a67dc34d01b60dca67bc81f104643b266ec505164513fe86d87210e3e089427f4cd98eda0cc46d386bd1e763cac6898e9899ab1c1c38493ee997341344a44c879cee255e4ab94e098ff165c3f54c6981264902633c1d7267130ae8c480ee83cf0f240f347bd87521ef212fc85f04bd309e1a38cd4880b217c2024c11875246fa14ec835053930163b4904097e7450caf0431b82e60c6a5f5cf11140d05be1ad816e97b338646d941799d12281a07acef30191024607a809082db05b4048417382e60242075c0eb012103be077809081db03b4048410382f20242066c0cd0121031e06380908197032c04840c5818a0242058c0b101210086010810282fb00840be41238042048a00fc01f02052df600f817c8243007c090497f961625fc5a74ad195ea2c2c66e8b4e944333ac5108b389483281c6904a3d962e2b545944a219ca22cda313cef117fd14de7b0895088572d040f68af487e72ea47148b3286c73904091421d9fc62b941db8afa82df08f410e415d9d7e3fc4048414d96622d945858eb115e904160ae80f300a21f6c82686ff02de20bc3be81051d7e2f9c1b1815f07aa370c94080910ad2542c510864700aa3fb436d81cd035605321b1c7db00a203cc0ae882f020a1df40b787d7112a19acb02425f84be530219ec47709a1097e9719394820b1bfc19e810482bb097c07980510fb605bca3480f300a21f6c82687b30dfe0d8c0ae8fcf0736107c5929277067a53a48d9816f2aea51545f38cb882bb52a41dd83b515c60574590436386c60eec1dc83b501e601443ed83f3240a3a9c0b7955687e7121c3d98a0d1416308c5d1886523c63a9c618841f07e610ac672803d007e3d62215cabb1556011c55743f3949a28f40238a4086c71ecc028883b141a308c431867714162e8c7e7841f01e61f6c82686ff069e121c7538b9b1e3230c41ce86b3177a00f412892dd06c653a48d9816f2aea42221b1c39b14aa2b0c672425f81e61f5c02887db16623a9c9d6816f8dfe05bc2b4950b0a6253c46c084b482df1bfc4198105905a1b5c89940f38fae0144079825f16f24f0c5be8b1e81e71bfc08287db00a20cf493b904d105e1df44168be722060d8c0b780f3284e183c9c28beb0db5097e0828051209a060c3d9825f0252054c31f83f304c610aca3485371a5e4b1229bd2c91a5e2c52215ca49156e2cbc5868b23164e0ebc3ba92050d7e1c6c7e78a131cc21fec21b843d1d9e1a44b3943f3a79209ac961842b15062c8c35f871b093a33043fc87fb0c4d097e028904d03061ecc12f93c904d6406c5248ab715062c3457c8a951f9e283421e8c2310c626b464e92ef0d222ee212fc7db020a49dc02887d90fae1bfc957825f220608dc12d8903043a1e8432593b484bf1f6c0288105067a49dc82686ff0a6e02440b780f3284e183c325929d10664954b4e41058fae01443d98ad104be04145bc8b2f163a2d641f98af2820b1bfc3d987d700a2097c3be810505ed297e3468d9085ef4f0c13594391d9253045868def01c2288c098c9a5127a180c8b98cf2820b1ecc3eb805104be1bfc3ed877d105e2f9c327904d03065b6c208816b020a191c9b4882d0da60d14a8586750cde2ffc048879b0cee069c10f80cb2032076c128847702622d6c58f8af52d4e0eb463f413190c6289c4e89553143a30e45128ecf144639644d2839d074a00f40988ae115c62b9c17b8ae882630eb40988a5e820b41440828c3287e703841d6886884bf0fcc568805127920fcc3eb80510fb61bfc417877d17b22f9c5f984111f5a413c25a825f0ad214625f3c56710022f9c2e04bd9828e4f0c96186bf04d650e4a608b23147245021f9cad10fae01443d98bd907e62de419a964e97d741340b58e8d0cde1e6c94e90828a6f159c16943f38f661f5c0289547144e2744094904d030614dc5ac8b25151e0cd47238b51112a53fc26f91e30d7e4b3c24e83f28a6f1ecc3eb80512a8e289c4e88a1d187228947678a23134a04a4327904d030614dc5518ad7165e2d3417bc68d0baa396c8bf86ed0d8a1b0c5f587fb0912206417b94e097d72e3c48288f908f6058c9fd45378d1a1ecc3eb80512a8e289c4e88a23134a04a437f870f066a20bc7238895093a20b41a28beb168a3b6c70985371d5d2fae51389d100a241340c185d51cb6384c37686c50d862a4c59391e312092f6658f8b1d16260cd46f7868d208a59345884ad18fae1ecc5688b1f162637bc5118cd3240a2c42568c7d700a22b449e18b7d966251ac1d78ea710764eb450588331746221481a87f104a24d5a568c0510f662b4459283af07352b463eb87b300a2551c5118cd32592222641b880d8eea53ba2dfcfb923c9134e52a92db1955132e0b78090885740eca3b8fce867b15a428a8a0480a30144265803280a316fc35987b300a2132c19e8b591bde1a3451389d123790cf62df86b3110e413421587d7112201440b887b308ee0cf420f84190f4219cc33b8f1f074e27bc5be433d8dfe1f6482687db085616fc35987d711220144265833d0f6621945118a2719a6274426988828c4f0de448244d38d1a20dc40686e4867b)) (q (ReplayFast.packedGroup 6 0x25e61b68b2100de2c9441783df0f0228c4598867d16521e041ef836100a6539c417973f164e229c049871b0fe21fcc596870518fa4d1c3ad48a7964e1c6c252c82f0fe21fcc59687050eb61d74291825113ed0db6591806f164a175419a88a706da0d8432184a51c222ff4b4987f3165a1c142ea8af91d321ecc3fd87f1105e292455b8a831c0e2e3c5958bb70efa370c76e873d05920f6c1068246894b01bc592836d06c22be419889d5116a12921b6c8a700de2c9419a8ae306da232e3c0973f28690db62ea8a49156e2a0c57c8bfd2d263a6402587fb06da27544c68e110a86381c4bc8fa886db0f24025833103da23d449088b50276330c519931f06da218425d48a780de2c9419a85d50cee292455b8a8313ea27ec4fe8f2113a222d47088c93094a2b8c0f686eb0d661ae435f8b29164e18f492988cb245213dc5c2852317fa14f2252c06f164a0d8457c8643093a19dca41812707623b5c586941109562ca4453841f02a655f459843358ff21b0c792406f94922adc54185ef0cf21a2c347868d29822ca406480f516422c8c2ea8df5165601bc4ed89e3146a26a44e889f30ed612945938e111c0e466c3fc81ed2d260cd45714e118d8a598a703c76b0baa324cac0881d0ff6381a252c76b1a56175435f92cf21ae1294375965b0ff60794703cf2b1a2537d63be964094d72c844178a49156e2a0c6c58483298649945c787f114d601124dcc3c900961bf448e89b9212e330a6ecc21f19e537165248ab715062c84a4187bc9b7318f47bb4d9d8e020242671c7592e624172607cebb16512f9e321885a95b3089467b922a93471a74a0e48bb8f66175445d8ae31dc62c8407a8b311cea1edc37e877d165a59b4b0d873a917720c40a38641213a14cc8c042d38b620b4a235c5d5175220742d182d385fa3caa117c76b0a0e1f2c197884b13e62542037cb2916622c8c595876b14922adc0378b0d045e2cbc2359145045a1a2c6718b2b161a2c8c3b5846b228a08b433b8a49156e1a2c87a82d288d719dc5958a49156e1f243e5868f21ea344c169c8bb17cd08be0378b0d16462cac3b5850714922adc541822f05a6207c41190df0be61c7c689819727a90b4e591829d142634dc0378b0d16561dac2838a4915065204687949f01b60b4c87e871f228a4a5c11688b9181e01342e8854485a72cac3e487cb181d01be33b8b292de62cc42f7806f0f66210428e846a80df5bcc5988b290cee2c8c595876b0a0e17bc38f9145103e087c0378b2f105e367401188411fe215a496e87df2b120b4c2b986db0a625cb2037c81f2de62cc45948b2316561dac2838a49156e2a0c14e94811a1e284c50580d11a6e34ac56c806f134536768a185ef0a3a41fc5918b2b0a0e11ac5cf886f071e034407b8d0f15c62cbc07a93af243e2c825f3c82f2de61c145918b2b0ed6141c5248a83161a36743d987df21fa1c7c57c92970f025b6c5f3909d105a15cc88185690161367658680f516465bcc595876b0a0e2924541887d083e3674391881f10424a5c06d91ed06e9367620f8b0d105e1c145908b230baa2cac3b5850714922adc54193f304565b6c41683451276520c3d5911b0fe2013453e951c981f2c8c55b8a490baa2ca45db88bb1b3619dcb798b3116561dac28385ef150608bc41b90df1426282c6878d371a56268c2a28c0f0e3e1ecc420851d08d62c34115955c88d754bcaf9856108d52b663b585ef0ae21f247dd90690a4245142918a73043e2aa68a1838e80df2c8c595876b0f960dfc8a28af9043e01ba4d1c6f31b3625ec94b8e1f193a02cc460852a86ff1dac3e58229228901be59586ef1646141cb79837f053a285c45a8a0b1a562e8c5098ecf1b3a01bc4d1437fa0fe417459486770bba3b12117cb2b16461dac37a8c0f04462be41128b0d0bde141c38f8e7516620dfc3d98dc500df17bc59196f316561dac2838dd516462b8c14e8a13106a5bcc595876b0a0e292455b8ec3290219dc0378c0f0e3e54ac3d987cb2a5e21f44648461121a2c841e6807506ca1c144198aa9045e07f4853882d0abe450a554c26300961e144dc406f95c62c8c595876b0a0e343c06a80d11d8619dca4085ef053a285c45a88352de60d945248ab715061bbc37a86f3252e344c8a2821f155211848348b210ae20f3456c9487290601ba554c83310fa0e441c79589228614c4b96879b1b11268e571876b0bde36e41b2826314922adc5418b27277e343c06a8dc50f66020438f91451642208437a929721b60f34483822f27fa01bc4d192d515513716571876b0bde4efc68780d5164e4bfc33b948106ca098c5248ab72a5e21f42b884611b8a303ca4b82031bb537165718b21079a292455b8a83252e366c689832f248d0dfe5928b23240a283451a96f304c60d943ba8db918be308c6e28b310e0a2cac5248ab715060dfc59393bf25fe5204687867701a241746ce821f046a4b648a287b31a265114a9792970abe02c21bfc70516562c945918db910663754761837f0cee41726eac8330e0a2cac592881f0bba20b438f8b2922861ecc2b485311082508cb96437f9d86343c33b80d11b3a087c8a287b3105a0dfc43e4d9d87ae36741c8835b228621bc83484670abe429a6e2cb2b14922adcaa78e750e3e451400988650dea0b640c994869b7313dc2839720810b177432e865b001a) (q (ReplayFast.packedGroup 6 0x1b8c7858af9134a0f7c5118a311aae2cc218cc011164a01bc41785b32c1e2cc214fc26d105e2c8c2ea8319166216cc8408403053d0c6613686fd002220bc18c83670eb61fc41bd8293181d0dee37e882f06ce1d6c3f8826d06320f7c0a38b230baa2b8c0088b2500de2c3476980e1075a2214b3d8477083e189c10f829119e613344a081dd1d410d9e1368319028e014c1ef94e720a2217c59186fd15c60044592806f0a6218945ff821f04862c3476983ad19e6275c4a0893d1652274451188bb2a8d0c661368147164617540088b2515c612740378a49156e2be42018bfd00960a7c1b2918b2efe148c2a189851a6e308c4e7891310ce218c37681e924fd0a7e37e801117fe087c0a38ae316462be40258bfd164a20bc586851919e6083449f87611a6e438a136c26d16620a7c1b383190dfa004441794c30fe23b748b6977506f620b21b3c011164a01bc595960f16450a7e0088b25028e2b8c593944304da2cc459083b3290629aa136cb21286a051c1368b2115c601bc5918e7113aa22d44e689a500222c94a418ef522c22cb457c8d6b07b22cac8928b0c84db051c5718b21076601bc417948303da2c8c0298e71139a275472c88b51dea45842588b2d15f20c8c382882d254e0a7a0a3c147161a5a641ed8b271646581c2ea882f00222c940378a3116623cfc7098b2b0373272c37e8a38828f20bc0dc8b31235209b40dc8b31105e520c6a88b2106ca0044592806f16462ff4a09870519422cac2838ed71652051c653909d2d3a200c7d685230f565b9c3d98ede84db0044592806f164e2c8c13685d51656141c7118c5f0a9509b60088b2103722cc4b2080c9258106e61a3836500222c940378a49156e2a0c1368b2b1cea229c590947707522e64838886b0a3e288c5128c2301b606e41128e591d9e25749df83670e22436c96a891104ae37124aecb2107520d1c41786412906455a453c26d16560f840088b2500de23345918f3f164d09b60088b2500de1bf413683e1164623342ea8b270bef28e42a5c9cb1c2509b637e834706ca0044592806f164251dc1d488670a3e288c10f89a50e7e13dc13686411c462c9a136c06f164220bc5248ab715065acc45b8af881bb39c44dc89ce80230374590826d15c60044586806f14922adc541854b16624b4480189dd21b22c9a2a5c54b01ba2c8456294348a9709b45718011161a037459083bf0bed03761368ae300222c34037849d114e217c44780f5208e233c5948b2d16462ff457c804b078625e459593f323e6276c4f289711242250c13c827d065a2c341e18a49156e2a0c769825306de0dcc06e80d3088e25644b0895d19a22ecc46485e90a96325a4bcc26d15c6004458688a7111e233c57c83c301ea2ca4417877d0dfa234c7698b271912510c7f782fe914f09b400889790efa27dc1ef8db9114d27de4bc8b31164617541368ae315f2012c5fe86fd0efa0044037882f114e18f42018efb0c5e148c2a189851a6e308c4e788631cb61ecc359873d105a335c10880ca92f309b4008897907be1e04828863d114d25e6595801115f24fcc769876d04da2b8c0088b0d07862cc43e3806f14922adc54188630a3e288c21e843f135224f4393872106e6034c94b8cdd1b3509b6591836115f2004458683ab1da6190c037882f14922adc541826d20be0f844478dc317fa2cc459593f31cea17546eb8d570a3e1fe43fd8a23087a10fc4d48e5921fa327caad426d86c22be40088b0d00de292455b8a83164209b445b8b3084db2c84321836100221204a08870512f21df48b787d71f32586439d869d02a609b24bcc36115f20cc40088b0d27e6304420f87552581004600888cb86c2049a008c01107aa2c841ec83a70bef2b8c0f68af900de0cc45918bfd009639c44e689d511de33e445a81391a2a38ca008cae31646232c7bc8af900223de457c882f10b218f4593861d076e1afc2fb90472995232e59185d515c601bc41788cb15f21e045c2863d164e384c35f89cd13624074a65871b0a461c146df48cb95c60edc1318b230baa01bc4178011111e17dc3be86fd1b724a048728b270a46384c35f934080230edc3bc85d514922a0c59094831236458419a801112d117de591804b0ef217540378ab715062cc473a8d571bae288c5138c230ff623bc4e8937b2e820e6670988810a9d0db6321932a80df0e641b6867b165201bc5928691166243c42fb886f0eaa0324082870501ea2c8433b891b1ba62c9a2fbc06f164a20bc1cc836d0d222cc433d8b2901921c1407a8b210b0615c433b887d2a5e107c586948311962be41988add14562cac128877d094b328464443998cee20bc0c186930cfe06440cb819516622ca407a80c916421c145cf882d10820d148a19483161a0ea488c84ac86db0db459083991662223c07a8677201a2cb43f98c0e87330db4590806f164a19dc33e8b290732190c1f0860f13ee18321cccae300de2c9433e8b2912f22be433b882f14922adc5418b2317fa012c1db8399164e510c623871b165a1fc4382882d068a129430980d128ea03642b4856704a214d48bc44a580de2c94417867d16521c1441687f110be19dc56085f722861df42524399876e012c2ea86771e62494c06884f721fe263469b88f51242273c09d81370dbe3a0c44188870ff20e644c5832d04f527de6e191cd28e9) (ReplayFast.packedGroup 6 0x2d84417888f20be032495f8067097a11dc1cc4681815a2fc489589810d0203525f8c49d015a03245c1c4e713b31ae4a684981815a032427385dd0bc65a843f98b611dee1a0631e877d0f0220bca10861925f253242988745224d139e3f98b6881ab035405684e7229a019c1a7801081ab5a843be912d0f0202b406484e7229a27643f98a9f14ca2b4c5b48b0716962bc42838981146a317c4cf837f0bfe1bcc37a80d5114217e406f8681118926063c08b0716962764578804b0efa44b428380ad01922da44178767123226142a285411012148c60386ef076e26024ecc0ad00ce004406487f316d227646e8912a93b31fcc5a580ad01922da4094877d225a223c4ec912089cf02b41b28bf11706223c2734bf18fe61e04a644b838efa02b406484e71f3611445bdcf5123b9139e3c0877d2d420d9405680c909cd2766850909a87332c6c5838b6907560d1c6fb42a58cee0a92056c7f3015a1fe43fd877d225a2ddc3c08b0716962b4c5328a9f0fca00949e7882f0ece42841cc867726fe494c5b0860d0d7e214c4268643128a5a34895889f10ca107c4ec89cf1d9e254465d83232a652766375898b03ba0b24188489f944a289c76789d112a20cb44c543998ff62c1c5698a9f10c6289c61189d1113e251472d8baf0731227eb078b5710c6288c49e8b071706190c58d8611045603445f8882107560dca056c77d279e1fcc5bb8b692012428443180ad144d1ad635a90f316f514de29b8e9e847f0f6c321925b047d100e3be8402896f10b46d242f79aae190437e877d113e0324417962d006600442018e151baa12dcb5b89d90fd6218c3388571143a289c0ac940b1872274417b918b29124cc417a8487135a3d4c2fa8ef5085e10c4b554e158efa100c37e889f019220bcb168d650cd937563be907c9ba72c1c8508b4b20862bc253eca7d139937162ea85389aaf18f46ab937f0fe63ebc6dfc0331b3b2e6c0084d578c7a19040618faf006600445e1826a8527522433740c390be19dc7d780c30066004424382931dea4dfa149cfaf0066004424387810cee20c438296db105a1b2c337866d2ba2159c2b080cd0032440c612911281871e04029883107b25c6444a94e705261b2c06192dd19671c14656d14310592f0e4188705105a450c3f485690a622f0cb9640f181e2033a5edcbdb2ad619bc33985bb00312f6e0bb8bda95731fcc55c4aa98b8e09146568611071614548a145c7871a171c1c84a7581ce002ca5549818fe2204482a87648b8f20acaa4914288d311a4233cf3508ce171a234c981194603f423486130e721454554498194ea26046598d158e06367253ac6131303145ca9745c78d4e3cd465182450b8e0e3c415922d2285171e79a82450d4e328c30587412ba636722d2c89718c5167e3e58ba08af31adc33d85c70dc90cae384882c83cf167c58e8b0f2d162bdc0f3832b129e285c7178b1086572b840888b1d1a2a2c3ca6d8ab3148a29fc64592990746208c1a983071aae282c6958c371e9a2e3c44e85251621079e58a88330b3e2c7457b8b0f2d163454a6d8ae113021c144168b11068a1fc45598a4514fe012c3bd883f1426282c50b891d1a6e2e8c45a8dcf177a305419582511b8e148c29885430a82281c2d28579161a2e3cb7181e693032c74b458af71566291453f8b1b0ffe1ff4588804b0ef620fc5098a15142e247469b8cdb116a221c19593790a16235c4c081ed1bbe04ec25685cf2795167e4179655162a34543f8859f162e4534382882d04d600440198a070c7a14c474d8a752d1229ca6c9c0330021355e587909311ed3456a6d88848537090414d4cdd86162dda264d1152bb61322654c35910623482607c1a908312ff6172841885f32cdc17c8b00974b1f1c9714add8d0632a2535c009174928e627490b09467094476e4a2b95da03845a9495792ae398a4fbc6b3245125e651a8c230e3e218c27b974492bb16548e448bb890a4432453d2d710cd21ae08180ce8f7f05dc5ce46cb8da61b4400c462784d600422a5c54b039e2df22a5d4c7039e05f21bdcd9b1a2608b439343678d664b7219acb0d00222cbc76993d4853f308c97d426d906e320c97d4267875e0d1c64f422f89021efa0a3c6cb2625043e38b92a280df28e44e5401180222c940378a49156e2a0c087877d0f022cac57c8b230a0e051c590822f04ce207c2fc89a718be269476789cb13d6396c2d8826c84cf051c590810f16460044592877d165601bc117878115f2292455b8a83066a099c136c481076225a44fa89eb0ff63362133c147164212040878781282200445928b230efa2cac283876700de26a44d287231c4617e49f98dd5164d051e087814700222c94591877d1656141c3b3806f103e17746b98b2901ea2cc20a3c011164a043c591877d1656141c03785f9021e1df40088b25134e26945118c5f139634dc5918b2b0a0e1e0457c876700de175472d90ff15c6355c35f8b3128422c9a087c82f04da043c1b38c84821f0044592814715c60a7c5939443277e01bc55b8a83161a3b4c07083ad1b2626844d58ba31a5623d44a1862d243a45ec09b810f19e607fc755826711d90d9e0a3829f28862c9c1368011164a01bc4478b31188e230459689af0e0a308c51c8d5686330f7c828429f853e2cac136814715c60044592806f105e2c8c18c8b0d01c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4a763c68316a93b1632a85e9040251fa760c5d51f513afe16d93370e293abe1ef8fd69827308c6018c128107020c0b14e8b806e2e6a609c85f18263a2c4df8ad52e7a57ea745cc13085a001437e8c231cee1ecc3be873d043e3c5c1a483750056219c34985830bde1c644a98fb3187e4754454892311c238a61d68a749827308c0358c129adf3754b0d966c9827308c6018c23085a39dc3d983ef16aa37543be86fd0e7a586ca064add896e2bba51bc4b715d9194642d860f074e3e821dfcc231aee254c23d8d0303162e5c2c194e1069246ec38c8005085a304c01580b5119223146cd892b11be33443288f17077e039c56e85f302c6020c105899e8ca335dc0c58a372416020c3fd81630ca235ba609c37106ea0ef4016820111922e6471447199d5e03447458ac30e322b5c0028c23085a39dc4338fb30f661f1c33b8ad3159e1bfc75f8c13043e57a439e4ebf875a2aac321860e9d5f3a2c561871915ae0014216834906e20eac1d68aaf06c22aaa38cc005085a0d2438c80d1291d31163e38e3c8e33016c02b807b00fa016403c8c452d523a2c5618005184610b473b88670cee184c27b83af182620ec38c8e8c9d431afc5634c45800a308c6228acb1cee1ecc1d78c13043e3a6e37e966c988b308c2168c449d1b284c69b92129d17308c03547158e2a481a744c689013d39ce69680189c93505487b86728d6f173435b86e49c83094c1d04e3d906e3016624881c8feb17343fa8c049c5324341184e21ab0e21d22cfc22b0eee0f14710859f05aa4a5c0274e21919223144b088bd2a6e111a70cc5610fba1a84a12493b835a06a47468569019d23460c7819302751b6e07786108c2b008c38685bc87cb1bfcb368d5b07ca20bc4168211018e23443088895004a21521f2c63d0c2a1bfcb3696190ace356c29a8643002215841f2884315aa079c122823d0db5210e11b82410db701dc265942687cb1bfcb3696190ace356c36d882f0efa18743b0945505020f9230ac6ff2cda58642b0889510861a74ae0882d10fa1acc7fc893b0c2a1eaa70ac65d0f8e218c51189a51106221c74187f9037a2e3c4c88e150aea14042a94e15a652180405a90da9bf71bfc5fb4df78dfe45bc3eb8a2f0e76374e7c987ae948f281c41649418f8e08ac1e189e3144e27ec4a08a470e4243f43408f5d10421bd428288c506e6034c4504dc38a2a29026c9c60f0c1a03e45cf92b0955303ec5544c658e0a449a603c011085a59ea5f8c1ed079204e2264c63d106248a431b81d709912e0e0e88b7c8b7b1eac3d785bd0ad5275e3f880372b061d6a4c0cad5002125762fc84f71ba914de3db853690e70f24025877903da175466d8c2f13a204ec87f8e7101a237ea434c6fd24811c4e048838a8a9f0f845f3439990561c2438380912dfd0bde1f088cc8373281c5fb40d58c7a3cc44ae8610815b31944d04037905e02b401b80d503725a845f3864310aa09a61f0889483731fcc0dc87f305ee2c1c2f780d5025200dc5bb80ad2d3219048a68deb04d244ac1f091591b86583c89642f781aa02b41f188cd0fe606e65b085ef0fe600dc5bb80ad1bd645642ea960f1c2606e489642cd8e0e1c2404840d58fe600dc5bb87f90ff603548a682cd139a272c7908c231eba30fc17b88630d2226b4b5542f78fe600dc5bb87f10f663f8440488071baa420c27b85230a7a37aa166c7f3006e2ddc06a914d128a1fe43fd82cd2d4245640708baf068e0eb4b3d82f7087e10f43e696aa85ef31544348d9316d10b3606a914d128a1fcc01b8b77059a2c1c1e182f7279e44b43b6822b249a10fc21e8b4b0eda1fcc5698a65153e1fe43fd898b0d8a220435f854f2d5628d4611871285ef45343f98b07078600dc5bb8ad314ca2a7c3fc87fb105e1fc484186fd0a463b746f590a104a21de40258543130a263461189211eba30fc13d898b10161b1443186912d550b3606a914d128a1fcc01b8b7715a6299454f87f90ff602b43f8973f16c237ac85086bf1c26262c8048c3f01fe288c84189b1229103564a280d522561fcc01b8b77015a1fc485082f7160e0b3429c8b6901fe3ae484182430dfa13a46348bfe859b1fcc4a280d5225602b417b8b07139a26c4166973f16c21afc17f94cb16d2359c07f42cd8fe62b4c3fd8a9f0ff200dc5bb894501aa44ac056882f07aa0bdc58389ad1e56272c611885b06ca2994b5091590c8e4754166801085ef098c056882f128a035489583d510b61fcc01b8b7715a6299454f87f90ff637ac850877900960e6469b8f2113ea1a044e7898b0a721afc5b48b61191a0bda340c779065a1f3c4a842f79bd61fcc01b8b772d42456432380332c1e0bdc9eb43998fe642846f580ad105e251406a912b07aa1fc46e985430a461d6c7f5908310561c24b7f912d0122141cb5040d58fe600dc5bb882f015a127444a80d5160e21549d9891b22c22d844b68d5713a2428477140d5806e127444a87f316ee20bc0569719229a01b4b5088d3072d00de0648b830192139c3f9882f015a1fc44478a310b66233c1d383e1229a2c1c4a2834701aa5a8401b8b61257a275c8c3912c806f17743638037257e19dc6d940d5815a223c41785b3229a0d1c51883e1074e233c06484e711a640dc5b08df70bc611dc43992be815b260406a80ad17e244ac06484e70f021fcc3408b610d8e) (ReplayFast.packedGroup 6 0x11dc5659535156d1c661b3850d15b6019455f882f15761a3406e8aab112a30d21dec4812a610a664178c8480cb143456d80a500fa01ec03c805b00ae029c02c80652d521f1c3b6881d1566016402d807900f601f402b80652d521db44fa8cf907564782032c29900ca2acc1b38705014a029c417873d15ae1ecc1e28777180a2a5214cc3bd00ca143456d83670e0a029405387190e7a1fc43d9810505322b2a51ccc231f091c6603283670e0a1cf408283ff0f610ef61b387050e320ef43ae49238ef22afa38cc06506ce1c147e343bd8e0a0d9c7d682632e1108363b98abe80cb2acc131807d00f601e402d805700b2087c51780652d52092cb408211041a143456d83670e0a029405387c70eda1c6456b882f0eba17043f88803102e10444fa89f3247e304c55d828f156d019610f850d15b62acc05280a312462aec21b83bd096625a449e806492472acc1318a2f1246087c2868adb06ce1c1405280a70e322b5c41790b11baa42bc10887b30eba17043f88803082220644f98c231826219455b841f051d248e10f87390e322b5c417870504c628e45d88a47124528e63828dd292472b5455b4719878a19563bb890c8a1b0d9c382850d159e45bc3eb8963043e1cec27b86551576223c56b87770e322acc1e2890d907231048af471988c21c6446c8acb0cee119c56185dd1d85195624e86548e334c54a8a465584c60d9c2868acf094a225c4b144a5894a20bc38287d70e7645bc033963b1e8912963eb916f0e0a28bc3d58803187a20bc38284a48a1b0d9c32a8ad7105e1c6455d83b106ce195456b882f0e322aec3b680a5014614340338ab70ec611ec258476386ce1c1405280a112d225ac67c8ecf04f637748f2450d86ce195456b882f0e322aec3b6870f0e0a098c05280a715665b5c48c891d19f200144b589f51502591440e91e5156e107c3d987f12f2221f43ad87a9178e143238cca3125ce03d42d983a707c22b0c5658ab315560d1c95e465587721db43878263014a029c41c8a13142a285c767891d13a222d440e91e52dae1ecc3b1887d0cee554a1c0c3cb014a028c41c8a17116a12042584367921a2b5c1b383810caa1c645598263076e0ec45558abb230a2e7ca07471987560e021b3c3810e32016402d807900f601f402b86552d521d9c38280a515b62afc3e3895113e627ec61189d101562b2c4318677105a0d9c1d58ab286cf450c1b3906a8703243456b8abf00b2016c03c807b00fa015c32a96a90ece098c05280a307025b5c48f891d19f230bc4e8896b13ea484c2838ac3124628e456d4381921a2b5c55f805900b601e403d807d00ae1954b548767014a0284053838104a209ec48f891d19f230bc4e8896b13ea484c2838ac314e6480456d4a73814a028c51cd2e7157612c48f28927910241aa254c7f123c90e064868ad70e32016402d807900f601f402b86552d520e045e78abf0ece450c25489851a6e3c844e789f512462b6c493884d20d6226c750492790ee338c43c87b3158619dc6884923814a029c90044a986b22adc55f87050142029c2a185231c5645e21c0c767157e1c1405080a7179e0d648a18381156e12a4909854309ee141c2918a73158645e427a86130c221e6c3d2884d260a3032254c41f130a263461188b509522aec2308f6b15b512a605280a308f212a2486c65504c620d43c2489b8e0a14c43b2863118ce18da38cc6550ece1c14414882f0e9220cc56b8ac70e322afa3b1c0a3083e11843b18aba8e330ee402c805b00f201ec03e80572d52098c05080a7107a284c50a891d1a6e336cb6b915f0a8a087c27b850715861c641c78613159a511c3d487ab0b160b8c03b47198146034407d8d71155519563be8abf0ece195456b8705014a0284053883d14263b3c48e8d3722be151410f84f71eb61d0232ac77d07722b5a2f9ca3921f5122e93e833287f71bfcb9243c7a286066a105c3d11a31062e44a9718817f15a4503408398261c644a98005184610b41a48e7710ce3ecc61f8583010617bc05f864f0d12062c78b8375005622a446488e1125629d41e39030831702fc4a98c23085a3ecc61f88671cee160c38c8689005a232449583fb0caa24341a4899f2bfe1c5205fc36519d202fc1058c231cee1f1c2168867187e3ecc4a9818a89131bfcb3640bf87de0d9442f8c23182639dc3d987c7085a219c04185ef0b0630fc7d9871912a600141a48a6926962dc49e486ff0efe1cf410f8f1706ea065445488c911c224ac714408398461c64609848914d22d64933892319a24bec72a842d10ce39dc4a98005069257fc05f808306e9122672a8c231cee1f1c61f842d1f66219c4a9820b2bfe062e05f818b28fe0fec100889b124d02fe0168c231cee1f1c21688670b0630fc7d9871912a60d2445488c91d7e23f4486892b133e08c41fd80bf040252ba105cc23085a219c73b8583187e3ecc38c8953000a0d2478b8375078e00ac0ca88a9119223f4470892b14ea020e2f980db133e020c244848b04165c02041d4e11a06020c1054e55984610b460988671cee160c61f8fb30e32254c00283490c9e35543448e5514aa2a3c45488c9118a238449595ff1d8a3c5c1ba83c714e93b16611842d10ce1a2473b85830e32254c1a48ec51db50fee216834907f651fc180920a9db73afc4cf4ec98f8e2d525c9caa314d2)) (q (ReplayFast.packedGroup 6 0x28c1d383d907c60f7c5598aab157612041a384b112d223bc72c8c8b158e2b14b4d8ac2825b016402d807900f601f402b83bd2d5216fc254805900b601e403d807d00ae0ef4b548839142a27445058ba314263b3c05280a70e3220743da8ad30a6e249c254812d04a2426455b8705073a0d1c7bd8ab2877b2afc3ba84a900ca2abc37e83bd1072284c69b877f1dd2484a1dec3cb0f6612a405280a7180a20e2096c655157e12a405080a71076284c69b812d0a461dd42a1412d825a1acc254883b142634dc50a8cdb077a2b3c29b806514962aba1decac7157e14dc25480a10146029c3b783bd0a862b0c29186310c7e192431d471989521da45c38c4923c914de38c8a150a6d1d8e0b680768e33274405180a70dd61afc4198ac68cab1afc096c4a90259192608496d88b7f1dbc55f4537907612a625483b5157512a61d38065155e01f403d807900b6028c02b80a700b214dc56d85bf075e0eec5598aab08c212a43f98ad3008e453c43e96a90cee3a8c77545378a6e029403e807b00f2016c02b80a700b219244158829157e1dd471e8a730f6e5aaa324c065155e19245678243074e0e248c986550ece2f8a32ac649159e019455780a5014e38f43db877f1f8a2b4a324c76914e916fe2df84610a6d16fe05280a710ee1ecc1e58e3c8a6f0ebc55944a9957e1dd42df43cb8eea2afa1dec76f106e141c746423f886e5912045c5dd01150836108824a80cb0f2c55983bd15ae08fc106882b00b201f402d807b00ae01e403296ab014a029c3bb84a9152a1954509821f1d9e34dc40e913724250ef61e58ab3047e0834415805900fa016c03d805700f20194b5580a5014e248c01b84a90efa0ef48af821f1aba1cf427b87b32426531440b450d9dde12c21e5c20d06b22adc02c807d00b601ec02b807900ca42f4b55423f8e3208341d58ab307622aec1dc8ad7074e01941a2805900fa016c03d805700f25aac1318abf024e2b0c3bc823f0c3a3d8cb548ac70de21ed4283948a847f02944478adb0d1a14da106c50d041a2b5c11f821f00b2016c03c807b00fa015cb548771079509de41b86790bba35fa106c06500b2016c03c807b00fa015c28696a9047e087c13b820d00b201f402d807b00ae01e4b5580a5014e457c67c89f5006e1ed440b427780b201f402d807b00ae01e403296ab0a1a5aa4378823f043e029405382770ece00dc3da91df102d09de02c805b00f201ec03e80570a1a5aa411f821f00ca5aac13b8919123e28d44e8906b041a47c456d80c90d722b2a13bc05900b601e403d807d00ae1434b54820d074e143411f821f04c60294050827704a21924384870704962a240768719876e2aaa324c82f0142029c3b0875d0a461fc460680a5014e3c844fa881a8a1b08fc10f8065014a028405386fd157e143456b882f0efa00dc3bc83bd04ee09443b085232bce4792286cabf0ef608fc10f83cb877224321ded61f23c908fe11f8ab3077a2b5c1e2805900fa016c03d805700f20194b5580a5014e0f2c3b384a90dfa20e45098ecf1a6e484c27b87410f661fcc40b43cb878a016403e805b00f6015c03c80652d561ddc1e584a980fa01ec03c805b00ae0164b5491e119de47ca1e5c6fd0e310ef6032823f1566016403e805b00f6015c03c96ab077a27d44d48f2123e62b3c3be8d5d09ee2afc3bc921284f700cc565423f80ca08fc56b827b071a0e3c1d383d5083e2aecb22896b1d9e0ef213dc23f15ae019413d83bd80b201f402d807b00ae01e4b558037077909ee13d8aab01a2028405189f511de0edc09d43bd814a029c40c91e50f661ed43b3913f159d09ee032823f15ae016403e805b00f6015c03c96ab014a029c1ed80fb157e2b0c01b8779103627d44d48aad159e1df45f1423f80b2016c03c807b00fa015c28696a90ee201941e58adb04f65aac324823f142e107c45a838901a20e9c25483bc8a1b0f2c56d805900fa016c03d805700f20194b5586fd0a1a2f8c1d387188a1b029405387670f6e38f2254c0a101460e9c1e9883b19be2aaa1e5c3cb04f6034402c807d00b601ec02b80790142028c25496a90c92285450b8cdb116a04ec555850d07120f4c1dec3bd1575143620f84612c8a2aea1e5c3a707960e242308aba89531bf406880a1014620ec5098a151a6e336c09d8aab01ee328c3a0873d09ee1d9c909427b84f62aac1e784a915b62a941c78abb083e59144b48cd31c5e2afa254c27b15560f3c032883b141a308c02c807d00b601ec02b80792d560e3c20f8fb284f709ec55d83cb1076285c1b3c8b5077909ee1e9838c847f408441b4065814a02841b3850d15b6019411f89230ec62b5c1dc883914263b3c48e8d37095209ec12886ad0a4602840538c0d8a862afa53ac0a5014e3112539c837142a274483595530d6619dc33e8acb25ba32b23b1c0a5014e20bc1ea885b070227344e78f211d9e20743d987c7159e375427b9212870341acaa986bf1aae2b1a11fc3670e0a2aec11f8ad707960e045678719814a029c3bb8655152a087c509873d1d9e3d6a1c0cabb047e2b5c3b88380847f2aec286806515b61c14052807d00f601e402d8057014e0164491823f2d521f1c40e89f318462e947e18ab6847f248c2868adb00ca0d9c4178abb0e0a098c55f80550e322b0c65c823f00e62aac1e480dd0ec65914a98867d084e) (q (ReplayFast.packedGroup 6 0x52421dfcebb2ec90ef60f9811d02a10e562a586368727015c01d8953069e2e6c75384871e324ad464f85b120ae022405e80bb1256267c7a98401059e44ba109c21301da1c04124404188c20c440208048861b0c3467e4381831a07ba1b3c4612afa23648c2427ba30a477211fc03b1d063c3c98041bb9bfe2da209bc3f9080206240dd40d980ae00ec34185dd0f8e274c4318a1d12e237fc70a404189ae0bac188403f947e0e4c658403d8eea2ea201dca8b00762a8c3ba836680772a2c06c8a93007600f4020803f14ee0d8453d87790d7e432c63d403f81b22a4c35f80d9152600f40208623136634dc01f8a7f18f61dac1df8a9a807f010406c8a93007e3e3201dca8f026e00ec54d4137826e29dc13d8a8707c2175411f427b81b2246c549423f8efa1bf454780d9152620bc5188aa70d1a17da09dc9cb0dc904e61ed877d105e30d48a78894826f03640948137074e500409c8a9a8077141c06c8a930bb600ec020813a826f03645498a8f0bb600ec020823f150e04dc54d850702771dac2a0813b130504de0948a8f01b22a4c09b8a7f07aa500211fc12900a603645498a8f0bb620bc24e813915361df409b8a7f234a29ec4dc89b323ad04de2ed803b007a038409b88eb027734ac8eb413981b22a4c547803b0082141c3b58541130634ac09d40d9807600f402080d915362a2c11f8a7704f62a1c09c8a7b0ee60e0454785070a82263447a8bf0870309ec543823f14ee04e453d83c91516036454d8773007e00ec7198873123d04e613d823f14ee04e4417803f007600f4b8c878114fe234c5088381151d09ee09c88cf047e29dc09c8a8b01b22a6c01d804114f61dcc13d863d151e141c371854114fe261451a8aad153e2f0c2d38a9684f704e44178cc914fe03645458a9b0ee608fc53b83c323ce245c5d189f8847f04e454580d9153600fc01d803d0c82320453f834704f629ec1d5823e84f71e0442e423f8ee608ac999413981b22a6c417803f007600f411f888f150e09ec54b80c90e0a20b41a28a8b0ed604e46a88a7b076238cc51683a0827308fc06c8a9b15161dac4478a87007600f453b81ed18f6263447a83b3027109ee13d823f81b22a6c11f863d15162a9c54782798d1a583a11fc23f14f60c6444a423f81b22a6c3b68a8b154e036454d87c718f626147908c2313ea218c6f78ba90cee2a3c3f8803724a61c143f640d981b20e9c3be86fd007e00ec1ca8aa705ce29ec201823f11a62a2c5ff8779043e31ec2fd8278847f0e54553823f152e09ee447827a872b08fc54b80d9074e0e5453f89f9129a27446e28a8a872b03641ec8a7b07aa2a1c1d3803f007600f424083a3129624747198779151508fe06c877d0dfa20bc11f83d90fd22fda11fc77d0dfa131455380d9074e29fc4fc8947182600445fb8033140e0d7c11f85f281b31df4417803f007a32345458395152e00cc54180d914fe3d644a58d37077e31ea06cc77d105e32341ca8a9700662a0c4668a77151e03841a4803f007600f41d680d8872b1df44668a77105e32345478a8b007600f41ca83bd134e26ac69b88f5077e29fc07083ad026d0efe01d80410ef2175453d93670a7d0ef633c85dd211e17e453f84f71d721de453d43958efa20bc6468a8f0cf217744668a77007e00ec63d8985131a317c490908f0bf229fc27b8eb91aba29ec10f83b704f10e061a3968686cf48146218c7a84f73b5c543423f85ce2a9c3c18831007a18f46dc8eaf074e27e4543834713ba251c21b8677000a194209dc6170c5504b61a89674815b015c695910f02262e544438e83072a47d2053c67916a1029616082b902e605a42af80768147025c24c40a1a2fe044c056407d8e0a1d6cad79715153901ee5108033298501e650496c30f55019639f84e917fd016e34a904880b3015c014803b1771015e0968ad7105e0164563805715661afc65d8dff15a6121c3828f7b156d015e02c8ac700ae2b6c0328aaf025a2b5c05080a300b62aec1ef807906c24144555838102220eb498d89cc80f30164563812d15ae2b0c03c8acb006634bc55b407980b22b1c2ed834700ca2abc0968ad70f0220bc05386c71d7a220c4e687f11362265c7df86ef1f11016e02c8ac700ae2b6c0968ad700ca2abc051848107524d0c02d896702220efc5558ab719620d8413d405b8752309a02cc05715b60194557812d15ae1e04417805915760f7c6468ac30d1a016c1c08641139a272c5558abf127a308c6f787b32c1e2b3c37e88690e7a3764559405b825a2b5c0328aaf00b20c6455d405980ae2b6c0328aaf025a2b5c3c0882f0146016462c8ab3068e12041d4823f086e25a4453893d0cee1a343288ac280b3127456d812d15ae019455786410c7a2aac56186a900da2aca02bc065155e04b456b8781105e029403e807b00f2016c051805700b20ef45188abb06ce2b0c09d8ab300ce2adc23d8cbb158e0b9c6a896a9157e2aac283876b0766484c89184b0827704b456b83bd00ca2abc3c0882f14620d9c5618abb075204ea1b3cabb00ca2abc0968ad70f025cfc48d8ac682770194557812d15ae0ef43c0882f14622aec05180a702762b1c35f86eb06ce275209dc065155e04b456b80a100fa01ec03c805b0146015c02c82e71aa25aa455f8aab0a0e1dac070921311e204ea1dec065155e04b456b80a50142) (ReplayFast.packedGroup 6 0x26433786750d3e3c9c279882d089a086c32181fb03b611dc01b888484371844068821b29a11136091864308ea22544e143e78d965b3c914415785be055c028814b02ee025c36596cf0cde19dc4198c71021204741f39601141a282c6118ba3042a2c7c74e957287cf2de459f8b1d29763c3216fc1cb2cc215a4385857324ee0ae4a1582f124dd055e028814b27ee4f640bb81b102ae1acc9d6866f0cee07266be821482af40047f093f727b2220ca0f888729b620ec7e78a0d086e308c526854a8297072c011805102ee025c24987bf07ce11f44158829029619bca1396cf0cee1a7434d844d29f60b7c28781f30392055c31d856d099e182c325482796ea0ebc58d460b909a03fc872456d83ba0e9c2b683df10a643922b6c56d042a288c5138cd313a220ec9d286e68adb2de49d68e3a8a1f124c3df8177029619bc34d94fb284e0b7c1f3869d013219d4793844d0396008c0ed8e67099a11d40ab8851112111d60a2813f0c21052e1f384930f7e072c0118177039a143c2b98e490aba184c3068475257253ec03882df2656052c266450f8396008c1f381cd092605dc04b847d105220ac34e92770d361134a7d82df1cce13342878db107be2242287c1cd012e2244a248e8e87cf124c0e581770ad215cc8559277057253ea10acfe110c5072e0e58177042a509c15c866f140e492c24980a3159a0f9c41392f087cf281c5e781ca8437543c48d8a20842b072c50381d903ae27b430585728397281c0bb80992e26076420e831b04362fdc50380992e2607640bb841d0636085443d86d319221fc429a86ad083e1acc02887670a1e4f6c5118cd324c501460bb809907ce072c0288a07155e492c20e882724ee509c2b981d70c1615b418d858d041e59b2305c177082e492c2b08849127601da028c60b00a22ec442082b924ed182e28a870100460f9c0e58177012e11f41ac860b08ea509a305d6b70efe182a23ac023012e49dc16285730c2649bc2ae845b03524ae423a43e782ee025c417806907ce49dca13857303b22a8c3098aaf0aba15a403b82c5035249ba557c06914820c6a551c51514824dd21f3c82f02ee0f9c28a8a07148250a492543e7905e01a40bb83e7249620ac1ac96b70f06182e163874105e22ff21f3c1d90efa2aba0e5c1d902ee509c1f38ab3155e1dfc30884930cde2a8c0ea81cb0c163b443254ab382ee0764a1381d52aea50a428a8051140e59fc067460baa06240c2988a0687cf05dc24981d90cde509c55186070c162abc559877f00aa0f9cad54ab382ee509c337860b155e181c34f8e6b2656055c52087492b652abe04c96b72d221c04b894aa38d364f7c122928d1cde182c68a8eb690df0ebc639423b87de115c22c8aa30476091c3bf86fd1bc221bc438845b1c321cec7248513020508ee5978457163a2a8c11b823b16112aae0818672954f143c3374aa39bc221bc74d423b84c62cbc6f083651556087c11d8aa3154e225a11dca2f1bc21f843f1886f0476091a555c6fd1bc2217cb368d99194621b428781710cdd08ee1af823b27a2106a553c87d178e08ec1318a2f0d462a9c23b8415083220ac50386691a962dd46238b630a6217cc01284f4954f21f43518ef516ea31f4382953b1a952a8e1a3836504c62a7c20f8451167e52ecaf74a9fa072575c5844a9b847a489254bc2b700ed08fe4e6823e952720c438c4a8f886a4f82535d0950f0629aa504c9bd1446197432d8ea71411205e40b85be951719542df4a89a40628fa510ca5916ca28b458a412d806e288201dc03b025902b601d80ac80af015c5c94a8780ae414a2cfc0570076167a117c03b00ae08ba1bdc05706f5227e01d8057113d1ad601d80570d69250601d8057128111ae01d805708d5153602b803b0a992a0e01d80571c0d13fe02b803b09fd0b4e02b803b05a529fe02b803b19b11ef601d80570f7929ee02b96e28e3b00ec02b871c94ef015c6894a7580ae2fba539c03b191d078e01d81e2808b015c0224a438076015c67248a380ae00ec45143558076015c1aa44af80ae00ec2574a318076015c93c4a2d8076015c783407f8076015c03f4a0980ae5d323c6c0570f1927e602b948693bb00ecb7249b98076015c8b449ab80ae00ecb2d498d80ae499a4c5c0571485252e02b8bb4809f015c02749278076015c649444180ae1102491c057007654b2490c057007637a248fc0570076454248bc03b252d142e01d80570a15243602b803b20ed241602b927e8977015c25d45e9807617a22e4c03b0b9123d602b91d491e3015c91348ef8076015c4c548eb807645d246bc03b21bd232602b90f4918f00ec86d432780760c9a462c03b00ae444245bc03b00ae465a454c03b1209229e01d9106914300ec8da489d8076015c82b485d80762272418c03b1141205e01d8bb28f8b00ec02b8b8e8e3300ec02b8eaa8cab015c01d8f2a8ca300ec02b88d68c9300ec02b88c6811300ec02b80888c57015c454462380ae2322031c05700c517ee02b88c48bef015c5db45bf80ae366a2d8c03b1799152e02b803b0f89150675380108a7f015c01d8a59162a2c0459b88b716c914de225828e84bf097c43144c58bc63aca254c1d321450fa61a78b2e87c719dc73043cb8daa0f2c6c0970887971ec42dd86d91dfe025c6e643c99066131c1f441f780e207da1e1c8630f8e)))) (q (q (ReplayFast.packedGroup 6 0x1a2c347803916ce2974ba983b307b21b0c36289270a1a2a0a1ecc2a52ea62ce43c082e92d2e2bb40f6806f16a6175401c8b67105e37fc3758b69139a1c147908e1f1f16222a174c06f16a6175401c8b67054a2ce4036868b0d1e1e044178a5d16ba40dc6ff8b690e0a5d4c17489c913e238449678a8285d334ac4458f8b21ad0a96132806f2e6601b2037c06f06c22bb20fec04d117a1c62037c82f00de2c5c1ec8781191a2d74417871b006e1c14152406f807204a41b2878100de2d74417891b16720f7c81b805302021c6c12887f1006e3e343828f8880df01b433b8ac50c7a3cc45b680d114ba41441ef8a2d167101b63c0806f16a620bc03688d310ae2d741ef976a80db01bc5a9806d16da2b14447976880db01bc5a9878100da289c4e8882f03fa2ce41ef8b47191a40dc72d41fd90be34920f8c63d24a63f4c3574131a0ce384a04ac03916ce583c5a3406f80de2bb401c8b67168e141c6a89371206e349a037c06f162e04c45b68067002200e45b38a5d012a2ce45a380df83da141c3b585d51ce2339c4e580df10961f242574131968e00e45b3885f0bde35a2037c0e100722d9c5a38f0b18be272c0378e71167101be01c8b6701c22d1c785826516da2694511806d80723c0c5b3403980da2ce40fe82e91ace2c5c41787830072223c0f8973316a62db452e806f2d2e2bb451583e10dfe34841a283ad2cf610fc21e8131139a288c5d789130bea100e2df92ef0ca90f860f8806d167207f41748d67162e1e0c037969714562bb401c8b470baa098c447973316a62db452e8b69006e1edc9638a23144a269449e8e591d9e180c6d28819068e0eb4281843f087a3e9c4a542e983fa00e40368b39111e07c4b998b6d16062d1c03785d50ef20f846548b69006e0ba21f0c77d007201b459c81f100de10c44668aed0dfa100c5ff821f03fa281c5a38b0316a6223c5b6882f162e33cc69083e0886300e437e806f080607f4428912687c324fc767808c83fb00e40368b3903fa01bc1f083ff87aa223c3c182432d2e014c150833b1d7221a40af8c7e87c300e40368b390a821b1436181f116a62d1c2ea8011111e5ccc5b68a5d1606478c52186550f8a288c5128a1d144e26444d28ecf1872274437683e10d0216fc21881851ea50f8676785d50f9a13f42818585150a1552037c03900da2ce481b8b5d111e07c4b998b5316da2d1c72d86fd0efa01ba0fec01103fa0aee6978b5c83fb07f458b8011147a00e40368b39111e2db40f897331cc6288c49e8b532d2e28da0fec783147907c63be882f03fa18f45ae86fd03e20a967bd82999a5e00420f8c1fd0c7a2d74697801103e2311c5b441f1807201b459c81fd0c7a0a64428882f0a9e014ca738b170dfa1b545ae8aed1a4229041a281230a2a0eb439d904d07fe2ee4291852f261e006423b816903e2076a14cc1fd0c7a2d744178a3d188e3e1c5b441fd807201b459c888f168e20bc2a78aed0baa2db4757885b16060f543bc8a3d03fa2da401b808d188e1edc4fa8b5d054a375a0fec82f1f0d037606e813900a501b624e803900da225206ec783234901b624e806d00ce4a84988806d00ce00447008d6b006d01b637e806d05ce03745818b17105e2d1c4f5882d13fa22d486980110806281a06ec0370efa37da036c82f0dfa1df452787f1006e261c3eb89d6807300e459c806d12362d72036c77d00722ce4240806d05ce12945e6406d80721df44698b53168e18740fe8aed167220bc5b6973300da2c5c1ec80dd160507f661986410cd502365b480370ef21edc5d44039906a2dac4178c990efa0a64135801114d620bc64c877d053218741f08aed162e1bf401c88d316ba40dc6448251210e3e3201ccb6d105e32643be82990c3a0e9c1f08b17068e2bb437e8a5d16a65ccc51582bb2cf6100c21f843d148214645ff8b6903fa087c0468e5d11ae24f42df8a2300712f663bc87b51cfa47ca535cb6b1f3636cc2cc8bd908ee29ac5e6cef516d129ae6d98f9b00ce114453592e7143e1f7c23f81a706220f849694bc7914e3a62535cff714d52ee6b968a0691670d6445942a998b62362153c2a9054e15325dbcddf176b308438c4bb3890e00425c9cea721b23c625c7d1f709912aa632183db15512b6e3da8b3a95af49bc36c4ad381f63cd44388abe959f01d4bb94489820a1222565c6ff19712b1e8e486a50c1d0cae1ad832a957f0f5c9ae474590661d1455f4ac38122183a55fd36310592aee40087b0956f21b4a5b8b9e85e721f41798f348b83026c4168db10b812ace5758b371bfa2d12557c2511e012a9e53d87c495471acc35c8e1d16d528863b58ae693db26443e249c38a6226ea2e3c0fb07ae090c2e3493b8ef22d12424c6ff0f510a6e175829a8f7f096c7ea463384862e141ec8eb90c12171a305c0fd1a2a573c03b45739d962c6a2b6c0f9035d152e0eb85d68a1f12c416a84ba89e70794493447d906a2c147f48ccc88eb2c5c9528b28889b040c72442df8fe2451c10dc0371e9d072e380870301d90726417908082af08d41054051812e05dc02881cb0046052c16f815706b211f40ec81d50cde509c33a96cf0cee1a7434d845309e64f7c797882d0c0e0b844178bcb0c660e9c3ea81c927ed055e16f817702ae217c34e80c9154d055e16f814b29b2025c0bb82df02ae0f9c417814b0396) (ReplayFast.packedGroup 6 0x586441680110ac2450c421826a81e740dc0198705095e0fcc079877d2c7d0fce81b8033002212bc8228705105e20d442f93ab0c4e300c3c08a1d18722e6c1f987f107ca1d721f9d0370066004421683f2895f1acc81b885f094a450c6fd93ab0f8e12ba252c7050066129462b92dd020a1df46f9873a80fb11b40089037105e217c3598705105a01f48a1856925ba1a6c2438c25153901f69d5903708da1f1c008882f10be41142168e77143a30e4313878117360fcc3f8869b00f911b681b882f0d6600cca9c82b90e0a291c2b48abb096a11b227ec7c709fa40da257c85f0d6612bc9d584fd8d6650b407f80372a32555c5fa9498895f00cc38284a522862fda252d70b25b910c6395933487c324943e2439986b200421a0c0db01c6205a17cc2f910be225217cc2f90f0e00dc1f080111c02543a17cd037285a1afc1f0801106820be4a878399275611ec213882f10ae0e9c8ce806d15d6391c5804399820a37541cc8e9a87e740dc359928687cb5974395896f05bd0f861a082f92a1e20bc42f86b3206e00cc42a95571dca50b4a9c90bf00ea31bc33b86052d224eac3b58863144a01f476787f117510d063d982f90f6e1f1c35f8b6116be0d0437f873d0e760e6681b86ff07ca586a1a0c6b316c22d7c81b8179905e05e217cc2f90f8e1df49d5417982f2348217cc6bf0ece543c17c80110f022c045a2833126050be635f9037105e217c35982f9217e31bc33b8781066a14fa17cd03700661afc01b82f901fe0cd47aa42f98d7e1d9ca878783168a0ba458082f913f641144398aa915d50cd61ac877d0f0200cc5fb90b3059a0e64429861085d30fcc5d48afc84330f4cb2840bf88c2411c9738359017e08649d08f350572283c93684b90f86353210cc359208e1f5c5cf87dd203e03f40cd84b919fe368c95240bf8d3a55f40b8924f017e2f6a0bfd04725ce18fc55b83e104323cd4352869d10e20ba40bf867704d64f245918f431cc10ba615c942b0b7a40ac2b28ad7230108668238ab725ce21f430793a1083e0344174817f04d60cd20bfc3e102fe21f4306860f18b614442c480ef0f5e08647c0417f87c20d043538f350d4a08240bf843101dd0ff62968f6882ff0f741de817f07fa10c6419932087fb56442de80cf056620a400c8ab50c690f8637f870b0e1a03bc56386da86831a740a993b52afa158462d42f388c2020443e42e9a5ce1d9cad082a5a5ce1bfc3eb916f0e76145c28a8c5b134616f446c82e11e6908263528f350d3a0adc30a40f7878a1dc41158c4e812b00e441b8b6a811b2dec43b406d8f8e0cc410440558d262a2a01cc06f16a601b4581803916ce02545b680f7167241c458b8b4700aa02341ac81f18e0a2fda07bc06d01ee28f40368b0300722d9c07b8b17045602545b687c71c2e01bc5a9882f14ba2d1c2ea808d0e0a20b452383ab249a10f41528aed1282012c61789d10a8643fc29184f71772157c0f88b5d206e1c6c1fe87fb11dd0a9601c8b6716da1c145a387c700da01bc5a9882f0c86153c1528b5d0a62226c914874d07950a962ea86bf0e361fc43f6860d0cee433214ac82f217d03de01c806f16a601b41ea83991f8601565a3806d00aa00e45b3809516da1f1c70b806f16a62c0c52e801101ee2d7481b871b23c61fe40938aed113e23d426f865481ef175401c8b670f8e01b470b8b0314ba18f44278aed009603dc61188632386474433b86910bee478c30684f70a8a3c844fa84df175209ee3fc87c481ef012c2ea8985139627cc2a18ba90d02432429185af13ee23ba046c03916ce1f1c0368e1716062da40468c470de227cc4bc8b5c812b01bc5a9882f012a223c97382a516d2004407b8cc90c7a08366238b5c81ef01b4135409580da2c0c59c83b10072120477a8b690e0a0cc40378b53012a3cd43ef80f722c212ac576841f024e28f4bc882b91a5a5d6c1a0820d05e503de240806d16060ec44b48e59123622145ae87f117265e44008409580da2c0c59c83b109023bd45b4870500de2d4c417809512d2396448d888716ba1acc9298f31172648a4274902f0021025659c806d16063bd45b4833100de2d4c8b084ab15da107c32194b72af901be0368b0300722d9c52e85ef012a385c03786770d1e09ec0338011090e0f840208b39052a45849458aed083e0f6c43e957d0fbe03dc7f24295a632121c4b58ecf1d4e120c61886dd0caa29dc74c427b80722d9c33b806d1c2e2c0c58b8a3d04560eac1528b392ea60cc4608841f10fa1ecc68586df0dba0a54258406f812a17bc036882f05d2019c008827b1ece0f840208b3900de1904b4c8745261a18c2020c88f07aa1184020905d034e47721f0c03916ce2da401b80a9168d09ee04a82e900ce00442438bcd05d202542f7806d160600e41f083b1076e2ce4576888f08c209ea1f0c09505d2019c008803916ce20bc3828b470a0e17e44d089a7174634dc1ecd6ed1a610ba604a803900da385c51e82a52ea60ba40368b03162e0eac01c8b6704560d1c2f7882f1ece33dc8ab864125a50ba60368b03162e0eac04a803916ce28f41528b392ea63bd45b4870504560d1c4178d0b18c21acc81b8aed0c823b5452342a5906a223c535409596da17bcb99809480df2bb40368b0300722d9c5a38507264501b65a382a516721e04174969715da07b40378b5300da)) (q (ReplayFast.packedGroup 6 0x455c1d883a9160a1aa458c43558066520c008885f105e2ccc5a2834f1c6e2b9c320915707620ea457e86a91621058e0b188f90f8906ce34685dd0d7252c477c8f331342317c4d289711396288c32e86e710c6219c0d982dd110e3a0c2508a4d0b910c6e2f780332b510c663828dc0820b00cc0828d6e85bf29e40388cf485874cac7a441fb834607ea149c0371c010a1e01b8cea84eb3ac44c54269935e317c71185fd0a020d5212ac173082d05d641787f113c200da08fd1a1122d04060a380dd9d061f12012c02502020374320817481bb03745b98b4f004a2d6c08f8b0b15ea1b8c58f81010c8e09d406e8b73169e00945ad811f16162bd43b9975500725ccc79989a71a6e313208fcb4f004a03745b9811f03ae00e208fc02504aa040432380dd105e047c65396db00321b2c01280dd023e1c140198011106a12945cd87f12032096c1f2829284ab0404320802502eb2d9406e8b5b169e2dcc2ea909b16da00cc14c4101820209540ba8b0a84ab009412a803300722d3c01280dd16e6075e0eb8b5a84ab0954131898084ab098c080802501ba20bc58f83db10b609545b68269289e09d65e194dc84d300940198011069e098c9198bc3227509560128b4f16b603745b9864f03af5ccc261850c82032bd41438319169e03745b9876b004a2d6cbaa8b0b00961b8c58f94dd0baa151469b89cf0a1a00cc5e1913b00210096080802502431e04b9e4025820218f4012828701ba0404012863d105e09541ea8c8d0e8a18c49c781d702410956585802515ea0edc06e8101169e383c31e8b73163e3dfc9e1834704aa014413484c9271e1a6c88a8f3084d3148c2988ffb224e26143778e6c84ab2c7c1a380dd27862dcc7bf8b0b004a2bd41db81010c7a20bc12a8109271e18d429885330db2125cb6e91270e0a0c6a12ac0dd1c1e2c2c080863d004a2bd45a7804b0baa463cbb680d11e62184433b84f714fa396a0a6c32b012104065b2802515ea17bc06e8b73105e4eb40a68b0b0f021f541ef8b4f00a61dac088829904aa2c7c0808347075a09447c689650742149c51a894d1332274417f861f21e6396c4d68e83103e54ac34c89b50f890956417844b02aa3dea0a6d3ad16ca20bc41a88830fe2086c382814d1a5e2cc40288a470ad22b043a787b0829b20d49d6888304361fe43fd814c83031db44d989b11d9e273435a87cb238d05365b280390bc61c14131802515ea4eb406e8b7314da20bc1db82ff029a32c44d7848f000a1f144168fc3068a2c7c7bf899f06e6053e06988c6804b0d84012414ba1e6046e45486ea804b049c58f834716160eac06e8b731efe052c3b38643105e09ac598811b000a39b41b783730dde5ad40c98025148d046e093882f029e09ac598814b169e175424e8b1f068e2c2c1d587670c8604a441a8947130a272c4f990c90302046c2da976d11061fc410d912708ba14c41e5863083032d949d690f31cb61bac33b8be50c1a22a427b932e829f049c58f834716160eac0a580dd16e63dfc3218a6d105e2d0474e814f06624f0c3828c11148e10cc21a80251232259c4f9827504a2095444d8b6524ca29fa012c76701ba2dcc536882f146a00144ce8e6d06e6207c068860f0c2219dc27b8ac121fa1d343d98a771136009448b8039030202d432e414b9616190c06e8b73105e153c5f38b411d3a0e9c1ed8b1f1efe0d1c0a58b65169e1dcc8ab80051cda2a043778b31148e3bec238414b905e153cb3b40dd829603743ea414b81ba2d945a7826916161df40a58039105e1de40dc850d0a9e2bd417f89b31ca234dc3f897371ff509a637e877d029600e406e8b65169e20bc0dc850d0a9e18cc57a8b1f05fe0eb408889b71ca2253c3f88a330c5906e64e689b11f7e459c728414b84d21bf4417877d0a9e014c06e93ad03720f7ca738ea716622fdc0a58a0729ee54fa0dcc269105e1df42a78af501ba2d9458583b703720f542449281002251acbbf834f2ebd06e637e877d01ba20bc64490af278614540dc42698066593c06ec4af0efa09a4b4b83ff00660b0c06e9464858712bc13483ff006651ac3be969700a64da441a83df1f92539c16188850436041416f43ff969e12bc3be82692d2e2bd45ad806f0a1a5d844e688cf07fe26948478b1e84d31df428c8641119a09a46194519969e2c2c3bc85d515ea012c28c8ecf1a6e3fec2a2852309ee420c6ea87f125bd14662578b4f139e14340198011106a2e6c9e18bc304351436b99976d1cb512be5a7863d105e12bc757877d191a153c1ea86fd02f220bc64683a716161de431e80111df618bc2918ffb130613f65d18b92895f18f444a8c32862b0c54b8441218242576c5f9445da676449a1f9d29510750d6e1ad92e881e703cc81b8033002201f485e942c871b306c2df40f387e601f417c86b3206e03cc3be848908ba0e348a1851529d25adcb5d8a04871b117424483d5105e1df442d92810c6650f44a4838d0c0e1824b5d8671278e025c1308e8e871b0f549d1838d159a1ce4309445d87aa20ac68a93a326da11743989022891320bc1ac844b1ef634549d140f380fa03ca1f9d03705f20fcc1ef807d105e03fc3c1938100a63f2493b80370d664644a0b8d9c87e701f4135801101e605e6b6e882f0dfa1df472f40f389fa4eaa03ec82f0d6640dc079807d020a122437f81791ab6) (q (ReplayFast.packedGroup 6 0x5c8c5b38eeb142a27445058ba3141a254c1798677093a20cc5a38e5b0baa1b1436186ed1ef62ca41df91e3069e121c3f887c50f5623e415183f9026e063c78c83bb11510e0604a8b690a1a1c1401c8b6b16060ee441f8a0b174634ac354836707022d4c30e8b5d1fba23021c0c09516d21184354957d00e621f424e850d08ce00e45b58b03077220fc5058ba30e0a0b0407e80bf0ea62ca4a018d2f07022d72354c03916d602545b4850d16060ee441f8a0b17461c1433b86a9208e1a9405f886d165234bc84c8e2b16ba0944ac18dc68d5300e45b5849d012a2da42868b03077220fc5058ba30e0a083430ec833105a0e06419803916d62c0c1dc838088cf00e45b58b03077220fc5058ba30e0a236433b8467041a240c419838186b21fa43a28d31165108365a9803916d620fc50a89d1141634ac5068c5f16ba3d9c81b8d051e9a389473083810dcd025604a820c86bf142c5cd40958a1a1e1c1b2835f09ce025450689e91dea42f423b8b2908ea0d641518bfb12062d9a1afc365093a2db43c390bd0c390b063868023058211dc1af8b6d110e40dc4198a470d510d7e01c8b6b0e1a008c35a883b14161aec5ae8833148e2ca4715835e8d7732f416046b580721aec5b542c180722dac35a8b6d05821aee1da83bb07720ebc59c8aed16062c5c230823504310b0635a8b6d00720b045948b6b1c5620ec505835f8e1a2e8c697909916ba094441984c7157a20b2160c35f05821e9c69f88968d6b00e45b58a5d006a20ec0f08a0d1652308c7f98f7d2ca626b43f8841f0d8622144328867091a1f343e780548d532ca40f0c34f090e00d401c8b6b14ba3a9c68d883b0d86282c5d192b5148504d641d8a0d000a308c917822b0b7e51cc48b9376821b07840868134886f4d8c3184387a42a145c3a083870c2503a602580e8806310dc3de834700610c7e18f81d90b860062335c3472569164e01a803910722daa052c2bf0572029400c855b204e1d8a2c3c5930b0d0a5e24882968cbb1f34545462f96ba2bb47ee8d168c3b00e45b580351072284c7678a0d184629745b484e70f6e3ecc74f94cf2492065c16a857b08810aee6528ac28397478c32a898c82c700e40b18b6a806b00e45b5803507722c0a01ac0390b7a0e9c5b5885f05762d4cb99861d16ce090c1da83bb16722bb45a381cb0c5e283462f8c2310ce218c20f87b326fa00d43a0462f807248145b5461d80722dac3b4803905762d4c5b58837141a308c62f8a3510be5ccc2de83a710ce107c79c86008c2b063c37646018bf2180c068962521d50aee01c85bd16d62d1c1da83bb16722bb42e3946d01f62d9c5948a8d0ede283451a8c230c021ecc7f0861510ce107c9f48abf105641d49ad82ba8c2b51b4594867726c20aea300c0fb10c6219433b841f0432087cabd86128b7b00e45b583af162d16be47687188b0b0df41a8839c86070df412b4187832611020b1c77b168d02d6210834912d2259c49e895306e20fe49fd8303037e02d40c381628afb00e45b589131756288a2bcc83b141630dc52d8a8a8aef0d7cab845558daa076a162cfad0589130e1e884c2847f334c244823e8a9f1bf463485c7260d14fe8a1815c8a5b4624307860d01de03e428b87032cf914a64e68a231e1e1b944318867114215f4482452796f237b457a451995be5c72286c03916d61dd45a34029805200b413e4501879e41e2261cd6704865df492092170e7e1ecc2cb91432882145427584e901a2582c91e867305e63fac3f893872aaa3154bb241cb83964db225bc3b509021ca468544af868e4872252c0610af243e43e485d30cf638f437286ed05fa1aec0f684a18666022449b4489942a27446a4401d8d220072238c4810f7910ce58d80e115e110c6b69971485bf0e441c482df22850ffe34185dd1c8902ce059839e87cb1fc403d43999b522c6a1b0c6c712e230dc080865d02c323e40b041b395d62c040c4c22b19e501e603c87a914020a82045c02f00561802037cb1101c22b9a035c5ef00d6022c0378105006e36fa01ac4f70069041637e8104811701ac04585dd0d1a06243d9895c83131ae47418883110e17743468f8514de28742d589710cba06f43e288f91d4e17f406cc0b5030e0582045c6b90bba1a344d089a512e2288c431886705ba19740c487b30cb615dc2a3888711063a0c0de87f10f1216ac42496aa80d701ac01c81b301161ae44418e8301b21a34433886305ba1fe40558913163226b47ae96a881b31ae42f78e831106221c346808b0bba288c50e8a27134a25c44e8865d1cb61fe40de8a5116922c4438c80d90f8e0d1c7848c2115fa3a5c3c096970de614a4550408b8d72177434683d5110e11dc0458a1d12e219740ac8b9d1765022e055868d10be219c43182dd0d72221c5a48a6114e6121c1cc808a863700dc441406b8366217c2f78033002201ac18d83559d16057e0af8bc2863717bc019801105ef03cc753415f8e0a00cc0af8bf7228610c4420406b836617bc019801106360d544df806b144624f43468ea7096e03cc17b960f15cd0d56346960f16210c6e2f780330022217c75380f306362c64135806b137e288c49e969715b90c6e01980111d4e1acc41793d7094a32ca0d9c85f0bde1a3441781b300de00cc18d8011290628a46118cbb116a0d5413c8b3b16be0d3c71b8aef0c82) (ReplayFast.packedGroup 6 0xa2e491931d1f6107e600b8b3903da00e45b583cd06ca217c41d8a15142e274445a84b1095a0b4c16a89590892065c40886ec803b0784594835906ca00e400b8b3902525d4c00e885f08ae0a2c2d281cf253e368c23a975b014607e49c58ad71a1640dc31f883306564c9431a428b80722dac00b8b39076a078452e8b531702282c50b8ba3116a4c64685891b110a30c40b180b718d61a3c36f868b0a1e12da05bc28b11b602cc072819327c102ce05b80b28517238c32a9029060e0e8a0b1c82302c50a266358f2302c7178444e401d80722dac00b8b39076a5d4c52e8b6d003a2d4cb998d1b0afa219c21c82891a15007601c8b6b002e2ce4ba98b6d26220ed40f08b2906b2297407d936126b619dc2ca92150d9a073c10f8b0302c6164c443809f141a284c21c8c23123a0bec4918833003a347c5b442898906248a0f0c03916d6005c59c83b503c2005c59c803916d611ec41d8a0d1416285450b84891746274445a8e011c9a32ec1408017167211ec52e81ed1be212c43768423084a0b4c87785be850330c41a78393001622720f0c1e116da005c59c847b110e005c59c803916d609fc2128423083e19dc23d8a5d0d7e1b1436186df107628345098a17146a34dc45a8e0109620bf416987190b7e30841408b67168e1dbca958a3b0de614aa140c8d9179909fe23d87291c99076640f87171a1d073e07d93e8839b21f420f8c6c83771c0491640958f4e21b404a40dd90fa025602e82b91e6900d6419875a802f005c5b6803916d600d441d8a0d1846474c06e86c5002e2db404a8b1700722dac01a883b141a308c61f8c9d1eba29742014173a5de1f1206ec01716da00e45b58035107628544e880dd06f234045a340dd8072005c5b68b6b006a20ec7418095162e28346118c3f1eba28544e88a5d01ba229c2fb86910dc9037664e80dc823f26b43e24017823e005c04d8ffc802f047c0e78b5d002e05cc0dd82891d4e2ca43bf81cd03b2026437e883308a221ec503853114960c748b7827f05021332144c11f02e606ec0ec80990dfa073c5ae8833002e00e45b5809504d62ca4228887b1cca281c99d83c9100906ee37e811f039e2d74419801700722dac04a86d91b0a1dfc5a38a3d1cc2114433b88d9037505ce5b3811f039e2d74419803916d6025458b828916060f1454a8a0d146a47cc5b4870502e61b6429985c307964f9a0b9c095162e2d9c1448b0300722dac1e28a95141a28d48f98b690e0a047c0e78b5d147a11444198099092621ec0b98db10a621e143b0428996ce047c0e78b5d002e00e45b58095162e0a2c3f884e70e0a0d1c1d78b87142a27447538b2908a20e047be8289013207340f7817285131c1441980390db24cc42e593e7168e36241448f911a010a2e00b888283df14c44198765042e0a2ca5241cf823e185c36a411f812a2c5c01c8b6b075e0d1c41d8a0b002e2e8c2d08a1513a2073c5ae8f4d1a5628340028a351d4e2ca4228885f093a29746ff8b6903de17bc1f18b6708de119c33b887d2afa1ecc0c1811f114e1bac92487f90f8a22a427f85e71c49047e030822d0d320dcc5d0811f1381119e1d783471076282c5d185a1142a27447a68a0d000a28d47308e130dce174c2e687c50caa25d423388a714ee08b47ab4467902606341b843e3802e00e45b583c991b20f8c5a341ef802e00e45b58095162e0ebc41d8a0b1bfe2da450a89d1039e2d747a68d2b141a317c7538b2908a2127452e8b531ece357c8dc83c916ce236433b8e6103dd0f261d7883b015a282a1dfc8a7150e1baa0e7c0171d4e2ca40e781ba861b0c342664017802e02542de401780722dac04a8b171076282c5d18a0d12a61b0c3628347002e2ca456a848721323c6495a82630f8a1c6447c8c29073f368409b4017802e2d9c3599037168e00e45b5883b14263b3c0e78b6909ce1ed401e40178d6640dc00b8b4700722dac04a8b171076284c7678a0d000a217c24e8a5d0dfa1dd41a3839f07de073c4818b6909ce281c01e90cf0a2a1ecc5ee878c873f025451e83bf0efe0a942734017a06e2d4c1e48b6916a600e45b58095162e20ec5058ba3141a001462f86c30d8a29741a392b50f8a1c644738017103e1be437b95c9118a217406d8cfb05b20dc200bc991012a2c5c1a38b5313d2001436186c50d7e1acc52e8017133e177c47584670252045c1cf862d11022f22233cb531066025458b803915da4714679810903fe18b21e4d037012a2c5c419870500722dac359883b14162e8c5098d37039e2ca456a8b9b213234c43f882510a464d5c5a38e1f16cd073e228803916d6025458b8347075e0e040e785330a6205ca0e7c3af10661c148c0863b021220ec5058ba30c5a09443b283c9039e047420c82b90f3a4e8479a864c82e73df45038417082a05cc15f9062870320cc3828477052e200429984c70eb609443b38ba6858322a4376420d88960d641c7838b07a2092204ac38116da00e45b58035012a2da424e850d05825ccc10681e11cfe20cc5948ee116cd0b0604a8b6905821c141c08b6d00722dac01a883b141634ac5d18cd306ca127452e81e1165251b47bd883316ba40dc9888fdd0e3618bc29484770fe2094433b88b3173a3e5405289ff0f521ccc3f6438180722dac1c082f30cee119c81b8e61168d119e01c8b6b012a2da41c087050102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f404d80a72b120ff20f8c169140e01743eb879b03e2069e29881a683e3017444783e4834f5624b964169852a2f145cf8bf7027f20ac169413d8fae0a5402e882f027a0afc523888f0066029c29880c0814f005c81b80c10a46029c6588fbf090226cc59a8d372dd5030641780c0827b01740198017111e1f5c5cf8bc5052a20bc77f8ad70f62151c277882d068a04f420c815902d2502c00c8f67206e0bd433189bd1362265c03d88872962342c3fc848f149a2cd459b87c51182044c463413d905e04f404b80c181821d6a09ec34322f101e64178631248a19042eb405d905e0f14417805d217e04fa02ec31f034e20bc7f8841300ba342403c405d80ba01e65cf813c80bb01743cd80790fe2493c52741a7905e017418f81f11fe20d640d3879d08320bc45668bc505d6144428a87ee85d7184c30681a906d9054e0a987a6827b01e409e805c834f20bc85f831f00ba07c409fc13f08062ec20a9c8711e6a0ae420c413f80f240dc6a3805c827b009403e8d4680f3017418f882f217e01e409e816d03e104f631e8fd300e620bc28a84e9099218dc3188153023a1d5a03cc079105e42fc02e831f027a01dc1e4813f034e07c650387a3148d069e4178079027a01dc1e4805d0fe23fc438585110abe0d641fe94932656006408e8c9119ad04fe0628ff10e16157ca30413d80f220bc85f863d063e0ae409e860d1e620f8c4158a0709d650aa09ec82f063e18f403c813d08b20ae403a813f2496281c5d886ae827f20bc18f863d00f204f422c82b900ea42fc20483cb0d5d04f615c8415083220ac503942b176213bc1ca4079905e18f402e831f0f3207ec3ce879b121e20b47bd8a47083201e403b8b9f05d604f409f8531177104fe31e882f09d218c43338ace827b18f4417860d1e6213a41398637027e04f4af1885880f301c4684875e80bb017415c81f11056281c03c863d034e07ec03b8fd30a2a13a426480f913123cd43f641fb8b32280a0d3c7a91712157c7e9807680f301740f88413140e20ac417831f1fe6100c15f82b900f21ea45c4855f0aca01dc2088fd30c860d8c36a81db034e068c309407980ba07c42098407140e20ac417831f1fe6100c15f8449082201e427481fb012a2e7c36a861308ce068c1b181da83f707c4503807909d2017415f844908221094209882b105e0c7c7f98403083a184c306864306c607ec2aa441d83e2281c03c84e900ba0afc2248411082620ac417831f1fe6100c15c8599083a01dc32181a708dd01e602e87a103e2281c41589bb2e5a01e43f6446f86c6155203cc1f1140e01743d089bb05725cb42888077057e112420884250826101c1ac882b105e0c7c7f984030f4e025436a846706c6014c0ed81a30c1e2144426807921f5119e3218d92889301743d081f1140e20bc18f8ff3080611243ee86d50a5e5022224c05d0f4207c45038ac108cd109602e81f10826281c1ac882b105e0c7c7f98403057e1b54212864306c61124304932b0346076c00c856508cf14bc5dc4449905e07c4415831f1fe6017415c8403140e109432183630daa104c15f84490c26119c3d4855f0aca01dcb0a841088cf0c7c7f984490c2620bc0f8882b00ba0ae42018a07084a190c1b186d508260afc3d08599177201dc0d381db08bb14bc00c444983e2281c9738ac0884b4b9c560841d8c1a3f642cc858b0f51100e15f82b900a254e493b80190b7644c455584131fe1017618f8ff3105e01741e5882b2cbe281a1e5cff10206107202ec31f1fe620bc1e5805d07c73fc4062841c80bb01741e5831f10560d6450387b109d61834321932b04e6303a02ec3cb063e3424201805d173e1aba02ecff300ba1eac90a845b257220ac38580c51b950f2e1f183cb080716642c587ac87970c7c1f18d0907950f8e41786131b86476a1e5c82f0796291c8aa8ac10d5e184a1e5c31f00ee20ac37f8a0f0d5e476c309431f905e0c7c2078bce863f0c7c41783e307963fc4385840d0806125c47487b109de159436c922888070c7c83243e387960a5c18f8017105e3fc43858565081a0cfc3d843cb905e0f121e4c63d2e910c7e1e482972cf2159c34d92770cea4ae415c831f083620acad843c9905e014447483c90ce615a41e243c9905e49dcaa183c58e0a291a1d1c70d0aed0e4e2e2801886ef48549cd43078d720c6a17ed0371962029e5af8b51014e13c45a242d38e161e7c0b6841a851700ac016837684771acc35c8017047620bc0648beb1a4108ee359823b10fa5bdc33741e180222cba05ecc17093100e61158ac901ee0dbc0c98a76803b1c346994017802e5d4c01c8b6b002e2ce400e8b170516282c44386b319762d746188a17116a0f045479319142a27445d18a131a6e283400281e1165229741a3866b1b56223432a81090b7e02f457681ed106600e45b5863b168e148c29885cf140e1bb4481857f16ce1dbc29e40bd80722dac00b8b39003a2c5c1458a0b174638b41288a17116a0f045068005068e22346d5866b19762d7441988850fe230c4547931903c22ca452e8129113a002c05e88c5133e2d4c377863f08b90a2e01c8b6b002e350c59c41f98caa0a2c7878e530b7d007600b9753002e2ce498c801d15da0784443888505a607e45b642d3802e2ce40f6803916d60f3452e883b235a346c50a8a170872274445a84b105fa) (ReplayFast.packedGroup 6 0x2b9c15a8a211dae005c07f8ca72db600640d88ed7006600447008e4d1862478c0ba80b50caa148c32b8a8f14ee387c36f8ede824b2c4c59a8b4322ba2ba44b681ed1a1637444e8919b01cf02d4700407f80660044a41806d0c2e029c769806b28ee2c4c59a8a550752020c03f894712ce327c073406d8982029c0368b0f0066260206ac025158a09aa036c06d0c7a30cc3be889500660044650829280db05a426080a716322c44019801108f220bcb4581e715ee0cc4036802502924a2c6d386bd083e1d5400b81250e0a20b499080d501f22e7cabe8209018d04960198011014e291401b8b1b2c0645c409289ea829300cc0a4801080db00cc0088479014e51dc03640d58c7a029c019882f01aa0f243088ef10a3505a605380331da6004421083a903160dc40688168831700cc00884fd127105a631e83c90c22146c2988d0d245105264b48e59172504b6053807c824b57540c540c983d613ca053c033025a0494102820f0f02029c46580c90291029e0968125040a083c01b8d6b014e1e040648168841f1fc401b8705105e085c65640a78c7a20bc19580a725f214c404842058066530a064cbc30191069e8c0854b271d062e3c982a70f2104960198011024e2cdc23d812d024a2c0452c83b1263232bc0c58aeb07b6232c5a2893b16a238043f880370ff21c146fa87c516be3b5c00b84e520d2069c4b489f52516108c53f41a78a0e26a44d2837f119218020c5cb37006600441d8847b19e232bc98c91611ba225a44b38cf91cb2254c78c8ef518621f1447c8925026e2d149058cc282730ecc0f68329154e37c2092c12703162d445c28b370c8e04e4423882f2db61c143c087bf006600445fb81251c01062e096882f0f0218cc3df81790d6640dc07f869d0e0a057496e914282f300cc2a0412d824e00cc008802500d604b45a88b3701e6232c2138aeb1566272c4ea8c23116a2e948528b5f0c662c02096c12d0efa1e040198025112a320410e816902f256a433b818b178610120c5c77d006646da0bcc0330022288c72c8b9b17262f0c01b41698066052660e8016825b20bc0c59699043a00940358033002220bc44a885511a6355c59a820515d1049e0198298824b1c14019882f0fe205d4218900e80fb00cc313407b8106251a03cc3ab068e18b460a84af04a62a4a033c20f2df901760a48bd680a30f84156403380a21ecc02e86fd006620bc6ea8515148d0176028805d1fc2009401b80c91d76005a028c05100ce01e40bc803280a3017403d80c900a200dc527407b80f6014603e8017024a019c03c80332dba092c02e80c90fca014431e85b5014e09cc88a83e7271e534c2989277089a1832092c07d002e01740648067004a00dc03c8033112a049445888d313e642a461192530cee4b82092cd6305d101f602e830680cf00cc1ac806708960f540aa8bf680cf019c03c8033024e0d6444a807d002e014419a8bf72dba234c1668707024a21aa060cb3705fe2b9203dc05d00f501e60198079105e1e041ef8c8d00ba099403dc02501e60c6a03cc07900f600cc3c0903c814f18f41e48b8f0c2101ee03c802505f20174a68407980662b1402e80c9025900ce03c806b004a00cc02e882f00f6029c25e888f08a20a5c04686fd0efa1702053c033002e01f602e89d880f7017403c806b004a00dc132807d05ce01ea03ec07900d60094132805d006e55fc02e828680f3017401b803320c10176053802500d6017406081330066005c4178e9500f21df418c833f0efa1c144178edd130e0c5481587b080f3017401980a7004a01ac74a965300ba029c012806b16aa03040998079012e09840b4807d00662bfc0d38b1307560d1ca6b80172e66147c21e82d282d31c1402e8033002e20bc523833f267501e638280a7004a01ac02e80c1026600cc41782eb105a291c298816900f2026c45642eb814e0094035805d16861c1406081330066005cb998f6700fa0bac15f8d2d096a1ecc2a389d285d71c1400c8261100245e42dc8dad25110b4e52a8b43110e123424785c913960a5661180aa834f029c012806b00ba0304099803306b2112c7ba93a31b463cbc20a85372c1606740be8b8301d9039e59a8b1307525a5454780b31f82039c84681168183029c012806b00ba2cd40198ed7002d029e02e80c1052a029c41781a705d621f423f82d285d7029c41783c508b620bc385855f1cd220b2169c8830e0a34b43f88a4704c24cea0d3c05d00661ae400b40c1814e3e6c02e8033002e11b40608d0b027b19e459a40c180ba029c7cd80c108fe21f422d807b0fe21c143d487810abe156c03d853502e903062368d0b00ba00cc00b813d068e11b47b380a71f360a541f78b35166e2bec05087051a5a069c4d7975d00f6148c3f880c0834f293451a8c5f133a267c71195c90cb613dc27085751baa228c59d916304d216c209ec05d0066029c7cd80671e8d029e14a882f178a2e7c09f882d0fae029c09e879b140e01740d3413d80ba00cc00b80a7173e04f471081a1178a1e7420c84770fae0bf2053c2d3140e0a545e2805d027a388423f8b9f034207c409f87d7006645e427787b1057e103425e80a685a7281c14a8bc500ba04f4710847f173e06840f8813f105e4cea0f8c31526aa10620b4c6d900f104f614a8bc5173e04fc3eb805d0066223c0b48a0703e2)) (q (ReplayFast.packedGroup 6 0x8e42b4c47f00ed159e797956b00cd159661887c48147025c03380a2806720cc6a28359065620b425b847f0e0e01dc08183eb006603b466a824f08df11e42378018829b18fc419863b04e614c40a645639976049a2b0c4e128de005a2aed0f71e4e38e4269455b85d2156614388868aab0794256454f8e12449a0f2c1eb03ca2a2a2a5cadb167915065b087b716c914de0b487b501e514be5b087b516bd107620e8af48a4f1edc0b4451f884e21840bc8eed1675071e35e851e8193175468080c9038e079432a851f94ee2542064c5d50dd642d4064450f822621721d8c3b5076206e21a5c76f241109a63638268809f176c02740a78bde029a001c34b0005143635f897c889b008c226410f9042043a211c355084514063bf854e8083007402044ff9066226a27ec829138d13cea79890087cb20cc1f243db90660f6a278c0712d7d13b632786aa89d7193c5be417d8c9e05f2273c64f0ad5139632786d4802f19cc00b44e18cda005a269c66f002d040e08180168997132c00b44c98cca005a263c563002d130634d8016897b1a7c00b44b78d46005a25ac669002d05ae0b5801682e305c400b417782ee005a24bc69d002d124e2ae801688ff1a8400b44798da6005a23ac567002d11be368801688db156400b44678ad2005a22cc561002d09d63838833004614c487240858d060212134c5e304d1013e35f8274805300a402740a78bba029a001c00314e9114e1d7866a83df1c1c0f741d78c9e075a226c82b0be511268a984fe886317bc7844429a2520482006c6830019109642f969e88475ad46dd441d92fe04e21e0c3c11b21104e568813888235c44090440da93604e2204d50d03c1101e9cf8138880b3e8c0794403906646321fec77b0a010ece1e78d52821b0ecc086434180560d02147c77b2269028e14780a287f700bc51843ed805a27e21f5c07527bd0fa641b813887cf1c2c1fe435d8dfa0d721f2c70726750f8e1ac853687c32b344f743df905641d21edc705098d0f562c484ec87970f44a5143c98e0a34ea1e2c70509690eae94d812685b70b6c38a43a98fb60fea0b7c70302dd085e4198216872b134c0c5438d9c0a04821bfc6fd2e450db6b58810486c74b140934355ab1a04e21a1d5c502d10cfea77812c866b50fc0794329a9d6048218fd4a903c10c6e691818a863334740c54317a40a39846608a0d142a1a4c3488c2313a230fc7418379116d0c1e338801685fb19d400b4037ab2200da01ac70500690046008852685f3004441342f780224f62175c011153d0ba600893a485cf004455142df80220fa2127c011049d015e008805685a7004480942b18022460a156c0110b490a9e008972885330044b77429380225682143c01129750996008950084b300444ff425580224faa125c011253d087600893c8841f00449d0420980223622102c0111ad907b6008907283cf004432241c980220fb20dcc0111611062e0088a6882f3004459f41758022225a0b4c01116e9057e00883ea82930044448413980222de2096c011169904ae008864a824f00445b1412580221932090c01116b104160088b1c81eb004457940f380222dc2073c0110f09037e11a825881ab4c647418654818700446c680eb0c9902ce2a388251336196a052c76f1c7d0236012936080fb00449839727167d01b627b8e8680d7281c12a40418f5602943d4403781d6033a019c45305623cba012d35b0b2a073c706935f242a4832008c0330a820044036807d07aa20bc3598025191a1d14914402580da03cc81b80f500490046036807d105e00442d9878100da01f40088461111e03d40468040802300940358011024e2d42008c02500d601f4036803300222e6c01b815f062d0236046807d01661df4b4c40b3811a02cc012806b29fe2d4406f8017020a58ca059c06d00fa0f5441785b308c20b2ca07408d80da01f41ea882f011a01ac012888f0b66118405981c905be1cd4a0740b380fa20bc036808d00d6009407a80170c32191c44785a6811b01b4019808d004a03d418b408d80660c5c42f806d00fa00cc0088355016501f603680330022023403e40a78d7219e472d89cd134a3ccc7848b1880fb00cc008802505ee00cc008802500fa01ac58980831396251c1a494ff014e35440618ae90dda0eb478c812b180d029e03e802500d6029a03ec0d500da01f413280e681ff477c5d440d58066004406a885f00660044090826a81cf02cc01240df837214e2059c0f302f1029e0199438811b099413540418082023203fc6c3148501b6036807f024e2cda03fc07f00660044210847900da029c769882f016625541fc8e01054626fc3f8803702ea1c1421887b0816701fc1d480330022108423c806d024e05e435c86c301662bac0738fc0816705e436286c3024e00cc00884791cb201fc1d480a71da6108449e8371016604a444e8e0080ff029cb2b806d825a01b4053803300221e04a41807f004a0b9c6a88a112bf2049406f8a4d161e2ccc572850701c203fc4d089392c1217fc6d28d830d16235c214838c81ff00cc008882f17462e6c557909881bf00cc00880a700da520c03f80251aa2284409282e72bf203fc5228b1115c2037c685868f0d161b0c3628a831dde04e207fc0330022029c769806d290601fc0128d511422049417395f90f0220bc41a86391ab2) (ReplayFast.packedGroup 6 0x2ea44d687f9043619540bf88b9054e551208ac2f7000e02e40d08293025a04141a383350f66267c158817f06520a9c08a409b8baa041409487b304c604e43f2814910661c141b5809b00320ce417a825d1006077427f8dc70a460af40418c6503c10af64c289cb0a86466c4d681fc813720cc04d8533057a18c219cc019067211ca1b5c097023a18d415ec46f0a7228e44e5424d80320af41e24115946a317c1b5914481af045408980568173001c09392ef259e3d3417b8007093a0bac13181a1066a041409380d705260d1c0c581290f6619543e288db1262093426a84d70bb617942f3885d044a1c844f28a35128627cc40e848b05aa017c05c837489af23fc5ea8ecf0e422074116848a89ab04a43e281270316127440f82b1118e2e7c089818311520da609382e9115e1baa126c0070baa04b206bc293025a0d1c0c587b3027213545d18d2b1e9a4b3c97786550e321f144988c2901ae0da4112822d10ca095c2458a231eca09344cb85e50bce015a126c81f118e044c1d288810c3d035e967865512621f1409c8293025a062c3d980d7049a1c9c21e843f146a122c2fb89f30ba2207206bc139052604b409487b30a0a13ec06b805f245e22a451385d50d7e4cf206bc655031616fc21f8865144626a449e872106ea1bd40c5865500ae035c2df44d593b628744f8922f10ca0da421f87270a0a17dc38d895112661fec199413b827204b417485d50cfa28e409d446b83ea12dc075c171152206bc0758467002d001e1d382f705d6098c1d78a45034204a419a833f09aa1ecc31e914d000e0efc9028a131a6e3b3c2ea836d197626b4443836308d605fc45c8329009a141c2a244d5867e0ebc52282eb03420db419a87b304c60bdc24e83ad163d10b644284772b450eb62ea863d240a38f43fd8eed141a1a4c3488c2312960b5443241a18f6619040d041a599a622220d0c105075a03d41a381a105d60bdc1d3859d0272052426a81f303ea0064826833905f2086c75d89ad1bfe10b435981a507c2163427044d58b3a052409c8105068e068417582f7074e26b42398339003210b41f084d109aa121c0f0844f257241342c682f9043637fc75d86b30c99135677a888702d21acc35c904d02d6134a216c7b308ee0a5c77a8887110a30c40f081690d721fec32487c5085a39dc9a78c87209a23f44928a232416060c49e910506e911ce26b84d5159a0bc423b8297110e11cc35986b9033e134a2cec7d705f20bdc08283ad01ea328c0fa821b074e191a11dd0bd110608ec0f041a18c8a04b43228105075a1ecc17b83a70c9e41343eb81390292167435986b908ea0bf40d084e08b3b17540c1859d093a220c3fd865710c6289c4e889ad11521ba232bc6770cfa11d42a68017278a2e42327c645020a0eb417b83a705f2086c32581491bfe1bf4175877f1d76191417b83a70d660ba441996d3110a193623b83e109c1192e07a8ca303ea191e32388848237049c360811a8c8f328c2328477090e13440f0886d047637fa322c7b30c830bdc1d396d5075e19040fa833f0c861f5c8a6863c8c8717543ba8b1f0292481471e8a0d0646308c7b684d68c830ebc3d9904d229a0cfc31ed205189200f231cc4750f5118de46c84e108b2316a319c17109a50efe23b9205142a27445098ecf0baa1dbc24e862f1cc234040ee8191036e13341918e3d10361f2c3e487fb077d18be36286c31102206c16b927d0941189e0b8856c847f1ae433e823e8c3b116427046199a0243cc64e84df23c622a22bed6d505ee12740948329106e28544e881b5067d15360b88016836b439c35f92050eea17548798cc11426282c1ca8ecf1a564b3c88781b5150e401c45445378bc6394474186c1250645945da44ef8206134a207c7071bc905f60be80c486bf0eb407a433789de224a18ec35f0b7d0b1e0b482871de90ab61c5838f048607220a1c169028617220dec83321c9050e0a1810506b214dc2bb80f282870c7415681690afa14dc07987b30c320784293821b02721eec3dc820f037a16940ba85750b4a21c425b847f0cee0d940dc8121031620cc034890305d6281c13a85310ece04b42ea824709ee1cdca02833708de18ec17e8631021222640a28143081e1334191881b13ea269472c8e411241091e5038a672e5a131c25a8297058d06f633b836503721bf4090818b0bba1ae41238767025a175472d89cd1396273c4d2899d1d9e5724908865b0fee222c0de854c848f1cf439d8a2f108a165443884ed00e2068412382110835186656a831d8a6e1ecc2938139055a05a477a806781e6170c37e877f0e7a1cec23b831d0136019c308820f1a125d3a18ec0f30efe1bf439d831d09d235941078611890e078218ec0f30efe1bf40b4831d106615d2300c46f09a51696955887708fe116a156c2ad0b4917ce69781268b9f1c0c79b45cd854622ca028c30100a1171638085150e750ab615687b30b9a11442e2887c8b9b05a42e4d0bd03c117162d384968b871bf43bf8c0a855b149c09c853701e60ab40bc81e10b86374424b45c38f6605d443a4569896e15a22dec103019d16e61c583890b6b582c2b345b3923605e22d8c7bb0f7216fa06acc3701a9169e10d8eba8b4b149c09c45938d7214a22bec53701e60d142bbc169120615d662381268ad7151c27045378e1e14da275c1a109d6))) (q (q (ReplayFast.packedGroup 6 0x53ea058c087025a041416d82eb05ee11fc62d84b700ee001c19d823306521c1433b85ef0baa0d1c0c5809b0fe21ea43d59791280a119c26482b305c207840588019004e3a9c26f8119066a0a4c15382e903fe231c419863b23f6148c475853d044a295a16dc6b90bba19e472d89cd139626944ce85f90cb637fc44181df0a0613e42d5903e815f002c00382eb05ee02bc0058087025a0be410d80a9047603ca057c5ef0e0a083c19480af10fa316c23184590b36429c1ea93690a3909ee23a8296834b1a3c34584470c56257a0b9c6fd1d59045611b825b0745002e0438139020a001c04d82f7093a0bac1d38115024e002c13d86c50d8605cc17b8007010e041409c82eb0136127408a8127074e002c13d86b905b61acc09685d503160ce433b86930d1a1a442fb8121087a1f3c4ef876705262e6c0d281e086730bdc0038087020a04e4175809b093a045409383a7001609ec35c82db0d6604b42ea8b9b03c20ccc17c91771d3d0cce696801d10020a5c00c81f3023a05dc0ed401d9a5a1c1400e87a908ea119c22c829700324ae403542db8d8a1ae435987f1043622040ff87050f521eac23a846708b20a8c16d895703c2010414b8a071af10b6e0c586770d261a4426985f702b201043e7934f03c109ee09685d50272062c07586770cfa221c2438dff110607840b487f10e0a34b4020860083ff1fec13d41dfa5de26b413d888281d703ac374888313961fec3fc8c23187e218c4d6865c81d73d74349917c8017052409c83470252098c24e81dd01d6017c21f8f5d03be06440c2818d1446289450e89a5127a39647678c3912e20dd47a981e10016220c44387f1043611dc38284d10f524ae42a3865f08b1002e10f92ef024e04b42ea86c3011224dc245800b12a220643b382930fe2086c3a186ff0f5220cca7b940480174bbc36187191216239c32486b9043e1f1c16d80f3046224bc00581ff0bda045c30183a509ee5c6c31740eb8252127419986c50d8603aa199c129093a068697789ad11061fe44544115825a17540c5812904c61afc0d083330672045437543398d7e06844e58c23259e3d3461f92ef0e361f144038fb10bed0cce35f81a10baa045437589cb18464b3c7a68c3f25de02243e289370bee122c3e68691143506868798e791eb904569678f4d01d74bbc4544087813604a417b849d075e021c58f833f01d62c548228e611982221c349848d091e4b3c45440eb83420ebc08a8b0d05ee03ac14b833f010e2c7c003809b025212741d392050c8608fc80883298e0a200431c41a1875e045458682f701d60a5c419833f05d6021c58f809b0252098c24e81dd0eea48142ea8339066a1dfc37e96d3065103ae04380eb083e0bdc1d381a10292133a194ca15047e274437686eb0cee1acc27041a1867e0ebc0438b1f01d6107c17b83a7064605243ba92050baa134450a8e3d03ba274443086ec829703fc3d44115867e0ebc0438b1f090e29149028887141a308c03fd2ef00fd021e07583af01360bdc24e8087022a2e6c697914d02fe0d8a08ac85f022a257c97789ad193a1922043c3af05ee0bac04d80eb0652222450a89d1142634dc767885f0252098c24e833f0eea17540da83631066021c3f8914d0e0a052c1f781a10eb6590429196e882970bac1d782f7093a098c04d812901d6217c4448a131d9e34dc19487750baa28544e881b5010e1fe43fd89ad0c92257c08ac44300be1112043cb9b05ae206c221895912c2257c4bd88bf126a013419985450a86021c88b40ff88b201da075c115066a203407f80eb05d60ebc04d826305ee0cfc8a687fb0ff204a424e92050baa28544e8833902fe2c548228f4d02950ce65228b1f057b1f1c1d6411585d61dfc07580ff075e29141758007013604a417b849d074e45343fd82a50dfe170c58f873b067e145c03b9205030607d450a864313a21f343e789ad116d03fe07f811501d506962e285cf09dd04561d7876705d6001c04d8b9b11062c3482286b9022a17142e78a072b22040c07780ce822b0ebc1b640ff81d60ebc00382f717362c3407f8b1f08a221f475d849681ff20dc1758a131d9e2834611826305ee1274433888511061b7431740eb91120ebc1948007142634dc0d280eb0fe2453438287a9101a045401a94050a461cecb7440eb857a0ebc07f8b1f05ee2e6c5868451000e026c75d82f5067205c425b84d301d61acc6ff82f8867301dc17b83af05d62e6c5868451074e10b215ec3af01fe2c7c5cd8b0d142a274415e42f588fe083a15ec00703ba0cfc2ea86ed0cee083a0d2c32903430bac9778a131a6e026c0948263193a26b438c88bd009a1d9c175877f066a36bc19f4115875e15f458a40ff86521a3443381a5144502e638f87270dea0b641f64007800e026eb6a835f0209001e05c861703420a4c003812d02520cd43d982eb04c60bdc08a881f0136175407f817f06520a9c2ef8bad0e3e1fe44f18c2f1c3e1514295804d12f622e207fc007025a068419a829325de045440f81050f660be410d90bd175203fc4fa89f3044a08b44d489e90e3e1e4c55c88ab1bfd026e05c81a10526001c096833505d60bdc1d3809a822b02e40d08293000e04b419a82eb05ee0e9c08a809b8272026c13c863f02410456003812d05ee0bac0d080b90baa0a4c09487b304c64bbc08a898513e6) (ReplayFast.packedGroup 6 0x31dc17680e3225a12141b0852f05c9191622b8876851703547a8859905150bbe0ba82ef09f34aac2d284b719450bbe0ba80d5096e11fc22d88770517035433b8665013a1ecc14584f885cb1934176428b80ee0bbc172845b013a0d641c792a5250a19140688477074e358c682872e81ab19940ba86671a8a21fc20f845b0ae2577c17b883b14160bb41898a0d000a0a2c62f8a350c9a14bc2ed91b901aa0f0432340d58d7e1f0406a85be8ccf199404e87b3096a13e2326c2f7062620ec50a89d1142634dc7678a0d18be28d4149884722a6199a27cd3d3000e193418d883b141a284c50a8c5f1d9e34dc4e8819f09f2199e2ed82932d06412c8dc8e1f0d7e26aa25ac4570969199604e96348cc70ae405e4349869210849078d9e8cbf0d341fd954d0e4519762ee86852b69195e1d38007242e0ec2327cb570de22d52326cb35167a2cec59b907b161d135e56c84d68c8f2e542418d8b2d55006e00d8b568c8b115c1ac8cff07120f5c1784643ad4233aa21bc833086d19063f882e08c73176c056461f9a5a20cc37f8ff326d614c452343079006200400c8177060e11643cd92b68c0317745c38a17116a283462f860114f627742568685031a31aa300c5dd20b5052e5cf814a8bf30e744cf8cc51ede098c07345ed918e376a112ca0d146a42e43f98ef5092a2ab4a89401b80362d5458986f105ee20e47048a0d142608b411289e91d9e135a2a8c6331945147614987211a82010a27dc2930e4208b411284d71696363c5ab44d79bfe3bd43f985a3038a135a178d5612c16490a0cfcb3b1dca2dba04ec551183a067c2a88b21092e02740ba8ff703a21acc28e419f813a05d47fb8c63033e11ec0a6419f965a1fcc75d8883092e1acc0e840ef910e220c23b87f101b90276077809d183903be178809d033e125c9548376813b03bc04e94d0839b20cc8c086350a62153cac8409d8d72067c178849706ee03bc359809d0ab103be0ba87a6813b125c04e861302ea427a04ec19f05e2125c1bb86b31936027431f90bb096a116c288854f01dd027606882f1092e0ddc35982f71076283400282730afa005c2a394b11b06507c04e8d0b1665027617882f71076220c3fe86f1110e28344f48a35092e0fbc3b78c75068e123c0e6805101390dde2ce84d309c218fc1398376835304ac139857d0c1903e60b8857d0c26183407c812a833f05d42a8819f092e3cd435384fb0eb20b8c75d87f10e0a45520cfc55102ea17b43ac8875173e06a40cf8613239a5d4480145ed85e247e22a8c1750f4e15440ba87a713b205d43d394d903a1175e58c8b1b2c060db47ff45cf9bfe05a22e0c171194516ee1498d388b57184c8e6801687271e7415f83928ae715cc58a459da39e1382296c60d0a5a145c39992b685873d4416144d780a22fea262c0f503c2131409344d18d4a163426b860e85e3134422b8c1d05e21344834845729061a9422c8c7909c10bc6268845729060bc2195c833065516362ae860e85e32764178458995c60bfc593457d802e43dc269455d8ac2157430644d189a212d42a8c9d9092d1476726913889f713ec59e8ecb166d13ee27d8b611c062c9a27dccb11d96518a27ccee516c1135e22c856089a305d467144c78d6618ec190c8990642175a25ac17510f112a6095860e88e709bc59d446da906118e44382e9076a543a1d8c3b1252a05e20e0c1c5038111160b985c30a2e3cd49e0419d80ee3cd430781a910f902c635280b1088606740b4444380ea01ccabe8b9f0e0a114400540b18d4a01cc22181692afa114405844438d4a06762ba90bb0b120b9c6ff414d98ee125c178819d18b61144232888719761acc27084d30b121164727860d0c260534397419d833a221a216c01717da106220dc49710fa55f43ee81710a9a16ec23382972e8d067663b849710fa1acc35f84e109a6163420d83370e5e10b4651819d0c261cb479394850e6620cc27985c0885b125c26984e105e23d448e68bed0c1a184c31f808f04e64a94727814c8837125cabe88d9033a0dde8e6861285e3125c0ba8c7903a321d443c82f109c2134c5f495be811f125c23b808f110e1acc27084d303a24f1c3098589239a316c46c93c51e4d023e24b820f052e124404784b9083604ac30781fb06ee09cc26985bb002d106e24b846f09c2134c23684c702e20ddc2778ca31cd64c5a1d2cc77092d0e8e23a84e0853703f41bf877f1d72145c28a80770122096c14d43759066378c318427784ee04e21b5c7950f261ff42a84363a2864b94048435f90561c343858712867f58642b0839086730e244158741280a15820e9c01709c2074c789433580822e7217cc44b065234b414b801902ee3a42175c7f1003a086a170c4670e161ea2159c22d0e4102be7db8b8b1bcd026e3848ee6810f00fc7828118807f20ac38581030835002e1948459214e005c27081d30499001e0058087000e026c17b80af024200fc10782b310fa316c2e4816902fe1c1422c87a9002e12a427042b3810e002c003803f041e02c686181e0807f002c04380af024204b42ea809b05ee19dc24b86b91bfe05a40bf81271c2627344d8803e815f021c005812d000e0bac16d80af096e11fc03b80b105f2086c05485c301e502c604382f7000e04b416d847f096e01dc3828329023207840588b9a82330ae4a158297096a)) (q (ReplayFast.packedGroup 6 0x24228841b06ed07ee003883b141634ac095812303f6125c0ed41fb9d7631dc4408ea70b11076e306860f239a1582091c12b00121c14228838d1d7631dc27287f108ee5e4404a80dd0ebe1834307957d03f63d2420c91cd03461764274812303b60e4a1c6c00908a2125c20d859c85870024149846107a20bcc33b84971e6a0fd450a89d11d7631dc23b888124e2568a155c421071a001c41d8a1513a25a0c22d812b0c1e0b0c155855c88b719dc69484968587083c30682c30c1d10861c680070842532c22bc6b30d72125c1bb4421907628544e88a131d9e108433b84971d9a34a45a54421801211441498263093a083c3d983fd214254440a6862f0dd61fc423b81dd03de4c5c5038efc87fb37fc35986b906ed0e36149838d07eb3baca0d438d8526098c004849d141a284c4f48ecf071a532c9eb814d0d7218bc8508497060d0e3600486611e6a0bca18dc31b16a90c1693e830507f90dee58d90bd16190db6479800886c35bc441e40db81b617fa1a4c5070696036e1bd80db122d0d0e18795628683002424e885f01b633ec1b882d9088d0c6e5ab8b1302664e62183cdff15721acc2b542858bba0a12177c113147d0aae15590bd29961b1c5b042c795aa53245958e9304dd0aae5968ecb164d08a642e88e50f8a045c25741d986820dcc38881d8835b1c1427e882c83330d640e485b8815b1acc0564175815a134c25b8076823b208c676803a81ab177462f80d481b311bc08e863a816b1bc43e080b481ab26742fe80d9242102d61148720813b23ac4cf401b941a282c5d18f1905020424094824e801302744418009013a05e400d86b30d7238040f080ad016a12dc31940b588b6006c0ba8a1e815b11fc30e409d803605d43f880d5001203cc0cc800702ea006c004809d024205e405680090ab102b608287fb0ff2062c35c86c5110202b40ff865503c222e42108d592bfe02d402684ab095a2a3c4ee880f1022202c36f8509025a212c4c285448333006c004817902ea3b5c0b240d58fae21d461681ad0dfe1eac3d482e317d201da056ce21096e11fc22d8a1e8013006c0ba809d0e0a02b4004896305ee1d9c3bf883904d6284c76780bd0fe23aec27c9693164102f63eb87ab0f5228bca028026815b035400d870502ea02b475d8b9b164251e41638803100200642378177060e0bf423f879b0f4a119c22d8a07017902b606a809d166a2cec3b48837142a27445058ba3141a317c526801b0e0a05d43f880ad1066066458782ef05ee0aaa177c09d166a3a9c59082c70cf2197484782e583421b9a163d791029612dc71042ab868e20cc3fd87f90fe21da4362888103fe022456c891511d617e20ccc01b02ea3dec60e8164815b035404e8b3516761da441b8a0b149a543c59b85db1e9a02b206ac0d519d5041e017802b005a4acc52240d58ff61fe43f8810700361c140ba8b81141a284c5058a15142e06640028ecf1a6e2e8c4e888b501aa120476b83b502ca2c647218e2d111a2a3c1288dc705262d2429185d50a7a150c708850300b1035600d81750ff61fe42408ed7076a059406a87cb0f92202c25881e504ab0c6c52240d5876a12043b48a3522a6161406a82e5162106660838d35141a317c0e88a1513a21fec3fc81990f961f244048e1103fe0794112c8c90dd907466558a588333006c0ba8a0d146a1da48a98ed7076a059468582e52089059682e84b708fe41a450f410799d602741c68b55013a1fec3fc8a5509020ed447b8a0d1426282c50a8a17146a3b3c5d189d1116a2d0ca7f8e110caa071c405858501ab0ed43fd87f90baa4d944a88e11065e07fc0448909122a286412b8dce8037006c16340a9815204b2024c9e9146a03546de401b8036056c083801b02ea518c5968c77110e1acc0e8847f096e01dc65185c3009209aa083c09d0036041c0cc8165044a283414e4225813a041c0cc8c9d2632120c3e2892502ea00144a9815b28c62cb41a48c77163621dc43a847f20d10666526912b167a2cec59087f50ed220dc50689e917f6137c8f1888507ea0aac3e288eb2e09059604e801b020e05d414e809d02ca08941a14165942e22d450689e9193a4c6424187c51ea21ecc0b28a6516de518c59687690c02221c35981d10cee166442580770a120b2453d855482cb4c6424187c513221fcc6ff8ef51c021ae424a825501ab49a455c401b82ea006c06a89d90b4903560ba801b2556328c4ec84b680a33b3458d401b87de05d404e80d50c8a0bdc00d80510a96580c41d8cd305de19dc89e836114c22dbc3dd8dff0f72120c98c8c9d0d7219240f296a911fa10d4071816503310d862a5883b141a1ed453282e485df083c06ac0d5106602743d98f5100a2115c1ac84b50b3201dc911832b105a0bc438380ec80a30fbc00d82f707de20ec0cf8a131d9e28344f482f700a20bbc59e84730ed208b408042ef941a28d43b4915305cb1da451a80050782317c2419319193a2b64145c7c502c3231447595c88203284c7678a0d13d2135a028c36d22e22c6c587914d1c161e4c64e8ef526325be4100805080370e3400d40d587de05d433282ef0bba035495583f70cee0bdc41d8c6b141a28544ce89d11d7615cc63b82ed110244f407184850bea04040b0921081ab199417785dd07de05d406a86770516191417b883b062644f46358a0b1d76) (q (ReplayFast.packedGroup 6 0x48c0a78b5715e20624019963916c100ce1ac800908a200cc7a8832b05e21d4c55241898bba19e43c7414f9dea1fcc23b85cd17f5048e009901b170e00e41ac80cb001217bc05a814d08ee2e744598da3154a03f409186b30d72125c20584e08247282c6958ba3203637fc5328af101aa2d84a56901d0bca179c30d81df0203094c42e40d5859a3e0205acb87141a27a45838dff0fe62ae48a587b5193a1ae431e82d08073004c6b193b9141a28d40658a1513a2282c5d18a131d9e001462f83ef2036002401c831b04aa052c36286c3016a44b45b78aef16322c1444280e12dea123464a828a816b28344f48a351ac603548a696031636175c57b917125de1e447048793016a088c45540d5941a00140808b0703122bc201cc0131ac64ee45068a350196282c69589e9000a0024228901b029a035418982552bbe00e424b887d060e1ecc5838af116c22b2435f881f1c49035606a912d16de3aec24b83fc81ab053423b800908a2358c0838039092e21f418387b31ea210b45838b1b21fa09cc6fc4039891e123435c80510d923aec6ff81df068e19544a28b0701ee053c01c40cb8196048c06a86b90701047600484511efa0e4a06ac0cb0026048c6b18837141a001435f80d5208a4eac0d98b5081ab032c00986b902be047472180d4823b081406580130246358c41b8a0d0d721b0c362815f2036285466d919518be1acc977871901aa093c08e88990cee134a102c0cb0026048c35c815f16260d1c06a412381961ae409f40cb8246032c1028381801211441ac8165055612dc23f80770572283c79784b92189081600981231ac620dc50680050196406c50a89d107320e3206ac00908a2406c382838110663df418782051006126c237817701aa01aa187ce65061e3dc40f84399855619dc72d8b4916222b9c0c48afc871b20dc5058e83142a336c8ca8ba3141a00145aa8b1315fe2ba4a6b834728e6327c64e838d03bd032e009812307de594c443847701960e4e0048359173a283cb05820c8197358c80d86c9106e3a0c4438a1519b64654506800501962d545898aff15d2535c0ef848f068e51cc1c6c65503d3231c01c413f892e0aaa091c00908a2594c0778b9f027e048c00980e704ea078e4198a4682a7426478c834f090e0e7a080ca0d146a1ed463a8100829709540038009093a217c6ff8af116360d1c2d084a71cba599c16c81a503c5035623382fc80330e8c26981770031032e00380a79076007e50686790d72122406a888311f207fa009c1530012007c00983d10086532c35986b90d7e00f405384b708fe0f2c53c956127de093a053c2f30011010e004846106b234642da8d4c8027054c00f8125000e004ca6586b30d8a1afc01e829d142634dc8c0801b0a465b9a01ec84716a1004e0048153014e007c24e83ef0266004c14e8a1513a2282c6959683108e1afc6af81b480270a745068a35073209545098ecf13d2317c09280130cee11fc218803d0d66093c8c08899066e0bf201ec81f007a220c27d912c80270a745068a35073209545098ecf13d2317c009803d0d66134c44c824e807b010c6ff8e6116de1c74578401380260c1c3f9803d1691004e5b78b4b0866004a00fc153053a282c695801f019607a41c682c317361fc4040c00907a21184382808105e60b8425b9143291a052a1c6c1e9003e054c184437d96562c946c78b228613002438282f31066508c119c82d019a450a0f4c0cb02a60a745068c5f21862cac5928e271645032e004801f07a2054c1ac8d4d2c162e7423b808118ee0be200fc153053a28544e88a0b1a56284c7678a0d146a0a4c131800904aa029c043801f019608cc33b82c31736478c64e84891012195470986ed16be2bac0f48a76858752cc9fe423382a60a74505801f0012029c0438a131d9e283451a829304c6032c3d9800910fa05d62218c5a81973b4c0038ba326b24eaca5985a323c6426464f871906fa23b200fc00902a6029c043801f096e11fc5cf807718b60cec11980ca819b119c6f240cb8e0a20cc41695d10196093c23784c92925006e30b8ea71736121c359801a803f00248068153014e021c14e8a131a6e04943828833088620b462d95d1034e21f4abe85232dce031c00f832118ba093a063c7df001203340638175002e06bc23787a10f3612fc96640878556002422884b708fe2e7c03b82b9067608cc04342ab8012114443e957d0a9a119c23a87a1140e0a5c69f40a7814e04cc18440a7853a283462f82ab211e029c57342ab814e2c42104c8330e0a31944168531034d07eea6582092965068e35c94ca82a7098c00482ab0e0a0b0c0fd8833105a0d140a993210346023c24b80090e0a0ddc0ed8479253a11bc24d8d8125990826243814c8347001c41d8a1513a2282c5d18a131d9e0a4c00386c925de327c3e286550d7209547538b2b161a2b8c59184a52cca17542fb8a771c7a08b416a886e82a7002415582c303f620cc382904708a2291c29892f9034621b430280ef07ce1acc14b863b1132054a0d1c2ab00121c1416181fb106611444168007107628544e88a0b1746283451a8255041e55f43d9838d05261b243828833148e14c41a2826325de0e0464f87c50d72221c44187f107ca07bc104825103ba068c1d0861309ee0fd41c9810b077e2b9a1facd0116910e4e463871e871b) (ReplayFast.packedGroup 6 0xc94a7b94cb0d661ae4270406f80261f5c004877f02e6170c222916f043e240c1a2806f000e20ec5058ba315c22c4c0808c150035040600f8087161901be003883b141a00144378373083e236433b859500ee12dc35c8e6100de2d0a040cda301da092438580750f5e13b4233403d8012118407e84972af900ce5a88b430d7e1862014c3f11de9004e019802927ae00a40198b2b090e004c094803d02020a7401f8887141a282c35f86c5174652443f8828101020ee4582403d805200cc59580130012001cafd817f053a3a9c362801a805300cc0098029022e06b414e8a0d142628d469b8c9d29963eac4d692ef0d661afcb798719007a42f461085b70a4614ac19588330c761364ac841ad822e004c01994cb0d7203da08bc0330052004c080829d193a284c69b81b30ed204a401f83b9135a4bbc32a88b9009a045c6978b9b0fe202040738b01106606b20d9c013005200cc0808b871416002464e8ba3141a317c51a8129007e26b497781b30f8a098c1b3867703d2121c697820585022e6a0f4ca49164a2c8c052d163014a088c47541b3970e282c5d18a131a6e28344a98769193a26b497787c50caa1c6447c88b91852054c0268117964a36bc591410180120f4c23093b704320d7c05388290422032c0738da30ea643948f787ae814f00248238ad305e500a60198013000e3b4c01494cb0d7203dc1bd80a7058d03de0fd84970c7e1632014c029002604a401980071da62e1c5068769146a00140838a13123a317c42f80f704d64fcca1c8af9161a0d5c67b8cfb209657246ed83490b3d03de0198007170e3b4c014803f014f098c3b48b87141a28d4002810714162e8c4a98c9d25de327c32a87c50e32256447c8c2902a62c340808b24807f1ae463b8ea7003e5762014c769000e2e1c5068a35000a041c01980130252327401f826b15f200a4586403f829a121c00483dd04c604a40bf8007170e053401f84970ed2283451a8005020e110c62d83bf164500fe0038b8714161da45068a35000a041c6958ed30d721da40ef8487164e178c17785ec806700242288013006600fc89680a707a60a4c14e8b49142628542ea863d1d9e274440d87b3110a0c8c6a28477099a19dc7da40a7806600fc5b7912d14c2004c0948009000e2c640538d63160a4ee444192ef141a284c50586b30d7e1b1436193ab146a317c7678ba30f8a1c64b7a88e701ee0c6c464913d022e18b4129816081ef18fc0e640a796de44b4004849d04c620ec5098ecf110a37fc5a48775013b175431740518c7a2d2201fc033002604a4004803f00a20f4c1ac922528da353410f80d104de2d2c5ab809d1a8101463b483ef0012001c9dc8a0d146a014418d801f014d01463b480072772283451a8005020e27a41f785ef016a014424b8307163632740144051800e01443648028807f00cc009800907ba00fc1ac922528da0a746a6821f02662834068826f146a2d2c28e809d903e0d2a01fc0330026001c1f78b87141a28d44f480090ed200140838451013a00fc09980a78ed22e1c5068a35000a041c64e92ef135a195432887c512b226540808049163500fe00483dd04c611440948497029a0c1c01f409d970e283451a8769000a041c1ee826302521ae463b8dff007f0efc5a540338026029c01f8033014e2c141dc8d6300264ee408583ef013a007c5aa40a78066004c07b8007014d03de04383ef001202fc14e801f0265029e04383ef001202740538132813b00240bf8b5f1d7620ec3f887fb0ff2282c50a8d2b1e9a274404e4033802600cc07b803f000d03de019801301ee00fe0048451230a0d9c9128b9f1b4622cc1f18f2f08ee0a5c2758c77007e3c1207bc013006603dc085c10b02db2e7c0048705041e0ca423f811900ed042e004845108d504060028c5f068e2b6447595c91bb60d0446340f7970e28340028769146a041c50a89d1141634ac1f781290d923aec00f92ef135a1fc404e8aff00522c4a04ecc7708ee1ae4b29800908a204a424e817f01de02545cf818303ea15b40b688a909b2340429b8b4480532e1c50592ef1746284c48e8ecf141a28d43b48009093a217c1a38267045603dc32a83570326256422382d514ee018413e881d21fa14ec0144033801211440438033000e02fc1ac829d026606245054033970e28340028a351416021c3b483ef0026002400f8133017e041c019403988de0062019cd2b00120f74131845102521e9c09f814d02fe1ae41df80ef2ca62e7c43681f50ada05b45a284d90a6d004e019803927ae00cc01c801320362e1ca6586c50d7e1ae464e8a0d25de19444ca8049165a2d84243814d003500e601980131ac600e404e8b2b1d4e032c9d5409d8026406c5c38a1519b6282c6958ba3141a358c01980390202465406582c31736426478c834f090e34bc26f828103fe3e0c0858b01118e094c04e4123905a039c27e41018026406c5c38a0b1a562e8c6b1803300724bbc0a68c9d135a121c3e28a4915f22b8c06594b3164e4074712861b0bca179c08040cb9066039c0d64039a0364ee4769826b141a282c5958a49161a2be45718e93000a2e8c60a9473193a4bbc32a81e90f8900ce01c83590196004c0048123225a2dbc4428dff08ee1ae49d588b30066368c06a8aa4824700e41ac80cb00121144009901b170e283450589e91a56))))) (q (q (q (ReplayFast.packedGroup 6 0x284c7678a0b011e28544e880f70cee03e40108129141a001436286c302323bd40a686bf004e15a41648ba304aa09ac009814b227a04042ea968312064bbc50388a709b2038c64a8228820328544e88a131d9e28340028100829b027457e414b8fe620ec5098d371d9e283400296f100261c3c004849d10be53fc5a18aff08520d1c977881b219e1e3432a827112e63ea208cc00716362c1c5ab90a102030d1c86486ed1152038c0c7837081f337fc72d8b4a81ef0024228800700de20ec5098ecf141a001412a80d92de209ac04780270042004c24e885f041e1ecc65180bd030607d40b88b1b160e2d5c5a590a12a2206bc1a390c91c7a1fe4068832d06e232540d288c50d8a398206cc08f00de009c010801300120364a6586b301ee15a43f185c281ef0f7437e877f26d2134c2708f97280a5aec0fa84cb2ba2240c0f3938902a10366013801309f203642b4886d0b850366004806f026611441f780071076283462f825504c6023c01380210026127442f820f0f66328c05e818303ea05c458d8b4b214206bc1a387750c7a38f40688be10ff60b544a581a50a06180a061c20f017b13e46ff86b303d1023e00980270132001c0378021011e09aca1c8af9152a28544e880990dfe04a4004849d017a2c8cb2081b5164e200c3a5874901b2126a04cc7d700120aac2b4847f0231023e043877f2c8101be0138013007e008407b8497041e14b4651863f01f100fe24b8009022e236462d851708b22f4a013c03f004e01bc00986ff011d01be037803f80420024003849d025200fa037c6b900261bfc3eb802711061fc43d4940502e5009e0038027004204a4004849d007f1ae401f8eba804f01bc00980090fae1bfc75d8c770fe2220423b87ab145e009c28b8c5b11b2037433b826b1cc22c8a037c0070d72004c08b80210252002424e8883007f1fec3fc8deb19823a9444381b7032222a2010c0130042406c037883b141634ac061803f0132010ca6586bf02020b0c243872e8087002423083f700860d6425c84172c1605c497a8ca30ad2083a080c9030806053204cc1a301320d64481403f8012030c230806f0042406c41d8a0b1a56004c3eb88d9007e0e042b4824521ba52d48a18db105c21fc409284ff17360b0a01fc0130012030c37f87d700de008480d883b0d7231dc44184770fe20cd401f40c380de008480d883b142a336c8ca89d114162e8c5098ecf141a00140098009093a217c13580c30202052c35986c50d86058435f872f208a2c9c8ec8b6115d62c045a883ab068e123444080e11b4a33ccb7a8c9503d21f1410f81a511d62eea0a5cdff02962d5a0b0c0c300de0084135901b1076285466d9195141a001462f801312060d140b694cb06f650e45718af9193a1b1472e92ef0f8a089c110816082db281c298814d824a069a080c0c300de0402061c06f004209ac80d883b141634ac5068005002600243eb80c302da15a423f81190586008403780130186406c41d8a0d000a317c0a641198dfe046423a84f082db2364155841f252105361358903068a05349489439161a2b8c20f8e5d01c2236410f86772e1a009a0a6c2ab096e05b2061c0130dfe01bc010808f8d72220c3f880bc80df004c234808f00de008480d883b0256282c6958099092e06a430740999d761fcc4a282ff16c1023e037802102be406c009800910665bc441d8a131d9e026424b808f0186532c35984d309c209cc44c86130c7614cc79340c3920620cc004845100d2030c503820f061e1acc3d983e51bfe1fc4a8840998042004c419806f02be00240a686b91d7611dca6587f108a201a4481830f07ca281a037c02100de004c004812b029a11dc04c813f092e1344154409982561bfc3eb815f00123aec3f887ab0f5228bc01381bb0a2e316c273819d061a02640fb406f8042406c0098009054a1d9c3eb85ef107609ac12a8a13142a34dc4e8814d08ee01bc24b817511b101be3878ebb0d721fc430f8ae315f22c8c0ef804b0baa42d44ba8fa88043004c1b6826300261c3c004849d10be001c0108255035a06cc41d8a0d18be00144f4806f0d721afc36286c3208a2d845758b510e5e123485e87f301c2369467986550ca20b644838995034a08c430186f904024f943cb41e990da15420d9c1ad004204ac0fd8013001211143f18ca30fc248843af80f92312386c63b41ad8042001c009883b141a267408b877f035a021cb2041ad8dfe1f5c00486b91d760a143f887a9130e151c62d865b0cee236208bc7d7088a0022061c00908a2134c2e0887c80df001c41d8a1513a2282c5d18a0d000a045c004402180de001c00480c3107628345058a15000a2e8c4e880210d72045ea658ea7029604ca010c0c3000e20ec50a89d114162e8c50680051066004c3bf806f0012240c08b82410ad206b41bd8b13229a2e6c228820f140e052c65180210a62131a0d6c0131076045c10f8903068a283400288330dfa0dbc1b9841f01a221f465187e10642093c35984790b96532c19b854c822f1bf439e8d5d0fc6328c2b4857d113205c4a66824e8203001c41d8a1513a2282c5d18a0d000a1ae475d8ea702965a82061c83300261dfc37e806f029a11dc080823704820b141208f35046e0024481844519461ce4232860d0c2609cc06184192ba1040637e873d1aba1f8c3f092210a2a) (ReplayFast.packedGroup 6 0x119c98b4009804e00fc0048033002602fc1694033804e00fc234803f0066004c6b1814302d21fcc054403f8012009c2308013007e010c3eb88d9009e02642b481e1048a43748a18e2b05c1013e009814a8087004c0b485c9002605a401f80271d9a023c021403f8026009c01f806705d2004c02782d280cf00cc065404f807e009c019800906b2013c0b282ab070221b42b484b707a6489411c80811a99013e01383590026002401f8461024219e42ee818913422f7c00486b906b235341e98cb7023900fe00982b102d2050c07980270b9200cc6b1800908c20d6401f821f244a0e241c7960b196a12e447d82f10c8900fe3909567029d009e02780130066009c03387d7007e1ae4043821c80cf009c00980f7009d009e009804f020a00cc0dc8009093a03cc0338d63004e087409382e9027e178c977806f0de61bd4039408782820022039c1270bc60ba40c5812d0baa4b3c06b8a3f19620da44d88181091e22a44e690f280df002422887470f6603ba033c013020a00cc0dc80f302d2086c5ec812c809f013c009812100de03e4033406f802600cc10e801302d215d400981050242013c0b48ecd068e00cc0dc800725de050c004849d120620cc0b68a0700d204a42268531025a1d9c54285d513ea27ec4d28e591e42274464f8dff018602f433b82470dda13dc037404f802603cc0908105006606e40c58087004e049c174821d009e03d408585db068e19e413480a11f7a01cc06c80b2810f004c09081050066001c0b482b1028606e4079822b068e062c6b1821b25de3ad48f990ed135a220c2f085df13ca27cc361805712865bd46c180e3064d019e009803301320872019c067002600cc04a81688067004c043803300ce004c08b857502d10256009857480e7148c009818b001219e406c91fb132e3a9c27b89bd03c22ee422888a48067004c03382e90b9e004c0338127001200cc04a80b118b6029c09f8072814f004c0948095014e04141a3812d0baa019c1748127001212742f192cf018e03744cf89af139643cc08d40dd8026019c093812d0baa025406385e3259e002407986f50de634bc0f080d71ca232c41b487f108ee06dc26a80dc818f1fec72840958026021e043812c8067004c09680870066004c00482f3017e18441d240338012004c0968067024e03d40888087208e0a4c17480f3020a001c0198ea7147e394465881e1135e1fc423b8451012a031a043c01300ce049c09082db010e01ce69781e080cf019c1b680728153004c079812d1bfe2ea417389f30a8e27a455c40738152004c039816900ce37fc00486b9092e0bca054c01300e60ac410d814301e604845d6812c80e7019c054935f00e502a6009812100ce04b416d830880cf02a40098027020a001c0a6877f002600240a8812907ba004c38781690436002432580671109054637e883302420d1c07a812506ea14c40329127043e078472e8487125105360548013004e03de10d816901ee125c11d40f78026169a054c01301e6009c10d816901ee02a409040f78026009c0b484571bfd009e013801301ee0534090821d01f202620a6c01301ee0874013803f0d7200243eb814188a203ba013c01301ee009c10e40f7800e03dc0098105001220cc0a087d70efe170c1e4814b0ad211bc31b414b81f204820a0c8330e0a004c1a38121031603cc096829905260b6c04381e1028228d40028ad90232306c40f88d714ee1c7a0a0c947130a0f6208cca3518be267c82595c901b503e616d812c81ef004c004817f000e03d408b80f30f0e07b4082812d052600cc2ea86b901ee031c1d2886d10e2121c07781e0818f28d400986b9018e207c2f582d300121144107957d0f66060c0ef82b3089103de41987050012272c3758883110e3a9c0ee87f108ee078422881ef148d031e00986b9068e00144cf80c705a5036646381de818f0d1c009818b0012127442f83ef08a255f40c181df12b6231c063921b00c2111a063c8c70bee034c1168372814708649db82110ea501ce419800908c20f440aa8ff505e620b429f86a50d4e14c41e58607034d01be29e86030b5a038c4544033892e021c00481db0e0a110c0958c5b06ee20cc43e957d08de18944169321018e200c538402781ce09d438281e2804317541a387690c7a38f45de8dc91295004e0098021004e00cc0378073011e532c35986bf02f600241e984611206100c419843709fa18ec165814110fa0e441228568811f00241e9966f0fc20bd2039c00907a611840d18a9b06b24894b3785671a9a028c039817c80df009c1b6801280670084004802707a611840948013093a1f5c37f88d908d219dc1b696f1106e283450a8c5f13a201bc04c85692202091427b94051aca13a45c4839117961ebc24d80d103e6180c1868b251cae00ca037d6f1106e28544e88a0d133a1ae424494511d061b9c90881850d6e22a2013c06f01b209ac0478007004204a4004849d2de2095441d8a131d9e009ca1c94c915f22c8c5868c9d135a4bbc3f996f50baa1f144648100804f002424e80d92de2001c037883b14263b3c0478a1513a203dc33b80f9004204a450680050d8a1b0c08c8ef5029a009c00984f910da317c12a814b1626411458892ef120620cc2ea8a850caa281c03486ed0b6214c40c6970d048d052e004849d01b25bc4003806f1076)) (q (ReplayFast.packedGroup 6 0x1502008c009002106be00481d6835b0024b5741a9801233720d2c0090fd9068e0048412833b0024215418f80123a720b3c00902cd06360049754830b00242084183801210220c0c0092cb905fe004840682fb0024b16417b80120d520bac00923d505ce004915882db0024ad6416580121caa0b0c0092759053600483e8829700242114149801253020a1c009279d0506004946a827f00249e1413980122b0209ac0090fd5047e0048a6c823b00245bb41198012052208bc0090271043e0048b408217002458f410780122bd207cc00916b503de0048b6481df002435840e380121fba06dc00916e5036600487e4817f002458540b580122cc2053c27b002d01863e886911d0901663e9886505b21c82028c48714a5012621d8e888043010405f80210092098c02880590526298441c8a0d1426308c0418ecf187e3d745958c9d1692175460c80a71d0a2e5c4a886911295016602080210092098c6b087690f8e0162028c009279e0184896805080c300249e782631ac21da402cce7f170e1a445068a130d2628d46118ecf051a30fc31185f7126e122c40e86dd03bd012601080bf0082358c56a8839141a284c50a8c231d9e274461f804900c22c145958f5d193a2d242ea90c9014e218c34880592d51029e3d987cd2d5206c405e4061808200846b18839141a308c61f8a35007e17bc6b087c71f6e454c432843f0bf617dc4bb80a7075a18f409a81ff0d8a0c5a024c009008200846b18839141a308c61f8a131d9e28d405f803f0bde4f3c10a828d1eba1a442fd806312ee26549f88839193a28346118f5d187e28544e88a13123a28d405a804904560bec7ab96ab00b3175436295208043002405f804114da2dcc1aa8b87141a284c5058a17146a27a47678ba3116a035c64e805904c62d3c2ea80211682120c98c80890caa245474e83471b9e071c442880b060500860048263170e282c64e8ba314263b3c5068953000a29b424e834725de327c0448649122a24dc47e81531662036440e848b00be018401040d9893a1ecc3e5801d0916588a02cc00916e62e1c5058c9d017e283451a89e901ae1c1450b88b5142a27445d18a131a6e3b3c002835514da00fc02085ef04d62c2c7bf8b4f01ce175486480d916ca20cc06d863f06ea148c7dd854301ba2d0419883c126320794259843500b1037600490c914da12741a38c9f06ae341c3e281930bee1e348e340db80122d3c585841d1f963fea06cc009193a29b435f90f31c2634041bc86490caa271453b878b0d31035e0048b7316ee108c66e8ab91bfe3bd418085a927ca07144f640c980122d3a05fc0bf00b619f435c8ea5169102fe004804114da2dcc1aa8b871d761b2435c8a0d1426282c50a87fb000a3b3c69b8ba31a56274405f8263169e398466080c90cfe19ec1bc865514ee008205fc0090d7229b45858b4f1cc2175466080c90cfe0de445480bf176d031e3e686871d09030e5d184871896221a05fc6c72212178c7288cb12456070451f850f03fd02f61948e72816700243ea4031890200c2058c487213230c42c285ae815b00245b28af5081a237480e40a988ce1ec2053c7251ead021e33e8e848083002401f85ef163e291458c808704c61f1c73f8b870cee283461188650142026424e84811a164f4ca3b88850d661c143f884e109a6006422c846702e2040c0208bbf00ed026673f87c7170e28346118865032e4bbc5098ecf146a1da41d68691135a026404082d912ea3d5a050ce7f0f8e2e1c5068c2310ca065c9778a131d9e1da43648687014217dc04c81470101028673f8687170e282c9778ba314263b3c506899d146a1f1c3b482d905aa47c47048815103e20843798c9f01021c644c888c71852154c7b7839d0742220483640999072282c5d18a0d146a17dc2208911069e121c84c92b50b0a095a04ac18f1209021e0048b19163e00fc2f78af70ee248645098ecf0f8e39fc0438e990dba342a043c009163e39fc57b9219141a308c3e38865032e29149778a131d9e28d43b88691193a26b41358719088225dc16c86811ead016e5c382951419010e004813902421a34174806705c900fe0038293007e03cc0908043128e27cc00481390f8e04140c58347193e4bbc0278081010e288c4d489a5011e17dc22485e100b5023e21e822d2471021e91789130bed02063e281ff19c247fa021c009007e03cc09c8121020a062c61189130f8e218c97d8a350be2001462f8043021e036a01fc03f16260ebc004803f16b62d545898a551cfe2e1c3488693141a282c6118ba3245e32742fb8453023d00fe01f8b19000e00245b993bd10762834611829f187e244c64e848925de5aa201fc007010e0204149803e810f001c004835501020fa45068ad914da32741a389ad25de1f144759755023102060048d4f163d01ce669822e80cf002409c868d05d238d4093403f9076283462f8005184648bc0338a35020e00fa033c82100cd01be00489ad14da4eb431c8b64807f00fc41d4067903e1bd4379805b03b1013e21f869701c659ea021ca3518be308c56c899f245e4bec32f403f941a2b6441b8a0d184648bc51a826d2a3e16fc46b8ddb069a0fecaac92d8807b2f4444340339076282c69586c10af1009e270846709dd004e233840e8013009c01f8033002611a400486b9015a0b9c01e84972a5e) (q (ReplayFast.packedGroup 6 0x20e45068a17000a22d40158030809b1dd452880728087120c063403d802200f400882f7107228346118a0b174629340ed403d8eea2cca008c007002204140c58117093a0134090803d05d20d1c0ef804f03ae39e4021403d802200f410e81b9022e0134090868d000604140c5834725de013c034806b01ea0384033843d00f2149c6f7888314461b1436189a5023645fc11089b880f30494104406b8022045c346812d0baa0b6c3bc8dd70f66149c696846f066501a600887f1043604b416d82eb209a113c0b88a912d4a01aa033c0e10d1a219cb3d8a231046269452f403d8022045c02681210d1a04140c5849d007a0ba41a380670ac6013c246848f034203ac73d843d114d00f6001877f0022045c0268121023204141a3804f007a0544008811717360784346849d025204b42ea82db00d2149c6f78883110a289c36286c3091a2744160406987ba06dc01c846f0666365c1f0403d807a0412026c01100f6049c38d8011009a045c001812d00f6049c623816905d208742ea86fd023204140c587f1010a01a40af812b00f203ac0ee833d110d01e608b86770cfa0bac03c87db0ebe2a42042c44f25722f048268517153101ee0088003025a01340dc8779043a175408c811725de01ec04280f5009602746eb85271d76078a04ec12d0ef21754082818b022e19f4348869303c6149c5d489df13ea10f444188851e4223c42a14085906604b40dc87790baa045c31f80851bae1ecc2938d2d217e290413084fe810b18fc33b81c52312153a03dc011106604b42ea81050316045c3f8821b03c642fc520867d0d7214c41f289bb0abe03ac9b581dd068501360088003020a0134093871b00220414001804d05d2049c75381e10efe04b437e87f1043604544c392b900d203d4095811100f2396c4e68e591362221c461862c80f3086c08b86770cfa183c8c482eb1b1a4132034c011020a045c75381e10baa062c24e812900d2396c07589cb18463d740d040698436045c33b867d05d641340fa8626809b00f45cd81e11d7620cc3bf81e302fa034a01ec8330efe045c3f8821b042e4d5c520825103c201ec84c401d9076285466d8a13123a28346118777009a012c00e88d110ce06440ca83b2803b4b3c025801d007a17dc509891d03fe1f141828884807b20ec50a8cdb0d9e00f2026c7cf065a219416c8ab0805b0de4271401d8f9a1744742857f051d006ebbc80848023001c010801d0216047c24e801101ee058441d8a0b142a2e8c69589d1193a220c3f880c91a02442487981a10252044471280ad0bce1dfc03c80be802300740858347000e008424e86171066006c08380111426282c7678d371746327497789ad0e3219546108931019217543ba8ddf198e02fc01687f126ae0944316839d025e0274660401b8c2e001c010801d0216127409480c9240a17543ba8a13142a34dc4e88c9d25de26b438c88bd1842331c026801b0d723984680867f0341006e50589ad193a4bbc3e28ba314263b3c50680050252127403480f90036040464e811f11921a2c11380dc80d320cc37e863f018602d40349127039a071426489c2803b001c00e883b141a284c50a8cd318463b3c4e881e5148a41147878e8316221dd4680837903b21f3cbc4401d800e00740dd8af7152a28544e88a131d9e28346118777148a2c4497789ad0baa1a040ec86930c2a027a0f1c8331482119c4e141bb803a078c1b0401d800e098c419849d00420794522883b141a284c50a8c231d9e27444d68c9d25de195449888f5161a2c442ea87750a7200b43f8914d29e600743d981ba83cb20ec0f1ca0d1416308c0028ba30056076e9778267187e3d740eccc9d0f8a474c2fb40c78d92031c545402d85ae122c40d402b805600b468341d7987e244c97d85f6838f1b3c86341c598562622055c0ab16550706260851708b2161c2cd413b96a23b6459a411b927a334c1b9883b0209044e3d98e8480e701cc41d40d39386281c48140b18a1a2cda057c4bd00ed023e25e84c100ed02064f38306807f327c0584003804203cc001829302f2045c1328105022e1f1c5cc8a23090628a445a88bb144a3b3c4d49071031604b45d487f90e3230a4181847080070a4c0108081020a03cc01f81170f8e049c174849d031617bc0578a23144a289c4d4893d1cb226c40478ecf13a23a0c967834703be3d34001822b2e721c841b9843f103e231c45380d30235000e9678f4d0e3230a432a8931068e1f1c2458303103a0e842e988a70222044c3498003118e20c42f28e96815f045c917818b1f6e3d742fb81de81070ba416940818526008408b80f30f8e04140c580af037208ac926843d087e02040b4821b23e628d44f989ad064d020608b87c7037208ac926843f087a020c0f0818b0276288c51289a91d9e43f497789ad010217dc282812c82771c144198f8503760afc1e28467148d02be079808303c2045c3e3818b038205a4158821b2a9626b46ff86c3027604b42ea80af13be10fc2df41c1868e098c08b87c7093a04b40db81bb1446289472c808f1d9e327c5d4895125de1fe425041bb90c63e1433b8038836f09744018491057e4b2a041c1171806020c5fc8a23128e26a408b87c709be478c058413b8a163f3432a406b8e0a20cc0f8876507b60f94998829700d50026004813a836b002413b41b38012) (ReplayFast.packedGroup 6 0x4ffc697807880d7000c1e9837f02321bf403f841f00d601c40fa831080d7000c19483d306fe01ac03a807b08b20c440f9824c80ff219c0a48b9b090e0d3c3f8916a80d3283462f802b183e046a011c003004600041ae96f100cf20e424e8069025208fa011c00300020d74b7888391416284c7678a0d184617bc24e80231d0a219433b841f032e021403387330e6a184c10c80fd209a532c36286910dbe1b0c03f842f05aa2544591407f800a285466d919500fd019e0018005010a00041ae96f11072282c0118e85141a308c4328197083e19dc50a8cdb0bde1274033823d06b6357410c80fd0b2e465456581350186532a033c0030196165c28a873900cd032e001835d0c26096413a80908157000c82680fd2366184c28a853e810b000c002800106ba5bc441c8a0b00463a145068c2310ca065c20f8677142a336c2f7849d015a02ac042823d24b20d6c10c851701fa4654a65807701871b1434886df0d860b2403fc5fb0b7e110446f865517361ffc03f40858006021430980cb04b1008e00187b3015a02ac0748023047a49648a18c0929961afc0d9883301864ffa074c0030f661bf40428741048a532c35f81b30196023c30940cb800602443058493138502ae001835d0dfa1cf439d85c51292091411e85172286024426584bd0946033c30780ab025502b60018113232602b405780850dae0d6c3a880fd152e05ba057c0032202182c0578612815b000c37e873d0e7617144a483a9047a0f7c04884bd1206128c25440ab8c5206f203fc00516962bc40748b06800300047f0829301a620e45098ecf00fe3cf46da90b8813300141498fe1225a5a846f5954f02bd01fe0008fe1052620e45068a3518461274020828d00e701fc753405185263f845b783ad169501367f08a351846219479e804d084e2ccc59d8b350de2363a026cb2b0de20df2020cfe1051a08544328197165a2cac378952b015900ae52a812e8003000460e802a8067094c1574001800200ac24e8032807b31441464033852620e45068a35008204548a9811a8003185c149883914162e8c5068c23005602ac0288f1900e60004486402b852620e45068a3518460134ad4867701961ecc1468865032e03ac015809900662c845928b2716564efc65f803c8133000c38294c30fe2069412c402b852620e45068c23009a00ac00285ef052620e45068c2301961ecc02695a901d610141318a35051a02645d2944c81d706b433b800310661c14195882d0a7e119c0e94033852620e45068c5f0136308cad48a3501d6219497191c323c6065c59d8b35166e17c401940eb8a3e1f1c24a847d1675032e1498839141a308c02695a90cee028c20281510226000c71882590fe204e428d40a3800620cc382832b0a7e1904a61404d819603ac00182931072283461181230f66032c24e816b10ca107c051804c82d7000c09180cb012603aa0afc5070171048e065812301d50276001914308ce027422f81d281d70a4c41c8a0d18be026c0c18d2f01d5048e002849d052620e45098ecf141a308c091815f0fe2524473f87c723fe4bac432857b032e2e6ca7241238006044c8c980cb052620e45068c230e0a0f441e3809d0cee045443140cb80061c14419812302fa000c04980ca8247000c41987050246000c4198705002205ac656416d80061c144198cac82d703341ea85208023000c1e888330e0a0044089882d23260f1c29880cd013a18140d340c580060b848a187a908b21eac0b5807702da0adc062838e82fb5624119416b85c205aca3d84ca82bf000c38281130f560b846d19143280603f454b8090805700ac0a8c7c704bd04fe3e38aef05fe2d7a097c90d164900a610a93db03064ef49bf80290615046e6698006809b20e450a8cdb141634ac5068c23146a465408a8e8510ca065c0268ae329662c9c5958fb71c4a207c056404d9072285466d919501c2013407541159cea1f1cafd41138e0a01d4260800a821704f434196de820b320c7c241019bde2ba2075c83b14162e8c5068c2316be33c41c284df1f6e474424392b50bee1592070cd2f15d503760028d550d06218c16e85dd16424bf4635862b00c623844ca800d01c9034e41c8c8327b502b60028b2b00b2110204ec00308ce0cfa04dc1d114a9021600185170a2a1cdc033407b80ea1bfc8268459214d01e626f807394162e8c5068487040901ae001919300ee03bc122800306720e42034ca1519b6334c24e9195000d019e8a180912805013e33b8112809b43a48e54041800a2d7c3638a610cfa20ec6698528806300146aa8187199d00ae9de94308023000c07d9361097a13041e54007800a19f42c9400586ca000e0038005002205e4082818b022e0a1c0018347145a247c387893d1cb200c44b38c23172e35dc61f84831862327c3e6819515150016003800500561dd4588403d890600ca015c011000a2c3c0158af7066220e42418a17116a2834611810b148a536c9858fdb09620de40ec402b800a0044b2b8005002201043bf8b0f1072120c50b88b5141a308c0858a451066536c442930b1fb61fc4a7984f301364cc40d881d880431dd40644005800a008400880b2804320cc002801105ee008406487751072282c5d1810f090238b44428ef504a21fc408e83e526ae290409f4005807a004417b804d007a004417b80210e1e)))) (q (q (ReplayFast.packedGroup 6 0x13659e8047800a1bc4431819700020fbc8a98fff2a56016403186230882265449584811a1633ac9f285851b0d00a603c8b00804700147f0800107de20dc37d8a0d141628d46118ba3009a085421d8439277a05cc1da84810b0a1bc48f8952b07d9007e37d80cb1f9d001e00183d300020d64225800707160344b7d946d004602fc07c801f0eee06d2011c003003e00042258359000e5bec24e81292de208fc41b401f80060f4c00083590896001c1c58a9b01da59bc24996fb00ea0e24109851309ea0464188932d03e61172003c00300520004003802328da03e46b183ef003e0532014c0030002001c011946d01f2036c05f811f1ac60f4c2258359029a04645068a0b265a28d462f89e901ae3274064806f135a4bbc01c87c50cee0292011c003000e358c000946d093a0a745068a1518462744011802904f2001400083ef14c24ef46f785d51a7a244c04a86ec805300a45a493e31cfd008e002829d14263b3c6b1800107de295457f8b5500462d0c0c286810f8e018434984410df5001e001800128da04cc003818d01b60a745068a350296000c000946d019206bc023403198be308c018400780060a4c000946d026612741f7829d141a334c51a8c5f184601340238c1f000d011e001844b008e0be2026c0051fc20854212828d277a4f8c0cb937f0de201646f384408017041441b40018002002c94a8003001600041d3805f009a090c2a486fd0efe0194414975909e50136000800b2906118c000800b010a0a4c2028eeb0002002c0428293080a1f1c02f8a0d18460134ad4807b01d6028a02fc00b0116002c03f404195fe0f3c574402987722bf2011c3b915fd002e0058001011a000400596f1106e28345098c231a6e0c7c26f91d123c6470c0ec831914a10046002805f00d60a4ca0c856f0f8e3bb450686fb0d2e1a5451a80b907760ad2005c00300020e9c08c800b0dfa00ac280877f06fe3ae41218bff004620a401981670b2e13a403b919309e60cec92f84ce8017000c131849d0002002c14980c3106e283451a8c23005201a4049809d0022010444181130fe20b841e3409d893a098c005806901860a4c41b8a0d146a308c0148001074e04a411f805080d30a4c41b8a0d18be030c0c1809b1d4e555c15e93aa80a3000c07d8044805300a49eb40458006024c382811303360f2c25e809c8023000406394b28017098c24e80010526002c0359419106e283451a8c23005201040088d4f00bd00460018093002101061dd823e80533edc149814300820a348e8838509be0c74028400b8526098c00083a70252011414e8183142634dc005814101f203240c685d509be30c48f181fd0a89002e0018001074e011414e8a0d13d2308c24e80690052037400587b31eda011a005c45900ea1c145068c2300161ea433b87f107850376290801302d90116001883301f618fc9b0935b008a0ef42ca882b228610dc8c983cb0a62172c0fa959481970ed461d40c787760382062c4bd0c1d030e0a08161110d02d600185910b1e0962057c0f1000502361dc80be811711b40004085876a043a03fc003000201f494a80730c7e4d6c414914309d24aa4318407995f6127c57f4073811a000a035c3bb020d017e1dd8ae8808b000c31f819b257616549ad402b80060f442a4402380061dfc2614001800202d4064802b028231dc3ba804501ee20fc5068a0b12a62e8c96791e3038e3bd484c8f190c92022447e892b0045011600188330dfa1dd42019504805700040648775016a047c06d8839141a282c4a98ba323c605041a790bd1d4e2e6c84c8f19193e30c43f8864901121c6447e89151256008c65880f7106617e432c85e9040e1002011c34f026e081c15782cf00be46c2000c003000201ac41d8a0d18460114015868310c6008c3d9837f2de21f349dd87871aaa0b7462f85dd01162674486807301b9011603580790006000441d8a17116a283461180230f660dfc02293bb27fe2184a1b847b215a47f2022c00300021ecc035883b19a6008ca4194c30fe20b848a189ad1976240c0ff8b5114b2011459b407b8216218a03cc0231afa097a00ac0030efe3ae41218acb0a2a03f400a406b80d6008c60e40739072285c45a8023121a2c8457c8483066248ec0a380c680d735f4039806b004621940ad8f3c80e7000c035802300021ecc9ff837f2de220e45068c232776218413f9350803b0074583406b8006008c000948300d61ecc82680fd097a184c28a8739002b450c00a406b8006000401186fd06fe044c19480af0a2a450c4818885200614d43f886b30f560c54356873704960314171817509a500ce001904d08be1bf43bf80470985008e011883b14162e8c5098ecf141a254c611849d00d201ac3d9886510c605249f1842f0eea478c6da8ea71736426478c8487069e168c0e1871903fe30a447c892502a600cc09b406b80061274011883b00d2285466d8a0b1746284c7678a0d12a6308c000837f2de201cc742814923c642f47538f1902e6168c0e1806b0caa465447a4073804620ec50a8cdb141a308c03c919500e6532c9ff84df0d862e6c0e596a080e7000c011883b142a336c03c9195024a27445058d2b141a254c61180010dfa01fc430807305865d0441984031ee501ce41d8a0d184601ca03cc49d004620ec0348a0d12a6308c000812900d6) (ReplayFast.packedGroup 6 0x67c05c813501a22bc459e8c0116c100a60398007003e406c0478839141a28d401e80d31fc2577c24e8839141634ac5d18a0d13d2308c51a8e85008e065c003800107de2d8434886bf027252b440f8058803f01cc04780d90002007c0cf808f000e58045058ba3141a27a46118a351fc201f406980290099007e052809500f6055c0b3801f098206f40eb8609092602d42cd408f80060002039c07300020294794808e813710e4006408f800e20dc5068a0b184634ac09f8f84810b046403cc7050002001c052804303be00640d686b310f6428c80b88871fa23c6a039c0070002018c0528f290e0a20dc5068c2310c6219433b841f025e04ac0d2859d10f6126a036c09303bd018e382814d014a1ecc05181df1a5a05dc00b84c1097a03ec3318076802f006400b8ccb08b2057a030c215146a27a4131800f832e3f841468173277a47c437882d92a5616fc0a8898f001e08041b540299fc2001c03e83971d521bc40144003906602940a6800303b61c1c081808e80bf066c6d180c280ab006c764402f9fc2085401b8ec680371774341800107de20dc0188d3d1d86283421d8439005e317c611899d199e218c2c080630c56265447e8c9709ba006a018c837141a308c341803110c5010e24882bf033500c62ee868300020fbc41b8d3d1d86283416e802f0b0200c201bc6890d0e1c8402c81510406080449785e30ca61e545b04029800e04ac74288390cee2834036860c804701f4043401f82c606ea005c0c1000f0004052800b000e05ec3bb8055017d001e003800b003e000405289030165007e0058007010a043c41c8a13142e3b3c45a801f017e008c74c80070016043c1988085021e063c68586e10961008e005801f017e001c0428839142e22d406d87c90f96063c003800b021e0cc408f800107de42b435e80fc803f001c005810f1a16058400080070016021441c8a0b142e22d406d80a500e6017a006c1470085002e01486fd0046001c00080a5001a002c7c287671446195c6bd400d80521ecc0b596f1000e00a43d9816b252a20e4506899d1846317c00f80230cfa027c16e89930bba307c48987b7001900a601186b90cfa001c77694b08047001c00080a5004600a401b88631446334c1f9805580f206ba01bc029000202940118903000e007c3d9816b252a0fcc6ca8a0d05ba317c611809b25de12240ec80a108762cd2014c001014a008c48186fd000e007c01b87670eee05040144037806e007c00080a50046240ca4e8007106e1bec1ca8a13083e065c76781c716fe02dc0144037803e000405280231206527400387b30b061edc3e7816b26fe00a405e877703620e5497792cf00a9008e01b802310c616ec5114023803e4ef43b48023293a3bac50586bf000e3d341ca88870c720182011c01f277a1da433b8007000220cc0119295107228344f48307036e4dfa011c01f277a1da433b80370002029413180230e0a00e437d82bf1006107c06f80a9020605b201bc001003e02943d9814301461c1469681b102ee0354065803908f2508c17e80cd08b203ec0778a91006d032e00f8007030a028441d80cb106d02860038a0d1416285450b80b118be2e8c4e888b5093e028206ac7c72779007e003801f252a0354b788839141a308c7c28007003e4a54b788839142a274406a8ebb101214e206ac0dd0002035437e81290c2603c428b8739022904a626084bd022a023403b40f181ba02943078613038614540788195028a16f206ac007003e4a5400096f11072283461180dd014a039c06a808f02ee028c37d8863083e19dc0e686131b46473424c8ff909c1023e0a4808f0b55035606e898914c609d4260851a803f00040528079035e0714149841f01f6007c69e81430cee19f4051845902ee005a05bc00707361afc65d8b351d06121421c8bc681471ecc05e8142801b04a4635819300c617ec4ca88df001a028a050c5f502520ed42408885016e0a22002c0050141000e06a8002829f053c00141998332000a0efc2f90005077619a800283b70cac00141d786c6000a0e8c29b0005073e156800281bf037c001415d82ba000a0e6cc5300050096012800280bb017400140b7800a02da0e3d6fb000507160e7800283870e1c00141bd8576000a0ddc20d000506de68f8002836b3b8400141af8a92000a0d3c0051411055e0ab80028343171c001419b9166000a0cac35b000506461e38002831b082c001418789fa000a0c1cacb00050246048800282df05bc001417da286000a0aac155000505d61ef800282db3cbc00140938126000a0b5c37f0005059e0cd800282c71984001415fa356000a0add1b30005054600283ec829b3dec001414987d6000a0a0d647000504e60028440826f557c00141359d02000a097c2590005048ea238002823751b400141158d9a000a085d193000504168cf800281fb001425d40fba42a000a078d257000503b6946800281d7359c00140e99d22000a072ceb90005038607e800281bb03ec00140c78706000a061c38f000502e61c58002814b0d6400140a3800a039204ec455000502562258002811b0914001408b8486000a03fc235000501ee1e8800280f30f5c001406987a6000a00fc003000e00041ac81cf083e007a030c4811669017e00280f901922e8c003810f02524c640c78cbb1862221405b81630695)) (q (ReplayFast.packedGroup 6 0x22c3bf870503c2004400b8e0119621fc409380650069005e0008011001205ac019817901ca068428a817d12061312008c001000a00240b5803302f2078421382df050e1dfc00682630e0a2194700934d1c9a288c50e87f10ff61fe40df8e591872192404483f911fa24541518153015205f432b40098002004400b80a5001a3ca4004401780020784861801180020014079812d002e00040088003024e01b42d9401180220004002812d01e6005e13c81208023001400082df03c20a4c079800d04c600440bc8ba51c0239349a68a230ff61acc0ac89a91cb2134c17e803f08ce01f4174817d0049004603d805101260114029811301c2059c0c88077018e0b8419d81370e9a0a82006c00500021ecc3e3816b01e5001e000818a800b045c000c00500420014b78800700020044075808b02d60394b0087b30b2e283407d811518be308c06888630cee005cb05800d003e333c09d40178002022c0b580e50b2e0454003805303a100461498004801b0294ab580e91996134a005c6ff014a02547be815d209a36dc0ad40058002002c0038107001a03e4035883d141634ac00280a5120603dc0b08d5e801b002c0038107023e0014064806b001a043c0c7883f1416285450b8ba31a56336c45a92ef1862006438c801f01ee0444645852500750036005800700d6001406485ef020e047c387800101d602fc025883f1426282c50a8ecf1a6e34ac66d92ef005a003408e87f31bfe433c3f3865512e63b02006c00101d6001c083801f01ee0bfc08881df034604ac82680d10189002e0058005001a001c03e400d8002001c075901a80170034002800b0002029448182ed1dca0e5a006c001000a0294481802b0016001c41c8a1519b646545098ecf2d06001c0068c47003a2bc2006c1b316c22a14580400b800a20e40118011003e001c50a8cdb232a282c695800b00924bb40064011803e00440038a1519b646544e88a0d1846334c00b848325da327498c81f903d6076200bc0b116690056052808b02d61f6482680fb02e2048c0da956b002d004600086fd000e02940a6801503920044013809d01c2073a013c6fd209a060c03b87490381005600a87b302d5008e0338001000a077c3d987d9209a3a1400d81710cee029a00fc001014a240a00dc0fb014a03a420a81712a5100660038001014a22ec086841f01a2073a008c075011a03b2002c005002203e400381070032043c7258a17116a28544e883cd023e06740c78483193a4c643e2888509620cbc40882248033001406d800107de006408e817f106e283451a89e9029606a455c8dff125a3bd200cc005002203e441b8a0b0002010c04a80db014a06240ef8181007201ba008c0050022006408e818f1de9006600280db000e041c008810f079a2e1c5058d2b1746283451a811f00020294794818f01ee322c088835106a622146588f4d1042208c31081ff00c6217426d871e8023001400c8007020e00040528ebb106e1fcc505811d1a563ca40084019800a000404a80a5023220dc5068a3513d2035c03681df1e5201e407b8cbd1b6d004617f80f6800b001c00f8837141a308c00893db083e001400081990002004400f8837141a27a400c8b55029e2d5a00cc02300230014003801f0f0e004400d804100b62d52008c005000e007c41b8a0b1a562e8c5068c23002200a40e4802710c619dc00380310002001c269801909c2582c6968459020a038a013c0050052001c00f81c90a32000405287b3014634b40bb80d5013e107c24c887b15220ae401380b905fa06ac07f4029802200040028837141a308c04a81df0f66218c33b808480230004007c833036d001600f8837141a27a46118a351416098c002800f042a004401786830c9d004600f8837141a308c007806127b5003e0078007003e20dc506800500fa28d401e8a0b1a561e1c008805500161bec024809a80230004008801f000e20dc5068c23000a003c5058d2b174600a44318677004e00c63599433293a3e7c0804029800200440078007003e01f405280a302ee035404f841f10f6105c01382fd03aa116423380af01dd004638280a500fe096cab8400f803e20dc5068c23000212740998031001e0042011c837141a308c008c68d0429003e000950703bd0016131801f106e28346118011000a0854007813d0d06190a007c01f106e2834611821527b628d44f4800e800b001c008807d04c6007c41b8a0d146a00f43c38023003600145aa40238e0a000441b8a0d1846029401186fb10c6107c33b80391006097415f80df2ad60f9408140239066001c00080a501460354092817708f234f431a841f03aa105a008c263003e20dc5068a35007a284c7678c2318be00041f7849d026600447f093db042a065c34a813905aa026440a40118002007c003849d026600c4131804303be00440278038803f008c00f80731fc2001c80d80868047007c03989d900e63f840118263003e001c00080a507de12740b38571106e28345098a0b0df628d461189e91d9e34ac01e82150d1204e4975912d128a00dc17f9032804701cc0008029000e007c0398fe1004500a641980a5012a01ec0ab8167031a055405c80910a2214c427a82910506155c2c58297100a06f4266809700b9007e039800700020294047801f203620e40698a0d142a107c66d80290392) (q (ReplayFast.packedGroup 4 0xc0528576800b00042e480088007001c000800500120ac4001812101e604b414982a7155a35cc4ed86770101000e000800b03c2000c00085750011002e85e8009800e00040b440078002003c2ad8007000a000400480a5093a0254007812700221b1c2f1800b02421a0c0d389a51362357c07a80692ad202e2005c0010022003c0938009001a1c146588e5108ee1fc400581dc802300040078009001a077c3ec82e9196e006a007c00f00130014003800103c2003400481b905be121c00881790762109c1988d7525de23544b4896705463964611895325322e346e78f531862327c084825102b202ec0e5816f00ae048426c817d0122033a008c00103c2430c00081e1002217cc0068009120605f40c3801308ce1ccc0ba807102ca074a008c00d0e0a02b43ec904d0216038425e819501550036000800501e604b400880150002004400680a51e52049c3638559000200340528f29024e004409680090372025408d80f5009604441db8a891962034423b805e802b0ffc090401180020014096800d01e61f1c38282790baa048400181270e361fc40d2812f0cee04c2006c00901ce00340008082801b00240c38f2880130004002800d00121dfc0b5808b1f8a00cc8268011002a045406880e118aa0482008c001001205ac019828702f2) (ReplayFast.packedGroup 0 0x3800104363aec0038001000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473860 : (runProg 6 (evenMask 217) (s2473860,get4 s2473860 0) p2473860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h56 h58 h59 h61 h63 h64 h91 h100 h105 h112 h115 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473860 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u115 Z2844 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),(R Z2142 u58 58)⟩,⟨⟨(R u7 Z294 7),(R u63 Z3231 63),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z979,Z3948,Z979,Z979⟩,(R u63 (R u27 Z1541 27) 63),Z2334⟩,⟨⟨Z469,Z3469,Z469,Z469⟩,⟨(R u7 Z1124 7),Z4038,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1701,(R u121 Z2522 121)⟩,⟨⟨(R Z632 u69 69),Z3651,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1301,(R u6 Z1924 6),(R u115 Z2682 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3875,Z847,Z847⟩,Z1482,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z3970,Z1003,Z1003⟩,Z1590,Z2363⟩,⟨⟨(R Z521 u91 91),Z3515,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1158,Z4077,Z1158,Z1158⟩,(R Z1745 u100 100),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3707,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1965 7),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3905,Z884,Z884⟩,Z1502,Z2259⟩,⟨⟨Z391,Z3372,Z391,Z391⟩,⟨Z1048,(R Z3992 u100 100),Z1048,Z1048⟩,Z1626,(R u48 Z2389 48)⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨(R Z1214 u120 120),Z4100,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1823 u44 44),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3742,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1388,(R u71 Z2003 71),Z2760⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z945 u91 91),Z3925,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1520,(R Z2301 u61 61)⟩,⟨⟨Z437,Z3417,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),(R u48 Z2444 48)⟩,⟨⟨(R Z601 u5 5),Z3603,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1261 121),Z4127,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1886,(R u115 Z2644 115)⟩,⟨⟨Z745,Z3780,Z745,Z745⟩,Z1420,(R u57 Z2074 57),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z2862 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1460,Z2158⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3954,Z984,Z984⟩,(R u63 Z1549 63),Z2339⟩,⟨⟨Z474,Z3489,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4045,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨(R u6 Z641 6),Z3656,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1317 u122 122),(R u70 Z1938 70),Z2703⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2938 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3879,Z858,Z858⟩,Z1486,Z2205⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3327,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,Z1608,(R Z2376 u112 112)⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨(R u56 Z1172 56),Z4081,(R u56 Z1172 56),(R u56 Z1172 56)⟩,(R Z1769 u51 51),Z2568⟩,⟨⟨(R u70 Z676 70),Z3713,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1376 27),(R u7 Z1973 7),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3911,Z894,Z894⟩,Z1506,(R Z2273 u100 100)⟩,⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,Z1631,(R u63 Z2396 63)⟩,⟨⟨Z566,Z3575,Z566,Z566⟩,⟨(R u57 Z1223 57),(R Z4106 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1855,(R u115 Z2625 115)⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R u48 Z2016 48),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3183 u58 58) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z955,Z3933,Z955,Z955⟩,Z1526,Z2311⟩,⟨⟨Z446,Z3427,Z446,Z446⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z609,Z3616,Z609,Z609⟩,⟨Z1280,Z4135,Z1280,Z1280⟩,Z1895,(R u56 Z2658 56)⟩,⟨⟨(R u48 Z752 48),Z3803,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1424 u91 91),(R u57 Z2081 57),(R Z2802 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z2869 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z826 65),Z3861,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3311 u112 112) u120 120) u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z990,Z3958,Z990,Z990⟩,Z1562,(R u48 Z2343 48)⟩,⟨⟨(R u27 Z484 27),Z3500,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1144 71),(R Z4051 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,Z2545⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1321 u122 122),(R u70 Z1946 70),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3028 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3897,Z868,Z868⟩,Z1491,(R Z2217 u105 105)⟩,⟨⟨Z368,Z3335,Z368,Z368⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,(R Z1612 u64 64),(R Z2381 u112 112)⟩,⟨⟨Z533,Z3545,Z533,Z533⟩,⟨(R u56 Z1181 56),Z4088,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R u115 Z1786 115),Z2577⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,(R u27 Z1380 27),(R u7 Z1978 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z164,Z3097,Z164,Z164⟩,⟨Z898,(R Z3915 u100 100),Z898,Z898⟩,Z1511,Z2280⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,⟨(R u6 Z1067 6),Z4002,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1636,Z2419⟩,⟨⟨Z576,Z3589,Z576,Z576⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4113,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R Z1874 u5 5),(R u115 Z2629 115)⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1412,(R u56 Z2023 56),Z2770⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3200,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z963,Z3940,Z963,Z963⟩,Z1531,(R Z2326 u125 125)⟩,⟨⟨Z453,Z3436,Z453,Z453⟩,⟨(R u70 Z1103 70),Z4027,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1682 65),(R u57 Z2493 57)⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨(R Z1292 u58 58),Z4150,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,Z2662⟩,⟨⟨Z768,Z3826,Z768,Z768⟩,Z1430,Z2122,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u56 Z2883 56) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3866,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1478 u125 125),Z2183⟩,⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3962,Z999,Z999⟩,(R (R Z1585 u91 91) u127 127),Z2354⟩,⟨⟨Z501,Z3509,Z501,Z501⟩,⟨(R u71 Z1152 71),Z4056,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1741 u100 100),Z2554⟩,⟨⟨Z656,Z3697,Z656,Z656⟩,(R u27 Z1339 27),(R u70 Z1951 70),Z2727⟩⟩,⟨⟨⟨Z88,(R (R (R Z3074 u58 58) u59 59) u64 64),Z88,Z88⟩,⟨Z876,Z3901,Z876,Z876⟩,Z1496,Z2221⟩,⟨⟨(R u1 Z377 1),Z3351,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,Z1620,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨(R Z552 u44 44),Z3563,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1194,Z4093,Z1194,Z1194⟩,Z1805,Z2586⟩,⟨⟨(R u7 Z695 7),Z3733,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1384 27),(R u71 Z1997 71),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3101 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3919,Z925,Z925⟩,Z1516,Z2289⟩,⟨⟨Z428,Z3410,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,⟨(R u121 Z1249 121),Z4120,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,(R u115 Z2639 115)⟩,⟨⟨(R u71 Z732 71),Z3773,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1416,(R (R (R Z2063 u100 100) u112 112) u120 120),Z2785⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3207 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3944,Z975,Z975⟩,(R u27 Z1535 27),(R u48 Z2330 48)⟩,⟨⟨Z460,Z3443,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4034,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1695,(R u57 Z2506 57)⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨Z1296,Z4165,Z1296,Z1296⟩,(R u6 Z1918 6),(R u56 Z2666 56)⟩,⟨⟨(R Z789 u112 112),Z3830,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1450 u61 61),(R (R Z2138 u44 44) u58 58),(R u63 (R u56 Z2814 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u115 Z2845 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z800 1),Z3837,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1455,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 Z295 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3951,Z981,Z981⟩,(R u63 Z1543 63),Z2335⟩,⟨⟨Z471,Z3470,Z471,Z471⟩,⟨(R u7 Z1126 7),Z4039,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1704,(R u121 Z2523 121)⟩,⟨⟨Z633,Z3652,Z633,Z633⟩,Z1303,(R u6 Z1925 6),Z2688⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3876,Z849,Z849⟩,Z1483,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3322,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z3973,Z1004,Z1004⟩,Z1593,Z2365⟩,⟨⟨(R Z524 u91 91),Z3517,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1163,(R Z4078 u100 100),Z1163,Z1163⟩,Z1746,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u27 Z1347 27) u59 59),(R u7 Z1967 7),Z2739⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3906,Z886,Z886⟩,Z1503,Z2265⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z3993,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z560,Z3570,Z560,Z560⟩,⟨(R Z1215 u120 120),(R Z4102 u100 100),(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1824 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3743,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,(R u71 Z2004 71),Z2761⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3926,Z951,Z951⟩,Z1522,(R Z2302 u61 61)⟩,⟨⟨Z440,Z3422,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1655 1),(R u48 Z2450 48)⟩,⟨⟨(R Z602 u5 5),Z3613,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1263 u91 91),Z4129,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1889,(R u115 Z2645 115)⟩,⟨⟨(R u48 Z746 48),Z3782,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1421,(R u57 Z2076 57),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2863 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1462,Z2161⟩,⟨⟨(R u71 Z301 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,(R Z3955 u100 100),Z986,Z986⟩,(R u63 Z1550 63),(R u48 Z2340 48)⟩,⟨⟨(R u27 Z477 27),Z3491,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1132,Z4046,Z1132,Z1132⟩,Z1715,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z642 6),Z3658,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1318 u122 122),(R u70 Z1940 70),Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3881,Z860,Z860⟩,Z1487,Z2206⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3328,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1022,Z3979,Z1022,Z1022⟩,(R Z1609 u64 64),(R Z2377 u112 112)⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨Z1174,Z4083,Z1174,Z1174⟩,(R Z1772 u51 51),Z2570⟩,⟨⟨(R u70 Z677 70),Z3715,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1377 27),(R u7 Z1974 7),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z161,Z3088,Z161,Z161⟩,⟨Z895,Z3912,Z895,Z895⟩,Z1508,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u65 Z408 65),Z3380,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z3997,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1633,(R u63 Z2398 63)⟩,⟨⟨Z569,Z3577,Z569,Z569⟩,⟨(R u57 Z1225 57),(R Z4108 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,(R u115 Z2626 115)⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R u56 Z2017 56),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3184 u58 58) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z956,Z3934,Z956,Z956⟩,Z1528,Z2317⟩,⟨⟨Z448,Z3432,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4022,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z610,Z3617,Z610,Z610⟩,⟨Z1283,Z4137,Z1283,Z1283⟩,(R Z1900 u69 69),(R u56 Z2659 56)⟩,⟨⟨(R u48 Z755 48),Z3806,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1425 u91 91),(R u57 Z2083 57),(R Z2803 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u56 Z2880 56) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z828 65),Z3862,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z309 71),(R (R Z3313 u112 112) u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z993,Z3959,Z993,Z993⟩,Z1563,(R u48 Z2345 48)⟩,⟨⟨(R u27 Z490 27),Z3501,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1146 71),Z4052,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,Z2547⟩,⟨⟨(R u6 Z650 6),Z3666,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1328 27),(R u70 Z1947 70),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u115 Z3039 115) 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3898,Z872,Z872⟩,Z1492,(R Z2218 u105 105)⟩,⟨⟨(R u1 Z370 1),Z3337,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z3983,Z1034,Z1034⟩,(R Z1613 u64 64),Z2382⟩,⟨⟨Z538,Z3546,Z538,Z538⟩,⟨Z1184,(R Z4090 u100 100),Z1184,Z1184⟩,(R u115 Z1789 115),Z2579⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1381 27),(R u71 Z1991 71),Z2753⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3098,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z900 27),(R Z3916 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1512,Z2281⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,⟨(R u6 Z1069 6),Z4005,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,Z2421⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4114,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1875 u5 5),(R u115 Z2630 115)⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1413,(R u56 (R u48 Z2025 48) 56),Z2771⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3204,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3941,Z972,Z972⟩,Z1532,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z454,Z3437,Z454,Z454⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,(R u65 Z1685 65),(R u57 Z2496 57)⟩,⟨⟨Z618,Z3632,Z618,Z618⟩,⟨(R Z1293 u58 58),Z4151,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),Z2663⟩,⟨⟨Z771,Z3827,Z771,Z771⟩,Z1431,Z2124,(R u63 (R u56 Z2808 56) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u56 Z2884 56) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3868,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1479 u125 125),Z2185⟩,⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3965,Z1000,Z1000⟩,(R (R Z1586 u91 91) u127 127),Z2360⟩,⟨⟨Z504,Z3510,Z504,Z504⟩,⟨(R u71 Z1153 71),Z4058,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1742 u100 100),Z2557⟩,⟨⟨(R u70 Z661 70),Z3699,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1343 27),Z1952,Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3902,Z878,Z878⟩,Z1497,(R Z2222 u105 105)⟩,⟨⟨(R u1 Z379 1),Z3352,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z3989,Z1041,Z1041⟩,Z1621,(R u48 Z2386 48)⟩,⟨⟨(R Z553 u44 44),Z3564,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1200,Z4095,Z1200,Z1200⟩,Z1812,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3735,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1385 27),(R u71 Z1999 71),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3102 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z928 115),Z3920,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1517,(R Z2297 u61 61)⟩,⟨⟨Z431,Z3412,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1644 1),(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z583,Z3599,Z583,Z583⟩,⟨(R u121 Z1251 121),Z4121,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,(R u115 Z2641 115)⟩,⟨⟨Z735,Z3775,Z735,Z735⟩,Z1417,(R u57 Z2067 57),Z2786⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3208 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3945,Z976,Z976⟩,(R u63 Z1538 63),(R u48 Z2331 48)⟩,⟨⟨Z463,Z3445,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4035,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1696,(R Z2511 u51 51)⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1297,(R u6 Z1920 6),Z2667⟩,⟨⟨(R Z791 u112 112),Z3831,(R Z791 u112 112),(R Z791 u112 112)⟩,(R Z1451 u61 61),(R Z2139 u44 44),(R u63 (R u56 Z2815 56) 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2856 u120 120) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3839,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,Z2154⟩,⟨⟨(R u7 Z296 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3952,Z982,Z982⟩,(R u63 Z1544 63),Z2336⟩,⟨⟨Z472,Z3472,Z472,Z472⟩,⟨(R u7 Z1127 7),Z4041,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨(R u6 Z635 6),Z3653,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1307,Z1926,(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3877,Z854,Z854⟩,Z1484,Z2201⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3323,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1009,Z3974,Z1009,Z1009⟩,Z1595,Z2372⟩,⟨⟨(R Z525 u91 91),Z3519,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1168,Z4079,Z1168,Z1168⟩,Z1748,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u27 Z1348 27) u59 59),(R u7 Z1968 7),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3085,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3907,Z889,Z889⟩,Z1504,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z3994,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z563,Z3572,Z563,Z563⟩,⟨Z1216,(R Z4103 u100 100),Z1216,Z1216⟩,(R Z1825 u44 44),(R u115 Z2623 115)⟩,⟨⟨(R u7 Z706 7),Z3746,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,Z2005,Z2762⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3929,Z952,Z952⟩,Z1523,Z2304⟩,⟨⟨Z442,Z3424,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4019,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1656 1),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R Z606 u5 5),Z3614,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,Z1890,(R u115 Z2646 115)⟩,⟨⟨(R u48 Z749 48),Z3783,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1422 u91 91),(R u57 Z2078 57),(R Z2800 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2865 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z302 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z987,(R Z3956 u100 100),Z987,Z987⟩,(R u63 (R u27 Z1552 27) 63),(R u48 Z2341 48)⟩,⟨⟨(R u27 Z480 27),Z3495,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1139 71),Z4049,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1716,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z644 6),Z3660,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1319 u122 122),(R u70 Z1941 70),Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3895,Z863,Z863⟩,Z1488,Z2213⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3331,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1025 u5 5),Z3980,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1610 u64 64),(R Z2378 u112 112)⟩,⟨⟨Z529,Z3525,Z529,Z529⟩,⟨(R u56 Z1176 56),Z4085,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1783,Z2573⟩,⟨⟨(R u70 Z679 70),Z3716,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1378 27),(R u7 Z1976 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z162,Z3095,Z162,Z162⟩,⟨Z896,Z3913,Z896,Z896⟩,Z1509,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u65 Z411 65),Z3382,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z3998,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,(R u63 Z2399 63)⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,⟨(R u57 Z1226 57),(R Z4110 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1860,(R u115 Z2627 115)⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,(R u56 (R u48 Z2019 48) 56),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3198,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,Z3935,Z957,Z957⟩,Z1529,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z450,Z3433,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1676 65),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z612,Z3618,Z612,Z612⟩,⟨Z1286,Z4138,Z1286,Z1286⟩,(R Z1901 u69 69),(R u56 Z2660 56)⟩,⟨⟨(R u48 Z758 48),Z3816,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1426 u91 91),Z2086,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u56 Z2881 56) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3863,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),(R Z2169 u122 122)⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3314 u112 112) u120 120) u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z995,Z3960,Z995,Z995⟩,(R (R Z1582 u91 91) u127 127),Z2346⟩,⟨⟨(R u27 Z493 27),Z3505,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1148 71),Z4053,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,Z2548⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1334 27),(R u70 Z1949 70),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3899,Z873,Z873⟩,Z1493,(R Z2219 u105 105)⟩,⟨⟨(R u1 Z373 1),Z3339,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z3984,Z1035,Z1035⟩,Z1614,(R u48 Z2383 48)⟩,⟨⟨(R Z550 u44 44),Z3548,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1190,Z4091,Z1190,Z1190⟩,(R Z1794 u100 100),Z2580⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1382 27),(R u71 Z1993 71),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3099 u122 122),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u27 Z903 27),Z3917,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1513,Z2283⟩,⟨⟨Z425,Z3388,Z425,Z425⟩,⟨(R u6 Z1071 6),Z4006,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1638,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,⟨(R u57 Z1234 57),Z4116,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1878 u5 5),(R u115 Z2636 115)⟩,⟨⟨(R u71 Z729 71),Z3764,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1414,(R u56 (R u48 Z2028 48) 56),Z2778⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3205 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3942,Z973,Z973⟩,Z1533,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z457,Z3439,Z457,Z457⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,(R Z1687 u105 105),(R u57 Z2497 57)⟩,⟨⟨Z619,Z3633,Z619,Z619⟩,⟨(R Z1294 u58 58),Z4159,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),(R u56 Z2664 56)⟩,⟨⟨Z777,Z3828,Z777,Z777⟩,Z1439,Z2126,(R u56 Z2809 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u56 Z2885 56) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3873,Z840,Z840⟩,(R Z1480 u125 125),(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z3966,Z1001,Z1001⟩,Z1587,Z2361⟩,⟨⟨Z507,Z3512,Z507,Z507⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1743 u100 100),Z2560⟩,⟨⟨(R u70 Z664 70),Z3701,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u27 Z1344 27) u59 59),Z1958,Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3903,Z880,Z880⟩,Z1499,Z2252⟩,⟨⟨(R u1 Z383 1),Z3353,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z3990,Z1043,Z1043⟩,Z1622,(R u48 Z2387 48)⟩,⟨⟨Z554,Z3566,Z554,Z554⟩,⟨(R Z1212 u120 120),Z4097,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R Z1820 u44 44),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3737,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1386,(R u71 Z2000 71),Z2758⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3104 u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z931 115),Z3921,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1518,(R Z2299 u61 61)⟩,⟨⟨Z433,Z3413,Z433,Z433⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),(R u48 Z2437 48)⟩,⟨⟨Z596,Z3601,Z596,Z596⟩,⟨(R u121 Z1252 121),Z4123,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,(R u115 Z2642 115)⟩,⟨⟨Z739,Z3776,Z739,Z739⟩,Z1418,(R u57 Z2070 57),Z2787⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3209 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3946,Z977,Z977⟩,(R u27 Z1539 27),(R u48 Z2332 48)⟩,⟨⟨Z466,Z3446,Z466,Z466⟩,⟨(R u7 Z1120 7),(R Z4036 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1698,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1298,(R u6 Z1921 6),(R u115 Z2675 115)⟩,⟨⟨Z792,Z3832,Z792,Z792⟩,(R Z1452 u61 61),(R (R Z2140 u44 44) u58 58),(R u63 Z2820 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z2860 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3840,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1459,Z2156⟩,⟨⟨(R u7 Z297 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z3953,Z983,Z983⟩,(R u63 (R u27 Z1547 27) 63),Z2337⟩,⟨⟨Z473,Z3488,Z473,Z473⟩,⟨(R u7 Z1129 7),Z4043,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨(R u6 Z638 6),Z3654,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1312,(R u70 Z1935 70),Z2700⟩⟩,⟨⟨⟨Z35,(R u121 Z2936 121),Z35,Z35⟩,⟨Z856,Z3878,Z856,Z856⟩,Z1485,Z2202⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3325,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,Z3975,Z1013,Z1013⟩,Z1601,Z2374⟩,⟨⟨(R Z526 u91 91),Z3521,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u56 Z1170 56),Z4080,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1751,(R Z2567 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3712,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,(R u7 Z1971 7),Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3908,Z892,Z892⟩,Z1505,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u65 Z402 65),Z3376,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z3995,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1629,(R u63 Z2394 63)⟩,⟨⟨Z564,Z3574,Z564,Z564⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4104 u100 100),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1852,(R u115 Z2624 115)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R u48 Z2013 48),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z3930,Z954,Z954⟩,Z1525,Z2306⟩,⟨⟨Z443,Z3425,Z443,Z443⟩,⟨(R u70 Z1095 70),(R Z4020 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1659 1),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z607,Z3615,Z607,Z607⟩,⟨Z1277,Z4133,Z1277,Z1277⟩,Z1892,Z2647⟩,⟨⟨Z751,Z3801,Z751,Z751⟩,(R Z1423 u91 91),(R u57 Z2080 57),(R Z2801 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 Z2866 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z303 71),Z3303,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z989,Z3957,Z989,Z989⟩,(R u63 (R u27 Z1553 27) 63),(R u48 Z2342 48)⟩,⟨⟨Z481,Z3498,Z481,Z481⟩,⟨(R u71 Z1142 71),Z4050,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1718,Z2541⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1320 u122 122),(R u70 Z1944 70),Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 (R u115 Z3027 115) 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3896,Z866,Z866⟩,Z1490,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3333,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z3981,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1611 u64 64),(R Z2379 u112 112)⟩,⟨⟨Z532,Z3536,Z532,Z532⟩,⟨(R u56 Z1178 56),Z4087,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R u115 Z1784 115),Z2574⟩,⟨⟨Z682,Z3718,Z682,Z682⟩,(R u27 Z1379 27),(R u7 Z1977 7),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z163,Z3096,Z163,Z163⟩,⟨Z897,Z3914,Z897,Z897⟩,Z1510,Z2276⟩,⟨⟨(R Z417 u105 105),Z3384,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1065 6),Z4001,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1635,(R u63 Z2401 63)⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4111 u100 100),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1866,(R u115 Z2628 115)⟩,⟨⟨(R u71 Z723 71),Z3761,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R u48 Z2022 48),(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3199,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z962,Z3936,Z962,Z962⟩,Z1530,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z451,Z3434,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4025,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2488⟩,⟨⟨Z613,Z3619,Z613,Z613⟩,⟨(R Z1291 u58 58),Z4148,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1902 u69 69),Z2661⟩,⟨⟨Z760,Z3823,Z760,Z760⟩,Z1428,Z2117,(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2882 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z832 65),Z3864,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),Z2170⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3315 u112 112) u120 120) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3961,Z998,Z998⟩,(R (R Z1583 u91 91) u127 127),Z2348⟩,⟨⟨Z496,Z3508,Z496,Z496⟩,⟨(R u71 Z1150 71),Z4054,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,Z2551⟩,⟨⟨(R u6 Z653 6),Z3675,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1336 27),(R u70 Z1950 70),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3900,Z875,Z875⟩,Z1494,(R Z2220 u105 105)⟩,⟨⟨(R u1 Z376 1),Z3341,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,Z1617,(R u48 Z2384 48)⟩,⟨⟨(R Z551 u44 44),Z3550,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1191,Z4092,Z1191,Z1191⟩,Z1800,Z2583⟩,⟨⟨(R u7 Z694 7),Z3724,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1383 27),(R u71 Z1994 71),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3100 u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z921 u51 51),Z3918,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1514,Z2287⟩,⟨⟨Z427,Z3390,Z427,Z427⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1639,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z579,Z3596,Z579,Z579⟩,⟨(R u57 Z1235 57),Z4118,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,(R u115 Z2637 115)⟩,⟨⟨(R u71 Z730 71),Z3767,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1415,(R (R (R Z2062 u100 100) u112 112) u120 120),Z2784⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3943,Z974,Z974⟩,Z1534,Z2329⟩,⟨⟨Z459,Z3441,Z459,Z459⟩,⟨(R u7 Z1113 7),Z4032,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨(R Z1295 u58 58),Z4160,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R u56 Z2665 56)⟩,⟨⟨(R Z787 u112 112),Z3829,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1440,Z2135,(R u56 Z2810 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3874,Z845,Z845⟩,Z1481,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z315,Z3320,Z315,Z315⟩,⟨Z1002,Z3969,Z1002,Z1002⟩,Z1588,Z2362⟩,⟨⟨Z513,Z3514,Z513,Z513⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1744,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z667 70),Z3703,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1962 7),Z2733⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3904,Z882,Z882⟩,Z1500,Z2253⟩,⟨⟨(R u1 Z386 1),Z3357,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,(R Z3991 u100 100),Z1045,Z1045⟩,Z1623,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨(R Z1213 u120 120),Z4099,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1821 u44 44),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3739,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1387,(R u71 Z2002 71),Z2759⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3158,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u115 Z937 115),Z3922,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1519,(R Z2300 u61 61)⟩,⟨⟨Z434,Z3415,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),(R u48 Z2439 48)⟩,⟨⟨Z599,Z3602,Z599,Z599⟩,⟨(R u121 Z1260 121),Z4125,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1884,(R u115 Z2643 115)⟩,⟨⟨(R u48 Z743 48),Z3778,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1419,(R u57 Z2072 57),Z2788⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3210 u122 122),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z3947,Z978,Z978⟩,(R u27 Z1540 27),(R u48 Z2333 48)⟩,⟨⟨Z468,Z3454,Z468,Z468⟩,⟨(R u7 Z1122 7),Z4037,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1699,(R u121 Z2519 121)⟩,⟨⟨(R Z630 u69 69),Z3645,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1300,(R u6 Z1923 6),(R u115 Z2677 115)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),(R u63 Z2821 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473860 ok2473860)
