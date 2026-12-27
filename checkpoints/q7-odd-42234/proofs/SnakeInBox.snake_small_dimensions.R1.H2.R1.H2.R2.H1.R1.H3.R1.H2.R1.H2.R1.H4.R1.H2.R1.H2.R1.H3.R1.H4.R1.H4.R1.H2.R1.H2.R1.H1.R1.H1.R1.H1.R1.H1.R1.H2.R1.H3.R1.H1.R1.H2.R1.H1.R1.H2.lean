import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490073) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 109964048269376) (lf 12013854883) (lf 12013854883)) (lf 103916399665325) (lf 136903761928345)) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (lf 102816082665643) (lf 6644392003) (lf 14967087265)) (node (node (lf 5838675991) (lf 14362001413) (lf 5838675991) (lf 5838675991)) (lf 864788446912544912) (lf 972891882211819656) (lf 8120999977)) (node (node (lf 6241394717) (lf 14630469649) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 6107586579) (lf 140754200232120))) (node (node (node (lf 73733) (lf 3408169) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 13422690376) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808193998979228) (lf 120410684874907)) (node (node (lf 1712273) (lf 3342701) (lf 1712273) (lf 1712273)) (lf 7315234853) (lf 117111478853827) (lf 1153043564894748832)) (node (node (lf 10330320810210796666888) (lf 1187847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 837768498751226002) (lf 1053962173398212802) (lf 68727060930661)) (node (node (lf 2214846491) (lf 102264782405656) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 1531270608053633044) (lf 7449862207))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 136353804124246) (lf 96218610196643) (lf 96218610196643)) (lf 105565935583406) (lf 16980353243)) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 14362001415) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 15906611405) (lf 9298226494919463764140)) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 1540282755446358038) (lf 3227907))) (node (node (node (lf 1286277) (lf 3227973) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 138553901154406) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389089) (lf 6376087639)) (node (node (lf 117108525670547) (lf 1089553) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 8486466157489772093574) (lf 130857387475110)) (node (node (lf 120407060603027) (lf 10200743953) (lf 120407060603027) (lf 120407060603027)) (lf 1396146674166186006) (lf 16040845519) (lf 7584194609)) (node (node (lf 10805813401) (lf 126455917625396) (lf 10805813401) (lf 10805813401)) (lf 33539064504349) (lf 119311441764505) (lf 3293453)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 125357211287616) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021021) (lf 51133398278171)) (node (node (lf 1433759) (lf 3440987) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 13624729795) (lf 17248805073)) (node (node (lf 87421443301523) (lf 15301640197) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 113813212455107) (lf 7583899689)) (node (node (lf 10805813403) (lf 15435874321) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 14295916691) (lf 208915598770236))) (node (node (node (lf 1122437) (lf 3244331) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 119860995244116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592303) (lf 990912328639266970)) (node (node (lf 5570207763) (lf 3408241) (lf 5570207763) (lf 5570207763)) (lf 11611234469) (lf 125908377182403) (lf 6778806307)) (node (node (lf 10330428900450345582600) (lf 11274616839) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 29140480991253) (lf 6241755205) (lf 13429734148748914294828)) (node (node (lf 2080595991) (lf 117657945423896) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764056) (lf 121510330785989) (lf 7382745150))) (node (node (node (lf 7379382255801213173892) (lf 3522871) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 15705260122) (lf 783718705347707014) (lf 783718705347707014)) (lf 1581121) (lf 121510733455517)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 113812943986883) (lf 129757741613220)) (node (node (lf 7969822190145161576584) (lf 15301640199) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 6375989319) (lf 7584211023)) (node (node (lf 8191210140627843104918) (lf 126455112319016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 122610110881991) (lf 3449251))) (node (node (node (lf 1679533) (lf 3457353) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 16643981424) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 6376054815)) (node (node (lf 117110136316053) (lf 11274616837) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 4899512329) (lf 6913040457)) (node (node (lf 120409073868947) (lf 12080021521) (lf 120409073868947) (lf 120409073868947)) (lf 4362543157) (lf 14027448521) (lf 679987)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 136903762043081) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 136352327729216) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 12765561280206010400794)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 1613893) (lf 17248788689)) (node (node (lf 711652314142883974) (lf 1916933) (lf 711652314142883974) (lf 711652314142883974)) (lf 417811) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 10805813397) (lf 917521) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 14698569923) (lf 141304224653501))) (node (node (node (lf 73735) (lf 3522863) (lf 73735) (lf 73735)) (node (lf 8412526040113757855876) (lf 14227996756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592287) (lf 68725718605901)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 125908377247941) (lf 1876069)) (node (node (lf 101715631349911) (lf 12482723847) (lf 101715631349911) (lf 101715631349911)) (lf 11363446580124630417428) (lf 13758980293) (lf 139104127639757)) (node (node (lf 6375596055) (lf 15704719384) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 990910679573217476) (lf 141304224751809))) (node (node (node (lf 630801) (lf 3522875) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (lf 11806208975238779568160) (lf 16980353237)) (node (node (lf 46732801155093) (lf 3441021) (lf 46732801155093) (lf 46732801155093)) (lf 91277957943850287122169894) (lf 127007486189767) (lf 7449927719)) (node (node (lf 50031738707987) (lf 1916935) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 14027448519) (lf 13503521126143398363182)) (node (node (lf 10625473221738958618640) (lf 138549740404776) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 999917878962176198) (lf 3383707))) (node (node (node (lf 647185) (lf 3375445) (lf 647185) (lf 647185)) (lf 828759099802173604) (lf 9445602264933327044768) (lf 14967070879)) (node (node (lf 7822230218758660702340) (lf 12482723845) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737416605737) (lf 110514274869385) (lf 7584145449)) (node (node (lf 981886983952621714) (lf 12885426193) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543145) (lf 5839167571) (lf 2039929)) (node (node (lf 6644080675) (lf 117660227125306) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 16711885013) (lf 3358995)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 119860189937736) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 121510733439131)) (node (node (lf 663569) (lf 3424613) (lf 663569) (lf 663569)) (lf 3020251173) (lf 55531042054213) (lf 1153043565163249872)) (node (node (lf 1253401) (lf 16643981317) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 14832345237) (lf 16912449553) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 51132995624981) (lf 140754468831420))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 125358687682646) (lf 6912548903) (lf 6912548903)) (lf 516143) (lf 12839352759550854397980)) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 8412670172895966150788) (lf 55531981545509)) (node (node (lf 101715631349909) (lf 13422362631) (lf 101715631349909) (lf 101715631349909)) (lf 101716973740197) (lf 14832771277) (lf 1135037413930598604)) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 3162371))) (node (node (node (lf 9887797121271134814212) (lf 3408193) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 138553766936676) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421881) (lf 139103053717709)) (node (node (lf 86321931657363) (lf 1105925) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 127008023044291) (lf 15973802182)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (lf 3422871575) (lf 14966972619) (lf 131407076245678)) (node (node (lf 106113677910169) (lf 116560312827956) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 999917328870719638) (lf 3178765))) (node (node (node (lf 647215) (lf 3539285) (lf 647215) (lf 647215)) (lf 828759099802157192) (lf 5570601027) (lf 122610245099679)) (node (node (lf 1677910035) (lf 13422362629) (lf 1677910035) (lf 1677910035)) (lf 106114751783085) (lf 119310502109321) (lf 8121098341)) (node (node (lf 4093878299) (lf 14227767313) (lf 4093878299) (lf 4093878299)) (lf 8120639529) (lf 6107619411) (lf 17181909176)) (node (node (lf 11208532131) (lf 15704997946) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 136903762026649) (lf 3227927))))) (node (node (node (node (node (lf 286727) (lf 3522841) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 116561118134336) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 9150562459341049888920)) (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 13356277955) (lf 14967054545)) (node (node (lf 5838659603) (lf 14362386518) (lf 5838659603) (lf 5838659603)) (lf 1466419) (lf 972891882211803272) (lf 6778593321)) (node (node (lf 4093878293) (lf 14630920282) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 14430150867) (lf 2072701))) (node (node (node (lf 172037) (lf 3457321) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 136352864600136) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 125907571876035) (lf 1153042465383121056)) (node (node (lf 10330428900450345598996) (lf 1187975) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 1679437) (lf 68727060930637)) (node (node (lf 2214846487) (lf 105563317338136) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 12544200348022960848916) (lf 901214))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 105565935583390) (lf 14832853149)) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 56630687883331) (lf 15839568068)) (node (node (lf 7969714099905612644488) (lf 14362402902) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 8707854109071898132676) (lf 1135037413527748780)) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 1540278906820018198) (lf 3285391))) (node (node (node (lf 1417349) (lf 3342661) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 1917040) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728441) (lf 6376087631)) (node (node (lf 117110136283283) (lf 1187973) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 8486466157489704943750) (lf 130857387475110)) (node (node (lf 120409073885339) (lf 10201735192) (lf 120409073885339) (lf 120409073885339)) (lf 1396149973103722518) (lf 8781650092566125297862) (lf 13577312605488510795824)) (node (node (lf 12953329821) (lf 15704948788) (lf 12953329821) (lf 12953329821)) (lf 68723570860085) (lf 14564384969) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 52232909905947)) (node (node (lf 1695903) (lf 3277149) (lf 1695903) (lf 1695903)) (lf 129204361715875) (lf 14161600707) (lf 17248805025)) (node (node (lf 118207768879251) (lf 15301910628) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 120410416455883) (lf 8120770601)) (node (node (lf 10537361557) (lf 15436226662) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 14698602707) (lf 208915598639164))) (node (node (node (lf 1220741) (lf 3260715) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 125358553464916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592287) (lf 999919527894007962)) (node (node (lf 1812127763) (lf 3457393) (lf 1812127763) (lf 1812127763)) (lf 12684992683) (lf 117111747322053) (lf 6913024067)) (node (node (lf 88520954929301) (lf 11275395112) (lf 88520954929301) (lf 88520954929301)) (lf 31339638464533) (lf 7315497029) (lf 139104127639781)) (node (node (lf 4228112411) (lf 119856968712216) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 121510330785941) (lf 7382745150))) (node (node (node (lf 7379454313395251101828) (lf 3359035) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035920284480454790) (lf 14630649946) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738356260897) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 118210990497987) (lf 129757741613220)) (node (node (lf 7969822190145161560200) (lf 15301927012) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 7449731143) (lf 7584210991)) (node (node (lf 1318945) (lf 15704850472) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 119311441649815) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 3539273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121808009) (lf 16912449648) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595545776) (lf 12913148743045081579550)) (node (node (lf 117110136348821) (lf 11275378728) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622121) (lf 12101424440460528091144) (lf 6913040425)) (node (node (lf 837756402579759250) (lf 12080783412) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 14027432137) (lf 203416228479026)) (node (node (lf 2617548835) (lf 105565599039546) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 119311441666201) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 138551351017536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 12765570287405265141786)) (node (node (lf 139273) (lf 3342687) (lf 139273) (lf 139273)) (lf 1053937981860438178) (lf 46734143692867) (lf 17248788641)) (node (node (lf 963853893275631750) (lf 1917061) (lf 963853893275631750) (lf 963853893275631750)) (lf 3959840803) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 12684894365) (lf 1187952) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 14698569875) (lf 141304224522429))) (node (node (node (lf 188423) (lf 3211569) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 516155) (lf 68725718605853)) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 7822338331541218279556) (lf 6778806309)) (node (node (lf 101715094462601) (lf 12483354682) (lf 101715094462601) (lf 101715094462601)) (lf 11363464594523139899412) (lf 14832738507) (lf 139104127639725)) (node (node (lf 6375858207) (lf 10201464856) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 990910679573217428) (lf 17249050817))) (node (node (node (lf 237573) (lf 3277117) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 15705342052) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779502624) (lf 14832803997)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 127008023060679) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 1917063) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228325399) (lf 14966989007) (lf 131407411994831)) (node (node (lf 10625612834976808796176) (lf 102266661453876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 846779546229620890) (lf 999917878962176150) (lf 3178761))) (node (node (node (lf 647175) (lf 3391829) (lf 647175) (lf 647175)) (lf 792726454291169416) (lf 9445602263833815416992) (lf 14967038159)) (node (node (lf 7822230220957683957892) (lf 12483338298) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 62126769446957) (lf 119311039013063) (lf 8121016393)) (node (node (lf 1286173) (lf 12886089792) (lf 1286173) (lf 1286173)) (lf 4362543129) (lf 6107603027) (lf 25233924152)) (node (node (lf 2886000675) (lf 119859250413626) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 14564368537) (lf 3178773)))) (node (node (node (node (lf 1597603) (lf 3227943) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 121510733373595)) (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (lf 7315234859) (lf 55531042086981) (lf 999920078052524192)) (node (node (lf 18143619768341) (lf 16644087928) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 129207314768067) (lf 129758144315562)) (node (node (lf 14832607389) (lf 16912621692) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 51132995510293) (lf 140754468700348))) (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 126458199326806) (lf 6912532515) (lf 6912532515)) (lf 516127) (lf 12839492372788972978204)) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 8412670172896167501956) (lf 7315693637)) (node (node (lf 101715094446217) (lf 13422878792) (lf 101715094446217) (lf 101715094446217)) (lf 101716973740181) (lf 15906513101) (lf 1135037413930598572)) (node (node (lf 14966595743) (lf 102265856147496) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 1761367) (lf 3187075))) (node (node (node (lf 1286289) (lf 3440961) (lf 1286289) (lf 1286289)) (node (lf 3288670247) (lf 15705358438) (lf 3288670247) (lf 3288670247)) (lf 106115691421857) (lf 139103053717661)) (node (node (lf 99516071190675) (lf 1089543) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 127008023109831) (lf 15973802150)) (node (node (lf 102815008792731) (lf 16644104312) (lf 102815008792731) (lf 102815008792731)) (lf 4228177943) (lf 16040714443) (lf 7584211053)) (node (node (lf 10805829785) (lf 117659824472116) (lf 10805829785) (lf 10805829785)) (lf 35738222026797) (lf 14564384981) (lf 3195149))) (node (node (node (lf 9961593105864873607174) (lf 3359063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 6644342851) (lf 1004422578034032798)) (node (node (lf 47830433718291) (lf 13422862408) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 972891882211819716) (lf 7584129097)) (node (node (lf 6241361947) (lf 14228267092) (lf 6241361947) (lf 6241361947)) (lf 8120639513) (lf 5839151171) (lf 140754200232120)) (node (node (lf 11476967587) (lf 12483166266) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 16711885001) (lf 3375385))))) (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 801734203301724323) (lf 117660629778496) (lf 801734203301724323) (lf 801734203301724323)) (lf 139100906021045) (lf 1794139)) (node (node (lf 1433735) (lf 3359067) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 13624713411) (lf 17248805081)) (node (node (lf 5838725143) (lf 14630469637) (lf 5838725143) (lf 5838725143)) (lf 434227) (lf 1663051) (lf 8121098313)) (node (node (lf 6241361941) (lf 15301640209) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 14698586323) (lf 68726792364093))) (node (node (node (lf 303109) (lf 3162411) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 138551887888456) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 999920078253867162)) (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307651620) (lf 117111747289283) (lf 6913040483)) (node (node (lf 10330428896601853558792) (lf 10200743943) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538661834789) (lf 5167996997) (lf 68727060930605)) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 1531274456545656852) (lf 901182))) (node (node (node (lf 110512261243017) (lf 3473719) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 105565935485086) (lf 121510733455565)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 56630687948871) (lf 15839568036)) (node (node (lf 7969822190145161576596) (lf 14630469639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 1695823) (lf 1957999)) (node (node (lf 14966579351) (lf 119858042454056) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 1540282755446259734) (lf 3350935))) (node (node (node (lf 1417373) (lf 3211591) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 16644915320) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728433) (lf 6376087583)) (node (node (lf 99516339658901) (lf 10200743941) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 1646665) (lf 7584145509)) (node (node (lf 102815008776339) (lf 11274616849) (lf 102815008776339) (lf 102815008776339)) (lf 1396149972701069334) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 12953329817) (lf 12080513076) (lf 12953329817) (lf 12953329817)) (lf 68723570860077) (lf 16711885015) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 15705047104) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 12765570287955625001034)) (node (node (lf 1695919) (lf 3342685) (lf 1695919) (lf 1695919)) (lf 129205167055019) (lf 14161633475) (lf 17248788697)) (node (node (lf 118208171548823) (lf 15435874309) (lf 118208171548823) (lf 118208171548823)) (lf 483379) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 12684861595) (lf 1916945) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 14430134467) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3309867) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 126458065109076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 532543) (lf 1810525)) (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 125907840344261) (lf 6913024035)) (node (node (lf 84122774184073) (lf 12080021511) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608782372) (lf 7315628109) (lf 130307900350669)) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (lf 1116998273120665752) (lf 119311307415701) (lf 7382745150))) (node (node (node (lf 237585) (lf 3391803) (lf 237585) (lf 237585)) (node (lf 1035923583082487942) (lf 136354072559706) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738221944865) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 3391869) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 127007083520195) (lf 1892455)) (node (node (lf 1269787) (lf 15435874311) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 7449862223) (lf 7449927759)) (node (node (lf 35736342749209) (lf 11275206696) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844221098) (lf 122609976631495) (lf 3514795))) (node (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 138555109113976) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545760) (lf 14967070935)) (node (node (lf 6641530511650192507012) (lf 12080021509) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695688745) (lf 114912455614661) (lf 8121098343)) (node (node (lf 981871590655615122) (lf 12482723857) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 941365585509941392) (lf 1728691)) (node (node (lf 2885984291) (lf 109963645616186) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 136903762043033) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 122610379350219)) (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (lf 1417261) (lf 55531042021443) (lf 17248755873)) (node (node (lf 963857191877664902) (lf 917509) (lf 963857191877664902) (lf 963857191877664902)) (lf 3959840787) (lf 120410416439491) (lf 130857723322570)) (node (node (lf 14832378013) (lf 16643981329) (lf 14832378013) (lf 14832378013)) (lf 136902151184565) (lf 8043744303020015894674) (lf 139104127525053))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 138552693194836) (lf 2751782947) (lf 2751782947)) (lf 4228341807) (lf 68725718556749)) (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 8412634141899923931268) (lf 59930162520133)) (node (node (lf 119309428007063) (lf 12885426183) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608667668) (lf 15906480331) (lf 139104127590605)) (node (node (lf 10805829787) (lf 136349643374616) (lf 10805829787) (lf 10805829787)) (lf 11584834534455803985946) (lf 972894631594852500) (lf 17249018049))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 15301738596) (lf 22542605918217) (lf 22542605918217)) (lf 11806208975238511067168) (lf 16980353229)) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 118211393151171) (lf 13208364209366475784230)) (node (node (lf 10404368998033204142098) (lf 917511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825524759) (lf 16040730831) (lf 131407411994799)) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (lf 855786745484361882) (lf 972895731106496662) (lf 3211529))) (node (node (node (lf 385055) (lf 3424597) (lf 385055) (lf 385055)) (lf 828755251310133384) (lf 1597507) (lf 14967038111)) (node (node (lf 7822230220957885309060) (lf 12885426181) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62126769446953) (lf 114912455614601) (lf 8121016361)) (node (node (lf 2214830107) (lf 13422362641) (lf 2214830107) (lf 2214830107)) (lf 8120705081) (lf 5704933443) (lf 141303956054201)) (node (node (lf 6644097059) (lf 125356808634426) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 136903762026697) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3309863) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 122610245066955)) (node (node (lf 1319057) (lf 3195245) (lf 1319057) (lf 1319057)) (lf 3288703013) (lf 97926681079912863791333380) (lf 1153043565163249824)) (node (node (lf 31338296188951) (lf 16912449541) (lf 31338296188951) (lf 31338296188951)) (lf 12550824099) (lf 981897982156300482) (lf 130857655943338)) (node (node (lf 8117414157133615939732) (lf 92369177608216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288604825) (lf 1531274456545771588) (lf 139104060407996))) (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 15705227350) (lf 6912598055) (lf 6912598055)) (lf 106115691405487) (lf 14832853205)) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 1630279) (lf 7315693605)) (node (node (lf 119307280490633) (lf 14227767303) (lf 119307280490633) (lf 119307280490633)) (lf 103915996995733) (lf 14832738501) (lf 1067481769849749676)) (node (node (lf 10671579287) (lf 105564391079976) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 52232641470487) (lf 3195139))) (node (node (node (lf 1417361) (lf 3522881) (lf 1417361) (lf 1417361)) (node (lf 3288670245) (lf 15435956326) (lf 3288670245) (lf 3288670245)) (lf 141300197744829) (lf 9298154428528259072156)) (node (node (lf 117108257235091) (lf 139269) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 7896134315035445444742) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 16912449543) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820838) (lf 14966972615) (lf 62129856946225)) (node (node (lf 12953329823) (lf 119858847760436) (lf 12953329823) (lf 12953329823)) (lf 68723839311931) (lf 119311441764553) (lf 3244301))) (node (node (node (lf 1302673) (lf 3408215) (lf 1302673) (lf 1302673)) (lf 1342097980676988962) (lf 5033746499) (lf 14967087321)) (node (node (lf 2080579607) (lf 14227767301) (lf 2080579607) (lf 2080579607)) (lf 106114751766697) (lf 936859236700815496) (lf 7584129065)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 5839151123) (lf 16711876792)) (node (node (lf 12013838499) (lf 136351925076026) (lf 12013838499) (lf 12013838499)) (lf 106115557187741) (lf 14564270233) (lf 3408153))))) (node (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 119859653066816) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 52233044189211)) (node (node (lf 1695879) (lf 3391835) (lf 1695879) (lf 1695879)) (lf 129205167038635) (lf 14161584323) (lf 14967054497)) (node (node (lf 84023517438318590189256710) (lf 14630821978) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959857203) (lf 1486230763086635074) (lf 8121098281)) (node (node (lf 6241624093) (lf 15302008932) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 14295916739) (lf 208915598770268))) (node (node (node (lf 565253) (lf 3195179) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (lf 4362592315) (lf 999920078253801626)) (node (node (lf 3422724115) (lf 3342703) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 125907840311491) (lf 6778806339)) (node (node (lf 10330428900450345598984) (lf 10201653272) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661834773) (lf 7315497035) (lf 68726792429613)) (node (node (lf 6375612447) (lf 116558433779736) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764072) (lf 119311307530389) (lf 770110))) (node (node (node (lf 6198790635083801870468) (lf 3506487) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (lf 105015844126878) (lf 139103053766869)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 98531217785703672605851654) (lf 15369535652)) (node (node (lf 7969822186296669536392) (lf 14630838362) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 6376005711) (lf 7584211047)) (node (node (lf 14966841503) (lf 125355600674856) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 119311441748167) (lf 3416479))) (node (node (node (lf 1679517) (lf 3342663) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 16913350780) (lf 97318121824393) (lf 97318121824393)) (lf 141300197728417) (lf 6376054863)) (node (node (lf 117108525703317) (lf 10201636888) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 40136939708425) (lf 8121016421)) (node (node (lf 120409073901723) (lf 11275477032) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 14027448525) (lf 811059)) (node (node (lf 7084274890716363292816) (lf 136351522422836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860061) (lf 14564384921) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 12885819456) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 12765570287955625000986)) (node (node (lf 927837191354318982) (lf 3277151) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 945866985711370435) (lf 14832836769)) (node (node (lf 118208171532435) (lf 15436128358) (lf 118208171532435) (lf 118208171532435)) (lf 417827) (lf 120410282221763) (lf 131407546245291)) (node (node (lf 14832345243) (lf 1917073) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 14430134419) (lf 141304224653533))) (node (node (node (lf 1613957) (lf 3522861) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 15705210964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592303) (lf 68725718605909)) (node (node (lf 82814444134824463330082835) (lf 3359091) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 125908377215173) (lf 13060754226330580041762)) (node (node (lf 101715094462613) (lf 12080701492) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782356) (lf 14027432139) (lf 130307900350637)) (node (node (lf 4228112407) (lf 126454038577176) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 121510330671253) (lf 17249050873))) (node (node (node (lf 368657) (lf 3440955) (lf 368657) (lf 368657)) (node (lf 1035923583015338118) (lf 138553095848026) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 11806208975238779568176) (lf 14832804045)) (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 118211393167559) (lf 6913024071)) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (lf 846776247694688404) (lf 14027448523) (lf 7449927727)) (node (node (lf 35736342732825) (lf 136350717116456) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221082) (lf 122609976533143) (lf 3547567))) (node (node (node (lf 385041) (lf 3211601) (lf 385041) (lf 385041)) (lf 6789194545579406164104) (lf 9445602264933595480224) (lf 14967070927)) (node (node (lf 7822122132367603810436) (lf 12080685108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446959) (lf 119310502125765) (lf 7584145481)) (node (node (lf 981886983818403986) (lf 12483436602) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639541) (lf 1728595) (lf 1720498)) (node (node (lf 3422855203) (lf 116560715481146) (lf 3422855203) (lf 3422855203)) (lf 68723839311917) (lf 14564368585) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 117661166649416) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 121510733439179)) (node (node (lf 401425) (lf 3309923) (lf 401425) (lf 401425)) (lf 3288703019) (lf 46734412161093) (lf 17248690337)) (node (node (lf 963857191810515078) (lf 1089648) (lf 963857191810515078) (lf 963857191810515078)) (lf 12550840499) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 12684861589) (lf 16644186232) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 1744981) (lf 140754468831452))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 119861129461846) (lf 3154452519) (lf 3154452519)) (lf 4228341791) (lf 68725718556701)) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 8412670170696942895236) (lf 59930162520101)) (node (node (lf 88520954912905) (lf 12886007872) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447603) (lf 14027432133) (lf 139104127590573)) (node (node (lf 10805829783) (lf 138548666662936) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 990909030104334484) (lf 141304157634752))) (node (node (node (lf 630829) (lf 3375425) (lf 630829) (lf 630829)) (node (lf 2751782949) (lf 136354743648356) (lf 2751782949) (lf 2751782949)) (lf 11806208974138999439392) (lf 16980353181)) (node (node (lf 83418980732527781374738436) (lf 57349) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 10404369013426501156891) (lf 1106032) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228276247) (lf 13893198023) (lf 131407344681134)) (node (node (lf 10805829789) (lf 109963242962996) (lf 10805829789) (lf 10805829789)) (lf 1548349) (lf 999917878962077846) (lf 3227913))) (node (node (node (lf 647199) (lf 3490133) (lf 647199) (lf 647199)) (lf 828759099802173576) (lf 4765294659) (lf 122610245099727)) (node (node (lf 1237015) (lf 12885991488) (lf 1237015) (lf 1237015)) (lf 91880723694654925561987088) (lf 119311039013061) (lf 6912811049)) (node (node (lf 1946378261) (lf 13422960712) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 5704933395) (lf 17181909208)) (node (node (lf 6644129827) (lf 126456320278586) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 119311307448473) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3375401) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 15705112648) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 122610245066907)) (node (node (lf 1450129) (lf 3309933) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 112713432342723) (lf 1153043565163184288)) (node (node (lf 84626873552489231146975240) (lf 16912523388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12550824083) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 1531274456545771540) (lf 1153060608667254972))) (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 14362214486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 14832853197)) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (lf 3288719403) (lf 47833655337027) (lf 13134568224772871192612)) (node (node (lf 101715631349897) (lf 14228185172) (lf 101715631349897) (lf 101715631349897)) (lf 99517816152213) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 12819095707) (lf 109962437656616) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 1540282755446358086) (lf 3219847))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 136354877866086) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389105) (lf 1826911)) (node (node (lf 99516339626131) (lf 1187845) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 8486430125394151096454) (lf 15503769766)) (node (node (lf 102814874558611) (lf 16912539772) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103820822) (lf 16040714439) (lf 7584210993)) (node (node (lf 106113677893785) (lf 125356405981236) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504365) (lf 136903762043093) (lf 3260685))) (node (node (node (lf 1433745) (lf 3424599) (lf 1433745) (lf 1433745)) (lf 1342104577746755618) (lf 6644359235) (lf 17248805085)) (node (node (lf 47830836387863) (lf 14228168788) (lf 47830836387863) (lf 47830836387863)) (lf 797232803100295312) (lf 972888033719779464) (lf 8121000009)) (node (node (lf 4093911069) (lf 14362484822) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 6107586627) (lf 140754200232120)) (node (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 16711884953) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17b43be40538202014a2b3c5670a8521a62c2876e906f0c5c3b747cb804a008c1828b1a80a724044398052823b0c5c1fc834880a70084011811d12320dec3b988c30f9a200409488c10f9621a407e80f700a6237401388d703a6203448a87bb0fca20dc3d287a3087201ec5c285490a8e178c5b2483791ba235c41b4873823a03dc48c890110e6178c58e47ef91261f1603d87c50fdd21ce48c837b0ee622ec3e38873120210b45c08b30823b040408e4b9387c60eca5bfc58b16fd2e4618c876e823b240408e85e516ab0d9c3be411d9202179408e4b458ed2168208ec11d0eed236624184de823b047446c4a8395521dba08ec42d023a23663da88f48c230c14198411d92021794480811d01ee2d1447e87af123a24545c088710fa2221446c801f16aa1e9c3d283dd0cbe1d1447885d3122215bc2c58a83120a2b6431785050c212e06013802317012d1648080f716892e3e202879c971b05a41ea4b8b881e1e6a5c4c74d0f452e1632f8663170a174a5c3ca890f152e162c58904823b040408e4b83895e1b0a544ca8910712df6544887496f32d5c47e4b6589d623e25b0c4d30db12d0e1ac87fc95e30b8404748378e921d2c03d435586b2216208ec901023a008c0108b4311ea0d541a9835716ca2d8447a8023004204a43fe87c7106e2bc25b9c3950ef52d96011802116f92d865bc891886b3233c41b4355823a008c0108b7316ca0d541ac81290ffa20043e387cd106e230c5b08af1804a008c5784b818b422b942b7890516ff19b42e94b6596e6047407b8b6506ce0dec3bc891896e70474011802116e60d545bec12910021f3446187b516c12dee1cf877c96e7047407b8b7296f31dcc5bbc12911862dd644a880096e72d941bd87b512312d960138023004204a43fd87fd10021f443e387cd107e21cc4618b6496872d0c4804b71895e1b1a5b7c4d30bad2db625585b096d720fc46a88568f931f2445e4805918e20125a1c373023a008c0108b4302512da60e3844496cf1e9c2a687a4968720043e688c30ffa1f1c43987fb0fa220fc07b802700462d0c2168b658f4e0d743b9865f0ed224642d08add11f92d0e1ad8b4296c70c5c1e74b438ffe1f2442d8b428fcf01ec0aa87e7100f23244034b43968611525b0c77312310476080811c96bf17d43be4b5d8b7e152c3d14b5b8e921e8a5acc405079d2d4e012802307da0cd441b8b5310712d5e013802316992d56439887516a71f1c3e4885911a21e94227875d0f112d4611286c4969f12c40354b4d8ae216825a5c3dd0f15208e3e5882296931dac41a88d5115d19de33b85190c552d1e25285b096771cdc035411d823a10b40d4805311ba00042198153100a1eec40681d2966f0e7c3bc4b2d8cbe1e8a581c8cf11992bee2f2881f8f6a1dda08ec901165a2464581811d01ee207a574c5df0ef92b96013802315d120862ef8776903f2cdc4768b3b11d2207c1ae8769104223d41ca877d0bd22bea410c027004a008c0108ae504be20843e388730b4223f45a2cb2f15b9207e0128021107e1f4440f825f16871e943af891496830e543bc4b3f8b06175259ec5e90eed2cee59b88ed0bca2c2259cc75b0f0d2cde0128023060a0cc41ae8b35953220d2596c9011606047407b8b2c9667197c2e94b2d965a1da43b98027004622ec3e388730b422cc647e85830bb6174c597c65f0f4d2cb61ae8b27964e20fa595c7450db52ca658c832c964f1f44592c8b90ee52c8e28d862a96431f3c41e4b0386b608cc5818b0712192c7e58b8872963b23e4382891496370cc458cc837162f1f1c58ac8bb0ee52c4e208806a96231f3443b4b0f90ee2c3644a883a9617233c4394b0987321df2583c6db160b1d143d24b03922a2c063a387a48f871f0c0aa4aff8f76209413e4afd8be21dda40dc8b710352bee47c870912292bc6578877895f30ec4425c7d110952bde012802306612bd62698ae695e712bc2814af1872a0cc44764aef8e561e62576c5f50eed2bae03d87e70f7f1efc413827c95d315cc2d04ae78b0617742ea4ad195a220da415c40f08e51f0e40587c3105609f2572c2f512292b8e26986de95c3228c4154adf860e0f8c1964ad58a662b5256ec5830bbe174a56dc6c70d8a14fc2594ad78abe2b5a56cc28f0e392b5e172808e95ab14d43cb4ad38eda0f043124ad1919e22ea44dc8ad11352b3e19682070d912b362ce84910d852b2e05d876e959316243b74ac782d21892562c43f079d2b0e080835e9583040455fc0d1157b17042cf8ab3956621ea55dc5410e292ae61e5876e956f1f1c41b832e956b032c2cf4ab38fa221c2558c7d110f616fa54ec00904222a72557c5930b220072556c64b00d52aae2048a9695530c7418f801c954f1c5c38e82b90a6a01aa552c7e70fb701643df87da95471ee40044aa18a361c6a54fc009153b01643dc88c70fb12a6e45c8a9991aa20fa54bc7330e6201aa54ac4330f492a4e3908a9187da1e22547c4d30ba114562648515091d08f611d823d151b002403d87bd11921f9a545c7e700f52a263e488d0950f121438a4a8586ea283a541c58d0b1e0072540c2430dbd29fe10b834c94fb1bb45074a7b86ea1dca53cc2250d8d29de4f086ed13c929d651686ed146129ce1b7837513a929be5378a7194ae297c3728a6894df29bc52886ed14a929be37386f914b9) (ReplayFast.packedGroup 6 0x1e943a2874713161b6c3be823306ce0d8a579c67d014220ac04e805b00be30cc350865d191e25cc3da899315e6265a648c8ad12ed323e4bf8983191b19845c04c4b8142026c3768c4b0a012bce62f88ad8142026c57948ab915a22aa645c7af0d41322624286c2986720ac6198997190f1ebc3bb4c8595520a42619c82b0cfa028404e8c330f1e1a82641c14b12c530ce4c9882b1306028404d862d1866262c328897b0ae61b0c248870512ee140425e84d312fe19845594c81840e1b1263fc31b0edd2c362c185d0905719f4346882b12fe2f0c2f18c7890ef21dc586832e985f109c3d24ac18e56263a55fcc2b06bd20ae55f899700be016c2f8865d0bfe258c4bd89830af21a3403f807d0c5a1984560896b105625cc222810106e63074216887d1102233c44a8887108e183c1af814d06060c34617482b813e02741ca882a8b2b005c00d859498fb2a644384c7b860e0cba55fcabf0cc2260a619c6ed13251fa63f4807a957f016c02f8abf186619742f9837b12c530ce346836f186625aa55fc9830af21dcc55f85fd18e92afe45c88d510f62afa63cc97718ef31bc4cb4c7598de25da639c70b12cd31c61c3877298df1c144c94c6d93261be44c34c6b8b062a3a634c85908a1217600c816910b9319e10386c698cb1db428d8aa1079618aa631c71f0d8931861f1878a8f8f1f1c4664c5d8b0e1dba58bcb17119919f662e867d010201f431e867a98bb19fc33e8821132e264c62e85dd18bf1c144bb4c5d93261be44c380a10136264c3828af312ed316e3c5820f18b3234c590832c98af1d6438a4c55931631244bb4c53813a026c1b3836f06f625ac4b185e101d2052a628c305065919f633e899297ef259c4b5822504f11f3621687aa8cfb19f43e6865f17ed313e39586c2989b1b944c34c4b89a6262a602c6ed13152fde622898b180a265c382897709a62fdc3d14c05813e02745c087a712e6108c21987b118093126050809b188f134c2f48500988b1d1c3d14c438bd21df2620c0d1066130fe3bb8996987b22fc4214c3b81a230e658f859e986f221430687a30a0a30d63a28715131d30ce04f809d06ce0dd4415897298630e343b94c2f96b225ba3e6c67d00be016c336865c8cfb197c33e87cd185b2e044b94c2b910222544234c2390fa233c4584ab38b7e2acc2ce4abf983a258a3e8c14912c51f364bd897f157e265c3e6865f0c5a1f444b18c23184f0dec3b94c238ae2308a60cc37b18461dca3e8c5710142027404d814902860e740628967181621c43e8887b0b7e12f43858c189807108c3d34abf8cfe1dda55ec42d06c51f3607b897b12fe15c432f862d013a026c613896b0f9a265c2e08abd10f6031406887d112c622e4601814a8f9b25ec316865f184e25ac07b897f0ae21f3455f89628f9b25ac07b897b12fe15c404e809b00fa248c08b83050162052c1b383a112e630a442387cd11021702614c42d06bd309e04e809b00fa248c6138c29132e04541cd814a985303dc4bf85710142027404d807d1246170443d87d110e21674248811502960e5c4b3870b0a0625da613c0f712fe031455ec571157930965b288b89847305445c4c218ae2307260fc6c3130d307608085c098370c141974c198a0225da60bc871182b04043e8887b0b813046608832e982715c42ce4b35966a0d7a608cb651069303e2c9816a981b0e643bc4c0b8ae2167a604c6410f35217628f862a8f9f1f3c42e4c07861a0d7a602c46f07fe25ba601c3670ee530062bd87ba97ff04045fec42506bd2fee18c831b00392fe641f88d50ff52fde3a286d897d30d9c1b18361085a0c145f444e78b86139c0924bf5839e033409147bd91921ef2552caa500f52fce25e85c297e304042e14bef82020d825f6c30506bd2d360688b4c97d70f642284be992d60e444b94be787020c1c1ec832c8fb31f6402c4be58cbe1a7a551c57101a2167a3ddc7bb15452f8e21183d708dd2f8626085be97bf1be44c94bdd87da1e2a5edc0d1065d19de2c58676914b01ec3a887ed112222923d4c4270f51107624285310971106e20e806508352f662c2862497af02ec0884b1388262c4a5eac53b0a6e1b0a5e9c58b0b0619725e8c2470db52f365e68bcf8caa1cd43cb4bcd96762f225e5c1e30cae1a725e4c7970f32195c5894bc78a7a12ca5e2c5fb0bca285a5dacbb5178a26fc37e8a1a978b1c2437d89c697870274050897f0bca1a825dacbb514a92ef65dc87350e6e2ef25e0c02d005e23ec3818bbf8d8e242a5decaad00d62eee209879a97731e5c3cc841115592ede1c1804102512ed6510870313992ece5d98a1d0e0627225d9c6e90dd626fa556c64d15592ec61ce81e502912ebe207834a975b134436c4b3f8bc22cfa5d5c0e70ca616e25d4c4a30d8d2e9e1c087728c2300940118610974b0bf413c47c78f8e22ec53d4ba3848209d25d0c71f0d852e7e11986e2973b12f43714b9b895e16e25ccc2b500d52e5e21687a496f30e6c3bc4b5396161692598cb3112320d9c0298b1b11c92cc648c8b53166223b402988e5172e24040128023060a0cc441d87cd10ee1ddc2fc8b78972f014c47285ed0eed2d4e48c8b3111da1ed43d788f5123a24542168b52972b10b42274b858cbe2e0621687a690ff22fc43f4b6591aa21ea598c05311ca2c761cd8b1b8bfe1df246ec39b10e7)) (q (ReplayFast.packedGroup 6 0x34563da8a329a271cb438a85310d85344646688ba99ef1d1c5168cfd0f6a289c5198d1106ce0e741c889a719ee2762688c747145a1ed451986f9145633f4513846919b607944ec89a706de33de63881011172235441f887b19ed343e0e083ce9a1b15e45134d0b952e1e62684c2870799322e645807a9a0f0ab41494d058a621b22681c3f50f15340616782cd06b9033606683f5065d33fe0c2832e99cb023c5548ce499fb24fc4bd88ff0e8a1d1c51686d90db6136c26c82450486023c00e867503ba059408781c899cb33f41e747e180b222443f04bdf83321a6a34ac4690d161a540f181e503ba2f7c2e98ce50eda0f3a67ec165003933ee66d89d899f30c14080836d06c230ac2e24cc99552007466483ce86b70d6c09147e58cce01ec3f587e51146231c40887d30086049409380cd03a51ef63de800890c322dc4304cd5818a0cba669c04519a6335267bc7450db61b6411984bd06c21da42e14cd38bfa07940a58cd308d91dfe300877e973b1d143d08b9c99eb02cc0c580f2973b2e742e24cf380d61cb46664cf1840207fc1e64cef955233b626686d8919b233c466878899a702c46694ceb8c021df2674c97b11fe0f5c1ff83fd07f60cb451a806b040e12b43c4871f0d95339e2b5869a99cb2dfc2e9858f02d9338e14783cc99c3132c2ea4cdf862e0f3266ec2070659336e112811c97bf06dc2338bde99b3132c2e84cd786de276266ac04503ca17f40a44cd387f20ff40794cd18af228a2667c15f079d333625686c299970f541e6818d154d1cee1b3836f13b20fe423447398e7201a439d4cc981821dba663c30d08660eca662c06700ca1cf2661c5850c8e1e6c5ec8cc18c460ae40c68ad500d532fe26886de8887070c0e38adc8883110c0448440997b10ec65dc6690f4d32e632d865900d532de32a865700d532d60338069083132ce1a68349032e03ba658c9f907ba283256dcadb195f00bc3634cad86e232ae186842506b932a6181876e916322c43b54ca784321b12578c03d15e13296015802f0b69328e15884189943160c2ef85b2993f1894313848d0a3d32763528a5a992306343144c8b918e1f9262fc4850a3d308e3b58c230b7d3136015802f0b6d30fe02e8af398da265a55cc30706592abe1d0877890eb0d14363405d80ba262c33e80a1013a2abc35085fb10ea25da557c84300ba262c2dd80a10136248c040868d13262abc4bb8c4d0a06140425184e2955f01744c588758dde264a19cc10111aa21ec2e1405d9056210c33e80a1013a026c471805f0c5a190431e899b12f615c402e89770bf6140428184cd0d42124425c87b512e61df461f833880bb210c33e898f105619044cd863d12f615c42dd807f00ba248c040862d09ca2ae43a289931892261c43a87b5172e25ca19cc8e312461e1c5ee871f12d60ce436248758142027c04e88e312461a842ff89630ef22abc43a88bf11a21e943c3878b08461c7c1eb86c508de0ce45794aaf91c6248c2cf859d01a21244557896a98931c8424c8787187f2df42ce4bfb917e21d255cc6d909ba006c2c8851b0e3a18ac55c8290913322fc44c4aaf8d8e0ce619c821f155e1dba421c82b12fe210c4cb8c3f0bda162c3b789230cfa2fec2ec807d17ad2fee415897f0b1619f403f88e3124602043b78bfb0c56322c1e58aa909b2263c3ac871c97f720ac4bf858b17f6210c4cb8c3f0bd225dc323807f00ba238c491808100be122428f84b31326324462f872b189132462f4897713260204244805f0a3e1c3464e4c498df6261a3ffc8bf0ffd30fe33e882b12fe210c4cb8bfb0b1617443238c3f0f1e264c2c5807f00ba238c491808118921d646484c4991c6017c62484d912ee12cc64ec6fb183d30fe4218c3e99371ec43bb4bfb97f6210c4cb85e512fd32662168c92992f0e943be4c958b161dba5fdc67d12fe210c4cb882b0b16174c07b85d11336028404e862d0d421ed44b9842d192625ac3d289930b161d1c4c584d917f5324e1828bdd06d2323a635c5dd18d52fa65f4898a9923317c4c74c8f91a2321661e835e9087210c4bf484990be212262fc76f0e2a1c5c28d82031909210e421899297d31b9c379898712ee17745f44c05884611ba421c82b0b1630143b7867d1056162c2ec884300fa248c5eb85eb18bd301660284d318bd322e03e805b017f02fc0b54c738e56319262ac5e318bd314e3a28716986712642d24bfb91c6248c5fd876e95e72bcc4b547d186ce0dec3e84bdf82222f5c05c83ce90871c146258976905719f4050809d00b6017c4158843130e30cc32e8c8b17be265a619c651186530de050809b0a0130ce42189830c5a30cc61b89969867261c619899312fe1bec3728c54986f210c6364c338af2266c4c3805d00be264c3a187210cc21e1c46588d5186d2bce5ee89729507090c36d4843905630cc02d805f0cba266c579867d0c5a210c4cb8a8313162fa63798c909507265c2c1899b0ba2174c269897715062fa44b54a838b06174426c8a8311a222fc45e8c530ee52a0e471892318c22a0c4b74be981ee266c4cb8c73013e026c11286c504f209cc38f82330f0e234461e8be89087160c050809d0d421ed456e89731326323c4b7884317ba20dc4b5484381ee264c5aa88d1117e210c21683630f4a08cc3a287470db6262a647c0f7084e2d2c46888bf1086) (q (ReplayFast.packedGroup 6 0x23a00ec957003922fe4a1801c916f24fc00e48b5926e0072459c95f003922c64ad801c915f254c00e48a39276007244ec92f0039225e493801c912b253c00e489192960072443c92b00392216499801c9103251c00e485592460072042c0850039020e041801c807f00fc00e403d807a0072043c087003900ee01d801c80b3215402c407b912201ea3efc8a30fbd1f0645187c0801322dc0044817916e205a3fcc8b70ff11fd645b87f48faf22dc3eb486d9192227242fc8c910d9209e4648826902b232440a4825918e20923f5c8bf0fd5214646788b0909b233c4434831919e21323f1c8d50fc502be46a80ae905f235444242d190be0b42152c85f0549200e42f88508fe3217c40147ed912a22023b5c8b50ed51fae459876a8fc722bc3b546af912e1aba168c83105a10a9641782a4815f1fc4057407b8fda01ea3efc7eb00f501663f180588fbb1f7402c47c18fbe0162004c7c1001133de37686f5139a08943798b71144108f601a823c90bb164c42e47b9804a1ee25fac37f17e91dfe1d1877e96b30c5c5ac4bcb8f662f2a3e5c36f0f95041e019810683a702540e941d1812a074206bc02301ad0bde04b82f684270094109423f806a08fa263c037098d1276013849c8acb02642b240438042010a06ac02301a933be1ca811c99b7027c6774bd78722336a46cc03f11b12f1e0178bc689c700ec5eb44e1807e138a26ec03f09b9137e01f84e0896f00fc26f404b805e12da01cc039009515b6050856c81db00ac07640f1805603c2077c02b01dd03ce01580f285ff027c17f41e7813a079a023c039008d012601c804895af00fc56b41118076044208ac03b0229044e01d8112849b00f41264249807a092208bc03b022d12ce01784b281eb00ac07a4301813e0c02118c02d0461092e01e824a849f00f412744b9805e12e225ac02f096912ee01784ba845f00b4117422b805a08aa116c02d045908a6016822899eb00ac67a4c5f8a62317a20ec02f08392fce1b1835f04661da45f986e08f731a9435586ad0012084c3dc88c7102533be153830099d31cb43624ce580d21082669c045029120fe28c871a84cb28c466982648e77136c3714265946620fc132893f12f610f421f873b011d33760ef847299a72cdc13287b5107e24fc4bd843d087e023c5188a330e771cec26887051429333e37c8a2a999314643a987148e771cec36c4aa98a32158a41fca2d04ca108c5808a30907b0db456146dd873e1a563da877884cb099450a86dd166e099450a87b50db9099634a8b37146609943f2ccc91455099634a8cdd166e09941fd897b11fe0ff403583f913b220fc256883d073a269c519836f1552134c3f24aa9895a1b7c13182690d9614ec27e483d8d2a2cdc13283f913b228cc1b783fb12f623fc1fe806b0d2a337441f8cd30ad62aa426985e309f52006688877284cb1a5459b880112f6337434a8265127e11ac23682fb03ba023c39dc753145d1a5634a84650f6a28cc233873b199e28ac1fc89d9060a33bc42f883d162e33a2667ca3319931be45184aa98fca269a34accdd0f6a28cc51886f91456099449f897b11fe1ecc400869505f60bf46728ccf155233da400ca3314621be45158cdd04ca24fc4bd88ff1002333c5548757197e090c1318ba919912aa6397870f0e5a1d4c68d83d090030b8c16f86df079a133455446958f6a28cc67d883f127e336c23489d903ca269c34a87e594661394224825112f223f449e8a2702021dcc46187a3112a19a440087e519fb10e43d24cf7999e33f43634ce58432098467286de99e701140a54cdd99ee3372677c8c50ee5333e36186c5199e12b4111806a90f71c3c362426599e6099450a8b370dbb21ec519426584ca0ffc51a83f913b20c141fd897b11fe0ff403583d719e628c459b8a330df20dbc51584ad0d861b1c38f820718b21e22132ccf3127e25ec47f8d1905f60bf45188cdd19de0f3c1e68b3714661be451582650526090c10c86dd0d8e13442568d1b811e056c0354cdd94ea337268cccf3127e25ec47f846b073e28cc68c8a7499fb12b439f4ccf8d861b1425182191552333c00e4cf38f6a28cc6798cfc99f70d9c1b78cfa99e71ed44bd88ff1a360ff41fd8cf300d534761968839917e20e245ec8bf117a1dca679ca3314621be46798a2a9a3733dc49f897b11fe346636d82451a31345e3308a289a2b088c3624cf78f6a29d45194cf39a2628ba41fc93f12f623fc3a28cf7107e0bf45188b37146629d438286f9142a28ac517826507fa33ca132ccef19960a3c17e82fb19ca0f3c68b86dd0e5a0994035818908d920fe67b8a31107e28543828cdd966e28ca41fccf7107e0ff44bd88ff07f601ac518875b07f227641ff8a35060a0f5c59b8a3306de1be451584ad0f1228bc468872d117e1b2c41c8cdc99fb285443dc705146120fe5188cf708d60e7c519839d14ea0e444ec8305134e0d9c67e8a270ee6040445c88d5107e21ec1b0835f04662e7267bca310e8a33dc17d84650e8e34545164d198db61b646788ce49a2f1c5c362828f04c2339436e4d15927e25ec47f86db0db233c41308ce5142a1bec5158cc909061b1a672c4d1099a339267bc75b12f623fc67b83d707f20ffc1fe846707f6276451a806b060a28bc3c488d1117e20e468a87050df21cec1968a151456081c39684ad0d95) (ReplayFast.packedGroup 6 0x6b41648aea9b872c0c4204055860e232c42583b105920ecc46888391c6e01ec3ef8a8b105a202c02a85771b8605541048dd09c830e0c5ed4e3f95120cba6cccd991be938f625785b49c7715ec2df4e39960636ea71bc023004a0cca71ac89f0e5138ce1d08cea9c63370c428447f88fe131a717c5e9151d38b62138d6f87b235ba715c709140138a62fc83a10ef9389e3848a249c4b17d46eb4e179c2e188a711c6c911aa1c6a710c8d50d89387e0d1835e9c3b1bb44e4425d87b2097270dc709144538662198ac29c2f07043144e158fbe2042709c18b016603b2708c18b0b6d383e41888589c1b0d646dd4e0b8e16288267fc30719fd1f9e183832f07660ec406581ad0fcd3826395879c99ff0f8467f4e078e0e28c2702c52d0fb5380e4ca8e018e0e26426ffc72b0d9137f61d88dfb84f61c5a6fcc00304f908361c2820c9bef0f943c4829b076137d621b8435151537ce219830d06ee2b0a6b6c30d1ad937c61c78772862b0ec41da831502a937be4b58011002a004c44e4937926e1dba6f6c6f513c137ae45d88310766181c3d34de98b0616d20d4c1a9015605526f3c2c704f9379618383e318c21e242968af90c7205ec0c283b311170cbc41c884e8c7318e43e0888a9bc7004c4584b3596622cd457b4de18ee6256257cc30715f1377e0f6829904f937760628ca080a7008c01080530249376e6cc8a8a9bb320ec5ba81249baf12bc2d84d91895216c258cc3071aea0cbc3e080a510160552106cb191b21015618388d1119620e43f5884b07660ec40fb827d00aa08340aa8dd581960cca6e9cb671b9f0c1c1f187df1916202c6e78c610f1218d431b87d915f335d414d8af91069373e18388d1119620e44258dcf0765374606983329b9f0c1c6cf832f0196055255ac57715692d763338b5c9b9b152c2df4dcb93ca1d1c4f04dc98f361e6439b8aac9b8f0ad43624dc581ee301a3dec6a90d4e1ef2178c37d07b2109c183883510760d644258b1110b20ecc1d887a50f4e114422781ad059215340ba82f119162a2c3e2880d0fb2201c44981d102aa19ac068857d181614a42d04dc38aea15dc3de4dc18e8e29aa6dfc6d909b22b6a6dec1ff052136ee420835f0f4e03dc5994db98e561b126dbc5eb09a617526dacbbb17722a5c5324db38932168223dc47b10a11fe62d28d8b09361f62083c35f1a021fe40834db189221b226d7c6cb121536b63a38a0a9b5703446194bbb8c9a2eea6d4c90b0e56244a6d3c02d005e2efa6d2c355065d368e2b885c09b4315c43f54d9f860e0f846cec0d3065d366e00a8011007935ee36386c303f235ea6ccc807104e09f41db8d97814a0552661c72f0d911f9e16487e699831e6c3cb8cc10c492f266a6864b0c9a2f22648c6470f361e5c15c8585189a330c648872b0e6a01ac0c681970c5216dc690c55918bd3246323879b0f2e0ae42c28c4d198632440cb806b15aa18a40598d2099230ae42c28647189a16cc2db85f50a7e12d403584851921365635586ad1519364e24885a09b230e146bac3071ae9363e3a38a949b1b07ec3644d8b8aea15dc3dd4d4f8bda353a6c4c0d11339361e32f80f715b916062c080089b0b35244de4d83931225345524d8194da1c1c5354d7f8dea1bb44e64d7987b235e212ecbe704ba113a6bec6c70d8635ee15b82289af3273c6b78a689aef0bd42274d7587be08341964ab1956222e2633c49118cd35ce1248d71803607e456d4d6f85ea0df42274d5f9306241c6af4d6d88660d7a6b5c55f09b935a62578c4e9acf161c254848e9acb10dc21a8aa49ac70e143b94d6195a22e9a6afca491abb353432d865917932a5c5e44d5b937627d437e89fa9ab3260c00a8011002622026abc7011391355617a88ce9aa70c344284d518c021dda6a7c3a10ef5351e6a381529a9b1e5c3cd8413152d1fe63fc87e89a97126c2ce4d49884e1e9a6a3c8071515351637c89cc9a87350c1c583811371350e4de838513a935063e487731a7f0de41b789b892570f644954d3d861a0d7269dc5530aba140269cc42507ba113a69bc28f199534d6075840d069534ce08085c49a630dec1bc899c9a5f12c43644d2d85be0b8c1024d2b848e1b8a694c71d123e0a42693c03f00761752692c1c50229348e68d89a09a3f346c68f4d21838205aa68fcb8113d52f365e68a62995f00b46574d1b88661e9a68cc02d00560d32688c6fd0e0e295a67dc34b06a20c641154039813600e266dc37106e626725e6c72114a52b2608089aa8407006c101851d0e39257e2da81990b61256e18d8ac892af03a40a24953890a129449f494f87c61c84499894b95121e224a3c02d00560d424a1c03f007a1b8a49fc715123e1d0a49dc6c911ab07ec46a49378e2e1b1410188d49267083c56f492f8b0a146c2898615096a16c2495c30706fa083c1964927884a0dc422749238a36123a48fc715055a1c7246ac2a90451233e186842506e208e41ae88c996d6113a463c7b31799007648b801c917f240c45f48b791fe22da45ac8f7116922ce48f88b29163246c45848af922622ba451c8fb11452276477889c912f239c44b4895921e2252448c90b1121221e4758886910b23cc4424881920e220242ac8e310a9023e1698cda807300a401c40478052011a024c0290091010e04980310085005600a808e8027004c04740118022)))) (q (q (ReplayFast.packedGroup 6 0xf8c6308de50cc2395449e888b12812d0e06881249663199c3848bc495f31c2450a489f9a3610cc4c8891512aa2cc41b583e3060e2d0c1f1830718c21e2431a863715f21f843ed889f0e5224cc41a884b07620ecc3d28b67035a0b245454b3186d626444aa83e3060e2cc45a1c8d1119620e44258adf1aea3742598ca31132224541f18c611bca19844458a3e95ef02544b08979168625d2575c02300422cc457b8dd911c91efe09387f11105083609583e31a360834383891912b2265457587bf1ac62edc1c189b50bce17cc5208a330cd2199c6cfcd9900aa1e926cccc611cba18dc31a8e349ac71c1c4ca895912320f8c18386611caa290446885e70bb620e44da8e4114652ede38387bf132a256448c8bb7119636147134bb78e0e1efc4ca895912320f8c1838de51b0a20d47208dcf136a19a42f38a408f7f2edc3df8383136a17f470d4bb78cc229042f18e1a8f7f26544ac83e3060e1efc46888cb1072212c56f832f1aea08246b18a331c82367c4da85e71482199c6cc47bf884e10dc4ca895912320f8c1838c610f1239743918e270f7e18dc33387c1148220442f185e703a6288c4da8b4381a239045a18bb69c4f358c5194aeb86d610cc1068707132a256448c83e3060e389c33186651caa2344465883910962b7c6ba83b11ce608245754e558cca198c6308e5d0c6218cc71ac7db1ce62a2a713c20d0e0e26544ac891907c60c1c5268e2711a2232c41c8d85065e28cc06289829c4f0834383899512b224641f183071bca373c642c1ad03620ecc642884e9b9f39cc6e94d8587c60c1c42583b31ce62d9c0d68dce9ac717bc70d420d87c629a448a8991070a1c046b1820d11762c0c1ac8c610f1233fc29689078fc238d23dfcc611cba18dc31a8d6485e318c43198d6484bb232c417860c83ef200c469412b875e097417889d112ce23ac4e687af1b0a197c09585e50bf6270c33089c50c8239546a689ca8257197c3d7892912ca0c1c1d78907137a389c21383d906d2271433186650cc2270c09589c10ae6398c41a835910961f8c42c83b11ce607dc2278a8b05e61efa731c3d9084e24a44b28307065e367c06880cb1cc630f408387a49cc7109c42d84511ce638526edc1e50d3936164838d8497b70dfc5ed49078f5e23ac4b38e7513950bc612e83071a36241c178895d133229ac509842707b20df473142f18cbe0c1c1d787af05e2321c2ff85f10bca17ec72a8ddb140a289c4d483d906fa35dc1aa8e409cab19043cb879b196a0ae420c818d0326189c34f854f0ad904ae3d7865117962b7472a812b0d3935de2138d769cab1ebc3288bcb15ba1a74058819101d9376e18386690cce198450389451302109c1ec837d1aee216c42c883910622ae41978d75076639cc10481771bb50bc61838955122a264450783d9190e17fc2f885e5136628c451f8e410cc20bc2713c6410d3a1e5c3cd819312270ae420c49078f6a241c53589130eed36ce24184b497873a1454549838b0a18f42d949138bf6389a483c7b50cbe395448985e5120e2f0c4818e751479241e73389130bf617c42ff87b50cbe19844c18907070639f2483ce83120e20ec5888db31cfb26c44738e749b6739f473a88ff1b6623ea73eca2f143e36ce2b880d11b65399e73e89130bca28f43da8e6692271ed44898e868fdf1fbc3354e878cfa3a1a483ce83120e083c1eb8ab89d0f1bf47414e858f7a1f8a483c90718122922483ce750f3619044834e83921639d452949139cfa1ed433e89130cc23a0657d8a3c9cab1ed472a4e7f8cae1e6a2a9c69d0d46154c2b64e7d8f6a36d4395805d0f2d39ee3da8e778bf61dda72ac993122e39d4531425d84ba27444e789cd1cee26f421387a50e8a272c37c8e55138d39e638289be9cef09744e889cb0f6623ac4b38e759a9a195c73a4e658cea19cc6cd4e639cca35da12ec25d1cc539ce21a8e698e961e9259dc7351675399e32f86611226260e04e80a11306190434f49139b6a29244898bbc9b6b399c395802d005e1b2233ec67d1ce53606015802f11fe19442dc467d813a028433e86a297971944495c5830b650976495825d1b0124ae4958d1b0cbe39a4383891b132e29b46da8a410bc62f2c73a8a649b6b265c48d86611b6a293273acd4d1a16104465b4e73813a02843504e718dca28b2737c0370066170a734c65f14d229ac4c989171cd228fc2f18bcb0e02231c52a4e6d94aa39ae3758a5c9cd3245c4c9866114962ef43808a549ccf2bbc20988c69cc7398c3838e1a9cc7382c5344d798a2615b2495ce630f6e097612e843312560d6442c8d78925710cc49587a49af31c1c6bc492b84ba1d143838a1114ca24ac72a8a569ccb216c42c8839106235d455c8dd1876637441d84d7787b235da12eca69141e109c6b18a69070a22ec46283590f9e0972731c7b31b0139862f78e5f8c7a16146eb4a8f8bc62a3a6bccd7914210976534825d141d39761f28e5b8e4a1e2272ccb0516c1229e15087888ea3229c3a84e578e12275a72ac72b1c41394e2428531096939463128e4f9c2616da726c21d0d89392e3eb87dc9b63081c6d84e498ae61672723c5830bba16c2722c5e10b65385670a81d09c43388438b4e4383ee09f2445c3070c5a181c65083b3018a222a71bc839065d37561078dd50f79366621a84371b3137465b387a50412) (ReplayFast.packedGroup 6 0x32bc4858917001a002c0078061113a3a7c47f8e99112e034419b88b31b520c0c3908ea31297252c1974ea591a21e22751c00b001a003c19b88b300c222741f688b50f6a2cdc37e88869d330034005800f1d320e8c443801d195e1bf44854e998bfe3a46005802b0052052c0a381db022d018619b802b0052018447385ff1d220e6c58c406192060c5c4798e9f11fe36a4005800d001e0cdc459830300c601840808e990f6a23dc20f801d08660f744a3835f073230f4443885b1d430bd44934e9f8eda17c46524e998606240c0808da9062e23cc3bc839511ee10941af88470fda0e642b885c3097a1ddc007800d0016221c2fd88fb0dee243c45786d90dbe1d541244da980160034007833700c601841b38da911de0c5c4a3841f0f6a2dcc2ff889706ee30344754e838dde00726d4c36706da2c6c47343379206003c006800b0f5e36a419b877b0bfe225c3cd83d706061db4007800d0016040474188f706e63a64477831711e61094471835f0cc2197c4208881106218940a68cc69d333a0c47b837307ae1db462688ff0606003c006800b06463044190865f15a6198444043378f5e36a43cd83d70eda313447f89030606003c006800b06ce0cdc44e8e990cbe304474ec8e71d3717fc3bb4c118ae203446088c1c9d33002c00687af1b521e6c19b8321001e3a6456988809d331ebc6d4879b12063a0c74bcc8d11ed36a63d7800f001a002c6d48e77114536a632888ff12061ebc005800f001a19044408da9121615c431684990b3a21c45b287770bfe225c3308c1c9d2b1ec43bc4da9805a1ac46d486c49d271bec00e4e9180c6018418b839b083e251a747c02f001e0034005802d1696221418b889d07da1e3438f86c9003a1c844854e8d8fc6232a745c3171a3d3a263a98d289d0f15643144e859782221a741c00d001639f620783ff064139e63b685df1949238e471800f001a002c080835f108e1fb460e8da30af222dc64888809257176c4954e678e5e1cb40354e6381d20d2a3a0c06700ca1d0272fc3d7069d131626184c51519395620a841700d52e663cc87970d8a066c5cc4e4190e221e454c87f106be112c0914e35880e102465c806b0a7e1e5a713cc910c8e1e6c3cb8407081214fc0354e2186c231f42d04e1b8ae2034443b85a09bf3120c2704de5855a0f4a6ecc35f156f2adc4204dd5879e0aac1ea4c8f8202323a683cb6307a60b746834dd3885a0c146478a909ba30fc40e784569b9f0d7c2bd842b1915367e3b3832c925f16144c1863d1c2618944978628837706ec0f34d99844a1cbc3968349069a065c0354a9d84162a726c2c3f30e4e1e22184c6a9061221426a0c0370fb6350211eca990fc60d7c1ae86ab01f203f411e4d7787c618bc587c32f161e167a6bac3930239358e0de81109a8315240d98a8a8af70d7c1658360897f15ec25f85c2990b031c185832e969f16cc2da819b169d2ede02284fe966b12ac7234b318026005401d4b1983ca052a57cc02b005e16e257bc5d50aba2362575c4b10d85253e3308a38913f15cc3074299816203b2095c6510c7a293a03bc30702560f8c02a896511d224a44e68433053201dc4a7889f139e17fc2f287a71ce62d9c4ce89c30cd2034403d8d99105a2344465883910960ccc6ef83b0929f0f8c18388bb0f922c0c6308e5d0f4e18d431b87db129d227e638899d0bfa39e203bc92911d225944e085f30be226744e78c71117601dc3d34299925225941f183070532273c3d38e730f4a2d9c3a289cb113e2344465883910960ec41d981ad00f620b46ef8b5515bd227e1f187890e3e1c8471089c68533227c494896507c60c1c3d38aeb11a2232c41c884b07620ecc7398b6705312bae49488e912ca0f8c1838c611cba18d431b87db1a82253e42783b31ce62d9c0d68a8a926f03446388ad1065d227e494896507c60c1c4e0889f139e1e9c73987a516ce1d144e5893711a2232c41c884b07620ecc0d687df00f61fdc4168ddf15be0ccc1b380a502ee035c3bd837f0f6a26f249bc92911d225941f187891caa1c7c39089c5138e161449b489f938224a44b283e3060e1e9c7398b67113e2344465883910960ec41d98299835a1fa440b8d3f0df20cb40f682990425227e49488e912ca0f8c3c48e550e4227144e38e5f1cf1223e37c89c6870707c4109420d8ae21704039cc250ee501560958307041a1dc468d889f086601cc2ff85f10bca17ec02a88e507062baa02ac30707c62bdc02a8383124a269c4d48b310cd219846cf4055860e0f8c57b8af91662223c46888cb1072212c72083b30f4a24944d481ad0cc20152447c3e3060e3184447862f106a390449289a90cd2373a039c36b00e5222e6ea8a8a80ef0f8c1838b03106231843c48e5d1caa0ecc391817b0c7101ce4a7888b166a0f8c1838073176e222c59a888f106a01da447cc610c6e397431a87e1105a0f8c3178307109636141d88e731bf101de4458c610c6e397459a86350f82223c1f1862f00e60c1c1978599190a2c646e7866b076600dc019884f10fe170a039c07700e601e43318dd291172cd44a7888a966b1dc41838b34929f253c1f189850eee1ed44b88d7710b6216441c8b0315be1e24631c20718c5222e1f1830716ce222c5dbc8d1119620e461e884b15be35d41d883b31ce608240d6827d105a01ec019835e9117)) (q (ReplayFast.packedGroup 6 0x115411982e904e52efe2dd830506b623dc1b48061001e003400580f7022e06f41af81c3084a0f3c4424af990ee239c007800d0016165c2f98d8111662be431e88810af22be4316835b11ee0c141b483ed005e00b45ee88d110721fac19686b3177d21de005800f001a21dc76249178f4e2d9c3f747c78f8e2f72481c2f5122d23ee1ad842d11ed21de182835b11ee0da4007800d0016326c481810111f61ebc6ec80d11852304443b832f09ce197c316883b11462dd42fd812303961a72614cc9b120623ec6ec80d102020c141ad88f706d2369c7208eb291f7326c4818101060a0d6c47b8369001e003400588b307da30a42f885fb11fe23ec273c0d10ae2386c197883510762d945ba84e698530d6c47b800b001a003c4598c9b12060404614862d193121de0688877154530a61ad88f707da326c4818101060a0da4017802b0b7223fc068832f106a2a646144c9b8bca329447f8c9b0c5a0344182835b11ee0da46578da7065e0d642168dba9b4f003c006800b07ae0fb445987af0f3532be2f28ca511fe326c007800d0016162c440862f190e22ca64dc35b11ee002c006800f0fce22cc58cc3ed060a0da4068832f107223445ee47e78bca321a1adc00f001a002c01687e7195e246c677889d06b622cc1ff87b10f3618b46ec8c091632220444b8c17117e179464d4c178ae62a8c3308c1686b70034005800f195e246c1ad88b71b1717c440f4cf9824a2fe41b047f98472130467c435b9b4e0034005800f195e246c1ad88e70ff23a4c47d4b198bfe2c623fcc60116310d6e006800b001e00b43f38caf123633bc44e84490ff2221c1ad8c4d8e42245a1adc30506da03441078331106a2a64626883911a220ec5ba88e111b6007c75f8d8512961e1c11b83f50c6a1f043ed88111516074c1ad8b668ff303441b6830511c2236c014800f001a007c005802d073e09d4119801d0e42252c1fa83f31d7e0cc41058d8b0f0e23445fd87f90b3d362e47088db003e18d43ec87b51b161e042f285fb120623ec08084991c413afe007800d001620d441c8a9911a20d843c380f7020218bc45f88810bca2dfa757c8870e02369a0d8c43b06be06c43d34e8591f61c1448b4e3187e6396a626c43b01fa0d7a479c773184a170a471c5850b6d1f9e47987e711c63134473800f001a002c45888b31d8222741b78b2703ca0034005800f1d8222741b78433061a00ac014835f01ee0504757839d1d093606005800f001a22dc2f98d80989b003c006800b116222cc219830d06f638c445b8d810ca2176c62689030ade1614080888106be3af633088470fda3072718c00b001a003c4598ec1001e003400588b1113a00bc0168bbf01a20dec219830d11c2236c00f8c71117622e41ac8a990662346c3d28b6706be0d740f581b11a0203e454587bd1c61238e005800d001e1f9c47188b2994b160c65248e3801a002c0078ec1113a1ec44798433061a3b246ec8c9b0bca17fc4718903112e220408080d118120d7c1eb8ab691c723cc219830d001e003400585e50bfe240c44b866111c52c661d08b189bb3003c006800b116e17c46c047e791e61f9c4778dd91d7a246a6ecc7e711de3afc219830d11c2236c3b988bb11722c0c4188a990f4a346c5b3835f06ba34040d8807b105a37626f5c6350f0d376618684331bee0184015800f001a002c016834d069e0e441eb8887076208d413e47e7801e00340058ec91bb222c41f18433061a238446d801f10021dcc45d8b0306b220c46308df70f4a346c5b38deb19fe14b43f386389bb33b241f18433061a003c006800b103e17942f885ff120623fc44b810101a2376258cc02b00522c62764c02b00520d9c1b6836f11ce246c763c5ff16312afe0808abf1839214e08285c087ef1f0442983f69d8b22c4657ccaf122d3af6030802b005a3af2761c7e311713b06030802b005a103c1a74ebf80c20d9c1b78d1911dd3af61ca834c9d770fe41e64eb985b20bfa75bc71b115d3ad61c389369d67003c006800b0c5a190444085730b3d3ac63a486670f553abe015802903ca17f40a14ead8f6630220bfc45502fe113a755cea908a206040be8c0a9d53061c0c18c0a91d709cc4754ea7877e0a425adc66716b53a8e17d82e69d3f1ecc3cd4e9987c62002030c00f001a002c00e8061116232be37c8da696e710e468087a4928f0a3438b490b885a0d7235acb030d6a1e1a2cdc59b06611ad658588510d6a167219bc2371515018e0e1814080c30cdc477800b001a003c03188b500c21794467c7b516e5018e4858449001e0034005801d119e018c47548cf866e23bc4858947062e23cc21283d700c20dc417a844f119e216c4878c3d1a7a08cc5e0cae31781242e657890b066e23bc007800d00160e64443800f001a002c37e801c9d1f1a9c35487ba80c7018c014802d1b5309d413c82d506010cde007800d001636a445987af00c232bc3bb890b0bd20cdc47d4e7987461dea6d4c061001e00340058da906ce1df42f6836d112d36a6657890b00c239e447f802f0052003c006800b1b5217a427f877d09a6225474780d111ce0e8c74c4e8f801e00340058e8f1d331bac4434e8f80c239e447f83030eda003c006800b07460e7c47b83ed065e20e44688e8f0c5a18bc440866d0c4a358c5bf4da991f632bc4858337801e00340058e9280c3) (q (ReplayFast.packedGroup 6 0x140a253c72d094e1c542af848e9cfb104c4874e758f9e113a5e3c199178e39a600c80ee9c1f109418689271c1e0ec2733c28f0e35332e1a68349032e332a732c31706923956200840300d5390618c834d06921b1436381970a7e332e15c806a9783262c36286c71996297418c831b0e0a2f042518a1c9c770a341e682e50e2d0b0e1618e6887cf1e1c3c5872307ce1f6271ac3990736011a713c2e5088e022c3ab4d478b06177c2d845818a82066c035457f8afe1602309c6130c1a06ac0bd8d469c43243c20b879a9bd3091436d4dd98f4a2d9c16082c51515372618d831912860c5c6948daf89121b62015c02b061e00225cfc433152a0d743a28b9e9b4f16147438bd8912f258c00980150022225a6cec30506d20d726cdc0b701e136660cb80ec9b030d3405b8aac9ac30bcc552447788ee38ea005c00b1c4d35760058e349a9b002c72a4d3780163992598c00b16612cee0058b3a9a4f002c7334d0b8016342a68cc00b1ab9332e0058d989733002c5cc4b4f80162d3a660c00b198132e60058dc89793002c5e44bb980162ee265bc00b1b3532ce0058d4c995f002c69b408580160212041c00b010500ee005803a810f002c043403d801600f2652c00b1a4d00fe005803e9287002c4a14c9b801632e25dec00b196d2c4e0058cca955b002c6594aab80162ef2463c00b118d2a9e0058b12953f002c556406b801601aa54bc00b154d243e0058a9691f7002c55547cd8336063c1e8433d801600f401f890f11220cf436f88950f9a17d437388b08f9b002c487803d007e1b7c44a88910dd2228a3cac53f09690cf6005833d10aa23ec3b687950b66065c3cd801d0f5e1f32487c90f0679227633087a28f2b002c19e88550f1e1e5432d8a9e8f9b2f04458433d8ca21e5c3d7800b010a1e7444e87cd1cfa22d43b6808711620cf42db8eb717e714c428e489d85563a9a158c2b106010cf619e8c9b1ac222723e6c00b0f3a39f445a801d01062fcc32f89470f99326e1eb8303018a0cf444e8381065d313645e885a97e71db43128ad3031a05aa5f2c2a90521251e00589469783002c01e803f0dda1b7c44a4a9f9a1622ba54ec18f02d9251e3a287471286225248dc34b069e0e6411548ef801623ba487c72b115d23fe0f9823e91f72a5c457478d87da1e3224ac49b092a2a7247bc5c30a921702432c8651516131c07f85c2824703fc2e081a70245003e2e0800f024523be3d98e7491cf040409148e18eaa251a12cc12704b21152443c6e5003922162bc86610b81124e2188aa486b715c42e142cb8c46158438a42c1834a069c3d3425b889e1e24030cb0310b100be0ee869a805b0b2c160844e80570c442bb8850803f124c54f400f83962f92006cc3d10fe2fca005c25b06b600ac1eb800b001a003c00f88ef061a221444388b30f121c7c017802d11c236ba015c01f11de0184015802d069d2386005800d001e007c477830d110a221c4598c4d0f11221e030802b005a10141a7435b86b6234446987c90f9e1dcc48d88fb11fd096e47d825b06b7007c477806106ce346212dc01f11de0d6c47b80610056003c006800b005a096c61e884910b623143b988e11235096e007800d0016096c42d87c9110e22c400f88ef00c200ac007800d001600b41a6890f11ce0e5c757490f86b630c447b488786ba08cc1af801f11de0184015800f001a002c016834d07320e6c4438897047204044878bc1117d2be6317878a84b70d7400f88ef06b623dc030802b005a0d3c1eb825a920715cc317859e91ff007c477835b11ee0184015800f001a002c01688e1869a0d3c1cc83d7110e240c227429d87d20cb414e844e91b70914370425b84b6113a43bc5e11bd10bae40b821281472164014cb0317b9007e1ad88f70016003400788ff11660fb443b88e705d622fc2f3830506d2238446d802b005210b400f835f01ee050c0e5845110b620e419787a516ce06c40518106803f0fb447088db003e210461e8b0306b2216c5488bdd065a2efc22887a70f4a2d9c150852d03020b140d38aa491ff002c007800d11fe1ebc76248ff8016003c006887711ce0bac45f85e70eee3b12445c1f51103206c11f486d851a1c721d3c2e508890bae175800f001a002c43b88e7074e16ec2ff8e910746221c57c88ff0ae20c141ad88f706d210b444088b30f4a2d9c65e886d19360d72436c8e111b62a2c43683ed003e210461e8b0306b2214442d8a910f160cb44458bbf0eba0a8431a87289937003c006800b10ee239c2dd8e910746221c11c890f04660d6c47b842d160d094e41c8c3d0f9e0cb41ae8253177d30a633087a691030e9c3d788771d390bae007800d001621dc47383a70b7617fc74883a3110e0c141ad88f706d210a4175823706ba30f442d8bbf116630a444086411b4e113a614c35b1d2d2efe1f6844e874f21dc473800f001a002c45883a70bfa3a12475c30506d210ac082835e898b0fac6ce425b85d208cc014802d04b623aa1d3c32306b621dc47385bb1d220e9c007800d001622c41288af911fe15c42dd887711ce0c141ad88f706d2238446d802b0052007c0058773117622e4462835915322d943e78c29028603dc08b8bbf0af60d842e085c3033e0f5c2a4832f065a1fa406581eb1036131411f4beb86d210945f54c2983960c141ad88f706d200a401688fb06ba) (ReplayFast.packedGroup 6 0xac0d3899b0142027404d807f00fa020433e87b5132e264c2df88430d362d1432f8d590c5e1ad42cf80c502960e7438389668d6b2fec4688b390f4501760d3899b00561ad42f385fd12fe25dc2b8898b11762c0c2e28b0b0ffa01722e2c3f108ef18dc3c5405d931623143e7802b0d6a179c4bf8571034e266c02e899711722d742e281191242024446f896b130e1f043ed8c8b10222acc0e887a5058a11da4c5c05d14f6265a4c3c3ef11762c0c3c48725132525ae015805d132e17140d3899b0232024446f880d0fb207441ba83ef0ee62004462829f0f9e115a3fec635092e167235ac05d132e028404e85bf10861ad22e2c43100ba265c2e287a680bb027401585ff00ba028435acb850d351716015807f00fa0204334866512fe210c6ac85e71689130e1ba836288ef0dd422a42ef85de3582214c5ff0bfa31e219bc60d0f0e141438f871480b71ad424e402b9326258c5798571034e266c02d8997184e22e445d8b03161600ac050809d182a197c34f862d0b8a30fa02dc1a713362bcc015867d12c6028404e805d0bf61a7c4bb865f00b625cc5a08571013e027403f807d010237bc0808c1d060a0db444184e710920f5c6028ac280b7258c32f8c451316020403e807f00b6096613f8dee80b7112432f85bb00b635244b7405b810201f433d807f062e1dbc2c985910c3e215426e86df088a07fc1ea402b95e615c44b181a71336165c03f807d00b6020423b86370c5e18d46ac802b132e1ed44b98993088a09fc4b5825907ae0f744b78317079e0f340b480ef069e07ec42a82cd8b221dba12cc42d06e60404490809111be096458187890e3e1c8439289870fb62d444b382f5089e216c42b8c3d10fe2d741b180ff066d0966216837302021ff4420885910fa0d8c2278c1d0b8623dc3d2802d05e61d1c12c427f86e603441f68305156e24da015c96306f61dc40d3899b08ee18d431b862d15e615c44b185bb0b2e2484050809d0122237c3b988bb1172230c4628a9916ca2dd43e78101183a170c47b865f0d36180c272827f172a0fbc3ec87dd1b9e1d9c01584c304b210a41b182cd0f490966048892111be1f646e7830f0fc220743ed8d4115160d8c0e68259047d2e5608088f7124202444c980ff05a21fa43ef87d71022074c093870700850b463a58cfc84ff1dcc45c8b650202170c60e8a99118a069c4cd809111be2004168897304fe264c2bd8ac30e4a3502168c773118a1f3c04888df172a0a7c3ed8921012210b46ec845084ff0c344b7830512d60c3c08088f7034e266c490809111be264c390872501fe261c3f087db17ae20b4545896704fe0b4260fc3ef0e4a200219ac0d1066903fe07f86690b812fde2a68dcc96bb2d945ae4ac78b262b1a559c921012210bc2188a8a90cb087c1a7447788ee264a292c74f0f4911de292847712ee2bcc2b889630142026c613899700ba17ec74985030a02124425e8ab288ef01f403f808108ee3564579857112c6069c4cd859709ca1c146248997130e0174432878711a22fec2ce8aa3092225ac36382250e12259a432c05f0e3e263c36184b30b22146c3118c35165914965798571034e266c45d8b0b160616743c384910e3e1c8460f44778c0a20ac0d3899b15e6258c2dd85970142027c04e809b00fa020433d869b18aa1ed44cb86031326139437c898708ee1dcc6f88c7106ce2fda23bc6610ae2248404888df117622e45858b03109a2d94481859d15f21e1c30687a3019e11dc29282a30e921d2c3a387db10c931565798c8d12e52bce050809d12fe210c57989970bca3a5c34d87b50cbe30b22e2c5c50b392e862488ba098972df44814af3932625fc38289770bc6312a560c31d10a90ed61ee8788834f0ed44c987af132e027475980a11b62197c34d81a718aa25fa0d3c3b50f5e265c6d8807d00fe02043308d59034e31b249bc42d158519ae28d8622876b0ed43358af29127010c09443b595820ed2335c67d0bf625dc1da8ac1130e1bec4c943b59d661e5a0d3c09d1d6602846d8865f0d361ecc4b981a712f617cc5ec8963029a30c445d8831131e1cac70483d7172e1d143d0871704f60f0c1da896e834f36c43d98993131e181475989731242024403f807d01021cac70483d706ea10b43b988bb118a2c2c1ac87cf089e114417782f5034e259c5cb854d0f8a224c3358b511d7e24dc6f74ebf8cce19a449080910f421d2c2288eab1c293ade40681d09b631ecc6164b45814202745a2869a926f034449b8db106693ace320882a968b19b42df897e926f0e1c49b80d116893abe14f844e9d4f05a41e94e9d82d218a274bc5e50cf9320e6788248959702f456542ed818a30e2168c4390e960bb411b82d098eb161c6c847d184661b7a2e2c49117421e1a2dfcc750fa230fc74989870b76028404d805f0a02140c25e84830972320c3b988bb11720d645b285bf0b8a1da407b87a71d2e34cc4b14e97813a026c03f807d0102050c0a480c501d237bc198820f085a259c1ce89729d27028404e8e918cbe1a6a641c09d013601f41b3837b12c622b60a4814b0162045a3e8c0a1013a026c45685010a0625ec25e84910ae21f4443e87ed1616230c2d08773018a0d9c1bd8c828fa315c4050809d013616fc2e1865f01ee1a6c316859d161622ec3e887729d0f03a42d94e85848609ca6fcc5011bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x22ec5818e5d0f4e2d9c3328c8b1516080c1f348039006234c73987a71cba1e2c33286310c662a9277bc5830b12161c45f86f90e0e28e44e182191ded3c1e14580129e0b1db410d8415069d34be7828415082e34ba782c76d069e3c142d58b3b0f393c163b680eb069d3c0e1fe83fb00d516a636484b10b523c063ce8eff88123bf6203806a9def160c3828ef69a5f01ac59d8d2e9df72b6438b88fb057214d43a14ef98df228fa77bcb71142d3abe10c8b70914b1e945b388a49cfb0a8c757423586e20c3c11a890a9aaf0f2476c46e78dce271c37a8a508dcf1b9c6ab402b805639f22c0c02b0b0138d60158e34999700ac6654e6580563992720c02b1c8123be01588ee801700ac0054d5d805635726a6c02b1a9934de0158d36967700ac59d4d278056349a685c02b1a1534660158d189b6b00ac6da4b9980562e625a7c02b169d33060158cc0997300ac65c4c91805632425dcc02b177132ce0158cb2995f00ac65740138056004a008c02b002100560158014993700ac64d4bbd80562ef2589c02b16252aae0158aaa918f00ac4634aa780562a9a54fc02b153d011e0158046809300ac0244ad780562b5a035c02b00d52a5e0158a96921f00ac48748fb805623ea1fbc2a307ed2a761e983cd037e2a72761c5711d861dca77acc29149d3bce01586490c8a01aa117c2b5045d3bc60158d4d0f323bbe15b834e9bc700ac00a8de29ddb14fc2a085b69dd700ac1128b510d8e14fc6654ee9885a283a72ac02b1ca933ee15c82b706a1018603083b494f703941c98cfa805b29ec212802c9dcf00ac48787169dcb17442ec85eb02213b8e0c78dbc9dc302c40884d0f838e343a76fc6df0db20b8c1244edd8056193c329806a85231c6c38a82df05213b6e3768a469db30b741484ed78dfa2712710c02b1c421e5a5e4c02b0f622f2276ac02b095e375c36186c712be150415b806a9da7155c244851c9da3006c28b82929d9f00ac289806b0c8605743124ecd8d3a1a7c2f1856c9b7b06f46de4ecb8c5e1e1a764c16307a52bfe143871685e71b944ef41f387de0bcc227402d918a1f3c45c8a99117620c458183dd061a2d2c1da8e5d1a7a0ecc1d8852d02f61f6401681f315fd3b160e3869e821f043c0414ec18386030a75fc433061a0d92759c57118913a5e08480829d271bf44dc4e8d8dca2782721c24304e937c62f285d09bdf0c344e94dd38a66147a5fec36917f9373e74687869b9b27ec4fa86e513ed36fe4fd872113e936f605c816a9b631ba43728a209b0727944f086ef13ad2cc60158011166135de37586e51399358e08685d2801f0c142b8810101a20db45618841108e2c2c5ba87ed0b3e18b40074ab7956e2b0a459c02b0026005400888b2897313fc28085370971358650e86fb14b932de022827898f30b8c60ac02b182931de37e89c8973f0c345cf405584a20152284c5730a1124de1b9893698230c146084c6f8056062c0354495804a1252284c3071aed01de1918076894f14242534c6d86d2374a608c36d182131565b08dbe98a324346c14bcb8bb62f2a61fc29b1c8530de16d8dbc80bb155c02e4be583f62f9261ac0b91ac530b601580130022005444a48b58056004c008801511692eb65d68c198056004400a801312852bc60158af0982b004c65b4c078fe221e2602c3ff0f352c7e58f859c97d310cc69e4aad802e087c5564be387da2f861b48c50972b0c743b74b458b061dba59cc36f065d2bce0fc86de95830cfc3b74ab3802e03b24cdc5950edd265e1f1894a932703441b6832e931f0f74750498b86da31024c3c0e9072e0d324bfc8d10f9231c24bdc3e30f1125de112897387220d224b7c5f9124125ae18f876e92cf10b46ce496383f209224a9c233165524861d1877c91bf0e6c3be485583f608aa421c28f0e2d20f600b80f29057109460341a7872e17dc0748cf281430c141b0409d863a0f3204dc3051079020600c80ec80ff17e43be407d853e0a8c22b405f83f208aa02ec489096d00ae050809d005625ec02e807f00be25dc2f7869b0cbe01f44cb87b5185901f6015897b00be25dc2f7805d013a028434d808100fa2d1433d809b09a62fa204dc02b12f6017c4bb85ef186d017e04d805f034e11243db807e8d6b197c68d405f80be25bc04d8427013a0174050802b12f617c4597869a80bf027402e80a1005625ec63789970be21a6c32f805f0f4519f61f68c1a80bf017c4c745bf8af219845f0405f813611243a2807f00ba00ac4bd81a70142027403e80810f6e17c434d805f0cf616144c185b10ede02d42148ac080bf027402e80a10d3600ac4bd85830cda017c3b742038c6618c43ed405f80ba00ac4bd81a70102017c101831f0b622154214c4a912a5027e3ac8716813701fc4b987b518ed024600b816a80ff264c050809d00ba1a7c32f8c2d034e266c050809d00ba1a7c03f802b12f619f42ed897f0be2265c32f85f312c6309c3d3842311862dd445d8b030c0a027c04888df013611c4237836707ae1e2439187250c7206140c088e680ff00ac4bd867d0bb625fc2f889970be6258c050809d00ba1a7c32f807f00fa02046ac857918310176015897b0c7a20aa015c05d0056028404e807f00fa02042b8857312fe210c6ac85e70cda1a6a02ec02b0852017204dc09f013a22ec581878b17c61e9a02ec05d12e6) (ReplayFast.packedGroup 6 0x164470b82cb20160052671c31d19c5027e042809ea0c30c74830506d9f6241ae82f87a4a0d30c747c082470025419e1418204a0cb021404380831f5d418e2168a0aa0b71db482d5061851e0f5282fc42d141941765c08a0ca0b7004c1208f80a0b3187c1ea505782ce19c431350559f120a4a7c0cf810025414e733808720a31c548058758a09f02140438083110d41367298feea097373403b904993ca363c4f04d5594ce27e403b8fc713ca27844dc8d5513a9411e2c28fef1b4e317c822c08b1ef1315e80582cb18ad410e0fe876e8ff31fe44f25041869e0d241cd80eea07f1db43148e17017d40f63a38c2e995b08e4656503b8f163f1c4e98bdd13d540e67e3901713a522c618d88b0a06f35246d687a2a06b17cc74350338302115a818c55d096d40be2c5866d0c4540b61b789e2a05727ec03b89e4817302e401d502993ee109c5055027838a06f43135007a00e1e8a812c6710c4e06d434f502381ce16ca165c5190595408617c82ba9b5b36b4507501f831a02fa80ec2f51c1d406e28c866f0c4540661d881ab02a9379e1db8de70765405e1f689eaa02b10945074d2b983234ac4a15013816200ea808c4251405403e68d89f882d719c40b5500d87220d32738ce711455402e38a82df0e35402654a89f4a00f401c3a38d1b13f5401e68d89f6910f00446168013110d40161208204a0072ce44f25001948628d44f48b4d136d3ffe10a82049ffb02243ac4ffb8e4225ea0b5c6270d3606d40b54ff984420d227fbc6e5141d39c67388a309feb10b44f54ff387c60eda7f8c5d5016232927f7c6231fda18a26f7c3051bdd3fb60e08f789fd710cc4ff4fe79fce27d27f4c9f9084e28327f3c425141122be18f831d115d3f9616e82d705753f8e1b789de9fc30a1c38d4fdf8ede0c7c18e8ca49fbb30d42eb4fdb948627a404d89b69f6f0c5c7db4fd99efa0a1c38b871b0a321d6230ac6150e2a15843ac4fd78ede2e4418d808295571ec45554fd58c8601aa7e9c319063632927e8c19903360d3a7dec08b1f793f3e4f8810113413f3678d8e7e9f9727bc03b89d89f930f74501483f850a20fc0094fc787c60f744ea4fc59a86336c5084fc394c229b437a89d09f8327d45a58a089f7f3c6c1a54f8d80263e327dec08d088d3eee658878a9f731a84230877a877738242038409077601ac298871a9f6f39541a74fb5837e020c2c986249f670dec4d64f93958e3e4c5638f9b0c453a762c98e9c9f63296c3a38a629e9f0c1c7a74faf8eae30627d6c531090a12ca7d5c74713f53ea64fe807713cd3e9e78d834e9f4b27fc03b89e89f4727c403b89da80a7014c4724fa18b22164c4574f9f860e0f641d94f9d93c601dc4fc4f9b98be12140434f9993f6265c4f24f97890613727cac39706953e4e2c888ae9f2329cc1b48a109f1f16442c980869f1b00444574f7981663de27c5c0b9186a3de40a54f898b22164c0424f87979a1e2220fc06700d2107a7c2ca0907da277a3fcca5d139a28844d987f9147d17262e484dc9f070c741708f81851208127bfcbcd14cd3df617282dd0e2d3dee0e381bf0c4d3de60c5816a97270c1c5c94f77828e05240c880f29eeb28c42b88a3e9ee715c451e4f7193e215c44f74f6f8726398a7b6ca5914c21bac4e84f6b94ba13045104c9d993a294a7b4c40900d513de27b8f678a6e12ca6cac2f11bad08f611e87e308723652443c88711213b2672a8ec89ecb070c0de83d49ec70b842224f61837a02e408b4f5f94c218bc523466b8b2219aa73fc22507220d42463c7b31cfe231a6d3c5851b4e317c3144f5d80d63c6c78e4f5b842e390a7acc53d1e353d5e2f78ed49eab1dbc18c831b007d3d4e10c8ada9ea308841a845e18bc23a1a43bc0e910ed3d3e1f1897b1e9b07dc1d94f4b8bba3b527a4c5b512be03b27a3c6850cfe16c2137c2fb04dd142606889eb0a12284a7a2c4d9007d3d0e1f684509e8331e436f4f3f8ac2071c17280129e7b1d543a98b309e77205c3ee4f398a360a4273ace7511a53cde26c84db002200fa45fc0150022004c45f4f358e0e2722799c19901dd3cc617885b29e5f09dc13a82af06013cb603584b10b613ca603381911e513cae0c9819b1e5315b434d4f27855e0bfa792c5f31dba16ca791c21f06993c8626785d69d9f19c47674f1f840207f41394195873e11ac23682fd032a01aa78ec0e506953c6e206840b00d538166508d47032e14fc0354bbf8c4a188c0b1851300d51b4e21686d30f490a7e1f6885b11a22efc2288a9117ba0a7c6ec81811c093c6638e891f186d0d56227835506593c5e2ef8b0c9a13101c6844f1386f60dd44d141bb8d4606ec34c4f0f8f321e5c32c8d4c9e1b086436348038866200a68cc7b11a31200e2c185850b12161c45f856f1e1a28147878a4307ba3c4c51f830d0e3e28dc3d386650f4a1d145b3897d128224047398747151628f451d8f1514721e2440188d107661fac0a887bc9e2b1cb436c86db1da607fc38e4f138b06161451b8f0f14863c3450283dd061a1e945b38a3f0e8a25f44a08901100637f451e4f11842e0d22787c58305e229043d785f10b060bc43bb8a409e1b160c1788d8b14813c2e39087869ad71b6c6b586de9def087c36442f18b063bdc51f420391762c0c739820305e21d24784c6630f450bc621b8e5d05e2322c1f342039ce6)) (q (ReplayFast.packedGroup 6 0x46063da8aaea1ab36c46a9904b8f6a17ec3c08395073e412a6a9cd5314a245747f387a49aa737346a98d611b62354e6a990d514ba282c39083b511a61f3c2fd898f1242272286acd530bf6248486a4d539aa629745058a3b135e1c841ee878911a230f45ff517d87ba0c1c8b94bff861a0dcc5ff4d53a2021a942fd8e7122fa2c246a9517f8bf61df28bec5711bde1fac46891130e42283c4d9827f13c945ee4dd870313d945e61b4836d134545de52c917714c10bce17989e4a2ef1b9453551758fd60a7a5fec29f187a2ff28b9c37f01a238de71b829ea2e30c344288841126d1f0e1b48dba883f45bc1a5834d083e1f0a8b7c0b3031603ba8b6c5ed12411ba63748a249b5728046d589a2a2d7352450551698dee271a8b3ca9513dd3a4e4f089df0dd2275a64fce9313bd303e0c68193193e189c2a7869e977730243208bbb154e2b5429d9025181d45963d7864118121e5c6a685350a76409488d516385ea0d52464c8c91b39082e10582bea2c31b948afc07713bd45763a38a54a2b717fc0a286930ef53ff60458ffca23344644db51598a821d0a8abc5850c7a45562f885b0a1f313042b8823921f1454e2a7852f0ad92ab618c8aaca1ab1a946a9c6e5139a354c86a8a0ea1f32fc4080837721f2220a3b5c7ed0ed545460f285ff029222b40e1846ca29f07e401e514d803204428a5c43313dd3b8e2f2858b16fe174402e8ee2a293289437b89d0a28f285437b89c0a21f1cd4887514586d6279a771c6231dc618aa8a1c2230575125606984949577185c55d893e9e9b0c341ee83b5084a3d326d0cda11481450639b821d0d9144fe50189d51882268a89ec55b0a3d44ee52e8cad941e32b44e6513986ea28323e1c2b5031a01aa15fc44f08a20afc0d087c2a26f298c89ac707139544ce2af855b091e021a897cd270e1a190c89751319faa3b3c311512f82ba189a772c4cb1dc9430638982049e73146c33590c11e7144b61118cc2a257146448f51298a3224fa893c8ad224b06e40e181489f8344947e04dbd8c4a1a6c6de81e1186944963c3878b1b7e1c841ee8a0ea2470e4410b83509f7f0e447df512188163fe26a9cf751aa52aee2898abaa23f0bf4234511d93f60ed4507511b80ce15046075119946a290c55189e8a22f282c4fb83dd222d4236299862a9a7b27bc8468d3c9bf70f745818831076a0ec438f8dfaa22f0c341d95115873a11c2889cfc70f110b2e28d82caa147019485149238b22248a085c10b0075125606584948347068c0e84fef8c8e16143cd8797080a353429f853511c73fbc471464d921e193447d879a9b4f384c6d35111850e3a9a325c64b1dfe1e62887c64b0f2d3f4e07389829eb3243c3ce4e8794160e044f044e18a16143c270488d8bfa0e5c07281e119e521de2f58877111a12847e9488d90ee3a1c7ac8f6e8c770164446863aa21b0dbc5f6510b86f626ca884c28f0409441e5358a13207a27fa882c19103260d2a66cccd91fa5440e3728a30a2031b9451f4e878bee3a1a833c31d20cd43fe18e83d2a1fb0b741e74c0f8c46303c31350fb818a302a87cc84906c53e368408f8ca1ef3c0c21e846ea1eb005c0774b5396a622ea879c3d90702113a878c9f1060e276a877c4c11a6543b678190cea1d716142d850e98802088418b8348a1cf1e8404d50e583c201aa871cd850fb13ce600d8f38a1c30e740f284728fdf06b43f750df82c63f5485981930d3d427e2898e669d830c7c84f8ec10021437676485130e353b2618b8ec900d5436e30b8fe08cef05a418f909f0cee0f5433c828d002132be18e8caea1b3399c67185131e05435e18f909e8927234414f842f092543564208cac9ed3025404b84549a13433c6848f68a1a735343ce50d19caa0c5c867c3cf079a058c86647278e4e0fbc3c450cd850e01aa23bc3f508ed215615488548927171424950cb8c6e3aa43c5438b87160e344ce4a9fa196089c54f8e08a1970ad4395821f1a9a144c14850c9952a27ea863c37b133d43160458671193d430e31b86350fb14306315818f1a4d42fe0728350a17b0dbc4eb50a38b0a03ac8514c5384f6314a85dc3e3060e0ec285cc5850c7a40d285bc9f907c6278a85ac42d142542ce5df86270eda1c441e950b18f4e1e8c774874720c542be7d887a4a15b0fec15683cca1573bcc5ec50a9987a3672753c31f1d4d429e5c78227153d041e0d88106a14b399c14782050a321c5c1718758a1473bcc2db509b862e05a484d8ac6a1431644312862302c6143c035509f82d22b1c6ea8fd48a2b1454043509d87f633c483344678d32119c34d509591aa42541144f5d87263d726f1c0111bc53f5631f8fd4a13718ac2998e5505272d8c1e982dd0525426615a8420a12f162c315816905060a0401f84d52125425615a83d0a127164400a81670c5542463b686191ba9423e72a83172081423611c89c0a117278c5ee8a0c97c720e45f15085807e00ec2eb4f9b8c5642146ea831f1f354226155871aa10f3c0c1e84bb98f622ee2842c31d05060f52841c5610ead42063378671002941fe5188a3f182226ca235c31707f20e541e682d308d541f638189ca97df2fbc4d3507b93b2083c4e04efd8f3a129477e50798202028283bc3c10edd40861fd8281204141d62168a10a0e72e045045071940a280c61089a2a0df0dd41bc89bc8597) (q (ReplayFast.packedGroup 6 0x349a30ac72d0a2618547c7905086231cb484f4009862200223d5cfb10f553e867d0821f2385470603391c0a3871b14363853f211e4706032873ea1370c5c10f910886870c5c84d81691a4a0a4c1a180c2a37f395403581630525185639685132016414462b8615094e18ac0b49052a37b0e6477551bb862e3954732834b044e039403550a5862e087c14790a50e5e46e63968ec8a14f1cac85386c4a1ab435438a51b793721bc44f24c01980229aa8dac16307a91b4e18283690da645d28d9c1f9049d46c6581878ca21f443c77f4ff79fee282a880d1011475192e325879685e70bcc4f051af8a36424a8d6c51b0e3946ae3d387a3084646a63a28caea2eb0c14216836922e9469e1828dcea34b146c14780829f5717ec3c046b581761ad44fb865f1f5546864c789c8a333197c6a451979fee2822458c2250d8e18ec77584a3116141fe112863b184709e413a82d5049d1ad635a80ba9793197c8584471a32e11c452f865f188a29a2238d1970cbe11c45e48fab13ed2f2632f91991792308c53083e3147628b432f91a498472f2483f8dc1184541fe1f19181188a41fa8b5c39f0f011b4e369890a88e3465c32f847113ee45ac8d391a114c1469e5168a3b13ee0f8c8d2d181182226ba238d1970cbe11c47d550378f5e39da7b5c3a50f0111c6238919698473fac3d644718ce219bc32f9037230a1ed432f918100ee0e7c3c086870bf6012461188bf05f611c4578827698470c1c2b88c23188a3daa8d1ca0917b626b27d5cfab0f452f265558bc9193946865e48a5a916f004400a88b6a33f1b94504519d8022005400988a2a3371cac5cc51998cbe40da45bc013116d1ba63748a58a32f02ec52f8a691b1e27f28cac6ef144545ce17e8223196d15362fe81db0d39151e2a685470ec538161f6917287cf39741f343bb8e560eea55bc305156d29ee2068a7a979f160470248c78f66231c5e78aa697fb10b45fe4ec182d23b020b5d05702d5376604b8dd891930da446450df80ca437a016c37500592f061128bc0a32717c46434293862e0a4a84ec31d21393e2e0de8f8a910f00544434efb851e3bea794c1991e513bc60348ef094f7019453d4d07862e341a02ac32300a944be338912e88d710f423545159f1e1452823c5af208d3ed60e38fb49f030c747c0519180363d4a8c7c01b1dbd265e183899699b31db466c518d8be63f4a43bc58310ed3fce1838ff29c0b0ae4702516188924582875c64721d53e461918f908b9315742e44f2386323c8a768c08d1da12f1e2d78bc69b6b1ecc6da501f8782407a5f9c48517e5160615c8580996f0e7465b518b812a025c22b51878dda27ea79cc0a51bcd02ee05d91871e71462637d89eca30f2f243d7864122ca30243cb8cb5121e06340c987770c4e1a7c2fd90158a3215b2771c72b1b7b1b0c80a86c49aa7164456d4c0f944e280c5ff89a69777089c36246eb8c824594604879705722eec65a8c0f08310f7e37289ac81770f7c2c585e50176461c77143219aa627ea05dc3df0b1617942e986eb1be23ce4771876f01760c840fe86c70d8a13b43978fd51b79461e66c876ea093412437b86ef1399412651086f1137d400631d822504f209d417d824e9e7327e4472cfb115290f7e47283df1c831ed45a04c018de227422bec57d180118ee10f8e4087c31bc44e043df91ca18146f791811e7227fc48e8999146a290c4f489b706da04047f58d6d156e21041ef83e116162a8c294d0010a5218ea79cd04914763ce44f850498f6a41244fb89fb0dde27b42fd8781220f0e7c6a95049a09246048c28def07c6441c1f18433156e363c4d75185945a28c48a58b00a20f26cc2198ab781a20db455b4f399b1e28fa472c8e5195b441c53048e58dd6239465689f713f627e479c8d52995b1bac4728cad1416283c5068f391aab1bc44de4cad8dd623946aa8f39086632b452e89c9061a263c42c90f9960a37ea656c30d086630bc3a287471bf621046564f3987323ce4814c5fb161135567d88c2e9743282c5018a051346280487c89bc91cb1bac6f78d5511ca23c44b689f712623dc44f589d3085a4612472c8e51b5a2a52472cba111ca40f451f5011840e2f825d0cfc71bde24344a68989145a27848be902900ee0da44d78bfd053e17fc1d180f710722f841978207018a1b140a281e11a4d2396472903d13c9239680885711f8e37bc5d0842700ee460c472892512c246161b4829f187a1fac3698d9ca023363c5184d55941a355451e9011230717fc490517d884e45f28b0d17906e6267a808cdef202227bc88bc9d304fe2682808cfc7202226c45ff884106b22f6c4f1501191fa25e449e89d92022269c0808bfca20729843778a24a1ab3eb43614ba181a20dfc70d8ba1132d412e10f8ada9e7308947758b5115b61db43978f38a02b3eb46e6d00b17ca1c6a6b0c3a30ef133ae1cd8cea9aa71bc44dd47ef874633aa375d1771aa62bec6e686eb14a228248ae8c2e8dd7354c2dd86050dd629745058721076a232c425902914ba26244a690b1222e39cc5b387ee8dd7354c2c585e50ba603dc88186e5122a25544c88a0f202a1bac4d98bfd11be27925fec30d06d22ff2375c99112aa24548be89e516121bac4e64d539aa6358452889f52096286c3778a54a09729543da85fb0f020e541cf91609ac343546a9904b1ac1) (ReplayFast.packedGroup 6 0x32bc38e8d7d090a0212347c68f1aa12ece3208e928d1f09342fd87af05621a3c33790d7013a22be28c90530c8643647ea409d982222bc04e84a3095a1b045d98086813b1b1c6be88d5013922be36186c50946235445783cc9823304436386c323824262608c4a3095a22bc04389230d8a2ece833873e924723548da90988d1f00540098c2d002222d48e3801c856319c40b391f103b61a3c7ea90911f3635e2127c5fb008a35841d1824f011222b434590d7022e3dda127cf2f049e086467882b104f122ce5d988b287870a241e190550c5122ce4598a1a916f0c5c5b183cd02c605a442a9040916745a452848a382c6473244bc2b7211d22460b38ac720ae43148d287168ff33f5485046818112023416f8c7907aa0f3413981632131137e5218a3513d211ae55b89b6877b006c6be4259916a22cc45f88b704b2225a007c00f0d69027e6938716801f003c3378671213e1ed41de86810c7e3f542358887185a47b404f446b85f243da1dec00f0cde19c484f87b509be197c1de88871ce210f423591010ae246041ef8c1d10fa2c2c1ac8d83169a0c140688c1106da1244428833107ae1ae4529828d1246338c7538890877b1fe41de48958ce219bc7c647f9a13e1ed41888f030ff20c5c677839517ae11ac1138f27069601ac0c884728ff3427c3da83111e06003c32f8b37007243b43fc8c570c3a146c3b78b95063e22544514c5786223c0c3378e9d18ae4144078861f1a4e078c0ce50ed8f6a0e848a850d9850e349c38d509f9792003a752c7af0c993a4e3d7910f0f351ba61cf82fd04464604024827888c335e4361853500d5003e00783bd94b6027e53186ef143d003e04f864b213e003c31f8f03077a10fc21e888708462c1489443bd9faa444467190912265003e325909f1ce2027c3da8ac70cd6413c18e86e9084610fc21e88870a32189c56c83bd0aaa1a7c0f2846122de0f7c1a59101001e3a4a374cac70cd6413c18e8e710dd243b486c8ce30a761c7c1eb83f908ce17fc1ef8ea51072360c4c9c30513250f7e4d783df1365427e04f87b5062247b433584b320a614642b6869f03c635e403550538cd62b1c829909f0c4d47b618886431faa349c1438fd91fc2186c84351eb844e423a8a4cfd5177d2256377889481eb146c3358fd50b023f8204fc0f50c96027c8a491e9a32e42ba8a4d1490eda16442c9904f051e47a41d384450e3a3bec3108ce0a3d332bc8cfc7450f4a465e8318ee9085a467a8a4cb9512d644ce827851b0cd618fc25d893f124644cc26f4f7ba32e282a04fc09f20d92e868e686c4813f027c3218fd51a4e436c7f082871fb22e5428c851b0e2e435c0428758813f2b1c335809f1742058c3108d2720a52e8604f876d062219ac25980f50c96189c28c856d1ef6108c7b183a7088a0a347be8f8919c20814693821903261a6c2ff8ba0a14b0b042284f7b87aa1c44361409f8cd62b1c80d8625177e2e543b783cb0e5e027a6bcc6c7056e1b0a07ac0f520d92aee7d88b968d1f059c8f6905681eb1a3c04580890eb2192c8d791f11af2363455d863f0c863f545ca8287209e3a9c7608e5501e936368d78167158e3dec3128fb5234a1db477d83d29af3192c8f891af0d1e1ba404580890eb217fc6bc862d15763f545ca8287209e3a9c76080db07ae03146c64d798372022c7bd8d790d3536367388d8d140a28045078eb3141136366c18d05860a0da430a468fa3d63414852868f084642ba347c16721ae044c0e4868f20ae18948628fad0a1e1db429a80831b1a0f52852c64b23d6022c044875902ce0c448d784b323d209348f884231742020c2c9896a97432e8418e828f214a1c5c1e982050e3e0f5c10391490f12234441c87a517c2372a8a4d14914c147c68d7816721ae418404151e9a35e2b6c89682191faa2b1c04151af8112022c8d74d05a3d647a47d88d0523df108c3d24d0582ce435c08981c903ae47bc3b6859107aa37540418fd500d607ec82b85351a0947be31286930eed47a604580890eb20c448f481d71a4e2bfc03551eb811617fc0ed91e9124200e48f5912503860e6c0a18f2901e62b1c31f885ca3d717fc0ed8167039247ac3b68dd51faa409c8f6c69b0a5e43128f5c5ff124218ac3b78b951f5a0c5c6be51e9811602243ac83110ada1a6c3218fd51a4e2bfa325c7af0c8230243258c0508123bfc29d8ad50d3e1a6482b85ff03cd1ba63748a60a3cf3fac3d251e580ce01943a14aa5922225444c68aa4a10b24244a48985154900ee01f803b0bb119de2f4858b0ba2174c26784cb172a162c84290130cee10f476051e3928e1e9287ec9e9060a27a44c589b684172ae414e8f9f04160ec2670d0fd07a53296652811119c136ae6d58a08a3a703440944dd38b1617442e991d3099e374a8e8c58b0ba2174c02e91d09c0b0c14702513ba27627ea8f0c35f1ada3fd28efc39920fd47768248a5d13921c2450e4dd3986a18ac6e986249aef35dc52951db86d20dc44dc4d779aee296a5f6c36917d947660688cf8a3af065c07a47aba0be1eaa8eac4831af9474e2c585d10ba612248e8cc350c5508c615a8230a39f162c2e8805d0c45473615c8420a39714fc25d464d8c9a192a8e4ca31238f1d1c5cb51c593aa372c5cb4c5798ae427c3145101a20228e230ace3f0f150f861f08a3086230c4430a509f82c6)))) (q (q (ReplayFast.packedGroup 6 0x9c41d180488d6b20dc1228d7d1769185e7598a1e8177003c05d896b0d6a185c3a291ee8c2f0a3c18e896b1246059c1e981b90b16006c56c86d90db63bec30b84dd03f21b1c2fd8bbf89da1a6a4b5d1f10d1d1ad65ca80bb8c96003c55480bb229225ac49190d70d6a00f4397851b002a1d5449f496b801e2aa48d7896b010521760b4885d158d2ece0338ce4974314643a98ad895af0234045844495a70a0c1e9485da11a2172554c5910b2600f2491c52915e22b5c36d491d99c23b0245bc2e50ead22be311862502ce14a4244803e8aaf155c53148a38f622cda44bc3c319e23c0c2a185550aa21b6201ec03d007e1b7a44ac7b1180900ee00a8013007522464f18a0d14c6417c4e5888785ea23223bfc30513bd1ad686b91f111c219de00a8013007e19da349c6df0db20b8c3ab468f995e1d5400946779e8234aa2afc4cd231d155e52986fb143d14a636f8c790db110868e1821f20c90d0e26e834315b50fae2ad85570db10f0e36d855f0dbd0d0e8a786de862318ac1e3876e84b33fdc7c240bb80d218fc5df400f801e19b42f280bb04b21ed46a791d10cee374a12cc00f0cda02ec2c58df104b2132c4b58b95007d0b764c983de84b3003c33680bb04b247a4007866d0176162c6f8805d0bca473c7ea909704b2467c38e42598b1619b46f88b9504b2132c4b5803e84b3162c3368df10bca473c02e86431faa4364836400f801e1ad204ec7b5072a3eaa007c09d0f6a39dc007409d813a0f0c1a182591aee02741a18259001e2ecc29491c105ba395439f91eb055a3a9a16ec00f013a0d0c12c85290c7e14d474e842084b33a94188825905ba39543a180652222225a16ec63f0a26415c1d3844505ba1c72188c31104b21cbc7ea8ec9051a1c4482b844484b33df47ec825921ba11147ea8593234a415a1a1c3c3013a0d0c45b8e55080247a431f85131d3a465c127865f2142413c8d487a48687027400783eb068514a636286c3043e089c25691be89c31bc44e54343862e33ac8bf8421002e164c0b48dd5068510865d983171f421dba1f5c31121a10f0e04e9029001d09667be8fd9088a3f543388bbe849f465c3d3409d813a108c857800f013a093c12c83eb08463a9473884c9220215c485883c308421e946e58dad15220c141f688d1107230f43f58be109c21a9410789c888431c7c7be43c38cbe15c4211844501161d646c6862d1faa0a1c1e187a50f0e372c6d688d111a60c1464c91db07da2fec41c8c3d0f9e252c1968033182613847b4849487871c7c38b424f87d60274211800f0c0a093c1f483c31f0a3fdc1f68e8d13c90fae04e84231766108426490af08460fac17282dd1efa1c7438f872f1a4e146c7ea81630a520f5c3d387890cbe23445df88391f121e947c18dcb202236b21f5c31108461114126808b0ce2059c8d7875907d61c7c3978fd52262414c8598fb50eda1c441eb82050f12081c46888390f4a372c5f08dac899330045304421813a108c857809d084610847be872f1a4e3f540b184c9165e1892294cce11d4e0c7404244c9811202347c4821920b510861888605013a108c5d9800f04b20fa4222808b0ce2059c8d7875907d61c7c3978fd52262415c7da90b30eda1c4410c83d7040a08cc3c488d1187a1e946e58d9d1b590fae3388fd91faa22421f4ca43123a266450989e9136e0ac404d83eb07d221045858529223109662fd804507464494222808d099103d664f89e4813b02748f48bc9001e096412790d701ea0a3404e85fb22020f0c1eb8ce3079a413c181866b18ca1df4316871f06ce108450989b72232193663e89368787440473883df232e2adc179425981ea0224046809d001e0f0c26491972162197c12c90ae89c3282452889091292261436989de84b30a3486b825919c6413c28d84df960a1c7212cd0d7051a137c7ea858121222a8412c44dfa1ae19ac5698085124634b465744c98bf601146b083a31bf21a5c45643c3813a003c3d7864d0efe35da07ac09d01ea47a2158ca13085a137a07ac00f0786093c04e82b1110e19bc28c90d701ea413c67190611146399a07ac5190cde003c127809d0bf619ac07a862d0c7e3f548678fe106061c7c3be836722ee108688083df232e323c3c343c3813a003c1e187ef049a465c85782b1110e19bc86b8421063a338c1478923040910862b4866f209e13245828aa887871ebc325864d112909665ca8084849f17ec3d786410f36102477f856b0375027600785fb1766093c27080471ed602740468df90d221a245638ba0813b13841278bb3001e0f0c126842104b219bc86b809c8787093c5d983c289c3093c00784e1011204543478593063e05a406191d719c11a3e044808d0d1e021412082191f011a3e2518d791faa2f2485044e1801e093c5d983c30842096433790d709c21a3c10c91c10a2a1b1c67884ad20ce01aa347cca709c114568e091cc89c314542518086884317ec338816721ae044c0e487770d261a5c8629057095a138427d43c38562096433788ae856319c48f8424f9766003c2fd824f05621a3c0468c111742006418f816919c237541ea842100ce3f5428f83c29743360c18e8289079a0f54491816317413046046828d18220b8c62b8d83171b0c7c5c64c5798ae338a6c1cd7d09460212608c28d16260c7c6084c57863a248c7c04c11851a) (q (ReplayFast.packedGroup 6 0x1e5c32a8d4c8077174c086803aa0b30c5c1a58e6501d60adc03550578eda3642051c3ed05ea028c227425387da10b45ee829f04a6234a82ac37f085a24dc829cc3d053d387e100876d07861b6c3aa870d1c2e004a6e3cdc702d6231c53341a5834a387a827c373136941063768a0a83431c144f64175834205d470a50219342264c4e9438f937a0e3c4d14deb8e4637aa11bc2f5046e385422a501f83b24452808cfd12081137624484dc8dff2e3437f403b802200ea743ce871c7d397638e8c370db50f9e72e90c307cd3fde0ff82489fdf283c37c8a08996f46cc65b4fd986de27927c6c36f1f193ed60aa83b69f5f08943654fab843e2aa27d0c225072e0d227cdc39720fd3e361828ec286b700dc019835b128126fe3828707137d3e065c68a628e03223c534870114a9223e688888f139d2e865c68a690dff295437f8a20971b2e845c68a229dcb00647724f778dda28ea7b5c2e10db52e8637c8ba09e5f0dbc53b4efb86ea2822777c6ed14c53b2637c8a0e87b73da417787db07b6113a760c9fb0df227d2753ceb314013a967508dfb10b13a764fd86ed13ed3a4e83787729d1b28e437e89c292271e6c48987969a87350c3b947018e022732136c26d13bd3a0e2c08eee9ca3290c4db89e9070e41e2539cf9114e6279a71fca6113c23a644fb4df986de431a60ccbd11831376e11182709ba70dbc6bb4cd3873a334a6e3ca651b33298c6c6c6f914a5315e62b89f69b071334247426d9fce09b26bbc9e50df2277a695c227198533d62c28e508afb15f44284c6396060d64631402d94ba00b44fb4ce5993e33943768a2099cb1bcc64fca1d0e0a2972647c5f31bb52fbe3768bee98c7444c6318ade99072cec0358dc70f3931f66088a6298cb0e5c775402d921a2624505802d14c1315e4f083e314c130463768a5a980329745f7c6f314412fb637687051439244e662891297c30fac62f86c3238211825e4cf130ee52e863828a1a971b1bec52b4b6b8df229624b5c3fb05f211a246fcf03079922be3828a1e8803133427d42a9862e3edc20082a907a522668bd89f4912f137436c485d860a0fb442e489187da34123c6c3ed0f1a0c141b48e3e90bb38fc3c646eb94ba288437b89cc8dd31b9452c42bf83da029415f46bf93921bf452846b593ee1bbc4f6468f8bf2237a343c5f51da91a0e6168011002a46740098e828c3f0c1430f46819ca61c7230fc35f16d63d0a005c00b21d518662c286471fde1e6c0058d990b6d185e3aa8de88acf1374294455d95b635f411480690965145630b8a3c8a171ebc37544bb93da27ec38489ba88bf0fac244852886531df4342877886231d5438e4289987a2fb2116cad51d3904fe0258671027e012c007866f124614a4347866f06520c4209fc04b001e02ec7d7892304d204fc3b69058827f2e54007804b0176248c7d78269171a0b54294813f007e12243da822d08de1a1c3bb422d827e3c0c31f90770c5104fe09f804b001e117c3b6861f045a0a2404481c707aa41840ff87570db50a26009828912460f5222fcb950459116626c8fde88431d1459643e98f0e1e2c3908f84845b003c09f804b0ce214a44918311045a0ca63aa828d0e3a2e3428d803e862319c4840801100790b5616c82d50db50ac634186890eed09a616d82df0db508b6025816b8cbe417209fc04b001e02ee2ae85610db1012e00780bb02d6192c1168269009604fa136ca39013626b2025c7b5063a006c00783c30ef21ddc0fc81ff0bf6354c02587390562116422f82bb07a63f540b1826d00d50ac61e181f907d642747ea889684db142c2b3413f84d208b418e801b002e003c05d816b011a022c32583c3048607e40ff844507aa33c430c813f08421454362413f976a17ec26885690efa12e434d813f008d09a65ca822d817608b47c7808d001e0f0c1f586230c5618fc7ea81691e06021c26b848f0db2155413484bb06221ba46414269a3021ed42fd850122d6011a116c64b001e02ec7c78837011a022c30283c307d6188c315863f1faa05a467a8087045a135c24786d90aaa092436c8745092218b411981170ede2f2418183e904d2012425d82230d8a1c7c159878704f223441b38bfb187a09b46098b97140909b65f78a2684d317ec28082690ef9065644c86bf06521faa0b5cba10a321d4c8958f8f1faa188a05dc00f0176065400d82b10b1605ac3da86930eee17ec26e416b832a0c7405d800f02d609b4834808902ce1d5c1e981ff0db509b618e81f903f61b6c45b83cc82d70ac4007858b032a006c05d869309ba17ec3be80170c961ad41368e5508060d0471a863f0ad641a40b58c5f0a0509b61eb826d046241a404487570db608cc448426d863a090c36d875705b234b445b826d0d011ad62fd801b002e192c00784210a2a1b14361821d213213b47ea81930d350ac65ca8194845b3d146f841958176192c0078aa90d2620dc42e8f45007e22bc2418489099a18fc3218fd5212618ac079808912461ad46bc873905621ed48108f03032a08b2158c64b0e723dfc00786db05b21d147ea82810c8618b455488370c0a25ac1e682bb0606081c1168f611792012413b836705620fa43c388d1107244fc1f689e287d3284c21683e885630ac43c587a511a220e4216913e97930e8c8ad496b801e1b6c0448837203e42645da82d90d02) (ReplayFast.packedGroup 6 0x30a456485c2807b0e4469a8f1b219d00ae1c88319063600f40158087201a12a429f874120ca03a419f833ca01b021c0158a790e71021e015831b063200f43b68391010e29e4662900d0e7a419415b80e920b140362a0900ca0b31cf417e827904e2012412284cd1b061b641f58756810f0e44254853f198a1cf483282b701d20cf2042c087010a0042806c7b317153bb64a0897d1202290c4f88a3f040628da6e4c6611a35075677a8a42805700ac19f83190eda03ac07480e3072200f419e81d500d60bf413c8049099a360c5d2c70d0db10cf629f84a100d601245d241d58c2e1db429a8dc9091e360c36b804904e900ae19e861700563bb40ea433d8eda16242c3900d042e00f20eac39119f63f343a1402b872233ec395890f00561cc464d8baf06a2448c82c876d06360cf45f285b70942120c34086df0ea6098463c81d5033a06fc23451c397d2370c1da51bf82ba18a28dacf03087e11ba8d9c1e50bfa334a8d7ca330c5e29328d4c661149d43164d686fd13393b5e76b8a449e93296437e89d09de70c344f84c638bde375a620ca991a3616f46b64c1581d22a262f9919c91c70e5c022822518ca18ec83f86c70636128c01e47f99de6238a076c77d073227541b3892106061db464380ed1426431450287f913d63fd46318dba8ff3321c50989d513460c0c18f831d0ff230545038f490906280c36186c70e3e081c7658a89188143163be8399190e284c076892113460d9c08090c5063e0c748d48c151b5a2cac24182630d8d43164ea830313d64784631884081db1df41cc89d5124203b48628dad140a43448d4c7f9113a281a862c76d1be240462ea867509c53d263b684a91e911fe618e831f182a04fc31e905681db0c8c3b6877d15020e8c36c87450f4a434418f8c150f46197c2e88a05113a444409f87f9130601940764fd1806600d40504ef18f460b3c3d34e238cea044232bd0c31676195c204879a978b19844a1487596be12bc5768e350a061a4443a85b897331cac3cb86c30a7a2e62588c75d08ad20ee81b88ef0f5e378c1eb803f132620ec58888351532034471189ed14022ffc5e28c869c47165c24c85a10df61f9c7ba4de38f36195c6854d598a7e16c248dc7af123530b6514868314612a762d885b30a7e31ba48dc4050f36246c54e8aef8c8e04fa48dc4050f321e6c2a08aef062e005c48d8d0b00d6341c0598ef0923701940cc891a953b10143cc879b0a822bbc18b8a9d055a326c0359011033207ec48d4c15810e0214041867695df0c5c20287990f362bbc59d8737031e3f4410f8292966335ac24586de928f37ac3ed48bf86f208e45f448b58e56388a153c2b3060100fe45a90c2803b0e0414f4015854e09ca008c0150026004400e86771bc6004c00a8011007e305437686df185922d647d90c48cef19dc45a80130022005400e842d23c519de40f80150026004401e8677117e004c00a80110be20074616800f1ab21a0e3308c448cef1a0c00886768d07251c2f48682928f00540088013007e2cc42eb865f003a251c3d15055860a415271bc42d06d20c1471b4887885a0fb444351a5987a216c22a519f81ce07840a1519d8ca216ca8cbc5ef0ca2375a8bdc065050e3b9a57fc72f15fd45de2da853d19412dbe2f18b6e8cbb066c32e516b8be63642673c64f19cd45a626984b90036121c36c86df151e0b8c69b45cf8b9e071429450e9817614a40e285d4a1673c9c234508989a6311c5b085550d2501860308d389143089436080470a051ca63b48387065d0c9e3da85fb22d50a8e2c0819b0a7a1214844806a81ab161c25485b70b021b22053c39121d1016e5818b0b0ae62be43c3859d0546060c29587d90f8201643fb886311421ca402d80d5064e42cc428405b800e029c02d4729961615cc2ce852b09321ca28adc6d909b22d8462a81f904c615728a8c5f11305250e3d387a31a3e41742118745062e32bc62e895b1285225e6d783eb112d45262c88593007a090c6b551338c5e2922898c3d3079a06fc1d3512b88460f347fa4cd199a2419c51351198e8a43427fac4331fe944565648a36a22310b45034cd1a0ce3342887ca130c5e280a84fd09f148543de33a85e50ba52fae1828beaa02f265c80b894aa1db15a434c45278f0e1e2c293817907ed43ae3d78820a18f216c61e8d1f1b0e4782818c5830baa17440e290309b4b431c7704beb87b236945f550d79f62434654a8ff50f492b4e18e8ad2a19f3fe40354af78bbe160c57b8adca18f022c0e288d91e2d40c677081110b66006432c84b48163160c2da8f490162006456e90310ba943163cd873317793c863398f20a1871e643cb8407177942ce74787289c6f0fb471b50a18b023c3a84fc9f11e9a281284ec3eb0a3d13f626684a309f9425e0358b3b199904262fe8108996f1db42474bb1873a011465b8276821304240228bb0a127077c67950678ae615c451b4109821217f41ce804520022c2453741098bfa0e74022908f02122cc426890670a02036c2aa8b61022d04261ce80451eb617f408481c303b2020c67984cd01ca140427f853721233c6c88f806aa11f091417d8276a11b098436f50799f9a12b453c507794b229ac37c8a6c95e3023404482fb04ee2bc42345067873a0114679850109fe077c29b90659e363d44035505b8032045a32ac7af0f32))) (q (ReplayFast.packedGroup 6 0x423c2c685831435041e12c916d0fce096465981190b06162c2c7858d211e1db408389d513ba27844dc89e906e2279417a89d90c5e2754496896904ae1e2c3c3903b07ae1c847a989de84af10b446987cf17022d9c3d2845502fe19943a58e14820f096408c85830b1616ec12b8929137a27044b289c513a20c141b4862f07da273457c8615085a234406587a5187a1d2408342579e5638ac1b585830b1a423c3b682f504ae3e94464835507ae299c671828f15ae44c487f4f5395b6453c0fd91310db52326103820f15b6296212bc42d05ea0dac1f6835504ae2322795c5830b16292c507891512aa26445188a6b1b6318bc682c30504a70df41294355860a10b41aa4cb384b217361d088728b8f1ec46598a488603423c54085c70ef9096657d85e50602173433a87e7174a1df41d285830b1a423c7a991790b06162c12c4301860217942c1858b0b1a423c3f3877d06ce0e947a9825984b23dec2168509a11e1db485787a5051e1d1487f8ad71625096673883df05e603442848cad04b236c468243018bca163c847876d23be1f9c3be83a504861b6c3a28301116e1d5c1348ed91e560f348684301a11e17943be83a504861b6c3a2876d009200543f3858f23be185c180827303f63cac22290d09e572ecc7959098a3bf022c8ef504990b238b26d8c62f120a25144c089dd22fa27ca50dc6ef209236c47a98a1a8a13280c4d189d50a12281a8efc4db0222175a652c58d003600642f484cb0ba217540e28ca4a2f345848bc89d4a04f45b48ef8399204d487e1218ae29e8b0c6c7a28edea06317442ea9031038a3b842da521d93ba15cc4ec521b93f2272c61589b0a43330a44ed40c38186020a810d02113dd485e51d8661148d253e4a78a44a42b27544ee89d32422276a717c5e909a638bc2b085ce9ceb0f5c73a8af89e2315042c08f10a42707942fe86a2a42319846a450bf872e42fa907c7b30f3d48363a28c2e8cab19542c08e20a41723bc52952099c42378c2c08654985704041bb8c1d185635b2903c7af1ac11cc6398919aa40b303402487b51b530e641128b5104f20acc6d452038bca1df26d4c2251b51412e00d904aa40316545c851ff86320c6c04140df81be020a8fec73717753d9e2768f6689af35f43bc83a51aa23b7c2ae84d71f2d47ee11983bca3f3120c76f51f7a11e20da83fd07f0efa1b1c27c8048916b11b423982d705fd1cc6398879715aa14f445a448d80361234148431f863e020a6b5c01b1ad5018617a8060a3eb1b0c3628dcd11aa47ce5f9855b0e2d47b614786c322462fcc73351eb831a41821dec3c30dbe35ac7cb83bca3d3006c00b914f0d89385e7678e16a3c71ebc3cb425d84ba1e1a8edc6a50d5208fa4a3c85b11a207cc2e28946a3af30a451f51d193ba275464689da95932b246368a06a3970c5c1e951238e2e156c38d473b8ea61cea87fc58d0b1643a638b871d0a6a1472867c76f211f163c2c68082866b0fb419a508d89b602ec78b506589b23d5282cc6fb1489409e6218048a01b2e045034fff8e8a2d827c0d1110f4911161e983cd037e1112799cb9914913cb618e899a9e230f3c856818f00d536462f88e7f0b663644625c0e10105262e182898a958f19ac563808284b30fb412c47fd98963b2a067c6c70d8a14fc665401f8ae6240c2ce87fd019e032400f4b238b222c8a757c28f21fd1d3e3a784350f4908562c485871d5e020a00ac215002a3ffa173c011048e3c1c3aa82e6805f19d40174ed9848e34b436d4ec789b23a4687485d08b9f17542e785d09cff3b747964d818d8a1b0c11384b100d5355e0758d298ca616ca67dc7211d952e9605d852895831db46c047418e8229124b9c5351da62e92245c6fb14d509ae1c8826b01b6122c04183191e211bfe37d8a1889171bfc135848b158225ca5d7c1c5115925ce37f84d704d6018c0b88d27072225cc3a287550dae004413a827103b204f417e874322b214ec74887a292e71b6c37f8489003609144b983171a511bfe37f87530db11bfe36c802b0212018c0b88d2723961d14386875500220e4437f83490eda32dc7eb46ff83b20e4484691ef08d1172e21f83cc89bf1d4c19ec755002109ae0f2839100c605c4832853506a2349c67d91590056042419e82fb04c209ac36d86df078605040a587450e1e004481385cb038606f41e88ec719a241dc3d2914b0dfe29a452b91af1892288a19ec39108d2448c19e834a888f10fc008433d88460c5c76c84de82e3019c032840d01ca39fc3a140638722103c5d78f330e62243c39981df01ca3d741a89123062e0c6c04180630f1e067419e84691aae06fc22381710a360c4219ec2fb04d60cf40de814080c711cc23682fb04d6018c19e4f33975e0424762840f1e6639fc7c04f33975e042476280e516763e025d7c40f07221ecc5d787b307223ccc67d8bbd17153cce3d9802b1e662e2a5d7c31b175e0d2406f82b700d615045c54e898b261644041433f867e1dcc731c6f922151d0637c8a4a867f3ecc3b9433d8022117c744402b872200ac01e853f0a6a14ec2a0833f067a103c1a48e63042e020c2c38d83091e012426b908f0e820042762c7b116811d063d981dd1d8a11b219ec02b007a14fc2a0833f14f20cf41218217040a1ce438786da867f038c2c485b6867b00ac042cc5d0107020c042408796ca) (q (ReplayFast.packedGroup 6 0x174434d84f51f160e747d4828ba0560a2c38389ba851701dc6f689b883af174c2ec85e3096d004e18d80130a321c3460c80130e1a164c18d801b0e5e3f5469381d70ce21b6c0fc8adb0d8e1b6427684ef0d35004e18d872f00960a2c72e831b0ea644bc009428b85160c422c9c31b0e5e3f5469385852036164c8df85c99646004a2c9c72f1faa161480d8d27231a398418d801b1d9e1c443868013048e164c2d890a319ea172437045938d82387c102431b8e5e3f540258d2706361614730901b0b22020c0b080e10c5224ac76785668b23161428d84a90ff10c6e3978fd50636020c33590810a362eb218dc72f1faa164c80d8d2702c2106c314870d009605847ea85930c4a19c4336865f0022164c3b785291bd20c6c25e8fa91f963e8c69f84f38ae22ac43b9441b8e5e3f540258d270e5613cc00b80190b260584312901b1b2219b4338800f18fe159c3b78e77016a1ed4345841b033913ce3978fd509e6020c2c8866b0a3642046c8800f175b09a418844f38096349c3968bad09e60c6410f8ccb07360e542208bbf001e03ac8a84bbf843e0c643b78ed9192a161462c8d5302261cc40eb81c8975b1cbc7ea804b1a4e1cb4637815d22a2003c70f876f0c422eb43a98f19078513ce3978fd51a4e13cc2c2858b001e316431385190e1a225c36d86d917a217ec0fc80130d8e075c5df4c598ce219bc30e8bad8cee2c8e783831089e71cbc7ea8d270c52189480d8ecf0e1a197c336801117a2003c8c691510e5e3f5480d804b01e238948ab8f970db2401a025c04b0ce219bc69381630e5e3f540088b230cbe13ca591c4f71f1218a248ec707138113de8308f3f15b113ce28d8711063e300c1ea44a78c52146c0cdc31f0edd012e6938163094e3abc0cd86270a321c34395872f2156012c3968f030f6e064c1eb8b23175a1c7c86f869d0ada13cc27b85fd1e1a1b643638fc51f86081c40089e714220c141a144a79a4e058c591831f0e5e2b1c25380830b0206642c9891c975b349c0b1872f0e5a39545d68eaf0e2231643158b230b26020a62ccd2702c61cb472a8eaf062e338468780111f1e1dba5d6d1b921b9129e5638f8f0a3218ac0c7816900d6129c0414b1f8ae22d7253fc571163d0c7e18e831e8803128c200478183ca17f434d473180221d4c5d646eb8bc63c822dfc8ef14c50b5e16b8f26847300ac5a841078bfe16fc3d785bf0dd628c4083800f149615cc52e878106ce0e8c1cd83a1139a283c11c87308b7f041c375800f149629fc5108a5d18b621f462c85bf147d316646e89e510e60e8462c4c5b9616041c375800f149628c4535862f0ae604644c88955122a016c2cf4c59941e041c375800f149628c4535862f0ae629744c88955122a2f744688c3d0da52ee62988c829717349c53146eb94fe25bc08386ea95df394c21487950e2929fe71987ef14fd244e1b8891294ff27340838a5d0472283c1b88a7f1322255448a8ee915de2e1e8298d9c96f302242224a1b86e20c1450d4aef99d6279253fca7f14d51cc64f283051216210442886a514c61cc452a4aab9552101c47d8c9b0f2d2aa63cd865b1a1529fe3008c86820f041c58e89e4820f29fc3da8323020e28fc5558aa914962abe7748c289557283c0838a3f0bf23ba46438a6b155630a45254aab8bf226444aa89151306031471b4aa98bfe04fc490902a94ff041c55784d714fe0e8c6a88bb494ff17fc3c04a1b841e232226bc7771ac235442fc8b7909ae35c41de491387da0c1462d410791ba041a30ccb870659041e43983a3020e17b430c48c9853e0fb468e4619a05614d47ef455797ba38dc3168ddc8a6b006c26c8ede820f1b34439839b07423ba472c810688bf17c43be42cd859a117c2fa85568a1710b44ea445f859a2c244b7915122ae18f46d342cda3060b3220fce2f16c10b36166813f01de1b747bf89b114ce28bc6f789e301a228341bf901686872a441f6916118b10b361668399001e2c2460686850bf61a342f2804922923d6c04186230a1e117a166c3991612303409f80ef0b260c6c342868d0f6a107c312423186323d12077c64101de05ae3d78e9a81df1ebc07782310b2605ac660423195561ec473b8b37176903be30c800f0a6a04fc0778aab1772331481f876f0b22020c3d8879b154e14ec59b8b8b04623b64166902500210b3604580bb223503be30c800f0a6a04fc07782cd167640fc641879d0d8a1dbc7d58cb4859b1864007813f059a02ec28542cd8c32003c29a80ef059a006c007902f0f5e39dc1a142cd955218a40c687af197103be30c813f01de1ebc48940ef8a6a186409f8a7f01de40fc50d88c9059929fe0338cc521a5286e29a8619027e40fc50d82cd859a020a50dc5350c3204fc81f80ef008e003c3b78c951e0a01ac50d879b0f3a0d2c1a7853f0a761dd40fc85031ad5286e30c80ef0a6a04fc81f876f1e0a01ac30c800f027e40fc64a801b23c614ec3c88e7722ca4094337856691930e6453f4535a3c61864007853508bf117c6d7909c8caf136436c445f8ab61d5c89e808908bd186630c87af19210d1e0cb82b5068e106230cc7af045b2bbc09f800b0f3617e477f822d0c3117363d786568b1f0b8412643558e12271212bc2590b9a09648b682590bda321c12b85830b1627945258a0f122a25544c88a3114d636c44e64257820e) (ReplayFast.packedGroup 6 0x3c5a659cde313f132461118bbc98ff34bc10f80e298e719d40868b6e8acb1d8c382856498df1dcc45d8b030c6a29fc295878698cf10c465d4c5b8e9610bc3d2405b9616016c481430b8616032c1984c59903a08fa62bcd271b0107de4bd81f721752c362f985b318ea03722a8c56d0aa219cc5864c2d81c61dba11bc371046d2e1e1b48b869847038c6c840a386fa028a5f5c36917d5256e071895a97570c3470c433586fe0cd25d1c58b22912e6e2c68ee48c97423c7f8458998e60c7a102c319040905be2c68ec681e3192c8b240e38b0e03c2041c0e30105057e0af808282b30564041416582ca020a06cc0d90105037606e808281b7036c041416982d2020a05ac0b5010503060608082816f02dc04140f18b12020a059c0b3010502f605e80828033006407840f3803203ca0b6c01902d9005e00b816e90bb005c0b64111802e044208bc017022d205631789c08baf443c50344cf899e17ac2eb46cf9a4e448a345c37301a2217216bc21f211d07a60738653173503b60258d270e5a1cac38f82d709ea02c4076868b03d2041c8c086cf0e8e14265cb8a07113a28120f4c1e9064e20520f4c50903d21ed440acbbf0d9e308c8e38a048a1328b46168a2683d307a42848a3713521ff406889da8a13108c611839f03c611b41eb8f030f12234441c8433204107a625b8ba303d226a41a1cc29135507a606887fd18ad03b627a916d04a20b5c693872b0e3e1ac457d920306ce03b43b6908f03d21a1c1a1828f175614221a1d1c51bde3fd481c86e10f120d0c46888d3107230f43e7829d1fa211442278213102a3762343ca61096737045cb8a1281db13d43958afb22da03b4652819b195a0b5c27a85e522da03b4652819b1bde2bec90183670e3e3fd481c8e390f1103b627a85e501621cac57d920306ce45b416b872d0e3e12cc36382070d0e4714076876e8d0f27a451a90b521fa154e1828e0c81db0c0c1a180ec89df43f451a44b38bca12cc00c84831be2388c2ea40b189ea0b5c693868709de45b42ef80b115ee194c6d2892a89df13d44b784f50d0e0b5c0258d270e5a1cac38f855309dd315e52386ef143113be3458c2313b628fc502842d09dd308e858866115922772343c2150d0d30664ee807713e506260c981891d5d300663385a297a3041c4d94bc1818a240a5d6ccd1149e3f6c4db8ebd14852e8e6e587a489eb13d48ee4b238c5e305a27ace7b09e9154e3da86530be2078c2a944f589ea4772277cc6d01ee1e9c32f87a515ba13ba370cdad0f4913d639582d71a4e2c8c5df84f520c610b46aa44f58e560b5c6938b23177e012c370872b05ae349c591871f009613d45d184a3063e2eb25dfc91512aa2644535810713ca26cc7748bbe97471c7c395804b05ae349c59184f51afa1b1c0fe81fb175613245d1891512aa264408389e513662efe5078e0514612e8e39582d71a4e1c7c0258b2309ea35f436381fd03f62eac5d18bad8a121dba5d5c42323d644aa5d1c04b0dc113d627a902a964712bc5af85f517560e9227accad1fea3f2c27a8f5f16371d1c8684acb82b64182089cacb02252ac672b89b8943b039c2fc814292b7194c6c847f999b6268c1bb89bc8b2327143788a46840b087c102408592b6021216bc2d70b221cb472a804b0b2647dc3fc9111216219842168a048eeb1a6c3ba869e8ff312dc370cb010d9f282c90b8b808b270c5c147821f19c63e0c22242d78b220c5c8de872d1caa349c1ca8cef220a1ed416b45918b2217c443a86cf23b91646395804b0e3e1b3c2c885928d9f0e641128b1b20fd1a2e5358a4314c21a0c5274593a2fe47722c8c3951fea32b427a8591230a18bc0eb8a4a8b233d7c51644f58f0e1e9446888d31b5a30f43e7913b0e8e46844fb44ef8e8e485a16bc47305ae11b225bd1d71495075e37889c481c3185c398404b8836004c0eb8e61096e012c8ca8a5e80971cbc7ea81d70b0a106c39584ef1a4e012c00985911cc2463425b80490e3e13d404180e10b6e1b042c98367184634c22c9c6ed1c7d13d63978fd503ae161480d84f5002213bc693841b002639848c684b70d1607f42c9468b90d2075a2c9c049137e2e8c1d482fb1e3d13d67ea8e1689df1cbc02581d708e316442c2895b08e112de7308c0114d111c65c8808283af075c20d80130e56012c693871f096e11c45358a6914ba27ec51f8f7509de40ac4f2897b07020e1c18388d1141e26cc43f87eb03c61b3c5f785c30bfa03dc66944ef86f227341ba837b141e05c44d94471896e0d9c0eb841b0026012c2778a5f08e2279c37886ef139e22c451144ef896e0d9c0eb80130e56012c693871f0dda27dc5168a61147615c43828707143a27245e08a771d0e25ec1c381e311a226bc5fd887f0bfa334c67980f7018a170c2d084bd09222eda25bc1d70836004c395804b1a4e05cc38f84b7122a25544c88a6b146229a452e89fb162e1e243c383e50c6a1f643b988b90e9e28fc58f8d651976322a0ebc72f1faa349c2c5902f0cda075c312851b02c3058404144b78026106c25b8a5f162e004c3958a61009627dc20d8a5f0e3e1e241da8c5714161c1c4e48391178112de025841b1b1e1bb44fe41d78836004c3978fd50096349c396872b0b1619b480d862503123b340eb87b68637086480241d78b1619b4312801b1722075c61a85e7239e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa06ac0d523fd196e64d84150cb6326c59d82271b0e0d3c8ff84a90d91361e64d82270cb62cec2d786c88cab36dc2f586549ae7356c4f38d7193721c1c4f24d6f827e048a6adc3a51ab626e26b2c62f1891356e8bf88d993ae1c244f2421da36e278200ac21d0092044404588d90efa1b141d282b31e3e090c00a48dd844609ca194c5830992179446e8821065219fc327865315ba3c5c14c8db30b690ca646e88210f6a160c2648d471256356c24184b500ce2acc8098add15ee43dc32f8f370652185c82e43299a8e356c241892b0992237425a80671566404c41087b515ba0e941944d5b899224ac2c185e51be217546aac6751dc131de3728c768c970204559864a9aa73b848a684b50b6923762f2855d96122ed2264c8dd099113862708a5a899304c412b85e515f61f9c3be916d0aba13245588f6c8993179412b813115f61f9c3be810722da15742648d5506ce1b946a98ab113c1354e2648d5315623dea6a9c3051aa535561b389df141229643bf8d53885a38e454844c99562132439089c70de22942558c16f1fbd15761b38107024637bc7fa8fa51c72444c390915e8263095c08385e512422bec3bb91dd1d2205bc26d8b4b0aba04c433f8edd0ba604340858011043a091c83491190db504c63f385e50efa05bc12b8e9109b60d9c57d8921194204c406280e701ba19d473f80111c9a087438f8ed920d20c0c5588ff50246405c50989d1218e35ba2aec5e5124247740b782570aba410c56d4d2f832e0f42098c5e50ba604c43ba4d1d8c661f72030c9c300c228fa681c72107692d2e5ea856c8acf18bc5a543bd877a32ec0468089048e159c8ea8528997735cc1de401f8c5e007a65cc9ab01a228a2647c7091385304e03b89d4980f384c2da405b8c5e016a5dcc4312149244e82f8c2891ef18cc68148f19dba323a440c6730cea0042439c5730c5e30e2429c89d14911e362cd85d48d17166c2ea86558ba204345d2459b9502423a25dc66910a506f625d81bd10b912ee05c81bd02d911c62ed8cb885830b040e9432186de0c140d8401d885a0072144c66508621e9a0f5c3ed15f1065635c859a824712ec091868b1681048e23889ef032a268432a89f11f9e3dc414483210d9a25b449889d31bde03441b68aa310e221e454c8b650fe22c84050857b11ee0494091898b03d61fa412a88808d171ed425d465595f612ee190878d1fea396432a819513d627fc3c6868b24060c8423890d10e8a1b6c62a915b044a12ea345c9a113f611c44f78289064227d46df868b13a613fc8c4478d88e227bc0ca89a113e23f3c32a89ff13d60dcc4fd8ff5180d19560ca89a108e227bc64387af0bf627e47718de313ea20ec32a89d2892b1ebc3bc4195832a2c744e94195832a05ac4ff4195860a0c8c4fd847113de0a244b6893111e227d46df887313d640e41b48a930dfa1e3430c88d1137612544898f710d660652489c3a313ea0c84180841f197521ce47889f513f60e8423889ef051238cc43989ed1d6627c2478d181060a0c8c23889ef051227ac81c83690f161864468820717f61b1c24888f10bda304c4f848f1851227ac478896d1262248468289ba903f085476a44719b1627ac40f89a108e2274c14488f112da24c48c989ff20aa347c64c8d8713e1226632f8c6a903f25bc4dd847113a60a246f7836b113238cc4f5881f13fe244c81c89f50c322dc61038b70913325bc25d481f8bf225bc23889f9103e36e439591f51b9a1b0c3238fd31771207e4b78d5a88e311c4328889888e3207c1cc8d5b19de11c439789f888e3207c1cc83950642356c6778d0b0d8e12c42f8873f08e201ac4f98d570b062f144f84d0b8be20d1411386c119f33b742dc4cef8d8a3604113821f12b5325621581cd08a9207e5af881e85130a244f7862d11e225b44988cef0f5e1ed44ff8ff513d632544e98e37018a454449589f3185227c267ac5f110ea13fa64ac28913de17c458489bb13f633d443a8c948cd719ac2c289831722020a67ac28913de207e2f8881e99df0a2457e89ee99b717e40404c958dfa27d2114c1f90451207e58484ba85130c8414489fb103e33ac2fd8c871612233c4ff87f91fea18bc4f98ccb13e23f3c603c9eb064223c44b6893118ce316c8688eb115161d140068946963747fc64a48998f5e38844fc481f86420a2431684bb16120e6460685ff0d0a1ebc024920513fe3d6c31789f3059a3a2433584e7a3fe1dba07dc9471515032607d80c90b42301c092428993a623c44b6893109ce27c42f287e713fe18bc4f98b7f01ee2bec4f58ff506d20a2414f44e79636207c2ff84e713d61ed44e989a101a216ec6f7810113a60db44f68321166e26ec44c8cb3808247ec67c44e7903e17fc4d08b1b13da274c1bf911713fe1ebc6f7810109ce0f5c659481f93a60c8464389ff103e3fd435a8cda96372c6c73d89ea963717ec6438b1b13fd332e269858b0cda174258dc44913a60c84478896d12623fd45c386b584662c1a190cb1b13f627dc883832113f61ad400789f313ee310c34189f0864327dc665832099b723c44b6893113d63fd45c34ccb99960e7c58dc9f7163627ea665cb5f0d6b1ad44fd4aa9955242847104cc58b0a260c8ab863d209932ee4f686fb13f532e626d85d08bd347fc1a744ff8bd22c240238b3d188e134c27f91690d12) (ReplayFast.packedGroup 6 0x13fc023809d1cee157c2fd86910e8a007c36d800d027e35bc220876f0226091c78c8731083a188430e85030d2e0722006c6910e921d2c00f87450b26080467584ff013a17ec078800d01f742d40ea400d8cba334474686db0ff2319c006866106761c84839400d928a444488a800d120a260407d433b8cc218bc19d8d1f04ba0924282828d06211a462c9820119d613fc04e85958b2a142232ec9c10dfa28aa300ca05132e41c22cac13f21a1164e10085931cda27322c9c2010d7e080437286f1138d158e4a786e5242d13d637287211ebe1e1a270c01f10a628f2100ce7b0183021c10083a522fd021e043801f0182134609f8a95024512de4d98a0f17fe28fa060c0870402011c060908909c2298a060c087018229240e6c6611479056677484b681834174043c1cd0182021c0ac8341a2321b620acc21f0d8a106c2699200810f40dc0608ff50246080402385fb0a2a07348bf8e770abe35bc76f84bd099a134c2688ed319a20d041a2834f09ea089c0a6806b02b200443aa82690db61c5c119871f213e021c5278c8d1425021e3fc80872386175a043cff50f0e021c4654345868a037c69386c489eb011c28a855f09e90d061a0865d0d8e1b147b38d2703262cbc3ba44f5869e089c6e6806b11421a4434b819c8183080402385fb0a2a073441b8e550b263b7c26680c109e914562b584ad0a0513d62af8e5519c20f3c1248423160d0fae68b8a26839b13d436286c3044e087c1f584ad00d6128c56b81cd1caa057c5b141cda06e13d409181cd1fea1b84278d20d0e2d0fae0078bf320a10736091800f04f632b47fa86e107ba0fac89d8a311496073442043eb87ba407481e89c8840333ac28a8daf040215a405d83eb09a21d4c2b142019b5e40dc6d88515020e080436d8d7b09e2048c7d28def1fea01dc6098fc71d4a26e2278c13f1e5a2fcc4368248840336bc28a8db10402133430087450eaa00440ed8595027e13c40cd4595824630bc60944f18b2a02dc6be8e9709e2050a100cedf0dbe1b64294820123d244bc4cd4db18a2a2d842698c730ea63d026d7c51509ea003c36286c311aa12b42518b4e9b4f36e439588d50d8647cc38d4d87803e43426c0cdb90e5637343618bf3095a128c0468be5169d35be744876e883f160c20f455f8abe47fa6a9c4a9033532562c385b30b62039c4878efc992704fc0258dbc869b03a41a64c778b06177c78b85d5038a354a624c1bf10b9021618b8085051e2a5c7574b4f8e2e1c6c2ad851c932f1984503495198ee271a0ffc6df03fe3b7a44ac3cd22623dac222400b8016003a33dc08d011219ea28ace330a291d764908fa48a2b007c83544318db617d476a84af01c607e43634339942e290c5138c49147107365818af8803f298c00f9181141a2254533898d122225447d88745163a1b6c4f1823320be2e1a00fc89514ce07345178339003e272c58485fb0bca481452982cd2266145200fc3391c8228344d88389039a28bc44a8a67131a24444a887490e96417c2188c3d003e216458185c51bd641743ae8d8715491d7633280fd149235b46b7401f9f620ce47208a0d0e961d244a88911131a225453389b1039a28bc82f8431187a08d45fd83890e8a263c0f98123027e29245c0801f0cc2287c5b08a3c88630e2417a885b128e32545454339839a28bc4d8889514ce1d243a589e3067218bc524813f024642dc2188a0d0f6a2cdc7ce4431860e03441bf8bdb132e0d6442c875c8673073451789b113c6034444a8a67131a24444a884310f6a1ddc4d889e3039a28bc7d887450bca28f47b98aa30db221c425e8338886338dc50641cd93622254533898d122225446c585f1141a1df41b381cd0862278c84588d30f9e10b471b8c931623046c7a144318be21df41cc89cb1b6217c43be8399139621d46d741cd8be21df41b38d8b141a165c4d8889514ce1d243a581cd0732417c4e582f5086221645818b111b022d3c6c3c3ef1cb536060b983f10f123e1c38f8d80969f26344888b4f0c712c4639186310f1229246c38cb0886307cc2278dd1192a2a946588631062e21a452441cd8c5a17c43be83671b1628344d8889514ce1d243a589e31b66234c3e78b11149218c40e68633154a10b40f941cd886207347a14b11a2ae369c8a8475d8eba1c8c3928b111ba207345524db3912a299c3ad8a909b631bf45294daf8e12287a44ac7af01de292444a8a0d1b3e323451e4d9f8bca1dda44ac0ef14921ec474a8ec5166e0e844f189b1232628bc74085730cc2305c90d862d11291efe3df88849b2303740a14bf182022212467c5f1119d2d3e1448aa49437282c4a68989121a418c50d403f8f5e00fa2c6c5e50b1a37c42ea867522992cae1f18992914f0fcc4538d9e92af1db42d849438726255a1a6c0d5044e2d3c2da834b095247fa06ac34d01aa0d423e8c0d7000a3ce219dcc290cc23fd48d5905c81e32c2450280f1140e198444e8c291a3e1d14211831720ba2cac6578b1304d20922078c0f11a36048c4a1813e81e32814507893511ea25c432f86670cd203c45098d8713d61f444688e7319160f9c50191510be216143be833b172202123e8c87f187a361c4f58d91140615c46d7877d0bfe268c5f88101097a1f4475f4daf86ce0e6c5d589a29b23361c4f585f10d1e2c244d187f91755361e18b886990d2)) (q (ReplayFast.packedGroup 6 0x1c6c3aa853100aa00444b686410ce216241dd8d0886571bf44c843098f5e378a17bc4a10b690b2e8ea918e858f1e943d181b304460a6c5458981113a25f214dc945113a2502111c6670cc628da0f6c2c305ed0616338862482f747fc01e41558ce210fc8f841418a360b2c7f08fd4823b0e4408e40d780d63b745b640c78d861b1425882190446256c035407f8432088c61140758bc6332a001c0030ace02b4534400396060f8c03a80ad06b20c1c191895500aa031c03f847700060cac801407f815a0c8c581897b07c61e2c29680750542009403f8359060e18e40c2900280070c1c03f8075004a2c0c1f1878b12f614b434a885105421f84416883106b20cbc2cc8639018e18240018de6818f01d4581897b05420f8c3c5852d004a01fc2bf8d1c815305040a285fd007101d61ac830707c60ccc01180ad00fe2c0c4bd878b0a5a061403a86b1120e2c0c1838831086637da03ac359060e0f8c1998b030f1606140118ab900ea166405480d716060f8c3c5897b0a5a01fc41883070fe61fdc40287c1053637dc1db84370c12055203ac359060e0f8c1998b030f1606144bd852d00462ae42b3807f10a201d41c380c712b2295c74790e280eb0c1c1ac83e306662ae42b3832300ea3f8c52b407596060f8c3c5818512f614b4011807f10620c1c6c283090f821f8440587f7105a1f446f3862f00e902b62b3807f10620d6458183e3060e25ec3c58e310a5a02b42cb817b0c0a18cc0f68ab90666008c06287db0f821f843fb882d0fa20e1c4ac87f514822d6c6fa8c2883db05ec4188b0307c6159c718878b12f614b403f8633004a1f8441682c70c1220641838323075e21441c182510e0e3ea20bdc0ad0b2e2c0c1f1878b12f614b4718807f06b207b4499802502f60e1467f863882f707b44998b0312f61c841f1878b1c6220c40bd41ed9606159c4bd871f0e420f8c3c580ad0b2e14b4718807f10620d64183891914ae1b141038ab9066606143e087e10fee20b430340ad960601fc2b381ed123228cc1f38825100a11dc40483e30f1625ec4188359060e01540568435066507b64048b0312f61c8471883e30f1620c4499805502f702b40bd8ff3058e07b41758828815b0094581897b0e420f8c3c5852d1c6201fc41883070f821f8434a880b103220b44288213058e02b40f6901880eb2c0c23b83e30f1625ec41883070b32032c4288155035601d2499cb0307c61e2c4bd852d1c6201fc4188359060e2ae41998387004606143e087e110161fdc41687d1086b1664065885100ea10d421b8c3f1f6901d685d8b9300ea30fa404cb0307c6159c3c5897b0a5a38c403f883106b20c1c3028af90c6646bc47e893d0f821f843ee87f7105a01542bf8ab906660e1c3e8457f96060f8c3c5863312f614b403f8831060e15fc40442c787c60c1c1d98ff3058e377a404c69510a11fd6316892b235d1ea63768a4a8d7b28ac3178a448d6f256448c8a8c8aff18242bf81ed1fe51a561508f3b0705159e2b38d8b0ace17c423d83591606283c4bd87210e3e28245aa86b680eb01d40aa460786da1f4206bc36d01ad159e3d48567001e0c8c3da86070d2a28ac73d8b3715f60ef234ac60716063fec51846078f52159c00783590d2a0f8c1838367073e0e8456f832f0c0e081c06889ad0d8e39ec35e47a988f62c0c3d48ffb141d1ea61ac8b0307c60ebc504897b0e3e283436186c5040e373455c8fad06ce45fa35ecadb003647e2303c3e3060e0cbc56f83231266362483d456788f60d642b38a29140e460459589aa8acf11ec19183af0ace280c2bec6dd1f95159e58183e315f113fe3be85b306ce335223dcb0317ba20c42138b9302f62a4429690bb060e37dc03f835907c611ec01180a50fc21f743ec8819105a1fd440284ff0c0e2a4c2be8ab906fe035c2b3859902aa01d461f88508afb07b42be82128c0f28c45ed8bd08afb2f740bd8323075e09448158ddf00ea1d2c0aa86070f5113fe5818a9117ba14b44188427172605ec1838df700fe0f8c1ac90bb08f6008c3ee87f50fc220643ec80a5018a18b42cb8ca101ae0dfc56f81ed00aa084c1c1872112aa15f451f447b865e0ccc1be837f004a07b45e887e1152613fa03fc99108f625e435e899506b22c0c4bd871f0e42261435b836706da01fc4b046bd80a201340378071009e01b4404908506b22c0c4bd836f0d7a2b7a404cb0312f61c7c1b783590d6f320456f447b960631841ac847b132a1adc06889610bfe248403b46b7812a2cac4b0918117d625c223dc35907c60c1c23d8599167111ee23d830707c618bc581897b0e3e0d6458588511012032c19982070d6e26146c986ca90130c1c4288b0312f601bc036804d1062253c404882902aa30fc7f9494f860e2144027835907c6205c1c1836f15710e0e35b838288f72c0c317897b00de01b4026883106b20f8c183838508660cbc85d8b93019616640aa885110162b8461f447988f211ea4a1c8e1002122867448f931a4218a2436c1671589214e3b68865211d1afe2fb89428d2f166c0cd46918d8635e439f465d80961b122c9c0eb16750c4e35483130fc513fe40c821286070c0c567441d8c7a059c3388bd88677006c5a740f1856a065c035400d813a08042c98ceb09fe00345078a6b02b23ba409f812314c612dc18690f9108100362c9820119d6) (q (ReplayFast.packedGroup 6 0x25620adc15b12921b944aa415b845e056c4a086cd0656409c496432b82b625043f3895d0d9a0a6c49e800f128a18bc1958afb12690cae3f3895d0066326214dc7e712ba00cc2ef8ae90b062dec1b38fd1126a0c1464c884107da18b41ac84fe845f24a4378895483f33f4449641a792b21bb44aa415b82b616ec14d874712a9056e4aa815b0dda25620adc6cd001e16142f8863d02b62552005c00f0be21ebc005415b8dca1bbc4a48dd71271051e07481a7087e01141cb81db23fe416c0a3415589a62d8436f84fb0d8e07e42aa908f0b9d002618780088243004c5b28da302062c7c3d38ef106ae2f0a04cca6d148628d403884f2812f1b0c5374095851e0a1c0b2815b0a2201aa049c42d216a3a9c50440879da624fa038d1a9148501be36c912909ba24fa036c46504ee09e4121822e80a30fa42eb8a930d79013e363848315b5013631a8d4a8043004c0108e4b0085004e027804d00a201b403780710026265404b8c5106562604007808712ea39841be4087865626040098995012e003c8ab849122a20314043815512fa01b4037804f00e201340288c510126025404c84c109d621ac3f8810102410cae4c8815512fa01b4037804f00e2013402880970d063142043c013132a021c4b2918312c10556036806f009e01c40268051002626540438965012a0cac4b8815507320e8c4b48961086a2664875897901a22fac4b6803f154910d60438965002626540aa839912d20c141d1896106ce0cac4b883ed086a216c42c883916060cbc5ed80c512f232843168bdc86fb421437289908657021c4b28013132a0e7c0aac99100262654036806f009e01c40268051012e314462186ef12e9025e0098995010e259404b896913222c24038806f00da0144026804f0bfe17ec9028154812f004c4ca832b12e2362c195897106fa25f404b8999002626544bc857f130204fc4b683e308662adc23d457f86fa25f41958971012e266400989950c5e305c23dd18112c10cae1be897d012e26640098995010e259404a842d06d23d0c1c18859020211ec4b0896d185225bc195437d812e26640438965002626542f28b0912d20c141be897912de362c2c1917912e210d455890c686fb004c4ca808712ca17945848969012e266404a859706fa18bc4c08b7f027e03dc57d8ff512e20e0e1b4861e86fb004c4ca808712ca17945848969012e266457d916d12e22c644b040978026265404b849482ab421437d8974812f021c4b28013132a025c049809506ce0e641d1839f12d225844b8842d060a115442d87ff187a24dc4be90eb23a625e2009c04f00a201b40378071009a05544c8857f010e25941c18b5112d2181c0498095170625e4009896118e203445bb4013810e25941c18b5112d20c1400982330c0e182445c8a9906c203dc1be43839322004c1198607010e259404b80990e3e16244b483050fa2262438289750ee6230445c88c311562a645ba876306c21d1407b8b6112fa0e0c4b0837da3660df44b847f3a11e195626986548b131fcc4b88991010e25942c489910c0e021c4b28093012a1dcc461870516ea25d409480c520f11fce00982330c0e025c04a87f312da10948d28caa8fe7021c4b282250c0e2634395872d009626647db87f31302031443989788fe7021c4b2822513221b1c257857e86fb004c119837d085a42a442d4731a3d2423a1bec60706f9004e00989750e0a26422f4c65b0b6e12c42548d4d0bd1055684286f91321004e038806f00da0144026804f154a264440487450df2261439887d113122b8c36f897d097a0554009889d1301055630381550fe625c20aac607010e25946da8b8316a226644bc89690ee613cc45d8661000626040aa896c8e6320243e88989131a1d5439848098fa21b6c4c447f3885a1fca402c22506922ea48ff47f780062c523fac045073a07948d988ad038a070c47882fd203d1fce6268f688fc3057c03547d18dda26421c1c607012602541c1467781ce39fa304c6070ee510fe22b843e8c0f181c1ba89708c0f181c4c8808712ca0dec2c4c58912c1181e1b789688b1304242bfc70512e9115e4c3821701c510fe074898704423c92043c06d00de013c038804d00a2021c62886f1132110d61f6918a810f01c4037806d00a20134027808715490eee25085b0876f13642c6432b827e2602043c0870656380472089948707040409340879c060cac12889910dfa1c244c28975010e17ec43a437d885a3da2195c07100de01b4028804d009e264419586fd21090cae4c8837d06561c1c4ca432b93220cac1c1899912d2025c04c83b70d8a1d1438f804b13021d8c4548b0315223b2c4b88d8b12f10ede19586c5009625cc38e437d84a209a41be8ff70db50df643d832b80e201bc0368051009a013c1be832b21090df61038383133225a404b8095076e25c41f6837d08ae2f8c42d43b7932225a412888d5076e0e0c4cc809701321c1c4ca8d7d0d8635ec0fe871f0db60f0c3a287550cee1d8c4548b030ace1e244b683d70b950ede36089910e0e265412883bb15421c6c1db858504023eb21dbc19b076d0eee38b871b0ea62fca1dbc07712d90e0e19589850e560e0c8fe8385177a2e3a1c2cdb9070a47f439586c31b9a36042988fad1936434a1c2d0a7153d0e0e128832b130a1cac3618db912d2369c46a8cc90e2e) (ReplayFast.packedGroup 6 0x56e0f280330bd604241c986e702b608ba14ac03303ca04241c9856b0dce12b4117c5eb0dce18ec27d84cb022d076637a8a5c828b0764086814482b718ec2518116827b06f42ea41219e3a01aa08bc0db0216051204cc10b0ba501ce0468fbd216501c645b8468806f219c2634033806604240f285fd022e04f409080690ad602643c0865f0cf60bfc0388073006d01c61c9877300e20fe46018468813304f4090856b0a46045c2fe81e5006604241c9832308921dc4316864f0a7a1dcc45d807116162c0c1d784fb097a02643c5878703f2056c14d41f993861c1c51f415b80262d5c0fc413d8f6604f2090c5fd1e36056c08b81e500660e4c3b988bb160601c48dd8121144e28dc51f8a4319f628e2090c773117222ec5858cd10fca1d040188b57197a2d943308885024203dc52c8bc1028901c645c88bb16062c2c776822f01ee05140628071229630a4514407195322d5c58f807113e6240c4ff40718062004c65e830d1a362dcc330807119160f9c525422f96ca2a646b6888513e5045e2fe81e505ee045c01981090ee622e454c822f052a32f477981b0845f079417b85fd045e042401990b9022e3c6c75682bd002215a434d862d0ee622ec5818b0b072646ec1ab80c50656290c6058a3486af0c5c1a8814510aa3d841e9432b9faa18b400887870e3e2f3428c883f0282436c0b4862a857b3c6c0cf8295062e21b214ac773117222ec169801300622a64418860507260c346b68b7308660a545f4422f85ee00cc0f285fd022e0424009803107263c6c11782bd0ee622e454c88bb10621814169830d1ada2fa421981b1052b03dc5b38917028a1f7c03d8c4101ca202c41687e300d607d414a827d03530ec41dc817903510bde3b8865f0cde19c400882f71b8e23bc68d89ff07f210f41468cde85ef0e4c33786710022079432f803302121dcc45d8b031a361e8c3a282f707ae3c6c1fc87891b7e344c80742f7845e0b4e4dd870713f50a6e70389c0845f10f466f82d308d107e675483f682b701cc7b7413d881e04241c981e5027900ce1bc8032822f15ac31f869a817b17f40f2839306920d2c113821f01b63d74847849f099615ac24785330d3500de0f2887701d23dbc35f840b038a416c7928117017900d68ff876d0bee00da019c109006a00ca09ec799013b11cc15988b480e747fc3b6803781d20bda01ac9cd0abe3872019c1090066042401a839306920d2c10f822701b63d744e686ed13922f5427e813d080100d601a8f1b021210346668d27139500d608480339a8a271a018c03112b200d449a809d006600dc1bc837b125204244924037806600c41958958806708bc45c8b65013a056c01980370bde01cc0fc8ed50ade170a117c0311bc107e6018895902b60bc47a5894080e708bc4a44035806225641ba803500e6056a01ac03112b20dd4593803112b20dd401a803319520d82039c03112b20bc42b780731cdd056e018895903f224d40ad8925071a1dcc45c8a99006a00cc14d41f9845e07e44a4422f92aa00c437c895883f308bc0fc88b8845f00c44ac815b184e24920adc22f0062256401a803311722a640ad8935053710b4261415b927a056c4a6829b125222e45b2835b03d624e41be894903f32a6401980351d7e24c414d892906ae2f5c0fc422f853624a449e803112b2056c4a689550e0a24e40f5835b0ee61be44418949109208bc49a8357853624a40188959006a00cc75f836f12622f5c496432b86de24b2117c031045d0b2e8f486de853700c44ac870712a9097e269859b151d07ae26985eb0d150276018895912721c144aa403180622a6412f8939006a00cc04e8b5f1b160d9c55e8934813b07ac0188b6506b624f2018c25f127200c401987fb053624d4193809d1b164604494892d127a24941b58b428537097c49c81eb0bf6321c4ae829b125a2c244aa8929001a21d4165429b802610b44a08857119600d401988d712ce2e045ee8a9106d20e0c4238661030239f429687ed06b618e212fc29b0be2255437d87091b16464c4a48929126a2574063871f04bd0a6e14d89250656460449a432b92aa0a6c492832b125a00d42ff816b12422574443892886570a6c58e89248537139408c804905360d9c19587790f6a24d41c4837f125236a4496432b86fa252214dc32b126a24f40f5894105363904496432b89ca046402481eb128224f4224837d12920a6c4968da906ad0a6e2b880310066034409287fb16ca39ba0f5c1eb12920a6c59e8939072a10d41d18925053600d40188033181a24b44109179065624f221ac29b166e24a40f5829b167a24e4381894887470a6c59e893903d625242f68e79072b1c0c494437d8df62552165c6fd12910a6e0f589490f5e1ed42f2895512ba24d4390825f0dfa24a212fc033161231b449641eb83d61f9c4ae41eb85362514901836704be24b47e8884116060d642f2877703d61ed449a41eb97ba07ac33e862d1bba24f212fd203073224a40ad894d12aa0e5449a82f507360d9c01a8031006610b41b188451046097c3d28709040e1d1449c8cf518a90a6e901815b129a0a6c1ca839906fa08c443490d08537056c4a687e712ba480c1b3892d1fa221042b3812310d204fc18f831d05360b2a1bec7450cae2c6a1abc9550e1224a2195c30523b1069e0228f9a82b7056c0d3422f86ea)))) (q (q (ReplayFast.packedGroup 6 0x1a1c2fa84308d0f39ec34346ff8e12274218cc31910c913e61128b091b521b1c27c84d68def0e8c40946398196034c31c464d876a3d34468860b0fd517b62898f18881f0dc412d42af81ce0aba031c40f00c61e722e3c0451d09164632c8c9b0c8e0a1419d42af873a424a13ac275055e09da03ec3ef00fa200226ac62d14fd12664778a4884b71c8417a825a88bf1d241ca430983ae03f476b8a4a81fb0c24503845f01fa28a40eb8a450f5e321c9038e770bca30344d58a19146e277424c8b4d060a1932184c45f061218b42e3445f8dba075c5228a4b08be277458485fb0dfd117e50391831496075c5228a4f01fa2a4c468883907da28a44c989aa81fb03f422f444b9a8e20a465040fd8232075c52285f115fa1ebc3da8a4b149e281c3908b0913ba44445648c6d01fa316c2bf4309861228a457e844b0f5e293a22fc96f1355112e52581d7089627741848a29148a2414390896f1356135446987cf1b16281c1bf911109f62c44636444b87320c2422f8a288613292c18489ab08961fbc50c4309861227742c8902914311646525844b83ae4162184c0d103ae29142258a19186621e459085ed140e0dfc2c88a4f149200fc184812307ae31ea2f6c1d7148a03442258a191866228c2c88a4e889717b452788a30bda293c50386f710e221e454c87f116421f9c51b837f01a2239c04d844b13251bde2f68a4f15461f9c51b45ed81a21644551859f146e1da46218367073e18541f68a068b232fec46884d48a7b0fb44c944d583ae29147858a4a86ab122426a41d783ae0d543da8a0689af36a458e804887430c7c61643559496135c22483550742293c48287450e8e291c58e86db13ba08cc888855689af11247c043a189ae292c2c884d7138a292c29e8201074114f626b84490be21df429e8cef074914f62f8877d09ae11241d28d0b0d8e12c45248c570e5e03ac4ad8fb722323c5226bc44909ae14f44ee85ed009236a22f6c53d13ba17fc584453da30614f41aa8a4f120a32e427d453d89ae25bc1aa8a4f0a7a1ef44ee453d93560dcc2249111120a0c8c18284dd146e09642ef85279c72149a26bc355149e112448287ef135640a44ee837f22220c1427d853d16e232e21d0c70914310d563d781d7874226ac0eb8a070ef21ddc6cf8a371cee17c450c8a291e66293c13f839906aa292a1d0c1d709ae0e8452344d79aa228646b086f687431ddc2f684d683af292c1d08a47166e075a37bc6f71389135626a905087432cdc3bc8b4106ce0e844ee83051356271473d8d8b15f6286465c91151965215665b831e908b0c5c75d483f954e483a416cc3d175520a66d28af6904b423412182451a6e00440878adc8fbb0164431434d8bf20e6c1a645078fba141a411c5831c8920661cb8f509013020c2d9434d81d20d3479180e28ff71d4c38e47b18f620e923c7c78f2046243a3f6c4a9063d1fa62dc85b51936450407144578eda115a3efce6b13991f7642f839481ab03a41cb822501a91f6e3e080e28533174c79482988fb3285c3848a3e8fa323644dc47c5856623723e0c2431ad510c676a8585149e10c43a2841f113a290a3dec22516120e6453c85ad01a9050e08581428f773bdc07147b9868e1b22271c1c509c51e062fb85b88ec7382452447038096299a374c16911411b9e00f8a64823b085c08e4187830e1002371d02d14c904d609a812f0b691b4e5e687868d7f16146a946bd86de2ca235bc81b07191a5669f9145139d1a2610f8d7489d72224468860f0c1a346c275467d864e0032260c369053e30f4260463987460caa13fc42d04fe30a44ee461f91fa269c26e89d8868710b490a8ab70685184e1c1832a857b0af452846099202290c27d89da8c0f38ec22245d78dd229822b1d0631852291a018d1010cc2158c525400980620022009c0130d6d16260098694803b00c4009801c80b700c4009805a8aff00c400989168aaf00c40098b868a7b004c01888c88a4f00c4009855689fb004c4a344fb8062004c71b44eb8026149a26ec013006241520bac031002605d21edc03107b508de0098031046d0f9e00983e6898f00c40098bfc8987004c0189174898300c400986d285df00c400982ee893f00c4009917c892700c40098492891f004c01888a4853f004c018829e88f700c4747423d8062004c11e4203802600c410143f780260fda239c0310026184a233c0311bb111960098d40886b00c43de4401802618e21d1c0310f750e56018801315150e3601880130fd10e0e009803119150df601880130f890dae01880130fbd01ee018801300f50d6e00987c080b3004c02c435780261f7219ec0130fb50cae00987d885ff00c43dc42f7802600c448089db138628146828a4284a7004c01889df0efe242450489c704a6296215ec9e11392286c530429587f2172a117c7a7085a26f20adce670a660cea090cedd1255045e5e889cd149602f62bc8661185501ce18689fc80e31c742ac90e880bf1cec19e4033806617ac08b84d318e6017c78d856b00e2119c29e84fa80e3134c5d2405f8066045c2698c73174a134c63985eb19960e4c0f2810919b217445b780bd211e0d2453d821b10ba215402f83d30dc601cc75c8f3d00e1045e0198295022e056a05ec5eb19b202f208bcf1b03ca17ac08483930dce18ec08b84a31af222d4090868919b1) (q (ReplayFast.packedGroup 6 0x5bc7488075009e1d1436b820704c6017c08790f684c718bc2cb908b11a220e48bc87a5085a142c182913e84a7009c10085e50992094c0db8c9684a7009c8ee420f81da066c1aa858c8403165c013804b061208041de91dc84031b748c180f48097009c2cb800f036e012c09f8123077a132403b8d5a836f2bec0db40758db61b64131804e8097165c09f86dd004e324c6c340278b2e17ec013877d040239ec1078309001e01d42ca8745003e1b6c02582630d89083e3c185fb004e39ec2cb800d04021fbc302862f01ea3294107903b0f0e1c7c84582d50335083e3c18597004e17ec1008e7b001a18bc3f780f5041e15cc5df877d06ce23445fd883904a60c1421689a3227e0344600425391a220e43d387a50cbe1d1c12f8a0b0a7a26ba107c50b0f4e1e9432f825f1b9503d630280f513aa276c13f899e81eb03d44d48c8d134503d631780d11122305c50240279cf6083c09180f500ee083c07a8597004e01d418487830bf6003481c8af911a220e416e825f03d6197c4c98d2281eb165c013807506121e0c2fd800d041e40e457c8b03024603d417989d522da134c21391791bde166c6dd40278f06165c2fd800d041e048c73d802705e6277c4f289d51a061df461788d106ce1d1461e86db04662fa2013c7830b2e17ec006820f1cf640e4091824d1242094c2b38859004e26b44d18721084e45e47398f4d16ce05d47a1402784a60c1c068802714121c848bc894a804f0c1c24f837f004e386c4804253922a041c4d9849f141d093603b8122841f39ec3c185970bf60934006813f061218bc107825307d2234441c887f23a2248418485970c020fb464689931351094e51f89e5020e26cc5078aa316fa2f72107c7830b2e09342fd800d027e0c243178253045e27941078a0e84a71e0c2cb824d0bf6003409f8309020e08be317878305ee094c33086fd045d083e5ee88d117f620e415e8aa3066a28e410789c2857b43145e8424d8f06165c1cf813f061218bc15e8327049a0bcc7bd8bdd07da234441c82dc85c70c1421687c285bb45b416e424d8bf6134c0b786968497092c126858f05c632ba15ec7830b2e0e7c09f83090c5e15cc15e8bcd08960bcc64e91a6889717ec2698e7b188605bc34983a5097204cc79042bd8f06165c1cf82bd09a639ec6218b610dbe0e943a98c7318f10af63c18597073e0bcc09f83090ae6112c4a886f114a20af427a820f0f6a23446a7883913160f7a225c30514ba041c4d98a55139a083c3528b4913150e7e2fd800d961200321a1d16f1d5d0b568f6908e84171f7424e417793ae03444d2416b8612324c00f84d0814b02940bb815281fb034402d40fb900a29e42568f1a813f14d48258edf211e3d52005c015013e03ec16a80fd089205ac3f39215024611243d78641001603bc60491e3196a243c0c6819304160d0c34f90150c4d0d0e744866f0ce218742e4420ba33233020b5c1230f5e482400f8a9481fb0b5407d8015013e03f409191931dc6007c61740fd81f60b5400a809f2326048c1ec8307064611240b580fd1456468c41a8a990fce09b207ec12301fa03bc184842718521f9c51e40fd82461f9c105812307b20c8c224816b107626a407e800b068503f603b87af1702323432f80fd0c822e8c660420b8fce0f641838427089205ac4d38a2706fe303c4208847187a04041ac883116ea216c6148bf5190a082a16ac0fb002a00fc116c01f172d03ee00a809f01f600fc48d89e30b9a464c01f82d5045a287c5da86fb092a0e7c507422d8f5e08b418485cd02d6112c3f38a3885ab0b54501444b941226b4602862d182d10c61af8bf902490c6e6f8865f0f5906de36e8d8b077903ee00a809f01f606dc463920b00290b564778a2e836f23bc50f87af166e23bc83e40fb8f5e03ec9048a0c81f705ac50689d513461ebc6f18cb52326466c501883b1411027e81b8015802a12cc04f80fb027e290c00a81b7001a3e920dbc09f027e3fac00a85fb024628d41938b0914261fbc4f483d908d503ee00a80fb064e06da0b2c165079d0ac61448ef10729005651280150916296204fc01505aa027c134c41f065104ae63582b1188d027e53580151e9217c452182d504d226dc00a8b091b1627a485a8a13060a026c420835918523bd40958585059a13fc04f868685ab29ac00a85d684d325bc0db41d595ae43a20dbca6b002a3d2204fd1570c7a161420e901b0336120c294401594d610c451286ff002a290c0db809f018e42d46148703149d06de0db8a6b0862289400a809f0eee1bfa0dbc1b7027e2c742ff875c836f06dc00a81d4836f42d404fc431144a1b7404f4015802a29ac2188a25099217943bc816f15f62b6c10386ff0efa0d9c2189191161242d4277908f0aa627a200ac431144a177c00a8b7b013f1bfc5354015813e10c42648ae90bbe09a456e8f170222022c0db877916961dd476e8d791c9a00542d78b0904623a0a134c82115d2012433f86730cea112c008826905aa091c10283a51e3e0c6a04fc8210bbe027c33f8ca118ea1ef605a8c2c813f3c5c56e85df216a1de40b7810f20263cdc49582690ca61e945338745013d1de65358431220501d603a800e886310c4259ce7b216a12cc3d28fff14c110c621882010fde39ec3bbc9b7146a290c50990b509f227a45d68ab7027e1a1e1ec81228863) (ReplayFast.packedGroup 6 0x1c1c11f4355887a111a19cca4b0612293419c8740834b06940e94339861229343838705138a286407dc39101f50c9e24c8a4e864b31ac57a8d5512550c76074843f0eda3c9420588188607038c5a382bc85ef1c1450c42eb9ce60b861c183e6857f0c2452682bf06f2271215fc2bf05c20b9e0eb8a1885c30c24526837506f6281c08489aa857f0c24526836f13b9095618486ed149905f621283d9061229341c08255118a1f3c228830711760d64197817d053a2f9c41883b1057e3e7a12ac309174e2932129ca4704530c243d48a4c842b0c243b98a4c83fb18d41c08a7f0ee614ac8d888ba832b097c50c413b86121be452641398ee622e45ae8c6f0c250496182877311722a645b988bb06b22c0c42888a708ee0d841af8125135231bc4798465041904963b988c316ea22ec1ac830501a2262c61c812504aa065209bc31d221103c690f84d3211e1762023c0471ead027e078855f013d03c625786c71afa07f404fc76f008f12bc6bc80470bde33e2023c5a7042a12bc36382e111aa1db41038b8301e2027c1298e130d2a011c1ea88c71bde35cc0628fa906622b446a140f185c208545c180f11cf62d7c09b83a5027604e40978a1d1a4d03c62578d79042a1b1c17082290db63ae40628cbf01c61db45c1871f0d2a011c09b872d1a4e0b9c07880e703222b2c1d58def1f4a11a480b8d72826f169c10a84af1af21b1c17082290db632fc2c1858501c62e0c3ab91c10d2219ec5598515026e339a023c5a70b5608542578d790d8e0b8411486db197e2e0c49182e505d6140c02380e71a4e1d5a175c1bf018a1a5446a871f17aa03c41e98def08823a7c7d28fa91f321c1c16d89ba85c312bc071821f0d8d018e1c8806285bb086472142db80ee26e216ac0e30b6216cc2558c4b00d50af6071880884ff08e406a8f1284c731fc2f485ad0d91095e3f6830284a72d7c3d88aec849316cc2d880e70962320a052c807014908be1c5838e8003001c000820a841f083c318862f11fa0cf2107c905145218d419e4201918a1f3c45c8a990856069422841ef945218dc31a8b03120a21442c48788832b18dc31a835916161684198832f032a07c41f982eb06ad02c6514835913160c245268a2901a22c2c48285a101620344585859f0c6e18d4581838706b238c41ab8861102e0cac100832f190a07bc1d1420181a20e1c1ac8b0b0b3e18d42d0832510a206540f8849d0e16084a0ebca4b06121c14526417586420e0a0b5c3f1206502b645d80ad04062772031cbd7044a2d4477586c70e3e14fc3b691ff1f9a128c2548485090603148b78049178e400431480630db21d148f391670ffa056654a89f281630c1423c409f9676039c3f440619dfe38246488db880970e7466e40318bba3652014c0290062012c2f883230f063dec6d680770f4a048c21180f3141a02c402f80e3185a066c82b84a90ca63b743648287212a1c5c7fe816c80bf0a3c6718bb3067500c6014804b1ef603d45064029809617c404f802914a2243427d8a5d018a1c844c18c6d049e03dc32f8add242d00a602f809f009617c4014836900c218f401840298be2160c1b48305085a01846dd862d0051017e04f804b0be20c8c02f87ef07be45e4182842d0f4a45743a386a5122a130c26e856f0a4e440202fc04b1576027c19485f1064600c431e892f00be041c3728908806300c45c0409f8096027c83680f58162031a051c5672091027e0258077024603cc04f8a5d121a272483184fb0146158c062862d125628ea079c6bf22ad027e02585f106461e0c0eb809f0c5a2f748588b030cc20bdc2c182e2813f0da4030c3ed060a10b402f8025122a458c474405f885a13ec26080c50ade16ca025c0271406009c8e48a2c804f012c720804b004e01842f2805f0ab9024e5028a3913860f74207406180c2017c01387830b2e027c1848cd10c5e0ce433080930f4d027e2cb813f0246027c00f8c2f1419027e2cb813f001e017c0138783013e1d14037c6db0bda01ba04fc5970b2901862cb81071366283c7748159147e0dcc09f8101024635b4186884114c637ec3a2859480bf012c013859709ae018402f809f02b2324c531409f8096009c2cb809e80bf012c01380610b2e135c825805f0462433a02fc0270096135c02f8c8f142d017e013859702d6009c0258061163a165c26b904b1dbe1fe402f86611d150186025802709ae477202fc5970096009c82584d70b2a1d1400f86db04920b8416d808d16263e5c0918ff50d8630a438f806114090146079810a809701443da8b370096009c5da405180be012c01387830b2e2efc02885ff099203d409f8309124208ba07ac04b00be01442ff8921049901463c18597177e45e4028800f027e048c6f78ff50ace21041ae807592a62a52028c0270f06165c18480510c5e03d44688b030bca095c5fd82e31b55017e02580270f06165c4ef89d713aa2efc179872100be45e403a8123027e0c2490e8d6480eb30bc4a991c280bf012c4ef87830b2e2efc390850b13aa009c4eb88ed023213244ed91d11d662d6c09f86370c6a048c81c9113185e35247a688d30e9619a40ba87cf05de114a025c2530dba017c836805f004e08042f284c904a61b748bc825700960c24317820f207637bc7fa8e3880bf08042f2859704a61b743be80272322132412b804b0612))) (q (ReplayFast.packedGroup 6 0x34aa09dc059140e0c24526838103ae07bc5258a370ee622ec58588c50f9e3aac45c8a9902ea293c0be89f311d6026c6ce81f30a4604ec7588237149201844e241f383ae0c245268059140e292c51b83810ee622ec1ac88c50f9e07bc182829d11722a6404d88eb16163aac482833d101e074422a8eb105dd05d652581ef057e01645038309149a075c51b8773118a1f3c0f988bb1606319c62d817483df016488841ed80ce17cc07385b9192a12d20ebc2e703ae094a0eec0e307760b520ebc309149a28a40238740827704ec52241b38276292a0bac2bf0612293451b890520ce171409c415981c60eec15e40b186fa1d42054c28d162501e602c865f2019016603c8421149601e43a2833913ba241412a8257149e0afc10787210e4a1c8c5228a4902b202a40588229148e1d4c1828175067a01643d2417582e60fd403586191fc2081c5f986ca80b301e43a28257149e292c1078721148a29240ac8309149a0afc161825502ea01640588f030452291c3a984390eaa00440cf8ce3072a1c1c38289c5143246cc5c187f301ee28a451b8223041902c6054825504ae293c107817500b2079419c89dd00f2292c52487450e4229140ac82c30e461c9448280b11452085445d8b0308ee1e2c3d2833d07ae338c0eb81dd0a66402c12987450ea6004421c81b283af292c03c87450bce075a0eec309149a292c12b8a4f041e09540ba805903ca0d7434d41b3858e423c6b140b180d2019c2f98edd03661a6a054c25504ae293c107817500b2079403c874514961c845228a4902b21c8c39289050c5a02a42cb85f308021a6c63a8173016201a40d9c52f1cfe399c07140b1a19a2d3a054c25504ae293c107817500b2079403c8a4b14921d140ac82c30e461c944828a290c6e0cf410a88bb0f4a1e8c0d980b101523c0c671846905b207b42aa856d0eb21fcc0ebc2d1058d02a603380a881630c245268a4b04ae293c107825502ea01641ce8707138902a652587230e4a2414514863706561e1419c89dd00f20afc524874502b20b0c45d835901620cbc2cc8a290672277415f8359065e032c062832d03ca01e4482885103de08241d1825108ea1aac0548a47037a3cf48308e9681630ce418289dc80b30c24526833913ba01e45258a490e8a1c84522815905861c8c39289ab03ae01641eb8f0315d628a46388eb511761da405841d7935601e419c89dd0c5a1a3417b81d719c63b7407182871fc20f442ad8bf3180d05d619c89dd00f2292c12b8a4f041e29243a28721148a056416187230e4a09540ba862d05ca26ac17b81d71dba194c32782871fc20f445a7855b17e605b48968cc30112077479391b483af26ac15f8309149a24145148cb918e230e445d857503ae2c2c58185a508ee082a17bc62d0612293419c89dd07ae25fc3c542e582ea0c2452680791496095c527820f14921d143908a4502b20b0c12a81e505ca3c0c29c87050d4217f450c42e588de11b416c839d1d723c9c7f0855b17e6330a0bac0791496095c527820f14921d140ac82c302ea01640f2869d0d3e11bc23685fd0aaa0e742b680691d7101661848a4d0672277403c8a4b14921d143908a4502b20b0c3918725120a26ac1728a29197231c445d8b0b16060d6405881d708ee15d439480590f0a218c24e85a485cb338c5258309149a038c63182f685870c2452683550dda1d4c523417580f21d140ac8f0304ae293c525820f0e42291412a833913ba0c2452687070e0a1bb44e28a19148e2e0c12f856b242605d212bc2550612293419c89dd0f66095c0f289ab05861e7c1eb83ff13e60c1c75a8d5f14510b0e3d98255177a10443cc42578f66095419c82572186306212bc7b300f21d1412b8bbd08220bf48f7846e84af1ecc12a8a4b0612293441f835d0d3d095638f8327041f292c1848a4d0672277448282bf0e0e1c143768741138a2864523825f008e28dc6688a29060a05d43b981e50bfa01148d9839d115a22e440080f7033e2a641fa83f30af604e20baca2919a20afc1848a4d120a445409240ad85ca071c2b08010812b0c145b940799496292403c88ef149d01e61ab833913ba24145248215117602b4581835913e632bc04a8e3100f1025615f83f50f1211dc38f87211452291407182570edd01e6524820f06ae0ce44ee8905042a22ec46088b9015a2c0c4558a9913e632bc03c871f0e42291438a8717051a05d40f6878b07ae02541e78c89063d02561468287012a00442868ed10fc107b64828723067a0d64316878508020b4419c89dd072a15143a48011058e00bc4c985e7135505d61848321149901e65818309149a11243c380790e8e1d243a58a4702ea18d41af8a2882eb0c24526833913ba24140ba832a80f30c2452689050f461e9412a833d03da21bc03c82c30ac909561848a4d0c6a28a412a8a4706bf1c141af874083db06cc195833d070620cc2a3870703d90d7e0238a18841f292419c89dd0932293c1848a4d042a0da445d8b031c6222e45b2835f0f121e1c1fa87050e8228645b08047146e083c6688b5b09760dce168839486d30c2476d8a4c842b0afc10a435f8e3e1c8438a8a450a9e2fcc361435d8ad60bda1abc309149a0ce44ee836f06122934211833913ba292c3768215117622e454c87a50f4e2d9c3a58305036244341ae838d0afe206c2de885103ea) (q (ReplayFast.packedGroup 6 0x541348071010f005400685850c7a455c5ca8f930dd219bc2418692810b0c5c0428015119e003482e80150d1e003432f8661010e33d451e408780be021c3ec89c2810f00543478583076e3d5478b408590d20162038c00d09c1017e00a8d8b002a017c038841f002a177c2c1896f001a012419483b7104a031c05687c50e7d01c6006801f0a12005400680f30599017e00a90eb001a007c0778508802b0054013800a807f0034506800d04590056517800d802a04fc005802700e2021c02f800d04ca1ed473d8b4115f632ea006c01500e2021c0058027027e00fc02c8a03085a04bc04280c1001a1fbc30f8e59144d021600a813f00b204bc0388087010a13240b78ab115b60b5c12c4085802a04fc02c842d0016009c042412f885a002c01380ed8bca0212043c00b004e005451683e100e203b40058027002a09945a8820a80e3002c01380151ce2002c013801500e20994501842d11fa021c4ec81138d6a155a043c00b004e00541328a03085a04fc02c883707320c04042cc29144d01c60058027002a28ac4e086fd1461017e14688e112e60c4200ac071002a038c830858519c6063442e81b5025e04ec2f891930d361a743da805f1caa14ec2978e6680bf4184671818d00bd00560cd808500e231741e580150e36121404387cd1c21021e0428c5d0796005438d8485062e17c40a085b4802b021462e83c10796021c00a874500e2044c3e6854100d60acc09a813d22a21ed40be816c827b4544284413580e2021462e83cb02261f3418b890f010e00543a280c5010216bc71491570311044e62e8317010a044c2db85b10316336a089cc5d062e12a4089890f0be216cc06280811c520c5c5ca8087002a1d140598135083a2b1c80d80110cbe1d541274113810a0f2c03885f102b5021600a80710336317418b80850e1e0f4415c858111f6044c25284a90e85044e2db85b1032e336a042c19b18ba044c0c88085094a04f403541918336044c62e8317028303140408c5d062e021c00a8745232605047148189816604d644e8058822701c400a80870e8a04d40cb819901ce06441e88113051a06242d6818f00222cb40e4418f8ac2155434d41358be234a2043c583010e066c2c185df12be019403384a10952120c63b80e71e49021e2c1819b0b06063c043806b045231742528511062e21543618081099613648b688b2810f063c2c18b950bbe01c414381350b623284043813d863e12147f0413580e2160c2ef818f027a06e46ea831f1fc20a8c24485d50ba2163409a867f0ef506e603885830bbe063c09e83c118ba3f7a09ec287079a0f4418f8fe11542122409e418f8b062e542ef801500e21c3c3868bcf185a066c1e8815b1a4e063c42a84cb0651063e250832882b701943e68a9c815b15046ac4015802a02b418f8071195e0a1c071815b0e2a2a1c288806b031317c44af415b815a0c7c0ad848300e232bc0719155002a0a1c76e415b802a1c44056831f1ace32dc250800b0f062bba059c609140902b60388caf1859027e2bc876b0b8100560388caf002a027c8d6831e813f31740b483d4802b01c4657809f002a021e62e80b307a9005600a809f00e232bc0718317063e1c7424285b10bf202047098d2e802b027c062805900e218b43e685af015a01ac38b82b9121e349c1e683d1002a0c5c0de8e130e3a021c7148b3f04a6142c12a40ad8a8214cc38c409f80e202b43e6809e815b01c465780e30b6616dc2fa8d530d01027e0388caf01c6066c7738429010b17c42da4071810a0f1c6168085078e31741e48b950b0a31240338b4f013e34641aa80710ea603b48f24071972a027c2c2808518920f1c1aa818f031231741e48ad900e2153c111409f810a0f245ca8585078e31740df83a703a9021610a80ad051e3abc09780850676399c4218f7d224614bc79f80110372088a042c215015a3abc097828f010a0ff422e8f0308b62a5c29d8f3f0d3d02160568eaf11f602148e6819703122ecc10a812f051e006c2f88ad70b72147487484f7074e088c7fe91e50ada13b4540809e825f0a3c2c0815a815b021407180ad074231741e282570bbe110c1d3871d090a12246a3895f0b6a3c5c2ea864b0cfe04bc3bd4257a3260e8462e83c5015a085412b871d0e8a142212bc0150742317405680e3010a085421184850be2255c4af85b50c5a031412ac0592432094e282889108c228245078a050e4215e4330825c815b038c0cd835518ba145c1e2871d015a15542f887b51f7108a62ef9176810b108c41b80e31d5e100c5828084844717c434d42158b0a18f4253420f80520bca02fd1cd00bd082e01489d88413048c4fe41dd99360772103c5b70bd212c436090d283e7109c233844d100e0cf414b831483df03a47ca41d791fe06a20d9c4390a4906561fc8317069e0d2c1c8822a82fb06d423741758e56164410f90d3096237fa09dcce320c207040c6885c80f30a1c5de405980b2292c03c8309149a1c1c3768705138a0654523405994960c245268175149e04ec4ee81b3148a1c1c4e280590e6e2d4202cc13b13ba05d452780590a4635340d98a45177a1d8a02cc309149a1d041848a4d00b2281c1ba813b13ba05d452781ef061229340eb8a3700b2281c52589050ee622ec4628b0b0f9e3ac47558a4918ce0bbc22783d71c1218b45de8a7f0922) (ReplayFast.packedGroup 6 0x17dc5b6435f937e382c4e6435d8e0e26e21abc4d315e6433a1a6c70513ad0cee2ed85d1033631d424483291db90cde31785731606213419b433986ea0dc4077432d8b0640c201fc5dd007d081e63f8206849f19cc127432980ca436200bc605002d0c9e302885c82db18140b6431b8c0a147218ac6050a41016631480588613189402c416982d201620b0c16100b10c06322805885ef192402c42f38c3601620aec15d00b1058e0b1805882cf059c02c42e98c420162173c64700b10b96287805885c719e402c42db8ce2016216cc66f00b10b5e336805885ab190c02c42cd8c820162163c63f00b10b0e31e8058857f146402c42bd8a360162159c51300b10abe74480588553162c02c429d8b0a016204ac36f01290a5e2fb87f480db118c0364165a3fe059201fc035007d03262bb80c8852b3944059402d805a01da06bc5ef01ad081e32d82068047008c31c41478bfa051a139c5cb16f109a61c8909084b701a415440318b7600c212cc5f7055d095e2c187da804b00942c44255862e0a52129c5831e95093e2c1847083d317dc0f4424d8bde339a116c5f3233d08ae2c3916a845310f44b54223950a02f210ec659166907e60fc80a2842b1cbc5dd420f8fca021a105cd77010907ce89c800e83ab42f405641bf9fc601d20deccd7010d06e63e580ec836f29d404341b594ee02120ccc4a3176d064631180588313189c02c41858c5601620c0c07702fb1bbc056416580d6037c7d38fbf0455002e00586e282b7002c539414180161a5209fc00b0e0101ce00580728027002c00940978016025a09ec00b174104ee0058b8c826b002c4474131801622c2097c00b1b4104ae00590748247002c7c8411b801629c208bc00b1f51041e0058d1081eb002c1d640f380161eda077c00b139d03b60058918818f002c50840c180160ea205ec00b14d102ce0058a6c815b002c51140a380162902049c00b0c05021e0058a32810b002c4f3407f801626d203bc00b14bd01d60058a5680e3002c537406f80163c4c8278a1080bf0c7c0b24027801641da007c00b14c900360058c1d1481002e0078e41001a002c02f80270afa003a02fcd8b001d00fe8ff8cd90996138c573402997220c0a00fd0110ba1005603a8be8801f002c0138783001a048c3b880151406109c00f802913b2003c27c8b090bca17ec61787a70e8a1b9c03783ea801f002c013800f00b203b45844029803e002c013801511fa280c0149183134d00a6005800d0246159c42c884107ba109c1bf845106fe35b408d84fa803f0034091800b004e005450189c1003e27642b388591c5a28c200fc0150016009c4e08783073e28543848a30802b17c400681230016005400f8029007e25bc7fa8def22f2017c40190c71b76159c4ea8d3905d2207c0248071076e031c41287c504e63b7403f4071802a007c014800b001a048c2f8803f1bde3fd4401896f22f2017c6dd856701ea278a01fc015003e00a42f8800d024600fc3be896f1fea0d9c401805f0652134c5b087450635017e005800d20721e0c0918a051202276c4d480b30ace131c08d8c68805317c4584401f8be200545848015001a007c01f8ff5005225bc2f88585130618f41668e13125e0614070401f802a00347fa801f005330a402c401f8be200344c1863d22ae01fc32e9046802b0034091802900ee1f4400a800d0246021c21380850052007c02f8bd1144201c40208bd10be20034091830d022e04044c180c50861007e0068123084e17c461480591396161400f405f801a048c00583dd084e1ac4750885b187a2ffc614805f00b2106c67740158126021c2f8800d0246002c8158015138626e42c1856705c5005600681230016021c01480a313b600544f140938be2003409188031aae02140438771185e315c37340878126021c02c4093810a17c400681230b0a01dc4ea8d5718ae2832043c029010a17c40068123010e28142c184c91fea1b8403b83b71d223d546b94087937a003409186610af2304c1a68c2b13450216014800d02460ca40428a05137a304c34789a3017a17c40068cc500b10216043808500520ca400681230016109c1ee809300b248444e1825b1471024e00680290be23312043c08500520ca44e68107015902160068123010e02146094087801a048c1b882db010b1a3c3fc402980520d9c5af407197a20e244e640298be21df403880290be20034091800b07363fd40608087010a024c1ee89a30dc22eac506884116063f045e28d1b0c5a016432f866a818301c471a839b0052273452a80ad02561f7a056c00d0246002c50783dd122a3fd451f84b7108230f4581883110b60ed47e0892708a2319c614852d030207ca042c00d00e23fd41cd80290246002c04380850125021e006812300e20c3471a8029001604ac8638f7b131e2542042c087010a26744e38bab1b86340a043c9a314122eac39088cd1081021612d898f135a20b442d40718052002c0068123207240ac5af8367049a26e44ea89df084e096a01fc20f001500a62f8800b10ea011c014821c802b160c2f28329002a007e6ab8c56802b003409180770fa1003600f800b001a00a46c58014801b003401f89e30016009c3c1801f119e0994516867d228d017e529834d1361007e043800d002a007c2f8808500be01c402381b70efa0e94098850880e3))))) (q (q (q (ReplayFast.packedGroup 6 0x30f441c8bfb11960c142b88dcf0b4610d48ed86b9015e3afc199817902ad04361dd815d00960e8c0a0815b06ce066405e836700ee1d1c54a8209170645cc02281e50bfa14541d5806b0d060d4c08680a2837b057405e83bb074605040de81eb07b106f60ae83c101660e8c0a083bb008a056c1b381e50bfa46cc45681c3038a0f7c316854d0d3615ac1f3811b00da447c0358259037a18bc68d80d904110f9e1dd83a30bfa05741e080b3017a012c0a0815b06ce066440f8077037a18bc6c783ab04110f7e1dd83a302820d9c0ad815d078202cc05e83df0e4201d40cc83d887bf057405183c1017a0eec042830500960e8c0a0815b06ce1e8c3a2874700ee346c0cc8209037e04b41b243d9988a01da1e7c29705660a4402c819103821722179c2871fc20d541799086878702b437780bc8777057405e804b074605041dd87450dce1d1c1e1807683ef10cc0fb43c3827a0ef638a86c31f5a0ef468a8edc877b17cc12b85b31a2a19da1ddc15d0746056c05680bd009605041b386ef027a0eec00542718432090c13843bb80ee2a5410483ab026e0eec3d141378432090c09b40998bce220404c43bb8cbe198405185e70133423c1e38098876f0bf41fd828722850eae0f2836d06aa0eac1fd911e875707941cd836f05663c0c06c806a86df402c7338011055e0b6c0c8436d857e0ca473383ce86cb23844218715057e0af4159835500223c0c02f42618e96117a0aec26102b90a5e3a983bc84cf197c0c841d583aa1c52130c36f02823cbc1d1815b06ce0664105425d808a07ac2fe9126833307942fe819883ab0acc03541c9915a07140e1824d00d60a5c036911e838f06b41ca857f02a2182c21a87ea8077220401d419f963e32f41ca405183ca17f467991b300a20d4c086404b80960e8a0a2c67309b61cec2e88243211d040e0828103002504b63308579016602f43d18dcf04ba1d143a587490d4e141449f8cbd0a46141a025c04b027a05040cf804b02b60d9c2fe812d11de051408d412d83ca04b439c419f8096374a0a2c1eb008a07942fe91b3115a44940e281450b02447c8ac41458d3a1a6c036856b223e1d0a096c7b307861cf429d83b681b3058c757819d055e036415e8058809704b41b7804b028a372c7ec8df91a4e067c2fe83aa833f05040ad8df903be0d9c0ae8199808a33cc66982dd202613340cc415d87563f620a2d02d0259012e005804b037a04b46fc814102b6349c7ec82590755012e096836f028237e4025815b06ce165c005872d1a4e3f640ef870503aa011408689db0f4a108c219889d13a63c0c578815d002104362f5804507be04340a5801100a2065c578412d817a02141b6807f009605040ad836703ca04b400882fb033e11a42118144833f012c0968011028202f40cf8209086605120cfc15b07fa099a0a2c7a50e8a1d1c6f48076825b02141b6807f02b607941dd80b3017a0c14025871f028209440cf81c7025a0f5c3c488d1187a002c3968d271e060634104843303ee1e9c7398d8f16ce197c1c681c9103603dc47f8364825b099c0ad8367010a0db403f81e50282012c05e83bb0166071c2348089238204b42f38881021a3ca40a2412d814604b454a889d0412057616a8398825b1d1c03b8745014604b421987a1041246ac02f86d90db613347cb82610d8d04b63d38c290cbe0b540ae8309033a0724157812d05b9071e0cf83050e3e108c1aa81c704120f8c4bd8f4f03ee1e9c46887a516ce39cc6c78839001e1d141b5839500ee349c405882707b205cc6ef80a3066619846cb410d821a0f7e2f58cd287870bf415c90e080970d9c0ad8141009637e40f28fd90016349c1d58353808a15a42fe8cf31a762f7a025c04b04cf349c00540bba3220aba025c15b010a0db403f81e5017a022c38f814106ce019c032804b118e1cfc05983df0146099c45685f3037a0f0c03b875301760b741a983cf0cc2221419b887c87871a0c6c782d505b20afc1f44267808a099c05683c30dde01da1efc15b0282231c059808506da01fc18285450bce060403b87470f4a108c2198439087608247818ce3079e423c09081bd0ae63b2c31788d11b9e2fec35686ab156a004a0c0c4db0d15012e042836d00fe05040ad81810f66104c025418180ce019405e873f06ce056c033808506da01fc0f283e7011a05041f58181017702ec3a980a3010a0db403f814107e217f41ef43f18ea6028c0ad808506da01fc0f2808b02820d9c456804507bf30a41ef43eb811a19cc0c0875307b106065d8818087d306240b1820887cf108c21984691e0608221f0c06b02c60c221efc8970f82247c157839b03210f662f386570db6090c847809887a71c8c19e43cf87360abc1e5c2bf05b20642090ce7f01ce04821e4c3fb07fa39fa1e3c5e702dd0f1615981908783056c477800a829305245d7869c80a320f402843bd857e1c521ddc72b00150ede3d98bbd0d450eb60b1805887571c140ea43a98de21bb407743a585860a7463143a39bf202141b6807e87430e840238a5a87433bbc0074387859a0e1a1cfc16906110e6e16382d500d50e660b382db079e1db4184438f859a2e3a1c5c3d904110e261a5834f044a03d21c3c2af03210b2e3f984d305950e06154876e86ff43d418c437b83223fb402c43799a42317c822830886e302140ad8c1a86d3) (ReplayFast.packedGroup 6 0xadc156831f01ba09cc22283e9011a41a462f82670f55016601880290ca20164063812b001e0304104815d0146208c0738f59121e106415584f082bb0164018812b001e030409e83a3032d03062f98651192a0304051858310462e5406e40c18be6194406083a30491030655585f30ca232540f68f59121e3bfc61480c080b3194401880590b0617cc124813c80b3194401885f300b204f40ae8ff5032e06ee10d829c832f00a43288e09196a1cac11585f31512071406e828522321c5a0aec72b0492038c2d4821906bd030615982591cce037202cc0310be6194409e8249006b0f0414e4031806a17bc014800b0ca200c4063812b017a01640518bcb032e03041048d1f1b1e197c635807680b30214182807f0bde194449b884106b230a4007829d233a0314060838b065d00c601a85ef0052194402c8bcb0062384c04080c11a3e197c0ae40818062391c250821d0b0602047fa8197a0ba226485740819dfe0c7c0e48de50f39016601a80811ad200a45e488b900b22a6404080350bde19440cb83b30df209b20cbc0c10b663cc407181798cc246aa060ce130182065c2038ab303b903067ac8eaf00ca077202cc081006a17bc3288029053a16c48ce84a11c26016418482bf0cbe0b6c0088d1f03de0c7c6704081806a17bc01483c10ca20a742d8919d1c260de201ac651005200d409580c10b062f2c2ed81bb0b62020463a84b1001e382439581bd038902062c185b1018a00a405e807f018e03b4005832d0f3a0f5c0cb837101020a245b38359096a21640e78cb4818300a4042830500fe031c32880a3013621046148831001e04f4704872b07ae07bc10483b118a630ba01ac651006a03040bc85831796176c2d8813d1c121cac63a84b1032e01ac0dec2ab0e36448c18d4179818200d4328813d1c120f5c395802900161dcc45d883102f22bac77f41799bde3fd48688c290e8a37f44f840c1806a194409e83c10b062f2c2ed85b1096203040cb8c82818319443ce80290ca204f401a83c10bb631d45e5804901822cec6258bef06be0b7464f40358052194414e803502f2382439581ef1a3e434432f874506121c5c0c682ab083105e6014829d0ca206f40f78d1f0cbe0c240c88e1302f106f601a829d0ca21e6c7ac81c31a3e197c18481bd0321070e14e83ad02c6394c7a38308806b00a400581bb0ee622ec41888b90ca204f412683d703de3fd412e8b3b0f2e081c0a680350385097614e8197031a0de42db424d827a00a414e8049018219443cd879d04ba1cdc1038e13153a16dc34284a90d82064428f808d054e09e41af4207853a0c241bc8f4683df0a743288eff04ba2b546ae8e4f00b106ee14e865117960b5c7098308806b2a644f189b10202417c8864029806a353432c802905de07ba0acc42713f500a60dd8035080a3fd420b84150052056410380d7043730a417841599a9a1964202829d05660dec0ac41e7853a0d4c2d941bb806a081c6a68659082e105425585ef01ae15ac181829d0376006c3c88543062a156404581e70499081e01a8d4d0cb207be199813c82b30a7432c85b704b214fc78740358776056401a80e903de081c09f41598ca205647ac80eb0776086c2db84a109cd086e3b6834f01c505661dd821b01d2056210dc3bb043605621bcc0591a420c220acc6510bde0de40ac85b30b723c14255873d0f390fae2ee83258b06134c748421b84360eec1bc8651064a01c21f4c28315a609cc193437998fe465a10dc3bb0ca217bc10d83d906a70a741bd83790b61086e0148651171e0d4c1dd85ef02b203ac10d80d7053a244c178421b803647fc10d828304e61114046906900e10eee1dd865b02790f9e6a48a0c87bf14dc2a843d9947a3fa461443c1922628f21ddc79d06a604f21d9c4b713f50d4e2c98206865b1e54241832c85df03a417743339a9a101463f873509621ee42db4175860601aa014c17500520ccc09f4029801e04ac32880290bde05641a98405082a105c10480d710060e8e614829c86a7006c8ff8f5901d60d3e1a7834b042e03d2014c00f155204ac328817506a603ac7ac84051a9a00a40518c29053a0acc1bd40298b06176c01443538ca22f2c0518c29053a46742db86851ca606421a8c03f16890cce22b8c1484c7160c2f041758cb6003c704872b040e05d42028d4d068e098c18142ef89561e02173c33920de031a0e7c3d71dfe113c2288523039e0bba12ec29d04b2384c02c83090a623d1a12cc29d0b6616dc34285310321072639e81c580d6326c2d981970f39070e87883b313e107062508d82837f287c3828a62837b0b9c14e8f591c12062c0bcce530b6d0576635807082af0afc0c8408381d62d4453c84b1095201ac04182430f8905062698ede821b37341bd8350817f0acc38d40b780b206440e080be815f0fe414b88e106aa00440b38b6280db0af438a404b8bee09640f5804503ca07248d9400b801602bc1f380af0c5a06f432f815d074605041dd80450096056c1b3811b03d6028c33081e50bfa46cc12e869d19e622b47b0806d0612447c1cc848d016e08241218433160d02be0de865f02ba0f0405980bd0776021407683a3028209440ad8367021a06fc08d872103d6028c33086670cd207942fe91b319e603dc7b082d1018a0e541c6881b015e021c161829d061102be403878711a2)) (q (ReplayFast.packedGroup 6 0x1761548191061201747ee41a39fbe1dbc00fc4d9003d020614e8080833333b418f4197873a06620a1c007118e050a02ac055038a2fa20c9c0c90279015e51f86611462015c61484f3041a0b3c2a581af016105764ec857113b5050e00388ef028505162b98d0c828736342df8006822307348074097849e176c2c18c6b0531008e01186b3066102365c080c680f306e4476406196ae2402018c2c521e5006e1b3800b1dd60b9a00bc16705b60c22003c017017a04ac0038b0100ed001e00d8007012e01840a2808c802f00c400d8007012e04440a2815d051605740188def012e001c00d8111028a1cac2f18017194e01e46dc8b990d860f5c65a8793068e128c6418193028605fc376818d945a278475a89ae82ff28c44f28eb51365050e022814282bb001c01883850221051639585e316c2134c0aa87531b7205bc07f84ad06363732091cd7f1e69044604b80070036023401890d6811b178c5b084d30dbe3a44349908f0e62022c37581110e6e2cec5de81e1031d00c6018808c820f07644e6408d94c6018460840798f3a32443624061812e006c2f1800702aa05bc256831f1dfe134c0bc81ff1129015e44e8a3e8037001c04b801b001601bc47182e68037006c051812b00ae003c61480070e56031c04b82cd02ba00dc6a68117194e320c157818d170a0c2201bc56b095a00da02bc031001d006e02b800700361cac8688d1f0e8a197c38a871700c236e46898c8917ca023418d40618e561c5c166815d055607240fd8db880af006c018c0070e5601e404b86c31b7212b42518eff00c20c7c46a860680372834003809700360f6486880171fea28bc53186ed0e921d2c0188911147a27e48fe85710ee604141869097117622e446282610fc605cc4188a990f9e201c41383db105632ac0d4805703ea09f200dcc7d0782001c00d8a630d9a005c5cb8031945e1d243a589e3147a417c7c683050ee6041445d88b9118a0e341ac8a990f9e206c262809b12ce08dc0e2401b859a0c5c20291fd00620e3c5ac829319c21cd45b48ad70036147c0c44103861610d207fc2a905ae1742003c09701fe001c064c5e300e204fc26981450b36173a003c0070346031c10480c9185d023e047827704f2088461b40c98346028c00380ff0e8a031c1048427012e30a416680c9024602140cb806f111a0ce2064c0bd0e961d240638c67070620341c687d7041209842138017010e15c403a80ed012e13940818857020e1d7c22a817f07b6010c0e8849b019210d48b8410380e6082454c83130fc6478435381028347001c8688007012e005c0df8a2b147245742b88a550e961d244fa8fe714121394633838306fa2034433875f06ea0c343b98ec3117622e4462847f16162a645b287cf0b863aac49b81a308a907160fa823e837f3b2403880071df21b3463386f9044627ec0ac8773091e22e41868a9916e5065e48781bf00d2434a073c087014615c40734007832e001c0ddcb97018d065e00380a3017a03fc3a38077032e04ac61440079fde03fc00381d503ba28e201bc2b30a85001e0e283af01fe025c27287470e921d2c0dd81e70df228e4528857102b6065c3b98661117613cc426828918520df4003803683cf005c66741bb81fe06ec0ea8c8d1471075637c81c581fe005c51f8f7503aa056c0e281dd913a065c03841c5947e1dcc45c8b6517ee01c40cb82890389075651f80ff03aa22740ddc405059a0e3c0dd8f590e1e058c8e541d5947e03fc3a28aaf0377101418b82cd071e3d6439981630376338468782d9002107163668197016210bc8eb41c385522a3a0bcc4d30bc6097c90f8675110205bc3c688db063e02e416f83a707a903fe6cc800e80f30c5c2028b8f00f2181a04bc0ff027a005c04b8ee3002e05e47d68c4e82f31cac38d83291cce2ef486783bf1c11025e07f813d012e005c09580a31dc630a40bc4197859a07140e182db05b245ec0df80110812058c1468ce10e3a0af418f4097812e10b40cb41c38eaa1d4c0e181cf85b600420e4c72b00da06fc15781610611071616681c322f606ea0e1c7550ea600440b3818905661c3478041058cd2041410641bf921e07520dec43504c106ee16681bb05660af477f806b0182058c7574197832e03fa0ddcad9070d065e00b813d0e561e943a290d482f31cac1b682cd02ba0dbc1598efe82bb0b343ce40ff837e003a073c0ff00fd00c6018838e81bb43d48b78d0681830abc1cf409794021c145074081857a0702003c00708fa11ca02cc4590ba100c60b18b3a8053475c6148f76802f016401880290102005c00740818ca2208c72384a101ba039c10e806b0b0617cc060890f050a1c6c38b912306360b5c63583091ffa3de200bc0310ca200a441180591c8e128406e80e7043a160c2f9809703ce005c040409780d60c7c77f828307d20f3416b8ad70a3e064201ac0770de203ba014c0350052028c0638097191a0a7204bc059006217cc3288a890182039c7ac80d7055644647734035801e00a602c80310be6194404b803502ba3fd40dd85f30ca200a454483690b62039c03584a11eb20ad406e8ca300e2171c09f415d81820a74071817905e1030655583690f1e3c0204bc047095e07a459d8096806b00c42f98651006a0f640f34035806a016401885f30ca22a241b485b101ce3bfc0e484a10f3a) (q (ReplayFast.packedGroup 6 0x48c000816f05920c14179805d147606cc05487a30cd2199c16882db18a21c941f9880085e7034c51683a517d90b6e0b78c6f145a02c614e82c318c63392054c30514763ec43a5874905ee26bc63888bb11722c0c1ac8a99016238c40668cbd158612f4628842318de02a4516831f057a359a054c7451f6232bc05482af162603f4143839a80bb00041648f35000201741648bed0bc605bc40f8a2d00a208ec4d7405d80020174091418d87f60bcc67180c080bb0b24182890d02de0004224825105b601744d7818d145a03441fa8c711176230c5818b7504261f5440782c102521c1402142db859206cc0b782f714b50b263768000847715cc16442139c6237ac23b833c836729dc00086ed0fee27da07ec0170796004202ec5830586318c02e400194ba35fc005825113ca297422487731176000c4fd80fd05b609944f289150ee622ec58189b302de1ac418282e30de61dcc45d8359131622e454c832103660c14581847701a2230c5ba88c111360c445c4874d0a9200043b285770aea1b5411d86f7042500063b988bb160611dc0688b0b18761684428863500020bfa188c36b071a20443eb81a511250bc62f7881e85b703f44d9877311722d944f288bb000605bc16d8a3f17e227ec52e829d0586318c5108a6307960d540ab865f21dd0b6e0b785db05b503f64f287731176000c4fd816f122a0bc413280fd0617298c17bc39d03ca0eac3978d2707360ff406c4051873a0142178c16f0be60b6a177c669086e1e9a171c3f30f120a8435e42df85520f12083c123020d0b76382821c85b7207c67242cf8c5e1e1c465882f0c1d08ae11586ed00990a1610d8285185105663b98159059b0514051821b13b626a451382c98c5e30ea15bcc2901450ad658b878a85631dcc3e4829e855b280c47e801c81fb2c2c07e890285571dcc45c8a99064202542bf41bf837e0e6a153c00310820c1c2198299952a06c4680857e8403109c100874f0afd017616185db05ae017214bc6310f0d0a5617b830100d507de18287211ff6000c0fb8a951a3610cc468884105921d247a78bab038d0a4e44e8cbd04c1066e14e82c3002e0f2c0cd80108517008c12785db0b06043a0cdc28d06220af40cd412d848a1d5421e828d1d45001e003812c8513001c2774285800e42d20b8c00702e10a0e003910e84f3001c14a402d800e00b213bc00717c109ce00391c084db001c7bf4267800e3faa12ec00717a503ce00380f28167001c0594259800e284a126c00713d109260038a348457001c530421d800e289210dc007148508660038742841b001c52c4207800e1ce20ffc00713a1061e00389fe82df00c403841578586061c0ab82bd05660a340b74187853a0b0c0c8416f863e237a0acc103117104ee332843b0f4d02c65b28a9921ce34ca018c15902de00c401181ff040e04ec05889f5041a061a058c02305860a740584187830e3a646bb420d85860a7438f875b01c24022103c6f9006107fe6c6803082df07fc09e410f82de185c18f88810022174c087828f1ec907fe01880230bde061c37c81ff064a3e145048909006235dc51c87730cc222ec58188f71c621e245ad83d3056107fe01180310df205642f7804b135a0c9451c8773184a2fc20c3c00716d600c20acc135006300c409e40e1802e032614b89428063008c06482c3030e283c09f829d1aee1b340e18a3f03fe00c4058c01701c100c60038a6b13f605640018c2f16ce21646338031016107fe0038a6b1aee061c50783ed1efe20020c3ca55027e03246bb8187038604f20c3c007122a013401182c3053a165c51f8773117622e45818003153236144fd82070f0e1e2418283d7030e148c09e804b13662b0c211839914c607fc26f8199215a1d0a105c2bd0e39081e38f8bcd03ff0d9447084df05b6055a064c0c90ee5012e011839d009507ee5078ee9053d032609e81fb0192298a0fdc8b90d9a28fc081cb650af2198444e8b5d09763bc4058404d800e29aa011c0230236002c0118087010a01d405e813d03f601344688839108203b40ff81c3014615c45ad830503620b443f583950d66040a0ffc00700ea02cc05e87210c5e0c140078193025a028a026c00701661c8407684771d9601340e180a3197a2d6c1b941fb800e02cc39080ed16060d6423b8d851bd63b2c19581c3014615c4182885108f61acc185404d9b0a37ac19e4023841e01c409e80070416002c0118a5914aa1dfc0698773000e296448488bb11722c0c54c8e311bd60b44190833d033e42141308a390f46198c0e1402384161dcc45d8b030046070c013862f01921b4a013c007004d008e3b988bb06b22c0c585804d1b0a1be40118f8d147d013600386f914d5008e3b387650d521a9c026802281a70fd431b80d30c2907be1fa863701a62c3a0f6c77311722d9425d813883d3079c00e8a0483cf2d9454c857118de2c7c25d833d012a0e520efc77300f2016c45d41dd83220af406041c385ae070a0ecc00714cd075e6ea839a828726845f889f0813f198404f4007800e23bc0a1800e83ab363c10441d183d604f20a5c39303be03940a541cd89520582078c0f109a60b8c5d241c9892e16920dfc2f3057e0ca20dcc04706bd06be6c78be91ada0c3421981d681e30aa490f80f101c230d408782bd0309055e0ab830902ce00420d4cc350309) (ReplayFast.packedGroup 6 0xd4781872f1a4e0e6c0f18163033a036400c40238002008c05180210d9a02f404280b3022e08241288307000621041778e7316b601ec1b5881d1016346c6b68055035e16f43f5884e8047001c0008085016616ec02182a70411001e000800f0046000407680b3017a04d40108085027a01d4025807f03ee082418287210516028c00386330c62227407680b30e8a1d7c0cc86610e421e9c1498423067a2c4c6c283f3042209ec15288d28047000407680b3017a04d40118021010a04f403a804b00fe07dc104819b001d008600080bd00ee00840518683000201dc01883c2806b0b1c39682b306da0dba018c001001e000404280bd006a021c0108051041201dc08d8031075100de163803680630bdc018839b006e3c0c03581e302c6067400cceaf1b36006405a8ce101f900de396803680a3028c03b80ed01660c1c1f182ef1ce62d6c17588d1107204bc19786ab0d5a032c0094021800202f403b80210751010e16b805900d20ca439782bd057e0d540c640218042000401a80bd00ee046c0428051001e021c03f803100b205f42b980d104a21d1c07680b30892139418280d3188a198c3328cfd06d60e341ca88110fae084c0e9804311a2232c3ff823d01f2047a02cc2a905ae0e6c16f83e080a3000401a80bd00ee01440be403b857a064201ac03b000200d405e403b8002046c05e807705e205f2018c72f076d008600080bd03aa01da00bc70901dd00261fe8f03152e349c258893a8003002c004804d024600040188009009a09343668251060a005c10d802104921dcc7618105117622e41ac8a99163e0b4403d881d0076065c16e403b851209e40f8823e8043002402681b30001005e0048001009a025c16e4009801600246b88017001200ec0448773117622e44618b0315322dd401081f916b6014c19082d100b102260048001037200c201dc0091ae200ec004801701121dcc45d8b0306b238c447b8611020607e2044c009000200c400b81b9004100ee0048d7100120d7c01d8009000200c400b80470ee622ec45c8b0306b22a64308832105a207e45ad8059872a084c48e403b8012000401880172056008414e82c3172a2c32010c305147e24547ba8773146207bc45d88b91f1a041458183591532229c5b981388013005c01d802113b6267c3b988b916ca2fc44f289db133e1dcc45c8b5b11862dd45b28a9911762c0c58588ed000200c412886cd08920b4465e8101175601ec1c689d3103a01644eb84bf00122b0c1b08423046608fc5988b9d03ea1e8c761865f13b2055c4f1405993ca0b445ad8cbd070620343e9810109ca011c02189d9024e432c160402180760004018801700420164023877311722d9402e8705134a2fc450b405d947e2fc44d940598002008436682cd028a01e43b98661011222ec45c815904ca2c0c5b28b5d04263bc425d83948043000402e8021012a22bc0cd8058812b1fdc0d04021800200c402e82510892139402380790ee622ec45c88c316062dd4718808904ca084c6f58477101e008416091d3015226a2044c7f713de3f3c7b8812480bb000448a8a3f13661dcc3fb88bb117227ec581835915322d9418281010642026c04a80cd05c602841198b9d0f46199c1ca833d18de28c40cd8a6280770004018819700760d344f2403b8002005c018819700760174044810f04ca01e402fc05f0ee5043e0008031032e095c457810b826e2c3476e872f1a29040e44e82930eb60a5c19e40b9867a0982044c705142e37244f6405d80760004018819700ba1fdc03c8773117622e458181a104ca084c38280a9142d01760cb825705861f04586403b80021b3451f87731172040c00080310fee0c2c4fd40178016005c01d835d0002025c1a6403b811200ec00b8001006201741af8707008e267411d89c080bb000404b8705134a08ec50a85db049e160c02e89ed021e287a04bc25f09a619d45d24089802e00040e1834d000200ec04b81c3002e0d7c02cc77311762c0c71888c316ea0d6403c844904a21c144d28a1502ee0c1406682131bd6203c01082c1025100ee000803103ca019401d805906bd01962f3808880b3179c1e380651bd201643a2908f02162ccc3d1406583d6464404c405f917622e45818a9904263b2c16883210eb63c241ca403b8bce00040188047049e160c090803b06be0be41ce82451bb501661ce82fb04e1005e00089e5002e01644d9823b1462176c2c1805d034627ea02cc017000200c408c80592056019402f408998e62d84269865502aa0b2c26f8529095a09cc12e818e80cb179c0f28047049e160c09083c900720d5401d8065050202241e8832702da02e46c840598bce046400b89e5000200c41ce818100b2017e0ef8a3080b3179c0f285830242017401d822913f5005e4f28305000216ec22481c305520a9c51089fb00b226cc04b8a3102fe1dcc15580d101a60f5c1f988bb1186108c5858b75036a1c2c4e6801700bd06d631a81c8802f24541ad8811058204a42748a630b4a137c316801680bf1b645418de90cae017c79b405985ae0aa42f38058812f0b5c1618097125506ce02382dc82471c1c0ff40a985a2067a02ec305000610cc6dd40018456002c0da80a900ba0b2451d86610f46000409182c900ba02a451d86610e8a3ec40b781b3145a0bc467241b38ee60cdc45d40a98002)))) (q (q (ReplayFast.packedGroup 6 0x20041eb8085028201b2042c37f000100fe000807d000e006401f80fb0e5e1cb42af8f5d070201b63b988c316ea014c45d8b0303f20b4c177806d0e0e2d6c17589c0807f0004019877311723b0400ac03f001600544d6407d8002001c00c804700a300ac09f400780ce014400387731176230c5858b0316ea014c03e80610ae618bc56686d280c301844f7407d80020144033801900fa03ec36186c50abe12b42518227043e01ac15780df02c2030c0a08d25022a022c62f818480fb1dcc45c8a531d8200fe00586f900d9001e0288007022200761a88000800f014400c8067003a0004023803f000e01f2028c06700321b3402880850ee6230c5ba80530112025402b809991722d941018142812b000400c84d301221b1410f8140812322e454c88bb160600645cf89ef1b7e3b2a044c0010ee6006436680fb012e015c1018ec0810b0064023813f000200642f780850eda47fc6ab80d7099a070436c800908160bf438982ba810b00042f78391007a34d432784ab0ad60c0c004854304864304541405180020064033805101f61b0c36282150abe12b4251821f00d60abc867816101be030c69282d506110146028813e80db00544d940518002019c042805123fe01b43a290c90df24022028c0010722022400c805122420e6a028c05100d20f3a028c00107223c6c1a48051042e08840b2408980020abc10b8ac0810b000400c8047010247fc03c807d807a04fa03cc29d00d20c041e7406780660002030c2031461017e72f880080b71dcc45d8b0b160616743c58fc913dd0166141862f13de48445134055979a32c4400402d9616010402d8a3080532d440004023800212bc07485f71c7a16e407187bb0b020c62010c573159900661158021003224344fb8a5d04061dca00cc001004200640388a7d230e0f7467b81b70c5e0ad2010c019005a000400c8ff50dc201c437689fb07ba0c3467286f5139a069c4d98c31002a080200eca3d13f200544d8401984563a740118019086600a200cc071003a01641638067003100760008e9d004601c405880210722089478d8059003a0b544bb8fcd217e2b0402a91fe80431dcc45d88b916162c0c54c800b008200841778b1f05d6297445f89cc80b3239474e401d800200740384055857a0dea028c001057a043200cc01905660144693905080a3022c16c80910311012e53182eb145d010e7d780008083018447e4031857a47fa012c00105860a740f1840d01d606742db83190399008e74e80710046339412981b70c5e1dcc45d88b916062a6454a8be90f0e1d6c3688a5c804716ec74e800b16490086516914b1a79007610a806a803301a469382b3052100563b98a9b1755002e219830d15320a62004c0010442085c76e8174800f0c0459a4003864600060008007018e021407680b3000604ac08940078016001c4f2800113aa093447680031aee1c144eb804713b200244ed815d0ee622ec60f8b030b8a003662d81ec8013001c001800113ca1c144eb8b610a162c12003c007009a1c1c00482490002056c006821b0ee622e454c82591f1a23ac00186cd16b6316c4b3888b07190036003804d00061c1c38281ff012e0872004c003000e00040ad804d036605ba003c00102b62c540048019000e00340008b0315221d840ad83590c2238c45ee8773117223143e487cf055a05ac0f44009802a0034000815b0012000c0068b610e8a2e5a00cc00102b605bc0018047001a0054004c70511f2002200ac00d0002056c48a8ee90561001e00683ed0002056c48a8a31147e1dcc0fe87c7100222ec45c88c50f9218dc1ac8b1f0f9e0a7c5dc8493085e001a006c00102b605bc0018a0f11ea1c1450080471406017c000830502b605bc0018a0f0e0a28040238a0301a623d40068a050ee622ec45c8b031c62079a006c0010006283c3828a010e0e26f40f580f11419002645e801c800f01f41508383066a3ada001c001000602f4002c0770e8e06ea001c00102b629dc115877300f21f24001801d2081000e0fd80018016000405e808501da02cc01086cd000e1ac400c8003075e008c05186610012021c00780050f45002600c80230012000444e80a2801300540038021008e00e400080ad0032008c05186610af203bc00180bd010a02cc22487450dce1d2c3a48009060a2bfc76e802500fe0104080800d157e1efc43e888308762c0c424838311ee20340d24025804a210c7578d271ec208b2012c0e31619008e00080150006001c01080bd0046005e00b80ac800b0c14069862f0ae61d243a58745066e21040d8826100f6201c10988d111961fac417889f0c1a054c24080050d5d008e2f184d316c2055474886df0e8a12b48478f0323de33c200ac0030032001c0108001010a00540518023113a028c330857904a20ebc36680bd010a02cc3a286e70e961d2401283bd0e3e00c404382cf18521ff40d580a504c100c612b810a804b028c3308579060a01fc080800d1852027c441843b109201ec050881d0389008e0598047032e021c591807e802b000404280210006006400380bd001e0c1412880b3025a04dc440908f01320cec03f80870ae6034c06889030ffa21c443c87230fc62c840128330800700840008085041202cc001884100290066000800f000e0084011819b006a3c0c00c836d01920d540df83988033) (q (ReplayFast.packedGroup 6 0x67200ac1090016001c03e8033020604f401885fd008a1dcc05088bb055e2c0c07087870c5a005437c8a5320e6197c0ee40158212001c03e8033020604f4022800b01e601942fe801500621dcc45d8b0301420abc07087870c5a05240e5820f0c6e1e245858041118a1f3c5078ee9147e0fbc22a87a5058a0162070c07d0e3e09b408680e102ce44940eb4109821201c2032c00b000e01f42f3810f022202d41af865518e62d840aa84d30fe601941ab84df1a5a420c25680f30d26078412e90ec8223043c084cce50212041a087c13f03a201c2086c71f019209b206ec07d053a1dba011c02306bd000606e8000815f02bc000408381060002085c389000104264718000820b065400041039dd60002001c00309d503fe08e800081f71a2400040f990320002078c845000103ae18c800081d310fc00040e590a6000206fc2550001036e10a800081b3157c00040d7868a000206acc570001034e102800081a3036c00040cfa3fe0002066d1cb000100f601e8000814f029c00040cb8212000205dc837000102de12d8000816b319400040b182620002056d09b000102a64468000814b3edc00040a19eb6000204fcf5d0001027655680008137000c1fb40999caa000204ace650001024e5eb800081232d8c000408f94f20002045c0eb000102260728000810b0d2c000407d862e000203cc403000101b61fc800080cf089c0004063843e0002030c2210001017e112800080a3085c000404b87220002019c397000100be1c980008057280c6468a26802b0004161829d2069002e0008007062e0fe40058fa10055002e09f8001021204f2003c007001641bc005800700de0004005802f002a00cc11288e3009e0d02019c007001600c611186f91df500560008007001603a422b8015087d00be003800b1fea0dd4370402b80660d7a00fc2ef05d500763a982bf123d002e00580071a62002c033835e8017001c00e910b00161be47d9401d80020074015810903ca04f4000810916a229e4112804f00b605c429f86d91c4e09a200ec0010056001c13f801d1cc63eca004c001003a160c2ed80091dba193c2058ff9003e05ea015c07119ca00040198062803b0c740004019800200ac040807902f500562f991ff206a3c942da8819054607ca006c2d9039d002e0318000800f001c02682dd000e013400c800b002a099c0068e59050900560038019001601340c38267001a09640008047049239cc6178b6703b21d1410a801d1a26086c0358773020a05cc45d88b9118a098403d883115321f3c403881d17d22ffc11b81ae801b000407d81228017001c02686f90419001e0008007001a012c3b988bb16060054005862f005e1e1a00ac007001a012c3b988bb1606005407980510f0e1e2431683d71962000401890d11a3e1d1432f805f0e2a06240c88d2703160c64157405f80020acc8a98fad0d3e1a6469590e50125012e00a800d000e0064025835f00022d4453c80d504e614fc254804900d647fc04182b90711012e006800700a20d7c0008a79044a315c25480eb00950146000800d000e00ba025d1ff00bd00be38f804a802b00bc3b988bb1606014438f8787002a014403082730e3e00bc006800700321e243c383d70c5a0d7c00080bb12ee09dc05b406180a20034003801900b60d7a01dc00103c60b5420683931eba052c04e876d23fe1a1401d405b8002349c206826b00c5015600082a905ae0e04832805523fe176415e81a880b315c40f6405580020aa483285e701fd00c600082a905ae0e04018819080a30004003800d00972d441af402f8002001c006801904720d7a010c71f00410056317800a801b001c09e400b91fa0182004c0010b06176c6ab8009049e0e4413185b100920f7c0178011048a09ba003c019002a011c00380510ee622e400588bb16062c2c0208fbb145e18dc00683e7147a3dcc5ae866900950146000800b0032005400384d316c21a4c2aa808b0ac22e6c8ff876f219e166c31d80f50bd6133c09985008017006400a8047000e002c02881450ee622ec58180590f0e1c7c361849100b501460008019002a001c2698b610dbe1d5426f80510abe258c0678c7301e901460008b6109be134c53c859b09463f5a005c0010032005410a8047000e00747fa800b0ee6157c45d88b916162c0c54c804100a21c7c693911d02e600341da87071379014600080150d861b1425684a3043e01ac15780df02c205cc0618dc5001b006400a8047001a27ea005c001000e006400a8ff5003a011c5a888e30e3e349c0b98773117622e45858b031532010488e8b67001a0b4400582ef05c2303a00ec001070200fc1184015800e0154003801d00a21dcc45d8b031f8201643b9806d002a04fa036c0070ee622ec5818ec1076a3fba00acdbf0e3e014400380f3003222ec45c8b031f8218b400a80010bfa01141cb808f02921c5c0ed84de80a3007400c84d300a202443b94051803204fc01fc1eb01e10076000803f003a01440a3813e80a3001c7fa8bc923ae30a44808098807f000400c829d0102139a006c00713d627bc4f88f71183e0032003c0010032001c38f803f00a2011c019806c80a3000401f80070e3e00cc028806d8ee622ec4618b0316ea1e1c029862f00c10146000800700a2006201fc001000e1c7c00c807d007e081c13980fb0066) (ReplayFast.packedGroup 6 0xea011cdbd00210086008802501a9006e0008005002200240778047006e036c06c8087013e15c403f837718562eac3338c3d003d00661cd81dc802304fc004c0050002001c01180090052017c6748d270022022405280c501161ff4043401180020014004802900b604ac063805f0412004400c8c2f18521d1405186d9012e013a00cc0050012023c02384a904ae033c3b74011800a00040038015001200a402d80c704120f74039812b004609443c48c2f1e9a352446888cb0e8a1d2c3a481ad187a212c1b5807b0762202c40e827b035e082c067801a801304f400080050022006404380090042031c64681790145008600380050002008c76588d110fe032c03f809701461984610401980020044004807d168a028c330802d0119002600080150016001c00880750046082400480870ae63b2c46888cb109601cc2198dc905a22a5468d831302762d9c13081c7104e331c1dc83e504f9002600280010412004403a802300e610cc01080c70096006400482b68043001c00a800b185e3d346a4814f02a206f43264019800200140088c2907d6028a008c13d0002006409587a5000a00540008021003204ac01380510022021c063803f014601d4128874b0e9200ac61e887f0062039c03f806f00f6040449b807106c500c6002800100a20abc063804500662e0432f85fd03ba0b1c1cd806504ea44947b1402b800e002c00a88d10b8a1c9c6f58cbd0171004600280810f7a05a400880b70529009e00a80070002001400c80c7007e028c03a820900e6340c1ee8c2f11a2232c3a28c3d109624dc1d8807f04f6011401980a90e3a082c54b871701420acc06880f904310066002801d0002001401f80cb04a2082400c8073152a005400080a3010e15c403f810100ea1d2c3a4801f187a21fc3f58ebf01ce1adc8ed401f802a001c00588d1003d008e00a800700021c7c390802900e900863668005802a00040028015000201dc0be8001002a01dc08d83a90002012c0584015800202f2008c00102560a74008816900d1004614e80990f4e197c03380c0801f0004007400b800203b2003c0b30003001c0058011009a009c383870503fe0874014805f011e00c429f8001014900460058011002a00f4011822f0ee622ec5858b03005618bc01087868057002c0088023045e010c00a877311862dd402988b90f9200ac003807d070207e402b80631419008e00580111a62112401e8007075e1dcc45d88c316162c0c5ba8053008218bc57c8023120501060218007003a004489b403d8056004414d402b802a00440dc8042802b04fc008c0430016001c00a809300be00a40478bc90e3e14fc45d8099014a2c2c58180c50f0e18b4018916f007a2b6c734848704e601a40088903005500f600a8031000e017c014808f0a7e029400580018132128c01e8273000100f6003805f008600a4047853f014a01f4081813701ad00c6003805f008600a4047853f014a002c0238049010500566cc813d0086002c0038051002a083c19f88bb16162c0c018803d1d9618bc72486bb0326010201ec8b916ca22ec581800b0086001c028807d007e0abc01e865f03ba18b4163839b0f0e0264032828700c21c7c7f28444807b2e048384031800e0ebc2248031120618bc5728af900471e1c7248183004500c602182af0061005609e8007001601f45a28079002a2f2445c8b6500b2017200ac00700860144071807d007a005425587bd0a22360a03cc0dd000d01c61878c5880d301f4670809116d20c22021c22b00e201e404a8107036e017c02185730c5e41b4005800719d23c4c17680a4808701e4038810700be06dc67280950016001c034809b0c5a0b1c16a8099014a00040628043179212445a9409b800e017c005807d01360264052916f19c202440068ad70312317c363409b895a023a034c071000e01a405d407980e2025403c83a119c901e603c8070812b01c40038093020d01ae03e806d19c630b2031ca63145e417c16884fd033d015e005800700f2022407a809d00ae0abc01a839b013201ac0b18062811304dc15780ba80f3001c005807d01aa01e4045810a8023001c005807d219e2d1409b809d015a0a3c12380f501be004403686cf1d5e062c075406980fa0abc056828f04960904034809301321112034c72d017d019604c807d00c9019e18082e50321019604883cd02c6433202bc06900ce0252011c52b01350076011807d00ae02bc07e8f11073600741aa406380fa3384006830880af01b4157828f1d5e338c17487fb06a9014603e805104864422018c007004602bc38f87870c5a03f2016c07d01fe30b2011c43d051a03c200ac0a70209002e003807d001601340138707016a07fa005c00b0232001c03e8065002a008c02b8031016a3a4c45d8b03005a1e1c383881480af008c00a806500160464003807d0e3e00c405a801b0d861b14749835f03f2124425684a300ce018c45d809901a201ac01681e102be1c1c0ce84d5138100c6011801502121b34032800b0062015c02cc6f90081008e003807d01d2008c09f40419472198483940158016001c00a813f06be3a4c45d8b0300b21c7c3c387890c5a0f5c0208d27226a005409f800706be01640058e9311762c0c38f87870c5a1e241eb80411715016636186c5095a019c04c839b00d601060b1808903c2))) (q (ReplayFast.packedGroup 3 0x1c000801300fa112403680170146006c3308579003a021c317800317f621fc610807f005e43ec042401d8002006c00b80a3002630a4211806a8037001400e8012802f004c036807d0022433c3b78b4501ca03ec1a14013802a001c00580010412004400480ef00e610cc00b80c705ce0f7417a898f05a2383c42d885904f630f45818831046a20ac4858cc716ce06c407b8233029a02ac17580d30026021c0718475019e1ef406140178002006c1048433003e00540008009002d007e00082b71cb2001200dc005002a00041048011001203bc02a80a3003600e4010808716b6007c61e8df300fe008c3968d270e5e) (q (ReplayFast.packedGroup 2 0x31c00380a3191a000c009807d002200143968d27013201940b18ce11d5e03345b482af0e220612002c0050022004c001807d019223840b38035001a02642228eaf050e0abc00c4007802a00140008007001203bc00180c705ea004c03e80110702433c5a280ad051e021c123844502560b9c73a40038016) (ReplayFast.packedGroup 0 0x780010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h112 h113 h120 h122 h123 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z832 65),Z4090,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1512,Z2269⟩,⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1032,(R u1 Z1659 1),(R u112 Z2465 112)⟩,⟨⟨(R u27 Z484 27),Z3919,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1213 u120 120),(R Z1850 u116 116),(R u52 Z2662 52)⟩,⟨⟨(R u6 Z648 6),Z3997,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R u57 Z2083 57),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3509,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,(R Z4109 u120 120),Z882,Z882⟩,Z1533,Z2320⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3817,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1076 6),Z1721,(R u112 Z2486 112)⟩,⟨⟨(R Z549 u44 44),Z3940,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1263 u91 91),(R Z1904 u69 69),Z2764⟩,⟨⟨(R u7 Z688 7),Z4018,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R (R Z2141 u44 44) u58 58),(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z925,Z4129,Z925,Z925⟩,(R (R Z1582 u91 91) u127 127),(R u112 Z2358 112)⟩,⟨⟨(R u65 Z412 65),Z3862,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1116 7),Z1754,Z2586⟩,⟨⟨Z574,Z3959,Z574,Z574⟩,Z1306,(R u70 Z1951 70),Z2804⟩,⟨⟨(R u71 Z727 71),Z4037,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R (R Z2193 u44 44) u59 59),Z3321⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3635,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z4156,Z978,Z978⟩,Z1619,(R u63 Z2394 63)⟩,⟨⟨Z454,Z3901,Z454,Z454⟩,(R u71 Z1153 71),Z1797,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z613,Z3979,Z613,Z613⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z2004 71),(R u52 Z2872 52)⟩,⟨⟨(R u112 Z778 112),Z4057,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1487,Z2253,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z4095,Z847,Z847⟩,Z1517,Z2283⟩,⟨⟨(R u71 Z311 71),Z3737,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1041,(R u65 Z1679 65),(R u112 Z2469 112)⟩,⟨⟨Z501,Z3925,Z501,Z501⟩,(R u57 Z1225 57),Z1879,(R u52 Z2666 52)⟩,⟨⟨(R u70 Z661 70),Z4003,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u121 Z2100 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3521,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z4114,Z892,Z892⟩,(R u27 Z1539 27),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3827,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1089 70),Z1727,(R u57 Z2497 57)⟩,⟨⟨(R Z553 u44 44),Z3945,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1277,(R u6 Z1923 6),(R Z2776 u53 53)⟩,⟨⟨(R u7 Z697 7),Z4022,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u91 91),Z2148,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z189,Z3579,Z189,Z189⟩,⟨(R Z945 u91 91),(R Z4135 u53 53),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1587,Z2362⟩,⟨⟨Z425,Z3868,Z425,Z425⟩,(R u7 Z1126 7),Z1773,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z578,Z3965,Z578,Z578⟩,(R Z1317 u122 122),(R u7 Z1976 7),(R u63 Z2814 63)⟩,⟨⟨Z735,Z4042,Z735,Z735⟩,Z1468,Z2201,Z3333⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3656,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,(R Z4162 u120 120),Z985,Z985⟩,Z1634,(R u63 Z2401 63)⟩,⟨⟨Z463,Z3905,Z463,Z463⟩,Z1163,(R u52 Z1815 52),(R u52 Z2650 52)⟩,⟨⟨Z625,Z3983,Z625,Z625⟩,(R u27 Z1376 27),(R u112 Z2042 112),(R u57 Z2928 57)⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,Z1492,Z2257,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z4099,Z863,Z863⟩,Z1522,(R Z2301 u61 61)⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,(R Z1051 u69 69),Z1693,(R u112 Z2475 112)⟩,⟨⟨(R Z521 u91 91),(R Z3929 u53 53),(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),Z1884,Z2736⟩,⟨⟨(R u70 Z670 70),(R Z4007 u120 120),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,(R u121 Z2107 121),Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3543,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R Z4119 u120 120),Z897,Z897⟩,(R u63 Z1544 63),Z2337⟩,⟨⟨(R u65 Z396 65),Z3835,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),Z1736,Z2541⟩,⟨⟨Z559,Z3951,Z559,Z559⟩,(R Z1293 u58 58),(R u70 Z1938 70),Z2787⟩,⟨⟨(R u7 Z704 7),(R Z4027 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),(R Z2164 u122 122),Z3303⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3596,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4147,Z951,Z951⟩,(R Z1610 u64 64),(R u112 Z2367 112)⟩,⟨⟨Z437,Z3876,Z437,Z437⟩,Z1132,Z1778,(R u52 Z2601 52)⟩,⟨⟨Z599,(R Z3969 u53 53),Z599,Z599⟩,(R Z1321 u122 122),(R u71 Z1991 71),(R Z2829 u53 53)⟩,⟨⟨(R Z761 u48 48),Z4046,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1478 u125 125),(R Z2217 u123 123),Z3341⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3707,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z999 u116 116),Z1638,(R u112 Z2412 112)⟩,⟨⟨Z471,Z3911,Z471,Z471⟩,Z1174,Z1829,(R u52 Z2654 52)⟩,⟨⟨(R Z632 u69 69),Z3989,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1380 27),(R u57 Z2067 57),Z3052⟩,⟨⟨(R u1 Z802 1),Z4080,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,(R u112 Z2261 112),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4104,Z875,Z875⟩,Z1528,Z2309⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3778,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1063 6),Z1707,(R u112 Z2482 112)⟩,⟨⟨Z527,Z3933,Z527,Z527⟩,(R u121 Z1251 121),Z1892,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z677 70),Z4011,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,Z2124,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),Z4125,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u63 (R u27 Z1552 27) 63),(R Z2351 u48 48)⟩,⟨⟨(R u65 Z405 65),Z3858,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1744,Z2551⟩,⟨⟨Z565,Z3955,Z565,Z565⟩,Z1297,(R u70 Z1946 70),(R Z2800 u120 120)⟩,⟨⟨(R u71 Z720 71),Z4032,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1454 u61 61),(R Z2169 u122 122),Z3317⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3615,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4151,Z957,Z957⟩,Z1614,Z2372⟩,⟨⟨Z448,Z3896,Z448,Z448⟩,(R u71 Z1146 71),Z1786,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z607,Z3973,Z607,Z607⟩,(R u27 Z1336 27),(R u71 Z1999 71),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z771,Z4052,Z771,Z771⟩,Z1482,(R Z2222 u123 123),Z3372⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3715,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1003 u116 116),(R u1 Z1649 1),Z2421⟩,⟨⟨(R u27 Z477 27),Z3915,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1191,Z1840,(R u52 Z2658 52)⟩,⟨⟨(R u6 Z641 6),Z3993,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1384 27),(R u57 Z2076 57),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),(R Z4085 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,Z2265,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3439,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z835 65),Z4091,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,Z2273⟩,⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1035,(R u65 Z1670 65),(R u112 Z2466 112)⟩,⟨⟨(R u27 Z490 27),Z3920,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1216,(R Z1851 u116 116),(R u52 Z2663 52)⟩,⟨⟨(R u6 Z650 6),Z3998,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u121 Z2093 121),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3512,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z4110,Z884,Z884⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3823,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),Z1722,(R u112 Z2487 112)⟩,⟨⟨(R Z550 u44 44),Z3942,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,Z1905,Z2767⟩,⟨⟨(R u7 Z691 7),Z4019,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R Z2142 u58 58),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z164,Z3575,Z164,Z164⟩,⟨Z928,Z4130,Z928,Z928⟩,(R (R Z1583 u91 91) u127 127),(R u112 Z2359 112)⟩,⟨⟨Z417,Z3863,Z417,Z417⟩,(R u7 Z1118 7),Z1760,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z575,Z3960,Z575,Z575⟩,Z1307,Z1952,(R Z2805 u120 120)⟩,⟨⟨(R u71 Z729 71),Z4038,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R (R Z2194 u44 44) u59 59),Z3324⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3641,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,(R (R Z4158 u53 53) u120 120),Z979,Z979⟩,Z1626,(R u63 Z2396 63)⟩,⟨⟨Z457,Z3902,Z457,Z457⟩,(R u71 Z1155 71),Z1798,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z616,Z3980,Z616,Z616⟩,(R (R u27 Z1347 27) u59 59),Z2005,(R Z2883 u64 64)⟩,⟨⟨(R u112 Z781 112),(R Z4058 u53 53),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1488,(R u112 Z2254 112),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z4096,Z854,Z854⟩,Z1518,Z2289⟩,⟨⟨(R u71 Z312 71),Z3746,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1043,(R u65 Z1681 65),(R u112 Z2471 112)⟩,⟨⟨Z504,Z3926,Z504,Z504⟩,(R u57 Z1226 57),Z1880,(R u52 Z2667 52)⟩,⟨⟨(R u70 Z664 70),Z4004,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u121 Z2102 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3522,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z4116,Z894,Z894⟩,(R u27 Z1540 27),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3829,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1091 70),Z1730,(R u57 Z2502 57)⟩,⟨⟨Z554,Z3946,Z554,Z554⟩,Z1283,(R u6 Z1924 6),Z2784⟩,⟨⟨(R u7 Z700 7),Z4023,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1425 u91 91),Z2150,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z190,Z3589,Z190,Z190⟩,⟨(R Z948 u91 91),(R Z4136 u120 120),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1590,Z2363⟩,⟨⟨Z431,Z3873,Z431,Z431⟩,(R u7 Z1127 7),Z1774,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z579,Z3966,Z579,Z579⟩,(R Z1318 u122 122),(R u7 Z1977 7),(R u63 Z2815 63)⟩,⟨⟨Z739,(R Z4043 u53 53),Z739,Z739⟩,Z1471,Z2205,Z3335⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3660,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z989,(R Z4163 u120 120),Z989,Z989⟩,Z1635,(R Z2404 u48 48)⟩,⟨⟨Z466,Z3906,Z466,Z466⟩,Z1168,(R Z1821 u44 44),(R u52 Z2651 52)⟩,⟨⟨(R Z627 u69 69),Z3984,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1377 27),(R u112 Z2048 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z795 1),Z4077,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,Z2258,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4100,Z868,Z868⟩,Z1523,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3757,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1053 u69 69),Z1695,(R u112 Z2477 112)⟩,⟨⟨(R Z524 u91 91),(R Z3930 u53 53),(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 Z1234 57),Z1886,Z2742⟩,⟨⟨(R u70 Z673 70),(R Z4008 u120 120),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,(R u121 Z2109 121),Z3200⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3546,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4120,Z898,Z898⟩,(R u63 (R u27 Z1547 27) 63),Z2339⟩,⟨⟨(R u65 Z399 65),Z3837,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1099 70),Z1741,(R u52 Z2545 52)⟩,⟨⟨Z561,Z3952,Z561,Z561⟩,(R Z1294 u58 58),(R u70 Z1940 70),Z2788⟩,⟨⟨(R u7 Z706 7),(R Z4028 u120 120),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),(R Z2166 u122 122),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3602,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,(R Z4148 u53 53),Z952,Z952⟩,(R Z1611 u64 64),(R u112 Z2368 112)⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,(R u71 Z1139 71),Z1780,Z2607⟩,⟨⟨(R Z601 u5 5),(R Z3970 u53 53),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1328 27),(R u71 Z1993 71),Z2844⟩,⟨⟨(R Z763 u48 48),Z4049,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1479 u125 125),(R Z2219 u123 123),Z3351⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3708,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1000 u116 116),Z1639,(R u112 Z2413 112)⟩,⟨⟨Z472,Z3912,Z472,Z472⟩,Z1178,Z1830,(R u52 Z2655 52)⟩,⟨⟨Z633,Z3990,Z633,Z633⟩,(R u27 Z1381 27),(R u57 Z2070 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4081,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,(R u112 Z2262 112),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3501,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4106,Z876,Z876⟩,Z1529,Z2311⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3789,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1067 6),Z1710,(R u112 Z2483 112)⟩,⟨⟨Z528,Z3934,Z528,Z528⟩,(R u121 Z1252 121),Z1895,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4012,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,Z2135,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z4126,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 (R u27 Z1553 27) 63),(R Z2353 u48 48)⟩,⟨⟨(R u65 Z408 65),Z3859,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,Z1745,(R u52 Z2553 52)⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,Z1298,(R u70 Z1947 70),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z721 71),Z4034,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2170,Z3318⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3616,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z958 52),(R Z4153 u53 53),(R u52 Z958 52),(R u52 Z958 52)⟩,Z1616,Z2374⟩,⟨⟨Z450,Z3897,Z450,Z450⟩,(R u71 Z1148 71),Z1789,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z609,Z3974,Z609,Z609⟩,(R u27 Z1339 27),(R u71 Z2000 71),(R u52 Z2860 52)⟩,⟨⟨(R u112 Z772 112),Z4053,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1483,(R u112 Z2250 112),Z3373⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3716,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1004,(R u1 Z1650 1),(R Z2434 u127 127)⟩,⟨⟨Z478,Z3916,Z478,Z478⟩,Z1194,(R Z1846 u116 116),(R u52 Z2659 52)⟩,⟨⟨(R u6 Z642 6),Z3994,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1385 27),(R u57 Z2078 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),(R Z4086 u120 120),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R u112 Z2266 112),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z840 u113 113),Z4092,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1514,Z2276⟩,⟨⟨(R u71 Z309 71),Z3733,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1037,(R u65 Z1673 65),(R u112 Z2467 112)⟩,⟨⟨(R u27 Z493 27),Z3921,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 (R u27 Z1220 27) 57),Z1852,(R u52 Z2664 52)⟩,⟨⟨(R u6 Z651 6),Z4001,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R u121 Z2096 121),Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3517,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z4111,Z886,Z886⟩,(R u27 Z1535 27),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3824,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1079,Z1724,(R u57 Z2490 57)⟩,⟨⟨(R Z551 u44 44),Z3943,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1274,(R u6 Z1912 6),Z2768⟩,⟨⟨(R u7 Z694 7),Z4020,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u91 91),(R (R Z2143 u44 44) u58 58),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z187,Z3577,Z187,Z187⟩,⟨Z931,Z4133,Z931,Z931⟩,(R (R Z1585 u91 91) u127 127),Z2360⟩,⟨⟨Z421,Z3864,Z421,Z421⟩,(R u7 Z1120 7),Z1763,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z576,Z3961,Z576,Z576⟩,Z1309,Z1958,Z2806⟩,⟨⟨(R u71 Z730 71),Z4039,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,(R (R Z2195 u44 44) u59 59),Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3644,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,(R Z4159 u53 53),Z982,Z982⟩,Z1628,(R u63 Z2398 63)⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,(R u71 Z1156 71),Z1799,(R u52 Z2648 52)⟩,⟨⟨Z618,Z3981,Z618,Z618⟩,(R (R u27 Z1348 27) u59 59),(R Z2033 u48 48),(R u57 Z2926 57)⟩,⟨⟨(R u112 Z784 112),(R Z4059 u120 120),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1490,(R u112 Z2255 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,(R Z4097 u53 53),Z856,Z856⟩,Z1519,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3749,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1045,(R u65 Z1684 65),(R u112 Z2473 112)⟩,⟨⟨Z507,Z3927,Z507,Z507⟩,(R u57 (R u27 Z1229 27) 57),Z1881,Z2729⟩,⟨⟨(R u70 Z667 70),(R Z4005 u53 53),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u121 Z2104 121),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3524,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z4117,Z895,Z895⟩,(R u63 (R u27 Z1541 27) 63),Z2329⟩,⟨⟨(R u1 Z386 1),Z3830,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),Z1731,(R u57 Z2503 57)⟩,⟨⟨Z555,Z3947,Z555,Z555⟩,(R Z1291 u58 58),(R u6 Z1925 6),Z2785⟩,⟨⟨(R u7 Z701 7),Z4025,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u91 91),Z2158,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3591,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u91 91),Z4137,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1601,Z2365⟩,⟨⟨Z433,Z3874,Z433,Z433⟩,(R u7 Z1129 7),Z1775,Z2594⟩,⟨⟨Z580,Z3967,Z580,Z580⟩,(R Z1319 u122 122),(R u7 Z1978 7),(R u63 Z2823 63)⟩,⟨⟨Z745,(R Z4044 u120 120),Z745,Z745⟩,(R Z1476 u125 125),Z2207,Z3337⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3663,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z4165,Z991,Z991⟩,Z1636,(R u112 Z2409 112)⟩,⟨⟨Z468,Z3907,Z468,Z468⟩,Z1170,Z1826,(R u52 Z2652 52)⟩,⟨⟨(R Z628 u69 69),Z3987,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1378 27),(R Z2060 u120 120),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z798 1),Z4078,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,Z2259,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z4102,Z872,Z872⟩,Z1525,Z2304⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3763,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1057,Z1701,(R u112 Z2480 112)⟩,⟨⟨(R Z525 u91 91),(R Z3931 u120 120),(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 Z1235 57),Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4009,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1414,Z2112,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z4121,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1549 63),Z2346⟩,⟨⟨(R u65 Z402 65),Z3840,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1100 70),Z1742,Z2547⟩,⟨⟨Z563,Z3953,Z563,Z563⟩,(R Z1295 u58 58),(R u70 Z1941 70),Z2796⟩,⟨⟨(R u71 Z714 71),Z4029,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1452 u61 61),(R Z2167 u122 122),(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3613,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,(R Z4149 u120 120),Z954,Z954⟩,(R Z1612 u64 64),(R u112 Z2369 112)⟩,⟨⟨Z442,Z3881,Z442,Z442⟩,(R u71 Z1142 71),Z1783,(R Z2620 u59 59)⟩,⟨⟨(R Z602 u5 5),(R Z3971 u120 120),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1330 27),(R u71 Z1994 71),Z2845⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,(R Z1480 u125 125),(R Z2220 u123 123),Z3352⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3710,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1001 u116 116),Z1640,(R u112 Z2415 112)⟩,⟨⟨Z473,Z3913,Z473,Z473⟩,Z1181,Z1832,(R u52 Z2656 52)⟩,⟨⟨(R u6 Z635 6),Z3991,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1382 27),(R u57 Z2072 57),Z3097⟩,⟨⟨(R u1 Z808 1),Z4083,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,Z2263,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3505,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z4107,Z878,Z878⟩,Z1530,Z2313⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3811,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1069 6),Z1716,(R u112 Z2484 112)⟩,⟨⟨Z533,Z3935,Z533,Z533⟩,(R u121 Z1260 121),(R Z1900 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z682,Z4015,Z682,Z682⟩,Z1418,(R (R Z2138 u44 44) u58 58),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),(R Z4127 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1562,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z409 65),Z3860,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1110,Z1746,(R u52 Z2554 52)⟩,⟨⟨Z568,Z3957,Z568,Z568⟩,Z1301,(R u70 Z1949 70),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z723 71),Z4035,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2183,Z3319⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3619,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z964 52),(R Z4154 u120 120),(R u52 Z964 52),(R u52 Z964 52)⟩,Z1617,Z2380⟩,⟨⟨Z451,Z3899,Z451,Z451⟩,(R u71 Z1150 71),Z1794,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z610,Z3975,Z610,Z610⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2002 71),Z2863⟩,⟨⟨(R u112 Z775 112),Z4054,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1485,Z2251,Z3375⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3718,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1027 u5 5) u53 53),(R u1 Z1653 1),(R u112 Z2462 112)⟩,⟨⟨(R u27 Z480 27),Z3917,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1200,(R Z1848 u116 116),(R u52 Z2660 52)⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u57 Z2080 57),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u65 Z826 65),Z4087,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1510,(R u112 Z2267 112),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z4093,Z845,Z845⟩,Z1516,Z2280⟩,⟨⟨(R u71 Z310 71),Z3735,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1039,(R u65 Z1675 65),(R u112 Z2468 112)⟩,⟨⟨Z496,Z3922,Z496,Z496⟩,(R u57 Z1223 57),(R (R Z1875 u5 5) u53 53),(R u52 Z2665 52)⟩,⟨⟨(R u6 Z653 6),Z4002,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u121 Z2098 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3519,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4113,Z889,Z889⟩,(R u63 Z1538 63),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3825,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),Z1725,(R u57 Z2496 57)⟩,⟨⟨(R Z552 u44 44),Z3944,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1275,(R u6 Z1915 6),Z2771⟩,⟨⟨(R u7 Z695 7),Z4021,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u91 91),Z2147,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z188,Z3578,Z188,Z188⟩,⟨Z937,Z4134,Z937,Z937⟩,(R (R Z1586 u91 91) u127 127),Z2361⟩,⟨⟨Z424,Z3866,Z424,Z424⟩,(R u7 Z1124 7),Z1769,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z577,Z3962,Z577,Z577⟩,Z1312,(R u7 Z1967 7),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z732 71),Z4041,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2198,Z3331⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3651,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,(R Z4160 u53 53),Z983,Z983⟩,Z1629,(R u63 Z2399 63)⟩,⟨⟨Z460,Z3904,Z460,Z460⟩,Z1158,Z1803,(R u52 Z2649 52)⟩,⟨⟨Z622,Z3982,Z622,Z622⟩,Z1375,(R u112 Z2039 112),(R u57 Z2927 57)⟩,⟨⟨Z786,Z4060,Z786,Z786⟩,Z1491,(R u112 Z2256 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,(R Z4098 u120 120),Z860,Z860⟩,Z1520,(R Z2299 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3754,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1048,(R Z1687 u113 113),(R u112 Z2474 112)⟩,⟨⟨Z513,Z3928,Z513,Z513⟩,(R u57 (R u27 Z1231 27) 57),Z1883,Z2730⟩,⟨⟨(R u70 Z668 70),(R Z4006 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u121 Z2106 121),Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3534,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,(R Z4118 u53 53),Z896,Z896⟩,(R u63 Z1543 63),Z2335⟩,⟨⟨Z391,Z3833,Z391,Z391⟩,(R u70 Z1095 70),Z1733,(R Z2511 u53 53)⟩,⟨⟨Z556,Z3948,Z556,Z556⟩,(R Z1292 u58 58),(R u70 Z1935 70),Z2786⟩,⟨⟨(R u7 Z703 7),Z4026,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2161,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3593,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u91 91),Z4138,(R Z950 u91 91),(R Z950 u91 91)⟩,(R Z1609 u64 64),(R u112 Z2366 112)⟩,⟨⟨Z434,Z3875,Z434,Z434⟩,(R u7 Z1130 7),Z1777,(R u52 Z2597 52)⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,(R Z1320 u122 122),(R u71 Z1988 71),(R u63 Z2824 63)⟩,⟨⟨Z751,Z4045,Z751,Z751⟩,(R Z1477 u125 125),Z2214,Z3339⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3690,(R u7 Z286 7),(R u7 Z286 7)⟩,Z998,Z1637,(R u112 Z2410 112)⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,Z1172,Z1827,(R u52 Z2653 52)⟩,⟨⟨(R Z631 u69 69),Z3988,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1379 27),Z2064,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4079,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1496,(R u112 Z2260 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4103,Z873,Z873⟩,Z1526,Z2307⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3773,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1060 6),Z1704,(R u112 Z2481 112)⟩,⟨⟨(R Z526 u91 91),(R Z3932 u120 120),(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1249 121),Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4010,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2117,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z903 27),Z4123,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 Z1550 63),Z2348⟩,⟨⟨(R u65 Z403 65),Z3854,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1102 70),Z1743,Z2548⟩,⟨⟨Z564,Z3954,Z564,Z564⟩,Z1296,(R u70 Z1944 70),Z2797⟩,⟨⟨(R u71 Z717 71),Z4030,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),(R Z2168 u122 122),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3614,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z955 52),Z4150,(R u52 Z955 52),(R u52 Z955 52)⟩,(R Z1613 u64 64),(R u112 Z2371 112)⟩,⟨⟨Z443,Z3895,Z443,Z443⟩,(R u71 Z1144 71),Z1784,Z2639⟩,⟨⟨(R Z604 u5 5),(R Z3972 u120 120),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1334 27),(R u71 Z1997 71),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u112 Z769 112),Z4051,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1481,(R Z2221 u123 123),Z3353⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3713,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1002 u116 116),(R u1 Z1644 1),Z2419⟩,⟨⟨Z474,Z3914,Z474,Z474⟩,Z1184,Z1836,(R u52 Z2657 52)⟩,⟨⟨(R u6 Z638 6),Z3992,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1383 27),(R u57 Z2074 57),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z4084,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,Z2264,Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3508,Z35,Z35⟩,⟨Z880,(R Z4108 u53 53),Z880,Z880⟩,Z1531,Z2315⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3816,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1720,(R u112 Z2485 112)⟩,⟨⟨Z548,Z3936,Z548,Z548⟩,(R u121 Z1261 121),(R Z1901 u69 69),Z2753⟩,⟨⟨Z686,Z4016,Z686,Z686⟩,Z1419,(R (R Z2140 u44 44) u58 58),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,(R Z4128 u120 120),Z921,Z921⟩,Z1563,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z411 65),Z3861,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1113 7),Z1748,(R Z2566 u58 58)⟩,⟨⟨Z570,Z3958,Z570,Z570⟩,Z1303,(R u70 Z1950 70),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z726 71),Z4036,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R (R Z2191 u44 44) u59 59),Z3320⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z4155,Z972,Z972⟩,Z1618,Z2382⟩,⟨⟨Z453,Z3900,Z453,Z453⟩,(R u71 Z1152 71),Z1795,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z612,Z3976,Z612,Z612⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2003 71),(R u52 Z2866 52)⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,Z1486,Z2252,Z3376⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3719,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1029 u5 5) u53 53),(R u1 Z1656 1),(R u112 Z2464 112)⟩,⟨⟨Z481,Z3918,Z481,Z481⟩,(R Z1212 u120 120),(R Z1849 u116 116),(R u52 Z2661 52)⟩,⟨⟨(R u6 Z647 6),Z3996,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R u57 Z2081 57),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u65 Z830 65),Z4088,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,(R u112 Z2268 112),Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
