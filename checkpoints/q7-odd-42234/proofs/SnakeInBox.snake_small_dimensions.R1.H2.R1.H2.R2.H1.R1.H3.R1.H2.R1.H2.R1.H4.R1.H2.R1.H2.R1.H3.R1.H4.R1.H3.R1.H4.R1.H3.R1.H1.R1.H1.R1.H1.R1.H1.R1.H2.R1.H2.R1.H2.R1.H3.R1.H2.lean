import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (lf 58827026571307) (lf 6375989319) (lf 139104127639757)) (node (node (lf 1695879) (lf 1187975) (lf 1695879) (lf 1695879)) (lf 132503030849709) (lf 1761367) (lf 811091)) (node (node (lf 119307817394325) (lf 15302066276) (lf 119307817394325) (lf 119307817394325)) (lf 103916399665309) (lf 8523604055) (lf 141304358969585)) (node (node (lf 8191210140627843104918) (lf 128657491050586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1026937276495052932) (lf 6644359207) (lf 3522875))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (lf 837765199746654370) (lf 7583965263) (lf 7584211051)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 9076798001593970114710) (lf 141303956299993)) (node (node (lf 10404368998033204142098) (lf 16912810108) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341871) (lf 1144036915530088654) (lf 3449251)) (node (node (lf 87650737709102135901454371) (lf 139654083887216) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1477224663142154308) (lf 61030211084363) (lf 3244363))) (node (node (node (lf 1188959098322862084) (lf 1089553) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11611234469) (lf 5839151123) (lf 140203907735759)) (node (node (lf 14161240211) (lf 1376401) (lf 14161240211) (lf 14161240211)) (lf 1396149972701069334) (lf 122610379350227) (lf 141304224653501)) (node (node (lf 1946378261) (lf 119859250413626) (lf 1946378261) (lf 1946378261)) (lf 401441) (lf 811075) (lf 3293455)) (node (lf 99517413499043) (lf 129207314784459) (lf 1071986469458690218) (lf 3490135))) (node (node (node (lf 1679493) (lf 14630469637) (lf 1679493) (lf 1679493)) (lf 11879702699) (lf 186922681647124) (lf 132507192107185)) (node (node (lf 7822230218758660702340) (lf 15704662122) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015911211163) (lf 121510733455517) (lf 141304358953183)) (node (node (lf 8117414157133615939732) (lf 117661971955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1613893) (lf 13134568224772871192612) (lf 3195173)) (node (lf 92370185240710) (lf 14832738507) (lf 62129722662957) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 10994520702001000833058) (lf 14966989007) (lf 132507057823917)) (node (node (lf 927837191354318982) (lf 1376391) (lf 927837191354318982) (lf 927837191354318982)) (lf 1080961229026328720) (lf 1540278906820018198) (lf 2023651)) (node (node (lf 7969714099905612644488) (lf 16912679036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905971885) (lf 52232909938767) (lf 141304291852528)) (node (node (lf 88521357631641) (lf 139652607492186) (lf 88521357631641) (lf 88521357631641)) (lf 47833655337027) (lf 196819963920422) (lf 3178821))) (node (node (node (lf 1351813) (lf 3539325) (lf 1351813) (lf 1351813)) (lf 1053944579064422562) (lf 7583965257) (lf 7584211023)) (node (node (lf 3422740499) (lf 15704580202) (lf 3422740499) (lf 3422740499)) (lf 99517816152213) (lf 136903762026649) (lf 140754200477928)) (node (node (lf 120407060603027) (lf 14228553812) (lf 120407060603027) (lf 120407060603027)) (lf 69823216705567) (lf 1144036915261587614) (lf 3383707)) (node (lf 11476983971) (lf 1477224663142137864) (lf 13355938164705535475754) (lf 3211601))) (node (node (node (lf 368657) (lf 1376261) (lf 368657) (lf 368657)) (lf 12685025453) (lf 14698586323) (lf 1144046262788374734)) (node (node (lf 1243008891726479364) (lf 12483436602) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11584834534455804051482) (lf 121510733439131) (lf 140754468831420)) (node (node (lf 4093878293) (lf 16644522042) (lf 4093878293) (lf 4093878293)) (lf 5033730115) (lf 15772459235) (lf 3227925)) (node (lf 125905692598437) (lf 129207314768067) (lf 1941613) (lf 3490139))) (node (node (node (lf 918828892453732484) (lf 15704563818) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 119311307530437) (lf 132507057856721)) (node (node (lf 5838659603) (lf 2031761) (lf 5838659603) (lf 5838659603)) (lf 855787295844155546) (lf 139103053717661) (lf 141304358756543)) (node (node (lf 6375596059) (lf 131955623329876) (lf 6375596059) (lf 6375596059)) (lf 46734412161093) (lf 130307497681093) (lf 3162411)) (node (lf 128104984289447) (lf 15906513101) (lf 68726792429613) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 16040714443) (lf 139104127590573)) (node (node (lf 401425) (lf 12483354682) (lf 401425) (lf 401425)) (lf 417827) (lf 135804653084887) (lf 1859763)) (node (node (lf 972865490711117960) (lf 1376328) (lf 972865490711117960) (lf 972865490711117960)) (lf 1135011022429913244) (lf 69825364418591) (lf 3195139)) (node (node (lf 1335331) (lf 138553766936676) (lf 1335331) (lf 1335331)) (lf 5839052867) (lf 136904835899561) (lf 3342663))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (lf 4094009387) (lf 131955422757008) (lf 7449960495)) (node (node (lf 10134659219) (lf 2031751) (lf 10134659219) (lf 10134659219)) (lf 99517749035156) (lf 136354006204568) (lf 2072701)) (node (node (lf 120409073901723) (lf 15704948842) (lf 120409073901723) (lf 120409073901723)) (lf 105015844126878) (lf 193520355377184) (lf 3195149)) (node (lf 15235113123) (lf 58829979607107) (lf 131407546245291) (lf 3391829))) (node (node (node (lf 630813) (lf 12482723845) (lf 630813) (lf 630813)) (lf 15906349229) (lf 14430134467) (lf 1144045712696787118)) (node (node (lf 117108525670547) (lf 14228267092) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559987) (lf 122610245001371) (lf 69826438225983)) (node (node (lf 12684861595) (lf 14362001480) (lf 12684861595) (lf 12684861595)) (lf 14161584323) (lf 15772442787) (lf 3162395)) (node (lf 8412490009117514285188) (lf 5436448843) (lf 62129722712109) (lf 3440993))) (node (node (node (lf 385055) (lf 2031749) (lf 385055) (lf 385055)) (lf 16040452263) (lf 121510599237781) (lf 141303419314353)) (node (node (lf 118207768879251) (lf 17046839422) (lf 118207768879251) (lf 118207768879251)) (lf 4094124077) (lf 1135028616763637916) (lf 140203773386943)) (node (node (lf 12819112095) (lf 119861129461846) (lf 12819112095) (lf 12819112095)) (lf 97926090784102505085681668) (lf 128108474179749) (lf 3178801)) (node (lf 128104984289417) (lf 8707854109071898132676) (lf 110016824881924623227781164) (lf 3391851)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 8781650092566125297862) (lf 9298240007368015970476)) (node (node (lf 1450129) (lf 14228185172) (lf 1450129) (lf 1450129)) (lf 12550840499) (lf 8191327264458147414166) (lf 16712130775)) (node (node (lf 50031738724379) (lf 15302197348) (lf 50031738724379) (lf 50031738724379)) (lf 516155) (lf 140202699612367) (lf 3293443)) (node (node (lf 2886000675) (lf 138554169589866) (lf 2886000675) (lf 2886000675)) (lf 113263053914246) (lf 131957033566376) (lf 3457353))) (node (node (node (lf 1237127) (lf 1105925) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 5704933443) (lf 8523735087)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 417815) (lf 1558297154224275482) (lf 208915598770236)) (node (node (lf 981886983952629915) (lf 17047126142) (lf 981886983952629915) (lf 981886983952629915)) (lf 139650795946142) (lf 827491) (lf 3162383)) (node (lf 1315075282931302404) (lf 120410416455883) (lf 131407411962027) (lf 3359063))) (node (node (node (lf 1417361) (lf 14227767301) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 8043744303020015894674) (lf 1657386792661942320)) (node (node (lf 117110136316053) (lf 14630920282) (lf 117110136316053) (lf 117110136316053)) (lf 103916399648923) (lf 990912328639266970) (lf 1720444884026638398)) (node (node (lf 14832378013) (lf 16107044936) (lf 14832378013) (lf 14832378013)) (lf 15235342531) (lf 55531981545509) (lf 3490077)) (node (lf 3154436131) (lf 7315529805) (lf 68726792478797) (lf 3375461))) (node (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 7583703087) (lf 990910679573217428) (lf 8892402629997261095088)) (node (node (lf 963853893275631750) (lf 1245256) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860061) (lf 6376087631) (lf 1153061708313116862)) (node (node (lf 14966579355) (lf 16644751446) (lf 14966579355) (lf 14966579355)) (lf 125908377182403) (lf 1044961022799544484) (lf 3522871)) (node (lf 1044928033423917192) (lf 6376005711) (lf 132507057873069) (lf 3342701))))) (node (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (lf 58827831877675) (lf 7449731143) (lf 139104127639725)) (node (node (lf 1433759) (lf 1245191) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 52232641372183) (lf 811059)) (node (node (lf 119307280490633) (lf 15704719466) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021045) (lf 6376054815) (lf 141304224751857)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 8412670172895966150788) (lf 196819964149830) (lf 3350935))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (lf 1053937981860438178) (lf 5436448841) (lf 69826572574827)) (node (node (lf 3422724115) (lf 15301640199) (lf 3422724115) (lf 3422724115)) (lf 837768498751226002) (lf 136903762043093) (lf 136905775456473)) (node (node (lf 102815008792731) (lf 17047027838) (lf 102815008792731) (lf 102815008792731)) (lf 8523341855) (lf 1004422578034032798) (lf 3482023)) (node (node (lf 11476967587) (lf 16913465468) (lf 11476967587) (lf 11476967587)) (lf 12101424440460528091144) (lf 59930565173323) (lf 3260747))) (node (node (node (lf 684626317392527492) (lf 1187973) (lf 684626317392527492) (lf 684626317392527492)) (lf 12684992683) (lf 6107586627) (lf 140203907735727)) (node (node (lf 7748434236364146507923) (lf 1474577) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 122610379350219) (lf 141304224522429)) (node (node (lf 4093878299) (lf 125356808634426) (lf 4093878299) (lf 4093878299)) (lf 1441185969645944864) (lf 811043) (lf 3326223)) (node (lf 125905692565667) (lf 120410416439491) (lf 1071986469458493610) (lf 3359067))) (node (node (node (lf 1417373) (lf 14630821978) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 1531270608053633044) (lf 141303419363561)) (node (node (lf 7822230220957683957892) (lf 16107044881) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 102816351084699) (lf 139103053766861) (lf 141304358953151)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 46734143692867) (lf 1603340847750348836) (lf 3227941)) (node (lf 95668787273862) (lf 15906480331) (lf 68727060930637) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 10994736874783114616866) (lf 16040730831) (lf 139104396091597)) (node (node (lf 1187857) (lf 1474567) (lf 1187857) (lf 1187857)) (lf 1080961229026295952) (lf 1540282755446259734) (lf 2023635)) (node (node (lf 972865490711134356) (lf 17046896766) (lf 972865490711134356) (lf 972865490711134356)) (lf 139100905971869) (lf 69825364451415) (lf 141304157634800)) (node (node (lf 88521290514576) (lf 128658162139236) (lf 88521290514576) (lf 88521290514576)) (lf 4899528771) (lf 1612349146315407398) (lf 3342661))) (node (node (node (lf 1613957) (lf 3359103) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 101553901283135817486237712) (lf 7584210991)) (node (node (lf 3422773267) (lf 16107044871) (lf 3422773267) (lf 3422773267)) (lf 103915996881045) (lf 136354006221012) (lf 140754200477912)) (node (node (lf 120409073885339) (lf 14362771542) (lf 120409073885339) (lf 120409073885339)) (lf 8523341855) (lf 6376005665) (lf 3178761)) (node (lf 12013854883) (lf 1663051) (lf 13355938164155175485482) (lf 3244369))) (node (node (node (lf 630801) (lf 1376389) (lf 630801) (lf 630801)) (lf 15906250925) (lf 14295916739) (lf 1144046262788374702)) (node (node (lf 99516071190675) (lf 589841) (lf 99516071190675) (lf 99516071190675)) (lf 11584834534455803985946) (lf 121510733373595) (lf 140754468700348)) (node (node (lf 10478020867438799962132) (lf 138550948364346) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 5033746499) (lf 15369789635) (lf 3277077)) (node (lf 125906229469349) (lf 981897982156300482) (lf 62129722712165) (lf 3318163))) (node (node (node (lf 253969) (lf 16107044869) (lf 253969) (lf 253969)) (lf 12819226795) (lf 121510330785989) (lf 141303419347153)) (node (node (lf 5838725143) (lf 16912449553) (lf 5838725143) (lf 5838725143)) (lf 846779546229620890) (lf 1135028616763703500) (lf 140204310388959)) (node (node (lf 6375858207) (lf 16644735060) (lf 6375858207) (lf 6375858207)) (lf 55530505183301) (lf 125909316706469) (lf 3195179)) (node (lf 128104447402121) (lf 14832738501) (lf 110016382146554406048989228) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 14966972615) (lf 9298240007368016167116)) (node (node (lf 663569) (lf 589831) (lf 663569) (lf 663569)) (lf 417811) (lf 122610110881943) (lf 1728691)) (node (node (lf 1269787) (lf 14228455508) (lf 1269787) (lf 1269787)) (lf 1135011022429847708) (lf 122610245099727) (lf 3219847)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (lf 5839118407) (lf 136905372803241) (lf 3375433))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (lf 7315234859) (lf 1728595) (lf 69826438324303)) (node (node (lf 10403094675) (lf 16912449543) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 1794139) (lf 25502392428)) (node (node (lf 120409073868947) (lf 16107602032) (lf 120409073868947) (lf 120409073868947)) (lf 139650796044462) (lf 193520355377184) (lf 3244301)) (node (lf 8338730055520019054755) (lf 12175256455500821782594) (lf 130307900334251) (lf 3424597))) (node (node (node (lf 630829) (lf 12483338298) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 14430134419) (lf 1974385)) (node (node (lf 117110136283283) (lf 14362001425) (lf 117110136283283) (lf 117110136283283)) (lf 105016045559979) (lf 999920078253867210) (lf 210015244632158)) (node (node (lf 14832345243) (lf 14630469704) (lf 14832345243) (lf 14832345243)) (lf 15235326147) (lf 1053967672365564066) (lf 3195163)) (node (lf 8412526037914533249156) (lf 5167996997) (lf 68726792478821) (lf 3473761))) (node (node (node (lf 647199) (lf 16912449541) (lf 647199) (lf 647199)) (lf 16040583343) (lf 119311307415701) (lf 132506789224625)) (node (node (lf 118208171548823) (lf 1376408) (lf 118208171548823) (lf 118208171548823)) (lf 4094124061) (lf 1135028616360984732) (lf 1153061708850118878)) (node (node (lf 14966595743) (lf 125358687682646) (lf 14966595743) (lf 14966595743)) (lf 97926681079912863791333380) (lf 130307497435301) (lf 3211569)) (node (lf 792726454291169416) (lf 1695823) (lf 132507057873125) (lf 3441003)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 129204361715875) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 1712273) (lf 14362001415) (lf 1712273) (lf 1712273)) (lf 12148170915) (lf 9076798002144061571222) (lf 17114783959)) (node (node (lf 50031738740763) (lf 15704850538) (lf 50031738740763) (lf 50031738740763)) (lf 4228341791) (lf 140202699612319) (lf 3326211)) (node (node (lf 3422871587) (lf 139653681234026) (lf 3422871587) (lf 3422871587)) (lf 117661100425350) (lf 136355080077480) (lf 3490121))) (node (node (node (lf 1368199) (lf 1089543) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 5704933395) (lf 140203907735787)) (node (node (lf 12013723795) (lf 1245201) (lf 12013723795) (lf 12013723795)) (lf 319511) (lf 1558297154224209946) (lf 208915598770236)) (node (node (lf 981886983818403986) (lf 12482838586) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358193) (lf 7181475939) (lf 3211535)) (node (lf 95119098552483) (lf 129206509478091) (lf 131407411765419) (lf 3408215))) (node (node (node (lf 1679505) (lf 14228168788) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 117110136348821) (lf 15301640209) (lf 117110136348821) (lf 117110136348821)) (lf 103916399583387) (lf 999919527894007962) (lf 1720444884026638398)) (node (node (lf 12684861589) (lf 2031688) (lf 12684861589) (lf 12684861589)) (lf 14161633475) (lf 1603340847750594628) (lf 3424547)) (node (lf 319523) (lf 7315497029) (lf 68726792478765) (lf 3391845))) (node (node (node (lf 1695889) (lf 139271) (lf 1695889) (lf 1695889)) (lf 7583703085) (lf 972894631594852500) (lf 9445818464107209818288)) (node (node (lf 963857191877664902) (lf 14228324436) (lf 963857191877664902) (lf 963857191877664902)) (lf 8389107757) (lf 8523604059) (lf 1148553160883421374)) (node (node (lf 12819095703) (lf 138552827412566) (lf 12819095703) (lf 12819095703)) (lf 125908377247941) (lf 1062975421309026468) (lf 3359035)) (node (lf 1044931881915957384) (lf 7449747535) (lf 139104127639781) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 7449862223) (lf 139104396091621)) (node (node (lf 1695903) (lf 1245319) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 1540282755446358086) (lf 679987)) (node (node (lf 119307817394313) (lf 16107372656) (lf 119307817394313) (lf 119307817394313)) (lf 139100906021037) (lf 8523604047) (lf 141304291885304)) (node (node (lf 270367) (lf 16644784218) (lf 270367) (lf 270367)) (lf 1026937276964839556) (lf 196819964149798) (lf 3522881))) (node (node (node (lf 1122437) (lf 3473789) (lf 1122437) (lf 1122437)) (lf 1053944579064430763) (lf 62127843418185) (lf 62129856929839)) (node (node (lf 5570207763) (lf 15301927012) (lf 5570207763) (lf 5570207763)) (lf 103915996995749) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 120407194837147) (lf 12483723322) (lf 120407194837147) (lf 120407194837147)) (lf 8523341883) (lf 1144036915530088606) (lf 3514795)) (node (node (lf 12013838499) (lf 17047683198) (lf 12013838499) (lf 12013838499)) (lf 1477220814650114056) (lf 59930564976683) (lf 3342667))) (node (node (node (lf 756683911430455428) (lf 1245189) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218155) (lf 6107586579) (lf 140203773485263)) (node (node (lf 1220629) (lf 1474705) (lf 1220629) (lf 1220629)) (lf 94902964506261946789871642) (lf 122610379350171) (lf 139104127525053)) (node (node (lf 2214830101) (lf 128655343566906) (lf 2214830101) (lf 2214830101)) (lf 1597507) (lf 7181459523) (lf 3522835)) (node (lf 125906229436579) (lf 129206509461699) (lf 1062978719843958954) (lf 3391835))) (node (node (node (lf 1679517) (lf 15301640197) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 1531270608053633044) (lf 132507192074417)) (node (node (lf 7822230220957885309060) (lf 16107315312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855787295844221098) (lf 139103053766813) (lf 141304358887647)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (lf 55530236715075) (lf 128108474425541) (lf 3309861)) (node (lf 95668720124038) (lf 14027432133) (lf 68727060930605) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 10994736881380318609451) (lf 13893198023) (lf 139104396091565)) (node (node (lf 139273) (lf 1474695) (lf 139273) (lf 139273)) (lf 1466419) (lf 12617996332616565440534) (lf 2023603)) (node (node (lf 972861642219094152) (lf 1474728) (lf 972861642219094152) (lf 972861642219094152)) (lf 851282596235411612) (lf 69825364451407) (lf 3162371)) (node (node (lf 88521290481808) (lf 131956697071716) (lf 88521290481808) (lf 88521290481808)) (lf 5302198343) (lf 136905372803301) (lf 3162439))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 114912791199888) (lf 8523735147)) (node (node (lf 5570256915) (lf 16107233392) (lf 5570256915) (lf 5570256915)) (lf 103366241173668) (lf 119311374647448) (lf 136905708339416)) (node (node (lf 102815008776339) (lf 14631207002) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866543) (lf 23623090256) (lf 3227913)) (node (lf 15235080355) (lf 58829979623499) (lf 131407546245347) (lf 3342673))) (node (node (node (lf 368645) (lf 1474565) (lf 368645) (lf 368645)) (lf 12684992677) (lf 14295916691) (lf 1080995317913600174)) (node (node (lf 117108257235091) (lf 1187912) (lf 117108257235091) (lf 117108257235091)) (lf 11584825526706189451290) (lf 122610245066955) (lf 139104060407996)) (node (node (lf 10805813403) (lf 139650460008506) (lf 10805813403) (lf 10805813403)) (lf 13356277955) (lf 15369789603) (lf 3326229)) (node (lf 125906229502117) (lf 1053955576194228418) (lf 68727060930667) (lf 3375457))) (node (node (node (lf 385041) (lf 16107217008) (lf 385041) (lf 385041)) (lf 16040452267) (lf 121510330785941) (lf 141303419347121)) (node (node (lf 10256777031044682629126) (lf 16912621692) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 855786745484361882) (lf 995415378645057692) (lf 140204310388927)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 130307766132933) (lf 3244331)) (node (lf 97318121808009) (lf 15906480325) (lf 110016824881924623630434348) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 16040714439) (lf 9298240007368016167084)) (node (node (lf 1187977) (lf 1105992) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 135804653068439) (lf 135255098540210)) (node (node (lf 32437673631771) (lf 14362673238) (lf 32437673631771) (lf 32437673631771)) (lf 1135011022027194524) (lf 140202699612375) (lf 3227907)) (node (node (lf 2885984291) (lf 131957099724906) (lf 2885984291) (lf 2885984291)) (lf 98530627489893313900199942) (lf 136355549880548) (lf 3408201))) (node (node (node (lf 581639) (lf 3506559) (lf 581639) (lf 581639)) (lf 3288703013) (lf 5839167571) (lf 69826438324271)) (node (node (lf 12013707411) (lf 16912539772) (lf 12013707411) (lf 12013707411)) (lf 103366241058964) (lf 50033349713947) (lf 208915598770236)) (node (node (lf 837756402579759250) (lf 2031796) (lf 837756402579759250) (lf 837756402579759250)) (lf 139650796044446) (lf 23622975520) (lf 3260685)) (node (lf 1351717) (lf 12175328513094859710530) (lf 130307900137643) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 589829) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 14698569923) (lf 1657386792662171728)) (node (node (lf 99516339658901) (lf 14362484822) (lf 99516339658901) (lf 99516339658901)) (lf 105016045559963) (lf 999920078253867162) (lf 210015244632126)) (node (node (lf 10805813397) (lf 15301640264) (lf 10805813397) (lf 10805813397)) (lf 13624729795) (lf 1876069) (lf 3244315)) (node (lf 8412526040113556504708) (lf 7315497035) (lf 59930565189709) (lf 3490145))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 118208171532435) (lf 1474712) (lf 118208171532435) (lf 118208171532435)) (lf 8389107771) (lf 1826911) (lf 1153061708850118846)) (node (node (lf 10671579287) (lf 128657222615126) (lf 10671579287) (lf 10671579287)) (lf 117111747289283) (lf 1062977070778040516) (lf 3309873)) (node (lf 1044931881915957412) (lf 5436465227) (lf 139104396091627) (lf 3457387)))) (node (node (node (node (lf 73733) (lf 3375485) (lf 73733) (lf 73733)) (lf 129205167055019) (lf 5436465225) (lf 9298240007367613317292)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 9076770979996205891734) (lf 139654621749462)) (node (node (lf 50031738707987) (lf 16107503728) (lf 50031738707987) (lf 50031738707987)) (lf 8523341883) (lf 140202699579599) (lf 3350935)) (node (node (lf 3422904355) (lf 16644964464) (lf 3422904355) (lf 3422904355)) (lf 117661570228358) (lf 136355549880488) (lf 3162443))) (node (node (node (lf 1630343) (lf 1106053) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 6107619411) (lf 132507192090831)) (node (node (lf 14161207443) (lf 1245329) (lf 14161207443) (lf 14161207443)) (lf 3422871575) (lf 1558295504352788506) (lf 208915598770236)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 4228259873) (lf 6778806307) (lf 3244303)) (node (lf 99517145063587) (lf 120410282221763) (lf 129207851638955) (lf 3424599))) (node (node (node (lf 1286277) (lf 14362001413) (lf 1286277) (lf 1286277)) (lf 3154468903) (lf 186922681647172) (lf 132507192107241)) (node (node (lf 6641530511650192507012) (lf 15302008932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015911276715) (lf 121510733455565) (lf 1720444884026638398)) (node (node (lf 14832345237) (lf 16912449608) (lf 14832345237) (lf 14832345237)) (lf 15235375299) (lf 1603340847750594596) (lf 3522851)) (node (lf 385063) (lf 14027432139) (lf 68727060930661) (lf 3424613))) (node (node (node (lf 1302663) (lf 1187847) (lf 1302663) (lf 1302663)) (lf 11216124826914795126800) (lf 990909030104334484) (lf 9445818464106941382832)) (node (node (lf 963857191810515078) (lf 14362542166) (lf 963857191810515078) (lf 963857191810515078)) (lf 8389107741) (lf 6376087583) (lf 141304359002361)) (node (node (lf 14966579351) (lf 139652339056726) (lf 14966579351) (lf 14966579351)) (lf 954875284410613892) (lf 1062977070777794724) (lf 3391803)) (node (lf 1044931881915941000) (lf 5302214727) (lf 130307900350669) (lf 3375473))))) (node (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (lf 58827831861283) (lf 14027448523) (lf 132507057823949)) (node (node (lf 1695919) (lf 1376263) (lf 1695919) (lf 1695919)) (lf 797232803100295312) (lf 1540282755446358038) (lf 203416228479026)) (node (node (lf 720660063086346376) (lf 2031768) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 8523603999) (lf 141304291885296)) (node (node (lf 270365) (lf 138553095848026) (lf 270365) (lf 270365)) (lf 1630279) (lf 196819158614054) (lf 3547567))) (node (node (node (lf 1220741) (lf 3506557) (lf 1220741) (lf 1220741)) (lf 1053944578930204834) (lf 7583965261) (lf 8523751535)) (node (node (lf 1812127763) (lf 15704342535) (lf 1812127763) (lf 1812127763)) (lf 103915996995733) (lf 136903762043033) (lf 1153058410315186392)) (node (node (lf 102814874558611) (lf 1474632) (lf 102814874558611) (lf 102814874558611)) (lf 69823216705583) (lf 1144036915530023070) (lf 3547567)) (node (node (lf 15235063971) (lf 139654889193596) (lf 15235063971) (lf 15235063971)) (lf 1477224663142154248) (lf 13355938164705535475786) (lf 3178833))) (node (node (node (lf 237585) (lf 1245317) (lf 237585) (lf 237585)) (lf 11879686309) (lf 14430150867) (lf 140203773485231)) (node (node (lf 46731190509587) (lf 12482723857) (lf 46731190509587) (lf 46731190509587)) (lf 11584834534455804051498) (lf 121510733439179) (lf 140754468831452)) (node (node (lf 4093911069) (lf 131953878499386) (lf 4093911069) (lf 4093911069)) (lf 4765294659) (lf 7181459491) (lf 3178773)) (node (lf 99517413531813) (lf 129207314800843) (lf 1071985919098699946) (lf 3440987))) (node (node (node (lf 1679533) (lf 15301910628) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 186922681532436) (lf 141303419347177)) (node (node (lf 1237015) (lf 2031633) (lf 1237015) (lf 1237015)) (lf 855787295844221082) (lf 139103053717709) (lf 141304358887615)) (node (node (lf 2080595991) (lf 128657088397396) (lf 2080595991) (lf 2080595991)) (lf 55531042021443) (lf 128108474425509) (lf 3326245)) (node (lf 128104447402149) (lf 14832771277) (lf 68726792429645) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (lf 102816082665643) (lf 14966972619) (lf 139104127590605)) (node (node (lf 270353) (lf 12482723847) (lf 270353) (lf 270353)) (lf 483379) (lf 122610110881991) (lf 1859795)) (node (node (lf 972865490711134344) (lf 12483625018) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135011022429913260) (lf 69825364418639) (lf 3187075)) (node (node (lf 88521156264080) (lf 16644866148) (lf 88521156264080) (lf 88521156264080)) (lf 5839069255) (lf 132506789388457) (lf 3211591))) (node (node (node (lf 73735) (lf 3408255) (lf 73735) (lf 73735)) (lf 3020251173) (lf 131955422773392) (lf 7449960527)) (node (node (lf 82814444134824463330082835) (lf 2031623) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366241173652) (lf 136354006220952) (lf 140754200363224)) (node (node (lf 120407194820755) (lf 15302295652) (lf 120407194820755) (lf 120407194820755)) (lf 140200551866527) (lf 23623090208) (lf 3178765)) (node (lf 12013887651) (lf 58829979639883) (lf 131407546245323) (lf 3375445))) (node (node (node (lf 368669) (lf 1474693) (lf 368669) (lf 368669)) (lf 15906218149) (lf 14698602707) (lf 1144046262788145326)) (node (node (lf 99516339626131) (lf 14227767313) (lf 99516339626131) (lf 99516339626131)) (lf 11584834533905444192282) (lf 122610245066907) (lf 2089087)) (node (node (lf 10537361557) (lf 14227767368) (lf 10537361557) (lf 10537361557)) (lf 13624713411) (lf 15772442819) (lf 3227927)) (node (lf 6641602578041397330052) (lf 1679437) (lf 62129722712141) (lf 3408225))) (node (node (node (lf 647185) (lf 2031621) (lf 647185) (lf 647185)) (lf 12819226791) (lf 121510599237829) (lf 141303419314385)) (node (node (lf 87421443301523) (lf 17046683665) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 1135028616763703452) (lf 140204310257855)) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (lf 55531042086981) (lf 130307766132901) (lf 3326251)) (node (lf 128104447385737) (lf 15906611405) (lf 110016824868412175078228012) (lf 3359083)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 16040845519) (lf 8855504637150434525356)) (node (node (lf 1319057) (lf 14227767303) (lf 1319057) (lf 1319057)) (lf 3959840787) (lf 9076798002144061571270) (lf 17114800375)) (node (node (lf 32437539397651) (lf 14631108698) (lf 32437539397651) (lf 32437539397651)) (lf 1564735) (lf 122610245099679) (lf 3260675)) (node (node (lf 3422855203) (lf 16644915306) (lf 3422855203) (lf 3422855203)) (lf 118211393151171) (lf 1117024664621449384) (lf 3424585))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 6107603027) (lf 8523735119)) (node (node (lf 14161191059) (lf 17046683655) (lf 14161191059) (lf 14161191059)) (lf 417831) (lf 1558297154224275530) (lf 25502392380)) (node (node (lf 981871590655615122) (lf 16912908412) (lf 981871590655615122) (lf 981871590655615122)) (lf 1144019321196232862) (lf 1859683) (lf 3326221)) (node (lf 55528357404707) (lf 113813212455107) (lf 131407411962059) (lf 3490133))) (node (node (node (lf 1286289) (lf 1089608) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 14698569875) (lf 1657386792662171696)) (node (node (lf 117108525703317) (lf 14630469649) (lf 117108525703317) (lf 117108525703317)) (lf 103916399648939) (lf 999920078253801626) (lf 210015244501054)) (node (node (lf 12684894365) (lf 15704342600) (lf 12684894365) (lf 12684894365)) (lf 14161600707) (lf 59930162520133) (lf 3277083)) (node (lf 1368103) (lf 5436448837) (lf 59930565189677) (lf 3514795))) (node (node (node (lf 1302673) (lf 17046683653) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 990910679573217476) (lf 9445818464107210014896)) (node (node (lf 711652314142883974) (lf 12483493946) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860077) (lf 6376087639) (lf 1153061708849987774)) (node (node (lf 12819095707) (lf 131955757547606) (lf 12819095707) (lf 12819095707)) (lf 125907840311491) (lf 1062977070778040484) (lf 3424567)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 132507057873101) (lf 3178861)))) (node (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (lf 129205167022243) (lf 62127843434569) (lf 1957999)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 9076798002144061472918) (lf 141303956300009)) (node (node (lf 10404224882845128286226) (lf 2031784) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1040447) (lf 140202699579551) (lf 3416479)) (node (node (lf 6644129827) (lf 138554572243056) (lf 6644129827) (lf 6644129827)) (lf 44535120453701) (lf 1925227) (lf 3195211))) (node (node (node (lf 1122313) (lf 1187845) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 5839151171) (lf 132507192090799)) (node (node (lf 12013756563) (lf 1376273) (lf 12013756563) (lf 12013756563)) (lf 4228177943) (lf 12765570287405265141786) (lf 141304224653533)) (node (node (lf 2214830107) (lf 117660227125306) (lf 2214830107) (lf 2214830107)) (lf 4094042145) (lf 876643) (lf 3260687)) (node (lf 125905424130211) (lf 129206375243971) (lf 1071986469458690250) (lf 3473751))) (node (node (node (lf 1417349) (lf 14362386518) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 1531270608053633044) (lf 141303419363565)) (node (node (lf 7822122132367603810436) (lf 15704342545) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015911276699) (lf 139103053766869) (lf 141304358953199)) (node (node (lf 14832607389) (lf 17046683720) (lf 14832607389) (lf 14832607389)) (lf 8338874188302428700867) (lf 1603336999258325028) (lf 3178789)) (node (lf 96218610196643) (lf 13758980293) (lf 62129722662989) (lf 3457381))) (node (node (node (lf 1433735) (lf 1105937) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 119307280507017) (lf 14630977626) (lf 119307280507017) (lf 119307280507017)) (lf 103916399665325) (lf 6376054863) (lf 141304359002353)) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (lf 1026932878448541828) (lf 7449894983) (lf 3440955)) (node (lf 1400875) (lf 6375989323) (lf 130307900350637) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c04c85c90b962c2a597c5d30d692cb638186c696570a3c3434b298d8e23b2593c53b164b172c2ad471190361c4258ec18713ab275403a4b1b91c214ec58d88e50b96188458e4b2389be148a590cac507412c763ed855b11d223341b688d1094623544e5c38f085219544e587fc963706d458e8b1a963f16ac2d483d507652c7604c809503fa1a944744b1b8136026458d85c90cfe164c4744b1b8fb6238429d855b119a0db44688b1991d22c5e25488bc962b10dc22e4b138ca219ea397c72f00a91c3e27a84fb0e1d2c461b6855a8e1f134c46c470d8e1e1c32587c38f09092c362e986b2961719fc4724b09904e296c2304b078a76174c582c36d1607156c4dec9bd0fb92c061b6855b15ff295422e4a73889e29ca263c69506b62bbc26386c695fb080c10384b9096e046408e83b1075a273257dc31d0db11e7640c879c86230d3c1ef8382861f0c44031830e95f3112426a4af78d961b242748a9495eb2074394882b13892bce05d80f695e30fa41f2857495df282c1e54aed87d60df2575c3eb07052ba601c803d09422272573c97d094625ba4efc4e513bd299e2528a668f3320143cc4a998b9215d24f1c24d00d1120e18f86d4857321bc15c8483109a1a5c43b869913c62172241c84509061aac011801d0952129c42c885510ba2a642314483908a1aa434c86970d5e120c42e4a598d660e8e526881c857321bc42682b90d321a7c1d142b9909a21bc15c8ae7057621242c8886510aa14e41c78aad15ae161a15cc85d10de213457386a501ce0ae4424859114b12b9e42286ad094e0e8e1d1885c95331ec43da871f0e461e543ef8a9907512b9631d8a1295c7208c3594ae18a022b7a54ccabf15312b7e18f86d695bb140454f8adb9482121256cc8170f792a8e4f68484946b20b43dc49e3908a0c7c54f8ad910561aac3948a351545120e43b831f15b10e8e4228023003a278c43b87010d2e21ac35684a910b2215423184290f621c7c3ca87cf0746120c29649e3908a0c7c56c86ad146a278a56cc4a913c7216423189e3153d28d6346883f0036036451a82af049a0ac256bca370fb12afe2c68abe95ab1f7c36a872310652b4e0e5858f0aed2b4629f8acf871e160a566c5490d292b2e069813301852b260e5858f0a9217cc2bb43fb87f20fea3a1c023003e119a38ec0750e3a1d0a563c4290a652a8e3d78aa2958b1f8c416879295871a442e04ac18a022a0a55fcaad10c92af63d888210f9d2aee27a86d695730d341cc4ab782660bb255ac60700d12ace52687d8956318dc3694a5794ae28c2557c5c90d692ab60118021148d2a563058a94955726ec3d94aa98c4e2a9e29c8582954b14e42c34aa388c62162550c5390c4e161254fc5010dad2a763698a9b949a1f3252fc6f514be1bda3dbc26f01111c963db86b70e4a209a4f1c9e310550fee1fd86d2953310a44354a9790421f6a54ac60d00d12a4e34c8a28952328fc36a4a8f8c5a162a3a8c8190ea12a3631386d4951705fc19c4a8985320b9a3a9c81b0ea52a1e2ee8a2e950b1ca44158a838c4e1b4a540c48508061b4a53fc72910561b5a53ec30305cd29ee155857a94f320ac39487fd0cad118e011801f08c529de1bd806888c710d42314a7585ea1ada539c51314e30f1c26d4a6f8c2201a2536c821103d29ae25186ac94d3128c3554a398046007c51c4a67888e1272532c71f0fc9296642a88650a722962531c4fb0dad29861e484da94bf147c321808894bb181433f4a5b8e4a1eda52cc023004200742af87d90fb61ca438f88090f2a1a1c1d28433070e127252bc46314ab1f7c40287b494a71e54528c8210f61293e31b86d4949b20b44154a4b8d220ab2524c5150941291e29c855e8ef71ca43bd4a458e4a1e6a521c5fb0d9129063de8a3f902e20c251ec53f0d0d28ee21e85090726121251cc43708c5117e22f8858946f20b43f14a358d1a1a2c23c847b055e057c519c3eb00d128c61b6855e945f14e42ae4a2d82be13c41f083ef0b8928ae21b868694170f845054a29888e128c24d4a2784ae0822512c34907a60ecc1b98a238f3a20643c44a218af215dc1f6860900d1287e2bc857707da0df250ac4151429287610f85c6943714ec2e585a8943314ec2e985a6942f20743f7c82d0fdd2856139808894271a5c38086f2942314ec2d54a0f84320bb2506c3e309b1282e1f186c694131a4c16c84d4940f083c1744a05865e0cb40444a038c82280637f86f293ff03ac07489c293fb20143f449fb900219524fcc0c508c127de34d832f0a3e1bea4fac2e702fe13524f9c13309a927c62ad89ef8e461f7a4f6c9e30f7127ae36486df0d2927a6173868d0de9279e34485be93cb11744f1c7290f5d27862bd85750b22073a4e5c7291395277e271806893bb0c1c4e449db853e0a8400c49d98b82171c12883e300d1275e34b86fd0ded275639d871380aa1c4c39849d38c421612386c70d000927462a783c90b89273e2a785510031273600280550e1a206439749cb8fc6160a4e4c6030c0201a24e3c3c70a32134a4e2c3250da9270e0ed81dd1383001403a871110361cea4dfc73b00e926f635989bb8e42208a4dcc353069e16fa4dbc45108a600624dac0d308f526ce0e2829d055200644d8c37908f526be0de82b0935b036423d49ab839615e24d4c0270166053c09a807700d1) (q (ReplayFast.packedGroup 6 0x15242e085bf0796005c1a7835b044215d44f0829906061a5434f86c8898f297403c807b180a2ffc4748bf7177a131c3274c0d93b60882263c05900ae01ec37e86970d921bdc58d830d05a60b4426385c497ef01e403d8bf697ff01e403d8bfe981710f427b8b8c98131a6c24b4c07853a1a52602c8e91807181404d80990e06163433f4c01888e125a5ffc5490c992ff61b0845c8e771a6c379473180ea1cec40d827b0e6201525fdc38f154d2fe6313838f15b61b4a5fbc5fb0c991166009801708b11cf639e80749633015c02d8b1909d92e3e27b843d171d2fd63e88bf3902e1ef45874bf1871e2fbe24287bf0fd320143f4858297db14d45f5c7d70fa92f9603b888101b2034c07b471f80b6015c38f84f096471734359471f96461b8c02d805709e6112438f8be50d291c7e59186e714ba1c7c50988e88e3f1a4402b805b09e611244768a5d1102016442188e50e161c7c4e7813309b616f4175831517c72fa445e4b43802a04cc5ab471f91c218842e686b3103e1c7c3ff8b429647297403d807900b6015c59188e90dfa1c0434b86fb09e213cc326844914ba2f8c1728be5853223125f1c881108616e42d88695177e276a50bca170b512efe34983c913a20b8c26d4bbd80f601e43264b2380b2015c3618b2305320c525d0c5dd0ab52c8e3618a5d00f6016c02b84f309e2112447487010d2e1bec34a8b23002a04cc26d82ed0b760f32591c07b00f2220442189cf0c9929765f188e516462efc5de84f500f601dc52e86e90a46131447688c517421f3c38f881f17c92fa604b809509522f3252eca5d11d22efc34b8be88f7306d42ae47298f721ca440e86b697d32c5c3554be78dd616fa5f1cbbf17c61c044744be594ea23245bd8a8897c729745df88e90d2e23042c98b170d4d2f8651a87cc97bb1f8c2e98bdc97bf1f8c5eec729103a1aca5edc8e10c7619ea5ecc71f103e1aca591cbbd14ba01ec03b8b2294d31a645344bd1946e20725decbbd177f2efc27a807b00ee149c2628bd097af19545eac82b17a720b43fe4bd191da2f3e478807900ee0ce456f882b0e52207435b82ef05ea231454488c8979b03640884bcb87461ada5e4c6b3178f0e8c3694bc58a5e2f0e35b8bc194da1f3a5dfca5d00f601dc26f8526977b015c02d851509e229745dc88e89777188429f8582943b154450e4bb98d361bf4534472390061c8c3e9852c96e30e1c5b84bad81a60aca5d2cb870d292dfe1ac839894bb016c02b8b7f14ba14542764a5d972a234427a8ba511ca2eb452e4bb3894e22f25d6cbb317592ede18f86da976b16e41764bb391d22ec62c988c0975f129c3554bad8bea026c04c867f0e0623a252ec8e111e229745ac4bab8136026433e86bf0cf1297604d809910561ca43ec88e90e062eac46e858d14b92eae2cf809b013201ec03c853b119a19441b68ba70cf51c863f3872110621b4a542cb9f150a1f325d2c8f109ea2e925d4c64f0b7d2e9e2e4855a974b189c5d1c6d310561ca43e68ba1919a2e7e214852c94cb29944054777902e1dda5cec8311737205c3f34b99906a296c22e4b978bea19425cac05b00ae13ca5bfc07b00ee2dfc2944b938e5220ac56f4b7f80b6015c2798b7f0d2e23a25c8c10709592e3e4728b8d871e10a42428b8b8f721ca43e6852c9713016442181a5039d2dfe27a8b7e90131ca44048686970f004c00a8552970b1eec410880a96ff23a437e8b7f17071aa45c0c59111812dfe46888d511ba2df646689ed886a0e3c1b6848513da11725bdc2ef0d6d2a8e5518b6096b71ee439487cd0a5d2c6e03c807716270c0c1984b0b8136026431d85f50cf51f6e470853b16361f6c585855d0fb21ca43f18b1301360264380867d0c3e2d3e2c18b4d871e2332585c5cb16162392589c8f111c21f6c58d853b0aaa026c04c807b00f214045ad88e5161615743ec872910562d3c04d809900b6016438186d30c36187c33c47db9636238429d87db11e214045ad88e516262d3446647db9636238429d87db11da174c5af4b7986da11723edcb1b11c214ec3ed88cd14622de23edc7d90e521f6c4668b6b086a2de658b88d08fbf10d422e47db8d4a01642aa805b0c2e1b1c47287db0e3e1f3c3ef88d109be233446c8b7788522dd627b852c8fbf1f7c39187b5086a2dce22e836d11992dc630f858296df188c3694b4d8aba1f6439487e316992db626f84d296b714ec2e58b5a9627238404d809900f601e42e48b0b0d4a2c4a5b5c38f0e021a5c470853b0f721f8c242858316d313d45b3c61f0de52c2e2e98b0b0e0623b25b1cb1b11c214ec06288bd16c6234447484a711aa233421a836d14ad2d962808b5896c712a44744b61886a11825afc9bd0ab92d7621486210ca92d6e3118b510da52d6631686d296af0f3426d4a63863a298a5aac6ff0d91292634d8a4896a71bfc36347858aa61a52393c7270f092d4641587290fb215725a7c6510cf92d361c78b4b8c5a160a5a4c623168f14043694b41886a2d1c2304b1b91c214ec0da8b1b0e3e1f944748b4111812d1e55586ba96571ca44048b2a968b26ec5974b438caa10a44664b41813202540f981fd03ae164c4e988e4937726ec3ee4b3f8852195259ec4290cb52cee316858496372c6c4604b39887a2c3a59bc36b0ab52cd617786ba966703142334b318a7617541b7855a9617) (ReplayFast.packedGroup 6 0x20aa608c39f0a5928ae2c689188f6326a434c8c030112147c0bd8a2b08a20e6424f84a70f6230442c6890098231c04607c6990d512f3e34c89b694cb06fc2bb47b18d321c043d889b78b261aa23d8c699180626a4044851f02f628ac2288399093e129c5148a0511f61a644d4870115d2300c044851f0de62b9453281e30a721a4c219868f16e619745aa815f09da018403389b7044a06cc0da87b106da24425b9c7010d5129963808b9516a528ae38086990a3e1bcc30f817b145226a46018a0515d22dcc24d84a1094e0e1c55c839906b21a541468b9516aa0a945cb86a90b26240429c89171226160c5328a2a95d31a6460189a90e02120428a844f0dee1bcc5728ae90c8602240bb817b09aa136c25084e3179d1ede01d87b6981b190c19686f4980714745014be3804e00ac23d4b79886e2de25e7c35507992e8e1b687b0972f16342be4b898cee19f4305842c93e314e4488891713e2244a58dc447094611e24f8c36d13e228aa334c669085a0f9c36349a98e021a64240805700b226a45a986cb17122e5c37a830d090226a458d86ca972f1c0434c8b958cba1aa25c4c701090226a4365830311892e164588088970705ec2504b7d8d2e1a6c4bc4b73972e12825b5c4d509ae0d6c1e64b4f82a2136239cc8190e7127c64f8880e962f0d3c1e64ad78b062b5c2ad4b0b804e056c54a49e58d0e2e1424249cf804e00ac23e482b888e056c1858479094624d23dec70b0de51ec622e8a550abd11ae1b683a114a61172045c08b105611ac4d484df11a210d43de87e510421ec44e78b7311b91ef63de88e5011620ac37e8a5d17c627944d44a8d836a28ba4f2c9cf11ba14e45a749cf8d2e1bf45c1482b93521ef4478850111ca189c369882b105a1f3454688cc903f1bf45d147bd81161c0c40f8b0b0f79207e235808b09be234460188dd135223c43eac50116f91ef6235808b09be234460188dd135210d4466836d13ca2daa045cb95162e022a38fc7d50fae20d456f408b811623942358b951352297438f858d0f7a23c434b87010d4d1ef604588e514ba11ac4d48b950e3e1634466838f11da026c04c8097012a01e403d86cf0a02207c33c861f0ca22d1c2a488310aea205c23a87bd0916039c607481f8b9217cc470862d14b22d1a38fc8ed11ba14e4466838f0e3e160c3f287e71042205c40f8831168e23c4509863b161a23823cdc5c90d651c7e30f8a1311e2026c04c871f139e19e238fc61f142623c431688e10a02112404d809900f2016442188810e3e1e6c4e7c5c913671acc43ec81d105a20ac570479b8cf61a7c606471f94261124421888100b6273c2a7837f08f602cc5e7408b94ba01e403b808b0c3e189c5f188f10d2e1c7a3cbc1d70b0d022e4d48b95185223b42358449108622044668429071e21f446e808b0fca1f8c410882d103e1f343fe879316462e7c32a8c1111c214042e4854911e215d42bd86970b2226cc34a408b935223341c7887d11ba23b45ca846b1852112442188810b0614dc0458821103e1e6c3598797184e1a7c2e485910d2a15ec4d9c9b31711022e3dd808a90fb23b441fc5dd0a722f7c2c1408b8f9e21f4045883f0b12160c3408541119a2e7c24484ff13fd2e8629c8ba08f3726a44768a5d17c630743cbc6b7182223343cd879708521f5c40b88070fa2196419fc33f0a69307660e86b30bba2e0446e4c29962e2e5260ec6b3164617242ee8c1d11c11c7e38f83310df5309e29b85390d662a6446e4be38c3e189c4788ba38d2e1bca5bfc5dd06da2aae3598aab08b91ece40b87b2951b23944788501173d276e2808ba28fbb205c3ee49a991aa23a45d988e917c611ac46a8699089e297403c80771086220424b89a90dfa1bdc1988a8d0d2a0b7c61489da951b23a423588d50d322974227807b11022dfc24b49a991e2297423588d511d22f8c2278699092e0e1c24d84df012e025403b805900ae210c440805b063e309c38188e513521a5429b8a8d0c4e1fa63f48832935302ec579811101c60a6414d89a9003230a61aa84da984f23544748c258d321aaa5f1c8c5172a2f8c4744c238b7a136a610c8170f2d307e0a3852e8ef31e1c3bc4c1d91ba15242ba4c0d8d2a16fc2e083c9035e303260dc5bd05d9306605f8134982f18842c14b118a7217745884c13862e1b52235c05700b613b423588e8975727f43df4b978732005400b8359171f0a8c34a4b1990622b7a235cb1908d62e3c47886970d552e3e60986cf08d62e3c4728bb10136026403c807b17562e5c33f4c158a72189c51fc6870da628fc4064b8f971e2362235cc1311b21bf447884fb0e06239423588dd1632297460a88d5119a10a429687d50fae20d45704c15888e1a6418f8497070e236427d8bbd8dae2ef44184c1380ae016c2784c0f821222f25dec8170fce2aa2235c05700b613c423588e8971f189c27d8ba288d72e04235480390661964263c805100511ae60984c7177a238460188e51632236452e805700b61a9c37e86bf11e213b427d8b8f08d6220403d8ab9092e2dbc60788d4971f300c440807b0aea1a3c2a588cd0732125c5c788d49827131c5de88e11806239446c86970d3223c446a86230a7e142c5b78831102e1f9c5a74c1186c230144664c0f90620d8440b88cd0f2e30161c78bf788520e825dec07900b2210c03d805b0bf6))) (q (ReplayFast.packedGroup 6 0x325e31085a6992b05e409a4c939336323c4c94b6396c62372648c5390ba6156a647c53b0ab5228645089950ba62632646c3250dad322e20b85271913020c3274c4f882e193c579c0830a5129760148027056127c62a8852585361a52290c525010a148245cc08100fa14a245ac6630cce16fa458c44b0a9e1a52456c17d01f922a614d8695034e0ab2452c2af056a0a6c0e84045812a0112450c5cd0bba262a44ec017035e0f2c2e34899912a13c423b489588f6057423b4891853a113434a488194ba13744404885869e0dd4442487f80260a7443f488d80ca04d2444c029004e0ad2442c5bf1082187241ec1a31079220626184e1108201a243fc0d310eb0ac4157824d03a121c622483c90782130c1bf847690c71524224837910870f241af48418b7e09142e3483d8482073a00cc86d0031208642f88209037216c40d481990ea206240bc871102d205643c8814902721a4409481190ae2042407c84f101d2036423880c8ff7219c3fd47d790961f5a3e5c8530f951f2643187c88113210c04447c590861f123e1c8410f8500de0128036805b20ec016478380361e0a41cc029189d20b61308af2808b00940224043804a010a020c08d005e0102044c83d011100460088088801f003c044400d801a022200cc8ad0031208644e80189037226400c4819916a006240bc8b10031205645c8018902722a400c4811912a0062407c88d0031203644280188ff7229400c47d7911200623e5c89100311f2645080188f8b220400c47c390fe006203fc07f003101f603e8018807b00f400c403b8076006201bc037003100b601680188f0720e400c40818102006201cc039003101563c18054800b1e0c002476f8f061dba3b3c7830ecd1d363c1874c80eb1f2c03a47198f961c6239ac7fb0e691c6e3fd871a8e2f1fec38b47a38ff61e8a38ac8150e291d8e40a87628e9f20543a74749902a1d22396c8150e591e7e40d879e8ed7206c3b5476190361d823b4c8190ed11d0640b87408343205c0d047c1904227c23c3c8210f891df6410877c8f0320b43e147378f0e1cda057c787015d1d763c3878082971f5c0a5475b8fae1f223acc7d70f811a1e40986868e8b20443434741901a1a1a39fc80f0d0d06863ad81a08e6f1d740d0414b8eb2052a057c745015d01d63a080748e6b1cfc03a40558e6e0152399c73300a91c6e39a8054800b1c6c00247198e32001238bc71700091c5638a800496bf17745af4ad78a722b5a4ffc03113fd270e01989c2818302fc0604b4388ae2d0a638c54918e132063108ad0951f14fc5474a7d853229f2076c03101d909f6048827c837300840dc4395806a0e521b9c02306e528960118a2486e3008c1b84041803a0102215c0930855032600f80c8989f090462743358d320cd2579c099190120ae04d882a957300f455c4aed80562bb2575c02b15d5289e01c8af2885f026c217439b807a0e6a1cec03d07390e6601e8398870300ac1c04045806e0112218c09b086110b604d842c81bb009c06e40e1804e038206fc02701bd038e01380e2850f0264143428b81320a2a0c6c0970319063e04b818e808700dc021422d845a289a50ac03d142903de01c80f681f700e407d40f9807203e20f1c03b03c503f601c80fc86fb00ac1be40e5804e0392144c0990511062e04b818a83c300ec0f041e5807607921c1c02b07050dfe015837e870b00ac1c241d5805207520e8c02903a1074e01481d2839f00a40e74c51804e314258bc3df162d0c460158310990f16443564c85837a071c1114c838d060a440dc855c990308fc1444c7f82be13cc63ec067062928f61e384d2901720844058a3c98f70f1c2df4c798cee102c33f4805878e10623fac8050fe931de2da84d898eb142c4b147f190421fc2639c6970de931c62fe85bf07be15d2637c17905cd31b62fb85f900d131ae4e486c898d3085c17247398e7201d2633c245044531961f5857a98c70cac28386d698c3142c62fc43d09093176340855a98b7173435a4c5986c20e825ebc42917ae2d1a62bc03f04ee07f262ac53912c91c46388800495872b0c1724c538b96259a628c0b3029e038a627c1a303a931360d581a905c9312e1d186b4989309041724c4783b6150c2c24c4589f62d62621c21705d1310610f82e489331a2c24c4c3f85320b9261ec6990d5930ee13b81d703f530e627a8496986f145437d4c3584ee30ce0eb81f29863113c34a4c299852160a617c5910d512e962ee8ba497a719543f1cbd30fc530b61e2835e985710f44b14c298d0212225d2c6570d6a29b43ff4ab585da0b940a889d88e5701d439c872a8c2b182455a46138c26019c30a40c181822e923c6c8190f19309e14783250591307e03280630c2d307622484df0d962be4514c4d304a205445058068866b05ec0bf8a2886670cd404183329807208c3e88c1f0d6d2e2619585110dad2a465eb89c48fcf162454887e6960313a4273806895d30194033830c94bf10a431085cd0ca9287e15882ad02b6037a502c2f5128926a650f802b0af120ae1f4842c8f6314e458046698cd21a6438089b7111119a634c8c0313521c0452f869918061c044d487b10c8609945c4859313521a646018a05121e1c044d4869918062ba43d8864304ca2e2451586690cf60a3c41549f190161a1a415c5c9109627c454a8af702be) (q (ReplayFast.packedGroup 6 0x1352697c1830a5d21a64338d2f0bf633ac4344e23881e1362710c00b0012001c70b8e1f8532203a70bc68d00ba002c00480071c2e203270ec69309462f8a70dc3990941385e37e86ab004e00940038e17094e22b4083817382e6062a70cc18b020d385e40f86f704e60cc40bd8171020d38562ff85fd00d1384e06c82ae9c230194031861a9c1f1224706cbab0b0d382e56283a69c130e441c989c09c0f0c24185806894671b243638309061628ca4f1c6c90d8e15dc0af89e29c0b29443ef4e03860a0c1c580806907da1b1a700cb4f09be1b2c3638305060e0fb40344dff8f821eea6fec12b09b11af635e88230fba156a6fdc319129937e634682e705da090c18a4df785ce090c1764df584ba06641044c6795120bac1358c669bcb072c2bb4dd18a6e1a3c6f2855a8f232a5c3ff433b87a60dc212fcdd10ab5096e0e585ff0bfa0ab4158815b00d105ae2ee85390c4e37d436a816b0b061f945cd8a6d10021ad419d865682d717746f986271bea1b4c200825f006a1b5412d816b0a7217746cd871d0f222c0c20083470a020e526fac5dd14b1097e12f85dd1be72f643ff425f8c4e14e42ee8655073e2c0a12dc6270bba097c12d8aa10fc6195a6f8c17501ed29de23c847b02be29da4e9c53f13a5329e3488ca69bdf003c00880389bd310f46f44ded893a104c55c4deb882a2ae26f4c50b161d379e29c88669bcb0d8423b4de3886e12e2105c195045e082a6e7cdcf104937863ee8a2e9bbf177432a4ddd903a1e0425b4ddb8eba20a26ecca5b0e89375e21a89129bab0d341bf4dd397362b646e34b27964e2acc5b74dd193de1cfa6e7c4c70ca9366e0498d9a94df183c5374dcd86da2c9a6e5c035006212226e4c43710151eb602a87ac9acb0c746b286d69b8f0e3c6e2c5830d0212126e1c2f90d6d37063e88c0308461cba6dfc3610fbd36f65e086b29b77178432b4db9869e36de1ef837e9b6b13546d9cd7708f936c66a086d29b5f1cb43994dad886a2c3a6d5c4851b2f365c1d04c658a9231942a4857b0aee198c6d4c9b906f9369e0ff811305990e261c48d9c9b4b129423c4da38892137c23c4da186fa15ea6cfc44708923302558c637071a1fa45584d9d887e12126cdc0910cb136665e0852c996f024c65b4d97946a1e4a6cac4a71879364e21a84849b231e3c1ca4d8f885219626c6c5bf0d7e134a6c5c38f12f535e66bc84d29b1317cc2ba4d878af6361641e85c4884b10942e786549b07154434a4d81823212e26bfc787097d35f631689989af705e40614d7982f213626bbc14f016603726bac14f08f935ce2fd86cc9ae30d5420683989adf17ec2bd4d6d80820e9a6b5c1ff0b8135a617b86b504660b1a6b3ca631acb357c4174d6387ba10b26b0c8c5001a0044007880e9abf29b453a4cc3998620726aec44708f521ee1da87a500aa21ec002416787a214b2053c167014e04826adc38f074d356600787d69aaf003c40b4d558efa0b226a9c82717d614ba6a8c62d132d353e20e85329a9b128c25488fc9a9714fc3a04d49878210b26a3c37908ed35163ab8120950327f439f450f8a1e2a0256dc50f15b62ac25f9cbf31061350e14b870c9a83189c4994d3f8d961b2430889de9a7b0e1c1d043a586da0e9269dc5011a5134e621c843b0e2134de2a485769a6b06a41104d33886a25f2698c539146134be43385fb0c0a21a4311886c9a5b14ec4ba4545887215143a04d2b8aa208542e04d29886a121a693c4350e813496008800d0075348e2d483d50b5534862a485ff0af530762ef84270ca928a636586c7145213525a7c4df0d961b1c1288449139e30745a785fb0c1e01a40a8815b09b211f468fc40f162d2d3e26f86cb0d8e094422489cf183a2d3c0ad8069141613640598c94969f094422484df139e11f41f6837f00d20d3c5a74d1d8eba20da68dc6271389346621c843b0e19345e31686d49a2b17b4689c0550ff1344625186990d4d343e31689c49a1b106c2964d0b830e14ba684c4a508ed108e211852c9a0f15e42ba824f039d3416578842c8f1b1e343c44d038b0627f441989c499fb17ec67e8b010d8d340622284430236270267fc9950852255a67ec6110a921b2412682430af617042e2837908222bba67dcabd08b933e65f5852c99ef10d451f4cf58a9217ec36386c90aea0fac0af84ec99e710d45fc4cf194821b4a677c99f17f22572676ca350f9a2e7a675c53f17e133a62c68576947f14fc3168a3e99cf18b44ba4ce588960de41af4ce38a7e262a194c62d13150c9e194832713a933864188cdf851e1d0266ec11d1399336e049808f0a6533664b984f712fd236646c8011001a003c3e44cd786e600143c54cd58d2e1bda669c7810fde2bf42d44cd18a5a330c3e64ccf8f8220ba666ca0b06be0fb41f586c6999714e43a04cc986de1172663c92d09ee24aa662c43d090d330e5268c8c9983330427d850112e133064be84f7131132fe10885c2997b11ec1a6849c9977147428f8010997332841ac849c956b087c55a4cb7884e10844ea4cb582f204da659c61500d232c61bd857a995f09b413881b2995b087c63685c0995731b42df4ca9810e103c653c5c710820882652c413081e0d7a651c07d0102148a650c03d0072127264fc90514be23e264ec17d01f5326e204842e967714fc59d4c93992632664cd85d31325) (ReplayFast.packedGroup 6 0x297c3ff8ebf94da2c8a75ec42906da195475dc7910ab52f6e04d80990b92174c5ed4eb994be201c75bcbeb173d3ad61a9837e9d671a243554eb1952e1eea757c3531a0d3ab61478a809d5710f46678e449d5302f405d86949d4f025c04a80771d4b044408780b101f93a8e06c84789d4317f41bb85bf082a0d7a61fc303187d3a7e2e585a69b6f26e46db4e9d82ba2bb400a80de9d37087c2e24e9385620ab40ad8e929d330a641568e9785fe0c040344e958536153415882ad0aee15e40ad83ed1d2709440344e91865a08743238e8f8df63a3634485c09d171a3417382ed02be090c0344dc5946e28d46e24e8982560582743c75b10693a0e2238e829d0b15342bd4e83894611da740c3ef02be01a273fc2991c2539f618286c89cf71b2c3638307152939e64e4830b0d9539de23e857305652cde2f38b36828f108c296852f083a051c4ea4e7582fa03da739c29b053a2e322b1c0230042158a738ca5d05221c52737c0550ff217aa734c0d301b604da711c4491c462be23d1c3b50f461d5a733c8bd001e0044006880c9c2b109c72a4e0782b603726cec621126128ce1a38d9c800f001c5194e01800e3802701c0071c0537be0038e069bcf001c6f74a6f800e29ba69fc0071c2931ae0038c6a84b7001c12d49e3800e278a53bc00714ed28a60038a289a4b001c69f4cfd800e3492659c007196532e60038cfc995b001c6564ab5800e2ad203fc00700fd22e600388b89957001c6554881800e220203ec00700f900e600380388103001c040403b800e00ea650c007194100f6003803c9947001c65c4b01800e2c0230ac0070c2931b60038c6c943f001c50f4af7800e2bda54ac0071529277e00389de9443001c51049e1800e2782034c00700d1276600389d89393001c4e449dd800e277236cc15f02a60ba2362c6c51bce205a362cca30d8a1b6434984771a0f0fb41bf4ca3800e1b1436c8693010218142fd860f0032204c1e68817171a20844088d071946134c3e4843d09ee398e3108cea9a0f001c3628693102e20445c688210db217ec409860500321f145378611007601fc01b84291a0e11f41b08c178a7e0e3c5908c169a0f1a4423980db02b61b2c352828903f6341a651c00701021b642fd860f079a1f1453786c50d1a1a4c6508479029e13646514e618a161b4a362c811000e1b643e286bf0d8a2bdc00c84df0f92398460588209cc32e3440b46d9902e2e3436c8820971b001c34686931cc51b6640886d909be1f2427b843d1cc22e3400c46d9800e398400c868d0d2600e401e86c71cce1f2440b86fd102a39a4313831f094213ec36c8821106210f456c8b0f102139b61ef83ca8037090c00d4e6b84920a22733c00700fa1b3473386c71cc239a437e88169cd3001c346869300fa020438485291cc7128c6504e619cc639843634e678d2613545048e6582a204d2731c80f000e1f14580830915ee398638188169cbf09041104e5d8c1a1b2272dc153026d396621b84fb147d395e2148a908a23144419186da9cab14042964e538a162a0a728c6ff0de9393e1c78e4d887a13dc2424e4b887a142c2434e49830a2752723c5390b09391628586d69c871bfc37b4e41887a13dc2434e3f89a638f620b85be9c77191428c86fa9c731bec33186f69adf15246b74a5d852610ec3e0484f8a72156a003c84f000e297271bc43708c138d64188ae09c670cb41724e318c761c2a6aec4a51ab936be6d780409c5f09cc19c4e2d843a0cb41764e2b8c721b72714c0fd115a05ec37b4e2182de03f270ec3670e29353e27f8d4e9c2f137c444c44908f921e627d86d709720c5c08982e690cf179c359485b86920eca42bcb7b05cd214e34586f2909703ac243483b8a36134a2abc3d70fbd006e16b822080170614297400985ea1ad2003c00b0012001c00d881680bf08742e0405d949a120a013ca6d0d6629443e0855708b900960bf817905d1006e42782991112006c012805f00ba1c0c189402580361a340058009000e26dc3eb401b909e222414c805d00be0c4c70b887910a6002c00480070032009c70e885b051a20ec00d884b004a164443388570a72189c5f1c36d0852271454888310bc21f745cd87410abe311c436cd190ebe06e2014c111021a03cc0c5402580be009401481f903fa098c1444869944e217e042839880c30444086816f0315009e42f8e2110f2001c004800b17c620640138060811310d45c6406190b6022434880611c51009e710887910be001c004800b17c62064044802709be1f2442b843d161e1eec56c87870fa220c425b83ab0d22002c0048007173e1b4c436861f0c5a204c2fa85be80c3216c21a800b00c200a42aa8da110d2215a714c85713da219a710c0070012002c5f18e211031389e043833081131a34349800b0012001c27a850109ee21e43e486fd103e1bdc1398e17065e0b7c044841109b52f8e013869300ba002c0048061000e1ac42798be31bcf12a44064dbd9b7a2e7a697c5dd0031273e0b5801880570dbc1b389cc804f001c004800b004e206442f8693139e216c21a828d1a5e208c3a08de70d2200ac0058009000e00a42bc8e1f8b221f5a697c00b0012001c53a8e1f0f95211e404881c804f388443c885f0d26273c42d8501108e009c0128adf106220d456c8beb1a52039c69781069c4b1a4c0c5816d02e6)))) (q (q (ReplayFast.packedGroup 6 0xe3c56b4f27851e3c72792c28f12493c8e1f083cc9e4314e42ee8f1f886a3c7642386b29e3705ec1984f1989b6134c0a981349e2f018c2794f15928e17744a14f13817204d2788c5dd125d2fde1b68bf69bcf015c0068de69e1f14e43ed4d9d9b3a24ca786c5391de53c2e10c82e49e130c4426d84d302a63c1e1f584f295032a045dd4f0582b60c52781c51d0c8a1bca6d5c435071e0db42148daa9dff09cc3264ed580ae003c008800d10313ade760898a9d5f17242df88a09d4309940fd4cfd84e2328e02b8cfc876f153c1db464b8d12328a324c057029e01a2277c649010e192a275c4eb00ca13ba738c6831ce1382601a8e0898cb17cc63243b7876e3a82442c35311092276348889c997b112c65e4e9f8a763a7a654c41719512d2e29f8b4a99471a3c6514e9b8aa23a6a19dc349067533962a58ce49a6b09a469a45698ad23aba00dc1af0035397e0d18e5e9be302e46f84dbf819a030a3dbc0570f6d33f60078cfc97d313fc2424b6385de03141574b1d9daa1f7a478c013038a287a476c351088e0df2474ceb710690d061a0853291bb14041c783a11b8a1e4a46ac29f0d2923460c28b1c919b1a6c2238694864f370c19348c189f614b245ec5d913a915fe37e86a8813310a43108bd319010256280848b14822a7a045c69b1861015e77f88e900ae230203dc57f168d01de6df857880af015c46e85910132025403b407981b20ac203bc1cb03f9015e03c807700f622f4474805717d2358202bc05711e223a446a86fd11da022c46888cd160b14e458248d580f201dc03d88d51ac12ca621a8b7e91ab022c02b88f111d21a5c45e8be90d56234425388d5119a239621a87b0811723a404585c916c623945944b6391d2015c47886fd0e022d8c4764f0193de213a77fc07b00f201dc6b04efd83460742395c3030d99010639580409df7087c2e04c5d81b20aca524c44f14912f6e5288a9718b9239602b88f10bba2f6c4724ef98bba1aca77bca6d16193bd62cc86a898bb317422e4ef386da1f6a778c53d03261572777c47f08f2112c1bf479797361e5a776c01501b93bae5ce86da9dd310d44044ee797961b52772c501086a3b8c2424ecf8ba614ec597855d1d4f0bbc470c1b50559015e02b88c0918b20c456c8d288fab1a8c23b409b8d321a5204bca5900b713ec56f405780ae23a202cc5f50d8d015e02b88e50b26026404a8079118a07f40fd81bd03c9015e18f80570c4e23a434c88d50a023b3c36d405791d2194c36785550136026404b809500f2016403d808b00b623443ea88bd094e044402b86ab0e0e233432786270a723af42e485cb11c2170436682ab060634d40f94be595b238d23eac55500b623443ea88d480b7016c45e84a91d4d016e0458099012a01e402c805b1d06111c2518b1b06fe005c1a6849d17ca07545a6488586f22212771cbd90f753b8617e86b69dbf0da422e4edd86c2119202bc097012a015c088810f0162038a398c2790e613b6e2f2827b0cad3b664e18586804f009c1b94ed788aa1a52287ca35149a143a4f9c45713e53b561b085749da72b7c768c831105e1ecc536845d0d662a661b08a9887f30fe420286549d970f242694ec38c9e170275cc53f0b513ace1a08b3c8137026c4744cf986b20e625ffc19303712ece31085cb15ad2ec609982ea9703174c2ae4b638bba23925a6c1e503e52c0e0a287ad8f5a10aa555c7a908551f6e2ee8b028f8b26f4648409b81362332387c5cd1555026e3e288dd0a92238404d88e517fe1c3c47887db09ea207c76147db8e1e23c404d88e508521f1446e854911c218845c0808b1d7223b437e86c70b9219544008b9b19021f6a387c09b11ca10a43e288dd0a922384310805b00f6152c1e6808b0e1e1b4c67c883481372e0404d87db9766235204dc7c511ba15242c688e10a6e026c04c838f0fb619f438088f10c5a1fa45a347db8f8a23742a4858d0fb6197c464c6890d511f6e04d809900f201ec33c867f0e0219423e2cb81011601e403b807b00b615543ed8eb316c615442a787c501a635823edc8d1119a23244728bb10fb5276e21a8bf08fb723244728b810a6e3b2c46a87db086a0e3c4ed861f0c762fbc28088f093b7026c04c86790b921ec2464c5551702022c347805b118a3ad446488d108fa2d8c06985510a9e1f12464c8c911da177446685371609232646286530aaa022c344807900ee016402d89db0d8e1b2c30b85ad0606232447883310de92326462808b13b61b2c18188c91d96235431389c510622e6c5a68aa893b73b2c46a86fd11e2189c4ed4ecf90622b645cd8dc711993b2e5d98b809d93189c5548ec78a021c82759c68f1d6a11f25c0c05b0d1e022c75988d108ee0d4c5c0837e9d673acc045868f0d1214dc03d8b8111ba3b2447287030e0223b447888cd1d9627b458288d50ba623842a8854f0f8a0e647634ec9970223747598ec9119a14dc5828ebd11da189c37e88f09d9b0d4c1c14ecb8d1e1a2403c807700f6016c27a850111aa125c24d84fb0e1e0d6446c83cd09aa154405c87c49d932e0446e8eb301161a3c03c807700f617742e588ed11c21bf42a8854f11e21f143138ec9155227f441989c511921b4c27a84fb13e62362764c68f0d120e1c5a688d51d8f127407888bc8e1f1a3c3874ec5826613625c0c68917021ab2761c8ed1d83) (q (ReplayFast.packedGroup 6 0xee41be41e983d24132827c50112f1413604380850671412e559855aa0931c2436341e9853e021c00b851903d21a5c824854d0ae2164434a81e3089206cc1be82e107be135a824c51903d21a5c14f90470892134c34a83b91d69411e00b8380a08b25844bb870f12e9410e26b82d50d9907a614f85950a9a15c48218e2306f60b8416a812b0b3a06cc03481e904a5410e2ca85190ae20a7c00b837d07be135c16a9041855a24d281fc01706fa0f7c1f2839b083140f6269903b88920e0281cc30700d140de1f2837ca06b04ac0ad82eaa06704ac34c844f09aa145c818c00d1aad273e4e787faa05f0fbc2df502d80d20f04655502b853217042fb8c6d1ea33a5c7a8502984de0ce2813c175017203f2812c4e11635408e0888c8700893b2e22a8ecaa0431fc43f2501f8d1e127424d841319f13fc60078ff0950314fc5404e5d8612397280ec4491c462c5c26c501b89be112469286c70bf629bc0a8815b1c46136458b847ca03319ec33a8261047e163c14350178fbe117421b8970a02b04c457c5013810602143265011852e2022807c69505360a7401e500d818a0442805c691056103d622980f5094140260df89a89533131c3cc865515320e82803c4a51d454016252900101b211e41f58b011bde400e0e382b49b5f061c6d7500181b2357266ec11919b93ffe37f8fca9bb7376c1644ffd8e5e1d4408f4e518c8639427fdc47b112a03727fcc3c90b7d3fce7f78ff29fef099433d4ff5875612da7f9c17f082e09cc7f8c00d002220527f7c41702fe09cc0074fed8ec61cca7f5c3c91ed13fa6008800d001e20827f3c70b0ded3f960fd81f9048e0a227f1c6450df53f860e282b09fbf0734749857a9fbb18fc1418678953b2a742984fdb835606940fb4fd9886a2792675c62d19d53f5e06a82ae893f0c0c39582af01aa2a5224cc499093d3f56338866704a53f4e58d8e8302b60fb40344fcf9f9e13527e8c44915f23f3e269812b078201a27e6c69909463002634c30518d13f2e57b8fbf1f931b2436384e71bdd33ee1b68cfb16e93f1e16782cb052a0a5c17c82f713991c8631687211675332e66589729f8b06f41564fc38d961b1c7dfc60b1bdd086e10d800e9bc3148c37d4cb19bc220c2236c46d06120c2c658446d8d260acc7df846d14de1b327e0c2eb02ee04da7dfc69301b60aca7dec64d0df53eee3668fb9860e3ede18280689f6b1b2c363830714dd3ece1d689d499631a3c0348a6f196132260428c889f633be44bb4faf961a25ea7d6c6ff1cf53eae3108976942f14ec59785d3142d3ea64e28fa7905e3e963be8c269f47084c1724fa185c23d7a7cfc63d0c7e0032740ce811f3b153c2a887d69d0316fc2e2826d0c7a356202bc0571d013a2e02b8e8a9d27015c7494e9980ae3a6273dc0571cf53a5602b8e94800f015c0034e0180ae3802701c0571c0537be02b8dee94df015c5374d3f80ae34fa635c05718d5096e02b825a93c7015c4f14a7780ae29da514c0571451349602b8d24969f015c5a74cb380ae32ca65cc057197132b602b8cac956b015c55a4cab80ae32aa007c057001d003602b800c8023015c0084cbb80ae32ea580c0571601185602b861498db015c6364b0b80ae2c2a57bc05715ed2a5602b8a9493bf015c4ef4a2180ae2882021c0570085285602b8a1480d3015c03449d980ae27624e4c0571391277602b89dc9cb70bac17281771cb53e6e21c843b13853e662fa85c29f2f015c27084dd00d13e5606c815702b2384c34984789f271ccc08a873c970314ec5c04f91849a07527c7c54b0a9a205a7c6c0571bde1b2412782b29aaf015c0088d56970b015c28c851b17093e2e27a84f716fa1bda7c4c68f07da0fbc23e4f8780ae072c6f2857907da3a4a7c2c31f13413a5e02b8e969f0709347c0c15f06253dfe128824f05691eb62968d0b0f593df60c285031aa53dee02b89c90b813de602b845500d2277c1de84d29ab3015c0088d589eef10447bac44f09b629242698f7382a63c4a7b8c0b101ed31be0bf8c6e9b2f365c2444f6f9ce21cca7b6c6db173a391a775c6271dd62a827b5c4dd09b13da62e285bf04da08826ddc27b1b753d9e02b800f001a00443e54f618b7e3d842e14f658d121bb42df4f6380ae18ec65585c30dea3d862a88f5f84d608827aec05709c613946f78c6a9cf3015c73c86c69eb705741574ac193fa20cc5604f598a022fe25d5cbab091535ee348868f02fa35ea7abc40d06aa0f2a08bc017078a088a057c7130e22031c08b80ae9eab0a8414f880e9e2705d47894f538b9a24c27a6c17f1e993d4609582ea9e9f24cc497816b126d3d360bb84d48ecb14fc2d3471983721c643b24f4b8c821bca7a4c2810cf53d1e41187b30fbd3d160bd80c29e8714044f68435106220bc41a87b315b229b45f587df16c2121435986b71caa0dbc0a483930bd21eb27a0c4071ac53cfe192828f05813cf6077807c9e771acc1d1c3a315bd3ce628d8d609e6f02ac08f4cb7938a0e8c0044bc78f8220bc36e4257978e2c320a5cb0d104a1fd450d8a19103a1e0426388230fba209c2e9853b0fb62cc42ae86550cae0d9c0ca822f0842095c65b89bf0ed61e7c69c8711045a0ecc08e80c71b020be4295814a9e6b3cbc49c4f33871e3cc63168ad69e5f18b44984cc399860022796c38f0ba62b5a795c36d1e53) (ReplayFast.packedGroup 6 0x3fc0f9510b88621062884c3df069e0df2853d0a70665441e1298068a20b266c4af89a112fa0e3c21a853f0c422fba881c95b1d822672863c9a5132e256c4bc8d17071e2e745a550a7a1f2026c2b281e9218e0de4224901d214e1bbc34a80bf21fb01fc19850c7a1f2026c2b8856503d20d8486386e90a321bbc3638b1721fa163487f869509b202fc84f8c9502a2440615a82a2a1ff10cc22a84571032204c40d870f003143f686386ef0136159487c8519162e07a487d869509b202fc84f8c9502a20a8c2b882b4a1f7115422b8816a1f3021458b90a4a1ef24cc4938ec11261431e0f490a708aa115c86c807d0661429e26a84d302ee422e7138b1695ff1a5426a84d3017e436a3c2c1c70559026e57f8449214e07a480e813321b6134c27a82d50d9a0b7c09582e1217a0c5c1b08785067238bc043826500fe0dd41a9806904a6026c840908b0b32071c863508b836a164c84550f58c5a1b7204dc44921d2026c382867b0b291e1622484d3065a439c37780110f0943ce2518ca0a1b72c5c1a78080a14f2bfc22490a70d8e36e486d84d2a0df269c83789a0a1db1f745cd855b210d3cce4c789971346256c4bc85d31e65429e8538332a1bf43a433d86a50e09429e57f844903d240740bb90df0a321bc437485150dde43a48768011001a429a876c177213e0d84132867b21da00541ba8353026a05442ca8eef0d2a12a41518909056a43be0da90ef12022284671855b0fb227bc51b882521a20024502893f190224ea877c8a1132a251c4c690cd170143b6060807ea1d30f9421650df95fe428e22490439b72134a57fcaff0622428c82186c70dd2437c8528338a147437c57f81e9062e0d8487690a321d243ba878c00d003143be18889f309a6115485bc819139e2052851c1e915fe437c85b8311214a428c2c98381070a1154008835300ce1364269841705be42e4143867aa16f42dc876c311214a439c875c0110701437e57f831103d20c5c139832d04ca436426c84d302660b5416f807f0d9a0d4c851836121be43a627a90d6a1bf19ec84090b98d3e1a5257fc311214a07a485c8aff066e0c4485290e7111a437c26b4aff8622429419b831121ce0d844468afea1cf146426990e588aa115c0404affa07e1364008800d1daa10cc40d88130ff62bfc648488d802200344468382a1c7264c4b7899b12be269c4d0853b1de5438673286cca1bf1ba436350b983d242e284fc0b3213d42e618890d909b2020c85c50dd904a0022869ca9721a5414e4b589a312f210d482950db8dd20cca86cc45508ae01fa86bcce321961b5c86ac831105e1f74869ca6d164a22843594b2593222664592899ea1a3228435a50cf934e326485f90cd93760022865c99312de257c4d38c99160943260b5899ca17f324c4d350b987020e1400a888ca1470f941c2504780ca019c18941e983d2411c85e800f2146430485c90bea18315342b890b4a17f428c0f49047217a003c196901d05aa1b342248b1709a613d414f826504e60c5c1b090bf2182431e67190c70b2643244c889a71332267c36b85cb2095432645089390dae20c43ee855b125d431e49089390dae246441887dd2105430600b90c121863f142cc50c58382094a861c67b07ca0dfa860c69f115142fe8519047203a0b5436681e9217a003c19690b7862e0d8484050a383d2411c85e800f04d609cc3db8449216e15342b8837b0b8206cc58b829b203a134c85181510d9a4274007826b0a9a09cc2e0833304ca09cc3748515085a19ec84bc9a3212e267285ec17f02ee2be285dc7070d5542be45090af132142de85b90b98aa242aa85bc083208e005c009901d214f04d4032837ea08f07a400b90a7208e15342b890b5001e04c40bf84d7162e0f041be50b5853e09bc859c219036542c6196832f001d42be4cc85cb133d429e0f490a6a15b1b5c36a862720cd42ae139826b0b8142a6147825ea14f005c1c0837d0a9a15c403283df2147428c852c17f02ee135a851c013001e1edc09a826b09b21a4c0d950a1929a250c0b58946a13f053c09a509d8b22243284dc92b127224cc5609094a133293468b4c178852305a84bc95b132e25e43f1cc810fc6297a84ac92b1262320449341e983d2424e04380850661424629f8584a11f25a421a8976a11b113c604507b927e10d449e503f8a32135a0f4c087053e07a481f8e2305c241ec2a685710b1e415283dc01706fe0f7c83d508b9246422c67187dd1736157c843508b90621b5a844c7dd1736420c843c98b12e62554842c38f1695420e6488930a103269483fc997131e268c68b8ab3192141e619486d4a0a3338c6a89078a07f07a482685190c82414481f507d8e42265a83dd03d209941e636a88310fba157c4c7503d8a3240f283bc2870e0a19ea83ac59120a941864ae9061133d41ce67188a11e6241bc54188310fba2e6c2ad898b20e325cc6408954a0df257c4cd8c930f22297a798c8a1134226544c6897720b63cc2836c9a70a0225ea835c16b20d314044b95067934214044bb506590622e6c59d858912ae418e1c78974a0b341644be5061934e25ec4cc8ac11901417e4d087211329417664f8902a0b70e3c4ac505992be2684731899aa0af267c4d3897b133226442e5855b15662d22671c53919c541560f181b2a0a726744cb870f12d5414600b844f09a6))) (q (ReplayFast.packedGroup 6 0x453e10b85c4a253106400850c1865a0cbc00885190c82106283cc6ed005a0fac51e9129089211d426f8f97229e41e48ae90eb0aca452484b885f092b15c42b286ed005a0fac0438265218201fc8a0813301862d0c24a8694a2bb163c1bf515b8a0225d28abc5131bcd41e683c859ca14b05fc8525155810e020c8608529168601fa696cd2d12e541e6016912909be1bb487585710aca453c7cb8449147a1c148ac885f06721a74042813102fe455c83c485fa2aa217c19c5159810e43a47fb41d3853e074a890c6910aa244828abc2170d2a17043329140a2ab0ce40bd817f0931453e016912909be11d451e86ed07d60cb419790eb0ae23fcc8a7858f08621c2c8a8839b212e20146b0515392f21f8c4d151518a2a423450a873aa29f1bb40168a3d22520cbc02284e1031611d48a6c11111e5201628c86451009452e31d85c0a11b14548464ff385323fca8a4d0ab042e17042e29147878e193a8a2c9df060a450e3848d24a2830b741688252a27f005c04d8ca902fe004289ec4c30b7e105c3274a3d88de2bb2376c6ed06651bbe5a3893e8ddb1bbc51e8565215615c401683eb227a026c37685911b421124486913b8d2e44ea89ec4c30de216fa892c2ad056a0a7406f46ed926a00b4377809b22523e5c26f8475147a11242b290ab227a0cc438591350dda449289eca3d0aca1bbc85585710c76170412182b30d1a44ee89a83308137115404d51358d2a27c414e807c813700541e4809a9c4f253c5cf896891d326944ad899d11d21b5a377c333147a44d41bc8017002a389c01684c10ae215941f586e90dde1a54151800709e6057489cc15f056944de4a889751d8225da89ac333005a44a42378a3d1c4e13042b286e90dde1a5435586ef02fe24d4448829b21f944ce4b6843512f543ce03f8b849c4f00b4713801508aa43ca898c9671a2e25ba896c933164624c219bc7b3066d422e0ae815f0565389e199802d2252138451e84490aca4294713912d0d2e1a5460c908aa25b00b47cb84df08ea28f422485712259425684a8932a25f26644ae897b1902267a896d0a5066244b413582650d1a094c158830ea25b1c2c198912b84e61bca713c02d147a15948948449214a15c48958e2721d144ae7cb84df09c211248528331010e09cc1358265162e19ec12984db0dc60c3c4488134a2532bb40165127836601fa845d08b09b543e620b8010947b28f401690f90986429c0bf8330a24b34ac37986890d1a3d9485584cb06623c6c890c0c300f9447653a89429fef09cc7fb4a3d947a0cca88cc4991e26136a51ec02d04ba137c237836121f21ba4377851921d2338c35586f10dd22e14132867b147943e612e8449005a43ac00a90f3869e026a875c02d217b0fac1bf409b8136136a852c08502ee41e658b84da947b263c4d187db13390e0e6f78b8e866f25ac3ef897884bb00b4118c3eb070907a667186b3104620743ee8a4d217e156c83c409b82a605dc09a402d83d2026c01683830aca15c4855823106f2112485e837b066e28f488d808104ba163432785c1042e0b740348acd206740cc2944a3d866e42ac4f98fd115f2020410b82d50b82094c332864e866f112419b86f10dde170416e8694866f11247e88af9042e0b7c2e086ed159908c619b817f005a026c1c18565215642940f49109147a105c008823104b942961c18565005a026c19b86f10dde28f42e084cd05ba2b3219bc02d0136442419b4ff39d2e0aca1c1d0eb070600b485290f9013607a485e911b09ea112418b8db9147a136430f84171fe60b8400885c51022097429b86890dba20c45cd8acf21e63fa2875c02d214a026c37890eaa1f300b404d827321d736e451e50a5a1460e0e016809b03d20c448528ec5066e0e0c51e841721d528f62df85c30d1e0b8426c438384e626e403f433789a6135c34782e10b8900b61c190f9217a026c2b290ab005a0cda12ec00d102d00b687c90bd01360e0c2b290ab03d20d841bc802d1952003440884f50dd21bc428a85c1104243a4110838f047e19ec00c842907421e643e98b9e805b11248558af9147a044c09a87cb027a018c0a88f5f0d9a170440c802d066d08c62c6864e805b187c51e8811007200f401687c30f060c5c524863b0dda208400c8695071e0a3421483a10f2a1e4c610877d146e371440082cf0592162427f85030caa097411887390bc61cba87cc09b0706159485581e921f205fc65480111d9943e604d83830aca07a47658ecc947b115c51e800ca19305dc03e845709a93b3688490f906f936de75a8f68870707a404d8383217a0cc404d82731b6e429a446c98f134a43244d1438386224294853838321ca134c65484171d9a019c7b043838622223400884d907061a3c87cc0671ed1429e1398cbf1ec1026e0f4809b214e43e41bc901d0266387c40b50f983d2026c2b890a7223a43e488c85912212448419c5123973a345a890cec521ce356288cc1e9013615c4853911d2231447e4f990db09a5446688c90f906714476043826b04ca436458b8ec509b201fc16a812b06ee441a88dc00d081e3b1622b8ec4a2330cb45c2832d21f227cc86d90e71aad445e0668478975b0a745d65115a2261b5c4178a6d0d6e2482889c99b134e257c76089a0a223128424b84a71be1440e4cb9103134533ae21a8ceaa21f0ad484f84d8a21b) (q (ReplayFast.packedGroup 6 0x468e269919f87be44366f789349cc7010c0f942c590762d4c366802d08661a2c2278457058a4434732919b09ea265c4ad89791cc626728cdc6fb1a3a135a886c4490d160b2c2b2802d1c76468a162c2cb1076113c22486cd05de2d4c2b2802d06c2146c7de91090b8a135c0ff81131292256c4bc899d051e10a41c7831907420b14820c77b0f2508de32c82370ca920ee41d869308920b2c2b8837d208e41025f3c12500d1294e214838f0fbe294c1d0483b805a2f9c28d82cb1c323ef42b8856506c220ec26a83df025e45c403e861f0b764434346869b0366075c59051838f323012590c95b12f22674214838f16421622886cbe70a3600b470c8fe69f7b146c0418085162e134c3458fbc9c33146c042802d1c721a2c41d84d507be2c5c31d91709a6b0034094917d00d12f9e165919b089215c42b2802d1c32467c8d3868d0d362f9c2ce8449138e1c2c8c1800d0c8e45f48ba85c10df234d423c882d09a212bc88680c2a307460c6ab51a7a33e3864016870b0dee1bd43238b849c33466c224802d1c32469c34d9096a34f45e428a90969c330b2c8cd858f008a112480e909f08f215c42b2802d1c32145428c84af21d2469c37086eb204e19ec8d58cb3050219ca8d5c14d020d469e2c78045213e1a5460c814d2343409c0834e198b1e0114224901d213e11e42b8856509a645e458b868d0d36021c81381e3095e468470c519b805a466c3458457234e38ec6ab864721be43628d3c44f0866469c27a8949132e256c4bc838f0a7e0a3c4f251a992c22c3c4a751a78d161bdc71c870aa3370b2c2b2919b138e468a8d2c07f04412f9e5f384d2a3474424766918f001d466e8cf919aa3432c5c0438063025208940d990daa337466c1b09052a33f0b2c8cec58f123d466e28a910909a53fb67f681b8a3330a3c3e051978aa246560588038a32704d410d841709ad46464b290bda17a25b28bad18f0782437c2e0821122e9463e2df826d0b8946364e28942a317189c6468946939f003476a800f139e3fc28c2c211230a01fa8c4c5c3010e08828c3c647197d46160ef81b2a307191c86f807ea303252c4e289a6a2ff020c327917085970b2c2ca517d8c8e08442e0517b825e01f28bcc6fb1a3a134a710cab31c4142f60b58968a077428c80e904308f134762088b168ddb090c159440ba146407423c851b213d0b2e205903b0dda2d4c85e859b22ba01941ef915909b235e436684f5022632541778f9f0b8607fc4d28949063a323468e82caa17b1a3c2248059062222d281dd03b217945de82382aca1bf154410d85c0a17b42f486f516d8aa208542e250dfa2da102c2cd915d00ca019c1ef838122b213648b98d79192a004c7cf85c3044211e4043828321bd45c6092812f22e201a28bac0690442034403f517389a6410c26c516da17a45b28b8cd2b00f945be84f82b2a2db102c31d8db906fe16fc26c883b0d22427c82382af126945ae4bd8b0f12b9102e81d840aa2c725d48608a9ea10340746d1904382f2427a205d0810dda410c2058db906fe0e0426c8065192a02cc6d180c109221a72840c40b06c242044d251618dae1b4c31690c09c430c948b0487f822221fc710810ca17f264c4cd89a7217e26ec5865161928632444a241e183c2089c13a515f863a250a8accdb906fe0fac26950eb863a252a860c31d128942064a483252101102e81d840a8ddb137c5754673801a04d224ac5530362003c0d686430dea19c413a440b9b720dfc1c0859b00ca0f941f58f6b207a20ec2698135001a190c141867b0dc203020f4d11d0d6e2c34502402d805a0fac3768673092a11541a7835321f242940f4857106f216342c890eb0816430419c51578c4e18b44ca5095a12a2f4489650c1a2d23a5c1828c7e8817115418b89df00d204ac0ae84db1fe6444c27a86d704bb20bc536912d124107a6376849521f211548528353069e19cc016836104ba11bc26f840b21d642bc18b87070d5607a434c906088171bb4339849508aa0d4c016825d1f2e43e4852834d069e102c19c859304ca456485c81d32281102e19690c122c6284c2058010a1d711548b1869722c1125633986ed005a0fac474849521d615942b885911b4211247cb915f2291125601683eb0ce623a437690eb0aca15c42c88da108923e5c852915f092a0ce28aac4491f9a1a648ab849c892b1bb4339802d07d623a487585650ae216446d084491f2e457c23a849522a9457e19686970516450434a507999c6208c41287dd0fea156c4c58c971319074e14c81d291d316341bf46738dda00b41f5907908aa0d3c1a690f9214a19cc2b888e913be0c1469291690022457c218870922c61b9c20c515fa0f21bb422a90f9214a19cc2b8802d11d2277c182916916aa0ce2474d0790ce60de4376845521f242941a7802d07d6457c474516984d6099412948e988aa0c5c279812b09b613d48b188e8a2bf19cc01683eb0dda41e41a7834d08aa43e4852837922be115419690c1002210248b3c4db22cb054c27946738ce6165287cc353069e11542e290ab13720b8426d817f21f1458e1968519002119ce83c8353069e1bb4016825d1f2e453c339516189b60b7c34a4673805a09747cb90790dda0d3c1a684df08aa4294339915f8e0a456419c467388aa0cb486080110ce6102426d859b05c20b5412981c71269) (ReplayFast.packedGroup 6 0x3a6c40b50c7863e431a507ce1906fa0f942b8856503563b140168a0f0d2a134c37585190dc243cc33d9019001e474e13181b2941f1a2c87d8e390a32133c5078d56a3a318ec81651bf83561cac2b2802d06223b148df9103239f3a6c04091cd8b7e463c32751bf835600b41888ec50e560df41f28565236a0e6c8818805231e3a6c882c07d1aad316e62d882320d72e6c4e9431185320f7c1888e970ae20b945448ff30266192410b821321b506ae0d5910508922bac51e906b11d236e4032806707d6472c25186a309a613646bc8c950a52004c06080870c7a4732579c08715e541ce8df9162a0d706ac8828aeb147a36e41bf806500ce0fac8e74f31a0de4184798906b20e5473e22491cb09461a8c26984d91af2313c64a85290026462406051cd8442170a8e5c44922e611e28dfc92110621f7448d8c911231441657583809e1f264c4d38f0f134138867108e6295d706ac2c88aeb220a137c366837b232737bc486510595d606ac2c8858d0ae2159451e83611b422bb4884806523261b1c165869f1862248c4879157138a418e4188e7398422e6c8318e731695427682d89769ce724441c7891495ff44144b74aeb835616442c685710aca28f45758aff08ea42748e28449237e472473986948fcf0c7c3f351c9a0c2248c8ab86ef105e471e53682c4a37f11248df51c58d1a0ac257fcaff213a06aa8e1c44922e6407458b91c1810a427a8d2c699094642ea57fcaeb089206ac2c68565147a2bfc8bf84490ae240746bc91732382469415a517fa31e38fc5d44aff835628f42b285710b1a2bac1bd84490b2245fc58b8085081e2bfc8e0c4490aca407434a909f0d4611e28bfc449078e46fc34686a30d3211e415680db22fe0c4c57c8243189e17028dfc89113e21f5a575c1ab0ae215945758da0a37310d489b4aeba2122bb42b880650b22411c48682cb055928f651e81ab0dfa2d3c36386c907d62bac4ef824d0aca368251ec02d035628f48dc84490d2e36e41bf915900ca0fac7b5851b0a3245cc64a867308f2030432386a50de946f65cf8910a37306ac34b8a3d089215942c88695237224328ddc00d001e0a8a8dcc89105361f5a51ec38106c206ac2c686970aca2bb488485711b4201941658695089e16448bb84331479294e49d893d128e294c49f4a3d947a11744894a3d8f6a1ecc3cc8823221a467a165c69309b235e460c41ab83560b2c26f8aec85970b2c8ce8a3c97e7256c4d289791f7a2fcc54f51b794da443251eca3d134a267431389a32347252457acaf514e928f601681ab147a0b2c57691b5073611d422483eb0ae215941b08979233a256c1c78431133a10a41d08793146e24d46408997100a468c15851b58d36423461b84150731467e4bd899f180a2572886c6b705ea249246ed12f058b1adc3598a050b9a29d44a341ab858a467c16581ab0d9a23741bd910c91bb26944cb836122124674316895b12920bbc4ce842911ba25e422784d909a6044c27a8fa716dd46ce2488694a33f0b2c16281ab0d8e467c2c78708a33f1b1c36685650b3a467c45a41ab859646740d54f9f9f3e26928b1d1630c5a1bba8d8c31d127546ae26b91ab026933ae4cb895b12d633ac4bc51ab88ae134a0d5c1ab058a46aa8d7c49b235b104c1cc51ab934a455c4a4899712b6268c4ce84290b9a2a4257fc68d05362bfa731cc8d1cc625128c5c2ef018a0aca8bac0b900713d4e7a98932a24f1a2c6bc5107928a24ec8d589469f7b413c4d24f9f92920c948634d339a6625ba766d18b0da5398e5b789468357398c16585651d9a112471f82c50356163c7cf4e638596159476684491c7e0dec16281ab0ae243a42c7808303c611246bc87052082187c33285bb1cc62be427a85171f79398e0978e6300fa0c3c14d81b29f3f43a47cf870520813e7e31f8f9f1ab1410680c85c09f7b2694377883115b22e6c4ad8dc712f11bbe4e286ee9d9b0b2c0d5858f0ae21594884837d1d9a17140d791771219398e8b881250b76441a0d5c2c51f7a0b2c2b8856506c216748c9844906f638fc8208449073246b429491270d1a468c0d580b5017600348d78a67031906ae22482a31aae06bc0d590df04ce094c7318069094a035c23c512788921a548938491001a11e48c780d122ea01a42dd826704a546b61cc904108922be484f8479236212946f884a10d1a449c00681292359449e10d9126a3631a7434a91a31269410682091b09c7f0f1c71f421b843620ea71ec3c71c7946c64ad89a5133a25e4214862711b945fe8bf909ea35f463c2688161235b01a4108827f04a5464e884837d1d9a16fc2e2918f00ca004c8c980850c9d46960a88c18a3471a3414d829d226a449a7dec30f208e0b1416585710aca0df42248fbd0d1a0a6c14e91350102449a7dec449061e411c17786950d3a41047de80d308f2124426a811302a20c4c12185c10c3e25247d489a49f7b39947118fbca24f01fc6ab5041889e02148bf851709a93ef641d821b0486469241dc5c119fa449c32742c585961594016883b0d8e1b345a982c520823ef48d3815118321a5437091a2a357320449f506392ae33fc83183a0a34f135426c8519162d410616282cb10761b3417786c716a615941b091a70a2a1b8437286950b820a340ff899d1292256c4bc8429071e0c641d09041058d469e162883b0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0xb9a00dc5971966283c18881ab005a15942b88e3f0036163c81e8e919c060f7c70184d1092a3a4441dce0309a2125471f8ec305da085c10e806902b6205c41d911a9d870a8416b807f1d8540f681e8e811d23199440b4e819d22473200dc5971966283c0d58311005a006c740859ca07b0a7c10f8c4d03653a067408e9189a23d541734e819d8a35e4740401b8aca165c6598a0f035600b42ce801b1c060f7c26884951c06134481982ed1d22085c0be807d00d2056c06150338542205a748ce0309a238fc56682ed042e087481980689c0713646abc2db0b89006e50785651c7e06ac31d851b0cca170486f90e900fe006c56686e12081125614f8494907705f406146658a360a840998e2d2235165e6598a0f03560c4401684d309aa3f3c82583df078e085c701859722ba411410b813113e6282412686651076154485b466582623a446ab45979c0632cc0d58a0f1f9e085c26a813109a60f1c0168597207a0b9456181d30cca094a81ec9f31412093440b8551156a32bc0074e8f8c763a3a701c311196606ac5078fcf042e00b42b285711c0640f4822cf5505c940f626983c709aa04c47e789f3141246146ab4e03835632cc5078fcf042e15942e085711c06094c33282670515380e65981ab141e134c1e384d502623f3c10b85650b8233f42b889f31412411440b4cb3a0aa40f48618cb3141e06ac01691d91a3e13646bc91d720fa0e043668e0305b6198c33881df237e003a0efc1df04e94776316891aa3af283c0d591d91a3e35e481e90c3053e32cc016836123ae0b9410c800f0a263cce79989a4a3af415483e915d00ce0c440d58a0f23b2347c8eb84d8a3b7264c4cd8b45134d47666598a0f22b1474e48c8921168a265a649c823103a1f745268c9321e7455c369503da18632cc50781ab005a469c098905520fa36e481e800f0c8608640ef828304e941f6659859aa0ab32cc2ca4e19932e268c5a2898e9967283c0d585650ae2430c14f90f30b1e386482a86cd060a0c1c65991b32212136416d81b303ae13d483e89a4a0ab15942b890c321e6163c70c81ab141e0a7c34a90551a3e35e434e829f0a2643a438291d299d713d467551d782560c5270cc1ab141e0a7c34a8e1920aa146437091d5a1d2474a82ac29f09a646cc58b8213010e4152879c1ab141e430c01690f32092159414f86950ae216748cd91b309ea347c26c8d79025601a41bd91d5216633ae2898ceb134947560ef869d0a26328a8d9c4d309aa0f7c0958068a3370a7c109904505ca316e0eb82ef18b543ce0d58a0f0aca430c14f8571005a469c09890f309a61464859800f03be1672879d1a70256159414f857107be01a4109904505ca075c177830518b7265c4ce8c5b1345430e50781ab223e347c83bcec5102d412e50781ab1f9e2dbe18286cc94f32dbc3118a78a08b084c0d94a0f88920e042248a0f08ae06ac2c89109208a3a6c3eb5045941e113c2c68311208a1b1c37e909aa08b283c18890449eb3255c7ac8994a08b1634227836121ee37468cf8ac5225d283e2248a0f070131260f38274941f115c40b844f0892312488481ab1d36440c8ea844922121a4c5074c4988ae205c22481ab221215c474d8c4916a6113c8d94c49889244240d58e9b089e1b34349868b0d1e00b41b0904921e60bb40d984cf03ae1bec30f8b20892b087c1764311835600b414c8311092a0fac23a8f971d2e31247f94495862211240d58299005a0d84395904520ee125423984a30d4a1a8c6dc837f22b20ac434a8ec500ce069c0e888110ff6206441088b90b2631cc00c838f0c3e177456b44958622112423c80d31d4606ac8229077005a36e41bf91591ed612548258dd11171412e34c8513073237c424e4dd1a08a0d840d583110e56112483b8ea3005a456427a8db9092a3a6c6e8859306fe019c6bc82990a52021c20b904b03620b94177891912062d14490504b8b260a6485c828721853746671906f215e455c369904b120112562248d7908f2034c75182990d2e146434a880d0d2e1cac14c8e9b036212541728909215e0bbc4808dd113de2094868504583560c448228473233636e476282990b360ac40de8816a33715c487fc37b1fe54116188844908f2034c40b81ab062211240168ea308f2036c069907723360f7c26980430b3635e487f90451d3640f48dfc5132367431c4d2519b85323a5c03482e50426205a87fc59520ef15c41bd8e98a08b06f400781df050607ca188caed03560a64016831120ee0e042b291b30ae21cac1b084ab0b1a164435182ad237e1a5417790ff233641128d9c44f2366134a83bd07707012d165a28c90a3a7003c8598caf04c619ea83fc31f20fd41de0d5802d06223b14395829906c215942b890770b1a16446d0804500ca0ab417791d3239e411434a84d31af21a640b98ea5143d4116219844f20c24114830911322ae2f2c5a351d38e560a641b08697236a1a548df90ff233743cc8e981b2a1e70b6c10c919b207e43ca8e9c1e3035232bc17684cf0df546fe7628e9b0b8a206c408801910420b6c26b84f501111f9e4ab8975071e1f9a859d0b3001d43ce28d800ea0ef15c42b281ab005a0c44762872b053246fc2c7837d00ce0f9450790f323aa113c269851320ee1944657807ea0ef1c1480c90770cf6474c03f51d5934a3ef467550f39d8a) (q (ReplayFast.packedGroup 6 0xa6434a425d80360d3c22a84d9025635e40e984f506a6086c0a6802d06c23cb404385970a521a6412e90e3215e435c7c2903b02d62e4a12ec591207a444c14c825d15bd3cb61a784551af213d41b08f2d002140ee4cc895d12da418c4c84b939316188c5e44b2da2262c96879883106c239ca2cbc36106f20dd4034859904fe13bc82f82ef1649074e0a68b2d03a50b2e34b8b9283a7006c1a781d3029a164c2c680170b2e0e140328067208e0b2c0e88ebb855a24322cbc02d00360d3c0a683530436074c2c9858d06c2165c25186a50d462c645c9c5190a361bd43218010963341cc83b4597829a006c22a834f06a6086c0e9858d2075074e0a68b2d029a164c2c684f500360d4c1a7845506c235e410d8ee903a6165c351869505322c648654597829a16340e9838500ce006c22a834f1af23ba426c812b06a6086c2c984f5005a0d8486585970d322c6414c90b90d552c6648c892121062e4c3ec45978b26163400b8529010e088c75d8597053242e20e9c01b029a11541a78d791dd2136409583530436164c016836106ea01a40e984a31631074e00d834f08aa1364095837500d20d4c0a68d791dd2086c2c9858d069a00b41b081d316332c644914ee98a323c2c00841d38d32455434a8281041e0b640e9825296331b3c2c9858d09ea14a411382991d2e42e4172823f1765165e18a82e519c60a3449089192106244c48a8ee90fb1089e49090891631053600d834f08aa053426941e79cca45ba0a6c01b069e115400a8597029a13646bc90e0829b006c1a9834f043641d428a814d0b2a0d841bc9052829b41d428c801b08aa0d3c6bc80110a2a005c1a9821b0b2e005426c8c9500c6089c0a68e6522e600b48ce86430b360a0c13a81e703d60ad4813810711e941f618c8942a0eb165c83a5077a19e253283ac4f5134a41964a48d651345418e29d86231d793ede36683751f6d165e2cb8ceb8e5624d22cbc01b069e0d4c10d845509b204ac6bc85970a32145400890e919d6165400d8455069e136409583530436165c28a8d790a320044874802d19d6418c4d1898f132e256c583896aa0c733ac321835306ea166c034827f0cf6417c37082d90d2933ae1b0837906ee01a4829820f0ae2190c140867b04a61b8416c903c98b73a5c17245978b2e223400d834f06a6086c2cb84ef08aa13640958d79005a0de41bb859d19d601a4008827f20be083c62d8274a0bf083c62482529d7700441438bb28b2f006c1a7845509b235e41a9821b06c2165c701d07f13492ece20484170cf5283e1778e188b2f04ac2b8837906ee01a46758011041e0a0412983119d2e24d210dc4551af238fc8c780108037006c50781ab0436165c18884d309aa447c8d98a09162e0b6c126808722b2159483a43118b2e086c00d8a0f03560c44016836109ea347c76284d91af20b6416d8e030d8e1bf434f86a50e0642e481e85371bf206b42778bb30a26003c13a82771006417c4af8993134210a42e586211d76196282fc80322ae1b4c41984c7126629e432c85cb08522552401c99b19fe26548ab88030da52ece1b08bb320a9415e4b9898d13262b048434bb3a0ae257c4be899313420e3c5d95057a2ae1b4c41887dd1736421c5a58c8f0b96427282ac99b12ae25d44ca915720972b045674e038356165c507821b1a3e136416c812b00360c447018697207a31f41bf503d8aca1a52785c6970e023032701c1ab141e006c2cb821b1a3e136416c831105de380c16d84f506c23c2c81e8b2599c6476c8ab86d3106220bc3ee8a6d21a22c9281ec4f50aca15c42c8869503661a640eb8fa3a0be248c8ab906515053c2e10d81ab0622283c00d85971a3e13640958c7d11d1380e68f8ec5101d165e10d801b141e06ac188802d0d9a165c88f91b3053e3e8a2cbcd1f1d8a35e42cb8519101e0a7c785800e8b2f347c6bc84f506c2165c701829f05ca08640078f2d8a263cb4649d0af19c6415c64986b29e5b0d842c8911322ae418c3694e039a3e3b1485b8ec51c3d165e68f8d7906c216342c98597053e0b9410c800f0a2632ce490892f1272249c498892b1e5e3cb22cbc5931d8a1f5a10dc01b141e06ac0168cb30b2e27cc26984d51f9e412c504813105b6093410d86970dee1bec2db90b884370f7c47483c71c06154410d4e0387be23a41e3807f0c9e17042b290b68b2f32cc00d8a0f035600b482a8597060e0c1436380690dfa1a7c35283df1d8a37e665088b88b2f00b40d590550b2e32cc177801b06c237e433280191032387c3fd85390bba1af26fcc02d035641546fc90771b7237e601681ab20aa006c50783110aca38fc70191091d8613441768acd042e1a8c6fc815b14ed32ce0d58311005a31043668cb313e6203a659c02d035631041888cb30cca203a748c2e30b8932ce659802d03563104748903d20ef3b1485b50458b8a0b8c34a503d89a20b9c15090b69d2332cc01681ab1882283c18885651c7e45fc26882e705d20a8410e807d1ac132ce01681ab1882165e00d858d035636e47628311010201fc5078d791ac1006e6598a0f035600b42cb9055003640f47488c1b20ed40f601681ab1966165c82a9077196600b40d5859720aa40f200dc02d035632cc2cb9055208a006c2cd50559d36134424a4c1b8d22134460d5045a2ba0f7c83b4c41853e310281ec4d12066) (ReplayFast.packedGroup 6 0x418458c841900fe083c14f90b305ca075c17789231f461adc8ab9067104641ac3f34bab8d322eac14f903c963313bc1cd84191fe2003c7f4915700322044409853f2095283e0a6817300360fac2c68dd51f9a164c26f8f9708ea00b41b08a0f163232cc592cff30532090462d4a0f829a006c1f58e48829b2c942ca814d00362c9426f8f9708ea05cc01683611c721a346e8859b1c0624d40e38a0f0565380e31d89b89ba3006c1f5837f164b053400d84df08de05cc1f5802d0aca0de48da81ab164a425c26f8f97229e132c7458fe6964b006c1bc802d029a11bc8da81ab08ea13840b983eb1c72163c7458045204e04c40c5810911e505360a68b250b2932f626f8f97070a1a442a88df7026642da592c14d0036137c7cb846f089205cc01685650ae20de40d5838523362cb40998bab212d0e168a7821709960f1c0e98df71d860ba20a6c01b09be3e5c270846f089205cc1f58361070a05346ea84970d122c941a79119229e380a649c20f22512c961c2844902e6006c23783eb029a375424b868d0d12137c7cb802d06c206ac8ae8e8b0266132c5d5914f04260b9417791d2829b0e1400d84df1f2e11bc224817307d600b42b285710b1e0de40d58b2509b604cc098814d0d1a2eac10981b303c61c1404391d4975700f401c8498964b132c6b88e8b092d0e1600d84df070a3e5c23a8361164a3ccc1a9834f137227448a7861f0486090415a8fbd20ed2c9600d84df070a3e5c2248173005a0d840d58b25165a04cc40b829f0426283c1724b2d89b6074c6fb82a121b52c967cb8217164a1a442a883371bed0e1600d84df089200b42b2837903560e1459289a3029a1a3417282ef0d6e208c5cd89a512f2256c8428996964b3e5c2e284cb20650e161bc8f9708920fac109814d1d160cde0998816829b0534150903c859716341c24227848617120b9c2cb02e6145419b8227003613d41f583850b22248c48e8adf11d320d4260cbeb23790b2e00d84df066e05cc28a822709860fac1b082cb1baa3ad4812918f20de338c27a8b2c8597006c7cb8513066e1a6426284c1005a40f41bc8ab9035640940e982a100fd05ce19b801b09820fac165869702e6277c37e86c9060a28f400a801706a60e0a46ecad1071e2eaa387c9570112259a35ec93b011224f20b9c01b07d605cc1c2801b07d600b419b82cb02e613cc0af815d0a36146434b8227098613041b085650ae2164481e8da1002a005c008918f22023744022815902ba1b6414c826d115a31cc3528109123623ec49991b90e1d05ce11382cb11d2006c7cb847509c211bc28d8519005a131426183eb06c205cc51e8011230e42bc67184f521a61f3c3f288dd10461f742ad8955173e26320b9cdf70d22453c6fb82a1115a0d841bf8011041e0ba41778173021642bc67189090d7a2402474c01b1f2e00b419b8697098a130481e83790356074c1508e1e8597006c1f588e909be0e1400d88e909be089c19b84f513be0b2c1a98af3227a2bfc2c88b2491d3006c1f588e9070a006c7cb88e9044e13d41b08c4f197a324a165c01b098a00b41654cbd8036130c4dc85c3042e06aa596d0d521e523a611383370036130c27a85650b22313c2df8b2c859706ac0e98df7054222e2113c33700360fac016858d0b2623a41c28045002a11bc27084750596089c34c8517197a03dc0b9811085971c04165422780360cdc2c683eb070a137c7cb8593098a00b41b08f9f163213d46fb8299044e42fa7cfc01b066e16341f583851c933e5c23a859311d227441218241056a243219bc3371f3e145472484f5133a256c4d28b9f153643ca7cfce4920fe13d47a4c96b12f22674044895a9c930cdc7a4802d0036131484189df20ea3e7c8318a0704aa08ac27a886f115e239c4cb89a512b6458429f8ab1106a2fac2118d0b1c9214ba503c305140d3e7e7a4801b210613944ef907f066e41d426283eb005a3e7a7a4c01b2106277c83a85190a361bfc87480110c863d227cfc385002a163c25581731f3e01141828a8901c64532843c62d04ad420e00d83eb20fe13cc0af815d070a15c415a8934971f1a745c7507f866e006c26f907506f23e5c23a8361126a283c801859a866f41d41a9801b09860d844dc8e3d231e187c831801120fe146c27a89a50da60cdc418507fa0ea006c2618353231e38f4008851b09be27447cb82410486085c23a89b90c3e13d415a90779346443440e8a4d0da6269283ac01b005a06ac1f5837d098a3e5c819c1d3206637da0e9c29f04260bb20a6d03d053e205a00dc01b002a11541a78353029a09740e984d29c43427c73282ae9727252c4ae897b12da0e3c280828f1fb1102e2548ea284bb1b3436384d91af242e416c8e6483a7074c00d834f06a6086c0a68455002a00b412e8b930a32146c0088e21234e325403285150a36146434b8361070a102c25486a500861bd467e82670b32374487781f29c43146c22a91a7002a39941a78697002e15c481e910f05452e4e12e81d309ea006c1a78353043605345c9907506c2438c81d8e2121ad40ee857903b133d41d62c891131242243c18e82f5222941ce67190ec97270d3c22a801506f22e4a831c5130a2e0042812c5171e5b128c8aa4b9386c213648b98c95204a3cc212ec01b069e11540e98353043605341b0825d0d2e14546e890f70b2f))) (q (ReplayFast.packedGroup 6 0x3a0448f50cf839a277c6b950c3849a17ec2a481c51bde0f047b450bf932a33fc32a4e57938a2492266d19d22ae1334798856d133a252448f8997051e0c9429f89c512b620c4417883317361df43f884c702da1614623842507160e340ee8935217e172472b50bf8396267447388af10de12cc2bd8f8f013a1c543d083b30b4e17447c982c905de450a84ecb2d0ca9133679884cd14de0c1c8ce9142a1131fd44194f319e622692842c54907923ea47658f3389b6054c69f4f31a33a26743138f311292268c2b689c5105e29b448f893503963ccc2a490850af53cce4ad89490c4e271441984c71e65096e0e5854904b615ea842c5c90011420e2b785fd1d2541fe06a82b49adb15042c149ad889226b21fcc3f9080220045cd8b4a8e5b1cb46b64db3a0923e5c6d94f498892036c7a4456d8ada006a798c4cd0ade3cc42fe8d3f126a04ac14c8e97211641de17585b51d8a1364349845505d6087c40b50758dae1b4c3138f849fbf019c7ef506fa2ae1b524e1c4c714bd0cae29f862116462f2478e8823104a207421c843b1736131c5268b3b07f21b5419589c2a0d71b54825c31f134941267cb8af8a08b446c4f94aeb95d6439a7a5c5191e9540ce22a84570fad362e6c5895c899b4674266914520913a060e489df209129fe5268a7f1a2e456a5d8c2a11761387e39581cd13bd133600d919d1e62152470f84cc907711547d444cd907638f48e683c109a20f2440b82a11d02133474b82e69d0342ac0bf90309c3f152414f8e9b043e3e8c1e083c70b82070c034864f025642ac24a483ba1f63ea470f8816899b38f48e683c9099a130c1e0883b1d0140962e090ab0c9d387e15081331ce627cc26d914921560f041e380691c3e00327d4c3c906be16fc20a91cc9f473a6c10f81b3078e17047cfc2710c9d3dd652c86d49e933e5c23e428b853204cc14589f29e67268c52f89969e6346748814f1788aa1354269812b077a01a2783c38717753b0e0e4857a9ce704cc4f98df705ce136c7cb815f07c213ca114c12b0451392600d857a835720f40d581ce9c3f05ec0ae80c29c371a4c176405f8c7e017a701cd71094137460088de71c35365e1e3863d0b7d32f623b847d01b212ba632c6390e71316e14c8449002604cc4f980d3051613740e68ff2975737dc7cb4b8f849a3e5a575c3c30101275e1e180108acb019c78b42cb8d1205cc250428b89b60f8474b823195120bac13582228453093418a41ab849a0ba20b9c54b0a9a00e20b6cb4b132d053622a80110262136a016c95f1b1e268200dc14d005a08c400d402d82e600b40b68bab13ae006c5d5814d03562bac0b9845502da13941a784db07d60b2c2c88015026a020c1458017010a277c2b88565239a08a48c9825296431a6425049eb82a6136a0b6c1ab15d60d341a78345029a05cc0168361171e3dd48ce816d0df6187c4ce886f11ce25ac4ad897916420e3c21484350112365c27f89fe82db2e3c00d8bab13be06ac57584550aca1a340b689b913a2090c4f5416d971e1a340d58aeb005a006c0b9814d175613941a7845509b63c4c00a813502da0d347ba919d0b3a12ac041808513be005c2b882290c9a1be436182ad04a6038c0f88109120d2e3e0a68c5b171e3ef47a44b8f829a006c5d581ab15d6316c2b88017069e277c00a84e508aa05cc26d813501061a745c78c6513a2090c3644b8f8ae2159411483eb171e0e0c7ea800698b7006c1f5857103562bac1a78bab002a139422a817309b604d40b68f1302260d340a684a122321a342588c5b01c6324c2c787090d920bbc4d2899d1292189c7d44cb3863a37ea649c045020d316e6f782ac975706ac575834f08aa05cc26d801b02a605347834a3da34626920d5c5710aca05340b9801b07d600b451e81ab1b42335488484550dfa459a1c2c07f0c9906ae0d5801b13be28f41c28565029a05cc1f5802d22120df42188455069a136c0988bab060a27ac64982e497570a6449a4b2d8852253a51ec3850ae215940a6817300360fac1b08a3d0b223684022910908aa0d3426d8153026201a48a79165060a062c692869f0d4a444475288fd124639cc71a4ac585320ab251ec385003645140b9801b07d600b451e80690256057c36c82e70d260a7c15084db21b60f241e3821d220928f600d814d07d63c5a1c2c571029a05cc00d83eb22120df422a834d09b6054c098806903560c14692866f0cc6324c7ea41ab829a006c1f5910902e60df422a9166829b05cc00d83eb005a0d84224846f09c211d47cb84df029a0e1434b8e390df6187c0d58dd51f9a2cb451e8015069e136c2cc8f13026a0214041816d0c9a042c4e88043048608fc12082b503e6075c5d5897b12ba26445fd8ac5233d2eae4978e47236e1f92596c14d02e6006c1f581ab1baa3f341c2802d0d2e1bec30f8e3909be3e5c23a8449164a0d846dc8eb509b64114857909512f62574794899083570e140a68697089216441bc903d0356283e14f82a10fad1f9e0e382b0870b05340b9801b07d60e146ea8fcd141e137c270844906c21f9c0d58015069e0d4c26d8135010a473479847e7829a05cc00d83eb070a37547e68a0f09be00b41b08f311f2e32f410b89d0870b053400d8a0f09be3e5c237844902e60fac01685650ae216441bc843103560e142778b2d0266132c0988bab0736) (q (ReplayFast.packedGroup 6 0x338c10a896b06da34546a184f516b21c84418882f0fba2e6c5188c8f02da064c2e485d7071633ac3af89489a87133404e895b131e25ac1b68997115e21bc671904f1292343c418882f0fba2e6c5188c8f02da2cec0c985d707161d7e0dc886d0ebe350c3e04d0f9a1e2522827c4cd042a027468a895b131e25ac1b68997209e2d6441887dd191e1724675504f9a2a3ef422784d502562a546754d1592d6265c4ad898f115e21bc4ef822b20960db468b905110621ecc5cd845d16761cd60c9886c8bdb0ca48c641459bea2c7a04ec215099a02744c7895b0bda1cd44a48145126a17d400d90fb1cf219bc868414589be05144b547358bea006c74687350bea3a347dd45eda21e256c266898f013a08542fa906512d617b44a48145222a20c456c8dad12f2113c26983c121f624d20a2c36d11ce21bc2cf86b10ca6277c1158c8d106220bc41a87b317b62fac23384230a5e051468a45ed8bea455483589df21a627cc34785ed102d3a364ef84c3098a1b426a2cec510351cd61e083f10cde1b1a368c305042e453c34882ea8bdb1b1c10f86630b81027682784cd131e085427a85f5221e113c04e8ecb09aa134c1e083c71ae20164331917116e240c440b8129017201a425082111d1902764ad84f520ca25ac1b688e7115e21bc25989df04561414283906b1292027418e80a58a721b54418882f0fba1ecc5cd877d0abe351422e409d89ea277c832896b12b6141c282822b09c614e41b688e7115e17d42cf86b10ca6187c36886391a561cd438e87570e961fe404e877f0fba1ecc2ad846708ba17b405280510191027649a906b1292113c2598def1cba071c7ea81ff04220a3c16782c702260bcc53984db024240c41e4809d00f941ae14285f522aa0c148dc50658bea006c22484df15f2134c3668ecb0d8e22241e086630c9245c4182909e9b7f14044a844058476345210ac4cd080a08544c791431345356e8438956842b08542029064842b443c4d184cd131e14e483584491b7e20c441787dd173629b45d382152316356c80accbd1269356e83584cd131e14e46df883117361f745d382151ab644a440b90b323b1356e88784cd20d6268c6df882f14da263c29c883117361f745d382152316356c31e863f206205fc80a4d5ba21e133483589a31b7e20bc536898f0a7220c45cd87dd174e08548c58d5b102e3b141e090771269462e7cb86b70bf20a1417791b89b7f41ac2248405099a1b4c36b861f062e476409982a1223244a46fb8af31f2e41148c5817d1b7e12bc8d151d9956a11247fc88170bf231b41e48f971bf9475e56c8b9b154a0e244ff848aa3ab1a048e9c9ff0b0d46fe6468924a167125432e813116e1356e2a8821f143a0a7c65685c1078e018c2e48fd1145e145c0da87b72165085622483c9042a04ac27084d8811b024c0468d5b11a5462e00d8db91bfa31b283bcc651f2e43b47a8806905c23d2483b801aa0d71014266898f20d624d288acc8d129141ae4d1896b20d635944a4506b9346256c83587bb105e1b4c36b861f062e43b42fb8ff91b5a44a44bc506b92b614e41b68a9714a229b451881b50d6e119c17780c505691016266898f080a265c31689a31dee20bc8354405926a101422484f5099a44547cb8ecb09a645641e09104a22b10142fc801b1f7a304e8008906937b07747234405982625244b589a312b613344c788e7115e21bc259832786da14e44de8b050bd244541938823103a1f743d98b9b0ef6101288ac36d0a7220c441787dd0f662e6c3be84059462117443684390326065472386d1080a3f1c0b48d44982724d44b589a312b613344c78c130b922c12609c29912b613344c7896b06da268c29c89bd160a17a46098831105e1f743d98a6d1462119c35b81b5231531962fc9114864f14142838dc3064e1cbc63286d4a373085c5d881bb102d304e27a91551f7a1414283844f18260f0419bc33709b5468e2248476958b0bfc0e38ac4a33f02041e6519b9b7222226a2c685087621b40c981951c8e1b4431c82cf058e1cd40a18d44a3273e5c82484d3078219244444b718aa2365c5b8800e9fd7005c2a78fea96e318fc86f42158a9e0f241af8b71195506ee0dd821504a5461e2a783c9108145be06582b0a2cf29d449d516594ea1f2a8aec3c11d353d161e0815d00d139ce1508e731e8a00328adcf51078217128aac54f0792365c02f814ca29b3d6c03451458256136a7a8c2991ea201a288ac2ff050a085c0e38252a0ef0a6474b90768f531ea488a5143a10e265a7fccab5102e153c7fc5129889e04cc1508e7314e60bb488dc517043a003255ac551053e2ad288cc2a11ce544564df842b030a14c219bce9b066d304e8768c1311ce22bc437861f0c7226fc389813d00d213cc69589f3102d26f62f389bd219d443e266859a9fa33e5c7e850c5842a4312882cf4900d135660068d58a1d30fdc2c14b0393be1184297852d04562c0a81cd0e918d240e287dcdef0d9943be3d3842aa1db3a5c14c90e985ce0b9409590d69087153c42150e38126023c29a50e18a0a141c4df8ee10e25435e10b8068a1ab00d40198586a1a7277c7e750d187820fc25d3c361174e006a77ec2411df9433e1b785e70ab5430e0c385349d9f2a5c5368ece899b13344d24f3181a62222740d0c3219d1336798856d233a13342a485fb0af6) (ReplayFast.packedGroup 6 0x2c0c4f98af909a62bac09582d5077201a449a8d6b83820ab2624c3c723b50cde04e8211065a0cbc81889a3131e199c624896b066e265c2e98b0512b50cde6cb868f066d312604e82111346263c196832f2062199c2248337132e2c0c4f98af909a62bac09582d5077201a483589349607137458688230fba24d45c081b51d310cde1e39155066d084604e82110dfe48444bc816d12d610d44a4898f0a72239c43786531ad6312427a8b851ca20a3c58185f52411312637f816d12d610d47568c489ad7027410886ff242225e40b6896b086a25244c7853911ce21bc329828f1ad613d45c286f11d1e2c0e4cb8741101227943e887d90f5e0e3c1c98b31126a2c0c83b4e8f84d63e6426180589ad7027437f865d13be397449a4d5f8dfe18ec2fa92090de52cae29c86f9189218ec59587e4965f31b46cb4b2b9dee265a108c94913460bd44c78539013a08444b586b7103a2cbc9088b2a965f268c4b5853912920bd435b881d0cc62cbc6098b2b965625e2597c9a312d6252417a88e7115e21bc18b867192b619be29c86b710461f74867881d0ef61ecc1b68a31160a117423385e90d0a10e416482c70282065480842119292268c17a898f0a7202741088b45165e208c40e8ad917361dec338921112f219bc6af8c498df2187c567895a8cdf2e6c3ee866e8ce308444d1898f12920bd459788230fba2e0440e877b0a7202743388c489abf13d44bc88e710de256c1c78ad106ca2a94863848a9893198c60989791292268c17a88af10de0c641478741058e10fc220822f040e1c62609c69b186d19c610889a3131e252417a8b2f10461f7440e877b17362d141b08c130cdf25e44d18b8106c211244ad838f15a20dac55286310c5e405418b894913460bd447388af10de3e5c115828f05922ffc3b18f928423252404e8997042219c4337477f85ea29b43be8009058e17246b54671813a13d49088979131e357c3dd87e512b60e3c55282bb091519be31d894913460bd437c86f321460c5c3448c6d0b8207fc147859b858e1d7441486b6842302744cb863b131e199c91187e50cde146c28a86e9170a2dc42cd89790ce2199c4ad838f154a075c13a82111f2e3fac624466f813a263c4cb92230fca199c4a489a305ea14e447388af10de48944bc866f1d1e07fc18c828f058e1dfc3ae895b0fba1d04414838f166e10fc22080091b862a942f4872f03b61c32337c9970cce027400d866f0c763d9448f899701363e5c6958817126a071c14e80d305613d9610d90d11ec9489600d8c13982624d2911c9491abf357c4d14c498cde199c00d90d1089232f41878c489ecb3d9457c4f6f87223dba046c08d1195488600780110ff53eb67d689df0c1a0c145aa5217a42e25525d5c4c51755474e31791d2a43f00541e6521d93e6486e2b2828aa433161c15e8808a42f25946d68972a0ef2d4c7df9076a42b24fc49d907b161d484e4b08bfb129d2d5e04280870c820cc437c46738ce600445ab465d8cba1a2c514465d8de619745a95211889e145434d91d11e9638e43218dd1241f14540bd81771c06136a595c4351655380e34d8e02a1471384851520d9c5a1a34606520b865a2ad403f50a38892135409290a31fab112426a909f08f9312603f8c4900d203444444c498ce23f541088c489fab08447ea4f65a2e2427c4444d499a9214642164f6380ca019c7b14d498c761bcc37c86891eca365c6a45209a412482a10dc54f0792086a611c68f0266308c5d8520b93be2d4a904c0630c761a247bd824316a9481e008920698371a2460d8e389e93018c7a45207801a4592902c68d055d480e08881ef0569474628a873a9ec747447b1806890871154421520192f629d449f5165a2ca20628ffc32f21620044006881aa2cf459c4ae51fd81e200e27b1c68907823d8a7d0c6e91f42136a12cc9fd098e18ac72382590cad47ee26f84490d961b1c1818def07da0f8c266d17311110276266809d0b2947e64e484e513ba1b2a8fbc217176147d62718fb90d912a362e590f30e4229e441881d704ee1f7454681f2835309a40d481e4a3e704cc04051f189c61b1a8f7c24d049207ca8f6c3c11f7147ae5269074a3d3272436651e78c0620b413f8f7b0b8a4796208864e98ef04ac63b8f50a24b071c89251e1a3c21b328f1c29906061cac8f0c2af01aa27227aecf5d1cf1477e0e38068a3b721047e851b99efe3e5a8c6c21f0365462e0aa8157055d450e47b8d1b1209445647b8a751211443e4bb816b12f5358e33d8d630b85431e31789fea0a3144c28b9050a0231cbc68c90110e1942ce2fb915ca10f07440d381a322b541de36586670d9941ae10981c11fa941961b6895e813b02744d2505196e23fc440a821d1761413e14f82ea9a2b09ac1734af780360fc23afc0c516c1085610782e482db137c57b80590d8e2a545858151203a222204ec4cd042a0274671895b132e18b40b684df0ebe13d45ac883117362b3c4bc85171a2a413c00d9081203a199c24880c11cca2bda827c44908ee350e25289069a2b137c2248e7b0cce006c366872b08ee22241838491094a0374687cb8719d70a8434a475f842a05b426f8449013a265c2668af909a628a40898db90cce1b34177875f12923e9c687475f89be2be4444844908ee1cac6bb84a5218d05b604e899712b613344c788af10de)))) (q (q (ReplayFast.packedGroup 6 0x1b3c88790bd02d621ac4719067218117b605c85ed15ca22942c98922914b02e42c989210172229450285930b1a011448688f310ff0364254887e94af0db415782ad018a06d452b4dd7a0d23592452c0b91d8e22948a9859323e20c7417a91b11bae45528f8cdbf1ac946c617a831d15ba455642e88d3113619bc4b04add871e2b728a9c93f127a480c49d50c19e863232452c0b90b1a17b42c9890d089e1a644f888a51ae2136c26981530aca31b418981d114963da27b9c44f22aa126a452c44f0d3227c47848b212222210c0b984d5232a0f042b284f302be2292763c0b90b1a2f7e2c989188bdb02e42c989211ee602e42c985ed12452f765ee8ace940b112454991531f9917b605c8593123602e42c685930bda24646718a051ab6174c3168cb717bd356e6df8d5a97bf24fc55fcec7159d28167e683871236174c5ef8b4a8bdb02e42c98921017216347b990cb23e2338c0f48823103a1f745cd8a4d157e43542f68a0512ae46c468b4a05960e251446f8a05218219ba901c50113d947c64b6893d12ce25944b78fe70ba632da8ecc01501ed464e192893ca2ab125c8a9cd7102e5339e673897ca233255c316895e86530ca44c94fe792ce18b44b74f738172164c2c687010d2e4844379861f1c072454671892115a2208c0f44ad197362b426d3c73f13fa2b465678910815f0a3c29c84350e7e1a1c12f89fd06de0d9c2c18585188e0e4c0ee89ff015e26fa4fdc44909be28a22cac69b0e76165437b479b8c1e47c2255ca03206102e604e8211095626744cb80b912b6454c8aa8f771dfe488a2cacf771dfd05ce2698f7309b502e625589970b2a15b4108899d013a247c4ad84290172404c91b8173070a1a6c7bb864d1dfe33f413682670dee380c4ef86c30d7e0724129438588521884473886f0f3505ce4ce89970c421a3c227838512f206fc568857b173617244fd40b9842212ac4ce859512b610a44cb862111ce21bc0b980b90f3725e4568838f0fd62e6c5228beb10020e9c21282371b5e14d20b9c595123e0274255856d02e624d2255c5950ada152425585fb0af63a0449a44ab923e12ac22a8457102e113c4bc8693134616542a4856d037e256c2bd838f1b4e187c2d881b30f36075c4118b9b0b11369e2558211013a1c2c42944ab8b2a15b404e91190c8a191c81884ab1d961354269812f024a0f0440b806903863482255c09d0b2a15b44d191190c8a191c81891930c3e3f9c48f897912920bd435b881d0ef6208c5cd85490956256c2fe83c1159e136c2e286831b4d3f9e108809d0d36483c7f35193a326247a88cc9a30b2a15244a4809d22323b2c4e384d509a6044c1e08ddb0b9248ea88cc5950ada247c8c989a30a9208447fc9119095725ac4bc894905ea1adc41187b30a922d840628935039647642bd806900ae12ac0ac9203120d48ce1479232a47b3b2c8bd84d48ecf1e943b381b8986f1a6c8498c368fdf1fbc3fe523ba2e234d4818523999be208a6edc28f05ea002418c8ddaa467349c4bc4ba584f218ac5d252298c22070c2bd41738d1e214c880868b0df61a4c0e590930af6183c360817316d544064ef86bf039a15ea701c09d09a635c426a8e03211a3c4c25880ff02a207cc2b786cc94f710441e641738d9a29bc2b7817293af29ec36641e1802e07844eb459d94de1b342bd824d061905ce0a782b28173027434d8c372466167426a84d3213e380c78980b9212601940a88173079a1b3434a80170ade44022cec09d0b3a1cec36189df039248a291bc4df1fa90e1622b845521ca0e12914c9df0d361cec61b92330d7e48a291acc1f0d9948ce34d920f186d48c60428015078604d426d522f9ae61354916c24d02a201a28d5c3c1235548ae29c892ea45345a41985227882a10441af8080a44b09441594c7b8c8a31ea7bbc4151eed488e04e869b1fcd483634a9135034a01f40e7812f0aca1352904cecb23b71594799c3c91d963ccc7f551938892464c8ecc1c91a41455610891188acf1a442b382ac866f152419b4d35a1be34d403f5119813a0886385873a8117152404383c7218e171c2df8221035e17f400b8431100a022c1cd4c978a7e325a867c4e11f2e34fc69082410b81431e1e38840a1472f4472345958422165283bc393072227fa835c9d904860c4a820c5dd001140be35986b705ea3c52697c00d001e34bc3fd5011a11e46627fcc3c1205d3d9653687f10d6a28142d386210012251a7b1c06507de46aa108d19d04213ab637f816c9d1f0cbc03e8e5188ae446271cc6090c2a04ac8244d498a92365a60dc5490c7617cc7b18d4920812cae1f084da93d72be44448177213d199e2a490ab066f170472f857a842302741088fad066d186e4ef860d1cf90cde04e8211066e2e14333832d0a2a13d44c7893505322cac22489eb00360fb430d8e9704292cae4bc8b0392d627b44ad46679606199c636812b24192c0e10e8643065a017c60d85c28ccb2e14321832d23b219941508baa866f027410889a3131e0cdc71c868b0d362df488c8b2b0cce198c00d8ff9132e27ac747896a93d7265c4d18211131e2c0c80a4337813a08444d1898f065a0cbc8188641066e48447a5885312f21a243468e5112d627ac4cb8e8f8ba623944ad49eb878e2cbc4f589c69ca30274196832f206231244cb809d065a0cbc81889a3131e) (q (ReplayFast.packedGroup 6 0x395a7d2c627158224ac7d289269583258456092129fb325dc833905b1fb137666ec845c9ecb2434619c03f017230cc82b8193a076064c4aa90c11325064e0c98dbf92fa257c699846b12dd064e3138193127e3d9449d41938c4e14e44e288310fba308456c8b9b011a435490985830b0a2ab40c98dbf12a241dc69441938fba0db4518855b0476064c147886d0e8140ee5f18947131a256429c903aa0af02e401f869917ba3dcc27184e513be129c6f79124a0772f8c4b4901112ee1eec8338daca043257c75e896e9f7f10d456e4fa58a0236aa7bfd0d121f53d965608bfa986702e401f8be30b3102b61278f7f015a0ab25f1c7031cba277c7e145ed9f7e1b2a056c0b501bd022e5408998807f02e401f8591015900fe05c8be3140a022c49b808b125e3d942f68599011624ac49285dd0012208c3ee8a87036a20942638b9b1842177429c892708522cf41c783a704ee161c01f8c329ecb022c2f689329d930e3c7644ec782263e926d3c44f01721a5c9074d5b801a1fea61acc3512792f7634c844f09aa134c6b89110965325dc4b4898d11ca25624e1d0af222640ec35990bd104a26344aa89c313152b464cf8627134d1c662a8844f02e62c8467c8415231119ce6b88b20866f0fbc30e41359d8e26844b7899312be2ca44be40ad921a022e05c808b089202b42b683370d2e04d40458f97015a15b405c81cd1a42137419b8a0508921a5c2928f490b2217b438c80d30ce6152c918857b073a172467283ab123a246c29f8c970c421fcc3f3cad112290cde05c808b015a15b47a485910bda281419b91c88a4b15342924719839a402c7bf857a866f15b469f8337107502b60458449017217b45ee86971b4e02b409ac47713d61a9437b40ad8bda022c9218bdd0172369c6ad90af0fce3d249238697089213747cb822b0fc61a944d6804320aa19cc1a29231073a04d4348828d06be0eac48080ad133e26648979021192d02b667186b31e3a3d94411881d20f21f943ee877b0046441c86a8a2f05ea0c646ed82c7015a065438c41358892415434a878506ba47bc26d81e5010604d2339c07d010201fc3395055853622a434a81ad23dd1f8e34b87e29b4f11248a34d5b81721a5c22489f1248e17b47a487e71b4e01f440c808100fe006401d8811006e3f5469784291f2e48ec8f7861f0f0a1bec348913a97bb02e4921808b0bda43c45028ce320ae4154830916522ae356c5ee910ea2cb26844af897d0b2a2f72878c4490bda43c48a3cdb922b2006c26983750c3a11d47bf50f18172281422485ed1e92369c3f390b70aa20a6c4f881bd1f8a1a8c23b84dd1f2e3a4c8c2916d228e41aa3f3cf31053a034c3f38f969b4f210c918839c8fc748fc66a4595a2ae18844cd408b81722f8c2c8808b12410cae2c8892081170cac5f185ed01161f8c05c86971ee61a942ca47e3817217b42c8891d226e471c3f289111902246a333c9670fc6253a045cbe30a920cac05c86970116113c7b992090d2a129c8079135144e2922045c32b0bda2f8c04586450c8e187c05c856d0b22247434b8913121e24441ce88430a9210a491d85c90af60714147866710461ecc6108ad91736023448a838f086a02246d384ff0a82118c24489ff0b11199e8b2920708ae4832045c54901721a5c2b686fb0116199c1ce908310861a4c14e829b00fe44ea7efc00f21e12f5e76089108fc71f8c4b0432b81722f8c2c8892117ae02e45f185910bda248c48e8fdf10aa232c4a7893b12ae1734147832a9fbf455c48e8ec11fbd42165968a909fbf2bd44a24e0b9c16160a66fd05512ea1a047ac4bd781722f8c2c8856d0bda337c5eb892099bf152434c844f1ee6421489a8695094e403c5138b2091e30a6c4784bd797c617b405c859112462f5c19bc0b90a921644022856d0d161a3435190851fbe420c2bd81c51ed20f1c1e0833700d2020c03f918b019e04a47528c0781f6030a5ebccdf0c4e15b441d85c9180e492c5eb893ea4971724924c627196d301e6df8bc8907715242bd883b039a07147b483c7066e4364603807e866f193c19b4f0f97362b644b085011b8d337e4a38977211e25641928adc97c7337c787896d12ba264429c85ed133e491c4d38627116621cc4a5828f17c53c3e66f92470bda4284787898d1326189c9238af51325491e22780b90d3217b4907cf730d4a33542ca873b241e3c0c1398dd0a48b18b465b50bda22605ac85e8b0512b13c3e05c85ed19be1a647b984a7120a05ac787906512dd490e2f68598a483091c12482b2a47f1bcc8498efe962317740b5896f1622257a854c36d215148ee6e786b299bf17b466f899112da488e4bd8435133e2574235c38f085211aa66fc5ed19be3c9c49e893b12860db45294f279e4e25544c6896512e60e3c21a8429223a208c41387b318422b645f58461074e122429a80c5007e039c0c181071201488600692209e4f14e48668c35086a3d1c2ee8f26a19b25dc4a88f0d12c12c468668b109e8f25641b68f47205d30d64b4894f085217741c78009104620943ee8c211736131c54383a7154a2cf40da803f1869480e901899299bf243c48c85ed122624742ee80091046245429c843519bd480e29c89a112de25f42ee9155851e3c7a763cec712aa2634860c96520d202244b94ec78d9e443c85e816b12b2419c4f648a59bae) (ReplayFast.packedGroup 6 0x1dc34c8327007e1aa438090f7089e00fc2a492090d2a26a40d282a3017e02ec5398f33873229225bdcb7b23093a560e28e948b0316041604f0f8c4e3c3a5ebcbd71205375e4a28bd78a0228fa045cbd70115346e0e58e9503fa07e414181e4811715242f985750aee44246c2407780ee25b44bd84350116269c8758ce195ba2572045c077064e346c670899f007e25ec4ae838f12da10d44a5828f011624842a48f329a3701dc49b43a78d1e11544d44077874e3e0403b893d127e253449d89470a02022203bc327074e346c7c091071bae01da7c0cd1b074e0c9c01f8c191f0224fc4a6850122c6290490a4f81807e0c9c68d83a7163a441a60cc5490be615d42bb9109039a07147b44b1d9bae2c7453a8c190be6379448a4dd78a92433258eca75104630643d985f31639346e1d38dd71f02443440e8a4d213e25dc68d897ca13f293457089389baf0e9c193803f1bad3e0649f894d221a14044118ad924293ace18f8adc9baf24347c08bd78a9217cc529c5750aee44240e481bf1ed10e9e193803f1d660e9c49d8b73128e3b044a28a530a920d842bc81cb121d2dce34b8b72874f3acc86d8697064e338401f80770d1e1a442a4903b1bae2f5c84f808d83960ac203bc03f00ee02347998914811b10d453a8823104a209c3d98c21098e2fac3a187df06c215e42ba81cb0b92244448e838f08523b7c1d3865b0a6a023413d8dae80ef44dc1628bd71046072c3d98076a36312b43564bd7923a2f5c48d4eb3a1b60c9c01f8ce1212a1524495910d10461ecc3ef83610aea1724886882717d620942638933124e10a47598534a3131d048c0c53f1235436e1938929007e436c2a489131e67072c7c38de513521a4c2ff8f32a2a715d488cd1092203463c72f85c4a1b71a5c3338b7312d11eb649f850120f6231c4288adf1e7620c441788351da21ecc56c8a6d17d615243ef84850d6e39544a283d707260bec2e687ac9baf375c26a50cd94ea30661478c18a18321f48864f819e4a443460cc823103a29348b18d331a96266a5c9c525007e40ec7c08b930d220a7460c806500c6054c30c90c109a53e0626a84db0aca0f842798f810c3205741578691053a430686d8574a077021480986fb02ee429426a84db0aca0f8430c83cd0a9615d27f5c1bf12193d1e34a8da7834a15da693c549241244d2193c3270d2e349c6d3803f0d5a25b44c889091e4f129c9114da79a4e0c9c34b803f0d5a369c4a18901094e3c9c48c4da7864e1a5c01f86ad1a4e369c2538feb0a72433421a8f4708d617748aa893a9fd70c9c34b803f0d5a129c6938c3592c230d44894dd789b615941f08f811eb613ca6d3c53911f6349c4828ef311f1349e1938ce18e021a5c01f86a8914b1a5c2278dd102ee05ec33984da864f0c9c383803f0d521a64452894b12da2644568918112f614e41478d27106122961938707007e1aa434c8327214222949014719840e21b2193c32717ba1c625c9c66f055e0ac4823922c91bf093403447198e32252c4b68991134e25ec8368539086a1f2e6708c8c8f571eac21547198e3243044a64719a0762e4c3428dd68cdf02cc0a780de864f440434c8f73220215947c08327127a252c4a1893b160e2c144a285c9124a3fac227869913e21f2c14e82af0d2a46543398718864f440425384b30cde24bc47d8927127224dc426888b11860c9c6b2466fa2a6369c88084a71202440425389090aca3e04880831d22a6113c34c82f514ea2bd4411881d0c5a1ecc3bd8743230a0b24089866f13e2136c6b883c91642465401c829d055d19be88c88a711be19ba8c2c28d0d0a45964fc82aea2a7440425388faa203194c880503f925640fc49b4dd7a3e246c46eb5147a20e24f25c9cb93220d44ee4f6895c9b4f269c43b88b711de369c4c95101a2764402860d0c1134d44ee883828f17272e4c4c98d33224b257c83cc53920f12e4e883828f063a44944c88539172544968f88dd70a720db46ec82f5086a2174469889b0cdd441e4b6896f207e2582880c851118e24fc49e894d1296250c878cf4315c143064c98d3314ea14e491c503f8a02359281dd1531285369e6fd895f18670bd433740b987de0f9c33f403f817200fc32e8449169e137c352847915f211dc0a7801b1392470a32ec03f017230cc32e858d1b4e1bf43cd8d2519aa207c51486c708aa17ec5378a7b1dfe054481f4da7817219742c68c33007e1bf4692856d13be093469087e28cbb40ec05c8c330cba164c6d38933125224bc4958927217b10d4235507986da376283bc929125e24ac47289268cbb19742cc4b91925e172c498465da07600fc05c8c33103e1bf466a82730d2e19a46af80450cba138c27283311e3605c40bb905b01c62e44355505b802a115c53d84daa07700fc05c8c330dfa2f8c7ae87e299bf138c4ef8def049e1b22619c03f017230cc2c8869f0d323dcc3528f6512191a7e2c8890d0b1a16442b68f650d3e20ec49186efa2ae337c29f87e710621bba41dc5fb1075159e7b291010d86159a7b2cd250f3637ba619cc33007e02e482d86991eca164c5ee8f7313be1a942538933125e24e481d8928a0b730cc05c8f650b26415e7928fd91b7e250c4aa899312ca25cc1928fbe9b7f3e946df4fd992d2263429c8fd8a077010c49386270a723af42e486c923de075c55089fd1066))) (q (ReplayFast.packedGroup 6 0x24a43ca896f191a20c48a38be3172625a23cac07709ea1e544b68be30dfa25a47ae8f6512ce25944b0894f165a0e3c80f479580ee146c28c9021219e30d44b2877f9fc2191c2a4896912c20c64489828f0b22072c4a78b2d0efe15e41c7879518b1433e34b8701136e244a866c9930bf6266a864ca411b5942b62c986ae814b02944185073a0e620c284fc4350e8a1f043ac882f1b5a32344af4cef8d0233bc4d350918bf6191c85586f4a11f16344155021801a004481050858e02190c37a50818d3e1c6282bc6211f0141460068011001e204281bc98d13da2562810c00f1035407e31085cb0caa37143fe50118c42259a7eccfd91285403e2a485f321550c9e2c68326a00b1c0c4db4fe18cce25a27ecc9ed12753f4e6b2897c905719dc415867c887f10fc1c889e49f8b3b2c40b84572479029e3ab80a69f4b1b3c8564daf89be36ba00ec08f00391b4630186d09cdb153c7364f03886e12f22cac6530b29352602b8d489ce71a6c7814cb9a03632e20a3ccdb028d0e0e7dc838299f714548284c7798ee01a2641c1331ce52b6e21a8cfa90db0e4c56d45638ac6320a010c02110d908c614c82309b5f420462b49cf8022273a00ec01d1b5d127e14c849e9f1b019c7c64c678532319a697c0111a5d3dae2a490ce96af1bfc5ab4b2580ce2c927acc47523853d560bf90c89e1f153c89f4e9d8d324442736c68f224138ae223900499eb32e467a4dd78c8e482a165c68f0595026e04d8eca9a970a6c7e24d4984a23f4a69bc689203d349e2248f6a995b15446564cb3858632ca679c54d2451315e26f91a298330a6c7f04117810e045a42dc3d310b52f5e23a8e9c95ff0a647aa4ac1869e39b202bc25100ad0766389872f137e07643864a538bf634da525c5030015076631581d90b091cd60b281208aff0c8471543a78c620774848437d84fa0d0a0ebc5f31a910296792874080ef0e9c34c8f73094e23dc03b857f06fa00fc39a86ef074e1a647b98bdd13be294c52584a7196623ec34c8f73094e240431389c5106a2fac41984c710622e6c3ee822b007e12cc29c8aad03ae2aa486a8d9b06da2e7c1c685070149294e60c83a70d323dcc25389048e6b0e9c34c8f73094e23dc60c807706fa00fc1d38a4b12661c644978bdd13be08ac79286270a72271441887dd17361d045568aa121aa24a449387351461292e2bf83a70d323dcc253890a874f306403b837d0afe0e9c01f8719032624cc6938fa512ca41a467989548e3315242fd8575223215da1d3c57f06fa306403b803f074e11ac377c5490bf63a042bb43a780ee0df401f890d074e15242fd8a52874f15fc60c905686fb292c1be8699094e3dca016c97d116e23bc4cd89a112be188429f838f190210a457f8e0b173613fc2818801005a09e4020437d97ae00fc03b857f18321c64560837d074e072c37743a7874e134c88485790afa1a443078e9297af01dc2bf81930e312b064be899b1342188429f81931582200449181cb12be0e3c214802d18ae382a560cb9b1902257a38cc57f1e4a24e438c892b0afe306449c9157138a20c47928ac1172610d46a58f5897273c3c4a74ac1a11e26548338a3e94970df45ee88f711fa15fc48588fb086a0a3c5eb4719927e41ec6eb437d80ee2e4c2bf803f13be1b0c35f8ac106fa36540c981cd149615da1becac1172601dc35f89df09c600fc38c81cd06f91c6603b89df183215fc6718dbf22ae1c6449e8943201e251a38ccdbf22ae24147ec89c5105e1fc44188ce304561c620ebcaa103ae010c48881c703f11c663ee88451106240c480828f0b96286c3a087190ab93f668ab896712ca395e2e590849b7f338c4c9899b134216542e590209a4f3e944b9446b92de11ac4d04ac180ee277c5c986bf09c630642bf803f1a4e2b0448681c906fb15dc2be854b06f92b066ca8939124a455c6718f25138a20c44178741202236fc5604d27972601dc35f89df007e349c72b81c91219395e7ec8576972701dc01f8b9300ee00fc27184e513be395c6928a6f049a278c7ecc57d0a962bb272bc07709c630642bf803f1cae3c9467186a90d323f64560846b22ae40dc4e288310e8236fe21a8dbf12e540de7928fd91b7e250a235c99312fa34cc235895e958325bc7f38ac112c9395e66f8def055a1a343544d2799c615fc60c8933125e349c49c91571cae24f4807c94512763e062e58ebc9caf30648ab844f0d3224cc4e28831105e2e6c3f88aa9070e444426d83ab1d3e24c2693cf2511ee24a4659892b086a1f0441790ad12152e5e3818af500b10c9e3818d250c0a0c9c363854b13be09341248b97206e19fa60cc0770e0600fc57a8703172728a434586a895eb138c27289df152a1b244d4c249114b19fc63c842c8aff01dc01f86970afd0c9e3cd860513c502fe3a8812081171a6439d8cd51e96190c4524077817e022c03b8699064e00fc3548c3d094e010c38389a91a3624824d4c03f064e01dc61e84a700861a64354808b017e1c1c4d48d1b121d26a601f832700ee30f425386990d52022c05f8707183226a40218d1b123618b457a49a9807e01dc61e84a7121602fe0458077064e00fc61e84a70d321aa422787011726152469392090d2a289c8078a48811701dc34c8327007e1aa461e84a7017e1c1c04589091272443440e8a4d120618b472b40bf926e) (q (ReplayFast.packedGroup 6 0x19627dfc9a720da2eda7bec9291efa24e421a8ad91f7d35b61c88d6c9fa72fac72a4f7d9efa24a428880a5121a1ecc3cd89370fbe0d843298591124e425421485490aea172491d4fc58d2e241478587011e9638b4733469f8b1a1a7a7becad9125210d47be89391f7f14047bfcb0f124d3df60528f2b8d2e24cc78587011e963584716c51b16a70cbc37b479b8dfa34943cd8fb88f871a5c78587011e962d4c810851b19a914463e18e2d1186222c426892b125224bc9158933127210d46a0850117de3cac3e88d0b0a213cae1c88393109a230c56c8b9b1a7627fc5504ee98fa2200432c833d0a0e14148618730867b20c440087d10a661b6c19e86589daf118c52a8aac9d633ac45184e2d9c5a1f0c05286fd1c9217248fc8ed7131625cc4c6809912a93b5e71680a50dfa39248fc85c90f8624ac4948d9d1e56249a740c2790cad383e01a80310066383a724d1f50d8d38b63e180a5125624a44978937126605ac49c86971c5a2fcc5bd8dbb1ac138b6499884d1116230c498912d1b3a3df40a54dd796f62fcc76a8dbb865e356a6c4cb7b19de356c9108bf397e60a840998e2c9ab704c424a8c5899df0cb4858832f0022356a62cc0830a363a3c61ac3c902992fce323821d1bae153c5c9c3c90b8d2dee28c8e3b078e191450e90e521ce136c2b2833705c2170a5a9c32d23fd144629c843517de0e4c3e88801106238542bf85110e7236ec3974a25944a325a58ec565066d1f0e05287c30c371c0c30d8e7a96130f1c31e89ab143a02023e1c7c30ca6230c426892b125224bc49b90f1127127e636b86d3062e187c55a49ab8a9e3b5a3e1c0a50d2e3c2c3808f4b0f8613d428d8ee9001a40840078fe90ff627b482847c38e023c2c66a832f1ac11e561e39145165d1e0e76a800d204200440078fe90ff61e0c3e190f08eff0f2410f807c8ddf443c4b946bda32225ba32ec5911bc90e1634586aa815f164c49040a5814a25240578979134a25ac21a831d17e5098e0e58e95036d02be052893512f202bc29b85390a7e263c4cb82630bf63a0472486ee84c714e44c78537129225ac4d1809f14ea13d4411865d0f661f7c1b089ab123d02be05289350d7a268c2f680af133a098c01f856d12b6326c2b38385132e17ec7bf42638dde07664cb838512b506de0fe81f904c60792057c0a5126a25ac35e89a30bda263c4ce8979036e140c27a8435129222bc473886f051e1d1439f8a5b0fea247c057899713f23d740ec829d0536205c76589df087f1b0c80141d99eba0abc36181d8815f18842e58a1b040602ba0dbc0a5126a25ac4a486bd134617b44c7899d115e239c43781b712f1076615882af037a0c2c6f78fc5235506de21a828f0e8a1cfc21f89e514b61d645f589ef13fa0e4c6648d291a1603ac07489ff03b2391c2f0862b145e06dc70445ed8dfe39744ef85ed16a51af6052896b129229d491988228d3f15246c446838d6e031458440a58d7a029429f85390d061a0403b84f50f2a1dfc58e8b7b17261a7c377899b22c220c47df9188972725cc4c9915f15ba25525bdc07709ea451c62c809f19dd2c765c9922b210224c23bfc79500ee13d428c851b16f61dfc37e8f5d1eca338a3bfc0770a36146427a8c35163a1dfc29f8681013e3b544cf899922d625741ce87bf071e10a43cc83a106c2248412d8843053a372e14d807e813f150c2a085390d020bd435b8823104e1ecc56c8beb0fbe118c5b08dad1b9634a4296809f0aae335a3bfd0210efe25b258ec53912ca264446d8865163a09549104b7b8d2e14fc29b884d118624ac494922b1262358412a8b1d126e1bf48484b1d8a861a0417a86b71046209c3d98ad917d62d8469484851496027c704479580ee13d43ca8b7b17c62c748a34c599fa625ea58ec53918b2163429f85371fb237942c68b1d12413f662e485f31332330c4cd4c59932235944c94b7b97260c9c91547958e021a5c4db879514571c0434b87ad8b1a1aa23cac5391231029605286bd924a1e544a3893f00ee13d435e4795927e24f4463885120f601dc27a865317c6252c3ca894d15be0c7c7a18add128616343d6479589ea1a5c28c851b0e023d9c842864304ca423c7ec419390622b6469d40a58f2a02945bd8a2b18b224ac48a8fbf0325316662c879516f610d465989231b572b744884c5980ee1e540528b7b18b228ac6d58fbf80ee2bcc34f81cb1d2a07940fa8e6b05120ab412586911bc936ae03b879516f631640c98a2a98b310d427a89391e4a333c8df4b7b814a01dc27a869714561bf45bd892b12ee3d747b2897512e6415c4a84b7b96f63d747b28435206e0224465885512ae0a3c54087c1087e0e4c4e9c7bb0fca34a44ff89d296f724cc4868c2f124e36ac4974a2b80ee029427a8a2a946729445368b7b0f811d1e21a8a751046209c3d98ad90e822fac23187df16c2372c5198297052a342c3868747019128ae5158c3592a225dc9008bc197822e7a515c435051e20244f2881d071e459a052c07709ea28ac61a8be3127224ac8df8435014930d627a8cb3186a25ec4d38fbf12b930d67e9828f213d2e4e81f893894571a5c5158be3200a2432515c70100ee146c28c8697136e2e4c3808697136e28ac5b94b938e021a5c4908b070c761bd4198826504d6358c2e48b0522aa2542583c91b160e24423cac07709ea) (ReplayFast.packedGroup 6 0x4d45f1814d0d12362409985930d5a1a3c07784ac880734cc5518b61006a100c52887cf1216336c31c87390f4e10ac72a414d864e04d45f1869f014a2cbc0a68c4f05323afc64e808508ae04cc0778783019e031474c82ad00ce0bbc816861f1a66244a551c43515452cbe0528327026a3afc14c8be318ca053422b8133193a02140778b2f0f060ab4062815b05de40b430f8d331b2f25bc4b68bcb15c134ce5b087af0f6629344118dd6993b04cc19c800d208a0b9c02b8d96965f04cc22b8299010a03bc3c182ab176231bc83d47838266115c0618c9d190503be06580ef018505360528327026a3afc14c8be30d3e194c6c487830d160f245978e3d010a10d4699814d12da31bc57082ef17953afe31f821d205538f61e48327026a2f8c0528299165e02146bc814d09ea31bc1778e971ff20fac30f8843070e12143dd8ad914da20c46ebc6b71f7d2cbe0088339165e01948764783902a01fc04087829b13194c4d58b09102a01fc3c1c07d0f0504d634f80a5064e0a6409a869717e626ac1c28dd71b122dec63b8c59001a34bc8108b05102131de5f9800f2162356a1c2c6fd1eb904d634f80a5064e0e14344868f0a9e15445a087070269313e77e81d1049a2ec209ac6bd0d5612b409a8f2696830a641818b4123ee31a403f8ebe9683277c395860118ed0e1634f80a5064e0a6471e8013043e423c38390871f461af42e480a505320ab417782ff0602015c1588a1f13b203146278b41070a3f3a5a0cb411e4f3c9c4c85087814a0c9c34f8e3d211e087c0da81bd0382421c7a885c9066e0f8c50e861f189e135c0988e2f18820bbc49086b5104620743ee8a4d168e28bc4c9508f843e0a641818c3f1a960bac09589c9055a45248434e3d814a0c9c14c8e85211e38f41564f559ff201a271ece9705fe0f047aa90b708ae04cc50684db1c7a4732847c0a50532423c0e88efd049e09348a482e4a11f029414c81c71eaa42dc22b8133141a456c83d8e3d0a524734637908187823a5a506c61d066e283283dc13308ae0a647e78e5109b60b4c1e0914c9f53032c07f80c29eab0f2422a8f090c3a0cdc1f68ecb1af23cbe65285289e1311541e4917f1f52463c89e8f089d0b0a641818e8505593afe03e83389d0b0a6474281d1049e45246344e8586060a640e382af13be478c395866f0c0231dc53e845521b23d5419c469f8d3e28ac7424e8f8a363a3a742c69f014a0c9c70f8ebf1d0a3cbc83d85910cce40cc80580c5019624245b087b520bb131c82e4f2f864e072c7978912a0f70c9c34b907b20161ab406584aca0f715342a58037007607e48194f2f9d0a153434780a5064e1a7c75f8e1f03963cbc819c54d0a961f5a797c1cd014a0a64099828b046213d417782ab0186039c69487bb0f7e29b44fe86b7225d3a1605283270d3e3afc70f869705323e8434a9033038a3cbc2b68e850b92199c0e2829918320ab406282ef16823f864cf895d01322662797c5770af20fb474c466792d2199c4b64ebf8d2e0a642a48bf3159a26ac7d0845703c61f5c759c549053207148c64d4580c60734510470f9d2e01a409582308d3f3afc193869f0e1e16340528e1f1d2a3f846a286892361351630385751e5e3acc6a24fe185323a5c74c82af039a19bc1184eb38c0e3aca75fc3270e1e16340528f7d1d2a181c75f8d450afa072c4894d4587be0ddc1f58d449d7f1c3c05283271efa181c2c68e951d7e3cbc2be8f398396248a797c3df06ee0fac76288149d7f1c3c05283271efa181c2c68e951c3e3acc29b8ebe9da328cc4174ebf886a0c7c5708add105e28cc4ae4eb3886a15d41ef837707d63b1440c8ed115c11c3e34f80a5064e387c83091131fc210d48ab8b470e1e20bc4ca853f14651c3e5a38501105e3afc387469f814a0c9c70f82990a923cbc2c681d70d3e17cc02f8577038a073475990ed1d2e01a487c833918de01f422b80cf19053ace1e0837707d63b1440d8815102210d47594f2f864e029414c8f2f1e721a2c81f8f7d1d2e43b414c8e99055e07343378f5100d208740ae80cf06721dfc26c503f8a9217f41e0918f239a45fc89e83b709b604cc8e74fa18b223e1a7bec2991d2e3a6415781cd01aa01a279ccacd135610cc22b8815003214045fc88109e5f152414c81c5043e3e8c2ff85fd1ea1387e14c8f6506061e6c7958f2f0d7e387c1564f2f86061cac537860f0c2204ac7a88a7d18ce086419c817f010a2daa795c5490bf6387c769c57b003615da6d4cf0b0e023d2c7168fe898f715245f98da9065e3fa428c8c7b078e191437985ff1f4136a65f98e3b1ab63fa2193c3271255017602e881c95a3277c10b914f2292144626582e8864f02942888f7d064e3cac34b80a50c3e1884498854917e62b4428c8f3895a32fcc37d86f3065e358486383c71f411cb63cc872d0e790c9e49485111efa0c9c49c84350a023cbc6a085490b1a3b4a193c0a50a223df4193861f15a2269c2c68d7d18e21a7c2f98da8864f187c193879b20f626848ab85490bf640fa83dc79b0c3e155431086270b2a43342a4903f8b7e17048848217043e27827d0ca1d0b8e43947d050379bee088a7becf7d106220043e88511014a230c445884d124e40dc3cd8f2b126e10a432a853514962e7c2f1818709fe3f6281bcb4712713f662148fd8a03f2bd473d4fd98e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136a01dc02d0d32113c01d829913e22b3434a89ab168242dc89481330f4e29cc28b800d1c5e08745d88e9705fe0f0450685c280e3113c24b8d7109a500ee01d86b100e200b422783810d22153c2a890b7026629cc67c84cf094e199c28b8493001a030c10e903501c9199e0168bdd18fe308a267c13314e61a642278497093a13d428b8de7043a2ec41778939179641d21c0c03b00e21ac40168699089e0e0446a84ce8a23099c0fd44cf8d32113c67590b687031ac478485c9163a3b2c27a83811271132e1288314870b1a645d743818d6647ac40e403b805a00ec490838509921a447ce8133070229cc175911b18450e162648699089e1a541c28a0e807700b42658937007613268fc8e4887031b0c7dc83c11d8900ee01680710992153c02183810aa2153c348844f007604cc539842f099e2ec461182e7107220b428b902903e5133e3618fb90d82434201dc699194200ec03f86a51fc9132634c844f0d2a0a7c26486a5008606dc41c81d500c6180c8a791e71ef60f1c7cf81fa899724dc2538699089e1aac2648c311356154465080f10266127453983988993113c14f82a119420e161e4838513921afc6fe438584363a345df4071921a01c4383802d06fb1a64617407180e215242fd8fb915a21b32193c511229d08361bb8574834314e452b41358a0243ca077c8c516b101c603885490bfa0f0481f90e5239901c62fe915c805b02942598327005a258403881a112ee03bc4b98539041a25d409a90af1f5625ec7d7923b104620943ed842708421f7426387f506ce2a1c76d8c9714360ecc0ca8766841b068434b8bf3070a2dec63b8c591fd1068634b8da881df00b405280710d2e0c9c70f8c7b226e25ea038c02d12fa01c44ba8ce701de25ec0d0897300bb017458641a1805a03bc4bd897d00e225d4052832705320c7c68b882f14da1adc17789150297072c15640ef805a01c44ba853f12fa0294193829917c60c0c70f897712e6172c18f82ad1a2e06d45a84071805a25f419380a501de25ec0a5831f12e614e44b0859f1136234c42e8299058601c43598f3b1046207428385050eee293436a86390e7a1d3c03a831f0d0a10ec7cd80ed81da0b0203ac7b30e82117414982911c3901c60b585390bce17a403a8831105e1ecc5368a5d0d6e3b8417787330e5e0abc1568769018a06d403884650e820d9c73840718e9e1ddc18f868508721c540ed82c10342083403880ec80eb0c7c36a8a4f18c62b7c31c90e1137e01d441487130eea1c9c0c382fd06f9052e01680a5064e0a642a48fa1122903be5f18f2b02963a142a780ee82973cac5f18551211d03be4108457168100b6077891301de00b4052814b0d2e3c2c3808f4b1c5a3562077c69f064e00b45f180ef08d6052c4b2896f1fce259c4b6850104ad11ae34b8701136d052e193802d17c603bc34f80a5053212cc671814b08d6132435988230fba1ecc5b080c50f720ac2264c43510e6269c83688b313322b846be886d147e20c441787b315b21fc466484850b4e0e441d98e710f4111ae0a5843519c611ac64c85011da22b7a235c43510e6269c83688eb116626645708a3f0bae1754418882f106a2b645f584851a163dba0a5c43519c6264c4c883291da22d1a016c14b064e03bc052802d026a199a0a5c0a5064e03bc34f8ce3005a04d4857840305322ca421a8ed71c1e23947f088cb12ae3b3c31087cf1496052a215c2930e29100e4c689911d6e255209ac29906061bf43658cdf055900b6077869f064e04d401680a5064e0a641818d4b0856100c491442b9ad6277a201c69f005a0c9c05283031a9603bc48c8ce305321cac2e482ad036a068c61f831716a2100a016c0ef0d3e0c9c01681358d7a338c09a90cb0a0241d209ac435105e28cc830402d8d3e02941938299060600b41568efd187e0c5c09a44038a02100a09ac913086a36ac235402d81de1a7c09a8553014a0c9c1818ce305320ab40da81c713be1cac78b85c909ea2bcc642802d187e455c18b86db14fe20c43ec8ad90aba485a09ac0a5064e0c0c0778299026a04cc5d8823107d309041564135814a0c9c18180ef0d3e0a6409a891307d204c415681b51dfa074461f824f062e0ce4395807f0996132414c8875018a10ac280892288572d8455187af0f6a0e1c52689ef06be0d842018a471325100e8ab86da87d30a6411882eb00ce3bf474c4135814a0c0c14c82ad038e277c38782310e560fb41f1813107d204d42698f2f117104d6052813108aa43642678b1881df1a7c0528327053204d40a680ef0d2e2fcc3e1870115ca18ec4d58f4b18e613d428d8cef001a27b4408414d8532154410f8ebf205618f4007813105d642cc74b40ef864e04d45f1869f014a0a640a686891b121e9c5798135014a0c9c14c869f17c60534344842b1b12194c07787a709ea04cc19c82e705de365c3c18875018a1c945b040ef8f4e13d4099868f0532058c0778c6f1af60bbc74b80c5079e365c201838f15451e9e099868f1846420426d442b829a1a3c3448327026a2f8c34f80a5053231946c4813308562bcc10e84db07823d42215c0a5064e0a6434f813517c605343448d890266164c356868f08560ce472882e709ea0bbc6cb87a7036e3ea402147a78d1e14dc15580c301ce10d469487bb14661e0e89d89908857029419382990d3e) (q (ReplayFast.packedGroup 6 0xbbc48484cf09ea0e8e1d186b6899f113c74e84da8717010c22782990d2a27c44d5838b080a13d42898517091f2b7c417883514da2fac359852d0b92106c7ee8e66880b0a644d5844f13e21a543d38b0900fe01f46e8438b903244a409987a714e6145c3db8ed5050607ea1c1c03b005a164c6ca88f486a70a7c6c1433383aa06da13fc703203d09de49885d3125d08ee2278497093635c41c04237807600b42c98d950086346c47a403b807608dc479403b846e248c11b802d007607862cc8d94807700ec11b807709ea3b344888833098e011464d802d094e0ccc28b8699089e08ec3558707187a15b4292883b0ace247427791570852195432c85c904ee1b3487d830b06120fc40c581e102224654087423b807608dc03b84f50e4a3b3211bc03b005a1a6411b8353047608dc0168699007601dc27a827f06a6270c2898517139e1af4383844f20ea20c441787dd0f6629b48b3890111ea27c435586a9091e0db429c8a31174e06d4421807f053a2ccc15843538e0e30ba1a0d1b7105d09fe3838384847725344d089a71622264a11bc03b00ee13d411b827f068208ec6df427f8086164413f837d12160d4c481437d8b22098a1a9ce631066131c8ab80431266249c6c78c3b0e410d0601d827f046e01dc27a890b11f6241431388f72286220c48088f906320df213fc5910e3108de01d807709ea00b434c84a71b2a321c11b8dbf22ae09fc4b2896912ce395c49e427fa2ae43cc4188b9b188e338c86a87dd105e09fc4a3898d12b22654147836d14621f0464785d7004109fe8ab90f310622e6c6238ce321aa20d45f58833098e1f74417827f051e0d4c1c1895508520d046c743838fe2172c50d8a2f040600843e0435399fe0d0440142378d62113c1a989f1046e25bc4d0895f132614e45cf87d10fba30845d38bf7070e127442180f110290df61b684291eda2a4429c883103b617843e587dd0042157a11bc44f046e464c4b28969165a24f43138a910b922ef400d8387093a210c078881a846f167c11b8947131a238c4358959191a14e41b68831106a1f745f58a310ab6108c6858404846f167c227862704fe323418e8831106620d43ee84c717d608dc29c8bbd070e12740788039174e210a11bcd9b10ca255421484231a162a4411b8d130bdd09fe313893b12860db42148539176e0cf475e88351842177c2f08beb04fe0ea21a9c939125224cc3138925191a20c441988351842131c5f58927125e0db42148423075208dc13fc01d0a6509766518fe481c30d7426c403b805a1a64227803b01c2444c4e1825d04fe0a64292869520660b0427a9075106a2fac8de891c858300b4227921b17b909fe87b893684bb00ec070802d13861c1c1be41d384460ba2071c4db1e461352070c03b005a1a6422780e119c6343c07184a71b7e074c48989191206247482b891083a700b425381d309ea08ee8798831105e20d43ee8b9b17d6455c0218ce31202160c86a8c47120623ec66d8a5d16622ab46858a8d12b20db4518838b0ab608ec4e641d3805a129c22786991a1e2f7427184e513be07c47dc80df070e074a0f8c903063e03920e9c4a700861a6474e84a101ee020c0bd82e903a62c9441c882d1699038e01d80e1005a1a6422780e303e213d428b80f7093a0e1c6df90f310622e6c8ab8ce30b0507c6227849b099e37c407b84db09aa021479140e5a2462d2a071c0e10076038c4b2896912de259c7f385cb063e44c441984c72139038e070802d01c61a642cc86ac81c700ec0708ce3058600b434c844f0966199c8ab80e305320c0c45482af0d2a0ab4650864b01aa06d40e3834501ce277c3878f790e560f3c27a85c921e60e0c418882f10661f743bb87f1098e42fc2d4831f01ca28bc4c640e58cae195413d83f507661e943b78df5045a067416040e380760384671802d1b2a199c8ab86990d5613bc22780e30d2203941ae835306b2125c27a9063193643cc41984c703e209fc0ef41f193be1314361820f05d5077e36683f11f710396348866722ae13bc2278553034e06c407284f50a26145c879800f1066131c12e81df13be131436186bf22d237da0efcce309b23144095818b022207c40ef82d50d9a09fe2e490bf1266249c82b892e84bb13d467183ab070607ae5c8893281cb113c24b849b00e20e6407986c3010e0ce417240e3a2ae00b46ca86990d56338c2278695053e328407284f50a2e418c879882f10661fc4263825d0b92307c35f8383217e038c71283ab0b52044426c81ff03e207ac16f827484bb097427289df098a038c0c58a0704fe45040f781108ccf338c4c989a112be415c4cd4383a2ae43cc41788330fe2131c2d390be81cb113c14f8ca1092e126c0388355072e03cc6f384e313be0e0c35f84db04fe0b7c82f40e18cce03842a6854b0d22387c01d802d094e203407284e309ca277c5768fb914de34945d886a5048215f2072c133089e27cc762851309260f34061806501c9199e070802d0cce23cc34c854b089e153465080f11a6d199e333802c8e4b20d45f591bd126503860708e1f1219097612e86cd0db70ef47dc40e1805a113c34c86950542387c2c88667094e038457f86db17ba145c0c6872514de0c1c74447258aea1b341bb8fb88db713944ef8a6f0d3f07242bb46678d32321a267c44f092e126c1aa83819be2) (ReplayFast.packedGroup 6 0x93c91246138d2e26dc34b80e115ca146c7a586131e163562309c0e118361a5c31d86f51e961124309826b04ca358c2fc8f970ad211dc3f1c4a911e515a66dc85690b8d038634b844901c2021404385191e96335437989fb142a104479684d31f2e1f8c35e90af1dea2b1484a8fe112f5270e48a8911139624123f1c0e10a321a5c7a587e281c31a5c07089c30c9a1bcc28d89cf1ccd270e34b8a07139e270a503d2111a21270e3298fc50d2e26dc34b87ad01c2184c30f816d1c05184e34b8a130dea146c19840e18d2e273c07086970c864214132882b03ef164c47941a78ad2006a070c0830d2e069c37986f523a21edc4e78265065a1a5c22480e10d2a281c5a78613141e07da070c32d04ca281c5a7853701c2270a503cb4f0d2e281c29b8b87185e270e4e18a0f923a2826310891a834f1a5c4e781a693df380462b49cf89521aaa0d3c1a70106187c1398cfd04ce09b44e7869708921a5450686f70a2a24240fb861305324252309ca0d00861a5c504861313de1aa40f9801b038e0aa47cb8888941316441be8fdb054507de8c089c2834f020c30f827319fa099c13689cf141a192c30986970dee14543488a09008610bc0708bab05ca0bb426881a70d522bdc74b41a784ce09cc0fb8e0700362222070c0430d22020c22489ef03e6069c0e3807f1c423e5c07049ef8a2a27ba506c44909be47ec3658e011c0e11f2504c5371385273e34b86f70a2a17bc5a789cf140f22444f7d0951211275622491a71111273e34b8b87185e1a5c29b8b4f0dee14544e1c909123a1f9e48d87e71002297c48848e58a3229c246acbd3159d1e463c886548f4f136c26981532461074e098832f0a36020c0428e8f0f86115414c84d50f4e15940e948c5a316062a45cc53b1f0122a602b86789077277c63f481994163b1240ac08300fa0a843e1480d97961b4a401cefd05d51f0e81b82ec8f73085c2fc85c08f0704cc3c189f28f4f31fc5b5879b80ca31f2311c53b0c461d9a109c21305d51e0e5958b428eeb0e2c64147678b4e422436a432789c63ee44ef84e51392085c19347258e4a1a4c81c860107821b346ab84d68e4b1a548698a090c061b3235ec4db02660b7c30d86948ce70cbc1968d6083d307a4484466787162ec414f807e8c97152c2a6807e8c37152c2a680808bdf0a8455b44cf9fca07940df8c4d1cd607f2201cc4b0dad075612781d48597086470d84d484531a2c74584d483ef020c043826d19fa0bb4172822903ed017e2f9854900bd08664f98219041e3c5c03f4263839e15d41f1806883d324140b58900839f15e41278574811701dc0988e51092a01f203bc083010a30d2016c02d0076145403b8701011501de016803b0a2a01dc34c844f039e098c16081e916f6343c2f784030532365434a80f7059629243398237082a136c0d38c1305aa19bc1594403805a00ec28a807704c607a434c81cf16f6338c26784028bdf073c016803b0a2a01dc131869903d22dec201844f1a1e338c16085ef211a192c2678d71072e22a426d82d5236917be25386a501ee474420a8a48899f24a487b899f12ba415c4cc41e9805a00ec28a807704c60b045ee81cf0d32113c6e8832d17e6304c8578ce30806187c13686d909e60f8426783870b061f945cd8801217e3bdc0f4896c858302144fb832f1ab6404a131c5150d321bf440f84c90dee38b477f8a150822133a0e7c02d0076145403b8699089e1e6c2028bdd0aca17bc30d81cf0cce31646e841cf805a00ec28a80770f362f742b2861b04c6088c0e79033058231fc5d84667889e2b3471d82df14e5192e28a844f211a08ec24d839723f9186e3cd8515065a2fcc72882632066073a2f7c02d0076145403b844f0d3210143cd85911b2a010c2f7861b010e07947f2461b8a2a1a642278dd1065a304c288ccfd0a2117be202808518b240ea2b3cf4f127113be03280630c390d0643288a311b627520e7c44f0d32101434a8299039e15dc2b689e084c70fbc30c4237807a00e425041e99322267c4ae85391d7900ee11b807709ea00ec016834117c607a4131858d091f36544794263808a13bc4888263094e2b7c41a8beb105e29b441887b31242244c88e852f06da060c806846684c72b7c4178a6d222907a601d834117c600b411b80770a2e144c27a8699089e164c2af804304c613bc56f848f105e29b40f4890889df25346fd896f10ee22dc477895f134e30cc4c9448f91f6010c1318adf105e29b48b388310fba27c40db81b5091e34c44c84341805a08dc03b851309ea00ec34c83410e0613bc2b3849315e9159e22786cb0d8e2ba454a815109b20f3400a801706ba0a8c6184341868224342afc5931b290d0649c890906822b7a277c03b172e124e2c9890c880b153446a438b9a2a0baa1c1c67f0cea099c14342cb86ba0d6426742c18a9a152c01682c1007a0b2a11bc383046e23ca1c1c02d046e0e0c34c803b0c36129c356858d071624844898b0712310e2e14c844f06a626ac2028875019637e21c1c237121909fe2728a94846f08dc01d8593005a1a64227827f070625bc4d390cb1326257c58285c907160a6435689f11b2a10144d584930086205467d81b702660aac061438b92720e0e01d859304fe08dc0168699089e0e0c14c8d950d2a0e2c6878a1f038e06f4387855300ca0d741ac80df055e))) (q (ReplayFast.packedGroup 6 0x12941c046c5850a071c0fe46b982661e0c82d84db080e19e411f82491761192e344868d1a8a3e1c0348287025219e42b981e6895f11246dc911f236618540e1c54d038615da140c69b00e209d625084a51be1077e1408a0e834f14640d384dd085a3e5c0ef8ead01c2145428d82112062256c4bc89971346190c14084af071e14fc415867912920bd437485c9048a1ae413a8797104512be28c8643065a22a20d3c1a703be3ab428d85190a2a038422482112062268c4a482f50d8a12bc80e837906f6044c216864b0b92376a362c935197a0d8470c464b8c8619d433c86e1050201a4094864b1e8e01fa0d3c1df1d5a145427a80e108921b1428d80e10a3240c40ef82110a2a11240d38405095e347c1bc8ec500fd12be224888908ee12bc06b80cd0c2a3e3c2ba46c59346265c4c78a05126a256c4bc838f0a7e239c4378cbd1dee0d843dd87e51e520e248e9848a834f1bac370868d0d12077c28c84491a0a19d430386150256275428c812b02b613641c581a70799077e070851503be137c84b41df81c2145484b81df14e2038428a8daf095e1b141b0895b12f2265c60b899c8d8b112465e888922e6035c066859d14de152c2a686cd15d2467a0efc51501c2425c5388c9b0a2a0384224901b0dd21b8420281df06c2347c1bc8ec5102600644108c171021077e224888908ee12bc06b80cd14de1b6c0ef86c500fe13443e140c18182399491a8c9494e3038428a8997133a263c2e58a5792b625e44cb809913391fbe3f78654949f26744c78b5f134528ce22484d3010e020c58b8fd4943f267c4cc8e9f13211b1614f86c48db729bc36686db03bd283e2168678940b265c4c785d3134522a67cb84dd098a083c140842d11520ba20b9c173079a038c0328f1290e30a647f982ff04820baa339c18b1d4909762248db2834f146428d801081c3038438086fd0d2e09740d3867310e214542518fcd070e267c4cc862112ba10a45dd8b9b100219548578c87124121c607086fd04ba069c43886738d2e11245f983530ce61f9c76a487181c21bf40d38701133e2574214897b071e44bc7f089990fd6173c2e8853f0c422fac70587d7803a14d20d3c25d034e145454980e10dfa1c04160887109461a5c11d89ad0fae321c48648718d2e11245f983530fce379a3ebc933125e249c4988ef70ffe297a0d3c4490d2e09740d3840501c21bf44388acd05321f5a438c0e10e02069c438909491cb12a4643487188921a5c12e840501c21bf414c89ad0d2a010c2a5837d1d1e40cc07d8aca8fcf11243f3480f8fba2a1a3f3c5190c8a0f1c62484db0a9e47ca0d3c0e10dfa097434b81a7135a1c0450f844906a61f5e3398bf308921f5c6b0854f0a321914624418b831605540ac84788ce7021462c41a784ba038438086970892010c479867317e60d4c0f281a711e91f5e5f98e8f101e358409988e4834f112414c8ac50d2a3e5c7f286a5034e11da34fc4290f9e14d2339c8f501c21c0412e890511f20a6437e8701215e19cc04c89028ce725d452f87ff1d9e25ca12ec25d0ce600fc34b82a389521ab212ec673140a038437e8909008619cc01f80e10e021a5c224825d0fae23cc3f386fb10e2404c2a486950546136c82485af0d3d21c6339869701c200fc021825d11e61f9c37d87d70e02112484a85491c76191c8dd86948fcf112484987b702ee41240e487e70a9217fc2bb47e782ee4294071854b039d0a8e2a48125025e34fc6d382a28faf038438080430d2e11241be85250fce152444888711c760e7443187d690e3152444884490a4a424c1ce8863141d1f9e482891b0a7e18843f3425d81c21c0402186730d2e1124479887104ba23d2288c015002e0a8c458425d8d2e1bec01f825d0106404c7f289f103c9097637d803f04ba38ec20884db01823c6212ec51104b921c647a803f08921edc04181771fca412482a81e48f6f424c19887b71d4119ce07087010dfa1a5c28a85190a361b943398871135a24da438c9ad0952112450f88710a921a544408479019a035c1518d3f21bd21c627a8871128e24ec78a8dbc90e312a44388a33149e11242e48d2f0bba3abc86f8cbf0a9e1fec7cb9116949f21c427a84490012376c413811317d613646938881173e15442a78eb51022291e066847a946726b44994a1fa12a26b625484491d4603648dc84a9135a006c356467381c21c0437e84f50ce6010c4798a0786fa23d2339c909120a19cc47b88f9178200224f5c04306f9184e004905d10490386309869701c22fcc71689cf143e1bcc3228e668c271a5c4e786128ce724042ee89048c2723d45198b4f0ce6184c0708697089227c435486ab185e00fc28c851b073a281c37a861f0c8e3b5400680111fd241449108d2f003214e44e5467381c21a5c4f58e2d17e6291c52780e113d61a5c52b86f30c8a19ca52bc5190ce5293e34b80e1089227ac3098299159a3bd2523ce3b1ab1287e28c8e6693d7243451980e10d2e27ac50f4a338d2e14542518f72943f1bdc37a8e3b0a36191c6ac49eba1261124070869713e20e744f5854910c62244507d13521f927ae30980e10d2e11242cc86a7140e1bcc04d864722b20cc478d89eb226a05dc2388e6c940f112434b89f10a361bc4198826b140e283c2b4cdb90ad2170a507c8431e6201fa503cf970986220423885c30d22) (q (ReplayFast.packedGroup 6 0x252453a881d0ef60bd413987bd12f20c5c47388af10de0a3c1648113120e08548078671131d085622784db065a020c10a8a49092e00fc13f41df8dee1bec321870a82e70e840ec897916fa077c0b9803f003a191c609809b0106021c7b983990962292413fc0ff0f6e247a0b9c1df074209fc4ce81d912f20b2c01f8997089e021c4ad842905f205cc79942f98c42020c04380150a963c641d58b170aea17243f78c968597265c4ce801d059625aa0efc3a103be24d2165c53f131e415c4ad41d984aa0e8400e84b309020764052896b17e60cb417c864304221bec344868b088214542bb82cb0aea159449a83eb0a37071438744419346265c29f843511ce22bc437898f140a2c3478f882305260a4456c807508821cf47048be885f3268c4cb88e7115e12044ce82f920a62c8c2e684ff0a06209438e87f50f4a216c64b45158c2a181c09582288597021c16584d302562c5c13144af9442072403444418a06212a0ecc3a103b209fe321821104fd0766240801d014a26745f9848103b1077e14c830303bd10962128fd884ff1bfc220885304ca19dc13f8a2883cf1be437d86890d1636320efc1df03ce277a220c6430dfe1be2178c2f10e250e8600e802d170a007428a83a117e6029217cc997134625ac4bc899d164629b417c43a1803a00b41d0409f813e1d1a1d0c3a1126a17b428a825509ea110443788af12f2256c4d18dad0f762b6453687d10d6e292c17d8146888300744b543d792b6268c502836d0f8a265a1d0c01d005a13d400e851512f225ac4ce89970c4214fc4ed895a85f3188421a853f17de0e441c988e710de274a166cb2d12d1098633682610b810b0610a84da84eb1774499423b97ce412211bcbd1154908ae04283c71e3108664cc8c97133d0856206835501c5079e196821483bf086471941a78676288c42d413f83621a52097c3d70a59038657486cc80e318844c6401d803a04bc31d8071047600fc07085490be6075c68285c10aee19e41308e5e81c3038400e8071025e18ec11d803f027e14cc49a413f81c20074038812f0c7608ec01f813f09c23e5c26e8c6d034e146c49a41a783be40c209fc01d00e208ec257412f81c208ec038803f003a11240d3813f0a9204bc2708f971a7e15dc0e68934825f3b2c26984d50782049409780691a7e070c40b413f834e058c070895b133a10a411d894911ce22bc437801d0b3e263c29c81e71f2e137c11589a30bba1f6c52786b324760dac40e88270c5218ac3bd8beb137e1dac3898535051e082c17c813f0599079e07081a7010a01c400e84491d960a048ac9014834f007422481a70a92079c4e38645218e3e5a0f3c01d034e15240709031046e0e7443181e709c23e5c69f917c83cf01c411d803f003a0384818864718e2112426a8fd503ce24d20d3c0e10476069c0438275074224d20d3c0e1131e14e44ad899d085208ec4a48071007e239c437801d206208dc4bc838f034e268c2ee87db11aa36f4359828f06ca18a428188231e3a2e6c2208ed8847701c400e80e11fa22fcc160823b0d7336ec81846658f723f420f3c5491a6a34fc2b981291b96079a325c93b12862fec49f45338892021428c84e11f2e13746368d2b085a19e411f8249048e27445d6807c8a3734ac2248087078e1e9c04085c3194e034c72f86ec8a333b2c26984d5078204946369170895f112476591591fa910c60e68d2087430074038803f08921a6c4f883a101c237443858e728743112426f923d034d0e062a481ce858319141e38a1d0fcd0a0676584d5073205d45244279889236d213ac071003a11244e383c70f4e13741cd8431100908ee26f860316dd08de038801d17e600fc323808301c2474438581a78892137c91b8ecb22b20dec9178a5280e3038400e851900e218ec1088b850cca252475689a3046e145428d8449126a32f41b0823b04362dc440b81a70a92306c3708890834f36e41bf85c307ca069a11dc5c90be64374780898e846f13847cb84dd098631b421685c3047e19e20d3c2610cf101c607085150a320e7427a801d089221bc473895b170a25e44ce8647071e10a403883a106c2210c48f8935197a3e5c2618881197e071c2a88057175a205a038c38f0f2628dc51a8dc5161e0e24245862923a901065cf8976803b010434d80e1034e00746a18f72803b010434d80e1003a268c4cb81a7058208440388f9709ba08dc4c78935161a0a6441188cd0fba3ad45c09001036a08ec2388ff280e31a6c22484d309aa01c46b882748083038400e909704220104140838109c23e5c11582790c2a35140e6857d0d223d6415842799346256c4bc899711ce22bc13c898e8703069c070844909a6135465e8a3307be36e458b8d1d010a101c325833122f10a0607089348083038400e9097042225e44d1899712b6239c45781a700823e5c115893504f2263c6a28c5b1f1d09e61c78b0d1046209c3ee8b9b17d62e045fd8aa5149618c43178bff0ec226fa020c0e1003a425c10881a70892134c26a812b095e405200ec1a701c2112426f89fb0dfe13542698d710502256c4ce89970c4210a429f88e7115e25e452b838f190217442e78e0b0fd62e6c5f588011b1e09e400e85331a9e140c0204237889238e420286b9046e152c1bc81ce85831a6c07084490e161ef416086f71dfe28548a884110942) (ReplayFast.packedGroup 6 0x18c4e486db0036315a36dc063139232d4293840f0da21b6a1acc5390852266c2ca85cb0caa200440387dd17362fac6478c110b05076603386fd0946111c34c83871ae237542f68e830d7e07641ac8ce30dc226844c9895f133610a42ca85830b962f4a1acd16d229e0d6465046e199c6455c3f4848284270a7c10941d980ce375474186bf094635c41c386fd0d3224e436d915719c6076236dc4470a2245b465041e594d2164437e864d0946111c34c86db1d0602c45808ac503ca2a4c24e84f5070e242c480890511ee32cc5de41e58db63a0c58084a3016229a436187850d22071c22386990086415456288950dfa1934513808302fa07947e681f3070e479c48588f7120632cc07241d98dc2340c0ec46e18fd22b7a36dc5910cdb19b435c46bd8fba213a35cc4a3088e1a646f68a928cdb128c223866d0ce302140be8ab91f9919b67b880f708f20054273837e8c9b164c3818d108163111c34c847b1ff602c400a85ef952646b424e45ed8952113452345d188ba25bc21b802d131114ce3838d108a47393c4c4451b868e0e5228cca2f0cae3bc411a8fec8a2b384c75184f380ae3f22267c17d095512c6348869306bd12ae291801d0a51118e1f784ec813b007404e44419c82258a1ebc46107a310dc21a897087871bbc4be43b9802a03f21d4c8e5008a0e8606d84a91f2a0442193c97d1982022217cc43713110b2e3da8a510f321f3c3eb83a885170a641578e9901b6093c03442818a9217ec14084150c9e35c48c742818a9235c42df422b88b600b2110c6931a8d084637286e7030102967f480a511b2414421e84f7161e0e3c2148a990f7d079e346801d0b8e06bc6538f5f010e020c6f040399812127428e851f017600e46f386471139077e2a48d3f0af607340e28f6907c201a20ecc4df09f6250208ac115134600743848f651269045627a801d096621bc45788e7132e26944ce904b131e18842e590f301ca3db453c8623105e20cc0ee827b07fa0d2c3be87f1098e286c32a83d107661e943b7871d00aa37d408a82f3184d074e4b79065132505ce0ec896a828b07342bb40a580223f7a04dc76d0f42051201fc82317362eea00ec01d005a02941d0803f013605cc0e981e72062077c524817b0d3613220f3c69b089e00740428e3b0c8a0f1c53989c7045604a42b284f31ec63d820efc1732062026c01f81d3014a1a6c22783a103ce077c31d851909923c3c1cc41df870e00fc4d180a50742088430f81de83cf074c0b99031013600fc05283a1050211020efc99d107e263a04dc1d3014a0e8428a80a502e640c404d81d312920a3c05283a1007e268c2278a7505ea0c6440e877b0592044c160403f83a60e840ef81e703be074c0528173074240c401f809b949203cc483403f807e007438c83871abe267400e896b131e14e404d861f0b061fac5228bf712b5026e609809b0731077e0e980a507421454052869b02e60e84818832703bd074e052869b02e60e8410882cb03a614cc35c41d38596084405282f903a619041458c1285f3084488142cb8422029434d8173003a0b2c35c8645078e29cc71d8b7b143a04ac09982e10a36205a165c98f003a25ac10883d683a702942278173074200740e990308423029434d844f02e60e8410884ab0596101417c84b11492118c1dc83c3233e03c44834463889e1a6c20284b1092e292426d86bd08c604cc6f88c130d2203fc913856d099e247a17cc0a50d360e840b984ab04220be2255c6ff09550b2e10882ca81c704c407145578c1219e2299c64503ae1ef2145c69b089e0e8435e840507860a2a28dcc6d13a10a2e0b983a1003a02044f9856504460a2c41d8bb08a2b3ddc61b44b18d36113c20a840d0d7a304a140cdbb089e00740798a490502476c1cc44418d3600742588f72864f113c0bd8177058229220e9c13103a6005c07141df8a66304a052c01d03be029210ac62b1379079e32283c72126079a0efc1df02e60e8400e82110d7219141e38a1d21ca439c26d8565025604cc0348515102d08462208211206201dc1978327042914562a78ff889931bec71886f68423110432282110de50c9e0988495064e01f42dc85ee864f0c9c39244418d161a3426490d30dc631a2108c3c7143a439487390d30d7e085c2e141df803a25ac1d081730a2a25e42f687bb03be265c05287e50f9e268c47388af10de12cc49a84410aaa155c41188250f661fd43ef83610c9a267410885d11a8a15d42bc86070a35174600e868f0ba23e3a326cec10b9a28922abcee1074e155a220c9970a7e268c21a88af10de263c2208b0d0c62208c41287b300ea1fd43ef87a110b628622f6c9a3132e00744b58a5114da2d843ef86b70d6629d459180c506c224d417785c9140a25244ce8299056617b40e281cd206243941458f8f042215d230dc1cb0af917b6098832f05cd17462a6921c8aaf1adc3598a4b05f622f2299ce430c99118e34a846309b5145600e80a50a2a3eb44ce44ab9c5a12aa28ac01d014a05cc1d0865305f224d4483891f05320c0c15780cb055a071c0de89df15d5118e099861a85f3193410a903083bf0e4c0ef427f84f6174432b42299b36118c32b86550aae1cc210ac131065e1bec345822909c613520efc4ff1b2507664ad836d131d05ce00e802d003a05cc4b589a3074207645be81df065a)))) (q (q (ReplayFast.packedGroup 6 0x75c2f9805f0f7216fc2e0810f205a1dfc22b89f321a6057464148539bba1aca425ca3d134520ee1bf89b500f920b62bb8575039a0dec034482b9216100c4844821849e074240dc4fb12bd205e4c984fb12fd204e34682ac8103115c22a807c80ff05fc5c1407d80fa020403f810e824b049426c4803851e24fa3fdc3b1096d1fbe21b8f1c8f9339145208e4a8f0b1e0440e44cd8a3e1474087449b9f2e13321f6c68d0d550af6214923a85171b1c2ba83eb13c509a680889688463424c37a84170ded04e61f6847681eb021409c8c0681bf0c0c14c80df093603d20fdc37f08f503d60fd828b062e1fec1f480df0e061bf43e48299060609a433780b707160af434a8231067202146378cf901e90af634c8231857a23f20fdc3e901be005400987fb05320c0c3c281fb046235cc2fd8549100642e43f74803816e0aba3f7caed0ae907ee181829903f6037a118c29906060bac118806300ce0914276872a8f0b037c14c83030937034c15743e981be005400987fb0dfa00b4224880513e63b147988b411a3d0a2e06f8299060629f40fdc0b3055d037e3fd87030dfa1f2414c830307d21cac2e481fb05160ab415780df0cde307c175838b151216cc10f87ef062e06d4016833918de05ec24d86a10d2a11443c2449b836a126c3c2c2bd12e225f44b98cb100b50af6660890b120223fc4828eeb0a723aac31382bd001d126e34c845109350a2e13483e90e5617ec1818299029607ec2e487fb0e061bf43e4866f05d62a240ff83171246455c36a882f0fe23ae448d426986060a6415741fb87d21cac18181fb0c1e0a2a0fdc80307d21cac40981fb0ff61cac2e487030dfa1f24134861707da3a0c62b84770f0a3304219905919c6455c4e142699392180406d8eee83f71fec381882d0f920a6418186a5055a0a2c02181a31dfa1804111826903f5204e3fd83e90e561bf414c8303187e0bac0bb82af051639a41f183ed0892134c7418af30671026604c895e902311dc23c83ed0c91200e1f4872b0606019c14543e98f920a6418188051cb6200c1f48b0090073d6c06f82ae8ff70c0c36588030ff6201626f802c90070c0c36486cb07de0a640098f5b18d601a463380b31f191fee18186c90d960fbc14c8e5b048a45323e4c299060639fc15682af005a035406587c9048201a43fd86c907de1b2a3fdc29906060abc06a8e7f005a032c3e482ad0346090437e87fb0106088c4e487ef0a9e01a40428703077e2ea23fdc299026e0e2c19c8a888fdf020403f807d00191f2614c83030f911f9e2148ada8f933f0461f478585320c0c6a58785055e0a2c06980db0c02319c09b808302ee088c61f47c5973e2af45bc47bd85320c0c36486cb148629bc308815321160714118456f8ade41fa339c3090d9112664aa85cb12ad0a266298964821f003481840378bf615246c3401184960a22007ce4b0a1633c2006d051006e3fa4007800d002219cc00c810f0f063fc2087c00f001a00443398019085200dc7f4801d11b213dc5c58e4e807b177c1654037806e129c7334037801e0044006803d1bce12643e286991942113c46c87bd103613d434980370d561bf476a87c90a5e060c0878e668f931f443e787b314da38dc35b80c505de0abc6b047c5801e003400886991942113c01e8de70a4e1262339d0510ce6399a3dec6990f7919ce3e48011001e003401b84a90f8a35642c986ad0d1619ca3e4c7c90b2635623ebc36d0fd11f260078011001a206c3eb87fb06da1f9c3808ff10f921fa621b8b9900b51f9e6ac87e708d63fc23f3c011001e00343eb87fb1036356401688d90a7200dc4db8699036e3fa40da8eb11bd11f2601687c88faf003c008800d006e16346b08d1b1ab11ef625187bc8f8b1a643dec44719411ede37090ba8f4f11ec1f58b1a8f2f1b9c58a89868053128c1d080d900511e4e4b18f0d130d1e46346868b01b639da317c3eb0566422c23a84ec8bd70ebc31785a6844f015c0af854f044d168e02b815f0a9e15ec113c3eb069e089c034402788960de423e80570af5000e5368a51086e1adc359845d047a05241ed871b00aa1d2c3c587f90b46032400180a3004d168e528843708ba0f6c3c3836d0bd6032405180a10f82168c78143ff800602847818de307fe0ed2110c4471122149434a859719420de40ef82208db7128c22786991d0611e435c86db1ee2145c60047838c4e2afc280868117f11dbe1f584f08e8f1bac00e86e88e4b018c27842f185e60bc238ec9a709f6261a387c2990e0639ec18186c9152a422c0a988028df3140454f8a411b251bbe4b989511a5a42a2372c31705ca1bb21e8c6e507a22582376c31f1bf51bae64c89a68dd325fc4c385d313011b9e4ae836d13211b961e88c2a8dc7021c14346e18b261ab236dc6b9157202147b8466d9bee3c14173464d894630f21acc4fb173d0386251869901c21ab20f2c6711ee107661c5833881e3128c33680b081c329a4326859103ca38ac37e84a3088e1a640788b011d062c6c1b080d7019a01a41f68375194203840ec89a11326257c4cd84290b2a172c3c8884e81c30d4c07041d99266455c49386e1085220043fe8c21149a43cc27a8d3d1f9903c637e84a3088e1a640ec849d092e03c407984f50db60d648ab90f31066131c49389330dc307ac59f43599342264c1ac895e8db7) (q (ReplayFast.packedGroup 6 0x281a330c5910a9a402217cc5911b2a23d4145c5911b2a27aa0fbc3af1f6503c61c78e0d161d02e607880b90b260a2c022866103ed03c607880b90b26244a0fbc1f7017105b683c892681e302e42c9828b01e21c3c17c40f190b605b4334869701e202e42c9828b0e0608c433e86e50c3e18ec671891906da11746ec88030f5e28dc5fd485b90b602e20b6c0b902da216e2c9891082db216c0b680b90b26245a42dc0b90b26248c3eb80b90b260a2c48c40f182da02e42c980f110b526a627d89629193254c21b894e917b25fc21b896490b7245c21b89128e3f22f447d40f18172164c022828b01e21986330887f05f119862548703184903c638180b90516164c0b68661122a3f2c0784661887a245a249c97d087a26221f3c911161e2452199c43d125905b6381816d00590be624980b883db24b421b892882030c744a040b98e061aa40f680b90e0604043658b0b1f8639ec2fa85c905161a2c34b86990dda0be40b6847908fa12a4485836120e60f9a17ccf2519c61a5c3768699005a0f443a0883107ce248a0f6c0b90bea1c0c0808e7b05f21a5c7e18f25051618343658b0b0666338c34c802d07a21d0441886ed03d90cce345847908fa12a40218d07002e0cca061c0c300f9040605c860d0e062c04080866110b61a5c33486f50de61b9413284ab050e1c7c118485b81722a540ae860d1602277c2fa80571192216c802871f0dda0f44145868d055e338c7928741106207b61f381ec90b70a2c05c860d13be232458083d1152a015c2e4890d05f21a3442d48c98e06303a372c6f502fe1bca33ec10f0956190c509410182020be2305c17f0de90be638186a8844b0be44b7410181722a543068b0113be0a2c02b85c90d1a1a641e8885b0e06089433e861f0172183458089df0d320a2c2fa8697152a054c02b85c902020f44660828b19c61c7c79287410e8a07b441887590dba0c9490a42258172183458089df0d320f4414585f50d2e338c3468a9502a6015c30585c9085a021c42d88c90e3e07b479282250e821b9441883e691931a641e88ce30d2e41347458f2512461bb466783e690b73f5c47d89010f6223e2080c69907a21a5c660868d02020b9c175831703fe24e4671869707ce20bc3f889311e6a16a21f3c6970d32330436e862d00b62602080cce31e4a1d04418885a81eb0c9487a40b991921a6434b868d13521c0c36386c902be0a2c5688067141602e427184e707ce0f4433a826715b6037c1c186af03da03d4462818f010a04043289101056107b64a6899312de0a3c89240f58d2e1a64346868b01be1c0c36384e319821bb430f86dd1062139c1e8828b01ea200c66540f595b21ecc06f86c709ce138c1e88cc114161b240af8487161e12140738387199a03d40628b61129d03d613382b1220206f40f6865100fa041c07a4adb8e062b6a575cc9309592b6e0af83830e3e0c32568c7030d8e1b240af806904921c0c45248c98e061b1c364815f119126a638186c70d92057c34488c9919226a403448c98e06019c1f389b707050a2e381858d119218142c6870305152b3e4938dcd12512b2e48d85d312312b162a187c10336161a53fc29b14fd118e36584630d91276e18589da957f24ac663850114e3007449c419383262d222d1ca710b45022627b80888adf15bc69f4abd9d0e12e255cc4fb1509290e14d829d00f918be31786cc800f1ef42fd8e791486001c0af81de819f033c03e41458c22051255bc6fd19aa1bd48098a9b882e12aa54cc6890d1a3e82546c699147a165a53fc299053a3da41a7807c94fb15242f98ce88b4715242fd8a430d8e057c034824d0b463682538c6010d8e282c1f580368ccf199c1c581af054201f2530c56b08f9295e31e863f021d293e31490e90ca9292614c82ea948f1a3c2e084110b8929062e085c707c60f2a51ec45308a201f2519c6f30dea30340bf810e9453121427b88fe944b0fac23d4a2381ae057c23c410d895203640864a1992de00b419348a999da393a339c53906ce0dbc0118b9b086e2a843138aa90e824354369819b105e20cc3c387f1098e378c25b8d9b01560ff438a876d0f420ed42e58a7914362bf411645198bc21462056c0ad0ce5205e3d98b788f471f443e787b314da38dc5b186b683430db422e87b310461adc17781a08f271b3c34c802d0f4613ec496898301be1c1c61789530f26205a3d1c6cf0d321e8c06f8707070a30bc4548a1592b225740b5895491532a1448247a392661e8c3e68a4d1b611c7e01684eb01be22a438186fd126624b449c84fb0e3e1e8a507c95916f226324fdc02d09d622a437e8cc10e06037c499892d125624e44fd8d411cc127ee41a89c397d61e8e5cf8926808325c43d1804112a126d617582e502ee0ce2020ca9b00811e8e02d897c87eb292c296811f07ea1e8a454c9c3005a13ac06f89b513f62f3c8028697127224b402d883115b222a24fdc9c3136a00b427580df13f60e144998927011224aa4fdc02d09d6278e06f88f493b7307c36449d5865e0cb408749d3929e258c4b083d117ea2dda4e3c6470999270e01684eb137b037c49449b5805a13ac06f8cc711b30e1447a48bd886e23fa454c9271b5a24aa44ec4fb17910346068807c90c73b2c4f9807c90b72b7c491477f95b21ecc1e883d72351115622a8a6083af087c827405f8a92) (ReplayFast.packedGroup 6 0xee2ff8d3f003a05bc1eb836900763d2406d81a10ae647121b4c5c90be605bc1b4801d078e26720d0c5490892068444883ec87af17cc499801d0bf605bc69f83d708ae00b44d286271095115e00e8449074212a4252895b134a1e0c4bc43d787ae00b449a43d7803a17ec0b785ff0b923e5c1eb86db003a24e400e84570923253449d8783127d115e31389c51066131c59f892687db149403e43d793460f1e4d29249129104a6094807c876f007434e41a188920f241bc849a82df05bc0d0802c82df17cc0b784f50b920da44ce86b3103a293400e8a83134906860b78d3f025617fc0d043698bf6268a0d0c4491f2e136471183c90b6a2bfc17682eb206a2b340bf8a77092212aa0b7cd3f025600742ff85fb0b924124016816f092a075c18b82ef02be135422789a3134a3ef4201416f9a7e04ac22a8aff0bfe17ec431816f00fa015c0ae84570ee905be43190e5078e136c0a9813300d20edc03e410d890213dc0869066803300644b4895902de129c4bb802d13060e3c72687bb14a21f7c1b4836309ee27b44c68ad910621f443c38aa30342268434b83d7185e24721ebc6fd07ad068627b84371bc612dc6858b59191a02841fa416f82de268400c802d130625a44ac8f8507da1fa44bb836d131a24cc145891c82df05bc34b86fd0d5505be00c802d130625642f687bb02de06846ca45ed94a20064016898312d2267c21b88e310d617b20d0c01912d225640168983133e10dc48e8591131a41e414681a1126517b6001846087db142c8648e448033006449943a181ae138423c416f9c9e25da086c01d1305006625480d9005204340b7847b0d26112c4d7801882df00a408680d909520d840b786930d1a0a6c1f68ea30d5a01f41f583a1056a0bbc3618227133e26545a28c8713190e860e381ef074201a20b7c0d9095201e470989af038e01f41a88375144601a2086c4a90026005414e844d0bda45bc75181cb07d620ea014c0d9095201141d08bcd021a05bc363802901fa21fc14e837b1c26237c15846c7821a12a45e6816f0bda400407e46239b72221468385be8c2f020c4da4611897212dc0a08349139914ce294830513ba2c0436345298d9613a463543e98952030426f8da301ae47a21ebc9691306267c471886b14a2000c1eb433d81c214ca116c7890f161da439c870d00aa08b427e84451b010a861d084a901b20182140c01d124506b601681ad034e0a043168902850300b40d3824b803a242a0d6c01d1e69069e22489ad09520364751868d055e2e3c15841358d32128c3704099805a007406090af034e02641e186b31046209440e8b9b098e293409a899b13422d744af4135a15e455c85f8b59035a2d2a04cd0af013204d450a88311736092c3c1898c8497455c5fd41a7818242bc67181a68133266c04c89a084331c1c4e741f98e0e1aba0d3c991018200744d3845b0966069c0fc906c834f267c6be899915062c9c418882f10662e6c3f884c7149e069a0fcc0c1133e00744d38d7d1332116c25984f507f23f341c38aa915ae1f945cd87f11002069e10c86550852069a0d6c4f5070e3f3206ec4a30f6d02b618486a50159030601680b9003a116c22484df01ba030462b8e17095245cc1d581ad0d9a17240fc8a6f0c22036c12e84f50496266c4d0809915cd092e8ab90f3105e1fc43b2890283f302e40608c570952010c06e8b4f0d4a137c0d686cd0892385c8b983e30c2e093c12581fd0b920eac741801d0dda2464491891d0c460cf20d6c0c118ae12a402184df0892037470b9173169e1a843528e830172007436082790afa0a0479890fb054e0ef434a807d035a07e44918919123a244476489148503137c22491731aee20145748e23243d09e60ad824d05560c32060c0dd09be02e400e8f59163603041bd82791bde426a13cc01d09be3d643668573056a426a060c0dd169e3d646d186a109be407422480b91b7235e406084d281bb0fa449880dd07d20a0206ec70f07d2137c22480b9003a206425184a90d421c6470b82791aee2bcc71185291e9a0a8406e8e07100a018c174840504450a8626f80130541201606e8e0724691c6640c84a9100a137c2248361203a04ac38c8db909a613d459389009033201426f8449017211dc1b0901d02561c6440c80e11b72134c27a90f310622e6c5939070903324642e5831f109e2acc837480587d229c219ec995133625d44ab8cff22ae14046e9833c8e330dec5378fba8543112400e8133054227cc7118af30a523d343e1470f900a00b44f786cb09523ee440c8a0c8e070bac1c582228b3b3ed458086111cf9114e17c89fb1f690a0605c893283d307a448541df85f224320d7c51d0c821cea07bc6450c8e043a05dc933159e24ba01bc2f90d3202e42a485fb0e0602ec01680f70b461bf435281df035e28f42288453006e44246b7883d148e17041e5864f00ca0f840418273026e12542ce403788a228f42fd80371d3623b45768ae91ae5077e2fd85491ae200dc6f585be835f125c24e817d1916149c20785be81ef02ec38186990172001c37e86a5050223c451e8acd092e127414e8e74817717ec34c80b90946111c65c8acd0dfa02ec74180b1112a037c0ef40bb8a920de435c80bb171a06bc07b85c50b82020c8f2470385f21a6453585490bf615d452987192212037c6c246698086))) (q (ReplayFast.packedGroup 6 0x14642d0819b0b15051e38786990ba61a5c19486b10dd6262c2ed8865114641a45a38831106a2e6c5f5831f0cc20e3c04a8a8f01d607740a3880c8e1f22845ef82a28db7140466c801d0dd5174e4ba85d312e51b1e1e88dd90e8a0db43ac852e8d5f259c2e989648cc3255c2e989548a5f336490b44919206174c4804175892205d40094491a2ea05d409b43e98a5a14bc1ec88d0878f27c403e41e189523bb20b2c003105d006e1f4801b129a11ac487401b9276006c49e802d128213ec55c805b128e20c43d981648037243c0f0859112761984326893f078e1c044a686ed15ba23dc21e801b12810f1e0f085910c9a24fc4a381e10922007434b894111ca0f1a248c4810922251a330c1e10b221abc25488f68c97152c03e41e1921e078423583e9921e0fa447b452989ee2d6c72744f38a5213cc73c41e19276078449f894d0a02250c29c8851118e0e3c55891d7129a078471a893e84f314044188dc117121ce20f0c27903c204d4487427991ee42844a58279121d147627d84371ca620c43d9867308b9078601681e1129a24f44a0894300b620c43d98b791275078647b851d128e24ec0168941127a250c3f3893f0a3a0fa40f0451d928600b44a0893d0172252c380893b06da1a5c21b87b108ba17242e987af128a28d43c08ae50c7613d437a84b7242a0eac853851c87d3006c4a0894707d209e434b86fd070a273c617893b127e24f43f3894287d3252c1f488230c950fa600d894112961f743d98ad907d2250c78a8925109e24ec1b08e4f16f224fc800893c87d316446ca83e88c97443435982c5205e072c2e485490b2215da13cc94d0036250405c866110622b6413c82f907d324fc727893a84f3253400d8941017219844188b9b128e189c4a1864b01c224ec40b893c80370074016869f0952006c4a5894d0f6e1a64860893e803712a41d080c107d2137c62b8da32396272413c801b14a636e234fc1a70059198627d8ecc8bc30db42f0827b17b61ffc59e464994860aca0b2c45b086e11742308851118e02e44a5893b06da3b7c4a1858d02ca48546ca88f682cb10dc3dd8ad914da1e1c3e88c030d6e1acc25c852f047a02840b28ffc8a3b147428f8f6688db11b40e280d2800729440018e368a8f151c2d446118dfa31ca2ffc0d30d2903c629c80f08bfb10a44cf4519803e1842029c0530a3117b600e885e8073007401c45eb8d9e41d22b7c16b1e85140e29c8a4e89ff02e455b449b803a45fa234c4490935115e29d9056853b114414e444d81320272220c0170cc1099e29f85ea84c3099c13043ed825a20521f3c081223d0e8622483a082770a6c4d740d3889604ea03ec0d300f9049e093807c825b04b403e40cd819a01f2065c0cb00f904ce099807c816b02d403e40b7816e01f209dc44d00f902ce059807c802b005409d4137802a04da009c013026d04265ea8b3e817b17242f985fb1a7e04f401d80a503f202f4499810906bf258c4b084f713a5042649983d1021206843598823104a209c3d984c717d6118400f83e721c6140c27b84ff113e0d7c4a943e792e2234c44d895109fa13e41afcedf0e622cf20d0c98709ee25ea084c93302121acc0d041099266270c41340bd821216446ca80bc867b2bfc56641f982121644052803b0bfa17cc2a4835f03f21a646ca84a301620de435c833d119a21a401c41f9821216442fd85f307ce2394254869703f10f9e052803b0be624cc495892d078f10f427b80ff15b21f445bb88f886bf04242c885490d161134225807d037e15e42348c86854b0c7c4d3429d9976125a0f3c697099a2d4c00641a1930e25ec044895c82af208c56c83e682232c3c4a94109814a243207ccea901f1041e15e8950820b035c254810881ff2c3c47c40bd91ea029605e829903421a5c01d85ff1a7e17cc2a4810706fa072c4f58c87185e1644145810501fe040c15a88e50af2054488481e70c3e191c32282110149041e05e829b053a01f43498d3f020e036c1bc87e308f5041e05e829d034200ec69f85fb0be617242a488f30032011408883c7122a011406a84eb020e055c0c189210d6629b434f891082af46840b0410786be03541778157054a248435a81070af2208c073836115b2405c22043c7822234fc06a86970ade055c81181070d4a38a2088cd3f01aa129c6ca811102ae15ba1d4c0c50efe2b8a05ed08301790d7e3d988230d66248205ec549017a068434b86950d5a3a5451e80fd09590d5e8498fe281fb2244458807c817b15240d086970d2a3e8469f85fb0be6172406a80192106462c3568d9507522bac05e892101fa22b4359817b104a1bec263861f07ad06862a483c70bfa3a5c1f68a8d1efa00ec69f85fb0be617241af8357062e24240d0890a86af242466085210532172454482e5024e048c10e85b50b6201f4006835708321acc20d8d9886bf17f41e38f7d0bf6152474b83ed151a242401d82990bfe34fc2e48acd08ae2a2417281530c92049c2da87911fe601f41e885730d6623f41af8823070e2b645144457862e17f41e38f7d0bf6152474b83ed151a24242f982991f4217240d0892287db0a642a4821f038a310485a89b487af2cfc48843c7878e17ec2f985c90e0e30bc376892312423dd4313891c878f17ec2f985c915321bb449183691242189c7ba4369803224120d0ca591f49) (q (ReplayFast.packedGroup 6 0x220a215c42b113e10f40198031006a22bc27b848d0f761efc3c389fd154a161c2c488a30a6e14fc30f88a7017a1212291c0470d661adc25b84b9047a0f540a18e6e890b3fd42df442b803a22dc5f2801d116e1404018803509150d06347854d0a961f820eac2910855024e04081290185024631680e506961d9a047c32f05ce0b940378c41025a153c09189c90b7e1b2436f86fd0c76085c00e89850d9a26742a78b0112d61a5451e89790112256a037c21f042e04b409183bf00d101b64c180b9130901ae3d283b4809720e40ea85c0809312143dd8ad914da1f445cf8ef912a9011e45d804711a6023c02485291195012647388d70d3e230a023c8e70d3222fc048806f00da01ac02580470092024c53580e10b22164c47588cb0682238c2ee8df31679024e47388bf119e00b446b88cb01260be446d409386da0124025809305962de2256c4e908fa0dec1bc8def0c91124e0938068864f01e40de80d2861f153c2cb414594a605142fd857522020f7c8848b0121f508963ec881d0aba3a9c35a41d383a60c3c19389a1095a248c112897d0926264c2c881f90a9215dc2ba895f037e07241b0837906f6034c0348c0501a21e6423c87d30fc620f2249c225061e14e44af824b12fa0e3c4d08429116e23bc4c484931982148c7278bef030a1efc31586290e59089649181d301c21a6425687b683a70c3c4d084ad124625bc0168989044a1bac34c8c871326257c0e9842916f200f63d885e100791bae18789a11432257a187c90b1246164c6ca830f0e1d069e06c8e131d46069c374c47b14461dba187c90b04960c3c05c8923095a1edc345847908f60fac2788a23240a24e2187c90b01b224e20ddc0b9034e0e84066830f18da01a414281ba8ba314cc5a744ad895a12a44854523931233047278be10dd112b637587d10f66148c256892305f2074c2e8896e8a471bac3e88ad912be129c291897c8dd7257c48584a712fa00b44c48b770dd60da2428c3c915fd20f65bb89889077152476948198a7225ca40bc8af10de270240ac5492295092e00e802d0496069c49c46c58b26069c02186c4901f22c403e480595fe0baa3f1c01d127200743f18f3920160ad402b8ed28fc700744d289231532321c238802c87cf02041f38d1f09b11e3621084f90a591e0e2a487831da510066bc84ab09a50dc63c68370801713f4005437f872a0ff420084b6844f11e423d822706fd0496040815f02b604941e480c28fc3033423d47d7802e15442084791839207344864783837e0724034812920911dd6040813309b247b4330476998ea25823a3c7471df11d9657f86948e8f203c411471986f20cf2225c44b08f211dc06b89c91f6d148e01685228e1f257c375c0b9134e194c4b7897d11de21dc01689891c9e000c3dd465181b21942374cac7134107ee22384a30d323f3424e817d03f51b8606684788db705dc00946c7853203f410f89d903ad10462e085c508220f2a2caccaf0c9d0c9e2ca80c1064d16564cd89a1134e165441284c714be257a193c3270db516562ca899b13421b1c36dc96f133601c4060853f124603844af897d092633045f845958b2a0c9e22d89a112be36fc19382f912451b1e59189a68b2b266c4d08b23003a03044d3444d9b2638143dd426f92a225ec4b08b7f12e5079e22384a31636079c23d42698dfa1a9a038c3690b2a188434b801d00e2240c6ca82a30db6255a038d1570d8e187c34b844d0dfa1b9440f80710956184484980df1b3901c603882f914120da2038c6c7089a1bf41c2844d0c3e1b1c308881f099a099413780c10086166407081f3036a09a4370807119c628c43f08a5b0dd2283c4c146e98c42240a370c6e112b11b6e3108269130202244ba407180e2262a226c369089a1644504444d86d2113467190af0dc21b6c310898b1302240c3598ef30fb6208c134836115b2393c4ba90011b391b8631089568db7267c31089988d8f16544d046af8c5e053418b8abb10c51986330838b09aa1364207810e8cc304c44fa403f807e2c8a328c027039a29dc23d82af06f2290a013c2b1004e0ad2317c44921da05341e085f709ba136410d8132804f1a440138a428c1f183c274cb01061213a2307c46d0c1e29bc06d830b08fa15cc1bc86488c1f18bc30789d70c971534325462f88da11f4307c37b21f513a62748b0114de073430782b30d22290c1bc857a8c1f2c040e684e914de11d430745d38b3a0a642e98b0109be1afc0e6862f0566183e2bd8cf30c95174e14c846d0e5629bc30780db0f223fcc53086948b471a6c39d86f5065a13320fdcf7123b207ea248c15b05d1091612282e884ef001c2d14147828e19820f3c3eb1d69051e3588a05028e12420d6c7011e1606bc0f341478d62194437481ad0ba61a644508147094e09dc37086ab00521c0435787d70dd5194601681ad0ba6228409a8aca835b1ac432886e90d8e20c45cd81ad09222fec0a346c78d62007457086ea8ca31ac41c788a10ca2393456c883115be2b2c23586ea8ca3140427b87468a5f04cc06143298a2e144c08741658cee31e4328414791b6219445086530d620ca456590ad028e1c04357802d0dd61ba40b2805a8653338c4c585d90bb6236c45186b1094e12a42e986af005a198436d8435071e1ba429786c715461eec3df80a314a21e1c4fe87df096e) (ReplayFast.packedGroup 6 0x23e22c0c69911fa1a64020803b12561a3434585811a9a1ba670980d90dd2102a2c0c699008225ec34b803b1982074c56f882f14da24ac41886b705de4814062877e80f710f434b8699007633040e985810f7620bc03d848c8b0310f434b803b0d3233040e9868d14da1e1c35b84b905de044c43c82e710620c5c3bb8ad90b0114563c38a6d16461acc35b84b9096e17942f1814306960ff402a806a82231744234404180820a3c00d80df0d3224ac01d869703a602e46a08cc10da620c456c86851efd010605c86970d3200ec66081d30bd620c428a83d10e821c4c47a81d3198217ac4188ad907a2010441a8beb003204445bb892680833304020471381721a5c34c803b1982010405c80df0d2e074c01d86ed06d21a641e88cc10bd620d45f5883115b21ecc34686890a86150429c87131f4236aa389c96510ca25fc0448d3b1c2a1f7c074870c8a2b02e434b8699007633040e985eb0e2620c456c80b90d3214544828b9b0d2e00ec66081d30c4e23e46e388fc8e2b18b447e45158d1a1a2c254840b1c261b0c28a471381721a6449586970d3200ec66081d30bd620c41998ad90e2516062c0848c8e271a5c34c803b19823dfa199c333125509de67a859104ed134626881be83ab10040df402f805e0752023c047102d1c460238e6e87d300bc02383e8845b00bc023822c83ef011c01781f684f3011c01782788a3300bc02385188007011c0014053808e014a178c04705e100ae017804700551c3e0238fec845300bc1144425805e011c212470d805e335a375c047005e3ba203ac02f00e91b7e01780470e61008601780208d5f00bc02387a88d47011c01790e08d43011c0178fc68ceb00bc0238cdc8ccb011c0178f928adf011c2b74649808e3e6a31fc02f008e334a31ec02f1a7118be0178d18800b00bc0024609805e1c5a301c02f0e2117e601780471a011746017871489a300bc386449b805e011c4df4469805e011c39e4401808e00bc39c4263808e1c6a02ac04700a909760238732848f011c38941bf808e1cba0d9c02f008e2bf2094c04713fd017643e892a80771a3402e803b025206cc3048251049e0ab434b8699213506ce094805d0d121e4476941298076017401686891f2e06fc1238ed3036640741bd837900d23fac094424780ba00ec0df802d1f2e1a2c123901d04762042123c05d007606fc0168f970d1611dc11dc4a911e906fe0168f970d1606fc11d84d9203a0f8c882423b8d3200b47cb868b0d1220443518e9504763d2444482630166100465284d284771a341bd85731d2506fe01686891da607140d9856d203a0de4094882c83671a2c34487d50ae900ee02e8699005a1a343458689007620ec0d98f97043638fc20083c100d206fc06d81c5012604a42679048837f1a64016805d0d1600ec34481b31f2e38fc20083c1043620ec0df890c8367017401d87911075017634c802d0d1a1a2c34485d100ba097431e839d047617e40d98401229e17148b691010352090c11f8247008a243443f82b317ae210c03e42478b2607d20d9c5d100ba097452b861f09361a5c0e986990d1a16ec0d9813105da0bac18b82ef1dce25ec836899112ba1b4c0ddcb9d17f506ce02e825d0b7636e41e485d10c7a08ec033842d0bf218fc30f849b005a1a5c0e9868b003627144178a6d048e11ec0d9890d0376443448441b3805a1a34344807d038206cc36281e2848f1a3435086a30cfe0a1412382491d7508ee2e8805d04ba295c30f8699005a1a5c0e9868d1f2e449c1e08db90b76466c034823b1e92035c81a84f5003632344958927057f18b4418425d80ba174434c802d0d161a2415f86031f2e097420084d30b7e11a42688ca884bb1a2402e85d10c0640b40168f970d2e074c15f801b064a126c3458f411b72466c44a8f4901ae1a84351825d0cea13d42e4890905ea100a301c68d0d161a242fc88410b823d0411f867b217219e215fc02d0d1a1a2c34486650f722204816812b09b219840ad919a80bb0afc24d86990d2e074c4ba897312f6339c02e42bf89361a5c0e986990a02180c4ae8d7d1332362c46e8721057e0392316cb9b17f62402301c1470d2e26cc0e945d189361a5c34c83c303a6285434b81d30a0241d42c3c83517d62e7c1b4449b805a1a2c34480b90182137c2e886a118ae36e424d84d90c062042268c0171a0d06fe346868b0f0607240df84cf09a201a406880c2890b3fbc143442b9d360f843eb42878cf63fdc14343a598e60bb40bc8a9a846f0a3c4a441758a721f2a085c5c7081e290201ac175093900ce06591fd021500be01785390066228a018c6f50e7642ac266402fa1aa00cc45187eb148a10ac44d88af006200bc01a889314d20e9444b40338856226c4578699006230bc4434031915e08dc45b8485114600cc01a888b0b0e22ac317862d114e2a9445b803300621fb44fe87791066192479f888e8c9310ac44d8649147a113c4fc84fb113d192614c842b11361a641a986950a9e192402d889e8c9300b4357813300fa13744388f968c5f02e44598539006600d42c587e513fa20cc4e286d50da6006c18b84fb113e00b477b862f114d161e11b88b7090a228c019816b0c4e2a8445989fd01be20cc4e2888e846f12144518033006a1bf438088b3115608dc77c452993b2087c8354485910e10ac44d85911b2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c23c433b92f63ec44b9422d8c42325c75c8c1d0cae08b419d4441807e26121bbc6c9183e118a191c5510a51053e14c82af055a3bf452486170cde053c0098137019500fe01f891685971b5c2bf8323080109e67418b1b0d72188c442919683cb0794741403f807e24b2080c041054501b622384a31d062254278403f80da258c020803f01c2111c53588ff0542400406c840b03de0fac89c84f0807f01040368963007e164c15188fe807f25c44c1804100da258c4a9842904f204044bf8539071e3b240e986fd130e177401f88d51302187c16586ad11fe0a8406c81ef02760ac415a900b01a60a64511906a859701b44b184a911fd09e6020806d12c6254c080897f14d226dc4b889830a7209e44c384f3130201c42e589ca84f304044bf89831d92074c29c80410bba36f45b489ca80db04044bf804111fe01b44a989b7070a09e44c1406d80da260c380859311fe04044bf89531b2a25c466089ec80db01b44c3810112fe1774582895280db23fc036895306ee1bf40e9810112fe1784214836d0082218429c90bd0c4e25c475e84a70bbe0b2c375845d184210cc5fb8a85070e30e21bbc8ff12a601b4080897f070a09e685e8970820324b408082f111fd040649685ed0202074c38086fd122e040e02085910882072c64382790086040c158900b056a290c32e857904a20ddc05286188203245c3068441125a04040218279839616440db4101925a072c306896312a6164408089870d9e17b44308d9512e20f443838cc1071e2c3c56e886d14fa3b9456c83211302176c13c460d80822394021837d1259040649680df020218344b88a9f10622e6c48b85910396294c4c0897100da32044a9460d85f2245a2f6c041185e245a13bccb904ed16de2588afe810f021c04184aa8b2b11644f8430b82ba0c2c157407b8d0a28dc51a807a8b1b1e1c3dd45838232046c0fbc205040607da26bc4f509ae33020f2cb1b03ca1ae22b6c415073910fe33886b8885b37540fd442585323a5c15742f189520bc21fcc79d037d0fb630f86270c22074a1f3c04109fe1bf405c82451dfe1b921f1c187030a07da1dec187030a10921dbc0d9087e2c021c1c0d308f90e062238da486bb019c392433580fa11e2178c0d90ca2306406942c185e20b22086c10d12ed09362148723167d091602084ab021e44ac66a41cf8d260c9a0e1c4f509f62db44c241ab81b2072c01341a387062294371842c80770dec01d416f8a9244042bd412581ae058208ac1850dbd038e29f862707f21b4c418882f17361fc42c183fd192d02762a5854d019500ee303857c804b112404181310076005c012809d05321f0c0bf904909b60bfc1ae8a490d2a0904409409d804a00ec00b81310892027435884df018235e457c83e7077a04541228fb90c1a1b3204ec0830262009449a809d02de24dc00e805d103a29340d181d2813b112419482c11f99009601d844900ee0f242a78d791f2e085c8a78251004901760a386b2807704c40928af909be412400e8aff01c6085c30b8249049a015c26e808500761c1402e86890b8206ac04e88a50b2906ae098812520922be457f8df700ba00ec0bd80830892030c23885ed076d0176098812515f2137c57f90491bee007401d870501c6085c30b824900ae05ec22484db02de0d4c34a80c30b6e033404e867703d100ee098812515f2137c824801d15fe37dc07182170c2e0bfc177817b089200ec0e9833506a6030c066890900ba1ada0d1cae1125504960718aff089205fc0be8bab024a35e2071caff0262021422480e302fe0bb41f681b1034600ec34a41a388922bfc04280e302fe04c417683ed03621a5400e85170d3905be0988085089206ac0e1816f15fe0e046fb82ed0d123e5c8248d7902fa04941e683ed07c6068c769412582620b9c6fb83c1092a0494034416f839e05bc4e8821b042e3e5a0e7c3790a96005c0d581c30262020c3e18299039e091482441cf813a073a122c017010611247cb82231af211f401283bd1f723c120d5c1310106112401d840503563e5c8248d7902fe091423e8381077a0f24034822302b600921c0c405067a0fb2122c44906f20cf480e41ab807604c422481ab06f22bfc19e90a51bed06ae224803b080a04c41c08df70d220a640e78591035615ec12882448703007401d8131010a11240bf833515f20e042c68c891ed6038c2a585972135070e098817f2092112434b868d026205fc824817b089215b4852837902de2bfc0e180c28d2f04c40bf8af92092112423a868d813a0e0604281cf0702152c071462b8c563a02345c08102661362330c14d1d2e085c0998a488b0308dc40444898bb617640df445f92f23ef427b801d13090a962248660817f061c0c280bf037d01ee90c848880831a5c0e9803b0082160403d8987054a10f4670407b8b021a5c0e98ae110622b6403d845f0d16393c493468b88be00ec496445f8e2612a4020803b0d1a1a2c374407b8d2e074c2c08ae1105e29b441887b300761a646608d651e761adc17782fb05fa01ec49689630ebe481203dc697007620bc53686b705de006c34c83d10f0e20c43d98cc10d1a12e425b811307aa0b9c1c5833902c601ec08f87550eae1d2413180c90046117a03dc03b0d320f444178581052603a403d87c08e271a5c2c0803b03a623fc21e831f15ba) (q (ReplayFast.packedGroup 6 0x2e7c3c6800b04de012442a895507223be42ee8f21005e209412c8468826f1c0402082310c1619f205bc22b0e0201043d6816d000208ac235801d007e077c6718137016e006a09bc147086e1bbc14789e5071e244205bc1df02da08ac3808003003a116c0208299082a303405b83a50dea2a6c0bc87c308b204fa05bc16d04561c0420a8003053211ac00e81df028e116c000803f086e010435886f11466102405b84590d2a06c409b84851c221b6c17582ef02ae1aea09bc06305fe1b6c10940b782da08ac380841500821bc4519840900060a640ef800108d6007405b8067026e03147f99241104219ea09bc45b0efe208c02e40b782da08ac380841500821bc4519840902fe000c14c81df028e0004235801d08b61ac41438e1103a2031405b877f0d2a208c2a986bb026e0bbc38141d183a2000c14c82b0816f007422d80c5016e1dfc09b8823166a1c0a0efc16d000208ac0018701003a116c0208ae50c761bd40bf867d03be172463685f7045e165465483a9084908be2a8854f019e109484941df95ca102420780410e0218ec37a846b0b862ecc11f828682db08ac2358701070a23ca001c16d03be000a0b6c003090208ac00e803f086e2134915892f032e24cc0d68f2502d9065e21b8ef91e1a17743a38823104a29b478e87db032e2e6c263825905260d9c1b780050c06140c11787a50936188427e83b510a5000e495822b003a00fc42689271c9e022400187ba88a323e478689008093116c358804904dd10fe5e18b9e82932e7c3e887cf0f662e6c3bf8a6d0e861acc28a823d158a052213ac6b304ea24ba1ffc549017a454c0764363886e208c40e88270f661e045f584610972342c05080c88457116c1b181d307fe20bc53686b309f610dc3c384b707aa1adc11e84b9028620d45f58831173608ac2aa843f00460d2402a878b06e62e7c6088b4b0a4510fe1ff88310f662c52115c45b06c608ac1ffc05b03a508ae115803f03a620bc536805d0b3e1adc359823d106a2fac3c3843709f612dc25c83d5028610fc6b283ff003510fe4aa8865173e1c421ffc6b108b6074c4178a6d09661adc17788310f662de442a8a150ade249c47c89510abe053a1fdcadf106220bc3d98a3900050d8e016803e829310dc5288a6d0f0e3b7c22e86b716460d8c0a4825d037e17443ce83fe83db0b0c7928927125207b483c892e87c723e447d89010e3e41e2195c155031d02ee4988ad5017509e61b787de843320bc3c388310f6611840a084b8807b00f410c802d007e09e44b686e70fd2269a10cc21912110c3e1fd840121dd0866490803d0202164c020821884f3242401e832b04f2269c4bd895d063e04048998adc84f3248413c855f121109e64ae899f04f200f44d3802d0e3a2a1213cc4a3007a0104383832b0d4d097e1e585c2845f1f943ff8aa7188e140c0d0c6031b2102be29c87c10e7e2a043a2825f0fca1ffc3fa8259068e1d6c623850304fe08b2019ca3d061e00ca01ec03d015e2dcc01ec03d121101b622384a3003a01042e490af00da1914323810f099a10fc7e68e83016235c467c835d13e2165c7b4406da15e172400e827900da111c251804107d60f84058847b0b7e27c42a7807c80db01b475a8622807b25744cf801d007e06844b684370bfa11444ae89910f2e1b9c01e41a1803a00fc280899900e214fc11781a112f6362c21e8bee845f14044ae85fd08a22664038899f003a00fc4398991215e195440087ff100e1f745cd87f117d6287c50d8a2f045e14ac27a84cd0a6209541f1452b9e0e3f32280c5010a5614be29781e70a9e1544066452f8a5e188c21f80f68a5f00740368e8300ce0f8419b85bf231e1914266810f01e62a4a295c2f1126d14064ae899f003a00fc605897a88a324842c884511b2a2422228c01d007e25ec21e81a112ba01048b58ad90fa2114461744f78b221932228c01d007e1c045bb899e8107020c19787c2846b152c228869b0b2d041e2a5834f0ae900062ef852f007e13dc297800119b216440838549017a379455f41078a5e041c660870112ee14042e686b3104a131c52f895081db152405e8576800314bc01f84f70a5e00fc27c84fd020e330438089770bba1554358833b104a131c31584690ec61d3c414872710462e6c3bb87dd0e8e14e402084f50bc2187c37d831700020bec11a865b0a560d0a000c1b90ac62ffc00080ec8bc3161476d8bfe8a5f2afc2ef81070d6200743838593005a0404224852f0036010427a86c500863e5c1be85e113e23b2c824915922f63f522f0c01d03a614040a392448a5f00740e9831f0082041c3588707005a17842808449004a345c4178ef720d2101455f82f10532165c07d854b0c9614ba2f0c02509ea3f4452b8067230e198455f4415808210522efc10d1229041e08380410d5114064ba810d8a0213dc0e9801d007d041e083810d03a6140466086b1005a0f0c0e98501157e0bc447e410d820e074c280810c820f007401f84f7020e04362c98914820f041c00d801d007e13dc27a810d12a210a412285790bba33642c889148af3373c004424580822d9a083c01d007e13dc02084f50dee1bcc197861f048a1904322810d12ea173408344158dee1bcc197864104890a9622484df23d204ac6fe885105490e667ab8399082a16fa1cbc397185914a61208b0088c7) (ReplayFast.packedGroup 6 0x22c42a886db00ca10440bb83a51482042c8268ae507b60632066c04103f20e6406683530aa2087c0eb818b0fae08e48558a4721621e6c05c864e831703340eb89dd0b920bbc0208353088e087c2a88017073207e418b84cb031642c4322810b15ca063605e84ee831700f4000840303a505c610f80570855033602080cd11620b74168854f01a60e640f380b90a660f6c826817103161afc812418ba3d2049447a417182e2062c254818c83cf010406688b105ba153c0fc8441007a079c2e385c50c3e0e942e4832f113a074a0f3c0cd01a60e640fc83bf069e08ec44c41d9865e0cb400640cd81a60e640fc804115fe0cf43b281e70b7a0bac16981d90f360cbc1e5840f15ca0332169c5330d860f7a0f3c04101a61d9419e8aff07320b4c19783db077a1c04066c1e7019a23d20f3c03d0a6e034c06181e7126603ec25487e106c210021dec2d3065e0ef402080d30eca0cf457f83990b460f7c1ff80c3076603ec2548eb50fc110063ed892e87ff010423886aa87bf0e3447a43db8dfa14ca169c3bd0082034c3b28aff209a07643688b0107b6043c0bd8e6d01a227248f482d30b850f6e135838b13ba170a0ecc39903f223d457f80d3019a0e34061835d02f60c540ec43bd8082034c3b28aff062e187c2dc83a505d60cbc64482ef03a602e4773803c8767034c1d680fb095228941c643ad89461e9a1ccc1f90882037c01e8041062e0e64347843301a6111c0eb82ef06021b1c30f83a5065e074c36a882f14da1e1c1d48e9b0756000425b43a9955e00f21ccc041053222c41a98597078e030c0bd8399074a0ea416982ae875329242e18f891d2d0e9607b8e2e873316f45248e9707c20f7c23e41f9808211241a98025003a0c5c82683391c5e07e457c84d907920e3401281e5095507e600e81d3008211241a981f9007a3e5c8c3866705de015c35b8cbf103a130c52686d70002128c6b88496862b057c18a407f899601fa1c6c0d309521b821c1c751037d0dce1f0889886df20c456c8e4111f90d8e4118ad91c9623f219ac97712e625843e28950860f153c2d9812705d5003e5428627001e254217fc3d123510bde1c8870c858b11dc0f0847c855720cc26383d6854b006c4a4429b83a62692143c3b1075a1342129c28504a50a061c683bd0a6909c623e84ad06f615cc87d426f848e2aaa11fc5f30a9217042df8f41203108e62a88efa846b192c2b590fe846347f453340c994a22a5c22e84670d0210ec064874b04c608e411e85608097012c1d9422f8a661afc5618217160108ae37a8a0b13cd06ce31d86ff0bea2d540d986f51f720c1c3448a0b195505e6620849502f20544009421b883e18a432a41179d2e0dec2bd81c505560e0a037c21d042e01bc08783bb022e124a017c3670ab200bc404421381a60cd20fec02504362bfc09982ed1c46087408741f98a66137c0fc8aff0ee907e626f82a50d82086a080c5930201078e64b8267076208b20efcbb316ad07467e5893483670cbc196810f0c8217d40e88a03081e06cc2e141d18bea1a242e081b385a61b220d7c69b035e303408784cd16a506c65bc895a832f37244b5416f8502245a0b6c6b30d6e3b8411e83db0e21027606a809d1441055e0a68862816f0eb425b409f830e2f1201cc37b06f2111c00e804103f2152434a8399007101fe10f8c410f361f5a030c9b10679012e2e887a08023012c2df801103f9017603890a300b9000e05b800306d10126145803f817a05b2001c049090202dc001822b003a00fc21b8061051601fc786809f10ca41f400d902f05ea0a3c411881d0f661d043bd84610a82150c164811d02320324304874a813f10a4024822b003a00fc00180610516027c14c8451094e10dc02087a30a6a060c0198d4b02760bbc341407f82ae2552030c0490456027c03084f5016e000c22d86b100fe1664247407f808202f42a4816d07fe065c51e8695148605bc5908c09094e1a94513807f19a905be6b8834d02dd065e2a48017038a0a6c8bb8da082db1524546821f1d66170413881e28293031476e409f8092000c04f89571e1a262c145891a813f08ac00e803f086e2c8c41187b3003e012424080031d82040c4aa828b1221007e011801f08c90186001822b0092120400e803f00c221140818901051623ca030c003013e0a6402484810456007401f814900c2055e42a810282931e8c5cf406192aa000c02484a7013e0a64115828b1efa08d4022806500c2032c0e282ad05de10fc488413f87563a6a081c539032d027e00d80b70456007401f8437013e2e7c296878d084e040c4118825103a1ecc3fa87810e86117425b84b91b020d2408e811b027e17740ab80710b3e0ed40a487a482af10dc40e87810972047425b88230f6611741a48d810e86055c01581bf0a7a1e7431f83b482af10dc40e8781096e208c3d9845d06921d0c17b81490f4a0ed40d98a1682931d341b1413f86920dcc38687890f161e742008055076a189410085e50a8d040e53a801a813f10dc3e887cf0f6629b43c3845d0d660b1481784b706c217241d5816e80931ac4115801d007e000c05b800100920da400d845b027e040c04f8914827f10dc22d86b1013e09ba024c0b706d2116c1158001003a00fc21b8049029210fa024c91108b602dc358800304560a64000801d007e10dc08187a306d2))) (q (ReplayFast.packedGroup 6 0xa6449540d18a66112c032c6c318862c02030c041019a003409c88b10532153c1a9803500c2056c0ae80d702aa0ba40fe86cd01f216ec032836106f2034401e80010c3e074c290818114ae1b4c1e182bf1429019602080cd001a04e4458803500c715b42db406180820334006813900c20d3c2dd86d908f9018602080cd001a04e44588299047601041a980cd001a04e42a785c5004a018c4588299006a187c44a847900c20d845808159007a000403280d103a614840c08a570da6161c50a40d1807a03442204065808222c414c803d0882153c01a800d0772021403280d18c7624cc07980d1104503ce78886b281a31f7413a882717d62e844b98b7712a9019602086ab0d5a198c8e64035801a0334020844706a6034401a8065024e04e2032c4470946225403280410a9e0de41a7834d03f6463c24e849707420a7407984170a4d00d60688041088e0d4c00680cd006a01a41d6810b024a04e657f8bb50ec90496020844706a6034401a8069075a003430f88b10a9e0dd41df82990b6e0e5c4f0918f1dda0e1c08780f3152613d44e381d30da620c45cd8aa7125d042e05988b10a9e0efc748403581a2010422383530946033410b803508ee2c6c0c581058d222bfc1a7914e806b010406684470946034401a8305042e019c0828df715fe274427841058082033422384a301a200d4182821700ce0d4c16c817709e100d610b82e505d21a4457f914f13a20d5401a40d18082111c251800d019a16b408285b11a92165c3b282e9002201a44e48c6d1a7e0344085847b1aee14bc2b3410b8946111c020834d092e13141ae40d18946111c0208477069a125c4e390ba8023018c36c8810801b033455a80d30216085c068869105322bfc00684a3002217240828069112a0de41a681fb01ae0e045808361007a1acc41186bd125d04161f78138802316fc4dc83bf112a01a2006c10b01a22bfc14c8691019a2ad410b80d3001a16fc4dc83bf00d208ec44a400d801a06341ce400d821608740c6800d0b6a172406882e305ae2bfc3488041019a2ad4012821701a63394258837500d2004401e8623024a11bc0ac8001020a03e435581810e021482082c04102020114082817d0df63cec0e9412582c206240924161808203e40b086ab08f21c040aa852103010586239800102c2060c6a986b28023034457f810b0b6a339410b84b106ea01a41b0821d031a00342e482e305ae0a643488041019a2ad401280d301721844299822f09ae074c290818f01f2010c0c0815508f21a9400889190bd61af4418418f8952112a0c6c18d0b92034457f810b042e033455a80d30082063c1a6841308fa1bec58081d3007a000479d418f821616d406882e305ae2bfc3488041019a2ad40128ce509620dd40c786b10c46079c38089e883cf074c22085c90a421064359841b104e2fac460418f807a02e430885212215063608585b501a20b8c16b82990082033455a80250882063405c8611045e180426b852103a6442c1c385eb10622b64630892a831b042c2da80d115fe0a643488041019a2ad401280d3031a221465286fb017a159a0c6c03d0b9211040c7818d1255063e02084b108e61aac380866b0a4210620c6c041070e104c37d81d31dc6318207dc47711320fbc1f085be81a301040668ab501a622c42ff8acd031a0b9c0f380fb042611dc75a879b0082033455a85ff03ce22c41c6810b01f607941cd80d308f246540688acd08ee3ad41f2818d0b7a009410e86110a42063c20c8181001903ee0668ab5008222c40f3838d031a0b9c08581a901a62b3410e804301f602e406f8e6b107207cc48640fb8082033455a88b1031a034c07d81f9018503ee251803d000201040668ab50216009422088b103ce0e3407380fb02fa1bec0e9836f15bd079e066818d05ce0bbc0208ab501a622c408580250882087410b815f160201a401e81e7001a093c06183ad01ce3cf426786fb03a60d8c35b425f887a37fc243424f821601040668ab5042e2c040c680d3116207e20f3c041019a2ad4085821716020634173815f00d2034c458808503ce07e61e3866c83cf034c1d980c2831b042c02080cd156a034c4588217024e02cc16d8069055e06341f5823b08f5063602080cd156a22c4059810b05b60abc1ef4025843a085c0128fd11f2e043c2078e230d160b8c4d5410b819a2ad4020810b02ee1a445c98afe82ef22c409982ec8217033455a8041021605dc0c5c8b101660bb20bbc1770216033455a80d30d220a6457f85c7069e11dc2548eed1aee12420bbc10b019a1b640c58177139213c20bbcab51586170474b8fb90d22153c059866c821705dc085818b87de0f842e1410b819a05dc36c810a82ef033455a80d3008211f438c85688217033455a80d3008201a408587651ef61ee444284f108f9042e0668069156a034c348854918d213c40c640cd8082033416f82e102ee22c408580d3026602cc0938acd074a06340c583db1392139c826825e83170334170810b01a6010416f88b1016617fc5668177074a06340938133031613c41dd8f890b8506362b4847c83170334170804105be22c408580d3026602cc0938177074a062c2ff8acd05aa07640c685c31f1201a412782b30acd062e63685c3031606361e58ac107c211f20c5d04d081e284a085c0cd05c201041a9844905be) (q (ReplayFast.packedGroup 6 0x2ec01e913700920a6c04280bb007a034402080e911ca19a2074c049053600742208085017600f401f800106d222a448840d1807e00340388ce312e6051c4c689cb12a902ee06f86fd0b3a24ba042c04905360214001803d01be24bc001803d01be1bf4229890c810b0214024829b12d200fc00e835e810b012414d804101721c0401e800312ca30bc4894049809200f406f800d01721b3c01f909a809301244188ad9010a02ec068800d028e010447a88e512190346024883115b2021405d800d028e0bc4066c04306fa23ca05dc003007e00b41e887692351021652c8049807e000456f403f810a003402481ad03a6477402480b9007a003401f8147035a074c18f8f74809303340068071010a02ec01e80c1088201240e9891d1236016c2e582aa809300fc04280bb007a012425180410b3209a2066c03f017600f406f892e8177003401f8085028e2f643ff8071028e0f5c48e4085807e01240708085001a00f403881470946111c05d8019057a249c14c81a681770124070803d007e00340a386b3104a131c01f804901c20214006803d00e2051c64f90be810b04d4024c049007e00b42208085016700344b4828900e2253c49482bd012f037c01e4085807e003405c81ad007a074c0a380968093000c01e80df007e012437e88d88093000c01e800d017201c406f81d3063e02ea01fc2f9009200fc4f1807f807a01960018912809301042538c870092018601a803c809301042538c870006244c01fc03f00822394178890c807f128c01f844706f211ec44a854b0082165c776403f888e01042028447007e4654251847b15fe010481e864c807f128c22380410bdd00ce2518447075a10b423d40138a5a10a447c400d80660bbc0328299001a004c01e8003007e01840d689690092259447087468067019414c800d002600f4001803f00c206b44b480410d6e2094263804912ca17743a381b511f60ab42538301129e2cfc30f89f7064623140194065801a004c01e800312510186009803d00060034494800d005a0f44009803d0002000c03082ef0d6e208c56c91a880c30034009803d000600b400088fb0082165414c8fd7055e0314065854f0b2e0d441ad80610efe208a030c03f002600f4006802d09d61acc2e4914f0b7e01a4322863b085e0fc201fc013007a000c0068859005a11042cf82c30082074c4d4809715be20c44178ad914da1e1c35b82ef05f60bf44948299007e0f442ca8961097212dc08983d511f60b9c1c581bf06721d443ce82af02c6032c08f834501d20ed41fe848c807f004c01e8003001a00b40e989a915be20bc53689290d6e0bbc030803f00ca157c47d4065801a00b40a7403f8532052c01f4061807a000c383838511f5004e00680610026074c05c87930069004e37e85a30026271c66a4061801a00b406f80b9088224a449589330112249a01ac0df121900961a483d307e9004e32281d880231a44183400d819a003430f80110866112422080d3188212540a8811300260f6c4e481d31b3e3a6c24183ab1afe20ba009c0cd0022034c2248025006a00f400080110892110406680d3092a310408982ef02f210cc006861f0082004c37b81d30da620bc5368787075204fc25f4013819a00440698c41006a00f400084490882125408982ef0866004c2e486b5103a1e0425c4013819a00440698035007a00042248441092a044c2198e9b075612fc3e38ad9002612a407f88fc8027033400880d3092a044c2248441086600d40008e9b075612fc3ad882718820544009808515821a3c0b88117001a010423f80d90d5a198c4828ef91201009624a8c4102a201fa008c035001a187c066804106a601840088aff0eca049c099812d0b7203dc172802505de074c660806509ce203401e40659f7213c2012c00d00820d4c0308011025a03dc52b833d071a009406f81e8804b01041a98011071a0184059876508c6010c01a800d025a03dc23e836103a6033457f85b905ca295c19e861f1f22159c29986a5090606dc41889331842245460289108023018406680411162153c17180110b8a0d3c01286d91ae90096030804111620b8c2a780110b8a0d3c1df83ab06a6009414c8113058a110401a800d0c3e13c41ed81d3198212ec74386d28023018402088b105c600d4006861f019a172400886d907de272401e800109e22f2412540118b9201044588011139231b403280d1053201840898035007a0004383801d08821acc40e8781066612e2068c0410d55019602088b1053208ea008c00d0b5e172403082e3006a187c0668dfd0022048c25480f714ae074c66086d31066131c47c8063967e0da2030c041001a033409c88b1053201842d882e904a2015c4ee806306ea0de430e865f1729018e23e847702b60782030c041019a003409c88b106a6018406880f308f611f403180650a6503ce1ba810500d1018e0208025006a22c4006846f09e20efc03140d788f211ec1ba84f081a301041a980cd001a04e4012844100c222c414c828d0a9e0d1401a861f1dda12a4068803d0002035c07982170b7601a41e783750b6e27841c3810b0c76006441f892e82170e1c30f81d3087a00f43698831105e2f244068ad90e821e1c11e892f091a12e429e82b901d2050c26840f38a9e0ba42e28a2d069e11da012c02513a1035e01a80411162) (ReplayFast.packedGroup 6 0x1400a803f007a0074220800111f224144548008806722a41b44015802a00140208027185e26dc0f4402994d2005600a87070052018401c4029800a23f4006801b007a00540e98001000a010c013837d005220d45f5882f0efa29b4418831d11f20a3c2118dc31ad221141238ad9071e18b424586370c7203ac24d4029801a323400d4027800a23ca00ac701002a00a425180268053003402086ad005216640e381bd01a600cc23d84791b720fac19b8db680670aa44074029803a00340528549038a15c488080d306e611da013c701000a01043528027014a15240e281cd0aea29fc07e4027807a0004006902f104e2fac0098368802b00f400e84410e020034002801509461a9400080ed205e208c4138ad917d6004c47e8b3912b10056380801d000a003402080270656036c01482ad00661a443498a4301f20054032888501f5019610880f68053036c00e800d0082411c153831311623a4c12187d700f9009e01382b1056a1a4c0324005801a0104002802905420a8c25480d905e2273c37e804503de04ec15a80d300cb411c1134029801a001400e859f005202e437e8019070a09dc1e8835f00ca043466c895110320db44018dd880cb167c00280290dfa0e1400e83d104ee02e400c800d0036110419a88a910aa255429c806517de0e4c1c89199051e1f9412f81291c8d019600286fd008202e41c28019001a187c1f682450dca021c1984029801a006c00e8441008200f40018859129e0bd453a8823104a207441387dd15b2131c3bd8beb1c9e25846ca84a700ca164c6438019059a259462a8a87174a377c2ee87db166e187c3148b3d06ca00a429884f509fa1bec24d86df062e1dac08c820b0d4100a60c38114800b003400d81d3000a0bc4016844109f6025c00681d3000a0bc42a480a50cba00b405c8019088213ec4748ecc800b003400d81d30b3e00a434f844109f62b7c418882f106620d456c8b9b0f0e131c5f580af0172006405880b30f96110c2228437119222f442c8627042a311c5588c1d0bf2001403584ba81672e7c29c89548163010406c89cf02760edc069840a810b11041e88084815f074c34f844109f6010401e87b70006129c25482fe812f359401e408583a613ec00680191d9a0cd44188ad92352147490b4029810a003400d81d3005200f40008d6480530034376808503a602e401480191f4a00b441a8cc1098102166ca80390b3101ee060849906b21102031c5a903ee169a030c04101c2037202ec539108e410201cc0b9007a000c48988f300522432004c009007e00240198915003a003402080390a9202f42c880ed0aea4404560840f06ad00e6004803312ee254442e800d003600742208041103225cc47e89cf0dfa00f419d85dd0fb620946ed805d06d6131c08d81190c521b7c59e4033803a00340208447094600fc01c80e100c207941ae84f700660cdc0ae847509e202c41f089f1078e153c7b4406181c20104472852e8013003400d801d08820a3c03d808500e20184488895710aa2564070803d0b9a0c6417a8009104a20743fa877b192e3ae42c182c880c32ee4042803d00e2003400d806100c600f4857828b1ea5018e006801b00122094263806280c3246c48e842900c102163808a6880f7254448a846b12ea003400d807112ee10a401a803d00c317342bc4035801a010401a405d857a00f201cc00d0082111c251805d0a9202f401c88cd112a11ec2bd81a50442144405a405d807e0104024c59914d500fe006804115ca1c0431d81371ce608fc37a84470946133413582650ad2358c44a8c6c806b13fc84983e6801b0034024855500ba000c01e80b901be07ac02e8003007a00d406f803f0092155483b405d806a26f401f803512c200344b38859005a11041e880490aaa00f40a3806100e225a404280af056e0172030c00d009200f401a896700c200b401f846b03a63f9c3b4825680c300d403d894f0006018203dc03500f600d40168441009215540068085017200f472781471dc5021601a802d088201242aa83690fce02ca03dc03f12c2000c04b892a806b00fc03d891500f600d408080ba80f700340248555006a02e401e81470a72021408080d1071e01ec0f881d280f700fc05c803d00020074220843d0d66207403d89e481a3021401a810111f102164888035017200f40068049010a007422080e90aaa051c5ec4085871e00340e9831f01ca246a01ac03f006a021406f892a810b00fc01a885d001a25d4024855501320da4042844100e2116c29c803d06762f644118825103a0af402e87db0ffe1f743fa82590f023bc476d81e2806b01242aa800d006a02641b48085088201c422d8539007e10f4068803d000203cc14c8225146a03fc2548105864e069a079c6b31046209440e87dd1736374c26387f504b21e04556884f1ada311c76d8503045a24c2068c0df009200341b4808500e214e44e58926810b01242aa800d010900d600680490aaa00d4042d0af01be07aa01ac00d00e2247422d800d009214e401f85df122a246c42489cb006a00f40b5816f087a3be45ec8853015e209440e87ff075e0ec43ed82910fea09643c08edb04590126024829b003a110401f800d010a02e401e80d112e6051c4aa8bd901d31eec72740d1810a0124515829a817700fc47e4085810a012414d803f001a)))) (q (q (ReplayFast.packedGroup 6 0x3242aa8172803700044d1896b00220a6c437859f0ca625e422f8435007a3594152801b08820e8c17d801d079e06fc43682cb106220bc2b787b314da05b43ef401d800221bc49a82fb21da0c5c36b86f9106220d43d98beb0fbe04bc296839f07ee09ba00dc0110536194c1fd4011803e00940088001131e25e422f8b02802f12dc25e81691e6d00460128011005a007c31d803f0002153c2df83c50756005c00e84411346263c4bc8027006214e421e87c70eb6006c4ea8741104e0a3442b403f80660074220802d004a000452189a312f2241c0008e1312b60bbc3948e4e807b0bf404f40398bce2f6442987cf02cd00960198001003a00b44d1801f131e18ec2208039129229d417a8823103a1ecc3bd895b16f225ac11b8319058e009448340398002256c000863b002208e451e801d005a268c00f898f10de00dc220803d05fa0bec01f896b086e2c142f38038807f000401689a3003a110400f8037131e18ec0088239147a1a6c01e82ef053222c41e382ae807b000414c86b710461ecc0148b7912d6001480340398a7241e45d182910e1d00de000891e806b0e0c08f40318002268c4a480270f0a29d2008c0110b9200b400f801d088200c400089a3131e25e411b8539087a3c72018c00100221724016801f0c76007422080291346263c4a486b305ea14e440e877b046e160418c843700660b1c4b58025a00207fc2b44011800231b42fb801f131e004429c8024802300742208433087a2df40188033053227c400886948067000449a403180020c42012c001005a268c00e8441003e1724359881d0f02208c3d9898f0bee31b431d8f1d051a009434d89351d2e00c410f85b301fa06c44b5403185d6044c25e83ab143a00442e34025800200b44d1801f0b92007478e84410d6620743c0845f097202ac013882717d6208c3ee898f058631b409e859f000225e422f80250ab500b62fa8b550dfe016401685f5036618ec00e815f061a092412181df1ef6153c5778f98805b17d437f81b30c7639743648e791bde08ac1f08f6080530004483401f8002241c2a4863b0be616fc00f800112b60eac00e844112f2117c21e8b0f0b1a009e000801d088225e421e845f096d007e00085490c7617cc2df8f410d3600c400f84cd04c2467433c401f8d36152431d85f30b7e1bec00f900f054a0cbc11c810f147a0f1420691fd0941007e000869b0c761bec50089a305ea0a3c18b801d0882256c35b8823103a1ecc3bd82c703fe007c4c7856916f225ac8008934803f17cc40a401b8b8201bc2df40198a9e461c7aa400f810205fc0bd84db1e8a030a006c081065229cc3ca854f02650026000886f1292265c08e8119050d001680083eb1c2601e47158e971f05000e18185d28003003c00480050002003400d804112662afc47a8019125e249c61788e5085224a4001803d0dfa33440e940198002002400f829b0032249a00fc001001224ac00289331d92249a004c001121a0be4000800d0036002401681ec801312040028009001e03848d24019800200144958abf003a00cc22040138cea12ea002c001000a003c08088f4801f00044864005817200f400189290003003400d8001000a02e401e8013000600b44a78a750882208c56c8e4f12c2157c01c4005802600b4220800500e2000400c800d0036010400f8d950d520d7c1e88003007a1bf40e9808519821b4c18e8cd1001e15545428831105e33fc21382b912a21ecc40586f90fbe0a5414b82f6803f004c00f807f003e2444009802d0882000400c8027070a1bf455c81d2804f004c016800100320d7c00f84410112245200fc591000200640138429000a004c0168441003e01c4006801b0052074c27d8afb106a2a445f5807a8053004c01684410002006400286fd070a0d7c044897508ae25ca013c00500020064009802d0882007c6718071001a006c4a7885512ae232424c80270dfa0e141f3895107e6043431f87cd0ffa1ebc5258d0b0451009e009802d119200146718441001a006c0e9881b0f95007e038803d215e000c15e894e8027000402082a1054612a406c89ad008a07bc09d80b1020a0ad40698a431446035a000c005001a006c4798001004e0334009801f01c200f40368612803f23ec4798005004e033404c8441003e13d40008013000600f437e881f1f160ddc80982731625007e002802700e2033447980410002004c04c80290dfa1aa401a86ab13b602b403483cf0882003400d8037007e0da421b8429173e1f443e787d30f661e1c263801f16f2378c25b8d810cb2262c08d83af0dbd00fe24c8958806f10dc47c87b1049a263201ac94f12ce25944b485cb049900a601e90af00062f643e78e26802701840094027800223cc006801b017211ac09a803d03a600b400189a91ac900064798005000200f405c803500510006479804306fa0014006801b000600040a3802712c2002466181d2804f003400d800511e6010c1be814711f20004671838f0d620a3c18c82f513ca20ac21e8015803a1102002c00d00360a3c00a802d000a0f8c00280cc802700b422081d309f6003400d80271d9a20c441a87b317d6004c507402792d22cb46684015800a010400a80b9004e038401b8048804f00540138005017213cc37e8029801a074c021837d0dda23e47d28831120a189c38a40158052) (q (ReplayFast.packedGroup 6 0x97456c83890ba1009e00e802500860054046801b00da00f412e82870ba201ac013408d81b2233411a8d5c802f02340128017053600fc024809b006646141818060811b005c004829b051a003c019800100923b9c01b82ef0295005e0308009013e00cc00a8043007e0a3400782c305220a4c00b8e37018a023401b40178bb61ebc3d9878110463b8424482870ea2005a04fc009001e0094019828d00c20c0c0a5803680e3293428782ca80ab01543fc85f080d716341c440578d0a13ec55e86d2801300240194035814a01a2004c035054a155402b803f00e20024035804905360c0c8c2809ba1321eba035c0710092002403580710536000401a803f0bae026c28286dd106220bc5cd87f11eda0a6c21c843b000200fc02181db0ba21db46fa8a1107fa2d2a04dc439087614ec72c85d70086027c28386dd105e1fc405081db0ba2026a050c5071ed9027e021864922462cea035c071053600d4004803f0bae14ec3a088311a2e0a6c01f8001147e1414283853b0f821f943a087f31cb20c8424d876b00d608240cc8b3a80d7126c3cf853b14222c7c1a58b4a806b002401f80710bae1754035829b0a0a141c27d8035007e14ec021831d0002345c418882f0e8215143be87f10876027c1028207008d027e1638b1f05e60fe2039c0a1013e043a035c03f0b9617542eb8071001200d414d853b0086000407a8325106220bc41b8bc717361df4393807300d618f43178773037e0bcc0c380a3058d01ae103806a80e7311c010406b83b61cda01ac2c300c100262aa8057003201c414d85c90012014c05686cd05de01cc152831d006a11f46dc806a806b014c06780cd08ee00d42528028806b00d414d40cf80f6410c06040cd9a3e2c5c8e080bc80d702b402980c100d6044c7d386d680e702b43958032806b006c00e8013807e00040dd8b648013155402b80710b920024009803504aa043c00c82a5005200cc39583030532317458082410c2d00d6152802900324134019872b06060a6462e8529187d004e009800900e20a6c01f85d70baa033401f84fb0da620bc3c383af00e6010c25b84bb019e11140c38034819f13ec54e841d00390336038829b09f600fc2eb804316b220d45f583e88107061c0c281d4802701c4000829a801301c414d808300e20a6c18e82c309f600fc2eb85d50a76010c3be8787019a004c2d280cf0011004e038829b09f6010c01f85d50bae03343f887870a76004a066c78709f60332004c4b900122f1a067c685096a0b3a009c5ab096e081c2218012819b18cc31a85a10976046c08c81d481470d0c102827c810720bc53140718aaa033402b86ff010601c400c4083802a155421b803f00ae033437f85d70baa14ec02180a30c3e190c3208083021e006c5be851f035e390c1528061062e1f046ec86870e8241e43f283670eba1f1c5538c4706fe19d4160878e81471bfc05184f50e7601b2051c015086e1bfc2eb85d50a76010c2e480a300362df42d186f50dca0a9419880cf1fee1f3c68640a393da0072041c555007e03342eb85d50a76120403686430c82043c0688015087a00fc0218a510f0e1f040678b6108ba378c14682a501461464089819101050346068803e80130a9414a800881a30054240806d0f76317c1c8843d090e28ec3f2861f0a76010c0948584819f1e1c3fd87870f82378c14a8674819b00fc01885cb001d013e01f85cd00610136027804c802f1a1400b408788da021a064c4b309d9030626c8440817b135422040bb8266110205cc4dd088102de2708440816b139422040b3898a1102058c12b088102be0988440815b137c22040a589c61102050c5170881027e289844081330f24220409787821102040c0810881024e227844080a71124220404d809a014a045c437043102262c784ae810f13a4138402b886e02da011c0230055019e0338870810b008c386407f8a92051203dc4d3088101e626d844080ef455c018803f001e2d648448a1a800300046a8407180020742037c001032d01b6000845e80d700040e1406580021602030c001046d011e000804680bf000442540598002132202bc00114090126000904a808b00044464043800221ba020c0010e1100fe0008996806300044ce402d80021c12012c0011345007e000870a803b00044ad401b800225e200cc00112d5003e000898e801b000400d89a300220a6c00e84f509f61104227800d0c3e295c425813109b613541e085bb0aca3d4449a400d800200444d1896b0036007414d84fb0882113c283850509ea21bc0068823103a1ecc3bd800f1292212c18e82f50066007c08984db09aa00641e08565032201a409e80250c72126a012c7530c7a04840508460803f00044a482370591006622784db08aa13541e08a430aca01a4067809323fa00a2007c44f003e00944318019001e159418a845515fe0b9a012c551047232b410f829f0f7204ac17580571f9d003e43180190aca0c5422a8aff001d007e227829902ae05342b2801909b60f048768e97001d006609580190265003e539838b08aa003c087400d8002004414d84fb088213d400d89a310de29d435b8935054a0bec14c8157029a017c2b2898f10ce1a8c12a800d021e022c0988077001d0076008829b15be00044b5803d10de167c329882f106a29b45f586b30d6e14b417d83d90e22) (ReplayFast.packedGroup 6 0x20401680411516087404390aa80833ee41748217006a1b32016c5f5011a3ee40208079042e026440240098092003c14d8023004217d401682a50a7200dc014804d014a025c36682ef00121b5c3e5882f086601f2004c4f500da024c004404d80ee17d46f790fb016a01a414280c3038e4314156825301961a440d48099116a07d2023c0a5012e02bc74d80808083002405e8035816a01a2016c5f5011a0c0c3958a49016a029486b402180660084011802d0c0a00dc0e58ad30d2200a404e82b0804302ec00c80210536003c01180550ca610dc27d803f008600046228a3f0f62015c418882f106a022c05587b30fe22fac664845d04ce3ae4005852d06ce09bc0ce8201008d008614d8001001e00fc01180bb00aa00d405d80190536008c06b8037106220bc3ee87f11d7200a40198041054a080c1038021145d00d601980bb0536008c02a803f19c6000414d80230176035c418882f006e1d043f8828d00c23ae4181804103fe0bac058866f017e033c01a404b8086006c03680a101de2d9443680a9106220bc3d98ad90fe233246c98eb90b4e0e440ce804a80830a6418182af093e0ab406a80a523bd008e0208023009a001c019404d812202ec00c80310086008c2cf829b001e02b405184370da63054418882f1066015c05587dd0f662e6c3398787098e2a845548465096e3074026819b01be05041a5887a8147008c02080a2815b008c020829b09f6028a004c0a50011028e03b8032812300c4313829a80ef39e405a80a51bde31aa011c00300620a6c8ab8041007e008c0518833098e20bc4188b9b0176006403b84810a7e010c0248a5d0a7e2cfc0718bbb0122311c0d040a3815a271405182a480ef00fc05080e100c1008e01f853f0536455c00180bb003200c400788b901c6008c2408077106220bc41987dd17361fc42638c8f0aba2eec75c827f032a146c3c78761037101de06e829a8047003c01f853f000600c400d806d16ca1c8403b8a79164e20bc41a819904f62fac01140e18f7a00ca011c019003601b421a81931a161f04054802281473ed405180b514dd02fe18180be81bf14341fe84b681bb455c06bc0490da9034e094858880c7010c001803f0c42018a05dc0bb006503062a783bf0b7d02be04b80c1011b02340578a5681a311f46dc80c0817f02fc39540cf8566070415981c710e903362239006817f1b2c54a8040817700a430780d9006e38ac0e780bb01862c0423e8db900360a940668319019e0a6c05f87c9204e0302067c0cd005200dc715801d0036073c06c80c3160211f41b0806d002a3ffc662803123061efa066c0e70c1e00a401b8e2b00da02fc14d800f0036007400a82bb087a03c2061c309200502fe3678029017600dc0e78e2b01b2183c007806d0036007456f882f0efa0a9405f900316021b2c36680410bea004a05fc2ef1bde309c273811308fa0dd452182b1037a030a05dc3031cfd02ce27e849a815b311414d409f8b1e186a046c0b1011a32b405d408d8132153c2df408990ce26ec59b40878d22153c05d82ea80fb3b1c0604073804a0074018806d1b79009e08486d48013025c03d400380e61724004800f0006009c14d804f004a027c01f853f002a00dc044807d0052129404683411d862c0203ec69b088e0de401980870a4a01f204fc03f00e600c4013829b002a000c00e809b803210a421b8621008601bc54087cf0ffe0a02039c03f0a7e009c14d8015000601cc044c01b087a1d143ac80839c9e0072039c0270536002402a85c9088e1a6c0078029094a00dc2c7809b013e47f48d7823080ab0024007802d006600fc013829b002a000c004800f003210dc29f85c9006e072c2be83611bb100b62c78036804f009c00c86cf00060024007803f008617240008037015a01540508073004a00b402785db0bb2163c0598255050619fc044841b05de203435b8505104e020c5f640b380321b3c000803f0142003c0568073004a03342c7802d02ca0a1411180b305de02fa066c00f0b1e027a059c6cf016502fe0248ee6816700cc14c89b48113163c33f81650cee09cc13682e905ca02c43488af1011101ce049853f0d9e028c020858f013e02fc27a807316b20a0c41787f10166033405a80a50d8601a40e4820f04a5033636680c11f720eac08383dd0b562bfc33c81ff04e60bb2059c0b301761b342a5820d1f7102fe2c7809f017e02c405d854b020e15d404483eb00f502fe2c780bd00f202d40528107079a29ec0348407050a155a02ac0090006009c01b80ad0002006401f82a50a7e1b3c00780430b92017c4e286b1106220bc41b85450e821df43f88a5d0e4e02fc177823d05e61b343648033016a029402081cb00d2194c129805503fe348a05fc325184e0b1c06682050466081c2e785d1017e199428284211539033621d82c70592081411982070c5e17443b887f70eaa09f42f8834300a21cd2056c03f1cb20062051cfb50d9202947dc40a1803601b467b409f8a9a299204dc54b06f215d2046c4471a1101ae0d58032804f00240078029006606ac01b40178b1e005a001c0030051005e0e58ad3046a15f2001c01700320a34004800f007e17240308291052600cc0d580d90006009402785db0bb20074013829b005a0234800806a811b0dec7f98571039a068a035c043003601b4570803d1062))) (q (ReplayFast.packedGroup 5 0x1e043bd853f054a018403282f50632376c16381190406081c102800a8003008c020800d0002005c01b400d854a00bc000806f006d000601d8001001e0a6c32980230086006c285843d007221b401e800d064218e42bf8ee715ba20d417d826f1fa50036011843d10da142c01c800d17b21eec3e7882f1c9e292c1878e54801b008c02185e907d206fc03887cc80030a6c007803b0026003401f80030002006c00c84350a72012a009c29b005a00ec00d8029001e0154019801d0042004a01dc029006e008c016805105360124002800d000600047ba4005800a01ca016c2a5005e00340168036805f008c14d8003000232da016c0290046010c152829b1ace0c7417a800f0a720074044802f003601b454f838f15ba330c01e882f012a1a142f4802d1aa900be0118053054a0a6c0398059000a36e40178d650d22187c27a8046806b1a6c51e8068802f01342c780170076185402b805a803f004400f403380ce00d402980d0802f005c0194077813e00ca039c0cd00650016002803280df2b2401940698b2e00ca033c0670065018e12d803280bf0ac4019405b9fe600ca02cd0010065015e06d803280ab03640194051853200ca026c1cb0065011e03c807b02a632aa016c263014d007e00f802c808b0474088404185360034001800100923dd201ac0b7017201a2016c69b1ce6168c4ea89c70059001e0038072801b001c006402f800e017a016c00700b1009600380448047001c012401f800e007a010c0b118da0232005c443088a180c2fc8287004612ea003c033006e001c00580110062008401685490bf60a9418c801500c202ec00c8437039635bc00e910906c210a42e285bf08ba07fc30f87af0f6a29443bd84c70f9e0b1c19f8d8e8017001c00a802d054a018405d80190042155421b8003007e14fc03788091bb21cfc01b87cf0f5e0d843fa800b08c200bc018862100c6026c64b85a900a2031c1d88207010900be302809e805b00dc14c83030296008600380150176006400784370042018483c801c804300dc0168021005100b60078007002a02ec00c843700061ec400e402389f202ca010c007002a02ec18182990042023c8f082af055a172407b830b019206f406080ca8043003c00380150176006421b830305320abc15680c5036a118452a8a2e801300bc2344007806600840038023159200da003c007017600cc004829b0032003c27d843702e9002600380bb05360064152843700b60c0c14c88310f664592003c0210012008c05d802d006615242fa800700fe22d404b910921f610c401a4009801200ca016c023004217d40238021004617d40468fb903ae) (q (ReplayFast.packedGroup 4 0x3b840df862f0f66001c2e4804f0a9201345fe857a801b00fc760801c8017001414d80490c4e009a004c037000e01ac0144007800e002c01f84810002008c0028621004a005400785390bba3b04004400b8016001e00280010046003c2ee800680170004012801f0002008c0028043004a005400785dd054a018482082f50632376c02e8823104a20745d287dd1736131c3bd8a2f0a060b1c0ca85f88013010c0118005020648ec41f87db0842109c28d834706e1001600080308007008c17a831b02360b22000c023000200440018015000a006c5ec87bb0105001601b802300020054008803f0006001400586b310461ecc00c8009009a2c5471b8361018a01dc303805a8013008c0218001002a004401f853f0006194c00786b31046209441387b30fea2fac133800d003210dc5828009003609e45ba80750f550026011804300020044001800f001a00645828015086e00fc35988250fea099c4118b9b0fba20743298481002613f45c083a700123242009c023008614fc3f78293052210dc35988250fea099c4138beb103a1e044118b9b10a600ac1d886030f1e1abc1ca863103ba162a006c0230002004400180150d66208c56c80050106006a002c03700020054008803f0006002c02880050051002e01180430d6620943fa8267103a) (ReplayFast.packedGroup 3 0x18001006d000e011800d000900060118007009a000400480190016005421b86b310461ecc001805100be05240314003800a008c021801d0002002400c86b3104a131c315821b103a1dec21b82a500c200440328ddb0006067c2a0804480170004005801c800300dc00080230086001c02785490b9200740048019009a15ec1b09109001e00542e285bf03fe187c0088e9b006a006c1c78b15089a1ebc2848a37146a30a46b680d28023008c152806105ea0c642cd400f8002001402180230012006414d862700921b544188b9b188e17942f1882f14da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  intro h27 h28 h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1008,(R u7 Z1976 7),Z2787⟩,⟨⟨(R u71 Z310 71),Z3942,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1193,Z2170,(R u57 Z2926 57)⟩,⟨⟨Z566,(R Z4025 u12 12),Z566,Z566⟩,Z1513,(R u48 Z2388 48),Z3295⟩,⟨⟨Z735,Z4135,Z735,Z735⟩,(R Z1743 u100 100),(R u51 Z2610 51),Z3596⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3875,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1051 u69 69),(R u48 Z2019 48),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1261 121),Z2222,Z3084⟩,⟨⟨(R Z602 u5 5),(R Z4046 u20 20),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1543 32),(R Z2429 u112 112),Z3333⟩,⟨⟨Z814,Z4164,Z814,Z814⟩,(R (R Z1820 u44 44) u52 52),Z2703,Z3665⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3901,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u70 Z1089 70),(R u57 Z2080 57),Z2840⟩,⟨⟨(R u65 Z412 65),(R Z3982 u20 20),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R u27 Z1348 27) u59 59),Z2303,Z3199⟩,⟨⟨(R u6 Z638 6),Z4081,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 (R u28 Z1604 28) 32),(R u57 (R u51 Z2502 51) 57),Z3388⟩,⟨Z876,Z1886,(R Z2748 u125 125),Z3722⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3921,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1139 71),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2889⟩,⟨⟨Z471,Z4006,Z471,Z471⟩,Z1468,Z2362,Z3243⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,Z1693,(R Z2566 u58 58),Z3489⟩,⟨(R (R Z948 u91 91) u115 115),(R u70 Z1940 70),Z2766,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1025 u5 5),(R u71 Z1993 71),Z2792⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3946 u20 20),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1213 u96 96),(R (R Z2194 u44 44) u59 59),(R u121 Z2936 121)⟩,⟨⟨Z575,(R Z4030 u12 12),Z575,Z575⟩,Z1525,Z2393,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z766,Z4139,Z766,Z766⟩,Z1748,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3879,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1056 u69 69),(R u48 Z2028 48),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z382 1),Z3970,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1303,Z2265,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z613,(R Z4052 u26 26),Z613,Z613⟩,Z1550,(R Z2433 u112 112),Z3341⟩,⟨(R u65 Z830 65),(R (R Z1825 u44 44) u52 52),(R Z2722 u61 61),Z3690⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3905 u20 20),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1097 70),(R u121 Z2096 121),(R Z2853 u115 115)⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3988,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,(R Z1451 u61 61),Z2309,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),(R Z4087 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u1 Z1647 1),(R u121 Z2519 121),Z3415⟩,⟨Z884,Z1895,Z2753,Z3739⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3930,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),Z2145,Z2897⟩,⟨⟨(R u27 Z490 27),(R Z4010 u60 60),(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1478 u125 125),Z2374,Z3247⟩,⟨⟨(R u7 Z701 7),Z4119,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1704,Z2573,Z3517⟩,⟨Z984,(R u70 Z1947 70),Z2771,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u71 Z2000 71),Z2797⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3952,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u27 Z1231 27) 57),Z2202,(R u121 Z2943 121)⟩,⟨⟨(R Z579 u92 92),(R (R Z4036 u20 20) u100 100),(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1530 u96 96),Z2401,Z3319⟩,⟨⟨Z792,Z4151,Z792,Z792⟩,(R u51 Z1760 51),Z2688,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1065 6),(R (R Z2063 u100 100) u112 112),(R u51 Z2819 51)⟩,⟨⟨(R u65 Z396 65),(R Z3974 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1319 u92 92) u122 122),(R (R Z2275 u100 100) u112 112),Z3158⟩,⟨⟨Z622,(R Z4058 u26 26),Z622,Z622⟩,(R (R Z1581 u91 91) u96 96),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3373⟩,⟨(R u65 Z837 65),Z1869,Z2730,Z3708⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3911,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u121 Z2104 121),(R Z2858 u115 115)⟩,⟨⟨Z454,Z3994,Z454,Z454⟩,Z1455,Z2317,Z3231⟩,⟨⟨(R u70 Z667 70),(R Z4103 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1675 65),(R u121 Z2532 121),Z3441⟩,⟨Z894,(R u6 Z1909 6),Z2757,Z3760⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3934 u60 60),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),Z2156,Z2903⟩,⟨⟨Z504,Z4014,Z504,Z504⟩,(R u32 Z1483 32),(R Z2379 u112 112),Z3257⟩,⟨⟨(R u71 Z720 71),Z4123,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1715,Z2583,Z3545⟩,⟨Z996,Z1952,Z2779,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,Z2005,Z2803⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3958,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1249 121),Z2218,(R u121 Z3028 121)⟩,⟨⟨Z590,(R Z4041 u20 20),Z590,Z590⟩,(R u32 (R u27 Z1535 27) 32),Z2422,Z3325⟩,⟨⟨(R u1 Z804 1),Z4160,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1795 u100 100) u115 115),(R (R Z2696 u100 100) u115 115),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),(R u57 Z2072 57),(R u51 Z2824 51)⟩,⟨⟨(R u65 Z405 65),Z3978,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 (R u27 Z1325 27) 28),(R (R Z2299 u46 46) u61 61),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R Z630 u69 69),(R Z4062 u26 26),(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1585 u91 91) u96 96),(R u57 (R u51 Z2490 51) 57),Z3382⟩,⟨(R (R Z866 u20 20) u26 26),Z1880,Z2739,Z3716⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3917,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),Z2112,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z463,Z3998,Z463,Z463⟩,Z1460,(R Z2327 u125 125),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),(R Z4109 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1682 65),Z2551,Z3456⟩,⟨(R u51 Z911 51),(R u6 Z1921 6),Z2761,Z3775⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1172 32),(R Z2166 u122 122),Z2908⟩,⟨⟨(R Z524 u91 91),(R (R Z4020 u12 12) u100 100),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1491,(R u48 Z2384 48),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z4129 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1727,(R Z2591 u122 122),Z3579⟩,⟨(R Z1001 u92 92),(R u7 Z1967 7),Z2783,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1013,(R u7 Z1977 7),Z2788⟩,⟨⟨(R u71 Z311 71),(R Z3943 u12 12),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,Z2188,(R u57 Z2927 57)⟩,⟨⟨Z568,(R Z4027 u12 12),Z568,Z568⟩,Z1514,(R u48 Z2389 48),Z3301⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,Z1744,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3876,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1053 u69 69),(R u48 Z2022 48),Z2808⟩,⟨⟨(R u1 Z376 1),Z3965,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1263 u91 91),Z2252,Z3086⟩,⟨⟨Z609,(R Z4047 u20 20),Z609,Z609⟩,(R u32 Z1544 32),(R Z2430 u112 112),Z3335⟩,⟨⟨(R u65 Z824 65),(R Z4165 u60 60),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1821 u44 44),Z2706,Z3666⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3902,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1091 70),(R u57 Z2081 57),Z2841⟩,⟨⟨Z417,(R Z3983 u26 26),Z417,Z417⟩,Z1428,Z2304,Z3200⟩,⟨⟨(R u6 Z641 6),Z4083,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u32 Z1611 32) u64 64),(R u57 (R u51 Z2503 51) 57),Z3390⟩,⟨Z878,Z1889,(R Z2750 u125 125),Z3733⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3922,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R (R Z2141 u44 44) u58 58),Z2890⟩,⟨⟨Z472,Z4007,Z472,Z472⟩,Z1471,Z2363,Z3244⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1695,(R (R Z2567 u52 52) u58 58),Z3491⟩,⟨(R (R Z949 u91 91) u115 115),(R u70 Z1941 70),Z2767,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1027 u5 5),(R u71 Z1994 71),Z2793⟩,⟨⟨Z315,(R Z3947 u26 26),Z315,Z315⟩,(R Z1214 u96 96),(R (R Z2195 u44 44) u59 59),(R u121 Z2937 121)⟩,⟨⟨(R Z576 u92 92),(R Z4031 u12 12),(R Z576 u92 92),(R Z576 u92 92)⟩,Z1526,Z2394,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4148,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u51 Z1749 51),(R (R u51 Z2620 51) u59 59),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3880,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,Z2034,(R u51 Z2813 51)⟩,⟨⟨(R u1 Z385 1),Z3971,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1312,(R (R Z2270 u100 100) u112 112),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z616,(R Z4053 u26 26),Z616,Z616⟩,(R u27 Z1553 27),(R u48 Z2444 48),Z3351⟩,⟨(R u65 Z832 65),Z1852,(R Z2726 u61 61),Z3691⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3906 u20 20),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),(R u121 Z2098 121),(R Z2854 u115 115)⟩,⟨⟨Z450,(R Z3991 u100 100),Z450,Z450⟩,(R Z1452 u61 61),Z2311,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4088,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u1 Z1653 1),(R u121 Z2522 121),Z3417⟩,⟨Z886,(R Z1900 u69 69),Z2754,Z3756⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3931,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),Z2148,Z2899⟩,⟨⟨(R u27 Z493 27),Z4011,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1479 u125 125),(R Z2376 u112 112),Z3254⟩,⟨⟨(R u7 Z706 7),(R Z4120 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1705,Z2577,Z3519⟩,⟨Z987,(R u70 Z1949 70),Z2776,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R u71 Z2002 71),Z2800⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3955 u100 100),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 (R u27 Z1232 27) 57),Z2203,(R u121 Z2944 121)⟩,⟨⟨Z580,(R Z4037 u20 20),Z580,Z580⟩,(R Z1531 u96 96),Z2419,Z3320⟩,⟨⟨(R u1 Z795 1),Z4152,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u51 Z1763 51),Z2691,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1067 6),Z2064,Z2820⟩,⟨⟨(R u65 Z399 65),Z3975,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1320 u122 122),Z2276,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z625,(R Z4059 u26 26),Z625,Z625⟩,(R (R Z1582 u91 91) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3375⟩,⟨Z840,(R Z1874 u5 5),Z2733,Z3710⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3912,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u121 Z2106 121),Z2859⟩,⟨⟨Z457,Z3995,Z457,Z457⟩,Z1456,(R Z2323 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z668 70),(R Z4104 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1676 65),(R Z2537 u115 115),Z3443⟩,⟨Z895,(R u6 Z1912 6),Z2758,Z3761⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3935,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),Z2158,Z2904⟩,⟨⟨Z507,(R (R Z4015 u12 12) u20 20),Z507,Z507⟩,(R u32 Z1484 32),(R Z2381 u112 112),(R Z3258 u125 125)⟩,⟨⟨(R u71 Z721 71),Z4125,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1716,Z2586,Z3546⟩,⟨(R Z998 u92 92),Z1958,Z2780,Z3805⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z1043,Z2011,Z2804⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3959,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1251 121),Z2219,(R u121 Z3037 121)⟩,⟨⟨Z596,(R Z4043 u20 20),Z596,Z596⟩,(R u32 Z1537 32),Z2424,Z3327⟩,⟨⟨(R u1 Z806 1),Z4161,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1796 u100 100) u115 115),(R (R Z2697 u100 100) u115 115),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),(R u57 Z2074 57),Z2834⟩,⟨⟨(R u65 Z408 65),(R Z3979 u12 12),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u28 (R u27 Z1330 27) 28),(R (R Z2300 u46 46) u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z631 u69 69),(R Z4078 u100 100),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1589 32),(R u57 Z2493 57),Z3384⟩,⟨Z872,Z1881,Z2742,Z3718⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3918,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z466,Z4001,Z466,Z466⟩,Z1462,(R Z2328 u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),(R (R Z4110 u60 60) u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1684 65),(R (R Z2562 u52 52) u58 58),Z3481⟩,⟨(R u51 (R u27 Z913 27) 51),(R u6 Z1924 6),Z2762,Z3776⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3939,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1178 32),(R Z2167 u122 122),Z2909⟩,⟨⟨(R Z525 u91 91),(R Z4021 u12 12),(R Z525 u91 91),(R Z525 u91 91)⟩,(R u32 Z1496 32),(R u48 Z2385 48),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z729 71),Z4130,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1736,(R Z2592 u122 122),Z3589⟩,⟨(R Z1002 u92 92),(R u7 Z1968 7),Z2784,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u7 Z1978 7),Z2790⟩,⟨⟨(R u71 Z312 71),(R Z3944 u12 12),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z571,(R Z4028 u12 12),Z571,Z571⟩,Z1516,(R u48 Z2390 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4137 u60 60),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1745 u100 100),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3877,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1054 u69 69),Z2023,Z2810⟩,⟨⟨(R u1 Z377 1),Z3966,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1300,Z2253,Z3095⟩,⟨⟨Z610,(R Z4049 u26 26),Z610,Z610⟩,(R u27 Z1547 27),(R Z2431 u112 112),Z3337⟩,⟨⟨(R u65 Z826 65),(R Z4166 u60 60),(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1823 u44 44) u52 52),Z2710,Z3670⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3903 u12 12),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1093 70),(R u57 Z2083 57),Z2846⟩,⟨⟨Z421,(R Z3984 u26 26),Z421,Z421⟩,Z1449,Z2306,Z3204⟩,⟨⟨(R u6 Z644 6),Z4085,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1640,(R u57 Z2505 57),Z3410⟩,⟨Z880,Z1890,(R Z2751 u125 125),Z3735⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3925,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R (R Z2142 u46 46) u58 58),Z2892⟩,⟨⟨Z473,Z4008,Z473,Z473⟩,(R Z1476 u125 125),Z2365,Z3245⟩,⟨⟨(R u7 Z688 7),Z4116,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1696,Z2570,Z3495⟩,⟨(R (R Z950 u91 91) u115 115),(R u70 Z1944 70),Z2768,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1028 u5 5),(R u71 Z1997 71),Z2794⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3948 u26 26),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1216,(R Z2196 u59 59),(R u121 Z2938 121)⟩,⟨⟨(R Z577 u92 92),(R (R Z4032 u20 20) u26 26),(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1528 u96 96),Z2396,Z3317⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4149,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u51 Z1752 51),Z2684,Z3642⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R u6 Z1060 6),(R (R Z2059 u100 100) u112 112),(R u51 Z2817 51)⟩,⟨⟨(R u1 Z386 1),Z3972,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R Z1317 u92 92) u122 122),(R (R Z2271 u100 100) u112 112),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z618,(R Z4054 u26 26),Z618,Z618⟩,Z1575,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3353⟩,⟨(R u65 Z834 65),Z1860,Z2727,Z3696⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3907 u26 26),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1100 70),(R u121 Z2100 121),(R Z2855 u115 115)⟩,⟨⟨Z451,(R Z3992 u100 100),Z451,Z451⟩,(R Z1453 u61 61),Z2313,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4089,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u65 Z1670 65),(R u121 Z2523 121),Z3420⟩,⟨Z889,(R Z1901 u69 69),Z2755,Z3758⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3932,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),Z2150,Z2900⟩,⟨⟨(R Z496 u12 12),Z4012,(R Z496 u12 12),(R Z496 u12 12)⟩,(R Z1480 u125 125),(R Z2377 u112 112),Z3255⟩,⟨⟨(R u71 Z714 71),Z4121,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1707,Z2579,Z3521⟩,⟨Z989,(R u70 Z1950 70),Z2777,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u71 Z2003 71),Z2801⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3956 u100 100),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),Z2215,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z583,(R Z4038 u20 20),Z583,Z583⟩,(R Z1533 u96 96),Z2420,Z3321⟩,⟨⟨(R u1 Z798 1),Z4158,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1768,(R (R Z2694 u100 100) u115 115),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),(R u57 Z2067 57),Z2821⟩,⟨⟨(R u65 Z402 65),Z3976,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1321 u92 92) u122 122),Z2294,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),(R (R Z4060 u26 26) u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1583 u91 91) u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3376⟩,⟨Z845,(R Z1875 u5 5),Z2736,Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3915 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u121 Z2107 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,Z1457,(R Z2325 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z670 70),(R Z4106 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1679 65),Z2541,Z3445⟩,⟨Z896,(R u6 Z1915 6),Z2759,Z3762⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,Z2161,Z2906⟩,⟨⟨Z513,(R (R Z4016 u12 12) u26 26),Z513,Z513⟩,(R u32 Z1485 32),Z2382,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z723 71),Z4127,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1724,(R Z2588 u122 122),Z3550⟩,⟨(R Z999 u92 92),(R u7 Z1962 7),Z2781,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3873,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1045,(R u48 Z2016 48),Z2805⟩,⟨⟨Z368,Z3960,Z368,Z368⟩,(R u121 Z1252 121),Z2220,(R (R Z3050 u91 91) u115 115)⟩,⟨⟨Z599,(R Z4044 u20 20),Z599,Z599⟩,(R u32 Z1538 32),Z2425,Z3328⟩,⟨⟨(R u1 Z809 1),(R Z4162 u60 60),(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1797 u100 100) u115 115),(R (R Z2698 u100 100) u115 115),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),(R u57 Z2076 57),Z2835⟩,⟨⟨(R u65 Z409 65),(R Z3980 u12 12),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u27 Z1336 27),(R (R Z2301 u46 46) u61 61),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z633,Z4079,Z633,Z633⟩,(R u32 Z1595 32),(R u57 Z2497 57),Z3385⟩,⟨Z873,Z1883,Z2745,Z3719⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3919,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1122 7),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2886⟩,⟨⟨Z468,Z4002,Z468,Z468⟩,Z1465,Z2360,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u70 Z677 70),(R Z4111 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1685 65),(R (R Z2563 u52 52) u58 58),Z3486⟩,⟨(R u51 (R u27 Z916 27) 51),(R u70 Z1935 70),Z2764,Z3778⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3940,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1186 u20 20),(R Z2168 u122 122),Z2910⟩,⟨⟨(R Z526 u91 91),(R Z4022 u12 12),(R Z526 u91 91),(R Z526 u91 91)⟩,(R u32 Z1497 32),(R u48 Z2386 48),Z3291⟩,⟨⟨(R u71 Z730 71),Z4131,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1741 u100 100),(R Z2593 u122 122),Z3591⟩,⟨(R Z1003 u92 92),(R u7 Z1971 7),Z2785,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,(R u71 Z1988 71),Z2791⟩,⟨⟨(R u71 Z313 71),(R Z3945 u20 20),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1210 u96 96),(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z574 u92 92),(R (R Z4029 u12 12) u60 60),(R Z574 u92 92),(R Z574 u92 92)⟩,Z1517,(R u48 Z2392 48),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4138,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1746,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3878,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1055 u69 69),(R u48 Z2025 48),(R u51 Z2811 51)⟩,⟨⟨(R u1 Z379 1),Z3969,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1301,Z2259,(R Z3099 u122 122)⟩,⟨⟨Z612,(R (R Z4051 u26 26) u100 100),Z612,Z612⟩,Z1549,(R Z2432 u112 112),Z3339⟩,⟨⟨(R u65 Z828 65),Z4167,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1824 u44 44) u52 52),(R Z2721 u61 61),Z3689⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3904 u12 12),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1095 70),(R u121 Z2093 121),Z2847⟩,⟨⟨Z428,Z3987,Z428,Z428⟩,(R Z1450 u61 61),Z2307,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4086,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u1 Z1644 1),(R u57 Z2506 57),Z3412⟩,⟨Z882,Z1892,(R Z2752 u125 125),Z3737⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3926,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2896⟩,⟨⟨Z474,(R Z4009 u60 60),Z474,Z474⟩,(R Z1477 u125 125),Z2372,Z3246⟩,⟨⟨(R u7 Z697 7),Z4118,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1701,Z2571,Z3496⟩,⟨Z981,(R u70 Z1946 70),Z2770,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u71 Z1999 71),Z2796⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3951,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u27 Z1229 27) 57),Z2201,(R u121 Z2942 121)⟩,⟨⟨(R Z578 u92 92),(R Z4034 u20 20),(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1529 u96 96),Z2399,Z3318⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4150 u60 60),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u51 Z1754 51),Z2686,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1063 6),(R (R Z2062 u100 100) u112 112),(R u51 Z2818 51)⟩,⟨⟨Z391,(R Z3973 u60 60),Z391,Z391⟩,(R (R Z1318 u92 92) u122 122),(R (R Z2274 u100 100) u112 112),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z619,(R Z4056 u26 26),Z619,Z619⟩,Z1576,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3372⟩,⟨(R u65 Z835 65),Z1866,Z2729,Z3707⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3908 u26 26),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u121 Z2102 121),(R Z2857 u115 115)⟩,⟨⟨Z453,Z3993,Z453,Z453⟩,(R Z1454 u61 61),Z2315,Z3211⟩,⟨⟨(R u70 Z664 70),(R Z4102 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u65 Z1673 65),(R u121 Z2531 121),Z3425⟩,⟨Z892,Z1905,Z2756,Z3759⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3933 u60 60),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),Z2154,Z2902⟩,⟨⟨Z501,Z4013,Z501,Z501⟩,Z1481,(R Z2378 u112 112),Z3256⟩,⟨⟨(R u71 Z717 71),Z4122,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1710,Z2580,Z3525⟩,⟨Z993,(R u70 Z1951 70),Z2778,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,(R u71 Z2004 71),Z2802⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3957,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1235 57),Z2217,(R u121 Z3026 121)⟩,⟨⟨Z586,(R Z4039 u20 20),Z586,Z586⟩,Z1534,Z2421,Z3323⟩,⟨⟨(R u1 Z800 1),(R Z4159 u60 60),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1783,(R Z2695 u115 115),Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R u57 Z2070 57),(R u51 Z2823 51)⟩,⟨⟨(R u65 Z403 65),Z3977,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u28 (R u27 Z1324 27) 28),(R (R Z2297 u46 46) u61 61),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z628 u69 69),(R Z4061 u26 26),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1584 u96 96),Z2488,Z3380⟩,⟨Z852,Z1879,Z2738,Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3916 u100 100),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u121 Z2109 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1459,(R Z2326 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u70 Z673 70),(R Z4108 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u65 Z1681 65),Z2547,Z3446⟩,⟨Z898,(R u6 Z1918 6),Z2760,Z3763⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3937,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R Z2164 u122 122),Z2907⟩,⟨⟨(R Z521 u91 91),(R Z4018 u12 12),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1490,(R u48 Z2383 48),(R Z3260 u125 125)⟩,⟨⟨(R u71 Z726 71),Z4128,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1725,(R Z2589 u122 122),Z3575⟩,⟨Z1000,(R u7 Z1965 7),Z2782,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3874,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1048,Z2017,Z2806⟩,⟨⟨(R u1 Z370 1),Z3961,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1260 121),Z2221,Z3083⟩,⟨⟨(R Z601 u5 5),(R (R Z4045 u20 20) u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u27 Z1541 27) 32),Z2427,Z3331⟩,⟨⟨(R u1 Z811 1),Z4163,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1800,Z2700,Z3663⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,(R u70 Z1086 70),(R u57 Z2078 57),Z2836⟩,⟨⟨(R u65 Z411 65),(R Z3981 u20 20),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u27 Z1339 27),(R Z2302 u61 61),Z3198⟩,⟨⟨(R u6 Z635 6),Z4080,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1601 32),(R u57 (R u51 Z2499 51) 57),Z3386⟩,⟨Z875,Z1884,(R Z2747 u125 125),Z3721⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3920,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),(R (R Z2139 u44 44) u46 46),Z2887⟩,⟨⟨Z469,Z4005,Z469,Z469⟩,Z1466,Z2361,Z3242⟩,⟨⟨(R u70 Z679 70),(R Z4112 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1687,(R (R Z2565 u52 52) u58 58),Z3488⟩,⟨Z925,(R u70 Z1938 70),Z2765,Z3780⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3941,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1190,(R Z2169 u122 122),Z2911⟩,⟨⟨Z562,(R Z4023 u12 12),Z562,Z562⟩,Z1512,(R u48 Z2387 48),Z3292⟩,⟨⟨(R u71 Z732 71),Z4133,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1742 u100 100),(R u51 Z2606 51),Z3593⟩,⟨Z1004,(R u7 Z1973 7),Z2786,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
