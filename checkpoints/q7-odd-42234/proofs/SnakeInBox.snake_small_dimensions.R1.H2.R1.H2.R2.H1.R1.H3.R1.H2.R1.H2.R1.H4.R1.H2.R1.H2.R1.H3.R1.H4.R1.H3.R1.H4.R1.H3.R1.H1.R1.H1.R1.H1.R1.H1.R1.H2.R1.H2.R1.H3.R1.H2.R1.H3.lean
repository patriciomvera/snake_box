import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2306288 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2023651) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 3391859) (lf 6644097059) (lf 6644097059)) (lf 12819325087) (lf 14564368537)) (node (node (lf 918828892453732484) (lf 1153061708850118846) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 1187975) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 1826911)) (node (node (lf 954848893111279748) (lf 3178785) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3288719401) (lf 119858042454056) (lf 3288719401) (lf 3288719401)) (lf 1053962173398212802) (lf 1876069)) (node (node (lf 981886983818403986) (lf 3244363) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614182553) (lf 6107586627) (lf 8389501035))) (node (node (node (lf 1597603) (lf 25233924152) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 3391869) (lf 3020234789) (lf 3020234789)) (lf 1441184869865881632) (lf 50033349713947)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 15301927012) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 963883583311200390) (lf 17114587351)) (node (node (lf 13745439023113) (lf 3424553) (lf 13745439023113) (lf 13745439023113)) (node (lf 1532083) (lf 117661166649416) (lf 1532083) (lf 1532083)) (lf 15906480331) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3408215) (lf 12684861595) (lf 12684861595)) (lf 105016045559987) (lf 51132995510293) (lf 139104127639781))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 3154436131) (lf 1106053) (lf 3154436131) (lf 3154436131)) (lf 15235342531) (lf 999920078253867162)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 13422960712) (lf 15906218155) (lf 15906218155)) (lf 128107132035269) (lf 14967054497)) (node (node (lf 101715094462601) (lf 3522869) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387141673934684180) (lf 128657222615126) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 6375989319) (lf 136904835899561)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (lf 499771) (lf 990909030104334484) (lf 7449960495))) (node (node (node (lf 237573) (lf 69826438225983) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 14362386518) (lf 101716168335525) (lf 101716168335525)) (lf 97926681115943859833552900) (lf 14832853197)) (node (node (lf 46730922074131) (lf 3277079) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 17046839422) (lf 4228243495) (lf 4228243495)) (lf 12175328519692063703115) (lf 1859683)) (node (node (lf 50029859659795) (lf 3391811) (lf 50029859659795) (lf 50029859659795)) (node (lf 1107989974287171734) (lf 138555109113976) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 5436465229) (lf 131407546245323)) (node (node (lf 1318945) (lf 3391851) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 9076798002144061571222) (lf 139654017663150)))) (node (node (node (node (lf 286739) (lf 1859763) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3539315) (lf 11476967587) (lf 11476967587)) (lf 17114325167) (lf 16711885001)) (node (node (lf 385055) (lf 141304359002361) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 11275395112) (lf 102816082665643) (lf 102816082665643)) (lf 5302198343) (lf 69825364451407)) (node (node (lf 10256524826167014998022) (lf 3178789) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 401453) (lf 138549740404776) (lf 401453) (lf 401453)) (lf 6241755211) (lf 59930162274341)) (node (node (lf 1946378261) (lf 3440975) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 14295916739) (lf 59930565189709))) (node (node (node (lf 172037) (lf 136905775456473) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3506557) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5570601027) (lf 12765570287405265141786)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 16644104312) (lf 3020251173) (lf 3020251173)) (lf 44535120437257) (lf 122610245099727)) (node (node (lf 18143619751945) (lf 3162411) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 136352864600136) (lf 12550824083) (lf 12550824083)) (lf 14832738501) (lf 1062975421309026468)) (node (node (lf 14832378013) (lf 3359067) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 12544200348022960848916) (lf 139104127639725))) (node (node (node (lf 1122313) (lf 208915598639164) (lf 1122313) (lf 1122313)) (node (lf 11745435815) (lf 1187973) (lf 11745435815) (lf 11745435815)) (lf 1613893) (lf 1810525)) (node (node (lf 82814444134824463330082835) (lf 3244303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 14362484822) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 17248788697)) (node (node (lf 119309428072601) (lf 3506491) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819308711) (lf 125358956118106) (lf 12819308711) (lf 12819308711)) (lf 14027448523) (lf 136355080077480)) (node (node (lf 86441664369572614550798358) (lf 3391845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124077) (lf 52232641470487) (lf 8523735119))) (node (node (node (lf 630813) (lf 1720444884026638398) (lf 630813) (lf 630813)) (node (lf 128105521160359) (lf 15301910628) (lf 128105521160359) (lf 128105521160359)) (lf 117111747289283) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 3473689) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 116558433779736) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 10404368998033204142098) (lf 3342661) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466969) (lf 14027448525) (lf 130307900137643)) (node (node (lf 10625473221738958618640) (lf 3539307) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 138551150198940) (lf 14564384981) (lf 7449976881)))) (node (node (node (node (lf 1204357) (lf 16712130775) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 3424633) (lf 12013854883) (lf 12013854883)) (lf 4228358177) (lf 9150562459341049888920)) (node (node (lf 1302673) (lf 141304291885304) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 13422878792) (lf 129205167038635) (lf 129205167038635)) (lf 98530627489893313900199942) (lf 12913148743045081579550)) (node (node (lf 10671562903) (lf 3162407) (lf 10671562903) (lf 10671562903)) (node (lf 97318457376912) (lf 117660227125306) (lf 97318457376912) (lf 97318457376912)) (lf 7315529805) (lf 13134568224772871192612)) (node (node (lf 4093911069) (lf 3342673) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 14430134419) (lf 8389501029))) (node (node (node (lf 1220741) (lf 141303956054201) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 3408255) (lf 125905692598437) (lf 125905692598437)) (lf 6644359235) (lf 121510733439179)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 17046757502) (lf 4094042157) (lf 4094042157)) (lf 1477224663142154248) (lf 140202699612319)) (node (node (lf 10330428900450345598984) (lf 3309867) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094058533) (lf 119860995244116) (lf 4094058533) (lf 4094058533)) (lf 1695823) (lf 6644359207)) (node (node (lf 8117414157133615939732) (lf 3178845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 121510330785941) (lf 1135037413930598572))) (node (node (node (lf 79791760605864921497911300) (lf 141304224653501) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 11275378728) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 68725718605901)) (node (node (lf 10403111059) (lf 3490067) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 15302008932) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 17248755921)) (node (node (lf 7969822186296669536392) (lf 3326271) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819259543) (lf 139652607492186) (lf 12819259543) (lf 12819259543)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 14966595743) (lf 3539301) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 1540282755446358038) (lf 7449960495))) (node (node (node (lf 1417361) (lf 141304358953151) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 14832804045)) (node (node (lf 86321931657363) (lf 3195163) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 128653061865496) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (lf 8120639513) (lf 1728595) (lf 129207851638955)) (node (node (lf 725166411895472272) (lf 3285391) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 14564384969) (lf 1657385143260282928)))) (node (node (node (node (lf 1335431) (lf 2023639) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 3539321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1441185969646010416) (lf 51133398278219)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 14362402902) (lf 129205167022243) (lf 129205167022243)) (lf 118211393151171) (lf 14967070927)) (node (node (lf 14429708439) (lf 3309863) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 136351925076026) (lf 417827) (lf 417827)) (lf 100344827939109294114947140) (lf 130307497681093)) (node (node (lf 6241624093) (lf 3473749) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 1744981) (lf 8389500973))) (node (node (node (lf 73735) (lf 1153058410315055288) (lf 73735) (lf 73735)) (node (lf 1026915284316102788) (lf 3539327) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 14161584323) (lf 122610245066907)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 11275477032) (lf 7315365933) (lf 7315365933)) (lf 128107132035271) (lf 14967087321)) (node (node (lf 101715094462613) (lf 3391797) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172407341076) (lf 138552693194836) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 7449747535) (lf 196819158614054)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 990910679573217476) (lf 1957999))) (node (node (node (lf 7379454313395251101828) (lf 140754468700348) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145828) (lf 13422862408) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042054213) (lf 12839352759550854397980)) (node (node (lf 14161240211) (lf 3277077) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 16644186232) (lf 7449485359) (lf 7449485359)) (lf 58829979639883) (lf 1153043565163249824)) (node (node (lf 32437673631771) (lf 3440961) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096216887446) (lf 139653278580836) (lf 855785096216887446) (lf 855785096216887446)) (lf 16040714439) (lf 13355938164705535475786)) (node (node (lf 12819095703) (lf 3457383) (lf 12819095703) (lf 12819095703)) (lf 8389107757) (lf 119311441748119) (lf 8523735087))) (node (node (node (lf 1679493) (lf 140204310388927) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 17046741118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 16980353181)) (node (node (lf 702645114753925252) (lf 3408159) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452263) (lf 102265856147496) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 15369789603)) (node (node (lf 120409073901723) (lf 3457353) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 5704933395) (lf 1062978719843958954)) (node (node (lf 3422855203) (lf 3457393) (lf 3422855203) (lf 3422855203)) (lf 69823216705583) (lf 119311441666201) (lf 811091))))) (node (node (node (node (node (lf 286725) (lf 2023635) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 3424627) (lf 3422904355) (lf 3422904355)) (lf 17114325179) (lf 136903762026697)) (node (node (lf 253969) (lf 1153061708849987774) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 10200743943) (lf 58827831861283) (lf 58827831861283)) (lf 47833655337027) (lf 52232909938767)) (node (node (lf 1237015) (lf 3211553) (lf 1237015) (lf 1237015)) (node (lf 401455) (lf 125355600674856) (lf 401455) (lf 401455)) (lf 1679437) (lf 59930162520133)) (node (node (lf 981886983952621714) (lf 3293515) (lf 981886983952621714) (lf 981886983952621714)) (lf 136351858360472) (lf 6107586579) (lf 7315742797))) (node (node (node (lf 873787397950718084) (lf 25233924152) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 12765570287955625001034)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 15704342535) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1646665) (lf 14967038111)) (node (node (lf 31337759301653) (lf 3457321) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466531) (lf 119860189937736) (lf 1466531) (lf 1466531)) (lf 14027432133) (lf 1062977070778040516)) (node (node (lf 14832345243) (lf 3424599) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 1531274456545771588) (lf 130307900350669))) (node (node (node (lf 1237127) (lf 68726792364093) (lf 1237127) (lf 1237127)) (node (lf 10846892702916925472774) (lf 139269) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14161633475) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 3326221) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 14227767313) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 17248805073)) (node (node (lf 119309428007063) (lf 3359035) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387141674337337364) (lf 136353804124246) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 7449731143) (lf 128108474212521)) (node (node (lf 4228112407) (lf 3342687) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 990910679573102740) (lf 1040495))) (node (node (node (lf 368645) (lf 210015244632158) (lf 368645) (lf 368645)) (node (lf 92919941079177) (lf 14630469637) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342723) (lf 16980353243)) (node (node (lf 46731190509587) (lf 3375385) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468967) (lf 92369177608216) (lf 7449468967) (lf 7449468967)) (lf 12175328519692063694914) (lf 827491)) (node (node (lf 50031738740763) (lf 3178821) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989973884518550) (lf 139654620758136) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 5436465225) (lf 131407546245291)) (node (node (lf 2214846493) (lf 3441003) (lf 2214846493) (lf 2214846493)) (lf 139100906021021) (lf 9076770979996205891734) (lf 131407344681134)))) (node (node (node (node (lf 548883) (lf 1728691) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 3252619) (lf 12013838499) (lf 12013838499)) (lf 17114325151) (lf 14564270233)) (node (node (lf 647199) (lf 17249067261) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 12482723847) (lf 129204361732267) (lf 129204361732267)) (lf 5839069255) (lf 69825364451359)) (node (node (lf 10256777031044682629126) (lf 3195173) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 401449) (lf 139649252048936) (lf 401449) (lf 401449)) (lf 7315497035) (lf 1603340847750594628)) (node (node (lf 4093878299) (lf 3178833) (lf 4093878299) (lf 4093878299)) (lf 33539064487979) (lf 14295916691) (lf 59930565189677))) (node (node (node (lf 303109) (lf 136905775456441) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3539325) (lf 95119098552483) (lf 95119098552483)) (lf 6644342851) (lf 122610379350227)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 16912449543) (lf 4094009387) (lf 4094009387)) (lf 1477224663142154308) (lf 140202699612375)) (node (node (lf 84626873552489231146975240) (lf 3195179) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094107699) (lf 138551887888456) (lf 4094107699) (lf 4094107699)) (lf 15906480325) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3391835) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 1531274456545656852) (lf 139104127590605))) (node (node (node (lf 40134926082057) (lf 1711436585126035516) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 10200743941) (lf 11745419427) (lf 11745419427)) (lf 46734143692867) (lf 51133398294605)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 14630469649) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 17248788689)) (node (node (lf 6789122479188201341064) (lf 3522875) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819308695) (lf 128657491050586) (lf 12819308695) (lf 12819308695)) (lf 14027448519) (lf 128108407095464)) (node (node (lf 10805829787) (lf 3424613) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 52232641372183) (lf 8523735087))) (node (node (node (lf 630829) (lf 1720444884026638398) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 15704342533) (lf 128104447402121) (lf 128104447402121)) (lf 125907840311491) (lf 121510733455517)) (node (node (lf 5704458261) (lf 3490073) (lf 5704458261) (lf 5704458261)) (node (lf 11879702695) (lf 117657945423896) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 876643)) (node (node (lf 102815008792731) (lf 3162439) (lf 102815008792731) (lf 102815008792731)) (lf 991289) (lf 14027448521) (lf 131407411962059)) (node (node (lf 10805829789) (lf 3195245) (lf 10805829789) (lf 10805829789)) (lf 138551150084252) (lf 119311441764553) (lf 7449747505)))) (node (node (node (node (lf 1335429) (lf 2040055) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 3449251) (lf 15235080355) (lf 15235080355)) (lf 4228325425) (lf 1794139)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 14227767303) (lf 102816082649251) (lf 102816082649251)) (lf 113812943986883) (lf 12913288357382577569822)) (node (node (lf 14429659287) (lf 3211559) (lf 14429659287) (lf 14429659287)) (node (lf 97318323159184) (lf 119859250413626) (lf 97318323159184) (lf 97318323159184)) (lf 6241755205) (lf 1603340847750348836)) (node (node (lf 6241394717) (lf 3375445) (lf 6241394717) (lf 6241394717)) (lf 32439015923739) (lf 14698569923) (lf 7315693645))) (node (node (node (lf 1351813) (lf 136904835801273) (lf 1351813) (lf 1351813)) (node (lf 774711505958748292) (lf 3441023) (lf 774711505958748292) (lf 774711505958748292)) (lf 97322144410151951708749891) (lf 121510733439131)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 10200743953) (lf 7315267629) (lf 7315267629)) (lf 1477224663142137864) (lf 140202699579599)) (node (node (lf 10330428900450345582600) (lf 3440943) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094058517) (lf 125358553464916) (lf 4094058517) (lf 4094058517)) (lf 5436465227) (lf 7449665575)) (node (node (lf 1302559) (lf 3195229) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 121510599237829) (lf 1067481769849749676))) (node (node (node (lf 110512261243017) (lf 141304224522429) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061863) (lf 12482723845) (lf 31339370061863) (lf 31339370061863)) (lf 55531042021443) (lf 68725718605853)) (node (node (lf 12013723795) (lf 3522835) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 15704342545) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443753096) (lf 17248755873)) (node (node (lf 7969822190145161576584) (lf 3350935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819161239) (lf 128658162139236) (lf 12819161239) (lf 12819161239)) (lf 14966972619) (lf 59930565173323)) (node (node (lf 10671579287) (lf 3359079) (lf 10671579287) (lf 10671579287)) (lf 499757) (lf 1540278906820018198) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 141304358887647) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 16912449541) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377215173) (lf 16980353237)) (node (node (lf 117108257235091) (lf 3244315) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 136349643374616) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 120409073885339) (lf 3375433) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 5839167571) (lf 1071986469458690250)) (node (node (lf 1335331) (lf 3375473) (lf 1335331) (lf 1335331)) (lf 8523341883) (lf 16711885015) (lf 1657385143260282928)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (lf 1441185969646010400) (lf 51133398278171)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 14630469639) (lf 837765199746654370) (lf 837765199746654370)) (lf 927851487757353094) (lf 17114587355)) (node (node (lf 7895918115861830975622) (lf 3326247) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 138550948364346) (lf 417811) (lf 417811)) (lf 14027432139) (lf 130307766132933)) (node (node (lf 85837127663781805736280084) (lf 3490133) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455803985946) (lf 51132995625029) (lf 68726792429645))) (node (node (node (lf 188423) (lf 1121531562716496056) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 57349) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 122610245001371)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 12482723857) (lf 11879686315) (lf 11879686315)) (lf 128107668906183) (lf 17248805085)) (node (node (lf 88520954929289) (lf 3424565) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141674337452068) (lf 139652204838996) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 5302214727) (lf 196819963920422)) (node (node (lf 6375612447) (lf 3162463) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 8117540287063797563540) (lf 909419))) (node (node (node (lf 237585) (lf 139104060407996) (lf 237585) (lf 237585)) (node (lf 10920724715757726105608) (lf 14227767301) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 12839492372788973043740)) (node (node (lf 7748434236364146507923) (lf 3162391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 16912449553) (lf 3154468903) (lf 3154468903)) (lf 58829979607107) (lf 1153043565163184288)) (node (node (lf 50029859676187) (lf 3473729) (lf 50029859676187) (lf 50029859676187)) (node (lf 1107989974287270054) (lf 136355146301546) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 16040845519) (lf 13355938164705535475754)) (node (node (lf 14966579351) (lf 3506535) (lf 14966579351) (lf 14966579351)) (lf 8389107741) (lf 122609976631447) (lf 140203773485263))) (node (node (node (lf 1417373) (lf 140204310257855) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670170696942895236) (lf 139103053717709)) (node (node (lf 7822122132367603810436) (lf 3440927) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 109962437656616) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 15772442819)) (node (node (lf 120409073868947) (lf 3490121) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 6107619411) (lf 1071985919098699946)) (node (node (lf 6644080675) (lf 3482023) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 136903762043033) (lf 811059))))) (node (node (node (node (node (lf 548869) (lf 2023603) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 3473779) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 119311307448473)) (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 10201653272) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4899528771) (lf 69825364451415)) (node (node (lf 47830433718291) (lf 3244321) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703017) (lf 128654135607336) (lf 3288703017) (lf 3288703017)) (lf 5436448843) (lf 59930162520101)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 14430150867) (lf 7315742765))) (node (node (node (lf 1089541) (lf 25233924152) (lf 1089541) (lf 1089541)) (node (lf 6778331173) (lf 3441021) (lf 6778331173) (lf 6778331173)) (lf 4765294659) (lf 12765570287955625000986)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 15704580202) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 17114587343)) (node (node (lf 18143619768329) (lf 3506473) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 125357748158536) (lf 1466515) (lf 1466515)) (lf 14832771277) (lf 1062977070778040484)) (node (node (lf 10805813397) (lf 3473751) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 1531274456545771540) (lf 130307900350637))) (node (node (node (lf 1368199) (lf 208915598770268) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 1187845) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 990912328639266970)) (node (node (lf 3422773267) (lf 3162383) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 14228267092) (lf 12685025453) (lf 12685025453)) (lf 128106595131529) (lf 17248805025)) (node (node (lf 88520954912905) (lf 3391803) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819308723) (lf 138552827412566) (lf 12819308723) (lf 12819308723)) (lf 7449862223) (lf 136904835670185)) (node (node (lf 6375596055) (lf 3514795) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 1761367) (lf 909391))) (node (node (node (lf 630789) (lf 210015244632126) (lf 630789) (lf 630789)) (node (lf 128104447402149) (lf 14630821978) (lf 128104447402149) (lf 128104447402149)) (lf 117111478853827) (lf 14832853149)) (node (node (lf 5704425491) (lf 3408153) (lf 5704425491) (lf 5704425491)) (node (lf 7449600047) (lf 102264782405656) (lf 7449600047) (lf 7449600047)) (lf 113813212455107) (lf 7181475939)) (node (node (lf 50031738707987) (lf 3195205) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 5436448841) (lf 130307900334283)) (node (node (lf 2214846489) (lf 3457387) (lf 2214846489) (lf 2214846489)) (lf 103916332482716) (lf 9076798002144061472918) (lf 139654017433774)))) (node (node (node (node (lf 548899) (lf 135255098540210) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 3375481) (lf 15235063971) (lf 15235063971)) (lf 1144019321196232862) (lf 16711884953)) (node (node (lf 647215) (lf 17249067257) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 12483354682) (lf 102815948431523) (lf 102815948431523)) (lf 5839052867) (lf 69825364418639)) (node (node (lf 10268893331) (lf 3227941) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526761) (lf 109963645616186) (lf 97318524526761) (lf 97318524526761)) (lf 5436448837) (lf 1603340847750594596)) (node (node (lf 6241361947) (lf 3211601) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 14698602707) (lf 68726792478797))) (node (node (node (lf 565253) (lf 141303956185305) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3359103) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 122610379350219)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 16912539772) (lf 7315234859) (lf 7315234859)) (lf 12101424440460528091144) (lf 122610245099679)) (node (node (lf 10330428900450345598996) (lf 3244331) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825623077) (lf 139651399532616) (lf 3825623077) (lf 3825623077)) (lf 15906611405) (lf 7449894983)) (node (node (lf 14832345237) (lf 3440987) (lf 14832345237) (lf 14832345237)) (lf 105015911276715) (lf 119311307530437) (lf 139104127590573))) (node (node (node (lf 79790579942186610048679940) (lf 1711436585126035516) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 783718705347707014) (lf 10201636888) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530236715075) (lf 68725718605909)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 14630920282) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 14832771233)) (node (node (lf 7969714099905612644488) (lf 3162431) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16577454265) (lf 136354072559706) (lf 16577454265) (lf 16577454265)) (lf 14966989007) (lf 136355079848104)) (node (node (lf 10805829783) (lf 3457381) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 1540282755446358086) (lf 8523735147))) (node (node (node (lf 9887797121271134814212) (lf 1720444884026638398) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289445) (lf 15704563818) (lf 128104984289445) (lf 128104984289445)) (lf 125908377182403) (lf 139103053766861)) (node (node (lf 5704491029) (lf 3522841) (lf 5704491029) (lf 5704491029)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 811075)) (node (node (lf 120407194837147) (lf 3211591) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 14027432137) (lf 131407411962027)) (node (node (lf 10805829785) (lf 3309933) (lf 10805829785) (lf 10805829785)) (lf 1564735) (lf 136903762043093) (lf 202317522370640)))) (node (node (node (node (lf 1597573) (lf 17114783959) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 3473785) (lf 12013887651) (lf 12013887651)) (lf 4228259873) (lf 52233044189259)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 14228185172) (lf 129204361715875) (lf 129204361715875)) (lf 118210990497987) (lf 12913288357382309134366)) (node (node (lf 10671546515) (lf 3227943) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (lf 7315497029) (lf 130307766132963)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (lf 94902964506261946789871642) (lf 14698569875) (lf 7315693613))) (node (node (node (lf 1613957) (lf 1153058410315186392) (lf 1613957) (lf 1613957)) (node (lf 1026913085091496068) (lf 3473791) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 13356277955) (lf 121510733373595)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 10201735192) (lf 4094009381) (lf 4094009381)) (lf 114912455614661) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3457327) (lf 88520954929301) (lf 88520954929301)) (node (lf 3422855189) (lf 128657088397396) (lf 3422855189) (lf 3422855189)) (lf 5436465223) (lf 196819964149830)) (node (node (lf 2214846491) (lf 3244381) (lf 2214846491) (lf 2214846491)) (lf 855787295844221098) (lf 119311307415701) (lf 1135037413930401964))) (node (node (node (lf 6198790635083801870468) (lf 140754468831452) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 12483338298) (lf 26940786647049) (lf 26940786647049)) (lf 46734412161093) (lf 68725718556749)) (node (node (lf 14161207443) (lf 3178773) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 15704662122) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 1153043565163249872)) (node (node (lf 7969822190145161560200) (lf 3375425) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16577454231) (lf 136354743648356) (lf 16577454231) (lf 16577454231)) (lf 16040714443) (lf 59930565173291)) (node (node (lf 12819095707) (lf 3408231) (lf 12819095707) (lf 12819095707)) (lf 499741) (lf 1540282755446259734) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 141304358887615) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 14832803997)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 15772459235)) (node (node (lf 102815008776339) (lf 3408201) (lf 102815008776339) (lf 102815008776339)) (lf 8120639529) (lf 6107603027) (lf 1071986469458690218)) (node (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (lf 8523341871) (lf 14564384921) (lf 202317522141232)))) (node (node (node (node (lf 1335443) (lf 3080313) (lf 1335443) (lf 1335443)) (node (lf 2751766563) (lf 3219847) (lf 2751766563) (lf 2751766563)) (lf 1441185969645944864) (lf 51133398212635)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 14630838362) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 963880284776317062) (lf 14967070879)) (node (node (lf 1253401) (lf 3375401) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 130307766132901)) (node (node (lf 10805813403) (lf 3539285) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 51132995624981) (lf 68726792429613))) (node (node (node (lf 319495) (lf 9445854497302006923448) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 1105925) (lf 2751782947) (lf 2751782947)) (lf 13624729795) (lf 120410684874907)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 12483436602) (lf 11611234469) (lf 11611234469)) (lf 128106595147913) (lf 14967054545)) (node (node (lf 101715631349911) (lf 3473717) (lf 101715631349911) (lf 101715631349911)) (node (lf 1387141674337452052) (lf 119861129461846) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 6375989323) (lf 1612349146315407398)) (node (node (lf 2080595991) (lf 3211615) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 990910679573217428) (lf 8523735147))) (node (node (node (lf 368657) (lf 1153060608667254972) (lf 368657) (lf 368657)) (node (lf 10920724719606218145800) (lf 14228168788) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926090784102505085681668) (lf 12839492372788972978204)) (node (node (lf 1220629) (lf 3211543) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 16912621692) (lf 4228243499) (lf 4228243499)) (lf 12175256455500821782594) (lf 1153043564894748832)) (node (node (lf 50031738724379) (lf 3522881) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974287270038) (lf 138554169589866) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 8781650092566125297862) (lf 13355938164705535279146)) (node (node (lf 14966841503) (lf 3539303) (lf 14966841503) (lf 14966841503)) (lf 8389107757) (lf 9076798002144061571270) (lf 140203773485231))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 139103053717661)) (node (node (lf 954846693886673028) (lf 3490079) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8781505959783715651750) (lf 116559507521576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173398221003) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622825) (lf 5839151171) (lf 1941613)) (node (node (lf 2886000675) (lf 3539313) (lf 2886000675) (lf 2886000675)) (lf 11732696719070832476190) (lf 14564368585) (lf 679987))))) (node (node (node (node (node (lf 286727) (lf 1859795) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 3506547) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 136903762026649)) (node (node (lf 647185) (lf 1148553160883421374) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 11274616839) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 47834058006599) (lf 52232909938719)) (node (node (lf 47830836387863) (lf 3277089) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288703017) (lf 136350717116456) (lf 3288703017) (lf 3288703017)) (lf 5167996997) (lf 55531981545509)) (node (node (lf 2214830107) (lf 3457357) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 14698586323) (lf 68726792478821))) (node (node (node (lf 73733) (lf 141303956300009) (lf 73733) (lf 73733)) (node (lf 6778363941) (lf 3473789) (lf 6778363941) (lf 6778363941)) (lf 5033730115) (lf 12765561280206010400794)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 16643981319) (lf 3288703019) (lf 3288703019)) (lf 40136939708425) (lf 17114587295)) (node (node (lf 31338296188951) (lf 3522857) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824099) (lf 128656283091016) (lf 12550824099) (lf 12550824099)) (lf 15906513101) (lf 1044961022799544484)) (node (node (lf 12684894365) (lf 3490135) (lf 12684894365) (lf 12684894365)) (lf 103916399648939) (lf 1531270608053633044) (lf 139104127639757))) (node (node (node (lf 1630343) (lf 208915598770236) (lf 1630343) (lf 1630343)) (node (lf 11342766243) (lf 1089553) (lf 11342766243) (lf 11342766243)) (lf 8338874188302428700867) (lf 999919527894007962)) (node (node (lf 5570256915) (lf 3211535) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 14362001425) (lf 15906250925) (lf 15906250925)) (lf 128107668971721) (lf 14832836817)) (node (node (lf 101715631349909) (lf 3440955) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416606359) (lf 139652339056726) (lf 12416606359) (lf 12416606359)) (lf 100949364644900102929465414) (lf 136355080077512)) (node (node (lf 6375858207) (lf 3375461) (lf 6375858207) (lf 6375858207)) (lf 8389107771) (lf 52232641470535) (lf 909359))) (node (node (node (lf 368669) (lf 210015244501054) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 15301640197) (lf 101716705222823) (lf 101716705222823)) (lf 125907571876035) (lf 121510733455565)) (node (node (lf 1946361877) (lf 3424537) (lf 1946361877) (lf 1946361877)) (node (lf 91277957943850287122169894) (lf 109961363914776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 10404224882845128286226) (lf 3227973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 466985) (lf 12396576851988690042896) (lf 130307900334251)) (node (node (lf 2214830105) (lf 3506539) (lf 2214830105) (lf 2214830105)) (lf 138551150198956) (lf 9076798001593970114710) (lf 7449976913)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114800375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3408249) (lf 11476983971) (lf 11476983971)) (lf 4228358193) (lf 136903761928345)) (node (node (lf 9961593105864873607174) (lf 17249050873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 13422362631) (lf 129204227498147) (lf 129204227498147)) (lf 5839118407) (lf 69825364418591)) (node (node (lf 118207768879251) (lf 3309861) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318457409680) (lf 116560715481146) (lf 97318457409680) (lf 97318457409680)) (lf 6241787981) (lf 1603336999258325028)) (node (node (lf 2214830101) (lf 3244369) (lf 2214830101) (lf 2214830101)) (lf 33539064422427) (lf 14430134467) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 141303956185273) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3383707) (lf 125905692565667) (lf 125905692565667)) (lf 5570617411) (lf 122610379350171)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 17046683655) (lf 3288703013) (lf 3288703013)) (lf 1477220814650114056) (lf 140202699612367)) (node (node (lf 10330428896601853558792) (lf 3260715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825623061) (lf 117661971955796) (lf 3825623061) (lf 3825623061)) (lf 8707854109071898132676) (lf 7449894951)) (node (node (lf 14832607389) (lf 3490139) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 121510330785989) (lf 1135037413930598604))) (node (node (node (lf 79791760533807327459983364) (lf 141304224653533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 11274616837) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 51133398294557)) (node (node (lf 14161191059) (lf 3326223) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486564) (lf 15301640209) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262138234951729288) (lf 17248788641)) (node (node (lf 7969822190145161576596) (lf 3309887) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416508055) (lf 138553095848026) (lf 12416508055) (lf 12416508055)) (lf 16040730831) (lf 1925227)) (node (node (lf 12819112095) (lf 3506533) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 12617996332616565440534) (lf 7449960527))) (node (node (node (lf 1286289) (lf 141304358953199) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 16643981317) (lf 128105521160357) (lf 128105521160357)) (lf 117111747322053) (lf 139103053766813)) (node (node (lf 83418980732527781374738436) (lf 3162395) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 811043)) (node (node (lf 102814874558611) (lf 3227975) (lf 102814874558611) (lf 102814874558611)) (lf 8120639529) (lf 941365585509941392) (lf 131407411765419)) (node (node (lf 10805813401) (lf 3342701) (lf 10805813401) (lf 10805813401)) (lf 4228341807) (lf 119311441764505) (lf 202317522370608)))) (node (node (node (node (lf 1204359) (lf 2089207) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 3506553) (lf 15235113123) (lf 15235113123)) (lf 4094042145) (lf 52233044189211)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 14362001415) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 14967070935)) (node (node (lf 14429642899) (lf 3260711) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 128655343566906) (lf 483379) (lf 483379)) (lf 7315628109) (lf 128108474425541)) (node (node (lf 6241361941) (lf 3424597) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 8043744303020015894674) (lf 8389501005))) (node (node (node (lf 1105927) (lf 1153058410315186360) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 3506559) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13624713411) (lf 122610245066955)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 11274616849) (lf 7315234853) (lf 7315234853)) (lf 128106595147973) (lf 9371950412022486253726)) (node (node (lf 84122774184073) (lf 3375413) (lf 84122774184073) (lf 84122774184073)) (node (lf 4093943829) (lf 136353669906516) (lf 4093943829) (lf 4093943829)) (lf 6376005711) (lf 196819964149798)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 121510330671253) (lf 1135037413527748780))) (node (node (node (lf 7379382255801213173892) (lf 140754468831420) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 13422362629) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530505183301) (lf 68725718556701)) (node (node (lf 12013756563) (lf 3227925) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 16643981329) (lf 4228259887) (lf 4228259887)) (lf 58829979623499) (lf 999920078052524192)) (node (node (lf 1269787) (lf 3408193) (lf 1269787) (lf 1269787)) (node (lf 16577257623) (lf 138553766936676) (lf 16577257623) (lf 16577257623)) (lf 14966972615) (lf 61030076801099)) (node (node (lf 14966579355) (lf 3424615) (lf 14966579355) (lf 14966579355)) (lf 1024061) (lf 12617996332616565440534) (lf 8523735119))) (node (node (node (lf 1417349) (lf 141304358756543) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 17046683653) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7822338331541218279556) (lf 16980353229)) (node (node (lf 117108525703317) (lf 3375389) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 139648178307096) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 15369789635)) (node (node (lf 120407194820755) (lf 3424585) (lf 120407194820755) (lf 120407194820755)) (lf 8120639513) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 3441009) (lf 2885984291) (lf 2885984291)) (lf 8523341855) (lf 136903762043081) (lf 202317387923504)))) (node (node (node (node (lf 1597587) (lf 25233924152) (lf 1597587) (lf 1597587)) (node (lf 6778298403) (lf 3375485) (lf 6778298403) (lf 6778298403)) (lf 1441185969377509408) (lf 52232909905995)) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 15301640199) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 963883583378350214) (lf 14967038159)) (node (node (lf 18143619768341) (lf 3408169) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 116561655005256) (lf 3959840787) (lf 3959840787)) (lf 14832738507) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3359063) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 46734814781461) (lf 110016824868412175078228012))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 1089543) (lf 3154452519) (lf 3154452519)) (lf 14161600707) (lf 999920078253867210)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 13422362641) (lf 12684992683) (lf 12684992683)) (lf 119311039013061) (lf 17248805081)) (node (node (lf 119307817394327) (lf 3506485) (lf 119307817394327) (lf 119307817394327)) (node (lf 1387139474911428628) (lf 125358687682646) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 7449731147) (lf 136904835899593)) (node (node (lf 4228112411) (lf 3277151) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 972894631594852500) (lf 7449960527))) (node (node (node (lf 630801) (lf 2089087) (lf 630801) (lf 630801)) (node (lf 10920724719606218129416) (lf 14362001413) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681079912863791333380) (lf 14832853205)) (node (node (lf 1677893651) (lf 3227927) (lf 1677893651) (lf 1677893651)) (node (lf 7449468971) (lf 17046683665) (lf 7449468971) (lf 7449468971)) (lf 12175328513094859710530) (lf 1153042465383121056)) (node (node (lf 32437673615379) (lf 3547567) (lf 32437673615379) (lf 32437673615379)) (node (lf 1107986675349635222) (lf 139653681234026) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1712209) (lf 13355938164155175485482)) (node (node (lf 8191210140627843104918) (lf 3359083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107741) (lf 8191327264458147414166) (lf 139654017663182))) (node (node (node (lf 1679533) (lf 1153061708850118878) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 1105937) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172896167501956) (lf 9298154428528259072156)) (node (node (lf 954848892909928580) (lf 3522847) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1450033) (lf 117659019165736) (lf 1450033) (lf 1450033)) (lf 1053962173263995074) (lf 1053967672365564066)) (node (node (lf 981871590655615122) (lf 3195211) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622809) (lf 5839151123) (lf 7315742821)) (node (node (lf 3422871587) (lf 3359091) (lf 3422871587) (lf 3422871587)) (lf 12819325103) (lf 16711885013) (lf 203416228479026))))))
set_option maxRecDepth 524288 in
private def p2306288 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xc84648c3b7077e0d0a647c02b1805321e3d6808098e32054634406380c6321c52f81e1020628f46478c7114ed323e0de8061000228ec1f98167021623c450e88dc990f018c5378127190d323641188491917283c644ca231441321e0158029082232164108c83941e31fe4538939068530a6626893680c7297c0318a6f0006049c0de810300c2000451d810b11ba22644788167185231fc5274c818bda20e263fc02b0052009c18b833f18fb24e4453891f04b531c640885f3111a1a8436e85e10bca163c2a588350972126a609c02d0052304a614cc7114ee00ac0148c29126e31ee4588a2d18f31f0c4324c7183c228f46384c778b0a178a639c8a713a931c62f98811111a1a8436e85e10bca152c2c788350e8a126a031c1270206018a634c5850bd230f635085e080c7297c40c806318cd227e61e892280c71ff4410802d0052283450788b1114e28b44ca85a714b616142f485e10d021a846344003824e06f408180630006227a607c58718e5000e527823b181e29bc1be881306be0d8418a832107da294c1e08002928713dc323400380c2290c01580290006000451d8343126e22c44a1899f072e0b6c1218913122a226444e88f1119205a460a808e981f31c40308003000228ec170824312262264478816707220e246074c718476319c01680290ffa208c50788a7132a169c52d8a0d116228b44e9899f0ff6055c4b78c711006205c53b8c7590ce1a043428a6318e7197c3204c71862a0184521800114760d8c18b8a5302ce100c4788a7711322194637c8c70fb2023a4a0c8af128131b64ca88a718d7283c4104917989e208244fc063024e06f40308003000228ec08588dd11c2226444f88f1122e059c12182e105b60c5c61689371162250c1e0839698d3219c53b4c67805600a4632c823141e288c49c833e98c7169c630c8ad1335317e2d38c5d939a27ec4cc4c5b933631664e2893e98af288c4ca4c55978224f2629c7d710c931463e1882510ca313e5068c4d945e28b2625c73518932ffc5064c4797a2208a622ca11142627da621c6ab0bcd31062448734987f1b8c3874c3d93f628525eec8590776215c33c852d17b930ee51e8025184f0c9419180228673282c48a406380c608ec09381bd02060184521802b004e000451d8c2714de204c19c825f123a247c45888a7145a24e46168a5302ce0c8461a88f106c614c444c83ed0806231c53b808f05c62192614c317067d0ce611d841505aa01845218001147630a404788c7113223c40b38317082e0ce461cc397186f22c44a14c29902614c461a8c2914a530d61908c3306c5309e093802b004e0c2c6134c33948a28f420083ff014530c64588c2f941a208a616c317185700ac014833e98530c5c20b8339116210544a18417072d309e12f892311563082612c47309a5308e2578c1d1249308650a8822983f12bc60ec8ad12f5302e3d08856980f180c41a496f891e17342a28734925f268c1c9ca1314650e3e505896e80c706f416d8c07071e0e4c093806300c2290c0018001147624bc0b48c0b14be15ec19c88b1133e27fc60a808f118e2264495828718371bac3ff4c1994ae122c2574c158af61a0c24785cc867300ac01489370671302e16d810300c6290c01580290006000451d85c51032042c46e88df1132227449588c9050e023c37587cf181e29bc19c8937127224fc45888a7115a274c4ba899b182a302c52b4c158bee305460bc4810e69305601680291822178c52d85710b4d304e2ba85a6982316142f585e2981f00ac0148339181b208c5e7cbcf1271302e0168027181924be16d80631486000c51d88f111ea226444f88c711ba24bc0478287024e00ac0148339126e22c44e98c0a981b12bc29a84b29817000451d810b1813123c37587cf0e69301e0318061000600040b38285180b23d44f8892e98070c5c1e6833a980324dc5ffca2f13a52ff622c870e97f71b8c3864bf9901e2234306883897ef1e5c3cc806c97eb15d43ff4bd78a3e2f5a5f9c5850bda17825f8c2d305092fbe213850709ba117c4be8a1b12c52fb639387250a5611da5f0c55917c12fae14c877a97d31b943bf875a97cf1b943c3875897cb287c5f1ca2f13bd2f8617d80a297bf14845eec2c101012f6e14983bc97b3274c517891c97af148442a4bd590160ea43204bd38df220325e8c9c9179f288c5074bcd93f627625e5c33b1793086c3944bc782f619025e2c4810ab92f0e3858bc1915627325dfc0eb177b17442d28bbb9766267a5dcca0f01ca229c49c833c976f1db44404bb5914e26542d24bb39162264a5d8c7290e461d041194b8591622e125c8c00f044e2e425d7c66d01012eb61f18b8297571dd43bd82cd0a4202025d4c7dd0fb6028a5d3ca1d12052e964638ba380da226445d4ba18f761cda5cfc89501ca2e76449800e97371bec27b877897331bec37e8022972f03945cac0ed1727003c5c8c06d1126286c45c4b87811e159c5c388c4971f22244404b8d933e2e2e4588b89941a20725c3ca1b13152e164e9873497071ea43d38080970313d4357863e96ff1e445bec3d7108d2dee24984f1088d2de6007808f112e28744634b77918e023a5bac84516e722a45124b718ffe207c4ff8a2f14192dbe21d84370ee52db61bd815296d7120439c4b698226178a5b3c031019a067c0be80910101) (ReplayFast.packedGroup 6 0x34363be87229a171b140a94d098ce6341e23985c29a0b315c5074d0385920202680c7c311d5019603289c699ff08ec1af4cfd989a287a67dc8a71272300a67bca23123d339e49785cc9347284c4d14cd99776173266aca2f133d332e6698862998b00ac0138cc38616097a65bcbff138d30b64e68bdd90ca22ac51a48ad83c2054a000c00114de0ddc4564ba784761cea4d9cba7136522b60008a6f115a29dc01580291042283c453893913920cfc1a18c2d062a1fec1df83d714a629cc4458bdc99271bac475c48b0e6922b60008a6f005600a40138821141a283c50b88b1114e22b4516893911d604cc1a1841118f131d637a880c98d314dc66549bb943626ea467c9c3114b023c45288ce80030da40004c1f902620e260cc3cd073125ee4e98a2f12e500060818001183e25ec01580290bfe296c64a8999133622ac45689cd127e0d0c19f83bf07ae0f0418a87fb14e6294c5eeca45005a00ac0128bdd10ae21640d1877d0a5a020438887ad14cd25ee60c81e1102600b40158029004e20e466f837d14ae293c185825f123e249445388ad127226544bd834309660f5c2af8a730dbe192433985ab14b530660138029026623a44558979005a337c60c4c1f911e22345398a77183e204c0158029004e0f5c1a18c9312720fb41f98415114e294c48f832106ba0d8c1be823b18e9307e4478a7307ae336251dc58d1985095e6688a6680030da452f85f30001000e3fe85a68003040c0018a5f0002095c52d8cdf14ae2044662802d0052009c4c989951162229c4d488e512ea04cc25784b303c212042af85e50bc61b7c34086970ae2192467b4257902200ac01480270b0a2fcc2f18681147622ac474893d026631a453b825708220d0a51dc8110b0a178c240802d004e25e42578cdf14ad095e240802d004e337c60f400194be17cc66a8cb703860fb452f88110206290c0008a3b07e60fd4529810b06420d7446f836306fa227411d8a4f1192095a65bca5f0be6335452f8103196e296c4088cc518f6264a662c02d0052331265bca5f1022040c51e858517e6178c2ab8ce70d7632da67cc4350935339e3408585005a00ac4338a2d1162271c44786bb14e616e42398ce6924f22bc493425784ae023a490ca13124133d662689c684af095c4588a2d024e1a043448cf50bc1095e0158029004e247449b8257081e0d0a67bc62514c533d62c68a6299a300b40158c3e871311cc391400380060e246684cf396e624ea1c4c3ed02ae0da466c83bf0712294c678c321076d33865b9899699a306f40018ce119a133be2458ced8f8633ae371873499d31b8c39c4ce794ce1e443894ce186d23382672c6e30f861cda670ccd919c229dc0ab83bf19c60f045294ce38642100c1db4ce1804e00a409988e3116228b447388a912b2107c0308a43000228ec43388650d1a1a1416c8ca899bf204c016802b004e20e441a837d0e7e293c533830b0dc6097c3878cc1123d33764328cdb971628b266cc02b0052009c099834319922392668c061037a000451d810b11ba226447881670006334266bc2f7014533461b48cd099ab223453b4cd3976628b2668c029004e04cc47288a7127230b2667ccc912ad33364568a171041332e29c88629993288c49c4cc7922e218a662c5a7182615c45318cc38d2e1782660ca23139132fe50b8cbd938a23aa60fc86714ae307c51b4cbb90222fca65cc39310c932de24d84350b7132d623785b8996722a450848ef943623ba658ca1114262562657c8a91422207a656c64919570efc42c4ca9811e05a44638ca7943a23c2652c79117f5328e0328936994322c45168c9f8f86218a64ec3ed1937208464ccc4f10cd319e2e6854310c5049e3e4886280cb22c4031ca2d10cd000e0318003024e040c03284150822319a63ac257149d319e1f6802b0052009c633882114de204c1a1893918ea229c446891f14ee095c1f98a4f14a60df4641c32106b9319e0158029190501960318003024e055c015802900ca29bc6338a73193231d41eb8342993322346498a76992f28b445889f30fdd324e015802907ae0d0c49b8939192624ea64ac02d0052323a649c8b1114e22a45168957144a219420c87e9108d319e0158029111e324c19f8343062a0c5c1df8a5317bb29140128bdc80cb01940018127148a28f4015802918ce29dc20188170812102c52980a3192a29cc1e38c84992b1a94445887f0f721f6c5358ba990421bac4d8ca15179a1cda2e4c47501010196031810302ae049c0018ba914ee06f40328061148600b401580291476319c5378c9514e60f5c1a18937127224ec49f88b1114e22a44568a2d12ae28944cd886510ce106442485c90d1a1a1416c85a7011e19644628a1b13613256015802919260d0c19f83bf07820c541db8a529927223c63ac813005a00a449f88ad133631d4527837d107217fc52d8c8f8ae6169a63ac939114e247c015802704b5319e031812702ae00b40148821141a283c45888a7145a265443385c90d0a169c5318a5b0b0e31d261ac3c71091248e45589229753319c537888d102e291451e888311021a6c35286a714c6028c5d4857b05f229ac1b18c350dd60c545298c2d0ffe24dc51789fe98cf323c40b8a45147a220c44086a50d4e028c17c8363062a319a647c02b0052222c4108a73141e229c49c8c8f14a6)) (q (ReplayFast.packedGroup 6 0x389456486810c9230d418b8a1f1442289445888a71152267c4ab893b139617fc32f86bb106a20e4566836506fe0df42bd833d156a2ae41858dd70842047c2e74e4784361c32722c8450f222b42721cd3d1c322b74720c6491a8938fe4538a211a8938f63758ad49c771df47144c819022320271cc81f0f222dd271bc3bf191938d65ff8a1e9c671f0c4318e318fda38be5168e2d945e27ca70fce1f108938ae67e88489c532dd440f4e27878e2af2712c6a11c472b8470c8add0d0219241eb8e219092387e6508a1e9c3b02c405781131c370dfc0a94e198ce622aa70bc7bb1c2b1bac39a4beb8dfa2faa709c321076938461df877d10ad383e1f687ef0f722202706c0b1015e0d941bb8ab5022617bc0a94e0b9bba2032665c22517f522ae45586a119953826112870e80c722c41f680629c0f336c4314cf199e22af2702c3b71579380e5708e018d02327a6ffc9d7115228cc4314dfd8fca1dca6fdc77d0e1537e65ff89929bef17dc41d4df581d60cfa665cae111562b1434086490d721aec34b8acd1bda2b644088ccb107131ce6398a00999715d43e1837f156a03ac66585a49be728cc6f8ca1313ad37be112833b18aa2ff26f6cde915c137ae0758d479a8e208a6f1c0b1015e0d941b88de293ff26a44ff8a2d0c461ffc43184d50dc21d5c3dc877315a937a63408de786d637966508c2e9bc72ad4089815281f701bc5248113022e03ea6f0c3c10731377e45889ff0ffd377600e801f0dfd36764d08a2314012eee2e68bbb0b452ef605a80af012a2a040398a491b3922ae5628ac90ae61a0432480b5015e1ae45de88ab15b22efc4108a0d141e22c4453899f132a17342d184810892376e2658cd989162b025dfc0b1015e0d941bb8153156922ae35d8c1f15922b1434086490d7622ac5df49cd891633646dd48ab8ae603ac6dd8993133222c4455899f139a204c1be8ab9106a375c2e64dd9844a0d0a6ebc481016a02bc2458ac10e7e132c56884491bab089461f4d67861609725dfc37f15692ef60818ac5159215cc3408649016202bc5df8ad90ba22ef44cf80dd01d622c455a8a0d1acd2efe56286490d02040c56485731baa2efc55a4dd5816202bc0378a49021a0dfc07f81549acf359c0aa4bbd8ae62ef26e9ccd5141937466368dba9b9f02440378dcd81b205fa6e5c5d1199b33344d34dc980de292406780fe9b8f100c1f24dc586161fba6e1c6490c9a2b346e0c69b0db536fe2b985a29b7b1a043dc887e9b6f0df41af4da79a422ff2388c0dd1132369c6db871115b136ee2b985a48e232b5437288990e2136e603684dd1a6e22e26dbcad50dca36d6690870c9b6720945e8870c9b6315cc5b84daf8cc62162388c5f30e222b226d6c821141a22c45168dab8f9a218a6d4c6e50e19369e3bf8ad49b4b13ec3234c43902a310a6d1cd5908b2317a6cfc6ff1019257651c841b115f22bc4ae4d9d88fa12842664d8d8f9a1cd2388c6090bfe2b04562857308b2317c388489995aa1b9410d8899114e27546cf8d9d1b19367e68b8d9f15b136865b98d889b3f08941be8ab8976715d45fa85a7176627fa6cec0b3015e09c411d8ba096e72dcc4e54d71816602bc6b84d179a2e22626cdc48b0e7136663e687369b2f15ec6a6425184a210626cac4570e15364e2fe8ac09b2315fc18f87fe9b1f1df442d47898dca1e2422d870a913322646c6c2251571362e24585d29b131e1c4234d878c122b026c2ca7d148a029407080e91725360e407880c9b03215456e4d7f8bee17b45608459158935f63728d7b8efe1c2a253c4a7025d2e960f380e7025927260078913112f287444b4915974a023a44ccad50dca1dfc3dd89c904361c2c48a8ad9103a283450888b11152274c4fb87370fde07d41578898922b24545608459170b17fc56249398fda2e144f94915816602bc3a28d709133093c4ca893914fa291405980af014a20745068a11116222a44e989f70e6e1cd43f687ef0476109428684a504e20d9448a8899112e22ec4b2800f00da117418d80e30af20cf40cc85a4922b0b5453e89130485227604788c9113a24541214d798ebe1d6c28584dc9aef15cc5644d7581ce0cf2647c0eb191d2e2e5c589d29ae720642f34d7186fa09ea6b7c36b1adb0c5c1e0833a9ad7086c3be8bfa9ad322e40364d6786ca208a6b2c6810db5358e1eb8d3d10913586645882096eb2dd45084d5f903a2b626aec5731ab703ac2d24d5988b21c2a6abcd210e1535561b888209aa70fb41da4b9d98be1c2a44ac8951739354640e8d4f941a22c44cf8d4d891617326a5c7871089352640e80eb1a8f351c50b4a299452351e63085a49a8b0f5c4244d4381d60cf26a0c70b16ea272a69fc8451a7b345c5104c5d88b21c2c62e85a29a7709fc14186250c4605740b284db09ae2e4a69cc3f310d134de50d897c87d310dc28e847c87cf0fa403d83e69a6b161c3204d3397ae13e2698c52908ed34be2f98b3e9a5b18242f98b209a5714a423e4d29816202d456485f30db9349e1b6804b02652ebe3378bae93bf212c50f88b113be27fc3ac861f0ffd33de67b893898ef17bc63b4d258c922162691c36b104134865e8881c9a3f0fb41ae4d199a32296a68ec24706bd346668c8c949a37169c68cc9951a2f229c68aca0f1039344e659881c92f327ec4bc4d1192f222ac687ca151039) (ReplayFast.packedGroup 6 0x15cc324848b133e28bc50f8d44933f267c4e98a2d0ba61cec432810304760fb41f98abd10260c841b14c258c063092744c0b501621b743068ab51d0f356c4cbc99714263a165128d449d071e4422c8e81908a33842d14e7f9426265a73eca1313952f764f283f317b92e665248a81022e2e62739c34b107134a607d86631a51239e50988e69c93392451a4e1d8616107a694cac91ce62b6440880fb0b1a173c324865f0be634a456285dd1c3a223455a8ae109022b741eb80eb06d235145128a131276275c19e831514222032706c7911c1925de50989769cf71b8439a4da5803e03446d24e798ee20ef2739c0fb0cc639ca613c80d14922a046134e77812201bc1908e75864a05f2739cadd0c92358a738c3d70679394e37187911ab13816190880c977f1ee43ba4a118dc238124ffc3ed10c9229e33180fa87231cd40c5c7bb15a903ee2e780b5016202bc03780730c922b340c588a70cfe1b747298e5910a6213c5708ad907222b244ff87c310ca28cc5098a111aaa207c55a8365177e03ec0aa48a78ce6229a737cbcd1349388605a80af1502025426884d308ca1282618cc3113a5387e40c8ac89c2b1b8c3e183938ffe218c1c98a029a7f2ae43a284d0914f229c568818b159a173c05a80b10c922b7436e8791108a289450989d71a7e2b644468e1515c22b242c288110bba38662408cec9a7f229c5688add0c921e4469f4e1595ba2b444468ae10f221a1470f4e0d908a289450989d719d938163e18734914f062c2e780b5016201bc03986491c0a2b7433f86dd1c423854570888d114e2b6455e8e0d1ac230d270ac18b1c0a01bc039867f15ba38842e786491c2a2b646f18e189c2b161440885dd09023852736c7b910c939ae1f6835a9c2b39ac55e8d450642385463a8ad49c2b1f0c5128a1313ae3852735c3f3186a31ec50f4e218b9e02d40c580b11c0a1b7456e86491c422b8444688a715b22af4733cd3d186938865668e050c9238847334c258e7e3092710c3bf15921a147108adc9ccf2b2456686850b9e02d40c580b11c0a1b7456e86491cce39a671f8a3099e30fb41f98cf09ccf217c049809100e201bc43383ed07e62af419083b5076e05fc6e7801d053a1bd44068813112139962248e5687232074342857b141e28445068a23142628bc4d58a330721398e66685cc9cbf0d444064e058316173c05a80b11ca6397c56c8e63109e214c0c58acd0b9e19245708673158a15d440e8a0f142228345118a13145e26ac51983910d0a2b243e1886513ff0fb4048806f07e62af440c8321076e05fc6e780d10bc10e464ff862510ce0c540ab83ed07223812731c18b0b9e3982612c0b5015e3092730c0b501621b7272fc18b0b9e02d40588e589cbb0c2c3fa4e5b946a1fd44fcc9fb13f1396644786dc9caf207468285a29cab12a412f4e5391161b7262cc8150bb9231e2c285dc83172b342e786c903162b2469485e90bea231c562499b9336316419e4e5187e62192727c81510fd231e55a857515b219246a448bb811e231c50e8309117601b26c8c7b91b0b122c6754d178efe36a24ecc7c3091623c667388628317062c56c85ff0c122b043068ab5158a2b342bd864911e22b8434289cd81d62732478c6c903162b642ff85cf101e220c3068ab5158a23c42018abc932b0074010859691e31924464c0eb1b76266c4e2893f06d20f0418b833c83172b342bd86c90b9e01bc039864903161a14341868715c223c4562867f102e21fc44183ed08060dac55e87b914fa02945228821141e28545088a2313f6284c4ca8a0113b225646dd85a31a2e2b44371845908b6114c3ff8d910e6e2b0418e860b001e2ad444d8d8514160f0c464841905aa023a68bc09300e201bc04a87e30f420f9442b4cd995aa1dfc68b8da89897182c5604bf79192023a478c6490ce6358c56e48b9902e21fa3abc81711050e36625881c83172b342bd8a7d014a2914324838d15c20dac4108a0f142228345118a13145e265451089ab140228cc4cf86230c4a218c43385cd0ba20b942a181c3085a030404788c7143a23c445d897f0eae2b143398add108a21240c58bf68eaf36ec2d181890a0e059c26f83910eae1ffa1c6cacd0af601bc039838d117219fc300897d86ee2ad245cc365016202bc3248673158a0ddc55a881d141e28345118a2f132a267c6dd85d101ba040c0a5438d959a15ec3248821141e28345118a2f132a267c2e6838d0ce62b146dd88b90c16336245ccac501d62ad21c6cacd0af62834517899f0ba217345078a23140226ac5108a7d014a29143248add108a212431186250a160efc0c582b90a7610b40ab80c100da22e46718a1b157a224c4be838d001e137c37987fe9a9f353c4114e4d8916392e2e689a51c9327ec4ec8734914f100c4534e438f022112712c01f02f63692711c817110d2f9640b880c914f205c4534bb78efe1c32455cbe50eb5229e5db85cf01260244038806f110e0c841da83b7115605fc6e7801d114e2032455c63302f622ac4064e199ac235126ebc4650e8d2ede429807100de0faa458c7910e1522ae04a8093150229245cc87e2915320542f048a78eda0a722e7ce231c862b644078e19012201c403783eb0b9e2af46718321080618bc0bf8dcf003a1aec0498071101a0ed45db829c8b9f386456e83d71c46390c56c880f1156))) (q (q (ReplayFast.packedGroup 6 0xba60198d3085770ba415d4059805e016202ac02f00a9015e0178056809f029c027404d814e0132028c0a700a1013e01c804e809b00e4026405180720142051ca410145006e00d80a2803300640514017802e028a011ca990045281654a802294072ab401149fb9552008a4f8cab1004527ae5528022938b2a4401149c1950a008a4d7caa1004526ae544802293532a3401149a7953a008a4c4ca810045261e53f8022813302640114097812e008a023c047004501160228022808301040114037806e008a4a9ca3d0045026e04d80228087010c011406d92a601b2007c953001d25464a989509237254c48d408f9382023a450c9c11141260e4e08982917f27c445f48a393e2228a44dca0b11352436505890c91bf282c46f48d79416235a45bca0b116d25fe50e89ea92c328744bf492b943a24aa485ca1d1215253650d894c9253286c49449119436244246dca1b11b523e650988f892bf288c75a4433944610ca4a5ca23135525165118944926b28bc4d441c992be0722064c95f019124ce4af894a91db257c47648d1938a2342461c9c5118523fe4e289ae91fb27144d3451993f61462173c9fb05cd1ffe50487fe91f7281c3ff48f994061ffa47bca050ffd151e4c485468a33261c28c443392c210ca173c93505cd234e49982e6839323fc0e448d191fa0722466c8f90391232e47d81c8833723dc0cd40c991a60322461c8d10191023e466808e917f232c047406d918601b245ec8bd00d9228e45f806c801f228c00748a19142003a44dc89b001d32de3718cb69e1b20447864e0b81ae382a6d2c5951b4938962ca8e24912700ac4494ebb8dc63aea5d2c36917493c0e3dd8c929dfb0e0478141e9815207a2077c02901dd08a60158228821700ec085410980760422121c03d0485124601f849088bf00b422f4bef805a2fba22ec02d08b9118601684608acf02b42b3404f804e013a026c0270099014601380509bef1cfc6fb4d31857a3bf21b0c81106c10aee05982ba99f3011c67c4d2b806a34c25f8c0351a55128602384a0893b011c24e449f808e127a24dc047093511ee01a847a80b3010402c456f816a15ba07cc03101f103f601880fc81ff00c407f431181660c42189c0b3062507c605881f080ab010402a40578082015a153c2a717e12f860238be08237010c08d4477806a11da080c03102010c3e059830e847300cc11c424d808a093223ec03508f911e601a847888ff00d423f4237806608da11ac033046908ce01982329dff00c477f4e998a3a3a621f4c03507d13d1e3a0883a91271b8c37686ef001e08a44498a1b12110aee15d830e9e8b01fc1f54f4389ea18fa7a0c4f50ef13cfe1f68cdc983738bc4324a019446280460d4f3d89ea1dca79dc4a50fd93ce627a855c93cb27ec4f24f2d9e5a208279bc6810dad3cd62f885dc9e67014c0aa493b942624ea798ca0f13c3288c4f04f2f901e2202796ca21141d3cae0eb83b69e531df43f74f279706215a792c29107693c8e0cb8848918b23140474f218f861fd278fc2c105393c762458ed49e37205435088829e330adc19d4f17832e0cf278ac2090769230603689c111813c4e3428f118af61732787c781108d3c362f988389da33b443f64f0b9b563c2667e8e429e0f1b8c5994897912e003a4b3ca0b12cd3c164c68965943a2592781c7450c1e20fa780c77f16693bfe066819f01fd3bf610482369df7014c0a542118422083c1da4ef999fa211a77bc3bf1443288c51088469deb1ee44434ef385e20ef2778c56d0dad20f640887450bee20f2777c29907693bb63408e068bbf200c2ef4eeb8d02218a774c4490e1d37de4088df69dcf204441d4ee588ce1c8a771c78116693b8635588869dbf120476f4ed59daa1cd276fc55f09953b763a088369c5b1e4476949d39c5a274a76dc74510753b663758b349daf15ec5984ed58ff2174a769c7ef1da3211c64489f49d9f11c43914ecd877a0ed40d08baa8f631e843ba47af8f5e01fc3d84e0b81b2382a4b5ca1b12d53b2e71a87369d9301f403d87b29d8f161c33488591a6a2fce31f82cd03422f5c040436183b207745f9435986c220141ac4e498d1e219a65cc7fb1c9221924ebccb913ad3736190880d076a0eec2008dcc9d8b0bd414e4ec38cfa19ec0404ec18cee19e40404ebf8a6a173275ec07d00fe0f9275dc81f18921ce275cc3c7162d2fb65f68eb7806a1c9a62ec6e318b93ad650087fe9d6708b43924cd7808a335a758c37d106d3abe20488809d5b00c401a85be9d5716343204ea986ce3a6a5fac5850bda16f25e1c45917862fd2753c40311013a6e1128e9b19953a9635a8ea38816220a750c6410c86110c27d4e9f8342191274ec31718e7122c3ff8c730e69231650d88c497872f0c5024e9b98aa0cea74cc43709f532de39a8cb70e1536763ff8d9d0b993a5e01880350b813a560478109119627c44704e9386f61d22748c31706753a3e2018362939722244e5499f914e267a746c77d1089267e07d865f133d3a2e18587f69d132af4706c6491869376e05a80af0902376a516c6e31161267e56e8d290b9e1924562899f0ae63a224e5c80f10fd267e69485c5016a02bc54080950c921b244468ae1133e2b045168ad10dc61e447068845090228942658a130892272c3854a2d8e7e134c26884670941267e57087c31a52) (ReplayFast.packedGroup 6 0x3c5e18b8f16a13b1ba43738517172532a618b833d07320e5c07281c11951426e3d0885a9e2f0f2c78b50998a2e2e8a84bc92b050d425621e85510935424e1b88d5501d6283c7dcccc91f7142463d087289aeb0c5c1e58d74a11f16347e0508d9042422e50a8bcd0e7542261e78847055a0e5a843c3fb07f22dda842c0f503613d967b28a1ea1071bb444d5081822620641ae507f99fa219a0dec1bd018205a283ec48b096141ee409880ca0f30b8416b825c98730c5c1e68c35108e145c61c8659031a065c1cc9077867a24ec4a346598cb2228c4db5075832e41ce606833ca0e300644d5506f803227ea61cc317187141962f79064a0db2dcc423506b817215fc2e850698dea1ca2833c7cd16b5419640c811306ba31dc1ac8323064a16e421a8044a0c71d5414350618052009c000812ea0bf11cc395505d90323f0a82dc11302a141662598abea0af24fc65e812ea0ab11cc2dc50539d220f24828c21d1725413e2bf80c10ba1413623685b8a09703941a05047862e0f3445f88c511ea411c61a88470caa195c6b48c3987920ab461c8936a08f0c5c5128a1f127630dc8238398a09303b41a05047862e3fd419e80e502d141162bc80e50b49410e5e688f698cf1a3463350418a861732673c68d19ce049a81fc23b09021cea227c8c5089e2dda81ec45b122940ee0748132a073216442b87ad175d40de22c84ae889f35a42278896a06b1ba43738896830f0d9c1e083f3062e24dc49f8cc9186e3134630895707320e5c4328867083610640e082df0a8a061c18288c516ee22944808d69194e270c0f481690d2203ac2bf8dbb0a26169a819c4490e4d40c637a8724a05f083c14d502d81da03946b488bd112a22dc11e804f04b539963248e64a05715cc5a35029933636ea813c323064a27c2812ccdb10cd408e3718bfca04311642d3501f814e02ac12f501d82ae190280dc4590b461fe45fe501985b20b8c12c50178856257a80ac821141e315c6a385ab1f9a116c6b450138af203946a3444f8aee113c2d150119966251a7e0c8191f81403e2248728a01b15c46ef500b862e0f0474d500988b21c4a803c3e510b130160b48c05050d401649e8bc11995400e3728b40a00317ec5264fff847636627fec5770de223e27fdc6fd051e1dd27fcc5730ba13fde2b988f89feb0c5c1e58ff381da0cf27f8c01b002e01127f7c04b04b93fb63ad850b0ebd3fae05d81689fd324ac5bb4fe78dea1e943944fe58f4236ac56a4fe3844a30347484fe1844a1c4a763c7c31cb932a616f8ca897e7216442a8bf30c813a7e334885910aa0b342c38e971d8e3a7c3d087ab010206840d586450b823f7e2a98e989fbb3f5c1cc4e9f8cd2216442a82cd0b0e3a5c7638e9f035602045eb8645019a3ada74fc2cd0b0e19a474b85bd0b82180c2958479010210dc74f4fdb8dde2de27ecc6eb1bbd3f5e4998a389fab11242d34f7d90223df27e9c36f07930c5c1e4459f867e1fe42cf870e9fa31f0c7284fcf84121ca27e6c5770af222527bec5fb1ef93f2e3e688649f93160c44d4b6990322da27e3c5ed102220d27e2c7bb1b893f0e2c285ef1f83044c2f04fbf8de23ef62c0895e9f7708fc11e8b789f730f0419e4fb78e4e1c8c16582329f6b3e745834fb3861610627d8c11306b90f261e48faf84420cea7d6cbcd146a39427d4c7a11f523b0c42a4fab8b0616040b18b789f531eb437a885705920afc39487750ef211b42aa8d329f4f251c4d68d3b072d3e9649788629f4722bc51c4fa18f7a3e7e3758e4c9f3b0c2c1b384189f37204c41a43938dd61f341c94f99844235a27cbc6eb16a53e563e68b529f2720241ae4f9194463e3e5e78d229f1b1b944af4f8b90263df27c4c8130c0e3df27c3c16517253e1644b88dd02113dde1ac835d05f23dda7c1c53111892b36566801b002e00644d34b899bbe2e227c0c45f001e25a27bfc8db02113df61bf88389ee70c5c3718f729ef70c5c4af4f79901e220a7b5cf6b02cd3dde191824c9eeb257c5184f738ffe25045114f6f862e3dbc4104f71903a3dbe5078f6d8dc6257a7b5cca716ed3da62bd85d09ecf20845068f65989a3d3a511c3c114453d8e14587769ec31acc35a801a9ebf3d4c22085e29ebb0a647664f5b83ae05fa7acc4750e513d5e17a82f904313d5605085530ef6282c14d4f53808e010c2f14f518aae12826ccc6eb1b313d3e1f988669d6b3ad47a6cb5f0f0e2d627a5cb5f1e931eec3ac4eb783ae05f275acb5f155a2d62698c6e30f0e1c2a558c9eb135e2ab6372870a955300cc75b4aa5813a1f92550c5890df6203254ec1db02352a6623284ca80b302bc02c4a958f021e445a94a9194e22b640404a8d8042085427c877a951316fc0d685b8950b045c1ae4a81879a1e4451e8a7f99e6211a53ac043008a0d62532c07d02f929263b98a0b0f6d29064fd820f06b528261048a08947b08946014a2f8b0e13dc277862d08f216e2511c31706ce2876112833a943713dc2234a138e7e20ea505c77305821dea504c2bd0465281e5b786f508ea13e43b9402394c2008a502ca5d1409280e53a8a0293f729c44fd49f194f227c24f5ca6d13d5271652c89c4938329344e049af94d226ba4d5ca51135526a652a89a8934f29944d340a39492028a4c4ca491311261e5238986808300bc0204037947e00da4a9c02512a5)) (q (ReplayFast.packedGroup 6 0x28cc518893b1912251461a8847079e0e5c1cc864d0caa195c3be87910f0209f458088a311822c0c8738b04a11f08148478d3d150e293c55b83cd062e30d41e786550cae2e8c689917d928e28cc1cc913f18a607045bb516781d635545e7cbcf0679423e1028a4f156e0f3418b8867146628c44d18cb31912251461a83cf0732193432a86571602228c47a81bd103e0dc45718ff9211d08165438a4f156e45f45839167040945fe0fb82a9050d081657e8a87149e2adc1e6831710ce28cc518893b134632244a28c35108e0f3c1cb83990c9206343cb87910cb2228c46088bd0c36059446c890f11f20814114889b18060d0421880dd229e2fd409185d515fd45f65278ab722d231e28bbc2a9045145a61e68317146628c449d8c89128a30d442383cf072e0e643cb8791031a228c460865911b2243c30d88f9040a08a419d834106e2453a478c7c9090e23c28a1d143144d423e57f8697211d3ed60fd82289b9715cc6e54007983e3ed487083f306ce001a8b3d04720ef28c463c5047879a0c5c6448945186a211c1e7917707321e5c61cc18d0cb1001e8be9077187245a4003895522cd001e61a8657079e19544608931079a211c3c0864d062e30dc6269047072e44fc0038286987345a48be8c38a2d30c5c8b48c2aa2fb1f0c60d90d2987330e483bca2b115e459a61cc3cd186a30e43429177152641dc54b45198aca14628bdc573079a0c5c61a83cf0cae19544518ba311ea2ddc89f8a331462268c4a28399037a362a8bbc68b0d120f3418b8c35079e185c328865307322e8c4998b77147244fa823c3cd062e30dc6268399227e314c0e09046a2eb0a1c16887e4a20315cc0729100a2db24cc51551658dda23e28b0c81f113e09728a7c16502ba03ba60fc385229e31ec584888f22ea1a0460f85f30c122bfc342916d1601425e63088fa983f1a044478a87156e0c5c1c2916107e60f0460f8b010d121a2c3428aff22ca2bf42ba9177126e332461b8c4d1bbe255c1cb913f10ca081420c8b770f7a0c2484b517795fe0f0418b9177067945e61818418a2eb0c5c1f983c110ce28cc49d91750c1a17fc5718afd1a870da46a1517587820fcc18b8867146624ec4478c1f067a45d406e8aff225e2bf48bbc0eb1efa2b8a60fc365183d45d61e083f3062e219c518894507320e5c51c88af146624ec543833d1d22106c06e80bb055207848b98afd0ae6224c47c5173911e19cc2e185bd0dbe1b64401854d0a4620d4260856ea2e315cc57e516f87820d9c8b38ccf21b545b6331885510b23af416683e50342069c32186db22d715242b74c7b86ce31ea8b4ccc912ae459a8b2c88f0ce644bc65d9165026a1b628b3c3f3221d45964478673225e32ec36c80cb034a03e263dc3f3221e31ec4aa51638dda257a8b0c6630db2215442c915f834e457616683e4a2b72fd42df867122b312dc8abc43508f145562c3865f0b7940860759020919f233c3485153877e3a42883cdf11346441a68bc2251a2d454662d85a6a29f3ed4583914d86d6445a8a5c98b0acd4526351869f1fe1451e6be8cf51b553ed61b383171f690e1e1c38864a28b2f0447b514393f21fb2869c0ad21a5450605880b51a521b6a89fc3f9227b1f2c4324c878f56321a89dc4591af944e680f8225159d44de0d286dea26b115425551318dea1e8401980350e5139868988e60a26700c401a8a5d0ce6170a898c0b1016a173c36f512f8ce644b62c285bca25715d418b80e502ca230a894c67310b1449e01f803b0ba544962ba8a00a247198c34b86d8a243159c0368990a09318a4311816502ba192c5c943cb862e0f2c8244b9f973e35a288fc45b0f263f8288ec36f18d53ed67da90e0a23722fc5bb89bf0d2215d45d184552233192c2d15117903e44565069113989a3f42870c36707e6443c7d18866a07f0d8c81f85e49f6b0fcc888881f154e2b5c7da83c112b2255c4aa893b128a31341e48e91073243841cb511198f62832887c3c11f6544362f886730b0a4152684c5fd1a11442e07585a6a21317f432f858720a93ed61e08fb4a20f122c882c7350ff21732850c32321410f3e1e791038f32211a880c1090ba143fe18f8398847b1bbc11e87369943328450650fd8b7243ee21b90f98a3a11e287bc64121eb427c2e050f3a04e2032878c5731a9943be1f783f116f13f6618b8fd8a01f086c80750d78906435a876c47321d716142f585b8a1d3161c33485bca147428c0f450e791ea24c437a8b9b0ef213bc86e821b068203942ce816911f20224831c20520c541de18b86490c2e2fd41cc80dd20ed439649d833ca1c7183c50950e198a6219410e81c105be2ddc3de9096a1bf147432250dd8e4a1ca439f847699e733cc61a50db86da350a86cc4730b7d435e2be85cca1ab0c1c3cc87eea1a702ac3fa50d19346175a4b9ccd512e5433e0818ff8a19b15cc2e650cb92da124270dc1130bf6386a456c103115943262458b44a18f0db46ba83c9174543161f98f9d87823e72861ceb70c89430661f8b56a17f180c82a50bd8aa213ea852d0a50c7d42ee3948a090ef142e60768dbaa16f1654192880ca16b2d6c3728b54a16715943c187eca1630c8c857c6fd10192f4e1918bd2a15b137c31450ab8212175a854c7cd16b9429e02584aea14b075c32250a3917e241a850c24b06b5427e0cf80cd01f1) (ReplayFast.packedGroup 6 0x5450e8a03240220142fb873f0e8a20e453489ab044a3a6c4e88ccb0efa47bc42b505b8616096274dc365240247b452e83151282482419f4a1d862a00540098011143a416c90589c50e7e1d1453489ab0f223a6a905d21914d2482c8fec88d23f9482e9058805107248642518a1d24370df43a55219a416287490091ed100a202400a801300f2004401990dd0e821df44d5921910720054009801113560f5c185920f14f20d1478d5219911a29e490bc3d7242b0c2c907c7c31da5416e905836524020da45268031005e416a905c5f3240128769008805002a004c0088a1d06ca20ec2fd8dd586d2270250ed201100a00d40178a1d0bee134c41a8dd510754826075837f14993756900880510160d1c36185e0943b48044028a1d127a2f046ea8a5106fa17cc41d4dd590122aa4534920123da297452c84591ba928764048aa914d248048f68a5d100a0c5400a8013002248240758a4d0bf620ec1c089ab07ae2872904c3151ce14806900920b14d148060098011002a483c52e9209138229849008a03062a202401a80330e4e1cfc3a08a59135612c486d83cd24270c844d444b18916012c0758573127a24dc49f897919aa318465e84b11a9a1694693855f0d0219240f092118db620b436b520b8026004400a920f14ba48244e080eb2402280c90583150f22484453fca7f0679415e82b833ea423004400a801324020f5c501520986fe18340098011002a4804501880517f220ec53c832114aa4824003520f901648362ff8eaca4170d940088013002a4804501880506d229345fc860d14f220ec1b38a5124131d04903c9d314d148163428a78a403223c90091ef10b1480e112830b236e256420c51ef80ee01d48f75201911e298400a801300221924339866314ba269c900920514d21b8c00a801300220dfc90189c0a40b29742b98805101200d400a807900664374393873f0f422964536848b0dd61eec72586810d0a29e41a28882a40329843398a5d0ae6004400a80130c92223c4028315101201e401988390c1a18244e08a59240a29a486e87a114da1bac9005205862a11641908a5506d20f048ec52038ae60c54900c8fb18c235728ffc2e5122947f64e98a78a3f703b48fcc45b23ef114c5c951f58efa1e443948a68a3e7377c50f51f18aa619128f7c32107c947b640585ed1d5947ae24d85e6a3d307c436081cf110544b62f4912c9b53089c6d451e78f4a1e8c0404e6f8ba639bc39c497b92f612c28f2c43f0a9612828f1c48d091e2de2681c85710aa1c940d78d028823104409651e187c20f8c76180810a5621528efce9f0cd2216442a83e107c614ac04051dd877a0ed48e9c2c923a5476e5be8b64a3b315cc075899b0b4d475e21a84a0a3ab15ec47c51d383420faa8e8c2c10775473e40283b7077a0afc1f551cd876e0afc1de4e9b87ae3a6a8e5c7ed2393311440f51c783961b5a8e2c2db03fa0a128e1c3d706ce08948db51c18dca1ef438591bf9b8a46f666089f4a28b1b948a28d16a3770f6c0f38420a373211c42283db07b2143c89051b79cfa24ec8dac70d23671fec19d4a2f8b0e455432f909f0c8228bc32251738ce6215442c82cd22e6020429381d18daa1b7c0e881f0a2e7069c0d59172a363100c1da51afa28a1c2a8d6c6e9063223e25c8c21f172146ae2e2873904760d6c1af840b02351e761ee879d108d3cee374831912bd274e3c886e30f8646ac43289d30e6a27546f88c8913ee211c20787ee93a71f0c8d588630dc61e4401f8f3b0a82274c4fb89f51cfa37c46448bfb0e1633446728845108e10948d7896d0922171c8d651af8a2607d44b2889708ba15e48d6c33111f146a601f91a893a71f0c8d588630a823cec01f886513a6071c371879121a61fb4462898b235a1c2c5e08a27108a143c2b351ad8a8214342b351ab8f22469e51891a599122df279dc7c30dc61e448d28863146628d473e89f91e761c2a8d2c48b0f86469c3e1879123561fbc8d28cd1138e2f046268a2710ca103c42351ab807e1f0c371879113ee27d44f98e7d191231345fd870b19a221144238865056a115c0cc89d323532e8c8cf51a78dc61e448698ac713ee27d473e8c890e16394c4228449158619242c285e90b71469601f87c30dc61e443f687ef0aca129438589c7178231345138865108a211c4e9919f03320ac45d149d38f861e4417082d719ca274c3f751a3879a19348d0c33d18b7316c2d2519f8a8246760e38b76a33715f424185d2a333037c18d833c8b9316f42df81af0b91465e3a18053099d2e863758ba08e3b1c7438f852ea32b11bc87551938032006c02151918d12049a8c3c57b230d463e8c485e0a31b0dbc7f1518b806200d42e151898bc6155c67c51878d0a35328c2c68d024d460e22485b8a30312bc5475059815a029c82c517d8d12218a8bdc685167d439e5008c6aa11f15d43125047819603e260fc0dd20e50816339865f169d001e18b8c1f079a001c55b8a4f150e0fcc1029047211e207458390e70c1a17cc3048867227e21946298ae315fe2bec34786850f7a03ac047917b1262289450f893b186e0d048b4d17f072d423e1e68317141e28346598c89189a30d41e788670caa195c5d1917ca08f2a1c5278ab715fa18042ff8ae3160e35548b48a0f208e219a102c205211e2c1c63c90e78b32293c55b83cd062e)))) (q (q (q (ReplayFast.packedGroup 6 0x1eec39b80150022004c53686eb135231345238a3f00ea009439a92a3254200340ff81fd1fda1d7c6ef8d690a7634dc46284dd0366184c30f817f193e338c53c52a1849e4a84952c91304854a8e16f807700260b44170829d10ca46c453c52a1948e00944958ba3238a3fb294dc821143222bc50a8bcd141e33241278701147e00d4012803325361df4394872b0dc21bd43a18a6d14b21e143dd87350e6e121494f929d0486244c485889704520c6c19d529d85c24a7294fc1ff03ea0cea94ec2d508314a6e4108a15179a27e450789e1199200540088013049e291c017802500663cb4501913114da1eec37591cb0fde1d643ad873705fe0c0c18481fd0476090c13883390a0a0dec49688bd138235d48e250918dea424294cc57912bd4a5e371870aa52b11646ac87f90b4d47d600a8013002247d26b2c1e11ac94a4e35280a2a3eb1e043c891f513d61bd453452018d4a4802948c64d10914a3e2ba864d0b493ebe1e98faea51b10141da528b87a60cec157c2af0831032607280c8a51335145015287852e0ef2942c90d04514a0e2a087349c7f38fc4ab528185e21dd293fc297080a0ef293ec64d0d0a41fc6a2527b8fb221b293cc3d7083149de14e83baa0a308848284ff387aa3fca93ac8211962106a939c68d090e173284eca47147e00946df8713213a1c3a938d19b112d49be01a80310bd216142dd526d90ce314c467526b912e467a8f4c3d722cd44ce2cc807700ea19cc899888b1d2e2164401921307ca47a444186db080a101c2a780a2a4d30bd41de499b81d6266c6ae5267802a004c00883bf07ae280c44788589d0b0cf449d8e848fa71f4c462404f92c622cc02780eb08b94996178829ca4c70f74881526188ae143c255525f8aca245292ec8211ba7374c2e9525b806a00c433492598b0e170292bcc570aea169c92ac70712bd494e0088015002628143009132a4a32814756c5ed0b0a3ab2927c015002600442f9860d0c1229844e08a5908b24762926c0150026004450285ff2265492e32a8844a45b0b6c46252278f0e3cb290ec42709b93a6e2ba8e9aa427200c43f51ef8efa21328bbc5e70bd6126a8a8c6e112bd401e028812e9d3703ac8d149b19362207a682c36504e12ee608181131d3528761b8916685bf484c190807700ea0b7c8bb900685bf004400a801322ee454452e92130cc6269c2ba8649243a283c62b85a3199232cc682831512be0b7c2158011002a004c1908a5524262ee450e89fb062a291c51f807700ea00941e08d6f07ca07ec383889714d22374605810914da070c0e28fa6a2ef454452e832114aa484c44591ee85bf454452e8011002a004c9098663134e15d43248a1d13f648745078c570b460c8452a831512be10ac5068cd5244e2864457894519922ee451f8025078235bc16f81fb0e0e29e444a922d12120fb48879177072d34168a88a5d002a004c0088a1d13f6484c1b880eb104a3414924c015002600443248663134e15d42d252478f921a344354191883e064420c5245911621fa921c5371d7d4906286850f1b7d48fe91e841b0326063c6dd523d833206546dd522f874e0a6a909c011002a004c501922f242523c634688f0a4770bfc2af87f6a4731a6c441522fa45e4874507923799123ee61e688469773489c00a8013002228744fd8c6b002a00440098bb91382037c913832114aa0c547dc5235879a3cb25dcd227002a004c0088a1d13f60c8452a8315101600d401883c1246a16fc5dc52358026004400a832114aa0f0450e89fb244e0c543008bb9904a2ee452e52339a7a211a916c80511063c6c340922ca4632e8c0e28b76a45f20248fac035006647d2916c5d114c148ae11383d3067547be53c83c123dd48a61f99212a44f00540098011143a48961b589faa4470a5c3ba52218af62dc22cdc59b12bd454600a80130022484c00a8013002228744fd80350062202c2e0864906d60f044108a0f191221248a88a02a43f211c501521d802a004c0088a1d243320744fd520b844a36ca900c6a7014547be1908a5505bf0fcc00a8013002228744fd836b062a291c51f80251042283c5068a1918ae33244a28c4d115e0cf419d8ff5072e0e64432886718a6106407281f7055e0b7c0e08ca90c2e113a8f6c1e1029545464058035006219cc2e04e9b9ff22982656c37f10752aa637386e9112928760088013002a2874501888f15510bae03b802f006609dc13d82eb061d2aa690088051d3620d400a8011002617ec4e0883723da29744048aa914d217dc1b280eb143a280c52c8459195a45441be8a50a2a3296418a9001844a454274dce9b240247b452e80eb1efa293274dc015002600448008a690e8226ac185920106ce28745018809006601e48f690dd0f4229b43dd86eb0efa3a6c52c8a5d062a01dc03a91ef064229541f283c110b20cf4324893d0b5627e45e687f1094a1cd28f7c015002600448008a690e8226ac1859201143a280c404803300f247b486e87a114da1eec3be899913f21fba8a8c45917fa0cfc3fc9150a00347bc900880506ca0da48008838a3df3a6c52c920123da297422c80110026005450e8a03062a47bc371920b138203ac656870b0efa215442b8649077e266c2d54cad862a273c4e88c6112820cf465685aaa41720142fd9209870220e28f7ce9b0e021d2a74dc0110026) (ReplayFast.packedGroup 6 0x116c229835306360c6444a889b009e0d0c1e983d51179013e03c8a6908a6116c1128a47147e0094075804f205a0acc12f435380f229a41128a47147e009419f8faf01d640b2051c07914d208945238a3f004a11645fe901b1fc21fe43fd86e90dce145c2d38ff31f5e2e7a018d1ab00f21d246ea8015002600448d589fb104a283466a8a15179a27e48fe8a5d00f20b7c03b8035005e00cc3a38031257a028c1ad8271102e206417f830f14f2028404e87c30942046c3fa855f0c16132a051c07914d21b8c008823b04920d5c39b8ce50f7229e4443868103b62ee405186b3153900c650c88af142a2f3403c8a6900ee00c4017803307da487c138823b06a6339453c840314aa0c5c1e09167083629340f08efaa35701e453491fd14ba0b7c00a80130022204c9008a03111e20e430686090be6270452c8a6101d611642b985a713262ffc371848b235633b453c52019baa47f452e920114f201e490352018026004400a83d7102601e4534888d2402295418b924f107e2a045bf8a51144a39f472992caa4030b7c201888106b6220c17c9200a5a337c46725205946a218a8fed20525a2004c00880150b3201e4534924d23fa280a68fc1031a3d4b4640985ff10714b3e2ff888d107148160098011002a27ec902926f0c9219cc6b18a02a40b0054008801313f637544108a0f19124814501807916fe29a2961c6e30e6d4a4e1fb8914a40b0054009801113f637545308821141a335462692c305be00d4018925b0ce6269c2e0857b10064a4c1ae8103153a17448999204a527004400a801324b6269c1f692cd14f2102c899840925254b363428866a587004c00880150b3220745078c8924a718048c5864924a64a22912c3d7253d375600a801300224b0c502922506ca005400980111baa00c40178f890c0e0554367918aa58f08ec67252c38026004400a836506d629c4409836706d2294452692c725864b24965c74513894b1e018802f258e01dc0178033243e09c2964c07914d21b8c16f835d06b6040c089823b14c215cc2458e6ea58f0d4c3068150a58b182426752c386ca0baa960c649257f223c42a52bd80f229a416f835906ba08ec40b8ce514f14aee2b9895ea3db00c401783ed06a647b420e52b98dda1bbc44d52b78c7e4ac62ad8772a55f1f6c3578886a55b0d0c18c824f04514a9e0dc81bb10cd487e176830ea3eb03ac9475131822617d451d4b8f8efa2df2536c4090816028a128c1f10db901e600a8011002647d48988a6d006a00cc3dd80790e561df412882eb171d0946019803500f21cac3be91f5226229b400a80110026094453887bb06fa2e3e4d5830b171e1fba03cc25114e201e41f691f5226229b400a801100261eec3a089ab243e0d941bf882f13820c2c5c787ef0efa493442a885701d60efc9248419115e267290fc01304a229c403c874104ba00448fa881305be0d7c0ec888f107217cc306811a971f004c008801506ce01e41f691f5226229b43dd89f313fa3134457910f1352100c953425d85ee093203cd1f5226229b41288a71006a00cc3dd80790e561df412e8b8f06fa0baa5c7c23b002a004400987bb102626ac126830b05f21fbc4fb8df11b322e3c53c425d8026004400a881305be0d6c1b1836506fe0df408189c113560c2c3f789f711ce097472cc88f1069097600a80130022097402586091389097609780eb249901e68fa913114da005400880130f760944538881305be01e43a0873f13562964185836704ba09341ad836310660dfc41789c10096487c04f81db039a15bc72c521f802a004400989c1020601d408d81f11d5a2974075812f11ca23a462b89f90fea157c90f425d8026004400a836714b2204c16f807500f2028404e856f04ba0d6c1b1883306fe20bc08189c1023607c40258ead14ba03ac09788e518ae487e92486de84bb02740098011002a0d9c18586eb102608ec17c888f243e0dfc4e0804b04ba24745ff8d99110229e290fc81305be0d740818813002220e42f98a610236122c7c48e6f0ae629728fac013002200541288a711406487c53c92b123ea1d0490b89aa9def1b8439b83b51dee275290fd21f07da4aba90fc0150022004c1288a71255a26ac50191f5006a00cc90f87290dea29b495ac7bb25670c2c1eb8ed2a43f4ac4956881305be01dc03c80110e2a1ed4406921f06b60d8c1bf882f1106176c54e521f802a004c03c824d01420be41788887243e1dea958c077006a01e4019872b0e4e1bd43da52af8022004c00a8a0323ea0944538840314aa2df451588af1f3a2944956c37d0e820baa94dcc8912ad487e31b84f88c3f08ec1b14251802a004c008861f13560dbc40d82df006a00bc019830b103e28544fc8bcd243e1df4394872b0dc2200437a874d14da1eec3fa87350e6e157c240823b099609441ad836302860e0a90fc0150026004430f89ab06de207c50a89f9141e3224185929b0fde1eec4f59131243d4a6e00a80130022187c4d5830b06de0f5c40f8a03142a44c44fc929aa34b207c8d28a0ea55709341b152a985be0d6c1b181130705094650c88af141a31345078cc907da219453c840314aa0f041288d6ea54f219453c52a38fde4a8668989f6a53729b43dd87ee8c3f0dac00a8011002620845078a15141a27845e6929b077e0f5c1e983d50782280c8988a6d0dd6)) (q (ReplayFast.packedGroup 6 0x270412786e31baa291c51f8025006a49bc8c58a610bfa29642458ebb0e6a0b8c03a89a724b6280c1eb9199253e090c4898919112e15f48cd896f1a9a071404740758026004400a8a47147e15ec60a8d4d0d021a143438a7917ee44cc19c8a03244a090a01ac015002600443248673251100be03c8a69002a004c00889ab00ea00bc50285ff249a462c50186491a8a28943c891c2805f0054008803100ea0dfc01781870b3200d203ac0150026004411180751381088e00a8013002227ec40e8a151246283c6448cc104a2494c5024075806204741c14035806a165a027c23b02060d8a017c031002a004c008804f134e00bc502920d13f620745078c8924a60e0a017c18714c201e45348015002600444d580311baa01d401789cf13a22f046308941142a2094538837f138208940758d5d0686192493340758062375400a80130022247c4918a15104a29c41bf89c101d62952017c07914d2005400980111356089400a8011002609444e0807914d2061c530857b13561b8c0188dd5148e28fc0128c3f17fa114c4e2807514e2182401780eb0abe29544d089d513ea0c2c4b7825504b21fd47dd8733020a174a03ac07914d200540098011135630fc229845b0dc62ff412889c1030e29842bd8dd5148e28fc012881d141e28545068c57179a33544b7825505be1cdc1118075203236ec5bb864f17450b7e0c38a6100f229a440e8a0d19aa09542bd8015002600444d586e3142a2f344b789f9148e28fc012823f1f762314082898b0ba6159c3998e5c84ab041c12a41c982c60fc40e4407581c203a412d8259024201d412ac6871ff1094603c8a69002a004c00889ab0dc600c46ea837f13f620749058225141e30fc5fe8cc906a5013e03c8a69002a004c00889ab0dc600c46ea82df14ba00d41bf89fb103a482c1128a0f142a33046648a55124630fc5fe804e84470c14111825880eb01e45348a47147e0094182830104aa40f484e4035802a004400989c1030e29844d580311baa01e4534838301d629544ba8075138a182401a40758916116485340359baa00540098011135627040758a5513ea00c41c1818700f229a4185802f0abe1fd43fb87b90f861e4453c8a030d36272a017c075006a00bc00a84d3099620bc2508f51013e094216fc65f1d2d061e0188dd505be16340c38a790d2e206489880150022004c4e08819135601e453483831d5a17cc52e85dd01d6120452a89d519d90d4e52a804f8a2a114c027803306a5295603c8a69044a33046648ccb187e0d0c19f82b907aa3bca0c3c2df030e206400a8013002226ac20186ab1106221c3dc807914d200540098011111a222c4fd8a03103a1e4450a835793f237120c3c2df002a004c00889ab14aa375403c8a6914463324507882514e200540088013062e1b8c1e08ead14ba37bc4e285f7006224f45e68613148e28fc0128357030e29e21abc58d103201e453486e30d5631642f0848106963bd439a42df85be29541e08015002600444d589a705be295403c8a690dc637541ab4cff80963bea1abc07914d20054009801114460c5c7f189371bbe29c42ba925085bf004400a8013134e01e453489ab0dc600c46ea82df07da100c53c822506ae2fec90589cf13a22f045388c611282289c1bf8ead16fa270452e8a0301d60d0c924926686af004c0088015135600c46ea835706fe3ab44e08a5d01d641dc2ba807914d208943718a47004a330462b8cc912be30fc2d283430a2a114c32783d31d8d0d5e0098011002a20644d580311baa27ec1c1881d141e28545068cc118ae33244918c4d10ce1a047e1835714b932461ed865310910b7e008807519fe05fc6488015002600444d5807914d2401416f4c91802201d467f817f002a004c4d380311baa1df416f893f19923184507882514e20dfc75689c114ba03ac2ba928f0b4a4b0450142df802a004c00889ab0062375403c8a6905be089470c837f1d5a270452e80eb19213bce03c8a69148e009428a84531d8f00cc6b44e1990320b7c00992a91de6093267fc81905be004c04e8119255529b608c836294a3093417c9280949b193472b454d8af6406a175c22520021fec5fe4077889a1b9c3874033947e009418d8319112900c66ea8015002600448d589fb00620bac4d58825142a27e45e68a4d00ee00cc52c4077802a004c00891ab13f600c417589ab1baa209450a89f9179a29345068cd523fa29745288a791c3229842b98cff002a004c008830b00f229a401a802f099a133c2af87f71cba1df43bf87b913d601dc53686d1110101de03b8013014215342a488870eee100c14d4e19806a00bc70c85f1099d386603c8a6905be120424b8a6d06b608ec75d4a51802a004c00891ab13f600c417589ab1baa01e45348825142a27e45e68e19006a00bc266855f1d8d293603c8a69006a00bc00a80130022205c40c8a7914c21f0c676848b1cba12044e2855f0999028e17f8418806700c400a8013002246ac4fd91fd14ba375403c8a69005e00cc22c8825141e28646608c57199222bc0518a5104ee09ec17f86e31ab22ff410f8227177203ac19b8a4d23da4b2267fc4811baa01e453482df0ba63aec0818cfea0371a142e84efb890a12ba5dcccc918ae291c51f80250b4e16ac3fe8fcd0a2e3fcc6b4435780f229a45238a3f004a08940518ccb187e) (ReplayFast.packedGroup 6 0xd7a8f3c2990ef1479620282970fba221c4008774a3c30a5c1da82fb0ee90b5e16b913c87a32114424879707a235a28efc805076e0ef40d782bf010144165ff8cd52209470e22585a106860cf415b81f906362e4a8d5c30b103e31143f751938b0a464a8cec6f90e51464e2f685b8a31714b40d780809f9316047e44f6b8c52188c0df818d1ed545ce2ba8b708f371e6c6ca51498cbe44b216cc86518a64a9c16c8b76a26700b40158712a13b1c148d95065903e2f446be503d8b0e47c469a503981aa2a72816cab50032006c00b89c0a037202c401835b06be076408d501989a6479426740fd819e03f27f8c4c31a55371e11d874115a21d14560883310523fc44cf882d00e201cc3a087b710b220a4440807100de371a7f8c77d0dc61ee439b89d519821c2c22c92cf15893f0e05980af04ea20cc1384bb991162ee2008c01123bd3ea600891e09f1f00448a44f8d8022464a643c011190d3d7e00891e69e4f00447934d038022340a2e4c0110b913d76008917297e700445f94f53802240e277dc01120c93bce0088ff09d9b00447d44ec380223d7204cc0110131025e0088096808700440214a75802229d204dc0110135011600880449d8300447a940478022011a6e0c0111ebd33ce0088ec2995700447604bdf80223b325d7c011175d2ec60088bde975b00445d84081802202025d5c01117552e0e0088b82972300445d642559cc2285c65e8a0d19aa283c62b857306d602d40588093012202543058ab501d635743248bb90db609545668681020a2e442e64bb9816a02c46e04a918b3201cc038806f152202540488093159a15ec2e7868106d617143088ab5199a17342e88105172303ac251857b06d6208c6a48a0f0c96193c62b8cc90b4e10946558a7d014a291419e834306320c147c04a69835e068c1dc425180223bcc4d7804717223e3c128860313f629a43be8041177220745078cc119e63e3426642519f1e3bec7c786731f86094442c4fc38022202c3398a691de640042e089c5008e20147c78043131206ac5c180f913d631dc303802313f62e2e5c58f0297233e3c779867314d2202c5c886030c0e20b4800901510b12e460088f8f1de619cc534880b13123f0c42c9019098617040d58b83172140667798746a02b1704802c1ab01f1400629584789fc711e42e04fc39f1e27ec128cef3135e1afc1284f8f80223bcc4d7867314d2202c4c485b9089214ac23c8f8f17062e444f58859111e27ec6908d7c9f1f29a440586730b723bcc22485bd135e1df40d58859252e2f0450a881d111e27ea7c6cef3135e223c361825113f53bce008867314d2202c04d8989190e1eac77989fb217e15bc7c785bd1f1a069436b4f9f8f763e7a7c7cef31df717fc4fd4ef39de63e342fe8efa9f1b004404d8a690f421eac27d8989190e19cc402880b012e3d4c2de819f0356191442c888b0d6d3bee4e2867314d21e844f5881d142a2f3477d8f03225a008a77dc0110ce629a47798989190e06ac35f88589de700443398a690f56026c3d084fb13d620144058043008e179c31f8023134e15ec18a8ead903a280450742518022010c402880b008e179c011867314d21df404d898904a215ec4d386410c7e148427d8b83033e170470ccd2119e509460088701101619cc53489891c3220745078ead17061e9c23c85c10022010c402880b008e179c011881d141a313433981ab033e2164320888b04a13b1e34288629d5b0c547c689ea9c330c5470c89eb1d2f1b945c44e198022202c3398a690efa26245c185fd0b7a16e407b8449138235546f7ca0f19824a5a679c449252d2ee600887010ce629a44058045013201044c48859077e0b345c88b83175a08dc67981ab13522ee42e0918d098609d44d54b91859a202c3d98ec908de16e42e0860501f129a63398a6894e30044402880b14e129a642a888f0022026442d8d6514d2202c404809b13f62e442e08449103a283c50a8cc1179a44b40118dd50ef227ac6be89af08e63c0c4e24dd58a3a13e26b2c2bf245d33ce162830e9773202c2de8b919f1e2e42534c01110aa216c04b8a690d020d4c44786bf13e227ec8aa87c324522e44614886a97230efc18a8a7981ba0dac19e4a718bda3d4a534c80b0c822f54530c1a102f929765198cb32431296615e829a94ab0fb463c4a478a6e467251fc88b10b126de34783f710d50d4e4458854860b116c2298b9086030b8493542eb8ba615042e842df847e406439b425d820e17440dd812c84ab17446b2812c84a327c44d382238d0a327a0c3c011008a010c18a83171352205c7474079843e0c6419f403584ba0d7200ac0eb002900ce6798c028063074c08d402f83a605fa012c6851b55005622c8c5f05d5004e4478609106900460188dd500f229a400a8013002200bc127837d06f627ec4e0881d141e285c62b8cc9197a00d452e80eb00ea00cc19f8011002a004c018802f06fa27ec1bd89c1006a297403c8a691baa093c40e8a0f18ae285c65e8cc901d601d40198ff323d233043718a47147e009410f9015030e2ee4385418780f229a4523802508b6228c4db92570cb900ce075807914d2291c01287fd0b4e116c22c8453006622cc6b4805103ce04ca03ac3d3044e0d0a01ac07914d200540098011006200bc1be89fb103a283466a8a15179a283c6648c8906f6))) (q (q (ReplayFast.packedGroup 6 0x352c56a86fb0942132c3058d49156929361958a118cbe03ea2fcc17b07750cae50880b1016a0cac36b432f8f0e1c32195ca110eca2b644038093012202540398a4d0dea1bdc37c84fb131218fc56685f9159235dc55a832b158a03cc2e0832f1862365a195cab50af61bdc37c89890dea2b543b28ad90c9a0cac19788211a8e283c6448a0106664a42197c0b1015e0d94086814a865719343b28ad90dc203749478d4713260cbc1958dde9aef1d9456c83710122024c04a8807142201cc52686f50dee13ec31f8acd0bf22b242bd876515b21be44c48071053a2b54420880900de20846bb8a0f142a2b145008bcd1b2e17040668317157a0fac1dd4d978dea2b542398d939e062b022fcc091012602544038a1100e6293437a86f709f618fc56686f9131217e455a8d931aee17a45624d938eca0dc456c4d778aea19343b28deb15b12936508876515b2024c048809515a235dc37e86fb1312207405b8a0f18ae33246cb8365149a2b146c98ac90bf22ad4075928f159a37b455e8317079a0cf22fcc807100217e408791ea9b271d9456c881d141e315c6648c890f3a364c0768a7d014a291474083051b8d3a0666086e11161364e2b98a7d014a291403c8dbb0b4e195c32a91f6949b025404980911aee1bf4526876515b220745078a0d19aa28545e686fb1312284440386e10b8203340658d35159a3a04564857b12be0c5c6c98abc9d031bec403880122ed364e40488010dc215ec6c987390b9a08ec342836308062b826c9c48b1b2539162fe926e9bdb201c5e34dc78eca2b6440e8a0f198232926cbcad10dfa01c411b87911b2d36d66648c8907be3c8c1a14d978eca2b6440e8a15179a283c6448cc10df61bf44c480b71422201c3708a7d016602bc05280930122291404a88451b6a1c2c6658227043e11242898ab904e208ec39c8425112a35a432b8653158a2b342e080cd0c8135de568876515b21b8456a88990f0e36d2508c76515b237b45088d769aff30d455e4d778eca2b644038d770b722b146bf8d878126024404a864d0d362b326bbc6810eca2b640498091012a35dc56086a1159220745068cd50d36365c5664d818eca344c56c4d7f9a7a390c56a86f51c8935de3b28ad90126024404a8d7715a21bd456a881d0d3617f45078acd158a32243268e429aef1d9456c8093012202543c8881d141e3224422869b0bfa49345664a118d4228426b8c5751cad35063c88d4094232844526ca4d15a1355e6608e08949b1d9456c84490dc21e446ab4a118eca2b6456484490d021b840498091012a1bd456a87bb0d362b342bd8e4d158211cc5268ac48ecb28443b28d86977b1e0474047658eca2b4437a8ad50f7601cc04a86f709f628444cf88070dc2024c04885ff0be62b145648573177a122c72586bf111a18fc92b8ae09a7f19344224bbd933e02d405885f30db62b243408b858ae639323b2c7011422267c37080b3015e01c469f8b850dfa1d9411b85f70bda35fc5608ac50e161c3c729877d044a2b7455c8855106220b413d4b8595aa22645db4765959234fc3808a1100e61bec5de8ac124de1d946b88add1ca62e126b8c99f257a21523b2c48b0dfa1bec4c480710e0208dc508899f1012201c40086e10126024404a877d0eca1c2c665845915722b147e186070b8208ec84f80cb0e7235c41be835d0c8a2f346e383ed159a28d49668ae0977b1c04508899f0c062ef43a2882d1572332c3be87911b0134fe5088d87142234fc3068ab49a7f01cc4cf8a110e0234fc6bb8ac508b2273c63080eb0b4e15cc2f98ac89aef201c301926f0b8134fe4e78c61142217fc0378d3f15820374562810108b217ec6bb85a69a7f183c3018100942301cc403899f25122b142dc843b217e11e456885bd01ba112473086e1016a02bc50886fd131203cc55a92cb15c248bc64f8a331cfa24ec6f88369240e33b41128d3ea597222456e879125821c2a508d0bf15a2201c4cf9289158a16e42248e6115aa2844570888915ba4b2669892c19782289c5bf4a118f7642fc568877f00e6201c4cf9289158a16e421d8479016a02bc9178dab146628d46f889f91422371469fc4811a7d42fe403899f25122b142dc843b0b7a200437080b50162024c048809500e61bd437c90bf09362b5427d898915821eec06680cb0c8a178c5668ac90af63cdc7265289a5122b4473092bd911e223456e89d315c14aae21d847ca5131be437b898900e6025437a84fb15aa39844cf8807016a02c4049809125122b743c086d7111a1a045708dab1462322442288470c9a0f1c5668abd255305ec3225289911e3982940c9d315a149be21d8478a4d72f045138b7ca4cf17fc3049253158a2b042b9925b891611642e6870b19822682800c43b2001495e3428acca4a72b243509140a4a315ec7ba92cca49f1e0456a524d8c9a2b12924cc4d024d48be05a80b11e6d48a66f3881d141a2ffc6268091012602543428acd01621a0405a86d70cbe2b142b9866315ba1924346868f14fa0294522881d1cae283c2248c571912376c2d288451092065428a82b917462ddc3ec873b05c22192912c37b1571486684f8d34a41b18fc56652078e1e1fec19f520189a2475c26951fd9232090a8f8c7a308d61dcc2ac8446a3db1dfc3ac50f996de43e2197c849144a39fc65988f90b4a0cbc4104035806a) (ReplayFast.packedGroup 6 0x2b421c8c48b0f420e4271ec6e315a21e8471e4e899cc217fc56285f3159215cc3068ab50c122b04740877d016a02c445386db0d023a245688459252e15cc4e78c6122153a265708ac115921e847d08ad49d03229c42a4e45914e216a710c0b1114e02d436b80730bfa161c90c8fe28e2302c445380b51bda1a0436b8ae104d21c4456286011a6a2ad40ab8d55141e28344a28c4d1c421e8484d83bf1c8a1ee4430877504fa0eac1cd8abc9c8b2b841348093012a394455e83ab1c4b1f943ba4e218b0e18fc037809500e63a6427d85c11733007c07c47119bda1a04570871115aa1ef45cc877d10a2207456a8a0f141a278462688651ca20fb46788abd1cee0ed4701c27d1b271bac3ad4b9995aa02c445380b50dae09a442d83bf103a283c50a8c5719922f341b585cf156a17d43058d9315911c463888ae0949b1f0c66e4711914e426c1df87a10e9e1c0405880b50d021b5c420826914fa02941b5881f141e285450c8c57199227e45e688af0b9e2ad42fa860b15922b04347868d0e221d941fa8b77118a2fdc4bf890106722934210830b09161cd439d86ef0485293620a81e90fde019c034879e8ecb29f40528419083648fc18190a28e231a343478a7d014a21843e5841b247e428a266c0b50162133436b45cf81d6365c8078342899b1a5c9148ac886570a644c44269949a2b443b28ad90e222b145cc881d141a31345078cc1099a09a41958add114e1b842f88ac11ab21df41a985ce97331334134876515b22e643508ded9bce2b826cbc37122ce000e075800297330cac56e88a7016a02c436b44cd8d0209a45268ad10eca2b643888ac5100e20043708095103a283c66084cd15822ff45cc8d058882126a5ccc5e70bba2e6444c44cd84d20cac56e88a70be248ba134ca4d15a21d9456c8711158a1b8453e80a5148a2b242b9881d141e28545068cc118ae25e45e68cd512de09a45608bfd1ab211642458d4d056e36fc2d387350e72174c930819705c648c2134c09518222934568876515b21c445628ac9103a283466a8a0f198215cc03992ab06562b744538807016a02bc0498091099a132c13481030ba21a0466c86fd1a0a1bec4c48acd01a21902682c711158a15cc2e8868106562b7445380b501621534570888b0db5304622084a084d31d9456c836b159209a4608832b15ba2934453877d10b60efc568876515b21c44562881d143222bc5078cc90ae6202440086e114fa02945228d051b020d0c22d84531e7603b4072889b06c622f41f68d7785661062682ca4d15a21d9456c8711158a20745078c570ae61c242d380eb0c162ad2608ca4d15a21d9456c881d143222bc5078c571982202440086e10e162fec1b18a4d15a2226437e86fb131202dc56483ed0e222b145268ad114fa0294522923f060909a63708a4d15a21d9456c8711158a207450a8bcd143222bc5078c5719820cac56e88a71012200453e80a50126291411d82130e6e0934134835d19b20fb437d8989247e02dc6088bfb060a1c2a608c77d0fd2216c1df84188e231d9456c8a4d15a20cac56e88a71012201c40086e1016a02bc0398711089210ec9378d770b7a037468286fd1312032c0798ab506e2207c5078cc119921c2c387877d044a216c55c83bf067a0c5c55e8d9709a23044564922915c2100c6e3c36304d20d726cbca4d15a2201c1958add114e35dc2de87110876341437e89890dc21d9456c844901e62ad41b8881f141e33043878225157201c411b807324de02cc0578481096e3aec11d82749a0b2b546bb8073149a1c44937844915a202d40578d0509a212043dd877f196d34166cb8ac915aa201c1958add149a229c6bb85bd00e61c44937843b0892200425b8c11019634144c44d9795aa1c4421d8449149a365c37f8d05841a084c5268ad10eca2b6405980af0e9234148324d979aee17140398a4d0e2238849374d81903a2f443874d7780e6293472287119aee2934568876515b2201c1958add114e16e42e08711103a28545e680710dfa1bec4c4823701e6032c40488010dc202cc05785fd0bd22b04564848b0e7208ec13a838306bd35de526832b15ba229c40385b90eca17f43a34a4d812a1bd437b8ad506562b743b28ad9016a02bc6c08a331aee19245268dc7159212845c58ac1099a1c646cb88549b8f17146c08a331b8d35de6c08a331aee371e6948ac90df21bdc4c486f515aa0cac56e8807100202546e3888b15c236ac340922f0be2045c8f54dc7a282494c7014d978eca2b6403980950dea1bdc27d8ad506562b7440380930122222c5708dab24521a0434286c9241935de37b80950b8a128437a8a4d0eca2b6456a80b5015e20745078a1518ae2f347818ac1099a11242398dbf158929361958add114e1b843b28ad9103a28545e686f515aa1eec39a84810e2a1be437b898906562b74403880110aa293455c87431582122c56481170bc61afc2f34a4d86562b7438a885b077e1b843b28ad91b02207450a8bcd0dea2b543dd873704761cd44ac86f90dee262405b8809100229f40528a45047a08fc1858375084210640dc83ed23c60d8c08b8ac88b9f327c570432b8eca2b6469e8a4d0df21bdc4c4832b0b9e03ec03980950dea38947444a4d8eca2b641958d29149a2b14324857315a201cc72b845915824aac05a80af0b8a025440e8a0f1912)) (q (ReplayFast.packedGroup 6 0x195432b86490ae617142cc80b5016202945228cc31bd6022c0468c6719422b8434d86d71bda184403688c1174622f44b4894f116a02f470e8417083138765068cd5194228544fc884324861fca20bc31707f902f625188210616014420b8f2d0f2202f220bc4171042285c65e8e0f81d604ca6f5c53f02122b7455a8821143222bc50b8cbd141a335450a89f910360244049809501f6193456686550cae19242b985c50b3202d405880a5148a343434d86d70c22128c6f68ba3116a37ac08381e50ba204c40e38e1d00a137b61ec87991e5937ae0488093012a2b3434d810915ba29f4052898d16ee159c18187f5102e1ee417288871a9f10642018e269a1b206c084889099c303ac1a140bd8ff628545e68a0f18ae15cc53e8a450e6a1cdc24681ff08be226c05e85a699b3041c34785d09987042456e91e9156932862a2904098cf33546268c66978f16545e34c2f94fa02948c28b7712fb0fd489e40fb956a25f407d8ae1111a26d66aa8ad881f725f407d8ac1136a207456c873f17774af456849b58a7e15cc05a80af103a2b644cf8609245e134c268844909022eea07dc97d0122024c04a80fb159a14fc2b98ab502122b742cc8269094620747418ad915a2267c4da8899185e21145128e7f1ab931be0258373198530be13480730efa1e0456a872308ee164c27b8e010c7d26d64cf882d245e27624bec53f156a283c2e7cc571ab903ee55a810915ba03ec570888d15b20ddc2e748a7903a1a1465040fb821214fc058861301f602d42e280950122217c35b86d70d0a224429f85730c122764560453f956a042456e80b50162024c0488095159234a429f8ad90be61b5c34b8711159922665198a311cfe32242d188450ecb112468647118c9a03ac6a2865b99c24a3a29fcab512fa34a4564810915ba29f405a80b1014a024c0488a45012a196c2f886d70d021a8434b8ae1159a19342ba88211a8e283c50680e918ae32244a58c4d0b464a44422908f0c46218c43385070a7d196e5608ab512fa042456e8821141e33246448c5714fa029452283d71b2e35145be84550cae470a2e7c5750c9a37aa29fc2b9037e14fc8ff44e38efa04247968adc8723163440c880c84ab14dc2a287ec821309a405a80b1114e0954447888b15b237b457086810dae042456485f50bd22ad45628d55141e283462b8cc9189a0e44568871109c621443d08ad50f7a219467888191cee373c40644e389c6216a28cc7bd1ca1138e1bb8269077e173a1c8c255111e2b6444580b1114e02d46f686810dae042456485f5156a35545078c57198217c456085e9158a11641c88e45077e365a1c8c77d1c1d042605888a7016a09544478ad9111637b434086d715c2024c04880950d0a2b343888ad1103a283c6608cd902122b1430085870c7e13dc710410984aa02c445380b5111e2b644458ded0d021b5c0488093012a2b843428acd0e222b4440e8a19115e283466a8a0f18ae1a343478a7d014a29142b983911c8a0efc1b584e3023a182c3b28ac107ea116479d8b7717ee169c46f80e5021249c2271c255111e2b6404a80930122222c6f68ae10d0a2b3438883911c8a02c445380b50d021b5c568881d06d60efc2cc8a17197a283c6648c570b8a29f40528a45156a18448cc80eb1b2e128c1a184e306090e4612a888f15b2222c6f68ae10122024c04a8685159a1c44568877d103a283c6608bfb04aa223c56c80b1114e02d44458ded0d021b5c5708091012602543428acd0e222b443be83910c162ad41bb84a30ae620745078a17197a315c53e80a5148a03ac2d3870725760c6c182833109c7353c5d2439195b220745078cc11c1e2b0212ec4f70c7d095645380b50162398436d86811d020e4456c825515c209741b28377156a17d4305860115922b04562881d0efa02c40578a0f141a330462b8c4d19aa3fe4081814b01ba4a547f28ad084bb0e4456c8e810efa39842718ad104ba2b242fa85e90be22ad45628ac11046283c6608c5701d64a52271c39115b209545708e81016a02c445386db0d021e846d68ad484bb0e4456c8ad1016a02c445386db04aa025404885c50d6e21641df861315c23a043be86811cc230bc71e8ac50c0217f42c38ab51582208c5078a15142e33046648cbd236a466466a90d7189a1df44208a7d014a291444c821f044e1d3c44b889b130249242718519067a1ff4431825d18dd14664da8ac5014a291406e80e70b8222f432d84490a3138f61c88ad9104615cc05a80b1114e1b6c3408e6119aa174442c83bf1d021df45078cc11a9e383e3718d589a9f285c65e8a0f1992315c2b98a7d014a2914560860b156a04140758d5d0b4e0d0c03c8453060a089444b8193116a01440994bb99c1e1062548c30b0841095674092530122024c04a88a717722b342bd8391016a02c436d86811cc2095456887a115aa1bac3dd8e4d158217f43058a91158909561c88ad924a602440498095114e2ee4566857b016a02c436d86811cc2095430085fd156a2b041bb8d4e84ab1b8c9298091012602544538bb9159a15ec740877d016a02c436d86811cc22b1412a860b24b62b0212acac507222b6492988a7016a02c436d86a11cc22ad4308837704aa208a1c8ce810efa02d405888a70db61a0473085f30bfe18245648ac5158215cc7448e3d1a9a26945e6839124ce) (ReplayFast.packedGroup 6 0x46a048c58d185d01ce3ca8d6880e31ef460d8dc480df042456e806f158a0cac0388ac100e62b644468c2525022b82039c06f158a01c456085fd016602c405a86d700e602540488ae1099a1adc2c2905515a204244e98adc80e702c405980b500de2b140388ac10bfa1b5c3408093012202544e6869b159a0dac2bd80730902398a052c77d179101ce195836b016202cc05a806f158a01c456085fd0dae1a6c439810904d202bc04a807309962a64224847309f22b44524906515a901c60848add03162af41e38a7d15b20dac0528ae11042138c7968a0f199201c2052ca7d15b20dac0848add03162af41e3806f158a029452283f3156a26245644ab580de2b140c58abd14fa2b641b580b3016a02c42f486d70d023d9a508c193083501c653e8ad906d6042456e8a1103162af41e380b300de2b1413480b501621e043c88ad515a201c436b8ab50e52086c7484ab584d216b42368c2680e30cac0378ac504d2024c038809510e61a6c3ba8a071f9e0a6a53ec18b157a0cac4468ae107e602c405980b500de2b142ff86d70d0228444338a39115e29f47ce8ab894fb0cac0378ac50bfe0df47a38bba942328444098ad89423387c1b5810915ba062c55e881715c20fcc1e3806f158a02945228989a452180493a8f2d10422ad40f38a0f141a28646448c4d115e30d496684190a2e0acc32c418b83162b84508832b03162b844468ad9103a283c644840302122b740378ac50b0e162c2c489891b9e202c1db83bd077e0a649278846831702c405980b500de2b1453e8ad90bfe1b5c340818b19062b2443191071465320e0378ac50b0a09a46174a7d8656217c686418b94fa062a617c8191c0929f60378ac50f7229f43e18ae114230c8450849cd80de2b1456485e9139929f604a80730b0e162c2c484f917d62622508c26917c90cae05a80b101661b6c195869b15c201bc5628e610bfe37a456c432b80de2b1473085e9159202440498095159a15ec05a80b101661b6c2ff8ad90bfa2b043408d50816701bc5088ac480df042456e80b300de17d43058ac9158215cc6178a0f1912267c62b8b670655267e1ed865710910cae61780b300de17d4564857306562b844cf8a7d190530be6178d5e94fb29f40528a0d189a319c4be88c4990730bc56c810915ba02945228d6907b220745078c892205312e457842096cf195422a85a280df0cac5708c2f15b204240598599016a02c4057807100de48a45648d290dae1a045b38867022605341f58eff19e12d9e1958ae1185e2b649148ac91bc6245a4cfc32b15c20fdc0598c2f15b2267c4338a33134632cc5b34c2f816618342cc837f016202bc037815502a6032c07f4b6796ce2b242fa8de3103d2d9e1958ae1016615cc9148d4d1895267e1958ae10166024c04880950d1e1a2c5648d29159a17d426648bb860622ea20bc79906121fba195c32b02122b740598d7f111a2b64058899f0c9202d46c386d70c162b0440e8a0d19aa28545e68979141e315c326857310be29f4522848b1a9a174c0e28c2f0e6a2d9c37786ed0b4e12ac05c8537001e105a5b3c48b103a28545068cd50ae6174c0818a0f143222bc4fc8cc916cd30be53e80a519421f1c6614b678122024c04a864d159a361c32a86570c9229f40528a45102e2d9c55c830b06ea30bc44387b90fde210c8e14c2f87da353a5b3c817016202bc1bd814b16ce100c6414b678b3201c40398b671b9219024cfc0b31afe30bc1958573111a2b6440e8a0f1912267a6bfcac90bea2732617c32b111a2b644dac5731cad267e195888d15b202cc224899f139a26d440e49cd816a02c45648d290d421b5a4daca0d19aa283c62b80b1015e376c6dd85d301ba040c0a6499f8656223456c80b302122b7453e80b1015e029452285f50c1620745648ac1141e2854506848b08aa112c62b8bcd19aa17342e985a50206071405c80dd02960d944cf896f0e723eec912499f903a283c62b8a7d014a291437788491bda225491e8d68865702cc0848add016202bc73092530c1a182c2b98ad915820cac72b881d089211645078a0d15a2315c6448cd50b4a037424585d30206052c1348e8d0a7f1c8c394826f0e990cae0848add016a02c46e140b3956a30bc4da832b15c202cc730853f0ae62ad40848add016a02c44cf86090db62b043408d87139930be0848add01660cac5708a0f191230bc34080b501621b6c32488171afd30be5078c8906562b84059810915ba02d40588817185e1b6c3248d7f9106100c6bf4c2f929632241958ae102122b740498091012a1a6c6c38acd211e4a440ab83bf19c635fa600c3ed1cd90cae0848add0a7e02cc2b98ab5016a02c40528a4506562b6440e8a0f141a32246268cd519b20ddc6f68c9f0d021b6c324884510921e5c1ed8ba3185d0cae29f80b31cc215cc05a80b1133e182436d8ac10d02276207dc20f077902f62c9880c8167042456e8ab5017a2b644468ae106d2204c0488093012a03ec3268acd0f86274c3f28ad101662ae45708269000e4acc55e877d0f020c8456a880d0eea16542c9832a8167204c29f8ab502122b7405980af06fa1d047a3827b04f2182410d823b1582122c07583d70e7630041a140bd956a0ddc05e4cc3914a105e4e18692817b14fc0848add156a208450c88af141a335440d80910126025407d864d159a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202978c88b25df19cc974c85910aa0f8c64347b1900e1ec252ac5851eb62cfc6918a0d189a28544fc8a0f13c232242c585890046161c59e8b4714aa2d046d587bd10ca4ba413e8209051a4bc49778b44a5e3390c3c086150eb94bbe92785850b0e2cf46d586890d161ef45638a9714be3d640c283e310b61df43f7875d05ae0c24975c4d712293d664038081190e3d62974c3ed0b0a161c2c585890046202c4018807076a0ef41df81a102fe074c7878b45190e4b8c23a8729040e0d8a52ac585168e161c6918a0d189a162c2c4880b100e29540118299076a0ef49798bde9eb7348c5068c4d142a27e450789e1070a16142c58589004607cc2c38b3d158e2a5c405870125d23d6c5a392eb25e22d0497787b910ca0fb41de92f3834205fc552c09f15494bc6372877f1b561ef43ad868b0d121fbc1698b7712560a9a977c80717d61dd45c882cd0a421eda975c585168e202c52a83b49eb71614974880b25d62d142c3858b1006100c1da83bd07c63d6c976c88b11054bae9748d23141e32243c88847077e3592974c5850b1616240118299168209f46918a0f13c22fa42c2858b0b12008c14c87bb16814b9e3728d890f0e22aa6bbc331108d0ae615c8d76855f0ad415752e586462032971c17f010207541f092e1851a0ed2627cc4f1ca1462e0798a4480df01bc8c551df80de477a008c06f00213ea60378fa89f1f01bc7c74f8d80de3e32643c06f190d3d7e0378f5e9e4f01bc7934d0380de340a2e4c06f0b913d760378f5c97e701bc5f94f5380de3d4a74fc06f1d3d3b360378ecc9d8701bc761401980de006200bc06f002d006e037801a9ec301bc7b04cf380de33ca655c06f19552f7e0378bde975f01bc5d74bb180de2ec202ac06f00a9015e037805697c301bc5f0408180de02025d5c06f17552e0e0378b82972301bc5c852df844e2fec15c833a8cd72d3c9668b648ccf01bc335866701014b7618b8b88a5b722f40ac8bf6865f1b9419752d9859208da92bc5850642205463886a10bd2045c08c88870bba15647f2925705ea4b5e1de92d5834205fa7d8c37b1f614b4e1b49198a59f1bdc37c89faa0df01bc00d906ea57b01bc95e86b50d66005a965c89717460c646f552bd80de1ad435980191ec227ea95dc8811d020d8a94ac80110064892944c6d90dba14942b740e3931626344c788c517460904071889aa50301bc5c18774a4e301bc1f183e1074a02045d784ef0c8541c6037801b20e1499e2aa92618b1a191c4c4863f24b7068c8005257880a0ed417a88869e5707747954c3d8be630f2929c5bd0b8217f423c524f80de19c433a8080a49b21ac6f992c2a4871de43b982f5053548c60378019002e006c4d4522f8ee61ddc37e922985e60a6a912c06f08e641543918727151214b41658080a4331c8c39584d30df2014c119520d8aa210f427c520b804213cc14e520780de13bc040866502da1902901c11706c547fe00f811aa3ef1b6436d85f10add40060e99000a3e306940f851e383ba478a8f6c459095547a61488774a3cf125c2ee51e383aa19028e1c3c7252147061ec83090831213650c88af141e32241ed8a11109946c68e289291ad1468e5128e7f1b7d467e0ec80daa2ef0e0479951678ade1b528a0c0c502cd44f613e875aa263394467e8fb8a25f12046c651038be61772880c459196d435e16483b4a17f3d947dc506388b241262458cb6a087147c27d5041a3e62112817cb15044a2be2807c6470c7e068c0be500b8f222c52800c0d102f93a6e03788831d3621fa7f2c06f002e3e327f1c29307693f3e8218e169f8709241ad4fbb83560faa7d7c37d077a083c1264f2388123c8a7b3c6b31eab1f6c43f4f238fba220277dc2fb0fc53bce03780190036005c5014ea98efa1dcc54a4e9b83b22f82744c449099d3a0e59f8aff07ae1e447544e8185f2343273bc1190bc134360378d0c9ce3011402183629c7b1dfc8e04da98aea38f2272c6fb09c91e2e3c58da89b8320046e04a85864a2a123f0c06f033e02023efc7df01421f82736c5752091398e07591009cc30d9c901430580560c12722c03f23c538f618b91a29c4f00f47dd44e589ca47c2710c3171d35387e1b7920a951b20245464e1d8dca47b26f7c367201537ae1b38fae9bc7161477d4ddb8ab63d526c6c6eb1b1937064038dc0948f02b45234dcf807e467a542c8191509372637e91e69b87203c9674d87903244c26bfc5e9225d359619091b0855b0ab48314d5f85e240ba6a7c719200134a610a8d6494b3082452c4a8186ce2a02018c0d10061335e0378cd69a1b00647794cf184661ca2476c8ed1339320e409837f21c531f610d84490e55317641283bf141e33247484c438dda2e4a613c4390b0a11da612c3271019306e40a85851019305e06f833e97934a843f64bbb902e0c84201835a95c3007407c4add809631f46fa4ad99746291a56ac3cd14fd2b461238270959320845078cc91ce12b16303838115792b061908c74957b204c41d4ab98ae63a0a55ac57318b929f660b84ca948b18142de49cd85321dd24e4c3bf246526262c68c429223091c1ad44e3998233248da44cd86f609ea254c74509a50cae488824284d3252c311418b8dd207d438641099392090a05ac7d910ca0b8496140b39bde2072058ce2b10c902be2548132812b0fdc433409386fe) (ReplayFast.packedGroup 6 0x130c26086d6a76b4c5c050809f0042007423e83e900fa05f420693b38d5e190a9d7c681275d4ec65a98b3f164a122c6c653afa75e409467acb5b16aa2d847e58cf51a614ebe5b18b65103a2f4475a53ab9f2a21929c7cf97271e3e546c09066a71f21945198e7d19661c3c9c6c81d16a94c5e1939317271e161c9c686f920f54e3634c8327262e4e3c2c3903d074a05cc1d880210c7e139c23c80810e8a4e340508311059d4e3e98b93ab0e7e1a649c753ad8e762c9c2458b40a757100c010847d07d211ec29184b70d324e9a9d4ca5516a53e5e3718f96a71b083483d5317864e4e3437c871f262e40f423983b125fa086298bc699271a100c9c784c3096e130498b93a79b924e463ef855ca71f4e3c201802108ee4e4428e8dc90fbd4e3e37c8090a71b100c010938f207a4e34273863b0a9211e42619317a62e1b529d2c8190bb94e369c7903d074a216c0b983b10b0e100c2248dc90c7e1a043a3846f01024e74340874904560b3c17f938d103a283c5068cc12747313464f8eb4a743219c67a870aa71f1a6420183e9004237243ef938ea73f1a6431f539d96ca2d748a38b56a7372ccc59d914716694e6659f8d7d16814e5e32183a510b54e562458fcea7270dac40f8a19115e4ce29c8c02108ee1474291849d0ab94e3e31f858708fa11ec29184b70ab94e365ad8b5516c20f5c3dd8e2ca62f139c1938021003a4e2c32083b1074a05cc42d8891104e1cfc3a2880d041a4c5a9c5c58708fa1cfc97b8890a7131a740e786d6897f12fc2918476a70f16bc82a538586ca0d7a9c0c01b002e01040d481ad2702283c6448e40a7033f94410836502964e029c1ca05143a40b29c0cd5520594dfe4e989aea6fb14b43b9537b83b2074c1de537982aa3d1c02c425b844a0d9c12d4c3198624b0a12ec59304b94dde3ad937593c227529b9c8070bc617842ab8d048fa308fc3e88736a663006499853718a4614a436f4fcf8dd63f3a9b7c587207a3a64322536d8c022bda60fcc1f0b813d4e33485871ea621543d08c87034206ac81e86451d3217029b5c36b1ac22dfa9b4c09d013e1f8a9b3c31f1bbd4d961168bec929f253c1fe4f8782ba3e1a9b1c3751f654d860868382a14706e4851535f88161a9c443535d8f024aca9adc11107054d6668b877f237d3cae0eb8321077a3cac15f829ca6af4a6c7ce5355808a0d8a8b6c3cd1f7245b41cc53538646025a9a8c0dd22594d3e08985f50bbe3c6c727840b17c14d361e68f0ea3cf17ac8f3534b84920d8a9a4c4090816006a9a3c5bf151203e29a2c24906b14d0e35f86bb0b714d063529244a67f493c2de931d01f14cee99686b526753d8600d84991ec14cf6205811506c54cee99686b3002d29b62058a6c9cdb112c736533987ae106a99bc37b00b20532999d32f26654cd636f869f0add4cce0ee855b05f64cc600b801b13e14cbe2ad81dd05f6006281dc1e720754cb608b85910bcd4cae48688bca65313dc921513da27a0ed2993c30b1da54c960d381f0a647006c00b801900450b0e324901c84f31df4818427784f209dc161830ea6431f6c443531f810211d42dc531d80fa06942b786d6997f0de40258825197e04ba98dd24f0b793d867b0858f0bcd4c6624b85dea40f100c44351358d3a481a3eac5731b391f4e3ea87d29ba7490489a45e58ae6374c40e45df8bbe179298bc0a1013e02040bf84f506221ebc1675099a132190298ac5871a6a426631f817309de020216cc3d712b22894519927908362df46a282b305b2064c84c53138832333c19d531186fe0df402a530f902217b44634f2587c23c9251fc673147d4c364458f1aa6171d14301930986fa20ea983c37715e14c1680d82470089315668b8c5514794c0e15f829ea60307b4205811103bd3dbe116872694ab1f346ff8d988b5f16142d78b450b0e2cf452a8b110b16162401181f3158e2a5c52f83c706d6207c5078a1514323224664894513f22f34457884710920f3c78787910f2e194c59f88bd1182228c6b4890d067224c44838f6f07de0fc446285310f8a1284980824f06163974210855f0ac607a4590811d0bfa11cc02a84caa60307cc1148c029edf1064181830b0fd2090c14387370ff60e5a7acc29500313ab6339835298bb078420d4c0d86d630346b745af8b0a16bc59f8a55162215c41b58f6e8b5f161452a8b110b16162401185af045a2bfc1b7821b045e33cc2b88ead18ba216a756c317045a2bfc1b787a121ce2d022d7c58514aa2c442b883171eb216bc3d08ead168116be403885b0b5e1ca27acc58514aa2c442b88f590f422d04808c6eb25b93d662c2880714aa2c447ac81af06d60efc18b858b0b12008c40587290e4a11cc980821904fa40441a98b46a0230fcc40f9011072d3d662c2858b0b12008c4058807190e3d643948725057e11cc10c930190364bf6123874ca5f7321c42d52f187fe006252ac5851a46283c64492f1168a2e3c52a4f5b8fc6221a52ac5870b1616142c4802306d6348c5078c89199228544918a19115e3d6c59f8a5525e22d1497d88070e5211d497e8b4125ff1e045be52fd85321dd46e487db09f14bee59e8ac714be086c1168aff24c62df418583d71a8a1e5c12f841908420d0c32988a3037204a448381e8a5e329542c28f5b25e22cfa97cc8070e5211d42d792f790b64bd61f192f387c2)) (q (ReplayFast.packedGroup 6 0x32cc1b282d8a69b2c645ad934d16c151265af8b2d17162d1aa19c5732865511e5078a0d1912313443393dd963a4f745b24fa18ae63e82a22cb1916c6510e63d8b06a883001c58d543f8a3a10dc23b543d96ca2d8457a943b86e231429c4c5e127124e92a16cb5d16c220746248ba0a843283c5068c89189a219458e93dda69a2d7a9d0d42517a21c5c86183ed2742103405093f91d3250b434093dd10aa216c32283bf0342055c9da817d064a0e4474986bf21d250844338a33146232cc4a28d2328472c6418b8398a7bb50949d0840d01423a6486193f905da0bcc5e8871f27ba11b423a80990c8a05c4a11543981ea508e1f382cf01014f76a16868127422f441f694230e821cfc34b93dd286f2c6c0038b64a7bb4f74a188867286a28cc2b989a30b9a122c0038b0ca86b001c58853dd966a2c3c9ee8b3aa8671e045a0543196be2cb45a3848b0ae61bac3dd8e4aa84750b434093a107da50c4a109025284550c634b942ca85f32cc16c542da84a4e8420680a11d32430c9fc863ea8572d8c5ad8b29168641867e5848b1be63632525d061149550a63c08b16a84f1e045af53a197a21c5c86193a10b0e1a6c40b92c0a7431a6c9d05425813e3a649ec4de1862e3782a11cb3716322d6c5a183170ae63dd63758f751f95508659d8b1d16be2d1c5b1941f862e0dac3758db0a1270c5c84953a197a21c7c38b90c30816205c960880b0b26165402280410086506c1af8643276a05f403e819d08ee43742618743029a0e0a960c80d0c8218fc06b941a97a32f442c392c121864dbc0bd941b0c7e0e9442d93eb0d020fb422483ff08061a64998801b274150762f68ec0a8373a6421b809aa5832f449f5858725824dbc42a93b521d2130c87d86bf0c7d50662f49410a82f28cc73e8df10e164ec29d0cef3135e27ac37287872741504640c85e1118e3f949c4c1170932011a960d38917a24fac1f6840d28221a0422492c1273950561be8838a8232f442c380a1281f3a6431f53fd89861d1a9edc0d102354e265e8858726de07549da93890d5e102400d801727b605f2730c3d71cc14e265e8936f03aa4ed42c3863f0a3a10dc9c44d7b87ce0b3a5e8cbd110aa223c6bd83e917a2503c8618449272e215443b868127b21a64a08940497a335ec861840317a20c8440994150b264ff2a0ac6ff1c0a1654a094e0590263812a09ca0326fe27c25e8c40307da2f42a08c01b002e27ac8a389ae97a311249d783e908922f1c31f8593140627ec4f589af103a2f44698540f87fe35eaa06cb5f1d6a2d1c59689c728172ffc7814e93904e20326bdd0c31af60fa49ec840d07d250245328e92a8131abc31f94078b26165404d4e938d36190a532c01b002e299423e4d7b87d2430c9fc86451d2602746bd88131c164fa6530885a9af70fa486193f91d2618fc9f4868107da11247cb940510ce28cc73e8cb3103a2d546bd8b5aa80b2d8ca01cd2127fd50060d09000a7ff2d646be8b5ea7d321dc42a4e93a1863a4a9dac0cd27693a4e1f493f90c8a18fc204809d27d21a041f684491d261d147cb93e110ce28cc73e92c127ed3a4e1f4864527d2131426193e511221b7c0ce81f102fa40040668e9302a14ff621d880ca7f7289c7dc53f98b26165404c53f796ae35ec5ae53f5952a211a9f9cb651e9a3ad49f8cb731f713ad675a8b64a7d311ec23f801f14c94f96260852308fd4c5e25b843508f5430e9f2931721864fac97852c1952a4b048d38866a5832d649608eb4a7cb4c5c86193eb00320bcc66b93e90df21c7c9f253ef96562d749f6cb8b16894fae0ee81d51a694f5e54a93d716ad4fa69f486fd27c54fa604e90c30b0e008400e936f02fa4ed49edc07d27134f4423c50c3a62e430c9c486f90e3e4f6c9f4801902f207743218e99053238929f4c32705ee4f9e1498218a7b710142038018a713430c98b83e92712077497853d78efe2d729c7c80710b60e9432253898c8605e497850c3804200749c488070e2e11f41f4807d218618fa9c4d31727b61304261938f0e3e4f5c74c93e3271200629f1c2fb05e61dd29ebd3d727c6077400c8cd705e64f961918218a7c7190c0b6801919ae0bcc10c880b0c7d4e3e98b93db0042112423e83e927b201f49eb807f00320bec3b993d5271e1d1411c53e196162d945ac8b1d16be0c2c3dd83c71c594e3e9c793df9d7a216a9c7c21b07da3e5c67a8d81271d33d667a8b62a7bb1e0485f538fa71e2d629edc02108f611dc37c871f00fa14749ebd3d727b307740ea8642a7af007400c8cd702fa0bcc322880b04314f56205840900314f4e58e93cb93a62c529dac19f02f94c5e04f9317014210349da8587262e027c00e86af0c7e40f4273817d033e4f2c9e8c4c30b794f369e68b56a79f0c5c60c53cd9afa2d729e5c587004211e49dcc6f906462f929dad3170142027c01093b50df21c7c9dc84e709ea15242a990dd08ee130c3a193cb08194e962c693a4a7970fb436a86d706a621c40f08323101a15c49c9d3cb27262c641e393c8a7972d8458d901116b94f265838b5b16c24f1e18587bb0f023b4a9e2c15102a6069407f53c38dd61cda9e0c58d18b14ee698b80a1013e4ee420653bf962215cc58753bb8646008423b92fd27754ef626184b70bb94eee10c807f053d4ee698b809f0042007435793b3276f05f403e819d08ee) (ReplayFast.packedGroup 6 0x1d0ca3785710b2a18c43bc828f140a395c4fd5475986a2c62a37d3e328dd4eae2c993aaa8df102c40b880d283a0c8c192932320e241bc502837518d9511e5e880650e2e4f8c11a858d102a20349d593150b66199c2f081d901a63d0402153ab803e13dc9d553159a563fc425b93c097a3019411a864907da112498a944708da2f44a3787410d2e198ca3a547b9616436c57b546f97a20194a23846d08ce08d4224947b0cc619241f6946ea8f71a5c98a54798cca02025e8d44717a24c52a23c2350cbe511aa14cc3528522112a23d315046a019438f87170a5234ac86e87430d36198c34083ed288e51de40e9444a8732ce42b98b44a62b08d498a801f0b2650e2a3ad43728c651d4a1a8dbf132639fc6268a25186a3f2c58b547596be2d1ca39c573177951c659a8fcb167551bea158d3d28ce30d4a35546d862e2872a35cb39136a2d1298ac2350cbe4c52a34cb5d16563c0c5a253939cea191a98ac0650e3e1c5c11a85291a563fc486e84b709821d0c98a86632725519e58793bf1cad519610c8098a72714a433293930101518e587800716754e4e44886dd039e103417982ed1af54c56331931498db31b46df53158a52437432484490812205c98a85710b2a18c49c953d1a6ba2c1a9c9d393140628145de89eaa7270fb49ea855d10ea1b740f09392a62b4f44a0e880c9ec7156c00d406580ca08d498a862d1ec6077432f852917e24aac0108ddb00354c5611a865f262951865aa86e3226d517e04f809d28be1f947fd4f41851e006437e8f40a8bf07640ea8097064a036aa2ecc351629019611a865f00c9516e90d8838a8b3177ca2ad0010c8d50e621b93aaa83b0c8c192809aa7d73e5c89b8d1510f74f5c43d53d1a6663a6400b93ab90f2191a999c09f03aa3a64323513796aa35045b04065846a198c032507f966626d45aa4c9b939e2f046308a15103a2cdc6df8b4280cb08d4294847f17e20fa42248c9b26661a0432483ed20fe1d149f08f97226e01949fb507f8d024e74340864907da4f5c422907f28094cce11a931587d22fc400f88790b26191a89bd3d707da3d0e7cb8f42a1872ce45a289b516c13d0e4228a25143e39f46268eb50e164eaa64dc01f10f2164c3238bd18d5e4d2243dccc1191221149fb4879834607540be423587da430c5e882351e861c5c9f18c9b08da161c9f5847308ea21e443d94530136462c2b787e50eea0a441d6808118ea3a4c41491370b7921ee43c93e3178e4c5404d82911c4921e62c3887910fa21ec3ba83ad101921e62c393151a6a0a441d7877510f231d2917d09b07c20f8c1d180810a3a1de264dcbd11e861c5c9f1823521860fb49e88c9b03ba514c917873f08ce2972917cc9b046a2f447a1871727c64f44a1f922f21bf156c3f24c9ba7a22f447a1871727c61c7c11a90c307da09745e38c9b21f2026c4f884ef21ba29348374f43846a3d0c2c3933310b60f841f183a521be0202999d3d11e864fac11a943928aa514c5e890c326661194a095333a7d6514c340858707da43ec91786450f72156c99983b100361de44e2918b0dc220044368a331be223aca0e9322a8ab0ffc11a54399e864fac11a8bd1218609745e38d35013226bc04d83a510b63bcc9e889d313e14f462018234a72f21e44064f43846a2f4486183e927b24aa464d8f43245e21f42ad801b01361f92917c7730eee201c1d886449e870bec5b78098993718fc321880707621de211ac23519364fac5e8871727c63d0c206518b802e29727a1cc9b27d62f4411a8717218611cc23a869b0b0e4f8c69a8f4302fa01ec0ce92290eea103431f84f510ea32c62b786da99372f4411a871727c6430c64d81dd1bb6006c532873f03ba005c00d868107da1a6ca274c9b97a208d438b93e321860fb412e8a65098613043a1873f21f23d0c4d589fb1936426c1df8d2319624d8a7a1c5951e86005a87cc1d5012e16543204c9b87da280c4d489ab13f6207450c88af0dae07841e3837508352996a1f939708ed08d611a90c317a229949f5840d21862f4453293eb0d360bde2c3863f0c8243ec9da93d0846b430c5e88a6527d6161c17d82f305da4f8c7b18b6f21f2200440484ef0132130c260918b0b7a4ed407a8d350d02102417b8745046a0744447943885ef161c2de80cb01ba0bdc1f6922f10b60efc1af83651936513658c8b631e9e0c5ca12d0e51465326e64d8bcf963a207c18b8bcea7432d545b189d316c148be06582ed05e60bdc1af943904de0e0a532c3e927b23d8c53294070c7e376c2ad92ab00fe48ba532c3e914ca006c322847d100e4e5e03f92429ec70bec7b1922e97a3430c5e893a1284a215442d83a507c20f8c9b780810a3a11c423593970d0221dca265425a1862f449d0871707da5094236858726de512c0bd83af101a21ec4098a5d93e21a0452e5425a1862f449d08717284a1d0439f943f2552100ca2a54579be63f2aa2ac321102620342c98a0313e227ac4d594518f9a4d72a12d0c317a250949d0544f93f640944f84a5d94ba219aa25cbc7283618faa12c403289650941f683ff289e119ca289453802e154c954545193f629344f8544f8d02513434c801aa89b1c5c048943f1f424aa62ca92a89f4327c4502802313d63e844e2544b87da2f1ca0d863f1006202c2c98a0313e201144fd8953130e00dc021881d06be))) (q (q (ReplayFast.packedGroup 6 0x455430093fd102e035a61dc01702e252d404040d78b0e2e0469a85990c2620344438e7501ae1f740c2906f003248c4779902d187620744c383c706ee283c7968ded19121e5c32c8848a7fb1a6c9db52cba5962dda9dbc81727f93e368e3871f0e2e019434d944d1006202c2ca888729864edc32185551d023e32a26c69b238e1c5c31f8641287e130c26086d7033a5132a67c80b1006092c1b154c5a7862d72a61c80b1eae4fe2a4ec0eb1a35513673a8be4a87b527432153df9a36065c72b538d86162c0a8e3d38d238e161c83b93dea38f4e3483b943d214a43ec26184c10d3a471c320543da71a41dc032943d298a533c42d885505ee0efc35f86810d32455406e9497035613bc87d8081098a0b1416482bf0e925134a5092812932530aa26c7b91d0209c41b2944d198e2f3aa67d43d271a41dc032847d07d201f403f863f0c8a1d2473a817d0d321a5c00e92431002521aa4cc0cb008550f69c69077287a523c9efd3df08f9523ea4786bf10a94e369c69499100e161c2ca8bf108fa11ec9f283e900fa01fc26187730ef2490ca6394cd8d3a5242a63c17d1eb2156c3215499875e526434e93970c82130c26091c6a9334e34a6283af00ca531c34086990d2e1d1c3a4937f0986131426094991002202437e8099299a11bc2de949701ea1dac3b88081061a52f2a66c3e927b61912a65cb332983274c59c5499a6fe0ebc22494c907d24dfca6484ef274216f4a4c87b905f20bbca60881f06ca09c4a658081045602640658358a997069444886dea933532427794a10eea0a2ca4c54c98ee60bd43bc54c7875e18fc17b83e8a98b0ebc34d93970c7e190426184c107d21b5c0e582f6a98720044048dc6a983283c5068cc1189a218c458537f802e4dfa458cb590dc622c29bfcef300324dfc9984d219a4228b2a5fc245043152f612482fc945b005c51654bba9420262516cef3003228b44d754b9968a2ce46478af4a96f08ac10c4ffb813a1f947fd54b58fba0a2c3ba54b382ee025a9a9c32526a552c63c88fb8a7d72f349fd538d88924f5c9f585870b2a2fc423e847b27ca0fa403e84c31f2e5244340869b271952a60e5817ca90f521c9edc24906b60d8c1bd93daa7fb221ca55863ea7d70194224874927d652a49fe8354a95f1a5c46354ad91221b6c0e581f0a95352a423e847b27ca0fa403e84c30c7e191485290010d323d8c124889103a20dec1ac538da80a1f0c4318a331cfa32cc385938ca9531124a5493eb8c924faaa54d4ad27fa52a2a56cbf107d21a6c31f435586aa4dbca4685bca957155474c54a986aa4dbc2de86b127690e564a28394a94f2c745b294a5879a0e72a51c5e301963b02a50c6fd1eb21dd2a4fc6fd051e1de27fdc16d02ee3fec040549d83a605dc1b1820f012d4d861b1835b26c2010aa4dc69d28e55266040829b01ea0262a41c8192906203408b86fd0085525e31f948d0c893fee7fd80969f1b005c7c68362a92b2d146a68b2aa9270d741ad804304963f92a48c643238e05f2a47d36f21d252360eb93b4a91709941ac548990c60d6c5198365195d521e00b8f8d1a1a0d8aa42c6a90d5a2064a418a851fca428476054839032178aa40ccf528ff20745068c4d1d6b219c43187cd24ed352e5ac8b5f16ca3ad45b98d4aa8e7130c26086d4a87b18fc1aa83e8a75f0fcc58a5397a1f611e4294863ea6670fcc58d4fff9ffe0d6a67acb1907e633d293bc3f3162d41de3348bf09ec7005c0be43558c7e0bdc04f8e98846b51744248d4b1d710196032823508760d547a1c5931c093d0634c855c846b08d4294835500ca3d0438b871f21ba161c7024f41846a0ebe294865f08f90d5611a86631e820ebc0328f43046a100c1aa46cd966e2d6c5a1947316c10d5621b84350876164c999846708da199400f864907da0ffc1908091003620343ef942b01fe1a641a683550aba34f436386cd029e3514a1e4dd787fe0c8493b43af80ca3d047a18dd7075d3d0e21d84370b261de49f18b6f0762191c0ee8f62875f08d433183ae9937326c7a18b331afa2cd27a1cc9b273241fc4da8d7d16b50ebe0328f410b264ccc11a93e5087610d421b864907da11249eb93af075e3e5c7a1887b20ee2d9289bcb5516b61b9489b43af8b26191c1d7840500364e5c2ae53afa75e1014357801aa8fb0a443bc53af87da4eba7a0c2350cbe3d02458cb5911622d92999c1dd2665400e8018b3ea7833514a344f398d5e1f6c79c4ff18d564f027a0c23500ca14a42248bf11a561c5c3a18f410cca02047f89471a7c60a44a37c7750ef2517e27a87e49fe3198c32483ed01223fc4a23cbd116c13fc61b5881f141e28346448c4d28e226d46a28b449e83100c0324ddb936a28125e8cb5b160e21f63c092b480cb08d429480650e2e1c7c5e893e310fa376c7f890dd0b6e199c2c3874127c6204ca2f880d1e82409ca17c325000e26a26edc0212756376c0ee801a9fe308d432f82350b6621f45e880650e2e4f8c32484491a5612dc3a18ff1274a518ca2289b521bf50d45a34ff18c5a437c3b945b38b663fc294dd42f103d21f65e880650e2e4f8c38f82350a52192443e93ab288e1d0486e880f0b0e19a440683ed08165074191832524623bcc1e389ab1f3a4a6c424487d8c5a21f43b9544797a2019438b82350a52192422494472756199432f80811a56) (ReplayFast.packedGroup 6 0x35e06b80c11daa2d8c3e18b611632192467e4f37963233f661a8cfd1ca13b5606b80c10c9220745078a0d191231346a28e6796363f445b24c219cce519a52ec97918411faea14946881af03048e3871f0e2e0194224865f0d3634ac98a874301ae197c59b8b4316c22c643248691a34630d206bc5290cca020422483e70c92197ca3586650d36035c145cd3d2851035ea5a8311059e0a3c5288817110e4d843b7880b26a64e4a060c0d70182471c52e885b1e6e0efc1458b1916b62d8c3e6869126de055c18b87ea8d232d8c38b943f0d2253aa3f5c3f31fba3942348c58d0c8a4294a6e83908517035c06091c714ba216c79b83bf0e3e1c5c22486130516161c9b7948f0c7e135474c8551013e5004a6e87eb0f8620745078a15141a27844bc8bcd189a416443288630d2249da145cebd08ed03068e380d714ba215442d8f37077e1c5c22494ff049e29942c38475256e126ca00828b154e2c645948b6316861f0c18b83f3091639445198a311276268c6f8894511d6508c1cb87f902ae190434086bf0bae43a406080dd06820aa4449428b8b0e216ca6c92b70936500412783bf0fd60a2c657ca8b15762c3458892310f86348c24582d1142a28348828bcd0d1a1a3c475873b011e1bbc8fe428b8b0e216ca6c8587103a4adc5068c4d1e9e1a0432081a11ec6020414592810f7239423f5cb1d165a2d1c1b5848b062e207c6579073142a28344ac80dd12f22f3466a90e9095e12ac3008af70252048421087eb1da953fe42d874d1e6f0efc42084490c26130c25b84c108e61d0ca6d944528c63cdc3e189b386d6207c50c88af141a313450a89f9141e315c7288af916224efc4da8c8f27be0c2c4db8e5d084249040f489b30cb93cde1b5881f143222bc5068cd5141e3324a318adf14ee2c745858b4720563e7468d8e9106160fc41f780e5043a108472281e11e6e1732a7ec0a1049953e6a758b62a9e30d6c09c8362a9db0fcc58646918a6236346cc87cd0dd63f2c01f823b0ebe071c170827d03fa22fc10c89bf01361a4405b848b14ae3912a42c193084151de321947702f93e8600c80171f4151de2ca863ea7770c5c1b790e6a5cb34347f28358a583155c24d529b8b1a1a5c31f516b8f021fba52ed29b01ae471c38b806522d64eec3a688190b1a297408b92e5008529766e3902706460c9496089a907e629729ddc8190b1a130c25b8743277a52141b2868129da1f0c66393c8a2d7035c9dd929b238e0194a3b94f129f211d48b554fb9496531aa70cd99162d45aea7387c329d6161c40e8a0d189a218c34094e122d618faa7cd43f08ee148c03e94e70f8612743ef94eb1c0e1a04321855d200253d431f86450d023d8c663824929ef0d941ac54f58b2a3d6aa79c007162d53c6a3b874ca9df0344021547781ae4a6c8e384c309821d0c44886d50d0253b43e18863146632cca3b53c9a7922c641e38b60a9db2c745b18b651616509c1e383751e5953ae58c83f3285553a693b8d99179a285440e83f316314eee94d809f1d32035c8e393bb0b0e4292a4dc1db2935539ea248b62a937074c321502ba0562cea9ddc09f1d32027438f871729361d0c9dd80970b2a4292a4dc74d1122526a845cb63165a2d1c40e848b2115539634e864303961b6aa71c0f70b79538644894e30c021b5295bc4f5256d537e7ac9464a56313d4958529b81ae2244a6f83e7238e1c7c38b80650e9a29942c38475273e53642b794e10b6a1804a7186c129ca0064779801724624cc41f98953130e27ec01b836b25355396a64863b03620204145830d059d538e4488d350db60674a5654e18b7a1b7c8f8814701e604d41ac92fd0089537e06b91c70e2e112426184c108e61d0c44886d50d3a1a5c34c9463286e50bc86f9445136a19541b585730d0220745078a0d18ae33246268cd5192a3fe489385cd1a364f7c08180b901ba538458e83c729bd53863408cc70f721dcca5086370c76036c7a789a8a9bf2b7c58e8b0b091a414aa63cf170cb1500634b85e928012996a1f847714ca1dcc3bc94c900fa0074a63809f0fc953760d08e74a9b71a5ca00c58d0c8250042ef4ffb8b1a027c7fd86ad0c8153669cf869d1ff61902a17d027064650ba9cfc4f5273d51963ba8e8128ca1f92a6bc6410c8a1abc74c543d873a4ff61cb81bf02d13fae4848fe9925253527adc80b10060d8c68694cf0089312e44394ab0c85035e1a980d698871bb482942b38fea0acc3f640d7a38e1c7c38b80650892184c06b809d03661ac47ad874f27fa15c4401880b0b0e16342ca8887012e1ee40f9943d098613043a184710dae0c44a6181e103d607340f68219010208ec15282cf06ba0efc1b28c4316c22c2440e830b18962862621cfe914de2a9c56b8b07166e2bcc1858ed308421e5c4ac89571cfe37c464485a70e6e267c0708c429fd3207450b8a19197a22bc52594d31fd22a4457c4fe9903a283466a9127142a2f344fc8a0f128a322479688490a2e434c7f587370e761fec247839d0732535416e8fe8a9ab0e741cc82dd050d3fae0c686591ad2346c4778feaa9a72a4457f543da38e1c5c032943f287a1de2a68c3d7082e224c8d954c38ede0a3c321816d0101513628b9052a7fb205c06b91c70e2e3e369a9880c9eb71ac404e809f1d3218fc4018f5a81af471c38b80651f1a161c34d8d35276a)) (q (ReplayFast.packedGroup 6 0x384c31f84f50c8205e484c8291178e2f5463a881728c934c65ac8b5f1a622d92625c21329e103e69c593b701824ddc23d806501f23f7c852939d10b60194060938b26ee4edc23d80f91fbe429432287df0e920c9c1d593a310021a6400c82451896523a9d1c0c108f601949c5937701f23f7c32290a50e920c9c9d154d7848e0d6c1378218a7471a6434b9486a73b1a041938449273a4e8c9fa83bf076a0a4c34c8018a747289450f8e7d274503e63a483270c7e1904a7b83e902e60a3407c8801048e52da07cc7470986007440685bd042653c407c53b7818211eca6b817926ee0c9c9c580650e921d1c26184b71fe24edc357950d902e521aa85cb5b16c234c45aa5491864e523a9d3c17307d54e2e060847b0e2e4ddc193871f00ca4e2c9d3885b07c253dc34c869d291d4e9e38b83270e3e4e9c3a1949129ee3f7c85292fd0d324f9aa7bc63f0c8214740b98080a9230c9c97e84bea74f0c9c3a68471274e1a047ef864502e6020414683b5077e53943e18e07288d4e9e3a6889128e54e2e060847b0e2e4ddc1938be4a6ef11ec060806528961a047ef92a913f627aca87931780860114a7b4e719ce202028d1c47b01824264738c3e110b5325e6d587bd192d12fe146821888f712fc95f847a97e316544058803008a0d6a23dc587097e39c45f8847d00fe11ec3a2823900fa4c5c1f493e50b2a202c060806528260fac1db8179274d39c68d184be97e3161c25f85951016200c06080650e7e50fc5f88dc91ce12fc625f92bf100e12fc2c3871f21ba148c03f807d0b1a1cfc24e943f018201945f893770fbe4e2a9d3c80b100e0edc1088639274e4f9a9c5c80b100e540c7a093e707d608429bbc71f1016200c4039377105e0fac1088bba91571e044558f0ea6ef220c79786af1eae1f8a5f8c5951016200c73844bf81822fc442d88550b0e12fc1f48595100e4e2c3b9877928d621cc9bb538b897e1d240608587262e0fa49f285951016200c03284492a1652443ef95031e824e2c00c82e904da099417e54918892200c4058595097e03045f8950b0e92216c2c383e9100e0194a48950d043209bc5dd550d848e1d22a85c9fb008a010c4d789eb270a4192a82c22516112fc62c384bf08f61314261931707d24f942ca8807018201943a48bf1282651ac3ef95031e824dfc9c58293048a312e13682fc97e3161c1f48595100e11245f88dc929923ce4a8289fa97e3200c2c3847d00fe01f46258bdb17e24e2c05086af2a154b265b08b5525922d6aa85c6d703e20fac18782111b730dec1384bf190160ba41f583b497b7165440588030ae227ec0228043030e27ac9c290e68ebb283c50a8c8913c227e43ae44bf8b2a202c40180651ce2030438f8bdb0986161c25f943f1b72540c2c3943f018237242c6849d08ee01fc03e8bf09b73163424e95030b2a201c1a9950a8ebb3c3c721878103321fbc3ad875d05621bc46dc53778756190a5edc71f0b2a202c401806517b654347388587287e03046e4950308ee148c03f807d0b1a12745f8c80b0ae20194224874d049e4e2c7a087b907d60ed413e8bf116c22ca45a18b5b0dd63c0c3c09376a9a327843ad4bf1903a283c50a8cc913c227e45e694692a262cd45518b2717e22d0447580e506d65342a89c6eb0f021d6aa86c58717b611dc291858d093a50fc38f8595100e03041a995032a171d34a3587df1e8254349c5c80b100e542a5edc0c108e24bdc2ca880b1006019473884710e861304405871f0e2e0304032951327161a6434e863917b600629c5c4c101824e2c36a55139016200c34d86d7110e07843dc95131b92190c0b98081051a0ed410c83bf047650b45e8836b103e285450c8bcd115e4f0c548ca911609544e40594ab0c7a544614c83bcaa1f1a6c6d689f0aa1b27ec4e28023171627aaa85c019048a4f9a625c1790d62312aa84c31304960bf26d0cc8927e934c66d08d30aa0f27ec04c809b2a0b025c690550382f21a74321549187560a4c62593b3292154069fc829ca9ff37c46cc4e359c6a3c3aa72cb6529bb2c2c5af9427299b1eec99353e7a7ce0062a48c6b10031523e00c829304960862a35cdc9013641de3b994c90fc92fc65ad8d1b166903060608a6517e241dc95f5315a936046a83dc587292e16f25f8c0c117e217fc8aa8a65075e161c83d91c7a1f6525a83dc0c109822fc42ff915514ca0ebc8e3806520f603d40d286df0dae209c41786990d3a4dfc8508098a0f729940608bf10bfe45541d7942f238e2994060874517e211bc26085ff22aa0ebc2c3806529b24e7c9bf85ff10264c5483d90a110123f76a4c803495032a045854bf18182299423d84c308fa01f41f493e517e2019440993151fba0d74a4d90010c86191434c8595292550c6a188b3aa8a31f0c39d542f8b0e525c9b78e992803027c9da4a658182471c38b874114ca161c83d539395f22c74a288b16a0f7204ca17880c9bfb532495b8dfc94cb030439f871f0e2e471c03290dd1a56299483d5315905e0dfc0e8507b8a461cfca1f8d2b0e2e01f47ee907b1fba1f7c39f88030b1a165424e8f4127265244a669314a72720b441994e529254c5640194931eb60dfc81c52398ed620328feca8115f9471e06091a380ca035a7eec80b0c8a429473a40d7901e223491c40c18182198c06b4f65915e3e7276acf651869) (ReplayFast.packedGroup 6 0x14a403284490d9a130c25b84c108ce1d0c7f88bd11e7247943248665010251f431a8355239a0ca46ed4bd18c922f42366c5b30e2e360c06080f90a5219240328449287e11dc2c984350c8e068c040947d0d9a3a4e78d86c91fe116ce38f87171b0603e429485b31e864372698c811220516ce07c86631b06030407c85290c9201942248d31010205cc0d78a6923be0edc40583270652191ca0d84f709ea0a5c2d98ec11bb7025c6ed4d3180ca03e438b8e9308ce0e9c3a18d830c9211246988bd197a2430a6edd06f0032376c9914bd19ac62f42749cd8301f21c5c3248449287e51f469886cd8d9a358c8614d318e2e02421d3d47d052218d427a8355239a0e9c1dc4ad9808e010c2ef43af857e1de2060c6970182019406b83ae88c72bf459a935916650ebe07c866308c603e431686810c9211241d7843b24d653246a58f97193e21ec518446381821cfc38b80f90c5a18ac34085290c92197c34c847720ee50c464f8a33146237c46448ad90fd5030607c86631b06118c34080f90c92112434d869701824e6c89b8d4b136a2d048a38b3e8183112407c86490d2e1a6c6c190c30182118c34084670d9a34c4a338ed5286134c607c85290cca020431780651a61360e32f80f89a630c848e64463818210ec07c862d299249aa060c0f900ca0304294862f23be18ac340865f08fa34c419483270d36523a1aac327051a0ef207cc0f9003e164c21b843b08c6360c1aa863e9b07216c42a8645214a3a4c1d48a6086ab118c03280d706a92dce6e28b0886ab360c07c8437087611ec231806506aa1a0422486971d6e468c3a2868116e6401464f51a3a7ae11248d14eb786aa49ac21b85930042007c23387410d2e1a04a188681193e28cc6f887df0c8a3adc03d82a106260bf411d800729c10d5623685930bfe0d52935c6990d3a006a8e7c6eb23e5468e7cb9431282e327a802d3d7146628c473e8c891fc62d5c97f8b529fc72ab47f08b049ce32c9c5828b41166a2bc42b980149b0703e4231859315b310ec702446381f210dc2c984630c7d2ac649d90da85630b5c1588ad888c703e421b8593003e118c5588645214a4fa2558c69b01f2118c21b843b08f62ac4340844929022dce9f98b1c9563119c340869729ce51fca754873966e2e145a1446381f210dc2c9864502e621cc5588b7308c61d1a625c22515f9311e42d846925e52f5619c824296e703e421b85930c8a05cc7388872956311ac73848738d3603e421b843b08f61a0422488732742344c5198c9f280921ce07c8437087611ec3ef85930c8a05cc852806508ce11ac3a686990102006c1868289297920a65a18a330dd637c4475447b8b26429495b94c9003503e607c847b018201944148c4715622f1c31f944b17aa21cc9cb83e9098616f470290051002312a558c0f9257e0304623847b10523f7c32283a902e64aa41df80f900ca2ac45b9880f1a62360c1098fe31e8a11f27f1c80f1fc6130c2de94f120093f8e7a284789a631c5c4064b73818211ec07c8c4710520efc340844910e63e5c69887c310c628cc5188e7d19124fd49fb4ab19fbe4aa422489eb1406468c9fa878116e62ac2623c82901f211ec060806510b6311ca2594f7064e4b82623c4491fbe4aa48528c470d5e473c1938fe30031473e4f58a030f02468c9358ab0a34727ac3c08741256a26aa836c48b0f7232da623cc471fbe4aa44399412988f0c9c1da82171c0928b637f8e04905303e423d80c100ca28b44148bc70c7e190484c91a317aa05e41d582c9188e203c44188870ed63a4a623c4f5188e1bf4a6f4c4789ea02643f287750e2e504a414c0f9257e01940609511145a0efc07c847b089220a49bb8a0310e626bc371879120da1c2a414c06501825444414950710520194060951108f6154c31d8e7907d243ec26185bd074e06ac8e7880c90530194060951101f211ec38b873f256e4e8ca1f83a70c760ef463a82911052473c0d585c8945b11ec060806510b628b484c82911c2528b603280c11dde03e423d8a2d101e4ddc0228043276e1914a329452945b01940608eef145a311ca83d2a92825514e3bc83b31019311e31d83b70652504a516c0c101f211ec439c7171c0903e607c847b018201942248c4728a65444a8995071cf24aa432290a513f6026404d83ab262e207c3bb8a0f0fca330443988551459541e22493a30a3a4bd4a88938b26ee541aa89d45300ca030407c8c472a221124a898e7910b64aa4a835513a8a6019406080f9188e544423d8449256e544c95490770ee621cc42e9506aa2703e4a2980650182311ca8884490c76216c1db83292a0d54466e4863b273939e6404863b1cf1519640483629ddf0c9c7775453988e03e423d80c100ca1c5c38f92b728ca4e8c28e869b27174e8c31d939d256e1a041d383bd05220a5c04081ab291e4e2ca2943a786520e9c712c0991c495196a32869b2a1f1a0483b863b076e0ca4a47c9fb13e24c5c6f25465864e0a641088218a76f18ec67153a38c8a0eac3bc539d864e54429c5c1db01b54dde358832902f649fca294c4781f211ec060806508922f1c31f86412132468c27a817905224ddc9c583b5064e27ec04c9317188d4e2e1488179178e2f54164938b28ca1bf4a09538b82f24794690cd2120dd311e6238a2ca6ef03e4060847b21320a4403287170e3e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a746bd8eb686270e8418987430122539a1d0c62d0f860e8440088090dee1be431d8b5b259e1c743a18b290cc62f1c3408697105236aa38ecb5b0cc62f1c34086990d3a295400b823b07fe4d8231dc63b0e860e8437b88070c5a0194331885510b60f8c1f080810e3a0e949c791e30c82139c340869726860ffc7d0471d8e861be440488010f861c740bd8bc7077a1a0414e824929111c7637c86f7262e36b434092aa8c770e8431680650e9a1be437b880910021f0c331885b07c60f846918081141a15b4626852f0e3a1a0431d886b07da3ada38ec807178e19041d290d687431f0c31680650e520e845ad86eb06261d0c116823116522ebc42a885b07c6020438e89fb0b2a2f1c9a186810d2e21ca189c62d00ca1ca43ef874d1412198c42d83e307c20c4c04082330ada081c29784e70c6e3bb620092f0874318b403287290f864994116823104ca09bc5d7885510b60f8c040871d200a0e941d08eed178e1904021880306bd401653a8eed178d1c762c9900509d61b0c38e52658c5a019439487c30fbe1d345049265045e081c5d7885b07c60dac1898081103e15b4506852f189a139c4ff8636a4cb1ca411982c920d3198c42d4eb7877a49949b04dad9b5a27aa6bdc3ff266118de19383bd05fa05e400c45f9865217e2316c0651d6e1bd49aa90690c6e4e2c4f885951af64ac431693e303ba4cc29c5c59326ed41a683492b10c5a4f8c0ee8ddaa6ab1bd41938dc905324d5427784f50eea08bc04087e502e64f8c9ce5069a0d2164c8c5c59513f541a69bb8d7b13f539061f6944e8c6f3adc37a8e41256241dc27b862d07da4f8c0ee8019231518b6958907709ee18ec31b862d09de4e749c5950e9c83207475b86f500ca2834626906927364ddc6bd8e41140651ac14c822f09de1f0c84c808110ca0fb4534539b8b261654a3584f50c7a4e6c14c939d0eea4f8c3f2539b8b261654a3584f51016200c04c80430fca1f0c3ba886514120fb46e34e4180ca3adc8348a0f19121bd49bb8d7b28d6390427784f5053208bc3ba909901021f949f18a689af70ca40bd9137178e191ca3893e309de13d40408d7b002d39060329377013602643f287750522390484c537789ee111c3b9855920ed4d566e48299043213d43ba82f90fc93ade75b8b6526aa2d8a8d8cb5f0f761baca138a7715be283c50a8c8913c227e45e68e431e1e3d2c3ad90d50e6e066428491b0a6ab2d7c979cd152347322497f4f37930624c2784c495088d3ade79b87431d6e468c40487c325e62d845ad92cf226e2f1c1f686491e122192979c8090f864aac79f9136a5571be437b880710020a8c04d89eb008e025c04c89c50bce4aaa75bcf370e861f0c8d18eb707da21945198a31196632244f0881d16c22d6ca1586eb0f02390c2c692e1a2b21d628d1c681193e28cc6f88cb3103a2ca45ad8f030d2e2d0a75bc3211e6e019475b91a30e5208b46a58bc713f647ae2c990058c8218fc0b984eb01013ade79b806523463adc1169005053a4fe4406913723d61904323851f23bd47ae14e93f923d54ad62408e16a5572e2c99151eb82e6020414e809909d618fc2238649090220745078a1519122f346a291e59c2e2d728d1cf3700ca08c439451598c92135431f4f378f861b3479b86e11002202437c90d702f644dc1de91cd076e1a0413e829d077e0bc4a448b6111562d6a89bc17b178e47346a550d78df21bdc404880120df0a8c9aa5005877a0ed40b984c29e6f3cdc366c6cd288d3cde75b8f3704660c9c50491dc9e87352c2634f3794120b24a2386cd1c252dee5bd809a9d6f019439444c78db6131c36c46cd87da1b326bdc1d91af5376e00b906e9b07352c84c4d7b835a036a6b9c5731b15352e330947899eb435c1194c21a12a179a5e8c01b1fca47aa532c65f0b7121ee40c932d10020a8c2f346cd86d6348c5068cb3189a3f2c5698aa314d60b645ae45b385462032261c2c907d511f62c6864702f60a341448047093203021aac09105471bdc37c804281f336345ad40c18b26006c0bc864680cb03e4331806506aa035c2d98d8301f214a4151847f06aa1d1423e85930042007c26193e507d2030403286470cca40040be809d0396093436e882f06b116ce6c180f90a520a8c23e859327ca4aac1f491590182192403284490c8e19940bc808128fa1f7c2ae801b05121f7c9eb8f971a9621ec3e189d513ea1cdc11d82fd05fe1fba1aacd83054603e429491590c92019422485b31d260d548618c2128c116ce07c85291b060a8c23e8593018219941f48647003e11fc26192ab22b21924224835502fa516404f90771a961b3467a43559b0603e429482a306aa4aac1f48665010251f432484492186358c1eb950a86ab03e42948d8305464aac04842a381f2198c15143119022179a151c5b300ca035c07c852901821c7c1aa8a650b2610dc2d987410042007c38b8647034605f4040809f013a41dc15183111af516ce07c866306aa299421a84371b06030407c86490b66498422490c318421a4659b8b190d222d0a366cc21218516ce1aa8a65086e164c060864701f2360c23384350c9211243668b6f0f7216cc8618c211e6e2d8a366c6470c9211242d990c3184253e22d9c1a3200235ca1aac0650b66035c1aa44b7901618cc8e6435586aa198c07c43558b661c5c6c180c101f2) (ReplayFast.packedGroup 6 0x1fbc70b8ba10a2214d43be8785062641a458e83bf25ba0c5c8879109085e41cc1f8856701c62cea1c8c3b1189e1d745c386f50f424e2c394839116321f0c53a8743045a08c459489fb24862ebc2ca84ef213602040d581a11ca249643208a33166e1a0434b89a321e22d0a53acb07163226ce72883f31eca28e21c8cc4f07622e1c3d086f50e52086c9c5875d0722093c3a1822d046209bc9218baf09de426c04081a119b6490c27a89b30f721dd41b592290536207c53a809d141e2a146648d6f195d26ce43188650d020fb45f886408723313c1d88b870f421bd4394875d0e9a086c3d086f51082184c83483bf059244241b58a090466518c3ba877903e60c8c69187b909ea0e445078a15141a1f944d98cc913f22f3462682d1005a434c7288b11068646cc4db80e51c8a1cd25c3cb8716b61d7458c87c307e639445198a31146a28e46f8894513f222bc07c8d9915ae2a9c53783171bc20f047ce8397160e0b6c0fe827f0e86090c59483392166122496d4e079ca22c3a5c3cd1314662e1c3ae8c7924ee1bac3a194ed1d6a1f0c3098d0f038e27e45e688eb0e6a1cdc01f848905c2434c4674b878eba1d3425187c329e6348c7038a15141a27e45e68c4d21a631e472881c729d20b845458af90dd61cd41858e5d0a821fbc2888b869ff7027c34e8ea08ebb0ec41898c8707c605cc3d087c30efa1d745ad86eb06420eec1db827d07da1d6c7e58f3f93ca28d23aec7c306423cfc1db43b18eba45343a18b6507622c745b18aaf14ee2b7c6278ffb062e1bd4879881d141e28545068c89128a2f341e78fb9186a1df43cb86490a7e4e2c813901d0f721f1c3e2877504fa529c6d681bf031a245280eccd5165a2d1c245908b220a3c7411d868102060d641af83ed100640749e750f387621d745b18ffb16ca34f440c858d0dea2c746278fb90efa4e2c879514d8eba0ec43a68b0b16ca2c745b18aaf14ee2b7c18b836f079a41cc884881f28c6283c07680e5191233244238c350f2e16748b19052a1af029450750059a26278a7fdcd3d27b937f632b86551ad11d763ae91750e862ca486b86f50f860ec458c8b61189e3fec6fe8b43091645345198a31134637c4644894511d61cec377823b200a0fb41ac81031e393fee1b28e51014a28c26fec8190b1a1d7486b86f507622c645b08c4f229a28c46448fb928ea1df4324938b1bfa4adc2778ffb1bb64f8c8508a8514e9468e32381a31ebd45d63ae83b128862c628a6c75d07623f4458c50d78eba0ec430990d70e862ca45ad87c316322b5c553934d144a287c6f88c4d01f23c0c64f8865227e12241fd88cea1af1d745b083b121ad44560828e44a1af2c645838b5b0f021f0c864c3c7264d401658c8b6115ae29bc9a69475079e1d3c37a8fb9279e36b428b877d031a09f43ba8779118213d449891749f43517c3ba4eb7821a010a746c7c326662192720c6ed0e692e3e12a854113ee37c46c6475d87621d747468743286e001c3a18c4f15f21f0c1b78cc7103e1a045068c4d10ca071c5c74e1394a2384c125946e9b6b179c25d85e0971f2be41b7881f141a31345078c8915762a2c52986f51c8250d48c28b8f1912498c37a8729043628246da87750ef213d43f282d116ee2e8c3cb8b7c9d1b20741d8875d0e9a445474640a5999232247dc80a518053a3612786f5189e2c6c586881d0f862aec5458a0f142a28346448bcd189a219443181c70d023904588848b11d61a3439d86ef05c22272720c58d103220341918325135209749bb86491d191d761d88e410e8645343e1861314a62a2c55d8b1b161a2c5c5c58b110eba0dc46c38ae48ebb1e0440f8cc7239650842b28563038e1d7416e88ce9c8350dc00394f315f20dbc40f91a3141d2efe4a38a33072e219413e8bbe9c27083c5284dad879a0c5c1cb4d7b81722b2269ac51729f532c60e38e26989f1c6c03248299e2e145c32c4715989e2072316c36d025d0ec6189877d0e2a0ec43d18f5f0f4a05cc190862d0e86352c69a83bf10522d8c5b09215160d20a66918a0f191220a44e4c84716c920a650a89f9141e32244238b0906161f0c3f7462d81220c840c2877d1a9618b45378aa715ae2d8c5b08b2916860f5c3e18b7d241e289c50f8309060627e462687ed136e461492f462d8efa18b4448882916562d143e18d23091628348828681196120a60b9877d19621a044e483bb0ed220a2658c1730c861c7427a81a7196134d61dd871d0ed21a04414d2a90c8a202c2c983bb076e0a64720471da132190c405876907751b366f88f0287630c4c38a877d0d9a1d0c04894e710521ed403e85210a5a149c1f5871d07621a0464f8873946628c46f88c8916fa51a21d8c3210fbe190c31f81791006164c1d8849d1e82521a414c2c1059a1c761908091076a539c1f687c319ba50aa366c3850e9a1c743e186cd0f6a01f4290852d0a4e511c1b58cc70d02190c44886d50c1652b2366c3850e3a1b3416082cd1c251c765b18b6516160dac8d8881e8c77199c69a462d96ca0e9e1b591a487434324595431380ca18b418986f50e524e2c1d08baf21360f8c04084ef255251aa1d0c6f5059251c41d3909a862718b403283a10626201c37b86f913e218ec3a1866310aa2f1c3408697268650c231dc3130df20e8437b89f102f62024400862d0cc6216c5e383e10d32)) (q (ReplayFast.packedGroup 6 0x1d1c03288b110b60efc97a842e860302fc3a3874909460c043e1877d049e20745078a1519a233044fc8bcd00d22fec3f787ed19da339410f832b85aa14d42b3832b13153ad62fe915514ca427c9b74cd18f86283c50a8cc113f22f346688bfb252e434c3f68ced044e143429a9120860329f42cd80bf0e92093c3a3806520d23e5c75a84a314ca216c1df83008ebb2bc459a946d162d0c0669187c3141e28545068cc118ae33244fc8bcd189a3344869901d19da339492f8371253e46643ae8d9708a6327c1808c788ebb1d7459a525f95e20dac3ae5069817e1d1c3a4824f0b36019475a906924bd50861708e44a4bf22c43718a65103a283c50a8a0d13f22f34626901d10b64bd43e18ce521a6394458893bf136e45d444e5069817e1d1c75a8a7d00ca163478488b10d2e17c4a6c864114ea497c36b4db986e22b922fcc2910bf119b633692f510ad2e1e0bd809a94fb29f46dc8b5b0efe1f0c05f87470e92014c2cd86630c1651247288dab1f962c6434083ed1b0e0dec1909069076a4bd42b6942110a201942978b87099541a613e82bb05d22fa413889e3047653fa53ec0bf0e8e182ca2f87491b721f0c029859b289e1dfc6918a0f142a28346608bcd189a29f4728856d25ea2c5a6dcc59b017e1d243a38db928ca41a2217c7c30dc62a9c5378b1907e60c5c7288a33146237c447c894519ca33b42179423072e031c0fe82db0211519e3368854a8cb014c305946728ca2e0aa33c6630f861b8c03288b114ca4bd459b8b19062e39445198df111f233b42b9848129b62d0a834cdb90f8602fc3a3874900a6166c331860b20d21df45c187a928ce2c647289449946628d473e8df113f25122a33c1ef02e61c740d886990d3a03c46ed82970776202c193864509ee0262834d0690b3529162c38a44a8b30b2416282709b73516405f87470c16517c75a874900a6166c03288b125ea36e41f2946583de06ac1bd81549b73207416282c9142a2f34672823b1b71517e75a859b10b651663be944f817e1d1c305874900a6513c40e545381ee4552a27c7c3141e285466089f9179a51263f6855f14fb1b8c3e18caf14f9435e0a98fe506420ffc86b54479706216a968d2d114652efe1f983c1062e2efa75ac6630b352e1e27384eb094122c62b68eb48ebb2e1c6d5459b817e4e8440e875d017e2d645b287910dc629dc56f8613141e33044588ca5044e3224423884507be0cc4289859b0cb1510e19a870ea87b157c3f654358dae130453253a580da26e432e53058b261654982489d90ca257c17081ff1139373e14c821897e31bf410c475d912202fc9d087470eba37a432f947314c91d7605f93a11bd2224405f93a10e8e1d745ab881d0f86283c5f88c89167e35142f8864927491d7605f93a129821d74a0d86e3103a28545e6901d141e33046688a0d189a15cc4af89d315b61f0c6768f3b06362194431848d112e0fd46e7475d817e1d1c3ae88910be24e9636a925f89724e923aec6e3274219246a582a50eba506c2b9881d136a283c50a802d08b6114c62b8bcd1b76407464486e31a8a257c56d831924bd1d769d0881d0b8a1b8c3098a0f142a28346448bcd189a40746a28adb0f8633b467288650eba218aa15cae5186a2bd25f8cb330ae620745078a15141a27e46268c67082e218c43283f517e15086330856d0da9506e4e98b44a82f35a49b3cfcd26ce225225fc327097d5016004831d03ee50f29fbcd1316c54fce19383baa7d30bcc1db53e5862e377a9dbc4d50c854e8e18b899a8b3f3304664859f12bd4e6e6ee832910194dde7ca9376a5b724ac4b091c51af122d645a92daa71f0afc42d538ba55228129bbd3af10c94d561e0836b08314ca618b8b1092230c8c488507d815a029c83e8ac68a87150c29c91ec8f371e6c3fc8b66a64f0cd42d353178b0e16e23aec2e10eb93aae6a586d50db607bc0ce8eab0c2118ee333863b0c7e13bc3f09258a5e3008437d9328a5b7013425952b78df613dc505519f986a26a289bc329226e467c00b52b1900e18c4a3e52939276288a932c06514c93b0e37e83271d85497e18d8b94a42b0ca489b51b1944a0b648d2c3f5181945d63eb848f0e69458e20083ff1bb53c2637d84f71e11453600b9070a21f14d439a50f381d607a286bc3b7076a05cc81350c3820604b250dc6fb143508fe11f87d92585422e59c845b218641fe28b870aa04f0a440404a11943222bc5078c8907b62844424501d807e00f439c4f65975e426275ac4ef0a5d2fc66448c5716662a7c5678a6717e2195483f8dfb8a2a2112532c5870bfa2992657c4491bf60192606c99f25252fc63478b771746195c91e88488a7b14f490e4b878f9a207c6188a0f142a28345e68c4d1b1a3f2c2a083f5038e023c5fb8919071e090c5c381ff12bd2e1e2a085c7085e1242542c1cb14eb06740f8475d8a82071c46743b186de435c40f4391822e125402343139a7a3ee205fc39116c60ec462780bf0dea1e841898729163a038e10d8c0c817f0e440718743165a093c5af86eb16c62abc53b836b1a4651245078a15143233245e688af1c2e2e84242875d163a35bc96e8317078207d4839929d017e04223aec58d07620c4c643866f02e61a5c32040e387222c2c1858b6306ea1d342518b5f0dd61eec5578a7715be0ec46918a15143227e45e688af1cba) (ReplayFast.packedGroup 6 0x221c99ed35f26794ef650a8bcd0b1a20542f88ff109021cd43dc88870d564cf62048ef290df02fc11a874910de4f5c40e8f97141e322479c942909aa192494d863f0c86200c4058593267a3bec3f1809d2a194cf69af9435110d21be05f8493046a1d1c3a4942b10ea21bc40e87dd10be184c5078a15141a33046448bcd19aa4ef499e8a67159e2c5459f8b3328ba0f3c2b9899f0caa1924036825d138649940d993531b8e040ca36cff928bf0bac349533d8fba1ee437192c3195e1cd411d84810cba49949a9835b1b8e4cf413780430dfa08643b7828f1a96526a9deca0f191216349de8f091b6a0464932542b817e205c05f8235103a221c5078c892856192412e840b286b1024932d23124ca3ee2a15c84510920f1c805537d884a1cd2932c01700321e444d74bc589de4df2249c7470cbe303c2fe849290e3161c32f863f0ec24992249c493039650d2249c65f05ed08d63a4824f0e8e02fc309853109263e5c9eb88711e6a2f143dc881d141e285466089e1179a08d45ab8b5d279a2e845f4859b2116387490e81fd0486502648d8984846b1d2424980bf178a155443788750142027c11a945f281251dc403880b00f60a7ca6b4bc5817e1d1c2b5849327ae3e5c5e28235285651962b5809f0aba4ecca3b84bb033a1b5a5e2cb5716ba20743dd8a0f142a27845e68e1d1c2e13545e2545fa7ae3e5c11a863f2857135440e8a0f1e7332244f088471e923ae211ac64904693cd62c68815092e3cd2438c4930f5e01943a3809f109b161c32f8c0f0bfa4ed42dd4493817e13d43ed809f109a50ac5248801110e517c3a3856b1e7212ec25e8497092621c2a15c07d0a5a51da438c09f283a21c41f6848109ea1b8440386fd1702191c02386490cca1b3c80093b5016e053440e8a0f142a315c6448bcd28561ce480e946d04764e14a32484da8be13d405f87db0142027c3a387730eee200440386fd0df60a6c4438b810c8e026c03d83ed0c921b2c80093b5016e3d0436486cf1b6a12f40a6881d141e330462b8c89285651b461a900b28ba2a2c55d8db9109951b659c8d5d168951965078c89198230d4805945d15762136587884d1ec9517e05f85870cbe2e02a27c40b1bb551262039215012d3d8e0e5819d1ec550f61e69230a84b1bd49f194218eea296439453818cbe22c296fc8151dc14a662048ddaa4bf41f455f52078032006c4d750d78f7241a640b92069d6b2c7c590857327c930865888b0d277e35325eecb2511d62cfa5e7cb2f1b0a2c7a11acd3d046929f62058ef294373ee458a46ab8d5607640ea8647102a36d461049e98346191c27a8ef300324e024dcc4051d8602624dac8171e450bde17b88b18b0e19049da85c088f71bec27b847a913b1dd440483bc8cbb164c50d45f98812005a087c10f0085166e5e689f90f8e4b0c16a87ee86571e4c6b48079067e3f3438485a6860b0a442fc8b9b13e10c060728304817f02fc07c8b590dc62d8c3a384a30e92093c1808b5f0efe1eec1b58d231b66419461891cb142a087c28689f9179a1fbc1958e16860303e405f8b590dc62d8c5578adf0b361d1c180877d170606146918a0f198232bc5328b3b1eca0c6c94c430180ca299459d836b0cba2bdc18080eb0e3b2c741e08bce8cbb01946918a0f199233041b58a6516762d645578a7715be21043098301163a0c5c1e08d6f1fea4b7c5e780e51eca0c143c9806d137219744da8d87168d1316a4b925881f3166c05f87470e9203e45aa84c51f2e2d4c3e18a9f159e093c3098d2306d6283c50a8a0d198e2f346268d8d17423f2c2a081c707ea22742e388ce898b13145778371103e283462686630f86394458a830117061ea45c881731dd61c72262c6630f86014c3058d23141a31347288b1506021e9c5c187a9172205cc0f7871d0d321a741bd90d68603198c03288b125ed03e62628a7d0b3602fc3a386631d6a29f41808af3166e03ac2cd8663017e131407c8ec916b61dfc3e186e315ae2a9c53788410e92093c3a3861306d22f745a1857320d22e741ea81e708a625741f6925f13d2508292fc8071006202c2c9859513f6371ca6b8bb1262925764ae8fca97bb4a6c92f84d516322f7470e40f9860202fc3a38749049e166c53e84c500ca2bcc5328b3701d61f0c1b480f916320c5c1e094251ca103e63318b5b0f8603e42c6869724be05cc32040f995e6299459b80eb0cc62d6c3bf87c30dc62b5c5538a6f1082184c5a1857320d22e74229942110b64bd42b6852f09aa38744f188e71be22e942e580f8a84315cc52a8c9707260b5418c831b021127a61ea857306d22d6c3e18ad714de1a04347863f09aa38744f189e91cfe24ec6f891ad115e48fc96980f92842339292fc77f0b1a4a6c34b85f109aa190470e817913c207c44fa943d0dad3d963718f64a2432e0c3378b9110b13d965fd83050e1533462c68819064a045c6da862f01b5131618087c314fa166c05f8749049e1d1c668877d17061ea47b291210bfa4554532909f01ea13142328c0f13f651243408e5110d62c641f6939ca2432d0c5c181850efa2bcc56b8aa714de21043098b3720d303ac3718573173a116c3e19069134227544fa8cd919ca1fbc16a83091ad245d4462506986d203ac62b8cc91aba01d49d24f658b1a1a5c7b28b19078210ba668c59b0cc60c0405f8749049e))) (q (q (ReplayFast.packedGroup 6 0x19042ca8d6f1351301607180bf0e8e222c33184c70eba1f6c3ee8f630c862f6e3b083528ebb198c445921317e50d463ed835117061d84321816d0342521c43a885886a31f743ed885510b621d475e8dc71fca010ca6194d68587106420d82d3036a301214fc8090ed651546e340fd8a2641fa071c0fd053e1d3425180e314e62aac56d8b1b16122d743dd86eb06ea0c2c40f8a15143227e45e688af1cba1fbc70b87d10a221e1429a8567131626344628ba307e2064211ace5d1609038e0718235053e03f462780bf06a20dac69182c3141e201c05242c3a6d2348c5078c8928523ee4324877d0c7e19042aa8efb1d02205c161880d0e520c8c73a807b04650b0e40486f70df24d82071c0bf046a03f414f8c4f06a20b0c40380e285870d4440b888707da348c1618a0e86a32be443e8b1685870c5c644894528520b0c60c429f817e205c05f8235189e03f414f936927021ee43a1835114e62aac56d8b1b16562d7459c8b8b0dd620745a28a0f142a28342c6926713c227e45e68efb2166385c24084850bce498474984d50c8222e43af90010f0a0a0c0c2941686a303f411a8743189e02fc1a8858d1e7a164c4038f4917b50d461a8875d01fa08d43a18c4f1e7a038e189877d01c61ca23aec0fd053e4da411a8c4f2702361c40e8a0f19122784a1486490c7e13542fc83c71e1e1d722fccb1707631e0445c4351817e08d407e8743053e4aac1a88f3d1012344c7a18a2507da51746e385551b490d469338da51a0a179a14fc2350e8603f405f829f16562d741a8881527d90d465ae87bb0dd62cac58d887f110e0fb45c5881d168a283c50a858d128a2f3439a84811fe21b2432081571bc10a7e05f8817046a1d0c07e8c4f017e21fc443829f06a20ec42fc85930b1a165479e80971e9308b4394877d062517e605f823507da1d0c07e86ab1e910ec611a8743017e0a7c1a880fd19ae0ec440585f905e64fe47b0c22d043117e62c9801917b50ec605f829f08120fb47a1923086a308d407e88070dee1be4955835103aa43e4323866109f50d462fc80be853f02fc11a8c4f07da1d0c07e80a107620d444059407045a091c394821905820a7a1a8c09f01420fb4406941d06a23d847a443b1817e08d43a180fd100e1be495583b11e933cf47a1cd13078e251c512884905864f3a79ecb0d16222e2c58b43b181424cec9c490950d9218fa1cac90303d103f605f8817046a3cf405f86f5072a1d3461087dd07623bcc7a18c4f0e5229645cd946f01fa3e321d8c0bf102e02fc79e87dd046a1bd41ca874d184251bc62783b120e203f47a1cf5f0ec219947a440fd8b26165404b880b0fba1bd43948a59045e081c3bc8d4b09de18f404081eb1e8621d41f381b129e203f2838c6f5101a14fc3d28fe7057a2e6c9a943b1a462005c1d890709e7b02fc11a86f5072a1d346108f3d102e50aa79ec0bf102e02fc11a8395189e221c1f694250efa348c5078a19191222bc7dc8af907ae4d8a610c7db09ea21346a5946493d31b2451d44938fb63cf21cac2350e8651bc37a8c4f017e50246a5825d072a126c4f4849316562d1440e848b142a2f3440b942b0f721f7439d8ef3047614fc4058595140608b410c87630e5114fe6a591350c7d124e05f82350dea313ca0487431a960974a3783950a7e200c405859509261f746108097045a1ca47af87611e9305b43214c218dea3a04918881d141e3f949c280a4892714fc40180bf046a1bd462794090e86352c12e946f072a126c4f4888726be124c0c28c209d5707bc36b453f817e08d437a8c4f28121d0c6a5825d28de0e5424d89e90c7e13bc89a856f0102061475588171e921f743b08e8110ea3f9429f83589e931d0c4438c21903a28544bc925f143222bc5068cd513f2283c6448c5707da50943be8fb914a62a2c5868b0f16224efc9188c2116ce35cc16881c504aa0dac8e0891493d3352c12e858d102a179c40680d30646010a1cac25d0dea313c04f80a10a621f6c9cf84f513d23d242b8858d0ef6190ca3b88870efa127413e8157030a0fb42ae855f28e62c6c40e8317141e0f041ca5473903a283c50a8a0d1432315c64489f919aa22bc7dc8a5315162aec5868b0f162230843fb8d7316ce07141b591c106062452a37cc4f221218ec3a652678ab2499a6d2c0d11b4a147e323851f0c815176403863f0c9250a23f5ca0f142a32245e687eaa843205c7c651a38b0e468c3d28fe7057a2e6a8d1c4f704ba468c978463b8b0e18eca04c2311fcd4f3626a88b893d3200c04f80a117023d244f48f5ea117125c7f84f498dea508261dd4a11876026245cc6eb1e91213627a8a0a89273d7ca124235817e1d243a3824f046a2134a048b570dc622e4249881d141e285466089e121164f32a04c0bf0e8e08d4a04945d103a283c932cc8924c94b869708844a4cb205c44182fb2692102c932545d813e1f6c2aa93d7103a283c64488450c92131c9d99435833a51daa04c0bf046a22e2426c65f181e51cc26381cb10994f369e68a7c892720542498882a79b2d5c3718bcd0f724b0c30985310fb64f5c5ae93cd0b36062c3ac82432812487253ec81711060bec53e53bd878241ca437c7ed09aa12042af855c89270bec2c686ab1b6a2f849338fe4846b20744378b570dc602fc2498b39046a1d1c9de8b450ae61b8c96e8b1aa857) (ReplayFast.packedGroup 6 0xc94a0993ab09ee173c7bb8a48978b1924403880b0b2a164c5e294130f720a3c10c823b286e4f4c6a28a25143e37c462692c31ca22d6273ac65d1cea127a916c7c30f762d7a903c06523c7161c32f91a38bfe16e24bdc97b0e692f462a4851b0add0e1e3758f0313aa2f3464489e1146a3c3c1c3875a905b1f0c89846ab90f220b47bc83511c9e1aac7b382fb17a145c622c8b2c82b315cc22c8d85209227543ca879302b145b659d8b2d08b2503267ec48b13b223c434787c3162a2b3c54f8a67275e0f1c8988e5119fa32e43cc8797146628c432b8df1128a35a439d922d072d420e588906316192f3e3c88b0f27d62f3a784c79113a62cec7848b2c9fcf01f403f84ef0cc214fca3b4f85a28621127b1d0c915f93d2600b92069e134fc47294ee18fb648c2716c36d23b1388e25890da9c1718347c54c21840e0112602d17115fd056662b81591b7d2ebe59c8b0f166a2ccc59d88710f0e44c20acc1590b4d27a640885f310f3163451d85dd212a173a438cb350f9a2cea31dc7db1842200443f44bb8b0e19a45f94351902a21e2106c7ab28cd05660cb93a481c702fc0718159041a2c645ad835109761d0c594863b102a2d6c5b087810f761bac438887990fe3c6c9338efa90e3163440a8b191f72289c4f2875909aa1a4694d85cf13d118ee5b087810f761bac5a18c930916275464489e10eb21d6c26a863b0b0e19be32f863e8c772d8459b85731e1e0e2c7e745cf8c7e496c32344bb81c608349e48351841a298405f42cf862e3f3a14fc3171f3a22bc3ff420d82b2313c07180bf0dea08343d084930e520a7c50487750fba205c6ed840b25d90a7e37a87a10e5250241168baf25e227ec921859509de3692106c1590dea313c07180bf16c20834401880b0b2616544fd829f059e1ee43ed87dd1bb62c1c58c90c908161df4394820706b64d6c1b142cf859e0a7e0ac8c4f041a1bd407185930b2a27ec11687291ebe06143be8743165216345a18587166e15c458c80bf10be184c2458b6115ae2a9c53793fb1f7227e45128e7f13462d9c6a685d3038a095434989bd13862e8c45287c7082d08360ac8c4f01c602fc10687db0fba376c14f825d0c8218fc0bb816d09de27ec040822f1fcd0a7e05f80e302b2313c5b0820d0fb61f746ed8351166e1ee458c83c715ae2a9c5378649109228945138a1f127637c44fc841709762d0c2b9829f160e432411e879706ce0c5c7fa833d1bbe22f40729082897702fc40a86ab11061b2408c8a3a86a31bd48d19420841b038c05f926102b2313c167863b01c62d84106829e859f038c0ac86f5017e4a643a6429f966e2d0c2b9864916320f1c4248a25134639fc5538a6f0e862ca4348848b0896174c2e68dbb038a02e42b983c71092289473f8a1f062e35746ef86ef1f09083637a80bf1e92352c3d2884d296a376a0acc0e3163202fc309820d14c20562106c0e3041a1d2405f82cf053e201c401880b0b2616342ca89fb06a2109e5d786310f52527a14fc2cf01c6083405f87dd0fb6376c5aa86e30e921d1c2138b4309762ebc3d48065053d12ee3ee87db0976376a25ec25d2966190225dc25d0c82478c0e9881726a6371a14fc669166e19bc32487dd0fb6376c3dc881708160a7c406832526a603fc27b865d0c8e120425d84bd20023d8c39a814d13aa173c57944278e8e02fc40a81191b690b3e071820d16aa1b8c3a3874916322d843c88fb9144a21c459b82cf0b1a0c5c7fb42cf817e1f743ed8ddb0816205c5aa86e31cfa32bc58c853f00f60a7c59b8b550dc60c5c4068ff71e124d4a106c0e316aa30145ad877f16321b8c05f82cf041a15c42c3858d084e21be18b87ff11ee24cc4f28de11172055c9db4427966e2d545ad877f0dc62b5c553864919364f944e3899317f61694180c0ed0601083605f80e31632184c6028159041a382a167c3ed1c45083607180bf1e6a038c3098b19180a05643348b370cde0c5c5aa8b5b0efe1eec3718747017e39d41068ee116863fdc2b989e313ee3f3c43788b8841b2ebc3dd88011bba1bfc43f888710f2085c106884f10a6191c16784d505fe22e43f78be313e505665aa8b5b0efe1eec3718ad7154e29bc5b08fb9078e38b4513950b1156484c18489f913ca0a0c3f688b90a1a109c299921d130a01b4452800f07e2056418d916ca557251c1cc4c05980a1d7405f4c0581c61d1c05f8c05100e4a666108f34978b201c3188bc51491301607180bf180a49865c08f35902e4d7c94c8886980b038c58c864928c22d845aa87910c9221145128e7d194a287c61b84490dc61d1c05f8317043e299459b84531fee3cd47a48ddb05a230149304ff79fee2d0a930c0bf1dc320547708e5f1b69484e18187c71c5930163a78aa714de200437e86fb110e27ec1f680b71b5a226c496917e81c702fc0718c0514c141fe3d6822f0e5141c6643885b0e523fc616483e494c3222c331875d26d241c440185951b5e220c5308ff11df541c6331888b17e53fc62aa86429e8715cc59f4e0b8c82205c7a18e0b14c205f4764885a9f1b205c20488869e9320543558ee09e87205c20588869ceb027c00f84f102fa191a602c0e3017e30143a487a10cc60d4a6d2d09b0c820b240d08080983335bc9184c0581c6301462787a10dea50243948baf25e2086c116909b103a0f9450781a11992)) (q (ReplayFast.packedGroup 6 0xf5c19e8a7f126e24ec3cb879918ce46c22fccb171e1e28945138a1f1cfe37c44f28c67191e3c0c5f785f88d570f1c25880e3070e20ac77086ab10261bd485b882b062e21c4003837d260a20ec41b880d0d920c8c12e8a050eca2702438c31716761d9457b482b9026183465646ab878e1aac415902b286648b4898482b862e204c43880070f860df4728883b146628c4306893b140220aa438d3dd16be3f6450f46ab96762cd44388781226112c6446838701c6203c41b837d106a035c43f82fb081618341b287b909621aac99187db14f912c6407887f0f7212c45e246ab881621fc17d80e3078e1aac37a87db216e4d2481693d5062e1d9450246ab878e1ee477d854f0aaa1aac7718a750c924e8a53ac6db14ea190a771caf126ba2b8a770cb2f1622297c5638a97168e2bac6dac3f31b691d96075836923b21d9456a4eb5a87e2966a648a590ef12a0610d90329057350c5784387870e2a04415858d1022440c2408b57163639865b287711f5a33b2540c38716722d142b98b570dc62c6c5408b65180a3a32540c38716ae2ce456d8a7301c6184c407888d10fe1ee441a860902b22caa415c58d102217cc2f09103111a3a6a1c3c387102217cc071882b070e20442f98eb4870f39841c3888d15010e1e54088130c26035c1c3887e9b6b0f1c18b8db49cc3182407188131cc220ae446882b10753ad607188349d07203c44688349cc3038c7cd4e358ae600561b680149873422461c839890570df44154db586d203ac67ed0e505b133462b98caf9e9e30167bd8a30979f0e0441d48ad86da2bda263c6e308b222b214fcb1515f24d6458b40e381c60a7c263888f0cc636bc10688550f42321c4f4c1a1034e3a8432185490db518ee88289f30fe9131e071829f0c76038c14f874b111e198c6d784c722be215231dc74506fa223c33189e90c7522b684b85a28c77382c9828bf280e31dfc038463186164c4a17bc741000d0a7e07182f7189e478c14f430d9c6a3c0a14fc0e305ee1cfc18686310e82313c446880f1c160a7c58d8b3916562c245a284c1062e0f04456429f901e223443f87b901ae0fb431d829f178b2be49ae8b1694fb29f457f429f8d560c5c14f8c0515f62bfc23f8b04853f0f3418b8a7d0ae622b459386eb053d29f69ae8b40915b15cc711848b1f9e2bc2355cee31ec518ee407888d10fe035c2058be105f61f6c258865d26464f54a1e8017205a0c5c50289c51c4626aa260c87f0fb629f2258c80f1ef221fc791840b1dc10c3618680e305ee1cfc4f4430d81c60bdc62791e301c60bdc3a0943701c60bdc627830c88ff1bac639430d8e7e1d04a3190df0ae611fc1868a5315762c749c98a8b15f22c343e186f511e20d9c1eb8c7325661df43cc87970e5246c410d893b23650c362b987410e7e01641e68007061a53945968b0b0c1a0dfc37a848b06ce0c2c05289571342108445685d288ff15cc3fd831714a62aec58e8a8b15f22c343e188f106ce4acc47587990f2e37c48d8430d879a001ca3d8b2d161612c457b42f781c60c3423f865f14ca13049088c0f03960bda25cc9d5198232bc8f1447f861a038c2c3865f23c60bdc87d90a4861b0c34071880f0c261aac06b888d07da21fc1c3874508fe2c6c5ab8b0914fa37bc3ed93d688ff1ee423f8b15160643247ce8a9512ae18ec932447f88fe1e4425c8e6115f112e625c85730f221b8c56ccfb909432f1451243878f7212842058409070e2ccc58a8b25167e122c18b85731f9e2d4c3ed934927aa005c4d743878f722f3c3c8838721051aae071880f0b1a18c46da85f7022e046462c8497092a3a6c7f28ad9105e102485046318b1a038c40786aa89730c5c741447fa3fa2c3a1c3c7910dc63ee45128a1f1cfa394c75a431193a648b459d910116590c36071881310561d14309830d27ae0c442c6910309020e1c5ab8b3916561dc48804387a7a63ee450f8c4d1e124ddc5ac4311a4b60e1c9e9430d90560c4418684b91a950e1e9eb8baf0f86274c5a98b25070e2cfa186c0e310561d141888fe708fe0c32188c25d01c61d1430986310622496c540d3d31e122ccc5928b59167e15cc67e4311902609742c6863f101a425437e8311265a010a415d43727a6001c5408b58861b0c344154bafa2da2d62415c64927ae3e5c071861310561d144f48baf1cea4f4c18b8cd09ceb29cc56d924316ad33469e990411e123d0a415d3e12882001c9e947718f862d923b5c7c316b112865398adb16ae2ce4595815916890c3607184a10e8a1924309881306fa352c4f48665097239d4318880d0dc21bf4a09882b0202334427a86350ed61dc406d811526fe092418682fd07da3ddc92dca7315b62d5c59c924396562d945a287c302b13dde9e98d45144a287c626831711f231e48154cd18b9e191c1ae835f02ee0924206482b86fa204c0868e0b0c1a0d7c367826b02a518c61918325282512e6403880b0b2a164ca098247051e52da250c0e3094220cc415882f0e9619241bf8d4b0cca040431884b90dc21bec37e941319a2518ca1b93d31a8a437c5128573178b0c5c47c44b9901a0c8c19294130cba13dc25c864729521b72250c74b01c6204c3048d4b0cc220e436584a10c6316542c98631178a504c165949e89433ddc40486fb0dfa00d4a09810d0b9e015427a84cb022e12827bbc80d0646) (ReplayFast.packedGroup 6 0x299c61a83cd133e422432a8e628fab2d1c5b28b5907821cfc64188708d5710bc34d86990d3a1a043558b11277e48c458e8b0f0c261f54331888f10aa216416683e5034e28a45868d01a1e226945e68d0094531df44478b1d0c121b7c2af8e328fab0b4455d8a5315162c6c5148b0d091643c43ea8ce71342268c18c831b18ae28cc5b388671b560fdc4528b77130a225c270844b086528a658d83d70c124f2c3e1873f10c628cc5188c8925fe204c4158b1714262b9437a836514e91aae217869b0d321a04514888f0cc6215442c82cd077e3af41f281a70356462c355856f0dbe183488a8c29862e2d1c57587c31a8630a469c46ab911e462c18b9257205615cc3e18d39000e28cc355893b1a862baa92bc60923160c5c6ef8937172a382c18b8f9b0e7e24cc814518b965e2cec1f987c310da28cc51c8df1115e431457e8b9511d62c7a514c42f0d361a045145115862e15cc6ce848b195e2cb2514c3170c2630e45148ac7168e297c54b8b451daa0fcc1e086550cae3d3c5198a31127623e464489450af215dc2ce9089072e0d0445e81f71135444e6a18af6945315cc18b8a29079a23ec6ef895f11fa287c49b8a3121e23ee48898caf0f22350c5ac8c8315ed444e7a78b2ca053350c5774c39862e2b0c52d8b3b16720f0476a83f3217e3d3c28b8a311912251461c4b9590262e52758cd5d15ed31f600b801b18f9369600b801b00322712668d02d136a2bc263ec01914092e563a28eb094532d146688b6492670f0418b8d4314462b8a2a2c6491a96169482282a5172912f60758c8f18fa0d02217c34701c61514331842f0dc61bac5aa8b5b0f423b8484d825d06a63af4a228da5045a462a217c5450cc60d1c58c831716862cdc2b9842f16aa12f45ad87a106a62d8c7bd87c310df28c472844bd96321d3c3dd8a6111f22d8c5198e50885f15143318841068e2c641e0831716862cdc2b98ad714de184c4378b5b085e2d8c3ae888b0f721f743ed81591bb62ca40d984bd03e624cc57980eb1a860da449e893f199240a45e08bcd197a255c07e8bfb0e6a3ad49d29115174924ce30581ed0db112f612e89fb0b2a12f2217cb19078231ec217486f8cc62c643a7877f14c221bc1f98b628a8b0d1c499854516c126f679a87dd1bb515161a38b1916862cdc2b98aa715ae29bc30982eb01da195c514899e85d71bbc37686eb0dc615cc175879906120f3c5128a27143e268c4fc8c372226174c2e68545105a26f22a2c5450a6e1fca4dec1c50d2626f44e18ca7114a06f41f78de0a2271cb420b42eb87820c5c92b86551cc60bac8898936a4af0f0418b85731a8a289450f8e7f134630dc822889b11e624b4a6a81bd02d207042e842eb87820c5c2b98e63114635a449b893b11ea24a444a8c3719aa2894a6a81bd209e0bac92b4e639ad222f444a890d01ca0cf41a08367045124ce1a38b3716322d8418b8b430ae6257c4d088f7179a1ffc4998ddf143e23e41e08aa715ae29bc3098847186a267c3be851725fe2dfc931934d16aa2e8c4518d69117a1bd446e88f51252259c5df8e6324ae123c2a282eb0e7a06f484b81fd29a9398e18b857312be26846a68e62a4af0f044238c350a2e0c5c92b81c124b70fc46f04e63862e15cc4af89a10ffe24cc6ef89931b3a3fe424681bd08be37842d383f11cc5495e34989bd13862e8c45283ef2111492607685a497f71e541138bfaa45f2d846068b5487a30f3c1e851ab8f4248ba0c0c01d03013f5e1ba91aa9ebb223c7ae4f2b83ba3caa064c31b01913d9e40a8f669ea70c947eb4ecd9ea63b32195c795065532a62a28ca89def202477b51b9815a46e289bc17b226d490e40b933c83034b8c0c04add86da2b7290ec8172575482e34692489ebb17fc7ae4ce7891e339a901c09d27b547f62c29410a3cf1614a0c517780364dfa795c09d1e5545b60d6931ca1c7438c9bc4b7ba80e2dea2dbc5b7285d43e60ee90f8a2bf164ca7a5131864e4f9a3e8c6eb0fa1441699b814ea207100c92b4ad5862e2b52064c57901914396300945293731f744dc487b900e21ea84bc3172949420e2f494aea0ff205c9af50398d4e4c02819c80126e53f9e2c291e694db20545364fd98d424d3a7d8c8191f613f5e40c9202987b204461e4fad8df241fa3aec69b0eb93dde33493168a7b141c29e4f6390264c2a7a1c0a124153c8e283921c8bb7176c81c4dd5886e3752037c2cd00dd09065d18d6916ee090444a4f09815202ac2104ee18f4240c2120c7c704821cda75ac7c7253a1cda733c7c516ed130640b84c0995b0fd493d45b3817653521a3c0e3068e16cc44786631b5e21545f98ebd1706200c0d081a7106a190c36d860909ea15ba606c6f50f421c8c75a87248b670d1c44785b2978b0fcc7288fd71bc127a6403859317d90e4640985f70bc20e442ee45b3868e198c6d78855059a3af44f483e489630cf49f28936870f0f049f289371a850d1e2588811070e038c2f9883b0b1a17841a381170b652a061a3880c8d57183c8bb44b189622ce458d80e3062e0f044158af51a8624f449b8bcd189a399c409888d098220d430494688bf3159c3fa44b1870e1c040718613096220ac77086ab15ca294c55d8b0f15164efc58e836907ae17e437a8a75144a28cc16c8d4524c646141fa8655181929d60758e7f1276323c54083428ecb)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x12762c9849d0b2a1f0c190864302e64a9c7a0855f0ad2020414683b5077e450c9fa4445938a19b41d98baf27ae1114439c3ed10e5111670289c507664e6c3368baf0642184c5ca8e75088a504c10b8213077a0d8c84c9114888b4f5c222863f0c9221145128df113a64ec24e2c3210c2619b41d98b951cea02f43da88070b2a504c14c89c507da4c2c27a946b0ef61df43dc89e9168e2cb48318b5893d3469c43249c58b2a504c403939d1dde05cc31e92e328d51ed619080bd215e504c0bd92150c8e13d498543b3876627a41f687b51a9619841908e25100e164c2ca8633138a0a3411783bb00de4372712c9e907da1ed4324866d0766309470286e10dee22740bd864709aa389463c8b47165a2d7c5b294271e964dd47814e25946628c46f88c89278127a63da8d4b242a12dc31a47b5876641bc4f4866d178e0fb44e28593093a202c40387df1dda1ed40b9863d1e8215a423b8081045e4c5486e87410efa21cca7283d716c921ce3e1887310c91ed63368643287e152427387b500f60a3411783bb25c643723dac0810f6a1c8c39492110412069c1dd49c58b2615c44f589c5004627c49168f7493d341bc1d987df270a164c24e880b178e27a40b9863d1c4a4a9c7a08569010211dc146822f076a0b348ce52a79016524c7ad909986fe00c2712c593280e38924f4c80b178e190c8e683bd2a020a4c104820f003238cc4f491150a92046c09e9210a0df2f1c1d99061984a381431a86f718670fb444ec9eb138a008c83089f08c6b30941908e050dee41ba1d9c6f5076619946a58f5f256251f41489471184a13d431a84f7113a485404c87e487671bd45e3825d076630cc0b9863d1ebe51aa619c3b304ba2f1c9c2866d0c8613d44e04ab1a54e106a4e0c80b21320fb477683ff1866271401b8a050046280c4c389f1008a1f0c245836506fa0dfc1eb82d91972453455889c0a1334e74712c0431eb50ece12e8bc70dea4e7c3209099184a31d41d987a51c494e163368c28a62b1c9c1658722818303040bc9215273a025a060c09d013e03027fdc3811e8d30a60bc809d0642100471983bd239a48541db81111a964c546148ffb270301f41f5466d911e198c6d7866d07c64bd42938bd70db61b54a81860d03e14dfe9eb9264a6f3100c441537780fa01ec3db537394d62a8c5698914a6bf299c54f8acf122914b629687b4a6b7011c02185e6a69f2044089837f25324202972c40d25c9408e8118b56984b1be46125349a7d20eea857c327215d4d16240931ca67b24241144edb86fa3b6a76ec37d1db9410e32390430c814cee5ae935916114cde6f88ceaa65b2d645858b5f245a4d6289ec77d10a244f27e1c32107fe3f0a98ed4571b194c5e42d852f25e94c2e1ff840122ed4c161648238a6030a647098dc90eea445427a82fb0fc94bc61658238a5db16342ee90950c7d4b8e16683ea9a3b044c68e52bba24219b294cccd706bd0116021804506bd49361f6924ca4f705cc7af526596062d5ca668b5290d71f0c435526180fa01ec3da52578a3a11ac294938aa45f4aa44f84f75891632e47ba51d78e5201943924e8f9a1a3f941908e8ea37f473414e518b86fa3d1a88ac81306420d6a85fcc83165939062468e4092c71ac42038882841b083497a445d90260c846db42df8f863ebc3ca879306160d9c3718e7d124237c438782df19da45d411e842508ba258c4b488c5112a01b41fb831b07aa4c4a7d7d1bf199537766ee90b69ea31eec77ec3030fdd19b633688549dab101c76a49b993720ca40bd927e9dab05e49ce809d0d620304a24460f8c1e2f3e3a28bce818313dc06049b98fba0a5c4dc86fb09ee1dea719c81306420d747d78362995f219c43183ed0f723b0a05ec6fb017930e6180833a985313dc14c8096977f506c59f4b95a9962cea25ec609142510be3fa87930acd03e6175842f0d362d8c07c8b19062e2cdc5a185730d020f045ca86e10dc61bac37686ef16aa2d6c61488410cc61e84917847b10aa3d4435f86c3000e2efc2688e7f1276014c25e8af298532d8c1f983c1062e2a9c56b8a6f16c242fc76a8f4f0a2e195c5198a31127632244a290891cc52e566578b628d570dec9a242eb885e1a0434d86ab0ff60bac37186eb0dda1bbc58a8b1718522c6c58e8b0f1576294c54587c310c628cc518893b19122e52614c663111e1e8442a4b9587ae2df44cf8d4524c6145c731483f8e8a20fa514c6091c650bae34d86990d020bac331888f1b5e21541df82cd1d7a0f940d3888f0ff61fe437186eb0faa28a461c856f0dbe18346148efd0f422e5277ec6e30ff227645924c398faa223c3048c391c671cfc7cd4c398ed634e4519800712763bf48144a299db21e8459947d596b21e845af42eb8c261a0434d8c390ff21b8434c86e30dd61f541758f4f000e28a45198741134638cc5a290f1165538ce7a78a3119123ee43be8723287e41dc5a08b9593b22c9a175cc39168e2abc53b8adf16ca2cb487882eb134232244cf4a29a75e2cfc592886710e324bc87847d58dc6184c340869b18720f9c3fd86e10d3218243ea8f4f000e28cc5188745127632244a28b950d8a1aec361887114520f046a18c8315e928a61e68fb90efa1c8c392847123ae119c10d8231045a13441a08081008203740b881b090e31bbc37686e30ff62d5c9d78acf153e) (ReplayFast.packedGroup 6 0x19a442c8011202927a639f8c068f6b2be458b935d16351c865eb92a88d7b38ac431466da37e0ef231cc6bd0d8620d231bc6b90d7620d231ad33b16ad18ce59d8eb1168d12de3de8b26896b3e545ac447d896a1b5a22ec07d1e89111637287bd068d110614683ba87673ecc5854355a69244da1a4c7bd0efe1b941a3c7591e7e2192188c01b00324d6a175cb3b165a2c2c57b801516b10b163de8b3484271ea442d420d88e24bd2049c0930d360d1c20180d683a304ec7f2845c82770df47e1409380461a5c1a3866d102216342f985e11a6204ec0498497092a07443ef939b008e0c9c406821704264dec7f283ff064e18dc1da83bd058a4e9a0e8c58d0f69024e0118697068e19b409d8b950b1a34c424085f310224bb4324820d27ae0bac1f681d101260d22175c0230d2e0d1c336858d1a62120409d88110be64bb4106832127ae4254323817b1a9611f417583b5265a0efc3e1937f062204021a4c31116b107465b290a903a10bae408832101220df44888441008908360118697068e1634408866d02761ed20e8cb2b22022d5a09dc58d0d2e204461283910b1a204434b8d310be6178484a864702f60d52011c81b00460baa086c49d15e9024e7348c788047024c1f680230c1210041ff8e250766074410691770d3204ec20083ff22ee0c8440983ed017a1ed427a810d100e1654a03834928d60a649788218841b008c1d981d10c12389402a809307fe100440983ed0e7e12f41a48445096e18cc5859427041918ce02a8c791462322431988450c9218d434c856b09a21b5c2a88a850c8518ce5188c89146639fc319856b09a611243c08b351682323c57846338036006400b92ff13d512de5b28b5d1de615ac9a284d0888b0c8437a8c75017a42dc80c84b70c661df43d28d4b088a18d499844458d3213d42224635a42e4532319c6f50e4a51ac5048fa0896f1bd47798a0309ea0a6410c87211b910ece01186091c4a024c1ff840107da320c705837f111e45dc34c810d02774f5c09d8b651616083691692b282774f5c3e189e90201043640987b509ea201ca038beb26021ee43be810113d22d647d78b0a82032d5c7d78b0881270404011860910263894049809d021a0744106932d0f8604ec6ee811a827708349eb809d0142182471283211026457c1b18e0504760bc41da83bf02764dfa106c09d01420c844098297017a0ef40bd92a7215e02620e8c609111e198c42c83e325ea15b40e8410d8642204c705837f111e0d6c1ae90a104760bc4086941327f20ed405e8e05077e4f5c9bf94e50f8604ee77b933a8127182471283211026024c09d8c2922ee1a642b59215023638cc1b18173150a093410883eb0dae084c25b8e048277223c33692bb0d321a7493583b3003228b2049c6091c4a0c844098e0b10560dfc447835b06ba30a41268d0d0422043404982130d3215ac1df8e0502e618cc97186d71c26019409d93d726fe539426587c309024cec42393371449040601186090e7e30cc77c80551f360834050809d24021b0c080420d9866008c1068c290c6a485434c80168c6b083461488130c1218d408d8e3322be2a1431986391e8315ac36b4c298d3a30a277cc0231ceb18247124e718dee1be404d4e359d662dee5bd8467013538964098eda9867320c011420d8cc608325d7cef910cd2a7601883bc938340b48a68f492646369471a8c7c913b0b2c11b462f9006477c320462b978e0a4c14491eb01310ece2ed915e8203204c90a86350236457a011c81b05d60ecc34c80230c5e198c6a5810106424c2c8e641018046352c1d986bb0cca18bc31586b902011b1637a82911ebe1de2080c81306423e2c41c8c75239a04041a580db20c1146e30692090e9620d2011c02307661a0430986c52862146c5ca93d7054639d228dc6c50766008c447885910aa382c97a85210a351176190881306fa117466b835c8a374aa454e868128620c84409869d0d32146c32283a506ba0d8ca43836504764ea452a8e708d8b0c84409802307661a6405e86c52616270473c86fd2a0d1b1644792ba8047204c01142a3a34e327a011c2a3041a0ecc34e8699175e008c28dc5930b2a176c8af83ed1dda2272011c3b30d321a7410682a3175e1b1401186812862327c5198df128d228c46448b7d0efa38943e18ee30642203461986f71066418495484fb0a3601f40e84e258642389441b402387661afc1068baf0d021b14a188c9f146637c4a348a31191239fc3e182a30d3a1a647718b7d0efa3d044178c33100e164c2ed872322be11dc776802298670ecc34086c52862327c5198e7f06421a64612880d0dee008c27d92a9186618d2011c07f04661cac224943f24ae4aa464780229e830c8441d8e25989e389440385930b2a406c3948207008938961908c25101a00d437b80311fca19141ff934909f647349c046c586fa3b7435f8f4685470ecc3068ffb00b20a8a106c88f041a2162151c60d0d3a1a647c5837f0d8a054c08682a31fca38141ff90a127f12ebe37a89c187661a7434c83211c0a42dc05e86391381271698a87230a420202439c7970aca3e1231ed3750eb112764e98aee888b09745e386f528d649ec32143b39026184c33683b3172a39d49c289c50fbe4f5c5d784450b261654a0988730b2a024c31e86330939024e19083bd0526083c71980932229)) (q (ReplayFast.packedGroup 6 0xbe47a988b909aa403a2e7c0c911160ec45b08b5b0f02101497f92df144a289c3dc86eb1be227943ac84d525364ad474945b7902a163434d864111621b242ee43b181921634445809d01421a6c2048f8d0f720be47a985b70b9e403c7b784d51d3213ac74989891d42400493084a70d36038c40e8a0f1992278450d872b04360ec46fe44a79312040c6c38b1b15ea0ddc1e084a68b6f222c03280c90d3610247c687b905ea35941df82f917760d9440a832106c6040c2538d870b6e2cd440f8a0f142a322466489f9082e2bc44cf8ad314d60d9442387910f2e22f44868383143a03ac95645b79ac216da253cd87102a163434d806516722d7457a881f0dd6283c50b838d18ae32f424085dd0be22cac6cb80eb094d29f6324929a8193019444580c901f2019453e92f3166a29ac5518ad3162e2d0475c85731ac60c5c1b592dd1e5a145c32b90731bda1bb43778b9e94fb2ce45a28b5d283e2c6a064c69b1f1a0be417a87b90812205c44583211aca2eec1b183bd077e0d940818157240603245ad93d116c103260328cb114fa019475182d10ae6208492e8a0f142a283450c8c57179a33544578c951ff203248218ad315222c140dd823d1c89410e64485b69d472cd443e8afc99632ce456d8b4514e62d7458488210dd628545068a19071a2f3466a88af0192123c24694c51ff232c49b14c09944a4bfa2dbc69b1c863c3c32483bf0b6d1ac65078a15239632245e68c09237118ae40b86b11d4513ee00b9043201e005c31584faa10725146f04dfd9ade2c5a5d3cba706c533ee2c681d903aa22c44c44311802e0c4261ccc57199230e42d1484d89ea2004401884d0ef633ec00e829a87a30f3c6fe83d09ccb34f48cf465d84ba399432e40c1902e100c95780c10c7941be0b4839c8717377c18f831d21de0c7c18e8897001e244c4c28d7905020e2c9b18242a0c30af414e501b86121e143f75015a1a632543f787ed248222ea183c785060e1fba7d9c03f0076179454b4f8b9f162c5a7d0c4591a35151e24385469f2b2ca422c8b548b9f02842e7817d01313e2e586913b16293dde3ee8f8c9eeb0f0c5d14f6f8b2610f48074f3980763a52757c8171d5d39a659b8b351666489c59c4d3590b239a442a4d21965e3c0c58f4a658efa4a5a524c171210909d613a827b04760d944d848b19162191a25dc29d1ac905f640b840904960c8c1b14177a2722ada06bc36915a9019634d8177181e17f403280cd22a90196032869b181e05dc88484bb0b0e197c5c0825d02fa035c53284491a42025c2c38d3500c905f604e87dd02fa026437e8a489dab33ac5ab4d35902e42c267dc09f09ea403a0bec09d137205f2524c07d00f629243db84f7297530ee3a18f6e8aa310249a5406582ee161c32f869b0bfa303c88484bb0c7e1ebc5328e9900ca027c2b585510dae13440ce81f1028a4552532ca6502ed27ee2b585510dae051426549bda6a60d8a458c551087a410a3f5d36903aa221a315c07d09d6025c0be45b78c564a3229fcb5d0dca2d5a0bbc65f0d3622c4071853f0b6e035c2c389bd02ee1faa4dec5b70d36161c32f8b8101ae14fc4de417784ba18fc32084ef02da05dc0408f5f1e7e27ea3b0ced51bb514fe3f585b70d36197c12e8c0f0b0e22c407187610a7e05dc3d28f3f012d1d8634d88b101c616dc3f586f50b0e197c31f8b810976303c9da91550c0230ec3ee87611de648c481687251aaa0dc410d8cfb141d30ee2c3869b0cbe18fc4588c0f276a455430087eb229212ec2db8b8109de09742cc86131e7220745078a15142e32246648979197a497c61d9231205a0f3c61a8fb906e234d261dc6f518763d7c0b893b901313ce637a8ef318763d7c0b893b9140522c634d85b70cbe161c5c08c0f137205e431e47eb8d36161c2db865f170218fc277856f181e1fac0e586d70c0209749cb8f388fd71a6c2c3865f0fd622c42db47eb8b6e197c2c38b810fd522c612e939711613d2e37a93149e73161c87b4e8f9a0a33e439147eb937218f640b8e8e8b7706ac77c45b78d36161c32f863f212a16dc40a90828b6f161c34d865f0c7e135425d80d70b6e2ca45ad8b6116861bac3dd87810c7a3c0a2dbc69b097616ec2c3865f0c7e13542cc86130b6e180479c8f3d27de2b4c9838d231bda48d45078a170fd61e5c6648cbd29f53ce679e93ef0dd620745078a15142e1fac6648f3912f232f43c6878f24be0daca7d45b78b0e197c8aa85b70b713d1636d8601150916ee2c380d70d36197c607863f02f2205c190906908061554a558e8106b654341b18383027218042dd4f3f8df208bc3924ef9990e020442d82c90e492ec61d58bb110b53bde1b58ac89d6310243554e699d9245726d0c81d1b42283a719cfa910b138ae5ab8e1f16112f9e1b5907294374f5c64489e11c564fd475c8be7143538ae5ae8e1d16ad12ee44584ba9c27378458d4ddd864e09426a7cb5b16aa1e1c5b045cf8b9e13ec821807d2001035e44680d698670d9c5714c2987ae4dfa4b1c01700360102337c3ed1de90d1637a922481af19bc40789b501ae258c20192af1d1d035e2c3866f01ae203c4da840b0d3621fc07187db106e005c1a29239201d301e87d877721f6353c3bd46af8c0e4822337cc070d5e203c2c3887f0aaa19ba603c5870cbe478c34d940e802300447bb4a2d8b0e) (ReplayFast.packedGroup 6 0x20745078c891f7230d43be86490926201c5c045cf819208d42a285b7103a283c6448b7d0efa402c37a84928b6f151427a85b710f21b2494d45b78a8a222c1b58b1b062e019444580a10a8a1a6c3ed884d255e207450c88af142a2f345078cc9168a038c58d8b3907da2aac1e08d4306760cf47ce935525162bd410d80e516120bfc449837b04f609cc029823b1b362caa2a2c4f50fb61a6c5f594071b06191c95b8b86846b032411a81bd8d363ddc40b858d037a046418842358d36032444580c100ca184c1a8823502bf0c5c1b585451f660f1c34d8f770e9e217c309881f141e283450c8c891992251466a88af186a0f3c4cf8f090c9209742db81b302be297c1e888ef125241cc19d80e5280a05a4a6a415f99120f3c62b8573192a057a2dbcc89079e3ecc00b80192646254c2b9815f82be0f422a2c36b00ca2b0c52d8613103e283c6448cc9186a3ee41e78828846b184c032869b111603041a88f77168a2ce4779881d20fe28545068a19179a335445785450ff608d22a2c06511162ce45558adb0a8a13ee1f7830326a908d63dc881d142a2f3472089f9141e332462b836b046a13ea2a2d07f0f72102c0d98573102e1a6c42f861312de1cdc1c68cc3047612047fc865d020626f227dc7b9155629cc56d86e30dde0f0419d8bf306120adc3f74235a48208d48e543519eee205c5878a5315162aec58d8b11277e48c41a881b320fe20743dc8a0f142a283450c8c57191227e45e68cd5115e105c1b5923f09f61fec658896f11d62e8c45d898d0bf113ee40e8a15179a39044fc8417143222bc5078c57247e20745068cd5141e322491881b315762a2c529885f19622dc46b486ef137622546bd946c86a32aec529885f07da221c3dc87dd246206cc40e8a1513f2105c5068cd5141e3224658899f1ad22e8c4a689bb131a0ff404683030d2617e2060c69b137203020dec8150d3628ec4c485f10d92097424d415f937624a4477894512be1bb4377889529aa06f4827815f28bd08d628a851718d90326064869b046a129c1a84235846a0324032869b094e03e2064c0c9046a2d6c4458b610f0213ec2a28b191f7221e451386c913ca4f3494d44fb846a2d6c4458b610f021eec27d8b07061637148648ed313ea2c641df89e11c06359227dc23500ca03e411a8a6f15ae019459b8b5b0192222c5b08b4309f61e043dd85b7144e27946c9820304fa28946f88f03165222e473e83150a621a6c3098385080648542e78b55259e2dec1238f608b9f27e494b859b082e3c8c79b82848b6f08d44458b6125fe2d6a27dc7bb0dd615cc3c08531140223e482089d513ea278c51286570caa3c0c6c98f0f1f7216dc8dc83d9280e1fcc6b481f312520a9a1c5c55f1d15032611a80c90d361f8c79a428b862e350a11ac66f0d3608d427d838b102e21fc2e786490515173e2a78555013e1a6c9d994350db513ee11a80c90d3613ec2c688151e3633ec18844fb846a032427d862b13d513ee1c5866f046a0194064869b102e18ac43f8883246231f400d8d0d1fca005c00c93230f720fb41e3898712a600dc27d86eb10160d7c1b288211b623cb450a8a11063e0c742e78bcd1c82226a337c2350d36129a2e7c78d0f1e22f22dbc69b25c1129e40b9378846b0e2c064869b046a163440a85b702ae173c2538b170fd60c4493392df103a0fb45078945279d129e2db88150b1a1a6c25345cf846a0e2c337858d1b0e20745078c890f023ee42e74879902a1a6c84588788b9f2b946aa85cf141d19be11a869b102a03242c685b7094f05e42a28310846b01941c580c90d36217c30984a714c22cd45358ad3162e2d0475c88171b4220745078a15141a28646448cc9128a27e466a88af133e32c41e883cf117a2e8c47789bb121a26346b085310d26159c6d78b05046a19bc9b14daf8e022c5c309824f1bfa50141144d618fc641fc4f5c01b002e00644f54c8b8ace1fb2253c38b094e29841b58065166a2d0440e8a0d19aa28544fc8a0f19122b4c5518a6b0a62210434d885f0c26267c6f68cb11ad22e8c4dd898d080641a490a87b919161df49eb8e710d262c9c2b382350e8638d2349d0f10d2635ca645c81d141e32244cf8a0d19aa28544fc8c571916405487881c51ae532c63cb924a9917472c40f8c8b23712986979838a8d270714349451f8f76472a253c0c90d361f8c31e840702f2147c443438b81921a6c253838b0b1a205478d8e4f19f60c442019266871703242538a610715147e31788030a3d2986064869b14c21d743f1869b0762220c331875d0aaa4ecc1d28dae894f032434d888b16ba1bac3dd838b102a16dc3f58ef30a8a0e3424084a68a8b1a6c20190690aaa1564749929a87172d743dd86eb155629cc56d80651672184c5a2881d0ae60e345078a15141a2864247848d13c22f3445787370a8a0e2c58d454596ba1eec3758065103a28545e68737047627e45078c57168a2ce41c6848d0ae64fbc5558a7315b61a6c40b840320d20c845dd92150fc64da41b1854f02360dec305813d16122dcc36b823d0f0615125f9c3c11fea398a5cfc69b0eba0ec417d888281931a6c0648a1b902e102444148b19e360bec72745cf8f021a6c64489e11c86456445c43b190061a6c3318bf28193027434d888b019216341d88b5b16c21e042e78b191f72289c4f284091f1a))) (q (q (ReplayFast.packedGroup 6 0x194419d82b71ad121a62bd86851ed6173421684de8b2f165c5068c4d10be3f9400d80191a1a005c43483ed07e626a4190836310324c8c3f287c310c61a144d38e3f0c5e27aa434d1110b2f011440e8dda808f006400d8017008e3f942bd8575264631dc50241bd97222982022c597037a4cc4022888f1de6006400b801b1fca34348a6800706160d9c4d4832110260d8c3e183ed0c7721947d19278808b21a499181bd2662006400b801b1fca34342cb914d102601143e1837f205a18ec72889a9064227fc1b1463b86fe204c1b3830b146628e473f88af218a26a4190836307da49e420c8a03077e21647ae86491aba28122cbc1bd06fa01120dec8692646006c00c801700ca203c4468acd0c7617fc3068609140a165c816818706d206f45018d331196006400d8017140a03ac6d28869264615ec2458fcf13d623344d784590dc647647088b9c919b1d043d0894d1819232e6d28869264615ec4e0848b1f9e27ac37a8c0b0f42203469487788c77223400d8019002e18ec4d5880f282918ee434932300ca2b342bd888d101e006400b801b130e254c01b863d13520c5c1b38f731e9228a47058da5205a122c025891d0c7636746de8c728e5f058c0f283f10d0e041c84188cc8c770d9c1e0830b0dda1cbc31d88c31c4e058c0f283f10d0e041c88388ca91870c5c2bd8165020a037c8cc88c3127d18ee24586830ac618ea48ec57b1ace24744928bff19aa349439c8c15020a041c3768dec9a4b32f447e81310ba207843409288913315343428fa487170e2c26548698be6006400d8017008e3f942ef86a10036204400b80191d824cc43e180471fca177c340880b0ae23ae45028d0d1eb60d7c9a783ed06ca0df48168869229a03ac5198a3911320c2c73f88af105e106493c85a5077e349450148998036204400b80191d8216345668fe50ae2370475c8a051cb23bcca09864d11313ae64088eb89daf061c4af4eb98bda3ae2022c01b0032005c409804506424b9275cc5851d81053607b81ef02993a8e51f8673059a0d4a750c6730b793a4e2fe867320a93a2603d8291250139c640086f18f4a47a22bec57d0de2257a71fc3ed002e006400d8987006e3f9468683f707ea0d6440c881306ca4c8c6ed86eb1a46283c50a8cc713c227e45e6868d20361cdc72092db16ed18be032880510020fb45ef82910c5e020427787731ebe1e9c8bb462f80ca4cc41f68fe51a1a01f40b9862f0d020d644098365198e376a71ac81710fe220435292429c07205c76d4dfd8d021a84a4a4ded8e761ce43e38fda9bbb180482642e985d20aec1384daf8ce23bc26d0c7fd06e20cf26cdc6d50dba363e0d481f09b0716bc2de4d7b9026462a6b0c4d90f9e1d621d7c06f035e1bec3948529086e0ebc0404cfd88f648ba67dcacb00ca2b7a668c6850af62762627cc4f23c5330e2ff915498fb0f147ba4c49a05601942494c3d92e612ba249c4930cde2cba60bcf4d16c92f6e94785a7173f2cac22c8b56892719bc76b436190220dfc82e8de30226124c191855706c24a625cbcb650ee2218a5c3d1cd1f760eda5c0c6731c6526f697a89bd076d2dee6768b1488830c9c2204ad58bda161440891891975032e2c288110b7e4d1c065801f19764b042f1479ba3aa2d42001c00327ed01ce3c98072866f024c5a840038946032459d8b591cfe39f456f8aaf14ee000c5b2879b0f221c2c38987f90dd21b9c1138b970b4d000e59d84a301920cdc0018a8d911e382a19bccb316b22cec6918b63094603241eb8b6501262d442ba833694c321643d48caa866f0efc73f8e7d0b4e168c19b86491b1e4022001c93b1cfe2bdc00191129477044c9e24a119e7e02024dec3291bb926ee10d83428c7308943c891b68c6724ec73f8369023a2cec6a180eb0ffa0d0c409821b01262d443048e75161601541128b590e7e39645b2864d0c6616a422484d30e4e18e440386f9072126e6242848916f12626212849092c71a7c98c494d911e21e642b885507c232aa426ccc912be3cec1a1831b105322541ea8d688f1f0f5c67e478d89023a22031c063143d1d8659d902b0b4d1d760408c871d9d111e404880b088d1a6e40e8c4919d11a4e4e98b488d232e845ad40bf80ca02fa337c5750ae62cf232ec81d16c118ae5df8b468bf30dc418d8c168b9f215429386de8b6f153c2ad86dc8a8b16242c589f0899b1cfc3019294898315d45a844938bde2da21d8c59901250d46405904c862330f474d8d30846b0f5c1858e3f083106f61b483d70c9a266a0afcad5163103e662c85e30d661ad406980431fca1f7454640e38fb6126a064cb3b22e22d62060cf95166d019603280930d36019406480c101c602843ed84f50a8a213443f849301f1038e40b80c101c61a6c064887f11061f74a2740e38182038c03280c9037a03e2071c0c1019226e43b040c181921a6c11a80c101421f6c2a2884d10fd0306064823501821a6c2c688151e3622c418881d903aa0ec2060c0e30182130434d80650c26057c1a844c18d3613021d8ca3b1312191c2f8909481c71d3c34d80650cc60ec45cf825d11060fb42db80e30b9e48c463e80170032258c0c38d2307820dac5078a19143a33244578cd118324d8c20c821b229a0bfc26645cf8cc61d745ed93d88b6f4484938885c89271a6c2c68690846b032411a85b70b9e) (ReplayFast.packedGroup 6 0x2c2c401831715be2abc53b84730b5a2cb441d836516fa28945138a2b061624ec4fc88af0fee37ac21083b30aca06e41f78ba313fd3d5637a87230e4a29645048f539baa15543ba47b18dea1e84770872314b228246ea85550f613cde4098f370b0e15147a683651e913d3614c86f50e463bcc6ea8dc89e930f5c3be8f5f16fa28ac45783b307da3cf677781a127393cde37a90af18ea3edc194846d012d3cd689a90a4909b01d419f807906860c6c1ea91f88bf30d9c11286e319823324665870f00ea0cfc28a84530ffa2132195cd55141e332462b80eb06e21e542fc8d1b1b2e1ff419545f981d60dc403c87090bf20d0c0cc91f8839b073c0e683629e471f1488787ec9e0320442fb8ef10bc1114644b845117453bfe0018b2c9de7201c3ba85550ef11486403858f0b1a1dd43bd852109f13bc62c8858f012d33861eb8ce094230ffc94349f18b72413423a8f5f142227c276ec7451daf223c4c0c6091f350316371845308b600b46f8857519ca1f0c67688f9203a218c0ff8a31146a252c4f089f9211e188c86980c50a76226c496898109be1dfc64b8be91a760a9a760c1ff0dc6192c3278bfb117a47e419c870f066207fc1968eb504853ae659589d31649375e6eb83b69ccb24bc8c3440790263b72202c407080a005a71fc6b5002d38462ff8d290b7a41345e3c0f5012d097612e8bc7012d37b60498b5115ee2d6437183d70c9a4a446a08a250c660322017c07d08ba00bc1db4ddb9dfe2e1a6e0c65b1a7d250e2c989429b7b0a649f94da58dda3ef26cecf3d163122c6350880300ca2bb4324864d15ea222c92288b110b2005c2a793250db5363e2c58589012e201c699c473187534a6927931e9a4b11d40404d0da266299a04dc64d167902662ca8593012f025c04d8099002d05b60b68644865706641954d03967619345a84ccd966e19345a64c779f1e179a62ec685169d30662878e8a97e717f482a4b9d9b1e1b525c2c6011d412b36966892f0a99298649a8a1e940b019450287750ee648a403f920c940b01943d187a5241a48a43bd466780ca0bcc9f1877b0f464832262c6670989280e402883893ff2ddc3e28dc493d71d0c1c449af8af631ca4d5c0170d4a3d524d4c6851709269e43c8c870cf20f8c42c49878dea1e8442a87230a52340a4a9c7e9084124ce2f98e58924b102c00b491d90b219e479348cd9892377c49b88cb87820cec46589331895232e8148b328c7b14ac2dc462f8b7216f429587e0895319a4049414b80a612a2023c2a91f3a4d54181917f126224b4450890d0dce08a201bc6a11161006e592877f164d00667808b32802f052c8a680451bb6006c00c8017130e00dc7f28d0d008e4cc41ba8825142a28344fc8bcd189a18f41f683f307ee0fd44d4832106c6206499188cb1d8e269c466868d114a26443f28e5d1b8a18bc28889eb1926159a466c8cb008a376c0a5914d06ea011c66393309197011c3e193308c7b01146ed814b229a0dd40238c5126610f2609387d70a821cea128c7fb06320c6c44d8e2717ee1f6439b40479fca019456680451bb6006c00c8017123a208c50780470af64c8c2ba8c711409011e00d8019002e011c4d786e31dad011e31e8046830f1e8437a90ba808f006400d8017008a376c0a5914d008e281440e8a0f1992315c0328acd0aea1c044c38953006e26a41ba8c1904a2061c1e4821d0892257c2d186ed0c962fca128c0190036005c0238a05008a376c40e8a0f04a2280c0328acd199215d460c81870436257c37086eb0e521e844f54251808a376c00c801b002e011c502881d141e322403289ab1599011e0238ef30c7a01146ed881d141e01945668fe518e24c8c2bd82510ca2006c00b801913520f1c0228ddb029645341ba8945199232240328acd130e254c01b8c19030e232c1e4821d1402257c49486ed1f0e5352128c01b002e00640228e651bb5011e0a5801b0032005c1288065159a3f9431e8817135200d4445814b229a01146ed8375104a283476689eb0dd60e0c02393e48b2f4d8c3dd8e111b89052e466891d0b2e4cc400d8019002e061c0228ddb104228644578a0f19924a2c4a28065159a093c01b814b0af618f44d48c19078237844af833d0176224a0a5c0190036005c0a58a050b2e249499849c1999a362a48ec04506d6376a187c2c7061d052e2cb933100ca2b342ba80451bb62334127801b0032005c01b863d13520dac0c383c11042283c50c8cc912be22bc60c833d2516039444940418b2e4cc40328acd0aea01146ed88cd0036006400b80411fca18f44d4836b030e0f0450e8d47104240b406e8a1906f622bc62e814a919b165c9988065159a01146ed801b0032005c48e8ef3103a283c64488cd140a26ae326863d233d23362cb9331119a24969918fe518e124762cb93310c7a0114466932307da165c99888151bb63f9400d80191a1a005c4d4835906c60dec0c383c1123923362cb93310032006c00b88cd0c7a26a20dec1bd10f123362cb93310036006400b8187008a376c4668a0307da3f9468683c1102e0d641b1837b123b09449c148cd8b2e4cc40328acd0af60fb412780451bb6006c00c8017006e3f94686881d141e322466488cd13520f1c7dc835906ca0dec60c8187205a0adc4af9199112523362cb863d2661232e4c389531a8a061c1eb8b7d0ca6)) (q (ReplayFast.packedGroup 6 0x4e746de81af0c8613d477641ad9ebe05cc4a183290f4a0974272809700de06b42ca835489cb0974a0384f50c8e068c0bd808109ca025a842c57318cd0ca619383289377216c39583bf1375258e2f88962a107119c04b507f8f5611d433d852e90e31a1443892cca0571b6436f86a50add3fc6339885488ff15ec23f4fa58b1219ec67987a9293e0a3c77984f89f33044c56a4f83a1a228ca7adc58526863f02793cbbb080622347bc8f2f0d4e1a947404d6b9ad6086274fcded07c22e4467988549bdb216433e8f269b6f03dc2e14cf78aa62faa62fc0930e421ebc9038c5e976b36ac5da8d8c98bf0df404985ff15792ed63408481261d2e7621a8d2a8e43024c390888f1d3d28b60d58ff08e43223c254c4a90126004442c860725ea1c8451640d18642100c25388810ab64da43f1921d05ea35941de83e301a205fa5cbc88f134d28ee1758b9700b228ea5cbcef1101620441c08d1c947717ec2c2859106fe28ea31cc36716fe0f5c31c8a2494c32984312452595ea2ce48428b2a86af0ef496a83b485d717cc83f85850b1a16442c78ef10ae2204400a85db0d461a7c1ab893310760df41754357802a1a7c35180170bb63bc4405881106ae09146db4357802a1a7c35185f30e9640ac83f85db0b0a16342c8858f1de215c4175cc331dda3d6a086c5b70a9e2e7200ac5f320fe015c2c2858d1de2202c2b888070a4a223c00a837d048e35ec1748219172a086c01780eb021a2cac5cf8c5f204504365ca802f01d637b475c83d706d20d0c49f8c610b4e4a3c22c8b48805f043457b40158b1a41fc2c285711866005457b8af515c60f5c3e1830b1da61df43c0802f15e100562b8858d0b0a41fc619834b1f4a2ce45958b0901d600541e9822118de33dc1a140158b1a41fc1a585710b0a30cc7d28b4f16722cac0758b09009623945cb85a50c9600545b287c315b629cc6b488c113da0bac81088650dd628d43cf835685d741fc5b28adb15560fb41fa83f71f060baa5cbc30b16ca1f0c56d8aab169e29cc4c98999189a27e44918b9710ca46443fa8c6f0d160fd446285651f31239681d864f176a2392175d07f0b0a16342c8858f1de2202c2b888071022126c2ef811905d6524a017c58d0b22163c778880b100e00ba7d2c58d1de216142c8858f1016201c7d28b3b15fa1f0c959877d0f0200bc59a4fa58b1a3bc42c8858f101615c44038e870c9a2d4458087c325661df43c08b4b005f0a646e487751de6425427c87e505f600bc2ef4e738f320f649074c33a86e518c739908b1d0d0d2e1b48c3285d7005c1b2882f06960baca48829323b90bae1758e7395ee001c57242eba8c650dc8458d45144a24ec1758bed04363382175c2eb1f4a4f2a292c5f30b1e204441c837d210639cc2ef81190a4a3d82842cb09002a2d5a7b0d2891ec207c2292c5f3102220e41b2883520fe16142c6858f1016201c29286d50db2157c2a485690a9e2a1499281f10e9611dc42c83b7286e4214a31864d15da422e3268a6315362b2c5a88db5162514962f9881110720d9441a907f0b0a16342c7880b100e34ac84581f10dba14943a5902b0cfd422e32486790352068c0d786dd0b6e0edc2af85490e964216a1b8d45144e27e484287730efa3e1474587c316154216a1b92610e52086c91680330f69420e24d854b013e366a83fcef120fe22342f986a11c9e4f542ac8e73902239cc2ef45219de23d64290507f8b22163c82786b50d66176c7ad504f911a3de2821c7db0fba005a815d02b0f561eb4643888f195621640d3902da66a1b62815c8070b0a163c44792bf10ae19dc65582c921b94086185836910ca28cc51c892111f222bc63783310831403e8048a71111e061a538c8110bda161463a80cb08da2b54069832314e1402e4088932a01320443a08932a0031be49b24fe593f223da7edcd9316693ef626c92ea91f70c5c47d4fbba0422b8a09fc13f06b13e9618b836911953e8e5a4857516653e6e580857515f93e3e5a3857b16a13e365ac8b1d1ee62c2a7bac31715f13dbe1f98b1281b7036c04b4f6b9102077443f48cd962a0c5c4664def9bde2bfa534c1a314d20edc10a829c822b0c5c58e4043822a010a260c4c116753d9e8bd8b4898fb31f487f88969ec34a2403e81a922cd3d56377895f03fe1ce2414c07900ea20a41a147b1964e53b47e5439f873e1ec43134ea5900a17721d7cf67136a3a9400b4187830e0eba773c5f31dcd302e7788c2e93ff215c42c87ad19551f5635287d493e3265461249c9911a204c78d85f30d42102c41c924506962f842ef48ad8c1222342f98b1f167614a66688b2e875f1bd43d08c0b10aa06bc04082c9075e43720c3c7a710aa2f5c29481868fab1a9c00b47b191fe2522194c329012d16ee0ed801687670ecc58e83170e021d3c6bd8b0b0b761df43ea8f5f0f4a2d941e68fb9144a24ec98d80dd01ee22b419e45bb9af61bd439184750f622d947aa866921d216ec84d47b18dea1c9410d8d7b16160ecc58e87b115ee0d9c01986490b7a03dc07989f08f632c741e686f50e4a086c6bd8b0b07660d14596831706da0cec49e892318dd0d16301834487671bd42a283b3045a1c9c2d68d7a87672c742c38803062e1bd458587b116ca0f347aa877d07661c9c10d89c9144a24ec19d836506da20ec3038af687673d7c0c2877d079a) (ReplayFast.packedGroup 6 0x3ac057949c83771e845b08af506ee0fb450c88af091a07940dd841a891b1e843e283ed143222bc56d8aab14e63d7c0c288bb037610621c5c5750c96115472b41bb8f42100c0a7c3c1163503e63d08af50b8a2b6c5558a731ebe061488d81bb038a03ac09640e3801617a4005858509ca03d47af87a30f421bd4544847308da0e2c40a8c1b01f20c4c24d80e3029d0e2e44881a58cea44b40d2902c829f053c3599320829f03d43d186f5241a281410a877a808f15d4325850d1cad002e3d084e50cba283466a87a101ea2d3c2728b61168a3d7c005865d141a31341118b65102e28544fc8a0f18ae15ec56d8aab14e606143be8c15008e17446c585d30d021a1c5958481029e2ce480a87b90f8e41a45bb85491635053e33a8bf308e6363c2fe8b0900aa0e2a023c7a1168a002c57a810509ca2d8407a8b4f0cba28644578a0d189a283c4a28cc90af62aac539874f029e0fb4335840316360f0496e83171ade0e5c3778046829f1e842728b61103a1e845a2800b15ea0414083810301ea2d3c60a857b15b62aac539877d141e2854506894b13f22f34626822316ca12343f687ef1c820c0c5bb88970dde23ac39a85cb114a26440a7448d982a15ec56d8aab0f721f1c77a8e35114a1a043ea8dfd0d7e1b0c4c88d4d0b9a05f4240814f1d162c243a1855109920c94841414f8ace1414287862280171e8407a8b4f09ca2d840058f5e829b03dc33a8d06801707bc5a2857b030a1df400580f70cea18042e184731656122c0a6810306d627020a6c0f70c0219d42e1844903de05340a7804906ca2974257400b823a2d142bd8adb155629cc3808b39103a283c50a8a0d1432315c4fc8bcd189a33544578c1504462d940058ff921e252542e681030c16123453f8b0916e63a2c3e392410ace25944c681c3036e29d253fc05316d929d65d1830906d6107a4b2cff90af62ddc74a896520d6346c2d2864b08bd002e40b8c15128a315c2bd8adb155629cc3408687202a1ee43e38ef520d22ddc1f68b1b0a92174c7aa8e950016059405c8c7d0c9616922a4c48d0e5a2e2418e831f112d139607a87a10efa1bd40ce82a306aa13942a48b4f16722d145b287710d0a3b1c51989a321e21b0459545498e8220ac2a486c18c1235ea2a4c741080e35ec2a488ad166115262a486c115ee2b9c6688aec8d8315241eb8b7d06d229d45124549967a2f2457544e5833a22342034355833a0d162f98d7a86270ca463a42a3833a06b62ff8d7a833b3d7c5248675033a43b41a2419d8f421e8c7af86c11492151407a877d0dea06740d687711d1a38bc5b941ad8dea1e8c7af80f50d8229240ce85450f4a1df4151858506260d540d642a3a1be0a8c3428361800e2c4a0d6c01d0bfe19d44098585225a29fc1b0930f267e06942a581ac86ab15143be8681054506762ff867510260c847028aa10b0a162c04b819d06aa1b5c2b785490a9e2faa1aac29906420d540d0816b076a1adc9978cf686ab4e741aa84e4833b069c0ce8dbc94ff16142f68a890e3620ea524c5450f4203d43608f5f0efa1bd45248b4f0ee250dc7028b7313e631347638865168a0fb479e8ef0949315145248a7f01ea3d7c0c2877d0dea001c66e87c319062df41eb92b3144a287c7698ed1156e293c5438b0115c639fc626864d01d616a48c888650a1a34f61fb88ba99bb15c42ba8e0516252f260758dc094ff15143be8a7e949315143be8a4914ff485c57e4a498a8a03d43be86f5149234fc50f8c4d000e1f0c90b8ec715f22bfc51d8e049493485c58045458f4203d43608f5f030a1df42a284c116762d445b2864d16ca211451588af144e27e45858adf155e3a2c1eb92b306ce0c2c11a85390f8e3a1c85184208a8b292438d8f5f0efa1e845b285ff1512151458586750b860f5c1b380dd14fe3d2408a4a49902629242ff883a94931e845b28f370bfe0eca4d5cc8315ee2d9459d864d108a0f5c4a1c633144920c651580dd115e438c0f08420905b26549dc434599061cfc301847300aa40641a247698c92170a360c80f111a131615883a7936a102c4d543138cea3842158c88d101e3de444087dd0fa906b636b88310db505c65b28b45169e3344595416d96ca1dc466e40f58f4a352c15887a11ebe06b4262816d012e05c407a8c0f22aa1b041f38a4882db0c8c7af87a51a960ac42c3939f02da0c4c00b86f50c8e0e9a189cd4b1e6905b63b4816d1eb10ac62c980650f4206b43be882d12861e840d68f5f0efa0c4c1588fb315250c4e0328b1d06262d92158cd3d056220745068c4d1d190ac63e181850efa211c5e48a5315762c3c40e8cb1142a28346f389f9189a1fb43f782b110c92f263be88450f860f3c845850f1791422e3e181850efa426468c908b2542434a84cc7c3030a1df452f8ac721172e8c40e8a15141a27e462687ed227e218c5238864905b2d845b1882d16310e9e2c980650f4206b43be9437074e51124a1c5930f4a352c0328f5f0f461e842c68697273e19040ce889123ed191e11694be8b2b17842f385f1093513162c384f708da13122c9c7a51a96164c00e85951285164e3d28d4b0c8e025c2c989439c22024a323c6430b0e024a321c81317a506b60d68f5f02e61e946a5869d0d32005c32184f706522842321c4e527f21912272d39d265e2faa1aac5531dd906b67af8173035a)))) (q (q (q (ReplayFast.packedGroup 6 0x439c04e80a111160c5440b840912ce48748678b0e83d728a444581eb0ce6443469a41eb911628a43508fd915ca272458c836b0be201945898b0f0aea2e4c0758d470c920d4c42c86d9190e07ac9924b9393922c640328b13161e15d44458d350c9235247ec8ae49453272458c8a29102a222c350887f0f724c34586806516262c5c5298abb15160dac40f8a1513f22f3480d90b31fb2102c77d8ae50dd6385c07a84850bd22c3c2ba91731a920c6418d864f172528a66ce89c980ca2c4c4458b1717922c544e48b11145215ec5868beb06a6216464381a71f3e1a044e58f790db6153c77d4beb91162f2458a8a29161a27245888b170c9219cc5878a8d15ca3574a05899297931c044458d350ce62c3c324870111162c5c70589c915ca2c446ae89991782345c7c58af916db18247014ae9902e270a53ac231195529764108a0f191219546fd8c6c94831e541e98227236928461fb8e48940b0c6c072833e8b3f1fe43fe859e9387222c1d389b50faa220a4b3ca3f1fe20efc3be8bb888a340d4386870b043e11424b2c5eb24492396750867301ee0a1c64388cd9a523cfc07948b18c0216f414380f2909715bc2a5869f118d1fae2fa8fc08f4712942d1472d9326287c2d2884b16711ad64448f2e84834074120466b9fea32a2333c34b119909d6371827481a3019406840e981d2239232ec0ff26c1196e3718f228b97019467e4591908230a2182c0650609163e07f94828b173bc463b454982de384211ac367046914860eb87ea8a0f008480044e586d23382264c6eb1ac112361918d1c884f3bc4a51439b8132512a134c2691f49008e032802287233bc41c8435780ca440a192c32114210a1e2c4904c84d3109c04c416f8b1209a207fc32301fd025e0b7809682eb05d404b4117822e025a078c0f1012d03ce079809682f705ec04b40d981b2025a069c0d3012d033e067809684d3162c04b40cd819a025a07fc325012d035606a8096816f02dc04b401f803e03fa0bfc01f02fd060e00f8182803b00740bf41bb803a060a08dc01d023505b61b9905a829f2c246378b2a821b2c043268afc81c7196c94840af9de2202c40c80af06be0d749ea80e30b22163c6108ef10b0a201c4b192fd17d9038e6fb8a3a815f3bc42c8880b00ca046405784031776083c96b8210815f02bc2c281130ae21c040718db915ca2c3c0758d470b0a2c3c0328b130226176c08c85d91de220643268b1b01ea4f5498640e38232164408985db0bb2040c77881f30b0a163c40585711032038c443891129261f6c032810d06e20c5c40f90e7141e285c5518b4b166a2c145358da5225603ac6a4949d197e192c7c0410d95c64eec57840e39de207cc2c2881907da4f540718ae907820dac07a88b1191a2bd2071d09301c503d6445810d2489038e2b883c1062e0dac5498a5b103e4b748398a0f14321bb406f8cc9115e2254748936325164cf2057c5d90b0a044c05785db0232040c2c78591101615c440c8af3166e03d40718b1881eb01942018a4106ad038e1b480eb00ca2d341e083171c420cf45b0893f18c232f42d2812d0c92078444586d8815f20645098a3a808320542ef85e30d6a1acc290400b8f4213945b0800b01c606ec07a8b4f167215d42e28adb15561df440e8a1513f202bc32580470716395c74587f70fda2cac2248b0906061ee43b887c50f861d0c07c86a1029e05b402081b3114a270c34a40418dea0104290866718b105b62b584970991053e40e85750c96395c2838269141d03e63b88815029d02be3d084e516c2038c59c881d141a313450a89f9001606ec07a8f5f030a1df40b68815015e1fbc07c83ed029f1a8477a40f989ca28544fc877d0fde1ee450c88af00161e845b086a120d24d5458d40af8efa1e847af818501ea2d8440e8a1513f22834626816d141e251456d8aab14e60c244608d69126202bc3dc87c5117603e434081c7038241a470940f98f421ee440a881d01ea2d3c2ba8aab14e61a8407c84810e5a177477881f3029e41a458d414f941e252c506857502c64d9c216862881f31e8440a8ef507da0c241818a15179a283c4a280f5169e1d3c7aa828721ae2c6c0b1814f073502be3d08adb155629cc7af81850e021df45b080f5169e0c2445e848d1176207450a89f90fda157c0368991130a285c65e8a0f1296315c2ba874f015e1a040e0856701f207bc36b86491cae152431340f98f420c241818af506ee03e2057c7a115b62aac5398f5f030a1c043be8b6101ea2d3c18488bd091a207450a89f90fda157c0368991130a2834626816d142e32f42ba874f0ace1a842e586490dae07840f78af506ee02ba2e5c81d141e252c2ba8e570c46152622584de891b207450a89f90fda259c507894b0aea158c12a85330a6a0e3437786ed0c52117c44d80bb1a3505b65a78adb155629cc5b2877102da464469e87ee83771e8459c8b6101ea2d3c56d8aab14e63d7c0c2877d103a285450689f9189a06ec5b2877102da46443f687ef07ee011c45d41bb8be21e845b08b39103a28544fc80f5169e2b6c5558a731ebe06143be8b2b0716123435081ba891b1ee43ee87db0fda1fbc00b8563036622ea0ddc7a116c203d45a78b2b0716205440e8a17197a28544fc857515b62aac5398f5f030a1df444385f515ea0ddc0dd91cb0fde158c45d81e5015f) (ReplayFast.packedGroup 6 0x2bac2ff8b2f00ca2cf43048b210d72004c11983ed10be3124446834f16822a5c52f8ac7265203ac1e08d43126e24fc61b893518c237841cb85a50b4e185c30e827f050639b21c3c6b9002608cc42f85f30bfe3124304860d111a203c032834f08121f54223887f0f720e1c2038d35105a19244198f971d3920ce4648ae6870f08cc20487d5111a203c43f87b90816005c298834f0d72004c42f85f30bfe3124304860d00ca20b44198ae7164e1bac18b838690670d2c74e87fb0dd61bb45518ad314d62d2c5788b0500960f0439788c31c5a03a44cd8e270a26414456e482d963e2cc476c8317135d111e446834f0d7217cc2ff86090c1a004c42f8c4900ca111c5958b5d0e5b122c16746b9880608ca27ecd21166908ce2f9860d111a203c158823311023de49b4849f8faa1a9417a8321153a4872119cc090562217c2f985ff18921824306888d00ca004c1198447893e210418b83cd088e2c9c58f8ae70dd61e0432680eb1bbe1cb2223c49f09163f3c27e84470c9a101c55a449f96460c5c24f44fd859e2cd224fd3951695111e5a58b3515e22c141b68e208467004c158885f0be617fc6248609046651a45ae8c7713a908ce60482b10be617fc304860d111a1ad47bc87d50d4a1ae417c885910aa0b341df849f1ef21a0435a93690f72004c42f8c49101e019469a8ebd105a101c27e82330696111c4198837062e487408185db0ba220348a889a0906f202418a8727089220dc5788aed08fe2b9a41bd1d9166a3e7c58f4447906e0d6c1ac871b088e034a63bc31714012ad65a98a951569316e57680eb166130262f985ff05622cbc62d860d15d62d040328b3d01d64a3c73f8c0898b70ac42f98b410dd6183457585ff165e019459e860916422a5c52f8ac710be3124446880f168a3de43ea86b905a2216442a83bf0efa03ac06893291b4634bc64384070696061457f8d43009624f449f892313ca32f463788b9026608840f28fbc985309f41dd4c239b8a30867178ec697f315ec34381070ba1033e06a80cf02a12fb634f8fe697d720643518e7685c71ce4171873495630fdc5584bc98bda0dfc06546b38d6638fa45ac8b503a6007245ad4ef03a605fa3ebc8032345143e4008f92824f049c3eb928288a301ac28b850f08a23f8445a45ab88b21fe46c08d59044a089c10f8fcd116635a428b85110b5612cc075804c94e317d45b449e98fae310204ac68b012923b63718cc11912257c6bb8ca4898b0f5c94844559b76168c82291fa8547363c912429f83b2046a0d2c5a711da04ba009c29f034a2c3c0498b1300261cfc151864d1dae2c6a151c29f0026182439f8e83163a1f0c1518ae5034a024c5898b0f14a62aec075836908aa2c444088df712662c6c1be83d71a8a2be435e80b11d0a2894515830b25660fd43fd8df1115e46ec739879723521cd222acd5d19a6088a151c01319060a7a009c1a501262c4c587829f054619340098b1a854706945878093162615d414f801316360f5c6a28a25143e28ac73f8c4d115e356c57284551c162be402c888d06160d9c58e84210446078470d8b10834b0a7c26282a30dea06942cfc73f0711069614f81a5111a2c742cf8af9098a1bd41518b0d13d22c442458a711792475c6688b129793112410d871f10562b940258c2318dd29c64f48b11161a167c57c8367034a223c58d83d7053e131437a82a3111a2c743e191e30e522c4c10d8223146624ec6f891b311d527a60d285ff13d23e647ad49e9853e29c426247b58206175a262c1a5111a2c743e1888f0b3e1ed20d2c59f1f12069458e8f5d069e2c5c3dd87b4869f204c26241a5853e204c2ff8835189e2c4c2668b0d1f1220e42cf87c312ce1ed437a8cd11622032c23a846d0e3e2b540d2808113920d3c14780ff0431272608b8ad4899b13344f4459f835a0a7e14f89c91eba167a5c9c88d101e1a846388e9b261d28a622480ca853f204c4e4809317262c745898b0f162a0a7c5868a29162217cc9e98b1b111e516c72c429f8aea182458e881315ca2c549e987c316363b6c4478af9069640bc14f8faf123a03ac3be83bf10aa0d0c3248c5a93932e4c9e989c897272e4c2cfc59f16292e4e57481ea94531a143718d009437181c41d48898e821c9222ac88908aa27265468b1a88ab183422a488987022fe222acd7b27a5004e04980131112101c0c381ea8027004c447840680272c745898af9161e204c5298abb1516223c705818715ca2c5c22a8b0d0e7e004a22ac6eb06ce0c2c3e185750096408407483f507ee272422a844b143624f451a88f723220c6c9654a1b93f22f343fa84a51c2d272607585750b4e264c4cc8c4d17fe377c4bc919119fe09424b3c88f1c163d7236cc0ff18e9167e3808b1b27a618e457c8b6d0e022c6c5bf8a251cfa4f4c5868e53161e0df46e14597843e167c79d41eb8db21f5458b89c903d62c4458c888b06d60194589857b14a62aec54586eb0f76348c8738a0f142a286418d831913c227e45e688af102e406c70b8ba11c82220c247889711360fb4489892d0b2e090c8e2808906063fb40c882408db3222c50d89c916322c5c0f58b110d021b641688065162615ec5298a8b06d61eec69190e7142a0c6418d8bcd1742390408446d993922c6458b81eb16220194589857b06ea0c2c40f8a15141a28644fc8cd5115e)) (q (ReplayFast.packedGroup 6 0x1cb6508892f19b11b761fb81e526711ae62ff888f107219cc5c091290d723d7235ac7bd1695072608381c88d4f1eec593467f8e2e16fa33ac7c30f7600545af46678f762d7212ec5ff240e20ea05ec813064202f42c388131c0a42c412e817b064a191481e801721f239e20dec88f03791866229870e848b028412291308b9f1ef470e45b7901616e22d9c095118a1f4c8be452da13e2e1a253c0ef001216ca215c4830856466c09084ae893f1a0c3438bf688174b4411142ff8f921a2466342b188da1ca211bc07f0f5633c2048c3d701220ac4787409187ae2cd45a58b0515a62a8c11b929106ce18e411a830b144e287c5158c8d0b2227e462688af16b62a440f081b905fe48b4a6e8dc50fea25f435e8685232249dc3cb855f0d022d0446285f313161b7436b85670946024217fcb35046e2c141b383d7191a00545ad42b1944a32cc6918a2713ca287c3c086eb10fa22e45278ab7150e2c047cd8b0709b2136c158801516150ac6626897d1bbe025418d831916f108de086864d10fa2d2a048c5f31476204435d85e11a62223c048924f0a5a2e744088c25175a1bdc08b40918be628ec40886bb0bc234c40d4888f00fe01ec11b81170dee10d404880cb0cfd08de4088bd2805f16140d485f3056200bc35d86710cea32ec987904722ae16fa017c1a9232644b4017843508f201f4570949915a900be0d4912d232643ec158888f0b0a17cc40880151a62178c1c0869f0d4601f403d80170f6e11e49378021046e00bc540883a85df2d945ac80d78c722c2a017c0dd00ae2044417874b1f860924138802f00260ba417f82ef0eee4f5c20580d716c9102e18b83c107e60da419e8ccf08310e065cc8ae1084d0d3e0d485f31022464c89691f10dbe4dc442542b1902217cc41c921b1f8d09ae2c285f322b507465b28b5901922d44371864d1a8106a640882330352223c28d41a994760ac40d485f310222fac3f5869f03a106a611980151476004c0d48b571cc2120453841a9802608cc00a882b05620e042f98811241228ec5f5811314e21fac0d490950d021a7c1358cf91a0a0d649a183ed17c23aa47dc9237144a28c44358efe856320ac3a58233905620442f98ffb00b228ec705882f022606a668585e0802b223470580148337278430c88b8806f2b842e14015911a0d3c0cd86a1006e08cc741873f111a00545f58d311ec2152c6cd419b833600dc1198e830e821cfc03282b115fe2bec5808b051e062754644849f1eea4bfc0d48b0885630ac45a0887d15d600dc1198e830e7e2c8444686a7168a2e5c7ae801326522cbc1e090db01d624fc6308cbd0b4a349c32481e10b9e40aa158c19b006e08cc741873f00ca0ac42058b2315ce15ec3dd887d16562e5c7ae8013105a0c5c1e087ff1282436a205c40b03360ac443e86a70e5a0ac601b82331d061cfc0328aa315a629ac5a58b2715e215ec245804b093e004c18b872f03522d7447b8ddf135e25e450f893701ea12bc61a8513218d06a6446880f088e1ee44d7419b806e08cc74187410e7e1fec0cd86eb164e2c145a08af116ba127c7ae80131db20f04711419b911a203c119803710723a0c3a0806508161fec1b283c70dd61bb43778aa315a629ac5a58b0516822bc4461872f112e228444a893101ea4acc3cb87991f0e35a4a6a81e701ce194c61b819a81eb1f1c7334037806e223440782331072486c7414037893e019401b85b709262234407823310720d945b684a701ea1f543ee81a900260ac43398d348b6f06a42db8f73081516de33389e3135a16dc0d48b6d094e03d43ea87dd0d0200dc3dc888d00ca2bfc5278ab7150e2c04582857b25fe2fa4584849f002634d43248d3a8ccf06a4446880f046620e41b28b6d094e03d43ea87dd1f2e00dc0328667044a2bfc580857b11f2127c7ba45b7911a203c119883906ca2db425380f50faa1f747cb8037035201945128667044a2bfc580857b0b6d199e49d8e7d0e1a1df49eb887910ae454c00945b7943e129c07a87d50fba3e5c9f2840b893e004a188c0d91b3d03d6253904f111a0c441a78233111a203c77d93691c1603d2188d04f08062234407823310720d945b68037035201941a780130563199c18b840a806f129c119888d101e1a8441c8311006e027c2b589630b6e04f46cd403786221a8444680371e024f547bc4037911a129c1588037002d0ac69b481d905610c46446880f0d4228ec18846a780ca124c7ae8b450af62d3a205d3d71f2e1a9c2bd840b16011a9e6ef89c7143e1c345bf95048ccf2d045a287871bdd129e446880f10fe3abc3ea4447a6823dac757801688172d3c62a8b4a835308cc446880f069e2d4c24f8013094e0fb420487d50352272c5ab883906fa2c0c9ab92fe8353129c204840b002e1f5424f8013062e22341a782330b6e153c2238f970daa19240d481f1151a2d5c9eb9040894f223440784a70d4a220a253c49f00260f04446834f0466203c25386b516ae2a5441c837d24c9129e119888d101e3de425386a706fe3a04501835a894f22341a78b530466111c7bc8f1b0d022cfc7cf8b25094e0df441f44a7911a0d3c7cb849f10be16443338f5d16ad127e446880f08063c9c25388811e360dfc353849e8d734bd42e181470b9d111e0328b491f4615ec5c98b3e870f1b8c22c8c6311f508ce2f983870c1a) (ReplayFast.packedGroup 6 0x2d3c59c8af516ba0c2c2ba80eb04b20a546f883b323ca1f44327864b090235a426885b30abe396a14acb0906162b6c55589f714660a545b943b39cfe37c42d4878d23c90d466418055069e1cfc00882c9012602445a78b4516ba00945198e7f134652e4789844909024b1215ec6f505790c1e5a5864d16690c162b6847109a50b2637a873f033a024c15ec7250e462824238846710510a563fa919112fa16cc288914a84b30c1c1e9822113ee24ec1a1420b87da44f20aac6f51dc21e8450487231ea61de206bc5890b7a16e407b8b83188d00dea3e8bac803f0f3474240118006035c5ac8187002217cc2ff860d0fad004600180d716b2151401b801f0042000c06b8b59030e1bd40088093064e0a646e487751052155422e91e10fc9004608a800301ae2d640c38013006e2cec5b283d716160d9c00f81f300222b7c53b8aaf01262d44260864d252230cc11a8e85006628940d483ef07e2039407682211cfe268c5a38c15089d00de00180d716b2061c5b2803707ae2c2c1b3801f06161bd42a2815504362824103820b04b204541d99313102620bc7354259841637243ba85550fca0bec8f091d32739055600f80210006035c5ac86f523ae1ca423a8155053220a20aac0d716b2000c37a872908ea00dc392882f104e475c00f8021064620a414a820f06b60d7c0ec840c803f000c06b8b590a8a000c06b8b59030e2d942cf801f02aa0af45a880930592330a0aac00301ae2d6437a8187006e2c2c18583670b3e007c12c801116ca0f5c02c815501ba0b2411a8e8507da0c544078dda8593024c32f847b01e505561eb83670616351451588af084207841bf815484b32d941eb811504b21c948eb8827105e2d4415e8d4510623a1215ec6490c9a2cec0b7846d01e616f212cc71f1055007e00880d716b2167c001818716ca00dc1eb8b0b06ce0c2c37a80591f6e2eb43948827105e01ec16482bd04360c140098115014a00cc989891f12ae19241f68259084208ec0f0835b02aa03fc1a8801e860b01ec1828dcc8b3f000c06b8b59030e2d941eb8b0b06ce0c2c37a8011165a2bdc2cf8bad0e520b2415e821b18de247c4918cc9014a256c19d801308320c546a9459f95ee000c06b8b59030e2d941eb86f50b3e038c0b78e0481c72cec04980eb01c62d422cfc4490006035c5ac818716ca0f5c58583670022004c08a859f167650fc07591d91b523a145a38a7d16a1167e2248b0b00222cb402580370006035c5ac846d0766209c627882f01fe272401a8b471f1e040c2458c3d0ba500de00180d716b2061c5b286f500222cb45858adf14ee2abc2cf85ff0a8a20b45a3848b1026382c41a834b15ee313c1eb804b16a2203c0098115118600dc0b78837089212bc4ba8c89199236946a28b7d1aea513241bc7290b72086c3248032806f000c06b8b59030e2d942cf85ff1c160d2c57b83d7105a2d1c4098835189e2d4437a8545101e004c4618011165a2c2c025848b004200dc414811507ae1bd45858adf14ee2abc504828f0e5202042248185095e25d46448cc91b4a3514a268b7c806f17fc03e84750ce200da407c8131c0a0c84550816f053220a4779880e906724140f4482d81ae2d642cf8003002217fc40888390b0a2f2423690b11391167e00180d716b2061c5b28b3b1c162bdc0498b510982167a3ebcaf718922cec5b2809316a2167e3268e86830f223c766818681af000c0088b2d1616035c5b281bd00260894511893d124631bc41642ef88921c04596829720da301a008c59f0022223c17740118b3e0bbc00181bd0c1200445468f5d0fad167e39f8981111e2d9400186f50a8a167c0498b3b16a219346418af707ae250c6a248298eea1de42aa84f8901f117409947d789823e3236fcf570fc91abe4e98b0288ff30843fa40118022024a119c007002504ce1da840107fe005a001cb5f0266289473e823300062cb476e8b0b1a2e2d641a7c73f1dad000e5af8133144a39f40018b0b1a2e2d6425182331be224ec7818b471476223c5cb85f30352004c08a8beb15ee0f046a18b3b0ce60d3a001c6df046604cc5128003111e11fc3578f5c8dbf08cc0998a251be22d7c80486de846704cc5128df116be08cc5a38f03165a1f5c5b28133144a0f5c3198af71cea42fc17747d796be17fc40787d71659203e1198b47026628946f88f0316bd08ce1198b5f101e00bc5b283d70be635eca6e480f8be61f5e7128b6510fa2c2a119cb5f16ca1e040998a251cfa024c5a88233165a1f5c40789ab16b1203e2f988111a2e2f3c58547d796ca2bdc1eb86328467024c5a88b3b1cfe128c001823323ea2bda36fcf03168d11fe339888f0fae38cc69a413382662cec4b38b5f25fe2d9219bc107020a2de2099c59916be19d419b880f16ca2d44260888f08fe20a45cb87410e7e2cb43758a8d16162bdc02583730616004c08a83c101d626bca3d8b47127a24fc2f989f918c232f43fa85a50266157c32481e10dbd20a65af8b590efe1b944148b2d0fa620b65468af6905319d45af877f15be29dc55787451616332c1b38225151a271c4e88af717c625040758e1d140a136c26b882888ff2d445af86751dae2cb48058b47105a2e5c08a847e905b2d1c5af8b590efe19d48318b2c866f2d7c3c08599108a193419b480f80ca1c845b247d381d6368a3c3c37f1435))) (q (q (ReplayFast.packedGroup 6 0x16643c88cc9062e0e144af882d049e31eca228aaf0f822d64829833d103e10c421480dd094e28544138979214e2cb205fc0090b3232241e688491f72145c93185ef199202fc1fc802b031a0dbca63418d817e0fe46448fb90f220f3442492631e1e25140c640c78dea475a05fc385108232240778fb90efa1e441e688490012166428b92630bde332418b8a6f169a4d345aa86f5017e1c9410d8341032e1962004cc890bde03bc0048a6f014a2cdc1e8892911de267c5b1839d079a21247dc894519920c5c63d80c70682167407281bf12be0ab41cc4009873a32240528fb90f22498c1e68f0f109225141fc8009167631ec0c6c0c7031a425c23081f7250a24b2063c02b19123ee43c883cd1092145c9318f0f0bde251418b88a311821f3447a890f1262257c1148461018e151a004c3f9005632247dc8791079a212428b92631e1e17bc4a28cc9062e267c1e888c111de24a44878461037e0cf41b782290012151e0fb93fc837f32244cf83cd10923ee44a283170b3a03944af8169037e151a1fccc89079a02944248fb90a2e498c78785ef128a332418b8e9106820dc401481971146230445e88f511b224c4253859d01ca257c2a382ad155e4ae2156c3f907f60ab483745479b5a4f3c2cf82ac873b32241e680ef014a21247dc851724c63c3c2f7894519920c5c30992910ca6333459d8a5b1526228c46088bd11b224c463d839d1d220d041b884a6873b32241e688490ca63ee428b85ef128a0c5c4188888814b17bc4a28cc919120f3418b8fb91092145c052836b1856300c19e8f17056e228c46088f5121e24c41ce8f0f08c202ec2a381692522186c549895f188620b22a3c08907e245fc6d6439d99120f344248cc9014a0dac78b85ef062e30ac7dc851718060adc4608931128a3c3c1ce8461879a0c5c1cc909705ba45fa1cecc891f723324052836b18060adc1e688491e2e251418b8c2b0a2e17bc45188d9118224c419e85991e1e129c3c88659121e01b44b4861b12be20b40fd86ed1f0e118401c8768814b21fc05283ed107d029664483cd108203bc4248fb90a2e29bc0328b4d0ca617bc9318ba310fe0fc455383ef16ee14c4666879116aa0e149a686f5118224c497f877d128a332418b8c03067a02948bf80dd08e6281c1ce886b16521ee430e86171686158c8838546907f03bc64483cd109201945a686531f72145c2f78a6f24c6230449888a311b24bfc9488ccd0c922514664831706ca0d9c1b48af3094e378c1a0883f11131f344af487f9912210407780651f721e445aa8385269a1bd43be89451b5a4f3c13e81570eea1de43ed87dd1baa005c052836920722bca435c649225a333241fc06501de20fc64483cd10923ee428b85ef128a332418b836b1ade30ac78b82b70cb222f42bd8a97106120fe5a6857b168520ee3718b3e906f2a9c5378b789063186c7e481f7212d03be00a80ee8f9b0adc995882c8eef154c3bb40ef8f9a03bc5ac8c8929611f363e688310bfe024a418c7cd01de32241e6801516a24a442ff8b3a8f9b03bc6bd8015002119fe403867e8b3f02240b440ef991235144a283f3279e06345be85171b5a0c5c84485ef19920f342cf80290176230445e8d69121e24c446b88ef16fe1f34748836901de470c2ce816901120ab44af47cd83ee08a46a2818d07e64bfc7ce917f12aa02243e58c4d02d2185c69c459f867a0d041b3802b03ee23045bf859e8bdf332464483cd062e02a40558831158617bc56b881b16fa0fcc6a2877d083a19244aa8b7f25fe31345678ad30f9a1bd406e833d06820d9c10d8889156d206e00a8ade8f9b2fd456392cd19862b2a2f7ccc9079a0c5c53c8c890bde2b2c02f805b010a021c02e80830f9a4d7c4188ac3062e1b8c4af857b107e2b1a2f7c831158632241e68587109219242de9259089217bc4108a1512f217f482c45ef8b0e16f41b88ab3148a17bc55f8d1120f91f3664483cd107621243248fb90efa20c45618acb0b0e206c3e68371156602fc3008ddd21ca23348aa47cd90622b0c41d8acb22122afc64483cd19f6212432480a7010e0214041805f00b602b402e8cc9062e0cf441b80dd0dc21bd48969373158e122c3e6897a907720ec2bd8ac710622b0c6648c89079a0c5c1b58d45067a19249a8483f9c1a44b241dc31712be1b841b5883790622b0c052844908e6207c50a897920b120c66448c350b321934565883101262b5a418c64d15960f3418b8a1d156620c42b98d87158d20c618b83cd0c9a32247dc877d10362b2c6648c5712be20c4072834104361c1456780bf1faa1caa418c31712be32247dc80850106016c4a2883111e624b40b482ad212d20c618b895f14f6290c95c482d8e0a3ed2413c4730bfa16fc2e188070c9247bc394476986da0f3418b833d01ba436c8cc8a3d1aea414c5498a9f104600fc50a8979095e2a3c23985fd0ed23512214c429202d1f5e3298c8c8fa30dec01847c180222c2c1b78b62873702641cd8fdf0c891e3640e862b988a1fda2d1c6e9063a377a2cfc90f0451151650c88af19660c0c94e83ef0f820a04469447b8ffa0c648fc85a28767202418a8bca86a3403460f434f80421bf441442c9847e1f641fa89d6852b18ac7b3868504b3274c5a7409185920d3c1a88c830bee0d2c02a873f094600443e18093012229cc5558adb1612) (ReplayFast.packedGroup 6 0x197c01140a596aa0cbc5ad403f86be0a7c1ad403d916a178a01dc69f017d00e60538a9704b62044052803d007e00e437086eb0dc62a8c54f835500761cec3dc83f91102393c9f186b2807300f401c901d13ba249c01d8a9f0152407401d8a9f13b6307412d80a5014e2a5c1be883d151e029c54b825b014a00e401f8c81206e2a4a01dc9dd13b632f41a28a9304b602940538a97007200ec7be840715062a1c075862c868b249c12d80a5014e2a5c01e80391f8e32043a083651ace2a1a12dcaa704b62abc40e80a7152e2054052803f142a2f3470b83af1545096e0538a9704b610a412d80a7152e0d14218c69f0fd50d161a280a7152e096c08985f50fd62fac340801706d6327435544299de20ff41a2c345150d0ff640c837b09190d161ba834484b72a0c6aa8a15179a10a2052c3fd155e019454d80a7152e096c553803d007e0dac75d881f153e283c50a8c89179a407439d86e10dd61ee455180a518362a4c262888b15550296664832101fe2a2c05283c100162dbc1d94429807a00fca2843fd84b62a9c1b5825b154e0d1601e803f0f86423212dc25b153e005455789d3111e2aaa12dc0c704b62a1c1b3803d007200fc3e1873b17b2359a12dc0a7068a2a5a0bad05f046233ca053c25b153615ec01e803b007e029c55381750bae26945e6873b002a0fe63e18aae85df3e0c11140a7814e096e12d8aa7007600fc1fc8a8f05de179454943f9807a00ec01f881d142a28345e68cd50e721fe46c542ef84b62a9c01e803f22121a6c54f425b80ca2abc01e8039007e024c2c385ff23c6197c22487c30e76276c60e87211556274c54f9055230105d634280c7802a000a054c25b150d029e54d857b171a449a043c299052205d40b584ed0101021604f813281070d8c1ae837b14a1017e62e8b4480bb016c01380391229016e0548ad700b6024c565805f00ba2b7a02fc0a9002a2b5a02dc0a915ae031c55b805b158e3d8c053405d80b60bbc563405b81522b5c0638ab706fa0ff40548ad71022020c042805d010e016c02f80c7156e005444785f315be2b6c7a383f887fb02a47868ad687f3274c9af43d18bd611cc6c78a88873b201c77882070e490e1e30088e4857b1dfc8e542ad9b1e41520a5c743252902b604b80808157222c43c40a986d6031c55b80ab0152208450a8a19115e3c2420f8387077e0f041f68adb15760c841db814b055a02b456f42ad902e4c340df414b86d6208450a814b015a205c56f414b84760dac4108a19115e0e1c56d8a15179a02b45d0814a837f0d6c3e8836282ef0b0431740ad93f202b20a5cad313862b7a084c0ff08ca16da056c0ab015a3c82063c17715ae0dd4063817715ae1f0c8e490d2818f2b7c0bb8ad7015602b40848adb06de0ab40a580c7037e207c567823b15762b4c50a86f508060c844fc88170fea1fdc1b187b90efa1dd43b99069052e154c2dd4109908205dc56b83750106021402e805f015602a40568d23142a286408489f9115e08943fa8e8b1e12107c3dd83c10f3e0ff44a889ee82ef206c15e8adb0f8605dc8698acf13e631347288b97157505de3e190d313ee2484127870106ce05da177c7c3015602b423f40a7957e122c05580a7015a005456f87c321a611fc4fb8acb12ee024c8f1844909590af605580ad057a27dc3fa87c310350af615e8977157e41f417782bd03510bbe15e82ef12ee239c55f80a915660e7456190591452497a1cec0eb1a4d0bbe4bb88e7014e02a492f85fb0bda2acc561836d1c1d0af630482ad159e1cfc15e821b05de27f4457881314260d941c3c3d71e110bbe05580ad0fee1fd43be90310ce90af61568acf0e7e093c05580ad05de24844fb87f70fea1df433a87c315be019415e42efa03e0d9455e42ad815602b41128791194a46f43fb41d188ca16e20dfc0ab015a1e040df41098212207a0dfc62b103d052e05580a706de4582084c89f203d03be447891c81c72d3c7898b44818f002488e40458102493c65a40119a922bda001c813000600440228edd16ca0f5c3048b3b01262d449488a250c662bdc0298a2713f239f43a2837d097a2d643c89297194a112410d814b247609ea022c0111ec6000e06380110e82000c4158af68007031c0018b6507ae0114071400380221d0444789870005031e4098109168e17cc07780c682132cb40228b3b012613045a8881316b2000c077810916ca06f428d8b1d15ee063607583868213193455c40ef808a024c59d888f03a1011640980110bfe4c24084888f16ca011459680110e822d640178791168e3e3c07741098bfe204c063c0c7107103be371848b0022093c53b8aaf111e2d944768b7d07ae2754512921319d239f43cd91ad0e160c6c2268108818f0df40084045808a2d6406385930005031e008865f01de031c00140ef845a08c42a44045a3c6161c32f85ff00221c0462f90fb273e41ec852929b008a2d1c177877d1b92172a05fc6a3002d002605280ef0bde25146648c89079a210418b83851f72212478792630efa145c3c880090b3202fc3098653031a3a441a0802901ba2e8c45188c111b224c4253837102460db45538b63269a2d5458386f513d621ac5948b430af623c48438acc831b02fc4a28c89079a03bc0528f0f24c621247dc85170bde194c01588c1126211840b2861b121e228c46c821b0012)) (q (ReplayFast.packedGroup 6 0xdbe1b784d28bdb201c2de454b86f63adc1af44d3844a319213bc36b20ca2d0212cc37b1e650886077881d169903be00a807184ee088400181871602031c5a48f6f00e22d2c077825884ef0efc11083e70442000c7b78013030e2c040638b49151a0c2c576837308324a4c4ac4221844206f413b44cd8f9212b213bc1871602031c5a48b4b0cea4d620c3c2771082061c59880c71026134c00a8e590c1217cc00184cd1645134e26982771026223ca0a44d38e8a2c8c13b8841030e2cc406380150be6000c266cb3d0f86056213bc0150443000c5a780c70d25061e0638b49002a000c0c3888f04b1061e2ff8813282904ee14f80f4818f031c09d8b010f860d9c0c382771be2320c1bf8b2303522cf4245873b047608841f691151edd08861108b4f02762c04185863a84ef088409d8b0106162d3c4fb8a2514661fd46e290d522d614445a5813b04422d3c5318e5110ca31a4009862d033a2cc20c3c13b160208845a78a6315da0dcc18587c304ee25f44328863030e248c490895b13ee46ec6e287f521aa1e5c13cc29f0c2d061e576813b1602061c42f805506c22c8c02587c3044209dc43283ed1ca2004c1b98b4f18de359c10d823b222a20bc43e92b304f22d2a1b0c0910e7e180c23984cf09a61b2c8c9427790be088409d8b0115da0dcc3e1830b169e298c51a8a3913f222bc6e287f521aa45ac8dd877d0f2e2d2c12d86f50dba49e41b083f5101e12340488563164506b65048cf4833b1bd40ce880e8277204c09d860d1ff504ee0d68b310d822c8c3a08221169e204c5318aed00ae316c1b4837d1dce2cf424987650f360c543fd8013027609dc11d87c3091639bc68f8cb88443223c0c3c015000617b459e840704422d3c2668b230916152c7b7931d030e2d2a2f6c221169e101c00a84cd1efa403c33a80031602152c4d980128a9708845cb8b4e8443101c58080150006204c26682211efa0bac43e836115822d2a110c407002a13345918b3d00062c04420881314c60d841b3832104422df497f92630efa1e5c5a586f518ea203c2b88b3111e2382c316865915da316c3c78e7f1be2323c396844b04a1088659e8a1f189a28445128df1127624841eb836714c6482c1108f8915da012c8cc8d67017e1f0c7204221967a287c6268a1112fa482c2468a2b115e28944908e7f06ce0c2c5318b3109262d9c7058aed18de46ec110825a899b133404842e783fe080c173450597aa129a191d3c3275905d6140827f10fd053e0a78af4807f0c8c01f40cb902617b40ba8d7b0a0a11b4065450581fe045c01a44cf88e6133c269854b1822406491243d186aa27b43cf417582ea11b45e441758b0a2f2432189c882b71d0c87683d1190e05d2083c7c30d0a3b1c5198a35146e37c4676842d0a7627e43e187ef0b361fb418485050ace262c4c6896b091a0a7c248815b03ca0fdc08388d091af1f0c61148d387da4c72427c84f29c62e0a467c46d065123362e185bf19e63eb40b748c98bc245b482344098812249244ac15d10fd13763a6872a85af12348a542d581ee06c2155c6fd0ef1001600282538dd61f0c5c78863146628c46f889e10e6a14ec45c400599b636ac80282d5149a071c253833908c2261425687c31172364c0028a25144e37c465989f91b32207c3f781fd04a6090a002c847108a066415585090c2a0a7c00284dc85ab1bac3e182d5146a3f2c16b82dd112a45aa16ac7c313f22f343f782d51b3123163e18a15141a27e462682d70fdd0e6e0bd839a918319d483342b5856a22fe0cc859e917b027419084010cd904e60a181390b7d22ee54a8844914b2d8c6188b5891472d846c48b548627161c236831326dd22861af835d0476493244fc1131d624af244dc7c71df9225e14c8bf0912b53444fa48938982096a0acca6302b22d22446c48d04b5222637192508c7b200c927863d010120de57d8aff19a22c023e6c05f0ee20e846ff8ed480b7016c41b447b80b61f3201cc05b007211ea2d5c03900b616aa24fc03900b6127a228c03900b6114219bc03900b60cda440c03900b649b22d9c03900b616ca22ac05b0072115207ac03900b603d243fc05b00723ef2435c03900b63b02195c03900b60caa039c05b00e517e601c805b0bf121a601c805b1371213602d80391099094602d803904a120fe02d803910d120f601c805b23f11e3e01c805b0f1d20c602d8039187120b601c90149037016c79c48118072016c731424180b609023e8c0391f011d9601c805b0ec90b7e02d803905bd1f0601c805b11751e6e01c805b1b69056602d81588ed300e49b3430180b600e4180469b80b64e92335c05b00723d9232cc03900b646c2319c05b0072233a316c03900b64692315c03900b63e1a16cc05b00720b6230ec0391551186e01c8fc88c2f00e452345fb80b639122f7c05b2351175e01c8fcc8b9700e481a45bb80b600e482945b780b600e4335459f80b61962227c03900b6113a2c9c0391141003e01c800e8a9300e444b454780b600e47d3451b8072016c7d544ed8072226a260c039112912b601c805b16ed129e01c805b17ed123602d80391189118601c805b114910a601c805b117d023e01c805b011d0fe602d88a286ab016c460406d80b601b21a2c05b11790a7e02d8ba284b7016c6b440bf80b6389a054c0391125029e2ad86b68047) (ReplayFast.packedGroup 6 0x20e41b28a8d002a000c1e083f3127e33246308957218a106c0f0912300e215d41be8fbb15f506f600a8023111e12a40388b97037a017c001832104fe08fc00a888f095201c40de867510261ae45cb800308c60df441c85f30a5109fe33a8813164e2c949ac8afb06fa20e469686851132040c450423f802a008c44784a900e2017c5cb894d0efa06f433a8813151a000c13f82a71606308c11f8b3e854f204c1be883919a234ba13fc015111e12a40388575129a1df40de8b970006204c22c827f15e22ab471e89c715c631341be8025107217cc575427f9f2e1f4a11fc74b126508ce26d84d704fe224a08fc2f70005017e0118a8d0046223c409860910720d9472c87450e7e005439080710946000c66f811f1f2e19d402f8b0516062b8c3bf8253000e004c35c8afd1f3603ac0658319063608cc2e7844513c60fd41fb8df10a0a3662119c77f04a6136c26b81070a9225b44c684910ace24e202fc023023e19d430488131cb21d1439f80150006017c5a994f31f5e1df44a6411f8c12204c72c8745002a000c0de823280bf223c409860910720d9466f8e590e8a1cfc00a872100e2128c001874f0f7a3e5c02f831906360c5c009894d0efa047c9c687ef04a6325c4fb89f50d1637c44f082510e6a10b43ac411f8f7a345c4e38cc117c627d42e78be909b2136c26b80a38a9213b44c6892d0ace0a9c3f8405f802a000c3de888f1026182441c836519be39643a2872100e2128c02f8233002a000c40986091cb21cfc3a78f970f7a1c844a686b90efa3e8c7f28dc480bf1dfc68b9145138e15ec2c0858317fe2f8c675823d099220ba011c0a300be17dc712802281971b8c4af8ddf13aa28c449b812719ca25f404a80790a09008e06580a3002a008c5ab950516122ce404980710aea128c5b28a730ee2038c6608f3b21822fec88f84530d2617e2071c6e313aa27d45188127047e218c345848d1b8a0c2c4c5842e80bf032c0498b4500be00540388b650ee23b1a02fcb45002a2d9451989a301c6123c0118b5701962ce45a2801500e228cc73f825d28722d9402f81231cfa29cc08f8bfb053d047e0118b5701962ce45a2801500e228cc73f825d28722d9402f81231cfa2fec08f425d88b6192c6df41239462252c5198e7f0c9e16940c48624823f2d1400a807116ca28cc4d1854d020628e44578a3500be032ca1c8b3900462d5c539811f04ba2bd208fc25b1cfe1cb408287c1095a18743e583f511f20b9c41e85a70246047c20f425d802a032ca1c802316ae204c1bf8b650dc61dc447c83151141053e04a8cad0959028e051801504ba01c459580cb1672008c5ab8b650dc61dc44d481a91689028e0658b39002a0974038857500462e7c5958b5716ca2bd402b852501d6169c4c98999133a2ffc5e088af029e408c18a821b06620cb4963837d10260d6c13883ed01450b26123889684bb032c0494101820207a20a7c01501962ce40118b5701261b8c5d98070826311844c841018852241a065c1010046005406584a30261032e0a78b09002a008c5ab8b6502020b2403886e30ee2032c57a8a7305be33ac11e825d168a45d4720833711310b7e5b282c906161dc45e68df1146a27dc8c880951b8a1fd42468793229509762c2801516ca008c75c86030196053c584830b00aa1dc44098481118e1a044318a3513f237143fa93d70abe2a642c741dd832205c62b3806d1321053e7b1810100460054098c02f02e1040600a8b650046040475c87711ec618d400a8b650046040475c8f630cbe02f4a1b410180462d5c00a87710196128c01791e30742112465b85ff145e4f5a065c02316ae032c3718015158a1dc4409860f16562d940d48b450f9a12e46c240cb80460054409837f02620c84065877102021df412e4131802a50da065c02316ae54141bf88130f0e181c2cc80cb0b0a3f045b481132102155c1af812f83ba335a065c01500e22c240118b450e96008c5ab801516ca29cc251822305be28ca011c0150046032c2ff8d7b286d032e00a8b6500464ccc1b080cb168a2cac59c809310e201c2011c0cb002a008c5b2805f025d008e409809323c6008c2c3846d017a2f4c1cd412f864200545b28813025e28cc6d58b5d18ea005406583610262024c0b8413181960d8400a858702e104be0658b4506c22cac40989a31be235342b88c7528d1032e2f98d7b019503861b988e7124204bc0988d6701c2079405f40cb86c206a457a8b2b1612012c00a877101962ce45b282eb06da03ac3218103025e238c626814f09023bac698414f81962ce41b081a915ea03ac584836d1656012c3218103025e23a45e688130be6005404980710aea0bac25e87711cf6053a321c81306c2032c59c85f303522bd45958015012601c42ba8b0900960bac1b680eb097a1dc45b290330bc2178c3408481240a053e1b081a90196248c5e691e514921ca410d814e897b11240d28103231d032e1b081a90196161432143618e7e005440984bd0c120df49888361106920be2a490ca8f1f081c126476588063b0a36ecb6116b61bac3dd88aa886f1bdc21b87228d9724ac25646c1834222d2349c0e501da224a33dd1ed0fce356232cc80b100e361424587b919d21dd411d8d6a8c772d648328b5e8b63233406e88070b621ca442d821b077e3212269c67b19e619a497a81810881))))) (q (q (q (q (ReplayFast.packedGroup 6 0x332427280ef169a2cc40758c570b4a195c53186551912498c1a2890d0b4e031c0068453004608a2063c0eb18ae169432b865519120dc4664926304b60f5c19e919903f2130204dc09b165d008e1ba881f06162864457802324f1009e350906880470dd4185881f143222bc0ce8a1513f204ec4918027141a335432480c721aa39746e2825b053e157c4218903131a10840f081b903d208d466381a91a06193401185350ac643345918b3d0d4217c436b40238046123211ac98d0c2e14dc011c2e10046159a0d4c3750616207c50c88af142a27e40ce80c71b8a210c21081b90276248c01390d5053e240c0f481e104b639745068cd5198e340c11a8493165e17342e88535024a06a211ac55f0c921a8436b85f1163e158c02581a9a0f212320cec3db2909031e1ba881f142a27e409d830b1246009c50c88af018e06e41eb842082771e5c60c4027804e00ac12f40c785ca0dd440f8a1513f2283c64480c71d161e6409d40cf853e0e52063c7e70a72211c24683d904b502f60f4842080470de47f74015802a008a058c7dd0d65029e64380f71199024e97a909b14ea3b82031c4d70c96188a02fc3fd1de101662f59386806f08c482f402f85323bbc22e834e802b017c00a80030162001c0098059006e204c420802f100e161c0b7880f05324ddc9718dcc805f00dc02f8015000602c4003801310260c84550884100b200bc5df85ff215e381406380bd0d02029c0318eb9012616f424580ef170e0fb4433892f1e2502f600a80370bfe016400180b1000e004c02f802f10260c8455090af1c0a031c4208bbf017a303c75c874b01de0a54245882b00c6127441b85b908923c4c4b990a6818f000c4208bbf02f60a5406340bd864221046078325052a018c2de80f3178e2e1c200801703e23d02053ce05102642bc1908aa1002a000c1eb85ff10821a04063832500c616f42dc80bd178e2e1c23783ed080202045d78017014e0a443be877680c719249278d4500c64732063c15702f6033407785ed0af619245308d44805f00540018007002617fc409802f0b0a2fb4857832117d60e445508017269e163c192909f225a09ac31b40b1806e17fc7128037002a000c02f805910823ae40178bbf012603bc1118e6501dd024e32f91e31986161c05e91c680bf016401b8841152a2df450f8c4d0126317c00a8003193e017c14a4093802a000c02c89d30b21017e7b1802e80b300dc2ff8d7b006e0f5c00a80031082001c0098059018e06743e1805f012629ac58283670616061c9078797016228c451a8a391912252c4fc88af1a8a1fd454892790ca60fdc1fa83f9068a4dcc47a89070d1214cc0f48a33127637c411e861b0c524b4c0b340b1812a4644763897d10c64dcc5a08681030a2fd482e90471975024e97f887d144a287c6f88c4d1d8e2ed457f409183ca0fdc4ae405f802a000c3e180070026016406383d70bfe204c324924f1a8a02c435e82a5144a289c50f8a2b07ee0fd434086850d1224846f889f913ca313445781bd095a24ac02f8aff160a231c3c086eb1b2612048e2873c80bf0f5c1b38cc5061621f46e2842116821e5c82e825b03ce2bc202cc5ff1026197c8f1858706260a1c612817a806f024c11a805f047e2bf400a80031662204c13f873f28c601643e1887d256602441908b350efa18340d4837f18ea1bd44f880cf0872110c01b427f80be2cc4415809180be2bf400a8003102621f40489463166a2c7c1908cd118ea0bac597423f80be2cc420388ad1af508d600a805f10822e520f6c1ff0a0906f604a91910919061e1848e7282a7005c34f8d9a823f07b4088815280bf017c0c3811f002a000c2cc8841012603bc24e85750c9a03ac4cb8bda830f047c02f88410b32005400181a9012603bc75c8cd1177d047e00a823f046a1d041d880ef0c9a017c001811f030e09fc306837f07ae13145128a1f145639fc62688af012a15d440985a5208a037407690e3037a078457f836729a509fe5758cd115cd061e08e8186846b08fc3a083b101de017c51d81a90696131451588af144e27e45128e7f07ae1d04326805f002a000c409827f064231d433a8417054e08d418592b307ea0fdc8b587f508421e5c5938af10ac6079c9b942a78e222b8a13fc64d0aea005400180131ab64314571423f876203bc02f823f1476204c00a85f31af620ac001800700260c8463a87c30e223b8a11fc82b0762061a0dec685189a24d4633814f0c4a329c0b3418781de017c00a80030c9a15d42628a25143e39fc4d18c4d012a356c326857515d62b9c93e92730a9a41141fa881a80bf182400a805f0b3238940484071967e18e457f405f8c1238942cc809301de193425180150006351450f8c4d144e27e4357830b13a608d43b583f707ea37148c8848d0fea1e5c8a54023837a008c02f80150006004c4478407000d017e0de802300be2a347ae80150006004c1e08317151a223c0388b25166640a46648957218a2c0c1538721030d063618b8e51178a28cc51888f913c215d431085cf166901c6009823f04fe0c5c00a800307e62a3439080710cde2224590818d15d509fe11f8b1f165e0054001872119a201c211fc01500060f0418b83f3111e204c2f9883906ca08fc1be8c4b0c622bf211fc88f102617cc41c8365151a0c5c11f837d119508fe44788130be6) (ReplayFast.packedGroup 6 0x330450a89f91246216c3be81cb160244a45068c4d179a278419084490e0e07c4a2382c902de2a242f48cef167907c65a586b504163f2a03bcb3110b61df40778b4d06d600d4591881f141e33246608a410e02298c27180771b661c4c1ea87fb0dca1ba422b8345067e2d2c276944701be04d457641cb86163f841128e551d1504d603e860101ee170c06b8478806b2cc401a8b490dc604d40e581f10ce63ab405d80ef169a2d245a5877f16a2094c3dd8b1310b64d641df92f506d6348c1539195198e30c44628319167a1a3c28241f1856a2d3a0e5c0ef169a2d2411081cb169e0eb43c882c313a62f044fc8bcd0b362d4432d8361162641a43dc90431fae30c40d9818b0a09072e2fe8b49026a072c92781091d5a074442d86fd01762c4c97a83e3053237242378bab05ee15542e182191dda1f945708239088e1aaa0e5c07b03962d3c1029447039b0f8421641cb81de2d3411083ad13a62d4440b836116260c84834840305221ee43ed84470c3e30c209acb49026a072c3d482cd05822d3c4e9832e839704d45a485fd0442493c08481cd169e1edc4e98daf16a20d8458990690806410c3b181cb07790736927877d0bfa1e9c5c181cd03a305bc0e882de839b03bc5a681cd1c32170a0e6c7e1035636f421641358efa03bc5a685fd04422d2c3d78ec90f7619cc08483890f6618f46d7846f0b72170c7eb816f1602091c0e681f106f604d41af4389859a0b047518b51085a03bc5a683b5055b0fb4526403581de2d3459880350efa0ab43d687a5059a0b045a78b4b000a0cbe5a883611aca2c4a156cb31006a1df42fe924f055a2fcc580816f01de2d3405d8d23162628544fc8fc51b8a2d2c3dc87c30eca2d4201ac47301de2d342fe8035249e0ab45f985c31602201c06e83750e52086c69185b1141e0e245a7403588e617f40778b4d006e2c041ba832f08861ca440088090df21bdc33f9499085e00d2221c5fd01de2d3410d822f02de3a4c86c8d23169e0374507838987ae31fa197c037160211cc1c48f4b100e2d2c749887d169d00de3a18036856b03bc5a683ad103e283c6448cc10e02298c5a588bb065e362407e82b4885f03cc1c1432d875a03bc5a68b3d14c619bc4cf832c817f02fc203d29f0a0908862178b510faa03bc5a68443167a0884203849d11162d3c1d68821141e32244f0836116260c8425c84a906fb0df45a444b9969e0eb40778b4d14c62d2c3c0851f171622e429991b889530a5c37a8bde893b3abc5a8449381ae03ca223c3210266111636083bc88871a845a8842f8d0203bc6f38b4c844308841ff842c84430fb43ea8b510d02326411044078f7203bc5a68a63080e2d4435087d5167a1f745a5842f169e0eb43c08b8b0d62207a217c0bb01a22c4a216c0bb1625101e3dc868101de2d344318a3319660eb440f43d98afe257a1e7d02710510f1e093863286a30b8431942a7969603bc5a68b490dca1dfc832881f20e636cc2248a0d06020d4459840ad875a06141ef8849108e267c0cb877d0f222cc41a18b4902de0a9c10d86f518ea1ca47388d24810f0a5c1488087002e13a47a180ac8767205c22343b1801231aa155c67100fe200c31e85b90a3a0aaa1d6c0ef06d62d32161c0ef1a1e2d32151c7430dea0a8a15ece4101521cdc0fa8549254905a61908b011662316c0728fb1167a1f0c054873722ea05a210ec0dd01ce03b45768b3102de2e120fbc3b5077a0f8c45a41b58d820ed2068c88b102e2ba406840bb81de2d341c28221141e28546648009179a35bc5a780bb07da0fc47b783ef16a22ba49868b4b167a08741858e171742123c0b4c1f50a0902ee1e080ef169a0dac1108a19115e106c18b8a0f19920cf40c78f9d08324a2c6b7894514c60e5c6f081f7036a02ec16982c302d223cc47a890d07f210a411485610f7e0af210ec3851ede2d4440b83c1062e03bc5a6836b14c60eb48c6881f02762f9c5078a1514322d3c66489f9115e222c6b78deb08422ba45dc821d031e2d2c3be857d0f063ab44088b30875b0e147b78b51102e0f0418b80ef169a0dac531881f20e60d845078a1514322d3c66489f9115e222c6b7842115d2063c5a58bb90f061df423d8ead1b622cc21cdc7f50fde0adc288829e872b1bbc276439181de207c5a6437f8caa0dac63688210a2a2dd21bec79107ae03bc9198b4c86f3283466a8a1513f2328412a8ebf23950d8603280ef169a002468a413b878e03bc5a68a6306160dd4646881f0046283c50a8a190b3232244fc88af079e04ec0ce859e869f2d240328b58865b20845068c6714ba2232189c3271b9d0bde3bc8775154a155474042eb8df234ca173c3d70db90b7e0b785b90b7a11bc5e38080842b023c4a740d3983620544438775075a16143ba8773284a085484a846d01a6179a153c8cf07650a563718ce905c61412024c6e30f8628cc51a8e7d124237c44fc870f04be33b43fa844900923b7a13fc45b08a633042fc8bfb0d2509ae14385bd0b7203cc07b84750df23be211fc8f90a8d08d68928b3683f303bc5a680231662195c32a8a6310861e640fc829f1226207c50c88af0372207c50c88af142a2f345078cc9067646cc18c8eb504861cda0fccb310cae298c32a8799068a24343c880ef169a008c23d822906322b242ce8b7083731fa407a81a9883206e421040c79662)) (q (ReplayFast.packedGroup 6 0x285c65e8a0d189a28545e6859914c605545a48181039a0d8c081811315da316c09681e503e2070c0ac41f18f861fec18c831b12fa21a439a41cd81de2d341568b5082ab0dac40f8a1512f2283c6648c57198229040aa41c381de2d34017836b103e285c65e80350b32040c0898aed18b6104450e418181de2d3405d8b1306422d441b5881f142a2f3401a823b03022d2c35a93c2830320643d08c75073a4bf47784159969e2c8c0778b4d01762c4c190803510322d44017836b103e28644578a0d189a28544bc8a0f1992315c6608a631f964a2c5a5815516921e8463a8ef105323d3477992fd1dda07dc1b1415588b216aca4e8d1b1cae0394228869a827703bc5a6802f16020dd440f8a0f191216640118e43169604ec58980350442298c0aa8b5120d2410c5368e37080635943b18eef0eda29420aac375103e28346268a1513f2283c64481870f8632c44cf886510c625f413c8e5c811b1c346ac82af02e100e6253831f09d900d601c8b4f006a03bc5a6802f167a19bc531836b017620845898a0f141a286462b8c4d19aa22bc91f815502b22d2404689a70cee1eac445885b16a20efc923927508321f0434781b70ba105660aa80ef169a0dac0178035167a20845078c57143222bc91f8cc9198200e43378a6314821a6c79d845482ab03bc5a6836b005e20845078cc10a0602345a48793019f116c94b408d81de2d3405d8b1300722d3c97a832106d620845068c4d006a27fc4458b511f962d2c84d87a10dea19e465583cf05221b142798132807300e401a83ad01de2d340178b3d1042286445791c1141a31345078c8916a228444be832c807300e401a83ad01de2d340178b3d1042286445791c1141e315c91f866f0b3208845318361162641a482181b306fe031c0679338807303bc5a683ad1042283c64492ff169500d601a8b4f06fa1c040778b4d005e2cf41d68821141a335403b8035169e28545e689f9141e315c33785990072023418182e505c21fd43f7924103f231b4720873b0f46117c782856680ef070c0e38ff8807300e401a8b4f00ee03bc448836110be00bc5a68b3d075a2084337859903f20de410a4039806a2d3c0778d63169900d601780ef169a2cf403b83ad104228545e68a0f18ae28341f6859914c6222c5a883f507ee3dbc19080350c9219e465586770d9e1b246dd9013054a4734792818101ba087462d88b50d6a441453f9085160208f4227403580ee222c5a88f6f07ee0fd4420802f01de2d3459e83ad1042283c6648c57198219bc5318159077e21441f092f50a0605545a4803514820b7c34d803882ab2cf4380850301de2d344108a19115e28545e689f9141e08843e18e41039a093c185823d1cba10842af81e10dae07c42518c930e9a05545a541f19992315c0178a631646182c5768c8f25a61f420e6c02f01de2d344108a0f199216645808169164611c42b687431376316c305921882d328346268a15179a07c20acc07711162d441fb83f5075a056201ac07711162d447b783f707ea00bc0778b4d167a0eb44108a0f1992315c66083ed0cde298c5a48a4106f200d4256923d081e0a7c920878c82b3216c3be8841005e03bc5a68b3d104228544fc8a0f18ae19bc3e18379239612344169241131606142b38c8702b101de0778b4d06d60b0c5a7816900ee0734655407787da088403b875716a101de0b482cd05862d3c01780ef169a2cf44108a0f1992315c66083ed0cde298c1fa83f71ede4ba497a8b490a06290401a909d05be01dc10280399b76404c01c883085bf4f7c0768709109900d60778b4d005e2cf44108a0f198233245208a15179a315c337859914c60de4271848d006a129a0b4c2c3169e0b7c42c4035843e08940b4803485bf0b0c5a780ef169a208450789e107da0884655875705bd0b361618b4f01de2d344108a1513f2283c4f083ed04420efc20782cd19560b7c44288570f723ca216fc3ed16a23dbc19083b51e4a27fc13e8b4b0d6a2fa45a442cd877e0b0c42c8b4e85870f5c0778b4d1042283c6448849005e16640fc8846856b0fdc319405f80be1faa153c817074e220a105d4431a3508162d080750d3501de72b870f044e1a6a01acdbb00ea169c289845304b613b418d8ff2805f2cc41d680ef169a00d4591881f141a335450a8bcd01762c4c0178b510442205c190835720d2100c59e87b909163c74027873a805f1f0c1c88a15141a31344318bcd10ca1f0c01780ef169a00d4591823d07ee0fd4127874d00ee2d2453189f91cba37142b186170efa18cc4758e41104a1b843fc87fb0a92283c39289c10172332410d833e805f03bc5a6881f142a28345e68c4d005e2d3c62883f701de2d344be803516462cc411087c310c607c459e85af0c6617a482e88191afe14c446441f18f86461424588eb015b1cec3778504805f03bc5a680351646207c50a8bcd141e332464480bb162632cc59880771692298c42083d724c63c3c16c8d4516fa2d2c1f6877d0f2e1bd4017859f02de02b40cb8c2f0f722b2459e87fb11d501de4e98b4f01762c4c03b83e301de2d3401a8b2306d6207c50a8bcd1662081411086e30f8633b44758481167a17a482e8819070244b203bc0ef169a0dac40f8a0f19822cc45a7820510b61df494b80ef169a02ec5898b4f1662081403b821b006a2c8c1b5881f141e) (ReplayFast.packedGroup 6 0xf641738017100e1ee42ad85590bce06bc23983d70511009e1908403102e026c1b18027041e0bc41d5866c804f0c8420183bd03424b8c00a809b0642100c40b810d1b8e009c1de81a102ae0efc1ae836506c603ec032885f0a421d3401a817f049a036405082f9243a41a434086bb17e6046a086c32108060ef40d083bf102e026c1ae836506c608ec07d8065021a154412382610a420fac1ec872b02fe005c3dc855b0ab2112406c85e7035a00dc144c01505122d6c5a1830d16510a264108a15179a0c8a0d6c06510be31240d68821141e32244248f0f060d06b600a8b5b199a2ef459b410d802a0c8420183bd03420efc40b809b06ba0d941b180fb00ca0434290803502fe3a0490e81ad019a41a435d86bf0e4a17b40118b5b278e2c1a08dcc4900460dba086c4030642019404f80a1006a0932013c32108060ef440b836300ca043401a94fd004d043640b8520804f205c190840306c63a04013409b88060c84032809b088a0ed204dc01506420194201811b03b60bd41e782f1021a0edc1df8bbb06ca41a4340828904fa040c07d885f0d761afc350842d06f62e1c36e85db0b9231244108a0f141a322466a88490ba2026a216c01506ca01942218eb7050e1b74011c81f141e32240118848821b046c03288b5034653bc0ab83210806076c1788bbb06ca0bd41e790690d0203ec40b802f10be1afc3508287240631241b7881f141e252c3128023804604321b7c01500ca00bc5ad83d7199a2984787429d802a4f445ad41db8cda0a7403d88b48237100c1908065027a0a4c08d413da6f600d208dc7d520d20a341908065080608e45dd811b022204f40a18455002d046e13e87d520d20c84032840304722eec1b280fb26d2076c1ab811a83b700543dc82e7035f01944108a0f035e0c1c6b141af93c23224032802f1a8a19343c08fda81f7100c190806501f6076c83481af006a0a4c3ea41af802a0c842018817035e0d8c11d942c835f100c190806506de005408181db20d21a0407d8b6108060c8403280a1088e0bc41448bbb06ca06bc6eb94ef116a068c3508b4523fe372c0a18287167106be03284030142111c14483eb002a076c1e780650806028422382f117760d94144810320d21a045b081ab035e114475b811302860a1c21644518206176c00a868116c21afc35085c9085b2d146e58b3883b7100c19081db085a1144934866c88a3019445a807b03423b146b241db81f6100c190881700ca00d410781db06c500d61da80350779076e1908065080608e45dd80fb0f722d7413e828d05ea005c0ed84510236050c09e845586fa0cbc534801d19c511461908065080608e45dd844f8226110e00a838283b700545b0832100ca100c11c8bbb06ca1bac08181f314e600bc1bd8af50236207c1ab8a0f142a285c59c89e113f232f42ba875f20362e94873831b056103ee07d81db26d241a207dc4030642205c1b1842d20d23cac0eb80fa885b005440b832108060d741b2836304762d845ae87b91751020e0888082810f1dd40438772882312a41ecc7d5110d0f3e40b8ea68773181426743ad8f86441a1d3c065005d05d63ad81750eb10e4637191f329610e26125803a87030824830437f8d960a1204bc809012d0df62ad854f0dad00f614883b507722024194947d173610f401e436f8cda22d41b0c07b034212ea197c1af07d508e610784450421084e1899305042608e2189c6fd06250cb62ae8016812f1bec3b3809707750b368d5872285870c5c0b188f925550ace014802b0685004e0098b188007000c5b142b189b6135c44941d199e60742157c4931b050ab63bc87750aaa04ca13cc36b245506561128e1f06de0cec0ca807284431bf44e6421d8bf60c6c1ec41fd848607f40068d78840b093c1c18ffe83f30f545d292d3021507de2f590d883c71fe43838d1a839b1bdc15841c3856e283c6648a0d1fe6096c1e886e3043e175c6ef4181863613b20acc7370e761bb4248413b885226fa077cef1018f0a6477940bb8cfa134a01ac1a1003900be0ac80ef169a00bc1b5881f141e332405d8b13006a1664110832101a22d3c1eb813b00be2bb462d8da1018d05660778b4d005e0dac40f8a17197a28545e680bb162600d42cc822116a205643e1818103c607dc0f08aed18b6430a0c0c1cd006a05642f88b51030220640778b4d005e0dac40f8a15179a27e405d8b130442298c3e181e315da070c39a84810bba15c46a4949d0c92144c36b869b0abe0aca0e1c0ef169a088401a80bb16260dac40f8a15179a05645a887c303ee1fec0e18c5083ef17c4190881912c6177c2f084811de21cec776861e83c717c419088190fd6044c77889630bbe3bb42408ba6839b00d40ac85f101de2d3405d8b13064220645a8802f06d6207c5068c4d142a2f345078cc90b8a08847f987fb12fa07340f181e711022bb41f6811306c6177c11d8b6a839b03bc5a6802f06d6207c5068c4d16a2283c6648ff312fa1fec1ea8a19115e28545e680350b8a106c1fb83c71bcd05660c0802f01de2d345318b2300ce05620c0c0ef169a00bc1b5881f141e32242cc8d4503f22df2033c36b103e28644578a0f1992019c1ea8ff301da32143fe83190636346c6a384590896064c260842112120c2c1144159969e00bc0778b4d164602ec5898321006a20645a8836b103e))) (q (q (ReplayFast.packedGroup 6 0x18ac1cf45f7928e28cc2ff44b18026046c19e84b1126e15cc61b813d0422139c2fb45ff87320e5c0b1815d0ea20a0412d886d0d1212322fbc1570a250c8e07f83231fb90be617c905c8be702641b045ed8df23aca1bfc2dd06fd176e10283628bb3123427a45c98a0617247f645d182de4be401080d5840e08b422180d48b9309f497a83b48b77008c00944f58f0a1e0c12d41cd839a05ea03cc0eb06d23fcc6fa807904b61c242eb85a6897713d425d80168b570d84a46802e8b433f7c74c94010a2516763028cb48b23186c1a2458f9296163c26d86228b1f252c4af908f063a18aa2c6d0b1064d16265a087811689161e0d1877f014915fe98182188afb2d043bf8b3e81ab00fc06a835e8ab71e040d14557891a01ca2aac6eb0f9e3102202cef101de101477742a7854e26d43ea45538e461ca43a18a088aa30dc41c1800915e9152e2ba91f3252112c618b84b0808f20745078c570a6e490402386328a8f1fbc28887f48a7f07bc27286d68a7300ec02f452d99da37cc1114529845a0b22292c60b00a6132c8cb856d0ad60ba497a813284ff00b413f40718ffa01c2091c553024507260f281c8810f088404340058f0200121d7c815075d148603d86c48a3f184c35b401d8c2600720ddc613037505fe309817e8307184c0c144ff8c2613fa27cc61309f114063098500805f191401745138c8200ba0bdc17b005d13c6278802e82e705cc017417982f200ba27bc669005d13ae275802e89eb1ab401744f38d3a00ba277c699005d139e34b802e89cb199401744e38cc600ba26ec661005d134e32f802e897b13d401744bb8d5200ba25cc4e7005d12a627b802e893b13bc0174099813200ba249c58d005d11ee2c3802e88c70acc2dd439b80560e6a074c57501d1117e3de93588247182c4fd40678aea048a030c06100cd072634381c888af0dac52044559c5605f2022c5fd0089018e2ba8062805300a4349433781fe152a000c001066d1146016883c888f00b43e843278076479a02cc5c500b10b2619382c8888b00ac23d442f8b0a2592099c3210265091604e8244829b18140a6442d8df2191a1fec5891bb90fae37c8c3a83ef16140fb40bb864e02ea1d9c88b076509a6134816e879f34640d643839b72004a1c0c36b0005073e0e7932486df0dac0d7432f87fa3bc4538412f9f6204bc19743618c7e00ba179c11307fa3bc43f58a7100760924355832f05e60bec40480ff087a1dea198c36b02f90cbe40c811306f60d7a102c6f70df2045a00ac01504090c8e00a842e846b005411a4311802a2292186c01509b90c1e00a86dc85f3005444f405b802a016a17ac01521690bc600a8d9c85cf0054348415f802a057a060c01501810a7600a8f94851300548b14261802a3fda126c015193508e600a93a084230054a114209802a4d320edc01528e9075e00a944483830054a7341bf802a4bf20dac015112106be00a8b06835b005453741a3802a2d6a0bec01516c1050600a8b28827b00545a14139802a184208dc015166d043600a8af281f700543a640d9802a1d1a052c01516a9026e00a874880e3188c31381c12281019600a8b6116362d5c7c88b08806b0c84a78852c804f00546f88cb3103e1a42011c02708060c8440b8065006a0274011836302fa0bc41da83bd062206840bf4023806a02842018065088e0bd483486a1002a00d403280a10806111c13e811b002a00d404d8027102e01940508403088e0bd483493d7014a1afc35d868105e22eec1b281030642008c90183b7170e0efc2de8e691e5a372c5a24023802a205c1908035013620340138f9700ca0284201844727ae0bc45dd8365052600bc32e83831c56207c21d859100e2283c09c8db30af6257c19880228137005401380650142100c22382f520d2029435f86c30d020bc45dd8365052609f4017857101aa05bc21c843f0bb605041bd84cb01361a9c33380711aa20b9a052c09d0142100c1908065079e487417a8446806b0054190840303460edc1df803500ca036440b813d042e203407d8027021a2d845aa8d4f160e211c5128e7d044a0292086c01506420194201803501b208e45dd81a3076e0d9440b813d042e203407d857104fa0a340818b87065e0e0c0898143132a360c40f810d141a41a466a86810ba1068e1908065080600d406c823917760d9440b813d042e203407d827d0206009c01788b50346067c08690690d021acc2ed89950286170c22481ad103e16bc5068cd51ed106b600a92c8821b005401387b927ae043408dc2e716c104367cb881f141e27843ad8b051c3e2d4a07dc065021a338c07d88b4821b100c40b891106f6176c83487b906ca0c84032813d04fa009c1df811b27ae043208dc01516c22d6c9738b54821b207c7968a0f16ba14fca6840fb8806205c488837b0bb641a41908065047204f410b820903a606fc54281a3226217641be40d98cda076c0da4035804e100c190881700ca0d8c01a82470cda1484188836102fd00d600a88170642100c1ae836506c608ec0138065049a3e5c1078211006a0ef41df81d720d21ee406c8b5b1d96228a06ccf971361026e9eb863508c60a743268e28804f100c190881701360d8c01382111aca0bc4126801501360c84201881706c6009c1088d6505e23c7c1c0827d19c60d741b2823b01f6371c290872b0e4a) (ReplayFast.packedGroup 6 0x161c2ad817d0096046c0d1867310b60efc7568003118206bc1858089027a02ac401880b02de11ec0108ec708fe31ec519855f002637c497a85d11e0611d483f86010282170c0918500815706bc185877d1d5a000c0d68e93028203ec649848b070e27745e6931d021a22bc51a83f507ee0dcc2109185091a079c27a40898ce620642c285e91afe2f4c143832280971df42ad817d03461e14025813d0ae60224055800301860a240ae801281871df42c3855b02fa068c3c2804b027a15cc04480ab00061f7c3dd86eb0186138c42d815d00264bd41f081a502823c0c24588f1009f27644ea931d18e6013c3478c5707ea0c6418d8c8f0896016a0d2c4710ada14bc26a84eb02ce09f42a9875f100e1be44f284b1146a38020b3c321077a05e40bd801707d654220aec7bb0dd6057209cce5d0485030e3be85870ab605f40d18785009604f42b980890156000c3dd86eb035a1a147638393146628c418a89a31be2252c87881410186216c09c80130b1e0c7c18e864f09ca13d209cd2f508e215b4297850100421bdc21b8743046d030e0d686490cee163c847801302ae4bd41db40ab83461bac0d683a7102e02ac1a983b303d6222c20486490fc6220c16883c1062e1a0447c823f135a0fc484788950c45022609c80031182068c02580c30b0e156c0be87df034a15ac09e85730efa004c43c80890c92138c35d86851d8e28cc5188df11296188c26a912f0ab9022600986eb0ae61e140d6877d10b64bd4238931709aa12e43428ec7072628c418c831b1296278431186290ebe193c27a88ef1252059c0448284834b068c375813900062304025815d827a054e2b98c051ca104e6298804b027a15cc0d187830f0a156c0be81ad0efa0e9c40b80ab06a61a940f5888b110619241f6831707820e7c3758947058637841cb815d05021762061c04b0ab605f43be80c281c3138c2f940c3827a0504298809f0ae616640d186eb0f763c0c24589db179a392c47e8a350d02030c0019187009e138c08e885b02724c9472886d7002615a497a40c3834602ac16781ea809f1eec375848b1c963c0c4ed88fd0ba607145e68a351f9e030c4be881a809716642c3855b02fa068c3be8819009e1a7c070887b00960cbc08687bb00aa054c61785dd0bce004c1328003034a50fc394822d022e0c5c278823510dd099640c8e5f261906960d186eb0f061e142ad817d0efa000c3ef855d0da21b1c42e83bf0525054e34f8ef1004208b4394943f1a56099461340558be2183a025c1a30b0e156c0be804f01c21a7c050809f1032012c2b585f112c617740898ef10926015401084cb02a611c444584ff2721012e0d781a30b0e156c0be804f01c21a7c2cc877d02820a8498682fd061a1124a1f836d04da040c089810d00960dcc07581a484db1a7c43d88190bce10e4136436d8ae215d41b0430d90f61df407d872285fb05040d7869f10f6206465582fd061a3eb410d8ef114e230bc2f3810d0026040c025836d01d60c5c82b42fd8cee1a7c40c8599287e309c2ee86c727210a862c3804f0d3e068c2ad817d01c221ec40c82a100423bc472f85e68543161c027869f0346156c0be80e110f616643be826d81f61c8ca1f84771a5609962918353272103862408559092e12641d9800311a605040018d8d13b6307407f8531014220643be8265035e03ec070810d214e112418687230f1e176a070c81901c210c2132c0031b1a2f3451a89db197a275466485c5035a14e4086897d263a0fdc24684a709ea237c0fc404f83461e0c2c3855b02fa1df4304860d009e0e247478d050fbe126c67c80fb004210fc394826f04da09941188c2f06b20a8408c82fd002d0e2624086090006230440c81a30be2125407f85070712201c10283630bc208ec34082e71be636aa283c4a309021d0c0d780031b1a37c44fb8bcd146a0c2c4be931d1b561fd41fb853705ad0e2607f80030e4a1c8c238931d07e6004c61792f51e2a3bc2027c77d0b0e156c02785f10c1e06bc306817d0c12000c30f80e90232081400b86130c2103a640c85e306c6177c1c48ef0809f18342ad817d0c12000c46088190b0e068c3be81410a0e06bc30f80fb009e043453880e182260e741b1404f8ab605f4304830b0c1a000c46088190b8a068c3c18785035a0dcc025804f07ea0fdc07089f714661fd46d585630c2e18cc074829e81c3239c6f8903b0aaa1762027c04b06e64c747e58489090a28cc013804f01c1187e4058315064229c4009916f0219141e3048003065e20642cc861f1466394443180130d020c8443d8c2f1de2052428380170232371a30fc10d103224ec6f88d9904760a2c009832106c6046410280170c270524617428b87820a2a306c55b02fa182400181a307da0a24009860d1f9628cc49d81d7065e0f04145810c8c23161c3be85f103ae183e40c87430bda3bc42f182051dca045a306c4810c120fb498e80028c13102498645f78be20502272ce41098112c60bd85128527004c18b83f3023606b46a180eb06d224ec2fb84b08293202c4018ef10526533c850811309c904fe36d86d5264a052409f458f8aea0fcc4368a311296018c2c746078bbe10fc24d44e5885a110a26ec4dd09ca0202302c6eb0af61a1472681408c070edc4058512887b10f485e45ff8d02144a1cfc5751ffa23e437987550ea6)) (q (ReplayFast.packedGroup 6 0x56ea1d842e812f216c1f192f5213e16d48238325262e13a400b840103bd00e6000802d1d3e0c8440e8a0d189a19cc3be87a917062e443d38039213e05ac2e09253089243ec21a80b3012e18bc3b182970da21afc1964097980e30041da40398efa20745068c4d0642285449189f9141e33041928dbd076e0c3c44e809707da2034217834d06e209ec6288b2d03962d62016ce9f0ce610e42269446800320745068cd5189a283c339802d081200041609182805b00b401c847b02b500e640e8a0d189a00e41d8838082b719cc69a86bf059e10fa016c81d143222bc5068cd5189a283c660867306420b040ad887910b61b4421c8001005a11242e0836b09c9000666093ff27321a14763854d1e2615ec65684b5096e32842418f3b00020bf2272c85b25ea140c1f183bf213e16d45cc8ae1262e140405085310cda0fb4042415b8efa34340ad42c188f616bc111817f81762d7a0adcec9064219cc03f83bf0872214497a8e330a06149c2e0909f15c222f48f886db0a3e0284298866d07da10bc1bb8085864e10ba03fc321010a01fc29585c1213e2b846eb40858642020416083bb0266021484f925302fe056a1d1c585102a17a435083a285930b241c19447089236da267ce9f0b3a213c97b44cda1f649bc3bc42af88f643f41b042ab8c0219cc09a80d71d3e511c5c192f5061a0aac3428caf02de03cc5c242ab8ce6511c97a86010b5e0abc14c82ab215d0c3624e830d0997372407944a18b7209ac23a871b25ed126697a832905d6474442d44878b8611241c141d1a13e121c0d583e115c20742243d4471b7a01ec0e844098ce611ec2dc8ea1213e10220e5c1cb161511de2b291ca859f0d8484f82ce889b11ec044817321f611069a18512887f11ec2898409268510e623d867325ea0c8c5eb8fa921ea00ba21bd09f0a250dfe1bf8be885e307041f982f0864f1064193841a885f2bac9668af6864f0794193440d904a283466a82ff165a2d1c24386831e210fae23d83eb0b7900e64128a17197a292c5068c4d14320ec45968af7163a2d1c0e48038881300bc7ef8512851b0a34220808500390fae23d85ab0b4216e21dec52310950ee648b83b0807315ec5af8825142a27e45068b590c761dfc74b85a306f211347a8803887630ec45a0851916210ec6966802524ed056e278815a816702cc5ac43a391523a6c62c439f86ea2c2a13dc05701b209ea176c24712220d7c13881d905da10321c4c593123102ee1c080ba870f045474b40bb96b21b940018571103e283c4af8cc1142e32f44f08c890e9e0e1c05d8d17161502ee08a831b16b21b9405d821b176d02ee0b7824716b21e2c372847b0e9e07cc4058803100e29dc10c827d01760e8c488836306f6040c57b8ba5056248b43af4387982e476a05dc6e50e9e05bc05d885b0efa48b43ad43838bfa19cc0018b5f04d22d6440f8a0f19820b241b9ca6510b50b26664816f0ae20efc16480dd0b8611bc97a81151ed90b2600190730686376408a821b05922c2a134cb5f0702000c3d08269165a17f423985b084d32d7c134909b077e1e841c08003103e28644578a0d19aa28544bc816f0b5e202c4018571091612ac25785cd0ba6157c340810306e6106c21083ed06162c2c6e385ec86e70784092936d0dad04a606e8129170a2bda1b6c6e30f8a3102193c1e70f810c8e23d830d213e00bc289851d26850c3623d85bd0b821afc28e836085fb35f457842ef8aea5272175c7b3010233cc2de81ab10b508ce3a7804b035a1d64119875a833f13dc23d94472136067c167d0fb0b810a8e25e8360806f0a8c01b42c3852e1f743ba42a18d6602c491142938c3645942764281a992372400b809909e60d820fbc4bd0a4237240fb426d8f961332131c5630f9238c48c242498d0a15ec24582ee847f02040b9851283ef137404c819b897a056e2778360829712741b040cd8f864a8a044c173005d01be269847b17e500de6c78e931b1e2fcc3a18d8f0bfa4894044814b019a01bc01b8b6509a602240a580cd006e229c5a240378112052c0668649249e38ec01b40cd8c92068c0be8003027a3c2c34284d280df0d9417586f71b1e17f486c9499019a202440080890e86133c0ae835f0492098c82f806f1e3e0eec2a88d1482970e9c044815d029607dc11f815b0af62d042c4881f141e066c714415b847e07dc044815d0296363c011826502b6439a132c3b1162d08fe0fb808902ba052c1d38023011204f42bd81a30dd6363c0ad91f3041107de044815d02960e9c0d2857b03ee068c37580230706128410441f786e22bc401186eb0f022b641c141a5827a0dc4575415d8e86014c1dc415b862e004c3c08e290c922fca0a5c3a702fa2d145ae8af50af60dc487383170187008c58d40899b1e17ac0a582eb03ee1d0c21786f729321784340815b08e643ac32480890f86218c5188c891a8a02ae0be8331198d02260ad82eb03ee1d0c21786f7293211cc8758649011231c400183811c522d92044c47321d61df401b924e80971df42c3855b02fa012c08d86731d5a000c42d8089015620642c2910d0bd235fc5f58bd3050e0c9c21380a1093502ae46081a30ce604f40558e930282324c2458bcd263a28d41f98c9f1d8e004c340832125ea0f8c1b08513097213ac0bc8bb102f610b400b40ab9b1e181423d40898efa) (ReplayFast.packedGroup 6 0x19cc2fe85b908ca11bc7508e9302124bd442d802d099e03dc079849905d600c414682cb058e15ac27783610dae10f40a3814509a22b4404d402d8b72119423781d1213e1262000c599000206b4001813d005a201c405847b02de1a1401c8013062e0f041f98f4f21c228cc51881af127625141238211072e059413e8219043608b405292511d220d0430e836911aa453a01cc16f08f6202c4018807027a05043398043146637c402b80390c0202140d780fb0f86122c1248f0311ae1cec08181a30efa08ec1668362807304f401c814080af11ec09e8141014a122c29640438d0a3b1c65788c0805b00040018673005a04f40a08cd100260fcc1e0813d02823f445198a31128a08440ab85130d020eb2016c13d00060504339802d012e00e66688038805b04f400181410ce602940168601170a16e407b844917021f0c824848b0efa012c296885b188e0c3497a402d827a000c0a08cd10ce610e4016885b1d9201fa000c04308f616bc453807b00ae180402180010702045458e83c120e60374466844904d21d3c0e0407b80ae180402185af02de0004339836b1a462834626807b03821e8484d8dc90b62147497a408582de202c401880706f6091c116835b25f212fc90f80a70e3609ca03dc22308f5015e021816f03e616bc23d80011a4628545068a1912f23354457807b00ae29dc1c08b2d15ee045458e840d03920f044619073013a488203dc47b1016200c2e887a100f5010e0008673008618041fe8b8504d616e407f80f301ee1c6c38f8717037e34a49c78218808702146918a0f142a283450c8cc912f23354457804300ae29dc1c08b47165a2bdc08a8b1d0af62fe41e08d6f081a257c461907303f60276215854909f612b202bcd23141a31340e58c9f10c2056a021cd23141a31340218001013a19cc042909b077e29dc1c08b47165a2bdc08a8d23183e122c8398a15141a286422480e712f2335445784af095604a409085630aca106c21085d5038e1f02021c001013a1bd433980851d9a010c25e832321361e8402b8c9f0d02144c0d08ef9010203ec15f824f05ee1dd4a2c87b90fca0d9443282d1104253b40e380a19ca205a4588409d810a070466d82f118f102160008673010a025e30084a0810b00041908673007201ec3d0909b07c24bd41f184751a5202142e0407b99b607043e18c9f02b63b1c344868b07da297c0d28b4115d620844be85b30dd6283c50a8a17085233244f089f9197a23842e4901b03f2096a01cd2ef0ce610e484d885b087e05cc6434001800201ec2b8847b0b5e20745078a15141a33045e68c4d0072088c5ac81151ee100e62d7816f08f6201c33982c1053200e409a82ab17562cb46c88b5880f700043008673170a16e407b844921f601ec2d580971706511c75e83e5057e133204bcd1314660ec4a01407b8ce6000430085b921f611245c28b8100f6025c42780d70995025e0e087c319b63b1c13b8b3e80f719cc00086010b722e0487d82af005e1a04277803125ea2144234830d1bce0702018c85b02ee04ca000c81d141e28346648c4d19aa00c4000847b0b5e088c53b8381165a2d6457b8115163a09e42068bf91aea0f046b792d32442187438285cb04b612b42b283030f1900060188001103a28346268a0f199219cc04b807b077e3af405b85c124a6108c04e87b9039629dc1c08b2d16b22bdc08a8b1d067609e4969821f1aea13b4260807308ee0d1204ec02124de43ec6038b6f1416357c914829b10a2028404e856f0a3e04fa05bc03100f63af40d58b9908f202da03dc0010062025c40e8a0d189a28544fc8a0f198219cc6f6944710b601f40c2807b0efa343406d80dd0b8216f492986d3004206c40c1809d03660a6c60387b903960e04596840d23961fbc2b287c083973b1c43283f31621036e0008031012e20745068c4d01b6067e1c0871c81b7088c06cd329034a4ef458840b7806219cc06c8381022a02dc58e40d98ce600c406c8001012e20745068cd5189a4b34789848b29d9036699481a5162202de1e08c1e812f19cc04b80b71d7a0f945c182bf10aa13342e09343086d02de0d581a10b8243ec01740978ce637b402190fb033e1102021c5ab06c21afc2de4031800220745068c4d142a2f345078cc1070a00b4018880702de16bc14c8039077e4bd41f18bab0a061ee4763804280730a6477783ed259a2cb432c8b588063000401683850e9e20745068cd5189a28545e68a0f12963324660867304ae00e442d83bf25ea0f8c281804302b60fb401880dd213e2e648238ae1064a02dc04285b921f6148c04b91f1002e1b5c298837d0d021dcc656850f06ca02540a7833d12c220fc06c409787da1d3c626809f036641dc2878365067a1ff404b80d983e22c8204bccd5189a1a147638c67195a09b44b0883e810b3a7c33986d30da21afc04b4031870a000401686730072216c1df92f50a06010c1f185c1188e00c2021c81d141e330412b8a19115e283466a8c4d142a2f341c08b4716b22bdc2068bf90dc63ad410a8084806343ec6e480b7103a28346268a0f1982095c06c8321142e32f466a8a15179a33240ad83ed00620c9406d81030086153400b8b21167e2bac41d8531012a115c5d281f11b4a0902018d0fb1b924b64190805700620eac60387790f721b84400850f17ba0d8c221826704e9)))) (q (q (q (ReplayFast.packedGroup 6 0x1ef400d80250002015c05d836b103e331c5078a15141a1a0419089e113f22f346268fcb12fa0fb40e380970dd6049c9e181bd0aea257c2e481ff0a0a262c060c5671cb902ee000881d141a31346d58fcb0d020fb40538097934e138c249809d10b60d8428992f507c60ea41d5943f02f212e42758017010a1be421680fb1389015e3de8a5b163e0dac40f8cc7141e28545068681179a31347e581c71db207c470b895f090215c402b401b8002006c1c0809680370e1400080b7017615d4053801b1649029e40e838b141e28545068c5713f231346098dab0d12029a05dc001070a02dc3de80251082139c271849306c2135405d8b2506d63874798881e8177124c27387bd0b8a20745078a15141a285c66089f9189a32f489d90b3203636ac7e5836b00c2299c053825b0d36071c3f58c6911b6404c57787f5021603ac20a812c816f006459986e506d6207c6d98a0f142a2834113821f13c227e4626809a809f207c18582ff198e2854506868b13f231342a38e5d12fa0b5a015c44f06b5006e372801a804b00940018141027a000408d81a30ae623c43de86eb1926122c02740258382000401589a7103a285450689f9179a313401284e309fa1f0c1b580b716422d0452f90b30dd627a405340b7903a28545e684fd079e283462687c3136e28545e689f9141e332464f8c7912fa461434083ed013a216c97a850301762c9c03081f1016e05a205dd185136e25f425384ad20360a7c7f98e4100f5009640e8a0d189a28544fc8a0f18ae0094609836b081a088c5908b410716029a05bcdeb26e5029e6d58fcb038e1ef4053409d990e21440b98602812312b4072854880570e14000884101222074507836b012e28346268cc918ae02dc0158025182615d400d87fb200609743429085029e09e47f9829e803720745068c4d142a27e450789e1198202745c4801b1b4e0cd47d0402b903a283c1b58cc900561fec3728c2b164e2cd40308154816f024440e836b012e28346268a1513f2299c5a98b25167e2ccc25a90b314224214053c97d00c2406c446402b903a28346268a1513f2283c4f08cc91982027400d80191b4e116401582b7273209342b9851705be1a6a04ec70d044e087c04d8b271ab22cd204dcdab1f961ef412a81c706fd025e064863a8123029402581a30282000c17a813d0236030489d88c104c615cc8a3824d139e33046d1868f032e31844fa882c804b2cd40128b2e810b0264258407f84363b8203dc3190301015e43d8c2e808b058c92d404387de45e2007c1fb0152003c2a4830b13de03d43f785470f3d00fe09d869480730f5403940318f263652016cf3b04390086123837b1222200410c40018ce6000451f80d11d460d4c1d9888b15d20e8c75e80810f6606ac0d3802d1a1205bc010880b100e3af440b902b0c0216b406a87271eae06fc2bf402d8b8211b438c80ff17c900060008819005a044c33985e90b0a16e45b4843501fe2fac21880171afe03cc125835f06ca53c41ff8fc1025e03740eb8043033d00b60008d7f01ba19cc2f485850b722fac40c909f23e200b4749828708ea0ef407f86d718ea1a0401d869f05a200e424d842703e600c4001810d0026012c0d18c7b14aa0da41e082530122141201cc3ff137900b60008d7f0bd216145f591f10ce616e406e8819005a00fc022868100720374018404588fa1772021c5850bc21a046f2403f800235fc2f4858517d647c401686730b72037440c83bd0dae1a040188039800604340098369062e0f041f98ca3067900c66f3819e805b35fc84f86730bd216142dc8819005a30bc1de843b24de1b5c03e803b15c20c9437f40018ce600042fe81090062201c401816f007211cc2e18fad007e0534053907101024be42b6820720fe53c40918eec807f00042fe8673007211cc2e18037006205bc40181090696110c84f8ae1007e06ac107909b0776075c23d85710b5e010c08a90e716bd010e3428de4807300c40b7847b0ae2201c0008039000604f40528685008a010c00983171c29010e05286730bfa04240218a331cfa015c296840b0dc6120411d821306260dec292821b1dd1015e51889e1146639f4052804b03460bd4460935917d206bc13e82471c8e0862022c039027a00c423d80030d0a02940d6816f03e604341b4804500260c5c1e083f31e9e230c9288a33146228e437286e71276251445784ed06760e5c20c892d060645fa022c039014a04f4001803102de11ec33980010bfa010c5198e7d008a07442e1844908de4bd41b94045827a000c0218a3113c2043405281ad0946012c0d181070b9d00e601c80310b5e11ec2b8800106d6207c5078a0d199231341118b59022a2c7474b8d6f24aa0e0a01cc031000217f43398039008a0e045ac881f141e05fc05d82c8808b16bc453847a807300c42d7847b0ce600042fe836b114e05fc05d81d1090d00c633980010bfa04247498ea10b72119401680310026075c001813d062e0f041f9803901ee03cc029837b008a091c174822b296e2004176403981ba043484f8369067a24dc62692cd0bfe219a018c001005a19cc2fe85b908ca3a8406e8109033e00c407b80f3008a00e4a238b830dfa0a3c51682f7043100e600086730bfa3a8401680dd033e0fac66d83b080633a8406e8031114e0362018cea1213e19cc6f48512805b) (ReplayFast.packedGroup 6 0x283466a8a1512f2283c62b8a77003631245a390f11ae6122c0e28dd300c21d8472b93df095612bc05c81210c92158c84d87c1077e3dfc4598901009a07a41ba842080c301841f6800100622cec5a38b2d103a283466a801b00ba35cc08186f50f421124848872301f609bca45406180622d1c0008b3b165a20745078c57142a25e400d805d0916374c5068cd51ae643c40e28c490dea1e8450c88af179a29dc0308449287e1d8472b93df095612bc3b980b9024219242b187b921361f044758e41077e1bbc20e84ed106501860188b4700022cec596881d141e315c50a8979003601742458dd3141a33546b990f1038a1bd43d08a19115e332453b90910e46086c07d9409070232ac0308d6f21362c741df80d9083210343e0405d800200c459d8b2d103a28545e68a7716b2032402e8b1d01420fc41f780b306da123408440a18062017458e800101922d6459d8b2d103a28545e680b30dc6369c0508ceb258612140fa881d141a29dc3b4810980c201ca050c81d143222bc3f4935480bb000401880c91676006c02e8b59165a207450a8bcd14ee02cc3718ceb25861e543c98da7090a018412d81f50bae00a47d0405d800203245ac8b3b165a20745068cd5142a25e45078cc10f72150c02e83ed1d86028477886e30cf612041908a711e4a2bdc177813e81430b9459d8a7718922d1c9ef8077091a01cc94b405d965a000459d8b59103a28544bc85430f72032450c88af141e330405080b30f8e1b8c3be87950f261fa43f3867b044212cc2408ef114e22bdc1bb8191083e079402e40a1800203245ac8b3b165a207450a8979168e02cc24587e723d900c600d8001149a0fdc1f983f5006202840848b0f181a294c586881d141e28545068cc913f22f3462687c310c603ec1798ae506ee04b41c58689095a01840f880eb0f820e6c19f412d9032124c02b84a90db10426050801b00621bd43d08a4d01b70fb406d40a1803600c452683f507e60fdc000881d142a283450c89f9189a22bc0848c0d161a1f0c050824f01f5042600083f507ee0fb406c87c31d8e218c5908a5f165e0c84344838b1e4a10a42568cab120e426c1df836b00c21f041cd842121e63212018ca4d07ea0fcc1fb801b000204b42e287c300622c3c58a8b0d103a283c50a8a0d18ae27e45e68c4d026500c61f683f707ea04b4018881d141e28545068c57199227e462683211e4a04fc431810918261a2459284a708c2123409a80f706d62644229810700f63fca084c3211e4a04fc40e8a0d189a28545e689f9141e332462b8cc10b8a095c099810900c207c41c582ff037a096c3e084ad07a60e6c19d413f9956139c24980570a2612740b980808267116409a88630c661b8c4f44031800220745078a15141a33046648bcd189a0dac5998457163e296c78389e9258607c401884ad091a065414f850507aa4a7a096c3f507ee207450a8bcd0f8604b45068cd5142a2f340998a57164a2c842b986e312de3904253836b00f636c2099ca0d141e330462b8a1513f22f344bc8cc90e9e21040998b3f2416023c4f68bdd02d2122c3fd8dc51ba604ee6f5879e8267313422c813510c6095c099836d0c6504ce22c8573026504d62ba8c1301ee218c9ef8689091a1f0403987ee8267482c9ef848d025f01cc416412d80022c7c5998d85165d04a641687c10f2a048e0b887f482130dd41bb8b0305e62bba083c07301e503de2ba845b223103ce2b387c10fed036e61780ef1de205243f2822081b31bd43d081f709c6035c140849d25e9009627384e30926015c289849d02e64bd4a23401b803600940d18b5f24ee2932012c01b000200940018a77163a2cec596881d142a283450c89f9179a22bc06c922d203642cc3758555071a120424280db07e20fbc2568061053d036e0018b3b14ee036c1cf8b0b061608f40c8876904b5036e53b8003065e2bdc1bb83c1064d036601281c081af138c42d40a78d0e06dc6e54025804a006c3de8001014e004c7288a310026012c18b80d593c208d445c80bb89aa015a053c0a719b61ec2053c0010f7a025c40e8a0d189a218c4be881d141a31347e581c7142a2f342e286eb13d2029c319409799b6381a012c01b004a050409e87bd002639443668a32804b006c40e8a0d189a0bc47e5401b8002009400d80bb012e068c0018141035a03544fb89f513e637c4626809503e208d206ac819118205040d1804b21661fb43f7901b1b8a06bc06a836506d23f0c29c810c81ab05042b1811b0aea068c46080d5146628c473f8df1004e08d470b81ff090a129401485a681ab046c2ba8141035a219404a840f0f82193c07691a10b4a37e40f840bb8036000c46080010236068c0258025070a0a7405282f5155a271c6608be313ea173c80d84d500ae15d45568cc113ea271c5f18c4d235e0c6404d405789ce138c249836080370094000801b14d62d7c5938b35103a283450c8c4d115e015c5a980970aea0e2c04a897d06d6018417f8429094e1f049b9890707a610840f4949d143a112c03d40578002006c59a8b27103a28346268a0f199233045af8a6b10820dac030845702aa0e2c04a82ff053e25f4256401b804a000400d805714ee2cec5968061103a283c50a89f9179a025c2ba838b245a406c1a28e171402121403d409789ce138c24980970a260e940b992fa80af)) (q (ReplayFast.packedGroup 6 0x2f347208a0d189a26dc4fc8a0f1992315c2b9908512fa12b4253807b17123fcc377882d0a9228148228517038501e601687c3103a283c50a8a0d13f22f34626807906d63304432897d0b2e0fdc41d8c31024e1414112827f187d01e600d84a300020f3c62689b70ae6315c842897d011e123448c898b025e01a49ef85670fda3974381895f19ca01360ff8242805b1f0c0008a5b16662cbc1b5881f141e28545068bcd189a26dc783802d0e6900ee3fa854703b900e640f8a0f1992330424681950a0a062c01c929e805b218c4be85c70059009e00d8001004e00ec02681a30006230405282f500260fcc1a4818d017501360268b5f16762d6458e877f0dca04541c083c10c7636cc1809072809b01349d78a4c809b01343e180790e2a2c5a03cc7c30946336c3bf80c8809b0b1404b403b804e006c000803b00062d7c5ac8c49070d00ee01d811b11820bd409e8153002500ee01d84b50e2a2c5201dc03b166a2d0458b9277103a0dac1e09025141e28343428cc9128a31342db8e508077128c3bf836b0f7a207c66390652396283c50685370a1a159c4f08c4d1316173c1d88d370a79009e00d84a3000200ec2e2802700062d7c59d8b590efe1b941c0881f0c76285422d89f9179a48b43f687350cb60282013c01b007617c42e284a300023e5c3e18027009600641b5881f141e28546608c5719922f3412b804d16a633b4240832100c22bc453881131de2258c77680e880c31e4c3ca832b00f21ff46a4404d903e283c6608257141a313450a8bcd13f2331c43280b712fa0fdc1278737024e18cc25385050aea2804006807a804f000400d803b1f2e0e1425180b3009a0294013836506d2043440c8fc30a71009e0d18001023606b41278061146628c451a8e7d004e03542cb859b0e160c6c1218453071101860d18253035a093c3e185c510ca36ac4be83f70d0218cc253805f0aea043403080eb13aa032c0f682e6809b02cc12787c31f2e171402680db16a60dac6918db31862283c50a821f198227e45e6859b0e1633b432d84530922090c48d897081b71f0c7cb836b1a46472c6638c51141e2854462861713c227e45e6892b0eb6406c8e28736819321944be83f706d6472c8328c6908b60b5a05bc7bd0efe1e0c7e5897d271a0fdc3fa8c6905ad02ce05981a3014a117c0d740b39a460dac0268a0f142a28346608cc913f231340598b53160a3f8c22b8e1f044a447c22987fb0dd200a419f40b393c21ef43f78309271a026e2cb809a814326242b3838f131d00ee00d8001007615f40508b5f0efe2d62050c001003600ec025836b0032128c2b98821141e28545068c57199227e45e68c4d192a02843c982df1f2e1f0c8ba89b7025102860258821141a313450a89f9141e332462b8b53096a1e143c189b7210a25f49af84ad091a48f47f980ed1216262c1a183190ace3974114403b870a128c7cb803b035a068c001811b1182029409e845f04a615cc0508a33146228d473e806113f21e244c78c8a8143068c2b988c104a606b476389b712fa12b404784a712c2246403089d505ce14140fe91ad13c50186660895f155a114c03d403b9f2e00ec53b8b5f16762d646248b47245a0e0440e863b186236cc1bc8a0f142a283450c81f5044e315c2cd8cd5115e017474b403b8f8600ec5a08b2f167e094c1b58d2300c2314466388c50aea0ad201dc7c3007501865078a15141a33044f08f3b13f231343c5809a80bb114c18d807b08a2129c03b923e807701342b9881d141e28545068c5713f231343f787ed136e0c0c920836b0075013605b8b3480770de416b40319316041a00dc001003600c4001811b009a1f0c02e813d0076303400980fb1ca228cc49d83170782350c179810c807700c4000801b0006013402e813d0f861bd43d08061007628cc06d886480c3269c37a87a11956214c36486bb05221484156909510163a9201dce7f023603642ba87a121364bd403084490076442c08640618dea1e84848872301f608b4605405d8f8605043d0811b0ae6334424580d901ae303400983bf11e2276407d83f31ca21a3c1278cb9146628c46f889451eaa1cec1cb82db0a09013600080310236000c0a081ad00360a74052805d00c20fb41fb83f307ea004c1908f25027e1f0c05087c30aea013470a84c70d12193c2ab404d8dc60c6418d886919d627546608c57009902863718cb71786122424283190636016a030c05d00620294000811b053a000c0a081ad00361f0c05984e30926139c2898157178a004c03080a081671b8c3e1857510ca28cc51c8e7d1cfe37c447c88af17fa4b0c18d8335044a21ac2d440a189c6124c02b813f09ce144c15184a907c20a440bc801702f60ca41da82fb294101863e1877d185a4a5a02ec031014a000408d829d0006050409e85730f861b8c6c289d51982315c4af804da64e2ff2018c01b000200c459d805d009a01840508109181a032405980fa82131bd43d08b3b01b24bd42ba949d15ee00ec39182f301f500ee2fa86f5287e11ac3b994c920ee3724087803b0ab2177a064c6f50002138c249805709ce144ca1f81a120e102ce2ba949d05e62bda050c7a12136035c3248d7080c3013400d805d0dea1e84018881d141e332422490910e46086c07d822d1de235bc6178b1c809b0174000803116762cb440e8a19115e) (ReplayFast.packedGroup 6 0x1e637a87a10e863b3c049404f967631245a380771042283466a8a15179a27e45078a7709462d7c9168a011c822e8460a901b009e017203bc821141a335450a8bcd13f229dc25180d916be48b43758e41174225bc80d805d009e439a034d24102e101764108a19115e283466a8a1513f2283c62b85470fea02cc2b3923f131601dc170848c809f07fc53b830306160134489831b0a9100ee027803b0e9e210402e87c300d101ce748874300fd01a640f8a0d189a3944529808f16210176000805c809f009401d86f50036128c19080d9005a1ee440f8a0d189a3b1c43283ed009e3c943a1875d00fa024a01dc03b077200ec0349117162101a601d800100ba15cc4108a0f142a28344f089f9179a31348428a1112fa12b449589610f8631e472892770dd6439c7208737203635e40ff828480c3151c2b3405da22e2c3a01dc01b094600ec02e88a716821ef40278917049e1ef42ba809512fa218c34484a70672207c5078a150dd628045e6804d0e6d013e0278afe80bb006c01287df103e2834626803f89c6269c64f8c790d020fb404e80d707c24bd42b684710a5e13ac25c808502ce085c2a9403b80022cbc59a82c514b63b6440f8c51198e28541fb83f50d1a2f3425387351c8201ec2e390e6805b1bd43d08e890eea32ac2a9820d2135009e253807b21cd0096013802d00760094018c36906ce043417981ae804b00ec05280010236000c00d8027005a17c440c87c30dc600940098e51146628c46f88ced090201a42ba8f7a804b0294371811b035a128c0128575007e23e470a8ddf13ee28cc344868b138e24dc4be8ff3006100fe37187c3063200fc071827f1aad00fe18d83190aea06b40d782f3021a03ac01f8ce513aa2f346f88cc118ae28d44fb8095232225f4018805b0c9e017201fc31b063215d43e18057146628c451a8a391cfa39fc6f8894b13f222bc5fd8ced10d600fc2d480670a0a1a2c0624057812a46444be850480770dac01d403f8d1214ec311403b803600b4000881f142a2f342f8803b00c22cec5ac8819007e33ac240805700d3124c27385dc80af283c3718575022a257a01fc0610036009c0168b5900022cec2f884a3007e206424984e700ae178425490b1022d018601d801b005a01849d78c5080c32064000881f141a31344be8a15179a27e45078cc10be2171425187c31ca2218c703886514a61a041fb8b7b090215042ee8633094e00c42b8838f0c9e262472b403b8036009c0168001103e28644578a15179a27e45078cc918ae3304012803b14ee2cec5ac85750dc601cc1888ceb0476120403a8af700c2352403480f70cb61fb43f7864f25a6103c0464075864220640898a7112c60d8c7768ef080e72d6459d8025094600fe3e386e30aea29dc40f8a19115e283c2e2895f0b2e0c6c01f806915ee0bcc585830b0bf20ccc0d440698aea332462b8cc100c23524327866a807f1f142ba8a1513f2283c4a58c57198203d401f80310a92193c2298625031216a201dc027005a009400d8001103e285c65e8a0d189a28545e685c509460bfc04a897d094e22dc1c78819064200ec599876b18a205641f6823b06b60d8c081811315de110c075824f200d00ee40f8a0f1982095c5068c4d12fa0bfc04a848d1316129c19c8a15179a27e42e284a30f8600ec40f8a0f1982095c253838f067228545e68f070e6e33b401c89891c12013202ec4530b5100ee3718ce50aea00c401d895e80930f14210818f03263742018c48d00e601ac018402d805a0e04016800116b2006c02e831100062d1c40e8a1513f2283c6608bfb141a33545e686e3189225bc50c88af14ee128c024806786064a741ea80b280bb1f1c3718003168e20745068cd5189232845078cc91982115c024c003168e2cec40e8a19115e283466a8a0f18ae33046248a771b623cec02e94430ec100be03b80a7083d00b6000802f005a046c09e80130ae61f0c7288a31014a1b8c7bd403b809a01a4060402f804e006c2518001005a06b408d80a5027a15cc3e1802f146628c451a8a391cfa37c44fc88af0dc633ac6728e4122ea120411d8075011200ec79d826100ce0c6c30585491226090c1858225009101d6052800106ca0da41b3810d035e014c29282e908920fa4387870b04361df4189877910021bec19b403b8002046c3a784a3035a37c409e86e322ea02247208ce51cfa2fec2b98f3b00f209841fb831b0a92244c121830b0075019e09e86851466268c49d8e7f023604342a6806701d6323c082807508a102261fa830303221fbc3ca80b2805f000408d8573014a06b4013801b0dc602dc1b2836906ce04340d7860b00a6047c01785310d1a45d42478289002e276c35588fd0f6900be00d80271d8e0d943058053023e031c1b384e3136e000405d89d519d63394240823b0a0a14940f983e901320384017808909de05ec5c186fb20ed02ee4db8ec70e9e02ea063c60b09c60b4465680170d0215ac25e853f054603845c180c6817725f403c40b7835a1d3c05040b38a8e048a039c4ad091a0a7c03980ce81431b8c4db8ec70ae625f48c2848d094e01e44ea89f51c8201ec6ef8993126e3fcc0974079895a258425386e30ae6330479d895f043a01ec22984330e16142c270402d804e1d3c42087c3005a01e45338b3f06d6023a04bc5150a2e36fa047c821142a))) (q (q (ReplayFast.packedGroup 6 0x283c6648c5701ee09e479d86e70052078c19f4019800e0e9c00080190236029406883b315d2004c3dc804b03460bd4016800715d2012c1d99369074e000408d857511161a847ec8609021a153c3e985f71b3500b618b8575035a09846ef894713c6264c022801102e900962fa810c80330dac411800715d203440f583171f2e0ecc3dc83a710be00045078a15198225144af8bcd04ae31242ba930d0c122cd4599801907da14c42cd93c30316146c6f0401d941a313450a89f9141e278404d401b8c32094200ac317078245a46b740118aea193c924400d82f213cc28940078002006c012802f000e000c00687a10dea004400e81d680231e8437a812d0e8601e4016400d8f86046c0d685f10946012c0d186eb001a004c01f80110aea06bc1858dc504a6325c4fb89f50d1637c447c89e104a2136c45c400d87e60c5c0064011849e068c02587c3023606b42e28385007e0124086801107ee0fd401d83190636005451889e11172132426d805a802b0fd41fb87c3232206f421484a71166262c47a88e100a2005201dc3690aea1bac47c87ff13c625046c988b91fe637d4154887e802b03ac1b4831b00f6042c26d88b913c6279c4f088e711fe27d4095841503ce1fcc038864b0acd00461b481a30dd6012c3e181ad001a3f2c1a38319063628e426c84d7115e0c9c1ea83d30561003602581a31f9603545184007805e009400d84a3000200440068015025a518c1b58575000e29dc5858b1d022a348c18583c120e64b745078a1501da039437786ed199225144fc84630a92011407a8546800f0dac3e1881f18a20bfc50a8a0d13f231340038af907ea06f41858e5d1316018200ac01b005e003400885f10002518c1b5801516be2c2c58e922d022a348c808830b078241cc5078a150aee15e40768cc913f2151c231401586d620643e194f3103e31446638a1507da1a045e68e170902001c2ef85dd15f2044c4058014801b00440178025003600043a1800d0f421bd4096802d9dc2015401d8a59092a125c75e84f8801b0dac380800d16762d7c58e81150782439c50e857515ee00ae273805e801b0dac25187c30b8a314440f8cc724ee071c50a8a0d0d021bac5e68c4d00be1cdc093800d06a100460178025003600443d086f5003b00b4552801d27c630bc07787e4803b01e406c87a10be2007484d8eef195619e47788f25100a00f200ec6f525ea0f8c2388237003a4e72008c36b009e0094017801b0be200fc2518001005629dc59d8b5f161648b42ba881f061628544fc8bcd2036397470b8ba10a6a120411d80b300ea193c008402b864220642e284a30f86207c6288a15198e0bfc1f681c7179a014c11d802b06c5014e0ac897107ea1182027c025005e006c2f8803f0e02128c0008049001b0dac0068b3b16be48b457b85750dd652746a490e7071a192c18c831b084a111a006c24f0b8a1f0c40f8c51142a0bfc1fb83f5179a11844b881590a0a003410084910e6901261908fb107fe14e201fc8190926139c61782050bc100ee42d8a750e4900be012801b000200bc1b2803f00921e8437a803b0006046c00983f30f862194519893b03ae1d0c14585ed1dc21c8c086823108ce182c029875d1d6e03c40a8404980020dac001811b027a068c46080130ae6013c728403f805e009400d803f00f20d9c1b7403f870a00bc012801b0946000401d81ad0006046c09e804b034623042b987df06d20d9c08681af0c16014c3a1830525ea0124190803f01ae28c464389e102e630a46c9403b86d600be012801b000200bc001811b027a15cc01d801307e601743e18e51146628c451c893b115e018c1e0831718f63a447bd8bc52516059405440638f42004c06b83bf00e6075a02ec00300260fcc000811b027a15cc0d18fcb009f31dc518403b800200bc08d813d0ae6000c0d680250e02006c251884100761d3c06c80790d0a06bc01687c304460c2c46b8a33146211fc49d8df112961444720807d0ace14c429987e50c52055c192403b870a0004017811b027a15cc00181ad004a006c251804b034623043ef803b00931a147638393146228d44a589e113f2018c45c8d930992136c101831b014500ee0d1800111821bac025813d02361c04420803f146628c451a8a391cfe09844f089f9115e22e46e281af0ae606b42518ce717de323c6df85a7021a142406e80ed0666182c12c869b03c20c24210402f804a006c2518001007629dc59d8b471042283c50a8a0d143233244fc8cd5115e013c58e805d00ee30540358b0b061601a4024802f1b8a39742a380b30572159c1f7813080d71d0c770821b1ad901a63e38821141a335460a8a19115e285449189f9141e315c1858049005e1234480898b00d201ac1e180f308420adc0f4825f02da049439985e480d3096c03480971d1501de3d08b1d104228544fc8a0f1992315c53b884101ae0efc08a8ff30676086c77090910e8611245858dbf1fa61a6c04b92411d15017601d804f163a000459d8b471042283466a8a15179a27e46248a770036128c5af922d0dd62e84873896f1c82406c18e831f00ba1524181830b2549013e000803b16762d1c4108a0d19aa28545e689f9141e33246248a77004a1c0400d84a3108201dc027874f005a30543dc8e4100f22c2c1858dc51cba151c2b3807d931a263c4bf807b0275) (ReplayFast.packedGroup 6 0x35145be82b30a2e017c316899f18d2049c72e8445236501f6062802d011a001440f8c510002285403a8681179a0c84063805d0d0a11ec269806f00fa0d8428986f50016066c00b84a902e6021c8f0808501121b7a063c8190bd202ec4638481013103162cc836b07ae207c5078a15141a28646448cc9179a313445792631a8a2df4159851700bf0f5c558897d0f86017c062859f06160672062c05f0b3e01343fd83190e6e049c282402186f618041fe80c301fe091c116802106b2244415d880304e204dc2de403380d2004c1e683170e02076c0198a25143e086c47c8c370e4a1ca4377847301f6093c054822902ca3faa061c16f1161029e24984e709ba029c11f40b589520d82056c0030f8601fc03481d70026093c01b800902822754518848b11d602d489f91850159007e18b801e818314541e8408b8af6022c3438161215902fe1aa8345121e01ec6d886ef005208a419f40bb90320c842c28c74816f498c658899f053d005e006819b002d00fe2f4803e806f17f401b40b58d1e0fec43340b3902a027477a86f500160a82058c8171582008a053c493029500c62908080805701a4001836707ae00c40d78369009600ac086409599124a44053406b874e0174035857b0dd6015a025c1ad00d2068c02588c10dd62df45138a1f13ca31346c984c90eb202546d58fcb05ba136c30a84a700f6277a04fc09f0d462fac08c8606806b3f4c01a40ab80d200245188957079a0c5c0d6804f0f360fcc7288ab10836314c3ec8100814f01940048b0e8003000405540238002008a051c001060d028600083a0813b0004333409b800250e204cc00123c9025e00094c48127000422e408d80021dc2044c001098501fe000823880fb0004a3440798002082203bc001297101d6000933280e700045394071800206d2035c00116b901a6000817c80cf000457a406580022ce2031c00116c901860008b2a80bb00045a2403980020f9a01ac0011611001e0008b1a800b000401a8a6716ae207c5078a15143232246648bcd115e498c00283a700aa32441a283f9053e241c1eb8b7d0372001c59f857b1c8201ec5b8833b00761114969830b035202f2003c001006a2d5c40f8a0f000a002458a835700290016000803516ae207c5078009162a32249318a19115e28346268cc914ce00542cc8b590ed600144318b530d0235144be8b7d0c921e5c02f847b0072167c003851309520674017817b271a086c37e8244807311ec2698360806b00542cc881f141e330412b805d0002005401c881f141e330412b8a15179a248c4a286e3074e00d403086a10b0a17a46388c590902479467582e301f21f141f681d906ae3ddc8fe8b1b1c2607cc28d92dc80c30004127881f141e3304664845704ae28644578a15179a27e437183a7168a15ec96e895f00ae3cec58d8315102e100c02987d507b23bd48218d850e6e3b540d9848f00ce0182029c403102e480c93f403580021b8c00a8b092a0a1154029905b21824f5c11d8449102e0a9c2018321177600d41b18443028604442e190430d76221a01cc0150b3200e440f8a0f1982095c02ec6e3103e283c644879d19821e4471c88ed194a211c07e821f0332164445f403980021b8c5b28a7300ba093c40f8a15141a2f3462680b5024e1dc46288ce5198e071c0f6803880c3207c50a8bcd141e1b8c10e829480bb017440f8a0f198201845858225194901864e9805c80bf207c5068c4d037a096c1ed87d680bb00043718b652a0a2c24539881f141e28545068cc1179a313461f80b5024e1dc46758c5119ca331c21281c704a200e202bc001141a4f9406140558f2e1944714405380020192017c19703320d0a00ac001002a029411c800102fa046c1d3864d0dc61e446a08845144a39f473f8ca5060200040be83a7251e046a00dc3dd044e46da00ac001002a2ccc9b58b38802b000400a8a6716ae0f5c1b58c8d103e19543268657141e28545068cb3074e0d3c64489f9179a313416c876b12fa061c316829f024e31a41e489130dde04e200ac01506d6207c5078cc1074e15d45fd802e802b4dac000836b103e283c6608257141a313450a8bcd0b2e1dc45b28e51015630c443280150dc625f409383f7014218cc01c8057049e006a028c001062e16ea027c3df0cae03b4742404d87be41d4646402d80020cc200dc0010dc629cc58495050035007627384930fd5006624984bb000d00565078cc10efe1e2c00e40078546144c0bc80168003001c1d38001002a046c2ba80191116269c4ff83b315d2004c1df87b90096068c18b86eb005a1a849868fd90c1204340e7854f06d203ac36d86492341012618c83170ff6305410e84a7042a1ce419c936300990056003881715d2012400383a70aea222c00c89a703d60c5c4ff83bf06d6208450e8a0f141a315c664894512be33540088c1306760cf402281fb01ca00541f683ef261a220c34086eb168217ec8664049800e222c00c89a715d207ac18b89ff077e0e9c1b5885f0002296c59a882121ce15145078a151892160c2c08cc9128a2f343048045174214c405f4041812e0f441e98f18802b25141cc8163072e33244108a19115e106c20c81e905a6240449484c11f7e005201ec0410162177a017c821141e315c0088cc1005e3cec5c4831b08a2082a01dcda5072a257a017c7fb1042)) (q (ReplayFast.packedGroup 6 0x287c61b8a25127619341eb81ad062e3fd400f80450a96350c07286ef021a0a4c1798905003206ba003c0050002001c1b38369035e0be40864007800a01a41eb8001074e0d5c350801320ba0434003855b0346028c03c815f0dd61eec1418a2701be039c4f28232800f1a8440b8c71023216147bb858c800b000440b83a706d60014380800d002e01cc0328d230aea283c50a8a0d18ae27e466a802b0e9e1bd4005800f00ba3054008802d077e0f041e9800708060c8416183d91dde1ee48218083036601dc060882c805b005c0008d23141e315c1d3800d00ca003c008805d141a335460a857500560dac002800b0dea1d3c50c88af142a2f344fc8cc900e61c0440b885f005a001c20182c307b21ee482181b3105a01043fd8eb5009100b60008d23143222bc507894519920e9c2ba836b062e4b7402280431b4a0cf43778090801f000400b8d23074e0034032857500560dac002800b102e0ebc350800f077e0f040038403064241a41db8d65080a4c84821816b03a60a443b785950bc2179c04084350da21b24297400f8002005c69183a7001a01942ba802b0d4228545e6836b000a003c0038403064241a4059904314da046411d87370e761fec2408a1d007a17d4033400f8002005c69183a7001a01942ba802b0e9e28544fc8a0f128a3324039836b000a1c0418b92dd1ade01146d28a1d067a019c07282f3006a003a015ca15179a000404e8099012e1cc402b4017801a005c00083a710be31241eb836b1a4601546468a0f142a28643268653191233244a58bcd115e2cbc52d926316fa4bfc14f825b068a009c4818d371c8201ec4af833b00761114969801d8116006618580bc802f00041eb800d06d6001440b83a71a4601546468a0f142a28643268c89012a2f344578a5b24c62df4201802306421a843be8027110e3ddc8218a6d023208ec39d8481007a179c2c585f1037e0e72006c00106d600141d38003001a005c003805d1a460f0418b857b20e6283c50a8a0d143201ac4af8cc9128a25e466a88af0dea002c8d980450086086c394844908e6018405089c1095e305405c81211035005e006800106d60014001800107ae0dac00283a71a4601546468a0f142a28643298c89199200245108bcd115e498c1598b11004e0d142bd8e4100f63bdc19d803b01ba086c05c882713822c32006c00106d6001400188170b0a00340038d2307820c5c8398a1501ba2f3435085e918b216fc240846d0db20262006c00107ae0dac00280031a46323450786491912288402c92ff0d4231c42f4877d013e0994102904301a5000e19080230806205c1d38aa1016205bc3b28eef273a1f6c04981a109f200c2000c001003204f400b811b001a000c3e181ad00d2061c00e8a25144e287c73f89f9189a25f44db8865230a104c246854704b6195c85c4019800200ac0064017800200341b4810d06ce06bc00187c300fe01a4038802d006e04f40a080ad002e28cc5188df11912324c6a281a30c9214a4061400d8002000c03f800d023602ac0098019000204f400187c300d20f5c0d6801d144a287c49d8df1189a39044be89b7230a129c03d8261067a1bbc07284ec803b00040348003030e04f43e189d307ae06b44cf8cb1016e0d1400e8a33127637c4720807b04c21bbc408401d92fa26dc8c284ac80330c8408d806907ae00645128a1f145639fc49d8df1189a22bc55887c310c625f42e2806907ae06b40c3801d0c9a15d48c884ad094e00bc14f8ff301da1fec03d937d0b5100be253838f0f2e21cc959840702b100762e2801d0c66043409387fb1a85006608d806907ae211c6a284c50ab619242738493016a0062006c00100061f0c03f8071005a04f40568017001a28c200bc8631d8e1a0423d84d300de0d842898bd11e8a1b52006c59900d232246648b7d1a8a1df42ad86490dea00fc648802f08f607dc00b821b001a52440e68324807f01a46448b7d0f2e351466481870f860f5c0d6859f068a1a142bd82231466268c6f88e4100f60cf4835803a805b000400187c300fe01a41eb802d1462394400980bb009600fa016c069191200245be80130176156a000c00100c60e0453b800526d6348c1eb8a0f142a28646468c89199200245e688af0c92498c5be8b1d0efa509c3cb83210dea009c0168b3b0c9a195c0fb8345050212a400c8b471c8202fc03d823d1021006637a84e7014e006404286f1045e3d5a016c38114ee018c1eb8c8d1a4628644578a0f1912498c5be8797004e509c0048b1d142a2f34664800501762d1c016804d033a00bc18d830b06060af2016cd23142a2f341c08a7700c60f5c6468a19115e283c644926316fa1e5c0138e410b32332400283450b3e01ec2bd8ef7067600ec06e821b0172209c4e08b2c804f254c0dc8193053d000603e80150e02017c039802d011a01946918c51000228540e383f5179a011c04d805d19ce023c7208026808f00b462880750642348c50a8bcd0d020fb42e28819008e019c08985f5207d011e6918a0d189a28545e689f9141e332462b802d18a20fd40e380eb010e011c036830907a6033415b8342808f071c02385472396103c28a8d96810f3fcc00887fb078d01b60e3807300da0a7c2f789ef095a385c3cf825480bf0dac40f8a0f1912498c50c88af141a313450a8bcd13f233243e18c5107ae) (q (ReplayFast.packedGroup 5 0x1bbc5128a1f1cfe24ec61b8045001a4114034800913ea105c37786ed035a130405483cb04b61e5c44d8f850ac2016a006c3170f8e1f14006904b00b5004640b84030642014c1ae83d90222410a007c0050002000c1b4810d06ce06bc005874f074e001c09e857b00d20f5c0d68013062e00241c889f5014a05740a08011144a287c47c8c37126a1bb43778045002a105c00788730c565354312862712621a0c4c184de802b004c03483d70f8e1f1407a805b12560594a6a8211054a0fb4927802080230014000800306d20434003813d00d2004c1d38367035e15ec18b8391014a0574300800b054e1bd45be8d450efa19241fe80c3004203fc123822d10ee21d4a1282190ee611d41478bd11d560202001c00b000a001c09e806907ae000440b83a70006005408d84c50c9a28945138a2b1cfe37c44fc88af1aba0434008801308060c8420887b92086390420b81b30222005c1ae854b1d0a0dec3778029035e0c2c2a340179c821fec18c831b1d6a1cd4247805a802300041d3800500d21934003813d098a289473f8d5d145622bc50f8c37134615ec1eb81ad062e007c02280430a96039437686ef052617ec2a4849f11ba42aa005c001074e0014003813d0af6068c0288023239e01e2001c001074e0014003813d0af601a41eb81ad102e002c20183210006029437187910c722dfc90988ed035e28944ea805311f246dc00d83d906361ee415e400b80020e9c0028007027a15ec03483d700260c5c004895713422754021800b021a230c3978011144a23e437686ef182a016a008c005000e04f403483d7035a00041d3926316fa35146488797004e0a7c12d8e41095a130424786ef0e69002e0028069000e00041d3813d0af6004c18b8391014a1bd41eb800912ae010c4fa80390e9e06b40058a25143e24ec47c8c3718061bb43778045001a105c00780330efa1e947af8dc5249e07bc16a81af018606ec0ea8020801f1944329825b0c563fa2006c0690f8a03d402d892b02ca45fc84b400b823a0014034800700020e9c09e857b062e0e44052800913aa255c1eb81ad24c62df46a28c910f2e009c324829f04b639040618903125234dc0f9862b098253544a38949127623e447f8c03003a1112003c0050002001c00a86a100160d941b480af0fd60432005c00500d200041d380070236131451389e513f20f5c0d6800b0ab6068c02880230146057c3dd88b92036013c009828301ca0ac2005c0010d42001403483a7000e046c2628a251be224ec1eb800b00260c8483487b9208629b408c823b0e6e1cec3fd84811a86009401e400b800a01a400083a7000e046c2628a2b115e) (ReplayFast.packedGroup 1 0x8005000e002c001836506ce06bc1b4810d0022004c18b874f00d20f5c1d3800f0236152c262864d0dda))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2306288 : (runProg 6 (evenMask 217) (s2306288,get4 s2306288 0) p2306288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h48 h51 h52 h56 h58 h59 h61 h64 h90 h91 h112 h115 h122 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2306288 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2936 121),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3835,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u91 Z1572 91),(R u112 Z2262 112)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3259 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z3942,Z1019,Z1019⟩,Z1746,Z2382⟩,⟨⟨(R Z473 u90 90),Z3469,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u32 Z1168 32),Z4039,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1904 u69 69),Z2541⟩,⟨⟨(R Z631 u69 69),Z3665,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1421,(R u57 Z2081 57),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z856 26),Z3874,(R u26 Z856 26),(R u26 Z856 26)⟩,(R (R u32 Z1613 32) u64 64),Z2294⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z3966,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1798 u115 115),(R u112 Z2414 112)⟩,⟨⟨Z529,Z3510,Z529,Z529⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4103,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1941 70),Z2586⟩,⟨⟨(R u70 Z667 70),Z3718,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1455,Z2135,Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z911 51),Z3898,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1682 65),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3992,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1837,(R u112 Z2468 112)⟩,⟨⟨Z561,Z3570,Z561,Z561⟩,⟨(R (R u26 Z1294 26) u58 58),Z4127,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u7 Z1976 7),Z2688⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2168 u122 122),(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3231,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z3920,Z979,Z979⟩,Z1718,(R u112 Z2357 112)⟩,⟨⟨Z425,Z3427,Z425,Z425⟩,⟨(R u7 Z1127 7),Z4014,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1876 u5 5),Z2488⟩,⟨⟨Z593,Z3623,Z593,Z593⟩,⟨(R u91 Z1373 91),Z4165,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u56 Z2014 56),Z2729⟩,⟨⟨Z739,Z3803,Z739,Z739⟩,Z1516,Z2219,(R (R Z2854 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2943 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3841,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1578 91),(R u112 Z2266 112)⟩,⟨⟨(R u7 Z295 7),Z3291,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z3946,Z1032,Z1032⟩,(R u51 Z1752 51),Z2396⟩,⟨⟨(R Z495 u27 27),Z3488,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4046,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u6 Z1914 6),Z2560⟩,⟨⟨(R u6 Z638 6),Z3683,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,(R u121 Z2098 121),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3086,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3878,Z868,Z868⟩,(R u1 Z1649 1),(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3974,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1812,Z2419⟩,⟨⟨Z538,Z3517,Z538,Z538⟩,⟨(R u121 Z1261 121),Z4110,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1949 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3733,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,(R Z2142 u58 58),Z2788⟩⟩,⟨⟨⟨Z141,(R (R (R Z3181 u58 58) u61 61) u64 64),Z141,Z141⟩,⟨(R u91 Z929 91),Z3902,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1693,Z2329⟩,⟨⟨Z391,Z3385,Z391,Z391⟩,⟨(R u70 Z1100 70),Z3996,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,(R u112 Z2473 112)⟩,⟨⟨Z572,Z3595,Z572,Z572⟩,⟨(R u91 Z1353 91),Z4133,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u71 Z1988 71),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨Z709,Z3776,Z709,Z709⟩,(R u26 Z1486 26),Z2183,(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3235 u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z986,Z3926,Z986,Z986⟩,Z1724,Z2361⟩,⟨⟨Z434,Z3436,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4021,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨(R Z602 u5 5),Z3641,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1387 26) 32),(R u112 Z2039 112),Z2736⟩,⟨⟨(R Z761 u48 48),Z3809,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1530 u90 90) u96 96),(R u112 Z2250 112),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3028 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z832 65),Z3860,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1590 32),Z2273⟩,⟨⟨(R u71 Z301 71),(R (R Z3312 u96 96) u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z3956,Z1039,Z1039⟩,Z1768,(R Z2404 u48 48)⟩,⟨⟨(R u91 Z506 91),Z3498,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R (R Z1214 u96 96) u120 120),Z4080,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u6 Z1921 6),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3696,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,(R u121 Z2106 121),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3097,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3882,Z884,Z884⟩,(R u1 Z1656 1),Z2307⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3341,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3978,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1824 u44 44) u52 52),Z2424⟩,⟨⟨(R Z552 u44 44),Z3524,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u26 Z1274 26),Z4114,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1958,(R u51 Z2610 51)⟩,⟨⟨Z682,Z3742,Z682,Z682⟩,Z1468,Z2150,(R Z2801 u120 120)⟩⟩,⟨⟨⟨Z164,Z3199,Z164,Z164⟩,⟨Z952,Z3906,Z952,Z952⟩,Z1699,Z2337⟩,⟨⟨(R u65 Z405 65),Z3408,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z4002,Z1110,Z1110⟩,Z1850,(R u112 Z2478 112)⟩,⟨⟨Z577,Z3612,Z577,Z577⟩,⟨(R u91 Z1360 91),Z4139,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨(R u71 Z721 71),Z3783,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R (R Z2193 u44 44) u59 59),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3244,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z3934,Z998,Z998⟩,Z1731,(R u112 Z2366 112)⟩,⟨⟨Z448,Z3443,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4027,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,(R u26 Z1391 26),Z2064,Z2745⟩,⟨⟨(R Z786 u96 96),Z3823,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1537 32),(R u112 Z2254 112),(R u56 (R Z2882 u52 52) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u91 Z3041 91) 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z840,Z3864,Z840,Z840⟩,(R (R u32 Z1609 32) u64 64),Z2281⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z3960,Z1048,Z1048⟩,Z1783,(R u112 Z2410 112)⟩,⟨⟨(R u91 Z519 91),Z3505,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4087,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,Z1926,Z2573⟩,⟨⟨(R u6 Z653 6),Z3712,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),Z2117,(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3101 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z897 u90 90),Z3886,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u65 Z1675 65),Z2315⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3982,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1831,(R u112 Z2462 112)⟩,⟨⟨Z556,Z3564,Z556,Z556⟩,⟨(R u26 Z1290 26),Z4121,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u7 Z1968 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),(R Z2164 u122 122),Z2806⟩⟩,⟨⟨⟨Z190,(R (R Z3207 u122 122) u125 125),Z190,Z190⟩,⟨(R Z973 u52 52),Z3916,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1707,(R Z2351 u48 48)⟩,⟨⟨(R u65 Z412 65),Z3417,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z4010,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1866,(R u112 Z2484 112)⟩,⟨⟨Z583,Z3616,Z583,Z583⟩,⟨(R u91 Z1369 91),Z4152,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3789,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1496 32),Z2200,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3255,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3938,Z1002,Z1002⟩,Z1742,(R u112 Z2371 112)⟩,⟨⟨(R Z468 u90 90),Z3462,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1155 71),Z4034,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),(R u121 Z2523 121)⟩,⟨⟨Z622,Z3656,Z622,Z622⟩,Z1395,(R u57 Z2074 57),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3829,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1549,Z2258,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2937 121),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3837,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1573 91),Z2263⟩,⟨⟨(R u7 Z285 7),(R Z3260 u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3943,Z1022,Z1022⟩,Z1748,Z2393⟩,⟨⟨Z474,Z3470,Z474,Z474⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4041,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,Z1905,Z2547⟩,⟨⟨(R Z632 u69 69),Z3668,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1427 u90 90) u96 96),(R u57 Z2083 57),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3875,Z858,Z858⟩,Z1640,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z3969,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1799,(R u112 Z2415 112)⟩,⟨⟨Z530,Z3512,Z530,Z530⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4104,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1944 70),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3719,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,(R (R Z2138 u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3178,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u27 27),Z3899,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1684 65),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z382 1),Z3380,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z3993,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R u112 Z2469 112)⟩,⟨⟨Z563,Z3589,Z563,Z563⟩,⟨(R (R u26 Z1295 26) u58 58),Z4129,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u7 Z1977 7),Z2689⟩,⟨⟨(R u7 Z703 7),Z3757,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1483 32),(R Z2169 u122 122),(R u56 (R u51 Z2811 51) 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z980,Z3921,Z980,Z980⟩,Z1720,(R u112 Z2358 112)⟩,⟨⟨Z428,Z3432,Z428,Z428⟩,⟨(R u7 Z1129 7),Z4015,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1878 u5 5),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z596,Z3632,Z596,Z596⟩,⟨(R u91 Z1374 91),Z4166,(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u56 Z2017 56),Z2730⟩,⟨⟨(R u32 Z742 32),Z3805,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1517,Z2220,(R (R Z2855 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2944 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z826 65),Z3854,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1579 91),(R u112 Z2267 112)⟩,⟨⟨(R u7 Z296 7),(R u112 Z3293 112),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z3951,Z1034,Z1034⟩,(R u51 Z1754 51),Z2398⟩,⟨⟨(R Z500 u27 27),Z3489,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4047,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u6 Z1915 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z641 6),Z3689,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1433,(R u121 Z2100 121),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3087,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3879,Z872,Z872⟩,(R u1 Z1650 1),Z2303⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3975,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1820 u44 44) u52 52),Z2420⟩,⟨⟨Z548,Z3519,Z548,Z548⟩,⟨(R u26 Z1270 26),Z4111,(R u26 Z1270 26),(R u26 Z1270 26)⟩,(R u70 Z1950 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3735,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,(R (R Z2143 u44 44) u58 58),Z2796⟩⟩,⟨⟨⟨Z161,(R (R Z3183 u58 58) u61 61),Z161,Z161⟩,⟨(R u91 Z935 91),Z3903,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1695,Z2334⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3997,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,(R u112 Z2475 112)⟩,⟨⟨Z574,Z3596,Z574,Z574⟩,⟨(R u91 Z1354 91),Z4135,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u71 Z1991 71),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u71 Z714 71),Z3778,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1487 26),Z2188,(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3236 u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z3929,Z987,Z987⟩,Z1725,Z2362⟩,⟨⟨(R u26 Z437 26),Z3437,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨(R u71 Z1142 71),Z4022,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z609,Z3642,Z609,Z609⟩,(R u32 (R u26 Z1388 26) 32),(R u112 Z2042 112),Z2738⟩,⟨⟨(R u112 Z769 112),Z3811,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1533 u90 90) u96 96),Z2251,(R u56 Z2869 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u91 Z3029 91) 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z834 65),Z3861,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1592 32),Z2276⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3957,Z1041,Z1041⟩,Z1773,(R Z2406 u48 48)⟩,⟨⟨(R u91 Z510 91),Z3500,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R (R Z1215 u96 96) u120 120),Z4081,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u6 Z1923 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3707,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1445,(R u121 Z2107 121),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3098,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z892 u90 90),Z3883,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1661,Z2309⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3979,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1825 u44 44) u52 52),Z2425⟩,⟨⟨(R Z553 u44 44),Z3539,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u26 Z1275 26),Z4116,(R u26 Z1275 26),(R u26 Z1275 26)⟩,(R u7 Z1962 7),(R u51 Z2613 51)⟩,⟨⟨Z686,Z3743,Z686,Z686⟩,Z1471,Z2154,(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z187,Z3200,Z187,Z187⟩,⟨Z956,Z3911,Z956,Z956⟩,Z1701,Z2339⟩,⟨⟨(R u65 Z408 65),Z3410,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),Z4005,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1851,(R u112 Z2480 112)⟩,⟨⟨Z578,Z3613,Z578,Z578⟩,⟨(R u91 Z1365 91),Z4148,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u71 Z1999 71),Z2706⟩,⟨⟨(R u71 Z723 71),Z3784,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2194 u44 44) u59 59),Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3245,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z3935,Z999,Z999⟩,Z1733,(R u112 Z2367 112)⟩,⟨⟨Z451,Z3445,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4029,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨Z616,Z3652,Z616,Z616⟩,(R u32 Z1392 32),(R u57 Z2067 57),(R Z2747 u125 125)⟩,⟨⟨Z792,Z3826,Z792,Z792⟩,(R u32 Z1538 32),(R u112 Z2255 112),(R (R u56 Z2883 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z845,Z3866,Z845,Z845⟩,(R (R u32 Z1610 32) u64 64),Z2283⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3961,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1795 u115 115),(R u112 Z2411 112)⟩,⟨⟨Z522,Z3506,Z522,Z522⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4088,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R u70 Z1935 70),Z2579⟩,⟨⟨Z656,Z3713,Z656,Z656⟩,(R Z1452 u61 61),Z2122,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3102 u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3895,Z898,Z898⟩,(R u65 Z1676 65),Z2317⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3987,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1833,(R u112 Z2464 112)⟩,⟨⟨Z558,Z3566,Z558,Z558⟩,⟨(R (R u26 Z1291 26) u58 58),Z4122,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,(R u7 Z1971 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z695 7),Z3750,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),Z2165,(R u56 (R u51 Z2807 51) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3209 u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u52 52),Z3917,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,(R Z2352 u48 48)⟩,⟨⟨Z417,Z3422,Z417,Z417⟩,⟨(R u7 Z1122 7),Z4011,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1869,(R u112 Z2485 112)⟩,⟨⟨Z584,Z3617,Z584,Z584⟩,⟨(R u91 Z1370 91),Z4159,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u71 Z2004 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3791,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1497 32),Z2209,Z2846⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3256,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,Z1743,Z2372⟩,⟨⟨Z469,Z3463,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4036,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z625,Z3658,Z625,Z625⟩,(R u91 Z1409 91),(R u57 Z2076 57),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3830,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2259,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2938 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3839,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,Z2264⟩,⟨⟨(R u7 Z286 7),(R Z3261 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3944,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1749 51),Z2394⟩,⟨⟨Z478,Z3471,Z478,Z478⟩,⟨(R u32 Z1174 32),Z4043,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1909 6),Z2548⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,Z1428,(R u121 Z2093 121),(R u56 Z2757 56)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z35,Z35⟩,⟨(R u26 Z860 26),Z3876,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u1 Z1644 1),(R Z2299 u61 61)⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨Z1057,Z3970,Z1057,Z1057⟩,Z1800,(R u112 Z2416 112)⟩,⟨⟨Z532,Z3514,Z532,Z532⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4106,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1946 70),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3721,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R (R Z2140 u44 44) u58 58),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3900,Z925,Z925⟩,(R u65 Z1685 65),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3382,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z3994,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1841,(R u112 Z2471 112)⟩,⟨⟨Z564,Z3591,Z564,Z564⟩,⟨(R u91 Z1349 91),Z4130,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u7 Z1978 7),Z2693⟩,⟨⟨(R u7 Z704 7),Z3763,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1484 32),Z2170,(R u56 (R u51 Z2812 51) 56)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z981,Z3922,Z981,Z981⟩,Z1721,(R u112 Z2359 112)⟩,⟨⟨(R u26 Z431 26),Z3433,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u7 Z1130 7),Z4018,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1879,(R u57 Z2493 57)⟩,⟨⟨Z599,Z3633,Z599,Z599⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,(R u56 Z2023 56),Z2732⟩,⟨⟨(R u32 Z745 32),Z3806,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1528 u90 90) u96 96),Z2221,(R (R Z2857 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z828 65),Z3858,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1584 u96 96),(R u112 Z2268 112)⟩,⟨⟨(R u7 Z297 7),(R u112 Z3296 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z3952,Z1035,Z1035⟩,(R u51 Z1760 51),Z2399⟩,⟨⟨(R u91 Z503 91),Z3491,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1190,Z4078,Z1190,Z1190⟩,(R u6 Z1918 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3690,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,(R u121 Z2102 121),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3095,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3880,Z875,Z875⟩,(R u1 Z1653 1),Z2304⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3337,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3976,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1822 u52 52),Z2421⟩,⟨⟨(R Z550 u44 44),Z3521,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u26 Z1271 26),Z4112,(R u26 Z1271 26),(R u26 Z1271 26)⟩,(R u70 Z1951 70),(R u51 Z2606 51)⟩,⟨⟨(R u70 Z677 70),Z3737,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1465,Z2145,Z2797⟩⟩,⟨⟨⟨Z162,(R (R Z3184 u58 58) u64 64),Z162,Z162⟩,⟨(R Z947 u115 115),Z3904,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1696,Z2335⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3998,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,(R u112 Z2476 112)⟩,⟨⟨Z575,Z3606,Z575,Z575⟩,⟨(R u91 Z1355 91),Z4137,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u71 Z1993 71),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u71 Z717 71),Z3780,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1488 26),(R (R Z2191 u44 44) u59 59),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z990,Z3930,Z990,Z990⟩,Z1727,Z2363⟩,⟨⟨(R u26 Z440 26),Z3439,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z610,Z3644,Z610,Z610⟩,(R u26 Z1389 26),(R u112 Z2048 112),Z2739⟩,⟨⟨(R u112 Z772 112),Z3816,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1534,Z2252,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3037 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z835 65),Z3862,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1595 32),Z2278⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3958,Z1043,Z1043⟩,Z1774,(R Z2407 u48 48)⟩,⟨⟨(R u91 Z512 91),Z3501,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1216,Z4083,Z1216,Z1216⟩,(R u6 Z1924 6),Z2568⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1449,(R u121 Z2109 121),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3099 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z895 u90 90),Z3884,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u65 Z1670 65),Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3980,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1826,Z2427⟩,⟨⟨Z554,Z3540,Z554,Z554⟩,⟨(R u26 Z1277 26),Z4118,(R u26 Z1277 26),(R u26 Z1277 26)⟩,(R u7 Z1965 7),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3745,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1476 u125 125),Z2158,(R Z2803 u120 120)⟩⟩,⟨⟨⟨Z188,(R (R Z3205 u122 122) u125 125),Z188,Z188⟩,⟨Z963,Z3912,Z963,Z963⟩,Z1704,Z2346⟩,⟨⟨(R u65 Z409 65),Z3412,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z4006,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,(R u112 Z2482 112)⟩,⟨⟨Z579,Z3614,Z579,Z579⟩,⟨(R u91 Z1367 91),Z4150,(R u91 Z1367 91),(R u91 Z1367 91)⟩,(R u71 Z2000 71),Z2707⟩,⟨⟨(R u71 Z726 71),Z3786,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 (R u26 Z1493 26) 32),(R (R Z2195 u44 44) u59 59),Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3246,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1736,(R u112 Z2368 112)⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4030,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,(R u121 Z2519 121)⟩,⟨⟨Z618,Z3653,Z618,Z618⟩,(R u32 Z1393 32),(R u57 Z2070 57),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1543 32),(R u112 Z2256 112),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z847 26),Z3868,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R u32 Z1611 32) u64 64),Z2285⟩,⟨⟨(R u71 Z311 71),Z3322,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3962,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1796 u115 115),(R u112 Z2412 112)⟩,⟨⟨Z527,Z3508,Z527,Z527⟩,⟨(R u57 Z1234 57),Z4089,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),Z2580⟩,⟨⟨(R u70 Z661 70),Z3715,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),Z2124,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z902 51),Z3896,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1679 65),Z2320⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z3988,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1835,(R u112 Z2466 112)⟩,⟨⟨Z559,Z3568,Z559,Z559⟩,⟨(R (R u26 Z1292 26) u58 58),Z4123,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u7 Z1973 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u7 Z697 7),Z3752,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),(R Z2166 u122 122),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3210 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u52 52),Z3918,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1715,(R Z2353 u48 48)⟩,⟨⟨Z421,Z3424,Z421,Z421⟩,⟨(R u7 Z1124 7),Z4012,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1874 u5 5),(R u112 Z2486 112)⟩,⟨⟨Z590,Z3619,Z590,Z590⟩,⟨(R u91 Z1371 91),Z4160,(R u91 Z1371 91),(R u91 Z1371 91)⟩,Z2005,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3792,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u26 Z1499 26),Z2217,Z2847⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,Z1744,Z2374⟩,⟨⟨(R Z471 u90 90),Z3465,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨Z1158,Z4037,Z1158,Z1158⟩,(R Z1902 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1410 91),(R u57 Z2078 57),Z2753⟩,⟨⟨(R u1 Z804 1),Z3832,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1560 u27 27),(R u112 Z2260 112),(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2942 121),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3840,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2265⟩,⟨⟨(R u7 Z287 7),(R Z3263 u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z3945,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1751,Z2395⟩,⟨⟨Z481,Z3472,Z481,Z481⟩,⟨(R u56 Z1176 56),Z4045,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u6 Z1912 6),Z2551⟩,⟨⟨(R u6 Z635 6),Z3675,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,(R u121 Z2096 121),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3083,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u26 Z863 26),Z3877,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u1 Z1647 1),(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3973,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1803,(R u112 Z2418 112)⟩,⟨⟨Z533,Z3515,Z533,Z533⟩,⟨(R u121 Z1260 121),Z4108,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1947 70),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3722,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1459,(R (R Z2141 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z926 91),Z3901,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1687,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3384,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z3995,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1842,(R u112 Z2472 112)⟩,⟨⟨Z565,Z3593,Z565,Z565⟩,⟨(R u91 Z1351 91),Z4131,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z1979,(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u7 Z706 7),Z3775,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1485 32),Z2181,(R u56 (R u51 Z2813 51) 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z3925,Z982,Z982⟩,Z1722,Z2360⟩,⟨⟨(R u26 Z433 26),Z3434,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1132,Z4020,Z1132,Z1132⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨(R Z601 u5 5),Z3635,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1386 26) 32),(R Z2033 u48 48),Z2733⟩,⟨⟨(R u32 Z751 32),Z3808,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1529 u90 90) u96 96),Z2222,(R u56 Z2862 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3026 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3859,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1589 32),Z2269⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u112 Z3302 112),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z3955,Z1037,Z1037⟩,(R u51 Z1763 51),Z2401⟩,⟨⟨Z504,Z3495,Z504,Z504⟩,⟨(R (R Z1213 u96 96) u120 120),Z4079,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u6 Z1920 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3691,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1436,(R u121 Z2104 121),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3096,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3881,Z878,Z878⟩,(R u1 Z1655 1),Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3339,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3977,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1823 u44 44) u52 52),Z2422⟩,⟨⟨(R Z551 u44 44),Z3522,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u26 Z1272 26),Z4113,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1952,(R u51 Z2607 51)⟩,⟨⟨(R u70 Z679 70),Z3739,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,Z2148,(R Z2800 u120 120)⟩⟩,⟨⟨⟨Z163,Z3198,Z163,Z163⟩,⟨Z951,Z3905,Z951,Z951⟩,Z1698,Z2336⟩,⟨⟨(R u65 Z403 65),Z3390,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1105,Z4001,Z1105,Z1105⟩,Z1849,(R u112 Z2477 112)⟩,⟨⟨Z576,Z3611,Z576,Z576⟩,⟨(R u91 Z1356 91),Z4138,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u71 Z720 71),Z3782,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2192 u44 44),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3242,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3933,Z992,Z992⟩,Z1730,Z2365⟩,⟨⟨Z443,Z3441,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z612,Z3645,Z612,Z612⟩,(R u26 Z1390 26),(R Z2060 u120 120),Z2742⟩,⟨⟨(R u112 Z778 112),Z3817,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1536 32),Z2253,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z3038 91) 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z837 65),Z3863,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1601 32),Z2280⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3959,Z1045,Z1045⟩,Z1777,(R u112 Z2409 112)⟩,⟨⟨(R u91 Z516 91),Z3503,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4085,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R u6 Z1925 6),Z2570⟩,⟨⟨(R u6 Z651 6),Z3710,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),Z2112,(R u56 Z2767 56)⟩⟩,⟨⟨⟨Z88,(R Z3100 u122 122),Z88,Z88⟩,⟨(R Z896 u90 90),Z3885,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u65 Z1673 65),Z2313⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R u6 Z1076 6),Z3981,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1828,Z2434⟩,⟨⟨Z555,Z3563,Z555,Z555⟩,⟨(R u26 Z1286 26),Z4120,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R u7 Z1967 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),Z2161,(R Z2805 u120 120)⟩⟩,⟨⟨⟨Z189,(R (R Z3206 u122 122) u125 125),Z189,Z189⟩,⟨Z972,Z3915,Z972,Z972⟩,Z1705,Z2348⟩,⟨⟨(R u65 Z411 65),Z3415,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z4009,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1860,(R u112 Z2483 112)⟩,⟨⟨Z580,Z3615,Z580,Z580⟩,⟨(R u91 Z1368 91),Z4151,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u71 Z2002 71),Z2712⟩,⟨⟨(R u71 Z727 71),Z3787,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 (R u26 Z1494 26) 32),(R Z2196 u59 59),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3247,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z3937,Z1001,Z1001⟩,Z1741,(R u112 Z2369 112)⟩,⟨⟨Z460,Z3451,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4031,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,(R u121 Z2522 121)⟩,⟨⟨Z619,Z3654,Z619,Z619⟩,(R u32 Z1394 32),(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3828,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1544 32),Z2257,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z854 26),Z3873,(R u26 Z854 26),(R u26 Z854 26)⟩,(R (R u32 Z1612 32) u64 64),Z2287⟩,⟨⟨(R u71 Z312 71),Z3324,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3965,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1797 u115 115),(R u112 Z2413 112)⟩,⟨⟨Z528,Z3509,Z528,Z528⟩,⟨(R u57 Z1235 57),Z4102,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1940 70),Z2583⟩,⟨⟨(R u70 Z664 70),Z3716,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),Z2126,Z2778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z905 51),Z3897,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1681 65),(R Z2323 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z3991,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1836,(R u112 Z2467 112)⟩,⟨⟨Z560,Z3569,Z560,Z560⟩,⟨(R (R u26 Z1293 26) u58 58),Z4125,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u7 Z1974 7),Z2687⟩,⟨⟨(R u7 Z700 7),Z3754,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,(R Z2167 u122 122),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3211,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u52 52),Z3919,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1716,(R u112 Z2356 112)⟩,⟨⟨(R u26 Z424 26),Z3425,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u7 Z1126 7),Z4013,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1875 u5 5),(R u112 Z2487 112)⟩,⟨⟨Z592,Z3620,Z592,Z592⟩,⟨(R u91 Z1372 91),Z4161,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2011,(R Z2726 u61 61)⟩,⟨⟨Z735,Z3801,Z735,Z735⟩,(R u26 Z1500 26),Z2218,(R (R Z2853 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3258 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3941,Z1013,Z1013⟩,Z1745,Z2380⟩,⟨⟨(R Z472 u90 90),Z3467,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨Z1163,Z4038,Z1163,Z1163⟩,(R Z1903 u69 69),(R Z2537 u115 115)⟩,⟨⟨(R Z628 u69 69),Z3663,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1411 91),(R u57 Z2080 57),(R u56 Z2754 56)⟩,⟨⟨(R u1 Z806 1),Z3833,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1571 91),(R u112 Z2261 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2306288 ok2306288)
