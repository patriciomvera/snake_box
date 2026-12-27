import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2473393 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 2039929) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 122609976631447)) (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 16107044881) (lf 4094009387) (lf 4094009387)) (lf 5570617411) (lf 15369789635)) (node (node (lf 5838675991) (lf 3178813) (lf 5838675991) (lf 5838675991)) (node (lf 3557187619) (lf 136352327729216) (lf 3557187619) (lf 3557187619)) (lf 12101424440460528091144) (lf 59930565173291)) (node (node (lf 6241394717) (lf 3309935) (lf 6241394717) (lf 6241394717)) (lf 105565532881048) (lf 14966972615) (lf 62129856929839))) (node (node (node (lf 73733) (lf 17181941996) (lf 73733) (lf 73733)) (node (lf 1026915284114751620) (lf 12482723847) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 4228341791) (lf 8120770585)) (node (node (lf 1187977) (lf 3227927) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 130307766132963)) (node (node (lf 13745439023113) (lf 3227973) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363446580124630417428) (lf 131955623329876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1486246156383649867) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 3424633) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 132505178579145) (lf 132507192090799))) (node (node (node (lf 1630343) (lf 17249050865) (lf 1630343) (lf 1630343)) (node (lf 126455515504774) (lf 15704342535) (lf 126455515504774) (lf 126455515504774)) (lf 11806208975238779568160) (lf 6376054815)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 16912449576) (lf 12819243183) (lf 12819243183)) (lf 8412634141899923931268) (lf 1612349146651181126)) (node (node (lf 720660063086346376) (lf 3424597) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228276263) (lf 126459138850916) (lf 4228276263) (lf 4228276263)) (lf 6241755211) (lf 68727060930637)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 14430134419) (lf 13577312605488510795824))) (node (node (node (lf 1286277) (lf 3326211) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 12885426193) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728433) (lf 17181687968)) (node (node (lf 117108257235091) (lf 3309873) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446953) (lf 117660227125306) (lf 62126769446953) (lf 62126769446953)) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 120407060603027) (lf 3359079) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 5436465227) (lf 132507057823949)) (node (node (lf 6644080675) (lf 12482723845) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 117112149942421) (lf 141303419314353)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754200363192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 16643981317) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 118211594469526)) (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 16912449553) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 15504007331)) (node (node (lf 84023517438318590189256710) (lf 3350935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417811) (lf 14631370824) (lf 417811) (lf 417811)) (lf 114912455614601) (lf 13355938164705535279146)) (node (node (lf 10805813403) (lf 3441009) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 1712209) (lf 7584211023))) (node (node (node (lf 1122437) (lf 16980476092) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 13422362631) (lf 2751782947) (lf 2751782947)) (lf 106115691405471) (lf 120410684874907)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 12080021544) (lf 3288719403) (lf 3288719403)) (lf 97926090784102505085681668) (lf 130307766132933)) (node (node (lf 3825410071) (lf 3342663) (lf 3825410071) (lf 3825410071)) (node (lf 101716973740181) (lf 125358687682646) (lf 101716973740181) (lf 101716973740181)) (lf 129206375243971) (lf 62129722712165)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 1728595) (lf 131407411994799))) (node (node (node (lf 684626317392527492) (lf 141303956250817) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339370061861) (lf 16643981319) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421881) (lf 14967070879)) (node (node (lf 14161240211) (lf 3424553) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 828750302635262088) (lf 3342685) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1396146674166186006) (lf 138553766936676) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7315529805) (lf 110016382146554406048989228)) (node (node (lf 10625473221738958618640) (lf 1105925) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 1744981) (lf 141303419363565))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 14227767313) (lf 129204227498147) (lf 129204227498147)) (lf 141300197695649) (lf 1859683)) (node (node (lf 99516339658901) (lf 3424565) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494649641645356941328) (lf 128655343566906) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 7896134315035445444742) (lf 136905372803301)) (node (node (lf 120409073901723) (lf 3539303) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 5302214727) (lf 139104127590605)) (node (node (lf 3422904355) (lf 13422362629) (lf 3422904355) (lf 3422904355)) (lf 103916399665309) (lf 117112082825364) (lf 8892402629997261095088)))) (node (node (node (node (lf 1204359) (lf 140754200363192) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1105937) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592315) (lf 8120885333)) (node (node (lf 1695903) (lf 3490067) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 102264782405656) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 1876069)) (node (node (lf 118208171532435) (lf 3473729) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 131954818023496) (lf 12148170915) (lf 12148170915)) (lf 936859236700815496) (lf 131407546245291)) (node (node (lf 12684894365) (lf 3359091) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051482) (lf 12396576851988690042896) (lf 61030076833839))) (node (node (node (lf 1105927) (lf 25636487230) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 14362001415) (lf 6912548903) (lf 6912548903)) (lf 105565935485086) (lf 120410617757850)) (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 14227767336) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 1062977070778040516)) (node (node (lf 84122774184073) (lf 3244363) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 136353804124246) (lf 101716973625493) (lf 101716973625493)) (lf 129207314800843) (lf 68726792478821)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 5839151171) (lf 1080995317645164718))) (node (node (node (lf 630801) (lf 3162371) (lf 630801) (lf 630801)) (node (lf 10920724715757726105608) (lf 10200743953) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691389089) (lf 122610245099679)) (node (node (lf 29139004465171) (lf 3195179) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 126455917625396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 128108608413863)) (node (node (lf 32437673615379) (lf 3318163) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362543157) (lf 138553901154406) (lf 4362543157) (lf 4362543157)) (lf 14027432139) (lf 132507057873101)) (node (node (lf 106113677893785) (lf 1089553) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 51132995625029) (lf 132507192074417))) (node (node (node (lf 385041) (lf 3211529) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 1785873) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595480224) (lf 6778806307)) (node (node (lf 6641530511650192507012) (lf 3408183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 109964048269376) (lf 132504104607917) (lf 132504104607917)) (lf 8486466157489704943750) (lf 1117024664621465828)) (node (node (lf 981886983818403986) (lf 3457387) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953443865) (lf 7449862223) (lf 8855504637150434525356)) (node (node (lf 12013838499) (lf 14362001413) (lf 12013838499) (lf 12013838499)) (lf 106115557138605) (lf 6376054855) (lf 811091)))) (node (node (node (node (lf 1597587) (lf 208915598770236) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 327687) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 8120885273)) (node (node (lf 139273) (lf 3227925) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 117657945423896) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 1603340847750594596)) (node (node (lf 963857191877664902) (lf 3457347) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 837768498751226002) (lf 14631469140) (lf 837768498751226002) (lf 837768498751226002)) (lf 1044949476249731208) (lf 131407411765419)) (node (node (lf 2214846491) (lf 3539315) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 14027448521) (lf 7449927727))) (node (node (node (lf 581639) (lf 210014103650366) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738222010417) (lf 1567303803253391388)) (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 15435874344) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 1062977070777794724)) (node (node (lf 101715631349909) (lf 3211601) (lf 101715631349909) (lf 101715631349909)) (node (lf 828761849185206420) (lf 15705260138) (lf 828761849185206420) (lf 828761849185206420)) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 14295916739) (lf 62129856946225))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 12080021521) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171377) (lf 17248805025)) (node (node (lf 46732801187861) (lf 3326251) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 138550545711156) (lf 62126769446959) (lf 62126769446959)) (lf 118210990497987) (lf 1071984270166769830)) (node (node (lf 87421711769747) (lf 3424613) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543145) (lf 136355548954736) (lf 4362543145) (lf 4362543145)) (lf 15906513101) (lf 130307900350637)) (node (node (lf 7084274890716363292816) (lf 327685) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 6241820693) (lf 132507057856689))) (node (node (node (lf 647175) (lf 3244301) (lf 647175) (lf 647175)) (node (lf 1053944578930204834) (lf 15435874321) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4765294659) (lf 7181459523)) (node (node (lf 7822230220957885309060) (lf 3359035) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564863632) (lf 125357211287616) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 40136939708425) (lf 1117024664621449416)) (node (node (lf 4093878299) (lf 3342701) (lf 4093878299) (lf 4093878299)) (lf 106115288703129) (lf 16040730831) (lf 1957999)) (node (node (lf 15235080355) (lf 15301640197) (lf 15235080355) (lf 15235080355)) (lf 139101174472861) (lf 52232641470487) (lf 1859795))))) (node (node (node (node (node (lf 286727) (lf 25233924152) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 122609976533143)) (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 16107315312) (lf 7315234859) (lf 7315234859)) (lf 5570650179) (lf 15369789603)) (node (node (lf 2080563219) (lf 3195197) (lf 2080563219) (lf 2080563219)) (node (lf 3557187603) (lf 138551351017536) (lf 3557187603) (lf 3557187603)) (lf 114912455614661) (lf 61030076801067)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 136352328261812) (lf 16040714439) (lf 7584211047))) (node (node (node (lf 172037) (lf 140754468831420) (lf 172037) (lf 172037)) (node (lf 1026919682161262724) (lf 12483354682) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 516143) (lf 122610245066955)) (node (node (lf 1319057) (lf 3277079) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 128108474425541)) (node (node (lf 1677910037) (lf 3162439) (lf 1677910037) (lf 1677910037)) (node (lf 11363464594523139899412) (lf 136353669906516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416455883) (lf 1062978719843958954)) (node (node (lf 4228112411) (lf 3449251) (lf 4228112411) (lf 4228112411)) (lf 105015911276715) (lf 16174948557) (lf 132507192058063))) (node (node (node (lf 1122313) (lf 141304224686273) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 15704580202) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779502624) (lf 1576312102153994270)) (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 102266661453876) (lf 16040468655) (lf 16040468655)) (lf 8412670170696942895236) (lf 1612349146651181094)) (node (node (lf 828750302635278484) (lf 3424599) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4228177943) (lf 128658162139236) (lf 4228177943) (lf 4228177943)) (lf 7315497035) (lf 68727060930605)) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 14698569923) (lf 1657386792661942320))) (node (node (node (lf 1417349) (lf 3350935) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 12886089792) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728417) (lf 140752388227232)) (node (node (lf 99516339626131) (lf 3326257) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 14631256122) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007486173379) (lf 136905372803303)) (node (node (lf 120409073885339) (lf 3408231) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 5436465223) (lf 132507057823917)) (node (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 14295908548) (lf 132506789224625)))) (node (node (node (node (lf 1204357) (lf 17181909176) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 16644087928) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 122060220711062)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 16912621692) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 15772442819)) (node (node (lf 87421443301523) (lf 3375425) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840803) (lf 125357748158536) (lf 3959840803) (lf 3959840803)) (lf 128107132035269) (lf 13355929156955920744490)) (node (node (lf 10537361557) (lf 3457393) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 62127843434573) (lf 7584210991))) (node (node (node (lf 1220741) (lf 140754468831420) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 13422878792) (lf 56627600613411) (lf 56627600613411)) (lf 105565935583406) (lf 122060489244874)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 12482723880) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 130307766132901)) (node (node (lf 18143619751945) (lf 3457353) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996995733) (lf 126458199326806) (lf 103915996995733) (lf 103915996995733)) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (lf 7010609527555859234970) (lf 5839167571) (lf 1080995317913796814))) (node (node (node (lf 900799099506311300) (lf 17249018049) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 16644104312) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421857) (lf 14967038159)) (node (node (lf 7748434236364146507923) (lf 3457321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 117659824472116) (lf 12819226791) (lf 12819226791)) (lf 56629748359235) (lf 128108608643271)) (node (node (lf 1269787) (lf 3162463) (lf 1269787) (lf 1269787)) (node (lf 1396149973103722518) (lf 128658296356966) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 10805829789) (lf 1089543) (lf 10805829789) (lf 10805829789)) (lf 35738221977645) (lf 6241820755) (lf 132507192107217))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 14228267092) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 6913040483)) (node (node (lf 117108525703317) (lf 3473717) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783085) (lf 131953878499386) (lf 106114751783085) (lf 106114751783085)) (lf 8486430125394151096454) (lf 132506789388489)) (node (node (lf 120409073868947) (lf 3359083) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 6375989323) (lf 139104127590573)) (node (node (lf 6644129827) (lf 13422862408) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 117112082825364) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1187975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4362592303) (lf 5839167513)) (node (node (lf 1695919) (lf 3522835) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 105563317338136) (lf 11611234469) (lf 11611234469)) (lf 14161600707) (lf 59930162520101)) (node (node (lf 711652314142883974) (lf 3522881) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (lf 8560226109437932765320) (lf 130307900137643)) (node (node (lf 12684861589) (lf 3391859) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 114912858317001) (lf 7449960527))) (node (node (node (lf 73735) (lf 25636356158) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 14362402902) (lf 56628003266595) (lf 56628003266595)) (lf 105015844126878) (lf 999919527894007962)) (node (node (lf 5570224147) (lf 3178789) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 14362001448) (lf 4228243499) (lf 4228243499)) (lf 125907840311491) (lf 1062977070778040484)) (node (node (lf 101715094462613) (lf 3293515) (lf 101715094462613) (lf 101715094462613)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 59930565189709)) (node (node (lf 14966595743) (lf 3441021) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 5839151123) (lf 1076488969238724782))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (node (lf 10920724719606218145800) (lf 10201735192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744825) (lf 1004422578034032798)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 128654940913716) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 1071984270166999238)) (node (node (lf 10404224882845128286226) (lf 3514795) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825639465) (lf 131957099724906) (lf 3825639465) (lf 3825639465)) (lf 13758980293) (lf 132507057873069)) (node (node (lf 10805813401) (lf 1187973) (lf 10805813401) (lf 10805813401)) (lf 68723839311901) (lf 51132995624981) (lf 132507191877809))) (node (node (node (lf 647185) (lf 3227913) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 1786001) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 7181492323)) (node (node (lf 7822122132367603810436) (lf 3424567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864788446912544912) (lf 116561118134336) (lf 864788446912544912) (lf 864788446912544912)) (lf 1646665) (lf 1080992019110461640)) (node (node (lf 1286173) (lf 3178861) (lf 1286173) (lf 1286173)) (lf 66524816023593) (lf 14027448523) (lf 9298240007368015970476)) (node (node (lf 15235063971) (lf 14362386518) (lf 15235063971) (lf 15235063971)) (lf 106115557138589) (lf 6376054807) (lf 811059)))) (node (node (node (node (lf 1597603) (lf 208915598639164) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 1105960) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 8120868937)) (node (node (lf 270353) (lf 3277077) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 14630977560) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 1603336999258325028)) (node (node (lf 963857191810515078) (lf 3490115) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 129207851638955)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 132505178595529) (lf 110620845065368920025317422))) (node (node (node (lf 1122439) (lf 141304224751857) (lf 1122439) (lf 1122439)) (node (lf 127005338427555) (lf 15301927012) (lf 127005338427555) (lf 127005338427555)) (lf 35738221944865) (lf 12839492372788570325020)) (node (node (lf 10403094675) (lf 3326245) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 15704342568) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 1892455)) (node (node (lf 101715094446217) (lf 3244369) (lf 101715094446217) (lf 101715094446217)) (node (lf 846776247694688404) (lf 16107913328) (lf 846776247694688404) (lf 846776247694688404)) (lf 1679437) (lf 68727060930661)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 14295916691) (lf 1657386792662171728))) (node (node (node (lf 1286289) (lf 3260675) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 12080783412) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171361) (lf 17248690337)) (node (node (lf 83418980732527781374738436) (lf 3178801) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416605737) (lf 105565599039546) (lf 35737416605737) (lf 35737416605737)) (lf 127007083520195) (lf 1071983720075411622)) (node (node (lf 102815008792731) (lf 3457381) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543129) (lf 138554572243056) (lf 4362543129) (lf 4362543129)) (lf 15906480325) (lf 139104127639757)) (node (node (lf 2617548835) (lf 1089576) (lf 2617548835) (lf 2617548835)) (lf 95509714830349899919622172) (lf 5704818709) (lf 141303419347153))) (node (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 15436226662) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 7181459491)) (node (node (lf 1237015) (lf 3391803) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (lf 5436416071) (lf 1925227)) (node (node (lf 6241361947) (lf 3162479) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 13893198023) (lf 62129856929895)) (node (node (lf 12013887651) (lf 15301910628) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 47834326425623) (lf 1859763))))) (node (node (node (node (node (lf 286739) (lf 141303956185273) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 16107044869) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 122060220809414)) (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 6644392003) (lf 15772475619)) (node (node (lf 5838659603) (lf 3277117) (lf 5838659603) (lf 5838659603)) (node (lf 483379) (lf 116561655005256) (lf 483379) (lf 483379)) (lf 128106595147973) (lf 13355938164705535475786)) (node (node (lf 6241361941) (lf 3375473) (lf 6241361941) (lf 6241361941)) (lf 136351858458776) (lf 16040845519) (lf 62129856897103))) (node (node (node (lf 303109) (lf 17181941948) (lf 303109) (lf 303109)) (node (lf 1026919682631049348) (lf 12885426183) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 516127) (lf 122610245066907)) (node (node (lf 1450129) (lf 3162395) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 128108474425509)) (node (node (lf 18143619768329) (lf 3211591) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509478091) (lf 1071985919098699946)) (node (node (lf 6375596059) (lf 3473785) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 16174948553) (lf 132507192058031))) (node (node (node (lf 40134926082057) (lf 17249050817) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 16107044871) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238511067168) (lf 14967070935)) (node (node (lf 14161207443) (lf 3375401) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 105565196386356) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 1612345298024710182)) (node (node (lf 828746454143238280) (lf 3195229) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1396149973103820838) (lf 131956697071716) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5436448837) (lf 68726792429645)) (node (node (lf 35736342749209) (lf 3539327) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 14698569875) (lf 1657386792527724592))) (node (node (node (lf 1679493) (lf 3416479) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 13422362641) (lf 129204361732267) (lf 129204361732267)) (lf 106115288670369) (lf 140752388227232)) (node (node (lf 117108525670547) (lf 3375413) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494582086001678942224) (lf 125356808634426) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023044291) (lf 132506789404873)) (node (node (lf 102815008776339) (lf 3424615) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 6376005711) (lf 139104396091597)) (node (node (lf 3422871587) (lf 12885426181) (lf 3422871587) (lf 3422871587)) (lf 139101174472891) (lf 117112082825364) (lf 9445818464107210014928)))) (node (node (node (node (lf 1335429) (lf 16712007864) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 4362592315) (lf 999917328870719638)) (node (node (lf 1695879) (lf 3358995) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 10200875032) (lf 7315234853) (lf 7315234853)) (lf 14161584323) (lf 15772442787)) (node (node (lf 118207768879251) (lf 3408193) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 126457259802696) (lf 3959840787) (lf 3959840787)) (lf 128106595131529) (lf 13355938164155175485482)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (lf 33539064487979) (lf 62127843434569) (lf 7449960551))) (node (node (node (lf 1351813) (lf 7449862207) (lf 1351813) (lf 1351813)) (node (lf 3154452519) (lf 14227767303) (lf 3154452519) (lf 3154452519)) (lf 105565935583390) (lf 122060489244826)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 12885426216) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 128108474179749)) (node (node (lf 2214797333) (lf 3162443) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447589) (lf 128657222615126) (lf 103916265447589) (lf 103916265447589)) (lf 120410416439491) (lf 62129722712141)) (node (node (lf 10805829787) (lf 3375485) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 5704933443) (lf 1080995317913796782))) (node (node (node (lf 237585) (lf 17248952513) (lf 237585) (lf 237585)) (node (lf 10920724719606218145828) (lf 16912449543) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744829) (lf 14967038111)) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 14631206964) (lf 16040452263) (lf 16040452263)) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 32437673631771) (lf 3211615) (lf 32437673631771) (lf 32437673631771)) (node (lf 1396149972701069334) (lf 131956831289446) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7315497029) (lf 132507057873125)) (node (node (lf 10805829785) (lf 1106053) (lf 10805829785) (lf 10805829785)) (lf 35738221977629) (lf 5704933445) (lf 141303419363561))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 14362001425) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545776) (lf 7181475939)) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030849709) (lf 136351925076026) (lf 132503030849709) (lf 132503030849709)) (lf 8486466154191170060422) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 3391851) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 6375989319) (lf 9298240007368016167116)) (node (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 14295793812) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597575) (lf 68726792364093) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 10200743943) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4362592287) (lf 8120885321)) (node (node (lf 927837191354318982) (lf 3178773) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 109961363914776) (lf 12684992683) (lf 12684992683)) (lf 15235342531) (lf 55531981545509)) (node (node (lf 7895918115861830975622) (lf 3547567) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824099) (lf 138551887888456) (lf 12550824099) (lf 12550824099)) (lf 1044945627757707400) (lf 131407411962059)) (node (node (lf 846764701413228692) (lf 3424627) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584825526706189451290) (lf 14027448525) (lf 7449960495))) (node (node (node (lf 188423) (lf 210014103650366) (lf 188423) (lf 188423)) (node (lf 6912532515) (lf 1785863) (lf 6912532515) (lf 6912532515)) (lf 1581121) (lf 68725718556749)) (node (node (lf 5570256915) (lf 3195173) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 1785896) (lf 7449468971) (lf 7449468971)) (lf 125908377182403) (lf 1044961022799544484)) (node (node (lf 101715631349911) (lf 3342667) (lf 101715631349911) (lf 101715631349911)) (node (lf 846777897163571364) (lf 15302606948) (lf 846777897163571364) (lf 846777897163571364)) (lf 981897982156300482) (lf 59930565189677)) (node (node (lf 10671579287) (lf 3473789) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 14430150867) (lf 1974385))) (node (node (node (lf 630813) (lf 3195139) (lf 630813) (lf 630813)) (node (lf 10920724719606218129416) (lf 327697) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691323553) (lf 17248805073)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622121) (lf 131953475846196) (lf 35737416622121) (lf 35737416622121)) (lf 98530627489893313900199942) (lf 1071984270166999206)) (node (node (lf 1270031589472165906) (lf 3375461) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3825639449) (lf 136355146301546) (lf 3825639449) (lf 3825639449)) (lf 15906480331) (lf 139104127639781)) (node (node (lf 12953329821) (lf 10200743941) (lf 12953329821) (lf 12953329821)) (lf 68723570810925) (lf 46734814781461) (lf 141303419347177))) (node (node (node (lf 253959) (lf 3178765) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 15301640209) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 7822230218758660702340) (lf 3473719) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026328720) (lf 117660629778496) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 44535120453701) (lf 1117020816129425608)) (node (node (lf 2214830107) (lf 3195245) (lf 2214830107) (lf 2214830107)) (lf 66524816023577) (lf 14027448519) (lf 9298226494919463764140)) (node (node (lf 11476983971) (lf 1785861) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 5839052823) (lf 679987)))) (node (node (node (node (lf 873787397950718084) (lf 1711436585126035516) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 12080021511) (lf 125906229502117) (lf 125906229502117)) (lf 516155) (lf 5704851481)) (node (node (lf 401425) (lf 3162391) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 125354526933016) (lf 15906250925) (lf 15906250925)) (lf 55530236715075) (lf 13134568224772871192612)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782372) (lf 126458065109076) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829174300739) (lf 1071986469458690250)) (node (node (lf 4228128799) (lf 3375481) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 16174948559) (lf 132507192090855))) (node (node (node (lf 1237127) (lf 17249050873) (lf 1237127) (lf 1237127)) (node (lf 95668720124038) (lf 15435874311) (lf 95668720124038) (lf 95668720124038)) (lf 96716463925156082222497824) (lf 1826911)) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 16107044904) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 61029808365607)) (node (node (lf 101715631349897) (lf 3342673) (lf 101715631349897) (lf 101715631349897)) (node (lf 846777897163456660) (lf 16644784248) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 62129722662989)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 14698602707) (lf 1657386792662171696))) (node (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 12482723857) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 17181688016)) (node (node (lf 86321931657363) (lf 3211569) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 109963645616186) (lf 62125695672361) (lf 62125695672361)) (lf 118211393167559) (lf 132506789404901)) (node (node (lf 120407194837147) (lf 3506533) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120705081) (lf 138555109113976) (lf 8120705081) (lf 8120705081)) (lf 1062963875027697860) (lf 139104127639725)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 51132995510293) (lf 132507057660081))) (node (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 15704342545) (lf 3288703019) (lf 3288703019)) (lf 5570601027) (lf 15504023779)) (node (node (lf 1677910035) (lf 3440955) (lf 1677910035) (lf 1677910035)) (node (lf 434227) (lf 128655746220096) (lf 434227) (lf 434227)) (lf 5436416069) (lf 61030211084387)) (node (node (lf 2214830101) (lf 3211631) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 14966972619) (lf 7584211051)) (node (node (lf 15235113123) (lf 15435874309) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 52232641372183) (lf 1728691))))) (node (node (node (node (node (lf 548899) (lf 17181909224) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 122060220809366)) (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 16644186232) (lf 4094042157) (lf 4094042157)) (lf 97322144410151951708749891) (lf 15504007363)) (node (node (lf 5838725143) (lf 3309885) (lf 5838725143) (lf 5838725143)) (node (lf 417827) (lf 117661166649416) (lf 417827) (lf 417827)) (lf 110514274869385) (lf 13355938164705535475754)) (node (node (lf 6241624093) (lf 3408241) (lf 6241624093) (lf 6241624093)) (lf 136352328261784) (lf 8781650092566125297862) (lf 62129856897071))) (node (node (node (lf 565253) (lf 140754468831420) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 12886007872) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 122610245001371)) (node (node (lf 1712273) (lf 3195163) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 125909316706469)) (node (node (lf 2214797335) (lf 3227975) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447603) (lf 14631485526) (lf 103916265447603) (lf 103916265447603)) (lf 120410282221763) (lf 1941613)) (node (node (lf 4228112407) (lf 3539321) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 8855378520966094717072) (lf 131407411994831))) (node (node (node (lf 79791760533807327459983364) (lf 17249018097) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 16107233392) (lf 31339370061863) (lf 31339370061863)) (lf 11806208974138999439392) (lf 14967070927)) (node (node (lf 12013756563) (lf 3408169) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 109963242962996) (lf 12819226795) (lf 12819226795)) (lf 8412670172896167501956) (lf 1612349146650951718)) (node (node (lf 828750302635278472) (lf 3277149) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1396149973103820822) (lf 136354743648356) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6241787981) (lf 68726792429613)) (node (node (lf 35736342732825) (lf 57349) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860077) (lf 8043744303020015894674) (lf 132507192107241))) (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 13422960712) (lf 102815948431523) (lf 102815948431523)) (lf 141300197695665) (lf 17181573280)) (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645491191824) (lf 126456320278586) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 120407194820755) (lf 3457383) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 7449747535) (lf 139104396091565)) (node (node (lf 6644097059) (lf 12885991488) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 14295908500) (lf 9445818464107210014896)))) (node (node (node (node (lf 1597573) (lf 140754200363192) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244511) (lf 5839167561)) (node (node (lf 1433759) (lf 3391763) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 98966247473176) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 8634112179769926238370)) (node (node (lf 118208171548823) (lf 3440961) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 128656283091016) (lf 12550840499) (lf 12550840499)) (lf 1044949476249747652) (lf 131407546245323)) (node (node (lf 10805813397) (lf 3539313) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051498) (lf 62127843418185) (lf 61030076833871))) (node (node (node (lf 1613957) (lf 25636487262) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 14228185172) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299262110) (lf 122060489179290)) (node (node (lf 5570207763) (lf 3211553) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 13422362664) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 130307497435301)) (node (node (lf 88520954929301) (lf 3195211) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 62129722712109)) (node (node (lf 10805829783) (lf 3391869) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 5704933395) (lf 1080995317913600174))) (node (node (node (lf 368657) (lf 1157563659344281792) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 16912539772) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691389105) (lf 122610245099727)) (node (node (lf 29138736029715) (lf 3162411) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 125356405981236) (lf 16040583343) (lf 16040583343)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 32437539397651) (lf 3277151) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (lf 7315628109) (lf 139104396091627)) (node (node (lf 12953329823) (lf 1187845) (lf 12953329823) (lf 12953329823)) (lf 68723839311925) (lf 5704933397) (lf 132507192074449))) (node (node (node (lf 253969) (lf 3178761) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 14362484822) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545760) (lf 6778806339)) (node (node (lf 117110136348821) (lf 3359031) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607919) (lf 138550948364346) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489772093574) (lf 136905372803273)) (node (node (lf 981871590655615122) (lf 3441003) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 7449731143) (lf 9298240007368016167084)) (node (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 1761367) (lf 9445818463007429755056)))) (node (node (node (node (lf 1335443) (lf 208915598770268) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 10201653272) (lf 99517413499043) (lf 99517413499043)) (lf 532543) (lf 5839069209)) (node (node (lf 1187857) (lf 3195157) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 116558433779736) (lf 15906218155) (lf 15906218155)) (lf 14161633475) (lf 1603340847750594628)) (node (node (lf 963853893275631750) (lf 3391811) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824083) (lf 117661971955796) (lf 12550824083) (lf 12550824083)) (lf 1044949476249747592) (lf 131407411962027)) (node (node (lf 1302559) (lf 3473779) (lf 1302559) (lf 1302559)) (lf 11584834533905444192282) (lf 132505178595533) (lf 7449927759))) (node (node (node (lf 319495) (lf 210014103650366) (lf 319495) (lf 319495)) (node (lf 6912598055) (lf 1785991) (lf 6912598055) (lf 6912598055)) (lf 35738356260913) (lf 68725718556701)) (node (node (lf 82814444134824463330082835) (lf 3227941) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 15301640232) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 1062975421309026468)) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571348) (lf 15436824678) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 14698586323) (lf 62129856946257))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 1187880) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 14966988961)) (node (node (lf 46732801155093) (lf 3309867) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695688745) (lf 136351522422836) (lf 62125695688745) (lf 62125695688745)) (lf 113812943986883) (lf 1044962122311188646)) (node (node (lf 1270046982769180699) (lf 3391845) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8120639541) (lf 138554169589866) (lf 8120639541) (lf 8120639541)) (lf 14027432133) (lf 130307900350669)) (node (node (lf 12953329817) (lf 10201636888) (lf 12953329817) (lf 12953329817)) (lf 68723570810909) (lf 6241820741) (lf 132507057856721))) (node (node (node (lf 385031) (lf 3195149) (lf 385031) (lf 385031)) (node (lf 1053937981860438178) (lf 15302008932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 6913024035)) (node (node (lf 7822230220957683957892) (lf 3522871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080969475564880016) (lf 14631305280) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 4899528773) (lf 1117024664621465800)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 14966989007) (lf 9298240007367613317292)) (node (node (lf 12013854883) (lf 1785989) (lf 12013854883) (lf 12013854883)) (lf 139101174472877) (lf 52232641470535) (lf 203416228479026)))) (node (node (node (node (lf 1089541) (lf 141304224653501) (lf 1089541) (lf 1089541)) (node (lf 810742502000967812) (lf 12080701492) (lf 810742502000967812) (lf 810742502000967812)) (lf 4228341807) (lf 8120868889)) (node (node (lf 663569) (lf 3211543) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 55530505150531) (lf 1603340847750348836)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782356) (lf 128657088397396) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1486230763086635074) (lf 1071986469458690218)) (node (node (lf 6375612447) (lf 3408249) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 14027432137) (lf 132507192090831))) (node (node (node (lf 1368199) (lf 141304224751809) (lf 1368199) (lf 1368199)) (node (lf 126455045701766) (lf 15436144742) (lf 126455045701766) (lf 126455045701766)) (lf 11806208975238779568176) (lf 6376054863)) (node (node (lf 14161191059) (lf 3211559) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 16643981352) (lf 11879702695) (lf 11879702695)) (lf 7822338331541218279556) (lf 56631493189671)) (node (node (lf 6789122479188201341064) (lf 3391829) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228325415) (lf 16913219708) (lf 4228325415) (lf 4228325415)) (lf 5167996997) (lf 62129722662957)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 14430134467) (lf 13577312605488510795824))) (node (node (node (lf 1679505) (lf 3293443) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 12483436602) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557105825) (lf 14899871904)) (node (node (lf 99516071190675) (lf 3260721) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 116560715481146) (lf 62126769446957) (lf 62126769446957)) (lf 127007486189767) (lf 136904835916005)) (node (node (lf 102814874558611) (lf 3539301) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 1695823) (lf 139104396091621)) (node (node (lf 3422855203) (lf 12080685108) (lf 3422855203) (lf 3422855203)) (lf 106115557187765) (lf 12544200348022960848916) (lf 141303419314385))) (node (node (node (lf 647215) (lf 3326221) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 15704662122) (lf 3020251173) (lf 3020251173)) (lf 5033746499) (lf 15772459235)) (node (node (lf 2080579607) (lf 3522875) (lf 2080579607) (lf 2080579607)) (node (lf 3959857203) (lf 131954281152576) (lf 3959857203) (lf 3959857203)) (lf 44535120437257) (lf 61030211084331)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 136902151184537) (lf 16040714443) (lf 62129856929871)) (node (node (lf 8338730055520019054755) (lf 15436128358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084401006900703232156) (lf 12617996332616565440534) (lf 15168323762))))))
set_option maxRecDepth 524288 in
private def p2473393 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33944ec8c6d98da0942672c12913aa338e1be880c98ff0b8412a486790ce279409489d506fa315e425880a989b2fd44aa486790ce27c2464c6e30dd2333a433c12913aa0df4406880b082e04a44ea80fb139e27240128021003e276462b8a0505c2095446288c910da219c4dc890f189a111402581c3028d315e012802118fe1b8c374825113fa315c4fc4ce18b12198a66fc5950ab9240e4d5890299bb19cc66dc4cf0d81336633f87fe99631594658494b9352252a66bc30f07be0cd2445c08110c6222a42ec88710ba253c3214cd5878a0e42669c7fb0e3d31f62de8c7c999f27f466689f8994b12242754c6f85fa0c82094c101025131ae1f5882898af32ec6664c3382d60ed260ac76100d923361fa8824825304a450489f101f6187c619434390d62332094c9f1025231bc4f2884b195a277417e8c6b0686315c463886511ce3052635c0fb0252212c65689dd05fa31ac6524c9f8f2e20ba64ec9a311913246616895498df27c46678417025203ec64e8c9118de334a64ecc9d193e334e4f4861d13d9333e0948127082e333a668ccc71035333e012802113b2211c50282e1088a243c43388c904a930ce61989ec999b009c0128c22999712ec3584cc98ec21fba653c765194d331e5b588e8998b1e0c661c66b0d81330633586c4997f19ac65ec7830d8532ee4ab88c6997313843694cb78596025265ac6e3100d32ce655890c9963159c4174caf92020f6a62bc0250042315a656c37b101530ee61d8802995726c44734ca98c7a3236642882e98fb19143034c15804a008c60a880a98d731ac504861f191a27b2635c22718d627b430e8c7d13d131ae012802317de18f4405837b18d627724abc9b112ad329e3b3806c994b0094010880b06f627744ec82fd04a20d145c188c49947200c3c18c30981b30344184c9d900e1bbc3738c9d140a27f43c1883099431bbc4034c9f97de18f44198c9d804a00844dc886d118a315a626cc4d106627f431e8c9b89c2182a64cc2fb075d1b263c686c8992f12dc2f14c9591de26ec4854c9392aa308a637cbef100e18f46328c6e9923089c63ecbff18f9323e43389a0991b16d4303863d191732144194c8988620b1c1d948a593522292643c831190b26e44368c83933a200a640c9a11346243a63fc6e318f931be4628c6e98fb27f411889d898f7243c63cc8671342200a63bc1bf086131d64198571106131ce1db882498e30c3c1d748a79356229a637c9d918db0094010823104aa27f417086e3140931ae1908c6511c931a6617883298cf1e244174c6590da26e44194c6387d60eba630c02500460f3c19288e511ce23a4436886510ce26e448689b3106210fc3dc881898bf26944b386c298bb0efc40d48cb91d60944434c8691195316e3fb88e51376264262cc76b00d9315e12889d898ab267c629c9b1135d31464258806989f30b44724c4d908e20c43c18a04989718f44194c4391de21b46214c4997062392623c86512c5311631e8606984330844654c43918a0942620c7790da930fe2db862c91db21ac4764c3d90da26e441843f787ee01b261dc99f1362239c1904c39907e202a61bc83d101524fe4d8893e986b256c4754c338b6a181c32289f4986320c4617c99d185b26ec4dc4c2b8e7627e2614cbf51339309e4d089a31311309626686c0984719ac34d4c21931a2692460c99b1181307e1c788f990da23e260ec2ff183700940118320983313846024c178dd6303e25d8518910702046078882982b0dec19089dc98271b7c4034c118eaa208a607c857114e0552606c9a3137d302e1bd8849101130263268664980f2214493c99b124d30162da860897872f0c4734c038dc63006423880697ff138437386d70ff218225fec8ab11ab25fc46a4bfb85fe0f1418e4bf985fa0d4c118832117ef1b144728bf5937625825f9c4a50d352fc6335869897df16d43034bed85fa26e44df886d10ce239448588f3063e110408f834697d70aa412e491d925a26a448e4be98d6a1acc2ad876300d92f9e35a86b30ab612fa5edc58317b52f96139872497c719b4394870697c31e743924bdf8cda1cc43824bdd935a25ae4dd896a97b70b3c04a4bd98d1200725ebc66d0e192f562aa829700d92f4e13683b497a315543184bcf8d8609344b089bb11892f362aa882097971ff41cf862c97931a243ff4bc78d061ffa5e2c957178726c44cf4bc1820e04145dd4bbf868a1b0c5dec8f512cf26344b34bbb846a08dc5b8cb7100112ee618e8bb784021ada5dac0c30ffd2ece2dd87fe97630ebc0df862c975f05ac3164bad88520eba4adc86912b52eae0808346975308c41a24ba790ca239c18f4ba58d0a1ffa5d1c85500112e8610f86b6971300241078b88973f0fbc3ad4b9d8e3e1c94151855500d92e6e16581fe9733220c5cbc05910ef215c43b4b958ef61b0a5c9c85301a62e464288008971f1a2c2998722971b03645c5c0091713016442889a910e92e1e1a28b85933a2e0e4dd88ee970324b44d4893696ff12c42f1475b8eba1d6c0364b7d861e0f7c1d74b7b883a20c25bcc73b16ef0f3c40c4b7589c2181226bc4d716e714b424c4b71810221544d5888296df220c0404b6d902e2dae43389b296d3123c245871c96cf03b42f44b6586c20d745564b6381de03b40368a5306b6298a5b0c34f066a2d7e1ab835d1589) (ReplayFast.packedGroup 6 0x5a40e04e8d8c2a2c12745cb170c322a5a744c5890a213a1e39d88189b931cec74149619b922582407c84b101d3a1642685a50fd93a0e3de8e819032314c4c34e7f89721ac273ec3b5075a06345ce4c158e4e1f123b7c76318291db63b6806b0edd36b60648dac924726a44914e7b8d321a7c33784a892cb268c4b286c29cf31ca4336886d1afd39de182841d072139d603480670ee139ce2db8825187e39c631582a3031a2f340364e6f8cfa137c36b442d837606fc5f7442b885a023c2154e6d884a39ae32088329b97372c5bd4e198fe638644184e698d8e3036606896497872f0c18e4e6780d201ac1ff4e658e561eea731c80318521b12730c339066a064c0794e5f95d20efc57e4be797ce397601786b49cb70d6472cc305081a0d124c9c9930fed2efe3398bbe996f00fc65b4e578dd2201a72aca370129394e37486b89ca316d42f34e4f86a639361068e4719d5392e316862f092e14da724c66b0cda2d2a623c4cf0fee311c360488193522202723cc350639391624585369c871b0462686969c8300ac0c98ca69c7f16dc59f4e3d805600bc2f54e3b8326179a4bdc9a912f538e617f831c9c6f1cc440b4e3585c21f12719c3310d6925064d189409c630ea43ff49599346256270cce19138138be20b8e229c5b212465a4e2b909232b2714c441192a0d1a713c71b0c65389617084449c470bf469e83511c393886374880c9b9f1cec6628dcf102d387e339878d1b4538764d98e1b91e60d1a47bc91511ed38664b386c09c2f13246f94e158e360ed2709c7830efa29ec3428a7e9c23031c0b64e0f8eaa378a706c66b0e763512705c7790e3d382610683209c0f262c4884e05998a36644194e039b3220ba700c84d108e298c1ae8a869bff1de44184dfd8dbe1b526fdc6ed181d37e627286049bef27043e1898b931a262a6fac3130ffd37ce2da86049be310444184def899e330a6f6c7291af1171e00b801b0b8d37ae3f9834497830d1c5e08344910b22140404de98dba1ac26f3c5b516e93796395881697bb2f743834de38ffa14cc5c783a90c6537863088a6a9bbf028c050837d1b8933be67789ae9bbb1c9c3594ddb8146028430c8a5301da0de40a44dd9878a206a6ebc369100537562db87fe981f029c0508c0e9343200c39d89a09ba736643634dd18cd6357a6e7cbf5135937364178dcb8f7626e64dc8dc9937626126e3c7b10e39371607681489b87318440d4dc198c220ba6dfc9a1100536f640d8dbb98f226ca6dcc77b0ce61b026dbc2fd063936d60668dae9b67039c19d4db1870603b41c34daf893617a26d6c68f0ffd33ae1068bf091df33ac47747178e2e0ed26d5c6df0f6136a63938696980f135460380809b4f138437385169b4b035c1904da384621b0a6d0c2310fee1b0c623cc471325367e20b8ce91b3b0d146cdc9bf11e7268c4794d99937e365e4d189649b2b083418e8c3517e5364e342871c8d1f005c00c868e97b3284c4e9868717b1364633e87fe9b1f183c5334d8d841a308a6c5c4170695362617082529b0f184c5294d8585c21ef26c1c3b7063936060f987fe989331241a34d7f8efa20ba43ac0590a3e24b443a4d7d978a1a626bdc771105135e6336869892272714220886b90d6244a436c9b910da35de4aa86989aeb133c6b9c78d0d8135c618283469adf090c3de4b6b96d625626b6c78d0d8535ae25186969ad304046b3c40d068d359642088209ac721044154d618e4e20a26afc2310d8935763368733094e1a5a6adc7311031356620b8d57868a30344794ba38cda2e66394869690ab26ac42a485790ae12845d148d997320202431c8d90a3e218c49a4d5582020d226a9c2fd068d35463c68cf69a9f035418f4d4d877211026a5c36905fe0ee418e4d4990ea01626a3c63d10712db63be8a8293432db44d04d45894a1a5a6a1c30310a52e4620583ac90a7214c5c84d4194de34fe3228a729a7b0f3c40d4d3b81ae0c7a69cc6971a6f2db44ac4d3581021e6c4448951130120d6208883497032e0428f492d935224b2201c48b0aa61312200c40300ce10023b3c8430ecd34ce40d8d31935a34be43689b916f533262d18cc89a5b030c08943f787f20fda695c5590aae1ac2694c7a504761b52692cd251a4f1da44104d2598b22082691c1d50cc1239e27388e69a43006c27286d30dae1e9411e4d1f8146029c3324d1b90421da43b58d1a9a3b19f435a476790421d9c3b28d1b80da34661fc88249a2f075c0a34d1589be1b4a689c64b0cb934464d288029a1f03b40a14d0d8c7a33a2685c7ef05861f92684c61113d9341e1ae8802925726344954d058c96137430548e78f461b4a432c8e710ca340e4cf88029a031de46464cff844e1b6a67ec659028d33ee25d85ec99f3280439889f899ef105c4184cf5990a33a2433c37d101104a6504812910ce33ce1a7880a99e317d43634ce798c2205a636c34f1019318661689ac90cf28244338ce693ab1e0c61e486782520d644ec41299412318409489d510ce2774405802500460dfc4f289d905fa0c844738865118e201c012802118d93186504886713ba212c41e884713ca2834502841718c133be4d888c699db30d41924ceb93762552674c4171065250e4d1894290cf04a44ea8ce510ce339e42589e499cb0df4405486790ce17cc0128021082e20cc4dc886d118a)) (q (ReplayFast.packedGroup 6 0x182279ccf331e713d063bd87049e7f06e40b64f3d9c923cee39886969e7333a456d4f379332263479ac66d0d2d3c6e78d8b530e622d1272ec02d1cb93cce20e88329e6300b401583389e5f1a34796c3110ffd3cae3e687d50e393ca62dc868b0ffd04560de81149e4f12dc2884f25837a046a791c6870da53c8618887ff03e60cd278fc337067a0c44110404b8142012a78ec35906b62a3278dc72b0e762d0a78cc10115353c5e00d81fb0a6a1c925d9c31317653c56148871e9e27122c2588a4e9477005c1898a3a9e23376440b873b159d3c3e1e2873b147e331c40c4f0780d205b2692c02d00560cf2690c041007e1b6a527c71d14361dda525c71f148f1adc50bc1ef142d290e33f871f0d6607ec50b4a3f841a2fea51dc0e7146f0ce419b829f044128ce2db85330a5613042f14a2f8dce2032515c2ff06ca289e106831c944710341ac843e943f14cc24c4a1b8e3a0a5c3924a178526087a509c305081a0d6411883451423325421f4a0f96d219fc25e85350e39274e1058bf0939b0bf478349c9908a34924ddc6871a410076503801c936327cc4d849ab93de26aa4d4c9e71351268e50789a29337282c4cd4999940626624cbc9eb132d26564ef89949327275c4c9499193fe26424c6c9fb131925fe4ed897e92eb278c4ba495393ee254a04ac9d3012925464e98950928b27444a2403b805200ea018c9cb0061242600f8908809700a4025404980520122023c0990066011a04ac9cd0129005600a80948027004c04a40118022025200eca47003926c6519801c935728bc00e49a9944e00724d1ca4f0039266e525801c9333290c00e4997945600724caca1f0039264e50b801c932328fc00e498d947600724bfca1b003925d6511801c92a728dc00e4951942600724a2ca110039022e045801c8113022400e40418082007201fc03f003900ee01d801c806300c400e490993920072046c08d003900f601e801c80b3242402c400992120022471c90911c522ee48488ba81032544040485f92a2217a499c951126521ee4bf887a90c325fc430485b92fe216a46fc97f11bd21664cd8858916f266c45b48a19336228244cc99b113121ce4cd8872925f26ac4ba491b9356251248cc9ab125d23464d588d0916b26ac45a48979356225a467c9a9119d22f64d488bc913b26a444e49179346245a48ac9b11325223e4d8888e816f26c405b48fb936223ea449c9bb112521fe4dd887e9113245444448ff922a23fa446c9531119221e4a98886890f263424347f793321fda48bc9950fed224e4c887f69123265c3fb44879232121a447c917090d223648d8486816f223c05b4889912602da443c891016d21fe44680b681032224040487b910e020202cc87f00b121e643c805890c321ec02c400990c2002242fc85f0011216e42d800890b321640044be58d1a2f925f6c35517d9390e3358e429a4300546904bbb806e2eea6d6c0c71b592d8e0158b6290a300944284e638cd6398a770c67f1dc13c363bd8cdc8d9319cc3644e6f8dc239ba631c30f18c534a63448d289e1721146914109806a0422173c09d05cd2f863428be085cb027417242e9813a0ba20e4c09b0391036e01180da85c702741714215804a0852108c0250421084e0128212847300dc11c44d580721352254c0270951164604f8590808f00840234f098dda2032696c37b19ad32960208ca48b4f00f469644f1808213c2274c04109d113b602084ec89df010427744eb808213aa261c02f0985012e01d804a85eb029c2d340f1805603c207ac02b01e903ce01580f281ef00ac07b40a5814a0bd2179c0a505e50bde05282f685f3029417c41d981460762024c03b00912fae13e8bea97b701045ed4113807a044a08ac03d0229046601e8118822f00f408b4241807e090211ec03f0479046e01e811a897f00bc25f40f9805603e2112c02d044908fe01f823e898b00bc26244c1805e1302263c02f098d08860168220844700b4111421f805a087a757c02b1d5d39162a98e44880700bc20148518cd619d433b8009042621444d488b29e0f1fcc18382110d313c1603584089e0714c43154f0189ce1b6a77fc1d70ccd3bf62ba865c9df726e44184ef98e9e208a77bc7e70af21fba77ac3e5104913d627a87ba9d9f3b3c5824ef38dae089c6ab4ef18a8e1eea777c5310d0a1e9c38e4eed8b7a1812775c355175525c64c689709dd330b46bf4ee7863a23a64d188e89dcb267c4b6c9b112d93b8e13182d09dc31d5c38e85530d613b7e0dc83ae9dbb168c3314edb8ea21d4c0364ed984d60eb2440c88101013b5e14b82769dab154c35b4ed385760ae41a24ed1830a0c7a42ec85d010121f602c895110f93b3e30a8b169d9b18f432f4ecb8ffa0eba764c72b10313b1e3f385590fd93a0674087ba9d8b35fc6308de49d8707542384ec18cd62c6a42ac85500113afe3638ebd81f63aee264860a9d730b8c43bc05910ee2372669ccd3075924864cd89209d6f0ab415583449d6b033418f491f9356247a759c3e5104d3ac63948b1e9d5f02ec0c580f69d5b07dc0fa83ac9d5726e43de4ea998c220624d7c9b1135e2062753c22706913a9611a86770d853a8e2cf865e9d431e344174e9f84e60eb274ec30f07593a6e26c86049d3307440a44e9786ae200a74ac5bd0ffd3a4e1ab8ac89d2313247444e8f839e) (ReplayFast.packedGroup 6 0x43fe62988f0a1fb0b8c3e250fb8d661adc37684be998f331c6ec508390fa41b446b90829a770dac69d50ef998e0c7a847cbfb211e43ba876c7430e7643b45cb50f998a6311287bc2dd0e861ef287ac023004a0c8a879c09d0f8543c612b87790f16097c46b887d14fa40bc53c50ef872a080c12f50ed93f21b7c4fe50eb8dbe2032874c6e71971439e2088f9f87723e7a872c4111065438e79f8630a1c3394486fd0c5187d43762bd8536a193432431550db8e9a1ac286cca170e45435e50b86b2a1ab233c12f50d38dba19f43af86b2a1a32d543368b46a19f3e145ae50cd8b1e1cb43dd50cb8d1a1ffa864c1b90c61431e43d88b0a18b062c05d80f0a18723ec48650c18462200c5c28f649f473e8c59b50bf8b6e38f42f185e7187e18ac066818b017605b42458553063e024404183b70a6e1d6c41450b985fe42e285ec6e1197142ee3aa8828a1730f0c76850b78a9e2e5a85acb6f2167234412f50b184be0e5a857c203064142b63aa86b6a157097c0f182509a9f0bfc1e18d4ea15326944b386c6a14f095c38f50a5878e2064141838ea147108420f8b6ea1431d1c4e94f99860a3e6284fc38f07260c340aa4b8784622e1c401509d94b6004400a80131329290e52187fea13719f466550998976347284bc5b50bd1425658e87831641424e0d080b102a942461568252a11f068c836508d85fe0f146ec88190a9e307c845817b030a0e4418f88e911f9422e31c8861128d42260c2908790ca0c7a842c01312fd420e03d825ea10307fc04782409893004c4cd41298252312460d4c1f85fe307a83fc67f0d6d41f63c68b4ea0f7033472850798e02097a83bca251eee285283ac6850da941ce25d85e2a0e338e47da8203171541be25a85e2a0db0bfc7da831f10c202b44558154a0d7034c191506585fe0f148348c75137e26f44748c5311f640347da8dd9072218d483288a51a9141a617f83c510f6220445590691bb2206431a86371a92307e7da8283183e2392834c2ff136626b447488f920ca0e42381c70304bd419e06c8322a0cb0bfc806831f20c7034c0aa506192ce224282fc66b1b293fb641088250b6e3fb4738505d8cda2b4a82dcad50f062b4282ccad30efa2b5282bc6e51971415628f891916dd215e82988930d360c2c42b50538ce219bc42a50519142413e0d48346a09b16b42d78854a09719fc35950498cfa3e342728be6a08f1ba436f8b5b16a241163c18fa584623e94418504383ea09d2622c8f1137a0d1c41980fb188935de4498d76a0831384304503f8132027412a503d8722052c316503b855e0ae4126503994162a1c68d8b46a06f323c47e48a1868e3b4c4508108a06b126c35b5033a02a097a818cf77154140be342871ea05b129434f502b8f062bea5fec15517fa097a814caf910ee1ba43c18afea04f27ec3aa875f14061df45035025968a1df45a1502395fa1df457f50218cda2cb280fcd1b1ce216f4594501d81ae406e7bb89d6a03316f473850179eee2a7280ac5ad0cf2245a809c68d04d21c7a808c1011519403e2d58916a01b0bfc1e1900b81b20c7a804c1b308e1401e00a8011007d401602282529f7f1ad435881ed1f7d400e05681549ff719f43a68ffaa00311c416987c49fff19fc3ac86b69ffb19f47fdc6dd0d653fe610688651c713fde4ab8ff5841a1a7a7f6c3f907ee2f342ad86311fda17aa7f9c0cd0bcd220e0568177056a220a738c825104239c43164ff18afa39127f7cfe5072139ce4128821054616dc71e8e731fd6064c0368bcd0c623fb605d8f3e9fd716dc2f34fe98f3a1b4a7f3c77d16f53f9647f89c49fc70b4c3e14fe186da3ed617f8fb49fbf0c842eac7f10baa1a6a7eec78316f53f6e2d685af10a53f66403880b1fae0dfc54e86df1f4e2a7a7ebcfa710ef2be436f8afa878323a464e8e3907860f0443b4fd581ae2a327e9c63d01f62fba7e8c41106e6322a7e7c74b00b225e27e6cf671f97200c7e4cc2f1e653f1e53c8a3d11b136d6106895719561a6c6da83209f8b08bc1158b709f871e346464fc18d6a1ac47dfc2a1043d3ef63be8b3a9f772afc7cf8b589f730b8421f4fb78bc620ac25e83f69f6b0f047d9c20906393ec63aa88209f5f0b843e14fad925a35227d5c23d003607b45f34fa990d627127d3cf33083a0d4c1188fa59b363d927d1c41d17513e8637688069f3f0b841b2843e9f3b1b7c3768b0c9f370dfc4084f99883a0d1a7cbc351063d3e56339878d122a3e4e4de882e9f23160c2744f8f93fe29ec57d8f7516953e3633e86df0da53e2e2dc84b509313e2633e86b09f0f108420f88d89f0b0db44014f8394162a1c7ba8b5490ef094443b82549f03036c42d889a90ef0aac43b82e69eff0c147b84f7d8dce201a72aca731ca93dee1708a129ef30bfc48a4f7786fe202a7bac821104a0fe43ad48a1914222127b9cf331ee324544de4f6f979a12642ad88209edb1c9c410493190b224c27b5c9bf191e3da64018f6786c20d5c5544a2b877228aa7b2c30506893d8e13287209ec310341df843e9ebf09cc73e4f5d86c60d845464f5b86ee011412a4f598ede01b47abc4bd0d6d3d5616482cd03fd3d4e11d86da9ea33ccc5764f4f84e63b6c38f4f4d9db61c727a5c0930afa1c9450d82749e931b943694f47808200f43044f45837a04626b6c6731ad93d0e04885810226))) (q (q (ReplayFast.packedGroup 6 0x28c05386669c132d645ad914b0c7a3e3c5978a071506406459d4b938cde19c45c94d4f940e2a0c68d4827a162209c89d8d4f16b62c0c86784111902451a6a7d13b1a9e44dc20e8fba9a9f44ec6a78b59229a2c026a7d13b227a4534401899d185a20bc6bf87790f062bf457d911d22aa2be2413d0b105fe0e246a7863d222638245058a8716ba209c59890191679209e5438a0b0c7a2cf47f69039164616ac1068a8714163c2c330865d03ae167c55283f706d6035c41383210eb623945aa901f8cda224a704c63d06da200c4cf89a5133a32ac47d8869185a407c20e883118ea1de43be87830f162d5c5a886851c122a9c85581d71666199485e84e10b32167c30285bd0b7e14d4527501f86da200c4cf8cab1fc20bfc60d89a510d2255c279915b217e4034897901f041a304481f8321172e035c2ea8871122a011c337867104a200dc5c9501f8c7a27ec53b901f166944be31e838922ae27dc68f915e93ef3c2c00589f70b7a44bc31681cf02d9457e78589c8a2af27cc5378d1aa17f0db4401899f22aa455c17f8cab0c7a0e2485f8b1aa2af0bfc655863d0712455a8adc63d0c22456a8aec86f008d456e1b68803133e32ac17f838922ae42fc8aa8b1aa17f42fc32e89f714e6167c1fb8824a2af455c53589ef1a35455e85f8f0b13ee29cc4e451138c7a2d645ad836d1f1e2cbc681836d140a291421a84f305fe255c6558fe122262c848ab8b45041a0c8440180d70baa034c4d2899d10ae21a443888dd22b3011c12a825105560b9a8abcf0b140e2a0c4e451518ce62452889d1132222379c5a2849b1b1a2d327c7ca0715060e2459d8fed1ea318445904d4fa162452c7e483891a9e3f2c55281d71ea226f47c78b31167a44be32286609f1f3f2c1c482ff1f1e2c8c2d589571956245489791458d2240e289fc59100b224f2897ca85149228245a3820d0cde19c460883531725419e17f83c320cd2e4e17f8fb5201a0c845c98d489823129c39e8ff487f330441fc89c89a9f0bfc1c4836b1a9e107441989bf12b223a48978b31227e2c8c06b8321041a40e289fd11322223e0c5a3849b174544be7c7861316453e3e5438a0b1fda2cf26a7c36b05fe200c4cf89a5133a255c6558869185a20cc4178d7f0ef21e0c3c48f8f1a9e1864897861f163544be89f91451a7642f41db8c111695353e1b58d4f05fe306c7da820d207e0c8406b8a2d214644bc7c34f8f886a3e3c8a89153a2a645566398ff8a2a72d0c4fd8a771ee9454625d867d0dc234747e081ed0da9452e5ac8fcb86da3f2a8a4c36d1a0542f633e90bca267281c54185ab16423fb459d50b185fe44cc858913b1107452c441915114922a1458084112291454617f8803133a269c5c18c2d10d610748a38c75106229845128af10f161854827d04f10b9220e89d82ff16b229145408aff08220ee4401899f133a32ac47d8c2d063e0e441c78c7510620694441514ba2760e248a5914d1602200c8a7c99d185a3ce28a6c411228e3ea4419514b96b244f67e88afea1630bfc4228a4d15122d745ad90cf162a0db44cf899d195623ec5c18c2d1f6a3f24310913d083a0d1c7b28b7b045231d40d482b90efa020445088d7016242c289ec615162944e629582f49f933f248675133a26644e4427841d227644dc7ddc8ed1956269c4868fbaa2770db41b28b00a26f44ec20e913d22961de43be8783229a26744d38b8310d6451c57e8afb15ea1a1489b513d883a44f48a5c831137e2714647886b1f77200c7dd513da276107431e82ff07121de43be8783227a42fc8a5914d90062c045aa8b4f145644745a3514b934e21ac7dd914722871844579513da27a450a8a4cfbb077242ce487890d121623a447d8c2d1f6a38e41c890b3071d451e1dc8fb8a28b2cb488e8b2aa2872bdc8a0ca2b166944fe58f911d163944f659c911d166d44ee17f8b59148a2a0457f836d08220ee489d8803133e26744d38cab11f630b4435831f07220e3c63a8831088205f40d282b5218d44ee5ac836d15fe0ee47fc8b4505fe200c4cf8cab063e34ec0668cfb164144e64228b5d16b6433c1b6899f134a267465588fb10d22e0c616841d18ea20c43bc877d0f061e2c5ab8b510d0a38248558b33226f138436d82271ec942ae7f0836d1512293431e84f305fe19044428b6f167e21cc46880470c222c9489a8c3f1692052c10690ab072d38261b6863d05fe18645998de7217a2c945a480d71c1144d62db9072a267107441989bf138a323c43590cf108a3e147ddcb0107723eea898cb5f100544be106873d06421a640679052a25b1b8c4064df78f160b5c6fb512b878e44a63a188189adf32fc39d8d6f17e1449e15782b904a544961298251050a0b9a6fbcdf71061448e36f86b2a24308c47b2511f8cee08ac361511d8d0a1d5437090d70e3d446e2f191198916445e2a984c09cf7247c5cb820b1cf5426e370909aa22b097c1c75035840240d2889c4bb222316d42f1510f81d6179a863d0c7039144364de8c53211941a60d29068a0f322ac46b867f171e1c8c29590fb04020c8c06985d302aa245c03d81eb83d641e2885c8e9063d442617f8833137a441e62988fb1bb2206485283910e8244160bd908aa20716443e0506b841a41ac829508f90fa235c1e282ff211d42ce63a88310406069415a8b6f0efa42ca880c5530c61) (ReplayFast.packedGroup 6 0xc7c06688519fd62cea1e0c82707822b0455e88510c7a20f41c48d4f0c7a20f44ed8a5705fe3dd455d877d083a20c44df88f313920d1c1aa889c939320f44ed8a571eea2aec31e8f0b01f637dc5598607139216a455b866d122d37de31e8101113b39e45464851957a37dc55683b908220bfc41989bd11f60e444e2886b137e23cc474883d19e60c7c2208851019a05dc05681991566394455880d7039222b444e8109068d214655e8df7155a0ee420882ff106626f447d8391071e271443589bf11d2286418f8e39088210fc0668177015a077413f81c303320b647048ab10b56035c48b81c910a222b445e82391b3d382641e85ed0cce19842bb8557100e142c17a4df7907a276c52b8f75157635fc4df88f305fe10746fb8ab310160d3c1a380fb18fa2ad26fbc83d13b6295c7ba8abb1afe26fc4798df719e60d1a6fbc83d02023ddc54648578b562ac21e0c82705fe0f0442b8df7149a2a245ad8b0308220ee41b28e08a03b10448a349d593aa2cda6fbc83d0c7a0e246a7c661104220940c88b9385460ffa42bc84b17262d6c6a78b49041a37dc5998b49141a2a24526884b05fe3ddc4058aa7069e107480e832111d62394655895b170630b46228347226e31d42d485b5035203f45b788571649407606680d71ca22c9280cc505091213026fbcb3f0c7e19044258d4f169228345448a4d0c7a0bfc20e83531bee23945c18c2d068e44dc8594df7841a28345448a4d05fe0c840668feb164a16ac06b9161154e2dbc0eb8ce11bed353e6098b51083a0d4c8224b9397260d4c17f884b1a9e20048999031137e2564474901d1bda212c7c7863d13f62ca480c8b34a063212c4008d4f083a44cc7c7913716f631d43be904ea03b212c7c79047041a40c41908f75203a3eea827d047041a0bfc89e88eb11ca21a45c1903f22aa413a8a6c1a910b944ce7c782ff0c8218fc20e8129226626fc47488f3068e3d9401a85f9020a08b41148917227a19b433c8a7516e144f68238825041a0edc71c5133883a18fc32082ff226e2dec3be9047041a20941db8e3911d623944348b83207e45541a390b396de17e408290531125411e4fd8f751685353e1a9884b182618f47858f8f1a9e26fc479841d1eca08c44ff89c89a9f212c7c7913c9727212c5038a831eea2d4c1a98b93168a08343368d4e9faf3dc44184d4f9096107417f8389208e239465588930b5244cc6228b2e9727212c6a743c1904e0f045c98b5b1fb22c0a5c9cb931fb220f41c48fd715f2083479c89bf06a623a4823cc731c71405e33086670aee0bd27ebcfd9107a1a447eb4fd986ca45327ebcfd7100d2e4e57f841107720d9441989bf138a23a4479886b1c7210fc1218f648783209c1e08b931fb22d24106884b05fe10741a98f33137e23a44798321068e202c066837f154e035c0808b251ca22cca7ecc84b083a0d4c82388069727458c79989bf12b223a44798b9310960bfc7ec90311bda2ca480b836b083a0d1c07d8c7d166940c64258b43165a40c410683530642033406b8e51163d3f6621a82ff216637b420e8353068e04047ec4ded841a37b2859c2ff083a0d4c1a3880b02020dfc5504b93a166212c79989bf17263e3c7ba4b9393d627ec10689d11396007c47489591f7630445f983531725458e4258f331f1e27044c589bf11d2212c17f838922c6346c7398f83104a20844f7877d076e1c9c69d87bb13ae162477f5163a28a3e9c59b51459096304a85ac84b1f6142ce4258f7d1f1e3f34859820d216a3dd481b8e49137e256434c87291f4e2d2a85acfa713fd42ce7d38b40a06f20bc6bf878316953f364258fa08783212c21a8b5b140a2a045418a071f9a2c447ba8b5318a23ddc551836b008a3ccc4df8fa712b22d3436f8b45041a19b41e084a30d353f364258f7d1f4e2d32413c2ff104e2b0452a8a19157e2af47e68aad16be10441dc8c85106644dc4188c750ef21df43c18abb15721a148598ab70eaa1c7c12b838f206e200a859c3b905fe200c4cf8cab11f6352c1c78391040e083c0d290b4a07318545574fcd904e2b044228abf13b6295c7e6863d20722acc80c8ab4a16324dc2c8503993b6295c5608389156a3fb44414fc98c9a192c8034fb79746347e6488d7e910718445584827904e347c89d82ff1105382685991469a3f209c8588e091a3e2d7458a8fc90c7a18845538e7983ae198268fc2ff071239e431e8d1f14162a1c589903916620d4c7db8b23228a2d1c106916316aa1df43368bf31b2a25544b58c2d17c645961c58830a2c72a1c5058f74a2c3083417f8fb5201a0c845cb80d31822414c8afc95b11213ede2da8fb71e16198432e8e510bc6075c07885570032130281cca87141618f459e90391fda2c8c2d5865d0b123dd45aa877d0cda1ca4448915b93161eea68fc36d100626746168fe71a3d454e585861b1635347e68f9152a2af200c697cd2f13394556019803714720834128515386da454a68fc63d1a3e0db4401899d185a44f67f38f82a1e7027c8795137883e44be3c588309f6f3edc7858c598ed2316288ec4a51745444e81f820d14e93f2e30a8b089f070fe45018d1a9cf33f2c8a28b47041a39e47e58f829f6f16d47db50cf8b923eec7ba50bf8c362c2a1fcc3f90cfe1d54016802f0d6d42ae3108aa09d1b18447464fbb805600bc2f689ee9f1f)) (q (ReplayFast.packedGroup 6 0x245a5c4c2071711373e3428fe89adf0f543a3881889ef19c4180891489eb1cec335878309ee13d43608e431b9e258c6cb80270a96255c629898917e2206487987bb030e0a2c02c8cb1127a13f42c844f58f0613dc417866b0e7613d42b68d6f1312261c4ac8c530d2e205c23c916b124a17c426a516b8a96247c2eb84a8a2d300e48b54d6f8f0613dc417856d09ea00e44189169035619ac39d90f30f76220449b8d6f0d2e256c4da881722db151c2c84d6f8ada15142c844f78f0619ac39d89bf137a27044ac8d9718a6262c5f88697199a32fc6b78817103243cc3de828b03b6152c1558187172e21f446e88b905c62ddc10844f58f0619ac39d84f7105e26fc4e08959131613d434b44f78f0619ac39d916d21e626244ac84f70d2d45b63c1873b22da13ec3dd516d80721e0c335873b1312261c4c2895918a630b45f88697199a205c40c88310516128c0c3916922d72e5c8a551698f061cec15b82ad197e459e4b087bca2c70de466b5161836a044a8adc6870d1226628a5c56d227b06ac5b7510d868e0adc1a45109819e0c0c18f5107879e0d9c4748959064a0c7406a80cf0fe60c0434c869b0e8a1d1c24e8b8a972b19cc5ca50f58d561ab42ae50d7896e4442859c013002a00f2847c1d70291423630e8b129ff30db47fc50838f3a1b5283cc02b005e17b2838c6211679344e2ce8d12a0db18242c08ca4a0d7188430b8b30a0d3188458250658936178a61ac321186a308a831c4bd1bd1413e3af8820a067168c333501d817203c26eec2f10fd5305e2d28c168783210441240798782000c55e841d143229541e282ff00f2377455f9033106644dc4188c750ef21df43c18abb1572413c4d989ad11d223e41c78391034a4072827c685078a2064393873b156e1c7c36f90d6a06717244ec8a55078a0bfc4df89bd11d2314c47d8dd9103244ac1c783910c6a18dc393873b0e56095c55a886110fa2adc83c8aba9bbb01e450c8a55078a0bfc5218ddd136626b447488f9185a0e3c1c89137106231d40d2877d203b2dbc45388d104fe0c8c83390629bbb28644ec8a55078a0bfc6ec912b0c6a18dc5cb8ddd11d23d9c8274e1b8c222aca6eec8fd137e0e4489b8c75034a2dba521cf6b106501e650c89d914aa0f1417f8ab11bba2afc70d8079137a44dc4188c750ef21df43c18abb1572290c4d989ad11d223e41c78391034a21ec040889b11ae09fc5fd8323069e02b40bb80db10160d9c4258aac84ff077413f825e94871a141e288190e4e1cec55a8ab70b6e1b7c5214e1b93b229541e291089bbb276452a8079133e3da261ec32320c60e52428d15b136907860f08212856b185455940038782214470d82b5083a000a094cc3d135901f68358b6e80070d4c0014079878a0bfc88340039bba407409483c505fe01e4836901d0252000c472807c8007376431b912b0c6a21f446b83c510321cac17f88f9185a41a41c791370006097a03ed01d2166376203cc07d00f201fc832501d82523774819412990020bfc0944ddd9e1e0f1453a907114f2304c36f884b14c24074487890d0cfa23a46298bfb103208046ee50718f063bec8795033878a0bfc819908d20db26cc4d688e911e623e46168bfb1f6a0e3c1c891371062080c0d2877d04be235c0408035068d40ce8868c749fb3212c32e4c1f909639e244ec84b1eed0ad670d841d15022814522889d06a60f1417f8c1f136626b447488f9185a2fec18f8fb5071e0e444188c750406034c0d282b5110a020442c88d72065307e1e282ff1bb2206431a8637183e21f45cb89771fb21d2451f88e511f230b41c78391106231d4828c1a5056a2dba7ecc2ff1f4e23a480a831f01a641c27d3c8fd137e414244ec35316420f1417f8fa7136623a444e4fa7950228148464e1b878a0bfc70d8fd9083a20cc4df89bd11d2314c47d90f51bb22064895838f07221d0439d872b02f63e9c1a9906c9f4f01bc038807314c229d44258fa718263f1a836c8e905fe0f145fd820302f643d484150458e761f127f7c1e30499386e1e282ff148a2814540841d106626fc4de8c5311f6376440c90a507220d4c0bd854f10fa25dc43c88e9078a0bfc51f8bfb063e1d2410180ad10b240548454851878241141a9841d10a2423c5428a4914120f1417f8b3d1c3626cc4d688e920d20c7c59180cd1fd5386e428908f150a292450483c505fe376440c908d0e8218dc83488e51fde06940d483911c3623f27f7c3c505fe41948368fef226d41a61e282ff11f230b41c8913718ea41a2878c73b0f75423e1e282ff06da200c4cf89a5133a314c65588fb131630b46ec8819225643d418e913721721c9c3a0872b0406423c1c788310f0643c2847d0b905fe0f1487a882d21e6423a828c38f0dfe20c2428cb5906da2a045028a45078a0bfc20e885111ca23b447c8c2d136e0e3c1c88831056a0694832908c90a32d6420e836d078a2a0452282ff063e03344289051164144ce2de8b3aa0a30db464283c50c220db417f831f01a634ec4188c75226637644d988f320a144ce1b690b385fe0f14827c5d9063d411e3088b2ea08b0f041e282ff2296107441989bf137a23a46478c5311f6376440c912b071e0e443a0872b06a605ec17f83c521ea2fec4018203150a420a818cb231e173fac59e4df78c2228b26a7c8ff136d27264018b3c913b) (q (ReplayFast.packedGroup 6 0x2c0078a27132a279c007800d00160c9c4cd83690c3e275c17d8417005600a47144a27801e0034005832713360bec01580291a4a0edc513901b13ce0d748db89ef0c3e275c714c149028a070c07d8e28a3c338f44d5494f90f6253c8e5c6110c85406e513800f001a002c18789e31a4a0edc8df901b137a20c43bc87fd0ff6018c030806512a618b4315816d0122023c0e781b70a6e09d423986630fba1c7a80dc00f001a002c3fe88fb203639da8dfc00f001a002c193899b0ffa38f44f789530c8a18444f94a27861e10744f14327944e277c005800d001e0c9c8ef89a8a037052c8df4327944e277c1938d25061e018c0308435186e10127a1cfdb11660842509c6d30dae1e9411e4327a036201451389df061e278c1bd89e7001e0034005897f06fa0c9c1a78f43003a284c41289a29e87472c3fe800f19421b8c7a14a13877e0b845098f6113fe24346098c531d0e27ea80dca2713be0c3c4f1837b13ce10341a791cb05f61ff43fd800f001a002c72e880713f620f442389a3003a0efc39d89af1889289e007800d0016289c4d1883d2035476e337867110a530d61068c34a037201c005800d001e289c4d191b70ff6019401691db13f643ec36f86e90eaa1c9c4c8897f003a280c339877b2036279c8eec2e10462459c361505f93161ef280dd1b7203627ac82f89eea3b733cc80d89eb236e27bc005800d001e289c4d182fb12fe08348ed895f11da31cc18e51db894a3db47fa501b801600340078a2713460bec37686e70dde202c4fd897f132200741a7820d2036257c675872710460edc18e91bb11d608c44f3886923af0b84126501b869e46dc4f782fb068623b419080d72036279c1708e4784620932513c00f001a002c5138e47132e1bb437386ef23ad476627a801c9c8f47644fd8e47001e0034005884b108e279c00e873b16ee26cc8c2897e9c8f46dc4f7800f001a002c72383cf1352417e30e901a9c8f46dc4f791d913f612948ee8a2705f6003c006800b20be007439d897f041a391c7fa51d989e6289c8db87fb001e0034032800b005a43ec36f86e90e4e26444bf801d23b647648e587fd001e3ddc7a1cf430c0e18142d3809109d53d0e3fe800f00163d0c32684eb0b4e18228ecc00f001a002c8ec897ea3b7212c8ecc9e7079e0b843c18e82a3af476c00e4bf7a3b20072513cc6d0ff639744fd91cb236e27bc17d802f0052003c006800b144e145440684c909c2264433591d701ae275c1bf897f13ce08341e7823117ee0c728ebc66b001e0034005897f041a2fe2513ca2711d6256c4ed87fb1cba27ec8db89ef13d61294007800d001608347fa8c230e4e1cec39889ff140e26643ce871f0daa0b1411e4a278ff639744fd91b713de0bec007800d0016475c06b89d7101a0dfc4f3897f079e289a8ebc2fb001e0034005831f079e31444d451cb801e003400589f3236e27bc8e591d6a3a7070c32f51cb801a002c00791cb132a46dc4f791e123a6268c17d802b005201948f3837f13ce0f3c8f4880723da00748f581c302823c9408d866501220bd47d086e723b547b6374905f13f547ae8f3800d0016003c8e5899523a6268c1bf89e7079e25fc8db91e105f61fec032802d05c2111c487890d11d2314c18e820d13f643ec3938818a3d30034005800f239626548e989a323ce0dfc4f383cf12fe47843fd8847100a007472e841713f61cec8ea51e7801600ac014814923c705140e6811aa397474c015802923c6275c8e5837d211d478e8db91e313dd47961708a22a3c7184c4f951e1a3a6018c030834f23ba277c1878d25080a477e4258caca3bb0d3c015802906aa275c0a481d713ce0d944ed51db93f6476627a8990a3a720f4405800f001a002c4a991d3107a2094005800d064e0c641cf91bb13ce1ff40078995069e0edc410872700ca18c43238537082e1d3c3aa801d13f647544ed51d78c26264a8eac20d05c245dc487843ea3a7002c006883d104a0c9c18c800f1796254a8e8c6d50db6473e37384e8a39b1cec00e505f801e003400586e30dde26444bf905f13d5472e0318061061e0df42028d24a393129c8e3c4a117154716170897ea3871c9c39d86b713f5470644989aca37f18b44a951bd8afa18c28ddc00d001646e61fa83e5063146de3fe8e3ca36b083c6bc51b38eb21d5c03651b1846219d41a4810510b146be0768336a35b01a40338774a35713442698b70a3530fec1fe806ca34f23dc3fb51a59ce620948d1c82107da0fbc2ad806ca343058c31850dfa1be3faa8cfc9b3103146762d28516a337122427851998b4a199a8cbc9b312b21a5a8cac7790fcd464e4b186c2974f2e9c4785191875e0a541da4cbd8cd633ac118895517ea32f28c7c3bf1ef546363dd8c271005462e0d6865ea3130ac40f1825ca30f31c41d982c71dad46161e78365041a45da70ec41705fa38745bb517b8e760b844de89c118a6262c8bd87c4a30719b43be8697230336144ab89869cf7164473d8938a2ff0f4c0e38446a2fb0d1c8868415110145ee39d881907a20f4c40b91798a8e422a89fc819102e0f4c1e88547227d45de4ac88e922eb1a648b9c7f3063945c62db8feb218a28cc318516f906a26e46c24e09904220941518e0900da156432e866708b606ce0d981d89c1306440c98e08a2d714fc254515fa2be1a5a7f4c6710602) (ReplayFast.packedGroup 6 0x2c308861b028234944d84827a11e275c007800d0016266c4d191f7132a3eec0eb8845005600a430889b10282209c0178029001e003400591eb1a4b265c2d28d250a21423e007800d001638f6908800b001a003c30f899a990716d471e41a18016003400781231346278c18281a1001a002c00791f7132a3eec8f8883f13ee264c06b8c8311262394639831e99073eec006800b001e27dc4c9883f1906266485a89fb0cd627fc7be861d13d5320e336867313f6304c4ff49f786fe423a0d0cfbb107e003c006800b0b5626c44a9864513ed048e4f1812313be06848df8a0a8343048c4ef91e10341117631a88168343320c6168f330c7a0194015802d06720cec22e845b0cc1048e20e830513a2272c00f83c523e2048c18f88e511d230b45c188f9136620c47998c75068e3b4c1c890a51bb220640d488810a9e05ec6a44123878a107418289d11396484c6ec8d33136626b44798c2d11f20d1c7998c75072202ac09181a10be62282909c00f001a002c2ec9211a0f226aa8f8c02b00520d3c1aa91f0a41f0ce4906c4490675482e23d851ea41323dc1a4520188a219828ffc861120a0f6222ec065005600b419c845d067546fe032802b005a46fa8fcc8031126267262fc23106c2317c40151f780ca00ac01683f5067547ae30d8fbaa3c301941a783571e62277a8dfc37b067146ee3dd84fb0d8146de1ef83aca0a318ac4a9501f8ef619cc6d045d585860292193c7890c7e20da0bfc44502fe10fa032d1bf05f6003c006800b203e47dc4ce8b8300ca0d1c07d87fd23fe003c006800b064e266c8db861113dd0196007800d0016019420b89a92376481a04ac2d91da61ef2032c00b001e00344d1905112ea0c3c4ca832713360d5c8db89ef0baa00748fb899d185a267c62991e113a2272c00f88171032061c31a83d5172e019404a863d105e20cc3c5878908cf10945b740958016003c006905112ea254c3fe862d0c5605a42988095001a003c00583271336175400e91e120a225d4187899506ae47dc4cf8c5316ee26a490081d723f2254c3fe862d07520e944ce8b8305f600ac01481490282197c23380fb0b120d248c682270ef20b42032c00f001a002c193899b0baa268c8288975061e26541ab91f7133e0bec3fd8063005e019401687730d6e47aa900c00b001e003490451f98016003c006905112ea0c3c4ca832713360d5c8f091f7133e314c5bb89a9240219840eb89d6a0a347e480fc00d001e002c80f9051135148269008992a40f21144125201801e0034005832713361ff4017802b0c3e4802847c02b0052423a902c00f001a002c901cc7d12a547fe30389b0a3f3003c006800b23ee267c62991e1102e1ff471e89ef0c6a20640c3899d170630b447d85d5003a0bec4e889cb003e10748528f33226e31d41a38b9703522dba8f0c00f001a002c2ea801d0ff6470e017802d23854146193899b005600a41a7836323e11756007800d001617548288841134541463fe800f001a002c8f091ff23f2269c435899d170630b44cf88fb1956314c2ea884d13ce407c007800d00160bec4e889cb003e41444ba830f132a0f3c69e8b77082e0d1c1a2831d0882060431a883118ea066c15c828d11b141464e889cb003e10441df8df118ba429463a8391071e11040c08635172e41428ffd1f9133a30b42ea884d19d2279a8fcc5d5109a279c8fb901f801e0034005832706ba266a714c4231da620c2501c2710e3d175671489e7001e003400587fb13a200bc00f802d23f2267c4d2899d18a625b44b38c2d0baa27ec35a86b70dba1c9c3a6875f12fe264450189a31ada19cc3c687051032205c1e8882f045e35cc41883d30a8245a22eac5d5069e38a44f3800f001a002c8fc899d170630b417d87fd13a2272c017802b082e0d1c8ff830f13c63ce45bd8c7503523b4c5b7888b1306407c900c5eb1355407e1a78b831da60d143da89cb001e003400f800b12fe08c4114879b209a407a8ffce290baa0c9c1c151fd98ea21728fdc417068947e62ea834f23ef003c006800b064e47d6401899aa3e726748f7cc2d19ed47ae4fd8c5312ae003c006800b14061cc433688171e6e174448a4e5d8bba0c82714c00f001a002c193899b0ffa00bc01580290bd227bc30d861f0c22265c4eb89b10b4a14440eb81411a4b180c33245d5801e003400587fd0baa4782513c1d708e51756007800d00160c9c4cd8a27132a0d5c006800b001e289c4ca91eb133e32ac62982fb0ff600bc016897f0baa0edc18e820d13f61adc393875f1032268a2eac00d0016003c193899b1c523494006800b001e289c4ca91eb133e26944348e5d12fe47bc6558957001e0034005832713360bec3fd89cb005e007c01682d30fb21adc4fd820d0642095406b80d30baa245482988710c36011a72ec00d0016003c51389951a4a47ac4cf8cab05f61fec01580291cba27ec4bf820d0642035c8f8d08f13ad47be0eb8474a3d7003c006800b064e266c8f58802a3db169428c51eb801e0034005832706ae266a692c00f001a002c193899b144e26544f383691a4a0edc1e789a310461c9c3a7875f140627ec4018417001e0034005866d05f61fec4cf899d12ae24546168d450b5620c46a8899713621de482b89fea3d308346becd7d1005479e0df81b90761406e0dd813e9c53187c4c94d25801a))))) (q (q (q (ReplayFast.packedGroup 6 0x23624ffc065005600b44fdc3eb067500a601789e7082e00a249fc72b0e76470c4cc867f13f500a6014812d80c6277c032834f1e6100a603189df005e279c032802b001e0034005802d005223c447a88f311ee255c49f8967121e269c4018a0b06720cec1be83b712fe264c220843f05aa0b8416d81c5038e281c8c98847196a264472b89fb0cd61b1409689ff135504b64e889cb003e1b14361856f16de2e5c2538c230d2e08142a7904d025a177a4ffc00f0016003465a8991190627cc26788070dde265a014c00f001a002c014890f191e47d41a28227068e03ec03189df00ca00ac007800d001600b419c837d12fe264c118810113fe26c45ff8c8313d618744f74029868e03ec03189df005e279c032802b0052003c006800b005a0cec1db8441038605044c98101240a26c28c9c06313be00bc4f380650056003c006800b005a0cec1db897f087e08c417089ff1806281a7d9c3cb1f6543b61e5831d13ef0a1421f488981a622224ebc8b70425054e2b686c0824724346298d3c80c700bc4f3800b001a003c09189a3079e054c4eb806305fa0d444e889cb005600a420b89f7068e03ec0a081c30882243c48588e9185a0c7c4188c7524263eee05588a093ef0f3c4e889cb003e23c44798c531956243c4df8b771a7a0c7490a8441106620c463a828d0a9e0604157819f11b1048e005800f001a018c4d881230c8a254a091c02f13ce105c005800f001a018c4d882fd06a2048c41e899b100626745c1834701f627da091c02f13ce105c7dd800b001e003403189b105fa0d4487680fb068e23d44b381230c0a13248c9899100ca003c006800b0ffe25fc3348d5ea327019427089eb0c36282c40386cb0ffd048e005800f001a018c09189b0a1db002c007800d00c6480c4d85027918208e24c0c2710e4901f6167843080c7485c007800d001648444bf907913de16ac17e802f13ce0d4418d806300c2105c81389a3081247544188c751cda01f44c0834480fb27444e58b6f125e0f3c00f88f111e6314c6558915121e2ddc40d831d0dfa01f490a87b9051a18d43a44981801e0034005815313ae25fc11889ff0452089c4e889cb005e279c20b91d518ea39b4040898116de20c43bc83cf0b560bf41a8802b0052007c1a39193020a050442a81c30882243c48688e9122e4054629900b0cd21e6c5bb86d50e8243b28eac3cf082e0bf41a889bf138a423e47488f310d60c741a282432429409e908883d005e279c20b800f001a002c4bf82fd06a2423c4108727204e0d1411889ff182632d44fd91d50039409e41e88210e4e423c007800d001623c447a8cab13160c7410689fb204e1d7c6c2801ca42f003c006800b242225fc17e802f13ce0d4420982d5045a0d14479890f211e10fa90ac3cf087d484683c89ef001e00340058611133547f617e8351082a041c1a3500b879a402a6a6c351081a35328f5c77d1061464e2f782fd005e279c1a88065001e003400580fb023606d41a381bb081a0ebc4ba4e3da3fa20ca0a9c00b001a003c0a98e3c93ef048c303415380160034007815313e600ac30989f71355054e64189ef01ae0bf401789e706a2054c847831f1956105c622508f801e003400583b7079e268c75bc83d1049054e007800d0016048e2de8952805f003c006800b0246054c505802f13462fde1f2883f104900be006800b001e00bc90849f79fd6254a017c153141600bc4f9861313ed00be007800b001a3adc4cb802f00523f344fd91930a2a423c2708bf6a327003c006800b0dde42d63738bf69d6f18744fbc9f713ad3496118919292432124377881089ff43bc40c415382460194015802d02a6277c1ef833a87b708f436d41538246003c006800b12fe054c4fd83db09fe268a483c793110113fe1ab82fd13a2272c017800f001a007c005802d1006267c4d2899d18a6262c6168b83242613fc4ff8d1d0cfa1b8436e86b713d6007439391e1102e20641eb90b50f123b4c5b78b970c6a484227fc357100626745c18c2d134a259c4cf8c5305fa2744017800f001a007c005802d04620d146b68423133219fc35b87270e9a205c40c801d07ae0f543c1918d105e1b1c2a3916887b70f9490341538712003c006800b02a6268c1f28907126e2404005800d001e268c106835705fa10d4401899f134a26744ab8cab131621a46168321063a060c1ed8057050e0a3c12a8ff5236a2664007800d0016211477c801d0f8a32c427f8590920f002c006800f041a0d5c17e89cb003e200c4cf8cab06420c7448391e90ce219bc42980d32421241e0c1800b001a003c4d1843513a2007c393828f07b6241c43e873d140e11f6421882282a708341ab82fd071210d44e8801f1006267c4d2899d134e255c6298cab10d230b45c18d6f06420c741eb91f1172e352443c88dd114a24849098d2501ae033c0a991eb0fe247a434d873b08fa12a47ad8eb705cd484e212834723ef06a441951f18e8a3fd48f6c54b102d34968f683571342281c4eb81d7109a34947dd51ed86ae083417e8803133e32ac9098320a3d70bf44e5801f122a13dc337885301fa033c44451e187aa44a28dfc42501fe0d1a85ac9d11396007c41788310f7606ac211858d0b1e2362847c02f005247b24f1c5b70bd5209e1ed81a190c22412091c9e3024606844134d25805e00ac014800f001a) (ReplayFast.packedGroup 6 0x2a2c41288290ee2210c53183b914be49ae21883ac9bb71fec1db80850106021c1e28a5f076605ac72a4c0f9d5a08f25dac0c5176929ce5398a7b0c2218545358a671f1e303c6ed8a76981f1b8460750af860242ba934c5b920dd49960a481470172046a92dc7270fd13b36106925c9bc3029c0518ecc94e7184430a8a6b14ce378453b913514e537866f08f8e9bb717bc04380830146029c32f865324b6267c62989570c2218645358a530b6e376c9328a5b24cf03b42f3526594c6021c04180a3014e197c32985b7133e32ac4ab83691fd6178c066849b24c749741068a56a4bb1a6c3f983209bb718445358097010a020c4e780871bb62114426909d15162a0c39d8d6f1032205c1eb908b23e2295a92dc5ef014602840418803069e184430c8a6b14a605240a380e10235378692e925b1bc1497e28b919b0a31497692e925ea4c3105c41b525f933a30b453180a70146343432f525d908a213454584f51505496e05180a1010a020c0438803069e3e3c7008a8309ea18645458a53108a052453180ed06d2427292cc3eb1d39495e3948704a22f2da488b52559c3e2ba2929c01901e5430e20683051446430c1c7525184e61c8a924c339066a064c924524f861e0cd4926c3e707d201b2925c3110d060ce419a86b30d6a064c2ad9249854601b25cdc68d0e1e0a845cd8e7ca48f0ecc3138722a25f0ab48975245902e206c3a083c91a91490e1be8048a4830b844018c270f7948fe34186b6a47b06240b6523b904a20841f78ca6a4731d6c1fe8824a46f256447491730d3548d62d2865c9ad71d146b551b986220c4c8dc5233906231d44e582af16dd48c62d2884d0ccd48be01380250d3d48b602c89790e9148ae3499172a453200c5e28ba299ff10745bd83450ef233fa913c0e701de05ba8dec5b7237a30fa08ac0c5022948965298013002a00444c9522385fa0d441a25221817e03d290fc77b15a5487690d8345068e08c40808a9ea4372cac8908ae0a4070ce405f8e60a3670b7c46c51a58b6e3952005c00b2349468e00591a2a353002c8d44fc980163f22859c00b216531660058c58a0a3002c8d94e0980163822738c00b1ce13dd60058f74a00f002c8034fed80163fb27acc00b1eb13d3e0058f4e9ebf002c7af408b8016022a7a6c00b1e9902260058088807b002c01e408d8016023201fc00b007d3d1e0058f468083002c0204d21801634823b7c00b0edd39f60058e7c9db7002c76d4e6180163982653c00b194d346e0058d1a87ef002c1fb476780161d9a5eac00b17a92fa60058be89743002c5d0406d801601b25cec00b17391d6e005875a973f002c5cf49df8ab613024a9c00b20a226344a987fd12a2178c2ad84c12436329c3ad9203104a20f44ef899aa437002c3fe8f471362179c07581931326209430c883d1335414600589530ffa02343aa87690a6e4144005808d12a61d543b4853712a231643fe80891e8e179c0c586310ca5480e15187fd192e1dc28dcc00b2405254e8dc8952a433154c29a51b98016208441491b91352359400e87fb0112486431e883d13363fac90284172436313c41b521b876e0bec066832b132a0da418f52198ffa18b45e59217831a05b2908c29304e948160059204a3eb2114466513d831e11c25e1c35705fa2f0c40150558aca44f24efc01d13321df43938031128a1a44336876d13be35fc41881ab23ea200c8c6899f1962255c4b686970e0a2f8c2a2847b056641528fac9990efa20c420e841706ae25d44d48995061e0f948fa49df8016010401d89bf138225644c586970f76126c27e89dea40b1de43c18d211321480e3fe8f46a0f3002c83c51f58016022c76b8b911061470e320841b106d2e2625384a11711464e3358f31171642b48c94b8b97e2274c5c551939f8a2dbc1268289172d42b6117903b0d8541e64228f749e63082c5c5c20517153a2610383010641331e6638bfa99071a143d48a0297ff1f2c3314a0b8796083c1924a078ca2181a06ac3d701aa0c924ffc63f193d27ce3c6883093df0b4c3f4449d893a19bc34d49eb8b3a1f924f3c41b11b1277e744899693b718ac4e8c5850e39272e0ce819f106524fe41e880683cb0b841e78e82825b10fc032c81900c7314c486406183ae11aa017c303122900b60e7865e80530adc014402b83ca076c18e4029855610fa00fc67f2159003e18485af122900360558b8a8017002c006800f00c6277c014830512ea27fc4d18065005600b419d83b7003e0074017893f103100be01789e7082e04b44db886b087e0b844ed401f80c6277c032802b005a0cec1db802f13ce105c005800d001e00a4182897513fe268c18383090fe604b44e889cb003e018440d89b3135a26dc6cb8c8f185a21ac4018c75106220cc220843f14160abc31e819f0386211c65a919316de19944c888550b4a1b1426589ea80c3018c4ef8065005600b419d83b7067200bc4f38417001600340078029025a254c4f78a0b06fa211c65a897f1326264411880610c7a191467489f3137e0404479834a80c3003c005800d13260c144ba802f00c2198432e81d90b4a05a44f5862d0c2e16f44d849ef80160034007806313be00a4182897513fe268c83c89ef0c6a18dc01789e7082e04b44e889cb003e200c4cf899d134e314c616886b103220c463a8833088210fc157819f0512)) (q (ReplayFast.packedGroup 6 0x32de02d8cb6a00f004c80352c58402126c35c52c3883a3d92960c37d1e11398600b821b1cc14afe1e78db786a236da95ec3b717854aee18a87fea57320fc40352b7808a0dc412a52b5942e0eb224bc4970a694ace00b80f0919701144658da4a56300640b64c0b8dd2302a957cb9720a94a761e284fea523035c1aa831ea51f0efc8f25283878a206293bc417244549c60fb823ca48f0a1c7ad4c41844e3102904d20912d13e5e1df929b00c647927c7c1ef04410f7610083eb066906860d083dc9d2f323c74b4f1784e61c7a789c0ed1ca13bee076833a9dd70f3c8c2919e9d6b256c6884e01881a35c26fdc957195645d265ec73b1979377e2208447055a0b926e1c4ad0bc5363e17e8348988719c40ed869896c71e6441882b714ad2a2e4ab8696950f310c1a44a8385fa3baa53fcf77195a03c253dc01901e129de4248ca094df16ac4494a6b9b8620c2533ccab0649298e144828f088d297e14382e494af19ac3614a53844a07fa507c5bd1ca9273e398866d1ab61a641db8201066925460f68220824f0dcc40140a7882e19ac1188c0d0d85028e3a7882881431df404bcefb1b09021e1188964810b124427540838e9e208202dc0a70146025c4e79291151629ec5358f8f00b6299c32f863d24ee2a1c42588471bf6298c5418a7719d245ec52b405d8302110202dcd8f00b6297c05380a30cbe18f402e89bf21c901766c7805d150e017e1ae8c7880bb4a445458d8f00b6297c1df8a7b14d6029c051865f0c7a10444a88a6f1ca23ccc18289bf138a23a4479886b00ba3ad41a381270881017621a808501060174043805f16c602824a8c05b14be363c20880a3014e29ec535865f0c7a4a445458833137e23cc4748087010617bc3298feb019a0efc042830512a23e5c84e4951886a017402f8ddf16c64a34529405b9b1e29ec53580850106021c7898a8700b60d6c5298ddf01430d4484e405b9e262a1c5078d8f00b6028430b8a6e8143028c0538a7b14d6197c31e92911516283c6c780850106021c72880cd105e26fc4748e0114f629ac2da80a114e5016e05180a70cbe18f441792911516021c042808314f629ac5298ddf213a0f3c02d805d086a10247c788471506028c053865f014226fc4de88e918a62de45bb8a770e4e1cac53f8eb50bde194c2db8feb0bc6033407084b5063e254417d8273248d3ad60438085010629ec5358a531bbe42745378e5105fa3ad2789ca0f1b1e029c051835d1952197a700d09d079e2db617e831e941f3e3c5078a7f24ee2a1c4238b6c94b70d7467a4a0f9f1e3c4c70087791e263e3c4238a8725222a2c53d8a6b1e2e363c0508803133e314c507872716ee296c539c30f0ffd283e3bc8a0f14f629ac78b84f301421c7488b8a7b24e1283e7c78f13108e2a1c53d8a6b0ef23c5c043874d14e6283c2f14f17810e017c2db85bb0b7214d45f289509e271de453d8a6b2522028405380a30106021c32f8f170ca616dc7f585e30ffe02f4789929c9e2f028c053865f14f629ac05085b50c8a1ffc53d8a6b25220284043805f1e2e0c5c2f189511e2712d4789527f8f621c7a53dca7b1b1f298c0428083010e3e3c4259283150d361e1e98d3f8c6e206a53dd28f0146361c9488a8b014e197c31e92af06fa3e3c4238a831a7e29bc6c78a7b0c1e49fc5338f0914ed4abe0428083010e427452b92ada3aa33a26c7c37d145e363a69fc0a3014e34fc32f52ab86ba0d2a8d9c2d923654aa636f8808a50310c40fa83b49b0f361c94052a78b861ffa5d3c35b01ae0f3c17e8ba725194a963c592a3884620c25d7c5c5175d4a8610d833a98ff01141b88c7ea53f26fc4175281814e028c0428083010e4a04537529d862a254294dc3bf10314a66079833aa52f0f4421f52958aca15c43dd52938efa37c2948cf8f107a4a3e93b8a86a51b105c5d5528b8a6618aa944c2750e494a1e1ae9285882e321a941ce5514e7029c051865f0c8a29cc53752819a72197a93dc3eb1ac149de05380a3010a020c043865f14e634e45375275867202e47305263892a13aa709c289087d37860e284409bb705ac1d940a1814e028c050865e9a831cc434c40a181422a1c5398d409a73191472a4ced8e7634e25ecc3b7064902863fc80850106021c02f80a114d6178c2f3848f019a49d4541927714ee13046f0868517b228bc53f80e7069e42746ed8a571bda08346764de18ff2028453585e3091e49dc53b92751506179c066849b1f1e0214041808714f649ec346895101c2039c529909d1bc213d45458e13107e26fc531895911d20d9c931527b94f629fc93a8a830ef649dc53b87291f1e378427a8d7f1516270441f898b14c6361452b5275908e3e3a050cf8f24f649dc53b92750142299c33484a50d2e255461680a70146197c31e8e12a4ff20f427a8a8a8143017c2e4927724fa29dc6f080a112ce2704709527d891e1312050c0a70142146428886cb0992331453d4e139c2620ba93ad27714ee3e3c39d9274a4ef3e3c93b927b908e2a0a93bc6830d02254402f80870cfe14dc53f8f8f0ff2029c0518085010649dc545872b0cbe212c31e8a631afe26f46298819077e395452f927982d618c293bc83d1f1d49d641e8a8aa4e7123c26052718bc629aa937c30520c149b64788baa9bb70174344867d0d0a021413b8bd90ff60edc041805f1bb6) (ReplayFast.packedGroup 6 0x71446c53bb85c23a0a9dcc0150022004c4d8505f8e56417a9dbc0490a2d4ed603684bd0bc54ece034818f27630bd432f53af8d121a1c01e53ad853202929d5c57509d14ea610d8338a74f0ce419b8a3721ea4e5a9d2c21d24921ada992c64926494e8e0eb8142920f1e5448353a181d20cda9cfc80306c22ada9cec5990cbd4e6e049809100da05bc298939905ee1db415253998fc21f54152539787e60fc403650b7a16e18b29cac5b7187e42de31581630a5601b245ec3cf005210fc18e90ed048608e445e8212801b105c35e867500190a261e7890f136626fc90a844116ee34f41449233030242da5e0c8f3122e19d45e053938ff21c9450d9042a723170c2e28990a71f10fc659ccb306393b661f68ed8a71b0d8c1ae8a928367199c0d9865c801b0f3c1a882fd106226fc4de89c511d223cc629886b068a0d1c69e8b7721da0c7c01581850a9e00329c5c78d1c0635b29c4c7570dbe3e3436a932703ea1c929c3c82510421d948d44f918daa3e4436b538584361ada1c6c9bf137a25b448b838d0e0d435620690d4a70709bc00953818ffa085c1fd833aa3f319cc8fc537b8db61b5437084e89eaf4dec1fd83fd1ead4dee9bd937f98b220a29bec5b50b6e2c9a3efc7df0cc14dee3fe80ef06754de61f183e100d94dde3708d14a6eb20a49b9c3ef26e30fb40364f578ff201b462c8f56a6df1fe45f2871f173e0a8c2aa8776a6db0cd46d8833aa6d7210491d536995660dcc57a5367906231d469a4e13851e384a4fbc28b13ed4d961ac8307045247ea9b1c16f00da06dc1f6936184ce0eb29afc803185e37c29aec34f06723d9a9adc79f0f4200429acd3590d161a344bf53598e3a1c8c164879f21094d5e3fc8b74973703842f3405b80b62e6a921c05b2485492602d9248a49f016c927523b80b648ea925c05b249541e602d90788017016c00551a380b6468a8d4c05b23513f2602d8fc898b3016c62c4f8380b63e0a828c05b20a1433e02d90ce87f3016c1fc4e0980b63822738c05b1ce139ce02d8e729fdb016c7f64f5980b63d627a7c05b1e9d3d7e02d8f5e9e9b016c7a6401380b6004a008c05b0021005602d80148edf016c3b74e7d80b639f276dc05b1db5390602d8e40994f016c6534d1b80b6346a1fbc05b07ed1d9e02d876697ab016c5ea4be980b62fa2024c05b00912f6e02d8bda80db016c0364b9d80b62e723adc05b0eb52e7e02d8b9ea6ab16b42d78bbaa6a7083c5f8828f06394d4637287a309be1b62803c05b200e004400a801300821b629a7c0ed032246bc3fe85e6829b21e40a688849a8319b46a0534d8d021a0c4cd534b85420cea624c05b002a31229a4c55b0bd54d1e20b8afea68b180c7a2534397ea2e0c6af93418fe60d2286ac35d21aa200a99fc8471941493602d924c80c7018c94d4f1f81d20de478f4897912e22ba99ec6870d1225fa99dc6e70a1d2ffe02d875b0e3d1f263e48bfea10b016c00a9084a67316f43155337a66a181c2da85c101e54cd605c81129dbf06fc76f4caf882e10745818d2d15dd15be1a982310cd6083434d895512be2fd45c1834311da295c3628345069242b4126831d064215bc0d38287086e060c4408caea6671fec36b8f2326630b3411e532f9b32295a996c7230e3a0b2413a532b80b6004c008801512e94ca638e87210d1a0b1c13a523980b648e44104f7580b620fc7ba53278af6124429a452f803614bc13b532580b614ac036815d0c594c8e18b831513294b7e0da92de8fb719843ed865ea643063c0ec531f8e562b4a98ec6dd0da94c6e37086d4a633058c1d9531784d61c7a98ac78d15a54c4e2d2865ea5e706fc97948bd917a22ca988c3d105be10fa987c85f11714c360eb8664a1ab269c435899d1706267c47d8c53077e0c1462e929b22563d941c8838f0a9e05ec3958d490052078c86a530b937a2dea984c41d060a0d32085c10b011148f60da80c124794c1e17a865ca60b073c3305303902e3184674530189ea2b5297fc29105e54bf602d865703aa3b6c3f552fb84ae1c1a97ccdf118c24a6a721c4a51c854bde20e8915137a20e26e0cdc11c6d07a60f4825ea5eb133c3c68e42a5e7191c84e52f195864bbe94d92ed98c24392975c78d014d3cee3368f3aa5d312942678e42a5cf0c145614d6786a2359a8e0d1c1102d4b965758ae5155632f457352e395ca083455552e195d61cec57252df818205b2706cad515922b447068ac6a167016c00890b2a5bb19ac34b521f95aa487c56852db821e181a96cd0611b71451e5158cb3228d4b5e1bf846ea5ab016c00980150022268a969c5150a2e155c26252d1859a401e02d9006a59f461455c4cff860a33fa8c1c72923054a361ad928ca0931b7c8244f3d8df63cf28dac73523691eb602d818b00d91eae3d580930f5939ee04f8e7a9e6300947984b89804a2e228d5c039235501e618d80789f8b00dc7e24e1d86a238728f4c36d23d1412685e90489f8f27f47e352cd87123ce292bc66d24ad3ece1b28fb2a0c71d848314f4b8b0a3d2a6b9c6731ae5415604f9054a29700e48a54f538d123d4a928c68d24a145ae23d916a83d70a0c0f54f8b8d023e2a821c2c5208502162bd8084a42307bc9085161818245828adc68522b54b2e02d8013002200544c852c980b6004c00880151351345668a92c780b6004400a80131a41))) (q (q (ReplayFast.packedGroup 6 0x2d548c18b00885f494418a840b288618bc3158169074e1fe42de8013196e0b3c21381ff1ea60804a4786ef1c9252a434d949912aa2d5c2178b50a9532adc5a08b43294f27cca52cd991c3d526634d8955185a5264a4b8ab8a93313d44f98b52a92f2d345a5918315f5525658f8af316362c8458e8ab10efa029aa49c84f0cb9523ea228e49292e1a6c4aa895b185a2fd44d28833285652542f88b1f1ae62c72a15cab3024e2bd2871c01b002e50ac3fc86a3098a100c03490e30c5550ae17b94930a16526435686ed0dd6523c722949f2856004aa4fc2cf058e1c7aa47c40b291e527c31e81bf002632dc16381ff062220cc4df8c8f29473da4a50cabf15da000c56b549f8c5e05740098cb7058e07fc3fe862aa9330bdca4985050036126c2628403292201a4a47806b002e004c0b682cf0c5e1c7431885bd1ea6526411291df08555266a4c882110821bc2a4cc20108163924a4c9496a93b21343f554998c7a5262a4dce490c7a1914a4b949998ca1a6aa4bcb1b16525256308944498cb31944aa54938036130c25f86830d5a01a42a9948fa91e52460df81b70c5d523e00b8013196e05b416386310ffa07faa46c5e72917062c0b6442f985a27ca17bc42f05ee024400b91bd02da062c7f54ba396922e8c5ad4cd585fe33525d1cba316ad51be5688acb15a63c34563442f85ee024c048946f0ae615f4217865d08ae197aa44cab915ce2bec7cf8ad0a90f2d3c55f8b0116aa2d74170877b0e563a0a823d04716b152160a28147031e03daa41c6730d85520659085ab165d51fe58f8673163951f65ae8b5b16ae2b045a8947b8ef651e63398c5ea8ef2b84a3ac617152151be17b864728dd51ce1fb8828a8e32b842d58adea8df024400d801728db4e6c31754518a0a1812a18cb5727162d429cdc16d00d2062425f850b0cbd0bde18a94310b6e2f1ca1882f700364e6c37784c10aa65142a35c9591b2e51a4a334d75937e25646cb946728d22c545998b571aea2d42a34ce4928c5519e5a18b2916822c2ca32c4cf1ae5518e34d8f3d15a6083455d539b8c8e4e6aa2bcb55168e3cec5ae54538d124aeaa1cc379235d4e6e17b9431237a0e6c4148163074e16dc00d80170816126c31585230a6215cc260806d0dca1974426939b0402085ca228b5f1c92200c4cf899d12ae30b434d9438a88b2d545a38b4f16ba27cc6488f3ca87350cc418507da0fa2d52a19cb430f1a2d02a18c64705ee50cc00d86eb097e155ca299431287150ce323801b05ee100c2628557286650c63e6865c85ef0c54a2285b7178e191c17b4d8184624e2a17bc315286251142db91bd0736058c1d3801b002e18ac291857b098201b46f9850d0bce360417b456f969229345448b5115822b64227c2fd0add0bde0498091054a0bdc22784551a5a49940785445a8625114376864728ad51865a6938b16a5517e599945d8c2e2a9aa2dc24103fd5116a18801b098a100c26185570a0a1b9c32394589c9339245a18673168150c618a94450d063754323944528ae141428586e12862516692887ab0b0d515ea2986ad0d060c5400d84bf2872154c928862f0f560e9c36781fea8a71a0c18a8e94a88b006ca2291bd28a6148c3138573098250c632e865f08ae50c2a2acb53157a2d145ac8ad50cda47a2a29d44528a316dca26544f9066324434b54458c8e006c2628557288a197432f8457109d5136323862aa8972d6c5ab8fb71691512658d8b1f1f6e2c82a23cb29165e2e8c5965445a886148c9ba54438c5e0e6c41454418c2a2b1aa1fc369287b0bf45c3543b85fa407aa1cc6ad0d060c5400d84bf0aa6155c3178587074e13b4a1bc6d103fd50d6285865ca86718ac2db84c50986155c2828586a863148c18a801b002e50bc31683a70736058c414884f0dda1ffc0f9939aa85f16dc26286ed26ea213aa16c3ef00d950ae32481b10cbd50a62ab84bea84f4df48395205a40a1e0c3be915b132150960458089011a3124020803d0b6e182430a89b0a8471ef43dd8819102e163c0c39421850e422aa0fc257128a2424046808b1dae09dc4cc827b00d60a543be8537105218ac96a863d0e5620bc4de8c5312da1c2440c8817030e1504845541d82c6064c1d9541ba46a16944268feb2642197a6aac2311aa950665dd8344a3b347644c64f4d80da14ac7a65417861e1c7c3a88edb2633493498c5415837606d41da5413859610c2a08c1b50182046aa07c66d22bd5036034806b080d502e0258148a81308341b28250a61b21349864c2994ae30a440154078dd6332aa02c31707694a2e2e1928aa80725b44b154018ff219f430486070b02498a3c8c22f0f221b0a819c84d20654ffe2ab8666a5b319cc96c49fb861e27ea9fec5b7237a391431853fb80da4e5c9d053f986d236ec5bc53f78b4a19929fac30d11254fce3ff8311062601029f8c67d07b54fbe9be9266a7db043c85953eb81da425a9f4c6db0db219f437c53e786e63ee29f2c2cb04794f8e08680caa6ef19f49bb53e19bda1ca48c053df878a4a0c9eecd4f07214f6e2728040a7b3187c30d8a94a7af0f3c22053d5a5a21b5a9e9c4e50db54f46333864b05e94f3e17a8666a79b0b043f553cb8b0a06fc167801293ef27dc16d8254a7934ebc36d53c78f521e9c85953c58f461e9485953c3916e21e29e0c86904a54efe3b787e8a77b) (ReplayFast.packedGroup 6 0x10cc0498e4529be0decaaf844d195954b6a4085ab2a6154565ab8b511c3e2b02a73d51d0866537ca2154c1a982522c56554c185fa01e4574947115ce2aac80f8aeaa9172b545618ad315922aa4a738ad0a7bf0bfc9ef4a43aa3a10cc16582cf012636b417b840b2ab618f4a45955d0c8a290ca8a548b85ee36b4215955b2a3a10cc0498e4529be0b2c16786ad2aba530437b850b09724e5ca45955ea983547421980931c8a0bdca6f842b1b5a1ab420586eb2982557c1a786452a5955865898b310c2e2a92aafc33d274e18c2aaec6a30dc21b6c24484e90c0631f2aadd51d0866537c3519442aab32b9c92a8aaaaaaf191c00a80112772555630889aaaaa71ebc96355519362266caa7c615132d54262de95089d9f515c767520188a64802aa6c553091612faaa5cae70f062baaaa4d2df0c5d486e90d8ab2aa8f4e5c19d554595da2b5c17f8390aa87039c07284012a830a94036553fa8ae2bcaa9ecaef00f22b62a9dcae100f22b2aa9ccb252a6f2ccca9ac60f162954ce587860f165954c63958b2caa5f18f4a2b8adf15e63f44558552d8c7a322ca95cb5516262cc45a7952993e6133c6cc8d72aa4f51d456e5525962e2c14a91c617152d548657086191521547e57a8af115f63c3457f551d81223914a48551baa2a200c4cf899d191e23ec6168831289e4c54a8c89e1144229741448aeeaa330bfc1dc8390aa2b2c8c5768b5516622d3c56b82ff0b563dc63398f7113e5307660e89e0a89f2bf44f98afaa8871ffc316862b018e54426d6c2f7081636b42db94bd28864ff40b5839b105254443159515084e513aa8bca7f0bcd513e31e849b289d54566d6944305ee4ff40b583a5297a10c4045848f1ba9544e3c68838a89f191c00a944eaa233914245808ca5c74b8c561550f92b2365c34b9466aa1b16dca25862ea62b4c54568550b968e2d545ae8b1316622d3c97ac73125e9513e96a898d133219b4398944eaa13193c00a80111e8d541e28294f2aa0b1df472f550395d64a7456a5501a9f2179aa7fd0b527f953e69d393fca9e7122427454ef96ae538e3c68b50a8974e9c2f354439b5a4ff40db90b5a74e3faa6d6cdad080642d4a7182f70936512ca21863d292253caa25cd65216b538c6d6840329220bdc20594ef29f242d4a2594fd8c8e0052a25c63d0936512c26154fb8022007285ac403175e18ac2e184c3134642d44c654f985ee36b4a7194ef08061bbc26185c3091e53de31894f5874a1ffaa77c4032922102c24d94ef0c7a191c0088c4918ca0d8484254f38c8e005400894f1933226347db801ca9df100c5d7862b0b8616f490694ed9356266c30893b8a9d708c45ca54e39b5a100c17b94df0c6205ac1d294e9011553765af83511601515e308861b160d31966328833137e323c40194569b5b36b4201949108654f26315920d8b8617140464f07802a004478384c49b5b48346d693c91041112e2258666a79311344144dad88060bdca6f8631241a023ca6793c90dce36b4a59d21710514f2620182f729be18c4906862b0c7a0b0416582cf2996102c24d94b328924f243228e49173320cc4df8959288e18445a38b5517322d62a4cc18d25bd4f2624d9449085e4f246329499288d52ce42087eaa41b023c20182f729be18c4a67862b0c7a102c24d94e308564834a25c6e72965483631e86f10936512c78d82cb059e10bc90686daa917114ca6e53a78176522a906d4cb0806102c24d86690ff61a1c93e808b00d602ec11094eb241a4e9aa75c833137e256464786971ed22d1a9e4c60901824f22a74c48f0ffd539e18285ab203d539634b915f12b651c44da929aa9c70b0416794cb293a10aaa70c0c122c2522c0a454df8b86171404554dd88a2199aa6dcb4916ae2e645ad54d99e362062a6bc4f516b1535659294d38c222ccaa68cb0f0c362c7aa67c4c3098e006478354cb8a16155c26354c185820b3c9cb844d291b155c3f550e38c222c7a790c06900d61012217c5050912130a17bc2f7085e52f400990e32982523479054c18d061ab4a4d4f21a1c60bdc21794bd00264ff41cd88290b6e3914315863d02c60c541c482c1058e0b3c205849b29822f2479094caa99b2be41e78acea99715bc41994a9137e2564a344f219792006c79094c50de612dc03694c9842e0a92a62c6ef0fd6155c2604f21900a3c82a60d0e3085e4ff41cd88290b6e0bdc722862b0c7a52f400984270816126ca60944518d2499ca6254c786ba3212a62c49b288a18f441994c3937e323c89854c1a1c610bc2db945298d331a4a5750e385ee10bca5e90e3002552fe58a8615166552f60df81b7187d52ee1708af8a973075403654b78e564a0aa56cf1b295a2d22871d0e3291b1a34a4f50e3811e10bc2db8017291a4ff2217c2f70036438c21786830d5a526c0098169037e18bc722852b04e612fc38f86e10dd61ec2a4dc3150596294e13681fe885f438c18a82f70036102c24d84c50806130c03592510a0a10bc0df93cb002632dc1368f5329361bbc52994b58c7a52ce72494a9106626fc4ac86971e3652b65ab872916b5526e0df801304da32dc18a949b14a731aca568a52a9632cc43098aa4a95f4e3440154ad8ff220a41cd8630a937102c92894450c7a0c54a4d820103fe1fe4318839b106626fc6478f69100652ae1a78334a93318445ac8b47157e)) (q (ReplayFast.packedGroup 6 0x2d1c5aa8b5d0e623ccc6488f34abd7319440191e3133e255c79d50b58c8e391432490b50c61574eae995e72bd33d7440155e7933e26744ab8c2d2bc63cec41951e3883a2bba79dc41d1e7528ee0a48a3b23c557962fc8914abc72bbc5a88b572bc31e345bd4f3b95ca3cec57455df8c56572c20155dd91f6542473b55c98c5e197c0d6950cab8f571c572541ba4ce18acae4941aabb7446431555d995de104458155d795da2c042089444abab2ba42088afcaba72bb420e9444aba3083456c55cf85de1faaae6c01102d943065778b5d15822c0c1b0840d2181572e31591172b93024472255c7881a2be2ae2cb11165e185c55155c3ab861e0c3be8b4aab872d343c68b52ab83191c2c355b18b6e37ccad88608ab7f39244d989b512b225c434b8b43168a3d045a055a7861e569aadec6e90dde1302addc2c705820a92adccb1b165218445a355b786ae2b3aadac26b0e4556ce6f38c192b63193c8594dab886206fc6d555af8ffe0c5c18a8f46a043408459455ad8d461ffaad5cb4b287a2aeaad4d1610c15569e18a8222ab4b2ccc56c8a83154d2e6e1878b9aab47527c135871f0e4614c43d855a1ab3e2d72ab4cb55157e2d3cab48b58ab3f2d5455f8b4f16b22c0456b959d8e561dec0f2559baae65284accc6112a75353ea848d4f1bb1565e5768dd915ad565600892250c2626aaac9c361170d56463ff8f2f06260222ac7c83f1a35563659285ab1665562e18883131e8d55f6abe8b1eab13183c563558796462cc43078b12a41f483c9cb80f32b0b0de419a558395be560656e860f15c155fe3078b32aafb27cc58e510181224402abdc3472af32b840808a90a8df51bc56a557796ae2c545998b511e1a2d6a228c45108a61992abac1ff011555ce56f8079159155b630f8611153154c61df8b00a96352c45914d4f9a9e0e3aa84c3c5077e2b12a7acb5f1e3a2c02860caef16a22d748608ac0a97b2b9462e8af8a24323cc647880315da2afc8908b4ea79b0b3c9e6549790923772880c093086536b633486db1c9136ae04881b71c8a18ca634c83f1eed115e182915e889b2ae4a4b8b4087472c94599861116b90bde17b844d1b5a115c351949f18d212d42db94bd097636acab2808d132e3d2c37486df0f620e8c38f4dab8b6e30fc1d28cd8873342ec1f683ef073201b42a9872298d3113422b86a3293e36b417b8c69037e55946d586e10dda1bac257808d0f625424aae862329e936ae63481bf1b5a113422b86a3293e559417b954d2a12161400a89971b563d2a634c44d08ae1a8ca4f86ad1b5a0bdc9458baf1e06535c4d5808d007a010429590fb1892182ca9843a3874633625cdd24d0675115e6d6956d0b6e115c41483ed07de0e6c880806c88af55b4a5e8dad08ae2e6cab285b7089a0bdc2058c690a1a12b44c6808d134653d44d895710dde1b9c00e84f5259555c601e808d0c7a16dc6248833137e323c4018619069e264c9338147213a075c1b492c8a9eb55947a34c69a97a559431e85b708164464a8486310ef216141d380150e46265c3348685259620e44df8d9719b63d1c9dc4b9b88ae18f4ab685b71b5a0e2422682f70816126c1678427058e527c64194f52a121fec0b5852b22320ecc5cd83b7249a179c072806d07da31a4377856f106626f462988192ade1cec57c8acf23aa2adaab7cabd15fe475456a4c698ade31a456b8abf255a2c0222bd56d297a16dc6d6844d05ee4a2c5d79395187e18ac045898d011a00f4020826b07364464414850b25aa182c4d884570e3e1a1496584f5003a1bbc62492352732088c93386191325115e045808d2a86197c32e84570f9a213aab6cdad089a0bdc201949124f23c0ca7a95090b0a0054261808d2a861914aae55438dde1b9c3d855098e3a1c843fc83a70c6153d61678b6901153c0e315862f0ff20e9c3914dad9b5a3c0ca5e844d0d46527c2194f4b802254726d5c6e91b553c0e2268dad0d46527c17b8f03037e3d2c00a944b0dda06fc00880152a125572781c44d1b5a1a8ca4f82f72516512c28286ed29ae3c0c01e860b2ab93c0e2e28f030021535e0db80890b8a18b2a25d54d29ea12fa93ec1890cbd36b66d682f7089a49f4a5e8432a22f16dca25862c9b5b0bdc226927d0b6e0b3c16382c1293e36b45b491170d0a14ac045850b1736179c07380e500da535c11182a52ada06cc41e9542aadb212c22554f7a21626faa6bc2c1059e10aca4e86f0a6532d1c5ae94d7169d49f620194911b5a3c1c906862b1e96161493e806b26513c1e2018f07002a18c426287f929eb01ac9964dad859e3d8c994444d9b5a113435194f70b6e53d49fe551d811a266c30a8645277153de17b8dad089a1a8c205951d0dd21b7c376954d24f255ac2e194f6aad7266400e897f132255a6a7595419b3227ca8b3d4eb05c21dec3959166aa3b0bdc6d686ad089a5504a8e95692ad65594a7e955caad755a45d795670b865572ab4c5bd0c8a559e5d795110c55550604982c70582537c72292790c62022c1cd816309665502ab2c0110afa49e62e29278aa9f553c4d855638b7a55764cd955b935654c630889b0917b00ac45e444daa3a53fc22654b795da2d545ae8b59296e2b5aa73d3971b670c4c6d94a4393e62b9c17f83c51f4e4a0a226c42b1b5a1ab435182f714861ba436f94e7089a1914a60444daa3a) (q (ReplayFast.packedGroup 6 0x40ae8158afeac1f583c9d35599a59243949954f3b88ae1a8c79d95990dc23bbcb2985b7097a4e5c17a94a3133a30b4b2a8c3f0c7a59442f344078536101ab2aceef031a101c14a871f0f5255b4ae65653897e577c2ab956cab33566437b56518326101c14a871f0ef220bab27cfe516f559361ab9086ac9742e48455621aa9a12fca25871d0e4655c403480172c4202443d855999e76115c28284bb09724e5ca50957329325662b24c18d1c21526632294989e77115c3518f2108023cec3708eef097e16dcb2087feac8f0b84861564186220c4cac89640ac8b01b4b21c0ef0bcd3cee2008f2108ae1a8c79d84bf0b6e375418883132b220234b20c08b2c653cee4278f3aa93316f431694990c1558fe2de80912c1e19443164f3b88ae142c20086a3286a199c0c88405052a1c8c31187ff1e5e0bec1898f3aac7b5134324960f0c5958ee3228eeca89b14c4a2655758e3e4b44aba87b0aadb192401654b1871e068c0aa4e8ba96255b47455639872a0e44159825eac6f0f3c56d5635a026179ab19cc4900264cac96a92c9003a24244a290d4ac63306c4ee562f870604fab16c4cf1abd486e5708af5081a486ab15c7fd1eaa537a89ec193227909d60338161011609d2b14c1d10281587e5768abf169e2d648c78b00abbf5534a259571002552ee9e182109923103457f4457abbe17142db94cb08061314034962308ad2e66a5d8ab688af577c2db84c500d601a420185c50ff2115c38e87232c424cb222bcc912bbe16dc20185c5098a01a40b6862f0c7a130c2868821085e20a42de84570936196442286472892399cb0f8e491731587e2de863d0b8a16dc3fe87f92c36554ca6f8f55065a4994b14561ba58e3d4c69055dfac36115caef86f0aa973234645841d2a95577e648962b1052577c88b8feb2bfa14ac8d48647076e587c00880132656427462490851ff22632b15d5df19221314261840300d2143431586312bfa4b7c31e8645104241e432c81412c5352c4b14899d295d58a661692cd2a41589e05c803cabbf3244aef86471c8a18c4afe95f72c4d2e665cc841d15ca2ba47db8aeaac4f1314261806900d61434708816d25be005c4108829108a19641ff81411b630e1c51b4c91992236c43fc85b70b8a1314a65840300d201ac38e8723265a5896b1096238c9257eab10c16d270616143174db19b62586e32495db0c5a142c8c54db188ae36c437855eb963657ac5925013aae214acaf6871f04ca404aab8c71d05921c8a6d8cc912c36191432384571b621be428684b72c3e004400993b926561074ab8561f8d0a1ea4af6871f04ca587680985e6ac3718ac88b8402ac332dec5725617ac2a1e0c7998aeaac2b3ccc57351d980224b54965801323b1584e567961186ae0c7ab07c08f0f62059aaf3c62b0a62179c88b95e72c1b023c3d8560b8e764a0a6d8c6851dde1314201806b0e4643249c1932c9923115c24d8db10b6e1314a658403085e01a42e285bd0b6e1fe437895fb0c7a192432395532892537c7a98779105e26fc4ac8c910c22511ab04c6451be5581e27a8afeac0b16ac8af55eb964213d458e4db1a16a36c2ae5c311179142d685a95caa6bb15fc7224db189361314201806900d618ac31895fd219218f479f8e11002e0884648935d2bd5115e22b8db12c0321040414f07882e2b6a6d8c4571b621fe42db84c50986100c035871d0e463cac996879f2c0a4e0a6d8cdb11e0e432488c95ff839e48c2aeec3c507293c1e22b95dd0ef21e849ad879f002625fc4cd8f07222e18f41b08c8cabbb115c6c9850b1b62577425b884d24623774a5c55f3883a2e1aaf6c68d27061c7aaeec4c5080601ac38e87210d1a57b413a55d3abfa179aa7ad0c90a56059c7e8c649187d059e0ae81672ba601b26d8c4571b2614347e894f52192100c38a85e71b621924316818b01764b7c0d681472b2203c2a7acfd108ae364ca7a84b72c02179aa7ac40321913f4622b8d930dca3f443bc87a126b61e7c009908525963124964898d06e64b9e1188c289fa3115c6c986e52182141417b94f5096e179c88b95fd0c7a14c47e895ff0d1a1c6c97395f3047e01b417682d0a9eb4304262840300d218ac318871d0c7a052c70892df0cd21a3430494f51e4a3ce44df89bd122e5774a3856058c9250d2b01cd991be1580632495e6978b2f1461155ff8e3e3f449c1901304ca57cc96a501380da09d4072808a9fa303bc073806d202626a44bf89751fa2266aafec62b2bea18c26c9d1190dea1e746c955f3802242149958c49213a2634a848ff8abcf18b488b87ad0176574e80980889e7726444d4897f12ea266c1ae8f3aa9eb1314201806b1e4218c4110948fa74e0cea973c069098a179c07580ef01ca53d47928991135225fc4ba899b1e7710345c34f2585fa4b9a22bc49b2be616a43fe85b70b7a171426284c32996100c28686e51aca392403495fb0c7a3c9479d8aed168e2d545ae873108ad3ceeae995e72bd63da41a7814703ae3c848608f39066a26fc10089591e76523aafdc62f231605b2afcc379028d57ceaef95f32bee1314201863100d23cfc372868f018f031c3ff55f7a7fa3facafac1b9274d3196632834f067a2d7a632cc6510065754ae3899f133a255c6168f3d29c620baaf9d5df216a130aaf8ca990c2a2a52af7c7a52bdb0bbca4e4c9195da) (ReplayFast.packedGroup 6 0x2ae457d8a2b15a159de0f887feaceb463c57c5673958e2b2cb38c617151d59be5788af50c2e2a4ab36c97f12ea00744d48991231e268ab35c2e11b91593e19d833506fa03ca708c7fd0c62432470855df90d63e7a976d2ed18b9573662e8c611be154be3c18df0a9f3206ca848ac31a7a2b6aa25c33d06f23a2a513ca2715bd396e3088af4910708c472d4505aa1258dc561445790060d84132c8831565031e22b944b0dba14140638821105209941db884529f212f49fe91a902963c94a4c8aed16aa2d6420e83910efa593aa7cc6dd076e553425f80690aae53e45768b5516b22afc580877d1be2271443591e49f533ea46f854f9aabe53e4a97862aa9f31714aaf952f2bf5512e2828457018e2084414826528962114ae6955f1c8a553404894f8a897141422b80c7104220a41328841108a512c2db90b4a8975534aaf95c328962674616953f96f63c1c418544b9a0e54fa282c457018e1a8c28286dd28962afc5ac907915da20a41db8b0105c2577aa25c50508ae1b74063882904ca1a8c41483b710422114a2584bd23525262aefd1e52186242c12b8c2d0e3e1de45bd549996be587440189a710d6577ca4c8aaaabbf01e45628aa908224f9aa25ceef2a9a12fca2595df00d2155c00b9622accb26744d38c2d10d62dec5558aeb29332b6ca44c41727cd141622b8505018d4d6e56e861515c1462e872902b105d1416410882904ca1ab435186f70f9a3cac38f954d052a3d640c98fea84cb141425d86e109721bac8d483f7293252845af95731006269c435961d04ca1e0cab6948884cb2d7c401899d185a0994513c61115c1099603c8df11589031e22b80c704ca462c37586dd144e16dca7c935aabc754546cc95e2a6b74d6caf892671ed2267c4d2899d191e314c4b38c2d2ab25454b318b4b15a2290e20e8a42acc75784830566182023e62513c45723161bacb308a26aa372bb45aa8abf169e1e34a06ce1f273736645bd506195d251b455d4a27818e115c8c586dd0dd6418425f85572a9a099417b8a27281a59948308f69134a259caac8f672a5e1074317814b2a3541865768b55157e2d3c5918b31060a387c33985ab20c1289e063845723161bac25f855704ca0bdc9cd884d0cba18f4323966305de52743bc8c8d069e289c7ae539b897e553435686a31e4254bca21862f0b8a4e6ab34c7e308e5599e31e8660abe357c48358619160d59660c0844682db18bcb2c816caccb213432e863d0c8e4d6c426966305de52742368779069e3232b31c0132a9f0044aa7542190665084aea5501aa5e5732a10c78d2ad9462e13280c708ae50842de9501231553e6a7c8e50a31750848c59661aa9a557e2de86450c55523e39587bca887557c1a78803133a30b479c863d0c5e510ca47565f909e5976322865ca84353fca1054438622510aa10d18b2b0e462cb2e863d02ce26f44e08c531316515ca688a6913da2c94a108b2082cf3ccc0b38ae8acbb462caa6862f273659662e2862aacaf033419d565595da2d5455f8b5d16b22c04ac2c77d1be23ea4947518ba3165614b0fc5bd0a161414322865f0c16075496f862cab0b462c42786452869462e37084bb09721ab48c594c1272e587c08d811901865612b20caed083a55a2b0fc4bb0dc253042868e8b2bf3075cafc518b8dc2213ca1a947d2c3e2d9431e95c3191a462c5ac5635991a0da48a1d14315e95876575807915a950863958ec91bca1df43de87bb030e151ca10553195d201e456954e7818200f2a43d6270bcd4c7e98f8ad4a317521c576953116b9099606384570122391413286eb29ce462aae6caed2b9a54aa8c5c0911c8a12fc2ab8649231618baae6c411160155b6573841115f5099606380911c8a0994a73c5b721913d2e0de8f4aa6b72bb420e952a9e9706d43174265812239141329657097d0996285956d04c93ceeb0b882e84cb142c0488e452ca9059e6bf8aea818f115c35686a305ee031c36e8f3b0b6e12f44ed81671e964d6c38f95ed04ca30fc42694e6a6b71e849ad801325964cac842946d13353d2e0b384570d463cec06386eb0d5a3d2a0b3c4571e7612f40b380c6a9cf58746ee829505e2195c2384f4b8b6e276ca73871f2bda099461f85e7202609d60088f4b132d099613a8f5904ca5732a73c7790f424d6c964932b210a31246f894a386e632120b3c649187e059c0d687cd0f9e198a79dc457018e1bac351954d097e512c38e87231e56155c3cf96532705031e22b86ad0d463cec06386e11dde596425e965d1dde1b8417a96410b6e539ca5194a1133a3d9c6168b832cbe58d4963565f8f521b3467f932aa9cf539c79793f32c3625d44cd897f0ef20d848ab565d88ae1a8c3568f3b018e3bbc3709659097a0bd4b208eef05ea55b2b20c5b72c82528c4ce8c2d2926596e31e8f38ac8359049b65659aa9a12fcaef96578aae55b4b2ac84f2ca7192431781ad0cc5031e06386f693b714c44ed563384ca57ce17582a4a8db0c148a7c3612be5031e8a784570976142c351956d28da031c32287ff2c665946189959aac67566c188955c818f115c25d86a30c5a031c9cd546da29e142cab6845709761ab435187fd0b8a558caba85310c8e51b2ab1c5c52ac555d69c19574a29f115c42786a3286a18f432486472c661ffcb20914f294558ce2e286232ae258ca4e8c53113a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a2e323968aab670bdc06381f30b6e179c22b86f9288a16dc2f380e701de499c18784b7249a01b41d68c7104c6099c0b495b31336264c30c89b0a88b16dc2f384570dea16dc2f380e701de499c18784b7249a01b41d6826b04ce266c4cc9567132626444bf863d06ee3f0aa0fd24d00da0eb4133962088af039c07785b70b920c3c35684bd249e4934036834f075a31c4135826702d2266c4cc95670c7a507c646801d0f1a1b744c841f3818e0bdc0f9849b08ae131426194cb085e01aca2286ef0dce49e4635830f2d2658849288e490f5657048ec826d075a0edc1ef82f92b86113416882270d86579c4b18c5329b15a963448091011e05a43d783b52d4707d436d54ed84021a7aa22c45709865114262806b00d2031c63582f703e649e4187969329da5a8c1ef83ad2d4a022c13b56a5861e0f7c1d6927903de4a62b51c6e50936213ca1a86472d1625fc4cc96a1931a00748c189a8ad170c3c344968aa9db031c17b81f32d26557c93c8eef24a2320ca76569f9e7a2dac6ad5685968e2adc57c94332d095a560098a531eaa0afc3f5544588ae131403580c718d60bdc0f992790936557cb4b9695061e08840f783ad07be5112b4ac49b018e0bdc0f98c6b24f2115c262955f2d2a130ca65969700d20c3cb4f9231109a0f7c0eb9435075a03cc323833d08ca527416487b2ad3f557ca22d5b9288a5a64308969aad3b2d8c46c569b96562acc57a92eb16595a6658e8ab115e64bac58f54459602105ca225697a4a25572b4ac4570de15a4e0b486490c5d5a4658e968d8c222caab2fcb1b195f18445944457818e0bdc0f99279061e1a4435186ad08ae1ba436f86ed21f601a403585572c9e0edc696927918d60c3caaf9683195e597c3184cafaabe13b43d595c1076e34b4187968d0c9218941da8caf044e294cb47d4df04ed5a3669683b72abe49e4187862f2cbf0e84657822703fe26a420b956a995f570c809965f10624d1c65784171d9221dc4d98d971729597e4df89bd1b2e314cabb8d6d1d922d32809cafd161e2d2c59684cf202555463bd93ba88af1ab406382f703e649e4635830f08ae1b8425f80690aae4a6479555078b7a1ab4351950728f53cae3568ffd109e1a8c06392792cbe1974b29863d0c8e541c795947b0ffd294e5298012a8f7586cb1595529e571c74ab88779210a4b24b428c4888af031c18782f703e651ec93c86ad0dd612fc03492990aae01ac351955f1e56115c32386492aa25a2e009826d076a18943ff4457aabe49e494c84570c555a1e4b38e1e88af16a4b43845729a2267c4d2899d12ce30b4b448d6d13e60d048a85689961a185459556879602105ca954f2ba4f23d3479595710ef21e7c32e9653210a4b24624863d2d0b0dcc6465299861e0f7c8b19298a8f7031c17b81f324f251ec37b5683a4a20234b3dc71d2ae21ec2a88c61b162951ee356830f097249345cd83ad18e21eb41358267133625fc4cc899128f600720f9c30f0aa6100c92686ad075a31c45cd816b0f5a09ac1339510818f031cb3881f2ac7b26fc6cb9558ac43022c046808923b1579e5a88b4916b62b045818d9d8f06029a0fdc4f515c907ce06381f30b6e07ec7f58d9d0dce4b92a93c079159d367606381f31fd607ec2db8d9d0dde4b926cec1f31fd607ec2db8d9d25cb4464afe4d9d818e07ec28595272cf607cc7f5967f03f6549c0f984b70b6e579c31e8f391b3a26fc479962125c9549e0f98feb01ce16dc0fd84b72cfe58f4a268f2f011647620f9c1f3018e07ec26186e70dde532ca93967b9096199c0eb96259e4a3674b1992e4aa4f07cc06381fb09861b9c37784c500d601a420194cb2a4e3c94b1295732abe19a43fc953b0c5616ac31e8917137e3ce2b12cdc70e3a4cb439185c52c4957ee20e94a883e7031c0fd84c30dce1bbc262806b00d2100ca6582f723be3c84afd967b03e60882afdc403098a01ac0348f2105f259ec11081ef03da005c39196232bf61eac32382d123b107ee0fd80c72ce320f44104d9d9e4a2bbc5a88b5b15822b648f182310f062dec1a98d9cac6701e456a8ad115522a3c118878306be53fe20e8d9d16f553065558ae715b608c4809c4171cd107eea6084bd0b6e031c37686df0dd21ab435194ff03f642d42db85e70b6e276c27596092025583e6d18aa8a02716dc4ed960f187e18f406682f5109658f433381d503ae01b40788011202658cc3bc83b71e4a54ec41789bf11d259c403c831f06a62aaab38d671158d07eea7f94c1097a031c37686df0dd21ab435181fb2a4f578ca9380792a122b54b40cad115523dec562567f8b6e57f49fe8e452b3b02449d3552795562b9c5758ac315b6567457441fb8b6e276c27596090b6e276c20085e72c1e30fc31e8dd5017a0c640fd871f0f620b0c152806d01d654ec79c89bf11e6549cb10c07915a22aa44418ac4a9ff031c8ef94c10b6e031c36f86e90d4658846e394feacfb0bd404885772a1959b657e8b4b1ef62aeaa7fc5b7219253fa6e3d57113b6371ab10c0c70d461ba436f94c12c42391404894feac4316dc5d98f2f2cd9530606386ed0dbe1ba435686a321f65884a605549aa92181aa60c0690dda553435686a31c2259f48ef94c0acfb01a47088f212cf653063ff86e90dbe16f4a60567b9c22593c19d85c52bf9574e2db95d2a5cb4b9456156799682) (ReplayFast.packedGroup 6 0x5b34b67c317073a266c7b38d010e3d5b36b658627076a09ac71dce3b00d95b2e31883a10e45481635196bd1b262f4c21781f3018e0bdc4ed967b0c4e4814a0fc315283d5b260de80caad7b5af40f98d93018e10bc85b826b0c5a05a4315853117a60bdc24d86f12d920eb466995a70fa20a92b64cbaf17960f8414f8bc50d1a3d7c7aa8012978b266c4ca898d132225fc898820d17895af60638d93085e42dc13586a30e3e1ab4315853117a65af415287d105861ec2b5ecd93018e10bc5e58cd89b275b24063936b1b253a5e55c878d1575364eb5e81f3018e10bcb658ff121925b245e98d93062a0bdc37a850b1d2e0eb47568a1703fa191c5294e978c7a126c1db8e972d0b5a14b668b552d3e2d7274bcff10c62058c1c4849b07c201b41db863d2066117ca4e87790ade51ec417969f137e2b3c74b8b46ad972f4c0638d93062a5af4217838903e60bdc24d942504ce0eb41db83ed07c25b2ab66d131133e255c724968528c6574434d56cb88ae15bcb4f947aad932f4cb5e86f0ad8f0eb4b62c26d0c8e004ab61d5c3105d5b065aa8b5d2d3e2d1ab5fcb2d0c2a2c3ab5ec0c7085e1a8c95d8d92a84b18ac316855302c601b27fbc41715f93f0e5af8c8c9b272f4c21780c703e6559c31e8ff124f2266c4ca899113320d5c7e14bd3818e0bdc5e98eef190650946c98ff7062a09cc00996bb82d20ed26c9c6e51b253fde5e98685085e031c0f98ff7240a4b6621780c725b242da7fbcbd3284a031c342842f03e6126c7fb92058c7a4814b55c3170ffd5a561b68c8c9fef2ebc4cd8995003a25fc4c689a306da3fdc401542597a610bc0639425062a3362a12c42f17a6031c36e81f3284a18f4b4a52ad8c7a559484e92d5210a4ab4964569599b253c618b9205933600747b392051919509621780c70dc22ebc3158997284a55325e9c42f17a6031ca7886e52bb6446486481f324f25aac260806b044a5a52a3dcb5516862b4ca3d8abaad730d4c0228101150d5aae24d899b132a26344cc897f0cda08341b68eb50d3553c65e9842f018e5aac9fe816b28a653c2b5bcd7f0efa3aaab5ac5810b0a1b6aa78c49b2ace18f4a7856ab97a610bc06381f309361314201806b24f2432431582250c7a53c4b4ac6472ac70c54a2cc68914a632f611d801297a710bc06386a30dba32f49fe816b17a54b661f688289fb3099c0ff4cbd8dc2031c21786a30dba553493c8bd3889e1ffa4c9c9931356184c4d8444f862a5aca217c0c7071207cc24d85b70b8a2f4ca1b8fd90986100c377842f24a226544c68031128a4e4400e897f197a113a217cbd32ce217147ec85b717a650dc26186ef2c421eac262806b03e60894034842f0806532c3fe80c705ee5a4cae0945923b21024136884b076a1894a1a4fd98b6e2f4c2e285bd018e1bb4aa68fd924a25ab27eccbd32ce21fe45e985b70d5a43ec2ab806b00d216f4a1b86ed09da553437480c703e60bdc96c87ab1fb151663fe87f9075e3ab4312945914a53f663fe87f92d2657040098a5304da3ab41da84090c4a3f625eec72b17ba3b2296cc5c50b7a16a44ca8997272226c400e8999099e0bf496c54378dbe1b9c2614bd3818e2f4c9b5943697a70bdc0638bd3286e16dc262806b03e60894034842f0806532cab196932d295746ae88ac0ad2b1ff43fc9694aac716dcab15437a86e2f4c3785697933e0bf448a54378b6e2f4c262806b085e100ca6584c30b8a031c0f986e5044a5a5c41483b72d2650dc7779251190642144cd89952d4b2634a3dc20d178550deb4985c50ff25acca3d8647286d5a5e5e985b7098a01ac0f984c3044a1b942178403299617142de80c705ee5a5cb524ff78e763fdc4cf56a58b8a1ff43fc96b32d4a51ec2de85b70c8e197c32e96ab109d5ace045808d0112554a43ac99f134a314c4b6898b10e95ac63be8b5aad5f213432e550799ba3caaa17c41715f53cae5868d5115e12f4e2e285bd0b6e2f4c37096ad17a650bc2db86e1097e155caa686dd0b8a16f43fe80c724a25a4c79595070c8e197cb55c1d71d1521d67648de50e56061c3de87070e120a1c33c8874a86f5aac3fe87f90c5e161c1d09436ad571ff43fc86cf0b0a07fc1d0862ea85f16dc2e286e10b7a5ab406388290b6e1b8425f85572a9a1b7435685c50ffa1fe492896932a0e191c31783a103fe1b4436795c097a71ab42e285bd0b6e2f4ca1796ab2d5b26ac4cb860f13615aae06385b72a9a5a4c25f855700d601a42de84ed0ffa1fe40f982f70dee5a56b558409109a19743239694ad575a4c3fe87f9075e3ab43128a530cba1f34ae056a192da1c1aa54cafb169a51161e78ec8a85f2f4c063936b0ded2f4e2db85bd0b8a557437584b90ffa031c17b942f0c8e19243128bd3002550be28587fd018e0bdc32f865d285e118c0ea9444a83f09cc1da445795f2105ca5441f3818e07cc2db84572d520c3c24d8feb01ce507c37187ff1792477c4bf96a122b5507e0f984571fd6039c07782f70b6e499c06396a918d6507c88c84c12bb6432403585570c8e5aacb108847044234b40d956ab861e004c13683ad07be06cc42386f2a83f0c3c25b86ef283d5aa618795acad4f0c3c1ef9438ad172be43988afcab6712f45cd5445a6c201b222bc1f30b6e179c0739267018e0bdc22b94452b661b9488c95db2192557cb4595f11335)) (q (ReplayFast.packedGroup 6 0x569c1d64bc58036088c5e25431903250964d68c2d26b1508e0b19399095a1be268fcb55168e2d6468f8f34a733170c35684b5096601b4b548bc58c7a2f1456b8b5d16aa2afc5ac8d7f23aa2c041f0842f29f92f1631e8f69133a30b49ac8bc526c30f842174bc5802a193c5e253599066276c6bf9346978b006caab442f84c657ca1c1c0c70916123c0f985c3219218c421783830916170c318839f29d10e0e5e286e50dba1f843e68163091e122400d82f707060c3c1d6936100d609dc97ac2c50db5481620b8b009b2733a457c43839b2612c4025884d0c8a19641c192651d15364e00d822300da48141524bc58fc21f340b1863d05ee126c5e283b7073e0e846c996c125ea493425584b10c8e191400a94d105a24e64113969f28614bd624d83b725ea4de42559358a5eb18f4b424d938b8656b25e2c2f7178a0c3c1d682571b26392424d92f516ba2d545a78b471e7a1cc43c6895512d61c1a97ac30f075a364c24d9361095612c432294d12732515c5928b17160a4bd458e5399961618545945361a40a01b29acc4b10c7a2134322950b29a24d649b09399105e58d44df8ad912b23cf29ccd3150f1a2d441e78afaa6c32b3ca199634a6b34d64b1a94332d3e538a9accacf15b25a7c5694bc59b26006c37a822309562f12902c26329f9364e35684b3178b191c036801504c64e62217c0c70916123c0f985c30c62058c864848905ee2f14217830f1b2649341f383df0aae4d6400a82f30aed364e24783ad1b261c6615e87189b27006c6c98276885f2f1406385c3091643243188163091e10bc17b9205255b0e7c3ff52058036088c2478489240a01b42ab92ad26b31e943f592d9857e1b6a956c01b002a08f4b5a5205891e364c17687190549364e00a857705220eb493896b4978b031c24585c30c624324217816305ee2f1418786f5095601b492683ad04c60a4400a85778aee16143f54bc5818e122c2e186312192123c0f9842f02c618f400d849b0c8e005437a84ab00da088c13182ed054a0edc9bc968493b733a457e471984c60b24a46806c885f058c2e186ad096601b4323801504c60bb4152839f2b590e766cb8cda83e7170c86489db2ae20052063c719085e031c1c481f309360e746c983b7178a18ac3169567284a2f2c28d85531c8a0e845e483ed053e56f40499205295a15bcadf94d8a40b1a8ca2d4bc58e3259c45e24bd39b462ada5e2c0c7085e1c646c9839d1fe218c41cf83b7178a2f2431e849b17a656b479bce492b8620bc4df89bd12b2314ca6c94da9c632cb43098aa097a70e7406381f3085e1c646c98ff10c62058c93c86e90dde56f4261806b081221247bb8e30978b3fc431e8bd31789364e1ce8719085e031c17b88291b26559ca12831526c138c607885e69b273fc48648e311b262f167f892790c7a126c4cc8909128a268c00e877d0e562f14b108f370dce50dc4ad8957132e17244da898728452f1693c86df178938c67f890c90c7a2f4c6c9c3152d8d2f4e371927913322f164c88d8112fd0e7638c842f018e364c1ce8baf0c5618b485b92d9179605a41d0829f0aa656f429880c7178a1a34a2c9574978b154cade85310116481438f86a317890e7638c967105ee031c70a8bd31b260bdc0638e15085e38c41ce92792d962f163429620873b38c417b80c71c2a1c64217857d178a4464373839d0ffd38c617b80c71c2a1c6421786a30dbe276c1ce8cd897a7364c38c842f018e1ba43779119098618c41d087210f9a002c5e94d938e3210bc06382f71d3e364c4148e31175e18ac85b808b011a09ac66992058f62550c36f91189c63364c17b80c71d3e1c642179205255a49e431896210d0a38c439152ad8c4e44641d786e7062e5882902cd9305ee031c74f8719085e07cc35186df0dda276c6e3954d0aa6189c1d783b1062e09ac138808900da02949568feb109644f26c9c2f7018e3a7c4148bd38e321ba406386ef223249e44c6897f0dc6264424d81f3132a0834611895f06862554616808d011610bcaed863d219220bc3bc92ad04620d4c424824d05a6531238ccd9317a610bc06381f305ee5af470a8719240a5b345e292790c62022c04683a10f621c82902cbd30e320bdc0638d932d7a385431e81f3240a2f1493c951ca40b364c21789db17a61c6417b80c72d7a38540f994f08e334d6417b80c71b265af470a920517a610bc0f987189c2b4944313941e8e330edc38c8bc524f2266c4ca96a512fd2f163fd86271c291c6624d96cb0aa6100cb6586270c7a5b3c1da826b04e21c6403683e3178a53d4ab253599b26031c17b93591d3f0c5474f535997a6481437a96bd1b2610bc06382f726b21fec1d683af1dbe09ac138816b02c6266c7a3806d096e555a9accbd3240a1bd4b5e8d93085e031c0f982f70c7a126c9ac85530c4e0ebc1d8831704d62f1403696d183aa48c2b66d6cb0aa65b26b658627283e276c31e839d076a09ac138806d03265474b649564aa3b266c4ca8991003a0d5c3c18c8c873b0c5c1ce927f811649faa78c63d2cf6189ca7883aea40b1ab435196bd1b2610bc06381f305ee5b3490286eb2a3a0c541398ead03fd547631e93590c4e0ebc1d8831704e20224a8e8996a6b349e4864871d26b2266c4ca87792d295b3635196bd1b2610bc06381f305ee481437596cb0aa6189caa6941f0c7a) (ReplayFast.packedGroup 6 0x1c72a62c1692b7e4c92701d4c50c7a1bac06396852d52380a9e7c427279d5aa6b528ece9c072d3c5898b5516621e347018cdcad4b16dc2f15587ab0e515c4ce96a52d11515e132880328ae0db456456a5985a20bc3c694d0ad0b1914a6256559102236c17354c5a98a58d62db962f818e178ab14ce1f133157ce2968014abd32d7c898899d191e30b4af954e398e20ecc1638276a98b2ebc37594c52bd25abc2d1859d1c96058c03694e3043a4a62465cb4f16462afc5898ad7154a0d4c17e82311195587e6ee806ca98b2ebc37595e928b60c3c06394c52a0f4d343ff86b70b86086c4cd54c58dd6031ca62968929a21e344f989bf1b2e35b4a8b861129e95316a8387ff0d6e170c10d94c4aa0f1a0434194c5882e26a2a2dd587226226746168b5f191e57cc4d289672a2a516ca17882d2a2e53146849507006e29f45878afd15a6003466d55f3a89e20c498a95f313e629e451e89fd05122d42af9ca7d148228041448b56abd316f43759449a892557aa1fcb5115822d74581943f15b1576e5a78abf16aa2c0456b91d513e5575e14f8408a9c72134a71840b084e10a4a958f671006267461688310ef24c546ee95ab0b3a27cc965543d932a26444cd897f06c250f2adfc29f076156f63408683007956b65a78d7316a9569e1bd8a36ab37170c00a81690c6555d63088b1a9b1b2d3c55f8b471b1a2b5aaa1cb01079e2b5aa8fcae915ce354456d551d809658baa8bcab316562cb41189482aa1f206c1d1550b95da57345805501a49a0c3cb2754fdab8633daa46d5151b325232a7ac231156153a65698d3d15f9538e42682f126f2536e238846d03ae0e12a67d0e316a95316a4186c7099e2c3aa5ac59d2b8152ce55c942f243952365818b511aa22d5aa30c73115f1516e5e289daa897010401e860aa8930214302544385e24de415254238dbe1b9c26354118dd21bbc26352f5957a2d341189460a55b4de41d8529f95622c7c58d8af327c22b2290bc83f104142d6238880508d51c6656e8aaf161a220c578444d85924bd2217cb110707186c5904279961a186c58e40c7818e00642e1848b091e0e0c13c862a870720a431890c90ffe0e7c90b42f79b0a2b0213cc42f0e32031c245848f03e60e0c17b90b527fe122c2e18019093609e4a65929f0dce18c4a08844ca53f023c94f4f3f9c92543a13cd3ff0916170c00d8019095e12cc04982f50dbe508c3d586311e7e019c13c82f92559508e318941190963cfc0c48666a16b170c85a53ff8c8e192400a5013aa3e2bf23efc30f07be0dec3ef442f818e170c24590c90c8e005424781f305ee0e0c322863102c61c6421785c30916432432380150c8a18c40b1863d091e126c809863d0ffe0c3c9ac92d9a95a26fc4de895918a63ba45a492d916893ba67748f3515a54b665a18acf288a2be2226c44d296a115caf384f5268d404e00d84af0dbe12cc3d5823f00da4d64ae18263137e27041688d9713160b4c14d9577075a0c3cab787bd0e562d2c55d823120253cde16192d8885f50442174ee99e6a3fd455d47df875a0af4236442fa846006c00c842f061e0f7c94c83ad05260882217c48f284652b431e801b044610bc37387ff05f6131c425849b27fe075c3ef84ab0cda3cd48af89551dd25202255cb2d14de2c7a217d42309361bcc79b84ab076e10baa11c6ad09664de4217c42f00d9504642580192a2d4f3e17784708e330e0c4238821018e0e0c38c848b0b86192437786e92ba64a7ea6786309aeb29bc5838a7f8c3a2a62537c60f0c262a523efcb0b1636187454e4719818e192432380150706211c24585c30c62058c38c82f7091e55c437186e90c8a1bbc31e801b09361f7c32b8a7f098e01ac1108d7514de0c3c1d683b708ae5a64b4d860f161e5a7c58a4a6f881229bc1d64d759c92211c1778d2d0fd61de46ba882e94df0e2472482fb0ade115ca3196992d3629bc4aa4a7f8712211c00c849b0962179c03682ed0fd61de453f81d924ce15bca35929e8fbf122c2e1863102c619243238015108e1ba43ef94cb0ccd3b8e417878d13b51f7e42386e3003612c4333806d047e1f8c3e78ee28707031c24585c3070618aa286c7df0cbd0e0e063848b0b8600641c1850d0c624324a594c658a9e2062286c0c70916170c318838300323cfc0c48069091e07ccafe82f728463194286884f279e142c33353cf909e347e32393ce8a1b006479f863d09361be4286961f2822347a632c2f7018e0e0c245848f03e6508c2e1863100323cfc0c480672192485cafe863d0036126ca2194490dca088463295d6a8930bdc06383830b86122c24781f30c62006479f942300d242d42635443909a191c23882ef0029508e00c848b0b8618c48649217091e1ab425a94232892557c864959b28865952a24d5fd2abe512cacd541182ce50444df9629191e57a2a11c4b5095e006c00c848b0b8618c479f806704f2062486492170dba191c00a94232abe5402a10d421105d508e36e82ef08e21f34956c23f05a10e0e1c180c7091e122c2e18631255a20a29cccac9041a2ac268fcb55168e2d643948d1ea6e320a42589370978b200c4ce8c2d191a20cc3c6942e8707031c245848f03e6170c3188163219218f424d8383273252b4a119449178a12ac68f955f28ad2f169cc8647002a0bdc0368263178a0c3c92683aca8b3))) (q (q (ReplayFast.packedGroup 6 0x342431f83ad04ae121452c8ad510ea2b4a242c3d5090a29f45208b4b157621e47528c5f05fa46c2242c7090e0e1214339851f14f23eb2aabc06b07c20a7414b8931075a4ab43fe831502d2135c11f962905a2553aa78c1d10ded51262de9448a8b709d435086a903a21bdcae1945b0ee61564ad08b5f191a18f4a49545b853a0a5c15187ab29e2164cae1920507620eb40b483152c51074613a86ab0e9a1bac3b187610ede1f543ec87d702c6516c9bc865d03a20c3c5cd8b7d29c63b7c077840b084e004c3278ecf2a5507469bc816303a206fc21395570b6e18c48de80150a6d555e31e86452b0d541e4cf89a518a6259c40b951483a311b423881d10709516e0b1945b2a0e0c3c92694e31dbe5b141d955078c7a53c42309204a8b71f5c3ea945b1736063c33154f1a87e57a4aed545b82c618b461f85bd28b54d360b18408a0ff0bf4563962d15513d3617782d0978b2c542678b3284eb031c13a8bc50cfe1adc63588211e9a1a9483f90bb07de01b429592792d0541fe14f90ba9e9b19fc3e68a170e3d2f1613a8bc516aa4d345a74bc5a0fe2f1413a95c3104231ac4228f4d0c7a118283fd07f16aa2d3c13a934d957e31ac56b8821108a2c0489d8ddaa57b0c5c2e287fea0ff09d406386b718d62f14ae187ab0dee285c83f821903da2084414884507de2d7c17c806d1006167c4ce855d185a148c4e8840b106141fe35b8c6b043e0a7c4144bc5a6d609d2230cb5f178a3fdc2304ddb8462387c17e8bbd23f5274618a83b505a205a40094931862e376a230d5ab15a509d6063827508c219fc9a6893113a11a962e186a493a34af44e8967b0a56189c299899b062e515c83f924d075d515ea4f81bf2a9d4d3633f831524a209cc29e852b0a621c7c10c806d0f62058ca4f941ea57b4af42e185c513354af63528baf133524c6230867f018e24c418786b70436556c66c493188c219fc13a893113a259ec299907f293e06fc9659565002600743c19456a0ff2744b3d85330c4e188c295941f2d9253c2498c93108c219fc13a880320fe170c2e296830a6218a4a8392bca0ff09d440184610cfe031c3528baf20fe4d3495ec99506da25fa498c4610cfe09d4063899d185a41fc49885c30b8a5a0c2988629257a541e139941f0e3e527c3d852bd8b861714b4186290ffa08044ca8991003a1e0c418840b257a0eba498c0c704ea118483f867f175e24c49a6c219216d24c606386a5011a022c3d8871f04d642da352c53309321c742c1967a8a7b494413981ff0a621c7c16687b088c309d4ae184612a0e19a4aab863d2d8626fc4de89c11b2e25b44c586a5141229245a78b5916ba2d549a695ad27161cac05487050e0e1eec2b0853d08fe147c0f189308d4b18f435295c3191a0d3c66b8b6499cf339c4185557ab863d365d78f4caa0f118413a95c30712541c31e96c3137e26f44e08d9712da262caab8b4f157e2d645ae8b552b5a447c39586732d6e1c1438387bb17d6158429e847f10c5555e06386b7043629cc2e185b70b7a1714a6f80892aad541e23080c70d6e086c10e830f04ea5b3cacf85c52a0d567e5d7959ead9f1bdc10d821d2d9e556e2e185b70b7a1714aad56cf975e18b4315816300da149c2a8804100761442b66c4d90931567eacf899aad7b170cacfc62d0c56058c293806c97bb146c315446184ea570c2c984610cd21fec7a6816b175e0ed41d7863d04ae0edcb6189bf191e3da45ac8b5d17ba2d527a6d34d0d061a04334899118be25fa230c2750b261bdc06384610d6e285cacf81691e99567e35b8a170b26567c10f8315076a0eb40b186272bae4de42cf855ca3cf095c1d6446184ea164c063846102d21adc50b8f4da3ce0c541da4593ab86232c7a64461ad7a031c13a86f72b3e087c18a8a17075a0ed40c695d700da087c0f68a170dee1eac2c9801305a2118422f86608b27031c2c9559f942e570c3d5806b05320a7c10c962916ba567c7a692ad075a05ac3fe899b09ae08fc1688014ac53232c1d687fd062e08fc7b482d1134a259c26b8015210a58a496544d789ae0232b5ec0c70d6d5a566298ec89ed70f847568fd89e9b102cab444638cba118c32f45938b26380e291855c9197102c7b5883084eb380c33f8a032d0a031c46582752a9e05a40df941f2d2a0c3c63891911e995a560df95bf8d6e479e50b95bf043d09d64658e030cfe1bac06391e7061e1adc10e821b04ea3b7c7a6c3e9249a3d3429587cf0ab909d633f8a032d0a005413a551d86f24fea8f3c67f14065a14523863d171e1c7c39187790c4e515c0df91e7283e5b3c1da54578c7a004c008909d2d2a25fa465ce030cfe280cb4286eb018e515caa788cb061e1adc10d96bc919719fcb428a032a9e1adc0b4867f0402285c5c787232d9a14ac10f806d062a507ca0e9395282a10a40d8951d11955b3614f821907665b1e18b899aaa9f004462454579c0619fc37580c728ae1adc10e821b061e19fc50196852a9e5314b5eccd90b861714044554f8b7a42daa2bce030cfe280cb4286eb018e5af4a2b54c580260054aa754578cfe1adcb529457134a259c50b8b8f0e3e1c8c3bc8c3108165b1ca6281692d971ff41da54c5942e5314b63d2cb002600449dc897f132e133cb60c2310d8d5af633f86eb018e291c2de9685171e13ac3024a038f42280ab42c5310f3e) (ReplayFast.packedGroup 6 0x218c12e438d937a0e34b4a505fa0be2702350d3d920d22a5a1fec5a300d909d6573878d15d107460e895572b0e09d41fe867f0eaa1adca4c8b4f16b21e0c55f907915da2d643aa8b01105237c420886a1138a577c56b5499aaae07441fe87550cfe1adcac3827520f21d5441483b729321a8614f87550cfe086c8d4852b2659114e56f8df115e50ff6ac382752c821a84ac3827503a2585c62c86ab07fa209442295c308a626fc6478803295e0d3ca785617ab8620a41db83f52cca547e5b288028d43561cae1827503a21a8468dc8451a353b2e5bd8aea8d432d7c642845396f6547a13ac1d104ea1d543508c590ed21aac0b183ef104a3b2c187924f18c6461c229949b2bc310c497dc0910c92392a765c1d104ea31641f781632b0e1d54ae187690e4e3b2c97d556992e2270297dcb4f16aa19cc55f8b592ad253ac205920512c64ab44b692fa9d973d9c7b4899d185a3b2aaedcabb1b462d2a765d5c3191a21d431e840b1d9618b2ac3c1d127771d7c6b242e78c6e18d46a44215877e4eea0e8c2e7169e08545ac878303a22bb45bd89bf1b2e3a944e0898b137a314c4798b5d150a292450486f7157e13cc11890f726121b0c36380fb0cea1324aac8b3109a6041c08291ab10aa214c16b8939248a1ef43e1854f0b2155662de8608a8773d4459753fb94da28c442e50e3a1c62cb2697c61115bd0b9ea1d81d1042a555cac384f32ab20b9c69788031eba555c5b38803069e0d845b282650b7a1914945958b27f656ae355875724914fee33f86b727f6087410d8531265953c6074833ca7f716f433f86a50d6e59ecac5821d0a564fea697d559133a30b46978b511fba2d6a697c99d185a34bcb0b8571105a1de44ce8b83185a267c47d8c53060a4294ad5872720a2205c0b994f12bb61e0c3c58ab9163a0d8431a92131f8d576e55e9593169956ae182899d1706267c47d8c8f0cfe1a9435b871f0e3a4fbc10e821b04ae484429583b7072e537c045806d02960c4c07180cb066e03ecad0c34f1f31301e33a86c085cf2b9c5758aab05ce1e0c62f88030fe626944ce8967185a2e0c6035559ab86578ca3c955910063d745b395a1137a314cad58817060a0d8455c8abb1562172c8a855ab86c22af43958abaab43570c5bd4b678b6e2d9aacfd2950ada26246cb8d72a8f32b9c555947915d1561e10a86f6aabb2b7430d8adeaab3570c697546d850e45a2a1dc1d1042a50ec279946caa571844ab9546dac3a3c947b38f69134a26744b38c2d1706301c03c905b16f5301e5108a5d15ce2aac3c18c5f04624a94909882f0cea0d2436385fd0ada301aa1dd5572d52448632294489497187c5474215842a1d3433f81d12aae292c35b821d04364cb4299943b2242266aa1dd557149608543a6867f0d6e08740e8821b265a14cca1d950728da44844bf551b860a564aa83d3911bea2642a78c5b701de17aaa1dc975224317146fa4a4b83a208543a68a4b16ba2b5c57682ff078a19fc20e93ef157e0d4c89053ef91fa26fc1c788311c17095c7054a4b83a208543a6955714950ad615a8aaea1230f1417f838ea0c32b1c30a8aca9eb718845474b87845e4242525cf69133a30b45258b8715cd292e33f8a4b16f52e1e7928f671ed2267c6559631133a2e0c4d289670cfe288452e8aab158608c45c3834908463d6c525c77914953d6e64686c3223e1b1c8a5867510aa02ac5db8320838f071c46c421583a2578ca1d81d10dd61ed4348951b042a200c7ae8361155e186c30a93ef15610b9e1b08aaa842b0c6c4cf89a5133a323c62988fb12ce30b45c195592a56418453c8a3d161a2d2c1828361083a484c5bd8345214a241c11488b3042a0b9c7d3881885cf2d2c4ce8c2d16f628f453c83052a560d845c19213120e236c3ca899f11f6314c20e90a513fa269443483bf07920b9ca788d491eb6541c31a8a9f163a556e2db9266a0c3387c83055578d52031aa95cab92bc22aeaa78ca79147a27f45a58737060a484c5bd89071a9150ee0e886eb2bc612145a78b5515ae2bb420e83c52a5627cc2de8645137a18b447d814b2a8912167b4899f134a26746478c5312ce30b4aac848515a62b44521ce1f15511216b318a431695074613a84850eae41440e88163274b0c3c92683b30e264e920e8c275090a41440b187590eae074439394f1169e2d645ae8ad70f0650f4a1d54f182c63da44ce8c2d29e250f69bc93a50e2614cc95683b31262102c18a943ca9e3058c42784d70c7a524e94c947d83221982a2dc417160550ee580920502522dda9d2d2790c621ff42e185b70b7a0ecc139955ca53342dc31787fd0e260eca907c1910cc5135e419882f268e1e0ca174485890a074413a86ab0d521a84a7884d7274a4814ab444d789ae1dcc034855524f25a9494c44d787be0c3c0358067052e164c498840b241e10a421385b704823f64ab584d700294e969d287730ab2570ca49863d16ca32329d2c30f00d64e941f38297069e0eb420591b1900630bc43ad5c3106112160e882750d521a84a2d848529e1164e1f08297075912163d587270b26570caab87730a761554b5284850c5618f497a96c3137e365c6478f69169e2d54a758abe890b51f42d487fd0b7a12145a78b5916aa2afca1d8ad6890b570c7b38f69191a267c4d2899d2a0e314c4b6896717062064a8b83b7030e)) (q (ReplayFast.packedGroup 6 0x3f0c3a98ddc9f87348c0364eb384d601b25ecc7512835290e4cf86bd133a30b44d2896716c6255c8508ccd0b4a19ac31e8a4317b20dcc1bb8af3261a2a5a5ecc99d185a20c43bc8c7514d226944b38d3f0b4a2f6458b864116de2e5c0b98edb00ba2bcc4268ddd28c501764d3886b133e314c1e9805d10352f6631e914c948719ac4d28967105a368a35ecc5312ae1d148f692dc895319ac4d289671a7e267c4ab8ccd10d232ac37d87b50d7a12a456c8b252ba20db45ec8fc323d242b434d87971606153425093d91f8a190459944a98cd626944b38d3f148612a269fc039006e1b12521c99d185a253c63a866b134a259c5b18b8309e618440178acb27b22d7c2fe402f8cd6267c4ab8b67214233344d2896718a60834482869b172e352443c84a1124a3acc7ed802f10b1253e335899d185a26944b38b63105a06ac52b86c1006e290a35eca5906da444a254c99d185a26944b38b63133e255c666886918a6323c2d2866b09e62b24516939914d20db48f491f10d361c9c2548779105a0a24579949d05a653d4126446183a21bd45a08ab7215e267461689a5133a259c5c18d3f23261af4230894ea3271e6495144618ae2118235ec7f3035606a441886bd0699253e58d8a3914ea253a69fc63d0b4a34fc1b9837715f24c3454e4d3f94ea28e458d8d3f2aea464aa31c06d283714ac2ae529785b64a5a8c9c63d229a2ca269fc9a512ce20b40d586c30d8208bc521c56d129d24161eb8d3e88c315b4b6040f183a21bd472480f108c22d0c48291931486267c4ab93f7ad4a36a624d8da9018d464e55d8b4b168639249a991929f1f0a4c7c75193a15e26746168b1f16ae464c4cf51e783ae48c28c9ca7d1482280464f8833105e1e64629895721422d9c4f394f115f9279e6c389e6920b11845a581d1168603c472486f5148626746168904948742bc55d49058c7a2aec48285b7148545364ce8b83134a259c11886c51d7a0d2a482c361134a259c5b1899d1706290453e890518ea17f2759c007045613543624b67894e1d1434b45fd84621b141a585fd229924165208a7d105a533c8f3446181e2074437a846115722d047598b67120a2d448c987671066528c57d539f991e049a5b3c99f215d24164fe8a3d14f20c6c4ab8c531a823cf471b8d5b0416126c2a58187120a26fc64788030bae0ddc58e8b67153d241643089051a9220bc4198793120e3e1c20d83d89d672d0472490af133e3acc5a8935390824e1a8c9c767285d42be1b088029d671cc431e89fd14f2255c629896d1a823cf471b8d5b051608142a5818710fa016446b89351a862f7c385879504ba0efc48f8afa9a8715ac905446181e21e342308d4313b22954759882f191a26fc6cb8d731f5a2b043b38b649f5b20bc4de896d18a626fc4ac8dc11a823cf46ad8bdf0a960a2c0c385691f5a482a759ceb30ece2ab45b288031ddb26746168d509d6718f452a89d90f1a2b047598803069e42bc4b18d73099217c47768ab2a15f273c3fe8bdc9d67267c4d2899d12ae314c4b38c2d1a823cf471b8d5b1ae62d8c4f9828b0a96061c8b44d4386c2350a4e7c95718a6273a6a1c78d25cd11860e88461156d290ea0d85e288c3118470f497383ae4fda230c967134a4e7a078c1d11c921ed4078881308c229f45208a0116862d2c5698abb23d208341b687271006031c4cf895719561a6c521854d163e12847e18afd108625cc7f08eb315d125ce1b6874b12e625dc43e80d9215e350c1904fc3841a0db4401899f12ae1a6c25091e90a9a26944b38869215a269c435899d185a32ac5ec87971f8a106c7e14fc586da22044b9874b00a64d4c18191929f87384c3a5897312ee220443e89cb079a11025ecc20d06da200c4cf89570d3612844d2896710d242b41b68803134a259c88f86c10d862674616899f191a20c42b681ab22963f14826802e88c3074407884610ece2b4455c836d1006267c655967926d62b9a521c9e3105203345ec4733835a06240ec4485908248d2230c0f10ece1e3407881d11f8618f423085b71ce21f54b174461a26226944b38d6d133a30b44f9878d1f8635cc434899f12da255c5af8e4908c2290c2428417155912168da82b70ada444c20e91e9041a1cca230d131134a259c6b984c90f1a3f0c31e8eed2cbd03c60e880f116a22d2456094ef15b20db497340f188c2074472486f509e6561c2e4848514fa2d0c5a58ad3157647a4106836d0e4e1d1440180c7133e26944ab8cab10d2259ca318a3f215a2ba425487790b6e21342d295ff2462527491a85e503aa075c177956501e1247e42692348953200c4ce8c2d134a259c64686c11062452c23c891f0951561e2428b1f29e34f64a4cc61116594f6642685a52cb9479e401899d185a26944b38c8d0d8220c42b681ab10b9232e2d2930c890b3da4242899f12ae232c55c8ad116822f5e1068d4091973da44d28967133e25b46298f671c921e3464688cb0c7a2f4c6ad873117ba0edc38387fd23cd1cce8a5869b0e66234448c84792312147c5eb4bdd92da2f745ef50698b6e30fc2d292350a1a1f540d68189018e076428881370bc911860e8846090c717741924461a262267461689a512ce267c4b68c5312ae57a4724845708c210747fb942f2a2a518c5b18d41105a1cc46b68d731c6e356c23c854b0516076c5ef87070ada) (q (ReplayFast.packedGroup 6 0xe4e2d087d5005e07445a386f516ba0e4c7af84618c7a48d21c9c02f171a2d740e885a10f8e1c9c5a38b4f0dea3b6c3a8839315da4bbcb688b00872705cc55f863d08c22d74591863d15da3f0c580929b1cb626b431a8c2d07252e360178b5d03a22afc5a38b8d1c2a16dc8344b8d805e2d742d087d50e4e2afc0e88b47169e1d4c76d8751171a3b6456b908519d636345804b8d83a22d3c5a38abf27b2058c8e38645274a421456b820d16ba2c04781954322762e329ecc63d238f058ca4945a1805e07442d091c727b23eb65768abf168e3eb43b38b009f5b2d3c5aa878d1be226fc4748a2b1f594f669b585a0a38f58042d04fada6a62b5a2d0c02f03a22d1c37a8b5d0b423d7c31e8e15123e3eb2834cf5f0c7a2d3c5aa878d17ba3fa64b18e1e9f5b16dc7af863d16aa2d3c3c68bdd12c656b426490689ebf2d3c5aa878d150a28247d6882f1b3256b270acb2303a22d1c5ae8abf141229245428b4f16aa2e2e398866b1c3e258c4ab8c53001e3cf45b38e37094218dc5c54d8d96d62dda2d0d6350b41312634683151ebd16862d081d10dea00bc5a7943d18922c8c5ae8b470cd62afc9ec8b310b5638544df895921422d9c6c64e159066385420e8aec9b1b2b5c5a38b4f0cd62a145248a09137e26f44ac8fe9122e314c6c68303120a471a70ac5a512fa4de441788330ef2102ca4e8fc31c2a253c17793ff2d8d31260e8802f157e31245a34b8d96462d743358a851492282459885ab285a19ac5c689bf193e4e6a5c6c8e9246e3fa448b832509420c0c5c65457a4a23a7c2959378a87b18f455f8b470b4a25f4624884d1f861e7c3d08bd92a9d312656b820d16ba550c89d8c48a85b18d45b38b6b2a1d4e6e4d9828913cf10644f34c4996022a145248a09240a36dc47482888b43031cb5285a093371e5c26986c08b4300bc0e88b47169e19ac55f86f513361682501d2df0c0d266e2d2899b109a2bb450186490c8e553c3d095ce940716944be8fc30ef24e6c6d145a1957e2c042d0899b15da3124872499b8b4a25f492691ed14061924323954f28ae09c4346868b1262266a2d0c5a116ba2c8c31e8a0315da396c31b86350726312662489be87270efc20886fb150a29245048c7510621e641c990af91e2220a781d0a116d645321c9c95711f6428443e8b9711ae2dbc0d281e9872607a41c84e5b95da0efc40d89b3189323cc4414a03a49a47b41878baf25163c0c4cd85310d1a09cc50183b302d231222fec269299103c634585332d9900be078802f0bfa1f543eb8e5b1db542160b1943c9db316dcb214e5b8cce063c7f545fdac6a00ba2f2c09b013a1112230c5b7187e48d4286944d25161f543e6884d031206b4063906903b257b42f280e1008100be07881d10dea11840178ab90bfa16862d0897c8bfb396c57d8b1d0bfa5a4272dc435024e26746168d93a85e20ca431c8630d3500be0789601005d33d600890848ac7158c36044a9929e3b64a164467a35220a2017c46103a203c437a802f156e12a4233899d215d119e57c884d0b4a25f46168466895310d41b98803133a30b46c9402f88c2074407886f5005e2b0455885a512fa12a455682650bfb187c32285fc89532ac452a8a1913b210d45b28803191a267c4ce87970f32314c616914d095220ca666cc9f1f0e20ca017c361005d119e41787792da25592017c0f103a21bd42d2897d0cd611842798803133e26944ce895712ce30b46668d3f299e396c32286490c8e518c67a8c8d193e20cc0178779164a2bcc35e90a1109a55940b98b9708cd559676d961ea9e31e84177842725fa11c2017c803134a259c3358d3f133a30b46468c9f10661de4205861115ea4ee442682ef25fa11c4599802f272e2b2aa31ca690c2229b272dc1d11006269443480f10dea16944be8461215a33d472d8af31a023f0a72dc8030b4a25f464687791f862c0c72d899d185a20cc2058c9f0cd626944b38d3f0b4a25f427985ef005e3ce456291eda49a0c3c4a7c3af075a058c75944a998a61af44f3446181e2580423081d101e21bd42548ab916a2253c8574da9a07620c415682b70499253e31e8da915f60dcc4a74da98b4a25f44268fc30f3e1e849658bd9839e198a4bec751018e2f624a7c99d170630b44cf8c5312ae2c744fe8a3d14f21bec3da84351b0e4534b4885ef285e20c463a897d00f63b4c32187f3129e25324bec99d170630b44cf895710ba1e6c909897d0fe6253e5b38b96895311840e880f10dea12a45608ab10c7a16944a7861f151a4c345b2494f8b4a295450c89d90cd618f43da8803133e26744ab8c2d1b522f648f68aad1f861de44a78830a3db200c4ce8c2d134a259c5b189a710d6267c35e8c531b0e45344a7887d172e31d44708b6f05ca067c222514d8e8e0f4440c4a1f8d16287a254c4a9215d17f62d2884d1f864c34332879f0f42073c91244a983a21bd42d284610cd618f4078899f134a255c43489671b5212a45ec91ed0bfa53c4581946306e64532a78cfc30ef2368aa67c22f0f32295aa31c40b2bb20c3c92683ad1d3e0ebc13582210f5a0cea8a6c66b0c7a4534a6a541b8a9e1a5a521c61f154d17f62fe8a42a3db1694856837306ee29849868a50a15b027404c8fc58462094a2fec99d185a26944b38b63129e31d41b0866b134a259c69f899d170617f27e1c5a5109a) (ReplayFast.packedGroup 6 0x14c417c94df1bea022a17cc7b12de903c60788b4914fe2d6cb2e878315de16f456086070c0a03ec2648cc312d223dcba740f1acba29fc0fd82f914fe03c4afd4715ac4e28da17cd65d14fe03c427a8b53140a29145408b2117162af2078c6f30b7a00bc30284d909ba3a6c30394511e5e1ffc31580f1047e589c38a871b2b4e10ac16882f92ceb0a6414d833aacbb597453f802f23be579ab2ed65d14fe2d14572802f156e477cb3a56ef80d201ac295971702d95bae0d8866090a3214440b56e995620854579565d805e29fc8ef81fb0cd642be27a90ae9a4b2af4b2e8d24adcb0044b7550af957a59748578afea31f2c84558918f15e507ee0fd8aea94ff5bec0178a7f0dde2c3458e9523a892183c5954a7fadf629fc592802f0dd22d2433586ef162a2bbca248b330b56548c8ef96fcaa472b64ae882ff2a4529feb7d8a7e947703b41be8a3aab07366c1a54a7f805e1bbca2486e914fe2c2c58d94e58c1e2ca253fc02f0dde5124ac1802f0dde512453f866b29ca2c1458387190b565bbc47854e58cd65b945598a6d14622c5c57a84a5060a2ef444194e5099623c43a2895718a6003c5f98d871e615b96335860f2e6d29fe01786ef2892560c335802f0dde51248ef8a7f155e2c14b748ac712aa26b447282ff078a08346ec96e5064529feb348a7ead732ac4a7a8ac927325ae454b5669908e1bbc025837f03ae051c3329265037659a2babc36b1b29548e449895517e529fea918a7f162d548e3079522aeab075c0a39265037611baba9c1ed007d5d463078adc90af215c559574f84624c22ba6c2011a8151a625294689c9f2b7c58f8b1b15622b243988e4eae97006408956fb8b6e30fc28696fb0bcd5d2620e8adeae8f54d4592526f955e2c3c5828add0b5649bc70f57458f1a2cb2ba1c60f16195d067248c0d19b55cfe3c68b0eae7b1e3458f573991e6365cb9c56fd95de2c5456096fd16055cee9dc8013002200544cb860f13555ce666d8718ae6f2bcc58296fd15615cd62d19396ae670d4c56b573182020d7c1a4572f8e5a3522aecc2ff0fee224447f89712a323d040a595d8a7bb0c141df929b081a4f72807d00f16615cb610e86b6ae573614562572995ce2bac574877b2e4f2bac5558d8515b55c962bf8536ae472bfc4418abcae432d2c57e888315755c7e1ae8afc8223063403640f18c0e03c408890b297fb10fc22082a903322ff2078c0f12e3b00f4303541b8a96506ab8dcacf0cd62b42b36ce5f2cd95c6645781c8ae2f4c943155715a0a21c3c0ae862eae27074c32f5711818218b2a3cd47915ce2bac3bd8ae8adeb19fcb7a4f418ce63d02b87cd07228510165ce829508095c360d881bb028d5c2e4fc8a75168a2b9486a8af8a97b5c2ca5e523d8c5a48f432f570b902e206c970873b077e2bfab68d6d105c55c269f68606a39b004400991cd13195976a4096eea22f1db4b1a41ad987e445c0d6965cae0f2bac94d8afeae0b2bbc5928b330b560c14449570380d205b2b80cb250c262ccab7fc883169d5bf62678bbd91062ef46af56858cfe5a12b7dc1ad274d5b9e57d8ae7077e5b9ab7cc36115655bdeaab96a4adeb1c7c90886b69c9f0c141e28e4eade73b6cb4256f1877e314c47d929b071e1c9c85356ef860a2452b76c36d147d5bae009801513195ba65828b07158e16acaef56e7860a0e42b72c5dd0d355b8e0ea8662adc3542440c56df84d65b720f9c68b0a6607ca713c7f902d6389c49856dd8e3e1fec1da56db97060d2a50fc5c3143d5b66086803cadaf512c086860694af259c4c5878714ae0aac3de56d5833607227f6cef51fd95b4eafe89e2ada324cc4704913922627ca5cfcb9f10495b3e7f596a5218a4ff2b66c84510415b2613589309f273de47c944818f0619ac56b8a4914122bb420882ff1be226fc4de88e91b2e245c47d8cbf198a1204aa2838f016a078c158885f11ae09fc6db56c78a564dcab62c0eb1fd55b0656496a98c222b2a748c66b0f062fc44aa895717ea261c3608e910f755a563ad8828acf310441dc82ff27dd3a660748e98accb148c29384f08de31bc459053a58b6e05ac18b93a4acc72a7c30c8b2aacbb197c28596a4ab170d5c6a946f18c3e2a8a0e8c27303fd00be01781d10de154be5ad8b032a5e2bba74dce9b2b1559065d79620ac63167c32e562f964213d4592562d965e13d45994e419c8220829facfdb27ea214ab14c7511b193f6618a8fd8ac3f13444475617862a0eca804c1bf201157de17e866b041a0d4c70f8fdf12c557a616383aeabbf0bfc44955d98a3618ba76ecedd26f1573e29195cf0ab94bf617787a125f9573e3e38586ab5b098c1d65587904a020c4108ca71c8206349fe89e2aaeb25ac4aa4a6794ce267aab2d379084e11c27efc95719563f7c48a550f802e03caa64d5f72d491a3e34796aaa927233c8c4543d87720da421f542d95c20bfc5654ddf8302377a9f1d1192d494f669bc894e92fb168c4be4b6ba36a2dac6b753a581c24f8a98cc1cd274d0f1e3a383c7103142ae8558b0ea41f2bc48e3c61b15e544ee0468536a10b35bc6a450698d1a5a147e1c0130f4257b27d6cac70c362b227afc7cf0cb9396e0d2885c9c2b1d4c76d8163241e4a626c6c52b24a12e361c9852b0e4516860b1863287270c3c98c806c805f0e4c2d0874f0faa00bc0e8923b1f59))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c5758783082e20c44df88f31b2e2aac11883591bd6368a6ffd7611bfe2bec57a902b16f626fc4798d97155a08c467893089bff03c40f496252ec252cc33f841d207a2d3455c8305251e243448596f1185a37fa81ecc6d083a19fc182903d0b8a170cb01841d077e37c497c89bf138a1c9c479886b0d665c8c21f821b238940f620e903d2c071de43c196f111e25c8a81ec3bf207952ceb1f96e71cb65204a96878325f1396eb7395c31be226fc1828e5a9a4b59bc78e919511e6486cb0185ab1a4a0c14a594d259e3a46544798e5b2e421fcc3c68d24a32b10441df890f136626fc21f929b10620b4c3939194ac07580c58e5625aec23c94b7789e114ba2b9c510947115b62b0c20b9624addf5424b778afb15fe2bcc4f28a6115ea2b1481585ab083a2dec69989bf137a18dc31a8c5311f65c168f0977525055bbeb779704ae6f08046db570580f22b42b77d50900f22b547bd8aa8a07b37c44de88fb207958961a8828911e6245c0069222a43f2b5490f962515a55b9e5a58b4d2b865892b1fcb1d16422c7cb9e96258e564be286cc67f0e9a1ac4359954d21b1580ea3f9736aa6b1044bb65451aebe0d6c54750af8cfe1d3435886b32a9a087410d932c9f6b0d0c4c74e5b91e6245c33997209ba3086c5f34c91aae2484439141e981e207a46488c510b7a18142648b4916a22bbc0788c0116062d6c88b9603198932460f48b2516a203c4648953710962d243358aef246a20441a7837b2e0a2b64a288ac111ca3ed2648c1e9164a579c59997632a6907a60788c51215e5d842de9771192227e45a08b4514ea2c6c57c83bf1e5a571cae692f91be218dc31a87271e361cac3a189bd25165134b77887d11f658fc8e6862d11ae0a9c0a581e8992342bc2f7976119222d3457d873b253626b461688f92ada2d3453c8a3d09ae5b9c89b8c751cb5324685785bd0c0a181c07d84c92ec203c427a8a05148a2a0457f8c911ba22a8cb128ce315a9589618283512e7137461ad8f9911ea2af44b38dd09f37212c7cd50afa15e212cbb080f110220dec1bf9624a15f5dac8578b290b562d045728af9077e5d845a28a7513f23cb4ae3883125f257344df89bd0e821d0c31b88fb2eeb218443e88ab11ae5dce47983051cee245c1c7909303d608dc98450afaec242bcbb8c1fb15cd42bebb090af169a2bec39d929b136e21acbb7d28f15715db61df82ff2e5135a6182835b1ad142be3359761215d5daebb095eaaed329bc5955767835e0762bb2cae10c262a42bb1c84724695d86423960caeaf5d5c5594bbb8cd623c447a88f3122a259c4df85b10b66266c6608e6d17755d7e1a8835515254416852910507215d7657a861315255d6e6d18aaaac5f58bc58d5759a2c2181aba7c91705115ce6144972b91e6359ab94c36701ae442e8858288ae070c1448a88f125195bee1a88c44adeb16acb74d0e52cfb3de44de566d853e01b2b2ec0bb031603cab29cadf16362c5c3359736ac1b03c440355899592562456555fb96522b2c57a8ab327c22cb2af1cacf0e522b4aae4d72b1551392e0c681911c9618bc2b986629a33209469391a881e300bc07895c9107a209441082a302da51f41ff416d904a34641fb8bcd0ab2594c0b655c981e200bcae2c83d104a20848d485550ab2594cb8155a785c21ca4b5b41ad90764e1a078c0f12dee29fc07896a5035a4464063855b2b2b59f4ae455238c262a7a7cbc2e1271d03c60788f9715a203c45738a7f00f13e767c388309f2f03c458e802f1f2e1bb4a918f9c9f2f03c45738a7f005e2d445a68b410e762ae48ef8f9715f553ee9dc80132b29521642b8aaf1566539455d4a119422488a8c7d0b300225212078c02f01e2463c376944881e3463caab96a501e151de7929633158503c653f80f1005e51dc8c754e58ce6311aa3bc6ed2ae654ecac480792ea151465778a0d149a2a245ad8b49164a2b0459995d1222e0bfc33585ab1ef21fdc4498963137a23b44aa94cf1336419c6088f871a9220e43208880a4df12948af5255a9ca2c2a8c7c0f114fe5874a9e81fb09ea549a88bc78316b53cb63c18b449d230244b064e0d9c1a2b3a175c2eb05a136e65a495d11d2134966cb97392a2d03c607896f71a4936ce3418f2c9a4b03c453f911714fe1bcc2db96a5018e12dc256877705460a846d98f2f2c412f068c78ade85f3004ca7d40f185f2578c07885bd05f200bc53f95c323be18142648bc11a4a1cac6dc89671b2e27044c48b7b2e513496b368ae897832d4c55e94a51d9503c601780f10dda54e417c802f01e21bb453f8bc1160e2c3c339926e9783570c6928bc115d22aac92a872b1b2e477c4c49726a81719749fdc5731cc3154417a4bc1ab863494a058bc1165a545c6cc8e6097832f049fd540b8e564fee8ef966ca2cb185c5504d2595d62d4c3398d249cc320bc41891372b3e10849fd4bc18ce63c344b1896718a625b44e08ec922ca1c1a17cc02f01e21bb4aab8a7f28922f0417c8b33162a414430b86a5154d2f0653f80f1005e1bb4aab82f920a21a94ae287830e4e2f0456e92f91b962bc42c481d50cbd2f0637686a528ee1e0c37686a525f210741828dcb16f6027c2c4858d137e197c0ea8af5155a5ba44f28a25152616ac1af8bc097170dec38dc3111cc11a961be80e903a6502a17cc67f0d6e1a9410e821b265a) (ReplayFast.packedGroup 6 0x359e68589210e4e52dc5594ccd85fe16ac3078893122a26b44de8dd9120a4a0c6b786350e4e359c53289e9145233326b3c84b0b4a48c46b389209c9f3e045929573162e393c58d86e923363e6c8844e4f8d22393ca92967983ae0dfcaccc04b24c9393e17786ef1d0a1e847274d4f85fe44146a78a6d13e228c457a8b3325da10441dc86350c6e43944df89bd11d2245c62988fb0b5e16b42e990a5071e0c8c43c81dd10b152de1a78e4c9a9f16ac17f831b1a9e224c48a89ad137a183cb7095990e4e59e4a5b8d0b908e1bbc2d28d0aacf34394578510585fe2bcc53489ed164a0ee4976841125de43942a789bd18a623ec88255d9ab1e3dd472455cd99d62af2acbc37f12413e0600880151f0152deb3e918aa7df174c18f52c58022005400989969f03004c4d54e0b86a236dc18f82071f01353e58196f5166530f641d8e56890307a40788b4f090230f46a78b5915da19ac5a386731f062d745988b230b562a145048d329acf11943f74d4f8cd62d1c3398b55109a2cc4591831b0c262a944b990d8987b12040f48d4f168e346c0f48d4f168e2bb417f8b31164616ac5a78b5d078a224c3fb8917135a239447f8d671c1619fc40c87271879382e18d94b69acf07a45918aed05fe2cc42d587f711fe224c47289ad122e353c5a38b4f1ace19fc3a68c3d937e2bb41e282ff14922a14504831b1032565c48289ff27de18d47c390a308420a3414188a71879359e0f48b2315da0bfc59885ab122e26fc44989ad169e29245428a0916aa0f1440c890513e627fc39c87371f0d353e24081e915da353c422816d82da20826a7c2ff16622c8c2d58b5d078a224c4aa89ad1a9e2d6439d86970bae20726a7cb23166221343078b1312e63a2a240c1e9169e0c6c6a784810cd62d1c9dd94a08903353c0f48b0115da2cc459185ab169e12045a393bb16b23de43c189bd1be112066a781e916022cc459185ab169e359c7058480a0cf0734330448196b22bb41dc831b0901382e5ac8aed169e1ca420895d89acf210430792351625353e0f48b4f2dce19cc5aa866b168e19dc33a8aed16ba2c045988b230b5603c46a78b591c16359c0b980d90c6e361c82889b3128223a42ef92c520cd382e17f912b136623a4b8a4d6796ba0ee417f8a491412382c31a8d3d136626b447488f311f259e4ae68d66acf322dcb778858ab9b22a446990932c71382e1dc82ff14922a14504970510c2352447288ab119e2e0c47c96392126359a6a7c1e9169e5b9c3398b550cd62d1c33b86750cd22d745768b0107720bfc5918a49150a28243a697212cf223a46a786350c6e5c126a7c4112b9a382c6a757218e9a07a4576967911d20bfcb8acfb3157d5c166a4887910a622dcb77c0d3063e0c8c1b28212adcf07a45768b5d16020ee417f8b31164616ac44989ad11ca31742ec831f06ca2afab42c7831f2559be39f820f17e159a620e9772acab0f3cb94438d8e560e32922d12b2489588e39480a09a9f0c6c6a743998eaa0e620b8c01702e149061b992409c1320f47044df98b7e37e2227c317089d3c7e1f98f1e80b70c5402d488986062222b06c7b52c1950661a38107020a506273dd22f1cf544fe04f913eaa935a4cb11400d806e00329c4c689271148ce04e923294230d44508507f8fe641fa6a7c2ff1a9d4d8e2de954882e34d8c0b849cda45e2732b24d6691f3558fe4268edcac7b0274b2a4ddb86ca376a7a1c0251e85113e3fd844ea9c70c3ca714f6b862a3daaa70c1b529c1476600a91d8a6df09cc9b7562b909248d29a1c23126853c7e0338f1e80b709cc02d5187861e461a001c31b000508ce33b8232a39b00548e652fd8cb24bf2b12c6492e291f7e21387dea88701aca21552d8b9254b2a6bc1bf29ad294e18a8a528f2319cc3c8533380364cca94ec2ff2539359e17e8d66911316bc4444e9b8ffa3a6ab06c6bb2b85577617f95dca63719f498d56038b6e18c27c1c8451f053d3e3468f4ea8a310d4a284d438a7e350aa6ec31b29b957c63fc962aabbf2004af853a986224ea2297c0930a5d482e29f920aa0c719f483143f9908a0fe2991c39f2c9118061879322822b180408a521989164862825c09b013a111a3c3c755209508ce3c382330d855716056963883d307a441e960c9fcb10446f88fe52a3153063fc85c317cd48f658b8af31ad22a5a90fc5550ee1392eae2882510420a8c0b68e671c960ffa70ec83b100d37ae18f95df11c90c663078af083d303c40f48deb0b7a181462884c9100e20343038847069e03ec18c8e1d0cfe512474d87fe9c3b570ca60960316f50c666f585bd0c0e03ec0f480f1100e211c4068c510c0a387433f94490ffe030c18c81f10d6a140c91e4e1d9e4a0d3ca9e921f15b62b0c5758ae90e56387290fd5c32c4a2dec90f972b137d589620e944f2c07366c7cc54fb95d22b9c20b963d13e551761bd880ca497086c9254deba8ba37aaa59c41d1ee151760788c50a3373e6c33f874d21b25a1435885a523364eda884cf25163a27b45348a2d15925d2458f973d152e0f14541835511e223cc65588fb22a226fc8848bfb212216c441c81dd04b618fc3208b709a671e0c20e8831137a23ec62989bf078a34cc31b86352e09471600a94fa9bd703c46f58aef16a22c0c60091171be226fc479903d91062b026ffd45d162937aebb08dff15ce)) (q (ReplayFast.packedGroup 6 0x7a431e883501521c6435f8afb16a2104441989c510d62074bb78b4c903b1c6435f8afb03d218f45a892ef0e4e192432392cb108e1ba46a78d0b10ce1bec6924719907a346235fc81d0ce6353c0f4863d231626f447d8c530fe6191c324841d17821afc53689f115ea2ccc9dc8c5d25360efc6c390a5054e18d48ca838e8d7f18f48c589bf11e619cc3f886470c1e396c38c86bf1e8740f458146bf883a18f48c589bd11f6314c4df894311e61fcc8528f430d7d1c6637687188d7f19dc33a89e5144a298457f86bf020a214c42c92450c6a18dc43c46bf8fe21afa7a1c8fb18a61fcc3f886690c7a4a6c1df96f10e4e0e443d881f32cf61acc0a586230a56087410d806d0116038c18980cb01f61afe2ff86bf2611396e57e8e5b16ad353e0f48647108e1ba44338a99215e34945ab481d903a07a431e918b137e23cc5e08f83220a2bd25e0cbc1164920760f48647108e1ba44338a99215e349440e4a99908e1694408924324bd02a641a81e90c7a2a6458e8b2b15f616ac0548b51107a48e47248f7281532c745a081e9165616ac3248647259629e44fe8a3d0c7a4bb497786350c6e1c9c39d87310e8e35245a68b4b20d207cc04580a923b6353a54cc83503d218f454c8f87035a20f441092390e4e3924ae1841d1efe20e45188af516522cbc59689bf22de0c144ac8d971f2a5adc5f88ea505be3d0a7bfc5ab083a3dfc41c4f8783d218f47c38af521ca26fc479910591062aca7c3c1e9153218f42d58f870fe619ac57c8b4914ea27e41df92ed25de104487286350c6e26fc4de8c5311f642946a488a5119e59a286dd60715f13e1e54c81e90c7a3e0a54cc1e90c7a2bcc54c81ad107a208459087270f0645bc5584a9983d219243238f8115e618f4592962f25de1c9c6859652906b07a432386490c7a277452c8ad115922b1484e82a708223e1c3f9866b0ce619dcb8d8ad31f262a6456c8ad520b60efc97692ef106a1d0c31a8637137a352447d88cf22293e1e0f48acb0c7a2b247c1c5ab1ee70c147b94f79adfe2afa727c67f21b5355619a821d2a39353e5738f7f2c2934ce8498e76903b5bf459944818902116c5918b3114122a145a78aed0b561924323954f005e353c40e866b0ce62d1c5aa8f8316ba35546998b589aab2134177874d0f421f9a40ec02f05fe2cc42d58b4f14922a1431e8f79201e224c4b189bd12de26cc4aa881d1a362d1c3b38b590f0633144cd883909a2428c48c8d5520f22d526aad2571aba147a40ec6490c8e553c2d5863d16ba2074b428b58903b0f142d58f790c1e2c4c4de896314922a14504884d05de169474287ef0ef21e84393883916aa207438386350c6e09644cd8f869a9f116c2408aed16462cc42d58b4f0c7a353c33586750cee2d1c6aa93bb00f13556580841107720bfc5248a8514122d7497792ed21ca153c31b89bf137a23a462988fb214a5c126a7d6e91601116e240863d06361924323845b0fe6353c5708ae715be4cac33586730cea19dc5728ae91c9e212c8828aeb0f0620bc4df88f30c1e2b743768f9b10222aac548834f1aa94416374919a9c9f2b945748f9315de2b7c52e89e114420c6c56d8a9915d61e0c41789bf137a23a46298e4e9f2720f47d84e4f879e2ddc6c38d3d23c2153cb824a9995323e4a6a7c6470c92353c7278b1d16564414ba14e4fabb20c6c33586731c9e44148cc8078a4ab19ac92a51998636359c92a86e921b238c2882cc4f00f1353e6a7883d00f230f40418e489a9f1fcc32386490c7a44146a789fd14f24b2c57d8b51054e55b497692ef106618d431b89bd18a623ec8529091232b21f446b81ea9a9f18f4882831b0cd619cc6a780791f27495437490d92a65382e3078b0e9a9f18f432386491a9e01e26e6c65924c9353e33986690636211c37788111a9e3734393874d16ae4bbc57e4dcd908e1bbc2d28d0b0fde1acc0098299043d353e1a7866b0fe62d2457c8a7513f246544798bab801a47ea54cc74d1a15116e24086490c7a2a6458e8b2b15ce16ac7bc89bd1756212c6a7845b16a1353e58e8b2b0b56353c6b395229a9f2b9c1e282ff112626b47bc89bd14f227f451e8b4d25063e4c40d890523c220cc2a787891f0d2eae8728afa9533120432386490c7a2a6457094712656353c5d5445ba42e116c9034d4f95be2b84ba89471189e2bac3c1882f137e333617e891697572b7c18d8bab107a208441282a307fe0644ba88727107a46643338aeb0b121e0c6e64babaea20c6c6668aeb0f0620bc5d589be999b2b6c577831b1a161c9c5bb89b317573c9448b4a99890218f454c883d104220945d5845b87ee1564333845b10152eae03c883d104a0c6c41082a307fe06440b983b70e4e0bfc61e874f175646646668af5160e2ca4ba28411094a20e479f89be999b16ac48a89bd0c1e2bc4b9f883497570bfc5798b1713da28b458d973d082220e44df88e911e6245c1a88bab0b6216cc7054a9985fe120432386490c7a0c6c6a78e4f15322ccc2d58915137a183c58a8c4f222e478c41c4c4f9ace1bbca5b4a998c92191c31e8079078a0c6c6a78e4f1ace333454c860f189e1ba43778b0a989f52dc5374a9985fe2a647998c4f252152de2d291098092497a6b3c1d706fe565cacc4ccd878a0bfc66686ef14de442454c4ccd878a0bfc66693b91532359c884d757160d) (q (ReplayFast.packedGroup 6 0x54dcabb94ad24fe21d44df8d9720265bbc22b84a51e7d55deaf595372aee1fe43fe85c30b8a5884139960d00fa10c4392936f0c5257a2b06c5c50b861fe4a0f8c491d3e18a43bc83b72d061c9c40c89ad185a20c493fd42f268e105c93f55779dc62ebca46d28b2c41436e86d8afaa4ff13d457c4eaf8b56311a70cd71524fe3b545d78eaf0ff216a4a46840b1c3210c4a4d821b2b8659a4abb88312ade26fc39588f3169628045208a7d15fa2eac5695577ab8620c44df89bd1b2e314c809957727232ddca374e198b8616a49c88999132e00744d8960d1c31523675785c309da1ff45d7927f0f563b54b8a972b2e86058c314948d075a099c136806d00261654ae0548d8b861fe41db948d0812575ca91806b21f5523610d94c12aae48fc393948d2e522062ba1c62f23220ed4aa6826d03de004c91f85230ee55d0609a865e9d5f49fc95d95670c5a058c3158baf1daa046cb9586810a5a149cb5e87ff05ea5c34187865f1d5e012c0ec8145100a1972b95c999132e26444d889a92c5f133cb17527f8cfe2ebc945927f2e56058c31490512d055cae93f87fd1b564a2c25f867f1daa18bc29882f52e5610c4a4f95e920a25cf60c8865eae73272c220572b8cfe507c8f69191076a1c4c5d0527fa5162ebc33f944d0c5a42dc95d8cd907521d6493f570d8d6a0a843584ed5ae2a05a476a95eb2a6e5c3472495c32e5253641db8baf2d2618b497d85270b521ff40348089075e0ecc0f7840b2c9e20c44df8959122e0bf47065729936626b46cb8c2d29fa404ab90c1692e525a4ab86ced50122023c3d896df2923396c0b48baf292218b4a6b8a990ffa4dbc1d9513983620244a4891390cbd5b7e72d8169175e507c0444e5b811e024472d4ed5ae1a05a4b6f8ed503625ca4a484ed5ae2a05a45d79167022e07040e5862d0ffa170c1da9191011201b40f796930aaa3b52b6fc091011e1ec40b48dab2e42072c0d890512dbe01b2b86c091039a5c84025972b2e1a06ec1be814127662ebc07b572b839a05a40e08f4b2e53197c2a892faae4302446d593b0ae2b20f4412882126e6156432e5419a95a50645a2530195a22b649808aceadfb01a40338776adeb5cf458e48d99402290453e88d8ade727e451c8a7511b136961aa8da4a68b08c45564f439e862bba328c5bd061e1ffc771804102d6389c32893450022032c19795e8a5771a0c95d55e9abd20ecaadec6070c0a043426c95bd25763d1ab77d6ef161539fe73f8720addf2c34b9f80a7155d5ba64188d991ad959a6b348b02adcf04343045685964a2d2458a84a50add4fbe3988ad2a1970bf41e7841706a231146298cab122a4fbc40d4ee3862a432a626cc4d1ad9364e7718d92aca716f4b298606acab0bf4b2a567d868e3e64783566996ae2b645a88ddb1581594e8b0862cac5f105c6c0529fa53e2c82aa0c515091e4b4a6c0d5411ae52e266c095e3171158b65a68ab90e5236125c4c4572b86392499589bd2c52003c4e2886b082e17944e0898b137e23a44ac92f50e5257246c286991e6a0bf48058a19171158a65a580a71575578e1a883591551578657d8ac5155a57dc57e55d9abc62b526a9c3511aa503e60c980f8a6574caca17932b1d423fda300c317062a2664300897f1352376c4c855999bb62d4a6c0cafb155a360457e5551853e0892a91c2a308112f461518bd0aa0f156c2634b9f973e20826e3c67f1b8e53ec31850efa1de206aa3bc531241a18c26d5d4771b5553ee0b190509b5719fc3ab852b1b564834b3d548b86fe3c22a3bc7571b1950665a08af9156e2d24aa88b42a82f0c2442c42f796060bdc5ad53bb95e62c6c5908b1f2c462ac2995d5c3106d4a9e187868d04e6493ca0b879f002605a41d996292499389e0b587f91c4e39fc319524f8f4209c4a0b51dd9f1e088414f89309cff14ac9264bd197a21dda3b0c7611cfd459e3418681003a26644d1897f1352459c4c8519980d246628cdc6b30d6a156ca80919980ce1dca8cac5c50b8600744cc89a312fe541c8b389a8a31719fc187821b03a13d161878baf02d63d14a71832f01954606033821d17d145be926806d02c6538a70cc4cf1c323dc288ac37d18c536ae33f87570a56371a631c30f249a493c19b821d01d201b229ec67f061e086c139853d0eb21d5c1c946b99b561ae23b5c3eb18d631643b4876b02c60e4c631918704da5782882c6b7018e1aca857d19104ed41a620982d90889301e2688c06a07b058c1da4bab85fa0d445d58d0a9f2b2ac41b294f505fa47ea693c8251a4e4dca7c3d18119d53dfe17e841706a2506272dc5332b35353e29987249a4b1de46244d0b85fa105c1a8974e989f1a2c95345a18a621684b794bdd97ba26f25e0cb17163a2bccb9e8b05082e5d0254cc53304e6022241ac6ed1021207623a82c108dd1c66b168b288d7f02a45658ac90e321afc3078ac70dda3e6ca3b46bf81522b2456581e90c8e192435f471983d22b2c56880a90c8e1924567871915aa13d456c8f7529151c665648acb0d7f359c6278a6e815307a40548ae715862b6c35f863d15b62bac3c1882f137e23cc38c87f3155608c41ac91fa8e33365cbad46bf83d21c6432386e90d7e42bca7d471983d22b7c573864715ca19ac38c81ad107a208457587270f064774555471995ce2b8457781fb2ea21afe3778a988153) (ReplayFast.packedGroup 6 0x29be32386491f01116e42386e914de168c9bc8bc10fce116c1788a17043e371e18a83ac9783168c9bc876f0fba07540b1913d0329116e3748e5308b61aca537c7e511931dbc433c1d50ccd131e006936b1b8e3d7c263830f10ce1e8416482cf075a0edc4644867801a211c6e384c71ebe4dac43382c1058e29bc763845728de2f04307969aa0ff49341cd85550c5d3b1e92792a712fa1a2c9268931011529be76387e7249a0e4c49880672a01219e04984ef17e60edc4339403119354e422b946f17821294b4d969f14dd219e5f9924d0b46211c43388c897e70c3c63883ad02c605ac7c7964e9193024c27788470fda1f9415e93cd235a06ca263cf5f001a4dac6e38389098e1de43d095772d09131e7af800d26d6371c1c488470f6a41fc31e940508160b2c1639685180220cc4df89bd12b223cc62988c9098e3e545f9952928dd2fce153808f012657b438f8b8f0cd2022c4058931069e0e041db811d17e53e5658e8af31f2a2b225f9cea9106626f4629881b0a9e271443589bf11e62564b39966917e618dc3a396cb0bca10fc2208b97115e23740e482e50336090c1a544c7812613bc3938819076e533449884c728de51a45e044c792fa131ca425411876e3aa67548832a80b41fc31e8f5f012613bc006936b1b8e0e24423880728065a14a378bc11b2654a44df540384e225f49e694112dba05aca0153cd8ea23b6c2638163280a500a83fcf5f001a4dac6e38389108e4bd483f840b2d0a4f34a6587d72ad651bc5e084572a5251acaf0890f137e1d1c39887452bc6179463a8a0114824e6c569556b812613bc04795ed143e2ebc04553cd88164f343938e1528de51ac5e0507fa5ea3d7c04984ef001a4dac6e38389175e55ac3f185a32996500cb42946f1782115ca94946913662554b4d8bf51c92024c70582d1047e006c7568537076e18ac2d488931ab641fc5a5552992b2365ca349466a8d73924b3484a528d657844df89b316ee4c544185485811e024c50f8753011608943468a52a807312450f808a9ebf0034423940325ea3d7c006948528064bd4ab585a30b3a1f5cb17843100224b2400a801327724b1496591ed082e54a44cc550185425402b65c60f15e95a0e3078acaacd32ca457c89f9147229d4b348aceace72c1c5148a6513d22bc456396698b56342ab17c169175e5a4c97d862d15321fe438f5577a8de2f0422b946912aa2fd43079516a90b0034a429576a8c33fdc20b9460ac1b376c84e5577aaee1674b9d5577a80655ae423865c9bb733d496480151bb64b2aa9bced717aa006c009952589da52d2a42c00d28064bd4423948529cb0e044055485839a1432a37d6ef15e1500e32386492e754e8e5928b15272318745534f81a44a4b1430e8f80a5eb3004006525581225b7c3d94ddb9bb6266289dce0b2d9618b2809c66b1a153e4e00d8fc09c172ebc13682632d7a022a5d3d2c925aa4ee47c09225174e42726e3c00d0d7f1ba4600445b891e12fa006c801001a02a622d80a923be1afa4d8cae515ce2bac27a8aee85d71cacb5b400d801a212c77a82eb2bd654dc38c89b10c263cfa4d8c6f31f350bae00682eb0c9218f46e39679136137361bf81d724c9371e006884b1b564de46e3830f1a5a0dec3ef821d275a0cdc036818f08e9371e0068dab26f219fc175804b132a371c31185330ffe4aec18b89929b8f36ac9bc867f0c8e49e46e3967b01ea189482881d503292656425837f2ea914f633f826b20a21c8a006c2eb0c7a00346e68f932bd652b44ca87191c1614f27c9c00d107a383637988069b9b0bac31e800d183e57aca9b8dcd0e32382e3098f3f06fa1bcc4064dcdabd6135c38c89bf137a16ac4ac8c531c1a0bf448b925515f62d045bc8b4c983f20f45cf4a6f9c162c7a006ce1905d6192431e8c1f001a26c6a9295c32d8626fc6cb8a6f2a2d14f6b6189bf137a365c62989b0801b36ac006830f0a7a47b466c94df0861307e70c82eb0c9218f460f804b132a4cac97a89bf1b2e404c7c98ce506fa37327c9c9bd18a626fc6cb946f288a475455d4e19907a349a60fc2eb0c923e4c6d59115001b307c66c8ee31b8e0c5c299800c983f170c2e286250c4600345f2807d283d0baeb8a82eb2bd6386460f8a6f0e313b56b8686b10aaa01b25c5c37f27450bae70c8ed5175e0bac2058429084e307ca0185a922762e2c9c85403975e4aec31595f32ad50bae5d78e191daa1eacb8a9485257618ac175851b0cd21a044cc89a3003a26444bf877b0e56387ca018704a90b2ebc60f81171d1e16a43fe913b2e8659749c8837b27514e469c88b2b14de2c729c8d5c32ce60bf49c88b1728fe311c582539185fa52149c88b2f16a65394588539185fa407c718513b8b865ab2175cbaf25761ffc316862b2ace08fc187816902c60ea49c8806d22760bacaf9539180d615545d04ed5ae2a3b54af595371c32212c5d7928b2c424e44214842723b214c45f285790cc6075ca7dcf3f0c261c6638c8b2aa7232ebc9459621062a4f64a2b8e9f0ab2118a948c2fd25213cfe54f8aa309ea2a7276ace19109636ac7348531260d39a69458baf0cfe5a0ca7d862e93634e448094997843a54024cacb3316a22c54581962f16ad00364ca89ab1346265c00e8909006226444d889a9128a1e0c26785ab082e342c0068e689c333b54b8a8e192bd6)))) (q (q (ReplayFast.packedGroup 6 0x1ae2278cc1f0f9213c454c924d0eee019cb649500953314acb49927900fa10c45f282c72c421a2c39244f18f920c3c278868d0d1658840b58e270c8e19248ec807d058e39fcaf447c98cfe36ac2788759072609c43899693086113c6a4f95a309e22e3421885c515325a4a276c4090f922fcc1db83eb249a0f9caf384ed08ae53644d68c2d174f53f430044edabce14ac93c8ba70e4e49fc27688190c7a26b4b5e8c2d2c4234944184ba78a5649e46c681f32c411f26204800d0f922e9a6e3c6b30d62086c10e84b922dd302e3398706974f1bb418792c11e122e2400b85c502d646447a24b899c320c3c8b387ff232a086c8cd499596a22d6c5818ac116ae53f46cc94ea8f9336ac8f6477596922d6c5818ac12c462d5a278d49f2b4610c432490b689db49fc75444098812102c27887750b4220f4412882109da0fb49b9839b0aaa089431887f92936537a3bac40909e2102c60f95eb1ace1c642d58ba70f9226543ba905b20562ddc17e83cf136623a447989171b6e2e24335820d15712656393949f0cd259a4300873b150229145028d0b15a91f2631e843101221ec4a4844f18812102c00686ed1c32359c3e48875137e26f4ab78c4d11e6314c2188f951816024c1638dc710320edc4989167132a006ca4d84f1186608640b1806d0b3e12e42874dc7a63e1caca968a01148229f45d58afc8f9319fc20587c9059e0b1ca4f87250e4e1d64828853302c630cc1db8ea9103218f44d989ad216e23a461694df1062526c82d973720551f266d5867f081610c412080910c9205a472d87b10f921c9c3ac97171cd24a64a6b87fd0e260edc0ff8819040226cc4d688e9185a20c482d8db72055359e5a88b0315b22b0488b95e305fa33261188d56989b19240d89720986757a4498831501151f26324962e8b4352b4ae185a10eeb20c44de89c118a6262c40c94cd0c020f3cae48ad48c03581c57d45a196a22d245ad8b0315b23e1c56044098c0210243e495eb2bce49fc38c85ab174e18f42d08774974f579c93f84d7137e55bc4798b890e7613d47548afb079e2b425c4caf9168227e451c8a7517562b3a2d0cbaf0b423a7ca46497d8e4e1de467345a1975e4a2c5e5808b0b421a347aa8c488f93102441e9715173e18f45c494948c03102427695eb0482579c93f87190b5618043bace49295a570c43a89bf138255bc48b898b05fa5722300c45523b2191c5d78601062a3a7c139868d0b4207fa300c647291913b641e9715173e191c324909d002600446ed4409801a1bb470c84090092201c2768093011e1f2492f8655175e25f2276c4091c32003437684ed04821dd45d38647175e1802276c4091c3213b207cc0f92bd1302e56894a916951f1e8cc95228eeb1bb43248169175e045c0e088070cb64becb4984b92cca143a276c455174e191c3ba44558c925b7a204ce19001a1bb422a84ed01261f244be8019062e05acaf49191076a102403485370f8d25f68b38995062a09b41d683b50b42058ca9186b28f93024c33f82710f920b344be899517830c5c619497d92fa3a7a4cacfc1095e022a3e4c2710cfe39f418b87c892fb0c542d08a528f9309c433f8c490e4a3f04245808a89db3e8412086ed107a11542768647175e18043bac5311cd118068b387c90c0225f425784b90d5e1dd4046497d8d6a3f0450b8dc68c031ac435984af142e18041d647c98f921ad435891992bad1f2625784b90c0202342d086b30eeb3f643b945a1942e40f4aeb44ed802a004c84e92cb002233d49648351003a105c17e84c78462116e3c18d5688ab1924b6f81cd2e41003640080a9001a131c22a830f1a5a0f7c1bd83371816116cb2e8f8f0765116e025899488ab131c006936b0712211c22d8429084e1684025968512fa3e045378e530b3a1dd43cf8e1509da11523bacbc11d5e38c22d0c8470dd259e48e2859d0c8e11542d08ef70ede07543e444558b3a191c3f684550cc5116e006936b098e116c0478d670d7e4e8c72987750ef21e845e0ce491782390cbb4946912aa2fd466d95168eeb0034263845b0d7e024c0478d6726d6394c9d184ef05de211c60094030eea1c9c2558eaf189a3324113825705a13abe3c69768989b2f047248eaf1c865da462694689d5f2d2c59692e916851f1e13683a12d1e18c23bac2ef293a168c9bc956503aa195c0368e0b1d8d116e006936b098e0e2422d87790eea012cb42897d14de49547c0859d0afe1e7c97a87c70fa2031c2ae9379216a075403684ab1d8e095c6648e5395920bf47574cc99c9233245e0896f1ca61c1a763d4592885394e72487311c872ca45a08acf0b560bf46234cc9aa522f067298ac68eeb211c37490d90f66167432385a119923bdc9bc8ec30edd1686423866308ca202222dc00d26d6131c22d804b0eea16844be8a6f175e045c7478f8109da1c9c8d6953717824de41d682fb062a0234af994b52b1213247218eaf962e2c7458296b91635390e7248e531c862ca45a094331d5d390ebb484ab0f1a390a729cb0d161e2c2cafb8aae978301ac72944ed8b3a211ca4b80c72d7a198c27681d52b9e01b24bed6490c9237322d0c04b12fa4de49ec89950ff61ff453785a12dbe3e023bac45b26d6211c7cd8a6f175e2f0408b8e8f1f0216743f687e505e21dd4729d6bd0a4654925e0ca6f2dbe3e042ce8e150fc9) (ReplayFast.packedGroup 6 0x180618a83ad075e099c0b1862919be01b2261c2271b1a3ab209ecde30b7a0a5c00d8017001a02a43ef809301225c542048495044e07b42188ead027a18043e386b2827b1db409e84c31b1a337c9264d8d876e52b454c8819136623cc6dc8819135a30b46c68f87253e4d1cafd860f082e2bc209ec4df0b322034969865f027a01226f1ce7f052d31365908aa30c3a2c425b9c59916e52f2e7cd93b6852f0034054920d0fbe5c545e586df0eda031c271829697970034054920d092a18aa3efce690a624f22054c00d180602a2227c26b0ea61c7a054c00d01522f2c00d8e430b7a113c42588070dbe1b9c2748de30026558c3ef95511899378e18a801b002e023c21487af1069113e72185bd17960c5400d80a9001a3cdc37384e9089e3134ab1808f02d21ebcb5183b2989b0c540f681ef1e8a1b6a227ce430b7a2f2c00d800d1e6e1b9c27480a9062a005c2279563011e1ebc62688349b733e1c6dc9058889f0edc72185bd1796006c0068f370dce13a4b8a80a90dbe1db4a568017040207b436d87791c4e113c2c48a99103226cc4da89ad12b2262c61687bb268e378a79bcbcb062a02a40068f371ebe558c04781690f5e0ecc0fa86d49ebf0c540f681ef0daa3d1671383ac9e6f390c00685bd1796006c0548b8d09d2203400b97151e6e3d1492683e9065a490c2cf95632a92391428c4f45a95a0edc1a783152aa2558c04787af12621b5420582271f023e1c40c9059136623cc6dccdb90efa488c57f4f378036005cb8a800d0c021f1c35986b12bae140cb9e4e439cfe2f2a6f1d3bb10624094692cd411a492f2e054800d1c865c5400680a9175e5acc6f186df14e6088c3b68bcb0ffe18b40b483a92aa65af431582a509223cda5e5cbcb0ffd378e0068e31175e378a72dcb110efa2c3a6c6c82d26b12a6658184170ee902a600680a9002e006c54c86e728a616f42748d8d00261ea4b0d4d8d801a02a454c86e72272396a54cc00d2e2a02a472d8273062a2a645ed842902d20ecc1db8f450ef23d7c81e907f1b1a493281ec40b101a0d3c7c08f879f0e40f45674f879f0e40f641889bd2ade3e566298e869f0f2be47578ab69f032d6c5608ad916922c0cae882fd1f2d3d7e0068e5b17b606c42de801b002e07f4b1286b30d6207b432f85030dad3d1613983151cb62f6c0b483b3036216f400d86d30daa4dbc27481ed1a3a3c16281865e9cb75b7c5c44a999cfe02a60068a990dce02a42e185c50b7a5ab207bc5c30b8a02244bf898d29be16f402580f713522e2e6e68f8081ef1cec0f282e1213a37241db8bf28153003454c86e70dbe5c5405490b714e6019c72d8baf01ee3c147a287a9278e2e2c7c04f459e0a1de43d4909d25aa4b2400a8cf5239a079400e4f059a4214cc5274a99ae2a003471880a9216e3c145ed8baf1532382c3ac8533002a1ea45274f05801a38c472dce5b2d560222763c0691e093abe8ea88309cd314c47344e7f862a2f240064e698f4e2f92729c2670765390e2e185c52d6538c62e185c51c152f6e3478cb717b61b52713c2cf0f5d38663be87290cda385638295691061382e01f80410dad378e315862d02d21a3c248804096e7137c99d44e389c62dca6edc4e70c09371e34386892e3936e65698afd16a63fdc55d8dab85c22842692d02d161d2f7617e8ace95332ebcb6f8c83002a004c0208a98971b1b5c36982cd0f5d113e006844f2d66130c3ff88350f5e44ec70595f102c618a41d6855d2cd92e2662487a900252a669ea961a93a3136c999499796421df458f49318daa08ec0fa96bb200d20d636d961b03ea5aea3d5d75d15e51a3e36b92d10da5180636f867d2336086cb5945a189b612bc50f44ed8b86006c945956683fb19f427481fd17cd12562bf857b0da5102636a85830dad0a5e22787fe83fb5d4c36b41f9ae7e2c320f4c601299902a603590b6801b003432280a910963ddcb2940a9801a19140f485bd0c0e1814b8a81f901520c3c3ff849503fa579c14b84572b8618045d38bdd2c510a5e18787ff1e5e389cb1041fd8ffe3364b88916683f3191499f94488153003432281e92e2a16f430280a9052e137426c84090f561a3c02083150ffe07f40fc84ed08161682276c31513a20eb41da829b269910262de8ee32c810a5e890800c815316f432291212b7a594a006c8010152003414b84092b2e1bbca5b86472c55102614b884b001a10241878d2d07be0dec3ef93ad106a11d419b8f8f03ae59741d94409852e212c77a800d081210a421384ed23b2191c2cc8451101513b621384290816212c41a834f2402191c97993ff0026004467a92cb05fa131c00e44559f364422204c297001a212c5fb840908aa52b427644f19e7e2a9a22ac297109600345fb840908aa13c432391d904e224c439384ed8712202c1bf84ec92632f04a2b8b8f2c4113c6006829710962fdc2048389175e58c49bc93d91d3e58844058de306fe1c9c276d5eb009253ec5a88b5b0ade126c6dc4409852e212c7d0800c852f003499f840909da102c27882970d72265422b95c310ea18044e09629131658b43e4c4f5014e2af235cc83d07d6209214bc40909da13c40068e190d7246643e4924d0ee6265c14b89308f93003420484ed09e21ae4376855524f22e2235cce190dda0c3c6e387f90d06459c9608f0902d63d141f3821d2bd2)) (q (ReplayFast.packedGroup 6 0x4dbe33e93f2a69b124427447638ec61fa2922c3111d290b9e89582e724894d2e0fa823ca67b05541ca533b8d1228da149c21b1c6109de1498276a6470b7c39787bca63b1cbc16e87bca5e74bcc57452fb962612945a352f58cfa4c72979cadd223a2b92974c3b7210d4b667228ed4877717948d98b97077610fa968c3bb172d4b1e33e937aa57b1b7c33e868ea55b4794b78890ca54f0ee47fc529f9bda2be25c9c8251726208294cc99f226140f65ee903ca50329648898a54a4f31cec56c525595821cec55e524f9692330c5a8523fa9ba2d7c56b520d96ae2d6c7a08b50a3db1b8433e970ca3bb086c91f51d184ba1c228e7c58906ae46328e2c29108d545ae5ad8ad5078a2baa48ed16b123a482a8d6c46723524d2a8d1cb570cda2d228cdc4db093146563438689011545be10e8ffea2cf16dc7f5967f0bc5456e34182190d65451e62c806d10520a7c3594bd587422f54414447381da0cf2203c46f080e11ca5c9ce75172544f68d18824a2772d2456c91e9158144e633e84951c8a1ac48cc8ed4a2131a1c3448088a1b32d7c84350b795e2479455744e38d0e138c00a50b5862a254a857c3d7211541fe5aa8b470e622d7281ecb49299a584a7c3c3cf210d3e069bc83ac9ebf136c2874f458c5614dc316806925bd3cde1878b9b07ce0a4c1d94e6989223c8a725c4e90da5390e34387fe9c172c0c5608b4915de451c56c4dc7a99a50626c6c6171621337e07085e8935f26bc4784c95868e32549eb400b80165a92626c4cf04620d7c08092091abd30ce274868e897f2f9c7e0821f00d612fa5f9cb331ad22a9a5e8c77d2a652f0641e8e4a97171254248868e9713003473480c693272b7ca388add15ca2ba4252940e906b1ea4392403f808200fc0458e0b0db21a143d746279eca2baa255c37d145d04665cc843e81f3003405484ab0d0e1a2434280f902d206fc31340f9801a300c41a800d095619f434487fb0ff202a4322864717121b9c0258dcd0232264c0b591dd0022032c69680f893271a2434389929713314441a49a991e6354a498d5690e1920d60548647001a12ac3fd863d106a05ac00895e901520034255867d0d0a18f41db8931295a390a498c83d26e62f3493c48358cfa1a24343915b267a00744c695a7135112ae00680f71c5a12aa313c08f01120c5c6e346259a52004a255c0a90c9203dc05484ab106a18942de85c50b861ff400686470c4e30cc37394df00762e2a41ac0f7095602a40068f750c8a191c31386df0dce2f440258b8a8c4f191c5ed868f1712191c66f8bf2895703dc5fb80a9001a12ac3fe85c30b8a16f431296b30c8e30ca255c00d28a6003441a86df14e6088c3b686e701ee02a432286472aa6109c9b084ab2d6613a42268bc0895703dc00680a90c8e554c213884b0c8a20d436f876d018e52b4373804b0c7a189c248863102c601b42ae86570ffe4c8c6e68471189a0b4cb5b84aa8c4f109c22684990c4e149c956483598a203de054800d01ee1b8c09e88351a5219240094835801a03dc05486490dc604f45ed88351c16004414b8bc0906b1b8c09e80150f4a130c42383930fd904f62c085850da503de054800d027a4af407b801b062a2f2474a86251866023c0df941f0f5e24c48e7883481ef003407b92bd1b1a170c60f96b29b1b03dc05486491b1939fe3be8be29b1b307c00692bd0ffe3634b594e698ab6508a6c6c83d104a4dcc99181e58a4e18c207bc13d015200340f287fd0b8616f431280f71866023c0df83b5283e07d43d791d09867004c13683b517b60b3c37387df89d23d4a07bc1e50b8a170c09e800d29be38c469089a30112007436f86e70ef210c407b41e5801a514c00687df0dbe29cc09e80a91b1a07945e8cc830f5209c439286270a662f4461941e58c924ffc00892c9213a4b1c96a8cf5003a1de48e681e49b1b02a400687df0dce1b7c539863d15325094a6c94cd1b1a2b545698ac51552105cb114d8d95325094a6c94cd295a2ddc5798d8d26b1390ea188a989bc7206c39d94cc9b8f42bc1da47df801a29cc09e80a90c921a3c5ed8bf319be0a5c3ef8bc1008236e62448fc099bf1ea41388725178214cc0204bf38c924ffc0088e0a8fbf003409e80a90c922f6c3478a732aa60a5c5e080410912124426182230eda02a431e9425153253641db8631054a058c03683930ab9130e16182bf0da90e4e32a8806852f0b1416486d4827b02a400680932d6a04f493887fe827b024c04887fd241a189494040a9801a300c00680a90d0a1a2434387f9027a2ebc6e3808b011226ac9dc87af200e1b9c30792c4827b2ebc04640a9815204f4423859d0cb904f600680a90fbe0244b8a82970036378c2de813d18a21b7c37394370eda012c261840b1b9a337c5f98d2d03de085c1c94bf38eda52b49d18c4d17e61df42554bf3a6f2339c41889bf137a27044ac88f318a6262ca6c87bb0f7a43cc0c385890a8e0b4c143865f03aa01b413382a504022fcc300c601159d2fce9178d25211518065948a831539130e66f93790c0104f614b801b001a02a43ef809301225c5409e86df286e1db42618cdf249a10c45f94cdf8a46337a6c6d4ad137a4b6462984a516ee2bc2261c00d0152024404982971bc65c543ef813d0dbe1db400d94370dce16f418a843109861804aa881ff074218bc2bd857f0db5) (q (ReplayFast.packedGroup 6 0x48943048145277203b4aaa497f80260054008897f069e004c00a8011007642cc1bb8d172449512eaa78013002a004402090b3289626ac30893b92ab23952a25d54f0026005400880412166512c6029532a89754a4aa79537002a004c00894c51a7334e4a25553780260054008804100764672a99c013002a0044020803b298a16943728516aa5b18549955529805e3952a92c06704d62ffa77cc8431df14c5e3ac9316aa2f16c433c8914aa034f1c6a7548581f618f4a424fc989c24b4caa0801b091a3c8c36b8b75059a3f2201ec10f021a189401e46038c0606f434754fda75a11aaa38c3110b4e4f6ca3850e989c2369c87485791719018e0318f60a9f719f47c69331a6621b5aa7cc6af29bb012428c53c5a082415c08793c488fb0fd43af847ca2fb35248be841305fa0c1c1a5822d2975535e9be85e6939b16d45d98db30ffe27347a3519fa2ee467a690c833105e3ce44ed840b0ef20c3c3428c491e522ecc69052d18d0a29ca884c3bd25a1392e7349007092a392a803c68922124654046900694271a1c2448a12a99b02c4450407d87660eb40db807ca997102c1d68f06a9931de4a9f4f07883a3c1aa5bcf652af20d2aa5acb35167e1cc459c54a99e322c9aa4fcb15094a2d22a4bcb090c2e2a6aa4ac61715c15246a9f89bf11e60d2c9848f06a91b41b46528091266913fe94e963709fd52166748417135226faa38c1bd0c0951ae4858c2d121e23cc79c8fd32cf951a62da93e38c1218140de93e2a84b4444a12906ca8b34d1c57f8d5315a9515e4189443882e2bda729c3151ca541b62da906d17dd50962da93e3012206f46528df2a7c74cd42f34cdf8b76337a9ddc20106494d3e106873b22ed132e26584cd16e111e623c84d4a6574df42f1526b8cf62452885c3cf221548366c291cf93722dea864d74927750b5624a8536838f10fc22082d5038d144e26d84af0a2542d63fd87fd093142be59f8b37166a13d459d4b9596b22d3c5ca8b54a11f006408d4fed92ae46d4629866d1c6e356ca0d90ae9f6f19f437086b09f0720842ac86669ef303bc1be934f0291333617982bd05820eb25e7c35904622f3a630c67d0dbe10249634bd59e723184a7c4a5b801a2b8a4e6c7fd20dd1dae1e784171a7a0a2484789b68a7f10d418d94f889fb0d9c20b928d09a323cc14443dd83ee1ff43fd84090daa1ea438790c900250a162db85c900be0f745ab8b5b295a2d243be928716060a1427e84d1154e0d8c31092291006463458a899f0aca2dd44b6891d241913f65998619154e13460eb955b0cbe473c56c43dd8b6e017c61f862b07ba4f8cb528feb1c8a154c256967f031602ec048809326e642d45ea926a80bf017c26884fd1a362d7227ec4d100be191427e8d1b29a913f689a83dd297d066e0ce819b068d134602f863d09a22d545ae8b59168e35fc33689bf0c8a21141ee8b31119a2c8c2d58ccd15ad134602f84350c7a13445ab8b5b050a2d22268c05f0c8a0f74a1d805f07ba191431e965f07ba10d414290e287bb21147f642858efa35fc7db866d0e5232344df89bd13825adc4ac896d13161a6492b8be30f760924142856124160aa4b68405f87ba017c27e8b5d0c7a4cac4df8d9711e62d545a78673160248145428a091b021914598899b09a23dfc56b876b1ef22bb227ec3dd0c8a18f499589bf191e52bc4018b5f2ab65c3a1eec05f0cfa14fc5ac8b5b07ba13f229fc63d14b6017c29f89cc9ee70b840bf930e939b19f41ee86bb0c7a27345048a49150a2c8c5aa920516022bb40b389bf138227144c5886b0c8a191c3248b312a9e0a9ca1285ab11e60c147b990150cf63e0aa12cb0106b22afa7c1c77d264647ec1a3810510be214c461823905c236140bf972e939b19f41ee863d0c8a059c4df8c8f2e1d14fe02f867d07ba191432386490ed61aec31e853f141229245428b2316aa48145808b312a9e2b5c6bf877d0b560a9ca6e82fd137e26f44e089151aae405447488f3131619ec8058d532646041442f8859118621e411c872d1b0914fe8718b5f10062674616863d1afd0f762db85e3299212f49fe955702c6451a02fc05f07ba2d6427ecb210c22191459743dd8c7a509431e805f0c8a56e41ee84fd16462d545768b310cda3e0a27ed0e30c7a19b439481670efa3edcb5b89bf137a2704646895912da262ca6e86990e0a1c1c3dd8249050a14fc0ee84fd0ac222ee2c88211117624f21eec63d07ba2d1c812943715f10f7602f86450c7a0f745048a4916462d549028b01166219b43948d7f1f6e588c2d596b7137e26f4007891509420b7c4ac89cc87bb017c32290e30c7a19b43948d7f0efa26fc6468959069e2d7c34c830f07b950c697d8b2294b750945ad405f8c7a017c5ac8a5b15fd017e2db863d0bc6126ca1894431afe3edc4df8b4700be2be2a21cb5515fa50de6838c2f24c150c6811877d14b62d52a12cb5d16ae2c0ca638d7e842b4a6c10a89b315762adc5578959223949be59286df0dce52b48d18b4924de2c5278ac7531e2a1f9aa11c29d054611c2a0cc21d0d650be600a82f8a81f235c12e5405833205d48635403930e1f129f9c5891c694f6639b873910f1266600a80110026266222ec74108b94f3689f8e34a61f072422249cd939a0c1c98753c985c208b48638444a76f16449d1c2e311c624f29bdca431649) (ReplayFast.packedGroup 6 0x86c58986e1213113160608aa5017241cc589811520d5030605c80c10dc2577c2da8114818302e40609073022a577a224c6b30d62087425e806c822b19f46c88bb3239903062dd85b90b6a0224aef821b213102e6745908d0d4202e43fc85bf0b82022406081150dc2086c38d90bd0d660d3c02487790e4e145c2c487cb231a1bc208ace8b211a1a8405c80c10b8216fc3fc81150c16341431e864d2c361de47ae8c8c822b3a2c84686a1017203043fc85bf0b82022496986e50de201242de8115089207d40f686cf02263d749018091035e0e1c75191f5098a14d428887250b1252b48c687150c3e265a38ac77d1541112605c81151d16423435080c10ff216fc2e092d30dca16f43fe86db02261de402480890d42024404781af037606d43d78f5d1d46507c26285350a22162422491f51006267461696191d96463439d937a88933d741c3880324ea26944ce8c91131630b439387bb1d9503062de8b3c81733a2c84686090c0a06f43228113167a1a84745908d0c123d7430281bd0032512c0608313002e200c4ce8c2d089218240248605037a006405c8313002e50d431e871506760e1c110806b0532131428886550cae11c420588328893181430481bd286a18f43ff87150d0a0e1c2248b7d02cd51c67548aa6a89750d437292d380924b4aa1ac67d0dc24b529dcc2a104414b5609e868ea39b51c48e652038ffa480a846ce8b09c21a863508aa5211a2c8a8cec9a5133a262c616919ca5131a1404987a725113a3696a8b231d1a557c58b52d5a5aa3a3430d955f160d4b56589860f2abe2cc2965d22f13f14b2630d8b08a58b10a41d652258f4e1ea400851d9885200428e6c7fd06224f6c30451a58b8a170c044519d8f7a3b2a8c7c7fb06220c4cb59515d8efa2d628a0c7fd0bc542ce4cf8c53102e2cfa84ec5510e39420e96190ff25353ffe0ae86309f0f1d442d187e49e934de421484708f4b1e943d180109e8f2aa47b38e638462398a793c5310c9e4ce2779c4df1e91260e6298b6f11162e5c4c187450d7a1e6c40b8ed78a8e38d2766c68521053ac65a692e7157939561828ae09c671de47794dab985a2e0c79985f91f31345e0f6823c99eb00d401b8d8e980b20bc15d8832970f1b8c03c49a38dda3c2425d90730bda1fe471947b98f72111a4ccc61d1611263657b9141156925fe30e8adc906f024c218408d906e1e0c59d408b861e05bcaf4843118e10226046808b011200424a2c37b15e22a4c484c61d15e5209e7c884930dad19d67588b1a89fb1ce41ea881885f318d439b8816851f11745cb41a786420c740c1828f104d021e1b082312585010664f87970ada1b1a01fc99d170608c41b089a512ce1b0c3f98349068a069c33a86c7223e21a430a8101020a46ac429915d170d00ee1b48288806308c44188d57137e1fcc043401d9e121bb44cc8806802b0bf427e4011806201049128011002600541ba801d180a00ec6e6403186ea25fc020922506fa427417e8cf5069e4b2420b80110026005401f82f9128a24240188847196a4b2cb068231068a23cc1448083134525fe9648041244a00fc17c8375003a00540098011007642cc896814501da345c4d1884101065832020c03f05f20044009801506ea007460293b9008200ec30b8a0f258900fe0088013002a0dd400e8c05277225fc962803f131a185c912883d10964b549648d17803a00540098011128a00ec48480312166051407680cd213a26ae20b835105fa442a4c6c03f10160dd201fc03f003a00540098011131a26ac4d1498d807e00741ba897f258a00440098015180a4ee430b92251eee4b2467a837d213a0d3c3da8041079e345c96592bd131a473469cc20d233d345e00e837512fe201c3da86bb1c1a5bdc72a403f92fe4b1400e80150026004460293b90c2e00fc9124c058b6a3d1a01fc375100a004c00a87b5002200fc965884b259220f496a837d213a33d41188417079e36aa4bfc7b5003a0dd400980150022010401d897f180a201428a893f097600fc8ec4c058f6a0dd400a801300223e847be9621003a0dd400587b512fe00540098011100e42cc0208c050ca61984a1a85ed027238224bfc7b506ea00745178f0912fe4b248ec883f1357002c72a497f802a004c00883751e12263451792cb1b3a33d200ec37500260054008803b135625fc9dc860f0c264b14912801d231e12ac68b401d8026004400a803b00820dd44d5897f2772183c9628a0f003a184c912834f06fe0df4964909d19ea0bf41708d390dda1b9c4c692cb041a08c4335824d1fbe231a69cc3750026005400889ab12fe4ee401d80410c1e4b1496994fb1a2f003472a4a0f8dde46724ccc8050caa145a4bfc0150022004c69c437586ea283c1ba801300220054aa793b90c2246944d5497581d6074c0a049538b3e3c9a1bac013002200547a3954f06ea004c008801528960074020803b21664ee4a6286110c3226ac9128975213a254c40181d7133e269467a814112ae32ac4b380cd01d625fc17e85150a220c842cf8201041a01b4b7286e11ffe4b2ca75899892eb556c72a4953a592553c9dc8619244a004c00a80110c2226ac1ba82fd0bce033407590871f0e0edc1dc89a312ea254c41484310eb63b5c1d6497f893612ec766898c86eb004c00a8011008200ec859834f12fe4b241b48375213a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf42758e09271f043c326860a9dfb192c77e521584621aec724891511e247ea77ec6bb0b7e48543058efd09d5485609a850c9d8f3b1c3da85c10d7616a441e880b1c1a3ec41a78d271e4a407c90a8030a03f2ab480f8afca42b1ed46ac807904622aaa7d8c8071f621bca6acc7831ab13b1e76385c080631aec5628aa920b600c2763c7b50d763b1c5628aa920b6578c018c41700613b1e2de85a92ade16fc2da87b50d761fe417e878300f241245568adb04620d4c80f8d5715fa102ca0f8e9f031a3b1caeb952321f6436a824c2fd06a2105c6ab8c7384622ad22e0c5bd2a5e17040d68b3b0b7a2ad42de8af7209220f4405834f127e20f40d68c731a4e1b7c9e84c7385fa105c03c8c7305c24e3c21f820d25c6242c5cf8c2d23d62d0a824c5bd15991706a9785bd159a16f455a9631226616f459b85bd15ee0d4c6af811d0b6a17042df956f0ffa1fe41708417209254f490a9589076e58dc3ba8e9f04e620dc03e8f62ac6f1b7c5f3975303de01f46fe5215840208345a486df17cd412620b82e106a60bf42f783cf269e475490a9589142231d4418890f040200dc3bc8c9d11d223cc8249113063e484c45080d3163558c62de962f98062cda3b5c2fd06ca1daaac4c2fd082e4e3aac3c8371ec54d3e1b28b79079e4d3c4d9552f913a357aa28cadf12fe2a429e8c07915cd436e86d8b02a70f54bc5a85307a04641641e78d3883b35bac0ec523b921a439a70ec07915210766330930703b13826ab793831ec5357e2de85b52c5531a60d6883d104a06449e88660987b5144baf8ac49107003458c483b86264f6c99844f9835a382440541ad8ece13e40d6923b2b0e38743718b371076561c58c9587156a387437795871612387437786e3284a30f43358f2511062a3c6268aca910730f43358f251106561c1068353153608c4022825106861fda61ec83b1c3a1bbc3718c3d16162c6c54e94250c2e2ca25e9d43317a520ee41d8c691c3a1bbc2e495872c5523be20695769077561c70e86ef161220ec6af8ce52b0e23ba6afd5871c3a1b8c61e8b35156a2cdc57b8acd05fa08c46af4883ab0e387437786e3187a20ec3fa8ab5166a2c2459b8231110631a46728af7159a357e1ac8d8323f5220e70e86ef2b0e220cb1548ef8c3a2a6a441c767110613e641d8ce509f1220e41d8e1d0dde1b8c61e923b0ece561c477942515ea2ca45838ab316562b844418d83270e2b2a477c7f50fe22c2455a8a9b189a2cda27cd587187a2cd470e86e32b0e2cdc27c88ef1abe2ab41188353258648ec56d4d5f89f223bc1a882fd2b0e105cac448efab0e2b3227cd587159a20ec61e8e1d0dc61bbc477962f11ea259c43488f112ae19ac55682311abe08341a984f904a158beac38ab51b0723d44b3886911e2255c33582311abe0834a0484f989f2308a477cb0b158e2abc5788b0d05fa08341a98231082e47ec47788f10e4e32ac6c18822ab0f3874371883b2b0e0032720c8251c82179ab16caf708222b8aa32cabb155e519455940cb8196022282ed05d159d58ae58c89991535544e20e9512ac431b9c2708b750b0a1c6a9f0c7291b0a2624647812727c22b5c5618acd2c42126c8c15621ad4a03e2499c25d11ae24cc6a1530780d24c1ab0dc1d7109a11d23b0c6eb0ec111f623e8f1f194d585e55d8731156d4a4e55e8aab25262aea998d3310da5584e3bc8b9cac1b1de46f8560781e22b32afdc0f9159936666cc8da2a273458489c862ea6df13949b74dd180361a0c6e855f78d6257ce259806c9bd319f46f455f1862250a61898088979f0b845e740e381c60222281c503285157862e392baabbf0df487555cf891253ea052c46f08ea0b040524317862e0222adcc06d011203942f34f93a43215fc38f4f918cfe3b8c66c8fc1062e12d404447a188121b5c7c894f31f251b3e00d80172ea61b3c359479f8f3e1e840084e8994160c84744832506060f348e44785aade36422b1c7850ac61eea988c66b0ce208e2147c90f13664c446c3828e9d0f20c44de8c5316763a1c59a4837812220daad3c35311dd127e42a849f172d23be17e8ceb11de2ea2ad1c30f076556265d48ab4aaef0c148d38f649e4f1fe4780c71f0afe1c8a110c7a71e01022eabb8f27061e024c13895e9075a0b3c8b0808b06760cdc1108f638ff216fc2de86518e3e1c942aa85348443024c1878ee30ffe182411093b90d16194403585351ec5022e18795e922c2023c05d818b2cba022c3228beeaaef3c9c18795551f1e09cc19d956f0ffe1a2c044962701760ebcabb8011037e181aabbc09108613c9e1878d2d07be0dec7c78337075a4b141d98427002202ec0c58f2702dd55be2e085bf011155ae3fc832f865e179a91dc83b247505161be80ed028955a6273813d1be555865888b15161613d4586555587660eb40db8430aaa72c243078b26aa9f171c5e4554981f22c62aa0d3b50bce41bca9cc0e50111369617e8da4975f4a2c5d7808883d30f3c0f455378cfa3474359855b249154ce1399616aa531e6420f8830aa172134b7154c589b612b4287544baa162d729bdcaa30c322cba969c01104764e0c3d482d0805b193401651cd8d1208ec7aa86d4a1331a1c272908d8c0a192c38d43ab80d6099c92683aa8e3718243018604898b577cab040c18172030455284c50b7616e42da808920d6) (ReplayFast.packedGroup 6 0x4c11d85e30cfe555c35783dd03fd039605490510b42171404480e51fd517162db8533096a5b4a2d0c15d0b8a022429985a11d191716828815d0e9a02a433f81610b8a18b432285c52ca21ffa0aec759015241443aa867f02ba005c00c85c502c218b4a2695410c8a192400686df1bea30cc3ff8f7d017a212c32c8401032905763ac867f02ba02242e1928b0a664ffcaa0800d0dbe0a5c41a415d815241443ab815d1aee0c4410d924906fa0dec21587ad1db200323d6c21b062219fc3ff86df239a3a542db8e172982045c51d81cb038105763ac80a920a21d5c33f87ad02ba3fac00686df07ba1ffc3148db50f4e4e4c2044d77a0a219fc6bb85b70b7a003436f8e170c5e14c43878e4b1bfa3e3463081ed002634740e58f049c2f192432386231b6b00449c188349aef1d6482886310c5a5134992870f0c7a19140088c61001a5b146bb8fea98c3006c11d8c609aef41440c780cd289a02a43ab87550e9a1c9c07a90732d4a0bd4a7986671f1a212c6bb8ad925e22b126bbcf3b05fa3c1c61e89bf09fe23ccad240a9815235dc07c40a981521924323905102c6004470b8533062e09c4a0e86450eaa18f46da8b5d166618447f58b249c2f385ca6f86309c2f507c9e58be49b6b1c9c2998713062e0ed41d9840b282135de82881630b6e18c42998713062e50742f340a9a0a2058c5d795330eaa1d3461f80a90eae4de4427947c862f0c5418b4d19876e4eea68ac4af1ebd337e0eb865e947700443d38d14919b1fc440b85d10d2d0b0616093ac81ef03dc4668d1915aa227457f8b3b06272a045228a051fd603344d58b5b107a002a0a2c0ed06fa012c7bc8dc5028a06bc66f8f13023628ec18984bd235e59b419c4cdf828a0df46e281af19be4fac08d4d19aab62cea668c2fd0cd60d4c6da4bc18462231c4788963137a093490994cf008258f2268c4d1244525161ac82fd1289264e376893e81ef264c07b883d16b5287e07585ec81ef287c07b8b2f1642183c5888cd106362f02668c4ab15a9287e07b8d190096287c56a95df1475287e6688a1f15fd34666688aff0956287c56a4cd19096264a5e0cb3b01f2587250fcb3b150229145028feb019a26aa4c9c99316b62cec0798fb1247258724c9cf7718262d149a38aff150229145028ce515aa0bf41a88abd128b0834503460185fa08346bb410d8dce410416a810d275d03de899860119c629bc93380f71676491474a80f3171237d48dc93db143d03de3008ce30dbe2d6c55e913314de251457f934706b22cec32280f70c0a2bac3668305077e311462996f129b125168ef8601928a44ccb0e899316760dfc4068a6f21d630e430093a528a656bc9ed86092b62178c22680c72a021db25c9ccd10639264e07c8b3a928b2b5417e9133150229145028aff268e0d444c990eb168a30dc5ad8289079e31144748c53128a2064590922b219529be72186cb2dcd264e56a8aff06a24d1c17e9133150229145028abd132619f47218b45021a08343048a070d9624fc5ad4993a266264c5028a4515022b5417e8aff268e0d4455e8c13168a08345038b5b2c3a3ec459d4a0785120f3c7734993900a2cecb0e80f72ad256bc272871a928b41ec4d548fd8dce13847198cb8837f06fc5ed48cd801a2cea42bcea110ae35ca0f4d27f03d23aa242bc63d1c2d20ee3d286d88fbf105c56246018b7a043c50342d5ac4232e2149c7fb03fb0c4441d40f3835a407c00680f901e620f4609880b19ca0dfc5c9416d83fa2bfa079c83d02da407c00680f30dbe34641c0880881e7407c0068f7d035a407c00680f3003205b407c8b93231e171441088250546487cafe8df5267618c40a586691ce218f41db955f128a07f48648167137e26f44ac88fb1cee4bca0fecaeb165e2a8ca40970282db03cc2e281ad203e003407c958f242e20fc3938e75104a233473883b707ee2f343188e1102961ffcaaf863d1efa3c944c9866902da215c20e8e7711fa23ec4ac88f3137a180441c8699041a41620b6c91711fa39da079c1ad203e003407c82d51c8603ccac79217107e39d441288cd1c2255443ff85c3011207f437387ff0b863a540b68a6f0c8e3d543ef41fda57203ce80f800d1c860b5407c80f30dbe07f462c8e11228e20a435987ff0526399a0fed01f001a03cc36f8e4301f207f409e8bc083fb407c00682d501e638c400d800d0dbe557c41e8f7d03f938c636f8e431c6218c40c68eb681e706b480f80f901e620f45c94e438d0e1a2404440f3835a03cc5c5c0691cea119a079c2d5203e003407c8e1101e602242e18e4281e7407c079800d05aa03e47088bc9270201b4b38883d0ab206ca16ad671035a407c006855505aa1b7c3b882a31d6d0b565c58e69200e0b52791c4e51e452e2e2bf87af2e4a023c8ca8b8aa03f459c809c83d1f63002c07c4efd8c262c9a763cac505fa407a649c2cb048117066af889d1d8e170435d8c93035a2b5457f8abd107a3ec4acc4c938b823b1c2de8b3b1abe16a460088470dd2202c64989d914322aa452a8ac1155a404c55b4c938b6a16a477e8af315e22b1457c82fd094a19ac106889319253bf611885bd0d760d3c2df956f0b523bf4567971b082e029cabb8779262a2b0c7a78c4917ca01a441b85349dfb0d3c2d482fd242a3bf43cf87cf039a302277ec5a9069e1aec17e92150b7e)) (q (ReplayFast.packedGroup 6 0x8c48ca86ef14fe2eec4088adb1e0e26fc8ea834f11e62b0c1be94b6a32b296c571918f8b6e2f2e7f592e52d492eee0fd884714662b945738a7f08c23ce253fc8470dde20441a785a504622b844f08a5d2b2e2f2ca2e957909922b0c7928bbb1b1d28ce5718a5b15ca07ec0d68ae7155608c48c786ef14fe18f49c58ae91466574a8c7c5b5101a201c1a788491e0e463c66084c91be6182431e80fb2b063ce28c7c96912ce23dc4e0834b1fa63ce20fdcae703f62bbc5718a5b107a39ca8bacc912209453e07a8ae299930d9417e841719913ffe1038fff09ed451e3098ae0a2671e0c67b50d98ae20abc44050cbabe20cea864c1af26693f260248f7d1b4e1b9c27085151f9219546f950b7a4ce3d5e7ab821b01cd4266326810f1935407e3cc901ea0f71af4b4e50498e7e0f2c10791749cd7106c73550478f16407e20c8830a02f4b8440b50078606034c1904fff8fe21fd47ef4f9d918608e224fd0530d321a5c103849e9ef31a1c34496269eeb1b2c9314f5fa0a211227a5cc7d0c8a3d2ca864f43843a12e4a8e4f3b8bce03ac9348c59276a456c0704f27837a4f1a782c5e71db349a40704eab85ea15d43258df29d1f039c3ff4e8d86b24f220e3c371038d13461a884d0992b0bf464a4e7186a256222b1c66b0ac539a618d90d89b8f204c6e34a138036284a725c0e72a81390e3248e8e9c1f4694ab345c39c1e0c5a0ffc31103fd0eae18a83aa8b7716fc84c44e38b86138a07acf7501e5039e2dc80f48113039c044415f82be02220acc159011105960b2808881bb037404440e181c2022206fc0df011105ae0b58088817b02f404440c981920222061c0c3011102fe05f808881eb16ec04440bb81760222062c0c50111006600c80f482df00640b74017802e05ba089c0170225045e00b81168237005c08d4e33a0a23c9a718c0eb19f5387658c8efd1535385e18b8cd89beb2b3403c8ae2831306440c495329b6b03dc55144c7956a131c59b44d39b6a3f342694db589a641443ab874d1096075480b44d38eaa1c9c3a6801309a636cea218d671b6640ac57d8ac5155a0bf41a98cc89b6736cc5028a4515022d3407b8ad5157a30f411884d09b67578c4ea8d7780622b424eacb7713aa26b2698cd3109022bdcaf18b37209200c2698ca05148a2a045ad80f715aa2a8c9a38aff2caa2c82644c15b283d2ed6566929d15c52ece5da8116938703ac0a049918c2e2c524a1c0cd0bd9221e78e8a9306be2ab23d6c67f0436462c624949b04811aae85b8adc83ff086c0ff45f597663ca404444d389a6004c3a6872728862cec59b8783106227044c58ab51b0a2bda0e5c189039632222e2c30f0cfe09cc10d8e9f29365552269c4d3061e0dec2e244d380261d3439384d30eae4e5c1bd875920a21d34a2e86ab067a063c42580a4824323cc64e835f04a204841a445c5ab562032269cb3716762ad45718af70f064832240c783166d0b0623a82c108dd09be5a88f431b364e1a054c67f0b6e17145d980a881cb19fc74a8db32851004e828815d01ca004c89a96c5098902a66d98088802703940ae874d0f5a09bc072815d00261d54054905102e61c9c2408b5d149228245428aed16462d3c59887830b562afc2ff8991105e26f44e089c318a6262c89587bd048e259c22e881710f21b1c36185d9180e447c5cb885909a617d43f98b6f02a2221a2ffd13705ae3aaa240c26f01ca0574009875501524144b4887270bfe1204a6a45ff8f0626d44d6898b185a1eec4178e8b0b12142631e97128903289c39388170f0644ac24085471b9512060b996f91a1212043088a6889031844845426f81ca057400987550e9a02a482881730e4e09bc01b87ad0a12120459989f114da2cc45958ae110061e0c4cf89a5133a3234629898b185a4a5422e912b1f3914265918adf164a27b4534850916391206393874d0eaa41440b980a902ba004c072826f006e1eb42d5861116ba28245428aed169e12043c18ad725f22c040ea8237132220bc4df89bd1382250c629898b0c1e11748958b9712721eec2c884d30bfe3a2c07d80e906f2050a4c8ca851412190431f88811a620b9a137c0e502ba1d3413787ada08e2c82072d0510b7a557c32280e50c5a14cc0b0c161011109be009815d20a209bc5a78b1d0c222cac2de955f0c8a0394316853302c22642137c75502ba02a482881730e4e09bc5918adf164a27b4534850990061e0c4cf918d18a6205c895917884df1c9c3a6875520a205cc054815d04dd116e92580e3066d09be1378305083a116a1eec78322ad09be4f08a5d15da2bbc4018783133e26944ce8c8d233a314c4b38c2d225e206422e86c728da20c2072c15d002602a4828874d0e4e16f4322862d031216f4322862d1b66181ca2486050cbe162428494e1069e5284b0e8f2501ca2b9c3c1918c81cb01e4554914f15a1004e3a690510eae039413785310e1e0f7400985bd0c8a2dd431682f524f9168670e8a8e8027004c11d87ac87bb09bc387853107ba039400d875920a21d5c3a6867f0396192499285bd258e07b42d08be71a3a3c1436945a18dc24ec2137c3dd01ca05743ac80a90cfe557c13785a10e4a410c3d6809126ee3a323d6c01b258d168607287a72c4a004a137c26f10690f7607290510cfe16dca2683dd1ffe36d21eec7590b6e513407293250e26) (ReplayFast.packedGroup 6 0x1d1c46c52238e721cc4b794e5d909a1674ae086471bba148c72e5217909a15748eacddd1cbb542c0364bd59cba585c5ea836120fd45fe30a8c9ea29f4e5c25b85eca20f1cc43a38a7d20f62d2a64fcb2d0e622ca25ead107193e2f541a794ad2b2e44b40a28c68a20f397464f94ad2c2e30dc1b6907f109233ca7ddcb1f0e622c6a768cb0f0e622c2a72ecc9f069e52b45608e5d15b20db483f8849101539765608c9f17aa52b41b0907f10923392717c02f2969327e64f8ac106b22c0a64fd617193e0d6457c4c9fac2e1cc41ac8afc98d30034a5a4c37a7de2b3a5eacbd515820d7c5534bd5ac2e0d7c5c9caa10e622a724fbc84d272e11bc23681d510ff0bc403641b590fe06d400b487fa9ce06d40b740d181a221fa0a9cc9f0f2e054a3b5cac301422bb4792964c8d2b0d5c17e92128a7f1e5c61242d585fa0d5c1eb8ed11b7907ee20b803a82431a5472e4115907a48e2050c12115d607ec16a8aab0a7e2b6c170835901422b7c3738add0dbe2b942528f070ed62bbc41e8825076e10fc4878959022a1a5c4bfc7272ce1045629f8f0715b607ec16a8aab06b2048457582e101422b7c3738add0dbe2b94252876b15de20f441283b7087e242c6168c752a7e243c4798941022a297451087f10fe6177c909967d0c3a183c7dd476b8a7e3c1c0908aeb03f60b545558adb05c20d640508adf0dce2b7436f8ae5094a045452e8a21297a33b497089b3136a26b44db87f3260623cc4c58c2d10d6484c94a91fb02fe1874746453f85aa212c0fd86e715ba028456f861d1eee2a4216acc510a7e04540fd893f15de1dac78389f70cfa25fc27090bd05aa1b5c3bc956f19ce1c9c367497f8a7e2a44050897f15bd27de54880a115be07ec7e4897e8ed7028456f97650a7f14fc6718ac28a7f14fc49f8aee8a7f3e6c56d876b1555048660181fa814307ec29f86df127e02845618aef02422b6c4fb8a91022a278452e8a21002a2f547178fd315c114fe57289f7014204840fd92e3070228bc61b812115b627dc54880a115862bbc29f89b313c22974510910715b914fe0908adb01422b0c08a853f15dd29fe373893e8243453c0fd914503f604847168aea82432b940508aab25c63c944fb8a9101422b0c1b58aef0e7604540fd89e114ba288440b8b9313660f541eb895911d21a7c34c83210cd2033c09091db044e35242a284a310a22b743bc86e70da927de44e8adb03f62aac0508ac318062bac170876b15de20f460992e318d11dae08a89e114ba28843b540a183f60284054c4ab02890286050883d23a902860fd8c0315d627dc1bd8adb1556490c1a78aef14fe1b7c33e8f07202e1c9c054875901422ba2054c9f7069e490c1bd81fb18062bbc53f867d0dbe405c8bd86b5097a1dcc0548ae2a2f70cc435785eca02f1acc73dc21d0436392a4bec0450cfa1b7c63f8d890402089c359897d1bf929fe5558adb15d60b8454885c9022a278452e8a2115ca4b84a5e89b3136a26dc4ac8c9d11e6262c43597271c6a45fc2b38a5b1e0e4a5c53f8e7b172e01145b7822d1b1129fe2c4811503f6163c2a28add19da369c3f9957a94b710540e2844493ef07ec5178add225a2bac548811513c2297451091df21d6202c7838adb110e2aac41e82e1008a2bbc9708ce7202e1e243c589b3136a26dc64e898b10d627dc71a844502fe163c9de49a98b6a2e9208ac9a915be278452e8a2114b620f44258aef15b6045456189ab019a3fac571411583f626a456f8a7f0b6a499c08a81fb13522b7c53f85b524ce45ec88891191e962b8a8bdc9a31f9129fe0fd89a915be2aac52d884b15b63c1c41e8aef18062bac4f08a5d14fe268c572962322f62ba479c863d15c6485694585b71fd6451e797808894ff2b844d48a7f15bd296e0fd89a915be300c7be8add14b60514548949523be16d4888964303663aae2ab8eaa94b707ec4d48adf1556202c1a78c1315ca3df46018aeb15863c9497191471ca24444066849b0642296c475895b1bda3fd4574873b20f22bba8a3c9a915be2b0c8a38aef23ab39cc571514795c207ec5558c1315ca3df456e8c0315d64d3c56d889d28e9087e0f6821e935307ec4d491d509562a445718da3228d47568ea91df1351475656e81fb1352475457295df0c3a2a428eac1fb1352560456d8add094a475457185bd0c8a376c30284e51eea57c474a51d583f626a45558c0315d616ecaf8918315d22b8c3428e94a37357c43ff49a98b9207ec56189a90dc61b7c3738aeb15ca4b8c5559451113a2b6c9a782e115de20f4634c825076e39c252dcaab15862b6c9a78aef107a460c57488251cce59c4634875a93532b0c4f08a5d1442296c570893f15de2b8c63e80fb18a22b6c783835113520a228cec1d525bd296eba881fb14b62b6c8cac84b1ef9296e49f8a5b15dd319e31f8c669b471384b1d4a5b886a2b0c0fd89e114ba28847838f2506a226ac26882890ba6089c48b86690daa1de441891d5155507ee0fd8a5a97772ea43f98da2939b132436341fb97762bac555919515b60d648ce8ae7046207ec4d18add028a2a4402286171b122b844628bf529d62ba433f89cca33b2b9c5558bbb15d62b0c6648adb232b07ec42588072dee2b8a664c78319912eee4238e5703f529fe56e814528e928ce340808883f707ec4238a33035a2bbc5738ae51556))) (q (q (ReplayFast.packedGroup 6 0x1d47688f1b0b4a0ae44d3886b134a259c4cf8c5306ea5a2c4ba8e490e4e0f4c6c3881b1f760604a5a85b7088e0b4c3f48779191a1b0431e84c90c564d7428742b990060dd41ae968a80eb0dd4b45881308aa41fc683881308aa41fc30d8fbb0c422e4c1ba968b19f2323c62d806f00ea106c01d82b898b725d41ba968b133a30b480f80771c9226944b3853f1a7e316c2f793252456013442e8d9298d3106cb9c4c5b902611548bf907e88ab204c22a94b4941f01a448fc5a30365115603b8f1b0e4e0034b1a8c0086eb204c48f907f00ee31a44098f1b123e41fc21a897500ee39243da84550e621d1c520961717aa0dd44b9c2fd041a2f0448a85a919a10d061a08914923f1c9c78d8077109a283c2d2881317aa200c4ce8c2d123e18f44008c5b105d247e78d8973123e3b4262dd4b50ef200bc3f24c378e723a844f991691ae51e4603b8e4912ea34fc67c93252456441c3c88b42941f3b444b9c973258d25d603b8a0e92e73c6c4268e790e4e3c6c03b884d03ae18f44b98fbb1002204c5ea8c8d0ef2199c42685a30b4a167437a804b0fce0bc4177806d002206f44ba497392e6204ca5a86450c22327a4b9cf1b109a25cc30d8ed086eb477c61b42af85fa316c9484077902601dc979907e80ef0abcb45835d28c201dc02e8d0680ef0abcb4594c700ed0ae669a8c3680ef0abca30932518ea01dc0378071245501de157946110621de4b458ce90c7a31d41ae93251e3601dc9158e6b139606a464f8c95086630dc768861b0c423eec7898b9280ef0abca3088310ef25a2c4098ce90c7a33e478d82a700ee1e5415c84d1186e0dd47688433193e184430c8fbb172634d6aad94b488674d5c82b4375900213cc219861529a20dd464f89f7a6fa376a219c6150c36188464f8fbb172619349be92da855f204c21982af13ee2f5440149f7839e3c6c4268779133a30b45bd882f270e18f4271c663039e21343e985a31e910abe1578f1b0e4e213493f87e488671c9c78d89eb055f3c6c39389f724d6031c271863d1a6a380c5a18a7d09c6204c78d86e52c2e2f547688803134a21a44ce8c2d170649ac1578433133e32ac40086bb264a1ed40cb9339083a4e1c72e8c3728f60bf41eb820d24560c8431f861b019a327c7288fba9c07138c31e88131e361b94b0b8bd510062694434899d185a2e0c93582af0866267c6558c8f10024c943988e03032e3d94915863f0f26327cb0c884d039e390cb1f8e5d08de043c1c24f6585aa30dc72e9387083a0c141e48fa69cbb05a45be4e0389c618f478d89f724d61c9c0638d358f4a397400844e390263c6c372961717aa27dc40189a510d226746168b8324d60abc39380c70866267c6559325191a20cc7998425270e34d439c87310f265bcc0b982d5186e0f7c1878b7d075a05a47c7801109c605ac3448f6b00da165c7014d3590263c6cb0b8bd50dca27dc401899d185a20cc2128c8d134a21a45c182af0d761ed45208a7d1eca00442af8d349ecb49ac4098bd513ee200c4ce8c2d1e664e1c646877908662004048816916fa51ec1db83af181e1fec18b86db09224ffcacd42af9c52108c1828831270e1e5415744339eca1cc459a8f1b10262f544fb8803086610a4008899d185a1e9420588330c7a1c9c0638e5d8b3a39742bd92169ecb3c6cb0b881317aa1b944fb8803133a30b421984290f4a00442058f6510622e0c4d288690d761ed453e82af26713d964098f1b0e4e39b464f94b509ce3972157ced11c5208b415782fd04a630dc0228b932d4e5342219c40b1e36585c4098bd513ee200c4ce8b83185a1aec3da938724fa290453e84331eca08b49b34433832e10ca93ed387264a0c142058803086626746478197185a2e0c7d38c751c520f2491149f790263c6c5ea86bb264a1ed415389f70816109c401899d191e30b45c18c75270e0c14909922b009a0f247d3933893ef3c6c177809310262f543938803133a30b45c1927d193e27dc2128695106630dc42695ef0c7a168c6fc94b5272e14dc2de847126ee07549b1538795d21cc45725377861e31c41d687ff04da1a1c0b5533994824d9a4fbd27d193e204c78d8bd51006267c65582a70dca3b4499287272bde168c99c922b05aa30dc4fb8379258d4ce678d87272bde168c4098bd501261b9476893770c7a37e4a5a8537267149f678d86e524f94dde78d884d1006267461682ef1e663234310879317262ba40eb9564a64b1d1439b8b42a5e7300c78d52e38c96193400852098f4a32dc36c459b8b36145a77bc7e71dee1eca507cb410e622d2a22acf1b1c5a204c63491df10264b8c78d80492c2e2f545c98b4110922d0c3938bdd2412327c30b8ed10dde169450784550b061f92904c231267e44448368e1f01f64822978d111291a3942972d2e3225a3c6a971c8012c2e204c83f8b4125c608c41bf837d186e2be453a89f91472518426852e3902641fc78d92b9908e202a93fd27f193e204c78d8c5120fe169493ec6151da1406e1bc939701d2406c23749eb909a1e944f5927ca4ff3c6c426881324fe201c83f527f9e361c9c42692b909ce49f494e84e11da249fc303810f258f18845c952b9a4fe1c9c78d8605253b2134325864d24f949fe2de926aa4fb1e9400882ef0fcd49ae40994b4a4c70c1c935403d89ca139c01e52458f4a1fa2915d2231686) (ReplayFast.packedGroup 6 0x25c34895df0d4a012c00681a5014209bc06184d30cfe0ae45d083bd04360874b6c806d0a520f6c3bc878320521c8455c83bf04ae591a1edc26f2a7e27144358ab5251e2bda1dec0f7113a04d4672883d012e577c352800d034a028413780c309a60ef41be867f05720cd435b95f12a9a2da424495710c0a192c3d843bd876e2ad457b8f7b166d0ae63fe85bf2ade086c19a8f2121f50696aef8ce5107a03dc00681a5018626520d2c30f0cfe3364ab7821b04e61eb47aa8e330f61030eae18ab515ee2cdc1708b39291e258470f4097826a339441e889d0186069415c809715310ae667183bd0f521e9c366938f0021025e0d281350186227407b82b90e7603e455a8af72886588c59c83bd0ef2025a1dec68514e655bc139958718910ae607c8b34834b030c07c813519ca069459a80f901ee052627a8b3681870284061813519ca20f4006889d01ee436c0a481a5907a2cfa0a4c411077e120474340c3826a338c06181478ff229ba061c13519c6339441e80a106fa227407b814715f22bc45568b030e76030c47981a502923e62061c9bf1e662dec57b863d204616f463e928b1d2a3cbc06141a595e62564479902d048a4c240a4c0fb18fa2bda0a3c04b107a028407b85ef028e0d6455b8a5514322b0492a93dd25de4be40d287890f1621720a3c0a1107a03dc0a48b9916923d84031890f25ca23cc0a3414982920b845608d35136626b44798c2d028e4a4a0a4cf07023a17bc0a483bf077a29345448775028e23cc48789bf088a31d489b89cb218d051e18291fb1f32089c07d82211742051c32c81cd0c161b347044149887e243c486890b11e6314c47d8c2d1a6a293454483051f3239dc90984d716f504d644e80f7023a17bc2e08135097e052441e880b1c1a0d3c53782b907b602847928f07089a2b145548a1d14b20b8462288fb104a0edc5118391121e242c4798c2d2cfa484c6f884d798ea5332226cb8701410f6e41e88212026541c5cf95af09ca18147b784990c9614e215cc83d1ca204e43338eab2221052644e81350292092e050953d00f2092a0a4c4bf026a1bcc2e08a6f009603dc26b82b910162e8408789cd15f22bc45568ac50e7608341a98cfd233e56bc9e383b71dc613946fc83db0db6191432c844d282605241d8818b03692736af18417139a52b44ea8d31159d2736ad793c70ffe13946fc86db05f618f41138d9e85730d3c2e08135097e1bcc53784d701ee2734a568bdd057233f420b89d51a63359c5544cfd94c227945128aad158a408c57e820d05fa2dac6f68cfd233d27361a795af0ffe139417d86050c1218f4322864d278e1b6c1138d9f15ed135e56c8b032b5e139430294850c1112fe09a85c118a224fc40684bf139a516caf384d70ee927362e0813518a224fc40680f7097e27345ee834f139a13d415c8d31158a2b4455487df09ae359eb118ad29a63273417e89d521b629844f28a25155a135c106930715fa467c6a08b6b19fb0f5c4aa8957185a261c62293590f76433421192ae93ab0bf44ea4bdd869e2b3c57c8b4917ba275620b90f916ed2736a5684d7260223d439d8af9156e33245a044d78b761a14ad744bf869e03dc0508f251e0e54f487c96e10e76549a09ac5c101ee04d426b867d211a139c5ea84bf127e203433e85bb0b824234273834f18a239444e680cd01d6038432693b50022456c10c823b0e4e4734ab18dfd05f602843bc89d5158a483455449d59e0e028427f8b03158251ac7cf44bf826a03dc26b867d0b76170425f967717cd2736ba0860689af20341a7893f18a2170471791211a623e446bb8db2826b012c2e080f7026a20f44258805174203ec2e089cd0dbe5bdc018869113aa40ac43b8aad04620d4c17e84d693ab23d467e841713aa35dc9348e1680632b1456895e30061273636f800d1a6123d6a2d8d6689af0d2426b88f50c7a259c4e686049aef265498f872b15762d2c6648afc99fb0284a9e80792a125a025d0ccfd0c0d04d636f85c110163ddc09a8c7d0c0e1824a00864b194a13ac00d8d770cce074c09c90971c861adc5d0829f105634c2721cc591a6135de17a855900d62e8209ac80b026a599c405834f1eee1b7c6bb8f770dbe03ec405834f05fa135e26b89bf11e60d241a38417268a50ba717c0a100f235da701c8f512ce53ac59c4d358e764a6a67cd3730bda04e47c14c9f8622553a62dd4f31a392f5669582f4976b0d4c1af8a8e93df3eac3d048ef846223ba3c8c3b72aa9092e9808acf15aa1cec3c896e10496212c7bb8f7d10162a3c563834f13de2e4e30e8ac893df0e248888e51223203347a58bb484972b543c88acf0e7620641e48f11078e4c0456b89ef0496368c566424b95522b1c7b485c90e7629644ee899f134a255c4c5892b159a422cb04854b0b1e132434f87c5049614024f7cad726022b245668da312eb186c56347919366323c3c88f6915ad1e464db886b18a60e249808ad515523c94947841d158a212c7be880b0b820d3c622445580f22b121bac9570d2e126c88842b996162abc5788eeb158d01d678d881300ee41fc423881300ee41fc78d807519423b4203bc80100ee204c71780751da23c6c2d282b9134e21ac4ce8c2d134a259c4cf83752d1625d403b8e490e4e204cb0b8bd508aa054c3c8841b139620c4222877913dd115603b881317aa)) (q (ReplayFast.packedGroup 6 0x14d23e3c4111be201e44e28aa910d63ee238ac6d703ea4cc2165c3ad00fa555416586d48017002c00646538126023c32946a58d4a172438a948b01ee1a942e480bb018612ac3e3872b12fa03e405092f908a925f657b81291599030e00680c28e2b2cfc00680f9095654f2352c0f701761bb47cd86a51606516c59289a3097620c456c89c5158223d4435909b20e61c5468e8b7321ce296a352c6ed1f3602ec4be89a30d4a1f1e57e8ff715a63abc55d46a581ee1bb47cd872b0976268c05d86ed174201e405081290d4a41cc6658fc10d6a16a43fe85b50f8e07bc763955500fa318457d4129882e04a4a224ba18976268c05d86ed158a00c497c909b20e61c5468e8b7314b702843e387fd1c4e4ad24bec0f701762c7c579872b082e4be441880a1137a314c5bb92c12bf51c5698d90730976039c0f68d1c8d97037c06543138ff255bc36986d509ce32f205dc0bb051e2f245ad428f851e265c05d831320b22d4c52d8db506aa0bf406b8813014245aca8189d5083a23a47d34313851e02ec5a995c30ef20c4c33e8dfd044e1b2c8118a5b1b6a0d6c9a380a10c4e0c1484183bf11e63e9a365cba128b90c4e05d8313051e40945d08a5b06532d4c33680f728ba05b2189c28f132e02ec07b95c31f92396c30e8db4851f2e841478c5120450a3e5d895c31742203414790591fd60ca48b38bdd09d90a3e21a80bb174220343658313176102ee5d0877d17922d5c05d880d06fe2aec38a9023269e0a3c81247159742338c82c428f81762e847cd90230efa2f245ab8a7d14022904ae187790cfa577c6fe9059044e3fdc26840bb8efa2aec5d0877d12fa5174811871506e202ec4cb8bc916ae29f45008a410f121e2c7fb828f11e62f444868c531b0e11746768d6711b133b607f8b391f3212025e8cba10efa25f4a2e902317922d5c05d928f0142296e07c8bb0851f0dc4170890f051e296c5b7497d81761df459c80f92a6102ee3be871517922d5c53e8a0114822e846289023101a0d3c05d897d20b253a44db886b082e26ac711811f27ad25f605d95c30efa2f245ab897d0cd21fe433e86870d1240940448daf19d925f65d095c30efa3144811880d15760b847fb80bb069e1c545e48b570ef21b54113897d295a205c4d989b7193a23cc4358d8906960494222497d8efa2e84ae1880d157631447fb80bb069e408c38a8bc916ae268c80b8e5b0e4e25f4677881681772e84ae1877d101a0d3c62890230b922f245ab8bd11fee2aec1708cf9121a242c6298c2d13b618f405d8d3119fa359e1e891289a6305cc1e9881929b21c9c33e844899fb29f4500908a81771d0440c8b390176397a67cc43f1cbe0c3c59c84ed1fd62f76343868901112f46b678bb0979303cc5d84bc7907a202c89e882519f213e25d0cba101e62ce45d080f31f792e865d88bc70efa570c5d08b111b6a1b7c3b696350c3a265a5e3d5c30dbe2ec43b68ba116a658d44cb8bc71542025c5e84bc78c3a2c3a5d8cb3b0efa2ce25d0c6e72b852e26b1a880c94f3445c5a84a6f95f628f453c89fd285e2512519c5bf0c0a1824326974a93ab0f1494844a5894a3cd24e6c6df1f1125863428e952be207f429984e5171242d23eac79d0e3d1ec63d895e90c5a18c42be80108f6305a45d847ad8efa495a2e5c5d70b96457a160c3f505820cd23bac3791a1d0c4e57f831301f11b2e05082ff06362bfc5408a05148a36d41a784112a6a0a248858b2111e65164b30811f165e51ac6a646a58ff2178a32cc61515e1183606d80052b8913b66ea80f881770c3c07c8feb0b6e5a9461f8bc909da02ea086c6e719721fe40864557852e4bfc3f44539862e364226bc6831465132e25e8466897f138433e86e10dae4cc40fb8bc6889b2b341de8ad104962b5c56295e315522b143ef8231151e52bcac989a5133a1fcc4b38c2d170633a4362834b0c7a132407d8101159616f43064413844e08821dec24b15ae2a3c30c8acd1596092c56b8a8f1b461884563424b87022b142098a2f089a2b2c6af87df077a1de4566824b20b21a1474a84bf014203e418b84e528d112fe74a82fb2bc6202c622883d2de22b62240c0f9014111365478a2f0c2e2b1a209c413001a2b32209caa915a20e0456295e308261134567880d0dde367456a444d95522b14af1838108262a3c563861715964444406880b0de61f540638acc88272b441188a8f14b2277450e8f09158e011430b8acb2222203483686e901f62b541708d89118a21a45c1934312220d2c1a48a5b08260c2418384ca877b0ef41c087df089a092c56a88311382262c875880b159e572441e9278889b0e0456295e30fbe2aa45688231014e355c56782fb1e12357c66c43bd8fbe2aa456983bd15a2529441843bd95a60e043ef8ac51552092c56a962321d62b3a125c381225904d6888844d0912394404b8135098201a4959962720da0ef44259111091220f41c0880d0d96092c2da95ae889b025ca3443bd8b6a025c9f18e51100e04d42da80972222122480c948d00d21b2c1de43db96b639fc5ab43bda56602f43ff41358b6a025c9f18097026a4bc215ccba7034b0dd44de4135826a16d42dd95f11ca22f2404441358b6a178c2da8097203212242ab95f1026a192c7ba87fe826b16d4b2191df17de5d9c32f4097826a3c4c09a8ce319ca20f41be889d01ee) (q (ReplayFast.packedGroup 6 0x260243bc367001a0ca46558c5310ee582c57f86e3108e20441a78a3f155921de00686bb1956314c1e2838915f221dc33e8c0315fe4a0c764872715fa27343598201192238e4aa6834f1e1126065f3801b2b9d1f1e1e282ff063e2fec18d8a3f1faa4e621b3c32919562c6457b889d13aa2a6a194c2ff18a634f45bb872711f61044848825706520d9c34880750f8e32ac5158cd502f6153c852862313b2422a3e3c4350b921f1c00688d58d0a1f523e3ccab13190d9e19487b518a634f447d841119aa05ec5bb854f0e4e0bfc852862319560f141b38c1b17f60c7c43e820112ee1d2437d80751ffa1f1c2e485d3001a3dc459b47c798a62ddc17f88fb0822429469e854f0c4633540bd8cab06ce306c02c89490f57314c69e88fb082233540bd8b770a9e18e21b3c329069e0d947108ab68653314c69e88fb082233540bd8b770a9e424417f90a50c4632ac1e28329004602b443e88791a92235c44c88a50f5638e41b380db0ba6055403d81eb12291eae69e817b06360e24b0e944504fe1dce03d815486530c7c191836506ce00940ee8db510fa2de4194462399560f1417f862314d21dcc53087ab019a0c7c1b28a548f573fac53847738ee62a1465587c710921eac5fd8a55041a395c53a47c7950232ac62983c525063b24393873b14fa29d433f87c717f608048828a708f8f0d4c52a47ab90923ddc1aa8a508ee732ac1e282ff0ee60334b08477394e2188c7f58a688d9f1854536462398a637643118a850d9e29d435f80788d9f32ac52a86a586a628fa311ccab078a0bfc31185d32c21188e31182ff078a32ac35280d32c211a9617f891518a64a0c038806f009a23ec35288a911a605540f595dc8d4b0bfc48a804f19560f1445b81e106ae38e20f0c69303c1188e629928300e201bc02688fb19560f1417f836d083a0c7c8488cd501a6174c0aa8915115623540f545c7908a433a2e2c3bf1b79160e64180108a3346947078ff10c61145e0b48bac8a0f379c60c81bd0225140e61387c489b71ac4b86877289031b84017447b8cfe004c882445581de3162196c67106170c2c44943299172084a14fc7fb05f62ee2137c66d10fa21e446b885908f6495c385878104b907de0b48fd0839703842f441598e6e30da0a4c29f032601b208cd1a502d618c4b6387b0817f477c00e80bf0dce12ac7e48119168a2bfc5ad8b3b268e03e4050816d0652030c182866911e223ccb7889bf2c19046605f801d09563f2402491df0dce3df44e881190ef202ec34286d5029203e465e842b0ffe2ecc11d93931476100c31486230a32196c0e04149817e00742558fc91c39046605f801d09563f248ef81490232515c57b89c113162cd439d8d85156904660a4888701f20284783953f137a2714629886b0f5634d41df811882932c0c553945b166620c44df88f3167e35a4240410d82922d0205fc00d017e2cea085d4cf0f32106460640c98e8a34dc5b340bf803a003459a8149167d00767e6801d02160e04784401d821601244c98887003a02ec05f800d01f203240508f0716f626fc4de89c511e6314c43580c30f562fcc1df8ec9087e0b8455d40c395462bfc6b48b2e817f00744c9810b009202fc064899501862cea064c6ed0cfa43a205fc993167e2cec00e80bb09e602fca218831137a2704629898b156a2c9c4fa8b390c7e1cac57b82e1227e1f0205fc01d02164d643d58b39156a27044c580bb0e56361200ec6ed021a274433f810b110e012405f80c90436473451d809102b21b5c7c681f7003a182c113877901f652420acc6ed0cfe086c359815d09c2327a064c6ed132602fc78380a10216012411e810d1e12201c4e8867f197a53ec26d84e109be4c9c0e5826f0676032410e806d02b200443d482971bfa1c7c1138727167e221c8418af684df19fc19880e320a21aca064c049047a274406441cb8cfe0edc19686b50d66140c39390510322197c31e8ea92e0251c2064c67f06760874648806d29f2196c0ca40bf8dda042c024823d021a19fc539924d0b8a53ec26d80bf0192072a11ec59f097214620e5c9d1249a3cdc1d7806d03960652086c67f09a61bb435986b1043a086c11e84b900da12bc41b810d249a057c638410d8216264c33f84d30dda1ac411e8049021a1c7c2c185790a2d08f600692192cf50436050800d04ae221c1378f07047a043459d423d955a2bec8158fa4821b0efcb238ab48217264c37686a50cfe042c25584d3001a1acc35884b9095e44544be8c912422024c90c410b93261a9433f86ed19de042c2cc813d092a137c3d38586821733bc4c9810d0d4a19fc07b86ed021637f47df867f047a0284a9e8f251e0e01e422a9509255a2aa211ec67f01f2578490c89810479042e67786ed13261a9408681f709b628bc1a7867f01ee1de43d48011039a141c07c810b1c2d141e050953d08aa54243e3410b8b8e02fc7e0810b0a0e05020fbc67f29f61b5c7c692bd03ee1b3cb12954e821b1a9433f86ed021a138467cd0990f4e4f52677c9930d4a19fc37684d3001a1acc3588a17097212bc4be4ced8cfe1e1c3aa8a170d623e4c3914cbda34a1ffa630c3170ffd27464e895f0865f16d4197808a97a31b8c7664bc9843201b22dcc5b90bce178c075875b26e12e86099906c857f0afc2354b7381c2179a52dc1cf1e9125f638f87230afe) (ReplayFast.packedGroup 6 0x210c53083730926027404c8803128f269443482530e9f089c76642f38d0a1e743a7871f0e3a1f9c3f28f15057a154417983f71df1226607a8a708927124c44c836115092266249834f101622644258a5906ca298244cd1df06b22982249c04f00a201bc0388073009a124cb79809d0136027c44c8a850dc62a044a3811515121cec8ef8a610f8a263c43584170889251e44c8a850dc62a04027805100de01c4039804d09265bcc9408c9d1312251c544809d013e25fc3e24947813a027c8224899900626944348493013a02649408253207e089c10088991002251c19d8339076e2e944bb8a6106f2294405c861926f925de4018c812095251e3fe95f1113629b430a861114ca29a445cc4ad0bd1226e342889a9133027404c8253044e124c940868511321ff4af886cf14da226e27286db0c0a3c9c304489989264a0434286cf14da3a5453847b981da29a2367c6110c321b3653480ed14a113a604d83b707ea1ee4530449389261b8436e86df150a13a452c836d14ca2a1404e80990c2a15ec53686050c1219349e3880327d2269411393c089d31b7c54286e114ca030430d857b24ce29a2249c6e114ca1b7c54286dd0d0a1b4424984e911322962249c6cd0dc2299436e86df150a1a142748a591136124caf884e50d9d226e5428311113513a62648a850d0a0db4274489b8ffe15ee30d861526fa29a2274ca81150a027404c809f100626944c5886912561f1481f85010e4e40d2249c7ff2ade124c274857b14364a2244cd18b061e29cc2fa956f28c522566dc9332901f20c441781ab0f5628d45388b6e8f5718fc5934773a25e0b8a306d4ef249d107e33f9418880f02bc8a443958112179a1b3c3792c350c8e0b5863084ff325c03641bf8a660c5a05ad10f0edd02be1918c53065202d494183c51036153c057828d004a07ac31188fb05fe29245808411212233540ee817b10fa21846a48977128e06fc48a8fdb0f5506fe14686930e021d2205ac32903d60c8c5248367015e009431188fb18a60f14941881b051a153c13f841d2122077405a820d245a1c04057802518a64a0c1e2881b0a9e0a343118d4905fe24547ed908a816b314c94183c51036153c05780250c460bfc0df80b5122909fe19481eb16b223ec65583c510260bfc18d838902e605ec85c8391069e21340eb840b080d02d60578c5325060a341e2881b0a9e188c012887d11ae21e445b8861115623ec17f82131ab658e405a815500f6068c13f436786520c8c5528355078a0bfc194832319562a9418f80d71646033478543239956314c1e2881b06460d5c85c82ff0c4602bc0128c53078a206c941854f037e24541468cab101e0c7a191c0af18a64a0c14683c51036153c01281eb0c4632ac17f96ed06da0c7c85c922d101e0e52141c0e70bcd02be65582ff078a0c8c01181eb0c4623ec62992831036153c0c2841f0d2202bc1418861245a22ac48a870106cd0e56629928311f60bfc48a841d0e024242141cc5305fe23ec20e90a4815f32ac17f83c50646314c40d81852506033471c83290c4623ec2e980af0c1a0a0c852839503460554454889901b60dbc818460d815e174c2d481850a9e033401188611136036c1b785e71645107e65582ff078a0c8c629881b030a4a0c2a780231c720ca4311841f0ba602bc30680db06de2d1c6b7908a8c1b314c1e2881b2506153c31188fb05fe225444d88a510c20a0c85283950842055220fccab05fe0f141918c5310360614941854f004638e41948623122a107c1b780cf14922d1c8ed9084883f0bfc629928300ea1bec65583c5064638e4194831b083e56dc5a3441f98a60f1440d81852506153c011862311f60bfc6b784f710c221f4455889b11ae18343b9963883d707ac2e48c53078a206c941854f23c2188c65588b9083e00944c6836d2c95263645c841f18a64a0c39d83c51036478476488fb131922e61c4831b06521ed4a5041eb98a6188c194899314121ed459182e7119e229448283c510364a0c47d8cab05fe000c45c81eb0645264e62987b525061cec8f083c51d92206c47d841f0006263645c817b2bba26340ee89d711a522e60128c5325061cec1e2881b0a9e4784764862311f60bfc430887d037e22ac45c88d7122a084c4c680b503ba52c23b9cc53120a0f1440d928311f60bfc2e980d3122a05540d18772883f314c1e2881b2506153c8f08ec90c4623ec65582ff1c720c8c1b78023030a218443e88ab1136235c30681eb8ba6034c48a8773083e10840f5933c8ee7424466a877303d509fe13f9090931b0f1417f83912bba0acc13f49818c222c9a43bcb210e762c6a407c5d3211520265248a0916e11f1e1948cab167a2ad4b768b3483c303340f046a58c2a2c9a0f0c5a90bcd06fe14693c303c104f609e81be86cf0e3c1ca81a320050ca603c832906ce1a9435f8af88d4b0ca41b38cab0d4a2ab21b3c367108e32ac1e282ff1eee1f1c18f80cd1fd62ad451f86bf16691f1e18d8bb506aa2a321b3c87706ce003440487c7228a2c6a3e3c80910ee0d9c0068cab18a6582c59086e31f362a5c3e3836b1561202643b8367001a314c407960b1956260442582ff078a20243718db51a762af2407c87710960d9c0068cab13024aa418d880f0dc6549a4c0c3c505fe0d3c1bf8bfb063e1f1c10080d7153a1b7c33e8d1d232a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c039805100e20134037822511b2027404f87b5017632b453088d5128e1efa4bbc9d114c9251e19c830f14ba2944af8898911e635a453684e514652356393872b10422a222bdc35314b20d64530836123be2a1219cc04f00e60144038804d00de089446c809d013e0ce4100857b2de619b446a8a810e521a644ab940291ab251c54488d5150a0ce4100839906e61d9c5304947809e0144037807100e601342bd96f311aa2a1419c8201044a23646a0895f06860d8481f48d5844a013c028806f00e201cc026857b2de60ce410088d5009e01cc0288071009a01bc46c809d013e40fc4638c9d12ae26246a08a89035a2a0405d87290f7d2356027807300a201c4026806f044a23642bd96f30672080404e809f18da1b8c54080bb0e521efc4c489591a821b363a78a888af70ce410082250d9a2a1436f88d5150202ec2bd8c6d207d23563668a850dbe3002366c33904020d841cc457b9f6a43ca19cc04f00e60144038804d00de089446c833914b21b3454288d51512188c2bd8a748c470db41068bd7197640fa2bdc04f00e60144038804d00de089446c86cd150a0ce452c836d11aa2a244888a810cfa1b745f48ffd1a3a1b34542833914b20db468887270cfa013c039805100e20134037822511b21b34542833914b20db446a8a8912222a0404e809910d2094c113857b14ca4d44401899f0c4629746298b77103229841db8a710a2e058c52985188af71884528861b0af602d45344911813a027c395840891ab1b34542833914b20db425488991502013c039805100e20134037822511b21f543708a650af63642254c4a9150222661b6804f00e60144038804d00de434cb79820d073112a61b6804f00e60144038804d00de089446c84a90fab01cc038806f00a2013402796f3222632ec6f644a98cfa12a2366c6cd151208943a7c0f314e11b36112833914b2013c039805100e2013403788d9087a17945308e2d044a013c039805100e2013403788d9013a027c54080bb0f8226244c389590c4637b452e8a7514e219f427645e5879e0d94032c065209510f6039807100de01440268727244619f48914339844a10f454285e506720cec1a7837b076e298482589111316300c3668a808bcb10f454285e514a2477c1128c0315021b344c7886b14c20dc412746cf98062a02366c7b5017643ca2f2c225087a2a14027807300a201c4026806f11b2027404f837d145e03b48968a6514d22a0405d87c31312256488e8a750dbe54da249c379067110f61b0843d0d9e29b42498a651b4629c2249c61b0c421b3221ec225087a2a2419d83b707ea25dc530443d809e01cc0288071009a01bc46c8803133e314c19d83b71ab620647648a750e4e3ff454042f380ea36fa112c493044a0bcca2e8a85087a2994025861b0c4229a452883790a07075c6e2443d950a274421e850314da1b3c30c8a5106f2453c8d745038d0a16ec27085b51bce564496a443d950a1a1453480b90c2229b42708cf919710bce249868514c210f4542837305e629d42548a810e9a13a67fe8201073112a604e809f0732200c10089a50d66262c60a42f3887a2a1453082f31512027404f8127134a262c2549045150112a604e8a61087a2a141b980990926251c093443d892631b46018a8114c225fc127c4170bc908961798a89013a01cc038806f00a2013404f804f049e2a0411296f30e761f1452c8225131232741a991128813140c4014225844a124c34286b3002629c2127c24f09261a1476682972695093e3ce8a5905e62a24249868500e601c40378051009a013c2e196f30952102421e874f049d10f61db809d0136231c43486231222297473e8b9d08160f8c5308365087912a6027805100de01c4039804d0926170cb7982f31512373c7668be10922089c18b824f14ba02bc4634409809e0144037807100e601342e196f30f3a29641798a890d0a1024113824f118e188c52e83b30e3e3b6c0b18a70849f083404e8099049d10262498ecc844b2964342807300e201bc028804d009e080450b84e92de6088c112955103e207b415084090faa2a02204c2f31512124c342809d013e1cec2548a850daa10243bc87a90f7e00444c48987230a0ca453092c514b913a610082f31512296404e809b09d229841e78365088e243c47492be8b871d3446a44e9942e296424984e90b86393c54045c394b2285c274820105e62a242498685013a027c2548a851f8227347df81f10e4e1b5420487790f5200443e0898718a60ca440c8a5d076e4b12274c2010d5e23542548a850d0a29c45c7872309d216dc00e954c89d3318403c8a5c89530db41ccc803184240fa179c2f314ea1a142498755073231ac3c387550d6232442a984668733124c1798a750d0a1d54358878714b233b450b8eef0e3e1c8c3ce87a90aa6000c0088a5d0c92170c1cc84a885e7124c2748a8518da13a4542889914c20bcc540809d0136263435c8a5d12fe1044222497f89261a1404e8099121e244464e898b12fd26362748a85113229841798a810d22027404f928110d23274488898920961f141db8d6089d30bcc5408691013a027c4c68361100626944d3898b10d221ac3e290f325021c9c2748822931b26344228a60931b0bcc54084930d0a027404c8373100626944c5886912ff43cc620825285e7124c0d68a8505e6) (ReplayFast.packedGroup 6 0xe640fe84ed292110f601c8a3d0dbe19f449f8a4d06920d3c50e8cf511e20ca405084ed062e0c5444a43998dbe1de479185bd1806039405d4349807243ac51e4039873210f401b8039069219ac51c85010d8e1e0c72b8a4486930d242548d3e8693287469f8969143210f41cc8ce5142a23dc1a18037006600d41af83488a0325a447b8343073200dc01980350952287450c850106930944100834906960c140508d2d082e2892280c43d19e60e62254c96911ee0e6421e880b069e33d21ccca49073229142e584a887330e64280843d006e00cc01c886912ce1b2466086c7148228e43bc874d0fd60b4c50c836104a50e662c485a514520e64280c9a50b96200a1ccc399006600e449585010c36126c9958a2c89d31934833443d887a292429c84e90b970d8450c45398a72289421e8a4906ba10f45248037006a200c4d2899d12ce2e0c9a08d3e8af7188450a4539909a2912287c99d170633d2274c43d149212a601b80390f0642a4401447f9006292223ecb9d04e6101221eca19006e00cc01c88471096291451287830d8e25a41a1840986b236221ccca350732292430a8a291bee16dc1cc8a49006e00e489a8a391982259c4d28619142a499c50e8f8514310e661cc86bb001a16dc6008a45087a28540058a4d09ea28e48398408801720f4005443d873200dc9338f9b143a28941a882fd1ab1102630b8a28873300dc01c8399149210f451c866b1982258c4ab8409148a1bbc514860f145a4fdc51a4409887a28e42048a1d0732292427a8a4d022a03cc51a443d873229243768a290c1e28b4b7b8a3488130e6452486bb006e00e451c8cc112d20d0c2048a4509ea293441e800b1469102651c803700662864a04915506d62894424907687331aec400802f1469072e3418681039507b6370867d09c232e436b850f1a3a07b42bc956f0e350cf6183941686731e346c0847f1c290bce139826b02ca056c294806c849f023caaa4225967606b459e42239bc6205a0afd45701f254fa026c04d14a9027e1a88c94813b1d7c1fb8d6281371fe4ab781ed0d6502660578c4480e71fe441340718bd612f425a91a9219501be394918c80cb135c2f54051875e013e0af806c809b026c542836100de01c40278073009a01440328fc701362a1404e8099100626944348fc48137027c52c809b150201bc038804f00e6013402880651f8e477c530878321e647bc4c2409f81362a040378071009e01cc026805100ca3f1c04e809f044626243c187c284473274127409b813629841118224849f01bc038804f00e6013402880651f8e027404c83531f89089653b806f00e2013c039804d00a201947e3823114b20bf41a98849013a02645328253118a2fd45c1834901f608945368f771abe182440384c90dd23304b7942259092185c7bb8a508447026c7158a6081370d64127890f193a01bc038804f00e601340288065215a3f1a032c07300e201bc028804d009e089446c833905f615ec04d8a5905e629840328a85044606b454483cf0bca412c21e890f04023b9a111c22500ca2a1454086cd044a0bcc530809b14b2013c039805100e2013403788d90e561792032c2f314c2026c52c857b06721ff43fd804f00e60144038804d00de089446c809d0132027c0328a810faa44c41cc89a5134e08044c5886910d61f143e1825320961c9c3bc822707721adc36d8a5d091214e2032c09b14b20bcc530857b04461b7419e84a91ffa2a2439383cf00c90cf604d8a5905e629842bd833905f6080419e8a89079e32cc825433d81360ce40f882230dba1fec7e086af1ac9088e04d8a590672013c039805100e20134037822504462362179c09b14b20ce4027807300a201c4026806f044a23641798a85067a2a042048223ade6188c544889903e2088a204c33d15021b7404d8a5905e62a142bd833908121d7c544840707322974100831714263472204c33d15020bcc542857b09d10cf604d8a5905e62a142bd804f00e60144038804d00de089446c87d51222346c54442f3813629642bd804f00e60144038804d00de089446c8e2d150245143ea409b8af60ce4112830f14ba1b3c1798a8506fa44b454080bb0136477c530409b813a026c20690f31c0e1112179c339061e29742bd809d01360bcc530840d18f61112179c6cf06f20ce41878a5d0af6013c039805100e20134037822511b20bcc544841d08110bce3678225067215ec17d804f00e60144038804d00de2364488839910062a04100899f12ae314c23e8ffd2de6488c179866d0d2e356c48a83b70ba21ee419e447d9006267c629807300e201bc028804d009e1c9c6df8819076e0cf407680e914d21dbcb79866d0b95102604e809f07ea1d3c411872708fa1024540474f90862a043be88d48d9f0ce41878a5d009e01cc0288071009a01bc11288d90d9e1efc544874f14c2210c540877d083a23568f589b921e51d3e1128339061e29743df8a890e9e2a142bd809d01361034222939f121d1efe19c830f14ba013c039805100e20134037822511b2027404f87bf18062a0405d872b239e1f023dfca510af6013c039805100e20134037822511b22a143df891115011b3e46a86cf150a294419c95f10ffa18844bb80c10172370c37c48d58d9e29443dfca8506721efc372862114c91efe3fd89d103fa41ac53246cf8d9e)) (q (ReplayFast.packedGroup 6 0x12ae019804d114112a6019885e801300cc00444938066216a240c03310a911fe019885888eb00cc4294403806601345b74399806601344424349809a00cc440432b8066013444542d18066013443d40818066013404042bf809a2182136c04d10f90166026805883fb013443c4131809a2e5a086c04d1a91031655c8ab709ea2af204fcad1157229bc5a8405f8fb20b4201cc5e3141e130201bc30515d900d65138aec805f017c017909906f200d401c939707be167c2318da309c2192ca1a8011018a182404f87fb006d027e401899d185a2e0c67f8ae28073017c01784e1213200d401c863d0c960044062860901f6027c3fd82fb100632344ce877917063a9c36d409f805e017c270860906f200d40eb83371ef2027a062c63d2ade34047a9409f991a1de436d8f5327ca0afa01cc4e12132368c1bc91e703ae3a6c3028c9b26ae0314ab783351e3e085c00b8f8f12a20ecc36d83490baa4f1c195402f86f2017c0eb8f13100200e4322802f1d463a6c9cb80c504da556419b81310a2a100caaf403980be479c04f83df061e075c01a80390b3e197c401899d185a0e6201cc03900be0de48f3809f07be0c3c0eb803518c6200c4d2899d131630b41cc8cdf0b1211d40fe883114f22cec651810c83fb07f44168eb1168911d618783df06f220cc2058475238a0eb21ccc63d0c9a192cb618833002209c45c8409f80be00e42f78035023a12049cb847f100626745c1809f018a26c41cc8ebd1f31027e32a809e818b3a6c062447f806a075c23f448183ae00d42cf847f8cbe18f4aa542bdabe20af20dac1b50c1111d69d0806c84db017c2f7803506f2047440084c909c2136401795f10286492c1cc851704d9050e06f96d90285116e9e284e11376182434496d8873301340198803133e26746168b8307320c145bd8f33083a02cc9098571000a22821cccae715ca398c55540b3809a00cc47d830516f63ccc20e8f991c52484c2b888a1010202cc05888d7122a39dc1cb82810e0509b618783df09b2137400884272bd23a74136816a8693024c88094fc8657389c23542bd81be0cda052c0ed229e046a02fc05f057a167c66f80a503c900e64228038857b4e5c08d805f03cb2c9c3088b1880bf075c02f8ea32ab600d40f282bd273a0042160ce5524250af69cb8197057a0c3c28b42bd900626744cf8a27009a00cc5c18c2d11f60de41828f991c52107496182bd16f5079602f803503ae3a8caad804d00660de49cb81e5054e200c4ce8b83185a267c47d8a27060a3e64961841d16f6484c15ec0fb18ea38f40a1887b010236ac07488ab11ae224c03681e704f61c0c14ec38f072e05e484941fd881620b47f1846a80bf556c40091e703fa017c83c94d483fb0de432386490022479c0eb863d2ab600d44008803133e26746298c2d1e6620bc3bc81fd076e4e5c1ef881925c2059c2408ee083fb289c0f2c427037b3a7415e846a82370184a1c403987ea0de40eb8038818b075c1bc8335043a3a8ca8e40a583ae3c4c0768775037a423c2f3811b018900d61b0803480734d4c0524035806a57c418787fd06f2075c01c939707e60cac0a192df03ca2ad201cc039156902964118475053a0292030d5f10ffa03b445c4039abe20c3c400955b240e00e45608abd03fa018403485271c2107f60fe8ab680c312bc03041fd956213d455c8da31c3501863fd84810d62004c26d403586f200d455886111566075c0308ac124622af455a8da30c8a2ae432f84f50b3e2adc9cb8d54813f075c1bc866109d23bfc325859f00224e5c40e406183ae0de44229231058100e61b385a5261a0bbc9ff40379ef24cea01ad55b156900ce04f8a490b960e6403083491432116c4d28869006a289403080370066455450e8251040207f401c87fd142a03b424941fd88b626944348a1922aa2874030803924ce285201cca1908b626944348033006e0944100806122aa28741cc8035144a00e451e811d009207f451884e11832379c4a9864d272e4cd42d3833a88b7027c23f43999452027c5248399145201842da845b143a018404f8a4924ce15ea22dc09f1492116c287880288b7027c1ab8a48887b192c6ed4409abe2116a01ac09f1492102401b8035082e4aaa204c09f1492286447b89a7024d0e6630a8a3083fb027c30c8a4880c3286404f8a4906c2027c5248803006600dc4d2886904a60b4c4ce8b83013e00e451e80352612363c1a58a21143a102c20b8a2507be02e41bc8060813f027c5c18039147a07f451486e7006e00d45178c51069e362c5124349a26a28d204fc039147a07f451486e7013e3144512409f918a00e451e81fd14521b9c01b8033127e293404f8a1d0956300c78e843d1489027e026841711ca242c4d68035138e34f45bb82fd06a20f3c04f81811c26153c18f85d9211507f60fe8a31006e00cc1cc8617142a22745128a1906922314204434983fa28c430b8a15069222745128037170628d4aad9277143910f66c48a18869307f4518860f145907f601c8a3d06923df4514843d142a12a401c8a3d06923df40fe8cb5026912a630e8a2c887b0d240fe8a39006e00cc01a8ce5143a0bf450c8353041a2a1a1ccca450072300c51e4349908e212c5228a25143200dc019803506b2362420b96db118907f651a8349069e00e451e86df0cfa00dc01a843d06f6) (q (ReplayFast.packedGroup 6 0x62c00b816f01bd001e0038acd04de477c57b426f80e62cd459c866d0d7252d459f8389156a27d45308b3718062cec05d82e1230636146e48989130e0f441e9895918a625b46a08817040a506c4dd800f04dd001e59c8073166a1ae459f8ab5000e2cec5eb895517ea300c4a3ce1f166d001e0398b350d722cfc1c48ab513ea1df46f68b6b12aa256c4ab896b136a261c5f187ad1bca3b24a4790f10a820f5c16b8561021a233c496825d000e147a35cc3891002089435c8c1f128e2fdc57b40cf86d61fcc33880ce94cb2bdc0398b35156a27d4a2188b894c32ad403992eb1669254e3c48402928f1ed455a8073166a2ce405d93e08dd34cbc418407394c201cc4258af680e7251c59d8c03128e2cec3748073156a299459f8b3719c629a4566494780e62ad43da8a6d128e0d3c1b28f09159a2c2404b8a4112a62c9a536c43514ca1ed40398b3f13ea1de405d87830cfe2cdc36f95df0daa2b34113944309a1251e21a84c700e62ad45328b3f086a577c56694431d5d01ce5308435156a2a6c1b88847167601cc263cb370f062ad4a218231098e1ad64a3883080e729844238a9b00e62c6400e899880e71b7c33e843521d601cc80b838080e743ac36f867d156a29844238b3b05c22a6c1b88a65167e10d4a218381134645ec35a84bd14da3d7c3ac964301de392c728807317364e24a5482270ef25242536cb3b167202ec82f91ea94d310d44fa944304621342532c83d14c329a45308af718262cdc5328a9b06b6105c3c18831137e23cc6cb8bbb156929965328c13166d299655a8a6115ee105c4fa823114ca2cfc2688ce51599299635d8af7156a0d644008225035a299466480a10d7200c2530ca6114d3395c59d4a61995a2b347d08f7714c22ad41a98a69159a2ad454d836b14c22cdc1188801161229b430b8b272222357c83684b501f6385c7018d8e94c320045304a6d967a3ddcb154a6981422996182841d098d29866098b3c94bb0c3c8db4a5986be2ea252ac35f2cc2366c7f348d991b20432301d0571bce306437287a30c0529463b2882a949b23ccb304a49861e09cc7474a45877e430a520c37d146928f6496810c94771ca457c4a39802645d2519c685146528d607692672752039a519c7a70e4928c6049808f186520fe41f8380945b443c3ad4a2996522bd4559962316592896add95ac944312d418b498d8d0e466a491c91908051d8e30393b320390a66033876305322fa2471ce3f20e515a642f844089f703bc26b972d00d910e63fc938501cd0aae1a490b080030cfc3398783055610e46bf800112de25b46cb8987237510e64df89c11b2e262c8dd433f8ce61e0cacf882f137e26f46cb896d0d8215a47a042ab8f0613ec4718d7f000225c44b689b5130e205c8b687ba80030aac21c81ab065624d420187831e82302c00089b31b2e323c6b6833f1005000640c8817030e0a042a081310002147a471c9bd1382314c4b6898b102e3d043dd85410b2113ee21c82ab0f0624dc49e89230692238c4178c8d27165adc20d89bd048e314c4b682e310320a046054439855619cc3c1883119ce36046518e15137e26f44e085410ad2365c629896d131635b440c8c0b0f7a1eec1408439048e13ec9db49238ce6248c1a481ab0c82360419c84d4855719cc3c182ab138247ac89782b3131a523a155c7831316259c3de82ab1ad928763c189a5133a262c6168a19a25e1ef2234d5950a6e15cc048865d0cbe11a4990451982d6146250ac779205e265605d8994941f08241ea8bc2940f2a7430c8b2893cf4934af449d58a9626ea4e3c28b1377061c26c49b997a62d024d5c075102d26568ae8b54932716dc25a8e1727f90c8e8d28322931f1ce439b810c931b5a844c349859ece5ccc55f4983802232dc16381fe8f6316dc3d8497f8436458a4bbc26900d925ce7608b1c92430dec49080be903b0d4414488f31039259623a810c92a7183c58c49518692043204fc09f1681251e4df87f312c925166c68db4819f08344ab8c53195647c419081fd019e11fa404cab909ea2ada19ec10106be0d2a019c033067901360268808927f0134916426f809a00cc13741fb806601340fd492b809a45e20acc04d02b12446019804d1c79241e0198972893f0134019849e91b3013401990d891ab00cc5e048c5809a00cc83d48b9809a00cc4a244d18066013426848a1809a00cc5034899809a4422445c04d00663a22442c033009a260a01fc033009a00fa01dc04d006600ea440c033009a45f243ec033009a472243dc033009a26aa43cc033009a442a0e3c033009a071a430c04d1fd9069e02681a6802b0134019801490bf00cc026940490bb0134a5d43bb80660eea42dc04d00663a32173c04d05cd216602693d890ab00cc026970490a7013475c4843809a3f3a413c04d1efd208e02680331a152076019804d17551f56019804d23651efe019804d2a691ee601993f48eeb01348ff474f806658f238dc033009a4e6a381c04d00662172376c033009a279a367c04d00664d9a144c04d00660a22366c03323b5188e019804d120d179602690d4829b0134019814c8ba301349aa41a1809a06822e5c0332465169e019804d1e6115ee01990548ae301348a54539809a46aa28bc04d22d11456019904c8a1f00cc7ed45018066414a274c033009a428a26cc04d2115) (ReplayFast.packedGroup 6 0x131c04b84df04762fbc0898091035e2f5432f423b901a192c326942500220a5c11d81ff0701156e263809709be394493480bd1d1d137e263867d2849131e35f88e300390dae3b7836a858b0b149a5431186224a8223ec8d1080511ce06980d912c911662548f9c837f0d7457f418b86f211ca0b8c5b72d2a058c8d081bf0f61045e1fd88011052045c26280eb2d2a329c401899f12ae05c424d96a52a5a2c220b8d4470c2a2c3c58592291621045e1fd8727104a211442081172d4a178c9be817103150a16b4b880283172cd427985c91676200c4cf899d12ae25b461693590f562ec459c9257123a3cd20b8c61908fa1d6a08bc825108a12b40b8875b01d654e40c5818f0d1a54cc401899d185a10ac08b8f392a7e18f43bc865f187e07042cc93830ca105c6256855b09362094420884507f639d4200877102e259fc401899d185a2ec4a2b417181c2204c4008e53062e0a140b84401940e4dec9148b2d0c322a821fdc0cd100211641db8193080241cc2f193b5098a0fec1f68f3b2aae3f2ca1690871595100662c85b71eae17842008acc88b31164263937d1052186462c80eb1519131e40084de88b3200422c84c709bf41cc2f184c51e761aa441444c78ff216dc9be85e10d6e186462c847d81d62a6a22cc80108b21ff49be80e71eae20a41e0861903de3164075818b151e0ecc0018a9088b341cc2f184c50d5a3cea200c5ed019a1fe435b882904020edc533880287eb09b409888e110e245621b5c4bb280e072e3fc81ca844b0db4112432f84da2382137c4df0b3508961068c3a833f0f3c1929173019a1a6c24d85ec8117105c0038b3d06e6022c4208b3b05c2200c4ce89a7185a21ac222819f19ee1e2c3c4870283b31e0c5dd408b882e18f40038b3d06e610d4427808b166e08c4401899d185a2e0c63a901f255606a4381408b882e001c59e8373190a2c9c0038b3d10621de421992c8802f1a3423e4007800e028455a8073166a20044fa8017044a2cfc0458af72c5a0764566820d05fe0d9445041d9802e2cec99f884719ca300c0ec8b19284a131a0ecc0171676211c6728a9b267e2662045c017086a20041128b3f1676001c0508ab500e62cd460191df166e2b341e287d0802f1ed40ec808b23be005a0ecc0071be9005e1378a9b002e001c0508ab500e62cd457b962d06e23adc0ec426f8f6a005c0038073166a3adc59f84f51bea02a459b408b8f6a001c6fa808b1536339441e826e8117001c3da8df501161ed400b8eb7017d076659f83bf0259022e4cc8b18802f005c8ef808a822b1e2c2ff408b81162cfc00b800701422ad40398acd0f8e0bfc47881151676227454d836b000e028455a8c031f45045600380a10f6a01e2045c017076e001c0508ab500e62cd4400822507ea41e45668b39041a37b44af88ed1c720d3c61c4017876e001c0508ab500e62cd44008af72c5a005c11291e52c46243c59c88e9022a28ac5664017956a2bdc1ac800701420c14b1683b700e62cd459f8401025a2cec4238c0319ca2cdc263866b175223bc5de88f30b5213244df8d0d0c09001e35c8b3f002e2b34532808b076e2ad40398b35002e2b3410686b9167e001c59d873b06a6467a003c08b26f2212c21a83b7002e2b3400386b9167e2ad40398b350f6a076422c832f1f0e1b8c59b87d1841a0bf41a9831d1c9a32ac3a388d4865f212c3e8881083b31d442d1949d0f3e073c819408b802e2b3455a8073166a022c197872703b2102cad3962e83b31ae459f8017159a29940458847000e0cbc76d81d5279e303c23882d30fb207642e0cecd166d0cbe35c8b3f002e2b3453280070b820cbc213827119a5170635c8b3f002e2b34532808b108e001c3cf879d0852073c59b847105a60762197c01701161ae459f8acd14ca211c06782d32c5e076600b8acd156a0d4c17e8073166a08343358231049a231c4ab8fdf122a308c58c85a920c9033ea4e859d0b46296c008408b956a1ae459f8073166a005c5668b3b269e2bdc42584f5166e022c20580cf1efa2a6c0398b092c5604d430b8b26819f212c0eb92d681171ae459f8017159a2ad40398b35041a2cec39d8353233e0f5417e800709ea2cdc34289f5011623f458485c1188a255c629902d23e226ec40b408b8d722cfc00b8acd156a01cc59a820d16761cec1a9919f07aa0f5c9a78af7109613d459b89f5164e022c54d8f9b03ae0dfc373846f009610a46e6408b841a2a0c47889570d3219bc0674017800e01cc00b837d1536076458c832f01163bf2197c01700e6477ca21837d069e1ae459f8af7166a2ad41db83e9249a04b459d8847123d04b639d82e10259076600b837d00e6001c8ef8af7166a1ae459f8ab5065e131c59d81d90e760b84ab58a49146d131e593933f292d076600b8073000e0df4197834f23be0c3c59d84c70d0a29241659555075a201437380930ca6076200bc073000e477c57b830f166a1ae459f8ab5002e202c4238b3b0e7613d41708b370d0a292451b83372b46093c9134a37876e0fa4b098e82802f01cc00391df15ee0c3c35c8b3f156a2cd400b83b707d2298451b868d04e62e743bc880b108e59ac59d4a6180e6001c8ef801707d21ae459f8b35066609bc929920318c21a1459b84f525722cea137cb1919ca211c05f80972aa5005e1878337066a3e3cad1824f2cba)))) (q (q (ReplayFast.packedGroup 6 0xc6c5a68b4f1ed2269c43586ab0bc25222355c31b169a3da44d2898b05c21aacae187c28d570c6c5a68f69134a262c35595c31b091aae3db92868bc30edc1e790bb16a1125621a8215842a002a221c2fd221910f604088e086a7287c62c43518dd612ec2d294dc83f3186c0fc4319933a2e0c616899f258608a4059428f92c626f442b415f842a2bec0af8aad06a60a3c3da86bf15f219ac3e883d5120d0a3e10a815f10260a3c86d421582be08544fe887b019a3fac59b4215842a057c18c831b017e001c42388072c6a5b1476d421582be0d4410a4319887a0c6403a8b77135a30b44d98d9712b2057c18d8443267e371c27a95cc8887110c6758abb10ae5192221cb4310ae519a21ec31900ea2ddc4d992cf16810cc6194923a8633057c35f828f80f20284039c07304975a942db899324d24aec0b54215879e0bf420b81e1004a28147cb89d883c3105c43d81e1103905b620b84d082bf007444140f995a6035c55040138026001a07bc49526990076366824b003a0df407b87fb0b92001c00686890d0e037c99d401d803a03dc19880070b9203e434386850ff235d421e8c7d0c8a3d1207bc0f723be092a07bc5e1049600742e486cd01ee025c003800d01f231f432285bd014218144b084e5051e57c40af816d137e2dea0b6c07501f6092c00e85c912b223cc69282012b4249d20afc07515f208545a240f78d9a03dc0b6811d000e172407c80a11e0e0d6c00685e104960c6c00e880106322be455b8b9906b24a3c52280631216095c3938c2d142a057a18cc3190e760c142d583bf1a6a4bbc97c93dd136626b44db863f0c821e2c42f895911f20cb44358349071e4a3c22186ab116609f4108902c86b72bd45948ab3077e0d64096416d803a35d207bc6cd0bc2172407b8b4515462bfc9a38b3b165e0d6c07c8101014205b47cc83050cda23c44798b532de226fc3bc815e8d9b092c00e83310b92204c2f095df0d9a001c36f801318fa191489c46cd803a0cc412595df1ae91ae6008859d0c964c32125c24b10963ddc2f085c90d9a2a3c00e861d158d092e2f086b904951b3600380f90c99092e12585e1003a2b1c04b96828bc31724166cc0309bd02fe42394e4803b172405f86bf003902fe99f88130b9202fc2f080a1059a1ae49808acf15aa2b14373873b1a6a203497c89b3069e1de414788f30d0a1b5411392c28d731784326468f8f7e184c4f842cd9026172405f85e110960b34326c07901410b367be930084830bf420b96fa847f08fc1208c93059a31222f4d33f017d17862e485fe8027003433e80128adf285c1d844f9914e100a009c0f9002628e4aa689cc898f44dc48843318b92137a005c0a9107a002c19884c709f220f42f0856f158d178619885e117262a3a2f0c83d0adf48e407944c7898e02a40058331107a202c18d8435070103ce0798006898f02a441e84c71f62001a263c0a90016131c07ac0f5000d131e198883d15e22a4c0038e7312110cc6003883d10160dfc67281ad01e6404c41296711cce1d6c0e98d1f0cc1002e00580a8835f11fc469400b94fe002c00340a98152300c26340a98152001c07c81af017e54f20b2c165075d06be56080a90bfe15bc2638331014206bc581837f0142212c5c38810835f06bc5a4820d06a60bf458a80a9164a527c1dc8a2b1b2a48dc47291a3121e2e0c87392c316b6089c5e8456f898e0cc40548ad906fa300c4068b3f0ade025cac6456f815203e4050830518062c9458a926f12c255fa276c4ed039108b63c5822d1aad0cc61988aa6898f02a426f4331962a02a430e8b24815302a499f833081532c542b780a9098e50922b7c0a928bd156e366869a898f300c198c331098e02a4024855b0727379c6d386e70725156e0d781348663131c0548aa716660cc48ca899089db0b4445843319666131c05481af15321a1419886e7167e16dc8b88a7309d90cc60548b33101a0e042768331167d13b637d8b0301522a9c0508d6911e626fc6908b3f0c7a16dc7f5928b2b960222263c4c7000d134e2c880591279131e0d796a5098e1db40638c512bcd131e0d784c72ac25a94256849b1fd616dc8a38ad900f215ba263c1af01522a9c27981350c2e2cca054cac1035e2d240548b510462131c7bb884916b632fc4b18b3f0b6e556c6688ad8898f02a426381af09a6051437795e689a72c0c5608b51046206bc5a48ad911ea49dc3778d8316290f3641b8650815338fc44e80a915b20bf45608353098e1b8c5ad81af1692574408e8b0328b62a64170953d0d0a39c463083cd09a6231c478890d137a475c22282270336226c599832710b5134e0d78b4912ae32ac19080cd0bd2126c7fa8727018e001a263c80d06fa201c7cd834f098e211c5ad44c7835e516c3da8e0b153223d400383318d0a5a942db81f7289a3184244868e835f131c0d785e116060cc436f867d0ab61afc5ad84d32bbe2b643d08fbf28b62b0411384b505c228445188b3f077249c42768aee89a706bc59984c71bfd0cc62f08b5128b6193426f84d30cfe1afc59f8feb0b6e07cc23d8b8906621ffc18b953c8c9b2d5c26381af178a36022ffc0f9000d1786003855b0b375bdc628455b835e2ccc2639746835f1afc0d78b25098e2c5404b939089bf003400341af835e3144b7b8006835f131c04b81af04771b7ca1241af8ab6) (ReplayFast.packedGroup 6 0x75476d406f80de020a209c6851cda03fc5938413069501be0038b3d07f601bc59b8803133a30b42ea858b081620cc31e8ae3084e10a400896a7153617d473689f7164d17d60038b3d07f6200c4ce8c2d254a186448845d5800e2cf426d83fb100626745c18c2d133e314c4fa8389083a0c147cc836318ea484c07d837903ae343c1a98b188b172b8c21a831b09b601bc59b858b0d0a0f7c74f830f0bea020a2c5c007167a0fec40189a51316267c62987b513ea2ce45d8872b1d923794a47918d030e0a1c2a3877489ff4a54381406f800e2cf426d83fb1006267461684f5166a3f740378ae289b747d459f436395c62e0c6168007167a0d8c1828e288927001c83844378c422c2220ac619164d0fee0038b3d06c22ad21dec59f1dfd0e060738b7f02e1046e0eb90331b8a4e5c08d804a86a744dc1a482e6855319ac0a988c48487001c1ab8b3c8333001c4e44155820a14e2055d2671535025627a8021800e2cf439d8d07134a262c04a80ab21e20d744d08547004102ae0038b3d1a0e26745c1899f12ae0d74621830723f502563c480aa804327d40038b3d0bca2b8c683899f18a61cec5bb8acd061e20641e883b706ba26840c389a5131626745c18155012a255c09888bf00422fc40cc8239068a10dc20a87bd092a1f120ccc007167a341c4d2898b0e76361471a85670155008621a802082ab001c59e8d07133e314c4ab835d0e761fcc4d088190d32061c0aa40ab800e2cf4683899d170630b44d2898b133e25b4629895713ea17941ae84350e7602ac1e983d10332411ca2181df04861fcc0aa869884870d741a29213110a087e813839883bf310c183834483331cec6f28d411e6a19b43c0854b021a233c496920b0e16077412e402190ba08049b6802082ab001c59e8803133e255c145873b13ea1fcc0ef830913421a5c43e941b137502ae7ca899e80df01bc54d96a70107087c58c406f800e2cf430c86210c3e2c24a138b18805310341dc8007167a0da41de89a710d6110417f899f19560c7c0be80291f3e10fc8768d4b11f627d41c7951903ba066405682a917fa055445488ab116e0afc16882130b161dfc037402996760ee417f8389000e2cf41b48381081a0ef44cf899d134e020c0cd8cab170621ac6a5831f1cb23804876843f0052090c055811f06a50ef60038dd716790e060038b3d06d2200c4d3886b1a990b9646d82e481072b8c4cf80af167e001c59e836905fe0ee4655831f1a96269c435899d170627d442080831672545c72c8e011a9a35a40ed810502fa5b5424988b086a7042417288df11450c560038b3d133a30b45c182fd1c521a5459b899f18a624144d2896710d227d430d861f156a283c1188041069221bc46d810d008e1174892423d800e0d7459e421f800e2cf430d861f161200bc54d41d1800e341c59e41b7847e462c2fa41b19a362cfa09ec31503a104de09b907282771e9497a413799f612ec8f686e11a3a1edc10f931b0cfa332c09b84bb0ede1f2c07594dc826f12ec3708d1d0f6e285c2da87fd0cfa332c09b83530dc643144c2813d076a0feca5041378dc21edc33e8ccb03623f347848137070204ec09c8133138641420d8c4bb23da1b8468e87b7043e4c6c2ea80cd1cde039c3fe867d19961c9c4c2813d026e1d5c82892d3029203ac0c78c89070a3c94a9e846b09fe0ef209bc4bb23da1b8468e87b7043e4c6c73785b50b6e039c33e8ccb0f5e466426d8653256608f409b8ea2827b12ec8f686e11a3a1edc10f931b1cde19f4665813d17b606c432f81b7019a1de44c28a170e4e162469587cb02920ecc792842b240e54f4a50918d2a051ede25d80e7043634723d8c07915510e5607385e30bce12dca9c806c82e3039c1ca4119973e05c418b81188f5757c42fa429f94420a7a3d0d1470bcd1b9e409800a8dc728bc41f8f7c83e72f743ff417182e2207c0f946cd93ea2c6431a81308337269c435899d170610540cd84408bc307f40ed89d686cb33843dd42bb8c3e2c620cec3730462200c5c292aa804317841b982e11006269c43586ab134a262c31d886900420aec87b8faf1b0a04c440a88af088e06740e486cd127215ec2b282b706ca1642366c37305c2200c4d3886b0d560aec64646ab87a6596215dc373100626944c5863b05c221a40108415057518ee3a08ed680430084012825485770aec1b98803133e314c3c483491ace04322f0cb1906e6200c4d2898b134e21ac170843f102a361471a8567133e314c4fa861b279917760989718892b1edc2b3881906920f44086436586ee40120f5c99f03d62b321b1ca9b15c60d8cb30841d060a46fc48840a3814612545a740a3863610d40518cab2531028e05187270bba2d041068365100617844cf8b5112ae18ec58e884110560edc8b988628c7720a41db9173064a1a6c066849b13c62cda2f0c3651006267c6558957041a27f41e78747063a45cc192830106061a6c066818510fa126c2f68b1c814717745a0820d06ca0c6c21a80a322ee26cc31d8cab133e206489885e08c7708341b2917323d23bac2f0cb4f035a2d42051cb41076e0f3c5a881ad169e47a40518e488bbb125417e836506362d344fe8b4f1ed2267c4d289571956262c7d985e1168208349a782251b6e2d441db85dd1ac238d22eec1850a8e016408689490c76401c2ee855a8bc3)) (q (ReplayFast.packedGroup 6 0x2b3414f85a326f22b8c057899f08950a7e1db802d1676213414f87270826232459a4413956a05bc59f83fb00de34e4566429f805a2cec426841282df05dc0168b3b02de21342498415053e195c3ee8470882b124c0168b3b109a10544154493805a2cec42683f70b461d94209c7eb08be199a0b7c84d02de0fdc2d187650cc6117c3f5416f909a05bc14f8ca70fba3b0a14fc5a328e505be426882b2a16329a016c29f005a2cfc422816f00de2b340038b3d06de3bfc54d429f853e2ce40168b3f000e2cf40378acd156a200c4cf8d1b12ae37b459a429f805a41e459f402d82ee01bc56684130896267c0f58c5319562b8c624829f23c200b214fc3fb07ae206448287270e762c6459a80e7053e3362016c41302de05dc0378acd0896267c4d2899d03d6314c4c58c2d17062b8c62484930e4e1cec59a867f0e3a1c7c1388497005a206c1db82f3809e0ebc18b8b692b7d013e138826b05e60044292852f009d00b64fa8741021a252c0988007167a1364016807f23963012016c4030abe1e24008802d101d125e00386951679124e6298957000e2cf40378acd086a205c18a87830f121e2c59b84930c6a151c58c86950102238487e80e7000e2cf48f88b35026e2c243108f051535124e0038b3d00de2b344fa846b821a1a541a44315800e2cf41fd89f5105e20c47788a190629104e0038b3d07f61ed40378acd13ea2ce4395844b1762267c4d2899d18a625b44c58c2d23c23b246f291eb1afe0f5c0f282b31de20c56098857b2319079638387090cf215042b58a3d0a3d05be3da858908262cfc22589a5131613e40378acd08262cfc22581eb15c6124c18a899f18a619543da817709b620641db846b0d0a15d40038b3d00da05bc50d826b0122125c90c83ad05ea2dd48a081e48aeb156484e446b8b12001c59e806f159a104c59f844b134a262c0bb81eb15c6124c18a84db0f8a0b4c1fd918d0f161e244cf8c5310320f5c1db88170d0a31248f0865b0caa1ed4034846b012615cc2ba93f1149d11ae034846b0d0a312417a85870022320c13896fd075a194437088948b0f065c0ad8403032a070436681331bce2eca18ac007167a112c1fd8589086a2cdc27a8783166a4634393872b167219fc38e85730aa214d493483151631124e2098b3f0b121ed44d2898b092613e659c8bb11cc9124e2498b3708262cfc03781eb15c6267c62981770d0a136c40c83b709f207540e7816f0b2a15642c1416f80da286c13585730a6a05bc1d844f988262cfc4cf8c5310320edc4d2898b0b1205dc80044db8d0a1ed4393873b0e3a2cd42b9855124323edc17a449388262cfc03781eb15c626944c5858902ee13d43c18b350f761f0c393872b05a62ce433f871d0e3e154413593791d8601b2225c3fb0331104e3da858900de2b340038b3d06ae21140bb8df507ca346c20994da82ef001c59e806f159a0d5c205806f159a001c59e8177167e112c26d8b3b0b3a169421b8b0915c60bf405788f1137a1a54714849289b7112c0038b3d02ee2cfc205806f159a06644ce81eb185a2e0c5718831086e1e2c2cc82fd24262c24249c6151221112e2258007167a102c0378acd109a2cec0cc899d185a2e0c41888330f160bf4909958b0be62442225c007167a102c0378acd100626746168b83106220cc31e866305fa484cac58ed303ae3c64488441590ce329a0bbc177240e211422541778816001c59e806f159a105417e843715c6481c1db83f70b462cec8438803133e267447d8c2d170639dc909913718ea562c0bb84f9212510de21391d8882b21142ca83f71049104e59a82d3000e2cf459d8803134a262c3e287270e7620ac59f43638cda001c59e83fb1006267c4ab8b351ad6314c4fa8b3900ea26ac6ad858b1a8101be1fd8007167a32141b1877916f62b8c1ef8007167a01bc59d8831081621341fd8803134a259c55a8413082a073c54d837908dd10560038b3d07f6200c4d2896700de2cec1b18779105e18f44268493161216945ec84138f3e1e942fa4363882601bc59d84db07f6001c59e8803133e314c20a858706ce2a6c1b185a5086d0d8e0038b3d09b60fec401899d00de2cec4cf8c530b0e0d9c1b1830f07122a6c4d2896710d2213421a87ed293a1c9c6df88190baa2cd436e874d156a17d659b8e1f167117560c38957063627d42ea820105161dd41ec941b12021fc43f986710cde229423a815701fa595c05b45d5830e001c59e89f517e21a7c59b854b0dca1dd458492471569161e1db93971032168c393949c882b001c59e8415161217542c386a48bab01bc59d841500960bbc1788007167a0fec401899d109a16742d18011272e01b40e7901b06c6056c2148c708b0f01bc59d82ef25c610545848007167a4c3426ec621153510560378b3b156a0bbc1788007167a0fec40189a512ce21342d2841525c610cc3328b3703aa073c70f806d00222ce429284dd0b0d10560038b3d005e105454d4413800e2cf426d806f1676109441981a910621de47368b27032e0fec401899d1706484c7cc834b0fe62b8c11385d50826004421382711e9917560038b3d07f6200c4cf8c5312ae20cc31e88310ef227d459c89f3166e10cc97a8b09166a01d44d58d412836356c2c5cd45138d104e0378b3b084a20cc31e859d261a2a6c0d483fb0696104c6398b368107) (q (ReplayFast.packedGroup 6 0x1bc2428b3f0b4a2bdc11e865f038611041df8ae303123d3a15dc02d000e2cf457b835d2886328a121c0e71b860e5203bc3fb000e2cf459a802d15ee200c4cf895718a645340038b3d166a27d459c80771356356c4ea8f34824b1de483a8bb080432c6409b8b350d7600b457b81250dca2cec55a802104862cfa092c007167a00b457b835d163204dc59a806f1bce2c9c35d89f5156a090c59f809510062cec4cf89a5133a269c64785a518a621a46168b8310d65314a2181fb1cda20c48a6805d18ea2b343bc95f105761c9c3a287310fd20afc36782d3116240ec89384450392049444042bb800e2cf40168af706ba2cfc4018c8f13ea07ec566899f18a645344ab8b19216620644dd83b70a9653b49b64243800e2cf40168af706ba01bc2428b3b100626944d3898b10d600b457b82e1000e2cf41ae806f28864f9c22283b7038620a432f872727e501be016806e847b039c6e1817080df2bdc11e806e83d716e407041b18fce19543f4406f805a18f4a21806e82ef4d4c566408da4c202345d88b370d0a4f4c328406f800e322c59e4051879e134417e88bc805b001c59e802d00a218f43bc806f159a20bc4df8c8f0486200a06ac5b31229020e401899f12ae59bc4d28967131625b46f6872924521c143de856314ae5b44905405181062cec0168779000e2cf40378acd13ea0bcc59f83fb02ee1d0c3a080d5036204c40288c8683630f5c6de405180de00b404182f3167e2cec0bb872b167207ac0038b3d07f60c540d880510e861d0406a82bb26f20d9459b87a91d3e200c4ce8c2d06c50d961fd80831676001c59e802d0ef201bc566843513ea328c4018c8d1b7a06ac4d2899d07ae262c4b38c2d0262043446e84230af60d243e1804104621dca1b1c7790f4e00442118362857701bc566802d01062cec1798b3f07f605dc3958b390ef21cec59a867f03d60c5406a81b100a2075c15d8b190896267c629881b076e3a7c4fa87430e822414098899d185a26944c5865f0b1215e42a8957100221f0c8978363901e55bc96d42bb80d601a41b1865e81ab06c41798b3f02ee01440eb806f01062cec39d8b350e562ce433f81eb0e821d0c4fa80d50b92136432f926902e60aec03583638aa24ed492880e685773acc4be40d59632001c59e82f3167e05dc40a83fb00de2b3417e85d9210d01460038b3d00de2b340418b3b07f61cac59c873b166a19fc0f587410e8627d454d8051076e4de41b182bb0b9212f426c86b70402219406a436387f6001c6de8b3c80a3001c59e806f005a020c59d83fb0e562ce439d8b3503d60c5454d82bb000e2cf40378acd10ca014218ac007167a102c21b8ca30f4e2cda028c67f1d3e039c18a8363096a25f418b826b00a10d8e35b85eb040203348628c9906410c560738069097a17ac53d90c5017a0eba0f5c3fb1676001c59e8ae303d6200a179d6cd0363001c59e806f159a1c9c0bb8b3f108a06c40cc836f1cf22a6a0d8c72702ee2cfc0418b3b005a1de40378acd086a267c4d2899d0362255c4c58c2d03aa1d6c62c8b39166a37b46bf91eb236a1ef494a81ab055a10f43b941b18e4e05dc59f884501062cec0168779134a262c1b2417781062cec016877900de2b341fd8007167a36fc401899f134a2674629898b185a478440c83d70629020e016884d01061f2c32e863d005a0fec3bc8007191a2cf2041c007167a01bc566808316122ad41b685a5109a00b43bc8ca90cb9020e04181b1000e13cc37a8177167e213441594730b461fbc22f9032836300b43d281cf010605dc59f903328e505de0038b3d166a00b43bc83fb100632344d2899d12ce30b40bb8b370f3a0d8a0bbc831035619ac6f78b630243054c38140838362048459c884d005a1de40038b3d00de2b341fd8177166e1b744f581cf01050a7e17e8e2882ef0fec0038b3d100619cc1fd802d0ef2001c59e89a5133a259c6168cdd29061b042668c8d106205be0d582b70e050486426802d0ef2001c59e806f159a0fe43cf8b3f039e0fec041c803191a267c31e80af09c62b8a016c06f159a05dc0168b3b02de2cfc14f808302422ce43a6867f0896267c0578ae31d3e334c179871c82430484225415b8b4a1bac3f241218242056c59b8ab508275a1c4d2415b82ee00b459d829f01062ad40b78b3f109a01bc5668007167a1b744f587e50fce168c178806d080e2b8c0ad856f1ff904860bb802d1676213414f80830ede075423887dd0ccd020e0b78b3f166a020c584812106c70d8c59c412180de2b340b78b3f02ee00b459d8b350106112c4cf80af15c62694434829f07f621340908cd3082609c406782d30fc62ad4106824d058a08c42e0441399a63a7c59a80070fca1fac1698ab50dea08341268685044e1c7402783af062e124436d412180de2b340b78b3f01062c24225899f18a635bc4ab89f50e4e206440b8ab5041a47c481689ba81070a7c0168b3b02de2cfc1fd884d02ee01bc56689f50b4a2ad41068413133e26944ce895718a632ac0578869185a2e0c5eb8ae3167236a48f88d6f0106105423882d3049a11ac3938dfb0d323fd440b87f3024226ea235c7e50dca08c459b4415800e2cf40b78b3f07f601bc56689f503ae073c54d801101aa157c2354083909a0bbc9e780832939104e0378acd000e3e1459e429f82de2cfc0168b3b00de) (ReplayFast.packedGroup 6 0x6940f0811f15f907860d2827d035a02a40fb80bf03d601d40638e49082e029cb148ce7106238544ec89bf137a150488881e112b2314c4b6849b10324534383869d030e077442e41a584fa06b4054828303ee02fc0f58075018e3924a1781a510610a0e0fb827d10920a0a0fbc27d035a07dc054428384fa32840638f77284909f605f80f3017e07ac03a85ff04fa031c72482b908ad09f637381eb018e02a400e95eb03d602fc3b68c51044358d400341eb83d617fa0fbc01d2a9107ae0f585b520dd07ae2da92bb0b6a521c2da80c717de18242c0907309d503ce07980a8818f031c00341d1955a4a7c57e40c78bfe300c5e380bf0b6e5a9412594531c1e14643b686470d0e12240638b8c82d7235c5f540bf817e17fa09ec1050a0102fe08c8ee3027a066c05f413d827a3b8c0b5413d8bc61c9c794830f096a07ac3ad8edb0bce29ec44e830f01523b8c09e800703ee2ebca2680110c7a1ea40e841eb827a1c3c0ecd1a1000d02fe09e80bf03b207ac38883b10546178c2588e3a83d73b8c05f813d03b205ae003816b171d07a62c285790cbd076618b871718c106d613583ad07621fec18b95b5171e12440da413d817e312409e816b000d07460f4930082d709c413581f7272a00442be91bd06460ea4627413d817e3124003813d0ff6353c18b413d9e5205ac1da40bf817e0e9409e8f29033705ac003413d9dc604662db8006817f001c2db81f71dc6046421880bf058e568c926852b2c050466a3b8436817f16dc7718119015218c42998e1718c204f4342815f017e4c0209ec0e716e50496346813c823f0dd414740d58046009419240b381422bb204ac4d700e102360f594d680e317ac03884bd0d5e119a045c68d1e2d01de29c830301a901be20885cb0876229c098827d213d001663a830501660014255402d89ae1a9cad94029860611fa010c62316f5007e3aa821b08ce12f400f4007956a01bc08f8007167a00b457b8095159a0da420b80770042200c4ce8b8305fa0d1c07d8cc9166e326c0e8868524ee089c110802915c6323c4fa81fb167e30b42f787b5173e022ca1b8779024a4f4c04686f9062e09cc3c24095800e2cf40168af700ee2ad41b98803134a26744b38b830336025459b944303b1066e0cd8ab4812b02540e8c007167a00b457b80770f6a2ec49434095823e2ad42f78007167a00840168af70d0a025459f83eb173e4b44045956f0b7e50dc1398e9f0ef20f3204ac30f023e01dc037802d15ee025459a878504e6074464d90bd282a4f1a0e8c007167a4b24010419b95c6001c59e802d15ee0dcc03b8803134e21ac4ce8c2d05c2047c2f7962d098e06664e584448313106c381411f800e2cf44c08020815701d494d4077967600840038b3d0c362c243088b27005a2bdc0e8899d185a01bc20b883119d21de42198b37203e24440d4819d156900860168af7000e2cf44fa835d082e01dc0558b35100602544cf899d134e2cfc47d8c2d170621ac8f58b39023e2b34010875b2d2a31ac23383b715c614ec220843f1cee0c1463a921302ea1f52010c11f159a001c59e802116120bcc58c411f805a2bdc0038b3d082e01dc1ae80ab166a200c4ce8c2d23d62ce458c8095167e2e0c4cf8cab12ae1ed4010806f13ea00a48248d5315c603ec08f969502ee52a48998e510c162cdc27393b282ef01a407585ed0b72130208fc99d1706354c17e89a710d6267c65583b726e6110418f819b0a76047c0be85dc8157001c59e8077005a2bdc20b835d163227d40558acd00520bf44018ae3133e26746478cab185a00ec8f58b3f167219fc3aa90bb076e4dcc18e84bd176d02ae0038b3d00ee1ed40168af7082e0d7458c89f502ee17944018ae319460afc4d2899d166e0edc4348c2d10621de45d880ab20a203bc14140ab8cfa0c3c0108b09000e2c640168af70e3e2ad49b6827305c2080407392b7015505de0108b09000e2cf458c8b3f216e137203bc02d15ee2cec03b8b3f26d62b8c014817680ef00b457b8007167a2c640108b0906ba2cec0c482bb0332267c629841700ba255c4d2899d170630b44fa8c8f00762b344188779061e0afc18a88170e4e0f441db8c7512ce0d8c59a80770e8a04340fe83651ca20cec59382011cda12741a480331da50d96077806d1e9e168c044852916d215721b1cb3b13ea1a4414180ef00da14ec8318ab5128e24fa141c31105050c560168af707a22c640108b09000e2cf44fa89bb0a7601b4179c0ef1ca21a9215fc007167a00b457b841706ba27d415f899f134e0c54629886b1c26206215dc007167a00b457b841706ba27d457182bb060a0efc401899f062a314c47d90a4831300b457b8189077e0bcc5714189831209ec0038b3d005a2bdc20b835d13ea200c18ac99f00ba314c63284d885e7062413d8007167a00b457b835d00422c2458c89f5076e0f3c4dd8acd061e0bcc59a880300ee267c3a9826b12ae01f438f86691ad506260038b3d005a2bdc1ae8b1905760afc1db83cf159a0c3c1798077031209ac03e42f3861e08749b642bf800e2cf41ae8dbc8577001c59e802d15ee0d742e28ae283131d4c035826b089e1c843fd868b0a6a024c3c88dbc80432c64037802d15ee001c59e89f500422cdc1ae82bb1676121459f9443033226744d38c8f185a21ac01d8d5110622b3459c8779005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5160058aa4826b002c37b40f780162d3a07ac00b168d03c600586f881cb002c37a40c7929e001a05fc00b16ba2bbc5a492a7158102a607b86d281433924401899f12da1c1c55d8b4323d22b4a04cc49b1515025e18b816480e71c7c027871c80df002c1d1403980162bec57f8b0116ca328a00ecfeb000d004e18291a71c01003688d87208017002c8ef8012801700e4005806f003a55cc601800c80df003460180392c3a004c037834f18ad01be01c806f0c9a2aa2037c01301ea026401c80a101523c3c04b8acb00e601bc27980130072028444e8a8f14aa2b4c8b88006813301cc01c95270141025e039806f09e6004c0068e2d026901ce00691450025003603986bf000e00342db806f09e600e45e54073800e003403784f30026166c3798c5080df004c0378073160a007407a80a880e701bc009803909be29fc054801d18062484ab9406f802601bc0398b070b6a004c01c80a10016477c44e8f25158e2a5420e8355013101ce0098039014201cc005884b113a477c4058a951e4a2b1c20e834f015e49b2039c01300df46540098a7700de00e41bd8f2506fe58cc050406f98ae004e005801d00de00e40508af31562004c5648329121a439c5908c030429004e037800b003a2ac401c80a115e60efc208881300e617a404b8a9706e202fc590812d05c22c6c21f890d18a63b240098b1e817f01bc1664097812e211c672407380de002c00e8ab115e60d64005801d00de2ac4037800b003a00e40508af3077e10440398ce5108e2c840968f7b1636577c58e4073860a2c5c57983bf082227b491e8a9711e223cc62988fb121e26fc94d8c5d214a31d4735818080df00e4050806f1806211c403880b069e02fc1be8f0700e6031c47989bf259a18f40788006818f00e40508305243a3e64808921a817f01bc42388070016300c0af8039014214145628411017e3aa431e9606817f01bc42388070e4e0882037c00b00720284063814500f201bcb0e87b12b0a2b4c33f80070b6e3fac23d92690ffe07c405e406f817e0514063806f02ba03944a2415d948200e40508a8d02ba20341a7966111e626fc00392930b6e19fcb218f5e82bb5bdc55a40e5948217bc01c80a100160efc2088691110e0c148f2890f121623cc616921d1ad23f9c36f867d034a001c0ae9016817f031c03780bf000e039455981ad165d02fe0a280390142002cb0e80bf15662aa42da8329048102fe01c80a10016051403783311596025c61e800b00720284ac280bf15a506b601c80a126fa590c18280c71482221c0058145077e20048f28f7b121651ac5958c2d0dbe19f46f88f5f132905160038aad15fe031c0378039014216dc7f596f701ca2bd403c8ac51482590c26b8a931ebe295457e40e5adee2034b5284bd24d23fac2db8039012e191487080e508d103ce8c78006818f001c01c918f00df002c40980c700de0d3c51790db01e60d6440440f39b6a0dc455e406f818e00e4050800b102601bc517880d21b6104407988330c7a03c485740f38016204c063806f145e436c01c80a101e62d344df88f32e4503ce1df8411101204b41708b41087e3cb47d4406f81e6031c01c80a100160df4783806f035a05141ad83bf155a2a4c52a966115fa23cc4df92cd000e18f490a406f8072028407983051e0e490c1be80c7001636d45028abd168a2bfc1df806f0b6a0e4ca358c45169a110494b8c5303c2071494d94bd0f2e06062a781c680df00e4050800b15fe0efc5028f07165e030c47888f318a623ec48789bf253652f451184411cd6153c0c0806e828b00e40798f0706fa031c050800b035a05141ad41ad8072028407983052486031c0058813072651ac86d928f101105160d68145151a2adcb3090ff1a6906b65498af92cc21cec4d74145825a4a3c54e8a4d121d03ce063800b00720284282961d01e628bc1a7864d15522b145678411025903ce005881302be4c02063c00b134604dc0af8030817f01cc2da8135012e19fc05f964304763d7a05fc0390142002c03c850515522b1c56285a115aa01141708411087e243c4858c9d185a36246f882270ef237f482d4073908e202c99f8c030b6a179c8888ba1284900e60398039063602fc2ff80bbad9e001a039c0390016031c44e815e807301cc063800b1026007405d8ac515e600e4520814506fa203437790da8073001c005801d00e602ec5798ac5061e204c06385b72d4a092c3ff848f21b6211c99f80388177002c00e80c7017e22748ef8ad315a22b245548231271618f486f8006813f07bc13b4073817606b405480f300e61a4421a809f018e02fc0af8847267e51bc20b969b099e36045698ce522c907ae23e825c817702fc05d80f300e607863e4800a81e701cc05f80c7169603cc5a684172c462ae2079c09f018e2cac0398691086a02fc0d680a902be211c5688ca119ca5bbc30b8a9e80e702fc079801d2a9202fc21a80c700e6115a0d2cb4314822a8208fd4930d91027e06380bf03d60a0c22b80bf04fa031c141811f035a07ac04f80a903ee16d403a8e4906ea26f46c9863d17de37cc728911124ce03bca46933722c212dc11e842d075601b208fc0bf04fa031c08f8e97050607dc0f581ad015201d4724878d04622bf47fb837506b223c44de834b1fa6276a08fc28303ee02fc0f5827d035a02a403a80c71c92) (ReplayFast.packedGroup 6 0x16ac0b284df0b5221346918a02859f08a430242c98b160852114c49121b9084e04e81cb109a3db20e5c09d0a9214cc68d81a482eb19ec239409d806e02cc032815f038e07dc0f0840d013a05741bd83b902ea15240d686910e5e1cb44ca91eb1aae26fc4749015201a05f6015885482eb02741bd815d0166078420681c702ea0c540d28691015e24344de81a503c207dc14489f311d201420bac7271ac9027604e831526a6152204ec0b3038e1c9c04e817d1ffa05d410a417d81660784206803700ca057c0e381ad0e5e1cb48f589bf138a23cc80a886b01660784206803703ee08541ac82e126ca05f204ec0b303c2103401b806502be071c0fb821506b202740d6872f0e5a0b844ca91eb1aae26fc4e2822911e64054435817dacfa288c0bf844511320434457847501fa5b5204ec215043602cc0e38175013a57c42628d9082eb078420680f705e623cc4df89f2813b1c9c2de40658e4e18240ba817d00ca1b747fe85c1043605c2032c17d02ea0274304872703960bec01b8e7b04ee49341f383e9097a3d6421c80648397027407b81e1042a0d6411880f7038e0afc0058bbe82fb071c3938609013a05d46b281a503c2057415d837b05fa1ce434881f70e4e105c0b6887b11420a2410081db11e63ff407b8913175205f410988b710b105d604e8609038e1c9c29981ad034a0afc8f589bf11d2052425e84670c121c9c04e8533034a071c0d682bf23d626fc47481e111e6052425e89c510d626f447d872d0e5e1a440ae837b24ee04642f380cd105205740fb83b726e6110421f828f064a0b840ba85e0829317b42f180cd0ff23d5c35b882902ba0dec68c409d8e4e027429996cd034902763938609013a17fc6f481c701ee19cc0c08149028a072c08d86b702ba0854100911102ca133c4a18bf88293033c8888164819f185c0c0409d8c1217fc393809d097a052407b884d038e002c20482150462387c4b4896711ee270416486a3059e11c403682a5109a118c0e781d7028a0d7c96180b304c6033c00887cf0aee1972238c1d508c711c4330840b1a8d0b3e42682f10fc6219c7ac42c9897a12d435987f90d060b2417895b8859321343f38ef7059e0b2423882a52971102635386ad040203dc25e84b5109a071c10a82311c3e25a41a184090fce3bdc167847108da07540eb84490389102616982f1049a01b41a7840906e9052625a86dd1ffa27ac0e7808f109a19843339009253a1f4c9d58d170db102763048727097a02740d2939702ba4de405980af137a21340e381190bce05247fe80f72a2618f42318e790b3a4314314ce450709182639386088bff1c9c2ff8609862a35942a445ff838e1c9c09b835101ee14cc0d68673034a1dec83988210ff221140f084bb035a03dc35b821504022f3a2fac3b9016516f633e86dd14261ac214bc3170022189414b85bc8bd313141c345dd842a03dca5381c68bab08c4b9845cb84ae29720f5c2b303d5170634084b50d6116fe1db83cf105206922dec19b076916de2588d908b171b742c545a1aa1e0c422cdc51b070d165634087fe813f568caf4809e8b17387c07b445b8dca116a2c0c1190b01161e08c801d0b0316142c085e28b0b0e1cafa80068b033fc4722959d0a4915f60ae837b16d915e634495ae8aeb2bfc51d8afc8adf2cbc596872b166515260e381ad0e5203d229ecb2d0e522ca229ac675164114ce0e3872b035908ce26a892512521204119832a86d719cc3c78c2486a30d44718836a86b30d741ac8214827732dc09d453185fe37aa297c7bd0a921f0a242c119090914b608c838685d31dcc174452ba07a03d2294c06b235901ce045807280e33d5c03840018e56000221ec64b0879149e033853c800f18c400345258c5a001a0b0c161000d148e296800682c7058c003416982d2001a28cc629000d144e293800689f3192400344e38c8e001a26fc645000d1376298800689b7193c00344d18a46001a266c533000d131e2958006898b469400344b18b7a001a1abc41710390a7e1ab829e845b108c116449fa45e127a24ec0271115125e3be93e082ab041c0aa449386d24122247cf4702b912164208e4088fb44ec0d2447bae1603d2239c02308e5093e962824e88d7009c43e446980d63cda22fd42b02c9046e1bc811a84df1b94137444b8d06260a21ec5b51bb510ee3708d1488671e8c779442d8dc2144a20fc6851069013e139804e882b281c07a41bf837e06b21fdc759083d07fe34181fe87f31bc40d643cda28607821d8d71f038d0eae68481f68753557405943a5a9a2071a1d1d68901ed0e567b38214872718440fb43878c56001a1c2c62f000d0dfe319800686fb1844564400b801641f21bdc00b247d0dd6005898486df002c6d84037801600da026c00b009900d6005803486cb002c86843638016512a1adc00b098902e600580b886ab002c35040c1801603021a5c00b17290cc600594308653002c97d43238016515218ac00b20fd0bce00596fe859b002c80742c7801650fa15fc00b24090aee00595428573002c994428f80165512141c00b218109f60058e8a84ef002c9b6424b8016528211dc00b070d0886005884e842b002c55f41f7801628220f0c00b1601071e0058b54838b002c1c241ad80162d620d2c00b16b906060058b1282cb002c598415f80162c8a0aec00b15ad)) (q (ReplayFast.packedGroup 6 0x17fc7a7819a8bff1334345871c846f108c3cc82370dd115262588548891702bc98541b98686131c9968007070e06e424545e189ba10da2eed26902324aec15745bfa54a20bc2bd88308b7b075c2cb84c726f203740364597aae2494400884c509f20e1a171c4dd24a20ed203dc8dd129a0b8c03d807f0c85162e641868501161c7426e84cd098e10dc0089379012d15fe3c5895286871a143d383428aef12c426f8605070e197c2738e60896712cc38e45499e9e147434596d68a3b1c7422784b3898e01b224cd2e32e111246422882a891700449c1841e88e3041c082804c88cb2224240446385fa2454449889122be261c4de895512e21ef46bf8b7b0d3246d438387ad225e081c499444b829602da06ec1632a66065426280dd08731334003442989621492206c55905e9102603681630a490ed626283b389ba0e9e2718386872b4ed40758e5086db0f841f193b4868b131c1c341678c7a059a1a1c4dd0e390c2e08c907285932d343958b5085870c6c1b68394855f066c292425188321c0a109c30b0f7105d600d868709ca55bc24c415b8c26051207ec60f02c902b627c809f89c60042032c4f913d50116426859d0afe4752010c72700ca008404f86091a36069429980ad01fa0d140a28045109a0c244f581750b4a056c3f782c30022138c0fa857f08ca0e1c92584c482eb085407b8231038e0604a41896906860abc1698174808b08541ef830f038e1b7437582c901ee06044b482310686084c034806b068a0514022835f04a2080419d965d2a1e538a1a2c3df109a075c1bc81f5086e11ba157c04506be094a109c6eb109a05d417882ef00da0c240ea81f5002105d61ef836706a903f60ae809f0042182468d81a5015a071c39c8533071201940af81f70e4e03f420581750426051494888eb12ce25c418482c913d603dc33982af0b5216ac0b284df0a4a05f48b08ebb0d910c56aa68ed486132134148c4f92609084e42681d703ea084c00884f91dba076a109c1d7109a0bbc819956483eb1674271866282eb03f421284230816057404f80210c12346c0d28533109a071c0fb83b707ae263c1a4855f02ea075c9e7801103b705a427c81af875e1ff42924175909a05d400881cf038a11ba0bac2ef038a11b207ec7270042027c3048d1b034a14cc1ba815d05fa02b40e3873900ca057c0fb81f502ea0f5c4188d57131e26fc4798d97202a0d1c07d81af028a369407e81db08e906be0e381d7042a17742c589eb02d213e40d7417585fa213468d81a50e6e1ce439381f525220c7c0a281d702ea084c2d58165049f137c330421385fa3f5a0bac67902e907d61c481f711d623944b88c2d170620e41a283470c7a03ec0be88930ce603dc36e89eb02d2073c0d7c429038105f62d487f10b5e16b41c3851b0e1a46240f181ae813f008404f831526d6152204fc09f02ba0bf41bd82bf03c2071c010806502be07dc393869103ea06949b585bf035a26548f5872f0e5a355c4df88e9202a402c0be41f582ba0bf40f081f70e721cdc15d828902da21ec47490150056036442a409f8e4e00846358315034a0c3c15f81e1038e01940af81f7013e16a46c880f7001627cc4df89bd1b2e314c6c3898f1d4a143a04fc727004231ac0d28533062a0c3c0fa8213019a0cec188821d0612027a0fac1c70e4e008463581a50e7214cc18a830f057e0e24032815f03ee0edc92685a303ea0a446f491dd0aba093c07b800b098a144c7b88a6b03360c1c31b83b50a4a263c63b83a1919e0a9c12e4291857e071c2a984b30522066c10d81ff1ffa089c07b800b2dd10a4618783b5000e0e143fc84c518ee086ca4d41f5a49a168c12b83a1049e154c00383850ff2131427c84e3043607d4529424f838e37a42ae80f70016146c339893113e5084e393802118d606942998315057e071c032815f03ee084c31b8859049e095c1488de923ba03dc00584c50ce63dc44f98033137a11dc4b683a70e1a146c0034291838e093c18782bf05220e9caf48c71106e31dc31443a7861e0e9c0b1819b02d21a0c10d83112a1e3ab41338a53066a04e4036859709c6197a148c1f708ee123424584890066001c7b882c502d203dc36e883a849f0c3c15f81f7075a093c1d988370896066c23b80331ee203dc36e8de909124822109c727004231ac0d28533062a0c3c1488213075a093c1d9883708960c260b1819b00da144c2d184b30ab9084e1488727004231ac0d28533062a0c3c12b82131ffa37a40f7809f02c60bb6af9819a8427069415f81e1038e01940af81f704250a46393802118d606942998315061e0afc0f081c700ca057c0fb81cb043a0a947fe8257042703dc00586731ee227cc5358307061226fc4de83d3128225b44c785df0e1a24b423a851d2415072e14882ed2aa905e69e78010815b14cc4268075038e07dc393877900161b744f587e70fca065c17885a30c4601b40b9898e813b183c0c040218426069418a81cb013a00dc0598065038e1c9c204840d0dba27ac01086790cf61bf4380867d0dba10745bd815f03ee1c9c4df89bd128223ec1cb838f02f22054358898f093611d405685de8043065c0fb87f7122e23fc4df8439083a0e5c1c781790042263a21cc917137e1bfc5bd440d881202cc20e81c7006e3dc407b440980ca057c0e5809d0b56059426f85a90a4a) (ReplayFast.packedGroup 6 0xeec0a78390800b2c141ae8d07133e26746168b831d9e17bc3048adf060a484c31080048c131e0c58e86850ef2549426f85e98bd2131c266937300da0abc0b195328bf7131c23345e997ca17a22fac67f0eaa0b8c4148597098e4dca1ffc4df09620e7c29284c702c64dccb4a41af803a06bc1d2439b860a484c48841af835e0e6c3be85f503c202cc6f889c113160ffa2fcc96d08aa3d022fac77d0bea00748e3877d250d17d69438af08aa74a1c579439b803a10bc0d641af803a154c0d7839b003a057c0d681c70042154c19480f51e6a25544b587ad08ab146c1cfc4df09620e1a1cdc01d29a2154c00e8455035f137c25881af0a4a0e6c0b1937e835f349c25881af10520e1c292937307de0e7caa685131b220abc34181351da9115600e8389070611542c3877d0aa6137c25883870a36186c585837b24ae3b9440145878cea2c6c564866d0a530dec4018d7d133e26944ce820f040e25b44c58c2d03d5115618783eb0aa6137c2588c6b070e14942aa808d0ee214a4150845506690e0e588801d070515f60c08165003a18a20d7cc59103e058c0d74579803a3b3a2acc033073102360468c6a8aa70074767855283d735fc8f5877d252a06ac0f54553830218a40b244adaa1e59748c3445597160fac414830f003a115409c865f0ab20bd42b98771012617a4133955488ab494ca8782af898a0aba1f6caf9168611545a24029860200a2193c0cd04490c76266862e8307060c18e42b18c0a181c27285792db105262638007022f18240b4879e81773d6c563408d82c6316200fc5eb2232001a00ec0bb003a007c42085a50cce074c6538820803f007405d801f0b6a394486b911101d612b4070808d1ca2444425680e101d6435c03685b507da1d6c34682690e3e137c6f385251d224e9a046c58700da0c5c9b98267075a137c41b8537070d007e0a481170232007c0ae81e1003a02ec2f385e307da033407584ad01665a5413f80e107720a54346857d17fe02344724149803e045c0ae82fd02ca06b415f81e1003a02ec1ba81c7132a47ac6ab89bf11d223cc6a98105056212ec7188c5902910ac60e391eb137a545c4b689bf03ee03d41b2962317c6245c15881e30bf617e47028458822f007405d801f06ea045c19385531e4a04642f380cd01d64ba4b4a455382320fb664b8a2d26e90c9e05d801d022e047400f8375158a2b543ef8acb1006267c4ce89a711f630b443583270232179c64b80cd01d65a541db937308821dac792904710be0e4208bc5870232007c00e83750bce325c9b9811681e741649438ac4803b121400e408d985a532200ec01f011a05740f080bb057e154c00e80b301e6046400f90bb1cce1d5433f926907720bf41ba85e70c86033407082690e3e1de4a7b953e803b0fb400e4553835a071c8f589c1131626541ffc0210487361410a408d8176007c2a985ef0b6a394488880eb04865a543ad808d1cce0ffc14a85f50cfe3c0417a84df0cbe4c6429245f5a23249cc39145b989be18b22a9c0bb0486154c1f68119003e42ec79283b706ea179c066908720c1154e00f8375100626746168243017600740bbcf390c7a18b200ec1770b725a543ad801d26e502369be8ee301190076263801d24a20382121c0bb0aa6090a1f6c11907d9154e08c858707db178c79d84bd0d524dd2121c01f06ea200c4ce8c2d04850f0608c9064848704642f19119070e064e31e93588177193405d88410b4a06cc3338191078102ee326801f06ea02ec0f082bf035a064c32481648327057417e8145251a23c44798cab137e47ac0e381190bce03340c985f5063d02eea5780bb1339064e862855303260fb495982428aa75a54a998067048502ee61680bb0c9a007c08c85e30bce12b486280070a4a137431e84f900223ce42a983172bd102ee00f80ba8b1f163c8c6464d803e19241ad464b8232064c0c685810bd5154e2a993728c93046472884df218a14920f5c1eb17c5180e32c8af489971044575401f8996007c8d483eb0232131c2c2801c8997132c00fc649003d122675a869e803f007c038c11924cd007e038801f091116060038ff10a491226244823d0bce17b49c084b726a635ea291cbdd0c05007e0778071003e08f488890d700da16d426f85811ca60e1c8b08d051c8912267ab9072803f007c3228116874f4394811882e8703148c1d34071891220a4038835b01da499c1c085ec8187030c5754455882e47aa038c45500e11226789864b0b6a178c41489df091251a2325ce5101de4dfa324d69501de0072323c1632b45132e1f58586891b17b42f38381891a277a00fc01f003a03bcb4a83eb23520464263858486673ca48a3833a803f071c00f80f503c2105c9a981ad05f7588c10a40958c7a14b2034d7590a49007e03490bb003e0e048d44069838e01a40d68f5703c2105c8f589bf11e6365c83990b70302051404a8165251a3c3417d8d9101ed02567ab8e5101de178c62c84ca80d31d7c7ab846700e20254414806900d60ccc7ac464586b22d940f045538232007486280070aa6178a321c06d0bce064c4144633816600dc97b4631830203d43c686fb004219cc623915f02ca126c8888330813f3b7c04f462f895a2632316c11922360e1a088c821104a0a8c1c38525179a0442315c4dd070d18a6307815e8c2f131c391460982c6))) (q (q (ReplayFast.packedGroup 6 0x531c6f840f9a98e18442294083803a597c00e83cd005200740418b2f162e0d744018c2f15c210443c58803133a2e0c16089108107531c00e8f510c22020a04fc75b077601ac23340839cd615fc00e8adf06ba0eac401899f133a2e0c1828dab1c0204f448a4029813e07dc0f080f502ca051c041815d005226fc4798d97049203dc33580f884930e0c021402982ba00740af80f5035a078402186fb03ee0e0c01480f6831314bc2694029a38620bc8238c670052258c2f88cc28053100c48c83990cd616ac4ab84f7122a01dc01484a1111e1a5c2a18520828f027c0d680430f060e0c07b409f803a0f340418189013e47cc0a341eb898e15720c4c09f008600744f68b1701062b241bd8803134a26744b38b83070625cc58e80f99336301c413409f8652010c3c180f9013d051e308880306d22b2a07cc78307065a3204fc01d07062c72041c04307d631ac04196950e22191a041c3eb061e31acb4a875d02c617a4af4809e8087001400e8043010603e40f081c7035a03d4059841108aa3862099c4b116e903e60c480f92a4e2b9207cc4f301f22794579902315fa2bfc2ba837b158a2b6c3368d7d231a200c6469229040e15944ce8545094216443dc893681f303e40998249028e07ac57441478266092427994c30e52051a124c77d2a6104ce575813303d70dec9af418983122be48129286831313cc0c48af320462bf457f857515b654fc4df89bd13822564647896d131635746bc88030f5a2f8c3dd87bd0ac2096c12c859104924e8a0c4c4f301f206240f58ae92baa0ec44ce8c2d17060e9c43a863d09c24d5c949837319fd07ae18d877d0e5207ac4df89bd13822564647896d131635746bc81270f5a2f8c3dd93230ac2077445d41eb8efa54fa0c4d28702672d4c3368133137e323c0df88028267570c57583a70c7a2dd464d85a901f64a4c1b9801281f3265c2a940838086007404181e102be26541b28165016616ac6f889bf006e245a041c01d0652438c3be92870799010e00282fb003a04cc02180830aea12cc0104083803a001417d813300860e2427980f90106071c07b818903a317e44de4189838e03dc19f81e12b8617bc4188d7f208e0622041c57d01062bf45a58ad31bae064e4ce8c2d2265020eae18e4901062be45a08acf06f6375c8c68c8d1946267c4d28a1d0af625b44c5896711a21c1c99191890d85020eae180832986570c0a3c831208e106c1bd918d245232c425382aa81f3570c0d6928715fd010e1c484f309c2064c01085750a6a57648988b5f133e26944ce89571956262c4348c2d03a207ac5a18abb0e7e1cf4170820d23ae0954113804301f21de47d785890a22126c34d925d0ce219bc23940f996861b646d686db0d36051c07c849c83d71df4394872d23d6411c5cc841b0f8632c415541d19956255c5a98b45157a1cd4336820d1ffe401c34d846b01b212720c9c323032607840e380f5092e08520c9d13116be15f44cf89a5133a255c655898b185a064c57e8b4315a62aec774849323d2083460884a10fe619c42398320832725b44ab877d2b921ef40e882df17323ffc0f54133a4f6007400282fb0266570c72481930bde0e2427982a103c2071c07b833f057e47ac6c08339137e26f44e084d51b2e25b44c5892506961c1c99188d123110a8672485ef09e600741508b1f16862d2c1d8899f134a255c4c589670d2e1eec6628563094e11e42c8892712750ec61d8880285430a849438af885430fac18782a123d626fc4ac8c8f0d32200c10094aa85430fac187840b24b2095ca178c0b12de25646478bf1100608045b0413387d60c3c6358e75054227ec19a84ad0266426468290412ac655ba150c2a118d5064e57f81ad096631ac57f81ad05f6001473a82a10326528c55e42a18542487c1cf419387d60c3c00e89fb066a12b4099819319350bee00e82fb08c614a429e8b2e8a530bec00e84630a6a1844010408395f60dec0418ac488c70e2429481c7132a03d41b2815d02ca057c2d58463035914a62c38b2d165e2ca481085291595161e7a886110afb161c58f44b3ab864a1a17dcc6b096607840d680f5057e0bec0e344b3803a0f3420b8727003a0ca45148611132e49045584329803a50ea120c7550bf506be321824a800b06bc120800503c219fc3aa81ad0bea092c10a82e1016620a423383b70c2e095c8614241800a0afc2598005035a07840d7824101ee1e0c194815d0962137c292814b1fca0ffc0594329800a03d412080f7035a1e0c259801d02be0ca40d78831137e256496e87270bf50906259800503c215f4059864902ba12c426f85250296546447d82408c9312cc0d7864389620e7c26f85fb2b96149426681610eb515f60d78643096700142be43ef8cde19c40598c2d170639ac823839908e22304988930887071a14259838309f2138ca9283bb00220fbc0b182712bd21c9426683168bf717ec1cf464389be12ca002c005003a483a002c41700090e0e3d487a7070618be27c80108c5b186c58646098cfe1d542ff83bb098a05842924005800a30c468344d389a61f0a259c685070654942f443838f521e9c0088169070a131c3879374800b0e0c00e81af000a15e4683899d185a12cc4ce8c2d07fe2e0c79c81a906b2186c7cc8adc89671e2c2f7891085830d7430882c087771d6c259414f9132) (ReplayFast.packedGroup 6 0x2c5458589e905822aba165c0050c220a541ba806f16520b164f88ab3058308347c2899f12ae314c6558fff1ade24148f89007021a11ac2ad42ab83f62be2151c03d0543137c2588606852b0634308861b15962b1c124d0990dca116c3d2831283270e1c26682ae82eb13340ba418d84fa02341aa417d909a1e7434286e50b4a3a147c38f1505de01b40ea950b03ea18ba0b3c00515f22d2403a8b76800b001468d818d02ce12140be4167832609240b380f502be05741b28167035a08540e38ded12aa25ac01087ad0a360a542d5839f02c90a56300821484b721b434c957503dd096672489b884931d9c002424181ea057c198960484670de474c41f1831650e40f893b8845312d40b042118d0e066a0f9c4b125c607aa0f7d1eb0efa102c2e58be283db16d40f941eb8c5614940b4801083d32b9456f8d4515b9079e25883870a4a0214ad441d1810a0e1a0dfc1190639059e0028d1b000a41e40df816683832c8430d808d1621059e002884502fa3b3c13e81d7005e3da44ce8c2d0382059c33041c1800a0f940eb884509220ef477f87710b3210dca1141bf800a21141cf84df028e19742a88228835f35fc3d6863d0b35064e83c8004832310f42da8de70ec506368fa800482fb00144228ef50b8e04644108d1b104a0a8c90f83f70b0a4d22084c89f08060424221414f8d0a0a4c36986d50ffe139c1628f62827b4584b13846929c504ce3ce92f48223089c97a41078ba20d02013c0270046009492e89dc80630e4c4f8402b857e20c200ec99708a5004e27187b2800b0014b0080051082413c01881c7003a057c0028365005603dc0058013020e00dc42085ab0c661184318410782220592015c03101ea0d940e382bf003a057c0f080050d76004c015810702c900ae01b80b30b56245444987f711e2239447f935302ba0dd41dc8d5324ee40345159519071e00ac849825b204e22a2089ce290d9d00c601880050223210425884df0221041e42093530962137c1cf82cf1cce2942018c5790062001204dcb1f0cda2c6a02ac66300871ccc29240318b4a21044128821194e0644333401b82d213e42924013a6d6001600d81ad03c2001407b801302ba332410a4013803606b400280f70f060afc0f0801300621d544188c6b137e02cc47982f3042900c600d800501ee0afc0d680430042071c0e891ea800b010c04680048037006c02180051e0e023402a961d06ea00c465193d080ab004c021824100a90236270814680ab006c0218013000a015478386452361015685e86e109c219f436b908d171a55bc04d80911a0a044c62c81d303d1006e00985f50c8a006c02a80430bde0014279801d2b86023408389e515e62bf457d8ac5194619cc40182fd084a267c4d2899d23f2003c4b38c2d0b5a054c11986c0820f015425940f98326200a046c0552b86006c1c48043003a2bfc5028b5316424d1c5a68ad50ce620c417e89bf137a27146ab88e9122e25b443590ed09be05f202ac0050086004c37081ed0b7612e418b937300a9006e00d801280ab1b84270867d0e2a0b2a021c645003a010c0f081ad02be059415f8055016600dc04681c700261d540028829013e46a4125409f8b3e12e40f5408d8b5607dc8f589bf137a2714479901524c621ac7008d69020e041423a88ad1ee6085202ac0130bea0afc00e815f035a07840fb8013038e015400d815c80ab47ac4e2886b0b5626f493189bf11e623a417e91fd1aa649dc5419517122e402c0828475095219cc45688c300aa0724712823880873214046842b0026010c002953f1e721de431e867f0eaa1c7c38e8829098e137414a91a900da18245238191031a57b40f781c10f0e2ecc2859712811b004c2fa8043803a010c8a1401b861e0fac0468c6b075e57a400d918680870ca400e9285132e1df4a4c401b8ed231dc41b801b0a6e0e12009c0130266027a009c13301ea06b40f08013008603e405981af01ee3f744df88f31b2e380466280fb027904ce5b281330086004c401899d185a06fc5bd814e837f04cc00280430026200c4ce8b83185a40ac270868519fe053e1ff8ada828f12c426f8604827b132426f860a826703e40028013027a200c4ce8c2d1e0e3ce431e8ca3100626746169047170617bc099839b15cd04f60df8b4515fe00140218013100603e44ce84cb185a31d4575801d1642200c4cf899d185a2e0c09e8b4d0cd600a65758a050c4e0c149098028827b13843428cfe81f3004c1ff80428107111452f84408053174448a40138106027c04181ad0052004c0b2801d02be16ac07a800509e607840598df1138a21ac4e0898b137e23cc64e841103ee00dc6ab89172cfa4a340f3866b0cde04142808871115e011c02a845905c23614349825480ab0b64834817f2da9004e0418165035a00a43c4878b002626fc02a809f86b2078202ac165003a057c2d580f511e600dc48b967d0ce20152009c1e106b203d402181ad0f161e240f08e6b069222b405984110afe43943c180f70d0a1de400e815f0b56004c170824b013e05cc07c890b088a184c0e440f9806e02cc5c1832d112659f402ac66f08e1004e01b88ad116a02cc20885ab03ee03e44aa890b0c2617cc7cc801311e219c428088fb029e015c02a84a70e7a072434f8d4d042103e601b83ef1125020e014801d01060f3400e80f915c2)) (q (ReplayFast.packedGroup 6 0x8344cf895718a632ac4308d6f23e22d4c0e48727102e03ce07984d88393162c641922509f207aa013c06f0b920424401899f12ae314c6558027039202bc6b78209102e20644dd91f10569082603781190e4e01d4342879d0e3a162c88c8aab0bd63c9419341c9800a0424a5f4097812e004206dc05304120b6c7d98325088e0c0c0e4889701b5044e42694f125c503ce0c28187064901ce002806f0b922b644ee8acf02261ed439d8803133e26746298c2d103204641378435082e33a40798505106218f43428779070e14940f584c7099a058c0cd807300b601b2137c9a10e76200c4cf8c531032267461692a5170626944c588fb12ae015e0c3873b041e1fcc33686712426070445388d11206246c31c805704be0f6420e829d1f31044e0028acf10062674616899f18a6255c4ee8ad900de172456a811902262b143ef914d19d220c463a805d0c7a1de41378dbf103214142928163041e19a482e8edb00e509be0378119170630b435d80750e621d14086897b0f360a9c71481eb1e49044e401899d0226001456c8acf1006267c6298819076e36fc56a899d170630b44ab89dd0d7601bc2e4884d041e1fcc82e866d242638a43ce86cf08161074561858b1d3e076c76d83b5002207549e74113800a2b545c18c2d159e2b6435d872700ea1cc43ce858b15863c9420e9213022508e62d286e50aad083e0c3869928360a2c26c41098dca479caff80490f4a09bc742807b85de0042037c375000a01ec4de898711e201bc07a81a5021206b439d815f02ba07dc11c89b312b2250410782fd24264a9406c81c10262127c31a84a70b5e034c2ef4239800a06940fb890504720bf490992a50381083e1ea820f22ed08e66b7845d02610706201857f196243c203dc00500de03d40d28109035a1cec0af815d12ae314c40b85d71fea0852037c06f163604245908375000a2c94564873b13da2684401899f12ae314c6b7881907ae2ac48f884d880df01bc03d8acf06f6001457c8b4913f201fe4018c8f03f501ee084806f00f60014980837b1006267c4d2899d191e255c4b38c2d199e01fc0e093f921b507066298d6f15fe2d3435e866b02a61c6a03fc37b058901ee084806f062601ec30d807f27f22bc404683cc80ff18440e08b2e80f70014037831306f61aec0848a0d16b62c0c401899f133a255c6558fff185a2e0c249904728b60bf493b869518ea402c1a48081021a230c608823880df01ec85f806f063a04241ba82c080f70014084806f063a10d4279837510060b044cf89a5133a27e45a48b451682314c4c58967185a24148f0845d1e5a328c098882f00fe15c42bd86110d8e1f0c118807a80ff01fc8978188858310d4401899f12ae333c16282fd1006267c62989051ade26745c18c2d134a259c4c582c10d2a38a41548b4d0e7611740988853064315fc3de42c5800a200c4cf8957199e267461689a512ce29e45a88c291062493c417866b035615b4083406f821201bc767835503ae15da037c37500de18440468b2880df02340028611063a0b14037431d800a0424980831392ea0234b544141800a534a084c375062604240a080f501ee19ac0af815d063a17342ed889311ca0c84194c20d04290c761898141021203d407b815f02ba0854335820d184630d44aa85cf11250c4e08482fd02b9032631a80c881b30f5c31b80d921dd0ade1ea820f233d0a166b98d6d13e60adc29c417382e63b6c26f84b1022f045c292410982122b240a089731d262c6c58e8005164a27b4401899f134a26746298967185a2e0c6b78153050a1fd418e823787ae42246de4109821208dc85f42ab82c63b6c08b4237821208dc0028b4913f21844594861f153a0b0c4018c8f09be232c15542fb8962137c2d292350cbe149442687328213050411b810905b218b47b4899f134a26744b38c2d1706314c4828d6f12ae333c19142d9800a5442084c141046e0b6417d810905860504401899f134a2674647895718a6259c6168b83199e35bc4828313064719ac0a9831d8d2a2312189c1fb23ce2bea084c00516a200143358a0d0bde0b0c08e8803133e26944ce8fff12ce30b45c1815305fa24542d785150d2a042217dc2370586050416f8803133e255c66782c11c350b7e002806e85b308dc0a0837505b2200c4cf89a5133a255c6298967185a2e0c6678d6f120a1a5430f82a9153d0b660028a428597169491a866725fa4b8a11bc975159e050456896a906ea200c11b899f133a30b45c18a4b05960b3e1ba85a50bde137c46597130fbe3b6c41889110ef2484c2a48f2485970014629895715b25c6c5678075135605f62eb8696828305040ae818d02fa03d410a824f052b00140d281f70529093e42681d7049d05f60a0815f02ba03d40c681650b56183c0c082cb000a057c0b2860f030206940fb821502fa0f3415f88b8859700140d281f706ca208c8f381e0852b0afc45c81e0828300140c6829513da2b2458d8b2506ea0b2c1248803133e26744ab8c53195602bc6168b831ade2b7c558939900960a7c8f88c6f257e2f0c16a8695019a2bcc1db810d02820d22165c29506ea2c6c0c6811d1d9e00142798b25159227b43da8ab127323e144cf89a5191e255c6298cab10d235bc8f882d503f60fd20a0c84d03ae157c0a093cf27d90a56002818d052a0dd430d82cb0492) (q (ReplayFast.packedGroup 6 0xc960028404858f00141634323800a53ba15cc00505710c760029514850700141414313800a478a172c0052a790b6e0028a0c8443001411042c5800a2d5a0d2c00503490ace0028b02851b001456c428b800a2a9a12ac005164908be0028b5a845700145a84223800a2c520f5c005166507460028776834f00145a4419f800a1db20b3c005158104ae0028aee81e73a849c589bd23125a8204ac5b502560aac21b84db01e501ce002807316922b3c0138095168a200c4cf8c5323c2269c43589f900de17240b38af904462ddc3a084d917321aaa0b3c00516822d147968b4910062674616882f0c7a00045a18ca30816267c0578ae50232028e29681eb099a131c13880a2812b0014013807316822b3c5a4806f033e069ca198e49168601d40b389b5135a25c461687051d42146c04a41a7834e340a0e4cc531a7a2ddc2a7899d185a27fc735901f0806246c497874900a618e20d4c56b0e05069e00286fb00e6067c57c87b5159e2d244fc8c53195634f45bb854f0a564afc0c2828d127d067e0398027159e01bc0a48005109a2d24401899f134a02bc4b38ae502e650cca338461191905ce08c82ab025617840034149909a051c26f86610cba39e491a81d50b3a32942758a7b0bd904ae08b82ab26f20ebc21c8316822f1d440a4411385560ebcaf4843725c603ce26e837e81470c5c7c040839006267461689a512ce2d8c4cf86bd0cd6255c6298087134e21ac05189cb083601741978082814719ac0a98b63055202041e988e11bbe36f2043c74710320a2c34c40778b6a137c0e8814680e701bc2e4802700e601dc0438803133e255c6298cab199e028c07984f502562af2079cd6f169a2ae44d0820d23e203ca051c0271006267c6298d6f12ae333c4d3886b133a2e0c61689a512ce02bc03781130146045c0cf8aab155a05cc1e78c690551067e6298d6f015e32ac4ab820d033e2b6c0b98322822f19ac0a98b630f6a04ac6298d6f15662ab47358d3d118a0d2417286aa81472bec55c80a31a7901ee426879f0fca1f9c2ce807a8227044c42682cb0b71044e401899f015e044c5558ab3022e40e2089c803133e044c095c957041a0f046114113815e2b9c08b83a2810f001403b8073004e01bc980971b15a2200c0438ac302562b2c08985b9100626944b3899d185a2d8c5c182cf0899044e03789a512ce009c568971b109a0b2c072848f2c1e13243bc8f8726f2044c6f9412b900626944b3899d185a054c554899f12ae42844ee812b158a39ac46287df00b904aea208ac3022f213408c801b246a48c427192fd0021021e0138ad1100626745548b83010d036e42682ca814316c42d98481246a13a4625407780e6009c03785c900ee01d4724880323d2267c4ec8861157501de03a802715a22b4c5549315100630a464680a1133e2674117822b12ae314c4b68c2d25ba274c40c8bdf10620e2c4994073800a009c5a8866b15822b64037880308fa267c4d2899d134e255c655886912ce30b4435807700e629e462f4073800a1bec5a88ac12ba2308c2a6866b02a62d8c3938ad90b921ed40398aef034e2c0c06d8e6b16664df426f811681b70cac4bc874b07960b6c5318a0b01b604ac12a41a7800a2b645608b512ba2308c2a686fb0f6a01cc506843505fa069a039c005141a01cc7f0884280ef00145a8866b02a62d8c50694ef0c1a3234418911f035601dc381418385fa060c637407387863fe2013c005035201bc08c80270f6a01cc2e482b30d0a07242668381070e001c27c922500221c7439296fd04e24ac20e4c0050d0a200c4cf8c5323c21ed403c81c913f22b9400d8317244a02fc3938b771b7e206457c89bb0a760c4a0e4c0050d0a200c4cf8c5323c2255c3da80790e76268491782c5103226ec29d854723e24634555877903920c5c189ca4f0eee137421b859285670014401899f18a647844ab87b500de1724a5694d913564b2c1eb89bb1256152c8c68ee9204908960028b490f6a2d5c5d183db0f5a35fc8f582b30ad6350c0d589228353001403780271692200c4cf89570f6a04640398ac12a7a37b400d8b57017e1c9c0028ac1169201bc23e82251fe902fe1a18582815302a40ec408b985a105c674883118ea06a42f984aa80870464021865e804f00140138073017e2d245a28af9011636ec5bb4051882e0142045c005169201d43938ab70116101c57240bf800a009c039806f017e2d6c55e8aff100608344cf89571956067a05fc02700de02fc160c08d0b7104be097850c817f01cc03785c9017e0b04162c8031b7e267c4ab8c53245e2ddc6b78819155a47c44dd42c180de172439380750e8e1d1404585051e4a36f473482370046136211cc685047102fe002806f00e62b04ae88b33017e11f424482258fe6126c4a18224817f00145818803133a30b45c18073017e267c393808b2346516c17e8ce92bca562a045c79d068617fc641808b0c5e0aba11cc79d04721c7a10fc41d258631d40ef821e856b13343924209800a52fa013c06f00e6009c5a28005156e2d2408c884d02122c2c4018407133e2b94629820910320edc3108a9d03ae39e40fa93cf0c5d082639381c900e9009e037811900e608244268109004e137c302860704df197473c866109ca168c0ea84c1203a17b2104c00500de046403985c916b62814b0e8abd1006) (ReplayFast.packedGroup 6 0x25e7f4808592da166c3824031808a00c456496a90062011456480d7010a0a5498a8803133a30b43ef8830810b02144ba4031808a09d40e480972d22083406a83cd1006267c4d2899d18a6259c6168031120a2ddc80f815921c503564f68af3162e2c7c15b83cf133e26944ce8c531956259c6168b771a7a13f4735854f09b2061418f830106060a1204bc275008a000c3488097163a2bec11589fd285e0a2443d88e90bb2048c0284097839209d404b82c505660354093816681ab3bb415940979006011406b8275039208d42f78389133e314c48289a710d6267461689a512ce25b46558c8f1b26025c1e78b77203e31a406a89110e0600ec416856b0ada19cc27e898f023e1c3204bc99d185a364c4cf8c53120a2e0c4d2896713ca2bf4a2782fd053e0be427e91510a2e025c08642358bde2bccb7a947f163e0f3c11a8b05100632344d2899d134e259c616886b0a7e407c6348702846b137c2d284170469072606b8045052a5a4400180d704ea0a5402282df0d221bec15687b515e62c5c0e482b7824e2ac2156c803191e00c40fd83cc839307244cf42958556137c2144275808a09d458e82092d1909d600180d7012a09d414a8803134a259ca328e1f2d7d0a560228275031d0a3e558806f163d025633f874d05560b8c21b8095283e1e7c262801a84eb0114104c085025f093c1aa40d7808a000c097815d01ee057c059820901ae060407e826f8bde057405981a5015e26f447882ff083a122c9098ed3122108260d280af137a24341e282ff03ee078406c87bf082237c4634844118ea1e6427640d7834a0f1407b8085035e05940e385ab0ce614c406b91e7028904be022812f1d9e04bc02280030b4a1bac0c78209041b050412a4209ad8214140018a27015e24344de827d079a10448728df1087e18f43bc82d32e264efa0d7c84d0dd6169410681cf09f2198a0c7d1e704f904be022818f035e08240978fac843f384c4f9893e825f01140c781af025e08262d2818f09be14141048ad1158a2b0c208821f15a608d68e98912843f2b0c5548127133a30b45c182fb2a520b3a104c18f1006267c6478cab015e30740fd8ada831f01140428fad010a01140c781e785b209520c7c085025f200c4cf80af0751021642684df246901160018351008a063c0d280f703020aec0f38085025e05940e38021001619cc40c839d1365079e0d281e102ba07dc08c80b305fe10447f98878831f000c0c78351010a04641ad8149a5763c12097c119003619fc3a6879f0bfe3182042c3510232394426f81c501c20e1c0a48395010a456c097860a838b137c0f3418f808a000c1a885c90d221ed40c7880320c2082410f86fb133e02bc56d8ae703922b820c7c0451ca203347928f07031e2b44ac98aa8831f0a0c2828f25210d05263b7818f0fb5038626f81191e0a079a022c00306a204640a4884d008a071405981a502ba03dc0c08165015e133c4b18d73038e1d341d980e106a20d6a0e2c00302920d44104814900060d44022906106a2200c11a821e808b213408c801b008a0044177843725763c140e2836d08d9011608c859d09c6542c1c3876f09a2011211ac84d06a204643a683b306b6038673c92690bce13e47e180e0843f267c4d280af12ce2b9c56e8ae104ea3374574420d8e9a01ea103c5c3142e3fea0d7c359058d028670f8a8c812f143c11a86c8812b0aaca0f871f0e3a14742ff827109ba0f8c04b403b95a63fdc01d8afc80df104c4014003800601cc0ae80f5052a0852001c43500e6057407a81a503ee01bc2e4809502ca000c01081c7056e21844c389bd014206b44ca8d7f18ce1ef408c8641225e0d2446d82e91bda25544b581ae81431ed403785c900e605740fb80f5034a071c43089bd118e008415b8365086a08541068bd7233e25544ad896b136a38dc4dd85410e0a1c2c3ca87930c0239b42d885b30e9e3fbc026400380e6025403780a10572000c0a6c6850232006c1d9838b0021000e03981a501ea057404a80a1035a1cec27a80b305fe582c0578003136623c44de8959226e484c10f40a1814201cc0ae80f5034a01bc0b980b3078a0534194919e829b1e7434280f5034a1c9c38f821504ae28fc20e88e511f24242050c84d0df601cc0b2815d01ea01bc07b826f014205cc05940a1834a0adc33581f705fe02bc1e2928312c626f48cf89b3135a266c5b1820712b2245c47c80a10d2e16c42d98181094611fc469814d2c7109be03980f702ca01cc0d280f50e8a1d1c335815d00de17240b980b305fe02bc4b189bd13362d8c10a820d147e107466388e5106609bc44985f70d8909be0d2815d01660f1417f81f709b242e40bd88e511f2224caee828f0b6216cc0f184210099025621a807302ba03d40d281f700de172404a8021038e0adc4308987137a09bc0d682b9132a35fc8f587bd21e218f42b281ab055a15ec6f383490302236c86682e9026208341eb919e84df01bc0a4884d00de137c046814704de0a8204ac06f00e6025416082b8812b01bc42685b509be02543308525233a181a1c5c271083e133463042c98c464a8c1a44005800a0b221c2c0050add0e0e00289b0802f001400b4369800a5ac21b1c00514f10d7600284f086b30014a2d434b800a0d8a1a0c0052ac10ce6002871885ef001417b432f800a4662193c0052bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x9c33e81190bce178c78280cd01d612f4637806d04024d6c00d8f6b036249920a4c1a903ae00140138179002a04dc401899f134a26746298cab131630b45c191e100460bf434a92a5032205246338403027608dc098853b0e824de46df85470f761de44cb858b01ba41420a4c0151006267461692a517061a544d2898b133e314c00280270cfa2c5c488813b081615fc2df8403191a1eec2af863d0e4e0e142de95b5099a05220c8c015032254ea0d4c005004e05e400a961d015206a20d8d56309c648020d4c0152875064600a8027026e54aa0c4d0cd137505e61ba80bb82f202ec0024179823a001401385ef0962051c15084e52db2200c0bc8aa906324aec5614179802a001403c81d7011a06240bc83a88313137c8888eab0cbd05e626f84b1056102ee0468355016b137c00a81911ca1024e95d80928147187c12a40698c3207aa002c015000a0a341618803133a2e0c4d2896702ce08ac16d8363191a18f4034803f03d501a61188ebf1b1d00161ba8004808f1d0c3de8287103100160028ad1008e005482d880313ba01a401f8aa880d3328c64681ab1006267461689a512ce2aa48c982310169001600280a3165601a40398047002a0bf411b880315722674507822d185a319c7368fc70c2205e458e95c3023241cc05d417980e61d043088b1d023241cc2c78b0c804b13347c5402380460094637415988060b5c0c440a3808e200c4ce8c2d133e32ac002806900e610d40008783194620bc205863d05fa306c0518265007e010458b40a38232028c83996be81230eac4f8404f92561eea002c5ef00d201cc02380150962137c04889fd05fa200c55c899f134a2674507822d18a632ac4c58c2d17060b5434a89110816001433f80a3163a117409d8fc70afe16fc2af918d0e4e59ec26384cd062e4de41d6804f075d05261f08e9f055d00165a59037000a13fa048c06900e6011c401899d185a26944b385ef086a00043c18ca3191a102c020815902920382020cca30f0632340d58803133e314c8f0899d185a26944b3898b1956117448282fd0846306c3818091046201020acc1ab29ea010421187028293137c25880a3072a576c78282190cd23daa09dd1e108ba2414098406980d2011c09d8803133e32ac0578c1d15ce2aac5708783007d04ee0238803133e02bc5738aab133a30b44d289670bde1e0c6518c8d03563c94118822d016902463c192a50121048e00d83b3002103862da9073038902a608c814880cf019c3ac81b4808f005456a82c300e6011c55183f926f618842da90731621011e08e8015169a2b541618803133a2e0c61689a512ce21a40548abd00e610d470f8b53047e08c450791930d2a01041cc874f10e6094c1268047040213cc30a8125085e038459741118c82108441940d789620d1205dc1351f2102d6020870281532bac2038abc81273b6472840918262214c2df87c2811f08ac037cca3045d01a61ba801515a22b541ee8ac2802b0dd400a4065955a01bc57e4045839e21342d28c088063314c616886b043e4a6a00ac003006201140d281f702ba023c03480bb00ca05940f080150289023e0188045034a057405980af012609bc001808f012226f417f81f70dba19f418481e1082237c445087790402316c369408f816604dc0af808d09f2069404781450d1e078442693048127011405980310f4a01140d2815d015e23c400181112585023e2d281a5015e26f448691e703c2104487293d70c7a474a022c003006201140348065011e024c054801a8127000c0348122811f0194034808f012602a636e84c5023234a40ac4093811e1e9403486dd0cfa024c0088207015214941c3816325b1024e36e867d0b3a138c09d852520c6058c14c806c811f1b7433e808f086606a2047c5a50f4a1b7433e8049085a1d84103829900da058c0ec80d70a49019603486dd016a01940478159039a13e49894065816a1b74032809302f206a631284c482f31e9433e86dd002201a409d80a981521b7433e876f098606c2049c0690dba024c0ac415b8536072a0acc67d13dd04ee33e8525070e058c18a40658b4a10ec03240d789c614da032c67d0866019205dc309109a1b743d280bb03aa035a05dc84d0dba1e9405d80d78ede1f943f385a310fd02ee42683e303ea05e2034c6dd0cfa12c447385bb0036019636e867d02760a5a022c0310006011403296c1026e02d41ad406580061b7433e808d00ca02ea022c031000601a402281eb01ae049e30c828a81af02d416f404580d200c402280030a0a035c1ad8003024704dc13e40d781ae3b3c05ad063023202d42f38ffd1e0a03ac5e440d7823a1b742d2813701ae1d3411c40d7944e02bc48689bd079a438c208943d088237c43ca8c7505a6217c3bc925b27bd01a601880030cfa1b7403284b109be01a2032c4b101ad01160228065031e3b3a032c045000604dc1ad8119109a1b7473c80b500c90116001867d0dba213402284b1011a0d5406bc2a32119011626f8e791ca216ec15086612c4e07549594031808a00c40d281f702ba03dc0af812303c2035c0b285ab06ad035e01881a502460aec0f080f702ba035c2f784df09620a540e38021001619cc5bb8085136a24344de897118d220c44178705083206a2091c0450062057c1048165023f02740af820902ca479c0ad40d58ce6) (ReplayFast.packedGroup 6 0xa600b85ef0cd613d4401899f134a26744b38c2d17062d8c0a9807f0106011420e8028808b200c4cf8957199e1af4022807b025d020eba4839a80ff005c03c407b81b601d203cc00315be0ea430f802f152100c658d8ca3100617144cf899d134e017431a803080ef0efc40185c5133e26744d3805d0c6a314c616886b078e43946f88c6911b210fa028c72700ea1e7c3f540459006267c4ab866b18a6021c4ce8dbf10324b741e489bb094204344668212802f005c115812b02ce0c4ca8d40179006267c4ab899d185a26944b380451e0e000ca9f87791e7218f42da96430bde499c2f1849b00ee014429680d72232591411e8e9b002e085c13b407795ce2aac5728adb15222d8c0ce80ff122101164018003133a30b44cf89570b6a17bc26f94d70bc6126c02280510a5a035c88c85252c8a08f474d93a7042e09a43469080808b0e0c03c804500ed01e600189a512ce16d4b21838315ce2aac4268e1f15d23b6c03d82cb01c901ce909870280a301d4724869728662dea013c17b1ced008e1c18ae713c22b943da8082802b0c6c001c3750005001626281228007005401181ad000a07840ae81f7034a009c35d82bf00060bf443d82890d2223a44798051121a242c6298c2d16ee34f48f0904718ea484c3a0818512a1008e1ba8023002a001456a8ac5051a200c4ce89a7185a21ac8238aa905c201cc5658e6b18ce0b4445887df0c3201749874073800a008c562801515aa2aa41708803133a30b482389a710d617bc3ef8c75007720cc22289cb0e05008e011803b04aa050401180050566105c013803b04aa0dec0398803133a30b44188779217a0b6201dc023000a0dec0398027026e200c4ce8c2d002a00141598ce9044218f405a4023807600141bd80730d22009c35d8803133e269c655886b0046014201dc00506f60054401899f18a62bfc4f2807915e604ec0578adb133a2e0c6168c8f00e6009c95286950c2215fc2018af50b7e157c25884bf231a2bc4393872b0c3a00ec5498c83093101e6002837b00e6009c09b8803133e02bc56d80930c05009e00a8005004e06940fb815d03c20aec0d680f705721e0c1bd82bf05fa0d5c43d816d0252122c4188a6b1142174c11381c701662fb4100815f028a049400c4041a8160e1a013c00506f601e4047807f004e022c57986110081022e013807f000a0dec047807900e61a4405d89fd163a50bc17e81fb10f6187c47488f301a601446a9808b12150106002837b15f60104579407f804e00141bd808f00f202dc05d89fd00fd02ee002837b01f1009e002837b011e01e400a8a0518f2009a05bc00506f601cc00a82212056323431e830b016b502c296408f800a00541ac808e80f3001400a8ad10fbe328c56a4027800a00549a3828915fd00161ba80048033039c7824005800a01e40af8215016a059400a8019132a009c1c481c7035a05740d280b70c8218fc17e822d01b202ea05bc005016a059403c815f0b56005400c8995004e0e240e381ad02ba07dc0d28d7f1d8a26fc4de86370c6a23cc62991e1021a07f445282fd24c640542ec847f020a02dc1a381a302ad01e6002821500f2000c00a8019132a009c0e3867d035a05740fb81a50b9204dc08c818105fa02f431e8525070e058c9fd8cdf218a17ac25e84b526f201b418b82af04ce08647ec83ad044e05e205ecd7f1d8a0bac4de89c105ba314c4c581891d9102ee2d582fd03ee069420188a70276055c4d989b7202a245c33d847108c902d603c8003000a005400c8995004e0e240e381a50a6606b40ae81f70bde12c426f821505fa08b4049815f01b202d405d89bd1382314c4b680851316478422e8de503ca19ec3de826d02d502ee8f584250e0632c494a8e8110a2261c1ea863512da021413681e50cf6503a05acd7f1d8a0bac4de863505ba25b4042838704da19ec28d88d723a1024e25880930169009e00280268033000c03c80bb029a033c9bc801905c602fc21b81da8033033c9bc905103aa058c0ca80dd003102ee0028015049501e6002807902be02ec0b280bd0139033e33f8757098e0b8c2cb40bd89e600140ae8015035a01e40af80bb02ca16ac07b878303ee069410a82fd046208b406c8da11aae19dc21280bd131226cc4df90f70276319c0ac40bd91e6365c6c781550d8d0066a999221003202f4af48122813f1d5c04f40bb802a001407b821501760ae400a8005035a1e0c0d284b109be019c29981c70ce602144b194ea80cf02a403385e10a4d019e25880a907c2019a054c4b109be035c2044079800a005415c80d102ca01e405481450616033a068c005002a0ae406880e082f3102c6ab40d1802a00140d680f7042a16d415c80bb06da17bc3c1815d034a0bf41ca8231045a355c205842500ce14cc0e3833f0e064e2a05dc00500f300540d680f70f06009e0ae81a5091602ca002c37500f202ec16f8079000a009c09b8223002a08bc0b38803133a30b405d81eb18ce0a345c18695254a100c17e89a51316267c65582e505b604640a682c506d23234a8b90cd263a18f409885250306052c10184810b66041406841498c36095203cc37500f103ae5978615162101e60bc807904fa01e4002802702f204dc1ad407982f201e4565944115960014013813706f901e60bc81491d9e0054401899f1956012c03c81d7000a)) (q (ReplayFast.packedGroup 6 0x83a02acb0b0c422a7200bc075259626ac40c818715d22b94336941b002d010661592ca806b007401a8803133a30b4030804100aa05dc7674055844212c426f83b3081a1972020c035003a200c030899d185a004c0208ecf00060d0c110811900d60bd49338f390c7a0152020c2210962137c0204061803a01847678003003a200c4cf8c5300ee1c9c0308819076e07c41ad407780c200747678013006a200c4ce8c2d134a262c4cf8c5312ae172403b87792c323b2c4d0873b21e2011c96588190a8e26ea030c0030962004c01a801d0d0a03c414987fe806b00740308ecf0006004c00e80610f3a1a1425880352a0e05d48dc4035800600d4009406180c2200c4ce8c2d2cb6024a030c01d0026018476780030f3a01dc76d80ef091901de001868500d61c7c2ff8f8f2be2551c077897701110186009806100063b6c3ce814f109a137c0ea87d70cc50186001801309621e7401ac6850bfe46e200ec01300c204dc01a80b901ba200c4ce8c2d00ee007405e8611070902f606e801300c204dc07040778006004c03086e107f604dc05c80771e0e200c4e8899d170602f439380e0817b000c00980610dc219f47db86b3097212bc10d806d098a038c0b080cb017a03ec6b840bd8026018409b8a2680ef000c37082930b6d018605c807700ea037405e8003006a02e403b80dd0186018423d88030116267c1db8e5f12ae5d3477d40c3a95e267c4ce8c53185a2e0ca6c953f2a0a030a03bc0d701ba00d405c809101ca11ec39d807681cb035c06e80e1817202f203bc03515d600d405c8b4515fe132c03b40dd811a004a06cc5a10005015e95280568173000c00980d901a602e206cc0d9002604dc0698035023203742f1849b0801037600185070479036600180d3002602e406bc00300261a1408c81bf237101ae08c868500d606e2069c02f000502be00186e11f6e3d0c35940358006004c05d80b9015e02ec009803504921c9c05ec3cd144e02f494d89b311e6323c70085f308bd02f61e692ef144d00d60018013017602e400980af047202ec2d286e5049202f401a80d1800619f48c040bd8006004c12480af047202ec2d286e5006a19f43b08de91ffa10ec036821b098a018e0b08580806b01d400983cd006a197c0e687a50fd20b4c0318a26806b13e43d287e905a6018c01a40bb802602bc021c0030b4a1b94a6295f10232590c01892670bc609fc10b823b008612dc13b924909f20a6c92240af8212004a045c80318aa5362039c003097603b42f64017802a2b9404387748027005c0098282802f01cc0098f070072005c4fe8ae70bca2d3200bc07300263c1c01c80170d22328c5758a05011501ee2078de080e701ec0578b1d2d1a004c0578afb15ce0efc03d8b1d1e0e17bc26f80731216110430d81c326262c32057c0af00f6004c00b80b50ef23214a9f40b580061d3433f85ff0e3a57c43ff84c50436477435986eb2a9902be401899d185a26944b38013002e1a4405a80af284202de2f88d72816b004c00b8691100626944ce8967185a508405786731ada27cc0a9816e815f57545748afd1402022a03dc003002e04641859267038a0d6a03cd2670c420a2a013d5f90005004e0098079004e005c03d8ecf015e000a03dc30b004a570c8ab4013802e01e405a8ecf0006213401280bb0ede01ec8ee821b0d0612f47ac939705e20a9413080130b3a0a440084013909a3774009865c80f7000c08c80bb016e1dbc03d85eb09ae02f203dc003097a12d4356807a817b000c08c86b70bd613ec04485a30a2643d205dc003023207541f980ef032a17ac1888228816f000c3b784490b821a0c0b840258006046433f8f2f07661eac2778024816b000c03c801706a202be017827c80f3200c4ce85ef008a009e00b802715c234bc185935a804f01e4013801680f757c40449546804f000c2da9643276a08741f8818b1522188456e8351097645bca3c4017802e009c03d812b0566200c4ce8c2d21ca37c431e832305be024e00181190a5a13343d0408f8006499c01885a504fe1a342fe81b324be1f34192407b804e01ec5a08af915ca27e4ae3808b9946200c2e2899f133a269c0458c53185a21ac94d89f31c26020e2a7893e80f7009c03d89fd15ce2becab680779006171403b899f0116314c1e3929b0e8a136203dc027002e19ac401899f134a26744d3895718a6259c616886b199e021c5b18083144e01ec08882a900462bcc045c41100b901ee57a83bf082231a44884027804e005c16f8003002e009c0f5811924ce049a013c003002e009c5a08ae5165210746518b450c322a7408d802f1d9d009e045807b011619ac401899f134a26744ab8c5311f6259c6168ccf010e054c01380788117000c00b811924ce598c041c1190cd6200c4cf89a5133a255c62988fb12ce30b4667808702a6020c013c045022223141e480271035020e0019267002e5482018c23d000500a64dd8818804718dc1e4881a802f005c04180291e0e008c5a08af915ca27e40184023810600a401185ef00fd008e7838ae713c22b6c01188031e0606744cf89a5133a01744b38c2d23ee0aa2041c5ef00fe04aa014c5ef00522b9403fc803133a011620e8305185a2e0c0228f328053005c014807b80062c7413c861f005e2a7a039cae7083a0c146168b832c2a01167148c7500e5) (q (ReplayFast.packedGroup 6 0x20641db811109be12c4008839f0a4a0884330855502c6062c036813901c6049a092c013004e001c01c87270023088425884df02220e7c292801b0cc219740b185510ae604fc0c5806d002204e4071826302ba0a9201cc01309be12c41588007004e088425884df002604441cf801b0cc219740e985510ae604fc036801104c60eb4a6594130072341c4d2899d12ce30b40928ba704b104960c980e10249007e08c801e827b044408c87fe800704f400141bd84b6000a0ddc1ed000506e60f78002836f0ccc00141b58f56000a0d8cefb000500b6016800283574b44001411b8236000a0d4d16f0005068e5ee80028343572c001419d94ba000a0c8c3110005062e631800283130af4001418586ce000a0c1c3fb000505f626b800282f3274400141778526000a044c089000505d60ff800282e357c4001416fa406000a0b6c449000505ae6e8800282c3568c00140c18182000a0aed6750005056e8c5800282b33a6c0014015802a1dd20abc9cf00050556b538002829f09dc0014149a72e000a0a1d51d0005050600a81a0827f4934001413ba496000a09bcf2f000504ce66b8002825f0fcc00140ef81de000a076c0ed000503a6074800282572df40014129866a000a093c33b0005044e19b800282230c3c00140ff87ce000a072c3df0005038e10e800281c3085c001409b86f2000a032c003061e19fc0db40078006026c009800700ca19f436e918101c23ff46f4821b00e21314aa680c50b02076417640e180061d343b783e902c603a4188918680cb026c03280711d9d0196009809b000e009c5b28803133a30b4038806510621de407081f92de9038633f844f015101965b28803133a30b44d289670bde004c205942f01c23fdc6c980651e560dac0d5825081c3000c18782ab232202a2069c41715e5015e33e80c500ad026e0098007013616940138b650dd601cc4018003134e21ac4ce8c2d0026009c5b28007061e0f3420b8ce9106218f43bc97130ede1fa4169815b087e0edc666409b89be12c4ade405780061bac3b09181249a01b40b180e90622538a003c00700e2079c0038071004e0d6401380791006267461688330c7a20c43bc85a5134a259cb89805704920b7a02bc00302ce009c1598013061e08ac18e819d00ae3b6c15585ff01f61314365400780e2001c0138b651006267c629801301a6009c5b28803133e314c4ab8013018a01d440c809b22a60e942eb8f3481bf01fc76740d3818a26aa003c02716ca01c400382490dca034c6df80dd8e4e08e403a40d380e2009c1e684170b4a200c4cf899d134e255c629896d185a2e0c4358ce9106218f43bc865f2e26070c2208445102a0b4c3f48edb21c6026c0698cae800f000c5b28013061e200c4cf895718a6001c40d89ab076e0aac02b95e90009001e001830f000e115c03a8e4902fa5a62069c0150cda205c0c38013071248bc79a941b010e01641368775126a235c20b8ce9250e350c0ef879504ba1c2a038c0710005026e9658b1b0136083a062c003061e001e1558057098a001c09184c713cd015e00182ab04e654cc346924d0ea2185a013c00306f2004c18783df004e0cdc4bf80df098a075c00d8381086e06f4008402f934a259c5578b0d1c3e2c3a013c00300265a9c013802f04a9009e0018013004e5a9c21a802f00ad01060208a04805f000c0098027005e5a9c069405793da2c6c0628b211006268439d899f134a26744ab8c5311f6262c6168b831032005402b40d39d9e186c26f84b105620d02013c0d30096000c00996a707be3b3c0eb884d004e4f3c08786b8814b000c25883df061e044a040c08115e5004e00980a516c9035e5588377152d02960098f5d00060294009802f018a186c1b08aae818b0d8455840c38006075c1fd924b0cfe08cc0a190512bed02f63088326814b004c0528f5c8177024c79f837701890296009834f014a012c2818002814b029400140b98c3e0c9a049c16706ee0a2a040c373156101e6159837302cd01de3cf8edb0fd501ae00182ef015a024cb9a96ae80a712c426f884d028e48d46898ca50bc5005e51a80028027005c009822f0256200c4cf899d11f630b45c1913706260c147f392c31f32484c63a82d1010222ac46b8305053a078c12f828100a634ca009c0170026088c0a48013002e088c0018017023201e2027c0030dca1694a6295f10a460924283836e8027005c00980bb011a0b7a00cc00301da0c4400c401dac86000a00bc01700260184027801d1d9d018600184b126de051a02ad0a7071d013e00180170026046493380c0808f000c08c8585099a451a022c6dd01a2170c8218132806b178c24d8f3500a9005e01a8075003a018404588031b7e061c4cf89a512ae314c4c592cb002e397c05c97070efa1724023804e802f00d4035801d1006267c629899d12ae10d400b8ecf0bde0112035c01d00d601fa030c035003a01dc0308d03017301d44ab8c531032397c05c83bf15e22be42528af281732b9433681e880c30074030807f80060464933835a80c317bc2e48077006a01d44018dbf133e255c62992cb1032397c03f806115c901de03b801d00d63b3a049c003109a0de41b381d705de0bc40fa846f002206ec27c813f2d5e03a41fe4077803a01ac001811b06b501ae6dd85ef086a00d4401899f12ae01fc00b40618cda) (ReplayFast.packedGroup 6 0x39da037c05d06b501a600080130042002c97c40659b3220ba007c0010026071c0058dc080130004009801901ee03d4335806502be01a406281c70042002c10a8e1f12c6259c4ab896d001e27046a08f3d0e0a1c1c10284a104ae00240ce89350816350c41c4069800201940af80f701ea19ac0598037083a0854118806902ca16ac48a957712c60d7c3628145099e01ba034c00101ee08c407a841d02be01a40e380210016387c5df896306be255c0a284a500df479c0c04069849e036c1aa4065800203dc08d8053028a059403280c5038e008400582150462387c4b1896912da23dc605833d04ae102c0ce40658002014c0b2811b028a213407b80b3006e01940e380692a2626fc47985d5042901a631e923506b501960008053006e059408d8145023203dc07a866b026e00c40c08c4d042900e60008013003203d401183c70219006600081f6802700040d24011926e440a003c0ef02fa1dbc0b64001800e000414580a30002001c00c828b0c420c2c11140018002001c7ae40018032000400380c08003200c4ce8c2d0032001c0098111002200e443a96c30816000431e80e50256058c2ee80d9098a16540cd4001a85e3fdc0009346808319fc0888067015203fc135807d262d00e600c8013005f044466c84c5047e056a013c13f0222031a008c02f004e0044401899d185a00e430f8007153e35445504039933a30b44d28967133e2bec4f28afd289e19cc6b68153084a041a017c027100626746168011005e00440138803133a30b400c80131b2618f42ee402f81a655f2013c803004e004430f8038805b046409e802d02fa17aa013c8030032001c024802700ca00e43108c17005d00e64d28967000e2a7c0508aa0804f02540094019800e00641458027014500d601d80350245009e00c8039045e001c0098027029a024c401899f133a255c4b68c2d0449009e0d3822b06c6009a01cc04100320044003828b007201a2020c01900220c8c11581a7004f001c0b3809325cd00660038019004e063201fc1112bd202b4292403581ca131413995331d3e14645198436804f00d403a80270032001c009811100723d74401808b133e26944ce83b712ae314c4c58869185a010401f823b029e0fb40ab820116a62a8457e8b2d157631fc63393cc807f00d40138019033e00e408c801301be00c400e868904fe03849b08f6b026602b490040398232004c003801f034204f460c90d70d0e04fc00140358026053400c4027800e00640c6801100ea009c003938d1006267c6298819076e006400981110476044c0dd804301bd009e0038019031a0064003802702120d6c00c810900ea001c2da8f5d1006267c4ab80352155007e2da8111027a06ec0d086870336007a013c173002500660098389007201d47248019004e00fc0458dbf1006061c4cf89a5133a255c629896d131630b466780870d2e506c0988015021a24b4ae196c310ea350c20d841917be07045a9403f800e02ea00cc019007d019600380d7051e2c7201fc00706aa0bec13e4019823200e47248075000e00fc9c68019082a017617d85b8807f0464009800700a6213400e835b246a09fc01880ad04ce109c0ce4039800e01741ae8039000e01741ae80b900ba00fc11084b1000e004c26f8e510cc2006c990405d800e017413e82950025017600981110232045c155813f02c23e3c0db403f802607cc01dc42704e2067201cc6190671009e5a28b4100022d0a00cc803133e02642f14011818a004a003c0110072004c0888007045616dc00c40078022009c1ac8079000e01ba01cc011004e01e4003822f0566047440189a5133a269c4c58c2d10d6059c170803905ee38d42b3803b03d60acc1ac90471cd605fc27684448077009c00882b3000e08bc17080790bde0acc1ac9047007500e60088167004e001c03c8803134e21ac0d3822f0e7a1cfc1ac802700220acc003822f05c20b6c009838927ce05fc0a0401980e20b7a008c013004e001c5b280191b7e01c4008951f133e314c40c83b700ca00fc4d2898b0122017422e81870072269c435899d185a02041e881311c363614170878900e615fa040c389155a005413d90f700da033c811406582c603a40e9819480bb061c5798ab10c760f4426c4019804e00440388b652a3e00fc02e86110e4e00fc00380270022547c4ce8c2d0032004c57a8385082e411c05f8197122101763a18741012226746168af3162e105c8238c671cd601744a84039807e01940088071000e00e443b406580ca00fc3088011004e2ca457a89f108be4da455989a105c2267c4d2899d134e18d431b8c53131630b4435914d1b0a38d48238789092a01ce376819880cb00fc038802715e627b40408ab11636200c6df899f134a314c4c58819229a18ec4dd403f80e2019201cc73b195d006600380110032009ca8f806504ca00fc5b280728033004c0768039003217b425e813e807303b401c8027000e004c0888b65100617b44cf89a50936314c4348819076e06c41008489168a2d045cc8e47156d00e60088039004e547c5b2806504ca00440138007007e01ce3088af501f22caa01fc091162e2c7484a803e80cb0044003943a807300e4008801300e602f439580652d7d02f6008800701d500e6008800700e202f419c40118026001c01c8125004e2d94401899f18a6)))) (q (q (ReplayFast.packedGroup 6 0x400380130012006407b800f03021e0c0058533038e19cc10a80651c3e258c4b38d9718a627044c48875254a43dc86687bb1bca3b242bd80731375002e003800101ee003c15c8215026a08c40058165004a05ac00b84c50076048a005c001000e085415c800f026a012c03380070002002407b82310f060ae4005834f06be030c0a2400f800e0004004801301ee1e0c15c830b02be003c0b285ab003e00740e386730042085470f896312ce365c62989c11312117440b92a521ee01d2010c013001219cc3c1838d1fb90076003800101ee0ae4007801d02c9007e0038013000203dc15c800f02ca14cc00ec215046200bc00bc00100121e0c05980371fba10744df88f31b2e33c41a6400f8002137c258800f002e071c00480010ce61e0c04b8214802f0024000800f09be1e0c02080b3006e3f7420e89bf13820854479898b0f7629642c48cdf0289003e00480070026000426f81590f0614cc020809f02920854118800b069e0d7c094814501c6050a005c001016600dca7f4009800e00040d640078002001c0af801702ca027400780090182004c000800f00121b74068867d0ec201b42d2800b03c2015cb8980b30c7a4bbc39382390041005e0048061001d002e000800b02ca001c08f815e801f001c004818d0002001c0af801702ca02740098001000e005c0078009042a0374322801d0002004c00c8365038e0afc0af81650b56078407a801f0942175c673930323821e543c986410ab1007e000801306ca071c07a801f232e26aa00fc00102be1a5c0008013057e05940f0895512be30b4435802b18ea39ac94b879500e6100a00ec001002600242d281e1018a08e40598edb0a124bba00bc0010026006400781e101ea001c0af8009049212c419882bf0c8a08540a382a10992139c272810f007a5b6424c86d1002e071c01083651e6a03244ae895f12b6255c43589b5188a4a5c6c387f503fa00cc1cf851b1119005e00487a5018a57b49c1842b00bd003e0038009031a004c000800b02ca213400391e7009601ac0c280e5025e052401b85a32d5e13e4028807706ca0902005c009049e0634003c0090016418c36e80d100da001c08c85eb096a003c031864b0321003e004800b018a0112005c00b00e2002402e804306b5002e004800b001b039408c803f023204f40d08210800716d40d5801f027a068460c86870005002e0008013003201c40a280f50b9202cc10a800b03c20efc1b88037001a05946b488f118a623ec94d914d18ba39dc3a2817b09b10036000801303c210441df80090b6a013c6228c5311f64a6c055838f0e4e1e7412b800c801701c4004810906b6213403884df0542394486486608013000407b800f02ca005c004815f0b56007406281c70042002c0008013003219cc0f0815f02220e2415f802b19ce3dc44de86350c6e0c1c629896d10321c1c1db83d104ae04341d09554803b003c004800102ca057c0c7809c801300240168017800202cc00b81e1042a00743bc8df1137e23cc179401d800202cc00b81e1003a00a4034401d800202cc00b81e10822003c0b2800901ee00746f889bf137a365c62988fb00d200040098019077e1a443da86fb0cfe1d34a03818119b61fcc62e929b214a0e440bd8082803b00040078009001619fc3a6940700fd005e000800f02ca005c0af85ab01ee00740e380b3006e52ca00bc001003a002c0048215016603dc01b841d0462355c000834f06be005c0a2401d800200743bc8009042a02cc007816501ee06bc0c084cf0462374c5bd401d803a00a605a8008803b00243a6867f023204dc0da84b5099a06a4996400f800203dc007801d018a071c33982bf00910076000800f03c202cc03480130002003c0f080b308220efc00480f70cfe1d3410a8645006e0bcc1188d5711e21de447d8054801f000410a84b101ee003c05281c70042002c26f80d4801f000410a80f70166003c0e3800b2819003e00080b3042a03dc01b8231083a003c6ab835f049e0512007c00900a61de405a40098002004c0378165003a0e2400481e101ee03d4335802902be03140e3802100160854781810b019201d400789ab1366365c05b40758026006431b807304da235c03c80f280e7004c00c86350c6e04c2014c001002600642e4801d0012078407b80f50cd603140e3802100160afc0158ce71c2a26f42a08c53229a00a2037c0010bde007400481e101ee03d433584df0962031402481c70042002c20d8419010a258c4de81211d41012600080f709be12c406281c70042002c4f9808513790076000807b00e6012410a800903c202cc03480f500ea057c08c806f0766169492f801d1db606cc3f0808e80f70004009821500120784039814506e203d407b810b016610441df85ef05e623cc48789bf00f62442039c0010166002407a811d00e501d60098019000205942d580f70cd603240f0810b016601a437d807506964bb462e87970c8226cc4da89ad06560b341968935061a14e402685210942121a03ac0010026006407b866b019205940858f030c6e04c403a80798c8218fc20140758032004c00080f70cd603247818637021a24b40b285ab00d21bec87289bf137a175c4ac8d97059a308c4cd830d0b4e1484b0f4073802600040f080f7042a042c20883bf0c8a0bcc05388f111e61e5c47d890f0ad2) (ReplayFast.packedGroup 5 0x400b80190012003c4ca841d1fce26f46298ec9079244ac67385c91256372a001c001000a001c0098019002e003c004899501ea0d9400e80b30222000c0f082bf0056339c70c89bd0a82314c4b6914d29b22f8c1db83d304ae09b4aaa88d7054e09740ee886c800700140008013001e005c004801d01660d9407a84350006057c10a80c9037a082c00d89b5135a25c461681b88037000400b8005000e004c00c80f51c6e536431b80148007002c00380090002003c0028017003a02cc0728365033e03d40aa8003037a08041ad800b0232006c08880e5024e03bc0d1812904fe00c451295631ed602b42cc8450803b00140098019001e00240008017000e0d9407a89951fce10744de838d19ce386462984830a8253641e383c900b224d428f85611b95005e0028001038d003e0028013000e00042994005802e003c0888005003a1d5c828813f004e058caf4953302c231dc262871306fd00760058005001e02fc6418169019e02b409f9533098a064a00bc00b006a003e0048013003200040598005042a00dc20e800f03c219141df82e1251e08b4861890f121a242c12b88f318a623ec61693651c0247ec73b8c75242603ec113814b01620d4c0ba804d02be039c23b81710112032a007c00b000200140308165001e06043148119008e179a007c00b000a1b8404f818302f2050c060400580020024009800f022203d410a8017003a0784002840b0c8a04b41db8021015a555400f8f8f04e608ec0b781928043002c3d4800b000e04443428c8304e257a415a87250336131c02d81d0803f001c11080ad20ce10c2002c00100160024009821505c203d40028779244a37241db81da800b002c08886851cfa31241388004803b002c01a800e802f002c0a6800f8002005c0af800f030203f4003800b01e21a1425881770ffd003e000801300320024279801702be02cc07a873b042a1bec00e81650b56045401b841d001e26fc4de89c111e6245c62988fb131619bc338845d0072008c1e388cf08ea04c412f8105072e4c241a38151048e0c82007c01300320004004841d01ea1cec10a81150b5639b4633834906a6003c49b89b5135a2564479891713160cb4337847126120d1c12382450f8a1a7c2538590803b02340054017802e001c078807f001605dc4d44017800202cc01b801700e2051200bc00b0002004c0048019037e05c44d481650232172407a873b042a04041af8f9911e223cc4ab8c53137e205c40c8b7b1e6639b42f3820f0afe18f406687f10a02112c292400f8012004c00c89b3137e39b41a9400b8002002407b82150462002c32281e1057e1e0c35a8d588017)) (q (ReplayFast.packedGroup 3 0x379422e8187002a0a0414380110e121c1c33c801d1382262c3e085611702164200ec009254a319c73689230a3d004600380050002005c004800f132a25c44b689c1130e319c73682c900210036005800d0037001c00280010026002400780170032265405980371fce10744df89bd1382339c4798c53131644ac76483c90036057c03990150c6a0b9c0fe892d042a00740c08dcb022a523c2c6851f0806385433d847f02064c241238f98803b004c00b800900020014003800b000602cc7f389bd18a63b241db82150cfa1b84046817902ca29540a2809b015e04a409d832f0d5e13140c48ed51319006e00380050026) (q (ReplayFast.packedGroup 2 0x782001c00b0002000c00d81110b6e0594006815f0c1e001c002800f002e00040058003003604442db8165001a03944ca8011136a26b44b88c2d1062102c1d682570e121c1c33c801d0a76063404d818a8023001c002800b0002004c00c80170012003c006815f0006006c08885b702ca0e2421a89951d92) (ReplayFast.packedGroup 0 0x280070002003c0048995000600ac4e0898b0486))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473393 : (runProg 6 (evenMask 217) (s2473393,get4 s2473393 0) p2473393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h84 h91 h110 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473393 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3052,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z845,Z3929,Z845,Z845⟩,Z1529,Z2209⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4007,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1655 1),(R u121 Z2522 121)⟩,⟨⟨(R u27 Z484 27),Z3598,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 Z1225 57),Z4099,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1822 u52 52),Z2707⟩,⟨⟨(R u6 Z648 6),Z3824,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1422 u84 84) u91 91),(R u71 Z2002 71),Z2810⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z894 u84 84),Z3951,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u63 Z1550 63),(R u44 Z2243 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3425,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2568⟩,⟨⟨Z529,Z3635,Z529,Z529⟩,⟨(R Z1293 u58 58),Z4119,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R (R Z1876 u5 5) u45 45),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3860,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,Z2049,Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u112 Z3304 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z949 u84 84) u91 91),Z3969,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R Z1610 u64 64),(R u63 Z2401 63)⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),(R Z4046 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1742,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z575 u108 108),Z3710,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u27 Z1333 27),Z4147,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u6 Z1914 6),Z2767⟩,⟨⟨Z735,Z3884,Z735,Z735⟩,Z1486,(R u121 Z2106 121),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3327,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z3989,Z1031,Z1031⟩,Z1628,(R u112 (R (R Z2484 u108 108) u110 110) 112)⟩,⟨⟨Z451,Z3550,Z451,Z451⟩,⟨Z1181,Z4080,Z1181,Z1181⟩,Z1780,Z2676⟩,⟨⟨Z613,Z3784,Z613,Z613⟩,(R u27 Z1384 27),(R u7 Z1962 7),Z2791⟩,⟨⟨(R u1 Z802 1),Z3911,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,Z2152,Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3100 u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3933,Z856,Z856⟩,Z1533,(R (R Z2220 u108 108) u123 123)⟩,⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4011,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),(R u121 Z2529 121)⟩,⟨⟨Z496,Z3613,Z496,Z496⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4104 u45 45),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1832,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3828,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,Z2011,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z900 27),Z3955,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1563,Z2320⟩,⟨⟨Z368,Z3445,Z368,Z368⟩,⟨(R u7 Z1113 7),(R Z4032 u84 84),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1715,Z2579⟩,⟨⟨(R u44 Z537 44),Z3651,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1298,Z4125,Z1298,Z1298⟩,Z1884,Z2754⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,Z2064,Z2845⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3308,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z962,Z3973,Z962,Z962⟩,Z1614,(R u112 Z2412 112)⟩,⟨⟨(R u65 Z412 65),Z3510,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),Z4052,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,(R Z2620 u59 59)⟩,⟨⟨(R Z579 u108 108),Z3749,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4151,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u6 Z1921 6),Z2776⟩,⟨⟨(R Z761 u48 48),Z3896,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1491,Z2117,Z2887⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3335,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3993,Z1037,Z1037⟩,Z1632,Z2488⟩,⟨⟨Z459,Z3566,Z459,Z459⟩,⟨Z1189,Z4085,Z1189,Z1189⟩,Z1794,Z2684⟩,⟨⟨Z622,Z3792,Z622,Z622⟩,Z1388,(R u7 Z1971 7),Z2796⟩,⟨⟨(R u1 Z809 1),Z3915,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1513,(R (R Z2167 u108 108) u122 122),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3104 u108 108) u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3941,Z866,Z866⟩,(R u63 Z1538 63),(R u44 Z2226 44)⟩,⟨⟨(R u71 Z312 71),Z3408,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4018,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2541⟩,⟨⟨Z513,Z3617,Z513,Z513⟩,⟨(R u121 Z1251 121),Z4109,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1847 u108 108),Z2730⟩,⟨⟨(R u70 Z673 70),Z3833,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1451 u61 61),(R Z2033 u48 48),Z2819⟩⟩,⟨⟨⟨Z88,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z88,Z88⟩,⟨(R u27 Z907 27),Z3959,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1585 u91 91) u127 127),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3472,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),(R Z4037 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,(R Z2588 u122 122)⟩,⟨⟨Z555,Z3665,Z555,Z555⟩,⟨Z1309,Z4129,Z1309,Z1309⟩,Z1892,Z2758⟩,⟨⟨(R u71 Z720 71),Z3875,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R u57 Z2078 57),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3317,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u52 52),Z3979,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1619,Z2421⟩,⟨⟨Z427,Z3519,Z427,Z427⟩,⟨Z1158,Z4057,Z1158,Z1158⟩,Z1760,Z2630⟩,⟨⟨Z592,Z3756,Z592,Z592⟩,⟨(R u27 Z1376 27),Z4156,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u70 Z1935 70),Z2782⟩,⟨⟨Z777,Z3901,Z777,Z777⟩,Z1496,Z2122,Z2892⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3352,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,(R Z3997 u45 45),Z1045,Z1045⟩,Z1637,(R u57 Z2497 57)⟩,⟨⟨Z468,Z3574,Z468,Z468⟩,⟨Z1204,Z4090,Z1204,Z1204⟩,Z1798,(R Z2695 u84 84)⟩,⟨⟨(R Z631 u69 69),Z3806,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1392,(R u7 Z1978 7),Z2802⟩,⟨⟨(R u65 Z826 65),Z3919,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1518,(R u44 Z2175 44),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,(R Z3945 u84 84),Z878,Z878⟩,(R u63 Z1543 63),(R u44 Z2233 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3415,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4022,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z525 u91 91),Z3627,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1263 u91 91),(R Z4114 u45 45),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1851 u108 108),Z2742⟩,⟨⟨(R u7 Z688 7),Z3841,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R u112 Z2042 112),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,Z3965,Z921,Z921⟩,Z1598,(R (R Z2351 u45 45) u48 48)⟩,⟨⟨(R u65 Z396 65),Z3495,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4042 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,(R Z2593 u122 122)⟩,⟨⟨Z565,Z3690,Z565,Z565⟩,⟨(R Z1319 u122 122),(R Z4135 u45 45),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1902 u69 69),Z2762⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R u121 Z2098 121),Z2863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z3983,Z1013,Z1013⟩,Z1624,(R u112 Z2471 112)⟩,⟨⟨Z440,Z3525,Z440,Z440⟩,⟨Z1172,Z4061,Z1172,Z1172⟩,Z1774,(R Z2645 u123 123)⟩,⟨⟨Z607,Z3778,Z607,Z607⟩,⟨(R u27 Z1380 27),Z4162,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u70 Z1947 70),Z2786⟩,⟨⟨Z786,(R Z3905 u84 84),Z786,Z786⟩,Z1502,(R u44 Z2130 44),Z2898⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3375,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1055 u69 69),Z4003,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1644 1),(R u57 Z2505 57)⟩,⟨⟨Z473,Z3589,Z473,Z473⟩,⟨(R Z1215 u84 84),Z4095,(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1803,(R Z2699 u84 84)⟩,⟨⟨(R u6 Z641 6),Z3817,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1413,(R u71 Z1994 71),Z2806⟩,⟨⟨(R u65 Z834 65),Z3925,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1523,Z2183,(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3930,Z847,Z847⟩,Z1530,Z2214⟩,⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4008,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1658 1),(R u121 Z2523 121)⟩,⟨⟨(R u27 Z486 27),Z3599,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u57 Z1226 57),Z4100,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1826,Z2713⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1423 u84 84) u91 91),(R u71 Z2003 71),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u84 84),Z3952,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u63 (R u27 Z1552 27) 63),Z2313⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3427,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,Z2570⟩,⟨⟨(R u44 Z531 44),Z3642,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1294 u58 58),Z4120,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1880,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3861,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1465,(R u112 Z2051 112),Z2838⟩⟩,⟨⟨⟨Z141,Z3305,Z141,Z141⟩,⟨Z952,Z3970,Z952,Z952⟩,(R Z1611 u64 64),(R (R Z2404 u45 45) u48 48)⟩,⟨⟨(R u65 Z408 65),Z3505,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),Z4049,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1743,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z576 u108 108),Z3719,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u27 Z1339 27),Z4148,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u6 Z1915 6),Z2768⟩,⟨⟨Z739,Z3885,Z739,Z739⟩,Z1487,(R u121 Z2107 121),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3328,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z3990,Z1032,Z1032⟩,Z1629,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨Z453,Z3551,Z453,Z453⟩,⟨Z1184,(R Z4081 u45 45),Z1184,Z1184⟩,Z1784,Z2678⟩,⟨⟨Z616,Z3786,Z616,Z616⟩,(R u27 Z1385 27),(R u7 Z1965 7),Z2792⟩,⟨⟨(R u1 Z804 1),Z3912,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,(R (R (R Z2164 u108 108) u110 110) u122 122),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3934,Z858,Z858⟩,Z1534,(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4012,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),(R u121 Z2531 121)⟩,⟨⟨Z501,Z3614,Z501,Z501⟩,⟨(R u57 Z1234 57),Z4106,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1837,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3829,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,Z2014,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3210 u110 110) u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3956,Z902,Z902⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),(R Z4034 u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,Z2580⟩,⟨⟨Z538,Z3656,Z538,Z538⟩,⟨Z1301,Z4126,Z1301,Z1301⟩,Z1886,Z2755⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1475,(R u57 Z2067 57),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u112 Z3309 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z963,Z3974,Z963,Z963⟩,Z1616,(R u112 Z2413 112)⟩,⟨⟨Z417,Z3512,Z417,Z417⟩,⟨(R u71 Z1153 71),Z4053,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1749,Z2623⟩,⟨⟨Z580,Z3750,Z580,Z580⟩,⟨(R (R u27 Z1347 27) u59 59),Z4153,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u6 Z1923 6),Z2777⟩,⟨⟨(R u112 Z769 112),Z3897,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1492,(R u44 Z2118 44),Z2888⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z3994,Z1039,Z1039⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨Z460,Z3568,Z460,Z460⟩,⟨Z1191,Z4086,Z1191,Z1191⟩,Z1795,Z2685⟩,⟨⟨Z625,Z3801,Z625,Z625⟩,Z1389,(R u7 Z1973 7),Z2797⟩,⟨⟨(R u1 Z811 1),Z3916,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,(R (R Z2168 u110 110) u122 122),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3942,Z868,Z868⟩,(R u27 Z1539 27),(R u44 Z2227 44)⟩,⟨⟨(R u71 Z313 71),Z3410,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4019,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1681 65),Z2548⟩,⟨⟨(R Z521 u91 91),Z3619,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1252 121),Z4110,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1848,Z2736⟩,⟨⟨(R u70 Z676 70),Z3835,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),Z2038,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z3960,Z911,Z911⟩,(R (R Z1586 u91 91) u127 127),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3488,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),(R Z4038 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1725,(R Z2589 u122 122)⟩,⟨⟨Z556,Z3668,Z556,Z556⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,Z1895,Z2759⟩,⟨⟨(R u71 Z721 71),Z3876,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),(R u57 Z2080 57),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3318,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u52 52),Z3980,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1620,(R Z2434 u127 127)⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨Z1163,Z4058,Z1163,Z1163⟩,Z1763,(R Z2641 u123 123)⟩,⟨⟨(R Z601 u5 5),Z3763,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1377 27),Z4158,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u70 Z1938 70),Z2783⟩,⟨⟨(R u112 Z778 112),Z3902,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1497,Z2124,Z2895⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3353,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,(R Z3998 u45 45),Z1048,Z1048⟩,Z1638,(R u57 Z2499 57)⟩,⟨⟨Z469,Z3575,Z469,Z469⟩,⟨(R Z1210 u84 84),Z4091,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1799,(R Z2696 u84 84)⟩,⟨⟨Z633,Z3810,Z633,Z633⟩,Z1393,(R u71 Z1988 71),Z2803⟩,⟨⟨(R u65 Z828 65),Z3920,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1519,(R u44 Z2177 44),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,(R Z3946 u84 84),Z880,Z880⟩,(R u63 Z1544 63),(R u44 Z2237 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3417,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),(R Z4023 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z526 u91 91),Z3629,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1269,Z4116,Z1269,Z1269⟩,Z1852,Z2745⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2043,Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z937,Z3966,Z937,Z937⟩,Z1601,(R Z2355 u48 48)⟩,⟨⟨(R u65 Z399 65),Z3496,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4043 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,Z2594⟩,⟨⟨Z567,Z3691,Z567,Z567⟩,⟨(R Z1320 u122 122),(R Z4136 u45 45),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1905,Z2764⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,(R u121 Z2100 121),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3323,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z3984,Z1019,Z1019⟩,Z1625,(R u112 Z2481 112)⟩,⟨⟨Z443,Z3545,Z443,Z443⟩,⟨Z1174,Z4077,Z1174,Z1174⟩,Z1775,(R Z2646 u123 123)⟩,⟨⟨Z609,Z3780,Z609,Z609⟩,⟨(R u27 Z1381 27),Z4163,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u70 Z1950 70),Z2787⟩,⟨⟨(R u1 Z795 1),(R Z3906 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1505,(R u44 Z2132 44),Z2899⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4004,Z1057,Z1057⟩,(R u1 Z1647 1),(R u57 Z2506 57)⟩,⟨⟨Z474,Z3591,Z474,Z474⟩,⟨Z1216,Z4096,Z1216,Z1216⟩,(R u44 Z1804 44),Z2700⟩,⟨⟨(R u6 Z642 6),Z3818,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,(R u71 Z1997 71),Z2807⟩,⟨⟨(R u65 Z835 65),Z3926,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,Z2185,(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3096,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3931,Z849,Z849⟩,Z1531,(R (R Z2217 u108 108) u123 123)⟩,⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1659 1),(R u121 Z2525 121)⟩,⟨⟨(R u27 Z490 27),Z3602,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4102,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1828,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3826,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1425 u84 84) u91 91),(R u71 Z2004 71),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z897 u84 84),Z3953,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u63 (R u27 Z1553 27) 63),Z2315⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3441,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1707,Z2571⟩,⟨⟨Z532,Z3644,Z532,Z532⟩,⟨(R Z1295 u58 58),Z4121,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1881,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3862,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,(R u112 Z2054 112),Z2839⟩⟩,⟨⟨⟨Z161,(R u112 Z3306 112),Z161,Z161⟩,⟨Z953,Z3971,Z953,Z953⟩,(R Z1612 u64 64),(R u112 Z2409 112)⟩,⟨⟨(R u65 Z409 65),Z3508,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4050,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z577 u108 108),Z3743,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4149,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u6 Z1918 6),Z2770⟩,⟨⟨Z745,Z3886,Z745,Z745⟩,Z1488,(R u121 Z2109 121),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3331,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z3991,Z1034,Z1034⟩,Z1630,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z454,Z3563,Z454,Z454⟩,⟨Z1186,Z4083,Z1186,Z1186⟩,Z1786,Z2679⟩,⟨⟨Z618,Z3787,Z618,Z618⟩,Z1386,(R u7 Z1967 7),Z2793⟩,⟨⟨(R u1 Z806 1),Z3913,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1511,(R (R Z2165 u108 108) u110 110),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3935,Z860,Z860⟩,(R u27 Z1535 27),(R Z2222 u123 123)⟩,⟨⟨(R u71 Z310 71),Z3401,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),(R Z4015 u84 84),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1675 65),(R u121 Z2532 121)⟩,⟨⟨Z504,Z3615,Z504,Z504⟩,⟨(R u57 Z1235 57),Z4107,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1841,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1433,Z2017,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z3231 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z903 27),Z3957,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),(R Z4035 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,Z2583⟩,⟨⟨(R u44 Z540 44),Z3661,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1306,Z4127,Z1306,Z1306⟩,Z1889,Z2756⟩,⟨⟨(R u71 Z714 71),Z3873,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),(R u57 Z2072 57),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u112 Z3310 112),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z973 u52 52),Z3975,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1617,(R u112 Z2415 112)⟩,⟨⟨Z421,Z3515,Z421,Z421⟩,⟨(R u71 Z1155 71),(R Z4054 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1752,Z2626⟩,⟨⟨Z583,Z3752,Z583,Z583⟩,⟨(R (R u27 Z1348 27) u59 59),Z4154,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u6 Z1924 6),Z2780⟩,⟨⟨(R u112 Z772 112),Z3898,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1493,(R u44 Z2119 44),Z2890⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3341,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3995,Z1041,Z1041⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨Z463,Z3570,Z463,Z463⟩,⟨Z1193,Z4087,Z1193,Z1193⟩,Z1796,Z2687⟩,⟨⟨(R Z627 u69 69),Z3803,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u7 Z1976 7),Z2800⟩,⟨⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R (R (R Z2169 u108 108) u110 110) u122 122),Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3178,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z3943,Z870,Z870⟩,(R u27 Z1540 27),(R u44 Z2231 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3412,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4020,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1682 65),Z2551⟩,⟨⟨Z522,Z3620,Z522,Z522⟩,⟨(R u121 Z1260 121),Z4111,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1849 u108 108),Z2738⟩,⟨⟨(R Z682 u110 110),Z3837,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1453 u61 61),(R u112 Z2039 112),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z913 27),(R Z3961 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1587,Z2346⟩,⟨⟨(R u1 Z386 1),Z3489,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),(R (R Z4039 u45 45) u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1727,(R Z2591 u122 122)⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,⟨(R Z1317 u122 122),(R Z4133 u45 45),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1900 u69 69),Z2760⟩,⟨⟨(R u71 Z723 71),Z3877,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),(R u121 Z2093 121),Z2859⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3319,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u52 52),(R Z3981 u84 84),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1621,(R u112 Z2469 112)⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨Z1168,Z4059,Z1168,Z1168⟩,Z1768,(R Z2642 u123 123)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3775,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u27 Z1378 27),Z4159,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u70 Z1941 70),Z2784⟩,⟨⟨(R u112 Z781 112),Z3903,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1499,Z2126,Z2896⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3372,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),Z4001,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1639,(R u57 Z2502 57)⟩,⟨⟨Z471,Z3577,Z471,Z471⟩,⟨(R Z1212 u84 84),Z4092,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1800,(R Z2697 u84 84)⟩,⟨⟨(R u6 Z635 6),Z3811,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1394,(R u71 Z1991 71),Z2804⟩,⟨⟨(R u65 Z830 65),(R Z3921 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,(R u44 Z2179 44),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3183 u58 58) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3947,Z889,Z889⟩,(R u63 (R u27 Z1547 27) 63),(R u44 Z2238 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3422,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4025,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1696,(R Z2566 u58 58)⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,⟨(R Z1291 u58 58),Z4117,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1864,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3858,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,(R u112 Z2045 112),Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u112 Z3302 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z945 u84 84) u91 91),Z3967,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1608,Z2382⟩,⟨⟨(R u65 Z402 65),Z3498,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),(R Z4044 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2607⟩,⟨⟨Z570,Z3696,Z570,Z570⟩,⟨(R Z1321 u122 122),(R Z4137 u45 45),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),Z2765⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,(R u121 Z2102 121),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3324,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z3987,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,(R u112 (R (R Z2482 u108 108) u110 110) 112)⟩,⟨⟨Z448,Z3546,Z448,Z448⟩,⟨Z1176,Z4078,Z1176,Z1176⟩,Z1777,Z2674⟩,⟨⟨Z610,Z3782,Z610,Z610⟩,⟨(R u27 Z1382 27),Z4165,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R Z1952 u110 110),Z2788⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,Z2135,Z2901⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z4005,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1649 1),(R u121 Z2516 121)⟩,⟨⟨(R u27 Z477 27),Z3593,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4097,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u44 Z1810 44),Z2701⟩,⟨⟨(R u6 Z644 6),Z3820,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R u71 Z1999 71),(R u63 Z2808 63)⟩,⟨⟨(R u65 Z837 65),Z3927,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,Z2188,(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3932,Z854,Z854⟩,Z1532,(R (R Z2219 u108 108) u123 123)⟩,⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4010,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1661,(R u121 Z2528 121)⟩,⟨⟨(R u27 Z493 27),Z3603,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4103,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1829,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3827,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1426 u84 84) u91 91),Z2005,Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3208 u110 110) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z898,Z3954,Z898,Z898⟩,Z1562,Z2317⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3443,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,Z1710,Z2577⟩,⟨⟨(R u44 Z534 44),Z3645,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1296,(R Z4123 u45 45),Z1296,Z1296⟩,Z1883,Z2753⟩,⟨⟨(R u7 Z703 7),Z3864,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2060,Z2844⟩⟩,⟨⟨⟨Z163,(R u112 Z3307 112),Z163,Z163⟩,⟨Z956,Z3972,Z956,Z956⟩,(R Z1613 u64 64),(R u112 Z2410 112)⟩,⟨⟨(R u65 Z411 65),Z3509,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4051,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1745,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z578 u108 108),Z3746,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4150,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u6 Z1920 6),Z2771⟩,⟨⟨Z751,Z3895,Z751,Z751⟩,Z1490,Z2112,Z2886⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3333,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3992,Z1035,Z1035⟩,Z1631,(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,⟨⟨Z457,Z3564,Z457,Z457⟩,⟨Z1187,Z4084,Z1187,Z1187⟩,Z1789,Z2681⟩,⟨⟨Z619,Z3789,Z619,Z619⟩,Z1387,(R u7 Z1968 7),Z2794⟩,⟨⟨(R u1 Z808 1),Z3914,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,(R (R (R Z2166 u108 108) u110 110) u122 122),Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3103 u108 108) u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3936,Z863,Z863⟩,Z1537,(R u44 Z2225 44)⟩,⟨⟨(R u71 Z311 71),Z3403,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4016,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),Z2537⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,⟨(R u121 Z1249 121),Z4108,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1846 u108 108),Z2729⟩,⟨⟨(R u70 Z670 70),Z3832,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1450 u61 61),Z2023,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3958,Z905,Z905⟩,(R Z1584 u127 127),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u1 Z377 1),Z3470,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),(R Z4036 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,Z2586⟩,⟨⟨Z554,Z3663,Z554,Z554⟩,⟨Z1307,Z4128,Z1307,Z1307⟩,Z1890,Z2757⟩,⟨⟨(R u71 Z717 71),Z3874,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),(R u57 Z2074 57),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3312 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z974 u52 52),Z3976,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1618,Z2419⟩,⟨⟨Z424,Z3517,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4056,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1754,Z2627⟩,⟨⟨Z586,Z3754,Z586,Z586⟩,⟨Z1375,Z4155,Z1375,Z1375⟩,(R u6 Z1925 6),Z2781⟩,⟨⟨(R u112 Z775 112),Z3900,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1494,(R u44 Z2121 44),Z2891⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3351,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z3996,Z1043,Z1043⟩,Z1636,(R u57 Z2496 57)⟩,⟨⟨Z466,Z3572,Z466,Z466⟩,⟨Z1198,Z4088,Z1198,Z1198⟩,Z1797,Z2690⟩,⟨⟨(R Z628 u69 69),Z3805,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u7 Z1977 7),Z2801⟩,⟨⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2170,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z3944,Z876,Z876⟩,(R u63 (R u27 Z1541 27) 63),(R u44 Z2232 44)⟩,⟨⟨Z315,Z3413,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4021,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1684 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z524 u91 91),Z3623,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u121 Z1261 121),Z4113,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1850 u108 108),Z2739⟩,⟨⟨Z686,Z3839,Z686,Z686⟩,(R Z1454 u61 61),Z2040,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z916 27),(R Z3962 u45 45),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1589,Z2348⟩,⟨⟨Z391,Z3491,Z391,Z391⟩,⟨(R u7 Z1127 7),(R Z4041 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,(R Z2592 u122 122)⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,⟨(R Z1318 u122 122),(R Z4134 u45 45),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1901 u69 69),Z2761⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R u121 Z2096 121),Z2862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3320,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,(R Z3982 u84 84),Z1004,Z1004⟩,Z1623,(R u112 Z2470 112)⟩,⟨⟨Z437,Z3524,Z437,Z437⟩,⟨Z1170,Z4060,Z1170,Z1170⟩,Z1773,(R Z2644 u123 123)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3776,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨(R u27 Z1379 27),Z4160,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u70 Z1944 70),Z2785⟩,⟨⟨(R u112 Z784 112),Z3904,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1500,(R u44 Z2128 44),Z2897⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3373,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1053 u69 69),Z4002,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨(R Z1214 u84 84),(R Z4093 u45 45),(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u44 Z1801 44),(R Z2698 u84 84)⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,(R u71 Z1993 71),Z2805⟩,⟨⟨(R u65 Z832 65),(R Z3922 u45 45),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1522,Z2181,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3199,Z35,Z35⟩,⟨(R Z892 u84 84),Z3948,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u63 Z1549 63),(R u44 Z2239 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3424,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1699,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,⟨(R Z1292 u58 58),Z4118,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R (R Z1874 u5 5) u45 45),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3859,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,(R u112 Z2048 112),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3303,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z948 u84 84) u91 91),Z3968,(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,(R Z1609 u64 64),(R u63 Z2399 63)⟩,⟨⟨(R u65 Z403 65),Z3500,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),(R Z4045 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1741,Z2610⟩,⟨⟨Z574,Z3708,Z574,Z574⟩,⟨(R u27 Z1327 27),(R Z4138 u45 45),(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u6 Z1912 6),Z2766⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,(R u121 Z2104 121),(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3325,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z3988,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1627,(R u112 (R (R Z2483 u108 108) u110 110) 112)⟩,⟨⟨Z450,Z3548,Z450,Z450⟩,⟨Z1178,Z4079,Z1178,Z1178⟩,Z1778,Z2675⟩,⟨⟨Z612,Z3783,Z612,Z612⟩,(R u27 Z1383 27),Z1958,Z2790⟩,⟨⟨(R u1 Z800 1),Z3908,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1508,(R Z2142 u58 58),Z2902⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3380,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z4006,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1653 1),(R u121 Z2519 121)⟩,⟨⟨(R u27 Z480 27),Z3596,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 Z1223 57),Z4098,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1812,Z2704⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1420,(R u71 Z2000 71),Z2809⟩,⟨⟨Z840,Z3928,Z840,Z840⟩,Z1528,(R Z2196 u59 59),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473393 ok2473393)
