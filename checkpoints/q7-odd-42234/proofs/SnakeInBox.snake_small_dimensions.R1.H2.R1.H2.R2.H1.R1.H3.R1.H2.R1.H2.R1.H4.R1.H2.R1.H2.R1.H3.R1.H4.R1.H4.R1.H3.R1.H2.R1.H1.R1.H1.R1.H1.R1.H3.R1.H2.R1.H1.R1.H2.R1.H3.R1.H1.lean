import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 12080021544) (lf 55528894341157) (lf 55528894341157)) (lf 1630403) (lf 1603340847750594596)) (node (node (lf 1433735) (lf 3342685) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 128107668971721) (lf 62129722712141)) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 10805813403) (lf 14362402902) (lf 10805813403) (lf 10805813403)) (lf 8389107757) (lf 14967070875) (lf 3326221))) (node (node (node (lf 172037) (lf 3326271) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 109963242962996) (lf 56628003282983) (lf 56628003282983)) (lf 117111747322053) (lf 61029808136231)) (node (node (lf 1543675923) (lf 3539301) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 14630649946) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 130307900350637)) (node (node (lf 1261021641035644936) (lf 1089576) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107859607) (lf 1745091) (lf 8389500989)) (node (node (lf 6375596055) (lf 17046757502) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 1826911) (lf 3211543))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 125356540198966) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 56630687883331) (lf 136904835916005)) (node (node (lf 46732801122323) (lf 3342703) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 663629) (lf 62129856897103)) (node (node (lf 7969822190145161560200) (lf 15301910628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399027) (lf 52232641372183) (lf 140203706269886)) (node (node (lf 2214846489) (lf 14362484822) (lf 2214846489) (lf 2214846489)) (lf 105015911309471) (lf 69825364418591) (lf 3522847))) (node (node (node (lf 1679493) (lf 3211601) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466157489704943750) (lf 13355938164705535475754)) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 7449747535) (lf 140203773485231)) (node (node (lf 120409073901723) (lf 1187975) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 119311441764505) (lf 3416479)) (node (node (lf 6644129827) (lf 17046839422) (lf 6644129827) (lf 6644129827)) (lf 175926021685296) (lf 193520355377184) (lf 3506473)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 14227767336) (lf 99517413499043) (lf 99517413499043)) (lf 55531042021443) (lf 130307766132933)) (node (node (lf 1695919) (lf 3440993) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 139652204838996) (lf 7315267629) (lf 7315267629)) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 100615985488019) (lf 3539327) (lf 100615985488019) (lf 100615985488019)) (lf 103366241058964) (lf 5436465225) (lf 2039929)) (node (node (lf 12684894365) (lf 15301927012) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 745549) (lf 3260687))) (node (node (node (lf 1220741) (lf 3440961) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 125356405981236) (lf 56628540137507) (lf 56628540137507)) (lf 7822338331541218279556) (lf 1612345298024710182)) (node (node (lf 3422740499) (lf 3457383) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (lf 129206509461699) (lf 139104127590573)) (node (node (lf 101715094462613) (lf 12214902838) (lf 101715094462613) (lf 101715094462613)) (lf 101167352037526) (lf 1761427) (lf 2089087)) (node (node (lf 10805829783) (lf 1187880) (lf 10805829783) (lf 10805829783)) (lf 8523341883) (lf 6376087583) (lf 3408153))) (node (node (node (lf 79791760605864921497911300) (lf 3342663) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920688686960707141640) (lf 136351656640566) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98531217821735768159698950) (lf 136355080093924)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703017) (lf 16912449648) (lf 3288703017) (lf 3288703017)) (lf 893005) (lf 69826438324327)) (node (node (lf 50029859659795) (lf 15704563818) (lf 50029859659795) (lf 50029859659795)) (lf 34638576115755) (lf 188022327394326) (lf 2081020)) (node (node (lf 270361) (lf 15302008932) (lf 270361) (lf 270361)) (lf 140200551833775) (lf 140202699612319) (lf 3195173))) (node (node (node (lf 918828892453732484) (lf 3424597) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (lf 44535120437257) (lf 13355938164155175485482)) (node (node (lf 30238247673875) (lf 3506553) (lf 30238247673875) (lf 30238247673875)) (lf 33538661834789) (lf 6375989319) (lf 1144045712696983726)) (node (node (lf 981886983818403986) (lf 1105960) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094124085) (lf 136903762026697) (lf 3547567)) (node (node (lf 11476983971) (lf 102264782405656) (lf 11476983971) (lf 11476983971)) (lf 175925887369248) (lf 6778806307) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 15435874344) (lf 810742502000967812) (lf 810742502000967812)) (lf 97926090784102505085681668) (lf 129757943210180)) (node (node (lf 270353) (lf 3539297) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 128657222615126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1663051) (lf 62129722662957)) (node (node (lf 7895918115861830975622) (lf 1106053) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30239992635415) (lf 7583965257) (lf 3080313)) (node (node (lf 2214846491) (lf 15704580202) (lf 2214846491) (lf 2214846491)) (lf 139100906021021) (lf 8389353557) (lf 3424531))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 136351522422836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 131407277777063)) (node (node (lf 10403094675) (lf 3391851) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 1135037413930401964)) (node (node (lf 119309428007063) (lf 13422862408) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297269) (lf 1744981) (lf 210015244501054)) (node (node (lf 12819095707) (lf 12215001142) (lf 12819095707) (lf 12819095707)) (lf 8523341871) (lf 8523604047) (lf 3522841))) (node (node (node (lf 368657) (lf 3457353) (lf 368657) (lf 368657)) (node (lf 1333091880732508168) (lf 116560715481146) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127007486189767) (lf 1925227)) (node (node (lf 99516071190675) (lf 3359091) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494582086001678942224) (lf 139654889193596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027432133) (lf 69826438291535)) (node (node (lf 10404368998033204142098) (lf 16644087928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455803985946) (lf 119311441649815) (lf 3187075)) (node (node (lf 88521156264080) (lf 15704662122) (lf 88521156264080) (lf 88521156264080)) (lf 1144019321196298398) (lf 1004422578034032798) (lf 3162407))) (node (node (node (lf 385055) (lf 3359063) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 13422690376) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142137864) (lf 130857723322570)) (node (node (lf 47832447000599) (lf 3375485) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125476) (lf 14027448519) (lf 62129856946257)) (node (node (lf 4093878299) (lf 12214919222) (lf 4093878299) (lf 4093878299)) (lf 33539064504365) (lf 1117012018962530504) (lf 3227913)) (node (node (lf 29139809902627) (lf 119856968712216) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 7181459523) (lf 3457325)))) (node (node (node (node (lf 1597603) (lf 3309885) (lf 1597603) (lf 1597603)) (node (lf 25841275035683) (lf 16912449576) (lf 25841275035683) (lf 25841275035683)) (lf 125907571876035) (lf 1062977070777794724)) (node (node (lf 1319057) (lf 3391845) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 12175256455500821782594) (lf 110016824881924623630434348)) (node (node (lf 13745439023113) (lf 1187973) (lf 13745439023113) (lf 13745439023113)) (lf 1396146124410372118) (lf 114912791167120) (lf 16711884985)) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (lf 1135011022429913260) (lf 696349) (lf 3195157))) (node (node (node (lf 1122439) (lf 3178821) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (lf 56630151028807) (lf 130857454854310)) (node (node (lf 1269907) (lf 3309933) (lf 1269907) (lf 1269907)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 69826572574827)) (node (node (lf 7969714099905612644488) (lf 14362386518) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136351858475188) (lf 14564368533) (lf 17114718431)) (node (node (lf 14966841503) (lf 13422960712) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 52232909938719) (lf 3277083))) (node (node (node (lf 1417361) (lf 3195211) (lf 1417361) (lf 1417361)) (node (lf 58826892337187) (lf 126456320278586) (lf 58826892337187) (lf 58826892337187)) (lf 127008023109831) (lf 59930565173291)) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 1695823) (lf 140203773485287)) (node (node (lf 102814874558611) (lf 17046741118) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 122609976533143) (lf 3260675)) (node (node (lf 3422855203) (lf 16644186232) (lf 3422855203) (lf 3422855203)) (lf 4228358177) (lf 778321) (lf 3375401))) (node (node (node (lf 1302673) (lf 3490135) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 117661971955796) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147913) (lf 130857655943338)) (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (lf 1387141674136010772) (lf 14966972619) (lf 1657386792662171728)) (node (node (lf 270365) (lf 13422878792) (lf 270365) (lf 270365)) (lf 68723570860061) (lf 1794139) (lf 3195149)) (node (node (lf 55528894275619) (lf 10201464856) (lf 55528894275619) (lf 55528894275619)) (lf 13356277955) (lf 59930162520101) (lf 3424565))))) (node (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 12214255656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1663171) (lf 1603336999258325028)) (node (node (lf 1695879) (lf 3318163) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 14227996756) (lf 7315234859) (lf 7315234859)) (lf 128107132035209) (lf 62129722712109)) (node (node (lf 100615985504407) (lf 3441023) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524836) (lf 8781650092566125297862) (lf 1657386792527724592)) (node (node (lf 10537361557) (lf 14630469639) (lf 10537361557) (lf 10537361557)) (lf 8389107741) (lf 14698504347) (lf 3162383))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 116560312827956) (lf 56628540153895) (lf 56628540153895)) (lf 125907840344261) (lf 1612349146651181126)) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 139104127639757)) (node (node (lf 1261025489527685128) (lf 12080021509) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015642742935) (lf 1745043) (lf 208915598770236)) (node (node (lf 6375858207) (lf 10200743953) (lf 6375858207) (lf 6375858207)) (lf 4228341815) (lf 6376087639) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 126456051843126) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 128108608659657)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719401) (lf 138554169589866) (lf 3288719401) (lf 3288719401)) (lf 7315529805) (lf 62129856897071)) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (lf 34638710399019) (lf 188022797295686) (lf 17114833145)) (node (node (lf 270367) (lf 14630469649) (lf 270367) (lf 270367)) (lf 140200551866551) (lf 122610245099727) (lf 3457315))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 139650460008506) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 109411845445267746617638954)) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3959840803) (lf 5302214727) (lf 140203773452495)) (node (node (lf 120409073868947) (lf 10200743943) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 136903762043081) (lf 3449251)) (node (node (lf 87650737709102135901454371) (lf 10200875032) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 175926021685280) (lf 6913040483) (lf 3522857)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 14362001448) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 130307766132901)) (node (node (lf 927837191354318982) (lf 3473761) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009381) (lf 119861129461846) (lf 4094009381) (lf 4094009381)) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 118209782145171) (lf 57349) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 7583965263) (lf 3080313)) (node (node (lf 12684861589) (lf 15435874311) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 1024091) (lf 3293455))) (node (node (node (lf 1351813) (lf 3473729) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (lf 8412634141899923931268) (lf 1612349146650951718)) (node (node (lf 3422773267) (lf 3506535) (lf 3422773267) (lf 3422773267)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (lf 129207314800843) (lf 1135037413930598604)) (node (node (lf 119307280507029) (lf 12482723845) (lf 119307280507029) (lf 119307280507029)) (lf 855785096552431766) (lf 1794243) (lf 69826438225983)) (node (node (lf 12819112095) (lf 12080021521) (lf 12819112095) (lf 12819112095)) (lf 4228309039) (lf 6376054863) (lf 3424537))) (node (node (node (lf 684626317392527492) (lf 3375433) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333091880732508196) (lf 138550679928886) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 118210990497987) (lf 128108541542600)) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 17046683760) (lf 62125695672361) (lf 62125695672361)) (lf 14027432139) (lf 61030076833839)) (node (node (lf 50031738740763) (lf 917509) (lf 50031738740763) (lf 50031738740763)) (lf 94902964506261946789871642) (lf 1540282755446259734) (lf 2081016)) (node (node (lf 88521357631641) (lf 15435874321) (lf 88521357631641) (lf 88521357631641)) (lf 140200551833759) (lf 140202699579599) (lf 3227941))) (node (node (node (lf 253969) (lf 3473749) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 125357748158536) (lf 129204227498147) (lf 129204227498147)) (lf 1477224663142154308) (lf 131407546245323)) (node (node (lf 47830433718291) (lf 3539321) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834773) (lf 7449731143) (lf 1076488969238724782)) (node (node (lf 981886983952621714) (lf 12080021511) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124077) (lf 119311307448473) (lf 3383707)) (node (node (lf 93469629776035) (lf 109961363914776) (lf 93469629776035) (lf 93469629776035)) (lf 1597507) (lf 7181492323) (lf 3260715)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 15704342568) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 97926681079912863791333380) (lf 129757943210148)) (node (node (lf 401425) (lf 3228003) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 14362214486) (lf 11611234469) (lf 11611234469)) (lf 58829979623499) (lf 68727060930605)) (node (node (lf 7896026202252887867526) (lf 139269) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 34638307581975) (lf 101553901283135817486237712) (lf 3080313)) (node (node (lf 2214846487) (lf 917511) (lf 2214846487) (lf 2214846487)) (lf 139100905971885) (lf 8389353549) (lf 3490067))) (node (node (node (lf 188423) (lf 3391811) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 138550545711156) (lf 100617059360931) (lf 100617059360931)) (lf 47833655337027) (lf 128108608413863)) (node (node (lf 1220755) (lf 3441003) (lf 1220755) (lf 1220755)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 1053962173263995074) (lf 1135037413527748780)) (node (node (lf 101715094446217) (lf 14227767301) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297241) (lf 5704818709) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 12482723857) (lf 14966579355) (lf 14966579355)) (lf 8523341855) (lf 8523603999) (lf 3162395))) (node (node (node (lf 630801) (lf 3490121) (lf 630801) (lf 630801)) (node (lf 1333091880732491784) (lf 117660227125306) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127008023060679) (lf 61030211084387)) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (lf 11879678096) (lf 15906513101) (lf 69826438291503)) (node (node (lf 10404369013426501156891) (lf 16912449541) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11584825526706189451290) (lf 14967038151) (lf 3195139)) (node (node (lf 1335331) (lf 917521) (lf 1335331) (lf 1335331)) (lf 1144019321196232862) (lf 1144036915530088606) (lf 3211559))) (node (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147973) (lf 130857723322538)) (node (node (lf 30238650327059) (lf 3391869) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136125460) (lf 14966989007) (lf 62129856946225)) (node (node (lf 237595) (lf 12482723847) (lf 237595) (lf 237595)) (lf 33539064504349) (lf 977398781112287384) (lf 3260681)) (node (node (lf 55528088969251) (lf 125354526933016) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 7181459491) (lf 3309873)))) (node (node (node (node (lf 873787397950718084) (lf 3162431) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 17046683688) (lf 30239321546787) (lf 30239321546787)) (lf 117111747289283) (lf 1892455)) (node (node (lf 1450129) (lf 3424613) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 125358956118106) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 110016824868412175078228012)) (node (node (lf 18143619768329) (lf 10200743941) (lf 18143619768329) (lf 18143619768329)) (lf 1396149973036613654) (lf 114912656949392) (lf 136904835801273)) (node (node (lf 4228112411) (lf 16912449543) (lf 4228112411) (lf 4228112411)) (lf 1135011022429913244) (lf 1024077) (lf 3227925))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 116560447045686) (lf 819750800901554310) (lf 819750800901554310)) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 630859) (lf 62129856929871)) (node (node (lf 7969822190145161576596) (lf 14630469637) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136351858475160) (lf 14295802005) (lf 17114718399)) (node (node (lf 8191210140627843104918) (lf 14227767313) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 69825364451407) (lf 3359007))) (node (node (node (lf 1679505) (lf 3244363) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 128655343566906) (lf 58827831877675) (lf 58827831877675)) (lf 7896134315035445444742) (lf 59930564976683)) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5436465227) (lf 131407411994831)) (node (node (lf 120409073885339) (lf 139271) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 999917878962077846) (lf 3293443)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 4228259873) (lf 778273) (lf 3408169))) (node (node (node (lf 1433745) (lf 3539287) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 119860995244116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107132035269) (lf 1941613)) (node (node (lf 84022336846697872777953286) (lf 3539325) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916265447589) (lf 16040714443) (lf 1657386792662171696)) (node (node (lf 4093878293) (lf 14227767303) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 6376087627) (lf 3244301)) (node (node (lf 29140078370853) (lf 136349643374616) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 55531981545509) (lf 3473717))))) (node (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 12482723880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 1433759) (lf 3375457) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 136353669906516) (lf 3288703013) (lf 3288703013)) (lf 8560262142083443769540) (lf 68726792478821)) (node (node (lf 118208171548823) (lf 3473791) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524820) (lf 1712209) (lf 811059)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 122060489179290) (lf 3211535))) (node (node (node (lf 565253) (lf 3375425) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 117659824472116) (lf 30239724199971) (lf 30239724199971)) (lf 125908377215173) (lf 1612349146651181094)) (node (node (lf 3422724115) (lf 3408231) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 138553095848026) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 1261025489527668744) (lf 12080685108) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 104465954168998) (lf 1794263) (lf 16980484285)) (node (node (lf 86441664369572614550798358) (lf 10201735192) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228341807) (lf 6376087631) (lf 3277079))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 128655075131446) (lf 26940786663433) (lf 26940786663433)) (lf 98530627489893313900199942) (lf 136904835915977)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 139653681234026) (lf 62125695688745) (lf 62125695688745)) (lf 630853) (lf 69826572574799)) (node (node (lf 50031738724379) (lf 15436128358) (lf 50031738724379) (lf 50031738724379)) (lf 33539064487979) (lf 1540282755446259734) (lf 17047716088)) (node (node (lf 2214830105) (lf 14630920282) (lf 2214830105) (lf 2214830105)) (lf 140200551866543) (lf 140202699612375) (lf 3522851))) (node (node (node (lf 1679517) (lf 3375445) (lf 1679517) (lf 1679517)) (node (lf 10994736881380318609451) (lf 116561655005256) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 40136939708425) (lf 13355938164705535279146)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 6375989323) (lf 140203773452463)) (node (node (lf 837756402579759250) (lf 10201653272) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 119311441666201) (lf 3482023)) (node (node (lf 11208532131) (lf 98966247473176) (lf 11208532131) (lf 11208532131)) (lf 1441185969645944864) (lf 7181475939) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 14630469672) (lf 125906229436579) (lf 125906229436579)) (lf 55531042054213) (lf 128108474179749)) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 118209782210711) (lf 1105925) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680295) (lf 62127843418185) (lf 3080313)) (node (node (lf 846764701413228692) (lf 15436144742) (lf 846764701413228692) (lf 846764701413228692)) (lf 139100906021045) (lf 745501) (lf 3326223))) (node (node (node (lf 1613957) (lf 3506497) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 128654940913716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412670170696942895236) (lf 13208364209366475784230)) (node (node (lf 10109040946669330530323) (lf 3539303) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4228243499) (lf 15301738596) (lf 4228243499) (lf 4228243499)) (lf 129207314768067) (lf 1135037413930598572)) (node (node (lf 119307817394327) (lf 12483338298) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 1794195) (lf 210015244632158)) (node (node (lf 14966595743) (lf 12080783412) (lf 14966595743) (lf 14966595743)) (lf 4228309023) (lf 8523604055) (lf 3473689))) (node (node (node (lf 900799099506311300) (lf 3408201) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920688686960707141640) (lf 139650191573046) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127007083520195) (lf 136355080093896)) (node (node (lf 83418980732527781374738436) (lf 3506545) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703085) (lf 138555109113976) (lf 7583703085) (lf 7583703085)) (lf 13758980293) (lf 69826438324303)) (node (node (lf 50031738707987) (lf 1089648) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051498) (lf 14564384967) (lf 2064632)) (node (node (lf 88521290514576) (lf 15436226662) (lf 88521290514576) (lf 88521290514576)) (lf 860289795624386718) (lf 140202699579551) (lf 3309861))) (node (node (node (lf 385041) (lf 3490133) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 126457259802696) (lf 129205167038635) (lf 129205167038635)) (lf 1477220814650114056) (lf 131407546245291)) (node (node (lf 30238650343447) (lf 3187075) (lf 30238650343447) (lf 30238650343447)) (lf 29140480991253) (lf 7449862223) (lf 1144045712696787118)) (node (node (lf 1286173) (lf 12080701492) (lf 1286173) (lf 1286173)) (lf 4094124061) (lf 136903762026649) (lf 3178761)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 4765294659) (lf 6913024067) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3195197) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049348) (lf 917544) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 97926681115943859833552900) (lf 127558718357668)) (node (node (lf 663569) (lf 3309923) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 136353804124246) (lf 12684992683) (lf 12684992683)) (lf 58829979639883) (lf 68726792429645)) (node (node (lf 7896026205551422750854) (lf 1187845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973036711974) (lf 114912858317001) (lf 16712016089)) (node (node (lf 4228128799) (lf 1106032) (lf 4228128799) (lf 4228128799)) (lf 139100905971869) (lf 696397) (lf 3522835))) (node (node (node (lf 319495) (lf 3424579) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 139650057355316) (lf 127005338427555) (lf 127005338427555)) (lf 56629748359235) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 1053962173398212802) (lf 1957999)) (node (node (lf 119309428007061) (lf 14228168788) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 186922681532436) (lf 1720444884026638398)) (node (node (lf 12819095703) (lf 12483436602) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 52232909938767) (lf 3195163))) (node (node (node (lf 9887797121271134814212) (lf 3539273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 61030211084363)) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 15906480325) (lf 110621361578709332567638062)) (node (node (lf 102815008792731) (lf 16912523388) (lf 102815008792731) (lf 102815008792731)) (lf 11584834533905444192282) (lf 14967038103) (lf 3219847)) (node (node (lf 2617548835) (lf 1187952) (lf 2617548835) (lf 2617548835)) (lf 1144019320927797406) (lf 1144036915530023070) (lf 3227943))) (node (node (node (lf 647215) (lf 3424599) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 138551887888456) (lf 129205167022243) (lf 129205167022243)) (lf 128107132035271) (lf 1071986469458493610)) (node (node (lf 47830836371475) (lf 3416479) (lf 47830836371475) (lf 47830836371475)) (lf 1387137825643986964) (lf 16040730831) (lf 62129856716849)) (node (node (lf 2214830101) (lf 12483354682) (lf 2214830101) (lf 2214830101)) (lf 68723570860085) (lf 1117012018962530456) (lf 3326217)) (node (node (lf 29140078338083) (lf 126454038577176) (lf 29140078338083) (lf 29140078338083)) (lf 6644359235) (lf 106993846205060452603936802) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 100067638165556) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 61029808365639)) (node (node (lf 1712273) (lf 3457381) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 126458467762266) (lf 15906218149) (lf 15906218149)) (lf 12175328519692063703115) (lf 139104127639781)) (node (node (lf 18143619751945) (lf 10201636888) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091751) (lf 1761493) (lf 136904768684216)) (node (node (lf 6375596059) (lf 16912539772) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 1024029) (lf 3277077))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 117659958689846) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 47834057990211) (lf 1071984270166769830)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 62129856929839)) (node (node (lf 7969822186296669536392) (lf 14630821978) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858458776) (lf 118761551593620) (lf 17114587327)) (node (node (lf 1318945) (lf 14228267092) (lf 1318945) (lf 1318945)) (lf 96114251522628260181950494) (lf 69825364451359) (lf 3408159))) (node (node (node (lf 1286277) (lf 3342667) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 12483166266) (lf 58827831894059) (lf 58827831894059)) (lf 8486430125394151096454) (lf 61030076801067)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 5436465223) (lf 131407411994799)) (node (node (lf 102815008776339) (lf 1187847) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 119311441764553) (lf 3326211)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 4094042145) (lf 6376005665) (lf 3424553))) (node (node (node (lf 1695889) (lf 3391835) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 62129722712165)) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447573) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 237589) (lf 14228185172) (lf 237589) (lf 237589)) (lf 4094074909) (lf 1558297154224209946) (lf 3260685)) (node (node (lf 55528357437477) (lf 138548666662936) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 59930162274341) (lf 3506485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 13422362664) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530236715075) (lf 1603340847750348836)) (node (node (lf 1695903) (lf 3408225) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 138552693194836) (lf 4094042157) (lf 4094042157)) (lf 7969930299079227113608) (lf 59930565189709)) (node (node (lf 118209782161559) (lf 3506559) (lf 118209782161559) (lf 118209782161559)) (lf 101167217803412) (lf 62127843434573) (lf 24831082546)) (node (node (lf 10805813397) (lf 15301640199) (lf 10805813397) (lf 10805813397)) (lf 95509714816837451367415836) (lf 745557) (lf 3244303))) (node (node (node (lf 1122437) (lf 3408193) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 119858847760436) (lf 56628003266595) (lf 56628003266595)) (lf 125908377247941) (lf 13208364209366475784230)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 139104127590605)) (node (node (lf 84122774184073) (lf 12214255621) (lf 84122774184073) (lf 84122774184073)) (lf 104465954168982) (lf 1761475) (lf 16980476092)) (node (node (lf 10805829787) (lf 327697) (lf 10805829787) (lf 10805829787)) (lf 4228341791) (lf 8523604059) (lf 3375385))) (node (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 12214730806) (lf 26940786647049) (lf 26940786647049)) (lf 98531217785703672605851654) (lf 136904835899593)) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 16643981424) (lf 7583703087) (lf 7583703087)) (lf 7315497029) (lf 69826572574767)) (node (node (lf 32437673615379) (lf 15704342533) (lf 32437673615379) (lf 32437673615379)) (lf 33539064487963) (lf 188022797295638) (lf 17047716088)) (node (node (lf 270365) (lf 15301640209) (lf 270365) (lf 270365)) (lf 140200551866527) (lf 140202699612367) (lf 3178789))) (node (node (node (lf 1679533) (lf 3391829) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 117661166649416) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453641) (lf 13355929156955920744490)) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 7449731147) (lf 1144045712696983758)) (node (node (lf 981871590655615122) (lf 327687) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 136903762043033) (lf 3514795)) (node (node (lf 11476967587) (lf 100065759117336) (lf 11476967587) (lf 11476967587)) (lf 175926021586976) (lf 6778806339) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 15301640232) (lf 125906229502117) (lf 125906229502117)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 126458199326806) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 6715326495144419672198) (lf 1089543) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307680279) (lf 7583965261) (lf 3080313)) (node (node (lf 1302559) (lf 15704342535) (lf 1302559) (lf 1302559)) (lf 139100906021037) (lf 6107603021) (lf 3358995))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 12080513076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670172895966150788) (lf 131407277777095)) (node (node (lf 10134659219) (lf 3359083) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 1067481769849749676)) (node (node (lf 101715094462601) (lf 13422362629) (lf 101715094462601) (lf 101715094462601)) (lf 101717107974297) (lf 981902380739608722) (lf 210015244632126)) (node (node (lf 10671579287) (lf 12214255633) (lf 10671579287) (lf 10671579287)) (lf 8523341879) (lf 6376054815) (lf 3490073))) (node (node (node (lf 237585) (lf 3424585) (lf 237585) (lf 237585)) (node (lf 1333088032240467976) (lf 109963645616186) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 118211393167559) (lf 136355080077512)) (node (node (lf 83418980840616371454885892) (lf 3539313) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7583703081) (lf 139654620758136) (lf 7583703081) (lf 7583703081)) (lf 15906480331) (lf 69826438324271)) (node (node (lf 10404224882845128286226) (lf 16643981317) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455804051482) (lf 14564384919) (lf 3162371)) (node (node (lf 88521290481808) (lf 15704342545) (lf 88521290481808) (lf 88521290481808)) (lf 1144019321196298414) (lf 1144036915530088654) (lf 3326245))) (node (node (node (lf 647185) (lf 3539285) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 128656283091016) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142154248) (lf 131407411765419)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 14027448523) (lf 1144045712428351662)) (node (node (lf 1946378261) (lf 12214255623) (lf 1946378261) (lf 1946378261)) (lf 8389107771) (lf 136903761928345) (lf 3211529)) (node (node (lf 24741763391523) (lf 117657945423896) (lf 24741763391523) (lf 24741763391523)) (lf 5033730115) (lf 6913024035) (lf 3391789)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 16643981352) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 129757741613220)) (node (node (lf 1187977) (lf 3375461) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 138552827412566) (lf 15906218155) (lf 15906218155)) (lf 58829979607107) (lf 68726792429613)) (node (node (lf 1253401) (lf 1089553) (lf 1253401) (lf 1253401)) (lf 1396149973036711958) (lf 114912791199888) (lf 16712016057)) (node (node (lf 6375612447) (lf 16643981319) (lf 6375612447) (lf 6375612447)) (lf 851282596235411612) (lf 1024085) (lf 3178773))) (node (node (node (lf 581639) (lf 3490115) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 102266795671606) (lf 127005875298467) (lf 127005875298467)) (lf 47834058006599) (lf 130857454854342)) (node (node (lf 1237139) (lf 3178861) (lf 1237139) (lf 1237139)) (node (lf 12819226795) (lf 15435956326) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 62129856929895)) (node (node (lf 6789122479188201341064) (lf 14362001413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717040857240) (lf 14564368581) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 13422362641) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 69825364451415) (lf 3244315))) (node (node (node (lf 1286289) (lf 3162443) (lf 1286289) (lf 1286289)) (node (lf 32438747504683) (lf 125356808634426) (lf 32438747504683) (lf 32438747504683)) (lf 127008023044291) (lf 61030211084331)) (node (node (lf 99516339658901) (lf 3473779) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 1062963875027697860) (lf 110621361574202983892762670)) (node (node (lf 120407194837147) (lf 17046683653) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 14430036119) (lf 3227907)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 4228358193) (lf 1144036915261587614) (lf 3309863))) (node (node (node (lf 9961593105864873607174) (lf 3473751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 139651399532616) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906183) (lf 129758144315562)) (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 13893198023) (lf 62129722499121)) (node (node (lf 4093911069) (lf 13422362631) (lf 4093911069) (lf 4093911069)) (lf 68723570860077) (lf 1117012018962432152) (lf 3178765)) (node (node (lf 55528357404707) (lf 128653061865496) (lf 55528357404707) (lf 55528357404707)) (lf 11880144576919061954627) (lf 1876069) (lf 3391797)))) (node (node (node (node (lf 73733) (lf 3309887) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 102266661453876) (lf 30239724216359) (lf 30239724216359)) (lf 125908377182403) (lf 61029808365607)) (node (node (lf 1204243) (lf 3506533) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 128657491050586) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 130307900350669)) (node (node (lf 1261025489527685140) (lf 327685) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015777091735) (lf 1794261) (lf 2072701)) (node (node (lf 4228112407) (lf 17046683655) (lf 4228112407) (lf 4228112407)) (lf 1135011022027194524) (lf 12839492371139302883356) (lf 3162391))) (node (node (node (lf 1630343) (lf 3293509) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 119858981978166) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 56630151012419) (lf 130857387475110)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 15704391786) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 69826572574823)) (node (node (lf 7969822190145161576584) (lf 15301640197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 1761367) (lf 140203773386943)) (node (node (lf 2214846489) (lf 14362001425) (lf 2214846489) (lf 2214846489)) (lf 105015911309487) (lf 69825364418639) (lf 3440927))) (node (node (node (lf 1417349) (lf 3178833) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 136351925076026) (lf 58827831861283) (lf 58827831861283)) (lf 8486466154191170060422) (lf 13355938164705535475786)) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405347) (lf 6376005711) (lf 140203773485263)) (node (node (lf 120407194820755) (lf 1105937) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637226) (lf 136903762043093) (lf 3350935)) (node (node (lf 3422871587) (lf 17046683665) (lf 3422871587) (lf 3422871587)) (lf 1441185969645944864) (lf 663585) (lf 3457321))) (node (node (node (lf 1302663) (lf 3178845) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 126458065109076) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 68727060930667)) (node (node (lf 84023517546408279781031942) (lf 3383707) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973625493) (lf 16040714439) (lf 13577312605488510795824)) (node (node (lf 499741) (lf 14362001415) (lf 499741) (lf 499741)) (lf 8389107765) (lf 14967070923) (lf 3293453)) (node (node (lf 55528894308389) (lf 139648178307096) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 1603340847750594628) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c499859712a61d0c3ef871c97bf09244938b990e3a30c43a187df92ae039c011801f064e0ca41d0821717be247c49787df049d30c64a9858b0a3e24ea124c78d1246008c01082d505ea1fd43fb876b0ec223f43ed8827185e255c124891e983323d43ed4b998f1a248c000891b004600841998717124e247c16a82f50fea1fdc3b5876111fa1f6c413824912ae0ebc5cc872f042e088c35a863912850926011801f12960b3c12483130e8630641f04c2f8b5a30aa616c02500422d3a615c3af0e6130a621d8c278b5a2fc4612cb4b0a852f0e472887496ef23fc438478d8f1a000448d833501ce2454486801d16ee1c54612895712962f0c4938bab168e0f2c10b8bdf009a04fc09e818703992f0e000891b066a039c48a890d0046007c00e891f059e094c3ed876110ce2e6c49980db027a01343228bc317bd30963c68b7701ce309438a800112360cd40738915121a00745f888fd0ed621945cd893301b604f429e847f00992dde000891b066a309c4ab874312a61c742b68b76984f000448d833501ce309438e8b098ada24cc5cd8b0917e130961d083af1756249a3c6c9370f1a255c3a1851d12a62dde2cb893295a70b3c129478d926e000448d83350ace1c74073890d003a1e344938bab168e0e8410b8bdf125e252c5bb8ad28f1b008c00f83af1296247c16782530fb21dac47e878d0e61303659f889697bf191c3228c0d17bd307e60f894298471ca43a44c21837a04fa606c943181a24fa60fcc01127d20763c488bd103920564778814983b17ac60dc43b0c4530661bf89529807008c0108bd585aa2e12000c00117aa253a3c6c5a718051d7e03b875f0f192fa639a8bb587ce1bd42f04bb18a221782429c8a311fe212a000cc1101e203bc07380008fbf009400f87d90fc21dac3b388fd10a61cc42a0846c8003072400f8021024a1eb43b287df0f561d8c44487a70ed623f449380231762248c5f4837f12a61d0c4a589570b5a1cc42f0872d07620f5c28586bf00022ed25d8c023003e2d1c10b8bb097b72f6c2384b77804a007c2888b76982f1b443964c1385aa0bd2608c9371822304c4994c1586621c72609c5871805304628e8936981f07240924c0d97de30023f1c7690fc51f7647287dc98172db444b4c0983720aec1e94ad3928608dc5694bc5978a1f72603cb81167930162d887349807149449d4c01804a008c4894bff884a18425fecad70ff12fee35f8bf98bc6188a5fbc5e30c512fd62f186bf0c492fce1e1836097e316b43984bef97b21f6a5eac1c917a92fb6229863697ab008400f8bd497d72db44424be98046008400f812505f22f743d44be78576022a584cb0911f92f965ee882697c7085c5a34be18b621784270872c97bf008c00f8bb097bb23d43fb4bdb909a2f6647a889897af2bc43ec4bd58e1e04945e9c8e917a3223c3d74bcf88a6156a5e6c801179723fc4124bc98ec6238a3d9c8ed0f652f1e4718bc591ca20a25e1c22312852f0639884ed0e5d1ed647787b4977f1a3459d4b6f8e1e2dbc3984bbd8a8613ac3964bbb8d8a1cb25dcc76b176f23f43984bb58492247a5d9c38d06c12ec6127891e975f17ac5d6c8e7115218925d5c331064d2ea63b287de974f1c1c3fa88ff11a12e96354806897471dac47e872c974323d44794b9f8abe1c725cec24f163f2c7c47e4b9b804a008429a4b998046008416a82f5062a2e5e57887f4972b1d844524b938b4e1cc25c8cb51049d242e48587de971f2c6417847ff8ed21ffa5c6c86717171d845c4c8e10e1d2e1e5b7870e970b1c4447088f50fee0bd25c1c76710d92e0629a8b7f913a232c4354b7d90da2dee44787fc96f323d44334b778d7e11c43978b6d10952dd63018b73961e1fea5b8c72f16df237c5b6c8ff11f92dae218863a96d32cfc46f4b6796361c425b2c8e316c723944634b618872188a489c5e30c05242e46588e68003244c000890b16bf01dc11887870fab23743ea480d8ed620325aec2d716b7008c01082f496b3094c5a8cb510fbd2d5e212848e96ab1f845a9c76710a52d463b288e70e252d3e4338534969b110c2a184ed0c452d2e43a88e51205211e46e88468b6b16d45a4c4430a852c663888b190fed2d1e1988328968b114c322863a96871ee43f5c8bd0fd52d0616b837505e12cfe47f88a2967b10343014b3b8bc6180259cc2a304c12cde42b88ed10712cd630a861309aa10a2594c4ff16512cce37284ff01152cc613a8678965f179433e8660965b1794342865e965723c4457c8ff115d2ca615f808a964f17943344b25842e07aa591c24b1643228c58fc8ff0fb12c7646386fa9637226458cc8f511c12c5e07c80f715b92c5640388a9919622a2589c1ed0c2d2c461e385cd0e812c3e3b2889c961b03c418b4b0b84460c52584c76b10c92c1e108861695ef001c1008af6960b0e445724b038ce619e414f84cf00d11e160f681ea8ef31e143aac0550eaa1de2580c6b70c492bfe3a880c115fb1d3c0034afb895a19da57cc00715ef01543a78af591da1dda579c711062a237c578c8ff10012bae575878295df21c43b58aed91be1c2a575c8ed10bd2ba6218854295cf228c3114ae58d4a1a8c0344ae3876a1cba570c68d15bf0dfc3914add845208ac56dc00700ee1d4c477878495b31e1403b4ad78ec623da56ac3fb0ce12b4e29385290035) (ReplayFast.packedGroup 6 0x27842d6887513aa314635c872c913314b40b24875813a025c47e89030ed61d8c432887518a118164dc89d101fe17944ea867d197a274407f8605113226f244ec0f1136122664e8867d0ada269464e87508ecb0e8439846058bca103429a886b0eca227464d86048eef2d9c59e476186ce1c9a3a8c9d10bca03fc4ee86011132226c3b087630f52221c46288f7196605fc2cb859b137a15a44dc89d512ba2454046851117161be415482870d7601543bb87510f06072403b811f03421782669c1c10bc133463898b1b0c01333e3a189d8999b08dc31f4ccb846e18ea664c1c91761331e2f28600998b0ea45c94cc3875233060e483e2905f2c6417c47698ed220ba65ec8fd0ed632ee44b8600993f1b243114c9d8e8627544f08c978d7223462d6872c81ff27440f680ff0ec21ea441388e313b232ec4d481ff135a2344183830301760d9c1c68cc113ba270464b89a5193e039c07889b1064e0e840e48cc2992f15b464ac597137923462f281ed135207fc4d6805900ae26d465e80bb192e26942b6856f025626f44dc840d0a6a21943b588d1193a26c41818327192a0e7264bc9a9197a02ec66089c103da01ec03c805900ae327c07380f1060626c41ce8c97064d330e092824707bd33062b185671372269465fc1c9188532f60f683069977238c38c89d899730b7418b4ad795ae226a65ac331060531f628886f89717144438148e3971603fa433c43b0c511ebe364862481ff274446988f3135231f44ec886701fe1ebc4d283670e22238c3b1882903920fa4658c2cf13a91ebe1b381ff135a179465a81ed0f5d32b612183e09953036c18440ff935207fc4d681ed01fe0c22653c40b0bfd328e203843308d903fe29c80fe993f072408f4867935207fc4d681ed10ce0c0a649c0f107460c5a433c1ed135207fc4d680ff10ce269463e8ca713b1219e06d830681ff31f407f89a903fe26b40f981fd11a6226443389d1137a32944de853f03da15d42f2895d122a02342cb859913ba01543bb87510e9e1ebc649830308120e3400389b505ca1c1a3d7c135065e0c2464f89b081ff26a463e89d903fe26b444c89d10bca270465480ff065e32b44d8867b0d0a1c3c4ee88df0ed61c9c1c689b505ba312a07fc9c1195231f44d481ff03da32c44de80ff0ecf165c4ee40ff83da26a40ff8c7d138232a46588057123203fc05980e081ff274444c8c7d13b226a40f681ff03fa27046548cb1137a32944d289ad12ba2454046870f11c623a43b1876710521ebc184836719460e3419d80bf018a26d40e4830b00aa0f8c1f48777074e091c3a881230f3e03fa658c9a5138226a44ec85310aba26e438788e311d21d8c3b388290f5e32c419d4cb78cf61c9a65ac9dd19671a143914cb1808626b44ae891506160724092812301760284184836707c6067c07f879f0ea21e5c0be80ce995f088c3144cad8aca15844dc8c57137932a64d481ff135a219c0f68ca9134a15942b089b9137a10346494cab817614d2654c9a918fa32a44ec4ca386ce328a654c1ff135a07b41818ca786ce32446514ca58bca1a1c20785fe9947072438988e311d21d8c3b388290f5e0fa4650c247024931f644c89d10bca31f46504801900223fc3d34ca18bfe326e33e89d4992714d4648c0bb060d31f64d481ff135a07cc0fe88d303da27442f2895d122a023402b891918fa26e42b4856f137a103c204859900aa1ddc3a8874f000e027c0708307066226c4170870698fb27544d4840d137a15b44d28043192227042fe81ff135a23cc46981ed13a217942888c7d1362324c64d830313ba327e1c689b5193b0b743834c938392324a64dc72319330d9c1814c7d8ada01e44b08331060e0c0c06a836702222eac63e8c9580f601e464a4c978e860f4a64ac743071a0f4a649c331136203c416781230e062d8e5b187aa9923158c2af89b9081a26f2647c6b50c6d32362f28c8b8cfa17fa644c3a10659321e00387d30ea723bc3a94c8583920fa20e2c0c3038a047a641c1c70ef31de403b4c81851631fe14283e098fb1c8c4ee4c7b8862152257ac05515ea1f4263cc0f10a9131de145828507d131d6429846a95cf10ec28886f9118623fc5734c7385aa0c5a638c6690cc212f424c4c6f8d923042636c1c3075a0f9a635c0c305e531a6063853498cf07242f04c6586d20f8a631c1c90245318635a8c5f842e189262ec2d706d20bc262dc77700a931660ff8b3c98af10342ff4c5585b62bf2629cb810bfd31462a18535086210142444afd8ea22bf2627c43b0a85313606382f2989723443834c4996e61802399c3a90e65215e476885687370fec266842e87330e6c0318398864307941908306988f134c2688610988b08d431d4c438086049260cc4510c6d1fde60c87f698832f243854851919621425b8cb710e1530fe33d8610987b085c31f4c3b846e0ca261cc4310c7d30de10b8314986b0ed45f84c3385520f9a618c8e1169f1d845a74c2d92662e365c68b9a96b3092448f8b59129530461d7872e97bf085c31c4b598046007c1678b589733085c1944b098ed621c42a147df8ace1c723c6c6470c8a307a1ecc67b0dfd09264a78c110f1a248c000891b00460084124856d0ade24cc4978b9b185a165c436876112a61d9c44387430ffa252c4ab82f90a222c242d683d90bc109265cc8249124e)) (q (ReplayFast.packedGroup 6 0xb4604982d0819b008406640cf8042033a103c023040d080e0118202840b008c10240fb806603ea117c035045d08b601a822c846300d41184445806e1112224c0370891111e01b8446882700942094411804a1042023c01f008d011600f80448a2702542894049803e0122065c0210195345e3238cfa8a37159c68b4519813a1462230c03f08c1116e01f845a88bf00fc22f445d807e1172216c02d0859013601c804c8a2f027428d42d3813a145a06fc02901bd038e01480e281c300a407040e58052039204dc09b05a5073e04c81ce809700e402541d18132074259cc27f16712ca601f8b28821f00ec087411180760442089c03b0225090601e8240847700f411d411580760452214c02d085108560158214839b02640e6423f807a08fa11ec03d047910be016842e885700b421542138056084a108c02b042137e60148df89b2b13346ca439b805a0e6a71bc31b042e31ec31e474f8bc617b42f78007040a1d3c47687c69c6b1c1416f82030c0138ce033839e9c63240c5f84e2f88b218fa716c8fd0e5d38ae25586709c5318ec10b8e27862a33bc3974e2589561b6c3384e238956140a45ac8cb11692dae10b8b6a8ff323943fc4e218cfe23ca458c8f51161387e21186189c3b1a7c33884cd0c2123ce38788f311c1386e0d983609c3309b41af47838f0601da70bc4a10ce1385614b82789c2714142f0441588de11c41f684149c230acc15883149c1f05f4179477f80aa220c3bf4e0d8b6e150a705cc41118d382633f87229c0f162c53d4e05880a11aa464c8c91196222a701c2d501e20c64672854a9ba3374437c4e018bc629f240ec81d00ed1d4e3a98006907f220c41f483d91ba20f26ffc2a7054a0c526fec27306bd20ee477883a9bf719f45404df98162060c0724df7886212326fac1e906bd37ce13c835e9be31ad46f7c4310c6d37b647e86fa9bd719ec4794de981e227b26f3cb4b19ad23ce47a88f30e45342e2d68d0a9bcb08a42f786249bc7169c6f0c6c90e592bae57580769bbf09d41af4ddd8cfe2a026edc4051bb310c46ea4dd7837a17825b4cb690e15375628284869a371be4451cd1b1145374e37d8dd18e46373e5d088c49b9b108c3084dcb86ca0d7c0c28b029b9301dc3c1876c9b8f19ec38146ad8d3a19ca355c6ab00ce1ab2421c8ed1085371630086070bce1042453c8e5114e18926e1c2dd076a0d3a6e0c23706592f2e03280630d5d0f46228863a879f0f4404283ce90e32f2c4384dbf877617043984d739ae6229a66cc35f06c60f0466c4dbd87822ca26ddc5ab0bc236e626e85429b6f019403383969b670ccc0838db7027e11e46d94db7830e07346dac1ab064d36ce2ad832706521cf46044db183720f4a6d7c5110d6e19fc37c4dad8e1a2da43144dab860e0c0c0c580e09b530dbc52d4b35966a00b430a4da785ba36961d1831491a7234c3834be7807a2f9a6d1c2d705aa28da6d0c40d1b3f1c1c2ff8b0f11ad365e0ff8d971a1936764cc808a9b37161420184b09b33178c2f28ab48f0723b43c14d9796e60bc26cac3fb0961364e551856914d136463118c0d0bfd338e3838ce30a85363e03b80fb0f1222f43d24d8d87421d026c5c2d705e136261e1832c9b0f1d0c4f04d8585aa2c326c1c67b1b030b3c3814d2b813a025c218843b1a55213e472884f08de010c4d44d558ad23552434c8e510d135fe28f89bc9137239444d4d7d8a4a27023d5c8e50f5535c66b889049af70cdc38e4d79859e0f9a6bbc8e5109d35d62f586c919e9202e418880a9ae72394481872e9ae322a43114d6f875e27826b6c6f507cd35ae35a86729ad30e843974d67816a0d826b2c6b713a1358e21d8d618a86188c6afc8a910ed35766a5882a9ab714744e04ce98d6a33a26acc3a10649355e32086389aab191c5ab4d538d7e27526a8caef0a852d5e04e809716ad353e4828d4d8e02352e46588c89a9310ec6a3c51108d5351620184ae9a871d0c3764d418c862ffa69fc07d00b600640f384af0ced2dee2d38d0a90db21b45bd82f29a7b0ea43974d3b8cfa331a69cc6bf087634de612872c9a6b03c466b83af19ca0c5a699c015003214ba471c9d10cfa238c6634313862618aa698c317162e0c523c3c78700ed34be21d85489a5b0b3c4d4488d911e2232695c487137134a633e860096572cac3304d2786760c12692c099012e0cd42b68d189a47039c2a34d2196ee221268fc7050c49347637c88fd91fa346e47f88c29a33036c0a04d178132025c0838d15866604fa689c6b70bd6188a688c2d505e1343e19c80db067534360ff8b3a976f1014243476b8ed60e845db4d0b970e1cb2684c6b50e59341e35f872c8ec7229c3b189030e59341612186fa9a0719043774d018ed623f46154cff813a025c67ec4530c8a158c2464cfb8ac61c7267cc70d13b133de06382f499eb088c3124cf3866626925cac2230e0e18945ca88d299e30ebc615831519df240c402c8e5100933b64818ceb91ca229a674c6b90ce22742673c369069d339643c888f1011338e43988f511a53386167825099bf10c42434cdd96ee237a66dc07900ae336605c816699af03c42a34cd580f2258405b8110993b015c48c80b301c921d664e82f28ea30b3c37d46058e2a18142b789a513a221d43a189dd0d0a1d4264ecb770fe9326e3a189dc90eb18142b489bd13a2) (ReplayFast.packedGroup 6 0xb5c1b98f1d81920bca78dc013001e00f278cc661097a19a2773c6150c2207947734f178f6a1f9c13183530146054278ac6a10c2d3c4e02184709e231a3c28786f89d5b17943678eac9e1f1e640664f0d83fe2c646c54f0b83fe181a784c5ef15b53c1e43484050a693c162cc85950ea90dc616b83709e07190430a4f018cf62e2a77fc3a916dd3bf634c8055117511261f684489df7144435c86f89df3272c4c587789def32144b289ff0666293277ac5f110693bce110821d15b53bc61b482f29ddf1e0c41c4eed83da3172775c58918b53ba630a86111dcf0a741084ee5820e0c9a1b8c3711dc707ec1784ee184a609440ea82309dbf210c41c4edd859e321276dc2cf0e013b6655f851114dd3b5e42b8c5a9d9319047648511156d3b5620281ed0c293b4e5a5872c9da31da44844ecf85861de2766c5eb1ac53b2e16783e09d9319043238a6c9d8f0ed418b4ec58bd61b2441a8ec392021cb2760c79701993afe27f845a9d7b335c5234ebb8c8218da75cca771d6f0b3c5c54eb58ad61212759c0d90a793ac634187549d5f0b143804ead8c022b6434387549d570b74747429183fa0dac164825b05213aa60a68af89d4f1e8407d4ea58f361dea751c51108dd3a8604a80910bc127164e28013001e004443e4919859e246274fc4131d3b001c4204e9b8bc6179453f86d915013a662f185e5153a1b6454f4e9785ae20d2740ce81029d3a563ab87b685231a241484e93842e0942748ce4b1d1f20d44804e8d806e138c2238e8b800e2122744c59518b53a1e51385a314493a1653d85a314f13a0e54886d9151d3a063da8ad897c32f842ca877892d30da44b44e7f9cfe169c2d68a8a9cff2a642d18aa69cfb0b7418a4e7b8b162a8a73cc5cb0b9a004a73bc4f309fa123273ac2751b9539ce287850b0ef139c652d83a3069d39be078854a9cdb06cc0b34e6b8b162a9a734c4270c2d399e15c82bd03d5399611a863e9cc713cc28c4e6189fa11823d7c5eb0f5d397e2c58a9e9ca3394472ec3a90e61395e72b8ac50d0a2aca72dce4b148e31445224e598d6e197a72bcac51c9a2aca72acd990d0a17fa729c36f196539466158a369c9f23544498e4d8bca17fa71dce3b157e1a145564e4b876a1cc2724c511008611ba723c5010dde391604285d68ba700ac01483068b9f174c04385ce9c87020c03f85d69c8306dc0884e3f8842121a71ec097009938ee33f868d155538d62c58a9a989727c40788a3e921b2434391837517fb162c51349a18b1621f220dc3fb083626224bcc01512f1267631c863f08ee193a4bec3750d1a25f44cccbfd0e4526560328164932300fc01e863e931b178c41a49898ce2255435949858c2e24f60f3893c930327941998a1c92fb07fc5a0497981aa25d618383050536084a4b8c56912db191438e496985ae07fc178496587460f824b0c56912bf191c38e49558ce20a5c33c493d8526084248cc2dd0746088c18a8911979a0f82486c58b14a923fe111825119ae011a47ac1fd167523be16a8e348037253400d48ed927223b2472c93511c9237649488dc91b7255446d48d992a2236246bc95911ad23564a488d491a724c446948cb924a232a45ec91d117922564a2889491272504449488f9242223a441c92d110521f649e887c811724640454879923221e242cc91710b100e60138038805f243c0174823803a208a026c0270099012e013804a808f023c0234045811e0112024c08f0091011e0188046808b00c4022404980620122045c9110115004e009808a80230044045400f801e022a00dc995003523b64c0801a91cb25f400d48dd92e2006a46dc99d003523664cc801a91af268400d48d59322006a469c9790035232e4b6801a917b259400d4895931a006a449c9890035223e4b4801a910725d400d487d930a006a43cc961003521664af801a8103020400d407f80fe006a01fc03f003500f601e801a807300e400d402f805e006a411c90d0035020e041801a807700ec00d405590460152003c823000d208641188208f9f208c3e7477590461dd203bc88300ed1d6e441875a8efb22f43be475d917a1d723acc8bd0eb11dce45e87728beb23742fa475791ba1d5a3e5c8dd0f951e8e46e87a28f3723743cd477191ba1dc241bc8ef10b11f9e47787e68f9323bc3e4479991de1e6240dc8ed10351f9647687e48fa323b43e8479f91da1e7a3e2c8e50f891efe47287be815b2394056483591ea234a1fbc8f507ed1eee47a87ba906723d443e480f91ea203a418c8ff18951e4e47f87928f0323fc3c0479590621e520d2c83103491e2e418878a902720c440947b190621ec23dec88f0f791e2644787888fe3223c43c429191960a420f1c8cb03c51c1e46d87068fdf236438347c591aa1c1a3e1c8d70e0d17d644985f48f8322542fa43f790660fda3dfc83507ed1ef641b83f685231fc414847bb8fde0a420f1c7c303c51e563e281e2834b1f040d247938f7606923c8c7bd03491e3e3df81a4815b1e44056478b8f2a02b23c4c79301591e063c780ac80ef1e2c03b477d8f1201da02ac78100a91dee3bd80548ebb1df402a40078eba001a3adc75b000d1d663ac80068eaf1d5c0034d918bc6364258bc033162d2b7601a8adc8e9f008c3a74dad8bc636b271cc6b7183936f601f8dbc87a3190c1e84b33807e2cca07ec03301f9))) (q (q (ReplayFast.packedGroup 6 0x191c5268e3d020e159c09e4fe585ae0bcc0608f1f06e23f927f9c95713be267c54c8fe5158a1a7430986170c8e19042028a771a922af27f8c43b08d53f8650d82cf1eeb176c1f4404d94362b2c1678369009a2acc0ff89690ff62f745d488270496259477b83e1042e35645264dd78ee21dea026ca1b15960b3c1b4804d0ff61fd45ee8d4b16ee209c4b28c8507d23bdc52689ff037a3f6471e8a770a221c0435a8fcb1532150c218843b1d762af2026ca1b06d2362c0f682d705e602ec7ba8a89189a27fc56582cf1fc22b1434e86130e2a1c5c323804d1c7a29dc41681410a2222346eb4fe194360b3c50d83691b1607c416b82f3018202ec62689ff1e3e0dc44ef899f12ae16547f28c5b1eda20942f8804d106a15bc2b3887314ee3f8454c4feb874a0e9c56d404d93c232141f48ef713fe06f40a08fd900993dd650d8acb059e0da47f587f517ba2ddc4138965190a0fa477b8a4d13fe06f42b68fd90e3a38f453b8641027e2af407381071eea2a627f5cacb06d2362c0f68feb0a3a2a6430986170c8e19042028a77157a14447f7c43b0a863fb6610846a9fd70da416b8a1b05e602ec2988acb059e27844ac867b0d4e1a74354851d158a01a454c816d1fd6209464283e91dee27fc0de8fd90ada3f127f5c36905ae0bcc5bb8f711b1607c416789df133e255c41885430be217ac2188f6d0eb22af4287879d1d76033435a8c851aba1bfa7f4c50f098e1be27f3c1ed1e693f967f285f310613f962ca877b10623f8e2f887569fc32bf47efc4330a853f7615382509fb7147c5534fd98ade257a7ebc59714113f565d088029fa714445034fc98c26185c32384289f27147428f8e7e9ae31b4421c8d71182d3dd621d854a9ee702547394c2196ee212a1b9c6410e3906760ce8373141230842d385ad1f262832610cc211ecf161c5064c2187521cc416b83691202203c1a6834f1206259c48f857918423e4a78bc13d027e061c0e64c2197861fe41b482d70a863da42a387c507ea06640f087570f6e3d9a1b9c19d1eea14c40ce874b075228544b3891f05ae1cc44818901120e24243fc8bc3111a1da47da89e30ada147c5068f1714060ccc1b98e3d140e14446108f729e2f0b5c1b483a9101e0d3c0a68145069a33c46c582f3055607741408fc886e715b4199896d12be28444c68a0e833b0dcc0ce47eb8c8a2fb20cec2d70fd63f441d48369059e0f844148827104a1fe44078b6d05e6362c1b8834f0e621cbc5e0816f03e206742d386c70d72260c4e18f1715b13f465418fb78b0e2a823f5c5791f6e240c4808909101e1da47e787ea9f97041c2b3813e92db15bc4b64d15820e159c68a47eb8ff20b5c541899312960ea41b48f2507c20bcc6c5834f069a0dc416180a303e21fac7b34fb78af20b5c7db8e5d0b660ea41b482cf0e5e0f8436386b91052209c3fc880f06e20bcc6c5834f069a028c0b781f116853ede1d48bf10a4a2a4a1b9c51f06e530862a385e101ce30821b9c53106e63edc481890112121fe43b48fcb1f9f0ea47e6c3691d953f2e40782d71326252c1d4836907c60f841798d8b069e0d341b881c70586028c0f88fc9819a1e5c3f28afd1dea098a7dbc3a90e62147473f43739f6e0dca7e3c5e10b1207043bc4f9f89e20b4a1b9c3a905ae1cc43978bc10b4e16cc4c189c315420da47da8f9f0d8e20a43be87f90f720dcc17980bd02a13f1671e81409f871e6c0664fc18c2e3efe49e86769f7b24f43094fbb8b0e2a8a7dccac10bca2aba7dbc9090ed23ed61d48fb386d233027d8c5111f5f05e42f04fad8a1a1a0437c4fab86ce32da7d4c8330af93e9e021846c9d5b1b347564fa5898217827d1c2390c7d3e8611983249f3f0b5c1b48cc1069e3e7640788268893010c237844908e13a8e01b80311d4625da7cdc51d152d3ab60ff8eac9f33190c5f64f978bd2179c2648af89f2b1a743934f938a4a282a7c8c76907cd3e3e0f882f49f1b1c3c06388e117ba3bc2635c69d0c2d0dce16b837318d53e2e16b8f269f1309143154f8784aa19ca141c3770e460a0c1a64ec785ba3b1a7c2c3a91f070dbc6604e07935a003c00980111195256e2cb8e068937126c42e805512b6001a7c0c199014e05427bfc509086e11ba7bec1a30b562b6258ccb1905e53dee008888e9ef321442354f7780222362601cc03124d3dd62d68f738a3a282a7b8c0a10a8d3dbe28485e08003008400f800102413db66c583711ed707c457c4f69814e151a7b3c2d71e3e0bcc06081509ecb22a43e14bbd8b7e2ef27b1c4eb0a853d862df8c25182d3d7e20787789ebb28bc35f8a2a9eb728b435c8a2e9eb307244f24f57906e2b627aac5e90bce1d4a7a9c5ad0a8d3d463fe8bd10ff621440638043081a310c2ef84709e9f3aec22b8b349e9b07a413b4f4b8eae06643db81509e9303240608c5b0ef62bf43b8821d008e093a793c3691e4d3d1e3208acb12322af27a2c3a3149932ee4188cba9e87103429a4f41811e024c1294f3f85520ac41254f3d87e220d279dcf0515b13ce65e488109e6f149454a4f35880a185a3f5c7b70f721d5c3f58f2904c53cce06085348a3726c44d2851b13813cc62068606968705445a182629e5f2ab435c8aaa9e5b17945484f2b8df61be41628e729e5317c43e24f27818e33045f282f29e4b0da4791c1c307c53c8607889e29e3f) (ReplayFast.packedGroup 6 0x340058009220e268288fc5ab1edd42c6004800d001642c4476911d8a3a24d4006800b0012446e2c391198a4a21f2858c92905aa00340058009222e239428f887d0b4634d48585117925203c40e482d5122e0074063811f0f521e9c5ee8af116ee0bcc18b90570a8e15242ca859906f6418a7a8c0c71ea142f632290bca22b088c21d8e02a22708ec31f51118a6611aa887c6cd0f051a4e41c876d008e031c2084385870a1a4a1ddc3bb01da0c5a886c70f19ba1522885c12508d2144a40bc75d102d442618b8b97972e0bca883c00d001600242cb91058a3e2392273c4e722070fbc24c510181f2151a87fc70d21fb20c446f4bad84462eb438650fb8d6e17ac5ca50f98b421d02792c3a71e49435e073810721ad30163628c0482ef0f9c0bb83e0a1ef05fc87ac17907c543ce7d583e0a1e30b3c49050ef8ea2223a876c2c71c221bea69bc5bf1a6d43ae1b78722a15b00b401590aca1d308041bd82f0a1cf0ac41468778a1cb09cc33950e3875e0c52870c53305e9437e38788d8a1bb114c4a250db83fe334286cc0e7037a04da86bc547127143560e490d387c631066208828a1a32d4c41650cf83fe245c487801d201a431459e50cd8bce17a457e4f5183fe3d4417a50cb83fe10345be82f4a1930b3c12550c786fe0b3c35f8dd2a17b42f400d50c58bce17a457c50c39a962e2a4ccc99905e5430647b8722a17f0b3c4b250bd9ff6225243ac0c710ea335a85dc1ff059e41d441483e0a173050409e81a9039942de2458f9f091d42d63a188daa167191422d50b18e862562857c40f08122be2856c67b0d1a185c4a050ab826e1c6409c50a98bd63582853c1b1079942960d681cca14716b47284cc78402331a850c6a10d3e01a284fc335213b036c182509b85860acc79f83df03da42661b38308a12f15246afcd5f0c514256429846e98f3088c078843b008631e443b887b17521ec4405825102460f6c18d5093880213c423050918882110c56d508f87260e54034508d90161c1a436c0c710da14d2845c3f908c142262d58e6ea10f0d8414a8364a10b382c37c508385560774130508186c20d8c15b8e14a0ff0dfc0ff9074a0fb179435c85ff20f71d4483ccbd9118940862f290211a7541de18b9057075a1e0a83ac89b0ff241ce30090718e0a0bc2837c73311fa1d42836c3c306bd41ae25c8410a0d317a416c87c495ef07e457b5065842e3562830c5e905b220d27fdc68d0bc61afc7fd872f20c2188c4528ceb1742231c39183d70df5418635f8ffb0e5e41841d0872d0bc61a3483288c7118a226c6758bc917422cec2ff8c0117ea1c8c10b84c502fe0a2c831870b0f8a275c18682e9135e26ac833c3310649418e01b9062a0cb1afc7fd872d0d1a176437c4ffb8d7e178c34689031202241444d8ceb1742352c59d85ff18022fd47fd8723203a0a2c0ea84c502fe1dfc3e68adf0405418e3aa9058a0c31afc34682af054e2fd482fc8a30df541762e586e30e81416e0d7810ea0b313a40d1c1a315b1415e18b82af063141562198548a0a702f416d82f2960317ac58050518c16183426b504f8022004c01d504d805200b429e504b812a023c23889b6a09316ec3965047818e2c62822c1d70502098a69bc6c5086e34da821c1db04094106073903f95de151a81ecbc30a9140ee0608756a073048c81bc7b110f540d63468702a00303048005033902623ea818c70d12160942817c14d028a0332816c2c707c140ae2f287c4a0533d54418502787fe13dc22d4d3b83fe34ea5becb7d0a6940963968c510d7e2ad279cc34d1e721c32811cc8d18163142655c4051955408658787c2a03f07fc127501d812a024c38043b7876e1b1c3974ba58d4e2e9280dcf4103fe271a80cc69d005600b430b478985ae03040a68788a02f00dc0198548a02b1e0c809c76d008d40462f58834a01f2bfc62d500d881e1a3c785500b898a2be27f0c04d1fc2165c2c58a230a3e289a803c71f0e9140168029006a0130b2c38150078b3a166c62d500586ee1a4e34987229ff72fd43468d0516753f860268a3514663fec5178fe10b4e16b47fc50038a4a2892800c0fb0a8d3f861d4873112121da44828d4b14020b3c4d5896b12460f841f3836d06d6070c7f0851117161c0433d86b50d8e1ae435f86c5145a28ac56c86730eaa24f43478a291fff19043094fe187521cc4484876914020b3c1f381c307c20dac1b68ffd13ca24146a589030fba26ac4b5892314423f84380850f1ce61d543b7804704a2087c110898112da28aa7f0c9ab12d6248c36386c51fc22b647b98a290eaa1a3c3814ffd83920f9a7fdc04d146228d438788df16da0ea43988bf10b4e3fe65128ff78a4a289a7fac2231cf93fce34886fa9fcb17bc10e86249fc31ad435c86bf145a28ac34e86431f7a19ca77bc3fb099a10aa026c19d1dee01327e5c59715113d1e32384250c293bde2cb8a890a3e39aa026c19d1436277c4cf895715a21d2c5658369059e01347a38ab303fe25a43fd8bdd1a962ea441382530496259464283e91dee0f8402082af149a27fc0de81c70bba3f2c3818a990d1e1a443aa8f7c9e8f013450d8acb059e0da47a38bdd104e3dd27a3ca1b06d2362c0f682d705e602ec1b8804d1596277c4cf89571f262a2478f8c4d018227fc7f08829104a35dc7f98fe5158a1a7430987171e8e)) (q (ReplayFast.packedGroup 6 0xb3c014802b06ce0c24465837f0e1a236c47390191a9644b28a9c2db106932b617388eb0ed223845ee800d001600244478709034e085c8a983a11959454e0d38325065a4546083833c995b0f0c4968369195a317289cc72f12b144b64a486b70df543c615790f0a24f077c0ea82f095eb2bd411650f1854a0f8286fcce50a9142c61708834834f069c4a64773924a00a40159098834f003400580090ee623640d3870f11d61da4858836721e20f82494c43b0a25069e004800d001624a41d18883034e437c492511f8dee0fa23b9c773034e2494014802b0e320c1a71bc805178638da86fd0ab22411dce004800b001a069c49289290ee60b7444190ab11b6413489c50b1834e2494014802b061142ae014802b18670e341844773834e24944948029001a002c004802b0ee60e8c4418309071a44823b9c1a7124a00a4006800b001200ac3b98805101620a4475870f18651dce006800b00121dcc4148bc921be1dcc4948315042e0c5c0d3892500520034005800900560c1c19a888f117a088c078894511da2d1428e8931126a010c4148d770f56003400580090392049400d85110a663c4a619c951060e0c2419a8367198222f23b9c929062e039c0d389250052009c006800b001200ac184836707c606f409c81c91179069e494877312b20ebc0d38c3322a224243b491529867447449c877312b2451c49441a7a23a24e43b989590b5a24a41d790b1123a0b5448b890f0052009c00e90ab225a1c3c4a8856d0ade24d449881a7100620244028bdd0fe220a448190f70a8e44bc2ca8c7f0e6a039c07c8755026e2b640de8c32834f24a416a90b1123a42ac3b98959223e0ebc02e8029004e0c5c0738137037a07340d3915112121da489351519252447449c8773185e2562896c9290ee6256488e912d1271451e4028903185d44b646f8b6d185d447e89681ab216224740138029036a447a896d11d2162247402e8029004e00240e68115223f04e409b90ab8e3224a43b98959075e45523b9d11d216224741738029004e003400580090ee6220c88f912d21560f1c8a3514b859e44a62888700a1570b9c004800d00161dcc441911f225a42c448e8029004e42ac8a89129101623ac004800d00161dcc44182e7035e452a8a8c2e70012003400587731106447c896911d216224740148027228f0454855512985ce0024006800b0ee6220c88f912d216224740148027225242aa8a2c719026d44a688f911d12720b9c02f805d228a44a2896c05f00ba07340d581a7228d447e004800d0016447c8a88009001a002c46c870f11be2bc44758769223e454c896915d223a24e4004800d00161dcc44188d912521c3c46f8af111d61da488f9153074244b489888e9111a2ddc4708bdd2162247416a8917121e01740148027003a039c09c81bd039a069c6dd836115b20d9c8ab8f04a2a724a4858891d05aa01740148027062e039c8a98138a25b24a4858891d05aa00a401383ab1bfe415c1f380e72259447e494911d12720034005800911b21c3c474888d11be2ddc57890b1123a0b54173911f126a248419c916122c60eac10f8314a2c724a416a911d12721c3c4708bdd1dc6237c5789131122e243c00e8f3aa2c300a401385ab1b7643642a34ee386f63b8a8afc3c506bd321e21e8c87045d31fe1bd8c7f05e1457649482d5223a24e438788e117ba237c475876916ee245c48785471efa245c00e85db1e0a0dec8abcc7705e11e2e060878aa23f42c448e856b126224a4004800d001645541d5911d1272236438788df15e244c4474888d16ee42c448e82e7122e243c01480270672455c7be8ad9086e447c86c854aa2af0b9c19c8009001a002c8aa83a10a6224a446c870f11c22f7416a879922ba455c707c37d1c1d4576004800d0016447449c88d922b71c3c46f8b7722b3151c2d1851f10f9455e494911d12721c3c4708bdd001200340058773110642c448e82d500ba00a401380e701ee04dc06681cd034e0bcc1b38360a2ab24a4006800b0012236438788eb0ed2237c57890b1123a0b54173805d0052009c18b80e7067204dc8a9c1bd039a06ac0d39126a29b0df40e390d28ee724a488e89392162247416a8917121e0034005800907460da48a688e522a615b42b588d912621c3c86988e111ce237c47581c703862f744288af10ed2362c1798e7d062e0f8405082431bfe03343cb879d0f061dcc0228f7ea2a70024006800b229a454682688e4a29b45343878951001a002c004914f8e86165c46d514d92520da44708bdd1b160e8c46f8af11cfa23ac3b483e1048624828a5c05f00ba0034005800906c20e7c3a190dea24f24a4006800b00120f8c6328367224d452656c837b1e09451e1b091458e860e7a8a1c27306c945066eb8044a27f039c89ec339026d44ee3e58204a273165c49a5137856a19ca89ac2bf07a944ce13983c506c944c616a83ad01f20c5a7b5c1fb1ed53c761be8f1ca25f16fc21b8542a25b06f409c4c6587463192895c6b90e5d44a6494853f05aa0034005800901ce04540d78317036a0e8c893c36111053e5e48b890f003a181c7cb8602a24b06a408a51178a3a23b2858c0090016003449490b111b21c3c46f8b77224a24d488b8587223223b2892c00d0016002428f887d0a3a24e4891c5a319ad42c6004800b001a42c4890c8db220f) (ReplayFast.packedGroup 6 0x16e42a3412d8c322504006800b0012223c2f1805f034e0ccc19788d911961c2c86d81ff11c2244c59e8bdd02593d7e16481fd0495091e30c8941122e243c00e82c90586091c7af8f96897b447449c8619128200340058009111e178c38588e71152237c5bb8b4d11c22f644748917121e00742a48dad0c4603bc07582211de62b6420487bd106e17fc25e865509393e9e21d840d1f4d3d2638b848e825b460426384091e9204b48a751818c3225040ff8bd917ba343448982f905ea0a3c1be91788ee70da43b94ba792d20b5c5d3517f86d20b5c6cb517d8e16237c5b68b92a2f318644a08917003a131c89bc409025a316a883c10d065943760759090a1973fec00d50c797863d4a856c23d057a44da4a8c1ff21961c1459e49318d921cba2e9c4070bce180a096c90f003a0b6c16c8afc80bf00a4015805f1262441c856405f801a002c004812d11b2431c447871311ce352c475876911be2ddc0d385d312b2437449c805f086215248bc80e7128a0c9c228895080bf0034005800900360b3c30c8941005a009c03084890a0a1c0c76d867b0cfa1ad446a82d3034e017c005808909e613bc3a08675078609da86ec00d0016002400d82cf005a009c03090dd0912122c28285651db60b4c45e86b51ffa13cc6c650dd8c3225040d3800d00160024218844f08a6254444a8325042e36b22e9c00d0016002409688d9218e006c447861912821c4c4738d4b115245f421885d317f64374476517d805a009c24485051db61ad435f86371289174e006800b001204b446c801b0c32250438988e71152237c5bb81a708622fec2a4894501ce114419391390ba545ee28284888ba724b40058009001a174c4658369025a236430c89411e1a24824a8c951034d44e60d383c1077e022a883c00d0016002409688d9220e24d438988e117b22de45ee9139124145e630c8941034e15246d6917781ce2e628b6c5b70a8d431e014802b215a431c4a64f498c322504204840f03fe245c487801d018e1a4c7a4828904a5453e30c894103fe245c487801d05ea3b8c0638f48a27318644a081ff122e243c00e840d167a3c2c38285e90bce132429a8f1d1dc6403a863c00d0016002409688d90e26237c5bb88e7175223845ee8bd90c3225040d3888f0c9207fc1678d3b12d2092c46a8883042e0c941e083bf01161b6c863412d825a25640058009001a441c8a78934a22f069c1d083c31f1624b2867c1c30ef104b6004800b001a174c46586191282441c49a8029004e006c88b8939227224748b6856f025a24c409b840d01ce223c7a9887317b22de478585350d2203040be90cea273445c49c85ad220e24d4006800b0012006c2e988cb018e07242cc91390bc245dc08f90371ea545de00680090016144446985050b5a174c46581a70c322504016802701ce03bc19383290742085c8bb8829178633ac2a18bf5086225143228488a2ef0724487801d19820f9c1bd9171858e3dca89cd107126a445c49c800b001200342e988cb0392031c00d81a7122e243c00e8889110a22443d58b6d0ed2047c07380ef064e0e8466083e7180a0dec88dc2c71e75445e004800b001a441c88d8934a20f003400580090036445c8838959227222f428e8939039216b428f887d22e21784288904d0ad2234a8b8c1a7111222145e18b6d0a8e456407383a1064d441e00680090016445c88390b4a2b70ec41d98778a2b316dc3985117801a002400588d922b222f42e988cb034e445c38788eb0ed20c9c1d08fb311060f0c3a5511780120034005911701ce002c004800d22b545660058009001a00a4013916d0ac224e438788df16ee04b409b80e722b136d62d18546825b069c02e812d1b6a07328b6c05d0052009c85c513980ba00a4013856d217144b62cc8c5aa18f069c194863f01ce10c422c8549127142b61838924a0331b7c2e387409e07040c19e495187920f2c0454619929a00ac01691390c3219ec856901912920034004800b225a254478188950d6e223c16790c70df544e6005912d12a23c0c3238931001a002444790ad2032252444a86b70a220b3c38090c780160024006912d12a245c44658f03218e0e8485690191292225435b81a71186233c5b687691f9a220c1e19138a2d70aec11e4f03805a00ac78150c7805a00ac8638614a2bb0724063811ea18f42b480c8949001a00240058895225a2544323888f1262069c8b782cf042e1adc3a189590a221ebc4518700a15b002c004800d225a25448b888cb11b645744ac801b22da42b4320888f218e22528aec94d22ba0e848b5515da25a2544016802b22ba185a8bac6b722e70b3c1bf8dd2a2e3069c014802b06620c1a8aed16d0c82069c02f80610d6245748b7c71706494576006800b00c208f404482bd056a1d048ae8678a2db00b40158614a2d70024005800d11b642b40d3805f00ba00a401583c3073a24b418488cb15be23ec3b48fcd124145a639191679742209a8b2c71311d61da476551638e26239c6a58750a2bb15fc257512da25a2514015802d0c2a190c498800d0016002430b915d111d458602e80090b0239b28aec00b0012003433d801b22af1c4c8aac8e71a963ada896c02d005644b433d8616a25b00340058009111e1c344738d4b11c22e8400d82cf225a1bec35b88d520321c8c46d512d801a002c004888f0036)))) (q (q (q (ReplayFast.packedGroup 6 0x2c1e0048b0680d300240344b0380122c0a572c00915c92c160048b049703178c4184b7b818e072444381251e0a1dbc0244af789aa10aa4acc6b71d9925362db872c9293179487f4945899a12ba4a0c18502c924e61498276924b0024492492185aa2e3a0d1c4df0345243e48788d912421c3249ac6d90c7d248647587690036243c46c867b1272237449a89209273002401e803b065a0ca444783a1065e0b3c7fe88bc926b002448788d900361a74449887915ca19ec004870d11d61da44748bd111c22f6435a8395007a00fc0178859104618fc44a8b3b0d8207b418480bb01ae037445e88e5039231dc361811f01da3cea492c6b50d7e264444a49218e1a239c6a590ee921f1d0c487491d84260c22487c009007600f45a388dd10f22b941ca86a30d4a1a7433d88d7075e243c48bc2130605243e0048395003600fc01c8083066a22f44478213059e0c2406e842f0e320b4c2438ffd11a6430c41547738b820ecc39a4619881e102457b41a7969a110424e87bc832f1524274854680bb2cec47a805c8117088479f862480c303bc2a38197023d017e0fe805d83e62be2014c53503fe007420482f505f21c1416d817f0c021d5c147877a804f002401e803b05aa0b5c46e8d89110500760fc82d905e90036078811e8017031c01640098c3225040d38917121e0034005801d0012017c013891d06660cbc46c88cb111e07fc38988e111be2f644198b6d16ee1dcc4ac80291292179486d868900ba239428f851d10fa39fc49c8b7b1b6a1cc432a819f0afa05cc756405d97b218644a08603209a03248bc883480530024006800b0c3225040d3805f004e247419788cb111e07fc19988d90e2623845ee8c5d110600a44a2805d063a44e436d863f0c721144327405d8012003400586191282069c02f8027123a0cbc465888f03fe0ccc46c871311c22f7462e888317b200a44a2892100ba018433d8e25125a022c4929104925b1b748724925834e009c48e800d0012002c02f833311b218644a0888f0e2623845ee832f11961dcc4ac81ff18ba220c474888d11be2db44738ba9122e243c00e818f0206058419683610376085c1b381bd1ebe092c17c82c301922f82030c619128207fc48b890f003a180430387050bd2179c28f8ee305e20bd449a837d081e403a02ec009001a002c30c8941034e017c013891d065e232c44781ff0666236438988e117ba317444188e717520174030836102ce040c19682171702092a030c009001a002c43e877312b20d9c2d38619128200340058009034e017c013891d0666236419788cb0ee6256444781ff0e2623845ee82f10e0a436c33d82f9014a21f462e88df16da20cc48b890f00c21cc439683b307621ad43388491095e15f426c817d1d012486004800d001618644a081a700be009c48e832f1196223c0ff833311b21c4c4708bdd18ba220c3b9895911be2db402e80610b42248473683610e5a0d9c35a82f10e0a436c33d867109f212ba490c5a1001a002c00481a700be009c48e833311b218644a0832f1196223c0ff871311c22f7462e888311be2ddc4738ba917b224841b382f905e2147c382893521b6180c86b80c922f20cb410b8f5e924345841b04773929a0024006800b0c3225040d3805f004e247419788cb111e07fc19988d90e2623845ee8c5d11060f0c46f8b7711ce2ea45ec8029128a0b3c69d824b11aa085c65686d90c7e0cb449c87410862039c2d0854a804f072402f81a7004e249449090ab125a1dcc006800b00120cc446c888f0e2623ac3b483e917030b3c4a64921801a002c00491208d2f1a5c1c08722848f06bc088402780120034005802711ca017c123892092a316dc6284921822e0b9c19e805e804f031c30c8941001a002c004802706f6221c5ee8827111e0b246424027818e18644a08917003a24840ff802710d621bc58787ff05ea0be4382837d1c2618643018940804f031c0138534805b10345c08950804f017c1738117067a1c640638619128224840ff8029128a017c1738117067a0034004800b081a234c322904d118a1f6c0168027091e14144a68619128207fc0148945059e1c041258bdf8d6a2f7a826c6191282245c00e8b7917ba0bd417c837d0a6a384e2079136910f0dec10082f8897b10ec096c5a30a8500a6004800d001604b4472805f0052091e38c904c825b0034004800b034e017c0148333117a0cc4465911d127218644a0888f0bc6031c8c087a9109a21cc44388a51f4e0724469811f229e15042d085ad0c46256435a91170e8100ae073832c805318644a0800d0016002444785e3223a24e446c870b11ce22a446f8b77169a23ac3b488e917a22ea44708bd900be00a40158e130b4616bc43e851f126a04b445e833d039212f4184854106ce047c0918c85018a02fc1234e138c322504006800b0012178c88e893911b21c2c47388a911be2ddc5a688eb0ed22ea402f8543189e151c22088d31c26239428f887d213624742b5904ca13718644a0800d0016002444785e3122e243c014801d022e072407780eb067a16342c48ef30c4a3d7c84d87789c270034004800b11b21c2c46f8b77223a24e462788d30a8610c4474888d11ce2ea44708bd9005a009c298812d117a15d40e48e13090d453e02f802d004e150c2f084310a0a121c38d8488903b20741de4f9781de) (ReplayFast.packedGroup 6 0x479e4ae808d07620ecc56c51e5841a0c22569c04315a530fe2028c3ea39b1cb462886b513a219cc25691cca3c707b412751e18a52038418444df89be13b437c51df875e2c328eec2770cf1476e0248124a3b30b3c1f451d785f618541fe8b34a3ab193c31b51d3982226c28e8c403095e14b443c51cf818e26928e6c27510f1472e1d883b3221d472633e8cd0a23f447c2f051c7860e02bc5c751c58b0e27128e1c28907c1470633d86f30e4e0d9c1f051bf8e162c6c30151bd9a5a0fa28ddc09d012e109424451b996d238e28dbc5df07d146d6342860084cb257404689150ef6316c3ab87e505b209943ca486190c2144a8d8c7691db946be5bb812c9a53274407f8d28a35334344d44f8f86ce0be266acf1313511d96288840d0df241e42ff45f597b221ca286ce8f22b1105e6fa823a87731ad436c86fb0cfe274210cc41713721c4c47487f1043216b47ef42198eca039c8d489a90e26237c473885117520ee44ea84171372257404c8097011a01ec03c891500fa17d405d80a10272269407780430b5a2eec66a87d5236a1d5c70382190186031c3c18ee1137a0b2c29e8c5b080a14347894d798a4246c266ac417137227543b280e713521c4c46f85f50b5a2eec04b8099017604e44d2804301de02844738ba912ba02343c382191af117d638988df0b5a1d948d48cd513521c4c4738ba911c22f741dc89d50bee105c4dc895d00f601e448a807d16da31448d791b51c0e3e3c3ab85f5015220c28dac7d51362039c4ae89152366269407580430eae08641678ee0a35f105c4dc89d517762db43b280e713521c4c4738ba911c22f741dc89b112ba02348d78d791f1e26b48d989a501de010c3c38219858a086412851b38132025c197813e9f1f0b647c751af92ba023407a87870d8e0ec439a4d7992ba24543a987a1082e26e44ea8bbb16da0ee44d4876512ba023438988e711d62ea43b48d7901de010c3c386c7058a1cd415782509af303ec0cf81931af10ee64ea89a90eca105c4dc895d011a245407c80f70e26237c5b68af116ee40a42d68fdf17762b6c1dc86c70e6940a616f821b21c52eee5b68bba99ab272438588df16da16b420b88e113721d945bb87310e5a0acc0cf8bdd12ba023403d8079122a01f4897854315b21e1c219902913623354703906113521d5c0ff80a105b60bd2814c95d122a03dc187902899ab272438588df16da16b420b88e113721d945bc88e7175221445bb91af137a1cc41d088e917a2039c1968327042e0cbc4d489a519aa010c12880bb07b604928d7c0e70132025c206912f0a6a02ec0be8139134a03c40778119136211c4260895d011a2454398872d07420acc1968ad9042e1d548d5cf5f1351467622d8636a07f37bc2a14ae9828204fc05781148ecb16b481f44178b5a1c2c46f8b770a8e46a48d591af0e16237c5bb8b6d11ce2ea44708bdd16f22f6407389a90b5a272404e8099012e105c4d281390eca101457484868ecb02ec03d807900fa14d44de80db1c0e07fc8d2441781ce27344ea89a90b5a2724231809d012e016c07880ef01d626c43b28487082e10bc2a183eb139a257404689150e5a1cc435a86c50c7e085c8ce47658c661d941964417882e11cc39686b50c7e08dc8d8c52310f146be2d6809d012e12342188d50a35b2c2446f51aba352273404e80970c8612342188aef0b5a150a8d4c5ad0e16237c5b68d0713a9469e5bb8c4ea1bb0ff42174cd58a7e469c4d28cd512ba023403d8079122a01f4291851f0a42271443c85b722b245b40e9854307660ec486e4cd58a7e01ec03c807d139a148c28f852119aa271443c85b722b230ac1d08dc11361469e04c809700f2050409c832f0a4604528d2c6030e0a0bd28d1c48d2116123a624c1ff189225a28d0c38d06bd467e33e865ea33b111c42288490ea61d7c0f982a70495466e51b8a631aea296a8ccc32922d60c9a8cbc01701c125961d182dd12ca3e767ce834ca32b09d433b518f860e0c0c0c5918ea3270c0c1c4c389071601a28c8c3070606184c30a818b09aa463e14f8068a31b1d7c460518b866a012a8c4c67d18ad3a06296852b11b905ce2be819b02e63a028c3c89b0ff241c4301518593620044007801311b9460e2ed90d2a30329846d28a4aa2f300940118606a2c318e431b844d046e00fa8a7d0b105be1d5a89cc70d1636323289bc0d501ba059a890c0b71c8144764d280110026003c45e511785aa0c52882c325065206d40885093891e424c24540e38166038a877c6b71459435e7fa8315062e088c07889f4a18728045158a1d145e246450f4ff5951e3fd452950ab860e02cc5c750a183921c3447587690ec20f8a84dc95d011a2454393836713aa423e1f183e9054e413e1668778a09b0fb42a1500b80f601e403e851f0a86168c4e24f1b8e2623ac3b481c918ee237c5bb853112ba023403d8079122a01f41f68f1b0a46148428f8879138a074c2d18f7102fa402a78dc3ed0e2623a45e881c912ba245408f812501d6119426284111072210457e877503e60122756c67b0de639d6393836707d10026004908e9c8700248274ba580122e92709c0092141372e0048f1a9b57002473a408180120202656c0091c8501fe004807e8077002401d40838012020a01ec009007900fe004803e932300244c84be18012372a5c7c0091b55)) (q (ReplayFast.packedGroup 6 0x10c44e885490bca20d443943b985a227844ea831707420ee44ec870d11be2ddc6be870d11be2ddc4708bd9013a025c4e888e322721014243843108a63bf680589c087730b444f089d5013a025c2b48645091e18e43a184050db226a44ee89d1059e1a342f285ff20f20ee2737c2d113c2275438688df16ee336c4e88d7d8db21d0431f85a10862114c73789c099b717948e44ca181e2356a215c53d0a4210aa494cced0e691d9e24683f9085d0b4691182d113721d9c4d285ad1352275434cc04303920b3c28885e11112222c3ee8d771a96094c78985fd17150b461688cdb0d6a35f449486990c8a148c8b049299afa336c16886b500f601e403e89bd0b0e27146a989cd0c8a14b48b047f38b0e48123b3ccdb05a21ad439489d50d72274449489bd0ece1ca46be8cdb0d6a0b443f989cd0666275435c89d1125226a416786c70b5a0c2c2fb807b00f225b44dc8ca11dfa151c0738bab07a60e3490b4efd99b61ad416889d50a221ca435c89d1125226f44d482cf0d8e1b142d6895d011a245443b8bc31a9622245c585e10b32165434890ce994326f4206895d0132025c03d8079122a01f47038c9d03fe04dc01680e70182151c439887717b22ea4301824b0bd23d543e98230925334947f091fb13691fce6a98cda8d33354c4e642d185a227042d689d92442273438588e9111a336c36886d30d7e239c5d488df16ee086434c87f30bc22db44948aeb87662fc2494c95d011a1d7c43188b79252150a3f9c95d011a24540e381c30f06316c2a1862123551a6638588e9111a237c5bb8fa5039226942a1843b137215ac2ca89bc85a3276491089cd0e1623845ec85e30d3217fc26289d92442273438588eb0ed23bf44d281c911c22f6434c8b3b18ee23a45e88cdb0da61b4435f895d011a245445b85b30e5601dc3c183e707c61fcc62d82d102f6328245bc9d92442273438588eb0ed23bf44d281c911c22f6434c8b3b18ee237c5b68cdb0da61b444ae808d122a22dc9178c5a916f48844e685e313b21c2c4708bd90d3217fc77e89a511d222345e88cdb0da61b4435f895d011a22dc57581c90bc205f488548b793b21c2c46f8b6d24591a664ec9221139a1c2c77e89a5039223ac3b488df16da336c35f86d30da21b24394895d011a13243a3871f23ce1a6445b922fa45a1e0a8f3c289051e0fa277eccdb2442273436486bf13b235f40838efd1afa041c4ec9221139a1c2c4708bd919b61b4c36885e3011a24542b28561137226f43bb8c57245e0a3478291e69dfb1c2c4708bdd17b2178c04c8097011a01ec03c891500fa04e48d980bb1c0e221c4d481ff21b6244c17c84c706fa0dfc77e5221a442488a919c07b00f201f4918c5870a4a2712917c70b11c22de47a1840d0e16237c5b688e117b235f44ae8099012e023403d8079122a01f405d8137065e381c4d481ff018246fc2e985e90e622f043ab85b30f0d3dbe2d88f6ea45b16cc915c3b30e6148864ec8cdb0d6a1c2c475876911d2223446f8b7711c22f642fb895d011a245429f85ad0432275436286c7244248ac08b81c90aea1784298850f0dea1bc41f483e702fe0ecc8f38e7310760a2c6e2522b937208642d68cdb0d6a1c2c46f8b7711ce2ea40468915134a15ac4de85990b2a150c218863f042e26a41678f5f04a248a63aa92278ede011a910c4630a8610c48ea4d0b81ce041c8ae89a499b7336c4ec870b11be2db468551d38bc61892685c07b00f201f4685922099b7474c1d489b51afa0e844ae808d00f601e448a807d19b626f49138903113621a43fc8bc324463d4c0738bab064e381c19989a51352031c2ca8028a44f01ec03c807d11a248864e085252441489610a81eaa447486c4e04cdb8a3a336a910c9c5243f169c3964cdb9afa01e428f85230a42336c43c836503d20c9419683330221487628f89c4a43701ec03c807d0a4a14748f9c9c50b0e26f28e9c9a90e5e24146a591f313ba474c90cc68d13a9485e02c80570606084c0f282750652336407385251ea6270290ac6850bca32cc300836703da0c0a909c1e5042547ce39789090ed224146a591f306ce3b2c4ea51f38e4e19ec8e9c75113a935f64d889a91afa482c4e691f313b21c3446f8b6d23a548463488c5aa4170ebc2f182231ae618928f9c9d51afa26a44d883af059e47cc41588251a962db438087350a2216b44dc8cff138147ce4d482cf1afa48244d883af07c20d9c393867b241535f66a989cd241226c44d48d7d12062f2438689d912121da44828d4b17860ebc4ae891513aa0b3c36391c11ffa05dc1f383e11b022e2c4d281c30bba3dcc4dc837b19fe15bc4d691f3138135f64d8807900f601f49008c2f1afa2712907c6b9241548362ef83e6a41738b43a8520980f201ec03e89dd1aff162c4e285971afd481e11188a6a40b2714901c52d0a5621e2900c5a7185511761ff845c97d30ebc43d8bc30ed222244818be8a3ff0dfc16a82f2a3fb0ac456c51fb80fa016c28f85230a4212bc59888788837107c20d51f9833e151a8fbc099012e015c0a0813f015e03928fac3330e3947ce04c8097066a348c09f51f192ba023448a904f858e413a8f7c0e7027147b633d8670a3d710ec584884aa3d30f540f4836499d3016c35a86b913a233a433984ad127a3f222e0c0ef0b82151a7b1c4ed1ec52ef65bb8b6d1779) (ReplayFast.packedGroup 6 0x88c3b68ead808e09426bfd20913aa0b3c475876911ce2ea438f808d122a0eac10f83e102ee3d7c40bc817070d35f618582e70671356e21f86229a0b37240224cdd9ee61c0a66ac2751239333e13a867299730dfc83f90c09943148c28e8114992b03044ae808d122a165429986070bfe08040fc85e715f1227666e8db48ecf0e8c65c40ff81fe2c3c47382d113c248243a18cf88383162c4e2417b88c2121a07fc9d501fe07044ee876700fa05ec07f89cd038227743468bbf0bc617fc3a68767138210140f6807b00f201f444e91a91c0d22764d481c9022e027404b82cf113a1c5c1988489136231e44dc489d86060c1c1b380b307d22e3c4148539178634ac1dc47678a3a3252317c07b00f201f46bf445d8ed23ff20e0c2d113c2333c07f89cd0e1623ac3b488e71152178c0e081c90c5e188c22e867b0e4e0d9c8de445d81fe27342f18b3b08ba17fa317c1c101fe273438588eb0ed2237c5bb85e303923ab459d85ff0772117678d8d5a838301ec03c807d137a117435a862f1c0e070433d8766838303fc4e6870b11ce22a48e98d4b0bc6315c37c86fb0a160a940e047678e1623845ee8b790ec2031c63485fd05f118be07f89cd0e16239c6a5845d0d6a3c4445485e30c46474c4de88eb0ed223a4446808d122a0b9c317867b0d221c9c1b381c9223e43c4850859920c518be07f89cd0e16239c45485e30c4610c48e989bd1a961c2408b809d012e2cec62b85ff0df21bec8c689b9080a102428582850486080c24387c70aea210c29f844488bb26f407f89cd0e1217dc2f1809d012e117444e87670bfe1014317489d8e16239c42889b90a22103466a476781fe1c242fb809d012e19ec33e89d10ce20e6c317c649091111764de80ff139a1c2c47388a90e12178c21886230d6e2744302862f08b9070607f89cd0e16031c4748bd112ba023448a8d0d167608047828f3b0ede07048ed445d939a178c03e89b908ba47b462b462f8bee027404b805b08961924217854d091d181603e817b8802118207fc11702f626e465080ff135a18144ec87670e1a238446f8bd916ee18bc44e84530c66270468289b101e239ba44ec89d013a025c31f84870aea01ec6be833b04763bf600a81e5171d35f611b8d298a52149c43c489d8bee016c86e462f8c6218bc5db47678c0a2764650817b13720b444f081170bee027404b8efd0db227544e8870d11c22f644718d7d191918160bd89b919420b444f087670db2181405d89d10bca33fc4e080ff135a17dc8e486351a0a227469451c98c8a027404b807b00b618ec244842f003208ec19889748ecf32840bd89b90c8a03fc4d685f7013a025c02d8637089a10bc24787670c8a18e42fb823722c20cc405989748ecf191431c811700f608ec00a81e50e322e3a07fc2d113c203fc4ec8ca104cb26f42cb8c9a81ff1d9c3288ca1137a031c07f89a913aa07fc38688e111ce23ac5ec8bdd175240348d282f919ee092c20482870e0a0b5c16d82c50b32099277ec09d012e016c31b8bed089a15d4217848e8ecf32844de80c702f626e44e8860513b23bf44d446058bee027404b805b19fe19144e086050ece123a650c17b1372328468282371af13bf65b38d3b13a9328677e89d900f601e403e89b119421c3c46f8b770a3a147c4e08db5138946ae16a83189dfb0b444f0874313ba01ec03c807d0b1648720bdc0ff13aa26a40e48511011a245402182cf0d3209443f08ba90fba2f445a9882b118e0494789846f190a3ff4381870102f6102c14782b320c5213e4ae808d122a03b40748ada8773147477e40ff842e03fc31c83b90bee213c327518d8bd2075430050cf92ba0234658d18d0dad213e4ea884f118e0ee46588d2d85a2278490c8c9a996326a475b89b8909f0ee44dc8511042e03fc31f8431109d03fe16889e101fe26c41dc89b90d6a1b644ea89d10a2219f437c88c70bca01ec03c807d11362f0c8c489bd0a3a27040788db5243903fe1dc89b90bee0b444f0805b135207240218cb10d6a1b644ea89d10a220b3c2f28701118e226c3d587dd2312049412989bd017603fc2154cb1877226e465889d91352010c16889e1042e18fc21889d50a2211bc6bb8743118e27743468d8099630ee44dc89a90086085c0e4871311d223ac5e887690246039c19683a119620f9a1dcc217077226c4682c9d51a0a276438688e111be23ac5ec8b770ed22edc73780e7065a0e840e48d2d07cd2ede16889e113aa027404b8bb69a0b0b444f089d500f601e403e8645135218e416786b50db2274433e86fb118e233c44d87691ffa0e8419283311a76381a1dcc2171a0a0ee4404880b0fe223ac38689d90c8a39bc31d4d0585a2278410b89d501e227042298cff0c7e276435a86d90e1a26a44e888e70cfa336c6a58d0487730b444f0821713aa027404b83b90e0a34a44ec870d11c2237c5ec8b771cde2ede31f86d913a2238c5db91389cdf10c42298549138134a616889e113aa027404b8cff0c8a270431c863b0db210c44e885490cfa21cc5ec8d290bfe35f6202848e87730b444f0821713aa186c82b831707720e844de8d7d13b239bc38688e711be352c5bb90cf1382114c31f86b50db226a44e88243221719f437d50cf83aa257404689150a8e065c2d787871e761f540fe822e9afb0b444f08cff0c8a270431c863b0db2))) (q (q (ReplayFast.packedGroup 6 0x1ec03e8ee903ca350c31c51c981fe272410c861113aa19ec30a81ed0e3627044d482cf1716231c3ee8d1d134a46f62b38f89866a1c7268ec04304a51c6e10c80ff1392016402d86110cf6471c4ea89d10d62144438d87431a3734744ea471b81fe272410c861113aa144438d89cd08c6346a68ec9e10d72347464b4d2580fa148c290845b10f2079431d4d1b93aa276433d853f00fa1c2c4738d4b0df21ad431b840108b51c6e10c80ff1392184433d91c713aa2744168c5110d6e346c71c421981fe272490d89c10432276432089d51352273421d871b05a2185c1068cf30a8610ec288807b00f201f443b885108de010c4d28d25240647ca679c07b00f201f48f642d193aa144433d91c713a238e467582d08e3708644ec921b138203fc4e489d5135219044e691bd13c2016402d871b0c2e471c3a186b08e3703fc4e489d5135219044e6843b12ba023402c89150c1624f410881e50e362cfc5bb8e390a8615244e885ab0b5e039c33986b50c4618ac2f682231de626c40758cf306511c6e07f89c90c82273421d89d5135201f403d80790c1601641088015127a144404c809700ae212c2378043134a3e2445587f10a8615242d180e7138a147c07281370e3604e27c4c43b0a22212c23788c31c72274433986b51f121c028dec43b0a2216b435f8d3f9612230c76d4219a436270423180ff139201ec03c805900fa1c248de89d52392182c8ed89d123a227842d682190ae235e470382110e1e067400a88df136a2db48ca91cd1a7d35e607f89c9041a35e28e8c07d00b61b64339867103ce47428edc9a90a22118c02c807d23b60844387801903ca239c22d8d4b0c7e1ad476d51db938203fc4e4807b00f201f410691570d061a0438588e711d2352c44691db23db168c90251db8a22257404689151f62178462d81c31db61af435d8782a39303fc4e489a913aa185c33d9156a38f03fc4e4869d241146f638484630c9946ce1e18324a3531c4c8d388dea1bb1c14871509b820e0cbc1944cbfa46626f206fc01501bd32763618f3a8a372e3c8e380152331099640287ab137a27344d4853f0132025c03d807900fa381c28d82d50446099418c89a501ce159c64e81388a3726a403e807b00f2381c28d80c7197d3c6e4738ba9011a24541678d811716094c26092289cdf37d4192499986ea26626bec36f217d34b62d88c16935b0dd439148e386de23ca427c3af222d1546145828704950b464638d8084cb088c16a851100861f744028d7704a2093c18c8f1308de0b140f883ed0872213a07fc07b00f201f416889e101fe26942a889ad0e8627741328d251c0e34b403e807b00f203fc4d2855104ca34944718e0684cb1544168826513c134b647b907f135132566a58d80935b34b42a848e385a227843a189dd15c227522a8c07900f601f407f89a51afa026404b89ad13b2482438588df16ee04dc07385511362041c4e08db5138a238c70388eb0ed2275428f81970a8e26f42d78e6f0192325433d868f0bb6426a64ac07d00f601e44718e070192276438588e117b23252737c0ff134a15444d880991afa025c4d68137020e27044ec92090e16237c5bb80e70a8e16bc03c807b00fa36d44e2851f137a065c4718e0711d61da44738d4b11c22f744ea895d011a24544438f3b0b2a16642ed85d9058e371c84d49ad93b201f403d807911c635f438588df16ee03fc4d28099012e32744d6851f0a3a04fc4e289c1176f039c6da49ad8a723272471c2d113c215444d88d7d13b2482438588df16ee23845bc8bd913aa03fc4d2807b00f2016403e89ad0e4a0e345db83070176036c4de8535080a10342c389b9138a14944e08cdf23660c9c19488e30e763d343394cdf813a025c073812b19be15225dbc9ad0aa226c407f89a513b235f438588df16ee23845ec85f7013a026404b807b00f201f402d8301026e05040738107138236d42a489c50862147c901852b0ae207942178489176e19224d6d20905a227842a889b101fe26944ec8d7d0e16237c5bb88e116f22f642fb807b00f2016403e805b060a1c9c181909d017619ec35781ed137a3d0c59d8587137227344e286d9240608dc194863f01ce39ba2a8cd7d241217dc02c8f1b07420e8c4da8551135a0e348d08303219f079c109455185a2278478d83a3136a0e844ea89a9059e27641858d7d0e16239c5d488e117ba2f6407f89a50132025c03c82d503fe34ec125892105ea274410b822306ce02ec4e6813702821b6431f8d670aa2045278dd20913b21c2c475876913aa26a416783e106ce0f9c4738d4b0e4e19ec2ef8d809aff0e343934d7d93b2482438588df15e223845ee89d51afa26d46bf89b105ba0e8c18a89a9136223ac3b488e71a9625740468915217e0b3c10f836706d60db463687271ce6360a6bfc0ff134a01ec03c807d065e381c4b489a89afb276416889e10e16237c5bb88e711522ea44708bdd16f22f644ea80ff134a2574046807b00f2245403e8d7d13620cbc1e18e07135207fc1678d3b0496274410b832d01ce041c4e08db5138a147c4de900d0a8e00a42a485a10b5e03043a086d9139a178c045821d212135f619f89d905a2482438588eb0ed2239c5d48d4b13aa17dc07f895d011a016402d8d7d135a0e344d48727059e19ec35787030df62e2c32884e10a1e31b46bf90cf0f06) (ReplayFast.packedGroup 6 0xac70380c10616257448a81c30bb6150c80084310f42332c3a984411399099631789dd00fa01ec03c802b1c0e08644dc80ff1392026404b89b105aa105c4ec8b570e1e238446f88e911d62de45ee8af116ee22343b48ce9137a3c7465f81170aca27048988cf3080a14d405d859504ca184c33d89d51a520bbc69585db227e151a695cdbb23e20fa2694c07d00f601e40158e070e1e0b544708bdd1e3a239c6a582f119f30dec78d89a884cb01f403d80790056381c07f89c903da183c1324cf380fa01ec03c802b1c0e26c420b89d916ae1c3c46f8af1043226e467489bd197e15944e0913105aa23845ee8f1d11d61da45bb80ff1392257404e8097011a245430a848903da10c417889d50a860dec2ca8f050b56176c8f88ad907560f9a674c41713b21c3c46f8b77043226e407f89c9237610c41dc4cbf8056105c4d2807d00f601e470389b113b21c3c4708bdd05aa03fc4e480c719ee07b430a8405169d2d5e20b80ff139208644dc8b57013a025c247840517d301f403d80790056381c4ec89bd0e1e238419c8b4f23ee473a20bc9b1043226e407f89c9013a025c4ea8cbf03da184c8e389d117d226942b7848d086226a41678417139a337c4518d12882f00ac07f89c9136232fc0f68613238e18bc4ee807d00f601e43a1872507aa3f8437689b5082e18e25f4c9b10c5e27744ea8ce917d22702674c11701fe2724015821913720cdc68b4cbf81fe272431789dd00fa01ec03c8219137235544de8587138a33cc48180ff1392275410c89b91aaa00ac4d48cbf139a33fc4e0874313c20ebc2d68c970e6a27448e38ce899e701f403d80790056381c07f89c9043226e46aa89bd05aa026404b87f9100a0bd467b80bb134a15bc09c80e70e8635bc18b4cbf93aa0b3c03e807b00f200ac70382d50446092c3a187d913c22bc48714cab843226e407f89c910f30ccc7ec47f38b56150a0bdc219137203fc4e4809d012e01f4212851d0ad605ea02dc3b51cf900ae015890317921fcc07f89c9043226e402c805700b621e44ec8d551956345c19a8d29041a184c6f791e0995721e44ec8cbf201608644dc802b12062f243f9809d012e2704302862f091a27742b78caa997f402c07f89c9043226e467f8d2a995732ac4d24879970e00aa3f9c219137203fc4e4864719f100ae07f89c9043226e401589b110f2276431789dd1aca1fcc4e082191372027404b8cbf091e15342444cbf8fe6270410c89b901fe27242128cbe8fe721e467987f3137933ce31789dd1af221e44ec80ff139208644dc809d012e1c3c46f8b771fde1854244820d086233cc2a14fef90f2276401589b10e1e237c57888e116f218bc4ee8d7901fe272403d807900b201f420285350b0e02ec4e29203041a184c18491c7071a26d413d83a303d6361e10b8e7c9af321e44ec802b136203fc4e48219137235963218713135227544e688e711d60b3c6a5876919be1c9c1b3838d217e26d243cc02b01fe272410c89b910f234ae4e08d651fb234aa6b2c9c1066a34ae4d29209195726c44ea8be99b0e03c40e485ad17d23d4a43cc02b136201ec03c807d241214943a189c524022782015d00b00561fce07f89c9043226e421289d90fe635e430b47f381fe272410c89b9084a2754291852110f2083430a86430e2626a44e688e7059e352c66f402ba01627644de80ff139208644dc87f30c861c4c4d489d5139a238447388eb059e2de46a5876919be48cc0158fef1956185a66fc67b238e359437d402b9382402c4ec871311d61da446f8b7701fe272410c89b90c8627344d489d5059e01ec306820d047a00ac197919919be45da015c9c1134a15d47fe8d2b074200ac2a45177860a0c941b383a107c13fbe1838309065e0d9c64289a48fe726f403d807900fa1fcc91889c08fe7402c4ec89bd0e1e237c5bb88e71a9614fc07f89c9043226e404e80971fde0cbc2ba89a9091a1fcc218820d0a86184c4ea85d91b053fbe4de89d90e1e23845bc88df16ee08644dc80ff1392027404c80971fde45dc1068cf30a86151c21880e7091232ac09b517781fe272430a8cab060d3fbe4de80ff1fde2722805c0ff139208644dc8d55066226f47ec8fef9a861fca6f7d1c70e4a1ac26a1c015041a2e3a3f9c07b00f201f43f94d258f561f740919177049d346e1bf8d108e370ff428e842884cb1d84178421981fe272468d871b04ca118c3a582190c82184c28e8d24990716b47f7471b84ca1c6c4e88c83043327344ea85110432101468d8d43138210ec235884b16ee402a6a1c51d1a370864231805b1a85320e10c846300fa016c36c8ad50ce210a428f84ae8e37099431789dd0e4e275431789dd0e86276438d86810d0614441b389a912ba023448a82cf0e26239c4758d4b0ed23b6c1f486bd0d76070c641471b8e362752132c9d50a22086420280ff1392471c30489d11a36276438588e704ca214435a86b708d637bc4e64d1b80b608642318d43238e016402d86b10e86274433d89d50a22147468d89c0a39324148aacd4b1df5350e1fe842884cb19ec4ea85112109086610c80ff1392184433d89d504ca276438dc70b22aa26a2132c0ff1392086430889d500b2016c8e386b113a219ec30a871b138214746a1874313c23bec69488c7041a09926a1c2192392016402d80ff139218448e386b10c2a)) (q (ReplayFast.packedGroup 6 0x9e273cc10b065939ce00b81109cab1b943a04cd9835e3362721c40d08d537de32186389bdf056c1b14dcb859a23ba6bcc5e521f935be28586f89acf22a46a585e30d6e19f466d91d30df619848c682ab059a352c454875123a6080c1168d658fa21f1a6aac2230452080a477cc5b0ef61e0c3e588ef21d9354e7f08a1e9a8f070c7b94d2b84aa1982694c2390c71342e364920a99ff397450f4cf9943e0b7450e4cf394ae07fc5024ce9943e0dbc8614cdf836a0f3266cc0b502c9331e1d18f82997f10346a34cab8056003c7214c9f8b2e29fa64dc5e30bfd306651790ef145513be27784cb05a52fa67b28d1297cf338c38384430882202c6984b97878e0da45304b57887610342888b4f9fda313a4f0c2d501e2031c0e48b0d1002047a4eecb971619276601580110026003c46d49d589161234268842e93a306d459449cd857a01660158058939300ac2e68e790022003c8c2803d00760cb24e0c67d20f921d616a88749273190449c49bd8ca239524dcc689198d1ba6015818300d11b9e37380890dd126d6382914e9363031c80049a98e523f8202fc02300bd18660118618934b00dc848419d8e5206724aec0351de524e67cc8f4e922b250c77c462f8bca467a302c3f31d190bae2f58c9e84cb17948c441a3812a068a123c03720b108661f7906a82f70ad47a640ff83ce24e204ec0b520b502660158011001e004c44a4097983201ea046c0b5048d01f61b0832d035e359c088407b8056003c0098011132101e60158be680b300446e5405795a23d4c54b402b843226e407f89c9011a191c32189d9135227544e682cf0e1a239c6a58ba919be00ac4d88223049607b430b8405084a11f45f4402b81fe272410c89b9011a191c4ec89d50c8627344d482cf00fa01ec03c802b1c0e1c344738d4b19be23ac3b48057134a32141b3837f0e4e277202bc0ff139208644dc808d0c8e27644ea8643139a26a4167802b0e1a239c6a58cdf00b2015c4de842502f6185c00c821080af03fc4e482191372023432389d900ae270413289e113aa190c4e689a9059e01f403d80790056381c38688e71a96337c46f8b7711c22f7402c809708fa185c0f6821118ba07944da83c319d20cb204bc057138214c407f89c9043226e4046864713b209944f0802b13aa1c3446f8b7711ce352c4d48099012e47dc04e80bb0272039c18f854721f21ad42ec8eda813b03fc4e482191372191c4ec86430e1a23845bc809d012e14d42028605090d015e07f89c9043226e4046864713b2275432189cd13520b3c015870d11ce352c66f88e10132025c02c80570a3a041c2b289bd027202ec0728b4f002a1014583426581fe272410c89b9011a191c394874a811b099403e807b00f200ac7038219137203fc4e4809d012e0bac4ec8d55195626f44d280c70c5e278404689c10ac633fc292848f139a27142028d530b4e105e5a78ec2811b18bc4f082191372027404b808d16ee16b420b8df70a8518be17589d90c5e326a046c0ff139208644dc82eb13b235544de853f00fa01ec03c802b1c0e099465589a5018e18bc4ee808d013a025c43287f50a6a33dc17c840505ae0d9c5ab8615091226d47ca80150032079c230906d0dda458220bc0ff139218bc4ee82eb13b2275403e807b00f208644dc8d55137a09945b68b770e861c644f08c971ea627440738587238e27143098cd906510ee61678bdd12b90bae10c89b901fe272417589bd237610c438788df16ee0ee2175c07d00f601e40158e07011a099402c82eb0e1e238446f88e911d62f745bb8bd10ed2275448a82f90176031c4d28cbf138226a410882cf082e0fa2674c07b00f201f407381311ea636d44f089c5236633660f29202997f01f403d80790056381c10c89b90132025c685856502712456175870904ca01f403d80790056381c02b836706d226d45ab8915002a079c0f2811719b20cf4292910496af099403e807b00f200ac7038369136a18bc4ee836701fe272402c8057240633647ca8278922b01f403d80790056381c38788e71a9618bc4ee837b06fa0d9c04689a9196e3c6a175c07d00f601e40158e07011a03fc4e48613122a1c3c33d88e713aa352c1758f1d05e233dc67c42eb80fa01ec03c802b1c0e1c3c475876911d2223446f8b7711c22de413280ff139218544ea84050a6a031c06482eb0b0e16544e285251382480c20b90d31a560bb62d791f8811b099403e807b00f200ac7038219137203fc4e481ed0c2a101421289d5137a245404682ed05d232fc4ec859916ad32fe65589a513520b3c5a7895d904e321248ac07d00f601e40158e0701fe272410c89b90c2a10944de8265080a1ff45ee8b8311c21c3c4ec8cab18d22692046c26501fe272410c89b903da185421289bd0c26471c4e889d5080a19ec03e807b00f200ac7038f1d011a2d5c4ec408d80fa01ec03c802b1c0e3c744ae808d122a32ac4d289a90392031c77182cf169e1ea441388c5023e3ff40cf8f2b1b021af47394b5780fa01ec03c802b1c0e03fc4e48219137207b430a8425137a1c3c4708b79080a161c4e28525138214d417780ff139207b430a840500fa01ec03c802b1c0e08644dc8425137a275438788e116f231a42c389c50b2a237c475876916ee099404689152406074c20b8c7707d21dec167913a882f074c03e807b00f2) (q (ReplayFast.packedGroup 6 0x5dc3c191c106d6316c38184bf0c0d48de11b8a8ea46b3c34505523384120e4c184411d8a3a164c52985230a4223b408e820d144a07b4917c70d11c22f7462e411d8a3a164c5299223144a0b5c08e87270d3a2a449178a8f246317ac87f522f8a3a047439386a90b26294c291852111da3ce40f58217046e28f438688df15e2369a79cc1e904f602247338e698c7e18e4321845a823b1c9408e42478bd6473a08ec51d0b26294c9118a251cd22a4c031816d06ce0b5c28f8a8b0a46148447681d3137e25fc49b85310c2e184c202842514ce48bc0f582551e722a64288871311c2239c4748bdd101e214444682f3069a0d4c238846b074a0534218811d086a2a3c49a863f0dca09ea08ecafd0ea61e5c12380cd023a178279cc3a91e7139a628e9223144a164c52985230a4223b45d28e690c2e184c14a842503d648be10b87090e26237c5789229147a0e8c88b5229846e1932911d22307260e5473452239d6e485e5d28726a4070d8c0d881669d6f037418445938a3e14742c988efa3ee2a5a2c9c5930a3a2a4c4778a8d0e1e23ac3b488e71a9623845ee85230a4223b428f8eb7240607b40f2820d1416289416792170e4e0d9c1c883e1190a34441d089ef147a0d94196810302cd485e33d869d0c161bec54886b50d6e18e454752038a3a3adc90e867b0d3a2e9490b920315220e4428886b50d6e0d8c1af8a67151e06c41e292218c86025a90ec617084e486e393921987220e3c03452178a3a19ec6c08a0aa40b0e445d24eb78a3a148c29088ed04ea079c13481e9152239a41c887270cf6480c35a86b7151e18e43218a0b1d6e299a901c51d0df647ce1678a0a8b271474549870f11be2db454c859315223e4c6284e6d89261de2734c069174a39a22c9c51d1532147c5458a9311de2a3438788df16da239c5d488e11742148c29088ed137e25fc49b82751cda0e843978bc10e621ad435f86c70b7a2cc43398a8f0f0619ec709869d0d3e05b454b8e8d0e4618fc2c9821718b615445054e6d91da09d41af836517c20d9c0c281671c26021c04281af232a1bbc4a28dc10c2e28f40f6820d12422892477c70f11be2db44738d4b11c222c419f851d0a46148447681d30a3e2a2c4df897f0bee47cc4778a99152639b49028a9124061ad439783a106ca06140b38087010a06bc3778dc124130ebc51e52058bca19f462886b90cc216f42dd86fb05462b643f38b38a4072cc43398b05053e3a0e26786b29cdb1474549851f1532148c29088ed06c60d7c0d883a102ce1cbc03286b50d721afc5488a8f16623a3431f8e65046e0f526e5cf930e6123be28e9203152e47cc38788e71152148c29088ed152623bc33d867d152219cc35a86e10dbe3a0c00891d30e76085c1af8365234207ac1b381af144a07b41968921147923be28e8a9323e6480c54b870f11ce352c28f8a8b12fe24dc29188ef06be0d941c88e6d02ce1d040c786b50df21bec16682c70b1a3dca477c51d152647cc9018a970e1e23ac3b488df15e2239c6a588e110662f745ec85230a4223b44df897f126e0e841e183c7078a28f400884d91b960d9c1c8838d071e0f8c1f08069144a0b3c16684b705aa0bcc18b8175032623ba6e5c3c50a3a148c29088ed078e004426c83c3147a2a4c2fb851f151626fc4bf893706c61c9c0a1816717961cec0b68b31092215f42c485d90b5236046e58702a40714748fdc51f23ed47e6202853ca3ef162c54551f38a3a147c54591f30b162a5a8f9c51d0a46148447682751522095438788e111622a4c597851d0a46148447682751522179438788df106247cc54c88e117b21c24505851d0a4614844768275152207a40f3826f23ee0f0c1ab8a3d05aa2894687c3031a1e0c228fbc6b50e822a4c35b8d3b151e28948e18bb3036601ea8f9c51d0a461484476827515221c3c46f8b6d23e61ae454951f38e523e4c39651f18bca32cc3428b2aa3871b8c3a084fd0c7d462e14791c2805700ac8c5518f8056463a8c9c02b232546460159190801300ac0044ba580562e92709c02b1c2536ae0158daa802300ac008400f8056003a009c02b002536ce0158db29b7b00ac6de4be180562f82599c02b1665012e015804a965300ac5944069805601a2581c02b16052b960158ae4960b00ac58251ed84462bca8f0c20116760a3c17851db805601640078013002200fc31e51d1831242728e7c2d721fd46d62f291b4a39b0d940c28166a38f0a741844f778056004c7bb4d9d8056171c2e48d9ca3771d4c3aa82d91dc5467e4e6832ca3130ebc565410f8a52043a1c4c02b0711453e0158645091212142b7804aa27f00ac5728672a1df00ac1c8838f06b201a425385849ef700ac0098f7a93a300ac194863b13a218e2848c70b149141f61e2835f05721d0270dc1b91c350f5e11185e303fe180c44b88a115e21f8c3ff831504960f5c178506b857a08ea7f6cfed0a91416e1678ffd13fa0cd41f0836702ee276c4cd89530bc6088c18181ed04961f6c3ec8bd9167e2bc459d86030c520c54347869107da26d43bd50598e6a33b48e949298d7e24a45fa500b875e1cd2800c02b001e004c4874ff38cee19c415c82769fdf0b347f94f6580560044007801311053d3e1d18d309e9b1e643d04f1b856e09da77cc8a9120a1afc4684ef38b5a34e2746c4f707fe12ba254c0190952) (ReplayFast.packedGroup 6 0x27d297bca9525eb294c5478a91048e2892979ca5d145e3e2c4fc52f1950217ac53f52ef950628bc63489f888f7170c044808708f60f4a976ca810ec629fa64fc27b03d511ee975860d0b8602240438019002a0e842e392e7028605940328063030a06043938fc9085211f423f847308f6190c28186b50dbe09ec0f5821704820c8c18e813f193e2b345648a19188227f264fd2c50e1e238440788e71152327c31287050bd636a41a78a5aa5d7170c044808700320054217839b00ca059497383d2a5d3165c53e52e78b8e1612972caab151a2aa453592e388760baa970cfcb15a14b7e64f8aba8b87147c2e152d594ea4b5456452bd95622aec50c8a4b14660f5e16a83d6a55f2b442d68a96a55716b454650a58b5a2a3a605cacb0b5a2a4a2e1d2bd2556006400a83a11816191c306864108524abc71e8065099a16842e191950e9235fc39390a501ca0d5c38a8717028207ac10b92cf25b2256435f8735120633ac3d792dd8c5629bc96dc43b152125664ac8a98a5b32af45478a11156a27d464b92d79da2359a96acad1152e2b0c55d92d39df238e2967ca9321532b2c55b8abf25921b2485452cb95962adc3b18abea5932adc21d8a7092b329dc5658ac512b22af2605d2bd255600641d08405085e0e6c216806709a2465423986450dce4b0c2d085c3258e401c6058d7f0e4e08541b3835703d6085c96492cb259e4b46555876315514b3e4948a11259b270455a52cb956e2afc55686c920b14b265658a1b15664a5c85d8a3498172b245688a9715862ac433e85ff1816325a963cd99155617ac55452c58b2e2a12961d1950dce140a957c5250c1a4aac00c8429255e13348ca85850dce0d7431881eaa58316b454a52bf912e2c3c5b688e70e162b048958acea57b4aac3a552bb957e2ab456392b98bca46fa95aca8d1526323454852ab811200641e185c7256a1d3495586470c1a1904120851f03d610a41ae84cd0b094aae28f80190b8e0e6c39d92aaa56f165c53c52b5a566127c90d52b38b0a0d6439352b185aa43ea957c60d003210a426684d10b0a140c1ae845f0c6607aa956c80311c21c2c52489fb1b0a2a52954d2a914614aae28f842f085a13442398502a55328bc516913914514a9e1c88068a54b2b7418a50cba196224a6f7c3891bdd4a8e0da81af06c94a8615d83d4a53f06bc05a8114a53b19f42f28d9e96d32da48e9529b9162229294cc2210d961892932c01124c92fa62f58be8a52f19ec559839b0ce22b1433e8acaa52b0b9441852938db21d0261fcd4b10a21be461f846aa283071c0e49140a523207c1de528f9a8e0f9a946ce0b17153aa60a28ea8a5170e6c24452898b9a172c02c528782020cf2942cf0306494a0e69d867d20f54a0653385110e262d9476d527fa2ce3f3293eca1924f727f47248ac89cf349ec2e5873d0e7227242acc239065a39e42ac8e64a4f714a493d874124e23704293803d065949ee1e483cb0e76495403d8527010540ce819834ea4f30df41f4527787920f2c00952759f1627d2939c3cb02120cb2938c10d248539e6883832d1cf2490c933803aa20f0f2c883526f86fe0f8a936ce3d027149ae4e6863aa4d3211c3bd526788ae18fa932c00f0026235a931c50103720afc008526199020b24129478584aa1e1292fc6dd0db632aa92ec7cb0ef5496e08683cb1b82149c294807ea4b312b47f94d2b9a560d7a92bc2cf1ba5495611b80110dc638ba929c013001e0044476525186da3dca620cc411acd493e65583c9139a1d02926c6df0e81492e5c780e117a7018c109412180861c4c5e981209723010c5c8524989e2116a923c20d060d491611c83c90649490e37186e51955490671e813ea47f38f42b8813c9acb0f0c3a041d583aa0aac1408d64a21f1b3c8874ecd8d923b3291ec0d7060948ee1bf90f107c20bc463f82431acb08bc6b28204a47320143e285ed1a6148de33c895502f548d6295852d11292f961f08be505e148be199804a9c330e3c70c51fb86ce0da45f98a58a3e70a5413d51778792395277fcc6d1ee51d8e36487630f5d3afe34f86411d7618e474681e90cf1359e1678ffc917f18e475f863a907f083430b46d78096121a08ec51d023a47ec54b459387460d321dbc2710021047628e859314a6047454c83a90a3e45f4545411d8a3a164c529811d151a2a4c1db85bb144a1c3447488eb17a21da441f83671ace0c1c45f83a30dae28f26b3c51d0b26294c08e8a8d0b7628941b380bb01b60bf44f781c907c6047c1d083a301ce0c9c51e483f8b26147454983b70a42148c529811d151a16ec512870d11c223ac3b4883f11622f6446f88e711da3adc3938ae51522179441882dd147a359c91b483f8a3a294c291852111da147c0f5883f06ce3adc393829715ca09ec04480851cce0adc2e88740907f147441f88bfa3e60f8241fc3a1074628f419286d7865e282c76e89ee8b770da491a43b78a3a164c52981ed076e48bc51243b78a3a148c29088ed141607940f6811d151a2a4c2c98a530a3e2a2c4df897f126e14c41db870d059e07b447088e711d62f646a58ba90ed216ec393867b0c021d4438186071676179c2f28f3f09c2144425f86d7082220fc45f45bb859e0d9c17d8301217e45dc51e43b7859e0ea43868eff11c2239c46f88eb0b7a16ec5ec8d4b16da1da41db872f07c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ba5b7ca6114962aec56489191431265631f92c6912b0b746cf473f85ba43fa23dc51f16de11ec1d0873f132a14b444a8647083245aa44ac995037222545b793170e7e11ec1d0934f0ce214040098d032565265639f889516de4c5c306899508f60e84295852d266a48ec04188d7094e4d3c7e486431eee026400d86bf16e11cfe44a935f0e7e15fc338535f932a0f1c1e1889516de4c5c306847b07421014295852d266a2394041803d007e237425389351f9202647bb888f23da30c401380bb1c0e4cfe1c4830896df147c4ca889508f60e841cd930d0a5a4cd499f86710e7e140400985a1085a020c5b7935b8c8a1bba99fc2bf15aa020299ac58506ba19da959c00f22d5265628f8895132a11ec1d0852b1d9a191c296888f11b2006c9a18f9506ce459291dc52d00fd3b369a78ecd0851265623d88950a3e0e6c986899526520e6c009842f1d9b019c7f94995857e19c244ac47b132a4cfc99a931f1d9a1c9c1c7839100d21334211841d2566168439e88949d9b147c766516b91ae168491d4ecd88f6265499a931f267e3b34320852d26b645ac1ea535d99da24c28b5d16b0a564ca491a88db11ae235400d888f00761b2433f8b4722e6381a9adc52d07864ca48c2801313b202647bd88d50036417e98982cf0d6e19fc82f4ecd88f62654766933496df23645b788d6a4771cc45c388d89d9b18342fb923b0e892256292852d01064d4446b88ed11aa234c7668894a4774cfc1e2923b0b8e004c0079359a682276291dc3c3078a4cfc1d084050a5a4ccc9948585230a004c4ec8f7706b2239446a870b11c2237c4758c3117ba2bc43b480bb0612381c16a837f222e4044893923aa6af165c5408e0915054d562cb8acca33729648cd8a04a6a7145c28153518dda01ea7adcf5b14694d3e26683fb08514d3652c86bf14b93fd651e8ff514154cd699f847b266a4c7c1e9534b94be28c416b834e8003000448d527da4fa29d29a4cac50cfe2b2a99ac51f0e7a4cd29a3ca5319ae27a29a2c52b0a5a4d0e46d93418b2e239299fc0871b2a4c32673c2d719cd4cf62cb8a22a6773f845314f8d85ae3e3299ccb5d12554cd623d93350a5614b498f807f07994cde04483cca66b2654306847b079614ac296803d007200ec99983290b0a4c0c0b28065030a06042148fc9061211f409c833c932b147c4ca53339b2a0fec041533199e6287a77dca6b15563bec556532388e60fe2956d2ad1cb90fe61fc845aa57f227c5878b5311ce1c445398a951fe22ae285ec37f2175393e52d8a5714be44e452e4995932a0e6c72792b30e7a11ec29585250a5a32b2727d323132a11ec72790bd257d4cbe007801aa65b240439850cb8a5a48d446d90cb11ad4cae01d9198a17b14b4295842d11b6235c85e8892a57f393c1d084050a5a14ac46a889300364afc6464e4f87364c3420283c326524614009800f13b210b446a88930d0a393c44b8b0f167e239c3858f770c8a006c7bd80992627088c580499587364c3423d932307a60e6c9869329132a4c4a994c52b0a5a020a4cac013001e265421753279fc22942992c59715a14c8e23d931ea60702c49815321816a04449818140a63f14ac296808099172ac45618c8b15914c7671d8722a6370194033839ca62b11cc1fc842c88f7147c23d5115956e28545388a4713f2445454952ad9da23e1272bce3b262a2ac25edc04317b511ee23d8019255a395c30692cd261e00440b081b90b0a36542538275085219cc32186eea61f0aec975c26f03d54b361e283c70021395e956847b00320e84202842f073610b4033919508e64b340dc801100f209bc1e283bf25d64c3c2d092c71cae4c2c3988903113617fc71d9315958619f4564530f9afe4892975c26f0b4219140f581ed25d61cc44818bc90e162b1c5578a1713822b02975cab3158a4ae456752cda32a0e84959858502c20d740088079057e0f141df81eb1cca07b472b92c72616180c966889715864bac55d530b941e2aa45558a41126235d66768d74a59b180c44b8b6d26164b34508530b9ff624c455f52cda59a2ada72bca1b15a22af45628acb149a395c1118897167e2c02956c47b261e11cc23f847d080a4c5430686430846191c9858d95262e00440dc9317002206d42ad92ad0e954c66398872f18161afc85252ada62e00440d581b507424c1c12081eb04d601a43a6872700120d9c0c590c302724ab45bc8bdd26322a1463489faa633368c38782f311d61da497c9319018e28ec8f68a08a633278c8f689e6a62f0afc15b8672a62b11ec00c842f07364c34032801502ca161498a85250bad4c5600a816526271cf42c253119406359c4f3530f803210b4214860d099a4c2e985930d837206c42c2530b802201e4984c2b703d54c1e1e583c900214c16043808907a54c0e0c18164a5fb28ac5128a35145e3be42e152eb96da24c2433ca99157a219c53b447b8a3e11ea6d7ce39114636ba2e1ca2b144a28b471c8a2088f7170c044808700324bac306847b093e12ac7e4842908fa11fc32192fca5ff284452c8fcd145530c6618870aa5fb00541d0874d0e4e00241e691f303d6085c191831d26024bfc5418a8525fa1c3a980c13d027e061c07252ffa5e64bf43878a5f13f63e2c51852fd91ce23ac454876925f22c045168a131f9a296a97dc5eb0c494be652c8a2b1f66) (ReplayFast.packedGroup 6 0x336410b85850b4225649bb841725d9503e5008cf5143950363a48ad782ca503456b86410c8a147c216540d8e860592a05caa9142225a451554098e2e4662a03ca4b27e24fee1d188051052416a88ad115145d4e665379313140d2b5e28f8ad696eb0e8c5214ad782ca10149cc842f07364e8c56b8b7514fa2a1c53f8a8322ff2824511868d22fd2dd69ff85971562286451985e303fe2dd44b44ad7a746019c29693fb03da084c0f38677258e501c53e8a870c060dbc56b9356a80f4b1c72b93ff2802165c50c8ac319160b3c35b940397b2231437d53fd86de4ff29ccd3a302ca18347e4852d27f64e64a015405a56e2a5aa01cce922d60dbc2cb8a7f150628249fec91914754e660b2860d1f9211ec323934f0a5a4fec2928067080a4ff45328a7f150629e4511843b0a220b5c5f48fed1502039c9cc8676a7fb10149ff93fd2803165c56453ff8b2e2aea9fec59714ea2a5c9f7843b0a2221347f68b7901ce4ea41998326a7f7019498d93f986120c0c19a80e0a7d70e4c9f553f794124fc451d53f59696313a9f9c6bf1a794fc61118da6a7df2aec54b8ac91a9229d29f6c36f06fe287a9f5c52d26cd4fa65018ecb148d4f9e2d68c4e82cb05943a553e581e23b1a9f1cee50a3504a6192812906594f861d48a4ea7bb4dec5614f398e623ce49bf432b80b232ac1954f398d924e0a72dce5b1e72296a9eaca5d033a28ba9e4ca5b033a28b205ac0b500754ece5a988cc9e8b3d1453153a394c2165c52852db836e4b6a960d2c1159d4b6e0d785849e73314452e4ecd8b5a294a436d34f08523b3433886772756019400a93ad010e1bba0e5cab514de3b6496d846a82cb05943a6872708f6147c292852d039621b44a08ea70b42171c39c9323276a3ce432652f7951e335c4fa50fb9522335c4fb4f3986ce101423e847f0846002487d8a5f1582285c55c8ac7146224642f582d7149220d44398f38a1f71c3c47088df11d62de45bb87691e7204548618cf906724c0497793df208e27dc4fa89e721f6278a79ccf3901ce151c97b4f39865a01649e2803c9d4f1d049d1858490db147c1b381650c1a11ec80c93b30c86108c004886d0ce215fc3a0486d8a5a4f044e680111eca02647bd801b250e4f220e5c1650e9a14b423d85c91e7201fc3a092930c9a149435a8651010a147c39383670e3e18342fb847b080a108c00493d50cee07ac2c182170482072c4a7899713ae297c50b8ab9150a2b1c51882cf05ae21b44fd8103037606f41f4882910d21fe467585351e3e189406085950bda3db20e5c30b031e1c3c46f88e911d62ddc446876927c2045c08181bb037a072c9eb8069202e09f46dd8ea713a6252c52e8a831e760e948694ea78e1e23ac3b488df16ee239c4548d4b11c22f749ed86250e0a4f4475391d914113a9e80e8c3127ba3c142a38f711d4d4f8638788e917a20cf419380e727c229e4512915d13dd4f8638788e917a20004475876911be2ddc4738d4b11c22de4977854727be4f742ec82898e020a2437c53df93da3b7450453dda03a19642ca85d900aa1be445d869aa7b7476450853d986a60d3c1568262a7af282c8ec8a92a7ab19bc135858502ae01a263acc750c553ce62e48085010e183428f85250a5a1d0403f86eb0c8618c421481eb00ce3ce29e9ca39148e290c52291b914794f465ad89229fe328e451e85111fe14f3e21d8caea79b294c51e83a31fe94f2e51c8c4f14853fc651c8ff114854f2648c8e80a78f4e6c98f53c584660cb29e1ca7f14f2313c53253c19cce4c7a9dfc0c718614ece9a78ecd275600420b2c74b0a3e059498a93b2a57749741014e718746291a44ac3a3147519660be8c3082cb1d34296851f085e059403f874b010a019c13d80870e4e0d9c1cd847b080a17242c28741028606bc35a86eb0c6237040f581ed2576225438588e111ce393c5ec8d4b1ce2196430393bd8df64eee1678a0e912b297c5578ac11492179433e88949ce31c1416e91bf14811966407883506a6196473841658e96147c1cd852d085e01940b28585262a171c39c93b50c914ee616e8a48a76f0b7441a53b580f639944c853b388f64e9432453b184564ebe07b89a4a68f4d1c51b53ad82ca0edc2808584a75719c415c8676a7532a1c5198c6913f94e9e04286ee84cf1b841338672a74b4a4c71285c90e7224d433982b500f54e8e27d8d94a74323849cfc80f06954e761d78a36a7370edc339415f835e057c19681e900fd4a1e1968325250e00ea9ccc17b06594e5e9818308a72b2a5c55d8c4f14e933e66d18cf8a7270cb4192832f22414e46548937f17e14e3e1938325007608cc655538d876a28ea9c5ced119854e262208542a70f08e41965125828225e4892813ca70b0ea452b5383875229629c0c3a914c14dfe1d48a5aa6fb07fc519537b8b2e2a02738ce7114894de69bb872f19da4de29bbd3770d7e1ae455a53798e5e24146a58701156e29c45498c1d157d4dde55b86c9157d4dd62d68a909e5b3cb45464e238b8e1b7c7115373a62e09b49b8c6730cee12ac377536f836a32aa8bac67f22e94db62888c82a6d70b5c1aa5369979a359a674cce914654d9e1848303065e03829b2c2d7208d4d8e52980f113d1170e2e18a2ea6c32b0c53a8a97157638e4564535f85ba43ea99ac32f060d4ace5308a3322d70da45b74d038a3e)) (q (ReplayFast.packedGroup 6 0x28b2a10caab283e28a2a0bce4d1e16284a9cbca6f142628b4540800b13ed4df64a09396a6db0e8c52b4f399e721cb2972c67d25b3179435c8764a5ab288c0ff8a08a5874b0c5374fc98e623f246289342a5872ad46278a909f9330ac5224ea7951a2ab45598ef925c937b655a8ac514de2a4455f93771df2306a1adc35b0ced31d69bb872c96570ebc52248cb82c20d92429cac1155628b45098a450e8b07fc490447b98a21ae46f6441789fa140431f43d7846a00420e5c26903d505960b2841708f6101428f852d0e8a340c0e5839b07ae46549d588cb007a00ec449808300fe48d4447832d18e90f5e0e5851f085e019c20b8745085a085423f847d00ca0e6c681852d0a4a11ec2028b2b0e2e3a9c42992db064e4c041eb485381ca07340a08111064e0f5e7e28fc9252e214c5168a1307ae2912429d29726ee3f14961821703d6505c12a872d1206240443488b110a54b0ea0b87629f932acc50d8a3507ae29327e2d2d515793a9e29688cb007a0204449808300fe48d4447832518eb0f5c8c24b2b8e8a147c0e5842d08fe11f4217806700ca340c0b2841708f610147538743258e147c29680e51cae1c5c1cf92eb039a0d7c1b085ff028209542c08897113e1d044578b830d6a4f74429cb2f25dd072e28f87451a0614b4292816508f61014323934f03964654338803d11a600ec91a88ed0036223c35a832d08763a04288822318e9072e3a2851f0c1a3f2426880650a4a340c323845f269e14b40b2841708f6101442987430e2a1c5c59581cb14de2ad45488ac51db2320a0e5d2fd01ca38f47e2816125b6161498083270b424adc96792d518a2072c4814fc5839a3f140888327256e4ddc96a85eb0396240c498872d268616849618e5b042e2c0445588a916a63fc416a87c2a5ab2adc45e92d8a56f2af450d8a771532293463c89fe9657149429688d3246a23b400d936d11ad214e3a2851f0c1a3f24268806700ca1494681864708be4d3c0b2841708f610149be88530a4a147c97092d5280a4ddc96f935b28424adc0b083610b0a0d941b385a104aa2cac967535b94de3bcc55f52b7a56e0d9c28f852525aa4b7c970937728424d6c2d08581259e0d9412a8b2aa6b74b0c9ad8e5b0396085c47b87631c12302a95bc3611bea16049618e5a90a7147c29680e50c8e14942028ea70e2a1c5c1cf81cd06be0d846fa8fc504aa16048d987410d6a214c9ee933d256e191ca10837f25be2cac5388a1513f231e45234b2b8cfe2cac7044853a7de214c9b05421a5e217ac9ff53a59cce1baa9bec52d0a4a232c01e88d3007648d4476801b11aa0cb421d8e8105aa2fa2681c6410c8a10b23a2c7451a06192298ad37d1431340e3a2874b0a3e10bc0338417042a4c541cd852d02ca11ec9d28d031196224c4c8801b111e235435a9282a7c70b5481053518102020c03f93508e8b149428f874508fa15c29a1d189148d22f61d78a428e8b14b428f841708f610149f186431c7a4d0c9f188bd0a3e190c9a7860d02ca11ec8ca8d030e894a1ea008a829a073a9c6818df52386396a45ec51f082e14b4321842900ca0394292847b080a508446c88e5119600f401d928718620ce4063923f117950860b287270a3e190c9a7860d08f646543a58d039a060d940f585810c621d02a0fc37f1c114f8e9f1864ca81b4f2c51e53e382ca108c90d874ca6b71614961816126654d0e46c88e5119600f401d832d1862031c45e83392601476655f91d914254c2e13a8364a52f29041d7930a882f147c20b519b861204d4181441782ca11ec20b852d1afe101494b842f085a01948cd8645268646549ad8367258e395c97585ff161e2f6447c88c5263a286455d8ac915864f4e35b8750a6b70d7c0f393f89d4f05842e48ea6a66700441198e5aa5d74ba45584d0b951e282c5488d0b14794a5e0b2847b082e14b46bf860d233619043238fc900ca4fe43a48d7f080a149494b93451a0607ac97593329a070d6c1378ea725ce340a999c24103d2399c1b285810e814bae5d580e726662aec5648a9725d629d2999d2b70b2e29fc5418a6525d7144421d8feca52f14b48ca9342a33705946bf874ca04b1ae45234e5ba5d60042681c5c9002133668ca80830ce24eac3774ad7a7a6292220bc4cd07360e24306835f06c24cfc0b186e904da09a49994165882e503439381651b6e340a0b2c51f281a105c0b28727072a0024266839306ce1c5c56b847b080a10b43228cd90c8a4bb4292935b258e4094a0b8e5b120633ac3e2919b05ba280c52289c1148d40969c2930a99b32eac83380e719b2085c909858527c60c1c2d08e47017648dc96392cb252e4ddc8128903178633ac312941d9ea62a3a94bc40515662a2494b8c52a8373f849e493d514ae281450f86b92505506696d8110a82f302c2d68a8d141627045484e4581123912a0ac6bf24154eb611c8324a6b74eac3388ff30cee14b49ad80872759504e98d8302882f147c20b541199de445a436ca471f9a280a20bd40d02ca191c320860d15ae11ec2028fc9269e0194033886d0e4e1c5c1b383970a4a0c1c05d841725da504452c8a5d23363be45295411a6ee34f448189090ed2072c55b8a11217e290a0e5cd7719d6072c17587af28224b24549541199d635dc7f89399044610ec50552ed94c62af45658a1b1232293220bcbab20ce) (ReplayFast.packedGroup 6 0x182c35387252ab20c242c28d9b01ae13bc27b86d6aab714b429587270c2e083417d923b263e00ec8cc83cca5ff1d2c3a083a10e9a551c38588e711be23ac6a587692ab619ecab895232aca4bfc9e99566aae3296452e8a5b0d6e55aaaadc72706ce556ca918ecb2ac955be1a490feaadb19ecab595650ea2548e55b8abf2a4628baab5ca5d0ea22812ab4cc5d1459559e55f8fcd145955965088a130bd653145004f59859e3d62ab1c4fb096155663938ba50c165562ab0ca4727e22852aafcab5148a4fc4509555d974a1c9c30b829b072d556e52e8ecb140955660c18308aaaf07244fb54418a5a14ac9949440aaab2a0c517915d13f1554e52b8cdb14b9554686a89f8aa9f2a34549862f2a9b2a3c35b8a92a66f021c99b554b87921d02aa4c3cb0e81442e5148c19221628ba7acd4bd1eb20f9aaa3c74d0c921a743a594670c2e520c49e8677094e19cc3708afb03da38ac32684ef0a3e14942c184611f2a1c3c36b836705361cec470821100d22f7400881890376040c67c90c385e2430aaa2ce0718ba3d92aa1c4a71131550639d832c96870f841f182a303222d0aa9fc625155154f6a51953b894e19c2a4ec4c5293954e651485e3145554de16d90feaa6b295ca99ca592a63178c87f4cb3881232caa97c369145d54b655f8edb142554ae1978110aa5314b427d93290b0a08349be5527810e0214375552594b229745278a532372296a715c6df1c55548e2f594c48daf15d436b55218bda17bc3a989a51efa150a711c0890956547c33c867104ee1a7c00c85171c46149422f4e598bd63962a8fc4ab12a926262558988aa3b110ca8dc441162d3d3e16e8f4eaa332c0c14a839caa2f06ac0da813eaa2b1a348755513a76e291aa88c6eb0e81543e5308a4b05ba20c2a86c065113153fea7f8ab8995f10ec9f88b15195d542e196805904664c7aa84ca51287639f451d550786e23c9479d5505a02229faa81d3172a0319cc07f8616804b2f645d088b1004953fe9f88a489f0f0dbc5d0880f21d60d3433d8f8699670b8ca6449bd939652d44db44e78022004c4494025937a32cc34291b5004a13141b3817f05160d7c62d825510ae19842738666a9f353e453554fd89ee135aa7dca8d148253cc4f954f99552313c54654f7a98a2882a7aca7f14f250dc532537ba1d6295a729d3a325d2394c9bd54f383920032a78c3c51b560202a77c8e1174243ac4708ba115be287a9fbd3f714a153b629588e4a9d70f1c9668013001e2392152c8a91a961b0c8e982a50df5069e0d38afca9d31f443c191310459539e0608618a9cb178c59d86190bfd1dd63ba8840a9c713bc16984f50ce13b0e74b8ec2a9c30ec47b954df91622cbaa6ec5ad2015536e2f18cd0982334f46088a36a9b32b9439354d7880a181aa6ac72509ad534e06b8ae4a9a30b4c24354cf84ea07aaa66c18703120c12777ceef0821532e16a8834a993316c94ad29515f952c610981e72961531e15b8360a98b0b5c41854c38922161244cc8990b09530641a8803062952fe00a80e0a97b0da41f054bb94a60b5c51254b98b5a299aa5bc2610932199aa5ac095011e26fc21d846ea4b3006492c54b3894e4652a58cdef295f129c33b4def9bde01a2289c0550eaa218c2894cd38da2110c311451395b2144c66954ad808e094aa50c389294152ae17289a4a953024404983e6a94f059426b54a59fc2295a7bdc00f1ef5137626e8622a54f528470c92a6a9470024393485f90be144aa50c36106be056ca4d54918b625242a4fc2210da6474aa4ec4c90bfd526e1368068a93323ac3b4838321e9525e01b80350c5152561d8872ea927129c26b4f238eaa205c7918ad8a19f0a4c8674695881e1a542ff51cb8e5a472c39854918b663ceaa47c4e5220552365ec8ba12429522e064837d05f152264208410a90f0ba441a47af956e1ebc55f5483a9063e52a42c9a50c45520e14d869d041a00242538ff2a9032afc76c86f8a8ff29745718a46a8fb22d4482547b81ce0ca2a3cc6b724ad51de0738d2ea8eb03ac4d2525786de495aa39c101007551c6305869f231d51b62f68622a6e342b4a36823326e12c4e5ee8ba1135a2d0433d8b12862710ec1898d2ea8df14b4441546d83d242b2a35cfe114b13f761108fdca8d3096c62d54678c120592a32c7310e5a4d0c35f88bca8c74ddc397546191522c02a2fca7528bb165c532545b94ea10ec54b5459927a19caa2bc3c1077e0042a2acecb1425514e108829b0e4d5146108829b289f24f41af4f77801e3ddaa26c36106c60adc13c544b8c2e14ac10688d8a8930a6c1cf54179aba360277dc8f711f2226c6a594171df544a653b91291595511e1d48f44a27b38f489e54458012466aa21ca0b151e2a4451e822325f5510604086eaa87f1444532543d87124fe2a1dca09044628eaa1cd2fb0c5610ec53754378bc6306a9afcabd14362b14526935f14c550d650a8ab7148e088c965543394122a0453e9283144535366a6888aa8631a644fe541ba8364ceaa17ca4f140e29b49f88a38a85b070c56c41658a560592a15c33328315096a128a32a8531d4450c52d99cae4b6456454278a021bb2a12ca75150e28645588f5113f9508e2cb8a3aa5b32b0c53a8a8725b22ac243aca831526291c43a89f8a843395c481890111362e84a0b8ab128422ab2a0bd4171c9a))) (q (q (ReplayFast.packedGroup 6 0x41e459d52ed875234f448289091a961da43a88d670cfa27da3d7c9411fea297456593771a7a240c5e18ceb0f5e085c5a3852501ce3d4c5494ff592820cac29287171fea431457ccaf914c6295c5029415146d2be675590d115f24acc35f927b241628f2959c2cf12ae267c52692ed27e20dac1b68807100a352c15288291dff3bfc6c0527b8d7e16b48374eab9436283c50186bf1a7a178c7554af9a1a22be454c94151479434655992ab14820b741118cf095f319ec348868f15f21d8448c4af98bc6293451d8927135e25bc35f83a91a7a16b482c8d61120608742208bc30f8a3d4c054859915f14316296852b26e2243c3518ae50e4a463c18281e501ae44127faca5d1596252c4c989d3150628545568c0b1526178c72e957d1206226c5e187c50b2a3d4c2a180a90b324dc4220867b00b90cae28f832a9faf0cc499a851a9c470304862432ba5be147c1954ddd918e1c02645d443162a3fd25f4cddd28f10cae645832b25660cacac949119222445a195cc8b1282566c3238525065629845648a75152e28cc16b843b1c462fa45614e239282566c323959f0a4a0cac53a8a19152e10ec6458a3314c20da4ad08ac9059e27f493d90d119090cae4a0959b0c8e1494ac58fd71282322cacd959f0a4a4cf494394672b421c5c71186b50dc21cec36f83270656042429591050076079430b867b22e5388e4a086470e82388c1e483cb24ee4c1c0079340ab43250438a83332b421b8439d86df2b470c9c081832aab43250419986471c7a1d0471183c9079632ac0079300ab3f147c645959ea7674ecc237559f9fc24e8aacdc51f2b35567621d8ef917f545ae8b58a60ab37322c2928694ab33003c44946958c96118c34a8a611336276c5648ab114322a5c51993150bc60b5c4b482cf06d21fec3fa8bdd17ca2ea44548b77104e0e9c1d28253169a321480a46958d2a4ba25dfc3a52a411a568bf928727461a342f190eb11ee226c5df85ff0d2a102467585e3292e1f1417282d7140226acacbc59900bd45fe541917f14a156569ea8acaab1b2b2435f8ad0a9a32ab435f8ab2a74f021c9d34c8b8a3e322a97fcceb25fe510aa09c8b11cb14d8601f808329a132be9bb86b71589322e4a08c8b28ce191cac68a61159229d4aca852515862a5c9b085eb087622ac3f8854901ce32bc1989199041a185ca09918eab2b28643238a7528ce0b3cac48a4b04464fc44038d4b1752092c0f68f010c2d562619895889b5f2a046d78a64ab1b5634ac9c5972b234ff4528558f80224cbaac6c9411916191c19885252b12562e94393dd0d6e19fcac58a4f24ae281aac5c5971b5f36bc53c5589a8ce51c430b852d0a56561e106932aa8ff4d7c5654d75957e28545238d7528fd425684a8622ab0b2d1c5d5821707424d74580535ba6b62a42854ca93181642a2ac1c617041e08347f984ab263e1bbca8053e797864f9c53c558180762d1a645c525191555ee2068a76aaef32ac5a35479a4ae28229b8d371168e419c0da9407a62e0f4a645d47914c22a1c50c940715922b0c35b8e571562178c4ed899b12a60b3c3a888c7118a233c44d87c511621da46458ca505ca1984204805d069205da64eca970bc62b244ed899b12a629d42068b5727de16ac2d7884d10962f6459f8b3d0bfe50dc1468c9ca80f51e45588ac914c2250450c957b280e14b429588db2afe021c36f9576aaff0cc49838bab20ce4e3c0f281030a3555ee2f18ac915a24abc35f872d12062f0c675805717ea33d40738217168e292aa3cd3a32af6395cabf8597150251e4504557f8b2e2a0a273c00f09cd55ee9d192e90c9625042f1957b27fa55f434690eb11ee226c3c686950bc6226c2ff840919d6525c3e282dd05ca26bc501859900b955f650a8a472a26200c9f853fd95064ff4504557b98463f2cabcc5970a5614b45418a0911ca1a3492b86b50e820f2c9839577895654344c44c9183da3242abacbcd27e14ab62d692aca24b036c19a856d2249301e2068305060602ec0f68c06aae7079401e538da71a2942364ca990d922a42ab8ca6f0d9229da97fc80519d64bfa657ca6114ea28646578a4aa5ff306ca1749418e9a4bfc4a08a16a8972a5455c86b70bd6275c4cb894f05ae55b45f487c510620e9c22188c70fea1e0c3a88f1f06e22bee3408c5a92834bfc56386490e960b3c57d8a5f15822ae42f594670a5a14ac46c820b12821d046c695672a9609ecab68a31041a512c0f586a7063a463aab6c2d71f9a1da4383556795722924a7f8b1d962a4c4a4a0c6490a564bfc29688d915722b1c57d8ac10d6e297c2f595272ace13eca9485851462250416b87270f8a19ec58e5567aa4e1bac733860b041a1c9c6db89411b352bee324946725fe297c5638ab90e961d3434e8e2b0c2e520c51883690c9a285c49e891915f619cc33b8a490dc2129c2928f7708c20f2c28f852d29c6236436b81e52acb040c19654c3967e2092409c2d70e0e1f0c40988b519ce39640a194c2aab70324a7347cf8f9e080aaacc8af1185442607b80c12211551e408834ea0670b741b790eb074640ca97fd5470c924bfca9394412ab254a410693c10dd555663a695470c92519c97f86b50a561c2c47388df1a96557403295630b0a0614ab6872684171aa41058616a5ff149428f874d0e96551c32494670e824bfc326955b174a) (ReplayFast.packedGroup 6 0x22344138dbb07d22b641668f04987f015cabe8b41150e28cc55d92ad0e3a2b245308a9714960e8c4f089fd0ade2a5c5308a3314ea10ec2888a4b07460da42958b3503da34443fd87f5187e2bc4a87861f222d2d065a092deab570ea461455a9900a4fc450555a78662561e296852b2b0e2cd2ad2c7e3119d2d062cb8b40ab4328f41b78919141537ae40287c50bd6557a5a0cdeb00ae55f45a0852d0a562394acfc20d16692d066f580572afa2a0c6d78a2314a214ac59a8b4111ee2b7c33d86112b374d3c9d5d3ab01fe19da5a0c1ed0ff22d027c4c56f1f11564e198958a9f6b29e45448a2313da0ea47da8ed117e155e619a8fd89bd74e8c02b9579200a165c6f5500586623f64ac54deb86de2a0c4bd89bb126655e402b8a2305ae37ac4af833313da4f7c41488270ff21f145d090530bda17bc57e90049bd70dbc541957900ae55f42b7852d0a561c64472910527be07944138deb0c25564699b8740aaf3165c9fe55758746279a7c1c8951f054bfe4f08a1e9f0729e451d89ed1f0632765e68c9385ba324a02bc05714c22aec5438ac9193a4ab45198331066a292c50c89fd074655d46b352ad959229841b492ad13fa0ccc5b752ad86d20b5c9564c9d80ae2ac45438a612afa1c749c089fd25fe149464e958b149532761d182dd1576072456489db12a62a5c64e8b0d01e2118c404880517a220a42ca812320b60f8c87b8dd780920dac6eb53819576159c2b78c9ca5ff2984519836905ae2b2454392ad818e07241798bdd104e0fa47e5c2cf1431015e7e580570662165cac88a7e80af4ba4956859700ae55f438e856f0ace294453f8a831b5e55e4ac852ad8b2e4ab2957c5e30f894ab65288a8306de1a348bfc72322b74bfc47d4fcba5be165c7c2d17f14f9095e2b7871c80af149402b92df04ae29845588ad1255e178c72e890312021f1474b82dd14660cc452542579f0a165c12b4f8586620cd49d185971f09015e29292df00ae4ab45308ab115a24abc51985e306a3456c72e42579f96294453e8a7914460b5c1d485e31d1e2fc202bd2df0a4a15e49568a6112a6266c4ed8a8715622b4454b92af2702178c72e890312022f0c3e2880f0b2a015c2a182dd05c60b942cc80e70882110c5258bab168e1d643ab82bb0f721dec1e98f8106d6063c1a882570f0d4ab6abe93a30b2e1c7454494050b5a39744818bc3278615bc956558b8a5a14ac8829573171d5616058818301c1560e4d285429f0b2a1c544889513da54245e68f84a55b2a1c5448a79255a27b2abec51f024d553e5298a791f1627ba195ca65141229e4a1f89ed08760caa4a0c43b0a220cae0219094824f25041958743024d54765048f8b13c54e165468a2514164a0c5485379945219f4516535b8ea22802979d2f31505049e1958941024e149476452ff8ed24f7a085c10b23313b263238ec92b2a51ac69fd33b0d7e3f845298a05149e10ec2d685111a7d42a658488c30e013b26323946726564e14854935f1d9a22f45088ec9059e4de2766d37726b617ac97f89031f9234f476653858d3a560a995d467066214b4295932b041a350c92390d98c2e035c5d24ff1946a29dc50d8f5113fd3b0e55b8aad0bc64362753c8691aee2f0c44685351d4e11c2641c5e30d7e3be47f88ec3081a14446418a531a7a456e74b89009fe328947fa8a209d87293ca5c8ec29df329e477c94f4824f3fc4093832b0a4a365ea528d53a8d6178c9938d531fc24cec49589b314a625cc50293310d7e16b46b084410886365c1b387270cf655ac83c8d0c9b2f0b3c2d686bf0b3216549c28d9717ca1a448ad538585b60b64396875712061dec3489074a1b32a4c60592c919c53fc60939594974f178c5d34ea79ea6178405d804121b1049e7f88ea70c96049c2318a5914fe2af45548a4314220b741da8525157a272c4c58943151e429498c89030fba2f0c3e285951ea6335c2f385e901ee1d4c3b782cf0b32011c02f82529fe3049c55b4ea7824e2aa455e894106562adc52c83311422149486290a5156a4ddc33e906e95f33a9c57c8a6b15664aac69c8a8c95f3178c57c8a9914ee2a247a2840d087632fc426884b10aa2f6459f87690bfe47043114af98d7e3fc45298af9149d3fc635f85e31a7a240c44d8d77178633ac4de94f50c4618946008ff12972299c51c92edaa3a151a7f8cd77081a3fc416e87c49d4f29745568a710bc6544c54988731816313a6f6ccaf258e3a9c6f6867d26e2561407392ed1a7a240c44d8bc319d653d413294b90a8e299a9b8ca770eca2a22976ca5314a2293c7fac5ad16ad3f5ea4994a295f33be4a1b47afa61a2262093c32b1fea049c3d7852515f135d614e83028f5f2b2c9bb8d74824f3fd44a0832b0a4a1ebc02eccaf06624b1c9c292ed024e255c4cf89df1566286c5448ac526e219f40f687511fae0c0c46380bb0012226c3e28c53096e0b942cc840900b9049e325856f06624b1c69e8903120224145e18ceb1162352c31186250862085c5a380e728f2049c7a98a0a824f039c16787510e0219ec2828165090e049c182800909ae12447a9954ea8f33d4c54852eda70a146c0f692eca70b294c5318a57140a296c2d682cf0cfa11ea976d2ed1436283c5098d3d0cfa240c44d8b3aa5db4bb4559938513e64b5c69e52eda5da4dc2907c67d241d4dc6562867d0ea2)) (q (ReplayFast.packedGroup 6 0xb5c1798d8b040207e4a73859506d2316c3aa885715fa11043df88291e4a1ef445586290c4643c4409c6c115b11ef63f887bd0a8616ac24e47bf88822f0c67587bf169a1272316c057150a2a5451882d715822ae42f587c3115253143fa88970f8a22cc4148ac70d6e0da42bc8ded13ae253c79282f31e3e362c06081ed1f123e3c33d866104aa097412f8813134a36343168b2528813e3eabe86129f132b1c55c89d7132e2abc33e94e49d87015c3a641a7818216548f081f929ce015462d885d034d3a9e1d886d30e6937b64a7899715722a1454a8a31159e4b0416b836907523974481890117861f144078f530bda17bc9a585991f023da474a4d538bd616548f08b4d18b61e0c365c6cb04564bea682c5ad1bc1320e05193d895f3165c51949a9a5e2473a02bc52500ad095e9f08a211f1627aa02bd5b700ae095cabe8d051aa6375c4d48c8315f2296453f8a8f270642945368aa91bda144498c840d066a240c753890695f3015c12b95b71a0a354c641957d1bae26a47618ded066a431457c4ded80ae095cadb8d051aa6320cabe8dd713521c246f68f8e9d8729445298a4f1fea295a641d17b156d26a67618c8313522962641d5bf19064aac69c8a6a9d873b0c5174dd78d3a1844acd86129aa755f46a98f892afa015c12b8d53200a118c68295b70e12375c6f68f8f14b2294c4f48a370d7e16b46f3900a9f1f511c7c79319214a290c4818bc325ed37b602b82572b6e37b27c7c6bf1a7a511c48188052b8a3e3c51e8a8d05ba4aba7c7c6bf1a7a24243b48907111a240c4828bc3202e33ac40286bf0b5a3d4c2ca85991d42150c1248443088257040e48c930b8203ac52085e30f8a0b8c4d28757058e0a943bd828f07c9375e52e894b13262adc5418a9313f2302c55685e303923974481890717861f1444685950a860b8c17285e11b7611043a988609aa73414adb805704ae55f46a9869d0c22184c21181ed29c621bc2b79595127a19cc33b86b509f6422c246804110f23f845298a05146e16b4167900b16da1f64129486f8d3a184421194e30c2607b42028dd710de44a47da8f5d0d7e0ea493a486f94a227a450f80c718d221bc3ff8f8f1f2944a634e86110c2607b420c8405225214b4ab99105245e1c6449e848d0d5a13fc84551299f6a34f4a2389032a9e21a43fc8bc32b9631a44f390e786d234426a9d5b700ae52946a995949baf56f452e4d05ab6e095c02b957d15322a2455e8957133e277c5658d05200a2acc2f18dd714ee16642ca843b16ae103465f85ab0b5e21344258bd9167e2cf42ff886721ce50da6ebd57d1a0a118c7c48dd6a00b1a74a4186129baf56dc4ff805704ae34145658a891532375c6f6c3312189375e0e489df12ae298c7a28a4d192603c4404880517a220a42ca812321ee0f8c6b38dd69a0b56dc99d42578a4a401408b95b72afa095c199871d0ade34149bb912925fa4b1c6f68aa914fe2adc55a95b914d94bf6ad6919902024b4e295803a9bdb37b48bdca5d152656ac5385129ab6e51ac8028257066655f438e856f2b6e4bf408b8d0522523f845298a5b25a6293a894ca5d05ae564a682ca99157a267c4ef8ac5159629dc35b85eb087638e42888959212a33ac2d585af118e44a416782c71a09095eadb90052afa45ec19a947f26ee095c52c8a431a7a0b7448095cf2b5a48d2ae7d2c7106957262958b34ab770cd49f38fd914c9095eabe95b7200a45eca3f833504ad569ea898900a2f756dc67c917b1d9a56dc4d4917aab272afc6058ec4a2f733e454c8abd14c6255c4cf89df158a3d145268a350bd62f9ca6288250bb63192802c5252afa4014ad395932b7629645288a5314ba27a452d8a1f0b5a325c0e480c71a72240c4838a4f10d21eac5e1888d18d204942a185e1080a0104218917aab7756dc7f055a7a00a56dcac995baa00b56dc80295c914c54016adb94472b4e4c64481890917861da475e90052b9b27bc6b38a0aa00b56dca2395a72632240c5e18ebd100a24243b4931105ba324c80289f49c3f1c9470f8008ab97279450e80f11ea53af654989f918163af2ad3ca99157a27fc5628a4d0bd6569aae4ca5314ba27a451b8a5b0b5a379c64b55c7a5ee290aae2ca7913da324c51d55a785ba42346494ecd94b2569c529425784ae3b32ae1c20f0c2557064fa89e713e6546c8e955bb951256ec53155bf951e320c5464ec394ba0b5c76155bd87524bcaaddca9912ae267c4ef89ff146a543c56550d1a1a2283a7a8caad145e27e45388f5114293fc67f88ab2ab7319f43b255b78e86015aaa7d54f144956d67d98bcd1b093c9e51d8a1d1e4e279aad9c7b302a137a66f48a78a55b2a1c9568a32ab634fc450c40578a4a015aad7c4cf0c2156b61069190a00b40144fb49dd818e2772ad3ca5b200b16b47624c3f818e21a43fc8c691daa0be25a0d34f1f7d015eabe8057168230fc8028ac9157656b4ad38a4aab5b29842958b35143207b416793f10446201c888cba9049540165648a9714c2401452591110746324c40288291ace2862888d57913f930fe5a08a6114660da416b8a87152e2aec4ed899b12a6015cabe8ac9255a1c7461f950f13fa15bc53a843b0a2214ac59a81ed222220a42969573064a28641d08fcca2231fe46bb911105ed543e1b482d703923e2c62683a7074a1fd43fe8bdd16ee) (q (ReplayFast.packedGroup 6 0x33bca324e8f809a015c5f3881119fe4d2c8818e470b4243447478eab26ae49ec959c67b2a7949ee93d92b2a6af4d7c657920f24162912747cacb2b4e519267fc5a1146a33e47478cfea6971d24408c743102149664f98ce51481456e33e86b71ac21d4422088c711361f14652860105ca565a6e4cb171601339666b8ce51925204602b85c90b8e16846e48597146620444ec4dc98b2e2a5c4ed899b13b22b2452582a11432202616793f1100e20244028ba911521fc44148b4d11fe31b46e44f7983ca08f25f3c0570b4201345118be71c8a2a2472e89030e9236c47bc8a7d1d92456c19890672b5a08f28adc8052b7657127bcce451b622a0c54483a90b4224a47bc821720cd3de654483a91506168474ed43b12512f9e5f3948e91471d444518cf49d2b21dc2028f789bdb37b49fe83312b12561c7ec92f69bdb2a0c1b78daf26ae4e248ad4be780ae17242e38d9727fa2046198862d8792099e7d0931e833318bc6528498809b013455c81990bd62b042f18aaf14be2a1431682e70af237b42e385c91b3a1b849aa869d2736099a0ccc04d150a2a5452f8597033218b455c857905ce37b45668ac71b3a17242e382d70b421fbc3f8854701ce20445f38ac10d3a4f84133c52d04ce496446c4be7950a297c150944b142d204616b899713ae253c52483a317cd06660268a8514be18b42bc82e71bda2b1c2d08d9d05422abc52f836905ae2a5455c899713ae253c17387c50fde20c467188110fe2225c221854726422b641d3819926950d46559869d1589013631685a10af20d44382804d131629fc4a18a8f14b23a741b48743157a4e0c72e8599120624045e1880f1ea6150c1a7834d07ea3da47c081e11d293a7602692de90df104c0758e9c8d2b33946c2404d8d2a17ac2f185a105ce01345298a6314ae296c52e94a51a72293c323887910de4e8a956c69d101a03fc339404d809a1a563a186950b424e8c9f585e30b2e4ab455853eb8b2e539a34ac5c90b8e178c2d08a5125e229f434a948f1b2e2a0c3708a7905ce4e24a1f8a65278610ec43988771742214456f846b0cf610149cd8267160d1a563a193eb150d0d46316869514b21684a0983511579504e53f8f858b2e1d0c55d4d97801e004ca424d3f8922504a34ac62d0b420b9c7c2869514a6297469f8ecd14c652941998d971fb234e45274d9794ba365c53054a58d7e26cc4958da3146e0ebc8058903100a2f0c8988315062e150c1158229275d3b363a18a609a7f29442d08a5314ba16647c28a61136624ac4b982e70b2a1d0c53186bf140a0b3c69f8d610882365c764886f1d9a296c16c82db08f61d5c341877a8d2b0b9c7f0862d294a3e142d0869529d953c63a18a96a7df1adcadc46958d2a1d0c956c36905ae0b9c9568fd9272a21cc43b8bdd10a20bcc29993ee8d2b0b9ca7887430d294e0600780130022234a34ac33315621a549c0871ca9e30da43a18b6ea9db18b47c294a50e86539e4a989db152e2b244cd950f13f952962d08a83294a2a241d48e5d12121da4a71cfcd141152967c2948f8e862a1aa42c01111c951fe35b8a80a8d70da416b8c4d12d2278a7c2c71f27461c7c3a4859705ae16841738a7927d63e149c48a650876338aa23c4d305a54fae2e485c71f0614b472094ed27c3004498393c4a71321e49fe53618882338a98ccc5b15fa030417947fd874e339a316c057157218b42f58ac10bc6297c542812705ce1ff42cb9318a6433c143dfc69104022cea316c057150a165c02b8ab9152a297c17387fd14e610ec2bc8a85132e275c4a78127158e18b43289319081a32fc4268b790a6a03040be87bea6332b346eb8aaea5fb1ca498c524f821a493a4eec2d513b94bde292958a821700540855141812245022acc3c90ab11e2e16d878aa54b0c5c07c80f725493c8ea548f2280532e6c01445139d42144a7c7c0911f1d3cae80e8f2a91ff313c47f52af80c64faa94cc0872a513f263948fc89b6715bc6d94dc5a2f237125ddc03926c116fe2df8bba9ec3110c7b05275835e4c820afc1b102bd450600f91408ab31b942ac49c98b9627228f0c5eb25314006008900093330b5c4cc50a3867e428a8bdc6e129e132be30d8caea24314fc08e5103867e511a25cc4b9291d12a604484a8928b12e488145558aaa44821fdc3fb1289089e3aa8c5b15b2089c57e512998b63cec57e85af271143167f484129feb17741f34fb5850a0a3463b85dd0e053e2679d878703ee1d5a761c3a70386434a6add1e129ca07e43478f3b18b61b046ad8afc977f024404983e8901b1a7430947fd9d86015cabe8579129e265c4eb8ab9150a2a5451882d706d218b42cc8f890bc617b42f78aaf0d3a184c30881ed080a0bc43fa87fd17ba20345bb8b83104e14d479280c10eb21ee40a88bbf26953e3e0e185dd2b05089e36182270c493e26328836905ae2a1454a8ab913ae253c2bc8f890d3a184c30881ed080a106417887fb0ffa2f745d488a91706209c29a8f25018214b446c81d303ce285c339808b0d6a52127c4cac706d20b5c5428a951572275c4cb894f155e1efc06082f30ff61fd43fe8bdd161e22a45bb8b83104e2d3429a8f251f122cec3488b251e753e2610085fd054a3cea3dfc3690f7e1fec3fa8bdd161e22a45bb882729ca2d342ca8f250d22316c3c18b258d8643c431247bf86d2) (ReplayFast.packedGroup 6 0x52cc296801aa03f07fc2f189d31326252c44d88690fba1fe44028bc319d6180c2ca80291ea6334c20480c1018e039c7d391bb13f2291c3b78333008e0ca410b901e9df33b2453c8a7f126626ec4bd8a7d15122a0c2d686bf1df2118c50492d5059e41ec348907f1052231c48187010ee63a9c7b981c724f141fe35f907b0d221a3c16785e311361f74675860301162fec6698fe507da104441c88410f062bf402a83b305b60df45f2507ba0f634327f7c1c90082048a7d3c2d5075e4a92764c7430cc52dee3d587f916f534fe6c086f90d6e284a606c2c70df5202601b8033006a425a331c8090e921c24026833f0af234fc54b8abb150e254c4cd89db15622b242f18f851586395c76486b71166231c78886fb0df20b34163850b1f1216bc2cc8d610efe015422087ed10ba126433182612106000c3128c0d29c93e262cc8f729f0b37b425689d91e730f1c7234ec991362ac45648ac31a762862256c4ad02c644ca723c1612616391a748c3c5259a0f1c00995989a7f165c69f4e478a5648ea70fc6e121c934fe53e8d3f150512b6370827322f612b433c4ded89561b7c4a04deb8bc6188c3128db1088653a441c4dc3878a53aa6d8c5e31836188c7888441082134fe3468ae111ee41fc5044af98bc6358422188c71206165475387730f063fbc62d494196624ca2404caf914451e3e4028bc32262445c18b93b10a851176398872d07421ad46d5405d81f24eba02bc2dd1d21013602b874b00ae01345188ab9150a01742f185eb155e2b049aa82678d3a520c8028127a8ce185a02ec057009a28c452f8ab9132e275c4a78a95150a15e402e8acd158e11744048a17024e16846ce873d0e720a84133832f13f61e3c560869d2a791e3e35b878f1ac203bc075844308822b644d2883704be3f9494d8c70824f015c0268a3100ba2b345638ab908ba202450b8a95024e401456086b71b620cbc4fd804b1a7e25045394d3f865e15d45608ac7157234fc17d87270c1e424a69fc6b71c3e1c9c184867b2b0a1d442c28d3f118936c6ad6919925ee040446cc52b11b11e3e35b82cf1ac2151c22088771786352c45487510e0247847f2859909861a0c62d8f7315fa070c1d381470f1d20265638a9514be2ae44cb89d7149236c4abe85a11b3a0a844048a169b63297c8028ac12ace285a400c1c919262004006445d80ae01345188a8500ba2b345578ac715722a5422e85a11b62370c19789fb0aea012c50b85d90a5637ac539843b081a3e9c02192bf10aa42542ff87690d6a36348e04deb824e2754230808709ee13c444c848f00ca10ba6e1c057009a28c42d08db114be391c7648dc31bd637b43934ec9860e0c1486780090e4a52ba723caaf158e2a14560867d15721adc54a85af0b56265c4eb894f0bb21be446388c5113633ac3e288b10bfe180458082e5165e10241558f889b63297c52482dd0e0e202c408d4ff142d117602b804d14622a1452f8aaf158e2ae44cb89d7129e2a544088a4908ba1cf42e385c91b3a099c197852d1c82542a22ec04d00ae2ae452f8a31150a01745668a95129e275c4cb8ac7155e20445248db116ae29cc0938e47065e27ec2ba804b142e0b3c29589d5086211842a184ff10f6363422e4e479492370c6f58727060a37b657280d725ed37ae1ca95430011370e1e5832702064bda6d8ca85152a275c4cb8ac7155e2b048ad8a1690230b743f787c326c2338c3f88b0f1152110c2ca85470b3203e407b8b17044e474c34886c3167607dc4d2405da58a015e02b85a1009a0174408898b14fe250c4e58a8f14b228ac55b8f851c8a2af46d88e5d120624244028bc30ed23d4c2a185950b32039c1fa8bab148603dc5089029217e1d5c1b5877a9a7317a4866875718b61edc1b58f811b85204602e80570b4201342f185eb1bd6294c50f8a5714b629744088a631a72293c3239005274537ae02e85eb0bc61c1402b85a1009a37b47228db11fc21d247238ec9200a2a445628f3912062f0c7a980e7175637aa723ce451b6216845468ab31cba240c5e18f5301ce2eac8684ded9c8e1d0c02b85c90b8e16846f68a93152e4c44ad04deda18e37b493d9311866214b4295938f00f20f24abb527b8b2e292c67289fd2af24e5443d880b2b6137b66f68a86a18f178c9754e47944633fe2cb874314652f9e2cb8ab08c5b291467289f680bb015c2d0804d00ba2a3c52c8a2b2826391455e8db11cba240c4808bc31ea6039c5d593b71485017602b85a1009a01745298a1f17ce29743168e4514c636c435f8bab01ce3b4c7a9462d8662015c2e385c90c5a3d925f3ca53136624ac02b85a1146e29744088a630d7e0ebc39a8903178633ac7a985430886110458b862490231d0c9d1405d80ae16840268be7102239146d88cff00ba289454c8a9320ce397435f8217114e240a02ec057102239146d88e47218e3f841989067175608f400a81e90642390406b812b0e3a1d24995913f00b9431e5178acb17560ea45f88eab81ce3a3e863890299ff01345f3881100ae168467f8a99147a5194ad4890299ff013402b8be7102233fc9a591030b4215e47478ec9200a3aac9af8caf28ca30a47b089031202241c4848805178622c44468769285e557c7a990170a863a842ca8249088249ecabc92a5262149ee17282e30eae2bf442d859928d231c2755cacb2ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x2932024cceb1eea198c440886f178635dc43485f50bee1c24026833f0af22e6c0248f9107e210ec6278d2f296a18ac2d585ad01ce085c58b90d114990fc62fb80491f222f0c80b8869173616646758f751aee1f743ba8dc318860b3c7f2859507e23b2457f85349eeb1104a364ec98eda316c02381fb04a50fc667587f90bee0fc42098f7510820b6c7718054988726f443c89ae8eeb2f0c80b88691736166467588050bee0b548988de50b2a1dd429a80c118863b2411190e313bd310e16a8a1b134e3e3a024cbc3202e21a45cd8ceb0f56031c0e4915d18d204942ca80eb07e201246278c430b5a286a024c0491fca3a7a7c8c8690b2e2f0c80b8b9b13fe268c4f185ad16f53e3e2d683af0f1d1dd66758de507e214cc2098e9f107203dc05687b302a501260248775082521be331886f19fd392621d8e4890df1c2402685f50e86198c7c789db12a620142fb8a1910de3e445258ec9044603dc8d54f9197860f0c1998879064e51dc53a486f99d63f944cd89530f5621a44fe93a9018e07248ae859507e2310c4374f8f8b2e198a7bac5f71d3e3f946f28dc3940e21e450143f188820fc43114881945e198c6e18bc3100a21a42fa8b9b1102198c5e1901710d22e6c6e18ceb0f5617d42fb89f925de55546058a1501d6313c8268fe51df3165474f4ec999d63f944028223226218ac88b83ab1349370e3318af98e865002440c9d31596302c627854314e2110c22088791f4e291a331c5f50e12013453f8a2315062be441488c71206220435f8a890e86198c543837f14120b3c8db8d8091032a0c50482cf0ea21c04a1f888110f228ec33194dd1511198e3a186629103282416787010a1e288c2bc93df06f60df41bf888095f317d45418a230fba20145e18af90e12013453f86bf15121d0c3318a870d821b0c50482cf06fe29fc6e18ec914ca2e2c46793c30ed23dd2764c117141225ec4dd846310f228eca1d9131202a09426e1c37f22fd33de1d994e095f317d4384804d14fe2a0c3fc8af915124f9c53287490e3e33ac4028a230af228241678fe51b8621e467b4dc3947650ec4274cf78b5a26ec49989ed039233dc1bd8d4d06fa22026a6c50f1a9a3e9267bd05307d220945b68b090ee63a9c4d24881937624cc02a88810b3d2be65418af91445316637d8b7f9aba0fa257cc7430cc62a1c8b98a088cc72a1c33d867f150212b47158dc31c8e365a2facec90bea26ac4b58923145628945118a292a7228bc51a8f5d0b5a3584331859915f1198e2208443124626ac5e18ceb1ea62fd40738217162e28741948a011302527c7f285c128e917d676486630e3e1c240268ef90bea2acc554893f130e271c54692ab29a22ab450782cf16f6231c48186fb192e1cd433d8aab07424a9c29594b30a5a224a5bdc2cf0b321fe45e18ceb0a863f94220872d120a24246a587690e021bec2ca8b7b2316479c77183b105b63e3a5bdc77f18b622e457e869b05b63b125abd04f1f2123b62d685e31ac21104221889b178633ac3df900d264216647a9949f1fca1dec56c880981ea1d5a2facef91d92198c2fa8937137e25fc5478a991526178c35f88090a221d9433d868f0d222d5c44d8c5911d92d5e4638701058e5244433c903118e222443385e091db103428885e311361fe46bb8b3d197e11c40fc84350b323c143938c5b0ede0d9c57e9053008920262fa8a93151e3b2454c86bf1df2198c384804d101220a44638903270a282c167907b0e0219ec29588ed07423fd439a48eda54e52cc29688ec90132a4c5478a990d7e25fc4df893711361f743fc8ceb0f7e282c0ff82cf201a3f9448982530812522c3aa8c5b0ede2bf402382db19ed17d677c8ec90cc61c2402685f51012250c4c58abd0b5a166450882cf16ae2dfc44488c716f616545c586c70d8a456a5bfc40d03fe226c8c38fab1e612d5e5088abd0b5a16644e5898b12862d5c4818c9716fe2ad28adc6910de22454872c1c30bc12dfe55e845d24692dee48188c7059e16b43b987350e021d441d886911ee52d5e16781ff113621a43ee87f91786403401482530a86030406380470eda1dbc86691bb07da180a433c73507b61c02404c5f50bc63be4764866310122dfc43385ad0d7e16645ab8b7b18ab22247508af890cf219c2318c5496ff2e6c5bf8c0096f7226c3ee8c0116f6431e80d89a696f733ac5fa821717863d4c07388050bc616b435f8d610882110c7d390c716f6280c4f190d186660ca2863c2cf218d31562f1880912ae277c50d82cf218e20a44638c550b5616bc86886c315b243943488f04a1cb17646c050d1859e41ec380867b0bba39d262ac2cf218e22240ff85e31012166462a86c30d824344686900d0f7e1bc43aa942d0bc1434644b88a116ee1f8c2a18621049531562cc82cf218e231c0ff85e3101241ec78887011ac21a4428584410eaa316c3b78c550fb621cc452808b04a6151c56c80ef008d315641a906118a9431e0ff85e31012226c43487dd0ff24034014932104a6031c91348678bc620244ab89df14ee2d5c84b85ab0b5e21344258bd9167e4c8443391fd286d425e21d8cbea06f2f64990501fa2ba40dc2a345f59df23b243318709009a2adc60585e3142a07fc80f8c4f0bea2cf280fc59915962adc80f89031a0a2afc84a92fc8a2707247d28512a12b0e84953852b0d46) (ReplayFast.packedGroup 6 0x7b40f391a1074232f481d50539b5e0124384804d071a319c37388db06620c0c10481e703ca37bc8d08363168e35fc26783a128ae160407384d30a0610c42a48877178622a44819053157a2b2c6898ac4a0a74ddc72392ab17f242926d7cdaf0e9140ee2d68e46a02b29f45418a891502483c5044fbd96da518a6d7c52d0e120134024838d18ce236c6d7815b27f2084c14e8d7e9f0b4a5c5594e47a6ee1cd26d7d44d06c6019c03190cf2879319e384804d18ce37b46d784ad00224b347234daf98ce1c24026852d0e863e14295934098cf236c384804d0092319c3a48cd984ea00541c691a106c6056c57293f926e652c2633c709009a01245bf852b21952dfe5bf838d18ce30cc18183352b0a14ac5d9852d263e01fc1ea4c6784260a749b98e1896ff14b4295803d2b01236e6338709009a01245bf8cd911a214b446d820d1f7a191ca3386170cf640546d74f2980ca3ca280ad3ff0b2e2b2453a82d115853f8e2cb8a4a9f7b184c30a84d5287a3ca603186b091b714b4295801b11aa3a0446d888f20be48d2633c0490e1201345bf83c31756039c19891b3042e3364468852d18ce14ac97b95732afe56b443c85c728ce359430b86b50cf63ca46d7ca7f150636bc5434f29a7fe50e44558ceb0fe2231c2a492c908761d445034cd991a212b466c8241268a353610694ce99b30cc4ac495ad18cf0cc429692d3233111ee167847a96ff0124384804d11a21d22498c3350712464c182820f01ae01a2468c7430fd223441c68d7f174a1a9c354815b1bde2ecc840826f07aa06e40438d9a91a31fa41c68331265656b46bf8ba502b642023f4c69d1afd17d630b81650c25012602485f50cc71d0ca0245f5809250140248a990bea29e45128a8f12fe26fc49b8709009a0cfc4688663075e0b5466c8a910bd624c4481890112121fe44028f29116242c43b48f1d222e31fc11582290eae1fa43bd82611e31198e02485f50e12013454788d10cc628923d1c1d32651198e5498a99151e29e44bf89bf126e1c2402685950b32336454886630b6616c42ec85db209e1e8c56c83b1126224144848d4b0ed21bfc7d583e48f47176c2ec89bf126e3c141bd868316fe1bfa331c937137e25fc53c85990b2a28f46f0866318ce2414484904f0f46352c3b4901498cf0ecc0e18de112121da4483888d0bc2144453388792b991e8e2cc859515b2413c782868308f5198e6f08907111a142c3318a6710f2319c4f746638bd635c2024c5f50cc6012451594130f4526c62558b31246907862d585af0f0e1d7c42e89450cca197c0f08fe28f471c240268abd0f464b7c35a93770d3a353433847a3a5be2af455b89b10f461b9c66cc69d0a5614b466c8d4d894e486a4d8c5ad0b3253741d782d51206241448389090ff220145e18d4b111a1da48989117062e165463f80f713620b1c1ec49b19396250c3bd85431316245421e8dbb0eae0f641ee91268f4716b42cc89cb1316250c5218d4d156a325c4818905120e24244348bc31a9622343b48f530a8616544d88fbd209e1e8c80ac3b107b30f841f383670bbe0f643934fbd838603bc2f089f50a2221e453649b1886e36ec53681c910f227d23d1c5430b32272c4c58943122a413c3c386830f46211c37f89b10a2214d482684469a9b1a7433982752469310e16a913110620bcc3c385ed0bde40ea024c709009a17d402488d10cc6310c2cb8d4c9f1f01646558d8923093536564899b13b6254c51986b50d6e1b0c3608ac31a9a292c16a8f8f100a2f0c89892390f8a1874a9080f70a913e3e5618d4d1f1e292a7d3c37b1ee53e3e4148a3305aa266c4ed895314320b3c1118c6d15b23c1477181fb22221fea6a6c3c30a5a14ac6d588da9887198c2cb8709009a17d4024958d11a31ad43a18c4315964ddc34e88d098871d0c35a85f70d6e1afc657835111a323443388673269e09b413a8b06928312ac4a048d18d3a3e3a440c37d0ea91dce843827880931dcc3a18049118e198c44085971432452c56448818ee61d0c02486631102165c4a98a1913362b2446388290ea20b3c63687010b32177c8f38dc31ee522062fa87730092231c41486630e1201342cb8743143229d452588810c8e27f456482cf0ea2321433d83671f7a41b23b9c0491206353433180491206231c384804d0ee63e9c621851111a21c041678a1a8ee7198c024877312063e9e46893249f230dfc76e47738092240c33185f50e12013462187731206537450d8a77118e1d4433d8f8f8c8e3a9e308842324352bfe33d88891052177c3938367223d1dce48188c710521c2457f87731d4e16b450d89ff1df31d441678fab19093a9e463901d111220a42cc8ea70392407c2f08fa500660924077850b209e1bec7d583e89d4f240c46389e313fe1d44682873510ce19ec4fb83a10a0a4a9c21194928ee724bc4bb8a0714ee27ac3a882cf0b5a1dcc75381c90e0216648f38f729b870eac16383e69a9b234451a4c439596302c6828735212a2afa437c51110dd2bfe46883f09103292c43c8a7490df413c380477598d203ac77c40498cc617d4440886f009228d45e185ad189e2884491896b135633ac40285f714021dd44f28879143a503c11190dc8eeb33ac7f282cf178616b42a184410886313c7a987dd10d2072407585c11a9a257474f8251023214d21f8ca7710f2)) (q (ReplayFast.packedGroup 6 0x37d41b3914f080a10bc26a89c11afe1d224e0c9c127522b2a4e0c2691a3e34d42f2915b05aa28bc4e08a00a2b720d440190e29a6b34d4516426994824ff41344efb997a319c16a82691a6a179433e883515262404a6e4d35957e2cac50988f1859e2442134d2ab19e1072e4688b41004a14b49b8852b010610b469a86ab039609a492484f709ae0e249694269a5c24b643558e57004a4f3c96983670712456c24f84d711f223c42828d4b16da3f2460586f90d724dd20e5cb41004a23449b892e125b24ba43558e570a5610b4296808327ce492427b84d70b0a056c034826906be0d9ca24915b039623c411b8b6d1df63f249d894b90e56103480a53e7a5c24b649748e57004a4f3c23d93b11eb60b5456f88f71df6226c3e285e50bf62a047988a6ea763395c23d92d925d2517482f840d075e50843974d35804a23449b8852d1682020c21693b1249213dc66c858527ce021c5e581cd0cf637e49f586331c7a1c5438b8141064a4bbc69a870527fa4ffc16a847b14994ffe5178a2314423d6cadc447b947a16b423d53fd94520b5452053eba40a1c946fa53b196824ec49f3c38d25a54ec646880870a5a00949b88083279e04549d88e3d168210b49f386b509f613d42c28cd902b637e433d81cd0e2a04e49778d350e0a34ac45988b11786231475e935b05aa1d929f3c8d1010e14b4012937101064f3c08a93b11c7a2d0431f82171bea0d9c1c881cd01ca1c5409c92ef10ea45549f0ca8914ee28d450d89ff00162aca8aac6b920a619f48aa53cf846e33346e0832509f650aa9d8c0250a5a23440418b41085a48149c186371bea13d43928cd8a75328d45628a1b25062aca8aad0531a3e0ebc713872f05aa24145178a2122aa28b2829d2ab20a54dc629686db0a5636ac04148d191a21d229a8c63b0c6e0af4376526ba4d64ed2815c6b915013fc62f2937091a32d04012852d06b62344322852b26a2232c376929b27820d7c1c791a10429232e31c823503d2232c8ed48d1804a0d6c2968b410a3214ac22d842d26a23d4437692c525364f042c18cd9234223427a8c63f276a07a44654d359a6a4bbc7a88a830d722a227a8cff10d723d4269ad05f25de3fc47a893850eca30bc69a902b12054e6e5468ab3272a290243acc0b10ea28ba9cac5ad272934d65468ab32556290469a89f286b74a9c35184a70e4e0d6c2c253978d4a1c9a3b2ca3b1472291452085e50ec94e5661294dca71332fc53753738c76273431b4b418a4a2d043a4534188b64dcc59a4b41804a19045a08087011248149a08451244213d48a78423265248646fa538389f613dc31b53418a5a14acab995c8a40b18e427f863a96ff4d049028610968300943208b4116fe1904753d35f02b62e947534b7f8d3a3e54308842324312d06012864116fe1fa45a04b7f8a5a4d7c0ad8ba50c2618445bf83f926e755cc31d535f8b0a366c26695ae96831a744068b410c214d7655b9355157d4d5e3a88a12a6ab17ac330534b95762ac45648a3320f628629a2cf29073d4d06a278614a6570ebc16a932584461afc7135311951a29ac5548a41279e283a977d39715554b4e1b0835f02b6058c86793f8a58b4a6c1b249dd953229344ee8a34a57f0064774529b8a5a09bc94bc52b010127764ee89fea4f749e430884cf00d149e630a829d0c2148e654b8abb14ea27f450c8c791495489e03280630d65482e15e8678a3fb251c4c789cf0ef146ee49f8987138e1de28dbccef1ca145fea638362a2f729ac5369571140e482c51c5167950e27f45198ab11432002c53a515b8e464f7434292e889a3123424584d105a53a769c68e9d14f944463e38204a1bb178c59d86030cf610147eb425784ae293a868cc73144505960b28fd6a14b42945a350cb949e452c50250a580f22eaa84acac314662b249418a189db3555c76c85e0a10f391c55a505fa8662a0a695c67b0e4a34aa82ccabf14de27dc34c8a12a0a72ab45558a6b141e31447dec8fd22950bae9ae82ea9c8f2adc508867d0ea1347e50e8a45148e4a0c5014cd98e4e135c90c4cbda6f228ba633ca41148a19f45234beb8bc22fac6f048bd9c8e22f47238de1165511ee5228a4708f6280a5bfc6110e4e107490c40258a4a00925a4c29b0429234614e8214873f0a7c1cf46c9807600f419444b9a19e0d7a024c3a120b100960128663004a50140128a8f09722a443648a990e12013402488d115262a34685867d071a17ac198830303da180444b88af1f7a2cbc1d08255234112e601280490e12013425c940491b7347c18a44b98fd22dfc3f48cd88257126425c8b48804b236c63392c70e1201342bc8cbd0e86395c0958a7f137629f45418a81150e282435b88a30ea228ec46283c3004904ae65e874302564a1a190cac30642292a81dd167190936beaab91d8825704ac63388db197a1d0c72b92c727fe3f8c9ee859706431adc4518a188257319c46d8709009a012465e87430d560cc41e191b3175636bc00a801903ca0c84abf91930a36171c24f812b1aca1c7427a94a69b5f0124384804d197a0f0c5d580e7066246cc10b8c670e8608f415e8d650b424a1c9ff854710ee51849ee4cbd8e92236c63392c70e12013402490531afe32f433d8abd1596293450d8caf114532f646d8daf00921c24026838d20a6319c7c28015258e35fc33d8bcb27f2) (ReplayFast.packedGroup 6 0x1bec1428d54a9d325a450b4f399e723ddaa73ca4f14ae50dc52954dd83621d0278ac20f1e294d862f69360a9a31cf419654cd865e0c9aa63ccf51431530671e8136a97328ac6738a58a96b2e9403487270536184aa59c3c50e8152c638588e710a226f4474888d1a9623845ec92c71286262c5368ab5156e2aa4288867d1f62524438185e1293a1aeca57c1c3209d2c6e3858b1b1935529ea77870aa853556437c4d95a70636543088f2924f54dee557931d942e4a0c5184da9a8522b22596ce57174222c4a53931d1b522cb49bd54a795922b0c3178ab0a94b28e485f8a06a92319f4842548b8b8e172403d548597162882a3ecac114de51e68ab8a12a8ef2abc5359157141d51b61679469118e2e2c53990db144151a644d8bc90c021c340ff8a30993b292c54b8a1914c232744fe5461aaea27a25b9c96916e634eaa2ecd650475513e2e385c922b5512e0e489f2a8930ffc31b543d94962a5c50c8a6113fa0e8c64ecc9d1acd3f4e37c87511fa550e63719590a8035004564538787924e1aa19ca191562298451982cf286307fc1b482d717c9422e84584d0a85b4eec64289f2a857023419654218b8e172400954139b022842a07c00f002600e2a05c00f0026006a9d8ca4b07464ec2a00c9f9148e2a4c52e8cc7993a331a9ffcd210bc14ec65308a4b13fa28ccada8a96a75310ec28890a8a4df3bdc33c524b95ce27e455f82d1148e31e450a4bcd862e2f3493751f1a81629624c4c6db1311456e22d937298432cd4774821100ce10a25f3d38307fe4dca465d24b12e921ae33d86111cad1b7636e86788d57297473e8a468717009401e86ab010e17241e381610e824a4c3a186b50a5a232c00c836106ca14941b38c2104aa079c0f4838b20ce044c6f7833508b60c1c31d80bb0c8221ac5408a8723e229f2435ce57250e2f9c8ad886b10d22c3c6a588f729021d4490a8a18919705841e38cac8d5700f401286ab275214b446553a98786370411b924323661c5c31c48cb807a1aac185802511964ec42e38f8f26eb1c5c92248cb8d560c2c01e802526ea171c7c786e51a511aae01e80250d5617142e388cb0c8a4f9c29693a8a7d72864a188a74a7cf0064008845b0dca39929d4c03d0d56009446586450c82171c98f93a8a7c728245328a7d27bf1a644f653cf8cfa09946bdd0791b01232e01e86ab0b8e0094465852d1af537be19a896c9197004496686e5119535ee01e86ab0b8e009498f801313811aae01e80251bf214b46bd86410c8a38f49d880190022340c3718b290e861d0438a87170d560e842928115217a4ba409f8deea5d353340e64def804a00f43718b8f03ca079c104863f1bde459e27894fca17b395c71e930122ce44149748597141242f451153b1804a1914320852d004a00f46fc93292753004c03d8d9709ce4e0400d86b50db223549c4c5e52b7137e61e28e549af74dd40088025007a1b8c3a0920503ca4e0c6bd8df90b0945169ef8a829bf3056c1ac93f89af74dd40088025007a1b8c31b8459022a025c71e93831af616140ad8df9271207348a2538982b637e40e681389af715cc6bd5375807a00949b8c9c123d209a472a8012a3d31b8c22a8636a16720146394f518cfa42ea656c0850ee509be2a18a3c837313f42808636807b00f401291e90a5a32b400c85250b0209bc04281b926161bb446590b31ea132b6296803d0a56149465652d991a22a02969c543152509be008826f06ca09a415f864508b639923b9c77306c94aae15a82b90c7147a601e8025082e022404393290b0208dc8f45249945236165468a411b0a27ca882d105145d425684a8ab0a2ab4e14549510595062ab44fc8a15001629c2815d02b1505414e0f4863ea04b29c435c8a6e9fe33cbc5594e33887a2bf2610cd9b168301947194b29895630820e5c5e50d72492201ecb41165200f4044808703960e8401283d5046e3bec90286410c8a308497090150b2e4b62610c6db16612d060e58b29004a2d042928015007a022404383a107aa08dc90286410c8a38f477d858502b60d741ac81cd03d61c9c0f687150e2e19ec14e8329220a1abc10a80e70282134c05d8ff10d6a140c2189015184229dc5628ab3081a17946294c219e5e30842f286b9180e29c2610c8d1184251e27f8d02515962b147f88ab2a04b414c397890311362f0c30085e528f13bee27d84f719992ca6994803d807a1d224eececb143521d6295852d138109a69b98079165218e201ec1cb07420094296803d0032515c2928b411a6a09a432086451c7a116c9da863f02c206d40d5821703d20d8c80a836707220e34072871502724bbc43a915513b909a60e58025007a2d0469a863900f205841344d35857e1bb2134c025039600f42928b4126a210c4a2b83a1042e07a41b18367071a4d7c2c2849104d22b2c51a8a4d11e2286a134c2691df634d42f2902524923d6c35c82d51526302c6715025a04a347a69acd3514893bee6338cbd1df634d416a86532981492632f947d0e5d2d0687782750e4e0d8c0ad8ae4807b14b45a0852b263e00ec01e807f07aa1c5c194515b97ce14d4206945e8227044c0e881ba968314ac4e0c03d007e18ea468cabf27122aaa217cab11592292c50c93e31465072e29288d1004a022404381cb0c8a025c27a86db0d6a481410b8451168214b42958083279e))) (q (q (ReplayFast.packedGroup 6 0x54a45204dc9a5ea147c2e2870b11be2ddc2d085c305ce1f3c2a380e70a8610c44708b7917360a8457a88e9111a3a8447388a917b24b1c2bc8ca50cfa323420284090b0204ac1e48327065e19242ba804b091504ae80b88b11b6220d417282dd05c6001c521885d025639626d8ca59146e2d346e447cf8e16239c4548d4b11c22f645408a8314fe29f433e8cdb191a1adc5808db10ea21bec8c68841059a1f3a57ac70b11d2223475088df16ee239c4548d4b11c22f6496394f929624b0c60095890a86151c2cc8ca5169a4b24220867d0d6e2c043a886fb231a2c5c1668af4a5eb566c2e286e50b92171c97a559b8a3e566c2e285c30b02297c5608ac7155e19f42f28a85152a1684ad495a1149156a64eb899705ba1fbc4188d9f0fe2225c26284090a8e166430080f700be285aad3cac1158e2abc33e8a85152a275c4cb894f04ca225c44f8bd90b2a16645bb888d118a52bc2a1559b8b86160437285c50b92171cacd8a5325ea1c2c4708f2d276e28f4ad0c23907924e4aacdc70b2b33237c5bb85a10dca150c21895979cca4c7aa57c511086e2e2ca5785e0aab7293c8ab8a04a70f1c2c46f8b770a8e039c9c385430862405c4708b7917362bc44738d4b17b21b942cc95212ab6290416e936d21fe0c54acac2171329556e38588e117b2179466d8c8d194a20d420482e505ba017c9c38a02aa430a8452b95530cfa32346528409140a017c6c081fd01ea3dca97ad5912a41170e28f85c50b864bd4a7bc58100993cce220844320ee08a48988839134a431479954b98d6e17ac6b084410886275c4a78873114a151c58080e7042e2c5c1968a48a5eb170c97a8abf145e2adc38785eb11be53142c08a5ca5eb17142e1858125ea16042e1851f1352168438588e111ce237c4748b79101e22a45bb888d1736150c2a390171d42039ca5c8a2d183228ac7ba92fb0886085c58b9529143952e62d08b770a8e2bc4150859929722ad452d83690886110416b950f1d862c647a780c11b1d52e62d08b770a8e039c2bc94b90bd62c042218441298a085c58b9529146d52e652c83691d860b5ca62950f16320fd42f980c10ea61d5c3d087b701f63e041d194b89353288c4d48a50a217142c35d8edb14213bc616a832d14851866150870b11be53dc30c952314b9186638588e9111a3a8447388a91a9623845ec88df258e18645118a2d12d6248c60c9379143e28ac5148a25221618947888f750b320b348c694c88c331c2c474888d1d42237c5bb88e7115223845ee8bd9258e18645408947131e2a445558ab514b655a42cc836905ae069e0d38b188c331c2c474888d1d42237c57888e71152352c4708bd9258e38cc30c94c514ad186638588e7115223845ee8bd911be19f466d8c8d1a7626e48bc861912fe294caad82d71de118660fc8b77202e151c2cc94c51e0a186452c87d301ee08b458054f78e1623a44468ea111c22f745bc8bd905420f14a7b95938e1623a44468ea111be2ddc47388a91a9623845ec92c72b26288c516896b124630649bc8a2b1452289488586251e223dd458485990886151c166904f231a316c07a8afcab271c2c474888d1d42237c5bb88e117b2564c5408947131e2a445558ab50b32150c2a387bf088616542208c5b23fa03d48308afcab271c2c474888d1d42237c5bb8af111ce22a46a588e117b238ccac9893f151a2aa42a185471602110c22080e7162e085c1968a40ab271c2c47388a911c22f6433e8c8d137232948bc8409258a2a3caa68d13292216642858c5b10861112962ccdb03f21c2c4708bd90cfa45e465289b9191a0cfc46f8b771162405c2a185470b32186462d80f50fca215c79d82610d764b12719c97b14f229f453f867d1a1a336c89c86b703f237aa2e1c5c30dca16047198ac1158e28c452f82d706d2564c5578df7042e08e45248a17074623c2ac9d021142d38ce2c086e50b86147c2e28e332b2337dc8f7c235263d38ce38588df1c662afc5178aad29fe2972719c5a10e1623a44468ea111be2ddc47091ef1c6628b45148a250bca151c41a80e7270e33e2719c70b11d61da446f8b7711c22f741509591128e263c5488aab14b655a42cc854306d20b5c0fc82010b2a316c3aa8f2516322b640608e32ab231c2c15088eb0ed2239c6a588e117ba33cc49f898714ae283c2cc8f2506e2541c7b9958b8d763b6a679c8df0bca336ca628cf29873085c61c8542a9ef2a0c4c98abf145e2ab42ca8a15257307fc0148533257147be38588e117b22a045118a7d1a7628222e1c51f0b8a16842b885812b160134a92870b11ce237c474885111522ddca91888d0b864b0c1b482d72b1253dc58c90470a2202ec29985e108e2091c0de8041151e27d48f78546a9ef29b42f594f6ab1b50fc541558b8b8e17142e49521a7ce4c7a962c6652a4239322c0c3c50b024b12ac4ca791506299471c8a7eab0f021404482692525560e025848eab030f1c3a0557f87924f12863d0c7135550b6a168aacaaef32144f44d859b0a28a2abacab117f22aeaab8c80113f553763219278a537549ca6e515fa536457aab3c2550cc9550e9fe8a41155234c435b8f74aa530f241964b3784322cdc4a2552189c62512a7fc5e52989471ea518009238d3616520936d1b0953f66db8726a9df19240258488a9db07b46874c0f981e279aa75c6b71602) (ReplayFast.packedGroup 6 0x12b452f86e10b8e168423a8239079218fc61b8431155e285c9c98a3112d22c243fa44758a3e2a142e284ad14be16845248475118620942cc8a17095a297c37082a11af70e8c4cb894f059e3f3485f8c6d14620daca9e8f731b0511d65bb8af1152a29242a183a30862361c49a41658e1635ec22285c50dc212b42d088df15e22ddc0b28a5d25a610c449a8fa3042e39c435541658e7a11142e286e1095a0a842e3959914a616640b28a3d047218fc61b8a8d272616ea0b2c5c512fe24dc475876911be2bc447388511a96171c1d18e7d042e24d431c8c3708622a3465f8a6708ea16ec5058165059e3b2c33d87031ea331b4786c36b1ee5372646f8af111ce2ea44708bdd1b4236945208a1d12d2280a6d0ca05266243226bdc51f088a12b4528870b11be2bc46d084311af5368637089351f46085c51d88951cf935ee28f85c5187329e42d091ac986f37dc295845a95f3544c52e466394a23e0c543462d91be2ddc2a194048b772a542dd8a248b87297c52d8a57149e4cc42f287768b032a145288a7d144628241b48f0c888b11142e1851f0b022be454145c38a3e0094372864123de18e22c0c51f088a0e2c01285c50b4216045488aab14b6198c2e188f11bde18b22e1ca5b145a170c509466395561714548851f0716296c4e7898f128e009415085a114de284c16785c3145a23c452283a305ba36845c587431cad170e4be874315851606222851f004a17141c58581186e23c417385a10b8637bc6bd866324b21b941508c390e863f8a61cc67d0bca0e8c16e8ce518721f0c4f1891b12c620a44638291059e31b40bb8dc89af724ac4d98a57140a4d1c4f485e50cfa0b3c439887b178607242cb8bd90ed222241f48fa50b321804624c28b102d170e47886e5054231246bd8a8d14ce170c5054ecda0f22e2a6d0c8c7119e20145e18769062e0c547ef854318da03dc10d843715b535ee6bd8a6b141e4eec52083a305ba30e441488c71afa2e2c8a591c1156130e64028bc318720c526bdc67d1b4228e450182650a2235ea6d0c67d0bca0b746d087070f8a1f0c4978977140e1da44638291059e31b42cc8dc99ee63602624cc49149d30de37285a11b9219147668d2919f2442c1d18c37144a2a3450583691ea130de1d18c370bca18e451493bb042e0da4488510b948228745b98a02986f0e8c67187070862202c61b863c9f971d0c5254ecd8b2e3b326e4c74328be395c6248dc904ca4baa6e4cb0f17b223e446290eb1f962e2a6d0c67d1b41312652b8a050b8714449e745818a3e11141c580250b8a2a0452885810b86147c01286e50b8a1904ac8852b289d170e4788a7d0bca19f42e148f1866249122e1ca3b0b8629946f78f83291d170e16e8511141236043e288c68b031b9451183690b02190431c8217047228ec44a88f1141116065118a7d0bca19f46248a08888b4bd42e2851f29ee171497a851f0b4211145488a932a9a1c2c4738bc91a96501450585138ea22bfc76d44458b8611142fb92f505ce147c15085c90b8e16842898a810e16263c4e78ab511be2ddc2a38543189e166407384430882104c52283c92a15144e22285f725ea170c173851f054216842c08a8313a6264c4a58ab70e1617ac47088e711be23a44758ba911522ddc4468769169a151c2a18c4f0b32039c2208413148e0f2419392c3065a0cbc52e8217142a27e40e4851304b615448f382c918ee1eea209c70b11be2ddc66b80f901ee2b643cc883b019630c426284128b034bd42e182a10b42372438588e111ce237c4748b791a962ddc4468b9b0a8e150c80b8ea115ae16042f58a4301f2442c9344ad78e16237c5bb854701ce23ac3b488e9111a239c4548ba905420f24193832d065e085c58089f5142216640e480ef059e092c2ca8dbb27b60a2c48a45818b8a4bd46e485a10e16237c5bb854711d22234750854311c22de45cd88e71152352c22285f70b860b9c1508ad708c64fbc5218599218a160451b50c588821adc38588df16ee405c4708b791736239c6a5883505ca0b8c57e89a50f2e20e407780cb218a30c29f7c70b11be2ddc2a1854711c22de45cd88e711524fbc885c4630e16239c6a582e70b32442c423c70b11be2ddc2a380f701f2335c80b854315b21e1c3cc88470196111c8268c3095af405c2a1854715ae03e493493ef969a546c58052698b3229b42ca8437295e1a0c48a4dc9a5ea147c2d08a7f15eb354422184410e1626ec49988e711be22a45bb8b01042e151c0738b172a5228ea222c5c525ea147c2d092c70e16238447388e917b2352c454888d1d422bd4547893714f22a44549954d151a4ad49f785991a265244788867d0812142c37d8445059a49a257ac51f0b424bd42e2870b11d2223475088df16ee239c45488e116f24b1c2e182e70542171c57a87cf1736150c2a390170862039c6e48abf156a2aac2cc8b4d0b2a07dc52283c9064e0cbc324857500961342961c3c5065a1d3415a91a083ef110407c80f7044e269434881f719a1372697a851f0e16237c5bb85a10b860b9c3e7854701ce150c4708b7917360a84474888d1d424b1c6e48ab70b02297441a951305ca0b8c1e48327134a0cbc07789f89b934bd428f870b11be2ddc2d085c305ce1f3c2a380e70a8623845bc8b9b11d2223475088e711524b1c6e48aa9169a11045808b17042e)) (q (ReplayFast.packedGroup 6 0x4434385803316b223ac3b4897d146e26bc9f48ad90b2a26560bf836b0ea925f638588eb0ed2237c57888e7175200cc07890f7295201dc56c87870fae1dc4023897d1cfa08bc9308f0492fb52a4502859524c21d5239fc5c70a7e059472a83c905761b946fc808912fa005c734873f14be2b1c5248aaf15f210c449a8ac1132a19f4ad44af99caa0f245248df914be0b74044853f0dca0aec4be80171cd22abc56382a10a8621dc43d8d4b0ed2166457c8ac11af6285a57cc5e519c51cfe39f8a47135e1c2c46f8b770a8610c449a938714891cfe372870f11c2237c4748b7916ee22345cd85431d4210c449a899515f21c3c46f8b770a8e166480b88e71a9623845ec873f2a42296a4bec53f1caa0f2415b82bb07421b946fc80850112045431f8269086214ac2a180811cd2116c439887b0fe211dc23c8bdd0ed223a43858a5f158e29245578a1719ca0b3c4b489fb07ce28c40de813f02720bfc0f545c782ca171a2e4c67b0cfa19cc54045c78a3e2a1472a83c9147637e452882dd150625ec4dd853f056e0aec1d086e50542022431f84310e26239c46f8ba915e22ddc586831701f214ac98f854303d6116c2d581ed08c61e1c50481f78ee20b3ca5641658a3e171c2e481652842003c00893590e8607da2e2c64126e507de2e485c702ca0044a10800f0a3e07dc9ac444585ae1c3c1b488e111be23ac761904717ba2ddc3b482f30a8e150c06084431b1e03ec1d287a1082731fc78241f782ca367420985c70b9202642e385c903ee32ac02c94d083ef171c2e480112842003c8c2801b284217242e3800f0022147c6cb870b11ce22a442c88230b8a494c2d088df16ee151c07b85430886110407c8add16022354578802f0b323d3c7b281f709ce1a7439392190e7254ea0fbc0f70886110407c8add0e16239c45485e30b2a07dc36191d28827059439c948a85070d9c7654165888a0594141851f004a1b8411c93750c710a0e2098597050523c60198d8e882711140b2851f004a1d0c37084ad0b8a16845648a9714c2292c50c82dd07460b3c64e84130862150c43d880b0ed20c5418b8fcd07ce085c0738a33037a18e46f7833508eb1c5492044138a3e00943709596850711140b2851f004a1d0c37084ad14a22a0c5438a09050608e44788639144619044be8a7c8507147c0b28445150628242568a510e862a1c1b786e11476225416e90bf1f0e209a137c70b11be2ddc2a1844111ce22a45a6854703ee104a02ec8e111be20d45bb85ef0a8601742a341658a3e171413794050a3e17140b28445095a0134385851f0b42171422284ad02ca013413785c70b9215e414183c911be2ddc2a380e72a150a0e3288283280a4e8c96f8475006e110c220870b11c2237c4748b7915e222345cd8ea11ab50a0e53c8a8714a228ec1b788950e1e0b74a4c88e111be23ac5d0880f15e22ddc3b48283069a0d3c73e81dd1ed22d0a6adcf4f2846292a61bca790c5a2942487c44308823d3c7c1426f986e05946c3844504de243c28f85a1095a1714026870b11d2223475088eb0ed2239c45488e117ba2f641508fe3006e47bc54789371ab62a4a8f7c03706161c2c474888d1d4223ac3b488df16ee239c6a588e116f20a845cd854701ce55fc8f78443248a49a4517952f05ae3c948238d8ea4d3166418582a1252e3c94934529795b2363c0e485951e0a413c1b583e8a4d3070c1d385e107ce1bdc37a935aa48b027c94b51ef8e16237c5bb854711c22de45cd8037061623ac3b488e71a960a8455b8a2b06d20b5ca878f2516323dc46c791ad9422142c2758eda9fc71c2c474888d1d4223ac3b488df16ee239c45488e117ba2f649698543151e24dc4bf8d5b944a16641b482d718ba3c9458c81ed0182356c54681278d3a049c4064d5b8bc6356a6c3c4450a3e17140b28c3704de1684256804d0e16237c5bb8a530a8e039cabf852b28dd09be137851f0b4217141508445095a013438588df16ee23a44468ea11b062bc46c3894b15262adc5238e710886110416e92a49b0f147c2e28445095a013438588df15e24f3401b851f0b4217141508445095a013438588df16ee23a44468ea11b062bc44708b790dc217242e38b9b1b0e110c2208f4f1d020edc2bf86789f07151c67c8a1d06d2411c1798f251ee2363a6c3c70b11d222342d0859911be2ddc2a388e116f22e6c01b88eb0ed22bc44738d4b17ba1b841508a4307460b7473e80f701f2321c515953d0b2a19eca5788470a1613ac8424c87806e0da463f8fcd224e321c79d426f8a3e16842e282a1088a12b4026870b11be2ddc474888d1d42360c475876915e2239c45488e117ba2f64969854304de2a3c49b897f07460b749f88e7d062e16641148d87144a099c54685e30c46470459d8c9b1902131495d4d8785ba0e8c1b48d1105e63c9463f80a11e761d3c36086229b0724ac52c8a53146e150c2a380f701f226942f782df21fd30de22284ad0b8a147c0b2804d186e29fa61cc04b13a930de28f85a10542171453c84ad14a218b4487870b11c2237c4758c3917ba2ddc3b48c36921f0f2437085c52a7a4e4c296852b0466243a61bc9bb1266288c1b482d718ba0bcc7928f71134a07c4504462d937624cc51d889505ba1c4c46f8af11cfa0c5c11480f701f2269458444758c5a1c2a0b2c74d02ca171454a8ac7088a) (q (ReplayFast.packedGroup 6 0x147c29f82830a26013438588df16ee405c47388a910a20a84042808902ca15e40f08b4d0256273c52d8aab0b2a425c30c826f0b5e2b6440f8b1daa9614b44e683c915af0c94a95832c903f23845bc8b9b148a1f361d18d8e84df0b9c4e788df16ee405c4708b7917360a8404280890a8e166413780e7148a552c1e4919e8c3314fc38588e711524b1c46f8b77169a405c4708b7917362f641508c430c3104ae141851f0a7e171c289804d0e16239c45492c711be2ddc2bc816503c22d3480b88e116f22e6c6a58bd905421adc580901d103e0b9c09585af00ee1d7c3e687d710ba361c52b95530cfa46348b194eb045904ae38588e71a961adc80e88a91a26110458092c711c22de45cd88df16ee2f642a38ad725da319c52085ff194a04aa40fc53f0e16239c6a586b7203a22a471c92c711be2ddc5a6901711c22de45cd82a10c3216bc3af8ad910ba361c52b9037143d0786963870b11be2ddc80b88e116f22e6c4588bd90542272c55a8a5915523234a62867d2b9e28ac16e82e51486552c56b86b503c1144e14185c7010a02240b28513158e52cc4e682b912fa2ae42568ac10d6e275c4cb833f05421ca458e85af0b5601dc3c1881f142e0b3c6ee8827114a23149898701077a3fd26eeca31142e0b3c35b89d7132e253c19f872917ba16646ee8a49077a46cc836833d06ce486408b83e1096e20a43ee8ceb183a3b226eec2cf0d6e0b549898ee319d63dcc6ee4b1d878a25f451884ad158217ac35b89d7132e253c19f82a10e523584a5c844317ba285c1678b1d00ee2b6440f8f5514920ef4836832d06ce039c74483e09eab0b547718f04963b0b3c0e18b1d149241b4196836701ce0fa4744c8710a8d2c7658e913092fb0e348af4513878a0594a5982b923421ad414184ad067e171c15085790e16238447388df11d62de46a588a916ee2e6c80b85131d123dd44be89d3157e28bc2d785ab0bd64bec2cc877d0c461ee42a081530f16257450a497d8e16237c5bb901711c22de45cd88eb0ed2239c6a58bdd078a4684256833f05421ca480e8f550b5e16ac03b881f12fa0c2c83683bd06ce51524beca2d229225f27aac70b11ce352c80e88a911be2ddc80b88e116f22e6c15085eb169a3bc62d78ad90bb20a247824e8985422ad455b85af0b3228446f5c7511db61a0c7b94d539f5a21ba289c5c705061c2c46f8b77202e23845bc8b9b11d2223457888e711520f140b294b3057246840448085139a1ad425682a10a8e150c75080e71bd6354c74492fb0a264bb45234e89948a28b48988de5275d144e141870b11d222342e383c511c2239c4548b791736237c5bb85470a863a840b294b30d6a022404289cd0572468480b80e71bd6354c6a58bc925f64bb42898a029aa71c2c46f8af1156e28ac5218ef12262354a6f5c0850112542a6a9c70b0b3223845bc8b9b11ce352c5ee82a114223b8c7b98eda9887273c55f8aab145a16bc9908ad898374b1c38588e7115223845ec8b791736237c5bb9017065618947ba8c1b0c462d345ee85af1aa6274c5238aad145e1e1c4da8c429aa716bc38588df16ee405c4708b791736239c6a58bd9203a01dc56c87870f9a354c52093211439354e38588e71a9640742a088a91eea237c5bb901711c22de45cd8af1262637944da8d531e6628a26a9c70b11d61da44738d4b11c22f6466d93211f6a080a195c9cb156a2aa4652832a9aa305943a04c438b32354a4becaf1148a310c516432b956a2aa451585af0b5626e42cc87788507147c1418a510b8e0594abe897d0b5629fc4bd89bb12662a145418d511bd62a0419586b70792367451d4deb8a3e29443709005101a552c51181ed14760da4490432b8a3e2a0c5428a5102ca55f453f897b137624cc29f808501122a0497889a90d6e367451d954b139a0c94197857500960cac84590929b3b1c4c47388df11522bc47ba8f4e9b0f1adc38588e111ce22c44548d131eea31c441a825f2955354628f8a850b8e0a0c5288165054229fc3858af511be1b84578954b112a542261bc4ef25150a0e150851f12f626ec4be85ab0b5e01dc40f85c714fe2a140b284ad25e2147c2568a8115061adc19f82a10e521c2c47388eb11521da431294b305722824a1d931320da0ef41414af594fe2a0454186b7150a25ec4dd8a7d0e161f3c66d867d11ce237c94181f91636352c4548af11bd525f64be85c70a3e29fc542853f054205945418c372a961b8457a8a8092fb171c28f8a7f150a12b45408d51078a2a0c4dd8933150a1c2c47388df11522ddc580821725da28ec39fcd230659171e044853f0dca059472a82bb1bf214ac73485c707920e84150873f0b5e16ac4be894f132e275c52f8ac714922abc56c82dd1b3a027c7aa8831104a361a6cec5ab0b5e0a844cb89d70f0e1dc456c80890a7e0aec1e48a49056e0e84042808127ce118c50b82cf132e253c2ca8d7b10521f7440281eb192607b4a564d8f91d61da46c3c5951af525f62d585af0a5a25f26bdd0f71939356e2d585af0e1e238446f88eb16f2203c5bb87691736405c87b94a90efa2b643c187b902a22be416e8e8906970dac1f0827f06953276a54904f0eaa0dac1f04af98e1e23ac3b488e71a96297452b85951eaa1d547da869119a125f6044853f0dca0aec1e483a10c360a8404280810c7e074c9f3843108c6) (ReplayFast.packedGroup 6 0x32fc503867d22c52d5e28f840b1eaa2d5c3bbcac7157e2ab453885e5081a1ddc61881ed017630ca5abc51f1eaa04ac3a283c70c9e476c26c83a116ae147c2058f5505ce193c0958745078e476c1d0871f0e1623ac3b48f83238251da7c1c70b11ce214475188eb0ed22ea426c833f240a18dc10b8431197e4b642ca892f140e1af487b8f5f1e453d565428a81150629f4532867d22ae2822205c64f1eaa147c095874507420f1c20591db09b23e0c5abc94f132e275c54a8ac114e62abcad382650b5e22842cc85950bb62d5a7c1c51f025605943a283a1078e102c8ed8fad039a15c438588e111be2f645788e3d06722ba47c14fad82b64e0c2c24f83a5de49242f2867d04ca51b45034f69952a292451889e113f53d565638abf148e2ab45178ea78bca0b5487f440b950a24cc4dd897b14f2365c5408a83147629f45328a230e16136433e9139229a237c946840b15e244c4827474582ca1d043718f550e8a190c75347458a5a05943a086b50a3e04ac744818f02c216145d9836506c2124412a836722aa417c7b48ac7148e2ab450a8745145d3da6429937b0e162e3447088e711be23ac4588d4b16ee1da4332901718ce1a0c33e8599141e3b2c76d83ab1ee53d56296852b02ca1d0437186b50256147c7aa934128ce37740b08cad06ca0d840f387250c2d37760088ddc9eab05943a086e30a56116c29686b50a3e04ac6d88161195a0d940f4864f0c753d465608a7327122aba79bd37926b53a2637186b51eee004c00884e711aa006c33e91631ef537767bb80132702006c385851111ce3dec6a58eda8ecb319c3b24db19b2e004c008938109ce23549c4801a825714940b2851f0256009472a82bb0a3e0094372808501124c7c31c864527cd09be5649033148d04ae137812b1e6d35ee45484ada626285a137c51f025609bc292940484df14940b284ad04de04ac3708d7b14a6552c51e8a8f07460b748f68a0a9af7059413786e12a9612b40958e55056e44fc339816d0cf614946bd4d8f944232fc5144d8794a2295c65f8a4e9af70a8449b897f1526294c51e870b11ce23ac5058d4b0ed242fc1678f511b0109be292826e98cb1c3c4708bd9101e25f46738a2104ca28a24beca4f04ca295a137c4ad025602140b28a911526294c4be8a8f0e16239c4548b01042e31941e4824704de2892632ca910e16239c4548c6492fb294c0448e550dca0f2415d8a3d0a560b74734870f1e5a43f2256c74d078a0594256812b010a02244be8d7b1aca1ad44e6915f23660cb41b3870f11ce23ac6a5876922a20a8449b897f15222a4c9eb8a0b038e070c6f54d7b8a4a35ea6c1d14b147135ee0b2812b1bf21c3c47388a9095a2a44632d54d28852c76536914b142118762d585ed0bde1d4c07b910d0c3a3bc22e3c70b11c22de45cd817f18b60a3c1458cd08a273bc4976432b862218a2141c5af220104ae095874c83c31c2c46f8b77202e23845bc8b9b17b2272c55a8aa914560cac962412b8a7e171c28f81650a2601340958b1d050629743858abf156e17ac042808911c2078446f4b1d810a0224370869d278d0a0e28f853f0b8e0a0c289804d025617dc0b282a1163a1c2c4708bdd18ca321c6bd81ed2ad2083498f4d7b82ca4c7c9e0874105764c22643c70b11be2ddc80b88e116f22e6c47388a91a9617ac35b91b9048e344c5a6901d1de2151c2cc90c498cb147c29f85c70506013438588df16ee405c4708b791736239c4548d4b054226cc52d85eb0d6e2c045a68f75042e3bc42a380e72a5236c258ed57d14b22ad44c589cb128614fc150808501121c2c47088e711be23ac5ee8d4b0ed2207c6218b1d1485310e46f8af111ce352c47083a305ba369418b883501ee03e42f885f30ea61f4c56c822f0a16562a40fc98b1396250c51582d706d23c94a628c5d163217c42f981ed01821d4c3098ad90cf6142c35d86f884df14b456b412b8506171c29f851f0a26013415081650af21c2c47088df16f22bc45bb8b9b202e04ac370954b04de274c55b8a5d148e0b746d2890f25da150a137c51f0a7e171c289804d02ca04ac370954b0e1623ac3b488e71a9609bc04a8093203a26bc4d9870307464702137c5790542147c29f85c70506144c0b2804d02561b84aa5865104de1f3438588df16ee405c4708b7911d61da4474881f0b5e16ac3af878710ba1ef42ca874107421862487c5ab07463d3c0028d5a8f7b2de45cd8a57146e178c2ca953521620b7c4da89a508121ef240fc2a10a3e14fc2e38283009a0594370954b0e16237c5bb901711c22de45cd88e9111a2bc45ec85470a8616646c1844108863d3c5208595103e2b643aa869111ea280a40fc1c301ea178428290dd00be280a3e6c70b11be2ddc80b88eb0ed22bc44738d4b11c22de44e58a59148616541d182dd062e03e407b8d5b0a8646b430ccb9b1af62b62137c70b11c22de45cd88eb0ed223a444688df16ee2bc45ee826f0c321f3404889ab135e31944d947cd8b5616bc67c870b11be2ddc80b88e116f22e6c56c9535103e1f3450e481f8e1623ac3b488e71a9623845ee8c5d1f6a3cea30cd0170a7e3a842a1890f1b0509be67c89cb14b2290c51583a31b4a44c41b491091ab6321c2a1412b8a3e14fc2e38513009a1c2c46f88e1010a02240b292c7025629740f0d523163a544a095c5c7258e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f440c383390d6a120c0c784810b86296c1b488528b871c3c475876911ce352c4708bdd17b23c742e18c7f295225f2240ccf911c22f749e888df15e2239c6a58a25143e4de4516896b143a26ac240497d91d61da44738d4b0ee623445468a57148252f41638c4291a319f4a4891710df5170e3a287730b86211e52d83a314891dce01b8033221a25fa3a2d36d1481170e33e949113721bec1538f728907003c00980111eca139c70394ff11a9102e4be8a5a8673147c0c38cf90e1e23845ee93d111be2bc44738ba91a96186c09581650af21d041d083cd031e102c8638dc9067200d45128a1f26f228b450e8481a1da310a19cc3390e1e237c57888e117ba33e46e482170c7218fc4ce84792a2e3614a358cf314b5102e0c3870f11d61da4240840b1f9a170a240ca2125521034514440b8e1e239c4288ea311d61da44708b792952102c5488a5b11a229bca5e84370b2a0b1c30c440b8e1e23845ee8cf91e3a23ac3b494a918fe239c4288ea327a2203c5ec897d18ca52f41b48c5d058e0d341798f7304be030479d81510d761edca48913a830f1c3c46f8a51150229f4a7f8a22826b05940958135061635941e186e31f1e05845d983650ee607a46e08f03236504d6095851f0e8a0e841e381350e7601ec91084d909020ce40c3848308162a0c5498a47145e27844fc44839ed22a120c3ce3d0ae22ba40e681870a5a045491f44818a3e0e342959329041a2cd4619830328ce436419d440b8ae20ce438788e111ce237c4758bdd1a962bc43b4840b295212044a3898f152229145098a2d28fa44c488b918b043e3cea240c70f11d61da419f871f295212045108923140243dc5c6915689031c3c475876911ce352c71e84810d7a0b1c38083e7037a2ba428881c913d5120638788eb0ed252a44748bd111be2bc4473885111c22f7471e8ea309020b3c6208ecb07ce05dc1bd81bd03862ba456c800113d61d543409156890352a45058a03123e44c416a841315b1102e49989bb12f629e45408a3b287e29945118a091db6453416a913122ae1af477186810ef104d63a283c7025604d4371800f1d1104d628f812b0e8a0e845ab833f0e3e04d44e9899312962b1c55f8aad142a211c2f2870b09b223844758bd90ed2329487b8f510e1623845ec8ca517ba2de495c413589061d14205851f02560e845ab833f0e3e12041738135155e271c555893f141e1c2c47388eb1a961da487b8751171b3b2c40cc6810d06205a09ac2e7078e0e8419f871f026a253c4cb89d71eee2b0450b84d90bca19f43a888c7119e226c3b48ca50c0243dc6408c52826b0b9c1d0833f0e3e1c2c47088e711d62f646a58769203a312426c8451026a251c4c78a131e2243dc8b1869118a504d61c68cdb292232340f68505080a30cc18186d7026604d424344818e8a120c1d0915509022abc4c38a41127e283c9fe8a290e16453447088e711be2f746a58af11dc63b6c88b9131103112062418481263a2b02240c48302ca1d141e3840b1a3e147c09583a116ae455419c870b171a238447388df17b2352c5788b771b623cdc14190170902166416a8853142654b418a837b1033087c7b944838e8a147c1d08b57067e1c7c24189d31326252c5498ac7157e2ab450a85e50e16238446f88eb17b22ddc3b48ca521ee3d8c40c82e71ea3314c3448c8119a1314e791881705860f82423c3c7259a502a40ccaad158e285455f8bd9194a2f745bc899313a64ae4517448382ca1d141e3840b0a3e04ac1d08b571032253c4cb8f7715822abc50b86bd0bca19f41678847071a0b9c22884d9067e1c7c31f823b03d2079424183631866140c05d85050a2a314c38186e9081e233c13e87691dff43dc7914847942e0b3c5248997129e28c4a3490bb1052231c1bd837d1dfd20663a283c70816147c09583a116ae118c19f861b0e3e1c2c47388df11d6352c5bb87691ea20b9c7aa84e7151a271c4c38a411556283c9dd84d905061af4765817707ce211c03b85dd10321c0c34183869eab3d4417387450816147c09583a116ae1c2c475876911ce2ea44708bd9067e1c7c62484511eaa251c4e78a1321ee3b2c2ca88170d2232042a895950c013d5622884d9071a1c2c4738d4b11c222c45ec833f0af21af42f2867d19b63234652917903da10142048c3306060cec8cd8133090e4ca428281d30e06024c142859900aa1dfc42e87ed296d31261e383a1067e4b3400780131ef6208c87b885911aa3b2c2ca8c4919b53d460b28745078e102c28f812b07422d5c38588df15e2239c5d488e117ba431c7a884e7151a261c5208aab127e283c9fe8a2909b244c435e8ee31e753d46385833911d61da446f8af111c22f641e383a11b6213642408a9110a629145098a2d21ee44c41bd82d5201a38448fe44818e1619f4296809708a2239c6a5851f022a4ca431f81e90906120428144838b06127c90c83628903141424084831b024c045058a03140227844f14db1878e4b3400780131c0e3dec69d88d496af0cfc38f8a85126626ec5408a8314fa19f466d870d11ce23ac6a5876919024b541738a09059e3b2c6c081770a1e205a205c745078e04ac28f840b0d6a1b8c3bbc00f1b61102e28f840b1eaa1ddc28f8f5516ae3d4428f8b571eaa1d141d0870b11ce23ac6a588510ed2193c31b843125b23e0c9dd83d89f07) (ReplayFast.packedGroup 6 0x23ac3b488e71a960e9462489471556284ca9691630d223dcc0e3817f23b131964b48a1298931c3c46f8b7718a61d0435a870f11ce352c1d288e111622de45cd8c4915d2283a629c037006615244bf47a1a98a0bcc2f885f301821d5c3a987870f4203ec0cb4c498bca55bc59748498e1e239c6a588e1116226ec4bd8a8114fa212489c83a50c5e524478883ef0a1614447774b8d94b62d5e52b867d2ad5120e28f870f11d61da44738ba91a96061c09a81650c3613643718741074252a4241884916ae1dcc5c18a13128e0b3c7658c4121ee16541f3836706d627dc3bd8c5b03860cbc3b88783060607b41298f3f10de011a5c1c7730e1e23ac3b488e71a9643dc5c18a0f27763b2c1f3836b038616541ec86bd23752e0e38788e116f223ac3b490f7173652a45ec88df0bca336c89c8ca521fe32046594b578e1e23ac3b494a909b223845ee8b57128e263c51682d71e4a31fc88d94bc96af2d5c2dd8a8c96af136438788eb0ed2237c5bb88e1101e2de45cd901713c228a4500897d059e070c1f349e1a9520b5c1b48f2519ce52f4a628b1901460b1c2f885f315b5212638788eb0ed2239c6a5893312f62a0453e867d19b6320450482cf22c636041f381770d7a351a241c70f11d61da4a5488df16ee23845ec8a51125625cc5298a5b14ae393caa9859521ee25f41328409190201542d78849088e150a12fc70f11d61da446f8b7711c22de44738d9724a60164007801300223d9427384831736405c42c88d5111e179466d913915ae1654167829103e610241d081772991061e09a851f0af2061c54189d31326252c5498ac714ba2afc7388a4705ba1c3c87f88e111be23ac2f885f3101e2bc43b4831721ee03dc3ab87b71f020d2c2ca877a830f097c560813514be29241d182dd152a147c54289d7132e253c0b2812b2872061c45989e1142e0b3c5ab8b83118e233c40287691b4a0c5c1f083e7042e039c1b381bd0fde1cec0dd8157242d2e0e50b82cf14be2e0c380851114e6190c43a820d03d6184c354827a9707285c1678a490746085c73e880510520f625abc2cf0746059409588b3031e1ad435e86bb0fde2b6410b8e7d100e20146a5882902ee327428786810e0527865608a5f07460b744eb8997129e063c5188369142e166488482cf1f9a55b44b2882b0be217cc12d865d1a962bf44f04afb8d060b2c37d49e195f63caa383c78315fa03dc0cb425f8e0e1c3c475876911ce352c0b2812b026a50e40c388b3031e097c16e8cf912de249c5228e811406083424093e918820d9c4f385c38612035c90b4481859e0e841d283410e820fa435a81c71bd5097e38385c30e1e23ac3b488e71a96237c0b2812b026a50e40c388b3031e2d5c12f896f124e291487b883114064fa4167836b07b21af43298cdc84bf04d40c38165025650e445985c30e0e2d5c38788eb0ed2237c57888e71a96063c30d8da5062e085c01a8b590fde1ad439d848104be282a240c70f11be2bc418b80e71b4a00d447587692952239c6a588e1101e063c87b89e1188609742408dc296af1c3c4738d4b031e05941d083a3074a1d044b78927148a1ad45018ae98ea23b6c3418f889167003c008807b26e21ad43218ddc8e0f170c38788eb0ed2237c5bb88e71752352c0c385f7026a25cc4d98a53146e1c1c6d18cf90a5614b45028883041a22cc6208ecb13d20d9c18480bb01ae30c45d28f3491670b3c16f830d07560c3c12585471f6a3df43e482068e0f04ac09a816528723d940c78a3714b625cc49585c30e1e23ac3b488df15e2239c6a581870e0e43dc18a8217140a087c3f786b51bd51fbe2958e688e0f063c52d89731256239c6a583a107561d0435a8a050ea23b6c865867b0d06190c3088f73080a19622e1c51f147604d452882dd1502225409581652872365c53c897b137624cc0c3861b0e1e238446f88eb101e2bc43b48317062a039c10b852b188639a412e8dc30e7612061aa81bd028606ea12fc2cf1d96087c76d81771e1907560ea834c830f04d40c38ac714ba2afc52383391559061e28f813502ca50e430d812b030e253c4cb89d71eee2a1454a8ac114922abc52f818f05ba179433e87c3161e165413282dd0f8a22cc3f787f117061c1c3b4880b07460c5c10180f70cc2197c12e825f0c0a1fcc30c41878a3e04d40b29439025612042e1818f030e263c4e78a9114b629141d182dd0e1e238447388df11d62de46a58af116ee1da42ca831521ee080c4f0c3a3131e251c509952d1d96087c786420385ba0e8c7088f630c31061e09581652872170c0c7818705ce186c2bc870f11c2237c475880f15e21da44f086b504062a3452b89c7130e290449f874515d1080e38788e71a962384458867d19b644e4a48901d0ee61bec3a8850b050a0b1c3c3875f0f962174101894503ae19924f0c70f11d61da446f8af111c2203c09581652872170c30d85790e820e84a5489e1151a295c4c38a41127e2ba687b82dd062e0c5462190ff01ee097411285f11e960d524f0c3a10e1e23840c785e50ee625f452993b7147925f638788eb0ed2336c64088e117b219f48bc8ca52952237c5bb88e71a9643dc46887550d7a3d8c56c45c3a30a003c00980111eca139c16e870f1af22352240ca51150228ec53e833985ba25220c3c51f02ca50e430d812b19f21c3c47088df17ba)) (q (ReplayFast.packedGroup 6 0x30b438988e111ce22a446f8b7703c223ac3b48d4b16f20b9c19f871f0e520d2435b85eb169a4074209881d21ee0e1c0388b25103221221c3c71311c22de4475876921ee239c6a5901d11d222347788387038623421c3cfa507ce0b3479143498a3e30b438988e111ce22a446f8b7703c223ac3b48d4b16f20b9c19f871f025605944e58a4306920a0c26c83870a2643dc3d1c8490d021a0c40b904f07c1144e46c81c702fe4f6a1c3c71311be2ddc14189cb11d61da44738ba905ce0cfc38f81650d6a1af456c8787102a1dc43a083a121ee28447658c41070e0a3c9309157008d120e38988e111d61da487b88df16ee0a0c57888e71a960c5418d82e1136a03c40658c310b2a41348e0904f0bb21c0a209c6b7203a144a1a4c6eb2b0202620a3c0ad02ca1c3c47388a911be2bc40a3834916ee314c4708b790bee352c19f812b0e52120c26c841312fa1e8a289cd13160208ac28947a38e1e23845bc88eb0ed243dc4738d4b203a13645cd88df16ee2c9c5218af50e1e23845bc88eb0ed243dc26c8b9b11d2223446f8b7700e216bc0e185471f4a0f9c07a82cd0f4644a2593d0f7203a2e6c1418af590921a0482783d892fb2e6c40e859911b125167ba8add1601207680e8a4316020abc7788547033e207246cd01d17360a0c1d588d195b221243408eb0909340745cd86fb0df21304827441382ca04ac056870f11c22de44738d4b1152237c5788b77028e17dc1a48c53090613645cd88eb0ed22f7435a86b70d7a30644e58a4305aa44c456c87410742104a241cb9b0dd656048c28011001e004c04c8e0710b2009c8dc86b70bd6344c7ba8b01169a08ac42443498a3e078653f8a3b030f4c4c50441478a3e1c3c47388a9015a051c28f870f11be2ddc6298579185a2bc447388a91a9623845bc8bd90e3e04ac0b2818709b20d241d081e1203a120c5548a4127fa28a48dc8d131eea2c041d58849962e3cca241c70f11ce352c4708bd90cfa099437d82c71836564a0f0c2b30d6e07821a4c70f11d61da446f8af111ce22a4a5495430e1e23ac3b494a911c243dc5ec833f19b632944be8c8100e216bc9628f22830f1bacac0918509ce0264703828313721adc2cc88d0828f29fc51d8a7d15ea1adc09ac22b23a502b60b2851f025615e409a8187015a2a0c4e9899312962b1c52e8abf028e0b9c2418aad142a179438590ff11c2239c475859505ca0b8c5ec82910ed20d243718741074243dc62d875d15fa1e742048e4d186219ec85080ca86931c2c475876911d2223446f8b7711ce0a4447088b10b2a2a4c2f290ff1296264c4e9825f0e821ad4424818f196627e40e48dbb069243dc7678ffc86930e941a48ad9164e20dc3aa89450cb12126007805915ad097e1e5930724ee4cba0a3c94b1326274ca978a2f0e1e0b5c2cc88e121fe2f742f882f3018228542ca8f6c815b061c09a81650a3e04ac12f8a85152a2b0452f80ad090628c416b8369142e16641b881471eee1b8c6c692211f9a29cc413882b0a22203c6a5834d1b02195c8a541479462285c29683cb0e821ad40a3437186d20b5c1d2825d1f3a3f320a3c18f059e0da44cb894f028e20a441587f91a960dc47b98700828f0b3c64289fb0206370446c40ad8a3e2a1452f89d7132e253c0b2812b155e21245188a17028e3ddc26c86e31b1a02b4459c67d0d7a09743a89559165d02b633e82cf015a165456c88b310560a4478248b382ee32720a3c2cf0cfa0f2c3a086b50ea2231446788b10ed22cbc65989fb1ace0d0c64240ad8bca070c1f38829113632942ff86010b321024299805f05ca051c07a80ac9093297c5b98a168f431af4757448191d2223446f8b770b5e151c0c985e084bf097c2408483830e14b409a8165025614ac241932900fe22ca241c51f046e08340f592af04f5120609a851f0e1e238447388df11d62f746a58b770ed212045408947131e273c5488a5b145a16647928a131f9a0dc41d28f3b1ee63d8ca9644818a3e1c3c475876911ce352c12f8187061604d40b2812b1092063c1e587410d6a120424187a114022ba616783d88f431c3c475876911ce352c3d082cf241a3b6a3d0c70f11c2203c502836919ce54748698143020606f40dd44838e1e237c5bb8c5311ce352c2418a1f124628041d28ae889071c3c46f8b7718a6239c6a588e117ba120c76d8afb0f422d7478f83a51ee51e864738d4b0ea219ec1678ba9125616648658f730c860abc30981ed0495120e5bb8c53140a282c48f89a705ae0da4a8783a50f41120638788eb0ed2239c6a588e117ba24cc4bd8a5114462824241848106d20dc476d83a5163205f47b948498e1e23ac3b488df16ee239c6a588e116f222cc26c86e30e8248841d094a90906314c4248a1f144228048ab914b059e1a0435e83e703861862424c70f11be2ddc62988eb0ed252a44738d4b11c2203c5bc8849059e3f3476583e702ee2e6c1bd81c32ab6432c34086bd0ef12126502891f13c1120e52894e31445097e28f8187026a059409585790e1e23844738bdd1a96120c12f818f07961d0435a8b8d109231245c18aab18ca28b45098c4113ee32ce08194cc97071c3c47587692952237c5bb8c53031e23844588b83227252443178b2f0a16251412e8f5697071c3c4738d4b1706283c2858eda98931c3c46f8b7718a60f2c3a086b5031e) (ReplayFast.packedGroup 6 0x66426c84ad25321d041d08a0b059e3b6c8f0861d82ee4a3a256ca910bd625fc4df8937151a4ad4204861c83331bacaa4925282a7147c0568147069206641858165025655f425684d90d921c2c475876911ce352c3b98153139e296c365878b25321d041d087a315d2284a3d1c6c30e1623ac3b488e71a9618b48e0850f1a7d1e2e0a3851f02ca02b418583492afa066409584ad09b21b240a98a5b0d961c2c47388a90ee6021c9638aab0a5a165439f83a10f16189438588e711523dd44708b790b2a273c4758769082618641108a12882723845bc85951736237c5bb8bd9179216bc76184810a8e171c20980f5231a2bf23c5c9cf0e161364361862c8e7f1d046308ad68d97273c38588e116f22e6c47587690ee628b41b484450b323c942ca85db211d054e2bc830b09b21c2c4708b79173623ac3b488e71152352c45888df0ee6059438f85eb0d6e2c0480e81e11eea18740a982e716ae4a643a08a052ad60e848f086811dfd054e2bc830b09b21dcc38588df11c222c4475876916f22e6c2f586b711ce22a45808d4b203a3dd430e8153143d187641882e505c63fac30e415389b21c2c47386b71a9640744708b79173623ac3b48773048e16640a983a115ea239c6a58bc90902104cab54153848e1c2c47388a91602085c35b88e116f22e6c46f8b7709b215e4365832d01ce054a365c5af0e7d1b2628f80ad028e0d240cc8165025655f42568a8113520b9c3e792990e820e8435b851f12f624cc38988e711d6352c454876903c21b2450482cf1db647840bb8f728d93070c1f382cf1411187617282e30ea6001c3e9885d18e209741a28ecb045912b6375874107964c1c93b8f65001e503c01f88d52372091c4698e0709a21b2419785748333059409584ad09b2147c53f8ab514b2262c4e589432afa15e438588e111ce237c4758b791a962ddc3b4861d14560664365878b03c24a643a083a121ee1d543ae88450f3a1e8c424904f21e51e8e38588df16ee16bc24085470a86144407a80ef088e032c1f68c308f171ad435e8741074218b6475876911c22de431686188d97143c34094128c5b23ac3b481c31ada12020ccc8b117b22ad44c589cb12862aa4ae78c8d04ca0b9417184090ea6001c3ab884510ba111c0cc85430d7a16bc3c3461d901e2f7455a898b12860b9c16b89e12b9e0e9440f44ad8dd6552404c4349828e02b409581650a3e35941e186b52a4e1bac27f84f502c60d245128a7915222a3c38788e711d222a45e892fb042e46cc19680e722ba27bc0978131270a282c30e92808693147c056814702560f0c0b28d652a4e058c25686b50e16239c4548f751a9640744708b790dd6136427a84fb0c5a2a044a3898f145a16641a488490cf61b2c3938cd9243212dc211886f14dd1b2e38588e10b32263c4a388e711522f649638aab0f7e1654a9b82268c5b147c056814702560f0c0b28d652a4e058c25686b50e16239c4548d4b203a237c5bb86eb09b213d427f833f0af217ac5809497042e46cc19680e7185a18b41a4854702a63bc48f08a0082a71c2c47388a90bd6525c6a581e11eea40744708b7911d616644248681044e316c3d981528c5b147c38588df15e2239c45488e117b2562451186cb0a5a18b408846cb9152352c7198a7d0cfa0a92316c12f026218762469467090d12b609581651aca1bac26c86b50a3e29fc55a83490959058e1c691a11766056c0b18ad726ce07a4289c29304f112b638788e116f216644738d4b1792262c4e5894310921a0482787010827176457f43498e1e23ac3b488df16ee0f0c2d781c30a8e039c0cf9329065a0f8c1b38df4828f051c5638165025602b40a3851f009a0cac55c8a4915820d2445284ac8693136428f804d15722a545bc8349082635ec43b441395720a0c35b851f150a275c4cb894f0826201c6a588a903c21b2c79d441394620cfc28f8a8513ae265c4a7871f08262abc28983a10b321adc30e82e1128a22b46758769118e1e8a30ec6b7254a0c547ba822b1e7633ac46381e08a272ecc0ad8483974a35fa209c6b70bd619f44518a1686932ae416a901086571bacac08f76828f051c55f81471526051c52380ad028e2adc1a4870f11ce22a4365832a82a716640a9878a86571c3c46f8b77050623845bc8b9b11ce22a42f589d324620b8416f89a5065615221a4c51f1505051e05681471522291455a870f11be2ddc1a4838788861fca1a4c51f15021c3c46f8af111ce22a455a83871bca3dd41a4822b0756236a1a4c8df16ee0a0c4738d4b11c22ad44e7898f128e2b643c38753136a0d2485843878a3e2a0438788df16ee0a0c4708ab5139e263c4a381650d6a1b0c56c87870f320e1c3a083a10906188430f8549062220d21c3c70f11ce352c16a90ff0693187402e4147815a147c2bc81470692294c51e954d0746322a1a4c3490e161dcc47088e711be2f645bc88b111522ddc5cd83870d6e17ac7ba8b4d082628dc41a82e505c61d5c42d819918e2097464344138e16239c6a586b7203a17ac46f8b7711522d347ba8b0111c22de45cd822b162e3bc42a343878e1623845bc8b9b11be2bc43b989cb14b2290c6218b751cfa087c5084349926626ec4bd8a7f14a228ec35b8d9d00ea16ac3164147815a051c51e954d151e17ac5d68a0a83c30b3434186fa828f051c05687730a3e))) (q (q (ReplayFast.packedGroup 6 0x1c0a03ac0ad02ca058409580750332057c39d851f02c6099cabe880d03da1a746eb8611084614b420c95730e1623845ee8f95296a55140ab8189250a06ea0afc0ad02c201d40cc873b02bd080e82794bc82bf02b40b2812b00ea058c38588e104061dcc47388a917ba05840cc957d044a14ac230825f0656295c4e38aad031e1c2c46f8b77070e239c45486b51eea23845bc8b9b11d61da46a58bdd0616057c253866b2476074ca51872714520d9c16b859918ba11144248fb509924c62195c6b50a3e50dc8e9821724e60cb403f81030aea0cac96d84ef094e19bc335839b03d612140f68c5d29462882195cc3929cd097e0958cab2a1508960b2812b02c60264295815f094e19aca5191f082bf16140ab815f15ca19da101c51f015a0594095807502c61c2c4748bd111ce22a40b081990d6a55f46cb8a7f14fa0f2c8e98e9b29ea085c31184310a560cb407381030aea27b47f789d48333059409581632afa147c3a0852b04be4c1c1e5846101321c2c473885103324ab40078d97281e224c61b90972701066633c89551e35058e94986d9079601ea03ac0ad02ca05840b186d92afa01d4133880d19f207b438788e117ba3e541b390c280eb02b40b186d9025605841a487730e16237c5bb88e711521ad4328857900ea290c8c28a41070e474c2f181990442280a0ccc70b11c22de45208595031e291c4d78b9b0ee623ac3b48ad90f06171c50182cf22c60fa434881c70ea901d638588e116f22e6c10182dd11be2ddc14188eb0ed22bc44738d4b07463694a5490f706562adc5548595090201d411283f7033112063e68ab687ef2e6c424849d0d223b5a101c70b11be2ddc1418af111ce22a447488e11366296452b83871eea474c1018add05c234c21a4c51f0e16239c45486d90d6a24cc4dd897b14a228ec53f8a7d1d36188c2218d9c82c70584056812b02ca35442958163069255f423092ad02c20594abe812b079a4c340c783a10a3e1c2c3b988e111ce237c4758b79175221445bb876907ee26bc5218a47146e29041c390970b2a28e461b8a0300821864167822104a10fde2bc851f02c202b40b2812b079a1c2c4708b79173623ac3b488df16ee2bc447388511752352c3b9957d261a12440c783a10ca243dca5483f7065604ac1e6818f0af206640e9923487ef296452e8a57070e425c2ca904f149e30dc502804106b7088c128434982c202b409583490d3a4ab4a339500869302b40b18d51025605841e6930d094e14ac1d08349148e28dc38588df11d62ddc3b4859507ee18e431b84310a8616ac4d7892712de063c87b904f297a0f9c1f08a1d03920d9c1ad89e687ef058c05681611aa20e8409583cd0a564c342538349148e1c2c4758769031e0fdc0958161079a4c3428f839b09de14ac1d080ad126a058451b851f10da193c9f48a1d0dae0d9c1ad43f78e1623ac3b490f70b2a237c5bb89af124e25bc21885430b56413c2ed83e686931c3c475876911be2ddc57888e71a9615e41a482dd1b4a0c5c10b80f70c7e10c42a18d5b1bfe087c70883e7142a177438043498e1e237c578818f0af20d2449a8217222e0c6c50f80f1001227a41adc52d2ae61c9ca69830886931c3c4708b7914ae165452e88eb0ed252a446f8b7718a643dc5cd88e710a22ea421885430a9232fc2d580f101ee28148278d5b15f2087c3b78eac82c702b46a8812b02c214ac1d0851f0692058c53f4349879a06ac66f834906971a74a81946725590d2628f8a3b14a20b7438788df15e257146d282170c7e18e422d847708f204e42c080d715ca54f2195c70b11be2ddc1c388e116f22e6c57888e9040639f46ce822b0c42243c2a1420387460eac56c8787106e1ef20cccb791736272c52c8ab714862dd45548b7921ee203c2ca82030332179c20483f707b210f4827419985ba0c5c07b875902a61ee40a8834a82c71c4c46f8af12a110586056812b02c237b479c41618e9a02b4095816502c60c2c1e19019254e3e3c25381610b09058e0b280ad02c61cec1ad416382ca02b40b1874121de3e520b1c1652b0202b4095870b11be1d040b1894102ca43bc0958e91230a178c41882d51c0e40043934163ab02058c4d8809882c74a4c36c83c700f62ca4994415b94ea4e2455841538ef6316c3ab870701ee415a0a3c0bb29e504c61068874815b1d34098851f0256051c056804d02ca3594a9383c302c628c419584f509f61ad45638a951572054ca20858502b62e9466c8727080a519c90c861308460794539832d087614440738fec82a72b1c5608aaf2506285a098c153157e2a4c056814702a62adc0b2812b0bd606640988a5d095a0d241d0957d0902147c994820d2b5a4abc18e8c9e8903147c5418a5d1296264c4e984d9155a285438588e117b23294475876911ce22a414890f700aa218c24091e11e75120646f8b770b5e22dc24044adaa462bb21a4c165028e054c52e8087015a1c2c47388df1152548c296873e8263054c0a38165015a06640438ab70a3e04ac6b283c30d6a13fc27a81630e1e239c47488a917a20f0c28f8c1d25f629c410b91b3065a039caaa812f0262123424394670c9106660b2812b04be54420a9c147061602b428f812b02ca15e41a48153126e25fc53c8a912a9a2a3c529870b048e238447388df11d628945ec88b11a9622a43b481e11602) (ReplayFast.packedGroup 6 0x14842dd45dd954e162c56845c79c7a16022ddc52311ad160606e83350ada47440a0457584462c8c67a45718a3e0092255ca4d13fe2b2c255844514c6324c40288291ace286a256c3052326037414e8068895711147a2449d8716121654484818b0e2a9a222c51f0079104e11787d30fae1d4c03b85ab087a150a1cdc641240a39a21c3ca37135a28721a5ca5f133228c21a4c7390e7606ea195c19503260c5a137cb6d1f91097e544957b1565089644d8264834f0d2454141658026563a0b1c6e12a95056e94983c902c504ae009800f00222352026c51f02ca04ac026802502b61b6412f8ebb044a058c29281a6844b147c01284510695069e026825f0a3e00940ad86d91d760e2c0b2852b044a116c0d3826f2af20caca00426f809a097c28f80250c82056c36c838b02ca4a4c31c812b047607a43398e130cf60f340d590a7042e069c1cc818d017609bc9d18999267909be1d08ac91496286451982cf172e244212fc5250a3e01341c5812b02ca00940ad92930db2069c1c383cd0a560e8412f86450c72085c986923b094e14b40f481e50ce61acc031829f27f20e2c67c928728664e8ca118f8704dd0e1e9498163079612aca86898884bf069c28f804d02ca00940ad86d907164a4c295812b044a337c1e6845b035624d431b87150e2e444c71e813f002a07943318b8f19f2165ca12415b8a4a147c0268025034e056c3208d950256097c1cd852d22c21b8c1c383cb10ea4b6c6e0439b84be147c026802502b619041c581a702ca089443a93dd26be050c94393a30736508c33f903287ef1fe4688439b94c22b24525943d14320b741d18def059e28cc1b4891117ca259410b8784870f190404b8b330b89097e0ad804d04be0d2e28f80250c8247a49028b350a5a55ca12fc51f009a00940ad86410a5614b49a042258a3e0e2ca1c802482b7149402681a70a3e0e2c012815b0c8a089435a873b10ea097c66582371b8210c483380e722aa4254729903d11ed097e11286b502b6069c026851f07160094943825f1bde0cae33185972879097e12f93a30cc6165c9d8425f9bde417c2cb9094844b013428f802502b619141128087034e0e2c0b2874107420f2c0d8852b0a5a18e410b9573250e4f749d18d9b00ca4c6c9fc825f2216394c7ea8e7c84bf10bc561415b834e013472b8225010e147c1c5802502ca097c35a873b0a5614b403f845b06564e8c943834902b6050c2c28491165a23142cb8da886932fa4543432b846e45bc665426f900639f2133c3ff08b5056e72b826f1cae1d94819815b1585097e0268225010e069c28f802502ca1d041d081b50a5614b422d8e3d0c7e18dcab987150e2e545c5c790bc844b1494112804d0a3e0094095873b04be191404b425f8a3e01341c5812b044a0f3439d802502ca14ac296807b010608dc77d92050e2a1c5c71e83290b0a1ebc0c09274844b013428f8025025605943a086b50dc61ddc00780130022080e32289c0834f1d0c026419994f2294451d8de921be57120b0c80f19cd0136292804c815b434451d4075861639e2026c12b02ca147c056816100ea013494986d9034e12aca8f8679158e05ec31f843108a229cc3a684ab0cf209541d08a5f0a3e2a141128199197e28c4973884d05ae0da40a1939e834f02b40b081650a3e01d4026812b0e9a058c52492931eee06c40d583a10db2297c54a930d158e129c1128203034e28c2101c0092a7a2b940c680bb01ae55c20d3c203034d08961a58aae84072f74a7441a7904e3f3450b41358d8604d203ac0750e99057e0f4823a80eb02b403a815f0d3a38aa0afc12b015a058403a81990a3e057c2c081a714a62a345128a8f0bc6473a0d3c7730256066426c82250e1623845bc8b9b11d61da446f8b7711ce22a45ee8bd911d2059409581990dbe1d041d084d90ca215e4101825f13a62ab4517952f0bc60b5c2cc81a718b9097e26c86df0e820e840cc870b11c22de4475876904062e6c5ee825f135628a4a9c86df0e820e8426c82670cf638aa133c8e116f21654475876911ce22a45ec82a5193618b430c84090826474a12fc2d71e4a52f463f94a92235080e5cd89cb156e28ac2ca90f71e4a080a112c70b11c22de45cd88df16ee239c4548bd90ee626cc52c8a5d14ae287c2ca87bf0b32316ca9a906105b644a457e86c31ee9057e0b2812b015a058403a81990dbe12ac3a083a102be19e45298a2504aa4b9c16b871106d2050c9d0419989561b7c04386790a5a03fc9be92e682bf147c05680750dbe05940b084ab0e824cdc1d0808702563894a8f867915ca095478d80ff0a5a4b9c666937d02864c0c0c0843108a215c438588e111ce237c475880f10a22ddc3b4854901ce49b49798d8702be4dac6c7415f94463ecc4f64075815a05940b0812b00ea294c0af81632afa1c2c4708bdd0332099c4068eed1449066628f8075015a0594549812b02be058c547870b11ce22a492983cb0e821ad40b0957d151a178c8e98623042e10c4196810325b615d4277839b090a4a04505415f80ea058452980ad02ca28f416e815f0e1e238446f8bdd15e2369410b81992afa099c4068a2503da439a0ccc6d90fdd057e03a8a8d02ca02b40b08a3d0e16239c6a588df15e223ac3b493cd1526294c16e897f126e4a4c36c83a11b4a16ec50590bf059e087c1b5861d2566)) (q (ReplayFast.packedGroup 6 0x1c2c46f8af10c36220c4ec816491073dec0078013002246149f88d7f110527667bd80391eee32ac0088059065a46641d0832f188244724d0c6b52295249634e8fc0911f0044009800f111e322c472488f911e07064ec804d03810c4e46f8af10446239c45486250e0a0c6418a819f0bda18ac7f28b7717520c4c07880f7134a2bf48098fdc911f00e47bb871311be2ddc0098011001e2eec9c0804d138a21f625e811c8f232e94354869d072237ca3bac6a32a75171601c8f770e1e237c5b685c5002600440078cab00b230ac3988c8911b917160098011001e16b42d38c488b731464a49420384461cbc71389030e0a481a0b0c14b037e0e9c2dc80ef02c21e42061d16d0b6e3b4a01cc87d0b8a4e04008800f0026006c932820301321afc0078011002617149c082030132324492992650b5a1cb44818ceb1922494c7ba861b0b5a17149c08011001e004c00d8859104600bc65580590e5a3d844818901120a226c4348bc31a96151c3ba8625162e23745a38e070072224c78890610f7e20d4054832915fa3dec1998c5b03fe2064061911c80730044009800f007e00e432384d10ad2321c4724775a702324492980110026003c01f8039104600bc65580590bc617bc273864709a215bc2b4911d11ca335c3ba88dd168e381a2e2cc9124a6004400780130036171404c887d1de6499243ec011001e004c02689a121691716008800f0026223c008800f0026006c01f85c511263244929887d124a499402689c50b461a6243ec0110026003c43e88e5223a327c4929264993f0044009800f007e171464f8e071126006c02c893519a604ac7c78b731105249664892530b5a2492669c2d500260044007803f0b8a224c00d8059126a40840954c9f9922004c008800f007232ac8529124924b0044009800f003624943968011001e004c7de801a90fb0044007801300363244929858710fa013493285ad124a3ef43964c918022004c0078525138a14742c388e4991701348e24c87804a4712638c80510520f9a5ddc08300fe0204212803b1776019403386a70cde350430b864701323dec1088f771afe220c38988df15e24fc439388dd05f646625ddc08300fe0204212851d24a6006c01f88590072208c1698bbb091215a42b586431eee447404c86d71ef62714257871311ce237c4548b77025a36d42da844101d603bc4ae8b0102561a7430b8cd927553186031826d227d31360098011001e2fc45c98c49a232494a621cc6d1b863e9c1f44c399aee2f0c7bf8fdf15b530de07b8b170c5618a43618f08983b460453082dd1495086e16781ff075e30ac16a8cf112062f9410d889b0ff21f141bd837d201a0bd42f3900e84af29dc2988257007a161c5344c1b8d0640225edc40d0a222f6c1324be9866a345477281ab25d12eb628886991e2621546bb8769118e359c395914a972f114c67e87eb09ea4d425c7cebb171b41ac31d4b838c1e560a5aeca5312fa20147184b57949a2a644ff8ce514c52cf64e1804d13bd2cb62d685a3149a013451f4b298b0e2c9e28e8a3a9647290c52686bf243d2bfe45b8e4892733aec22b8f990c8224e40f28c2095f3147454c4af5a24627ca56bce8d0ce1278611b89d193a20c924eacc910249272ea2493832339232e2958875046e22fa057c975015e232a4e0c5ad1bce30ba4dac9fd1432292c5528a75152e0724891804301e240e2224c04303921eac4028d77024640a42378f13089203a41f68e8a9363006445f49a986c60d7c0d8913493133d14881939c92fb39f49b1831a928b312c5454941875e28fa48bd1031cf913ae41c88410f0601542758288922330ac1d790b31205243e2d38a3e91b7169c54e48d98ada14f246bc68f24212356231825f15662b2c44d8a8910d2277c4cf895711aa3cc459e868f0d221664711853491ab07fc50d48d386ce21a444d853505de32dc79848d1820e4c0245bc84b16ee12f2436c20f00d1218e6728a4c90bb079445f484983fe1a3483a46198ff22a2462682d70c32298a121cb3b0df6463414282432575207640e8a7c906f256c2eb481f8b0e2a1a40ec587153511e623c8e3c90332f7441a906105f20b6c57e837d18b51f3e2f98834834b06943f947bd8af234ca0d2c1a5157e0ccc2d185f70f5e1d0c56587cf12062f0c3de87a30fdf427c06d8009084214f23e7c7311cba1cb41d08a5d0d6a36ac70c838d122d069650a87ef17b217943e786010fde1ebc5d0833317b2485456487430b1a17940f681fd0606069425b80088fdf1fbc56588158e861fce2c58ac88fdf240443985a30e620e846918baa8f9f17dc3288e570d0e1a242f287af0e8616340d247cda19e0c0a0d2cacb0662168c4a5899313a6194462d877b034a37bc3de8bc31206472a0d2cacb0b46252c4c989d318ea4ddc9658ab71206242410b821d044233ac192832919a63dd41d080e70f061d5c0e1814903491ef61988e3d1b6a039c5d5813f2a2e4ba23d7c56d0f47161c541478b881a2f645bc8f310f0b324429a477791fa34f23b9ca89271a4052258d38309611d960bd920a8eb306dc2e8473f8a6a2a22383c44d08321222337c069174a37322ebc66f150d17462e8804d0bad1bae5638ab916022b0236bc04d0e951b2e5508db515251b264ad866f8b0e2a92331c2c3074a3ff2316c6430c21186601e84808b77) (ReplayFast.packedGroup 6 0x452a297c01908063fca28dc02506620c1c28d80b31b6614ba337c6470cdd3656320927a89fb13f4604c1b7001d27763088613275624f42ddc3fb09f619ca1a8c6511566147c2dd8c0913ba0d4456849dd8a3e16ec4ee8c0984ea18446c383fb232927761bf867b1c262b2c56f88fb0ed227741d08ddf030a4c2a443c123024a028406743f9a40a18ec45f83f9257d007644382f5003a0be416d837d215d20660ff85e317b22f746868603110e131c204881880270ccc772909b1812004a27fc0151996458427f86ec89bb1b0426e86f89b1f27e45238a9301e2216204cc08701312c5658a8cf49b1b0b748468e7c9b0f19cc27d86769b0b1b6c717409d813a0224139835f057e35ee29385251af319cc33c84cf095d027604e8303060a433c6bc8362813b0cc404e82751ad902761af836307aa06c404e800f0b961b7c38c855b09ee19e26bcc51d2b0935b6294852700fd356e10b8ce09897150c2a485a3189535461df91429a8f15b419a80db027934fe463914a9a47348c698c33125ed348e54c805916ae12ac73f4d1f804a12021eac36306be06c41ea4d1d8d7e2532685c903240133ce3f88db499bf0f1c1e2800e99bb17340074cd9866256b466a9199182a153c0884cd58662466404281b5047a419a669c27506c532ae2f68834993f549452f4c91811a04440d4818c991708d473386389913184c308820f084e01a2643c9ff0d7227da626c7250611312614e82128f9b1b643e689349193022436d91dc8cd7133c746866a8d670a7435946ff91921bfa612d179127d305e31c92050dd92eee2968bb98a5601fa5b5c587147d020e35c8ac681032a6c54f8cdb154101fe03f80830102003a335c66b0c6d276629e85778a3a15da4bcc4cb0ce1256650e8a01044636b2494ca591486324c4fa48e593de282c5338a7900162a323f9c7f31541237638e922f1ced22f652982dd1479224e1978ee4911f1ad4714488383ca08ea42cd159169645b2411c5b7184a45623e6c17b0cf11e9607683ad062d1b46526894d147917165d4885119c22dac23645418796003a274d47f1505139e546925914ad11ee0b581cf0319026604483d480b3016429480988257019c8e34099813204aa222ca91241e282a21acbb91109090e1988304825704ac54582430527161c53c40998132090e291805881330e3402c809901660c1204cc1650e8601640958243066202641d080b91765090e55385230b0e2a22095c7430889026604c89f1138228fa04cd15912121da42c389ed1506359c504405982ca0e3404c829300b20c0c1829585025501661498099071635fc33d874302ca0e34173833100561c5c38c805906124fe405d958502da2f2c1b1917f06c219b413a823b074218e421a852707fa424c95b824313ea2a3c4e08a42848739fca328903120a226c3d58d771786352ca7d8001137a3af49e189290b2a1afc1214059871a0a74867821323420d8c4d48059003206c40328bcb07aa19e404484ae85270e3423d83050e320a4a23dcd7f0d521a741c68099071619ec3a181652b0a0d8c1b0944d04aa0e8400c8d43041a07a438b8b350a5e2d1423c847b15962b1450d8caf26aa55649e9447ba6ee1cbc48089051162352c9aa935726b911e654e858714fd0a4e0b2838d009635fc34e8099071619ec3a1830518660cc438b820d0c1e10d429384011cfe2e3c2458fc512b24ddc45e847b259e240c5e18ceb2732313ca2140999afe0e3404c8ba50d4e03742568c330e32183c29e4099852635fc1c6847909ce13a42a0809900d21abc06e8cd48133059426a84d30a3e012c7a480988a8335fc33d874302ca150428e851f1cfe148404c8717182a22fc4ac8f85258e3f149bb8d0b249645ea2a0cae50d46037421544e9871a0ad40f48e15123a037457244e7871a1c643e644799afe1d0c1c691a106c606c423c83050a3e44da241c9f5156e3324536447986c606c4198802b0e2e1c644d483d525420224a2385210a3a147c31c91a3226e2bdc29e42939afe018c14b851f00b107061fe861082cb0e3419a830501ae42741c580d100b20c0c0f382930e86059423c8085038209e223cc16722fe0f541b044358106020403f803880b30e3402c41c195ca35fa0b2c38d066a0c1406b8303213a0e2c06881c102ca433a0e0c38d23420d8c1e0816682cb0e3419a830501ae120a095d0cf06c502661c68303060a25e486780dd00b3480c8d0403f9cee1342017c8bf080218ea00dcd1d1fce3c4a009d1bd0ace2fa408384790ab500466fd8a7c801f003c0088013007e3dec01380990036016427393b524d61ad43219381005e239c03dcd4b229501667bd80110026003c01f8027013201642e29265126a04ac00d867d00723ddc38888e71a961d4435a807a805f00e43878f76804f004c008800f1956016401788dd191200e47bb802724ca1c4c46f8b6d189900be01c8f771ef6009c932871311d61da446f8af116da239c45480110026003c01f8859104600bc6558223075e40a418d90e30e0a0b8461581650e5e18a42d0854103421b4c9298ad90efa156c3a987a5086a03f49c0855d11ca3ff41648f0482cb305c36884e90c55009e01c8f770e2223840e080130022003c44788930bc6059470380271069059601c8f771ef61c2c4738d4b110619ec800812b27a60592441c0391eee)))) (q (q (q (ReplayFast.packedGroup 6 0xa7e04d851f004a038411a80190c824d0414f804d26a210c401e85a10ba239140d68157284e13fc0c6839b13122d5c0cc80bb2ae61cc430a8f0712050a7e00c851f004a190402681850e4a16143098e4503ca509c1cd42358c8221d2070c04d0a3e00f4a0d80e1022701945e594a281c32ee428f80e100960094292923300d2044c39383050612135426987170e32079424789b08227147c070809b0a3e009400c804d007a48cc03481131a061914a6a81cb8a32398c04388988227147c012804d007a149469889891a46072c089808703722262089d3510dda10c431c8c27042e044a0e5c04d010a391444c4113947a3cb46c68a528137147c012804d039612c403284cd1b2a013428f8025039612c424f84a300fe4d44218829f0e4e00f46db85250b0615fc0328367092234c41e78113001e4aac11a809b1a461ad4608939b120624044848bc311621da475e862f1b5d072e026851f004a00f4320941b03960a7c38b851f004a1904322872706ce013401e94a3072a128c24f80e100fe0c1c29281e525ee116c31f86b51a463044481890917861da475e942d0cfa36ba0e5c29f0e2e147c01286410c8a1c9c1b3804d092200f45f394a3072a128c24f80e100fe0c1c29281e525ee116c31f89890d6a348c6088903120a24245e18d4b0ed23af4a4081cb28590a7e28f8025009a133c25886410d5e0a7c38b8d7517cf147c026803d283512c65f394490961115e22b863697cf13ec3769563010a2f9a180c18b05360c041cb4beb8bc2348466b4b99859e19f47668d3a95c320143e285eb2abe296a2e4c8d10a3a149429485271ada1d0c2e48ae1151229ec5118a7f14760b546854ae19ada149c29485250a3a23443a185c9090a161c5138a9d141a4cac51f48d3857609022e4c7490b9212143208b352ae6355c35a88d31f6e190459a95731aae1ad45708587141a2504716914a95c3190459a81ed1442281c51c82d5059e0ebc5f28fe106ce2b8452748d39506299453d8a091476452c47e92008b9312144698a8314ca29ec5118a09147629f490082d503fe0b3c1d7890517ca4c9c80a8d4b06ce09d45c589a90b91234e2428587103a2a845348a27141a28fc4a0840d05aa07fc1678be506ce234c39388c71e01234612b8e3d11a1080e30d8a01146a3d741d7820295c3190459a957303ce26a46ab48d18ace1474294833311a1212616a83af17c90bae570837f109223da12bc51d0a4a095c160ca270533161c51142578c16147429282570a4a147414c883684af095c9f0881d058227b47478a090d322a0a160c58713e2002c50642998c1614742938eb105322cd438a82ea8533147430582570a4a07b42428fd1058227b4815829914110b062ab85870d7227c45068299a2965694569409b858207ac14c809a876f35b41db8d7a96531b7c370800e8ec74c1c22c8ccc8c17149428e8db08aaf3ab454042eb9d6219046b6851d1bd62fac33d852508f2182c2ab8431165212147f0871726ee19ec1938725074231bc17594808c172fac3538ba50a2e14942938eb10966182c33d86410dce35b428e8deb0e2e1c9423c8b29090a3f849bb8c6f1ada5204ab58e912666140c2d0855517321d8a637c8c316da518c1d08e6f1cd92ca612b8479090a4ddc7698b290a221be44618b6d18de393a769caa10b4e50d25f5cd6d0a3a37ac28e85250c823ac423c825717d63b3e76789ec97d72fac7e8425784ae29925f5c1c9195e144400d8a0d14362fac509401b8a220b3c8a588c70fba35dc00d4ecf8b0e27c2758c69d1d62190428e80251d9e1d0c6b685270a523b4c9a78c6b127a361c33984af0dde019404282bf02ce4c2caae4ed39ada1a7449291950e3636dc7ca4ecf8a3a3ac438b8d431ad93ac628e8eaf8d3a18444068dd7269e01647df4ead8b0e2a7a74dc58715393a460aa8e1b06c206d42ad4e6d94aa161c52846dd892a39b215bca9313de1a645054267856e3e8c13386dc9abf10ec6af8c4e9c830c9c1928e41002a08f26d1c3a31b19342e51d8d0b1b453a3e2d38a7a9d172a3c3b18a909d13281c5058c4f1421218e531886313fd23964728a249d0f281416b8a009d030ea452a4e799426281c9718a0a9ca733e47938a368213298c16b8a348077042401d4e4f948a480454f4e33951e16dc54e4e318ac6191422987490e721c742ad92712486041419b4e2f859e52124c0c67d0ea223144588b2f04aa231c5e4870b119e1da44618b6d250628c450f920f07420ebc50e82cf06be0d9c64b8c85144a27944c08ee49c57297452b8a4f175a2812714c3a5074e0dac9284b8d971a18da712c3a9198a3b447fe4e2382c635b49c94e198ac6114c025810e9c2347048a54e07944a3a1c2d6804d146937ee7478c969be736ac6b6410f807e13442ad8087021d33f62b1864719fa114c7cc84f509a137b600c959e9bd71c5c6a14b29965228fa0e0c101038201fa6f3d3ab27060fea5c7c431237a2a4c19a95ad0e8601649648ebb0c760af46eb9351010e0f4c5d58b8e9a1720146854dcd81ae37326eec2cf0ae93736197830481a7034c03f46a98d52570a6e4c453025a29e26d8c743106d36b68a58a649b53472464b4da581ce030a6d1ca3b2876438a5f5c5a717d521b643683029b3b1c1c22682d309ea3aea6cdc5a319c9365e7df838b095e13eca2c47778eee) (ReplayFast.packedGroup 6 0x5294527460f8eca20da279c805178650bc9e689290876312a169c5c70d422d5c489869f0d3a0b4c27993370c1e1ebe2b488368c1f012c8d185738a3a20da279c69f16ae1a8427982d30b8e012c2b987191cee1c6439c91a30b9a0eda2b9c5c700961a845ab924d0e821c64370866d23462e0c12081eb1ad913ce2e3804b0d422d5c34f918f0e3a56b43078d6d0eca15cc16984890802118473087ae85a70b4c27987afa66e49323b2c5230f5d171e4898e130d3a55e42e388368d432d5c350869f066251c4ad68cd5233202dc66c807f1262100c60583c90eca388a605c27700721b7c33c45b78b6e48225f3cab714b22a7450889f5173b0b3c7124b8f8b4e28325abc69d0e912cee6c78aa093233f8451b49138d3a127a432c51f0715210e29f85a310ca302a3e6c9550f991fd617a8535209a3daa286c843088d135e353842709ad00f601e87f50a19042e08383331c7a042c5f4930090cb013455041a99c7a351c19a856d1a3206a465047f58fea1fde28e8a928feb2054080803d0a462b2c55b853f14e2302c28f8aa1097a30a49678bc30752240c52e845d0f5f148403f441b81b64cd20d2cef708362bdc3384101820206943cfc04d0ed7162c55041a5a00e04020b2c89307861d22080c03d159206945498a15020228bc8de81650e8629740098acb148e0b743b585a10b4e55f4550410195921d0c56581a515262854173856f007a15c455085a70f3e0b545238107066621e4080851d064e0ca49808aad0742085c02081ff173a1cc23cfcac90e862b2c01e85711542169c0d28a93142a2adc3b58107066621e41938aad0742178c41a932c8ed72b2c55b8a47268651946778b0a898f3b8c3fb8f5e834b2b2401e81a5145e131c286c0251fa1069629f856f007a2adcabc8165155a29743a185e31596302c72e89010fde0094a8981a51541131e173853f007a14c43cf8aad0a1a0ccc3a18a151596302c0ff93d50202131c3a18acb156e148403f87af04ea19ec3928b3b06be1dac44b4101802a04048cc47af80fe09d46c386730dde515c7d044c783fe2b2c2318ab71326252c55f9377259631d4762821d12060b6c44d8ceb1676244c7ba84c7000e5222286ca4705aa00f455b853f0f3e2ab42f1874315964d0c2868cba8f3f00f455b88790e86285452393431596302c11194110e611b2e6a0842501f73acc5d2403d81f62f9c2b6853116ae00f44328b7718762ab43fa8a47066625b471e8c8b01ce147c36540fb96ae2054605803d10ca2db45658a831cba31bc52e403d932220545ab8c0b1a061c5401e8aad0e922f9c5178def102a2b2c5ab8a9302ca29746eb83a91cba026c613890315422e3c5e180e722d900f6681871516ae26445f38a83102a302c5178def14e22b2c54981171326252c20687af0a6a2a842cc9287007a026c52e83a91cba309c4818431178618dc31d8f531ee21b6c06589cd0f2e063c3cf90cd00ae03ea681c99117ce2a0c5178def14e20cd41b98aad1c7a103429a9287017642e4680c39506092f9e51783351bde2d5c549856d0a3e0dcc71e8aa1155a0694892499185ce26445568c3b1fa220545f38aca987720545658b570ada0dcc1998a4705aa2a4c61d8217228e438a61dc6411aae18ec35a84312729264640a8acb16ae2a4c61d8a830ada1fd4523833312da38f464580e7020214844c88cbb8a3e2a824c8cdb501862f0c35a890313222fc411b8d5899170c9c09f813d2a2e03640e647f596ae20545418c0b142a07fc5658a93022e264c4a582d523121fd41be851f1542480428689111206179c2f480f70ff22bf476082f48feb07fc6888d010fe931be01e8fb6987714c417388151596161c5508be7807a4f525edc09b1f6d2ee616a81ff19752056026881515412eb64b48a1496bb19145f687431c61223e3228453111e2fb25abc51d165b2a0c2928fb691330ccc0838c3b1ad921d6322877388a6332c6b645859082163402a4583875e28d22bfc9e513822892296cb2d147912c604d849f809a1d221cdc1c913f108967c58a2c8263299c5468a9125ca2a4a04dc51f01360e6c098852506660094026803d0a5614b403f823706520c94081930508b634d49da41318a4a04c20ccceb9143504c6026809b0736147c012803d131212c409886410332127c7f0419994b629745028a4f0d723ef48954131931204c452d8a5d14ae483c502413182622ab47f8819914d504c63b989890b0608d4098857f120608945094583957e291c60585e500ad15fe11a8131120a24246a58769059e1ddc8e08b8a8963013404d839b0a3e00f45628acb14c6293416e84b11566097c94e44b1809a128e01e933b004a190424fcded10e90e6e28f8025009a00f46f7896d066626242928fe1140a4cec9ea93c9046a1ae44828909059e352c3b483d8853f27a451b89c114a508d6895939083331ddc5074157881a2eb2098ca6b14de483c50340e195122b140708aca813714b404d40e193fe29dc5598bdb1435026e28f8025009a00f4070864101362e94a5a87270c2604c46db409b8a3e009407086410136013401e82350032055c0dc92050b0a085c11b95730a4a060c0c2898906124cec7f08b5d146d055e292804d0a3e026c0708025046a19049a88431007a506414f935f02ae003c1348c8b1b8208344c481991fc2553c72992ff13d1)) (q (ReplayFast.packedGroup 6 0xbdc46b440b94aa102c5308531094e19ec295842d0395129e2058a6114aa293c52b8f3103da14ac298842d009a298c5278a57081a072c57287250612035c71589e885ef293c52b840d143e0bdc33d8f0b14090bde50f8a4f14ae103449589730e4e0d9c99886030e0a43340608b7d05ed072ea518fd700ca129c0e54d478d2207f47984d43809a29543a1858b14c134e62b1804b0c8a114c60a810e9a47488c10687649a431a441bd820120e5342e36394949a0716b4674c51d14a533663eb822e99771a4434786f318da05dc3bc4cad859e31b40bb861d0f06235c6c04c899c263222650c6050be61982648c2370ec931be2f18d5e986f14445644bcd806634e2113d497044d2cd607c8c368217226408543218bc60c82364c5310d91257e16a8bcc922f1ca4a3245238eca148a279c53f09e513762f184dc9147178c45148cb938239aa3e6c30b122d153e0d9929a8a531b643e6447b8a4a232a112c15d195905a628f92f682cf1b6433840d5809a3a6203fc0d500fd05660ac807e82bb057403f40d181a201fa05cc0b900fd02ce059807e816302c403f40b7816e01fa04fc09f00fd005e00b8166802b00540b441a7802a059a0b5c01502d5044600a8110827728444fa8a6d15a62ada090ca7f14a213a40d340e58a3a14a46b6852702420ca4193957f2ae64c1c94480e5215604dc71e8be9166904de22785650ab503966b68121065207a4193930708f6153c1e58529009a0f0c0b583a1046e14744af80e5039a089409b813b0aca38f2112c04d044a31bc5518587150931be0268c6f0e1e17ac46f88eb10621da47438e6d1eb24bca5d7c58b1465089654089f7044a296a2a7ce131b0d11ee0908327079614a402683c3065235b4abf9289260e149cab9851d0a9e0c0c4af8b35089e156c2b280e308f5153e09083291ada55fc9448327260e0f0c1d085290a4e55cc0f48237042e14741b3818b060e1e242a7895f150a28c452f8baf166b48a459a4baf889e156c7c5856513f5257e68b88d08a9f153c60c8a2b140228bc51692fb29863b2a2a7c54f05ae257c55b9231157d257e2a7895f22ca28424afc70d11ce23ac454876916023f3450947899852361a2a7ca0522ca2972090cd6d0a5201340868121078646cc0f491cd1be90486648854f1ada14740838d4312be17dc090851d14a201342c38a5482430434294804d02d6041c2aa80e71ada074c28e852719421d04192938f0d6a490c36f8217024228ac5168baf0e1504860268cbb18de0b5c386923111c223a44c78a9f1502284c4a38cab0f12031c9df81210b1e3a7a65dc9e513ea091c4fb4ca19ada074c28e83a107924954650804d1d9d32860268ca11f1a161c5134ca194460da416b897b126629fc541870d239e2c6447088eb0bda02f45ee876915fa362c7658c7f222132462a78d6d0a3a041c6a1895f150a01347dd495f92be23421dbd30507a60afc1db4c6f94562ae453f89f523f64d9452c45cd8ab617342e583b6987723f463e4c29822a1a743a64163811202142e881629843168c4f84b83954a168c54b4b6f8b4614442f0858b03110d461a8933a9263289c0ce8a5491f31cb472e934c91b300f44fc4609941a4c9454e45838b06287208ac69d022a1d222e3c089010a1b841db453b83560632291cc2107fa3ba21ccc07f016e1c648cc41158d3a244c08a883685a70b3c6e78b8a831307244fe41158a3a045416989131c261a7433d8189073215b429185210a6e01fc29d871500fe0b4c4898e130d3e1a7433d861511de079c49885c68a7723bc3f988f90b8d0e6634e811503120b4c4898e130cf6148c290807f11b2182429d871d066623bc3f985c711f20e644ccc3c31b550e661cc8c9113320f2c23d49998e820cb491b84f907f52366709899901b223624ccc5210a4604540c482d31226384c34e867b16de1484291807f11de171c3f988f9133204445c183c307424fb439188f711f62f0c3b492f91852168c5068d6713e130a62c58c0b989e29a25c1c717064d266604283cb0e821c5c72048f982da1ad437086df260e00e40c78b8327da26646e888f91ba60254288850f0a16008c4bb904e970705549854b6f80fe0b4c4898e130d3e1a7433d861511de07b40f281e70b8e24c435a86e10dbe1cec01c832d25464fb447c8999945e289c5158a0113ca2bfc51048f98e4623dc47c87f91a96362cab549318cf212bc04384f9039e35941cc816b031a02ec2c58a27133229522e3cac915762a9450c8a7515fe27f20c4c8790c8e06062b484250096424a08ac2d31c2604544b08569084a3acc19b41158a3a244c34e88ef0d3a384c48982d31262036471e81810b8e4a7c08a83990319045694f85230a4201fc08a81b52615060634e8e1312260b4c498856d007a036433d81bd0312060429e841f0a4601fc6698ce922d64fb439188f711f223ec4028bc31a961da4a1793db097a14446c08a0c926319ec4779239126214b491c86a10b46283454e8c7913e124c688a84f310e621dc5d08d4b15be38bc50046a18b1629a22e3c0d90ada04e2279d5c72796151c62780f113d50b4e5ab89130d3e1a7435082d3071213cc307820d1a9a36ac987824089e71b8436f866d00720f1c1af42d385a61c5ca3842d38b8e1a844898e130d3a19ec169860f041a37b475b851d06ce2dbc27990c09253) (ReplayFast.packedGroup 6 0xb045188a01009a160c50e822313ca1c3446f8af1063603c48014203851e162c513804d04050a3e4f282c1146211241478a33143a1c3431e8a250a3a1644511463d91be2ddc891428f88920b0451889e5143a0a3c51280f111390a3e38f8449058228c44f28a1d140226ac491896b145e0b3c31e8c410e1e0eb41d583a311ce23ac6a58ba90ed232140a0828f0b1a205c7b984c91b010a3e2298551051e0a2c10b8751126a1ad45168f9919b628a20a0c9e5145e26ac4918a211c5e13242c681408c7b0b045188449143a28d45c3920088930b045188a01144e3fe4224880b11d61c42224ca1d13ca03c4518804d146a2dc435a85831356248c4b591df20520c6c38282e1042e0ac438688e111be23ac5ec8b6d16ee2ef43b48dbf0a922b643c184310ea618f41f690551442190c5178a29059e17fc0bb88d685830cdc1608e2d144a3fdc19b82c1143a28047168e31146a38ac4f28a2f0d8a33fc510861b124625ac90085110892240a716ca1d13ca33fc5108e2d009a289c51785a3039239062888bea9c5b279450e89c1146933fe32289710e3a288c2b18a25138233fc51a42c19c5a00941604e2d9402287451583371c5a28a45179415146a38c60268743175e289a716ca2b13ca25845108c791a312dc6394858316e138ae4f287290b06280451792d70e5d388e39482029bd72b445598acb05d6286a101ca2b04062872409c6c310252c565258abb1432178c58a93f09bab0afc9b74db78f8a367c46384051baa1bf26cad27f283d2f4e4ba90ab01662f4c8cb4d8f842e355a6c5c9f1018e29ea6bacb491cb535664968765232a09d477d9457001e4a8c6e04d4f8ea223f647e894c9a870134698c58b147d346628e8a24997329ac5038cb91441345631482b10c453376197909c8b97172c66e4d09a35e237a44ec89d0e21340e6778c3499ef0e2c5a2cfe1024d1f3e16f87ce8d0b1a2c34291ba8b03036c2b685812171005e00b81af034d005e05a81af002d16f62de922a943f17ec8704973866625b2365c5c5111516fe3208569084a122c24784511b1916c60f68f468b3f15b436544a79bde06a20e6c33112e215b406d8e3d027a160468c8103039911963b282f7866208dc1928b47027f06d4088412794ba049c5288d4314c60bdc09f85891ae90bde0938a510b1a35d209fc729024e294409f8a4f0e920bdc50289e90392167c3228971125625cc167804b0a3a294c2d689c1146e0cc450f83e508ca14142f0870111121ad45e1903e88cb167c28e8a530b5a15a4322848d08621d942a18237178618e44818d0887cb0b3c0e488cd119e22343b485e1190a359c1bd8cf685ef167c0938a5112e21ca46f78333140a287c67c8a3713120b3c17b83e50a161b146a78c0487cb049c50282cf0e3e24ac4d9897307ca0f9c1f085db06f61d5456c821f19e10f964148825100a2db48719201043e129a17bc59f18da20a440290e32262085c5a28a52827f049c528851105ee04fc232856d07ca30fc2cf8463219614445028d810cf61b1c35a892b136625cc4388ad914ae1d5432083731aae184c13e833509d7079410843e58b3e049c5288465027e14445028d810cf60b3c2b682f70e5224ac4d98973110a22445b687690b620ccc1b9874914ae21c439383b303860d9c1f24465827e049c17b89e90a22118c49589b312e628148658d8100861b1c0a0889110aa30fc237887109d610520a0c043059e07243d887e30ed204945698c8523ce0bbc3908816827f049c52882f70a2224ac4d98973118e230c466889b0fba1fe45e18b6d111a30fc827813f13d2072468185e0827f118c0938a510b3e15b45028e3d0b620ccc44c8d0306e6294c2f08a57037a34640a0813f143e4cc405d80e704a64694232854a8b63049c5288a37240235d217bc4630d8a432c46188cd111a1b142d88b6d201628dc2cf85bf1ede294c0e4889913d1049e2cf892b136625cc29885870b2a16642cb93a314aa013404d8a5d14c6049c5278511053e295c17b889f17b222344628c3f10e21b148654c3f8b664392438c511209e21bc38186c70f06235a14fc6411bad049e2cf804d14c6297449589b312e6049c52b852514a616b414f8def12da287c5028333043628da14fc04d14c6167c2928a530b5a191452e853113d20a7c5028d31143e407c0738bbb1996370421883a10a8621c46b341278b3e191404d8a5d1f2a049c8028367143e07b42cf8645009a298c50282cf109228dc43c89e92aee30fc41445c580862ea42e28ed515a5167e2cf8d588217159c0854ce98c8e2ffa2cfcd430b3d20260de8d148b3f33a4404859f14c533a64048a591b1633a42b48961084a191c01584f1891e122c2788d8da88e2ffa674ca05146e293c0d489e918f233a26c5ca59140a297451b8a1f1a864cac53148099a8635644048d758a3e2952404ca5714ba296453185a70d7e1cb44818ceb120a352c2c68f111786356449589b312e62814ab582cf293e3f9428e86910e02294c7b9877b1b6a3dd44044d59804a39b26a6d3ab0be92df62b6871c90ff293c25e8a528b3f147c52a8a5914ba281416786bf0b3e24146a587012196141432388790ad21094ac1459f8b4e23e2253c78310fe167a205c4ed05521e0a17bca61149e295c49589b30816287c2538f310402165417b912c894f295c49589b30b32))) (q (q (ReplayFast.packedGroup 6 0x27fc2c08f5b0e922e6404d8ab31cfe3aec1fc84311dce3a542a1438782320b3c07080c5153214440e4804301e20e1c091809b0f5a2b446a5934917150e1e54c8e7f17d507be062874901361212070c2b7017e1ad407086370a9a1c72070c60b0e9207bc15b8119018a02fc35a8bed0e8627fc1c3851d01c10e1e7cc8ebb143618e453b8431042e010c28882d388de0b265aa8ce083df0adc35a81190fd60cd42e487490d6a0adc3f58335059202fc08c81ef14ea28cc50c8b99156218e428e893883df0b2408c867f009a0cd435a82b70fd622640f7812727da0b4c543867f059e36541f08d5d1c5d07be35a81ef056d0b4e09383a314060e1c1698a3885930314562804d0e861fca15bc119018a32bc15b8743170d0ade08c80c517790966a0f8e5e83df2c4405f8d6d0c6e18e422c83d68233031440a8aca818b0adc46c8119148e03144e08a92818b0adc34b8ac90136031428e846c82330adc46c87290d2e2b2404d80c526ee12c40f78f5b06162afc36686cf13a6252c4c9861b0b1a162412c889d0b7a316c03b837b0fae285416481fb190a20a43ee87f917860be428e8a9322da04647704259856e240c5e1889b0e521a5c56484b1013603142c4858d03de3d6c3fb82b70d2e2b2404d80c5157e1b3436788d913a6252c4c993770e521ad470685c108621e0c75d8c5b13723fc20f7c2b70d2e2b2404d80c5017e12c42d38abf0d9a1b3c46c89d31296264c02c8c15024e157c2b483a9198a2a4c8128903121216342c488591786163c07380eb1fbe1e0c56c8b470ea6316c50a82170be6096417181ef0f2912c615b869709622b2234bc729200d163e5758b4b0b810ade61180bf0d72026c25893770e52163c64382b70616555c06285a7139e251c4c786c50d8e186c509804b059e1a5c28e8569152230547ad85bf1fe21e144148889120632142f0858d15d63e9a3c2c1ff0fba2f0c834824b1f2e2d7a34bc6b914261ca46439377204a416479786cb1db10ade7278b2b12121da415b458f813603143949377017e12c42d386c50d8e1ae435a8b7d06660cd45098a451eb6163c16a8f2f1b1e33c2258c09b018a11b62c3902a856f359c50940bf8d2e4ddc3c286b911b219148128729007a02fc258809b018a19047f885a708da291c4e0851d056d11b634b87850d7223640e493770c8a4094258809b018a285402189d31296264c36686cf017e14c45ed8a93180e03bc3c1879717c61f845d487dd17a220ac236858d0b123214443837b18b52f8e34b87850d9e1ae44c986cd13a62364258809b018a4ddc50a8645204a010c0e48c0701de01dc3eb80eb01ce0c2c2d38729129619047f8861b1dc211b461c81f320d2093c5f18f5a88db240c2364c07a07245b25edc51d017d1e1634b8abf0d8a1b1c9bb8a13017e12c404d80c50c8a1ca43208ff11c7a38ac2c0856d1eb61474548858f06663244645832501ce0e8442c458f83fe0b3c4e78947131e393c5228b2b120a24244248d4b0ed20dec656446d859222742c68eea818b2a8435c8a9e817f1a5c81580bf1b7e2f6c06289f688932f645bc87850c05031634b872926ee19047f8864514de10345098abf0e0a12c400580431eb6016409382dd148a0cc4603836726fe0b3c1f08829104e35dc3c586f108e102fe34b902b0e524ddc3208ff10c8a12c404d8dbf17b62afc4c78947139e2a7c5098a6f13ee10342248bd916f220d46a385350bce17a405f8757018a163c3bd44498d2e4ddc509864514de36fc4fb80430e5219047f8840d157e1f6c426847108da10c42244bdb8d2e40ac25886b917b538ae54f85a720b136fe2588697013600f435c8eac8d2b23645508a93145e291c34a91228d2f1a5c3a184b09b6729c455b8d5f1525360e5548aab0d6e2ab2676c36917c91a5e5628acb195e19047f8864514ee286c71e84b101362a9c2c38a890d2e27fc57c8cb98b4632e234bc5810d2d32e6565869914351a5e5cc8a34896312c434b4c838b463ec47e346978d2e1fce72f8ac28d2f33b43208e5719061fcc34b8d831b6632e42c58a9b1732289a6d9cab114ea2e64519469799da190464186bd0d2e360e50c8a878b16283234bce571c7a1a5c4a989db154a2ac453a85870a22360454388c7119e16043ee8d770ed24fac4fe8ad31ace07f42c6858920c649f234bc2e71c7a256c2c5859d0b36165c2c089c3127629a454d89f10a2236040e48043118e23143d58ba10d2e3a944434581866a1602676d377170e33b45deccaf009a2ef435b8e5e995f32bc55e4d1982ea245267fca6d0d6e29ba641cc830c8a33b69bb8acb0f3e2e1a641c645170e4ddc6418ac5009a397a641c645170e4ddc35b8abd009a2ef62c58a9c82cb05946d94b8795762b2435b8ac296e3041c772919904ea515c09b926309f219e2583c6410c21256635c862e913b16f43c1910f20911bd60668003190518f668e8ced17e9164621286470ad213c22c1c63f065a1b8c2a044498d6a1bd4749863e8627107c30b42c18d221802147cd831405080e03386a7160d05062248a27040628cc50082c114620a3c515804b13ca287418986b50b0e288c38888e711be23ac6a58af116ee4fc48918a25183205042c1855d14521924087843112b10c4e14c8a1d1356248c4b5870d062634622c1cc290ce624f4635880d084a1932224c28f1456) (ReplayFast.packedGroup 6 0x97e5598acb03973e4c34c4199839629340cc81a914361b3c53b8a9915960464288825f157a088c21d8351156604541fb86170bea101473f8b4e87ef286c16781ed127a092c33987dd0d6a34fa1a8c2230bc63e4c6af425f82322b2c0e58199035228d450d856d14ee0d442fb81ff1bd63f84093876504ea097c9378eb3227d097e52686b51352452c1b383f7118d066654486cf0396293408b8a771532286c4ef89571596046407087490f2a2acc12f8587154e0e2c093898926760b9c2ca85990f0a2f645bc8d470e7e1dec3cd80cb01421d9c40388051a9620a470881988f0b29dc50d89df12ae267c4018827109a23143e68cbf0332452c10f84371975072e3c28a891a3e29dc3c28acb0a2204641998a1b200e2b443ca848507161e2c33d852b085a072a3c5cab31512360446388c511aa1e2c51a41cb83964cea3cac6411d5d1e1671e858107ae29dc3678a9914362b2c08c87490a220b3c3c28abd0c9630a421d851f154e39fc25e90a910ee1ad4428867308d624f42028c6a8f0b046471e856d06661b3c3b285211922322c192810324be333422d8efb16624c12367c6cf0a3a2a22367c5310a4a1212366cded1ad91b2e42a87b118c50d4651a8ab30c820d422f9c5210eca09d43178d870be51ae619882f717a51a860d881a68d2f1d9413a8b0319a518be339867709f612ba2f9cb41085d170673386ee8b6328343469172892b1ad40628ad70c6d120647e870087ab0d7c4d483d5057618e2217c35f07820efc00743f18a3e17720dcc2d51d8904de04d81190056161c534864710f228fc4a082d51c4e182410b863b111e10c46138a8a825f114c5cb9351025e06e409b41ef8096164208cc1190e922a240f7842f14362b1455e85eb013600ac28e8a991cfe0fc46b18a7687e32b140158463159617ac167848115660fc42d88574890315b433e907b0fde28d2217c1ef157a2a2450d842f15f22b2c04d89ff0096286c5538aff0b4629dc2b48481146a0164093802b13fe2b2c56285eb1ac210c443181c9182a191c559867d0df631646db88c5068a537a240cacb14362b140158591156619f4a018d0c885f0b3c56541ef83de2a2215bc0ef01d62b6a0f7cacb03de191453b85110c822acc71e8a1b01362a9c4ef8957133e2b14015914b173223144668a351162223402c8581165e18bc09389ff04b6097424a851d19062a620f7c09b158a00ac5658a1b03de0f5c025851d0a421d9417b8237146a22fc94185bf156507be565851d149a286c5538a991cfe07bc51a928315660adc4b8859f066d0ade51a82d51532286c16789df12ae267c53b83f92296085c463858d0b121f744028bc3049644c47ef81f103f6054a0f7c059094e218a0dfc405160d0466298848101364b82070c025090900ae07080c500562a64a78802b01c2031454c804d23ed01f61b38edc805700ac062807d017f286c0268a8680fb10bc026807d0b8200ac08c81bf056e02fc35a81ef1bde38d41758bfc80fb01f4217804d00561c7c0df80e1056e046406280bf0d6a17042988971066e0b9c0f78e570d6a397c35e86bb0be507be0f78df68be70b3c2c5859d0b362cf449d8983147e27c44a285f30e460e0462d8783075a31b471b88288be723dc47d87ab100a1da406783811db91706217802b009a256a2afc089010a17446fc442fa00e00aa03ec02b0e3e127c15b80bf00561ad431c82370eca256a015c1bf01c20adc08c80c5017e1ad4217802b00fa1d0c5618743106e25c42b48331245e28645198591156234ec0ff8b731142049c3f18d650786432446e821708db1d64196407d818a10bc0158485018a0adc0df8a1b12e627fc08c82cf00962b14070897106623d6c2c88ff11a7607fc5b988a1024e1f8c3b490c9190a359c10b8367074201f2217c04d01362b421c3c743154900ae0158743070e06fc07082b7023203145628a4d1cfe3fc450d85e50cfa2ee451a8def00b2218a1c3c1bf056e031405f86b51bee07bc3a1848480571ad405f82b7037e00ac6fb883703df10943b281e50c2900ae08c8ac30d761af40708b83154a02fc15b81bf1cae20dc52581ef12e215a42988ab113b6266c4a98a331bde00ac4fe81891432448c5f582cf10e621ec2c685890a0a2f643d8880b0ed2033c24783e90516535a0f7c2e7085d06fe07081ef0e86013447786b5017e046415b80e103de11b43a1804d037e0e1c5618a75170630dc2af842f1d7610c42a188770b7a2144702886a8b7b21dc6a58d811431157e19a8b7d106d0e1e08c81ef009a11b43a181bf0b16157c41b41bf823207bc026846d01c21d0c0df8a7514962e0c4fe81891c8106fe0f7804d0d42162c1c340cf81e21dec62d879b0f0641dc0df82e1019e00321c3c9f1070e28322afca9f0cfe29a428881a9141a289c6c08dcf04b111b60f7874308da07bc2a6c04d106d11b60f7804d0e8611b4534858b14e911b605f81ef0e860f5c02680e10232144423689f713c627bc4f889fd16de19fc258cc95111511b61c3804d141a162c3a18a18870f046428882b7017e1ad402182d38c6e0b4c31c41ef81c20adc08c80c5017e29dc54c851103de286c1c383d713fe07243a4809b154e39fc65c85e10d962aca169c431042e0b4a1ebc33316f90e1e08c80c514ee286c71e81ef01c22a642888ac5056e02fc35a8a4d070e)) (q (ReplayFast.packedGroup 6 0x155c218846f10aa1da41ef45b780a2014c035806d00de013c2d991bb0b8216da2eec3090b830d9c2ddc70d178e2efa2dbc5b7012a1c444738d4b1b02274a2dbc67b13a61a3439389da8b67190432189b713a6275c049808f012a1c444738d4b175221447a0847103da10146e386168aaf18fc92f83288a6f35b4200845b09ee255446445159542383454944ab83362e22251c5e71069066e010871f0e9900860cd8021174226b43b5868d1c690dd6146925d0a290086010819b833a12aa010c0210e3e20dc29b8b12804306742ab880f17ba2e841ba82d70116128c4d6867b09921e7c704838505e6397c38f88370a42008405d817d0a7a1dfc3ae84270eca1fb43dc862f03a64f6412a80a3069a066c2c581508aaf162c0ce8b3c8a2b17e482144ab809a022a251c04d01161b5a24ec58d01d6089a242c70b16ca1c0a1f2c4471dbe10421ecc5e905c620c21dcc50b076f1aeca4842c183fe07dc1608287219a3b220fbc1f70ef50ec69d695a286a30064317431f8536062c034412f8e5a04bc39742b7a93e1b4c1d88d7284873bf41db90668373169c550419994322b245198ac32562292a069c61301a6184209bc9f9148e324c549412f8b6e250208cc0c50e91034e49e8423083218ba062c6470116034c08c8199046a090c0628879025e388c09b8a11171e280c0dc8a12826f00f443c8463026e0ada097cd170c8e04ba15bca2314760ebc16a932b111e29fa062cd170ac6191c11a80c500960cdc67e835115062a045048a7f056e33ac18f43519ece191c11a80c50ac6345c0258cfd066e0d4467585571f6e3a6c18fc5eb0c4610c401f855b091a134418f85050a2a48641af893d0c2619eca148d2a86a3240c74d872d0b4e2a8454f82b79206231c4148d2d1bc6378480e8afb130624ec51389f10b660b3c9e98d0b1dba2b6438084c31101090e045864701a604640cc8235018a39fc121871f0bee0adc2ca85990b0e270c4c18a0d151624ec5508a9f144e27c46c582cf07ca325c6fd89031202242407588690ff22f0c5bd88b10ed21fd46348a9d07b21c14202862d074234aa15bca83150224cc4bd8a09144629e44f68a7b18a20b3c0e4858f0b1a241c48483e5111a1da42f08edd07b20deca704243823239fc045864701a608d4062846310f200f47e489051212352c3b48243147628241d78ae8848700f42c38137144d08d6406869d127a18442dd86768333034c5a2411999ee034e323805901a6401404d40d38c8e1aa43378395023232d402c861508320c2406986130cf6022c07080c5024e55e40258d3319fa11e46088903120a20145708d4b2ac2557c16e93d31405046632386a90cde0194abc804b041a06646ce8119182a0cc466a91990ac639ca08cc64700b20384abc804b046a022c0628119024d08d62b1844b021d066602c86470d520384106866f072a55e40698243041a022c0628059024e35b408cc989167608d44818905121220146a587692b8a161c1ec8109859e2832070c80d0d3a4eac30883fb0846106404480ff0c5d022e0cc808b0c8e04640df82b70c261d24070805929061212070ca1b15960664045864702320b3c15b861303da184420c8423037e28d46cb8127021227741b48be5004a26244b980e0856f022c5ab8118837f191c3a4869d17fd022e0df8ab3056e2af450d808b146a04646f583511142343433d83b907e2049a1fbcccf0ec90fc63938b4907221d9413a8b031b0e17021dcc08b1fc10d4650d8ab3011628d40df8199023237ac56581ff0fc61ffc8648969042e049c2b4835106ce486417c8421017614f21a8c7270d4a0854a678764856f06fc3a4811915960664322808b146a2acc50d8765056e25cc11b89ff240a0d440938369077225a21a8c2751ab22c1421742b7837e1d940cc811901161d243228fe1024e09d41ea872524322d248ca8673084207ac2778635229d06fe045849d267503865658a3513fe12141c5812706d218644148edc8117066404580e11bde34e2070c199011637bc070833112e21ae2070c08b033237bc07084ab1531022e50d808b149a2af41118ab30bc61d2402c8da3024d03864ff8a99149a39fc465886300b22b42045c749037e2acc0cc808b0ad20382045ca1b15960b3c02c812715322af40cc89df12ae267c07087ef0a3e3e4c3b289ff154e074c0e4825f0b1a17847d2850b011620a46b38e291909022e2f187dd178633ac0968db5088203ac15b805f0115097e444889117861da40968f971b6a198ca3a41bf86621d2402c8119002614746b68efd168e419c08683b6833306641f892e0833306fc51a819913fe29dc3678a9914362b2c1a88ab30d3239fc12f80e10d7212aa12fca7704be286a1a8c1bf146a01646918119053e03820dfc19905ce06fc9f084a309090bbe1c58025053e026a0dfc119143606644ff8a7700860d441fb8ad10d3a2b2c0df81c910aa1ec43f18769024a2b4c1778edc87ef0d4450d819913fe0b9c53b80430d9e2a641fb867b037e212c42a8b770fc6177455e84bd1fb5177632083f90c26085c8f141bf833227fc53b86cf1532286c56585111c9206fc78943f78e3e0d4450d8a77033227fc3678a9907ee2d4c56585110bba39247898913037f06fc55e43f78e3e0d441738a77119a2b2c2ee8c7d12261ad4a2c85f486a329dc50d819913fe) (q (ReplayFast.packedGroup 6 0x2a2a0bdd30507a60afc1334095878e0d840aa94d8812709d4136815d02aa12940344091a15a0cb2047c6790cd619ca037c11711b22a5c5c18a75186e16f42a1406d8b46380a035c06702f5007e027801f00621de2029c6b7210901460ac8068809f269c047806b00da0144037804f00a6093448a81bf13ae274c35f8e0b2039023e4e989df00d601b4028806f009e014c1268915037e275c049809504ca276c04789ab0d5212ac186870d042e088c4d989cf11ce26bc1e18d4b0e021c0c19686b50cf619cc3388d6504e613e4604408f85ce06fc4eb826513b601ac036805100de013c029824d122a024c0478091012a1c342fe88e711d6352c5d487691b0209445df83e70d1a0874111836f040e0ef440d87c684cb1c7c035806d00a201bc0278053049a2454049808f04ca16cc12883df06b516ce0df8b5113ad0f7e4d58f4103da06fc4eb808f01221c342dd88e906ce2f44184830301760cbc2d94265837e275c035806d00a201bc0278053049a24540498091012a1c3c47388eb0bfa352c5d4876903fe1c046c08265177e0f9c35b83690d360ef441088ba837f0f7c4ed86d313a609340df8025138601ac036805100de013c02989150d7e40744618b6d243d06fe0df851f1385127e71e8580837f06fc4db806b00da0144037804f00a6093448a851d137e22dc4de41bf87be276c369806b00da0144037804f00a6093448a89d30e521afc80e88c316da127c4e381190a3e06fc4e185a718e9127e035806d00a201bc0278053049a24544e986bf203a230c5b688c719d61f742fb85e317ea33d410b89af218e35a483343df8e3e162c24f89c286b7088c4d7426580d601b4028806f009e014c12689150126023c1ad424d849a19bc4eb424d87be0144029806b00da01bc027824d237609940f6805100de014c036804f00d647f404980951e821f7446389d3005619f437e424d84ca07b41ef8093011e02542db89b70cde275c32089d30056177412682170c7610c49d9901c8cdf1b3c13245ddab4a40722dbc26503da16dc2ee85fd13ad17764dd81190e52161c59e45b79a8219ec4e9826503da024c04a8f410fba231c381430d812602542db426584ca26ac18689d700a201bc029806d009e01ac1ef91fd0126023c04a866f13a6177432189b70e1a239c6a58ba910a2094410b846f209610c420286170cf61bf435a863e8cdf274c028806f00a601b4027806b07be47f433785dd80de01b40358053009e01448dd901b17de34ea186c30d13b6274c1ef809b138609944d5805100de014c036804f00d647f42ee88c71186226c5b68d3b138e190430a86130d0a26fc4a886d38e86277a342c6a70e3610942fac74302310c361ef826513560144037805300da013c03591fd061a0dfc8b48bbe861b01bc036806b00a6013c33d8fff0d0909961ef830d13ae09941848367177e20ac6a585f484cb0c344eb83df04ca17d64e985dd80564072132c265134602ec04780910be909961ef830d13ae0144037805300da013c03591fd0126025419a896d01b626dc4dd89d300561c04463889b04ca271c3209190861b0c344ed805100de014c036804f00d60f7c8fe8093012a274c2dbc67f09090c362ee80bb00a201bc029806d009e01ac1ef91fd0126023c04885b72376179438588e711d223ac5d48bd10ed2094409289a30da60c0c19789af29520c3487f46d386ce2efa2dbc0bb011e024438788e711d221445e881251346035c5d286170c261014321904a8b6704944d143df87be16dc4eb85b3138e19bc4e946cf83da17f2337c093012a17f438681ed11ce184c6a58dc68b6716dc4eb85b313b6024c04a870b11ce352c81a89d28b6f16cc4ed809300de01b40358053009e025402889d30b6e46ec3468703118a2e84a8a858b136621944e145b78b66276c33783df13a61b3c4dd8c8900ca16dc5df94a90b160dbc1d089c3294226ca367c5b30b2e276a354c093011e40c2337c9d3135616cc4ed809301220dfc2db83e88bfb1c344858f408b6716cc4e383df0d3a17f46bf8619901a1a7430893ab099a528a2fec3df0b66271c2e086d7046917063a185c1046a147c08c87948b831a74308880d00b240146f345b38b82275c4e985fd0b6e2efc1b385b28b6f0f7c049808f105220ac3ee8d4b0b6d16ce02c89b30126024404a87270cf61c0c46388cf0fba1da47a083e703da0e8c2d945fd93a617dc0498095218e2ea43ee882b118e2efc7d587028b83274c1ef8093011e1c344738d4b175216de80e8bdf04a116ce65a89ae87bf16dc4eb89d300a2014c035806d00de013c2d991bb012602441ef90c70fc22ea43ee888d1056231c2e085fd13b50f7e2db89d713a60144029806b00da01bc02785b32376024c047809507be085c12887e117521f74446882b118e186481a89da8c33024c04885fd8e860f9c80e8ea10e56022a1efc5b713ae19144db89d3011e02541ef87e10fba2d4c463846f086218fc35a901c87bf16dc4eb805100a601ac036806f009e16cc8dd83df1e811706049809520690f7e32281ed13a60f7c38b830687bf26dc0f683df0126023c048809501761704825846f081a17f421889bb0c7e06a435a89a30dfa17d65b181248b8302ec0478091109a21545bc87b1024a268c06d8f4313750f7e049808f0122025465a906706622d1c1b383a1036a) (ReplayFast.packedGroup 6 0x270c30b812701fe008433988c513411cbe0f7808b0e86165c55246098b2e29ea1baca9d0d7e283451f8941044618241ba872e83df07bc61149c3822a17ca2cfc51d151507be0f780591d02270c5458bf112121da40938aa1141a359c4f89579093e29a42cf8776938707bc02c812715421ca4506849514d21ddc015859f13163ac22cfcaa100561afc3ca8a9c83df2a8439481ef0b92125628e811883df07bc54e86410b3e1ad40158e1d0d3a12522cfc1ef153a1ca473f8aa1141a1cb44828d4b229629a408c85910b3e012a0f7c7291cfe2a2c5138aa10d7e2834167932b275228fc534811910f207ba4e0d3ff189d26fe04480850ba126f633587d5045926ee97d92dc936f02243728e6890bb217430949b384ba096c36e49afa49e419a4d6ca3913d6331c53348b991721b7c2a049ab8662491a4d3c07f19aa39ca4d2c4252125268e1118d5e93170cd44c5499fa316187242bc8570a8922e69d383d28b6f16dc45c869a9337127c3f7c5690fdd265e21289610c8e424c4b3c9670a7926567cb82c08f1f071c0e1878e932730ec6f1498f878650ac5f9498b81b6491c3b2498783ca0c1a4c1c089010a456a222c4451519210e4218a9292ff27bc6648a668d33290452389e7140614b434c8a3892f74f944be891b13e2278c10b821f217e0b3c31c836b0d6a1874240497795362bd4520496f87aa09d414b86ae8aff15fc50e46ff8dfe17824b5c7650a3a08dc01749678266012a2a0c3c90a81258e41f876492bb4eac30b4951884a249249cc8c711122ec44788b8a922303640c6490b9f2e07243b983e711fb20641f448f183861dca07ac62b01ea1a12477c56b0a7923b68b28a0e91bb289c8d08a54810700ac0418ac080930ca419382170091235e3618c0c91ab2a5496085a3009a2a8a465c1c7038656cc2a248c99bca1cfc5fc40d3822a034a437c56d13e921ae0458e7f122e240c5e188b70f8a21ac9e1858718162a72435c03d01160464711886b0bc621ba45bc08b151e2a4c512932b14150c6e18d8a66914f0df487a489d956e178c556488f9c0229fa440c6850a8921c6315854490df250c7198a7f04362842435caa9141e4cac514449d9aaa180a1bac9030e0a229a027c04f06e90b06027849c8063013c01882c083ef013c0fb425f809e097a067c04f0062033a409c031009e204a2c2c04f0b091b7602780310db9218e018804f10e1102e02780310815208602780311959206e0278994903300c47144817809e235a40ac04f00623daa401c031009e206200ec04f006200723ffc04f006232c23fac03118851fce027803116691f86018804f215d104e018804f0825086e027803104350176027805c8fbf013c95d47d7809e4bb20a9c031009e054a3e3c03119391876018861c8f3f013c01894ae8f1f00c40278d528f17013c4784787809e1e3a3c2c031009e4c623c1c031009e21ba3bfc04f1799089e02782268efb00c462a477b809e00c483f47798062013c47647738062013c827476b80624a523afc04f006253923aec04f00623d3a3adc031009e541a3abc031009e3aa23aac03121991d4e027881682e700c40278172805300c4027802880bf00c4027805e834700c40d1474f809e00c483b473f809e2692395c04f1e091c6e02780311ed91bf6018804f1e751b5e0188f728da700c40278f7c8d9f00c43ad40078062001a365c0310ea51aa601887568d0b00c457e466f8062013c56c466b8062013c3c3462b809e00c43c145fd8062013c3af45dd8062013c3be40778062013c03b45bb809e1d722dbc04f0efd015602780548b67013c3bd454b809e1d522a2c04f18b512ae027895c87bf00c43a743bd809e2c5a1adc04f15b90c6e4e089ea84cf2c54558416b836205aa09fc329027e0c92132c8d91b362a4a126d3b914bd087633c84f91af105c639c8e650b9500de10f822b142100d62d18a7a80670d341aa81711f0100c64b38033132e1c344738ba9006a00c46708992806700cc5bb824d18a500ce3d3803712ee09344bf8267131600d4019826512de0c6c4b18def12d60b5418c880512060874617899e863700c40198c6284cb1e9c133898b006e25dc0188033063625ac6f7826486370c6c4bd87a7006e25dc133898b006645744b9896286371e9c133898b006e25dc322803100660f5c132cc6312c500de132899f049a25fc2d68037049a25fc019854b10ee21444c984631d4509964c98463049a25fc0198037009a260c2d18545077a21da126c24d04ca1d0c4cf8267131600cc2d3831b12ee19141ad8d3912d624443b9896e86b70c6c4bb82650e86267c2d38267131600cc44c8def07be25ba18dc2650e86267c4c98267131600d4018831b12c622644b7896724022c7c670431b84ca1d0c4cf85a713260c6c4c3869912cd0996132899a86370d6c18d833104ce262c320877311a10c6e132899b0a4a260c4b780330e86267c18d85a707bf24444b5431b86b6259c4c982cf066a258c01a8033075e0c6c40288291ff90ef64288ea286b7345c1ad8ea313250d6e133898b0c821f7c4b1803100661b2a186cb5119c1099e1338997006a00c438688e71752264c670896684cf099c4cf821d809a1d0c10e898284cf259c01a8031006e264c35f862b16423382132c58b049b14944c1421d8b16266a103c3310d7202bc8cc41bf8a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x352c328843b189e34bca1b8bf71a2a168473f81a10d6a0e1c3a085fd074223043a686d5085600d43b281d30a2211ac20387f3137a47046c0442b9c861bc462b40f58e16239c58d82a5098a104407a8838870f06e435f88da86eb14f405d86170e4e07b41b3882e856f02ec8fc41cba8e60ca20a3c1ff170900b635b8e591e22161410c40298702479c479401b80520e1c38f8837141a006c54d8aa105d6289c01680b18b02036c19a856d1c7a2df403fc47f0a7900b62988a0d00362a6c55082eb144e0b3c014802d0d1a24ec4f880b10d6a051c6c08b8b0a1e142c0e5836706de0e041c18127013a01fc5458897113e22845788bd10ed23ff41d082b30e82033c2aa8bab147d072e81d872280ff1484298836707020e0c2d9883d1b8a07b418480dd00fe1a5c3508dde828f0b3c46288cf17421da4a8a8ffd024e0e844af40b1859e495c3a88dd3024e233c1b387690a423ff41d0836106be377c058826d123900b6550801b15361a345068a9f005600b451382cf0ea2374c46388c506ce226c3d5948d236a256c19a833103da14744f88a3f0612051c545402d80562a8400d85b1153500a655087490116006c0148a7b005a28fc0e5833f00b20dd415b83f180b235643b286a5046e0ed613a922486eb283400d8a9b153e00ac4c042b7941a006c54d8059144e0cfc0458a9d0d7e41ec4c0867b07e22a7a0e5c08b1d02049c0168a3f141a0b3c00d8a9b1276072c54e86bf056e34f448289091a961da43a887010d2218720e5c08b1d02049c50682cf00362a6c0e59431144d072e0148a7b141a006c54d81cd066227c44b881cb14d100b6045830b06ea0ebc0148a7b005a2094085cb6d1b9500b6506808b00362a6c9078a9f059e00a453d8d6707c227c41b3856d0e4e536435180d908561d946f7864512de24c2014c08b141a006c54d893b005228fc3648aa10b32042c02c8127076a00b435c8d67217e27c41b38335247a536235cc2cf04360ed441588251a962db47258d0b180a176434fc62b102e360210dd22d1da231b2085c01b15362a8451f8a0d1276289c0ff8941059e21241b387270cf6086c2ed85d9282e0f9a016caa1141a006c54d920f153d00a629888370052022c0168059002601640938aa113e2283400d8a9b0752359c4128b6d02ae29a469c93f3153900b60458aa1003600a454d8531141a24ec513802d14d2042c4f88d8b0d3e21d454e469f859e1afc401907b0f52209c45288c50d22457476e8d67293e1c040cf840d86fa1b5a085caa10116283400d8a9b11320ccc54e86bf1fc224c44c08b71153d00b62988a0d00362a6c231800b021627c2014c01b153614c40458a0d127639fc0148a69081a1b24550851120462a7c34f8a27126207fc00589f11a66166401680c10ef219ec40b86b90eaa1ad4301889b10cd1de66c090791e151ae619986730ce2100ca39832706ae1c9a34fc01b15362a2c550959d153a283402c83310d7234cc09389750eee035c05986b515ca100c33840299cfe2a2c298808b005220dc54e8aa10d7e283400d8a9b1276167c5138059066223e475580488b3f1afc2cc87790ef900a60458a8b1cfe14c400d8a9b141a19144b989f1109a0cc4513869f1b1607fc2ca80e71542167c1d0832d042e43243ed8bd916f22f74014459f941a359c2cf8824909b25cc4f8808b1cfe14c4506801b15361a7c07388371542213402c8a2706520c9c0ff8217074243245e28d66909b28340938e810d634b5c72e469f9cfe27c454585310036407c35c8a268b3f2db45bb87351be2150a278c511087617848f5846f03860114245c7710cd509662a5881283df1d0c73f401b8e12006c51381ef14d2191cabc804b04b2364c21284f0870b49e4308848f070a311c35843858c22123c245869f1f3d07be55081ef153a006c5138259131627c40e48a0d00860e1451f851d1516392442a87b10eca049405d89aa870b31e42cf42d3866256b43b241ef83de022c00d8a2704b2262c4f88aa10a22190450680430b8a0b4c3d6873b18c614740738bab1289006e00d884d151509660f78db10115008635a90f88037096447b87f90042006c51f82d503de022c3a18aa51276166c2cb859d141a3b8c47d42598042006c51f81ef01161d0c552837f154224ec12c838515be16742cd88370b2e19ec6748a0d14d20b3c47d8829118e35f41f0914b024e0e8435a895f9b561d9247dc5bb0f3a0b541bf87f9100a2f0c8ff8d11226203340f8800502a5008600d8a3f03de022c3a18aa5154224ec08b81c90b2e29ec4268a8b128a257c1d583ad00420e1456f859d0b361b5c33d854b19d21b4c3378a690bc210dc4448bc3211100860f7808b0e862a940108aa0909b07bc0458743154a165c28e8a7a803707bc0458743003615cc545472f90f21474085401b8e5e29ec00d842501fe1cbc53d801b084a29a420282e703de022c5508743154a2a746a4884d1742066c12c89c3024d03fe320896a80371cbc53d81ef01162a843a18aa50036190458383d70cf627c456f802191f61da47c88a0c80371cbc53d853f05ce07bc04587430e1200844f880ff003629a46c9864712c248bc4d240ff8d6a00ac0b181150be6540200dc1ef01162a842888743154a0dfc6e8867b00362832010ca9d05ce07bc0458aa10e862a9443c8a0d14d245d454f8163022a) (ReplayFast.packedGroup 6 0xe7c257867484b301bc067800d013a07cc55d8ac900fa1b0c36086b508c615342b48c1500960b4c5308d650a4239dc230803e813b01bc02687af001a033c38e825913fa2aec5258ab1159201b4037804d003628640258295066e088c087837d086202745fb8367236222b212cc00d019e0b24037407d801a033c037825900fa27f4164c56f0e3a0cd4164407d95920964190811700da003403e432194962ac40068abb0bc6013400d8a97224621dc45494c684b32ac40068abb159201b42f180cf00de01341ce8b83152e07cc41b85691ac23054025843109a200fc92683a1078650ca0f9c56f23e901b6037804d0f5e01b20b2c5e302bf20d43e18d9f118a22d40f0802c80db00340678e5700562b245588abb212a3054190400d80de0034067897302be01b42a6415f809a1b6431c863708a211346bc8149856a057a036c06f001a37bc3f98258801b2b24067806f009a006c4fe818900da34e45c18a970a9a15a450c804b182a292ca1e912317d621ec28287b10ed2123c0068d671dba108421280bb07420d9c25c933e80db01bc5ae89fd009a2a5c41b81490db201b20a4c06f009a20dc4b8833700de25c491785bf04b101b651980cf009a006c31c8637042e10c40368c911495033e0378647019e395c3228abb15622b240b28320819f01bc50c86451576059452582231592191c558804d0036254c1ce8b83152e05244fe8189224603c45f585870b1a130443b887b0a162ea445487b110163d7c09a91ab019d0526026801b073a2a5c5c1871700de28640b28a4b15920b3c3228abb0446191c55885e312a60b2421986c10d86122c3148441098e20a441287dd1786432447f81ed03e61db43b783070d9618ac05d80f305c205243c044c780de191455d8ac90c8e2ac450c81651496013416484c706fa1c5c82d83a11b5625d406d85d6891722ac45687f10fc61da447f8c6d091510ce16785e319ea22ac4568ceb0fe21f8c3b488c711fe416c6368432898f01341ce8a97170601bc50c8ac9059e059452586451576191c55885e30d6a1b8436f8cf5001e22ac4568ceb031e1fc43f18769118e23fc82d84338e021db41d5850b0c550e76026857286fb292c111812727f63072164ca1914962b241678abb04462ac42f1895314664c5416a85752192131c36087db0fb22ea495e8bd917ba2cfc578882b1a1a344417a8629235631b4347837d07da028411342679496049c60e83a318e101f64fe8a19059e292c55d8ab10bc633d41338575115a298498a876900fa027214aca9717062864525822312a627f419b818922460b9c5f585870b1a130443b887b0a162ea445487b110163d7c09a80ce82cb01bc3228abb0c8e2ac42f18ac914320b3c38b8165158600ac72b825927a6231c46288c3119e33ac458876916024d5410b9067236620c41d08127068a0f820b2c06f0c8a2aec0b287171432191c5588163041228cc14a8ba7024d0a560b1804d078646cc11e8d331bea4c2c2f98185073d08260268295196a0c1c104818b078646cc5d5823d002e4c2a14ad0cf1ef2419c39d86790ce6133c3594209809a32d4183818b263654641ce918f0dbe0a546a2867682cb082438b806f0c8a2aec3238ab10bc62b2450c8ac31cae09649e988c7119e226c3b4860103da32d418383671dba05944fe42098e2e01bc1648d6d0a4e147410487390e761b7c4d783268413191432389990a36433c10486791d0619ca164c06f1592191455d864708c60b2435a86c10d860b4c53083c31be50b4e50c8a3315624c54167833f06d225a4a1987fb17ba0e9c5d488270c56094c76e9012859301bc50c8a330c8e2ac498a87170e2a2b2416786451576254c9a586910592049ca19836912d20e9c1d287fb17ba352c413870107d2071c36b42c9859e178c5b891b30096085c86487db0fb21f745ec8b3f118e180c3138ddb0e0109660159094834b010c631406f8a9a01bc1648ab1159201349f5851d170501be026883700de2aec02681a5158600ac2f5851d17062a5ca2d8d60834b147453a8ac900de2aec61b804d00362e0c54b945b138212f40e381c310e621dc5ec8d4b10a222a46a4846f0b1210140208581146606946148617143224f46b5914a834b2aec4a98ab12aea1efc12c406f959229d461b804d0a9a01bc2b68a191c7a2ac42c08a33262a2e6456186d9034a0b4c6c0867b02ce19cc28e853d0eca148406c81e904d601a431f84a108b50b4e56488c70fba2f0c86482170c7e10c428e8b830a862a5a164ca19009a27f4164806f106d0b2653a8ac9009a006c55d8aff1f3620da037ca1914ea2b2461b82d30c8214741fc82171dce101403789fd00860b24789406f8c82147416983f91dce107c4c1821714ea2a5c026801b170628645648c371466254c1eb8a4b11060b3c309867b171601bc2de88c7119a10cc6da87dd111a03dc1258fb10b122052169c641009a15344c582d30a3a26d2401cee302a51fce21289610b2215a44b347a9922635322fec5fd0b16006a3bec6410db24a4cac38ebb1aae3874746867112aa19e475f945d1e351b560c280168d93045430946b985b620c234bc77307d1032606080c9110117f602690068b630684547442b8342282a203c6cf19b106862d685a30116013400d40358e16237c5bb85e311ce22a45a688e117b23004475876910a2)) (q (ReplayFast.packedGroup 6 0x1d9413a806d1b550bbe38b8a03148207fc52382cf0e8629340ce856d12da290c1778037964600da177c5e30d7e240c482889b0fba33ac6a5860304a62fec38084050082376215bca47148a00ac941419d94760adc51d8b6b033a28ec2cb896d1472292c3a182ef1482291c1c58a370a4a293451d8511124e28f48518d37120a241c2ca85991a96223461f886285df067451d859714963f641778b6a876728ec15bc02516d5067651d819d16d509be50e8a37131233e4676419d866a067450e40838a3e0eac28f826f0e120cd450e8a030e8629345208083148e243c1d982b70d6a1afc52186390897052433942b78ada1c2419a8a1d14061d0c5268a410106243c1d98a3f03fe1c9c1b3851d0da2240c3fc9187056e0be2041ca47148a020c94143b38e4a0cd42b687430d4614743b2844b12de2642137c56d0e862934523826f0cf61a7407d8a45084a147451c8da9147909be3a183b30e8629344878a47066a1c2411a8083051e09bc461419d809a0e2c526819d146d112e38e8743066a287422585710035112e51e8a43148e280c1678a4d0d7e4ea451c89271646353c481867b076629040ff859f0ef50ece5ff8118875734c4525422b84560eac18a432b91d61da446f8af1075a0cac1f1437b8e1a23ac3b488e7115223845ee892105e241c416c8b25045a189217ac6f3102606561f0819507d1068e15383e882f3262c012847882df0b544708bdd05e623ac3b488df15e231fc6398cc10b6602847e140378a3e006a00ecaa903fe250c55b82cf006e05bc260801d15721c3447088e711d62f645ee8ba90ed234848648253091605fc02a884102f2436c78587050bce11a450f841082f307fc260870d11c22f74475876917b234844738ba92192122c175844a803b2adc2ec85df073a2af400e867b0d1a1bc455d872706ce4f6c5d18824803b14442ef84c1059e07fc4a1817902fe0dec02a8841003a20a446383e70ea20acc1d986d6803b07fc44d87f91b8a3c2c299801c82f34f6c83a882882df2adc1678aa903fe05bc0d187fb17ba352c5d488e10e0236043868f3f0cf61a34264869115722aec39391c10e860d9c55e93db0d8a0ecc0bc8914834705bc01b8ab7059e2aa40ff894303461c0c3bc88c7080a131444d8bc920ea1804386817f06f61c142f485e7143e2ae42d982f50d5229fc05d80bd10de14f20d1c1ff0cf61a3426486911576068c46387dd21921c9c1b3848ba1e2122a0d1c2cf03fe1c046c0867b09921a440d18ab90e1a239c5d490c91e7e1d84245c94327b60be4893817503ef08c43ea85b2834719ec39391c10e860d9c1598abd27b60be436283b31a3105be55b82cf155207fc414882b104a1f743fc8bc91a962db486482530e1a1c046c082b1157219ec34684c90d222aec393874306ce2af417c86c502fa48b400f403795522adc0ff81f7006e20a441587f91a96344468d844b1b0100de55b816f155207dc1678c6d006e1fec6a587011b021a3455d91c10e860ebc55e4037956e05bc55481f705aa0b3c0ff8ee31a22346c1b3817f15761c9c33d87430e061de455e88c3098a0ebc01b8b6d180a24520b7cab7059e250c55c870d11c2239c4758bdd1a961da40b78aa903fe0bac6888abb06ce10cc65b8d8082df2adc55c870d11d61da44738d4b11c22f742fb81a309723b2c68883af07560eb40f6848b098205ba245cabd009a194416787011b021ad43ff867b09b219c41fd861683470b5455b870d11c22f7477188eb0ed2239c6a58ba1059e2ad4a0f8abb03461c046c087a126ee1aec2648abd009a2a748e0858d075a24520d1cab70e1a23ac3b482cf128610ca0b7caa915720b5455b870d11c22f7477188eb0ed2237c5b68833128612e476593db217e2c641d583ad02ea16ec2a589150f72136c0b781a3091601342be8a9c89730d9c1bf8f951575122e1859465157907de4a182cf086620ac6a588290ff207fc0fb8d111a361d44225c367196e2aea0fbc6f109c207fc26082d5059e250c44d87dd0ff2201483a86011e16094c79f82f51dc605fc2f384690d261b5c0fb80ed0e9d10ce2ef83e902fe1fd201bc1ff006e0eac1cfd0c917ae445a1cec04d153a1d0c2c58aba86fb462c64094da862f1aa442d417b82f62eec11b90668483028418b423f847e090446982bd1b550c8641f8d6c85a71a841b142c992ee2a3214acd4b1fa5099e2ac85ca84b7150437181a484b31b6494981a58ec635b20ccc5cd0e72156a0c0c025071606020b7c0a302de053a0c4c1e91af1060648987a9269e2c1a087c8af1062197c33082e3092e124c12d888081a71b1c10f8e26819f07242d68043161222143ec87a710963e940d28125194603ac077817d0956017c127409d8c56217a037cd031d8d01b604c8d78807f0e2c41b400d8e920134037800d007e01b441b807d8ad2265a036c03f00de0034067804d00fa55e4069806d001a066455d407d80de2b2450c82cf00da292c0068abb0446033c67d85630312012c19b8267021e113c2a9803f001a033c6b6820d259a1b249d2874080db00fc067806f009a006c0368cfb245e164440f406d80de00fc43c800d019e06042a6403f80da003455d80cf00de118c0268ac900fa1ad436086c3013a0c2c12c8cfb0ac648bc19882d314c20f0c4cc8d65139239dc01f82732266112c83681591682) (ReplayFast.packedGroup 6 0x4a4c54f86b5042e08dc3188a0d044a1c4c4738d4b17521d4417a867d15350bd676d8ce122961414020870714d10bbe0a8832c8307060c61942eb8146289a165c389084e258a151c5e70efd062e374818b01ba334c15142c584e62f8215bc32f1766561461942a5885e1b541b242a3944e028c52a426da93618ba049c2ad03ad0146139826d0126003c25084a900a1075e33086650be212ec272885709310646269897882eb03dc39f4157a31a0b7c18a4125a1da1e943ff40ed80362a8c2f18cd103da0dfc513836f14aa0e041c18ffb154e178c00d8aa306ce1c2c47088e711d22f646a588a9054a2f4426e8609061202ec06d89f10392049408f8157031e03b489b8bf3147d055ea4e801e82a30d7c1b28391002d042615c82bd1aa20d7c36a832c81472a840848369051e23ac3b483e90bb60a3c470815101460e8c51f833f1d022a9c1d283a717ba31740f682d706d20bcc475876911be2ddc4738d4b101e2a8449d83e902ea07245068ee30dae1c046c0867b02ae2a7403a8a8b0c263dc432184c914d23f7c38d415785ae3b8c1b482f30d6e0bd436087990fce1d6c37a415181460e941d382d706d20a3c4708bdd05e63174474888d11ce352c550893b153608040a8817507b61b5c38185f91069054649d817d02ad028e1b4801b15460a3c475876907c60b5c4708bdd05e605d45508fcd07c231fc62e880f12760d3467381d70322028c1518b4302a21edc3dc87cb0b7617741028507076d0a3e00d870f1545093e46f8b7711ce352c7b184df1b724212094cabd009a2a72065c5350cb2032a08dc425025214f4127842529ba190c30a811b09d618ec218851d0ad215ac15b828f058a2922147c643084a185408d94dd09d618ec127856b0862147c14742c5952a235451889fb0a860b54078887b10162c341d08b7f0ece297a15bc5690ad610c415b42bf8a3e047438788df16ee150c2a480f118410ade28f826f051f047438788df16ee312a137ce7b1599093e12781290c86046c137828f0ad20cf2147c4250a7909be094842511dd04a621294dd0c86185408d84eb1bee0f445ff826f051e03640948e130a8234d2147c643084a537430a811b09d614e41e8804b1b1a123a137c539084a190c5ff826f01f61a9c02590b684df14e405d8643084a185408d893d0a3e07b45ff867b070a012c0998fd904de0a3c73d870f11e623841b38ba106be2432147ca4b159a2f54519426f8a7202ec21294dd0c86185408d84eb1bee0f440f68bff0cf609a415f826f091e012c07d80d91c261bb41e3828f159a28cc5308369105d0a3ea53834a84df06ac0d88dd5127a311c18f836306920f3a127c6431922274208dc4250eca083430a408f8cee19cc9d384fb139900de047811b0ad6157404188df006d020e296804d147a28fc0418a4713ce002c524804d147e2ddc6da80eb1f2e04b44578463148a1ca4493870d039223a4475858d0b1222343b48dbb0bc21dcc48583e707d20d9c393867b00ee1af415693551942199203bc0772521043e41a82e5021d06a67b1819d8d7a19ba08dc00b0aee023c52285610a5a28f401b8a03009a28fc2c488df16ee36d451c804d147e237c5bb812d086e23a444688e71a96291c51c8927051e14447d88bb10d7a306c0c98870811f023c50140c78cf6384c47980dd2131023e0478a41009a28fc063804d147e023c5208a47023628e40058a490a2206742b089e700861c4447388511e2611bc20284310c22185c32681ed0db218fc10b8b90833b002c524852d15de013451e8a3f025a503421886d9089618fa08dc00b1492249c2b584250aba279c51e852d0e26239c46f88e917522ddc4468f971b6a04b42c680eb018e350430b8a4303da16d422084ab0496093c16282cb0236055e36b85e0818f1a74041408f809a28fc0058a49124e291c063870d11c2239c46f88e911d62f645ee8d4b16ee22343b4808f0ad615744f3833b147a14b476e81c91ace3e5c2c683670bc22064a6c8a370e4e019433d84ad0ea228741598d210dad023e0058a490e1a237c5bb85f7009a28fc51c864f011e21f4521408f809a1b644ce8149011d031e02683aa806f4244005c00b0bfa292a005c1a9001617f45258a470e52031c51f8b2312121da44828d4b14861afc50180371df2279a063c51f0766002e501803713ce0adc51c8a470016190452080c71476165c1378a4a818f14740ce400b833a2c9c0058a47140600dc4f382b71472165c525874300b229344c481571ace29042e2882a8017291c501803713ce0adc51c8043033a287419b8b9f1476031c607800b0f5a171452042b7806e191470c819d833a17f47e5419d948e0bac0ce82b685d714b451d82eb07162daa175ca4d140600dc4f38a3713121ac215bc5fd14962934523852d140600dc4f382b700b2262496b8e50856f00dc34c833712e109be0ab81a98e8629320ceca47006e012c2df8641006e279c0e48a03147214442e2888b0bc214742964037833a00dc50e419d833a147c51f81a90fde020e2c58a4a806f020c38b819d0ada09bc4b08373148e290c15b8743149a1afc14788c316da00da15bca4b1a861d22137ca03010629041378a4b05d6291a041c19d0ada020c38e426f9406290415b82e7148e0b3c3a181ff04de29340ce82ef1472144428f851d147e28f424086b50a42))) (q (q (ReplayFast.packedGroup 6 0x8ac02e8a8a818f031c4ad81a3804e2a7a0b5c2db0d51031e1bf8aa10036388455140939b0a085c5794027804e1d92030cd6d04ea361a01ad06d1aca09cc2e54029804e2a7c0e9801b154624ec08e8035154a1c3c47088df11d22e844588b7717a216742cd80290a8e150c049872315be0d9c1c08a270a8a1f940b590eb1536479406380bb01b609844f881a300c218aa0d1c4e31ec619920b5cbd91276179441a80a90d0a0fb472640c780362a8c28e8035154a1c3c4708ba1004e024c56f8a270e460d9c08e88df16ee24ec0e98a9f0052151c06388e71a96479406d8945032e2a8446b8a9c8127009c54f8035154a19fc55040298e1e23845d085ab0b5e05ac38788eb0ed22384458859d0b36176c01485450fca18ac0d1872101260f9c2058b3903ad024e15980928347068c8c1416b8b3a0dbc87591830b361a2c1d2854b0da5031e00d8aa30e1e237c013811d153e2a9c7c980c6806b006c551811d004e2a7c01a8aa71f262bb4063cb6d16ee34143988547153a0e844a080e71b8100d614788e917a223845ec801b154604740138a9f0a622a840638a271a462a6c040867d077232340f68035153a065c51f816b186602ec06d94f313e105ae54f801b15460ce452a40c795420a3c4708bd9004e2a7c063801b1546028c52a828f02d61c9c1b3921d03da079c0f28921147e0f0c177416b9542239c6a58027153e05ac33d81b3153a4f4c50641b380362a8c0d6c11b14d206ae8ab8a0c82d72a844708bd9004e2a7c063ca9b1a76283201ac8e71152238445886b725f638e410b8b372ace07aa013c01b15461c3c475876911be031c013816b153a00d451380a314aa09d496683c30f1228fc54d82d5170100d6076801b1546047428e8027074205ac54e81ad15362a842f1803514d206ac4f88c41141906ae00d8aa30ad6036c506853d1d9610141b391bf19ba53b2085cae50e4a3ada076c01b0e99031e55380270742042c147402780362a8c0638a9b02d62a740138aa50e1a23845d08aa10d1a03b43914027804e3e4c14788df16da009c0b58aa1154e341c54e40278356289c0d98a55018e2a6c0b58a9d0a3a2a2c013801b15461c2c46f8b7711ce22a42f1893b0e821ad45948b4d21fe3dd48e9818f05ca12ac50641b384ea46820d5c16b153a2a840638a9b0bc6006c55181d31276028c3878a5511ce237c4758dab1bbe22a43b4851d0d6a2ca41b38bf91516063c59286b90e7d031e0b58a9d035629540518a27041a147454581ad018e2a820d6c69d0359031e00d8aa3154a031c387861711ce101421288511a9229a20d5c1ab02d6006400d8aa31b5609d46ef930b0dc22ca41b381852546384c13684270596185c51381ed1ef224841968a3e835705ac0d58a551b56377c9858185274e069a0d5c1ab154d06b610694a3084e31aa0d5c01b15460cfc38688df16da14745458e8117e1009e013816b0e72062e28093a70ba9009e00c821d03ce36ac52a802709f219c40c58ae50e4a3adc175418b8cf6295400d8aa311c62a92013c0270a3a173a013cdab14aa006410e81e904e205ac54e8027036e0cb451f82dd036606b40c781e70b42172c545818b0ce20fec0b58a9d00362a8c38788e10c2e263454d418b94aa0b740b58a9d03a6006c551893b0cf6062c552870f11e64d8446f837906ee2bc45bb859b02a5062e13586a315ca1c940c5818c82d7006411286d902d64a4c10e81e904e224d431c84170b96116c99181fa82d7006c3a682250db214741d081f105ea19e41388b3102d6059c2188197147e006c5518ae50e4a0f3415f81ab12210bd611286d9003213dc6bc845b07f607a431c81fb83f611dc29e41f1844a065c51f86d900362a8c49a821703ca07a43398679099e1c4c46f8af1062a39f416a8a55144e07c499f410b8216237a112c01b0e9507ee0f88a55032e28fc05d801b1546028c51380db13e2200408e41f18db2006c5518dab04ea0e843398aa10e9a28346208ae501b227c20cbc1970e7a07c40cb82670c1e370411b84170eb107c60cb8267137e08940f8832d036e13f4921863e83e3006c55181970b4224ec50682f503e20cbc4f881c903f62a8414782cf188223a4475888d0ed223f42f041fb85ea07c419789f103920b9c50682170e3e065c2d0893b15420a3c16788e711d223ac5d4888d0ed243247d283e918ee05fc3a941f1941a08dc10b822500362a8c0cb8267137e2a2c2d0893b144e1c3c05188e711be29545d48b7728a21d9453d8aa1059e092c0f881ff03f62a6c3c886170c2610143218c3114d216547ef80c885eb089400d8aa3032e099c54585a120820c9a112c73d032d072e18f81ca832f0bd45068217032e295455080a3059e289c14788e711d608945d487690e82092c1d0831d03da326476542f59542065c52a828f044a1d0417a831fa4ee115431f42f5832e29540518a2711be23ac5bb8769044a1d041d082f513e2426c1978a8b0652039ca398c7b19990bd66b38a0c844b23ac3b488e71a96006c55180a3144e24ec35a86e30dca15040078cb3141a27c476d8c41038b206476e419780362a8c49d8df907863594371800f1542063c92d8a8b044a0cb407381af02062fcc4f883670e9a07241c69219144e12dc38788df11d223ac5bb8bd10ed2065c0e28696844b006c5518d651bf21b8c0078aa10786) (ReplayFast.packedGroup 6 0xc5138aa7032e2a7464d8409081e239c6a58aa111ae22a426e85e3065e032417182e501461b2c2cc85450cde0b340ca40c9954e065c54e85e3003643fc55140c785ba0e8c3b383e307c20d3c1a68157038e029c13f8b43194a232a060caa70006289c33d808100362a8c014870b11c2203c06087050bc6179406a8a9d153e20dc0cb8d7f147e19cc52a82550b250306014801b154629ec38588eb0ed2237c5bb88e7115223845bc8081022e000c5138aa71276165441a80c1147e42c416f80c90b32031a064c6911541031e2d987e10f36032a060c01b1546165449d8197065e2a740608a8b2136224c10b83a10a822da41f183e1231613640e181c7055221c2060c197153a006c551859512762d3406080c707420c9c19280e7042e151c0108b68818f0f848c590f70a8a18ac87882a916d103060e182ed07c5028e22483d901910206001802912b62a94513836700362a8c53d85f7154e24ec38788e117b216642ca87270cf62a840608a69018e0dac14580a329a60202063c01b15462a9c552800306ce2a84393867b005229ec2ca85990e1e237c49d87530a8a0f643f287b300362a8c38788df15e2239c6a588e1101e2f6449d80c70bfe0326204876a818f1c142f185e5153a065c51f83a30ece43b413180328183315c79891570bd20a2c3ef40a3944e295413e85f71866433c9098a0d0426237447a92cd153a1b8c228863e805300a43b2405d859e310476e8367103232dc381402798820d0476e4005898a1042001caa700362a8c49d8027153a065c51f82d500062a84002870d14f6237c41885e50345001638788e117ba2f64690906117ba20d42ca85e7143e03246184003954e009c54e80c7154a2a6c550828f11ce352c001800500ba06cc69980a314d23e6450686b50ea1028e00d81ab1545017654d801b15462a840d68a9b0d3a2a7c14788e117ba065c51f82d514f616540db805c800b009c54e8a9b154e031c5528005014612dc14788e117ba065c51f82d5036e05f2051c0a324362952002caa705ce028c52a80c7154a009c54e81971536001454f800315420a3c4708bdd147e0b5449d81d3036629ec41a85f1036e165406041b79dc62832001c027153a2a6c55380a314aa031c5528aa1051e23845ee8197147e0b54173893b0cf6000c0028a9f0d061a040be81d3005220d453d85f11e3a22020bec2e7014629540cb8005153e017614788df16ee2bc44708bdd032e28fc16a893b1ada1d9454587cf14f63bd48988f1d02a5001636c8167125a19cc13a911309ee3a341fd8202800719ec0518a551542065c0018a9f0db2059c496867304ea027c1ff911280072a6c33d8197147e0b5449d86830d020a3c47088e717ba20d46a586530006017453d4003800a000c060cf1d0ec21e1202ec11b14d2452c5064027818e2a9400d8aa3154e009c2f5805d15421c3435b868111c2239c45888a91a262c0410b92310146295449d82d905b60b5451f83c3065a054412a866909c60fcc18b849880bb006c551893b01820b6c02e8aa08183006c9188aa280bb17ac38686b700a62384473850f0a1622c44548e590cc2344c58083f30932077418b402780362a8c0518a55154e24ec0be8aa10e1a238447388df11d62f746a58af10ed2235c01383a10786229c51f82d518e6445c63f822900ba20d42f6861f0d0a1be4287854480bb1c3446f80f310621b5c30f9084804f2a9c00d8aa3018e2a9454f817d0e1a23845ec81d7004e1d8434e8a9b0bc6521c3004027836e006c55180a314aa2a8438688e71a96235c475876911be2ddc49d802705b20b6c16a8a3f1aca00d42d08a8b0a86151c39f81c3033e0f8a013c1b700362a8c38688e117b22c640f1802714f603043af8a9b0d3a01720f1c16d29b1075e553801b1546028c52a80c7154a2a7c550817d0e1a239c6a588d711d61da445488e117ba2f6449d8367243212dc0eb86b516521d4463e86f90df6063c28582cd0ee619bc33588a70f9220ec3ea807706f60b546f282051e3a178c2ff8f3d0821075e0518a55072248645828aa700362a8c0518a551b5612dc1b38aa10e1a239c6a588d711be2ddc45488e117ba24ec581867104aa09cc25084a5001e027c0c78b1115161d042d08027049e150c53d873f0882166416c85ef224e078c0fa822682fb031c5538aa100362a8c0518a5512761c3446f88eb15e21da40eb817d07420f141e383c31982229c1f083e32316271451f82c70386136416a8c730cde1bf458c80a11e1d05f60eb801b15461c34475876911ce22a454f8aa5127632dc0be86b51652063c0f8870505b20b6c16a8b250c4a188c51f82170e7e441c54541f1814629545529219096e23845ee8a9f12760bc40f8802714f507c614688e117ba237c78e8b810b6d05f65528a9f03ae32dc0f8874103ae006c551870d11c22f74178828d1632028c52a8aa5243212dc46f8b77153e24ec2d081fb15164d847b8817d0b6616dc0fc86a883f7028c52a83910b9609cc89f41f180362a8c0518a550e1a23ac3b488e9111a237c5bb88e711521c1416c82db05aa2c9451f8d650b4207c416285ca83e324ec5458543223e070c39f405d8146295402e835e836f028c0db8a5483af19ec3b08aa4836f0254594405d8ce2006c55180a314aa09cc6ef870d11be2bc449d805117e61d0451f85a10b96)) (q (ReplayFast.packedGroup 6 0x62c03c802b00b2025c82f874314f20e2c742808b037203143968a7f27ea299204bc38b011b161c00140798716062c02c8003037e025c6998079011a1d0c04587a308c6161c4998a7f14f2075c4818d1c811b0e2c00180e307420f0c046808b0526208c08092c881c701641c58743011639fc0718109064a0ccc080910482130b1411e41018d7e11e2071c0030526030c39680e712060c9c1968bc30666085ca7c91050c7a11e203cc38b031634cc04b86b5017208f403c808d065a0c941998743016e4e9c739408d8716000c1d083c3011639fc39a89031786161c9e140798716062c6998097017208f403c81f3009602341e08dbd001e13d4246848907fa0e6205cc3bf02110236196807903e6012c04b818b011a4c2c0a880b707fa1c64849409780f206fc1c5818b000634cc05c87430116173c0718973012e1ad408080e701860a4a080c0790716062c69980b90e86173c0df808b01c625cc04b86db00960c9c19686350e32134204bcd290c6e025c226815d016e0d840dd839103a1038e1c58d3300b2000c3948e7f0b9e20740718333220a161c50493df14c9038e0f1832681730e2c0c5807900060e841e083c304d2022c36d86370862208c1494079837e062c08086451c7a0e2c699805900061d0c38b87150116173c0f18329064e18c431983c100f2318478b80e3039e02e45728e1700d102e603283910a2e140c20180b90319078e05b84010806078c081855724be0c8c33883b10d464d4a0f1c0e711ca023473980c3036a1ad41b08b050ce104061c5818b1a6650241c5818b1a66040438b8151871605441928273047904061c580030e86022c0c58d33016e039c0df864b08c601641d083c125fa39cc481810111362f0c3c6941d0b0e075e5048a2314fa29e40ff877a837f062c02c838b1a6608d434e87170c8242b419480b708060ff4492418b8e86062c02c849511a1062e02c838b0006062c015858720bd062e0df856310ea01641c5818b00c235b4667945702121d0c377418b8d4a2c1410a8d6d0a4e09d4a678ddf28ae41b4191844f0ab6062c10e41bf80b223420dcc0590c8203144688d330a45037e3e29546819f4b1c04d87431cfe1c240d18c75120222c44828d4b00b21d940db921906ce24243b4800300560c2c12a81e906ae0c9438c8333285a037c6d7853d165e108406741b78056026c393867b036609543309357157d06ce169835e819f1c240d18579155a06e44a58a2f14e2236444e8ab71ae206cc54985151b66358c0678873056241842c789bc83674b243fb41ad852a241206fc0df0ec906ae0938a5e8347022c567412585ca239c14888eb0ed22384419836d06820d1c0d1817d07ce0b0c09241a3892e124c440417d8bb615f2092c5e511c220cc5ec817d0249065e2f288e7052223ac3b488e110662f6446f81c90cc60f8c1b6812510620d1c172817d8d52125c2be85a90b4a527443841258b1216ca076c2dd21f9039635e8c0c81ab3e94707854481973ebca4e854481930ca477e91988183152c43040a78d8235ba052c217126902063158ec080bf454c39f400380061ca41124021814a090200dc32f001237344364003805220dc0408a55154e000c01089f080072a9c0018a2700be2a6c0408a550182032400484b706ce006c551893b1a46032c51f870f05ba0e8c47088df11d6203c57887690ece0d341a783e307c209fc05388ca8197065c19780e51a6602dc8cc40c980121a9c1b3801b1546107430b81ed05f6283438688e711d62ea43b48aa1059e42fc765824b20ca28fa060c01b15461c4c5538aa1004227c450682cf1276239c46f88eb1a962bc43b480c1147e0e8c6368da7217e05dc10f836b0dae3b6c8e087028183373490b40219542283400d8aa30e2623ac3b488e9111a239c6a581c900362a8c49d8c411dba0e8440c85e100423b6a040c003144e017c54d8aa700362a8c1c68d23154202041e18bf3018e561438591e51866239c50681ed1752432410b832d131e02d629380b481032a9c0018a2700be2a6c550801b1a4629ec19f8aa3147e1c3c47388df17522ddc04089f1141a0b3c06481ed041a083c060824b042e088c54e8d6d0abe06fc2189113126a1cec13c88dc81930e342e140c180362a8c38788eb0ed20b3c63688e71752352c49d81ed041a092c129821f1ada2a2c2d5866f0c561db402385110e560b346368c1b1db63ed4276824b0147088c3ff408180362a8c02f8a9b0006289c1c68d2314f61c3c475876915420cfc38f893b022e07240518081050e0f9c1d083612b0a349a051c01b15461c3c4758769014502062cc85950ea5017e076801b154602044f8871111d61da402f83671542028e76e8a0c80bf32dc0148a7b00362a8c04089f10e2223ac3b488e917a223845ec81c90006289c49d80a303da31dc18480bb023e03042ff840f081220d40ec80a90b32017c3ef40c18bf630c2051caa100362a8c04089f10e22237c57888e71a962a9ca6d8cd119b62a743828197147e28343a88d8109c20492040c01b154600a453d800301020304385859711c2239c4758aa51a961da40518a0d154224ec16787511b023b2c1f4819505660e840e388dd0dae09540fe87ba818f0cbc1e18dcd17e6005c19340a39276006c551802914f60204060870b11c22f6440788df15e223ac3b480c7147e) (q (ReplayFast.packedGroup 6 0x17dc00b800b017e395c02c8cbd05aa2e540978a14817f01b403c8029005603146cc801701fa002c05f8a931086285446c943519ea03c4026800319e622aa05fc0c500f2005c00588a3019e00347fd80be819f00a403680791b32031407e80170016228c5058ae7123e284c298809b00b2000c50082d502c9031603c806d00522ad40158ab7018a04a45089283019e28aa062c06d00f200a455a8ab7002e002c1d7920f142101263a18048810b15a432389a480f31c2403c81a300fb1d0c062407980da005c07e802900161ca41d785fd001a026c02c92fd1cfe240c5e1807d116e151c042886b00f23a6c6f440858bfa003402c806d002e002c16a8e2280fb03f40368029002e002c1d792fd120633ac0159443002e002c2fe800d01fa01b401483af25fa24146a5805901361a540428029005603f40368aa900fa2c72042c5fd001a016403680171c4600a404d80fd00da005c00583af25fa240c40287291cfe1c2416a911718e608a4124878680db038c042867b00da00fc320801702362c1c20f851d10ba0fe44c1823a80db01b4042867b005238ec393800c80db00a404281191c76003401f801700161d0c045802b0136000c07185a70e5a24243b483670a3a01b401e83af07c24eec167812f8cfa284a08cc0850cf6038c01f811b0c822c1c309841f0536084428e885c810b0214320803f01c6046c28e802f1dce109c00b81490a421d9442e8865005204643a18f29268a06ca08cc3d524321d22080c51f0005021607f874301fa005c01480ff013639fc015808b0e5a24146a580e3001601b401e935b05aa0ebc0d6808b005200ac071803f002e002c3228e27042e481460b808525561d946ba83d481fb147401f40e380b21d2402c80c5809a02e204bc9e32246282a044cbc3011101b600b800b0e86022c014802b013604bc48188050afe0b5487189090ed224044588bc30ff2000c164806d0113448c3e285e513ed01b616a8b5b15222a4c4f78b2f12b20ebc63f88a707760aac36e403f812e0e2c0018029002e002c01f800d00b201b40459201120a352c541802b1412417c08c8dac80db00fc3a1800c807f0e2c0624039944602b44538021198203347a680fc805300e4014803e807301b46b6803900b200a41c58003002e002c044872706ce1d0c04583af18561a54484876907c20b3c2c38a0881331d0c0d1408980520e2c0f740798c36022c0718cab1202245a01cc743160a005c01c866d135100e60368b0515ca35b43a1805900520e2c00b803901120264080815906c100e65728b0500da00a403c8273007205540ae8361016614ea0aec74300b20e2c00b8d6d02030fac04580030016040407182d505310406005911308620a4c1d7882281c739fc045800b10d6245c48187ab100a2f0c23c8001116e438c2a38f61077901e6014838b1af2100c33c406d80520e2c00b801904ea038c5828ae51bbe334c0aa874300f201b2071c0290716000c3a1808b0b4e00a41c5800304ea1d0c04591950922361c6678d3300b2117448088331fa215f40a1930b262e498c6ea86ef01c6095c2b18bce81c7159c2ad84530b9100a600b80e302021ad428e851f00521d946ef930b030a050c07f874315ca022c7c99195025e12447d48900822b0d24594410192be038e3b280e306ba147c29086a100ca18bc0d8801700f235e410e80990e860402071c3a1002e002c28f80e30eca09d4669851d022a0d448ca8ccf262e361c26684cb0d6a4b345a0808b1cfe1a543778737160e240c48288051a96023c10b8635229e213c0a8ca212296280208ac76519a62c1407f4101a44e1df408a40ff8bfa0032071c51f0006033e02c804880f32ca489a401780f2147c00b87430173000c024c58b0019005e03c80170ec900765058a6722962a4a00bc0c5001a01e400e80171f261474071807d009209d43c480b90d590126006802b011631d44818ceb12121da44828d4b259e040458e80491cf20ccc8a582cf04420c94537892f0e020e8457d861c80932c747e98e790cf6452c167872713d60d9c6424017803a01e4062800d00b2000c00b83f100561474067896b009200f438b813e819f01e4062800d002e0fc400e864509fe48141df92ab054a4f12024d385011625ac38b8da50651005e00e80c5001a01640458003067e023c2d3801715520124508408fa99e2d249cb821480932adc01589811569005e00e80c5001a01640458003019e01245a494cf002e24045ec89051a9622c403c8531011e280450a8a0f123e1afc3df8a130cfa264c0169022809324146a589011162016439380490d4a0ed200bc39106b2005c19640cf88ba31d2047c01d018a003402c808f19a62d24a67408f818a00340458c751202241448488b11a961da402483670722023c1b283a119823b2c46c408f80f214740674049a58e1c9c5e581b6803b031400680590006022c03c8217046e07a47c9851d01fe042422e808f1202241433d8b051066352c6ef8cd306460c740a1857d092219e435a801d00924ef4556401d945600745084109811600ac63a92d125963a2c482863d1a96421a080d2cb13762c7207fc0c500f2003428e85cf03d2079411b801901fe01f490e86e708be1c94353842f0a2e12cc28140ff80f204543b28275011d038e08d80fe818b162c00140b981721bba03cc38b106e) (ReplayFast.packedGroup 6 0x90c057405980da00cc00b80790096147404280590662038c09f81e503d208cc1838cb501ba2c0c45c8bab02224e9c3a1820880b303fc036851d0066005c3a1808b1312016497e40798a3a005c09380890e86022c03680330162002c03f831b0856210c03c85b08163348c198864b01c61c7429c8987027d02260198571017101fe0458017131201fa02cccef00b101fe8db805880db02c4036406f81b615b419a8b7d00fe1602036c06d00dd021e0e388f080df01bc019808b131655e400b8127007a021c53f86bf0185021e037957913160604046406f866a00cc00b808700de15c4044899b01fa34cc57290ad19aa501c8334089818a20da037c749002e00cc043808b133600f401280031cfe01ba043c017011600cc0098749007a266c01280030b4e01be2c38e9d14fd00ce00b80ff006601bc35a802b01e2021c320833511321d0c29289890116000c2d38e511202203c044913f01fb035c6804089802e049c00582dd04aa433c64c834c810f03fc3a180ff006601bc35a802b0fd63ac428e80890a4a021c00140f18d6a00ac3f58017191e115c31c84590a4a062429b406f806603fc0378641237a34e469186cc81a7000c00b81270b0e030e04c8a8280df00cc28e806f01132cb4019406f806603fc00b812700de02246f78743011614940018587013329943bb8a08811300cc07f8d3900de14940018743010f022c2d380c280df1474019c0ff0e1200cc04c405b8cc226cc32f403380b600cc198806f05ee05a40018765052501be019872900b603fc00b81271bde03f403788c316da021c3208dd7013600ac73f8732810f016c07f803300de231c6bb8def002e03f453c8a0b14ce2a4c0938a8d026232fc2188087199a1ad43bb406f941637bc533801701fa2a4c167801d17161ad4015867b053e19cc8678087196a34cc3ba80088067005c093805b075203fc5498a0b059e24dc00588bd0436034c01989ef1bde03f45338a790eee00ac362829f0cde2a340378829118e42fc1b5882080df226c6a3872a80672a4c00b812700160ea445e80d3059e086c3948d671c4a20a441388250fba20144078b6d0f9a3b1c571912b1782085c35a866f0c721ed43f386450066299c8228ad280b702240378837011201bc00187a30112016c0378003002e049c07889ed0e86022c5ce8a0881e301bc04640c38b0e4f8a02dc0891bde00f419a806f0006068400b81270e86022c061800b1312397441188591206241c21880e7100a223406881bd08ea18ec10b805a81a317842c3943e81871d0c04580890a7e37bc19a801700de000c6998e3d010e00ac4a680c31206039c5e18b471756383411c930507a610c4a8b871526a1021e6f78335002e1e544ba80d701a22b94201852f27560e4c65a406f811214fc00b804d00de03c46f780870e92026c23d817b1c7a1c54a8b8cb2810f01343a481a1009a022c00b81271cba24146a589031786022429f80f11bde01bc04d829f0a56150c2a3842d0862039c71e81190e2a3c5c09e808701ae14645728fd682332eec04d803d1bde1c740178c45191e18dc4418fd30db6511433d85b881e30224026806f0116068400b812702d23974480880f12062f0c40288690a7e0224026808b0af2068400b8127001657142cb8b9b0a8e335c2ca8599001a015c07b82a3013627cc320861880df022c0d0853f002e049c38483350662002c4c48e5d05ba01bc4818909049237a407880f9100a2f0c3b4854311b2278c87b80570b2a40a485f83f506d6054a044c51f002e03f429f81270006022408c800b0252190408d85c1001a50044d68b6f111222445e187691afa025a094c1190016000c00b80fd0a7e049c05c87430116262461a8903120a20145e18d4b026e0b24891858d123604a418d8589225e0a0c43141298232002c00b8127186a240c4848769100a03f429f864512f5046607e853f08c9022604480fd839a129a044c53f08ca03f400181a10a7e005c093800b01e227dc132858b001a348c27389e3002e049c16e867d00561d4404488c681fb14fc23280031b6a21ec4058017024e1d9c00540e392ea269c8cc40cf802e2d12062c3d70ada160406d807f1c7902fe2f581c90b460da476e8161105220ac4168bc319d6352c4468f7503c236d47d282c080db01346d840438662005c093806d142a236453881c90086182c0458cc306ce32d40f68d25120634f447c8571070d01b61988e3d17d201b400b8127017e281c4f185110392182c04586bf1a7a241c44685e10b422e3c012957d173d02fe71e8be900da005c0938709005227ac03c860b034501e635f877680530b3c00b81270e12359c64283a906de00a2036ce3d002e049c5088ab714da1444167806d017e03145158be900f227d444488c71ace072464286631b020e9c1d491e70992120c0bf81290b4a2452062ca11002e049c1b48edd27b620244fa40bf80da2adc00b81271052209c41587f91a962c740158079145647c40cd872f1d62003203cc7dd0f5601b45368a111c7a2fa419889f50276072402189d480db1c24036839d034501b6508800b002e049c5ba8ab7059e01b47e78ffd145627d40bc864b237901b6412851d16da0094900800280b3005c093800b05ba435c7638f21279900fe0f38512802f005c01f40298132003200bc0290056031403680791b32))))) (q (q (q (ReplayFast.packedGroup 6 0x32c0ac851d025a28920c4c1d90502152c2a280230cde1f941678261068a06520b0c2c30f1502ae5178041015628a404680290b0e288c08d811d14421c2c21b8d088157142c0148705011a1c3447088e717b2352c0558cd10e0636040ec82cd293a062a055c029011a1c3447088df16ee20cc2fb85a500e60104491867b197a1a3c3488167092215f42c685870156205c51187b3029e0474171800d087a04b2020c08d145601045148a2f0e1a239c45481610d82069c5fc4161833628bc0208a29011a1c34475876911ce352c4708bd903121c7ca9c8923005205840d68cd10bfe1c0c25f85df07ce0fa463b818c835b058451780411452023438688e71a9628ac491868f0d2206b40e3854b0386204c2ef8700835b28bc0208a290d221a3c0cd808d0e1a23ac3b481890e3e248c01483e707d206361a0858d0ea505860cd8a2f008228a4046870d11ce22a44708bd9145654e44918029059a0b1c167818d0d1e1bcc37b808716d22fe40ef81ad0cd626f43e582e106b60fb40b041ad811a1c34474888d005216a42f0418d859e0b34046870d11c22f6466885ff03b213140c5c58d004505de0bb818a819714445d8806f1f5e070c0c640058d861b04409862b1076001464d86910de2032a0d3ca2b0052110c51281a18a3a0a620cdc041011a1c34470953910690636315818b902e2e2a0c4cbaf005106166b6806119be377a087c8e1021e237a00fc5110df21c0400f843900de16a40a8c4c901d716343b9401f8a221c0416382891db611bc2358fe922822ec42d485a50b1a007a037c5110bc216240434041805201045108a2b011a28bc38988df16ee12f44738d4b0a2228040c5815122ae1ad460c867b0ce204749a74041811a28bc5158923005206140208a01059e01bc512871311ce237c4758d4b17522ddc3b4825104a604b46da82210c423b6c3a8828d0c3a16340cf86d680df06140468a2f01d6012c500804114560c3410b8223143a041c037855b1ada55fc2e54185830a03ae0468a2f0e2623ac3b488e9111a237c5bb88e7175228ac491802914020b3c0c48a251c0e04b46da85b508820a642b589e5039231046428f970b1a03ac2f08fa5103212ac2c585510ea50626014855d05310616014808d030a06243868a2f1456239c6a58ba91152062c28284870862344c5168c29145e28041678025140231ac0f6893d049619cc10b82231652441c50e418b940228bc6c08edb0cf61ad460c8673127a31ac01241898052023451781851402289438788e711be352c5bb812d0862121c28284ef1db6161c60c8baf12a2288a0c2c425053105966898d91114a33ac45888c70cbe2cbc78886fb02ca08620c0c70f011905fe37d84c30e0105ee84d82bb112500ae667802a802b15e400a41798af2069a0bac579095d05a62bc84b480b31c1402c416584fe16120b0c5e3093903e600c885c818f03e40ba404d809a031a0aec26704b105661f683e48047008c3ef404f8046013a0aacc03019d04f661680ce8017002c46a413b80162762098c00b049904be0058fb88253002c64f412780161baa090c00b29dd046600588108223002c89e41098016214a07fc00b245103f600591d481e3002c4ce40e380160cea070c00b0679034e0058a16819f002c4a740c980162b02062c00b1491030e0058ac68173002c3a340b180162b32057c00b14e5026e0058a948133002c542408d801628c2045c00b13f50226005864c810b002c55c407f80162aba03ec00b0c9d01e6005864880df113c2a0832c80db172c39e8dfc80b3179c2f4815280af1f9434290450ba50146005804d04dd0126081924280870ff430b403d97e656148f24003809a36d40014033826a2322015c67300a219c2012c00b0e9900760058d0e802f002c3a540139dc61b5a006c7570af9002e03e80cf003a010c037801d0066010c19a8fd900b24b1c01e8017024e0094001802b0b2e00343a1808b0b4e015c0058013021231d410b8903168e419c5e180e707423d4c222402b80660094001801d066a010c7ec8059005600f400b81270242004450487430116169c837404380b200ac00e803d0066005c0938043004a000c2c388370e8602640454043893e0072014c04d0005007607f8743003a016404d8003009200cc015808b0b4e034c28e807e803b016404d8033002e1d0c0458be700b2026c00187430116169c02480330056005c0938e5d120624144848bc319d6352c3b480431cf2007425e92cf005227aa024c04b009203fc2c885f4809300cc02489f500662aa40198a1100b22ad40158ab700f2391a024c06d0006161c024406d806615c2024c06d010a012402c802b066200cc96380170116169c47c890319d6189410b8b4720ce06d428e811101c5021602c8a8113da29f4504802b150619f43a880799aba00a2036c017024e002c16e805908c601b448f8a0f142600ac50a867d02c901b60058017024e0e8c00b812700160b7402c80331616201c45492c7005633d202cc033002e049c036805900f2021453f89ed1506225450493692a1102160198059004a023203cc07900660164012806d1b6200940018017024e022c2d3858713da2a0c1d481c9086a034203cc03300b20094036883700f202140128d33040d021600b864701c101e60368059006600941988837002e345c3a180c9021a) (ReplayFast.packedGroup 6 0x17dc065400d80364b1c08680410052032c06080d1001a02a447388df11d222a45bb8bd1111a36d40968001024619f4348868f00aa019455a89f7033e36ec22082c0824704b46da92c71b062aac55489f31eea1a0c3408443132902a638980ca801b032c197870b258e00a447088e711be22a45bb8db501ce2d641948327042e15041e184d9001a360ca9f400d96ee04b46da88330b4619f4348868f106a2ad452d80a908820f642c6849b0019030602080cb021a006c0148abf12962a4c4218ab7155a1a1c344870b0182238447388df065e20cc4548b77025a36d422080e706520c9c10b83c325f6297432a83d900190306065871111be23a42c38b7717a22234060410d80360104014810d05420f240bd80250b8e4b1c06581250d6a0af415c832d2342039c09e8abf129627e455b8aad14ba28540e4871116d21a2447088e911d622c45e88769024609141f383e9074e0d0c1b686dd0cd104f6065813d127e27cc52b8a0f0e26310447388eb1a961da40e28eda827b019433e80550e1a251c5098a5b11ce23ac1678d4b0ed20fa440c8700824b05ec1e48741024a15541964125846635b2086c01b0082009433d8047005214740ad4065aaae19f41cd40558cfa27dc6208a12808f147401480470dbe2ca439d9107196604341938f79047a0adc00c81e90cee05d403281d1002a0452023c5cb0e82150402a867080572edc193401b80560c2c0208029004a006c1d08541078613640c6825b008e2afc4a58a9314ba04f455685e5142a1c2c87f88df11d60b94171812516ee1da40cb8ec31b6a05841f0413d9a461e8a023c01b04b601040158025031a150437183cb0792186c014813d128e011c54892210b4602ac53740478a821b8c4a3818d04b60e8430d802915561a4434780d10e16168c47388df17522ddc2c6812d0a9610c43b78ccd1426310405589f7008e0cbc6ad81ca827b19f4020802b004a006c0c683a1027a283c62089f311da0d9c66e8170827b01040158025003606342a086e307920f2c01492211a460694149870b11d222344738d4b0a821364014813d0312563453285a30bc2070c0bb418d8192030c014867d00fe062e691814081970324061867d00fd006e02080cb004a00ac33d801b046e0c949c98e550e4e35fc17d91f303d5006e015801b0eca05c2060c001157e2a4c556884313f204b43448687039216342dd85e11b761e740608467110d06262c3802882e300a40adc58700750346548867d151900ee0088a828037010406580250cf600a469187bd0076006c1978cb3275a0c9c921947303821d0491084030086398c828403b804a010433d803b0c5a108ca51403b804a01040658d23005200ac01d87410b42050438788e9111a3b640ad8a7113d60724068415b82821c3c4748bd10002223446f8b7711ce352c3d1897f1762150c0e1843702ed05062c380988077010433d8025019600a469187bd02821b94371800f0c620c94196803b00860bec39341519b6a27ba0a0cd230c220ff405b872723ae0c9a09fc13f016e0ca2065c26720ba395492d800e80df032433f80c28057010433d86d900d60f0c0158bb3004901ae36c867302ce00a4012815d080601bc2a0815b02ea01ac9c9406f82ce015625094a28083010430d808d124600a40378055019628a43868a2f1402238447388df11d2352c5d48b77111a066c0a08a25025a10c44a48a2d126a085c7af84a3025a05447d78d811db6205c7b1850c82a304b4285850f088e21142c6854a8283010402a8a21011a1c3446f8af100de114c03a8a1d028215940a8855b02e235b20a8c0e7020a0c649218c3c8197010402a8a21034200a202ac0550cf600a40658a2d011a248c38788e711d22f246a5888d02a2162451781818a223ebc0c44151811a00a402a867b124616a42d28181145d015651780cb145a023449180290a221c4c47388e91792352c428888d02a216245d88faf0b0e070c0e481890cfa1a0c0bb854b00aa1aec3b788412296011420a418992721aec63e4151811a248c2d485a502a2060694680eb8b1203aa0a8c5a50b52023438988eb0ed2239c6a5858b1466248c0bb81511ce905de3418681038e1e3c2a5819c819700a40c68025011a28bc02086510c36248c014858714460474055c71311d222345d881c30a223ebc014858911d61da446f8b7711ce352c394812d086e1e7c3c187ff05664702037c02500520a640378041011a060447081890db2237c5bb88330c36248c014851d023a1d947038db5025a074c05484310c0a33342be8cf90286333c5828cd280df062c514808d030223ac3b488e9111a237c5bb88e71a9628bc05589230052161c2888a230a3a04743b28e071b6a074c0378fdf019602a4342817705661c020c5c041030223840c486d900521a7435686710342161c511851d0eca409c8294189945a28bc05580410c3600a40c4818b0cf61a04341819b032a28840d0c11b0531065604689230a221c2c2c6858711ce237c47488eb0e4e152c5118d4b16ee22343b48367023a01bc0ca81a90e01066e014818d8342381a0c5c041145e02ac0468923005216242c685871446046c28e8a211c0e1c2c5e48938831322c45ec8a2d145e1c14046892314524de438691390c02239c46f88e911d6352c5bb888d0ed203942c4858d0b0e288c0c486670af6)) (q (ReplayFast.packedGroup 6 0x2ddc5788bc90a62037c07780bb29f604c408e824f0b4604b427984c50b1a186c49c815882631c4c474888d11c22f6472692b50b463b62032c51d002e1c9c33d8d2300c61c4c47388a9026201940d481ed026f4b1c668931082631c4c4748bd10cf600a406f80bb29f61c4c474888d023a168c76c85e519a207b400e40ef826e2972031c06301de04c41b3838d0012348c39281ab02ea1474210809b033e068c014800b00d61d940e980850116072406180cf01a63b7412f88290bc22f0c2828543086204820d1c009033e022c28e809b071a06ac1b381a307524e2c5f8419f81b6067a0bac07f019e02bc0ba8029018614440d3809b001601ac04285e3087612f463789c10b1a358443b8bc3056207240e186c11a96222434f84f0834f057402341758356068c1d4851d0136002c5f8890312122f0c3b48cc30116106c19787650a8e0794a3d415b8cf23bec0ba413182b6018c07780171a4604c2023c5c7008d04c603f8521018600a466e808b0392033c39394d90cf61a9435180dd061214740f6800b01a6484c86781a5059e263c28281ab0262359c414882b1136352c3038751080a1ad429e867901e205d427b812082b7018c0778cdd1a46148439394d915ee037409d40ef80a2032403180ef01b63374691851d0012026c0cf80af01860b44042814580fa25aa077c0510192033c04581c9018605141b3838d0356056c28e81a30136002c0148d2300fe163406988b31dba06944158825034e0a4436b814b01de1e4a0a2c0c30116072402880c900c6033c00b80291a461c9c03f851d0136002c08c81ab0b1a034c4598145017606940d38d67105220ac3d58291023e03bc36b41a7874e206436b8edd052220aa0d2c4b10bc1051645982cf0e4e14740e4830b02560c24357821303da484c25b81d30262359c414882b0fba352c14890c927a607da098c3a127261d0435a8c5910321bfa08cc98f20da0f0c6fa82b51c2901a6a6c80dd0171018e0348d23002e069406d80c50a3a018c1b3838d00121c940d5819f0186034c03e8919010a044e0b386d91395018e06d87290186194403f80c50e4e19ec031856b195214f406981ed080a0b3c30388a117b21f8c3b488c5219231b46c08751043e088c28587fe80c71c9ca6c80630a3a002c06180c5015e144408981ab0cf614740618ca901a601f49098d81118e20140178118822702bc28e809b00fe06a404280d30bc6268a06fc13b07fa2bda034c15b0346348c09780510192044c0d280db01be067c095806881bf00a428e809b018601fc06280cf015e14441688085034e1af435d81ad06ce0e340048131035612dc1d180df0296051433787730f8e357438141ad8a3a1d94654801903ca01f445f41a98a3a036c032812b242601f44d88212834f033c63e88c7118a163444d8bc311620a0c02d81ab0c0207b403241a582b6068c01480c50116147404d800b224621ec67287b1035653cc1c680bb017106868be89fe833f1084477419da4260ca20c6c5e30d822d820b7c5a90cdd05964758769114e05ba09ed2c7019e01fc0648051010a1adc0b240ff81922dcc06940c1898a056204cc09914fa223c66840b18d0a205a016c70b19b62c6c47088e7040222c46a5802c80df48c40d540558d0a04f2028c0c90cf6015403f815b0346014404285eb00de030c05886b700f6030405780ff018a062e21280c3010a185c06981ed1bb903fe06480bf884a147405f856b1a4614f406c818d2ab902fe04d800b010a1adc2f58d610886022c04d808501a61adc01480cf1a46058404680bf035503060ad81a300f6014404280290182231c5e184bd03290306064808501861adc8a580d28173038c182407b82b602e40d140518316015403f815b03460144064867b00de030c058807b01fe19ec30b802900ea03043de9452818301d4005867b0c5a185c069830b0c3600a43b281d304161c9c060818d02c103061b382cf011a14c40f686810d06033c0d5839706020dc40b6813b0a8a16cc08b87d10f3608c412587db17ba030481782f881ff00a403386430c1a06740cf80ff03d601d43de89b7243a47cc393419f80521d940a0419d80520c4c0a040678c26019c0f28ccb13c218e459980e10e765592033c21100ce018ca5a419ba9fa10a203dc15b0346015403f802900f6046c0a0407b8316034c062815b034601bc05880c3011a015403f80c9005219ec05780b900f606ac3939219071e109c30b820309d600640b486e322ce18fa0b4c51902d2135a03dc2cf07460da47e689651056195c03d418b82b6068c02a807f005201bc0c580b0832f16243ab4171896e05c478c41958a3a026a0bdc36706fe1c9c058405180a2005a091cd23071a0c14181958502450146028851d017305040144051805202e402a807f0cf60504028817b1a46023416a80c502c31d9490e801903ca038409f40b980aa01fc33d8161013202e400b8029032a162c058419582f6063601483c30eca48740f281e70e4e0cb41b28391020605e20bdc1ab05ae348c04640b982c2026402a807f018a0b540468d2300a202e20b8c25524320d7a0b0c15b0312068a0adc729002d04f634186810a8904962c38029002d048e1b1917f007d03461c691a1176656148678308819725a406940c19066203c1a9865b0af902a60e381c310e101961c68ca880ab) (ReplayFast.packedGroup 6 0x32409e86b70882057c06480c3010a1adc94180510bc6033c16a82d905b6031434286cb078620e43e980ab114a231409380e5045902ae5ec88b11c9a05c420840a58e1e23ac3b488e9111a23845ec91bf0bfe0ba488f40058e1e237c5bb8543088223ac3b488e9111a23845ec800505da070c5da40a3948a319c0168a42813b20cc52093fd226203dc043c7cf1dea1814354857d0f6e053a03ec511097a10ec2f189c110e635842c48bd90d861b043df80a880d303245cc80d2806744c407b8005006501963478ca680c71c3446f8b7711c200a4298812d1b6a1634830883525920b6c0178a6d00af16d422080b101e900be014870d11d222342c688df16ee36d409688e71a9646a4015401d805236d40968155003a00ac51c8ea714dd00ae0148589176202ac21b879f032605da00ec15514e22afc5238fdf0b1226e416a913102a5005694180d28007133490c400180c600741c98d23000200ac00a841b065e0674073811d0e26237c5bb8002802b018c00e80091a4600040cf802b22421c4c46f838d06ce00543288057009600bc51e83a314a500be5bb80290b4600bc1d18927147212f4055405780c600741b3838d0012348c000802b033e005432891210e2623ac3b488df15e223844078bd9005212dc1f083e300ca24dc5338a8d147a2a4c52988bd038e39f46ff82cd069e0d342a2814d00ad019600e836700c600246918001033e00ac38988eb0ed20f8c1f0838d002a194446f8b7715e200a425b81c7038604b401780651d960b1c1668069237610dc53540698052448438988df16ee04b42188db50b4623ac3b48af101b60f64034853d006e2d644948e7d01ee469c20940699dee14a4744406588621aac05292c8805f00a42d1892b14ba293c8d380aa802b1c4c46f8b7711c22f6401480db002a1d140258847191a101429e811d006e25241878db4802b448438988eb0ed212dc1f083e3002a24dc5488a8d15260ee40434015833e1c4c475876907c60f84474888d11be2ddc4738d4b179200a425b85a31b6a04b40e381c300ca005449f8a6b155a2aac21b802e802b1c4c475876911be2ddc57888e1101e12dc5ac93e905ba43fc00a834c80cb070c4958a5d14b6295c52783b9005f05dc0c0402b803a002403180012242067c06d838d06ce00bc197870f11be23ac5b68b770ed204040158b9307c62a640de8db501ce5302015c3a1021600ac54c8e5d14a500be00e800900c6448469184b7071a0d9c4c481010e1e238446f88eb101e2db45788b770ed22e4c1f08957156629345318a9905ba0cac1a6858d21fe005613f80588003147400e802f002e0e540e880290012348c1c6806300d2108438988df16ee0004351806b0eca047400a812d1b6a10c40738121022a0642000c063005e005c691871311ce352c03282e7001a00041ed81448003018c00e8009002e00a4034871300ca23a45e8800111d61da444688df16ee118c25b836707d24f5c15382ed0b4636ec2f080eb01390196031801d06ce5544475876900c901a600e802f002e00a40048d23071a0d9c031871311ce237c47488eb1a962ddc5e88769000201f4a1680690742028c3518113023a03c425e89eb14e23b7450340a38e26237c5bb802905ce0034098840502760bf4015811c80d35544032cecb21aa278a02ec5090b4a1782017c01d0012348c25b838d06ce018c01780290a3a0194a30804b0e1a072446f88e911d62ddc5e8888d0ed200041f4805d147a3e5c6dd80ea80cb554438688df11d223ac5788b7717a21da400083e107c60b340e481c3038e512c4f389ef02a201644be831121fd015e0ee805680bb0e8c034404b9ce22972017c063003a0e3428e870f11be2db45bb80650201007600e805d01b6348c01780170e520c240f6856b19ba194403187270a7a047433d84050e26012c47388df14822ab450793bb1a962ea45bb82830ea2092c7b182b1014501a64f4912314a5017600e80630e4e53647ca867b0d46037400b8069061214840f690cf18921c4c83688e111ce23ac5ec8d4b0ed2309405c80f129b627cc5568a0f00ba295a078cab714b2284402e89f4817300a436c815a80d301a400e404b96ce181a00ec02f1a46007406d819f0e4e04ac357401d802e348c025801d061207b4173800d00c61c9c0958c490d5e484c38984d511ce14f408e8d4b01724b1c668813e81731c4c46f8b77005203c439d8bb71b81012e05c801d8a3a005c393867b1a4600bc031801d023204dc963871311c2239c5ec8d4b009601e409f85ff080a14e4849413f955a283c6c18750826f1d9400c8237027e0bfc0f5829704f626fc8bb401d8096018c00b8d2315da00bc00e829d0a7204dc357843109a638fa0bac58d00460a1463b81458bbe072438189f8826f0afc041410b8b46169c54c406593122e4c0d08a4d22462a62017c017005201947ca87270cf6018c890871311be2ddc3b2811d021607940f6807d005e037c2d1812d29b63a24964915714d9037e5358a8d097a2aa2032c0170e4e019466e851d01bd03be5379479157d037e0318d230e2623a444688df16ee239c6a5867b005204740a285a3025a3b64744848327a64b22032c51d00ca005c393867b1a4600a4031871311ce22a406f80db0eca48cc654807d242607b44d8813681bf19ec38988e117b230944748bd111be))) (q (q (ReplayFast.packedGroup 6 0x14c39d8765023a09d433b930b0e1e168c24881431f522382029c69d07ed004e00b80150026014c39380892432109c308402f805216340174053867e2e940b680530e1e047447388df11d2352c5bb888d005d014e33d892f14da29c4537870f19fe17ac02988e111ce143c4588d4b1152078403f8b00805f00a42d184bd1b6a04b44a1802b156d004e00b800100820054009851d0eca047490e80f90e1e07b4306872711be0dd41b38b77124201e401b4013802e005400080410cf62e940b68765023a074c38780ef11c2239c46f8bdd1a962bc45bb807902aa00bc5388a07147203946c082d52262004a017c1550e1e237c5bb8af111c22f7401485a3005e16247ef8a15148e0b54898880280ff19ec5d2866102da420c3f2854480b702f4074811e80af0b640b5401d819e014406486b700b5005600e80c300ae000400b8041002a06ac03f80290a3a023a051c14b0ff9023e04285e306d20b5c067809b106a1f0c41388a5161e3c9404e858d0f7e1b5c047868f102e152c315881308862fe2047c5e3106a231445284dd01d61c0a02bc01d0002005c02080150356015c41387db00fe030c047851d0146029c0698fcd21920e8410b9293082e11b2053c1ff01a5028e03f80ff018502761d2902c811f00740008017008200540d58057104e0da406290bf01a5015e00080170082007400a81ab00fe2f74065401d802a000400b8041005214c400e805714ae2aa416b8369155a1c3458c88e111ce237c4758bdd101e352c5bb876918ba3c948e7808f190231dc1468281074a072405383530bba1e74817408f98ba00a428e808e800f076c1ef80070d960b3c45d88130df605fc34d408f83b624fc54685a3025a3dc41ef873f074a3f3202bc01d0002005400b870d11c22f7402b808f0bc647c202bc001002e010400a801d0e1a23845ec8c1f11be2ddc52c80572a6501962f1806480af2974014853105b20b6c28e805680cb007c361806480af294c0968db50b1a12f402b408f9d2e0102032c51100ca0634054401d8002005400b80410052186c00e8651011e24fc52b82d706d21474546870f0b46238446f8bdd106a2ddc62e82f303b604b47b883f50d9e1f02047c017003a000400a851d0ca20104014870f11c2239c46f8bd917ba203c5d48b772672023c690809d05ae0da41ec8969106a0bcc05180a11b6a282a051c5e70d9e1fb40cb93d8813b00a4529812d086224d410b8da0811f2eb452e405d8a2207246e1805d0171007628e801c80630da4387858902c9007600a8001002e01040148531003a00c203cc029025a36d421880e700c755fc03140318e1e23845ee933911d61da4474888d11be2ddc5468a571556168c2c682d718ba0da4a628ef505e6076c7b886850f2e03340e48c7701a900760008015003a1c3c47094bb1e5a20d200ec001002a005c020870f11be2ddc014812d0b4600744708bdd2672186c298802f0182319452d401d94ba53fc55f40158002005c28e8765003a0054018807f0186027403c808e813b010436c89991b562cc406283a119be13dc49a80d3042e07fc1cf4031802a00743b2851d002e047438788e1106600c404e807984ea006400083c3133241b49858b290dbe486458281af08c210848ca832709de038403c8eb4813b00043b28015002e047438788e1106600c4047c23f011d00ce55b8a471b6a031c16a822a806309d401486d9227e2cc41c8849119a6050c2d1857c802b0074231851d002e000402085310062026c055851d002e157c01880c9025e014400580c300fe00743b2800100820054218845119be003c01982371b8246cc034c10301c100ce04d80c505aa338a00ac033199a1ad400a4033818a2ee406940318a3a000438788df16ee047400b80290eca36d45ac80e7025a23a44468af111ce22a44708bd9003a118c0e980410a6200c4034807d00662aa455593fd202100ce9638033014501f601483c3065a07a46fa83650722153c0bc40338b460b544a48ab5088200ca034c12d17b22ab455f8ab70b1a26e4220901105b61a142c4854480631c3c46f8b77005204b42188db516b2039c2d18af111c2118c19f80410c36157c03180311556163404e403180520104034861b0e1e237c5bb812d1b6a2d642d188e717522384231853100fa045c0608a4501ee04245098bd90b1a1624018407d96ee020c16a894921f501a65568abf1d4e291a031c2370b0500763b2851d002e00040208029003a01a4067807f0136030c00580af00fa021436c8063204e2cc2034c01d0a3a005c014811d0e1a237c5bb8069025a10c403180df0e1a237c5bb80291b6a2d64073812d0b4614c40178a6d0bc600145b482170fae362451c4069805204b421892c900c71b6407e401d8a3a005c00080410052007403180cf00fe026c061800b015e01f40424063803a4b1c28e801700020104014811d0e1a238446f8bd916ee307c06f85a300c5007600b80010082007403f80c300d202ba00ec0170052047400e893f14d6036c556401d8002005c38688e9111a237c5bb8af111ce352c4708bd9023a186c28e8765008200a4298801d0b4636d40968b59005e29bc060d1390772030200ec61b03a600a44218db50b1a039c00e83c31b81037601480db8b4600ba054c0a9017316342f0854b02dd02ae03f80850bc600a406180cf00a2) (ReplayFast.packedGroup 6 0x28ec38688df16ee2bc4499802914f204b42da84410eba1fa452840118db2059c3398149126a37dc9a78321204d003600b80290b0e002c0008a81150628ec38788e111ce237c4758d4b11522bc43b4800d0022061c53f40118002005c0148a3b0b122a0c499861b0022294444a8da7002e00a416e8ef5101e1f3c41a804b06ce0dac40d87270eae1f4c33d835504ba197400e4011871a35fc0098ba4801b00040058017005228ec38788df16ee239c4548a83126629e409680dd08622994504931314fe190c3de8b8c8017005c01480010066005c01485870002005c005870b11d61da44738d4b11be2384014800d002229442c4858d15060b9c1ec805102ba04340238a7f111e536c3928ae5106a37344f6802702e9014600680110002294400b800b0e16237c01483d916ee239c45488e1150624cc53c85a3025a36d40288a7f111e46a45a68441106a03d417280b080a300a4096843100f201ac2948403189202cc626400d802e00a4000800d0065008e1b58544801b003400b800b005200042c38029126628ec52885890e160e8c16e88e111ce237ca98880f10a22bc45bb8a7f1b4e1b6410b8935086204b453c8093003235ecac68a6504aa11ac1ec834d06aa3cf41b58756801b005c0148001006604940008a3b00161c2c46f8b77001a35fc33d838d001653640008017005216242c6870b11d61da446f8af111ce22a46a588e117b22a0c499809516520b9c036907d0e82003c1d084d902ae014453f8099026a0df4410802280a30e346c28d6d03ca060c669400d9afe1a941c694d90002005c0148a790b46335c4f680d718661ef4109400b802e00040058011005200cc1738189001a2a045418a510e1623845ec8c8d0772179438588e9111a237c5bb88e71a9624cc014858d0b12043c35b8a7f00ea29e409685a30f3e0562008c01700020e341e1804d01a1002e00b8029000200cc00b80290b0e000400b80290f461c2c46f8b7711ce22a46a588e117b22a0451d85e519b632341dc81ed001603b4528400b9afe0e341818c33080a00040088a81002e00a45e5800b1412466c09993131b02455c53f85050a1e56340ac8dc9090d012e16e809d217e0d3c0a68406809300040a04037800201ea019c58714f900c634e86730ce224f49a78c6a805f0554491401d8ea208ba00cc4530c7d005650492d52191004e6b691e5041a035c0718302801752fcac290808003000400a8013011a005c00584250236006434e8c6b130a07b433986b516521b8439d818f1ef20074062832500d20cb200ec0c301a60b3c08d8085019e0b540c5822304961f6c3ec87dd17ba2bc446390711dc608ac20687008033046c04280c30052033c02880c90bd61adc06993d3118e23144678bc319d622c43b493130cc2031405f807f011614746b3809b055a3e5c6898fe500bd002e28e8013002a005c0618019003a021434e800b015d007634e80368017026c0058c4f10ee21446a484050112184200cc013015e005c06180290002023402880c9005e06ac00c80850bd61adc63e88c5101e22c4051858d003900660008013005e005c02880150186147404681ab06d202bc288800b0eca00640698d81034a233c0e4876901163f3485f83a1018a08dc6e091c3009239a2017c0130192014405780c3005e02141688194805f00540098017000200bc06180af0a2201440698d81119e1da41678029011a1c9c0bd921907c2109c10183a10c2e00640f291c302d100be00a80170026014406180af0a2200045d2851d0eca026c00580d31b02069446381bd03922f0c04580d9005236d42a180e70862018c08840138002005c0208729002a004c0178425023600c434e8c6b130a07b4339870d0d6a2ca447088e711d6063c5ee8d4b17521da499c8c5d14b2297450282cf0ea23b6c125850b0442088c03b899e8063147400a8001002e00a40208013005e00c408d84250e1e238447388eb17ba352c4548769267200cc16b836905e602ec29e856b1b5e48c4078403394b2296c5298a0500de1adc2c693d305b20b6c7ba80548063046c019402f8026000400b8041002a00bc018851d0e1a23845ee88df16ee00a40258c5d03da0224406404b90fe296201bc51d0db219cc0b39027126a32440a4402f8026000400b8041006200dc28e870d11c22f7499c88eb0ed223a444688df16ee239c6a5880f005204a416b83690146027458c804b0b4600bc0968f71106a29b42f7873e8097299c547870d11d2223447388511a9600a406e801f0d6e2a4201bc001002e004c018804100672adc52e8247157d00c60098001002e010400a85f70a62186c28e8765023a1c3c46f8b7700f233e4018870f11c22f7499c88eb0ed2237c578880f005214c401b80dd149e00cc51c403794a628f41b48c5d074639f485f81d480631c3c4708bdd267200a40258a4700622972019c3a30061004e0008017008200540098425023600cc34e8e1f00a631ac4c28b290e7607b47bc807d06ea025401b8367124101f6951832c806700540098425002e000402080330a3a487438781ed06ea1c9c46f856b06ce058449080828067005400b801302360004020802922421c3c47388df11522bc45bb8765023a074c2d18db5025a039c5ac807d006601fc04195c7012e4c4c87d407f884a15ac07d4013802a005c01480130d3a)) (q (ReplayFast.packedGroup 5 0x454189330e1e237c5bb8af111c220cc002861b005229e42d1858d01ba44c46da854314ca03dc21886430c6e18ec36c82171502369c0434005802e002c09280170052163400080170012010400c8015000a1c3a009c10701c1001647088e71a9622a446f8b7711d222345418a7d00522f64428893314fe2f746908065000a29e400d888f11d61da44199061003a20d48e782db0026063c03880730b52070c59480a51f4a00d42a283670d0a0f8c1f7817280272384830858911d61da447388a911c220cc2a2854b0f661a14409814f23a62fe421f83f30ee618ac0be82af07cd00165ee8bd914fa348453f888f126600a42d1812d0b1a00142208f110b66015c009401b950629f44998a81007600b200ac1250002006453e80010012005c541870f11be2ddc4738ba90052006c00a8935086204b40ae8a7880372a0496a8cda8033002400b80010046010401480190b0e1c3c4708a3b111e532a00cc0290b0e00bc51d8a7d00820b54541861b0e1e23ac3b488df15e223844078029106a41842f380190036294200cc02900821c3c46f8af116ee2a0c4708bdd05aa43a40138a790db2239c5d480190b1a008200cc019002b085c00a40218e1e237c5788b7711d2223454188e117ba0b54874802714f223ac3b488e710a25634532858905aa43a42a285b300ba1d543b8802b004202841d091ab1b56085c933809e80570b540a38c13008a17ec2384027a26216342c480588047002400b8041005200042c38a8114763a9c53e401d911e473c528401b86d20e8c0258da68027223c41a400d8b4a05ba004c009006d002e02480288013005c014800100160034009869d034e1ef40b1801b215a007430c80890046108c0048f948047257478a840304ee02dcaa08672803b0e34026898e8037069c36c806b02ce35941c684f91c361742009c70b002e00a42c388eb0ed2239c4548d4b001a0074005801b002600044998a8114fe294454184e91602085c84d89ed228a282462088191db5007600b80290b0e1c3c00b800b000200a453c85a3001a006c528801314fe4bc4540893311c2239c46f88e9106a22a45bb888d0b1a0b94171812d0882282434291e10e7e070c7618fa50045006e00b8001071a0f0c026906d17e600f409182b7007e41f415a89bf016a0cb2009c0170052161c0008017001a01d4173801b001629e438780170052000447388df11d2352c5bb888d0b1a04b46da8a09150600460008431002e00a42d189330c3600ac3a88a650d6a190c31b400d802e00a42c38001002e002c006869d002229fc38688df15e2004c9fb838d0309004e00080170016003434e801114fe) (q (ReplayFast.packedGroup 4 0x5414540869d002a2c64178832b03da203400d81db18d617b400689ed003200e400e83a31c3e294200cc58d0031007651d802914f200e42e583a10e821ad4594801f020a2994239847d0331006e00790fe8033168c2da91231ee2020200ac0050002002c38788e1001e5414540801386ce3e52007c0170e1e237c5bb88e71152002c0148587001d004608387bc801f005c004804105ae0b5438280050052000453f8a83147629441e1801115021a7470f800f14f21ef46da80e70121004600b800900820b540008a3b05ae29441e180291602085c8d9832d01ce36d40098a78801f35b40308999001e1ad462f91068017005c01485870002002400b870f11d2223446f8b7711ce352c002802912662a0c005807514f2168c2c680dd1b6a150c53286431412019c33d8010801700040048017005228ec00580191502163400a4019800a002400b80010db23e64018401580822a0c0148a3b05aa1c3c4708ef5126623ac3b488df15e2186c3e7801500e20eb463680ad062a0b3c0798406802b24cc38788e105aa20d4474888d11ce352c5ee80150b4a162428586bb0bc2421476d8701009e0f7417840158e1e238416a88350e1e23ac3b488e71a9603ac21984850ca61c02006c1c900b6370c35486cb0cd6003428585e08017005c004804105aa) (ReplayFast.packedGroup 3 0x25006e005c01485870012000400b80410e1e23845ee800f27a223ac3b488e9111a239c4288d4b001600142fb80290e3e29fc541800d002a194434e801316320bc405d81ed18d620340018a511e4a32ac00c819b08fe11f48e78a09228a0b3c77183e9000e06f404f80110271006656a84190d6a007c5324003800a31ac34e80170786010c00c8ddf0006465200cc0b70121004e0098004802b000453f9011150100360058001150629fc004801700821c3c4708bdd001e4f44475876911d222345e888df16ee2bc447388511a9600140148a3b0456))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h52 h58 h59 h61 h84 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,(R Z4032 u84 84),Z863,Z863⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z309 71),Z3749,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1842,Z2756⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,Z1312,(R u71 Z2004 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3960,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1496 32),(R u105 Z2315 105),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3612,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4051,Z905,Z905⟩,Z1730,Z2613⟩,⟨⟨(R u1 Z370 1),Z3783,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,(R Z4136 u120 120),Z1110,Z1110⟩,Z1881,Z2786⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z3906 u84 84),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1356,(R u121 (R u105 Z2098 105) 121),(R u46 Z3178 46)⟩,⟨⟨(R u7 Z704 7),Z3978,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2382,Z3424⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨(R Z949 u84 84),Z4070,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1760,Z2675⟩,⟨⟨Z431,Z3825,Z431,Z431⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,(R u46 (R u6 Z1920 6) 46),Z2812⟩,⟨⟨Z579,Z3926,Z579,Z579⟩,Z1429,Z2188,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u48 Z746 48),Z3996,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1572,Z2401,Z3467⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3690,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1798,(R Z2722 u61 61)⟩,⟨⟨Z469,Z3859,Z469,Z469⟩,(R u57 Z1232 57),(R u7 Z1968 7),Z2847⟩,⟨⟨Z622,Z3942,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),Z2253,Z3331⟩,⟨⟨(R u1 Z811 1),Z4014,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,(R Z4037 u84 84),Z876,Z876⟩,Z1701,Z2579⟩,⟨⟨(R u71 Z313 71),Z3760,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4122,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1848,Z2760⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,(R (R Z1320 u89 89) u122 122),(R u48 Z2016 48),Z3052⟩,⟨⟨(R u70 Z673 70),Z3966,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,(R u48 (R u46 Z2331 46) 48),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3616,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4056,Z913,Z913⟩,Z1741,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z382 1),Z3789,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z4147,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1890,Z2797⟩,⟨⟨Z556,Z3910,Z556,Z556⟩,(R (R Z1372 u89 89) u123 123),(R u121 (R u105 Z2106 105) 121),Z3211⟩,⟨⟨(R u71 Z717 71),(R Z3982 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1538 32),(R u48 Z2386 48),Z3433⟩⟩,⟨⟨⟨Z164,Z3651,Z164,Z164⟩,⟨(R Z972 u28 28),Z4074,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1772,(R (R Z2695 u84 84) u120 120)⟩,⟨⟨Z440,Z3829,Z440,Z440⟩,⟨(R u32 Z1174 32),(R Z4163 u120 120),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u46 (R u6 Z1925 6) 46),Z2817⟩,⟨⟨Z593,Z3930,Z593,Z593⟩,Z1439,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4002,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1578,Z2424,Z3489⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3710,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4104,Z1035,Z1035⟩,Z1812,(R Z2726 u61 61)⟩,⟨⟨Z477,Z3863,Z477,Z477⟩,Z1274,(R u7 Z1976 7),(R Z2854 u120 120)⟩,⟨⟨(R Z631 u69 69),(R Z3946 u84 84),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1482 32),Z2263,Z3339⟩,⟨⟨(R u65 Z830 65),Z4018,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2497 57),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u84 84),(R Z4042 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1715,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3764,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z4127,Z1079,Z1079⟩,Z1852,Z2766⟩,⟨⟨Z522,Z3898,Z522,Z522⟩,Z1336,(R u48 Z2028 48),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3970,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1517,(R u46 Z2335 46),Z3405⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4060,Z924,Z924⟩,Z1746,Z2627⟩,⟨⟨(R u65 Z399 65),Z3803,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),(R Z2803 u120 120)⟩,⟨⟨Z563,Z3916,Z563,Z563⟩,Z1405,Z2117,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3986,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1543 32),(R u48 Z2390 48),Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3656,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4079,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1778,Z2700⟩,⟨⟨Z450,Z3833,Z450,Z450⟩,⟨Z1186,Z4167,Z1186,Z1186⟩,(R u70 Z1944 70),Z2823⟩,⟨⟨(R Z602 u5 5),Z3934,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1452 u61 61),Z2205,Z3318⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4006,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1583 u96 96),(R Z2430 u112 112),Z3498⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3716,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,(R Z4109 u120 120),Z1043,Z1043⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z484,Z3873,Z484,Z484⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1991 71),Z2862⟩,⟨⟨(R u6 Z641 6),Z3950,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1486,(R Z2270 u112 112),Z3353⟩,⟨⟨Z847,Z4023,Z847,Z847⟩,(R u1 Z1650 1),(R u57 Z2505 57),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R Z4046 u84 84),Z899,Z899⟩,Z1722,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3776,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1874 u5 5),Z2777⟩,⟨⟨Z529,Z3902,Z529,Z529⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2062 u112 112) u120 120),(R u128 Z3097 128)⟩,⟨⟨(R u7 Z697 7),Z3974,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1529 u96 96),(R u48 (R u46 Z2342 46) 48),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3632,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,Z4065,Z942,Z942⟩,Z1752,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3816,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u71 Z1152 71),Z4155,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2808⟩,⟨⟨Z575,Z3920,Z575,Z575⟩,(R (R Z1423 u84 84) u96 96),(R u105 Z2147 105),(R u128 Z3245 128)⟩,⟨⟨(R u71 Z732 71),Z3992,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1552,Z2395,Z3446⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3663,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1011,Z4084,Z1011,Z1011⟩,Z1789,Z2707⟩,⟨⟨Z460,Z3840,Z460,Z460⟩,(R u57 Z1225 57),Z1958,Z2843⟩,⟨⟨Z612,Z3938,Z612,Z612⟩,Z1457,Z2214,Z3323⟩,⟨⟨(R u1 Z800 1),Z4010,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1590 32),(R u48 (R u46 Z2437 46) 48),Z3508⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3722,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4113,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1835,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z493,Z3877,Z493,Z493⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z1999 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3956,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1491,Z2276,Z3373⟩,⟨⟨Z854,(R Z4028 u120 120),Z854,Z854⟩,(R u65 Z1670 65),Z2548,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,(R Z4033 u84 84),Z866,Z866⟩,(R u105 (R u65 Z1684 65) 105),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z310 71),Z3756,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),(R Z4119 u120 120),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1844,Z2757⟩,⟨⟨Z506,Z3883,Z506,Z506⟩,(R (R Z1317 u89 89) u122 122),Z2005,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3961,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1497 32),(R u105 Z2320 105),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3613,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4052,Z907,Z907⟩,Z1731,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3784,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4137,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,Z2787⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3907,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1365,(R u121 (R u105 Z2100 105) 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3979,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1535 32),(R u48 Z2383 48),Z3425⟩⟩,⟨⟨⟨Z161,Z3642,Z161,Z161⟩,⟨Z952,Z4071,Z952,Z952⟩,Z1763,Z2676⟩,⟨⟨Z433,Z3826,Z433,Z433⟩,⟨(R u32 Z1168 32),Z4160,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1921 6),Z2813⟩,⟨⟨Z580,Z3927,Z580,Z580⟩,Z1430,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u128 Z3291 128)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3997,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1573,Z2419,Z3483⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4089,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,Z2723⟩,⟨⟨Z471,Z3860,Z471,Z471⟩,(R u57 Z1234 57),(R u7 Z1971 7),Z2849⟩,⟨⟨Z625,Z3943,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),Z2257,Z3333⟩,⟨⟨Z814,(R Z4015 u84 84),Z814,Z814⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2490 57),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,(R Z4038 u84 84),Z878,Z878⟩,Z1705,Z2580⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3761,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1074 6),Z4123,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1849,Z2762⟩,⟨⟨Z516,Z3895,Z516,Z516⟩,Z1322,(R u48 Z2019 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3967,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,(R u48 (R u46 Z2332 46) 48),Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3617,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4057,Z916,Z916⟩,Z1742,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z385 1),Z3791,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1122 7),Z4148,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1892,(R Z2800 u120 120)⟩,⟨⟨Z557,Z3911,Z557,Z557⟩,(R Z1373 u123 123),(R u121 (R u105 Z2107 105) 121),Z3231⟩,⟨⟨(R u71 Z720 71),Z3983,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1539 32),(R u48 Z2387 48),Z3434⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3652,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z973 u28 28) u52 52),Z4075,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1774,(R (R Z2696 u84 84) u120 120)⟩,⟨⟨Z442,Z3830,Z442,Z442⟩,⟨Z1176,(R Z4164 u120 120),Z1176,Z1176⟩,(R u70 Z1935 70),Z2819⟩,⟨⟨Z596,(R Z3931 u120 120),Z596,Z596⟩,Z1449,(R (R Z2195 u44 44) u59 59),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z766,Z4003,Z766,Z766⟩,Z1579,Z2425,Z3491⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3712,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4106,Z1037,Z1037⟩,(R (R Z1820 u44 44) u52 52),Z2729⟩,⟨⟨Z478,Z3864,Z478,Z478⟩,Z1275,(R u7 Z1977 7),(R Z2855 u120 120)⟩,⟨⟨(R Z632 u69 69),Z3947,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1483 32),Z2264,Z3341⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4020,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1640,(R u57 Z2499 57),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z894 u84 84),(R Z4043 u84 84),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1716,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3769,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4128 u120 120),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1860,Z2768⟩,⟨⟨Z524,Z3899,Z524,Z524⟩,Z1339,Z2034,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z3971 u120 120),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1525,(R u46 Z2337 46),Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3623,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,Z4061,Z935,Z935⟩,Z1748,Z2630⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3805,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1130 7),Z4152,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1903 u69 69),(R Z2805 u120 120)⟩,⟨⟨Z567,Z3917,Z567,Z567⟩,Z1411,(R u46 Z2135 46),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z3987,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1544 32),(R u48 Z2392 48),Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3658,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4080,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1780,Z2701⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u70 Z1947 70),Z2824⟩,⟨⟨(R Z604 u5 5),Z3935,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1453 u61 61),(R u105 Z2207 105),Z3319⟩,⟨⟨Z792,(R Z4007 u120 120),Z792,Z792⟩,(R Z1584 u96 96),(R Z2431 u112 112),Z3500⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3718,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4110,Z1045,Z1045⟩,Z1828,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z486,Z3874,Z486,Z486⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1993 71),Z2863⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3951,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1487,(R Z2271 u112 112),Z3355⟩,⟨⟨Z849,Z4025,Z849,Z849⟩,(R u1 Z1653 1),(R u57 Z2506 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3606,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,(R Z4047 u84 84),Z900,Z900⟩,Z1724,Z2594⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3778,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4133,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),Z2778⟩,⟨⟨Z532,Z3903,Z532,Z532⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2063 u112 112) u120 120),Z3098⟩,⟨⟨(R u7 Z700 7),Z3975,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1530 u96 96),(R u48 (R u46 Z2343 46) 48),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3633,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z945 u84 84),Z4066,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1754,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z421,Z3817,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4156,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u46 (R u6 Z1914 6) 46),Z2809⟩,⟨⟨Z576,Z3921,Z576,Z576⟩,(R (R Z1426 u84 84) u96 96),(R u105 Z2152 105),(R u128 Z3246 128)⟩,⟨⟨Z735,Z3993,Z735,Z735⟩,Z1553,Z2396,Z3460⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3665,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z4085,Z1013,Z1013⟩,Z1794,Z2710⟩,⟨⟨Z463,Z3841,Z463,Z463⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z2844⟩,⟨⟨Z616,Z3939,Z616,Z616⟩,Z1462,(R Z2221 u123 123),Z3325⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1595 32),(R u48 (R u46 Z2439 46) 48),Z3509⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3724,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z4114,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1837,Z2753⟩,⟨⟨Z495,Z3879,Z495,Z495⟩,Z1306,(R u71 Z2000 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3957,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1492 32),(R u46 Z2278 46),Z3375⟩,⟨⟨Z856,Z4029,Z856,Z856⟩,(R u65 Z1673 65),Z2551,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,(R Z4034 u84 84),Z868,Z868⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z311 71),Z3758,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4120,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1846,Z2758⟩,⟨⟨Z507,Z3884,Z507,Z507⟩,(R (R Z1318 u89 89) u122 122),Z2011,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,(R (R Z2326 u110 110) u125 125),Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3614,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z4053,Z909,Z909⟩,Z1733,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3786,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4138,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,Z2788⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3908,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1370 u89 89) u123 123),(R u121 (R u105 Z2102 105) 121),(R u128 Z3199 128)⟩,⟨⟨Z709,Z3980,Z709,Z709⟩,(R u32 Z1536 32),(R u48 Z2384 48),Z3427⟩⟩,⟨⟨⟨Z162,Z3644,Z162,Z162⟩,⟨Z957,Z4072,Z957,Z957⟩,Z1768,Z2681⟩,⟨⟨Z434,Z3827,Z434,Z434⟩,⟨Z1170,Z4161,Z1170,Z1170⟩,(R u46 (R u6 Z1923 6) 46),Z2814⟩,⟨⟨Z590,Z3928,Z590,Z590⟩,Z1433,(R (R Z2192 u41 41) u44 44),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨(R u48 Z752 48),Z3998,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1575,Z2420,Z3486⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3707,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1028 u5 5),Z4102,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1803,(R Z2724 u61 61)⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,(R u57 Z1235 57),(R u7 Z1973 7),Z2850⟩,⟨⟨(R Z627 u69 69),Z3944,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2258,Z3335⟩,⟨⟨(R u65 Z821 65),Z4016,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2493 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,(R Z4039 u84 84),Z880,Z880⟩,Z1707,Z2583⟩,⟨⟨Z315,Z3762,Z315,Z315⟩,⟨(R u6 Z1076 6),Z4125,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1850,Z2764⟩,⟨⟨Z519,Z3896,Z519,Z519⟩,Z1333,Z2023,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z682 u110 110),Z3968,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1514,(R u48 (R u46 Z2333 46) 48),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3618,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4058,Z919,Z919⟩,Z1743,(R Z2620 u59 59)⟩,⟨⟨(R Z391 u41 41),Z3792,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1124 7),(R Z4149 u120 120),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1895,(R Z2801 u120 120)⟩,⟨⟨Z560,Z3912,Z560,Z560⟩,(R (R Z1374 u89 89) u123 123),(R u121 (R u105 Z2109 105) 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3984,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1540 32),(R u48 Z2388 48),Z3436⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3653,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z974 u52 52),Z4076,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1775,(R (R Z2698 u84 84) u120 120)⟩,⟨⟨Z443,Z3831,Z443,Z443⟩,⟨(R u32 Z1178 32),Z4165,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1938 70),Z2820⟩,⟨⟨Z599,(R Z3932 u120 120),Z599,Z599⟩,(R Z1450 u61 61),(R u105 Z2198 105),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4004,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1581 u96 96),Z2427,Z3495⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3713,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4107,Z1039,Z1039⟩,(R (R Z1823 u44 44) u52 52),Z2730⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,Z1277,(R u7 Z1978 7),(R Z2856 u120 120)⟩,⟨⟨Z633,Z3948,Z633,Z633⟩,(R u32 Z1484 32),Z2265,Z3351⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,(R u1 Z1644 1),(R u57 Z2502 57),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3599,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u84 84),(R (R Z4044 u84 84) u120 120),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1718,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3773,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4129,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1866,Z2770⟩,⟨⟨Z526,Z3900,Z526,Z526⟩,(R (R Z1344 u28 28) u59 59),Z2038,(R u128 Z3095 128)⟩,⟨⟨(R u7 Z694 7),(R Z3972 u120 120),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1526,(R u48 (R u46 Z2340 46) 48),Z3410⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3625,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4062,Z937,Z937⟩,Z1749,Z2639⟩,⟨⟨(R u65 Z405 65),Z3806,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1904 u69 69),Z2806⟩,⟨⟨Z569,Z3918,Z569,Z569⟩,Z1417,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3988,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2393,Z3443⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3660,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,Z1784,Z2703⟩,⟨⟨Z457,Z3837,Z457,Z457⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2830⟩,⟨⟨Z609,Z3936,Z609,Z609⟩,(R Z1454 u61 61),(R u105 Z2209 105),Z3320⟩,⟨⟨(R u1 Z795 1),(R Z4008 u120 120),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1585 u96 96),(R Z2432 u112 112),Z3501⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3719,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4111,Z1048,Z1048⟩,Z1831,(R Z2750 u125 125)⟩,⟨⟨Z487,Z3875,Z487,Z487⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1994 71),Z2869⟩,⟨⟨(R u6 Z644 6),Z3952,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1488,(R Z2272 u112 112),Z3359⟩,⟨⟨Z850,Z4026,Z850,Z850⟩,(R u1 Z1656 1),Z2511,Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z902,Z4048,Z902,Z902⟩,Z1725,Z2606⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3780,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4134,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1876 u5 5),Z2784⟩,⟨⟨Z538,Z3904,Z538,Z538⟩,Z1353,(R u121 (R u105 Z2093 105) 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3976,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1531 u96 96),(R u48 (R u46 Z2345 46) 48),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3635,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z947 u84 84),Z4067,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1757,(R Z2645 u123 123)⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4157,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),Z2810⟩,⟨⟨Z577,Z3922,Z577,Z577⟩,(R (R Z1427 u84 84) u96 96),(R (R Z2169 u110 110) u122 122),(R u128 Z3247 128)⟩,⟨⟨Z739,Z3994,Z739,Z739⟩,Z1560,Z2398,Z3462⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3670,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,(R Z4086 u120 120),Z1019,Z1019⟩,Z1795,Z2713⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,(R u57 Z1229 57),(R u7 Z1965 7),Z2845⟩,⟨⟨Z618,Z3940,Z618,Z618⟩,Z1468,Z2251,Z3327⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1601 32),(R u48 Z2444 48),Z3510⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3735,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z4116,Z1057,Z1057⟩,Z1839,Z2754⟩,⟨⟨Z496,Z3880,Z496,Z496⟩,Z1307,(R u71 Z2002 71),(R Z2882 u52 52)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3958,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u32 Z1493 32),(R (R Z2302 u41 41) u61 61),Z3376⟩,⟨⟨Z858,Z4030,Z858,Z858⟩,(R u105 (R u65 Z1675 65) 105),Z2560,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,(R Z4036 u84 84),Z870,Z870⟩,Z1696,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3759,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4121,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1847,Z2759⟩,⟨⟨Z510,Z3885,Z510,Z510⟩,(R (R Z1319 u89 89) u122 122),Z2014,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z670 70),Z3965,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1506,(R u48 (R u46 Z2330 46) 48),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3615,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4054,Z911,Z911⟩,Z1736,(R Z2617 u52 52)⟩,⟨⟨(R u1 Z379 1),Z3787,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4139,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,Z2796⟩,⟨⟨Z555,Z3909,Z555,Z555⟩,(R (R Z1371 u89 89) u123 123),(R u121 (R u105 Z2104 105) 121),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z3981 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1537 32),(R u48 Z2385 48),Z3432⟩⟩,⟨⟨⟨Z163,Z3645,Z163,Z163⟩,⟨Z963,(R Z4073 u120 120),Z963,Z963⟩,Z1769,Z2687⟩,⟨⟨Z437,Z3828,Z437,Z437⟩,⟨(R u32 Z1172 32),(R Z4162 u120 120),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1924 6),Z2815⟩,⟨⟨Z592,Z3929,Z592,Z592⟩,Z1434,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4001,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1576,Z2422,Z3488⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3708,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4103,Z1034,Z1034⟩,Z1806,(R Z2725 u61 61)⟩,⟨⟨Z474,Z3862,Z474,Z474⟩,Z1269,(R u7 Z1974 7),(R Z2853 u120 120)⟩,⟨⟨(R Z628 u69 69),(R Z3945 u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,Z2259,Z3337⟩,⟨⟨(R u65 Z824 65),Z4017,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2496 57),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R Z4041 u84 84),Z889,Z889⟩,Z1710,Z2586⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3763,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4126,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1851,Z2765⟩,⟨⟨Z521,Z3897,Z521,Z521⟩,Z1334,(R u48 Z2025 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z3969,Z686,Z686⟩,Z1516,(R u46 Z2334 46),Z3401⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨Z921,(R Z4059 u120 120),Z921,Z921⟩,Z1744,Z2626⟩,⟨⟨(R u65 Z396 65),Z3801,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4150,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),(R Z2802 u120 120)⟩,⟨⟨Z561,Z3915,Z561,Z561⟩,Z1404,(R u105 Z2112 105),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3985,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1541 32),(R u48 Z2389 48),Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3654,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4078,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1777,(R (R Z2699 u84 84) u120 120)⟩,⟨⟨Z446,Z3832,Z446,Z446⟩,⟨(R u32 Z1181 32),Z4166,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1941 70),Z2821⟩,⟨⟨(R Z601 u5 5),Z3933,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1451 u61 61),(R u105 Z2200 105),Z3317⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4005,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1582 u96 96),(R Z2429 u112 112),Z3496⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3715,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,(R (R Z1824 u44 44) u52 52),Z2742⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,Z1286,(R u71 Z1988 71),(R Z2857 u120 120)⟩,⟨⟨(R u6 Z638 6),Z3949,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1485 32),Z2269,Z3352⟩,⟨⟨Z846,Z4022,Z846,Z846⟩,(R u1 Z1647 1),(R u57 Z2503 57),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R Z4045 u84 84),Z898,Z898⟩,Z1721,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3775,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4130,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1869,Z2771⟩,⟨⟨Z527,Z3901,Z527,Z527⟩,(R (R Z1345 u28 28) u59 59),(R (R Z2061 u112 112) u120 120),(R u128 Z3096 128)⟩,⟨⟨(R u7 Z695 7),Z3973,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1528 u96 96),(R u48 (R u46 Z2341 46) 48),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3629,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z939,Z4063,Z939,Z939⟩,Z1751,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3810,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1150 71),(R Z4154 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2807⟩,⟨⟨Z574,Z3919,Z574,Z574⟩,(R (R Z1422 u84 84) u96 96),(R u105 Z2145 105),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z730 71),Z3991,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1549,Z2394,Z3445⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3661,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1006,Z4083,Z1006,Z1006⟩,Z1786,Z2704⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,(R u57 Z1223 57),(R Z1952 u110 110),Z2832⟩,⟨⟨Z610,Z3937,Z610,Z610⟩,Z1456,(R u105 Z2211 105),Z3321⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1589 32),(R Z2433 u112 112),Z3505⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3721,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4112,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1833,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z490,Z3876,Z490,Z490⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z2875⟩,⟨⟨(R u6 Z647 6),Z3955,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1490,(R Z2274 u112 112),Z3372⟩,⟨⟨Z852,Z4027,Z852,Z852⟩,(R Z1661 u41 41),Z2541,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3611,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4049,Z903,Z903⟩,Z1727,Z2607⟩,⟨⟨Z368,Z3782,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4135,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2785⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z3905 u84 84),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1354,(R u121 (R u105 Z2096 105) 121),Z3158⟩,⟨⟨(R u7 Z703 7),Z3977,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1533 u96 96),(R u46 Z2354 46),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3639,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u84 84),Z4068,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1758,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z425,Z3824,Z425,Z425⟩,⟨(R u71 Z1156 71),(R Z4158 u120 120),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2811⟩,⟨⟨Z578,Z3925,Z578,Z578⟩,Z1428,Z2170,Z3257⟩,⟨⟨(R u32 Z745 32),Z3995,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1571,Z2399,Z3463⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3689,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z4087,Z1022,Z1022⟩,Z1796,(R Z2721 u61 61)⟩,⟨⟨Z468,Z3858,Z468,Z468⟩,(R u57 Z1231 57),(R u7 Z1967 7),Z2846⟩,⟨⟨Z619,Z3941,Z619,Z619⟩,(R (R Z1476 u89 89) u125 125),Z2252,Z3328⟩,⟨⟨(R u1 Z806 1),Z4013,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R Z1608 u28 28) 32),(R u48 (R u46 Z2450 46) 48),Z3512⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3742,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z4117,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,Z2755⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,Z1309,(R u71 Z2003 71),(R Z2883 u64 64)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3959,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1494 32),(R u105 Z2313 105),Z3378⟩,⟨⟨Z860,Z4031,Z860,Z860⟩,(R u65 Z1679 65),(R (R Z2562 u52 52) u58 58),Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
