import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2472388 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1859763) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1187847) (lf 125905692565667) (lf 125905692565667)) (lf 4228325409) (lf 139103053717709)) (node (node (lf 1433745) (lf 3178761) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 136349643374616) (lf 129205167055019) (lf 129205167055019)) (lf 1663051) (lf 15504007363)) (node (node (lf 1237139) (lf 3440955) (lf 1237139) (lf 1237139)) (node (lf 3959857203) (lf 138554169589866) (lf 3959857203) (lf 3959857203)) (lf 62128917192781) (lf 132506789404841)) (node (node (lf 4228128799) (lf 3441003) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 2040025) (lf 132507057823917))) (node (node (node (lf 1597603) (lf 1153058409375531192) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 15301640199) (lf 11342766243) (lf 11342766243)) (lf 1017924579749298371) (lf 15101321423)) (node (node (lf 1450129) (lf 3227925) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 123157382692916) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 130307766132963)) (node (node (lf 101715094446217) (lf 3342663) (lf 101715094446217) (lf 101715094446217)) (lf 33538930286643) (lf 6107586579) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3359091) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 51133398278171) (lf 7584210991))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 12080021521) (lf 57727649128485) (lf 57727649128485)) (lf 125908377247941) (lf 12986944727638820388896)) (node (node (lf 29138736029715) (lf 3522845) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (lf 13758980293) (lf 61029942616163)) (node (node (lf 120409073885339) (lf 3178841) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 121510599237829) (lf 1062978719843958954)) (node (node (lf 2617548835) (lf 3539325) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 122060489179290) (lf 1080995317913796814))) (node (node (node (lf 1679505) (lf 141303889133792) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 16107044881) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277897) (lf 9445746396616225063072)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 126458870415456) (lf 3288719401) (lf 3288719401)) (lf 6375989319) (lf 62129454243941)) (node (node (lf 6241361941) (lf 3514795) (lf 6241361941) (lf 6241361941)) (lf 104465954029718) (lf 122060287819926) (lf 68727060930605)) (node (node (lf 15235113123) (lf 14630469637) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 68725718556701) (lf 132507192074417)))) (node (node (node (node (lf 286739) (lf 8121024568) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 11274616839) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969377509408) (lf 9298154428528259072156)) (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 58829979607107) (lf 8634112179769926238370)) (node (node (lf 48932092846101) (lf 3375425) (lf 48932092846101) (lf 48932092846101)) (lf 3959840787) (lf 15101206735) (lf 136905372803301)) (node (node (lf 4228112407) (lf 3178861) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 136904298930389) (lf 139104127590573))) (node (node (node (lf 172037) (lf 208915598770236) (lf 172037) (lf 172037)) (node (lf 15503532199) (lf 15704342535) (lf 15503532199) (lf 15503532199)) (lf 55531042021443) (lf 1008928926708908190)) (node (node (lf 1812111379) (lf 3375385) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 131953475846196) (lf 12685025453) (lf 12685025453)) (lf 1679437) (lf 130307497681061)) (node (node (lf 7969822190145161560200) (lf 3342667) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 48933972369429) (lf 13355938164705535475786)) (node (node (lf 6509830175) (lf 3506547) (lf 6509830175) (lf 6509830175)) (lf 102816351084699) (lf 12765570287955625001034) (lf 7449960527))) (node (node (node (lf 9740061023700435124228) (lf 901182) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347790445215167578120) (lf 14227767313) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630403) (lf 123710025179345)) (node (node (lf 46731190542357) (lf 3195173) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 120409073868947) (lf 3391835) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 120960776315076) (lf 68727060930667)) (node (node (lf 3422871587) (lf 1089553) (lf 3422871587) (lf 3422871587)) (lf 4094074909) (lf 53332555816989) (lf 1076488969238724782))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 16912449553) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14564253833) (lf 6778806339)) (node (node (lf 7822122132367603810436) (lf 3244337) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 138553498501216) (lf 62125695672361) (lf 62125695672361)) (lf 14027448519) (lf 62129454243881)) (node (node (lf 10537361557) (lf 3424613) (lf 10537361557) (lf 10537361557)) (lf 3825639449) (lf 53332287332377) (lf 110016824881924623227781164)) (node (node (lf 55528088969251) (lf 15301640197) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429847708) (lf 139103322218715) (lf 132507057660081)))) (node (node (node (node (lf 1204357) (lf 141303956185305) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 12482723847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5033730115) (lf 6510338127)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234859) (lf 126455112319016) (lf 7315234859) (lf 7315234859)) (lf 120410416455883) (lf 59930430971941)) (node (node (lf 84628054252196339615170568) (lf 3522881) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12148170915) (lf 16174948557) (lf 136904835899561)) (node (node (lf 10805829783) (lf 3309935) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 136903762026649) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 16643981319) (lf 15503581351) (lf 15503581351)) (lf 14295802051) (lf 53332690051105)) (node (node (lf 82814444134824463330082835) (lf 3490073) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 7315497035) (lf 128108474179749)) (node (node (lf 50031738707987) (lf 3342673) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782356) (lf 51133264076821) (lf 130307900334251)) (node (node (lf 87046200935750735069642768) (lf 3187075) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 846779546229620890) (lf 122610379350219) (lf 110620845065368920025317422))) (node (node (node (lf 368657) (lf 7382745150) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 15033171985) (lf 128105521160359) (lf 128105521160359)) (lf 1892551) (lf 123709890961617)) (node (node (lf 83418980732527781374738436) (lf 3375401) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (lf 15906611405) (lf 131407143526599)) (node (node (lf 981886983818403986) (lf 3277149) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819308695) (lf 120960574849172) (lf 59930565189709)) (node (node (lf 11208532131) (lf 11274616837) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 68725718605901) (lf 13577312605488510992464))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 102264782405656) (lf 96218878664867) (lf 96218878664867)) (lf 15638143173) (lf 6913024035)) (node (node (lf 10256524826167014998022) (lf 3375413) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (lf 14966972619) (lf 66527500738601)) (node (node (lf 12684894365) (lf 3359079) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 1549304248956297240) (lf 132507057873069)) (node (node (lf 55528894308389) (lf 15704342533) (lf 55528894308389) (lf 55528894308389)) (lf 516143) (lf 121510733455517) (lf 8892402629997261095088)))) (node (node (node (node (lf 1335431) (lf 140754200363192) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 14630469639) (lf 56627600613411) (lf 56627600613411)) (lf 15235326147) (lf 12913153249393756454942)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 129207314784459) (lf 13134568226422340206628)) (node (node (lf 101715094462613) (lf 3227973) (lf 101715094462613) (lf 101715094462613)) (lf 1466515) (lf 6107603027) (lf 16175145129)) (node (node (lf 12819095707) (lf 3441009) (lf 12819095707) (lf 12819095707)) (lf 11584825526706189451290) (lf 16711884953) (lf 62129856929895))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 10200743953) (lf 31339370061863) (lf 31339370061863)) (lf 125908377182403) (lf 12986944728738600517712)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 6241755205) (lf 1044961022799544484)) (node (node (lf 102815008792731) (lf 3424597) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447603) (lf 12544200349672429731860) (lf 129207851638955)) (node (node (lf 725166411895472272) (lf 3416479) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094124061) (lf 122060556427466) (lf 132507192058063))) (node (node (node (lf 630829) (lf 141303956250849) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 15435874321) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15503843527) (lf 8302034753247350751392)) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 6376005711) (lf 1044962122311188646)) (node (node (lf 6241361947) (lf 3375457) (lf 6241361947) (lf 6241361947)) (lf 12819161239) (lf 14966907031) (lf 68727060930661)) (node (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 53332555767837) (lf 13577312605488242360368))) (node (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 1044949476048404616) (lf 15772459235)) (node (node (lf 10671562903) (lf 3506485) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328720) (lf 136354877866086) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16040845519) (lf 15638257893)) (node (node (lf 14832607389) (lf 3506535) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 14564368537) (lf 139104127639757)) (node (node (lf 95119098552483) (lf 16643981317) (lf 95119098552483) (lf 95119098552483)) (lf 12819325103) (lf 139103322218709) (lf 811091))))) (node (node (node (node (node (lf 155655) (lf 1851570) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 1187975) (lf 125906229436579) (lf 125906229436579)) (lf 4228259873) (lf 139103053717661)) (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 138548666662936) (lf 129205167022243) (lf 129205167022243)) (lf 58829979623499) (lf 15504007331)) (node (node (lf 1302679) (lf 3473723) (lf 1302679) (lf 1302679)) (node (lf 3557187619) (lf 136355548954736) (lf 3557187619) (lf 3557187619)) (lf 12396644407632502292496) (lf 16712016103)) (node (node (lf 6375612447) (lf 3457387) (lf 6375612447) (lf 6375612447)) (lf 16711622825) (lf 1777817) (lf 139104396091597))) (node (node (node (lf 873787397950718084) (lf 2072701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 15301927012) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 15101321375)) (node (node (lf 1712273) (lf 3277077) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 125356405981236) (lf 12684992683) (lf 12684992683)) (lf 1053955576194228418) (lf 128108474425541)) (node (node (lf 7969714099905612644488) (lf 3162443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638579237) (lf 12470404363979179180050) (lf 61030211084331)) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 52232909905995) (lf 7449960551))) (node (node (node (lf 1368199) (lf 1153060608667254972) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 12080783412) (lf 57727649128457) (lf 57727649128457)) (lf 8412670172895966150788) (lf 123710025212121)) (node (node (lf 46730922074131) (lf 3178785) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (lf 14832738507) (lf 13208364209916567371846)) (node (node (lf 102815008776339) (lf 3227993) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 121510599237781) (lf 1071985919098699946)) (node (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 1810525) (lf 1080995317913796782))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 16107315312) (lf 1400875) (lf 1400875)) (lf 14564335815) (lf 1859683)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 128657893703776) (lf 62125695688745) (lf 62125695688745)) (lf 7449731143) (lf 66527500755045)) (node (node (lf 6241624093) (lf 3539297) (lf 6241624093) (lf 6241624093)) (lf 104465551376534) (lf 14899789974) (lf 68726792429645)) (node (node (lf 8338730055520019054755) (lf 14630821978) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 851282596235411612) (lf 105180088500219139439820828) (lf 141303419363537)))) (node (node (node (node (lf 548883) (lf 8120893496) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 11275395112) (lf 125906229502117) (lf 125906229502117)) (lf 1441184869865881632) (lf 9298167940976408625308)) (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 119858042454056) (lf 3288703019) (lf 3288703019)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 48930482233353) (lf 3408193) (lf 48930482233353) (lf 48930482233353)) (lf 11289668610479358230546) (lf 16174948559) (lf 16175145189)) (node (node (lf 6375596055) (lf 3309933) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 123709622493337) (lf 9298240007368016167116))) (node (node (node (lf 303109) (lf 208915598639164) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 15704580202) (lf 11745419427) (lf 11745419427)) (lf 55531042086981) (lf 1843297)) (node (node (lf 5570207763) (lf 3408153) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 136351522422836) (lf 15906250925) (lf 15906250925)) (lf 5436448843) (lf 125909316706469)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 51132995624981) (lf 13355938164705535475754)) (node (node (lf 2214830105) (lf 3539315) (lf 2214830105) (lf 2214830105)) (lf 855787295844221098) (lf 12765570287955625000986) (lf 7449960495))) (node (node (node (lf 11342651529) (lf 770110) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826474012186542088) (lf 14228267092) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15503777987) (lf 141302345490649)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 837756402579759250) (lf 3440987) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416606375) (lf 990910679573102740) (lf 62129722712141)) (node (node (lf 3422904355) (lf 1187973) (lf 3422904355) (lf 3422904355)) (lf 8389107765) (lf 51133398294605) (lf 1974385))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 16912621692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15637995657) (lf 6778806307)) (node (node (lf 7822230220957683957892) (lf 3309873) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703085) (lf 126459138850916) (lf 7583703085) (lf 7583703085)) (lf 14966989007) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3457381) (lf 12684861595) (lf 12684861595)) (lf 8120639541) (lf 66526426865689) (lf 132507057873125)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022027194524) (lf 123709890977949) (lf 141303419314385)))) (node (node (node (node (lf 1335429) (lf 141303956185273) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 12483354682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033746499) (lf 6510338079)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 3288703013) (lf 128654135607336) (lf 3288703013) (lf 3288703013)) (lf 129206509478091) (lf 57731139018789)) (node (node (lf 84628054252200188107210760) (lf 3547567) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12148170899) (lf 132506252353741) (lf 15638241449)) (node (node (lf 12819112095) (lf 3342703) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 16711950553) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 141304224653533) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 16644104312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15369543875) (lf 53332690018385)) (node (node (lf 10134659219) (lf 3522841) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 10404224882845128286226) (lf 3227987) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363446580124630417428) (lf 48933972254741) (lf 130307900137643)) (node (node (lf 123705863954589) (lf 3219847) (lf 123705863954589) (lf 123705863954589)) (lf 855786745484361882) (lf 122610379350171) (lf 132507192090855))) (node (node (node (lf 630801) (lf 141304224751857) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 15033573472) (lf 97318121808009) (lf 97318121808009)) (lf 13893165251) (lf 141302345474265)) (node (node (lf 86321931657363) (lf 3408169) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 8707854109071898132676) (lf 131407143297191)) (node (node (lf 1286173) (lf 3342685) (lf 1286173) (lf 1286173)) (lf 12416508055) (lf 990910679573102740) (lf 59930565189677)) (node (node (lf 11476967587) (lf 11275378728) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 68725718605853) (lf 13577312605488510992432))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 116558433779736) (lf 102816082665643) (lf 102816082665643)) (lf 15637979273) (lf 7181459523)) (node (node (lf 1252017190627065862) (lf 3391797) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 132503030849705) (lf 138553766936676) (lf 132503030849705) (lf 132503030849705)) (lf 16040714443) (lf 66528037642281)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (lf 3825541145) (lf 15101272277) (lf 139104127639781)) (node (node (lf 55528894341157) (lf 15704563818) (lf 55528894341157) (lf 55528894341157)) (lf 516127) (lf 139103053766861) (lf 9445818464107209818288)))) (node (node (node (node (lf 1597575) (lf 140754200232120) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (lf 13624729795) (lf 15101321435)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 129206509461699) (lf 13134550210374361710628)) (node (node (lf 101715094462601) (lf 3342661) (lf 101715094462601) (lf 101715094462601)) (lf 12550824099) (lf 5704933443) (lf 16712016041)) (node (node (lf 14966579355) (lf 3457393) (lf 14966579355) (lf 14966579355)) (lf 11584834533905444192282) (lf 1794139) (lf 7584211051))) (node (node (node (lf 319495) (lf 140754468831452) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 10201735192) (lf 26940786663433) (lf 26940786663433)) (lf 14295867589) (lf 12986944728738600517664)) (node (node (lf 12013723795) (lf 3277083) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (lf 7315497029) (lf 1062975421309026468)) (node (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 12544182333624451366932) (lf 1071986469458690250)) (node (node (lf 1008894837821505680) (lf 3441021) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107771) (lf 999920078253801626) (lf 132507192058031))) (node (node (node (lf 9887797121271134814212) (lf 141304157634800) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 15436226662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14027382981) (lf 9445746397716005191840)) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 1071984270166769830)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (lf 104465954128038) (lf 14899937478) (lf 62129722662989)) (node (node (lf 12013854883) (lf 12483338298) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 68725987057741) (lf 13577312604388730732592))) (node (node (node (lf 647215) (lf 3514795) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 1044953874094915720) (lf 15369789635)) (node (node (lf 10671562903) (lf 3522869) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026295952) (lf 138553901154406) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8781650092566125297862) (lf 128108608659625)) (node (node (lf 8117414157133615939732) (lf 3539303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 1843417) (lf 139104127639725)) (node (node (lf 99517145063587) (lf 16644087928) (lf 99517145063587) (lf 99517145063587)) (lf 12819325087) (lf 123709890928797) (lf 811059))))) (node (node (node (node (node (lf 286727) (lf 2039929) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 10200743943) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969646010416) (lf 8265136760400524181660)) (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 98967321215016) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829174300739) (lf 15772442819)) (node (node (lf 1253401) (lf 3522875) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 138554572243056) (lf 3557187603) (lf 3557187603)) (lf 12396716465226540220432) (lf 136904835915945)) (node (node (lf 4228112411) (lf 3506539) (lf 4228112411) (lf 4228112411)) (lf 16711622809) (lf 16711884953) (lf 139104396091565))) (node (node (node (lf 1089541) (lf 68726792364093) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 15435874311) (lf 11745435815) (lf 11745435815)) (lf 46734412128323) (lf 14967070927)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 126455917625396) (lf 15906218155) (lf 15906218155)) (lf 1053962173398221003) (lf 128108474425509)) (node (node (lf 7969822186296669536392) (lf 3195211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638579221) (lf 1744981) (lf 59930565173291)) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 52232909905947) (lf 61030076833871))) (node (node (node (lf 1630343) (lf 7449862207) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 12482723857) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1630279) (lf 123710025212113)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 15906480331) (lf 13208364209916567371814)) (node (node (lf 120407194820755) (lf 3277145) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 119311307415701) (lf 1941613)) (node (node (lf 6644080675) (lf 1089543) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 53332555817045) (lf 1080995317913600174))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 58827831894059) (lf 16643981329) (lf 58827831894059) (lf 58827831894059)) (lf 14027382921) (lf 6913040483)) (node (node (lf 117110136348821) (lf 3522861) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703087) (lf 131956428636256) (lf 7583703087) (lf 7583703087)) (lf 7449862223) (lf 57731273498665)) (node (node (lf 85837127663781805736280084) (lf 3375461) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1515577) (lf 1777753) (lf 68726792429613)) (node (node (lf 1351717) (lf 15033171973) (lf 1351717) (lf 1351717)) (lf 1135011022429913260) (lf 123709890978005) (lf 141303419347177)))) (node (node (node (node (lf 548899) (lf 66527433523256) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 12080021511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1597507) (lf 1826911)) (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 123156577386536) (lf 3020251173) (lf 3020251173)) (lf 12175328513094859710530) (lf 59930162520101)) (node (node (lf 84626873552489231146975240) (lf 3440961) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1482931) (lf 132506252353743) (lf 132506789388457)) (node (node (lf 6375858207) (lf 3342701) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 16711885013) (lf 9298240007368016167084))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 16107044871) (lf 127005338427555) (lf 127005338427555)) (lf 11953868503918561476612) (lf 53332690051161)) (node (node (lf 3422773267) (lf 3424537) (lf 3422773267) (lf 3422773267)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 5167996997) (lf 130307766132933)) (node (node (lf 32437539397651) (lf 3211601) (lf 32437539397651) (lf 32437539397651)) (lf 31339638464533) (lf 46734814781461) (lf 13355929156955920744490)) (node (node (lf 6509830173) (lf 3252619) (lf 6509830173) (lf 6509830173)) (lf 855787295844221082) (lf 12765570287955624935450) (lf 7449927759))) (node (node (node (lf 6198790635083801870468) (lf 7382745150) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1695943) (lf 141302345490641)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (lf 14832738501) (lf 128108608643271)) (node (node (lf 981871590655615122) (lf 3490139) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416606359) (lf 120960776315028) (lf 62129722712109)) (node (node (lf 6644129827) (lf 10200743941) (lf 6644129827) (lf 6644129827)) (lf 8389107757) (lf 68725718605909) (lf 62129856946225))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 10994736881380318609451) (lf 92369177608216) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14564335813) (lf 7181492323)) (node (node (lf 7822230220957885309060) (lf 3227955) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7583703081) (lf 128658162139236) (lf 7583703081) (lf 7583703081)) (lf 16040730831) (lf 66528037642341)) (node (node (lf 14832345243) (lf 3506533) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 66526963769369) (lf 139104396091627)) (node (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 121510733455565) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597573) (lf 141303956054201) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 14227767303) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 13356277955) (lf 6376087631)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 131952670539816) (lf 7315267629) (lf 7315267629)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 84628054252200188107194376) (lf 3178821) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1532083) (lf 16175079633) (lf 16712081641)) (node (node (lf 14966595743) (lf 3375473) (lf 14966595743) (lf 14966595743)) (lf 11584834534455804051482) (lf 15101272217) (lf 9298240007367613317292))) (node (node (node (lf 1613957) (lf 141304224653501) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 16912449543) (lf 1384489) (lf 1384489)) (lf 117111747289283) (lf 53332690018337)) (node (node (lf 10403094675) (lf 3162395) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 6241787981) (lf 1062977070778040516)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 51132995510293) (lf 131407411962059)) (node (node (lf 123705863954585) (lf 3375485) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 121510733373595) (lf 132507192090831))) (node (node (node (lf 368669) (lf 141304224751841) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 15301640209) (lf 101716705222793) (lf 101716705222793)) (lf 127007486173379) (lf 141302345474257)) (node (node (lf 99516071190675) (lf 3424553) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 1695823) (lf 1071984270166999238)) (node (node (lf 2214830107) (lf 3318163) (lf 2214830107) (lf 2214830107)) (lf 12819259559) (lf 14967054535) (lf 68726792478797)) (node (node (lf 12013838499) (lf 12080021509) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 53332555767885) (lf 111225344864161882050265136))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 1044953874766020804) (lf 7181459491)) (node (node (lf 10268893331) (lf 3424565) (lf 10268893331) (lf 10268893331)) (node (lf 132503030833321) (lf 128658296356966) (lf 132503030833321) (lf 132503030833321)) (lf 14966972615) (lf 132506789404901)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (lf 8120639529) (lf 1777877) (lf 130307900350669)) (node (node (lf 88253503491431971867082756) (lf 16107044869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341807) (lf 139103053766813) (lf 9445818464106941382832)))) (node (node (node (node (lf 1335443) (lf 136904768684216) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 15033171975) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 15235342531) (lf 123710025195727)) (node (node (lf 1187977) (lf 3490067) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314800843) (lf 13134568224772871192612)) (node (node (lf 88520954912905) (lf 3211591) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 5704933395) (lf 9150666052579048063144)) (node (node (lf 12819095703) (lf 3482023) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 52233044189259) (lf 7584211047))) (node (node (node (lf 581639) (lf 140754468831420) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 11274616849) (lf 57727649128487) (lf 57727649128487)) (lf 15369609413) (lf 12986944728738600452128)) (node (node (lf 801725406134829203) (lf 3391773) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 102814874558611) (lf 3490133) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 12544200348022960848916) (lf 1071986469458690218)) (node (node (lf 1008894837821472912) (lf 3473789) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 33539064504365) (lf 122060556427418) (lf 131407411994831))) (node (node (node (lf 1286289) (lf 141304157634784) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 15704342545) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14564253893) (lf 9445746397716005126304)) (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989323) (lf 1071983720075411622)) (node (node (lf 6241394717) (lf 3440993) (lf 6241394717) (lf 6241394717)) (lf 104465954128022) (lf 14899937430) (lf 62129722662957)) (node (node (lf 15235080355) (lf 14227767301) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 68725987057693) (lf 141303419363565))) (node (node (node (lf 9961593105864873607174) (lf 3547567) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 1044953874766020744) (lf 15369789603)) (node (node (lf 1253527) (lf 3359035) (lf 1253527) (lf 1253527)) (node (lf 1080961228892078224) (lf 131957099724906) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1712209) (lf 136905372803303)) (node (node (lf 1302559) (lf 3359083) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 16711950553) (lf 139104396091621)) (node (node (lf 125905424130211) (lf 16912449541) (lf 125905424130211) (lf 125905424130211)) (lf 105015844126878) (lf 139103322218701) (lf 679987))))) (node (node (node (node (node (lf 548871) (lf 8121024600) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 10201653272) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969646010400) (lf 9298167940976811278492)) (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 102265856147496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979639883) (lf 15772442787)) (node (node (lf 48930482233365) (lf 3350935) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959840803) (lf 138555109113976) (lf 3959840803) (lf 3959840803)) (lf 14027448525) (lf 15638257833)) (node (node (lf 6375596059) (lf 3539307) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 15101272277) (lf 139104127590605))) (node (node (node (lf 73733) (lf 208915598770268) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 15436144742) (lf 127005338443943) (lf 127005338443943)) (lf 55530505150531) (lf 14967070879)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 128654940913716) (lf 11879686309) (lf 11879686309)) (lf 1053962173263995074) (lf 130307497681093)) (node (node (lf 7969822190145161576584) (lf 3293515) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 51133264076883) (lf 61030076801067)) (node (node (lf 2214846489) (lf 3473779) (lf 2214846489) (lf 2214846489)) (lf 105015911211163) (lf 52232909840411) (lf 61030076833839))) (node (node (node (lf 9739988966106397196292) (lf 901214) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826477860678582308) (lf 12483436602) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1468216364241534982) (lf 141302345490653)) (node (node (lf 29139004497941) (lf 3359011) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 126458065109076) (lf 7449600047) (lf 7449600047)) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 120409073901723) (lf 3359067) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 121510330671253) (lf 62129722712165)) (node (node (lf 2886000675) (lf 1106053) (lf 2886000675) (lf 2886000675)) (lf 4094074925) (lf 68725987057755) (lf 1080995317645164718))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 58827831861283) (lf 16644186232) (lf 58827831861283) (lf 58827831861283)) (lf 15638143175) (lf 7181475939)) (node (node (lf 6641530511650192507012) (lf 3178801) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703017) (lf 136354475212896) (lf 3288703017) (lf 3288703017)) (lf 14027448523) (lf 66528037642343)) (node (node (lf 10805813403) (lf 3391845) (lf 10805813403) (lf 10805813403)) (lf 3825639465) (lf 66526963769429) (lf 110016382146554406048989228)) (node (node (lf 29139809902627) (lf 15033475168) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913244) (lf 123709890977997) (lf 141303419347153)))) (node (node (node (node (lf 9518817198302440767492) (lf 66527433523256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4765294659) (lf 6510338139)) (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 125355600674856) (lf 4094009387) (lf 4094009387)) (lf 113813212455107) (lf 59930430971973)) (node (node (lf 84628054252200188107210772) (lf 3473729) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12550840499) (lf 15101206733) (lf 16712016101)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 14564368537) (lf 8855504637150434525356))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 16107233392) (lf 15503515811) (lf 15503515811)) (lf 11953940561512599404548) (lf 53332690051153)) (node (node (lf 5570256915) (lf 3473689) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 6241755211) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3260753) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782372) (lf 51133264076869) (lf 13355938164155175485482)) (node (node (lf 6509830169) (lf 3449251) (lf 6509830169) (lf 6509830169)) (lf 855787295844155546) (lf 12765561280206010400794) (lf 7449927727))) (node (node (node (lf 237585) (lf 7382745150) (lf 237585) (lf 237585)) (node (lf 89464347826477860678565896) (lf 14630920282) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15503843527) (lf 141302345490593)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (lf 15906480325) (lf 128108608643239)) (node (node (lf 981886983952629915) (lf 3539291) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819308711) (lf 118761551593620) (lf 68726792478821)) (node (node (lf 87650737709102135901454371) (lf 10201636888) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389107741) (lf 51133398294557) (lf 62129722499121))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380318601250) (lf 98966247473176) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 15638077637) (lf 6913024067)) (node (node (lf 1237015) (lf 3277107) (lf 1237015) (lf 1237015)) (node (lf 91882494582086001678942224) (lf 131956697071716) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13893198023) (lf 62129454227497)) (node (node (lf 10805813397) (lf 3539301) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 1549291054346960920) (lf 132507057873101)) (node (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 516155) (lf 139103053766869) (lf 9445818464107210014896)))) (node (node (node (node (lf 1204359) (lf 140754200363224) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 13624713411) (lf 6376087583)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 129206375243971) (lf 13134568226422340206660)) (node (node (lf 88520954929301) (lf 3195205) (lf 88520954929301) (lf 88520954929301)) (lf 1466531) (lf 8855446076609906966672) (lf 136905372803241)) (node (node (lf 10671579287) (lf 3408241) (lf 10671579287) (lf 10671579287)) (lf 11584834534455803985946) (lf 136904298930329) (lf 1957999))) (node (node (node (lf 73735) (lf 141304224522429) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 16912539772) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 53332555735073)) (node (node (lf 12013707411) (lf 3195163) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 7315529805) (lf 1062977070778040484)) (node (node (lf 10404369013426501148690) (lf 3391829) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464596172608667668) (lf 12544200349672429731908) (lf 131407411765419)) (node (node (lf 123705863938201) (lf 3391869) (lf 123705863938201) (lf 123705863938201)) (lf 4094124085) (lf 122610245001371) (lf 132507192090799))) (node (node (node (lf 630813) (lf 141304224686305) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 15302008932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15503777987) (lf 9445746397716005191888)) (node (node (lf 117108257235091) (lf 3457321) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 128657491050586) (lf 12819226791) (lf 12819226791)) (lf 5436465227) (lf 1071984270166999206)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (lf 12819259543) (lf 14967054487) (lf 68726792478765)) (node (node (lf 15235063971) (lf 12080685108) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 68725987057749) (lf 13577312605488510795824))) (node (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 972891882010476680) (lf 15504023779)) (node (node (lf 10268893331) (lf 3473717) (lf 10268893331) (lf 10268893331)) (node (lf 797232803100295312) (lf 131956831289446) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040714439) (lf 136904835916005)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (lf 8120639513) (lf 16711885013) (lf 130307900350637)) (node (node (lf 88255274378863047984037892) (lf 16107217008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 123709890928845) (lf 9445818463007429755056)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 15033491552) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 123710025195679)) (node (node (lf 1319057) (lf 3178773) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 119858847760436) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 13134568226422339960868)) (node (node (lf 101715631349909) (lf 3227975) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 6107586627) (lf 1925227)) (node (node (lf 14966579351) (lf 3539313) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 52233044189211) (lf 7584211023))) (node (node (node (lf 1122439) (lf 140754468700348) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 11275477032) (lf 26940786647049) (lf 26940786647049)) (lf 15369674949) (lf 12986944728738332016672)) (node (node (lf 1220629) (lf 3490077) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 14027432139) (lf 1892455)) (node (node (lf 120407060603027) (lf 3539285) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 12544200349672429617172) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 3506557) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 120960977551514) (lf 131407411994799))) (node (node (node (lf 1417361) (lf 141304157569248) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 15704662122) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15637995717) (lf 9445746397715736690848)) (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (lf 7449731147) (lf 1908841)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (lf 101167016493206) (lf 14497136790) (lf 68727060930637)) (node (node (lf 12013887651) (lf 14228168788) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 68725718556749) (lf 141303419363561))) (node (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 131951596797976) (lf 129204361715875) (lf 129204361715875)) (lf 1044953874766004360) (lf 15772475619)) (node (node (lf 10671546515) (lf 3391803) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (lf 62128917192783) (lf 16175145191)) (node (node (lf 2214846491) (lf 3391851) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 15101272217) (lf 132507057823949)) (node (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 4228358177) (lf 139103322218653) (lf 203416228479026))))))
set_option maxRecDepth 524288 in
private def p2472388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33be3cd8ced87de2122675ca6319d31e6c4234ce789461702672c3ef17992446344880290fb21f44884ce396423322670c383147d2c865908968999f0dfc6674cdf8dc6201a66ec6df100d336e1b2880a99b31bc44034cd78bae209a66ac8571085334e0d783ef080d334628d851d1675333e1868340999b0c44189802299971bf442988189153270c4544cc98e9e20a2663c37f0689219e4d98866998b028c04e870708a211e2661c1af0815221e443807c96671f444ca89c316653306397872b0962122a65fc80714cd32f6063833099771e8c52f4cb98f461b1265bc36b196b0c041db832e99671c1c36a4885910a016a658c3ed1091329e306860f194d32be1b5880a995b032c29c4cab8aca201a654c3711015329e2dc8a4e90cb0fb41d5486390ca218a652c9bf10f614e2651c3cb105532860658330993f1a5c591cb2312d1327603e87b1113225544c84b4381fa2d0a426c3ef1099248e4d8892287cf105c260844287cb0f9c03483e4993708a412f4c998f7608b436b4c9796be128263bc45918ed325622b86d50ac61eec3dc81030121324e26684429923027c0518a530afa197a647c05f00c2028c3c987f6991b19dc35c44638aba118c2b14b498bea2d224bec82f136a21fc4be89a10e52168c3ff4c8b889e1b52644c5790abd321e3068c82990b085c1254c838f2e211a640c4330d7131fe3fb82cf0fd931f6110835e98f70c341a24c798c4211342b04c778f721b5263acbfd06c531ce117835e98e3117c2a74c6f887e154a636c9f10e9e27a2635c2ad00dd31a6025812498cf0e2c40d4c658cfe1b52631c599103931862cc881a98bf11cc2a94c5d8056009c37482ed049d316e5bf896498b3082438686b698af19e44014c5584121c34629c6790ed61ada26dc4d909b53146228847c97c700b40148be2913715d42ae487380fa21cc44d4c4f87820e52626c8010e79305e60b853e926f24dc4dc895a989711142b14c4986fe2072623c149076531163bf806e91b321f446c48d5935e2352621c1a118830b5c1fe4c3f87061c6c40e4c3d986e20aa61dc7e70d792e8e016802b174530e621f86b498171e0c6054c37964223d261acb21127130ce3ce8c318cca1b0a617c6650d8d30b6332879d0dc21b12615c2290dad30a6016802b004e206c40b83830dbe1c54381870f13a227d44f689e905da1994127869b184f259c4694c258f5e2122611c4510da930863078c1f8f3a211a60ec02b0052009c08a8337183723cc4554c1985ae024260bc9390c8221dc4ae4c158dfa205a609c37f10353046479890a89b7136c4234c0f8f5a211a479c9b911e5303630d855c92cf26e44b34c0b8f0a01ba458c9611161302638a8816980f11442b04c058f461b2a601c43b0a9122d64d888b49803212c2728848912701f409a8893116f26cc45b4bff8eb21b845bd4bfd87da212a5fdc3d907592fe619f86ba97ef1e844244bf590aa2fce1bf8bf18b26206a5f7c50d0fe52fb6220806e97d70c341bf835c91af0eec415487990f2235a5f4c7ff11e2270c4d04be78c4a12742e04435886a15225f2c78900dd2f8e2eb853e97c31eb45efc611108d2f76306884697b7115c2b149b7937226da5ecc57710392f5e2bb881a97ab1ebc4284bd38b02205a5e8c71b175d2f3e38d8bac979b183c4254bcb97861b525e4c60d10952f1e3cb86d6978b1b5c5e1c79710912f061db8392977f127c2e04bbd88962cba5ddc71b10312ee62f285bc91f721f447d4bb78afa2e1a49ec30d06f60d7a43dc87b127921d643a89670d352ed634d853b12d725ac4ce893a976724f44b088f8976326e449b4baf8b0220725d6c38910392eae5a888f6975319b45d3c7a30d852e963ce88489747199434d4ba187de10125cfc319062e008a5cec9ad119d2e6e1c988fd90fe23f25ccc02b00520cca5cbc45117152e563b9883c9727163440b4b918f2e21425c7c4510db1247e4d6891e971b11143614b8b8aea157a5c4c30d06fe0d7a5c3c859102d2e1622885810abd2e0e45d88e1931e23825c0c30107820cba5bfc9c312e12df6266806e96f7199434c4b5f89862d7a5bcc5770ab90ade15b826896ef248c4d8891496eb1ae435b84cf0f0201ba5b3c4f716cd2dce141874296e3199c3a3872a96df199c3a7872896db199c3a78b2b0e522dae4da8b69938625f25b3c2db01212d96341802296c7199c3974b6192e2270c4684b5f898a20ea5aec3a30b792d6e33e880296b329dc0658aa092ef26744bb4b27964e003a5abc0bf0a712d560bc83ac96a705242de4b5190f225aa5a7c5650ab52d3633f88029697159429c4b39801e07cc59c4b498be601ba5a3c3dd16612d1639e8743056213140374b438b06157a443c89310d3016c434888696831e64362486390c6003a59fc685093e1d0259ec6850d0e008a59dc00f1673016c43189b111092cde03e8503166b22444d8892a966725c43614b318ef61de40374b2f90022c5a596c75916570f2c4144b2988a2156a593c07d10ce26cc4494b25912601f2591c827164321dc4dd4b1f8832105c39d4b1d8702049a58dc0fd0abd2c663738808962f08a436c4b158dda2022589c6e7100d2c4610486b8961f2b1c3738aca961b10fc2a44b0b96162bc457c86e116052c2e5858aeb0dce2bba585c6e30dda2bda584c031016a05a40a5807f00dd) (q (ReplayFast.packedGroup 6 0x367668b8a3a9b3703f46ccca3b012617a452985ef1496159c6834d7f96ca115c6bf4d97803e02e46734d958dc6295c2ba8d389b2703f451d4d919b1a21226c7c739076536363ce879b14b619fc52f4d8b83c22cf41434d898ee6358a6bfc803173f272c5018b9e9afb01fc02e83151ad70c640a54d1f8cee3476186880294030c5440147f58cc62d943fa8a5a812720e4051809f00ba01846b580930c0a182432f8857106e20cc5318d7d1092020c030879d1402296c6bf84a0812735ac5278839012617e45298d1d14c6183c5948d1e9a3b35ac41c8b291b12024c2fc8a531ad6293c41c88371a39362652d80930bf2294c527860f108e028c05087970f461fcc3b68a5e9b03266c4874cbb9976296a68ec60f1afa212a500c7971a3921de381881c8127024c52b8d6b1072028c04f805d00c2170c53586070cbe28041b28d2d14c61d6441389bb135e25d46c48a671b02156c40e84451866296c3828a3f06e60d9c51d8877148536266a28a009a5b21646a28a66940320e40518d6b013e017403086070cbe024c5008d811a5a299a6c0ca5710b2298c3708d289a5b280436f80a31ad6024c52b809d0dc634b26bac0a301421d143a787f10f66297a500c839014635ac04f805d00c2181c32f8a6b0126295c2e1880914ce2164531855b0eb2111441389bb135e25d46198d28919f088c36b47f58f3a1b0a049cd6b0fea017403086070c12293c53588390b86024c41c80a3013e197c42d870b1ae9024e051809f0cbe21645bc855b088a298c6c08a470126328c6b38a4314be22561878c568127298c5008093062a361c52d879d1092211c0c683f10c2a01f444a89ad119e362462b8a5e9b131e744de899d130626ec4d789750e9219b4602872b0d86071c374821c9b0f0c546c2c6771005360e37b86d69b030fbc42487970f361e7452f8a5b0cf21bdc36b8353103935a63878d749a731b7c6ba4c5187da0fbc69c47f598a235a4531870b0fe935a66b488371ad620e46be8d830df236026c1c0a3013a11f42288d81974a296a696cd2d08f935f61f68d7c9aff115c2ad4d7d80fe01741f78a47062a0eb40a680b90ab935a66288d6b149e20e4051809f00ba018432f86051ad2298c6be8d749ad3028c0508d689afb35f437c8a5a9afb028c04f865f1842294a6bdc60f108d266e4ce899a9aeb10fc051809d08fd31466b580a3013a35d452d86f918a135de37c86b49aeb35d404080830d7e1f1a6bacd6b1072028c04f805d00c21df46ba86791aee18146bcc70b187135de42b865e9aeb1df405180a100ba01846ba86770dea1ad43fb8857087e18126bac08101061f226b5c57b1ad535ce3a38d718cce1a626b7c89500f935b637a86b49ad7017403085750c0935a63be87f292bf25844af4d678e92209a6b2c01f0292339a5b5cb6b0e55358e24f8b3f0752170243bc09f013a0e2c2c888769ac31d1435b4d5f878220aa6a9cb7f136935464e1899499f31f1c39d487781c604a241cc83910ee299c6a28d5114c621dc533860d0146028440486df19f221dc6a9864710b933fe051809d19fd354641c860d1aa2347a43bcd53107215dc43b881d1036191c6aec71510bd21de41c85771aa629ac30685c3010601fc02f805d06fe0e0c1f58a43147e0f2c41589bb10ee25a4423884b0f2e0fb41f78a47062a35745318d5f10b218a42d983ac9abf028c05088170dbe1bf43f9870914b61d146878a569abb33a43ce8a5f169a296a6adc63b105635664db895a9aaf027c04e80fd1aab0e140934d539072020c03f85ef0bf218a26a8c5750146027450189cb08a22e5c23b81010862008c5b28d4f862e200a6a6c7990cda1b0a6a5c3150755352605f8d2e9a8f03741a34d45813e02741b28377147603f42bc81269a8703f46444d3b81c628ea69ac56d1a0d34be211854e9a1f07c45bd48399a1e1834030805d107218142d885b31a5e298c69a876d0146028469d8c830fe535060f8869a9a7f16146334d3d8ace201a69dcd3b0eda020402f88370fbe1cfc39d81e110020a145fe83ac9a77320c3fa4d39948e34de18a83ac9a6b297c42387970f46296c37f87f5814602843fa88330fe134ce4298d318e2a2f4a697c83900c2017430285b10c1a33a452f860d0102017c697867f10060c5418b828519061d0a697c60d1a3d34b62288a5a9a57307c694ca5b1a4f028c04e8d2588a21c0c2c0847c9a47159c5894d218ad206bc31d4cfb81960cca41cc60d0c86191c41c8a67102e344c67d8d1f983e296a68ac9af12e9344e38188169073345441c8a4290ff15ac40548398c36293c52585190c8e190c687860d0b86028c050836b1a2621fc4a385ab0b52211c425812b09021e5c1f683ef148e0c541d688390fe6298c68ec79d0f36296c52f867f0e75345652586431a29346e1f7884a9a27344c49a80a3013e027440486df08fa11fc2ac8423024602fc29e4d15813e027468a8d171476346607e81269a2f15ac6834d1586ca0df4689c80b0ad628ea688c05d139603f408080e89a1f018402e860b0c361822686c30d0759342e00e801f0d112d9650189cb0d022d92684c09f013a0d941bb81271475341e1bb880a9a0b0ed44154d0383e20cda680c2ed049933fe36f847e99fb0bb43e94cfb8e2a298a67ccc830fe933de2f785b899eb08bc36e4cf3845e1b62678c5e9107d) (ReplayFast.packedGroup 6 0x106020802280b7241c02d400f920e003a03ec95500f921be4aa886e924f2554493488b931e222a438c98f10e121b64c7886c925f263c4974523935a148a44cc9ad113121ae4d6886a924b26b44a148cb935a232a452c9ad114922864d688a0922726cc49248dd93662372464c9b31191236e4d888da917f26bc45f49059372268a0b2c9b902c923fe4dc894891df26e447f48bd938622f20e7c9c3039d23b64e18946853b244c14e48979226225a472c913120922ce48988b2911f258444740b192c202c2463c96112991ffe4d587fe918326a43ff48bf934a1ffa45ec9a10ffd22764d387fe8a4724cc291430b91de0c2a44cc8ed06150a76472829c839f231c0e74165917a059244bc8c102c9223e45f816481632274058407d913201f2445c89700f9016e447805a9113222402d48719116016a007c871001d21be437800e90db21b4007486b90d6003a71bc6e714c627dc36f86eb152a082421f86b90cf628bc33e802301ba1544400834702f21af415884d100dd2dce3438b729aa71b846a94d7d8cca35f264ac01b1929323e0508c8e980b19b46024dbd808a36f26e4c3171b9137be1c68dee97f70c3c5fd4d0f8dca343a64cc68319310bbe04c82ee8363025c0d840d1805203420fac02b03e907de01581f681e700e407940f1807203c210ec03b0439111e01e8446885f00b4217442d805a10b2281c09b0a05011e01380468a0b026c2824049804e0122067c029019d355e3878bae992716146ab4517806a324a17ec0a30a2d039e01880e681d300c407440eb806203aa17bc0a105ed0bee05082fa856f028417e41b9813e06e20dec09f0379013601f804c85170a2c15b4b67808a2d9a076c03101d90be605082f8842b00cc10a41bb813e06ea119c0430465110e01a8442842700cc109420f8066083a108c03304210836019820c9be700c46f94d8b8982362a1f3c03507cd38d6388881c9c670c546e64e31835e0da42034e2f82f2182c716c06d07d538ae3cd88489c531fbc27687f69c4f127433f87bd0e753896025847c933b1e746584983933a260a711c4510af611d2710c57b0ab5387e02581289c3b1ccc2df4e1b865e23d64d788f49c33081c35b497f937225fa70bc4330841385621e86bc9c27066c1d64e118ede1dc40374e0f966220f2706c27b07552246448807c9c170a941434e098c1a13f431f4e078bba0f4c4154e058c26212a701c0c707a60cc2700c1610661223602d8955111937fe3fc86969bfb1d244144dfb8b8e2b026fcc4450ab537566ea87d090cf219c0074c4d989a0eaa48cc9ad123131963cb879d0f362b1c564845118c937de14083aa9beb24b448bc9b3122d37ce05a816901d5076e0ed81d9075537c640086790cfa0a1c1d54def809616640934ded8b8e209a6f5c04b08fd37a615083aa9bcf0b441d94de58c1e378e3d18846966b2cd403e4de185060eaa6efc56d0225377621986b49bb711242ad4dd98e2220626a8c7591bad25c66a889709baf1f4c6eac8291ba726dc4cb4dd1887a1ad26e7c3b3075605ac5a24c4580fa2244440478d8f0231123c5c78b00da1e326e6c22906b5372e3778cfc9b9308bc1b14dc780d601a43c74dc58bde20fc6e1c5bd0b720ac40b58b5f00dd370622786d882b726ec4ae85dd1056056c31d4cf38d0633ca6dfca8d15ca2acc5d0c2ed174136f61fd8b669b77180c300806e9b7317f42ff806e9b6f01ac03683e29b6b06841fe4db38dc620226d8c345068205d40744daf87762ae26d6c0350d71268e4d187fe9b5707f435b4c19808630626d4c031006a153a6d3c7090d79369615483e29b47306c1984d9f8aee15326c8c1f11b22343a6cdc6650cce2bd26cacc27049522464d888909b232eac1974d8b882e128a6bfc58d15b535f63618c5b0d2d35a601880350aa1339e180832e92d714dc4b5869a999b1d3c4134c9185da1f6a5cfc6e10d2d2cf618a836292eb272c5018ccc92d316346b44939935e24e21d4c3a9100522a64d789688feb36545338581012620e46ca8a670ab611142ae80ef0fea17bc52585e914a6272c5018d57020228ec2b48b9f1006198c59e8a5f16ca25d452d881b102e304c3d183650dbe290c36180cb12e206bc454810e92eb20e46ca8a670126157408087f50ab62e7c401883710a6298c4ba83ed1b2122b64d788ac973f35f46488b9e92eb01fc02e89cb1406020c03088011b1625d41d5814a9923106c2e0497599ce200a39cc7390b811fd66ca8a67012620e42e18d7f0c5617942be8c91149615742ad8d5710b204046888a3b14c6111453589cb14061fd4521837f061a0d1440e880316ca2cf420e86a503ae1a223fac0a3013a0f2c0658369194626ec4d7893911ea25d419882ff0ffa14f4211880308fe1b7c3fa4d7f9b2a299c41c805d00c2170c305857716f2156c0808d7e99cf2cf420e8ce69b331c2440e4d7f94d615dc6ab8d7f1b32357640d8d5d1039366652d805d13960dfc1c18a4301ce28fc651854f1376108c4d78d6912d2295c6a0c6650dca35026a9c7591866354c4134d95907201740308d991b3e201c6cd860b1b2a296c6d0c5751651366e41c80a3013e366c04985e5149620e4329855d01fa36726cfc093107215942ae80fd147615b42b58a530bca292a6c5c08100be272c5018d8a9b3715ec32f4d999072366c2ae85831b31))) (q (ReplayFast.packedGroup 6 0x3b2c2a88a570ee6362a782cce916053c0e0f8869e9e0317bc6b48a3f1dff370c77bc60d1a353a467378e91159e2a642bb8b931dee2bcc38486f7160a2bec77ec79d19d93bde40d83ef13960edc479890b1c620e145414ef5960a1e7457d4e918602166c7488a4b13be2a245248a151a36183430986111b862d2477c8ef5158a1e241f783b71dee2124486890b11ea23bc1988395072602a40ab8efb8586224a77cc36506da206c2c28a729deb292c4ef8d1b0c1a370c2fa8ef5121a266477b87451662302c5648acb0f36372a77bc83d076a0fbc20282ed1a622b2a6e1c83f1b8620ea77ac8f513953a060548e809d230e442f7883f1d2220ea779c4f11b153b562f7883f10760ac46b48dc51d9e05d40378b5f0b7e02d47234ecf8bde367a748c2b11b3e05d41f14e6f9cde3b3c5504e6f9cde3b547488ef195ce2b0c546836f1a363bb6306880b0aca15ac53b8a8d10121bac570845101fa1582774c4510dfe1ecc36a4e919cde3b545618ad10a322a34574830107223bac7488adf1db229dc0658ee91de223c447c88f3117a21ec48585390b863bb4571866d15c21bdc5e94ef186020edc1984eef8f562122748ca8d1dd60c041c889cb11e223e447988bd10f6242c332866715c22b8c77685c31dde29dc2c28c151d213bbe06585390aca344a776c83f10760ed43b68dbe9dd70d941b6881b0b0a29da774c5651d253b9e37b87091dcb2b843ce8ae49dab39bc7618ed506de346c3078ee39dc22b022eac5d90baa21a21dec30107793b862b3880a9dbf0ccc296c7f90a5a1a6a76ec80910161bac2b68ac71daf29cc5a1c45116853b5668d860f15822b6c76b8ed49db722cc4bd4ed78c1e18341808ed714ea3b662c28e6c9daf07c41b680cb066623dc4bb85811a2634c42ad8ad515b211144d44ed595a63b4e2c08e929da31bdc6464ec78a3614744314eb986ca3ac62c0881a995b15a46564e6f9d623b1c5748a8d15a22b7c5508e6f1d9a2b9a737c301151a0e442bb881b17260d947378ae307de272c1db8d1b11e223cc47e890b072a0e4c4248dbf0b4a098c3cb876d117a198c39e4e6f8dbe0d942bb8301151a07c43338eb912160e441f783b7109236fc3d18e6e9d8f3b1c767cce5153d3b26290886a9d8f3ac47618ec71d923b361b78ecb8de22022763cec71d9333945694ec79a36183c56d857710360fbc4e583b711e6242c718838514e93b162bb8d129d8733945454ec181fa2e5a75fcce515b93af66d08ad49d77296451288869d73259c479869b1a920cca758ce951a3618347588a8d15ce2a8475bc36f1b423abc5704eb58af23ace07e855c9d63346c3068e950c1e2a2c54f8adb06de368456a8eaf8dd62022756c6730a3e2412755c21b04322c9a754c6790ed635e2753c6771d4b36845cb8c2309f2067c3144ea388463a8635c86b5055e083274fca971d062c0a74ec2ed08093a3e747854c9d3703f41ae43bd877a3a660f6832e9d2f0bb44d94c978ee6325c6dd883a9d2b15dc749c70f102d3a461db8dbe992f1e2433c883d055a0a8c35d873d0e8210e42798c969d1f152405f86ad06620ed44214e8d86de202a745cac919d22b2a744cac71bc62b22743c42303ca3232742c7090d6d3a0e176836708093a0609a80d1114222e273fc6770dee1b5273ec677187139ee1fb83f5110d39e6400835c9cef1bf440c4e758b2239b2739c131167539c604d80970c7d39be37e8ae0949f293c00d8017003224ca736c385103539ae1c288189cd3175421585369ccf22dc5924e6586ea0dac54249cb876e272a731c2750e7d398627584f508f9397e726841d0abd14061418dce89ff140427f88869cbb11b423887f09cb71e3403784410d75396616a82d903c5395e11686dc9cab0a0c708873c9ca7384439d4e518e8626e41424e4f8dfe1b52726c0450082157a725c1af0c7932e63368cb89c931e643944e478336052a722cd9b0e9e1a5a721c6670d2d325664a8afd0e9e2bba6d6c0331b5939060198031068938fe3438311100538f634288029c7710c423b4e398d021b526c8c6ef0de62bc264ac7490eb22bb2619cadf0ada29e251bc6850d0e008a519c54f02ee1522517c313100528ae080835c944f0a7c39e4a03803a0c4c5014a2387821d645058a1f986e20a250dc04500861b724d8c1d31361285e379880894270e145374a0f8cf21cf435b81df1361282e0f88b80940f1b845484a0381ba27fe1a28343055a083a4f1c58d10ed272e180836703e20cba4e3c58d13871c3c40e49b98e760a943a149b3835e0dcc20549b1854208324d7c1ef16f526b63728d9093571a0464a49a98dc230ca011c9f70045269e4ef89a6934b27fc4d249a393ce268a4d0c9fb1341263e4f9898e92c3275c4b04955939e25524a6c9ef129925264f58948928f274c4a3494393b6250a499c9e3126502464e58090920f272c483403f805e00fa026c02f0099011e04a8046809302540244047806e011a024c037009102464e380908037006c04840198032024200bc0170121008e5178022934f285c01149a5946e008a4d1ca1f004526865198022931f28ac0114961941e008a4aaca070045253651380229293288c01149479416008a4a1ca13004524ce50d8022920f280c0114087810e008a042c0850045011602280228087010c011403f807e008a044c0890045) (q (ReplayFast.packedGroup 6 0x26ec4da88f511fa0cc41ca839310923e060608efa9eff184430983c11abe20a42ed8b9b10d22234592898b10920c041e087ab05861e841c98767120223d45054b9b86022e6a7bacbc91ee93b7676e8acc9efb2c844144f7b8f462be2644c0fd06ba32241b083170632152420a80429ef3183475a4f778e4a09aa7bacf4114e53dce21f86bc9ee310fc2a74f6f81fa04927b6ca6514923b2c52a8f6b9dd6202a7b4c0bf1e153bae2b28b0c9cef339c1de81e716752f8e21c8548903f31841f7881f151a2f8c73b8eeb10960c041e08187072a24047a2c8f50662032c76c8a769cef2f8c5468f451ed20d9442487a10f5e2b9473b8ae09ed321247aac30107821e843d587af05862b945718ae1072619fc37e890111ca23d44e08ce7141620a40f28d6115bd3d165f18a8d14a2279450e859b1dd63c8a02ac301137626d447a88bf11fa0e541c981cd0e4e09ac02a81ed026a031419a4f2398023bfe18083c11116224445d8eff1abe20a42ef85e1110a2e6e1de8291173623c277fc301137626d447a88fd1ed20e525f1ca8d15ce0dbc5738f231519207e2cd83010782175c6af89bb136a23d447e83950726212442582c30c1a184c3088eff17c615947a28a3d1412222c45d855b1ed211441b28a91103e1e7438a8a949e8b26ec2cd83c106ce0b0c47a830119ce0ef41988f6903ce14a445d88bf11c21c9c1354be38bae357c4da884b0c22184c42483c1060223f41c982c3072a26fc4af89bb11ea24e42cd8be31ec63d1451e8a0911162c9445d8135019a0cd429c81c31ea13d1649c8f6310961844309860d10920b0c47a859b06023d141b68f41147228147aa4f67819a0cd27aac88b164a22ec7b34f4592723d8c42586130c1a212416188f50602339c78083bd0662079c0658f411ea93bfe30886130c1a3bfc54b8f451dc13bfe2cd8eff1e6315942b385691e613da61808f010662031409a4eff8bae357c4dd88f512720c041e08be31dfe0dbc5188a65164a22dc7b18f67826a033419a853903ce3d427b1c51d018a14e277fc5d71abe26ec49c8be3137e257c47a830107823b846738f01077a0cc45188a6503ce031477f4f559472281477f4f23901620242b586eb14ee2d0c5704eff884a39be3088f22884b22442128b2498c339bc63089d714862ab47aa8eff15393d567aa8aab07de3d8a7b2c667154d3d8e4248d310b02344c7b0caa90f3a2a927afcaa70f362aa27aecaa91c562a9a7adc83f107a1e245a44f598cee1ada7aacaa10ace3d527abc6ff18453d56732880a884b221421288669e5711442b14dc58cd619a44334c619cde318457489e714a637145618eff8bde3bfa6e2ca8d14a22874180859b076e0d9c6e2895713960cc456f80cb1e5629da776c6770cf22b843d18ae292af0edc1f7830111e223f41ca83931092212c0c382c309ca186643989570c31371654683ef06ce2b9c776884a996b2b943cd8ae298c30c046e28cb515323184541836d07de3c6a7a9c5d5195a3d4628d851d10cd3d3e2c0855c9e9b108c35c4f4b8cf21ada7a4c1d90509318654c8f4906de2c1c1b28c609e933b8476c8b069e8f18347a0c5851d6532d66e28cb51cdd3c6e1db8f1a9e5716647494cb5996a3cac7a08e65152d3d161b88f439e7629b27a0c3671e553cfe79c822f0ac618947894f3d8b0611442af4f3b8c1a3c9a79cc22f08b23c4a79bc0950132093a79ac60d1d65109628d84250a6d3cae65a8d1b0c1a0c041f783b71e363cac799c5650ace3cc67598a809e5f3c9c5404f2b86020fbc1db8f1b1e4e3ca64058a809e4f03f42c1855c9e47136c31c4eb99e3a09aa65aceb906ce32d278ccc93147532d675c8ced1e560c041c88f291a3618344228f2f196a24044868f19107e0ed41ca812b0b793c6679387450f2e0c041c885f30bea0edc7188405135a0bb479189f71e322d22791cf2318153cbe1c88f290f2e20f441d83b51b6e17d467383e311e60aa44858f2f0f2e3c66718840505da3c62797c7150fdd3cb62c08d12996b23d465a4f2b83e20e4468d860d1e52184c7938f2a9e53017402f87f507c620fa793cf291e4e1e245a48dc29e4f3ca46e185f518163c9a795c391107a20ec6db85f507c620f4154883b0bea1fd41da88450c1a07c43cb83911e5e23cc4858e31080a3cac1768f2d1e313cbe41e82a9107617d43fa83b503da079c0f887970602166c1c88f01066203140658f2b1e5a3c64176879b0f42101448588ef072a0e4c5c1c135170609aa78cc0651e3229fa796c7090fdd3cae0328f1914f13ca64f587730efa27cc3cd89f69e4f2cc4792caef0f362bb2791c9cf13de166460a4f218b32344a78fc58108fd3c7628d86738ce622fa75cceb9147e274c68d860d1b862d242fa85f306020e446768797108a0edc78c8a6d1e37032c7188c1106613c662c2855d0ab603ec07b814b0b8213bc20d84a31c9a3c5e5988f158d0e09e439e4f0186020efc748c0cd066137167378e911b8a3c02789c01b002e010a788c33102ae0e52780cb071e022a62787c8b711ba09ac1cc80a902693c1e33b876b1e0d3c3633c87770d753c2e21f85509e1319dc783c6f50d6d3c061b78acf07de212c30688090dd6368457d4dc59b8a2b345448edd86de3b726e2cf0106ce3c042f7883f10760ac46b483911a3618346e285bd0b7201840418a671612) (ReplayFast.packedGroup 6 0x23bc1988ce7077a0e5442588491802055c0f381870c1e1e843cd8a19149a3c3c5924c65870a21da5c1cc6517053afe48e844690ef166443b4d5581fa16146aa4b838b360c0475f8d1b0c260fbc1db836705da212420287a10f36243448588f511de0ef41988ce7072a0e4c054815703ce2e0a75fcf6d14fd31961b68ebf06da0fbc424879d1e362b1c3818c649e2f16045944ebf9e662b2a6b4cd691e2e3afa7c7c8ed12b13a0e1f783b71d053c5e78b83ef109618343078f8e9f1b339456c4f17800e3c5c75b4f8189d20bf278bc36d10a60fbc180884b1092300430786131432293456c83b71f5a3e443d0890d111623d445d8cbd0662030409a4d6987de35a4425860d1f1a212c3098c01109229a451a859b06020db41db8fad1f22243448588f511de32f41988f81072535a61f788491d6e0e443cb85ef1ad2212c30685770b7216f42a685490982105c7c980e101ae2c240a5805f011a021478b8d8a9f7f16345864fbd9b3e3e4c2de4fbb89de128a7dccf931b3d3e867d085b89d6f001c75b882310b93ede3b586b49f6b1aec4d887409f670c644014fb18dea19dc3be86b69f5f2bfc3338af09f5b0fbc761c3b71c613af627a86289d6f3b0c75e8a8d1a36183475b8ae69f570c5c7d4c68710053e9e18b8b5a9d7b3af468d4fa58cee3e2a7d1cf930b7d3e860cd85be9f3f222c4624f9d84621b727cdceb314f53e66240873a9f2f08ac1ad4f9382d202d40734ebd9d8618343078ebd160e2b6c2f785bd02560fbc0898f9186020edc718839511de242a75ecddf0c1a3b0c7c88f8d0aca183c3068ef10c1a0dbc40486eb07de3af418083910bde3e4c2de88f1025623f47cac3b707293e4e2f78d690a9215342de85b9017e05a405a814b082e1304198808d00fe0ed42518b3110813e467618e8d183938061808e009f1f3ad453a4f8d9d6a2a0a778ceb514d93b0e7618ef09f171be46114f898aca3aca7c2c773108138061df8e009ed712f44344f4391ba09aa761cec31e862a5c544856719513d0e7a18ddf159932f618083bf19793d0e1b68f3387de3c6e1808f1a9e53026c04b80950c820454456895c9d873b0c7a18d1a9d87346c3068ec31e4e29ca761c60d1e663cec540836f1e5131861e1882905220e4a470c3f707ea2c92003c00718c23b0c54e8f6b1f0a346c2e1860d11c13e167618a9d15423e1453788d7138221f47c449af8eca26ba7c4c57710360d947c3c3ef1e893e167618e7515393dae0038aab18c22a847b58a8506f23dfe2b6880a9ed73b0c54e8a6f1ef2346a761ca851d860dcc7b58a6f15563db61f78f479e8e212a7b5ce651d872a844e68aab07de3b0c4e0887d109618347a08a6f1e8b0eec0d784069d870fbc761884a9ddb290c00b801b00322582761caa1139a2aac2eb882b078a0f0c41383ef10922a8430886130e8a290450689d50f2e3b0c59288690ec61d7c3aa8aa315522a9c3848679141f283c4014ec38f2e1ebc3d587a1154a2a9c554867f0dfa308a4e6cee11541001e00389cd1d853b9e4db8d5e939b0d9c4e64dfb8bae37ea4e6c007139a3b0e7618a8c939b001c1808c610782273456883ef1dce23c447d88fd13820e54425859f1abd3b9e1f78eed1e8a2b0c5058adf10923b9c5c94f4595a20c041e085cd1abe3d144dd4eed95ce3b2c56f880910921b7c37587971dda308c5704ea79dda1ada4e6c00718c227341f78bcd1d4e2b6c5e68a4d1432278477c8ed91f0a29d2753cecb10122b4c36f86eb1d4e2b52788c1730251273618083c107de2f344f08a19149a2b042eb8d5f136a23f41c988491096300416186131dfd207e33286e50d35001e40f859b18c2001c54683ef06ce224e52889e5143a0c041e089cd15ce3bec4dd89b511ea23f419883951092212c600815701523d540c388929df70c041e08d5f105212f45cd8bd702b205841ca8edd866223d44804bd78bc621c44a849cd95860c041e08ecb15be27344dd88f50662202c05f85651ee127365618ecb15be357c2e18f6a800f207c2cd8c6107de001c54489cd17ae212a6d1c019128d2f5e1b28da317ae2a5a6d1c371183b3de453649cd90963be45048a3d06020f043098611139a26ec4da88f511fa0cc41ca8393109202a477d49cd8c1a357c2e1862d10162a5c470c57717261524318c45f0ab5001e1b380068a4700644d041139ef22a02003cedd0b360c041e08ef9183a000c4dd89b511ea23f45cc8ce7077a0cc450583950726212442581e701520b0c3098135117222ec45088e101a209ac3d18727117e148c0038f8314aa296437b8b928007212c6af86310c5a18342e183010782273400180951d6a367c5bc8a39017e03bc6d181128007357c318862d0c2618341e088291736176c77c83011efe21c40018039006e22ec75a8135140a0e5408988ad12013be618083c11e21377e2b68ca8983b166c18083c1183a26ec4da88ad11ea23f45cc8ce7077a0cc41ca83931092212c0f380a90586184c09a88b91176228445288e101a203cc1358727117e148c0038f83012e02546ef8a64983b357c2e18f6d1096357c1e0860d0c5a18c477c89cd983a3ad44e64ef99abe18b47bf880b14613b7676e8ef91f0d3c4670389bb136a23d447e8f109f0f285452489dd0b360c047ba8e031f0b3e0c4254e039c0e30dc7014f838c22184c18083c11efe)))) (q (q (ReplayFast.packedGroup 6 0x9ac2d286729d3f2b2c53089f50782357c76e8efa9d1b19bc45f4055822e001c68d857b06ce0fbc7468b0914ca28c44fc83c106023a7c30a861711c226ec4da88f511fa2e041de83931fae21240f3805491c3185c30a8d5f078617442e9886911c13a7e7468b0914ca28c44fc83c106022b6c74f89bb136a23d477f8331159a02fc7f34e9f9d1a2c245328a3113f218ac77d8eff12123a7a77fc3c1060223f41ca8fd71802061c77f4f238eb21f42746cb031e4615947464f4387261c8c4244f2396060dbc53089f5145a0f04180862b07de3d0c47888fb11fa27041c983951092357c16181870b3e3c8c77d4f4396060dbc1e08ecb15de18341808331017e3dc45658fc31d6629fa780c9b511da16a25c1c8e51381045e0038f0117062a6454a8d1b0b26045a460c53b039b21ec46041178c1a21545048a3d06020e447f483ef076e3f2c54586150c2e045c54485191fde23c447988fd117a242c1c98fd7109207342028b250f360bac7a14fef876e0c0419880cb1db229b2650c36919413f2e1b2881a9d1f21542fc85530cc211bc40b4b839e020c040038d1b1d1e28d45348b0507de0edc1b38b829d1f164c74783671f963fae479890b1d39045e42a85f91f8e2de47f581170cb53a761f78e9c9fd721542fc8fc716f2196c059816f01cd3f2e42a83011fd63fbc7e583b713963f0c76c8a789fdf0c041db83311fdb02fc7e34feb90aa3a4a747c57d06ce0edc1f78a61145a2154306830107223fa456c86150c2e3a3c47888f311fa242c1c98395109210142d282c305ce22f45928727039a3d0a747c855102e0d9c1db830113962bbc7478acb1f863b6453f4fe98bd2196c41d883f02e20ac41f148e1964a23845fb4fe78bca15327f2c6ef1ae53f8e3d188489d1f17e47474d7383e235ca7a3c84719d21e7457a4f019e8e2a6454b8a951cca0fbc42487970f361e745498a91162a3c045474fe19256140a7efc6230c423c4a5c1cb831d393f765a8889c9fb704040734fd9813602643ec4fd787ea2fda5f2c78717c93f4679b81f114a93f3e33c8773006600d435d48399fae027c05188390cc13f1e2fc854c9e8f3d1c1b38fc71f9e0fbc7e841318cce22f2058c5190602031409880b09faf027c051865e9fab016c4984f6786020efc7b34f0388561d6c7814fd38e8e1a5a7e8c8f312163f427e7cfc707de21243cb879b0f3a3f3a7e8ca171d3d3f3e50b8aff15f2272c7808af09707243448588f511de0ef4673839517060e4a74ec3b71d393f362bd85f916193f2e4e58ac49f93272c5694fc796060dbc4048b0306de3b2c57783ef0dbe1bac57b86771786308a7e2c5871f3f17945864b298af62ca274fc3b71d3d3d1e5838b0516130dbc50b400780062a145508ef9000e346c306860f0c26184454f83ef148228342c088490ab6114455287a30f5e2a9c5928b09138221f47c68f4714dd2c2652089d50722235c7c585c30bb6175c2dc85bd10d22a7424c82891612367a7cbc6fd10393e361b98f869f1717741e2882a9f070c5c7cb43c387863dde3b08828800f3be4411885d000d3dd633b8bc31f153be60018007155a3be44298aa907de346c30685810ab611445d28aa49eab1bdc35b4f4586e606bc2044ef980062aac732800315562a845568ef91dc22a72794c67104321b12780c67f0ee61be45074ef980062a8468d860d0c1e2a7c2f785bd0aea30747938f929cfb1be473e4d599ab218f275bc1ad02c218ea753c43f01e315d42a440a7814e03c260ec5ef0a99224e2f78b0c80070c040038eb7000628744f28a51151a307457483c11e520fbc1b388931586212c60088491eaa3be475389bb136a270447a88fd10fa3c041ca8407030e3cce7cf81b09d4f0fbc528884906ce0f0450e8d5f105217343a2895713962e0456f81e50e123a9a449c36707de0f0418085251a36224c2bb8edd1abe26ec47a89cb06622b7c05f8f709e53000c0038eb7183a217a77cc3c106020db47e188f111f623f44e083951abe061c2e68efe9dcf07347bb4edd8602170c2cf8d9f072a02fc76e4e0391ea0cc26dfc599138530765468a51143a0c041c8885315ca0fbc1db83671b7e243448588f511de0ef467383950726212c5c1cc011092079c0c382c300ab2c943cd8f4280073adc001805515120fbc799405580062e0c75b83ef179a2a2c425860d183a04141b48f451f7a242c2e18ee680072e0c75b800307de2f341e08e031096183430986111eea175c6af88491e523be418089b511fa0e4c1618395137623d47c6807d11162c9447188bb00aa14747a8813503ce3d9a7bacf751c070f04180884b1c06175c7e18e81986e357a701c36d1d020c047018bcd13ba28547c14fc386da3282794cf4114093be67a08a389d0329242eb80cb0ad23ca2001cb8307823adc18085251a36183c30983ef1f860d9c77c8003137626d447a88fd06623a041ca4fc38c1e0db4001836d1f83270443e8f449f231c5440e4f8d805200ac19a4f6d8dbe207227fc09b09fd35a637b881c97073adc5c183ef1ad22a24799cd1b0c1a3c6c7a08a6c9e370da478d4d699d6e2e0c54c83911a3618343078a8b0bde15dc5bc85bd0a9a065c05c8f9301c2052a5c1ceb7000e35a45c18acf07de0d9c78d8f6d15053c3e3818c2297070c044298b831f1a0fbc1db836705da1014486890b11ea) (q (ReplayFast.packedGroup 6 0x5400980110f2e33b4821505190162682827cdad13d541362ba8da88cd700540098011061a258433589a7002a004c0088339134236a42b28caea07f145423f4ef98342066c1d7466b802a004c008830d12c200540098011067226846b089cf0cd61594822466b802a004c0088339195e268219cc339206919a6334866b10c50ce62c080110026005481f89a50672215442990390022004c00a903f134a0ce442a831f0e363be4821c315128540ee032802f0066097413082cb05f10ce65e980110026005481f89a50b021c3c38d8703103627ac4a3894d03e240ec4b78d0f0e8a0ce441e503b86ca40a44ef82ff11f640ec199503f802a004c00890430e1e1c0c38a903ea0971b7c00a801300222164011862f0eb22cac4f789bb0e0a41267fc8946a08f1e746eb503fa07e008a822c031005e3dba81ed03d0045410e8218365175d410e4008dad13d640a44ef8035005e160423f8817103a410c81dc0cb2075410e81489df05fe005400980110706251c0f8833311ea26ec18a834d13b615746af864d0bae279a50fca1f066141062c98816a07f27ac81ec62f12990ce619c806500c60c541f1503b870a273a0c8c129024a06440dd5039806a00bc0338f8188f63e0423f5037926e18ea81ac30d13ad0d561aa86dca06718bc0115031885610a459d502f8e8a1d6435d89eaa05b22f44da502b89e216fa814c5771b51409e3b283cd106140962b9854c9ae307cc6b850238eee1dd403750218716407e0718342a03b01ac0348792a0370ed41a350198e2a11fa80bc3df07c201ba5bec83d10760f7c1f08b7c98d720f441d86b702f231aa80ac3db07ba36ec03784cf10753b5676a85ef107e20ec1ed83dd099e01ba809c519202317146565007855a401a807c1410b7d40364dd8828a0171dac3f650098a2a11f2803c16b07d5401615283b0a0070eb415183b2a003063c32c4fff857e071c1344ffd9a1a0ec41698e0a9ff7082435b4ff987960d9c0f88e8e941f198c50786969fef1bbc333879b0d2e3fd66e58fdd92ce265a6b9c6671fba35ca7f9c3cf0356102a747c8a911ea1a646a9c7fb065d2ce62fc883b107e0ac459c806f09962e8e32b8661032a06e259cc17102ea3a3a216c4ad085925c65298019002e268a498c1eb167124861e887651051245e3358303120918be3ac86650dc21e7442389170d8635f46a989731a2a00b425c8967136e26645bd88291fb21f440b1829700b6136c31789310a05245e3ce884912e2211c37086650eb200f427089211332265c4548d15136e2dec34b8ba3185a209c414840f0972058c14b8fef1d7e12e410b81c107da245c433842d0a3a14bc40388bf14ca0bfc1938a411fe30dfc1ad4fef807a3fba490c79d108e138401e884912e2063437086650eb23f643e8889110e624ac4908ff10d2e2d444de8827096a18bc2814ff189c2103c2234fef90d23f2a4b8c79d0dc21d6416282bb185a25c43e94feb86623fa65d985389faf1a04341898e9f9713847cfc18d16493d0e114838304b93bfe060830506612fb62a6854f02f22fb25a0c66d168139464008e509df710ec0784ef18032006c0204edd8c2a303a75cc7b30dad3a7e5758e9d9bc62bb2507c4230a9123862c98859181123262208d6c8b4b185442343bd8a3216aa08bc007022e015454a83ef0b4a0ef42c98a96877b159465483bc8b4b28244e88a3d07820c042d288c9152e212c7eb884918021e5c3cd879d15262a4450789bb136a23d447e8393072a061c445807d164a22ec4718a2317020cd47b38365018a04d428c88bf1b8a35a454748c98b4a282451e83c10602212c74e89bb136a23d447e8393072a3f5c6008187164a232473288e09d3b183450489d1147a0f041808d5f0786177c2f088691d3a23d474f83711d6629b274fc3310a62202a74ec901072a3f5c6008187164935862b58ca88b4b282451e83c10602169454b884b1fae212460087970f361e745498a91141e26ec4da88f511fa0e4c1ca8187111601f445188e314462e0419a80a902ae2e6e1b480d09447070c146826a941f19fc1e088290e8a1d6454786f7141d16965448a09147a0f04180884b1fae300430685a5137626d447a88fd07260e540c38d6f119623841b88ef091c32c5419781c3051a07da2d2ca0913a228f41e0882911c21d642d28a8a8ce71bb454745a59f3e2a3a1dec59514d907160e281f680ab045c00380551a360ef41f78367144619cc2d28b9b1ac2242474e4d619abe17841e185df111a238c1e088290e92173418088fd1dfe0e4c7eb800504d516965cd8a230b492e6e1808feb1731288e51183c114aa2e9452c86f71d3a2434485867711ea26dc5c0882903ca35822d2c62b0b4a19ce4e0887d1d3916961e08d5f1df6238476e8a14877b346c51689f514c20fbc2d285970b1229fc565836d0779169653089f5145a16941b383bd87820c0433989bb136a23d447e8b8106620ef41c98395109230040f380c5030e0b0c6b7807d10d6238c75c467387820c046af88290bbe17845cd888d10d2262c3398767141623c447e8393072a2124600818705862c92339c3010ce623d478e8331018a39da339c9011e8516961b38acb14c227d451683c1060218ac74f89bb136a23d447e8b8106620ef41c98395109230040f380bf0152061c1618d6f00fa21ac7f388e315b2) (ReplayFast.packedGroup 6 0x1d145d5884b1092183c3cb879d13ce27dc42c8bee9757004c0088015006242ac4f540638022005400986bf006627cc0319067029a42c45d5905193ae0dfc8284bab802a004c0088947006227ac8318bab1a1d42c600880630d7e419c0a68015002624cc01889eb128e1b9401989f30e8a42bc4b0906311f221ec40789fb070a40a44aa89df0196146484a8539134a170c2e2883b10aa279a857c011002a004c019803113d642b61bf90ab99be2682831c015002600444a3803313e600c44f58339063e07c48318385205225544ef80cb066e0ed41d65053806227ac4e48025097610a48298884a0c71afc19c801320c6379e6f38232a0cf0ce4009808b0206419a854c3ef1fc5429e1e980c7066d390672089d6a09b41344d350a582060d72851c21706b642861f68fe2a0e30b7c3f85053938a0094182830310c54126376880e9d6326844f9880a81230fec1fc8090806727cc00a8013002200cc8284cc7802a004c00880ef01fa331c4aa4bf1835e043a019c0150026004475889e70066269442a8bf080673ac44f38013002200547208961006227ac82488592096008c81d80330dde251a824ceb113ce00c44f5859320e22082019c03113d6005400980110c5e1d6459689ef137600cc82450398bae40e2758d0531d61427e3818478a0a700540098011213e269442980231c82258482689df13e600c44f583391e86255406581af20a625744b188ad1a2a21f408780ef06ba0d7c1f68217081230b417689ef0066274a829c0150022004c7a18955035e41344ef8e4112c2032c84f89a510a6008c01a802f2142414c31f84fd0b0211fc3818c1f1299414e19c80110026005484f89a5209a277c2e289331006170c7a18955035e39044b080cb10a627cc30685bd0b72428c457890f021e3eb4077894306ba158c0a383f920a5428e00a80110026008c4bb8581006227ac00a8013002220742ad84450d9a26a44a650a193e600c44f58035005e005400980110c76190430684fd0b0211fc23b855d0e061114077894d021e3b6c4d4509f8026004400a8e4112c241344ef89f30bae328c4dd89391e86255481cd07b0ffa32b27e7c3f3110d27ce4f989fb1f9e004c008801506ca39044b0902f86d225527e7c3651e8716148224e4186723902019c02f006633663828f4293e70d9401889eb005e00cc66f89ef13e6274c1148cdd04b927ce0188cd913d521962dc84f90e75060e0c0818310951fa616682f880cf03f42bf8c0c806300d401987e913f6019c01889f70efa369a018c013002200543f489fb10ca00c41f680671f9e27cc4a6879910913b4616b823290cb00d40198ed080631f2c0338fcf13e61fa44fd8035002a004c0088033129a1e6443286bd0e8a00c48178383207540be10b80150022004c4a68799128e0bb437487d31332345465c40318f96004c00880150062258419c835b06c60d941c2838301de25544a382ed0dd21f4c4cc88ad205e205c42a9038a05f15942c9858d13ce277c663c1af0196043a432c7e90e1e27ea033c013002200543f489fb006225844d288650046019c81786df0e221bdc4a3894d0f3a1e42432c011002600544d287e913f600c44b0833900ca018c01a80331b4e1c241f587450ed61ae46468b2b13e6198c4a689bd0f46260c676872b109221944a1479185da0f2c6eb4031867200c40198cc680cf019401a806700661e4284ec405213720a482dc9b71215416610b83628fd3005400980110fd2251c82c905b1011419e1198362a0c70ce41ad836301fa0e3a82cc33906ca0dbc82c47e98026004400a909b12c20dac40585650fd20e046d4c9550ad636a23f4c0130022005484d896106d6202c2b28035005e00cc83190670e1a09843f4847ea0c7004c008801521362584831894d06d62c64011509b867200c4019837b0689072638986bc838307240e0832ea0c700d40199062a037275c19c80310066406a817c0150026004481747cf8f9e102a84cc3d9068d40be3a48759205e263c33c89ea9b5336a44d350978b9a20aa84ac5190b9a14e2849c85918293a661e38e9885270a4c20250918bae357a847c5790a9d423614083b2a117232c0fb508989c21b0a843c90b136e328a842c2810e85420e1e584049d230f24748503f806a00bc38c903ea10326ec415507f8e0a207283ec84b180218627e5c8671f9541ee1e580cb0bae41da83cc015002600441da83cb134a215441f5077866241d647a90739376328a418c83120d327dc38a906890631d644185071802a004c0088715207b1c0c81e506f8b8620aa836c7a91121416e01a80330dbe1bac82d486584c62192835c2d1050d3dde1e88f76a0d300d401785150af611fa3c8c6bd0f2219e435c5067806a00cc38686bca0cb183c42585ab07da04ac1d650638df63232830d029134d417e2ef8826a0bb1044245505b991a27ba6b9c6ef1ae5416672089d6a0af0d9412b50558e261ae2829c4ef0121413e3838c2a9c0b0fdc7025035802a004c00885c30bd224cc28c85388cd70e841424339802a004c0088339134219ac81a8808a0870dc482289ce8cd7005400980110cd6008c19c89a110021b7c376904ea05f00d4019902ea06b00540098011067226841b590349b5b0a0439e466ba08619ac1b280150026004419c89a11002202436f8dad13d61b8c7ab89eea087))) (q (ReplayFast.packedGroup 6 0x294c2ad855d0c1e329c20e8a4f094616f434380b9120d2e9e33c86770146028404e808101062e9c53187090f921fc43539018974f19e452f87f50146027c5d38a530cb233863068ce898b705242df4ba78cf2297c5d38a6b0e1e207433b8a5b0f32028c04e85d71ace26ec23e8d15088a338433186e90d852e9e507870f103a19e452f867714b61fd433180a3013a21545298383147e1ba4176847f08fa1a9c2228841174e0ed44bd887d13663c62507c8170e1e206c1b288170dbe1fd4040807f0106295c8578a6b107e20ec1da874506fe3bb462d8a4b0a9a283c05f896f0e3623ec6818a3e98b7295c041808100fe205c40d8c0914c61fd48578a6b10761d1402f80610f1e19fc1bf8eed14b61a14051809d0a4a110c38d8477147e11146878c5b135142be6048a6314ae18bc6898a5aa15b15f441c50ab81c6153283cc775086e1cec27b84209e731bec79c506987b20c3c1d550678e8e1ca2831c35f1da20d72830c01f01d141661418740a0970d141a081752095414e187834120a30f541eb806ea09b0c4433e834506821adc35c8175099e412e158806e97ef0aec5fb50458e0a2eb2821c82710561d7c1e28884a07f0e241c5804ca07719f435d50358aee1522817c4d102f201ba764c51f1d9140ae187901ea05311445cb8f570db638e407b86830085408e80b85ff168e27cc80dc3db1079405e41f883b07ba27ca80ac9d707c220fa7efc8a911ea354c34d4f9f8a2a161c32b4f5b8e023d0e11386d68c5b3d0c415862d10153d0e4e0887d101618d42034f3f909230040c182bd16493ce638087948d3f00b4015869e9e27016c4c687669de30374072814c9dd340ac2de4ed59476006400d801712a93ac60d685d90c753a060ba80e696fb0bac443401180222df272fc0111da9396e00890149cab004480b4e5380223f7a726c0111de12f960088be49c8300448114e0f8022383a635c01118d52fb60088bec9673004459c4dc38022370a708c0111eb532260088c889c13004479c4dcf80223c4a6ddc0111e7d36e60088e5a992f004464b4db180223952280c0110a01021e00880869b530044729408580220212020c011008102260088088808700440214c0b80223932022c0110089286e0088a1a96eb004472f4b49802236ea3c6c0110f192d1e0088db8968b00446e74b31802238424fdc0111b6127ce0088c0a93d700445a449e780222dd2037c01100dd276e0088b4493af004459849d380222d1a441c0cb035e005419c81151ea6220c02449cf82f205b41d749c989821282335c2a30cd527160b5814a92db0a84142410b8022042a499c16d029924c66f1894c906313647cf424f86ca0d82085c7970f3a286c4a6403386860d1c1c4820e806300440208043171100be2158429126100963d786c4802b07ac18183328027164c6894011802a004c00880330aca00944eb802f06fe0df46d489a0805f3904012c033004a00bc4fd8365002a004c0088f43205d00be1b285652085009601889eb002a004c0088025134200cc4f9856b139e159482283811d96251a012c9f30066159401789e7004a274c1c1903f0e3640ea017c569139e0e147a1402580661594012803113d600540098011103a206c42a904b1349009601889eb03e227cc0198015002600441c28955019600bc4a689db0dca234c48580251a1e207c3a2852f126623d44dd896d1062269442a8d3100460bb4127810b081525b600a801300220ed41e589a510aa20f2012c03113d627244e2802512da25bc43d88fb06660cdc19c87fd060a0c0c1e490790b8640c429e4cc78e2e2e1a4f9c011002a004c82649ef9d022e02031c67f0f7e36b2019c06313de00cc5a189ce806b17e4812403393e600540098011006600d48284bab8eca0f3441449f78e0230aa4abc67f1dd100d64ab8033063e041411a838f00c627bc017c703006a00bc228858108f5277e42a904092af274c00a8013002200cc1c18eb080c700cc01889eb002a004c0088063070642aa499c03113d60ce45bd833712ae0cca19cc3c703e60cda048c79d0fb1018e01889eb002a004c008803313e6018c04889e70c36019c85680150022004c4aa8947006227ac4b0838f205215f44ef855b019611144ed8973135241a2048c015002600444a3803313e600d401780910f3a27dc8578961067227ec1c2902912aa277c0d780cb13b622ac4ad8cc70b0215747049018867300c466f89ea81232f744998033067202441a8844d0ac50ce601889eb002a004c008803313e63c9c8568013002200544b0803113d6251c3728665067225541c7902913be032c4ed88ab12e6331c82c86c493b700c44f581f112ce23cc687881f066e0ccc14d89578792414a499c063006227ac00a80130022251c0198bab13b627cc01889eb0dca272c479880f13f600540088013126600cc1c289551216166c4e489c519a6255a499c3b72035018e00a80130022251c499806313b600c44f5866513e640d485789d6a06b00c44f58015002600444e583011d9623c445e89fb0a3241825f7c1ab0192225a5d5d0ad13ad01961db83011359018e0088015002624cc01889eb128e1b9401989f300ca018c1f6809107f20bdc857896103e22eac5bd8ecb12da25bc5a889fb10f623ec4de83852052212c595895513be183c4d280cb13ce0cdc81a90789757) (q (ReplayFast.packedGroup 6 0x37fc29b46d18f5e212416290ac8147163c0944061803e039a02ec6d119261fd4366805d00c2367c0518d1d01cd028e3668fb280c31b4439a868b014602740308a0f14b61e7453185810e2a406423e84150885283e69386d194ce283c3688a5aa1870a5414d840a8da31b8c3684a0f941e299a860c613217f0fcc4254a0f8e6a1e5c36886cd0dbe1bc450750bd8dbe42ee1bf8baea17324e484a4a479926017c529808100fe0174041831506320c345238eed01ce0fbc78d8d9f149542b633286c48e6b21241f78735148d40e61b49038a0af0c347f84d458b8a18ea368c809100e15943684d298e9e199c6648699076a07941a04a6b83a2083a521c3751d9520e63ae888481271db441d405f80be292c41c809314ce290c535896914ae2164531862f1a51024e02f8a4b1a8a017c525858701262c3452b905708a236cc52d4b3d87da2cf282bc05f1496161c051809d08fa412636f88089be70a14695c7c70e79024e02f8a4b0bca024a02fcd2b0b2a017a688c3cf18a31784415405f948634ac29280a3013e027402f805d0fea19643068d11109603f41be812307d637cc6284d118a4a027c04e81291a22049a7eac38510392df61c5887685cb0b945be4d9d8b2620726c9c0cb066d36361f88c249a5b1bb44034d2b8146027c3fa8d9d14ce15f4856865910b218346958a629a13328c61a9094949f0eec41444d989b213943e84a438146027c5218a4f0c1a15ec32c4cc5893e16e258bc6fb162d2d96176840a907315ec41c4a4f8d9a212c1f78a01148d290e2f48092941f30ac51f4735862a1b3440146d19a120ddc6c946cd8e6a1b4452d8061149e290c85780a3013a11fc36684768e6b1cd451d86d114b63cf43688a5b01ee2d9239ac5650da2296c0308a4f148642bc52b873514ce028c04e8451198a11e451f86ff06f2412453147cf8f9e18fa368ca4f14ae1cd453386e319561b4453587f51a5a294c41c8857141d34ee1a280b313f534b639a8a671486292c5278a5719ff1b8c69e4ca78202158a128c36304a20d72647c3711011290e5218a4f14ae1cd453385750146027423e845114b61b8c6a2880894871fd42ba854d1912106439a8a670dbe117c5c580b316ca241c0eb81dd191e1c6451f880906de0de469d8a42991f293c52b873514ce028404e8a630e3a415c58a4c898fea03c252fc0a3013a10fc23c4a4f8cee19e43688a6b191e322453187f5149e294c03080830cf219ec2518a5f194e33a2527c7f50cf2297c674857b149d322605180a10102020c6444c8f8dbe1cd45338c8f100d32fe0808362991f1a8c39a8a670146027c2b287f50a92292c385856714c636345294c898efa42ea368c7f50da131d60a483b08da31cd453380a3013e31d4368865914a632242b3856d14963ad451d4c898da21cd45338823191e292c5868a5719121b8c3768a5b14c63f5485e4c8f991e1b4463a8cbf0cf619f448380b30ab932fe39a8a670da2018429290af19fe201a647cc75013e028c368865914a61cd453388010cc601842a68a4b0ace175c6968a3b197e0d941b88379148628fc1a18345076a07941048a57215e33fc4158c8f1376297c45490b18e9e1a6265fcc750da2027c051865914a61534525873514ce159c65f4d2d98ea027c05186d10cb2294c2a68a4b0e6a299c2b3809d19b604a2368c6d10aca160c51d8cbf0e6a299c050809d06ca0dc41bc8a43147e0824675c71304c132fe39a880b14cd32ee3b18826991f295c39a8a670cfe32ea368c8230da21594644c735197d1b4652b873514ce028c050809d00c21b7c37686e314c6296c33f8fd5191e1fc43688479215e161c42e4c758e6a299c0308c750aca322452b8ceb100e1bc451f8575215e3312675c73514ce31d42b28c8914ae32ee66f8a5a9913183442386770cf232ea63ac60d18ea297c6758c750146028404080831912295c33b870b216242ea644cd2d14a631d4411805f00c21a2c3c990bd0e6a299c306884b1a7a201c40483ed149615b41b28c89147534b663a8a5f0e6a299c306882300be018441c90b9161a295c3c98ce914c634b440490bd8e6a299c05180a1013a1b7c37187f108fa1b4452d50b98e6a299c52f8a4b1a2e28ec85e8b65217142f652f80f71e7a42e66f18a5a98eb183440080a3013a0204030867f0cf21a1c3428a5b14ae241c3178a63217242bc23b847f0ab21c641198c74a1731834411805f00ba153405a80dd07d6314442550b18146027438586a708f2155423f4fd580be018433f86770f2535d67ea8504993f1d6464f4ba78b9a209a39ac5810fea1cd4507d0b114c51cd63fa8ba71496152405180a10102020c39a8a570cee19e435186a721751cd6507885914a6214c53587f5174e292c2a68715103a0d9439a8b651aea42e239ac0610fea2e9c525854908321a2c38a881d06ca283c42c8a5310a629ac2a680a30142020402f80830e6a42e448386870f2642ee3e487f0a17329ac040807f00be017404180b501ae037451d8eed07d606bc1e58b2b18a242ce82d84068e6b028c050807f01061d143a787f114be1cd43438907016a02cc2df86290ab92e9e051809d00c214945d390af2166406453150b799061fc285ac5d71acd363632c860d1b1942ce3fa90b1949e3632857c419088536366c68846949f028c04f808100fe020c030860d0cb2) (ReplayFast.packedGroup 6 0x26ec84184071656328c14a8f3f02ba3daa8b2c40522c730441975161870a0e0c026515f8aee156a706c3db1c19457638d915b8b1a45661c1881ca2af0dec186904aa2ab0ddc53e5153907a20ec3008e54a2a307f435c514f86fe278a7a2c2ed1e8945360fd834097d320fc41d87831ca91fae4e5866517d109fe13f80188cb71fac32d514b876206640a6514987f200628a3c841228b0f741ed806ea28720fc41d83dd17c9408e2418886993b215c8114b6b8cce33243a78b6a852f21246008c9c85270a5c1495141829a01bc0cc83db227f09dc1d5502fa05e2a3c3758aeaa05f1b8c3788a9080bb0174817503f80ba40fa825c05d2095414e02e9052a0470174811501780ba405a826c05d2099004602e80109cbf017472f4e5b80ba396a72ac05d1ca9394e02e8e5297cb01745f24e4180ba3902707c05d1c1d31ae02e8c6a97db01745f64b3980ba2ce26e1c05d1b85384602e8e109c1301747044dbb80ba36ea6dcc05d1b71325e02e8c969b6301746d8450180ba14026d4c05d1b51006602e8018802f017400b401b80ba006a5a4c05d16911e3602e878c9b7b01746de4b4780ba2d1a5a2c05d16892cc602e8b30935701744d549f380ba27ca4f5c05d13d5279e02e89e6809b01740264b6780ba2d9a037c05d00dd276e02e89da93af01744eb49d380ba274a499c3b107560664499513d8dfe1ee422786daa277017403f80170036006402286da9a330e0468c51398eda1cfa89bc05d0be217b4037513581c605cc2a6513386d62c62858c667216144c61c08e9aa25f0da477f512d80ba395441e912b855e0d1a291c05d0036148a649c86710d20c0c649512980ba08247fd86b9099e412a828c05d20a1449e156912582f20fa2891c2b1055e0d2275bc6391d6e35d2890c05d0e0611e423a85990099447e02e89d70e79368e02e801b1b453d6e02e835f0db23d6c36b511d8aca2c4c40583770b0629ea88dc16d21b5384e0d08e129b2b365440f511980ba17dc2fd806ea22f2bc469a8a78a22b1d0439d82d50509444e02e8019002e006c4a1511180ba17cc2fa8e551c1d405602e90151075443e02e843f161a1ad435c8a3309a20abc037510d89de106c250449b8042126c1434b8f8e0e2e3a885c1fd1cb1436e0cb90daa21305bc0dc51078e922a9a882c1a1033216f2881c1410761440613d873ca1ff1b8c55250fd889a156a78cc7191e3143ee1e682eb080903fe07f8084a1f3067405e425580ba095402650f7800e2a6a87ac62f155143ce0568132a1e3098c39550ef8afa156a876c2310dad43ae3d18aa6a1d30ab41d550e791da212c42385a9058e137c64e50e58986128a871d02d104d438655a81f1150d437e034860aa1bb2aec3ac8ab4a1b702e40a54e4d80ba005c72650d9a1ae2b1a86ac66521a92e7e3328b9ea1af2a94570903914f5435636186e50dc22a526fdcdfb1586173456850d3a19e17042dc816d0992182a867c4e7097e0bf283dc3e70b8216e40b684cd0c1541e62b481af206e32b2634c22506b52fc6065836917e106f60dd81bd02de31a26f7cdef009606ec0b78124a0cf05d41f5505987060ecc0ec8232a0ab017400c801b002e26927fbc47b08fa131c2214fd790fa38c27adc19d16cd3d26211847a9e33012c12f4f0385b201fa773c1030ab901fe02e807e9d77010c020836280ab08d402a4eab8e8e3fda001c31f0005123e342848e9c8b1c7c7224d718ea635c2515c31914551f0e02e816900dd1f063e0808f0f8500be015802e822f0c7c08b4e9980763aaa247c48f20f1395e4f68eba9b9f199c833406586ce0192675c36920f5324e1b38e9891931dfc4644c8b8dde3c0a4d7c6e5135d30663dd8f5a9063026c4184a678d06395a529c68720b110b6208842c948f0a44773466b85a23d220efc1df0cd525b60e9896c947719fc7eb480f88f613a423f47f580ba006400b801b12991b3664580a380ba005c00d80191435020e54b822915f1020602e8c1880ff00646e7405f8ace203a02ec083010201fc6758eed00ba0dac1b480a280bb1b3402e8a670fea324c51d8a471005017602e805f1dc2294a69cc861107d22ce459893e94970dac770405d80ba292a675c6cd1a3932261bf8d5694bf007410189fa94af0c6c4014a3f9f1639ea50fc30d01fa0df41af4975803a039a4b4c30d13f634ec00e9062920f0dfc1a040a39e32299a050c3c1143d02761c28dbe80bb017452b809d12d1027e3068bfc813b017c529809d1476020c040807f12ea377c776409d947e0e0402e8a5714be28fc04e81fd120e035c04f409d947e017452b80a1013a0e04675409f813e0274051497594be28fc02e8a57041225d46448cdb81c60e1c1a24c8980ba295c02f8a53147615b46448d39100d322602f8a53147615b452f897500ba295c51f82091912151466d83449913017452b8a3f04121b3482a4a5f80ba295c21c8c8894b70f044144a3f80ba295c51f90cf0dbe434c52d845114bd434e02e8a570dd625a64b48a66a19f28fc8678a670d9a200c040807f01060c3477690d186de2022867c05d12d2295a5e3c217178d394620d8e50a19b074c10750cb87b22102864c58f0a99431e141873ca18b0f2c7fc900c8e6b2ec44b387349bff08841ad4d27870e163c0718e1e94c715b466f42bb880e102c15d82ee941f00740e889fa8e6b))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7413a866aa5a319fc713851708860f9c03687411f4209fc88a46cfa5421b3c238845f0e0e4a24967c8470c1a156a966c47125154b2e1028340a593202490352c7959618bc56351fd8c1a3d1e7a391fca3e72b7c8f98ae48d9f4a8492484230dbe11c422f86cf2516170c94692c7000e48fc55a8ab91576199c64f52c78e3a4b0c962c55f0202302a961c31123ed4a2e94591e3254e1532960c4f31b151b3e38e851708860f9c03585bf1f42436c6b586cea57f04042af52bd800e2af454390d115354aee1e08398a573157c0598c0aa56f1a1c13f873ca55b1a1c13c8740a5431c6495052ab9f42126404581450b7a067c30f80bd255a48020a2c13b028a4ab403751cb86c60d6c8e58040a5434a8422f847125564aca95acced1579444e68d9112850b01bc14280db010d4ace2af880302021a1c02052b18b724a9c2df52af8b7a48cc3e180b5255b3c5404252ab861a0c5c18c8961128e252476689a0a5530d741ad804104563932953c19b02954a7694e85be8d9f200c3678362a54b20241b283491cc94a8631892490dbe11c422f86ff25464a8490352a38c4a189c2af8a2b1c9a3e0c60552a186ca202294fc51708860f9c2df806b253b436c2af529b95ce2a042b48acca53311c42378656a52f0fbc55a529587de2afa903cabd07de481a949c3ef15714a460f88aaca51f17bc28b528d8bca145a945c5b9246602346c5405f9592017c571525ba4b620ac6668daea5134a243ce879b15e94a2657b87a315f94a1e30e84faa4fb0c3c93e528585a60b34159525795e22bfc3339256a50709ec3a052818ace2a3293fc419140149f618d8210a4ab0c3c92a527ba42e09ec39e8741093a1f1a93cc30f10050e9e1d385c0a4ef06747265275862a315a939c9eb07b63842938c7990f2149be2d8873b09f21f1a936c5eb00dd49ae1888313181549a61a3834106fa03a2933c17702f20d1a932c37b18f5498e0f18086a4c32abc08b8a9ca4bf0df463d525d833a066404283190179496e46b8ab4a4b3217c6094fd3a4323f4a92bcaf1160e327c5814fd392ce26dc4138fd2873b3e141ed83dd073a01bc2608740a4ab41441a352538e2a1c0c3e352518e7e0e9c2df524f80821582919d2330b79488e5789223160d49365a9923b0b71492e00b84f118b546de55e8aff160e2c0c8db8aaa9a8f0c4c6a35249813e18c2923c7c50145491655b879d1575490e7328808a4832af45558301072948fe55f8117155948f61868d3b06bd3e561808f94a477362c20b8088a1c3438454d52398ae6114a875d0eb154948de31292358036005c60544538aba156c726810108a60112655ccab0a9948ce0a5923188e21532917cb010f462bea916c387068548ae2df92298292302a81ec9a5207a2522913c9c51081052e05a814a9fa72bcc5808fd31609489664a8828a4472be43178b02a4432b3c69e8ae8a43f01ac03683e8a43b0f2c5515219992a4864579521b84fa078a90ccb010e8e2c1290bc2db05a61cf290aca97157a01545555213a41e001c908cab5156e18bc55d414b82d2052a907c007157d48361808c4e81d70494093816f01d5482e33686c4a4132aec5548ae51e3629fa318c4710c6147c68f88ac4a40f2bfc7f18af89ef73dec57f520595da1e8c575520395fe378c57c520185ee21743f9514d871245328ffc389068147f657b8de315f9366e6cd8aed0cda2baa8fdcde315f547e654a8aef16063b3455451f78d06200a8fac861107547ce3178ae0a3e3175c56f51ef87ba01ba085c10b0f3a1e6c51d894ca06740cc4a451ed89a21cea8f5c06f093236a28f4c30f0e7a1dbc5989103a0a2440a8f3cafb0b9a2b52125c1f106ce092a3d3c21b0f4e1b128f2c3df0f0a20f284cc30f2131478e7748d8b0b7d47862f78e1110761dcc5f2816b02ea3ba42df8d8b0aa1477e3da87b71c9947763f987ed05920a7c38682f6a3b70dac40451d98e1a44a28ebc587238d47564008344a3a715e485551d18af2473c071854d099a2d2472a82050691473e071908ea39b19dc37d86d69ce704bc739517588a245d2814c6ff2051472e07a838ea3931d243c851c78cee1be488751c59fca1d1c7fa51c383360c541d98e1305460a1a8e0ca8d0de62b928dfc319002e08c465f51bd80860d8a8ddc3c114b62e0c1ca51b987660b441b151b7878237f28dac57521f946ce1128362a36308941b051af8c9646ba5dec707177946be3238548a35b03e41b051ab88ae01128d4c3cb080d469e78186d8962f19dc58b51a5972e468e080917aa34336842ba84eb1c75467e81b8538a33b3fd434c519b89f2068416d8018a3330d441a151978f7e1ef472651958f721eec7265193919622228c8c49f222943c687883aaa31f0c341bd8dcca31b0bb46eb518b88ae116400b8044a3130c341bd916ca30f08c47048562a30b1bcc548518382ee03a217cc25f04ba0a9c17c5181861a0dec634517f80de45f62208548a2f71a0c3408040a2f327ec0748069041d45de36b82310d9945d638386daa2e7162c88c854ca2e3082c82586baa2df1edc17987f0a0db1eac836516d84520d7a8b5c809100e34f42b28adf22d60dd4547516b8096346450f80fd036a089463c807ea2d3202469e837115be019c53c51678b9a16ba7b5cd9f206a05d4267806e9e7f16f42dc8141093201ba0aec3cb121a) (q (ReplayFast.packedGroup 6 0x4c64238846f2582051c0a0827707560f6c15487f310ba196475981b8a62f077497540e7828a492402f8947262e4c548fe831b0b7216f41f3814108e20074401854d03ba4bac0735317828a4c5c98a53198b7216f4260814100dd4c5e3518a56a62b251c0a2924d0c1a3bcc7e9cc5b129a378c4c7424f8082010c1274947828a49247e98e2700c61bfc4a3831b050600640a383b2a627051479f83db1081251e3838fd3028a19fc02f8947262318344b0930d863a200a4b0d30d0045251e5a989a112c2008c5848946a61b042c42352ff99061cea7e9c6ff028a478c0a48fd324371a0c52b422d8d06486c1168018a5470c6c9235291a5222a62923c08701120214923528792fe1caa6f4c3cb1bf92d9657e8b65152509d614183b280bf0514924830f00be09d42668547226e41446f4925484eb11c413a523b8882495213ac05f028a492413a86ff2492051402f854d01ba0394187843b20a201bc1d5827b04ee3f4e4c7924d19c2008a13ac54d01ba0394187843b20a201bc1d5827b04ee263c926894d04a318346f1405f828a492402f84cd0a2e414468681492475017e0a2924904a2316c86584230dbe4a8c221846f08be01ac036805f0e2a1c6c38182752426294c94383b51b3648647e9869716a2259c4de8997244a2a6457d8b0516021e646e55287861e0eac0e992faa3f7175c5644fd39b3648645758af315de2a3c57691f10f320bb47e992fe84eb316c86592af2426294c3e092870fea09f415b822b05b9017e95181452492094462d805f0dfe4c3413a89a1134e252401189a31a5b159c6964275861e47da02fd2a3028a432c924825118b60c3c21186df261a09d438c931114a616e47d0860d0c4a006413e83ab076a3a7c02f91fb19c7338c722405f95fe2a4c1ba805ea62326844d38d3d134509d695181452492094462d830f0e3a16e47d0862504e94c360a2924904a24b4a984caff14862a4a976c0190456486a957c1470c3e16ea90dd21b00314a8e0a2924904a2316c91d528b94a60224934c73b050a1f1a91dc6b1061e10f48288d0d028249a2128c30f09820f9c82886b10756343492a81490f8609ec13b923a828b49241289309028a4a3c41d88411022204c42992ed1b6e117c221928b0e064a8c95752ed84a20514984928f107620444208e5509824bb49588c1ca5db0514984928f04a221041f08e5509820f7c41d881324921c6c3818d6b25d90516128870302894c1600392df25c22ad45438a9b0f3647120a2c2510e2a0512909c087011202143fa414584a21c6c0a29309260a484a985c62f15694c160a2825108e249620a2c2510e060512946c1171545250e118835a828b094438a825108de4c2c2c48fe726124a34924814501b605bc33086591026187430f87f51f06021a0a2d30904a24c2c2c48fe7251a4c1c98482510e364c34985843b08de16247f3928d2492051495087f50b124c144a18f8310024c3e9669062a61b094498585891fce0374984928d08764c1c0a292a11c7e021c3fa530ba612094438a871b0e064c2c9098251261211c4221806b07ce11bc28b9249260a35ac1ae90db0b7d4bb67f88a6b25d94c2e12893090e364924221806d061a0dfc7f88a6b243e0d02984c70f04a14c1e95891e31b16052e046814a99f30a144328cf8a60b204c1c28ba2a6072bac54889cb15494c06186837f18f6200c0eb89fea5ff265c3e952fd85da354294fcac7253e2bea97dc34706820e2c0744d6b8b7e3e846b5425184a21a8c2388803062e0c6460552f98ab611145d452f79dfa2c1297ac82b0776328c54d52f387760f2c54d52f19056209c6d7874911ae2aea977cae121522aca976c30d1d3625a2975c35b02320d8a855c58b21554b9e42592e725254ba603f8e4d06c14b9e3d192d6a5cb1d243e952e386ca0d22970cabb022e2aa296fcab9022e2a9a96ec0b90081441e8838aa8a5b7001c55952d9957e2acc2eb8aaea5af0fbc55b52d581c21532432c49d10c909fe13f9262a5a30c341bd83409287250c4014145a542187c0a285bca58f11c422f92a98c36156a4a1c3170632250c08b8960a543127430e85b8a4c71cf478192630f8d4a761c98185026948ce5398e97151140061cc8395058209aa335cc931649192e1768a8e84eb0dec95440a38146299c50d42518cd64a3c950825108e211bc41d88610c3e40042de42518cd64a3c9509249258e4b4494e8841107648cc325860d0c3a3f9c9588175093201bc15182750e3a320c95b911f259a094213ac66b251e4a7442092c725a248cc41d864b1fce4ac424c8e550c3a1c1c13a801700323bb42918da31d9a2522969c61b0b714b46335928f254247d2966c0b300814b1e335928f259a4a76335928f08860f9c22f806b08e24a7294fc5d715c137ce11282dc8d9f2b149638ace850b1cec16a874084eb19fc3df92b70e7a09d4142854c8cd718c4313866a84a32004128466ba5421b3c33586310e0e18943fa847108be4a7c21d860d1be6153489b85b11906398a6f9c6250fea37cc96892d28feb005c3fa52d38c1a09d4819cc830e791fd682a87f5003240ca6f9d2d100de036c6f952d18d0e4ae26f9cdf3010e0c5c9594df3803237ca0a2c08b0f8e0512957c5b9093a153491992af01161f1a335c6cf25421c74238845f25a219fc713855b172e189c72691970e7a) (ReplayFast.packedGroup 6 0x29ba93fd2e1156e2a1c54d836f1631493e072924ea4fb0f041808392a4f70dbc1bc8a6ea4e706ac44352278bca42aa8dec30d1a3a19ec33e86a5261e4752356c6ad00bd09fe13f86a1140141ae94488489d1744dc2de45b782820faa13fc05f244e16dc33c86bb24c63a2c835925704fe27ac7c283dd00de126462d928a84ff19e4156927b04fe3e12835c6790e1a1f7c4d8873c9d1749cc41d45b78e262804385922700be16dc8fa89eb07b64a2465888011d1646f22dbc67d0cf6200494485e9219621041ee83db00de143c269927d0c1a16dc42783ed20d549f65a985bd073e46f28a4c3fb229141ae1d9906b239549b618d83b305ba051c00c4c75863a31d2931d0cb041627aa90bd217034243a2913d275244d495e24f84210e7613dc934525394a60a0c0f1849d0e7a0b643e3524fa26e1542924c449084148ae2de85b9028212540374d4d9602353458252298b8612042dc52278e1644fc5008801237a47f48fdc14916a6400c1d685c1226e437c0bc84c30c1546f633e867b100234dc8de513fa51232c2874c0170a4536b63db8dac9bef485c6fb50df8bce49b281ed0e9041940ce24e87b50e753f4e2f285489e0b1ebc4484daf994e36ba75dd003226d079e3d786c2839f079c1818219039d3a2e0a483ac9c8f01b486f4daf9a6e158a6a0cd0d07620b4c1434d378cf619f40204d2b95f22ea457f49478036051c2e0493195f22a5c5788d411555017e02f863088870f2c55543a199462a9a127d255061e0a84127427fa50609ec2da849d1262400c1d083ae828b0114927405f828a017c2d8860d099a110c312827f0e1e1c0c85792691e8d110e38a8145888605144088947083210548fe860d16bb211c3cb8f9c963f0b5416886dc938b1834358494780be251c4f584430b66492430686ff0d62263e18a9002928f09fc221814500be18342e184230dbe186c4a384331d16495c69e8cb5108d251e02f84cd04fe186c305817902ee01a42218145004216cc92486df128e1bfc38c820f1a6e4af497192c8928f10cc0a24471a1d6211a221c145190e2c7a13fc431028b017c9248145099a1834238844304fe1c2c37c831d063634aa238c5b308e244dc4989003063a302a498c31b04ee0eca02fc05f0c612046312862700351f8627c87c4845b47ec571405f80be105c20c80e7045a1f8430687031e8d1f8638a822d845a18c232dcb0115c629f45538daf252638c21d1c65b0cb108b602f8417003e0e8c11685bf1f42489a116c05f082e16fc1d1801f1c8e059c20c80e70c1a1b7c3f0885b08e211bc21886611d1608b4408856710cb346c5594811900e08b23f0c05f0746105c20c80e7086616fc00f8e4700d23e844e292b100421b7c37f8719041e4a9490346b1a5ce211a1d4ca9d03e22a221d1d27f00bd093e82883aa845b3c1457f41db89d613e43f940e79f422194142801a80bf051402f9249045a076c0738b530b7249345ae824f07ce11c42a68a01262e3a02127c6a31401039e0ed822d01ce05143068ef318b616fc1d1824f107620444298c0b23ee3d1a13fc6a31005093e0a280e703b608b477985bf074609fc8fb860d049e3d1a13fcef30c1a09fc1d441db845a039c0a292491082076c9269319063644fa0edcef31f42183438a83a90636076c1d5827d03c2006427a84f90dba3d1a1d4cef318b618344c7903d18b61bdc49843a59bc62a4a13fc6fd1fa508b6073814507521ac45a985b90b7a3cfc9898b5d028e0e941568715093a05143f08687045a09fa3f0c715093a021c929873d0d46251a358c3a901ce051492490330d620f741ed883b00de2044260922a8d63093c1d49249028a40cc35887e118b6498c4a3c67f24251f8692481452066039c2788d8f0e060e8440143a981ce05149248de110820ea45a98f3f010e022413d925318990ea61279249028a378407386b10fc2316c2df92130cfe0ea43a047e18b6e0eb4381831d24251ac638780e6849f1c54073c0e7128e0514924824f20663aec3f086b11b1e316c2df808701120e943e3873e9d771c643f09249028a039c127903300be1b7c2378ebaa067294c2db82749d7740cc4008d8f18b63aea6c7c8010b6e363a819d2630982451493185b70c1a40cc1d9827b05021cdc0378175263a4aac92547e181ce051492487e11bc30c6c6f047e188e2051492487e1100248a41d647e18fc2117c238824f01ce183497f83e725721532358d2630982498c2db827510ca18341d083b304f60a0403781751a561ac49254d2b929a307c01143a1863a0e840438d2a8fc31c2c3f05033874240ca931c5bf074a1d023f0c6a3049e039c4a381452492219493485b7262209d618d82748d63067c05e424f81ce251c0a2924916a616e42de8f3f2626127413d86b10fc21c6493183ab063626844a68023049e2c62931c27b028e2d4c5ae82ad24c61a1c90947e18d62017c07381451e7e09ec2de81470b7212744a392490dbe1c7498f83ab189a49f43f082b2a63f2d4c5ae82ad263a1a1c2808e5900314c7692189a0a62b259c40f46b1828a039c79f827b0d461cf435885b9093a251c98a82b30fc20b3c3e3531581ce05142dc849d0b7a051c79f827b0d461ac45a9894716ba1c2c93140e781ce1c6498a894700be1b7c306924324054c6e54887a315254c560738145262a0c6c92485b90b7a))) (q (ReplayFast.packedGroup 6 0xf6486585f313d617d440192611a1603f40749199049d0e9e2a5818f0a5a48042a5818f00be47bc1d383151c1a06841fc90e9093a1ed489c925104f627aa1d3c54b031e017c8f78315074e3832296c60d266e017c92491ef23be2af40038e55268e20f44f587df1e2a2684653852ca3bf4ce41ed827b18ea26841d38de0831f017c2a5827f15e22be4583818f240630348e5caff0dbe03c42e18ccd136e4c7a851c6df2406183457f8af90f4648a498f4c0d959a303454b4fcf92e6428c65c4f9b96422caa606caf904fe2bc457f87a3160e16d4306866514ca27e436f8c0d2452498457388ab12e603bc07e90d11e6234ac3d38fe315023fbc0d783730192043a606caf915fe1e8c2bd92290ab625cc2228d2a831f152c0c78c0d1a363e6c55e43a787f60fe4874849d0f6a0e9c39f4f9b8aea14b4313862521d21edc1408dad07f2363c39f4c0d8c1a15d4296d2610206477c9a2418f8a96063c13f805f15f214b46064de782920c748fd8be7076630963138281002d1406343831b0a0130362a58d1b157a0c549248a010d0e2ff44d091cb0292379a296cacd160e2bc43328a970dbe303457390d10a461844309852c8cd70c748fd452d955607c45328a3113f2110c1b389af0cd622a447a852d066d19ae2da81f10cca26bc47a8d151fbe22fc19b821b08520c14066866a935f26ec0ae84d387e23f3a0c7c54b00be134c0c78abd1a3618342ba92490a9e037471f8144831f32ac950818f0f6a1edc1fd90e889a7152c13f8af109a62be21e2c665184a2c946b7891f0789148e4d787651f350f1646e871f10d2054c7c583c50c1626ec4da85bd1a2a23f4095933304d60e5a269ca9709a6148c900cd1b1579303630d8c0c8a47148c5fe92a100da12642888c8310ba480290bc3fb07f243a2797cb250a0a06a431e45238a2a4cf482892a10a46187c30e90e9242e0a04343868518ea2682269cb0700be183479784990a22134c2e192490b8204ac9278abd07de0eec46b8ced136a1e5c47e873f04c60e5a927ca5302922682797c60d160e16d4566805f0cca1b7c9918ae70bae1844309924921a2493c55e88d7138221f47c68f2ea49f4a846588a65146227e43cb87af164a21a40a9806f0c163c545a989a0a1a31d8c9988f9b9642335a2dac9af16422eaa291d051061e16d45a98cc50b72268424e8687050636b41d881470a4516d686f827b167e31d41d889a10b6a294a2a5c27f0dbe4ca4995854b151e3e6c3b88b31177243427cdc27f0a962a3c36f8f9b21a3434455152498d0a127c9244f9b8dbe09fc2a5932b1f36017c8e792319866201a2a5d3292656152c3b88b3125c62ee689b924f01ca48c22a5cbb926524cac65586df0a962a4498c90d115494c6642583ed25424b5a2a5c6df2656017c7cd854aa5430c3c828933e9f37017c7e94bb9a6524cac6558bb90dbe3e6a655c76f0932144421d85ed09a52ee6994932b0c1a1b7c5dc8771226e3a2c3e18caa9773017c994932b0c1a059c36f854b94862a345319243239e29b21d1c097013210220c7d051061e03c489b827b26961cfa0b3c5870bca2ee47cf83a3254233143f287df02ce063c02f931903724adc2a580d70089368e00b8da2a69716d41d851ef8eda126428885f309a5383699f8e0d23dd4d1e72a8840a65709fc99586df14862a249a386df10120ddc0338a6ca69324ac2825201a4021fcc164873ea67f0eb41d58141267d329e2338ca69f373e6c548533d8ede017c99e53479a7a2a32991c60d181b14542bd8c0d0206477c9a287710fca4c8a9a2c55b0aba11342248101256e05129a1c6110c262c9443485dd079e20aa10dc21b0f5e42b29a0c4bd0d2d4cfe13d806ea67b1dbc24c85e709a54cee01e803b0d8d4ce64f58f3ea66f17a442b8092a66b12642694c5187a63142994c27f26524c245764cbb8bb632ea7e9c5871fa5433615090cc9f9f34447e75333801a086422386c6a66310ac3b18696a6534b8c9948a9126621b7c404884b06ca0de41f68a7b061a3a6a998c6df1f354cbe0a085bc9f37183440388090aca0de47cd532d89ba4172994c6df0f464ca4423860d10120ddc5368f89100d34a64b389b71a514cae54786df26530dd440453278792101a992c18f02ce06e298fc7a312e64c7a991d0df0cad4c860f890b0a63f2ea442384450c1a4c762ba855aa45325fc4db8ccd24522dba98ccbb90a2a161c2f28f9f07461f940c7816700be06e423b811d0a954c5e080844900894c4e57b8cb915f945c60369170a2af455c90f92d0a6230dd41bb8a6ca5932adc3d18ab8a55703742a84fc5a6224c4a13fc7130d5a4aac7e287730cf21aec385827f25914c4e10589eb1f094b263b9867925920ab49888d4f04194c4615687730cf2080c72a849922293f167e2827f157a1c2c8de52ff99da2aba973cced15354b8e36f9242a593210470885e910c14af62f085df11094aae38992aaa57317040b68e40a5574aac33c8fc50e1609fc55e81171a3a2aaa955c7130e163f14583827f157a2a5c5818aff0e922be43ce86df231b0eec8c652a581ea0102945c30d0d760d1433d867d261d46f69448cec9f8b1c4c7e286df10120d948de527f8cf23472357c6af0eea412a93dc4d909c2266468a8ba8a4c3158c233855c9f8b09fc385871324fe045c0038a851f8a4984033927b10fe) (q (ReplayFast.packedGroup 6 0x1e7495a85e915fe2be43ce861b265e370e3a392d30c3615ec24085bd1b9e051c4bf81b9132e447432c4d39991e2be40b38a631b86480469c5323959a1e7499150e98cca43a2900cb0310c24804999c9d70bea4cae4e9883ea1d32dec01786969a73370c0b38c8f16062be453188611a7243a490052c78632040493085b30179370e6478af902ce2c0c5318dc30ef6186c99c92009b87298c2f48c8f15f2059c581805f1b8621048a29200991f05c468586df191e4b1a991c8470c1a16f42ba9322a653153498f8548a6473e4c2a6531f9f26478a647c1671a1605c498f91330dbe323c53f531f94de1b7c8c8531d954a4c6653d8d61158d4b8e2b6856b15854b1e5528c8f14f54a66550856d14dd49ae13d8c74a4a317cc8a2883ca40f06144274e1d829202220b8c16702e24a2412bcf3b108d05ee110825682e3298c13f81670e3a05c457c8b0302f63874430920113a643a2900c79d256943a68a285f31075387602585951c3a481c4eb4e1d8bd21e7402f8dc3228a4ad20bdc16702e2298c0bd88611a72275c2fa883e9a7320f4531417b82ce2c0c57c879d14c617a469c89d70ef64ad40db81411e7e05ec30e861f01a643a414083b1063616fc24f80869a73298c2f4884082e3342c53186df1a7238744eb8171240209fc0b3871d0096337c2b28d189c3b059c03388611c3a20ec5315207836e05d41c081289a733874531816700ce34e27e9c9d710813876531827f02ce1c7436f89eb0bd21dec70e8fd305460aa459f83810096481c12b522b86d62a92910cced156d481e0258221100e010c2b280f5024e28ac0c981bc9fa7059c53185e910c217d47074e1d82ce298c2f4886113d617d41568e0e831f050470e818e9b87143c99a4d0b94c609fc0b3871d1a16298c0b3886104fe1c747e99289240e2f746e152078be627ac72a9199840a4b428c8c377101144461868eb3143e3a6c312862701013f4e88890149a173f4c2bd861b1bb617a496983e700ce4644401837b0ab6342c20e868903ae27ea8c8c57b0c36376c2f485bd25a6492424c8e55268e1dec4eb87c3027e0d1c0fd8144a2d32b142b58a78a23b13f43e84fd3a58e3f4a7b7c28303c5298e0b3827f24461c7436f91692322298c5778aeb0aea201c404913318660d947b78aa294c71b7c5318af715c2201c404911d0ada0d941b58a7b1ede2a92531ca63160a46648998aaca333298c57486df100e20242b2856d06ca3dbc5414a638dbe18bc57292070c5e1b7c403880914c615941b28a7f1edf038c0258f6ea32345a40b3827f2446464457b8aeb158e34b45705191a3222bbc56f8d231589464636f919123324882901c68703c546663178d3d15c945a60b3885b04fe488c36f91692332183490192012456307c577522b8dbe48ac927cc1f160948ae3179207a3b62aa2901c5870bca489c7f3854901ca11bc5d151998bca4a647e951698c36059c13f92230dbe46648b49201a3b62a928b4d19902ce09fc91192010dbe2b148b48aa2a40346640b391910dbe09fc0b39223100e20242b5806723bf0dac537519982ce09fc911919915ee2bac58a837700ce29ea8ccc16704fe46648ef8aef1dfa2ad28fdcb051dfa2afa8f7c16f02e20d0a8efc1672322466413f92230dbe201c2b591de9bb7376c93551df82ce019c5388efd14fd472e53888d7150546660b3885b04fe1c742bd91cb2332414496851cb840a07ec86f922b16a6484a8ccc5e70a1e195a8c8cacb0c5e2b3a89cc0ab01a114b63b7852ca2070c6c1d850f99dbe25ca868c2d30759428e13983aa92e3006c4b84e6396621edc7314edf92ce23cc76f89049f97007407441678e32059a7c5cd0b26193cc64f585b10b660f6c13d928310020ec2797c3b706d6101278acab306022a826ffc3171bfd1f963f28c0a9e0b346c54d4e7b844a01fa695c1eb20013346195853a994f35c45908920981b14fc29b80cd19a128fe30886131f1628fc4428f0510912ee61ea8205061e0d024dccaa707822ae24d0c1c1043924c649088848fcb1a1c81987e5003122be010868523211f963db92b68f0b1a1424f89b88a97235c55b452d8932294a291c49902ee01ba1e2c3ed07650e9e18e91fb21f2005a127c1410b81063e187910300dd059e0b3818f0f0a27ac3b687e50a96405c90341678a9609fc5788af9160e059c901860d181a472c22f931c82cf152c1278abd04fe063c5788af90ee22cc43b78d1b02a62af454b860d074e2ee40b38006874f183455e8b070cca299451889f90dbe2b349918ae70c22184c86885231cf60f12127c54b160e09fc578824f2406428c606424f8a962c1c0c78745152e09fc5788af90f961dc4598824f17722aac7cd8d0e849f09fc57c8af1152e2c1c1d381530e8a19945328a3113f21b7c566824f15ce335c2eb90d10a4626ec4df88691a2a257c496821b181e3cba127c61b049d0e9e0a081530e8a19945328a3113f21b7c3068e8b159a093c57386110c26335c8688523137621a468a821b1649093e86f8f3e831f152c1d39207031e017c12785ef01e1093e2a58af9074e2bfc6f1860d04fe152c5668af9074e2bfc0c78af10cca2a5c5328a3113f21b7c1278aab03e20d9c64e8ae71e62498407780fd1502032c5f888ab115e259c4798977126233ec00a8d2b0f4e3f8c21483051f95093e18a860d04fe) (ReplayFast.packedGroup 6 0x16042ae93170ab54d5e1c28c62a41302ec5e988551b4e4c14352920187062eba82dc3ef2411384635b867b0b0215742ad844d02892f4e3528bd29b4f34cc05d446d90a638443be883b13d60aa415687f708da369a2a5cbc30fdd02ee2a586a5017615f440e855d069a27960808d37100502ee4f2837f017528fe46b905b1f0d05160a2911a8cb7435c32d920081771a942c088170176217a0a2cd971b16128c69b9356817716042ad84490a961a944f280bb26c22afc5678ae9155a483c94a8a3e8177157433c876b10061adc05d81d502894d864f28f4107064d6e87b80030cb62aba4f2cd570a95196e86b865b1566279453b465b8bae4bd44dd89c1127221f432d87a325ce33b481c8a70a6af131435a535184124b42826c20320994d1626686b4a423165c9084d9d86fe3672977c5971fa948461c688209c070fbc70151f391b2267a4b6c28512da1d02892d2ef15c5279678a83bb13ca2874528912515413f061c58dbe9e9b07947a6494d8cf61ad22a5c54b129a15f457d8abf0d4a2e1c97b494da3e648442a5857d0aba43bc8f984491f822b1c96b8f41020229ec4a68a59144a27b46768e03251238fc5524fc18a9615f48f986a51f814a7e1bf88189c070eec1808e029f833f0440e51f38a9621643529040a3771a5419a512587de380a86bcab7158e2b845528ceb14f53f061bf8383251921968f98ae88a9721947e0854b15d2279450e8a5115862acc1f783bb06fe2a8478a80071c060e3453b4fc186ca4a7c7a08fc08a9721942a58abf159e4a541bf8aad241e28fe78d838d1505152e432854b06fe28fc2eb92f5138221f41b2935115363e1c5094e0386d2032c627ce0302b928fe55789dd149228545628a9d06020fbc2de812b189e46ec47287630eca270451f8d1aa0671cd41a18345243e40ca432c6a5175d1cd605a816901d1152e72391250b861a942cd854b26ae2ba450e8a5115862acc432873507760fbc67684e5137626d43d7893911fa435c78a837f103a15945ab50d7872a061c30c454b8d4a170c57d854b137624e4563935b268a435c9afc58526bb0e3440e535b8b86160440e836507163f029abc5c30d4a160440e935706fe4d4454d53578d4a160440e935726b31a9485d4b5785fe1ff45ab834299d70c046755351a6a24d5c55f92f5137624e481c8f4114e14d5e1c18006a6a32abc9a6838d26a14d5697a9353986a40e27e0cab715f62b8496b8a7b1f82152a9a8cacf14e62a7497a905b1f594d3e26884c90fed4d360038aaea6972ad45438a9b238a2ae29a0caa30e8e2a9a904d20915951ab608090628d431ab43505261956a2a8c5628adf14f20fbc78d46a582ce1a9493085810202446c2ad841b09de011418b88030d0e4d029a2c007156d4d06251806b0be6436c2de5323855e448c9918340a65f38ac57151bda37a2aea350c71106fe1a8468e5323816e03a2352c6a526462a943528ab724b6059c38d8116a647059c38d86a5156e496c57b8afb26462bd494487490dbe46345485323a4fe4cbc99146a582ce1c3c0b3871b24b61a94946d2e1247e4ae4317928ca67b1e74582528b8f3a2bba913cabf159e2ba45418aad22e34a5478d4ff189a21e52352cff102ce0dfc18692270d5a1c443509171226e40d2350c6a50d424a2a913c1671fe2496c913878b00be4cdc92cc58d24b14cde2f285890a91489e38d92309fe3059c3878ff094bf0c4452f4ff182ce1c6c7f88af30cca496c582879d02ce1b7c99185812432156c22290d512e6259c34c81e506fe489a7f8d25b25723fc477e8aeea66b4b344ff4ff182ce1c6c7f8532f8e36059a7f8d25b26463fc40b35323a462059a985c2a705520d1a7f8c6df1fe14ae69858aba9fe318bc7f88afca4b71c540b34e6d8b2e39b2918c37f1c7e0c34980880320c61a149664ff18f460c34914897319723f8c10b83ed1fe1489e7a08968a4032abc67691f18f462b2288dc5b922361702484cb7f121126565b48994a3db1e2410086baa2d713cc251511d95c606bc53e50c984124992819c2ad1ec705ac0374f5389724d026cbc0b91b2e170426185bc9d770a8459f4e49893e331495c88ae9b8719b47244d7183260674093440f881e1b0a69cc49923d9342e33c9032991f130c2e04c45966240ca531c36f141516ce2d98eba845b496c96c91f1045a1d3c527473982921ce463a48318c761cd646b8ab284ff0384864418b8bde20fc41d83d91caa133c2628171a56215420b3c27f02ce1b7c0b88af1031648c413f816702e22bac2c18aef0f3a0b1679a884683172bac57786df03160ae68c88a788317062c8998aa283171b7c913916b158905c636f827f02ce1c745318c8f1606342c5558171150234e415c818b15fe0b1457c418b95ce2bfc3a38af9046a062a15cc171191e298c2f4816704fe34e415c8dc716062bfc57c879d0dbe370c95a42c5a646378c57387470f3a299451889f90c1a16e42408dcf130225fc45489391a2a265c5bd8d71185a21243e881eb058a3d4c41842b9991e1b7c13f81670e3a08d453181711606342c5558d39223a2b9c57f874715f22a04430883b031706bc1b4879d14ca28c42e185ef159a032c2b487351156256c4b9899717e2045431d8c2d0fa639bc0c580490572311239ac56906d2259c5d888f30e6a2dec6568f63005e1ff4748511d95f2)))) (q (q (ReplayFast.packedGroup 6 0x111486a89791a2a257c9be86370c7543c69c890f1100542be2c08c3f050a02ec31291d12462189c70c90e524c21834356881b2722200c18b8c0b093e49a43a28bd3215e494c7a08ae0a4a71e7487b80071fea2a1a872c58101fa0e142af90e50d5a11241158042a3a319e43b988031f6643c69348317093e302a73dc5571cf643961af836110020c5c18c83fd05a60b6c9ba8086a15f307c5634f41a5ae29ec5528f1b156d0a162c082849bdf05dc0764dd987063762350c5c121ca16f215bc56926f50a1614286a110be1f0448491fd056d2eee5808aad160a471454c42b7862a156c2ae9317089a040c8a4801904fa08ac1d582b705b924261c18bba8d430a143508f8b0b022422441c569110524266f786a1050a1f0418a8a01187e3d0470c83f916ea156470c86250c1a013450089091d3e204c92892bb08ee133c8574b7596ea07741b14e9f88f610647fb490987f20c546cd881d27061b7c10b82d120d20eac1da8e9f251224246f18aa515ee47145484909a5122bd4553911d0d8a24249bc48358e8a20d48784f4194020c542ad841d181607740f0844d229249b41d582b785520ada70cc6250c4e00648e84c69862a0fe46344def984a3d0407e83850c4e37ba6fbc7471b95358e9a08aa88d431604500867d0cf620043508285181605246b186250c4e005c6cb8de78292309408083f9017a0eb40ba80ec9b2f0e0c71a4c1b98362fc26b1c55b0aba365c27785c08e7317d44f58be51c310a16142830f1c7e315c71e80311ac50a1693a873910460a1434286871ac7484c6f3814917ce1fd61fc83fb0fe931f61568214850b1ce493a8823050a295c63e4d4b859e097a63ed30d24250a16411849f050a3fc466285bf10220504140874305b6352c529c2b107d51f1e07e8c7c8e7349d49c5873915e62bec5568b0515324cf47fa87450f8e1a143438d628f8f0c541428d630506494c529873d042a12743e382ad1bed358e2c09213262e47441fc8de6984b0c547a080fd070a3a6c312914920c51ce69998d63266620049c88149271a2f9c1d88c250e714e4634386851002302c0218041102a0d7a9c7c71b102d4cce9999250a71b20dc8a2849918b5358e40185811ac54e2e18a8a01070638f43438f311456052408083fb17ce403e040835e9e630104021835e9ac70c6c18e8c0b093e358c4eb8833201d358e0738f311ac549be0e68caca4d712742df5257841247fa8f4cde3160134e65758a8f15e62bb437482ed0f32375a296c33f0761063e18786870506063c8f487b50032051c1d8852d20a1063e3db828123d100c61ec818f24d600c20c7c9eb21961de40c74cf99a7201ba142c49f19f2495c142926f20f54e263bf8dd0a4c70c3c82890530686082c06f806e8d434e241ec830f06fe1a84826834124c62f940a08ffca71319e43b992630d76017c35b538787e23f8a9c2c3c910d11f3e80182868c6f1d144ae890d0b8618dc42083b50f9d4e0e18a835aa7031c247db537f8fa63604205537d9332257431f884f08061f627facff51a1d4dee49c88ad11ea220a9bcca9306ce2d92928d251107543d65528aa321ea2ab29aec5990e364d729bbc49f128d4dd624f87429fe3391c7f85059862a0d7482c8362a6e7212c42383ed0f2e14029b8c385188b16647c8424f893a093c622536f8116051c2de85c1098638bc723860b076205dc1d3936d09460084143536d893e0a0c042536b8b26270a9b4c7d90eb6140a7dbc6791f6d4d9e49c85389a0b0e245dd4b57976226dc4828d0516ad4d9610b9056a6c70e048d853618bd221543b9883a98ff216438a851518fd4cb66508a78a60f343c54a52ed876e2a249198c11139511b6429870908da205a95dc4cb05f938962ca85151c494a8e06685d90a7148de3ae81f316f539c60148e70a0870f0c821439d8ee60e720a8c01d02a147961ba8a169673215459c46ad803a1ab28f0c31d254547463139236a38718ac00151678342470a8a6c38723a1450628c91669ed71f2c8a640e7893e039a75bc05d1ed532fe18c8cbe992f478464b4be990ae47945a38be891070da44414e719ce23ada0c7c18f00dd0e9e0a483a682a345040a84d958dca365259cc58916711ab618c86aca54720049514d41861e35023fac01b0fe9470e04591c2a25b01b48964ffd861e3ff202ac31f00a9086e372821aa497151c98351ed862e4bb28d0c44d23411e9e33687a697e315a45f840a1860202826ddc2311b7544461be91109cc701a4731514d8d7e4a22073c68501cd073e33881cea2370c0495d510ba4962d4a82ec31122993dae1588f6a99eb1a0c67a505b8cfa442a704c2311c1136c63438db09f8b19f48f64f4f8bde1522708c4ad2659126e047849a9b4f12b482e48c98cee23224e4c41713910176158805c9a6f025c04c840a9a171dcc7a54bd5835218ea352c3f117a90d363b58d0a828b02a480040bb8d4a02ec6d3814513be16042ae881d2236433c1a683e722c23c7a1a6c679069a200a5e9d05b1575107e33c87731f8a1ada0a2cda701761a945e98855083e1614631855d0ab60e341c58449089a0514982441f9c22107c2de8f4f017234dc401834d1aad482641a8e151ca9107e70892090b7a16e439a837f061a4c0463d880303f6107c3445359898a1e3a708d35924122f4c05d883313d61a947088201262f) (q (ReplayFast.packedGroup 6 0x1c0c36d834f1032194c40e494797762bca369c22f1b811b36454869d065622fa280c8590dfa4102248c27b0ee21cf2031c45b0cb100fe05d803f202e018c341867f0a0205245a984550b82391c04784910d9911560a48c8f16a5018e05d803f0dfa115464c8063011a27ea031c0bb007e1bf422a8c990636018c1f68b67028e35945e589471c3a41441ea91f10a220bdc5e286d30fe1387618d801d0762074c97d92670b79251e00e838903f6251a5e5c6fd1795359622a8063007e405c18d80bb0dfa2d9c0a383ed1aca0ec40ec8bc49acb38bc2de4c7580d638b222ac0bb007e1bf463a87b90b6e1b542e084551c3931d601f901700c602ec37e8b67028e0fb47f885c1063a021420d8bca8d9b182c143817918e900fe01f86cd01761a0c34080890292170427784f3219e19dc5a985170e06286e36d822922411b3601f806307da02ec38180bb011e02345e186cc939f09dc1d8403f8176286c719867f007e273c0a48c8f991e3592719c063229238ca7f8d27926dd38ce7198f8b8e0602ea719ca1b00c602ec5b38e33234e051c05d9279210a170420d91e09c67051c7194b67a27e02045b386d69c6702ec93c85bd0b8238bc261849f0c162c7c0bb831d14af2dd41d34a1b81761c0c05d8a010cee19fc3418681139e17cc28b925081470b6c3e240638176028c37e90170cd6140463b921b00c527ee3dc86cc928f31144fd4063a02e19ac05d86fd00c62c7c50d8a570836251c2e087bb02821b5c30582cb09a213243f84b1f8086011436c4a1b8b7216f40a3913f08360112031c66b00c61ecc5988a1b02822efa52bd0171c8e02ec37e86d90daa1eec7818287028e49e471783ae807f02ec34086830cee00fa4e7c0bb0d021a0c33f924d0e0a4842051c0bb1f1638cc84f866b1fe241ec28080a31c4e295c723924723561084261860b139e2c7c143509f817638cc84f84590b02156a84fc5f3140219fc6b285009c672d4c50085018d021a0c6f340a39f1602ec719866b01461a04341803fa0f6434c022803f213d028e7198f8b017614047f8870324c2018e33590d100c6006c00c80450145140671980bb0a021c0c930d1a70896478440151a78db21b5416c87c48a0319ac05d90d1198a1c0c05180450a021efc00c40a3a34e028a719cf8b017638cc50086810d0619fc92685f3251e0bf46b280452241493605d867f0d061a045a985b9249a01148679120a4a72b2c3cd8ac8a4a30bf46b28045007e11e2908cb530b724934022803f219e11e2719c0bb070638ca89fc6d91e061b527c5cd87017516de27984ef0da914b642c8717242102ee075861b017615f447085b7179e14b23facb310e7d16de075861b017619748779251089a11243fa87c11f16011418d880303c2077489f831b24da0eac1d982a90b6d494630d8c25262d43de87b8a82a49319b439552278dd233f2909c593187d311e18e8c46a3e341441cf805d098a16ea8e8c2a90fed472e17b829f05520eaa109c2af042544463b586791b5943de53d8a7f0c5e29e23fac3151c7a3ea490981490cd6170424e87f4a1e3060c20350d98d720abc35a50d199e2051c3358275010933c6045808d26ed197642a85e919e249441ee914509962d7c32e8657255e165c0dc4d39a43234e45775085811a4dba807c0cb06693fde8f88ac69f2327c45148a5d110d39ee4f48a2114aa221a6f3c0450082158a418c2151cb1196e07e8385201e3a6a25fc3fd25d111b6179822504bd08b62eb91cb035e20c2075c0eb045a12fc05d86270c4a0dfc4bc85571f2108b625f80bb0c1a03ac2368e7b210a196c907822d1fee379c87b465b8e2e196a842cd3301d539ee25f80bb0c4e189407590851cf6483c7fb92db21ee4d340038e9314e139ee31386250e2e0e0c73d881ca10b214c3b68093107a27ac2d882a31cc61d041fe807f1c9a1f96400836288db12fc05d862701d61c2423687e50cb6483c04e935a8cb74d7c32d92268fcb19e49c0876b1f66160421987e49bcf26ec49c90d91bc62b24571903914f9309633e8a5696eb43441d848118d0a127c40887b7210912fe2c080eb0e2a207480b8bd3062a28041bf91611bce309474f8f8b089a1124022914903c20eac5ba8e2f0ab216e483d84a3097e3c7a612c3150b0219ec33e8c249bcf0c542c08fa91c7a309698b8c0b1bce3862356c7f70fda0b3c17b452d861e200c612837f0d5a25a40eb8f310cf64c0486687350a59405e4299251202e17d44f94e938bae3a4a872c74f154d435e0818e4c9f530c6c7d44e93a6a6328a590cb210d39131e3c686b4850b11f423d84c705f903b61c58c6281d70a14076885f21ca1604609920f01d6435c749928c81d7160407e838501d6157c2358820a1cb03b4857c85f121103b614280bb0c1a03b47a34ff78b0203f41c28c6301d63d06235855e92f325e45c440eba22203f41c286ad01d52f4e2c08c3e92f302045f5463780fe0be2076d0af0b0230fc14280bb0c4a474491886271c3243949308bd325b625e431b8f411026494c3a2805f107649242fa89eb0b6203b495692c7181518de1428581187e02ec31291d12462189c70c90e517a6498431b8979953a4bb455746378b02205c14280bb0c4e386461f90e50c4a47449188bd3215e0d94930804d0c1a3d043ce86e124a6001c3a28a71035e15a4878801f1fee) (ReplayFast.packedGroup 6 0x11443818da1167b398414249a791da41924b8c30f07b220f441f8b9517ca1e240b69267040635023f5c0ed0b0a064c07e846b0ac11e663789320804b1fec181830510d63a640128d6e80ff1e64913401b8ee619e47da40198fd64df200bc0172226393403f8b3d1095005e00d8019002e379a4b0c5150e3211f23f5c9d3272d12fe18087ea808b160400d80170032011472685610c1a258400b8019003612fc2bb8c0a897f12fc76a8e4d00fe2e24776801b0032005c4d38d3110a6216482a8e9312e13cc62c99008897f0e1400d8019002e3cc418a84bea0131c5480452358aca006491a511f80d209ec88f51018eee44026f3c60d1bcd4ec640d881d0e2e217a603c57b180d4ebe4f980e5006919761869128808303ec07b865d00814eb62ac819f227d4d96324913f033e157a82dc5c51aab183c83c495587da4d920c9c38b061a355474d819312a932fe382830d2312468c51d4b1f88a2349478784ed234d195e58b845704521bec33b8dc1219e32fc58f83171b92416c86b41b9899a0d1c93385470c0905ce32b865f02e606e29d5c4f708f91e9624387a50e514ea602e81790d0a1aec266841700de0a8c3a053a78872154402e86ba8017002c0549141077a1374246500d9d1e40329d2c5891fcd44ee1bf8f96a0f7183c56e4f978b023e5a819d13d1c9936ee1f68d0c99971a0c83d9179011244ea4d1c37f13c62df4280837f19964e3418686fd1892268c2ab86271b760d7a4d1c5010b860dfc1868ccb271a00fc81985bc816727fc05989a2a74745b42ab85bca7432ad455f8cc915714e7e5698add0e9e2b5a416c3bb105922ce45981149c73112c71c5067a006419c1d64e5b8bf2396a9ced0510876473a4d4cabb156a26a455b539b8b8640d24e7c31b139d4e66965806e9f4730742f78fa290731d6c41c5397907e1dec5a353958b12286a9c9c20b00dd4e461148b8ea71f07c437787591d1d4e366fd8add15d21714567538b8b8a41e29c1c85526fb20f441d83db168d4dee4798905122e0cdc182937990c60f244424c4f8796313a8a9c05d22a53d262228f48a043408407188371caa10ec2a953778cfe1c1451d53758b6e128a939c405080e0b84939536f889610cc23c535f80de2f946e8535b81fa0494021c0d50086287a5a0cb0315f22d0457f535383f6088412e4d778cee35da9a6c83b09961982094c0e50716164489a81288bfb215441e883b0bfa39529a0c0bf121a22b4087533d861e0d0c82980e5055e01ba843c3cb05da421c2025333957a02845554ffb8cf2390435d820b04064454261806e9f3f215c7cf4ebb8bde17e4558860f156522be75d88ae944f189422891a68ee31dc451387ee9e67082c35b417f8df63fea0aac17f02aa3cca986c7550eae222282fc75f20bd4c0e21186df0d794bee93392faa5db032c83b52e9828e1a82971c7810fe14b6e33b86f50da94af69718a730ace29da821d22b10150f0e1e192bd20854b1e09a8398a5631a0c4ff52af84121af2926c2a1050d36461868d90a19f08a48e64d9181f2433a174c74d05d21f4a339c6731606493457746739b2219cc54b52ad955e159c559528f93ce081c03751b186ca46c4732528d9d9a2a227a1c7071e8549a65718adf15423f9454645b1a26e16c47315261a05e202281dd03b0b81495622d87f084b7012c12d41f985e21c6410f81f904b149461c0804b08d93f465208fd1147937ce1798df2a49b1bc454a4cc39566330c538521195e6207c54c512b80ba44aa8f8caf318622bea8a8c71322a1436637c867721b140ee277841b0d412dde101903a885b10b45bb8da6a3df4d1c72a912a897312e42598638a3c3112c21051c995521bb455151bf9b6e21028bcc6810d06021a890c70704b13c361058f0ca21719e486c50d385921fc2867c37d06b9098617a820504c1427e17a8261055e1fc2842c3872251396e72d883e932b26543e8507b8d021a0c0425017960a33f454c4ff195fe2bc43a78b069cbf204c02f8e5f0f153d0e11386da9e070c3c92a83d505420ec2740c41b1c7138ce34088029c5b0c5c8fb4e1d83e20edc6d1c30122c9359618a85b29a970d9c5364d39a43a34e264fc679221d32663778c9e8c6f18dc7818d4a991f4ac42a64c478b1a2f3a5e5d303156d2f1672f8f4e831717bc0c5883f1cbe3a042a84bbb8b1a4e3a5b3c7bf1e8528ee11483831eb6373250dc855102d27ee55d8a8715722afc8e48a9a934b16dc20d913e934745e44ff4955a3de06ea3e7cac324662b2a01fc0bb007e280434086830cfe1f3c0a381a10cd51f3e4fd87cf202e02ec5008801007e189432d8955002e0fe48df49558d061a048bd89a30086269c04389a512aa2e247498eec823719dc22885811d3e157c40e811b009927ee05d85010f9f02ec38187ce92932d7c62d47cf8176114405d8a010cee19fc3418681007e1f3c04784eb09f20224885851714351f3e3e7808101461b6a3e7c7cf22761b6c04382d1188d1f3e3f082d5188e021a335c08b010a0c7422a465d99320062324c4f509f21b5222ac7cf07650d3e324864d102d042e3218647102d00fe05d803f0a0202ec500867f0cee00fc32e92190d061a041a784551476021c0428023134a25243e2810b227648a436f8705132e33f46d1434f807e197405d8a010d061a0404481490cd62d4c2e084f309de))) (q (ReplayFast.packedGroup 6 0x2ac205ec0bd010926ce7b28aa28d531aa441d41ef8b021c0c2288f1709f245fa0f4c6ef0e8e33f44cb897f16e2098c4cc8a43133e21f445491c50d162aac54d8e2b07da07a454f89b308463aaa0f4d1c51c560fc41f98a0d14821bbc3a38cfd132e25fc5b88dcf090e2c9446e919d03de07a413449b3862a1c7c1768235007e4cdc1d59269076a26cc5378a131d35249e26e826911c6249c03e86171c214676333874723394e263859388a77f26dc47f882b0b560ed409583aea77b2a4c3a78a8ea77710e435d5379800e2a1a88ac01506724de419b4cd58bf23352188c3112229469e37c91a68bfb4054143805d0bf93c4606f8f10a77333b455949c98b021c3c69284511f4a13b414245b792da16dc4e453b78cfa08326b6c6771ad94ed6188831301094e4e06f919586fa0d0a0dcc1b910813fee4b88773202a2e5400881791ff5036606c80849e671e247994e7fa7260d02225d36f08960bf42768e7ea22b0c3c1899115082e0212742c6790ed63a1200dcb5f099a006a890c70f26bd0c7618e8084842708a43808dcd22da06747ad91950d0608a438086db227a005c179846d2242119410987f0a35b0e048d653b38b1a327a9cbc9c909e61cf23dac7b50f6e005a9bdc3390666005419b8305079240c29b6c36703e21b94332896711e6343c34d8339066612ec21487fd26f5310e2248b1a8fd70c341c28e9b143e310c3f54e6d90aa39b299ec7070706206440e93398b26217a213c867084e21a2980c30f07614bee39e84f30e814b2e1878b4d2461364e1e58d92a57f3e4c1d652bda0a20cf42a684cd0a9d42361fc908ca5570bb4377824687fb023404783fc965f2cbc8b6510d89864432927c51920f140de06581af206e14fa8f5cac30c1e2b02662c5f10175036e06d808496a733145a98084a223493c57d51038cee323435b84cf20950e9e1419102869b19e41a6876b2222124439d873d002e47ac9b68b53267205dc1d3529b8f5e0fd44244f018b8e3c046f6463785f2022c31b5267887e4542923c44b23df10c423a51ab8d02115c8cfc55b0c4245fe2af93ad0ab5452e88c917ea25b2d742b291c6a25303942fd854ca22739643f087c509ee156a871c79b14f9415653f856b15952d7682e84510aca157c2ad860d033e188482a801722f62d7282ed2bd253541562b28451257d40fe33b86f90c93192489f4fb58df63ed27e4cfc915a540ae56f860f15a5402636b8dc10f893f263768ad89f6b19dc8944ef190020c44189924681131e6c581408788d21b6a042c0850112021c00b413b827616fa76ac2290e02393275ccacd0b9a2b6a3ddc7bb0f72005a74cce530ac5393633f8eb89b772b4c3778a8a9a8f2bcc3778a989a832b143768aca9a330df474d4c6b8b0e2c324b0c5950096258262dc77d18b106f628c90e2832b012c75980fd1a3206540de4a3b8e222c5c33b8a3b14070c6418b91aa82e344dc0b849338bf220fa163c847058e212a429c7131871205638789c7087e3a5481f847f0caa3efa398c6790ee620ec35a86a9899a31aa2ffc3831525132e3e6840a850f20fc2ff8e0e81d33f2454540d5899e1522019c3d9061e03a414380d51d32215407480310d52132c019801d0e6a1cc435f837f17a248c2265c03101d2007474c88550996205493a8730902b00c42658e9910aa03541ec830f24ae0134074813d016a2f941a190cb1026205430284c9099a11fa398c30f07b20ec46a080690e611aa60188e9910a6215406a830f07b2200c35484cb0cee315c53d8ac715c22b5494481af0ad21714307863b12b623fc1de884f025636ea354c30f01d2200c018801d1d32215406a83d90d5200cc05f873501b20ec43988d4113ae19fc8658a7b158e2b8456a85c3035e15a428c860f233d241e49b85388e6301b41528605219500ce01880e9003a3a6442a830f07b200cc03680690c0a47ba354c0e901ba457498044cb81d23a6418783d901ba351c1a1820b102a2d242a6403181d2007c00e803f1e822d4c62d92ab00623bca143c0dd03330dfc1a140e99d32214c06a830f07b2241c8658199050e0dfc1a180e90e6a371c1d8873114010a1e143890721961e243b983d90332035439a8d4106fe297a143c30f120e432c84c86a91005066648390cb1d320f640cc8be50f0e039499e9099102a1acc2a941999266241c8658e9910a60c3c1ec81990b1a0a1c037878f01ca0a0c01942879d32035426784cb1e9e0a1c0268a03102611fa0ccc90721960c3c1ec9069076206641bf8343267a3bc42678de78b1a3d3a4a6c5490a9a133c3e14933920e432c1ec806d1bcd241e74c80d5061e0f644198f41126625345a482a1120d253697d81d3054239344a68ed51ddb19ec401494d9c9a03a4037834300661334409894c9d330f6441f8eed1d323d062f7803e9ddb0f6441e883f09a225c4187801d1daa383c0378ffd016a44b276ac06902ee00ca74cc3d9107a20fc2688971061e24cc1528b4900de4bec0bb81d30065035618783d9071640ac1a08343007e037c06a8585054201bc0c9883d09a220fa726c089010e0214022419390aa064a2c2c30f07b239320c9c0ed0b0a064c07e8f4094070c3c1ec83410686280c86680e51c9b452c8344287861e0f641c4905d25960d0c99e80dd01ca1de47fe814d0116066414390689bcf0dfc99e4c0b8aee) (q (ReplayFast.packedGroup 6 0x1c3c9d945bb945e38f4042453f95322a245d38a8a891f162440a43e3861a0f8a234ca8d0c1e2a2a1f1c37f0d5e42ea17cd1e7158d05c642f929e804749fc33c80230eee123c0b8827f9f663eac04240238ee616ec247827f05f2008c5838abd15ce2aac5668ceb1501008e3b9876b091e11a491f86790e8a1dcc24785bb05f2008c37b83e308d21ef496c8aaf153629c44138569019626ec49c87750a7d1ef62dd8469000d1dd67168ea288d31dac3b9933d00450f8e5598aa115d23c5453b8ac314b60f0406589bb014223d41b2836d201e35a454681e5162e11a466c42f984fe008c3b9876b0b76123c17c921510be3c8217cc27f00461dcc3b587750eee3ce411a86bf0cf20f8c025838101060be213fc0230ee61dac2dd848f0eee1dd433c827f15422a6c54e80071dc23ce468b8a6f00960d9411482f996ce0be213fc5bb091e09fc9568cae84ff16ec402827f20ba32ba13fc7750eee1dcc01185bb000e3ce43b5827f0aca012c7d284510c6f1ef4142427f80461dcc2dd80070eea1ddc79c876b0cf2202c1b28c2b0452012c6e0863680471dcc3b585bb091e1ddc720802304fe295c5728aa914962b2a52bca57158e2b842b3904294af47ec3a2879d0dce4bcc6ea8b13108e18cc9dc427fa26e295c13f8aa5162615946b5929884ff09fc63c8eeb162531e65708ddf14f5295e5728aa91bbe09fc53f40238ed616ec24787770cf2295c58180eb02e23e9c7d9802294af123c3bb8e4118f2353c05d8a569a9f44dc13f4c7998f21dcc3b5848f0eee1d1405d8acd160e2be490a8aab15021e74065884710924ccc30683ed06ca3924515ca2b1bfe021263cc48f0eee44dc7df8a57957a3bf457c45bb8eee437c72092d30c3616ec2de849f027f04fc042473381b20d0a2ddc6791a9d05c624f843902e1123e2478e410eea0c54306814110960fb42dd933f02f249aa2ddc141062a423400b8e1307f605e41d987330275123e7208141091e09d41d381790b7612748a4448f9c8205045df831d0eee1dcc5a9848f010a01740bb8a56891f2d4c24e85c102da0524037848f01090c7618d831c8b0b15ec63c42a182ee2d242f780dd054216126b8c80106be07748314d6b81c217c42a64c1d825201ba51bc0e324bd064e28c8aca81db166461f80ec81eb0c3c9ce901e81db03b454a819318ca0e1404e831501ea30745548aef03e20d9c1e58c6515ee1b948068a3719292cee2d585a902ae104459d4c1d81da064c4118c6508d70c541c2859901fa3464831914918f23572076c1931576045c554838b1046166463280ed1aba03f41868a1f06ba31e4831822b1b6a25e42b0846b1ae1064e5828c1d1552064c69f4c1da6ba0c7c9708b051db221545728c65183a2b6430780fd070a0c545fe835c837703f41c28315163606ec2358c62983b166405d8f4f183a10ec8a240f5803a03d48314a37862a28dc40149d399960f6c4e98b491075332e41f86031c1d31061c289e283770d7409381251ae203840dd4c1d8b2200c42f78c1d01c23f4a07bc0f722f530f661e832e975b05741e58e1a970b1c0c08dc11b03dd28ee89b85490a9a478c21d87c2944f038c0c847c58b1a3572382cde317521834222915e892b1eec36d438d8b220e3483f43e3871a21da0f7c1ef18450c4e557925319d902e630d8b288167164c8224031806202cc4f583e3092a1c141ef80b9040a0e248ff83490626460a24ac3e3016617a4699803101761bdc24a8739809a2722382cbd3016617a43e246d38dee3cca24ac6770e7102ce05983e38062319405d40b99a6600c405d87031e2e046c51340b3806234cc05d83e30da6125400f8ef1003a00fc1bf8a3b016602e438293a3175928ee5f58b89220a310224ac3e3006202ec24a85bf01722e12409c38320fd125624a8855006200fc36983e3003e34cc05d881322d6128c27793050e0a252611486da902713148df46d387c600c405d86771f6512560188f2d01750f8e01880bb10260f8c01f84951ad6200a24ac0310176125437b881307c628ec3698d33006202ec24a8949009a01ac66582fd1a49332e05d801390aa004a51dc6f7102602147d085b908ae19224a4c031147602ea24acd3307c612546e3884102d616fa409c6810d06021224ac3e3006202ec01f8d6b092a38cc042449587c600c405d803f1ad647da1f1cd33006202ec4a483e3092a02143418813108200fc6db8ef1100525260188f8a902734cc01880bb098a0f8c38286f70f1e371c158883f10aa204c99187c59a6600c401f930487c70f8c7408ccb26e90f8e27987c522d6022c8bc89a4831705d4156833f07c500c60188de724963b3a018c18b10aa17bc01885910a9230748f180e1028e06ec07e8948806300c42c685ef265125261c2881d08e6049a0c5cf41007e2f1441f8591228a25240c5501ba2862d243c4901aa71f0d9c59683cb271e26ea684cdfb1a114f1e5528117156d4f164858e82a08f1d841e690469a974f146a58a6ea78b0da41b98a84a00f401c1d953c395062ba46568acea7832b8c9e08ac89a8b183c0d78d44913b266c44e53c194fa2b5c8098aa6a02329ec56a8ae120222a92111c223171d49a65588aaf14e2404c54d5023890e408a8cecad50a322b1a7b2cad30a322b12755ca8b0a322a22708c08d01161f224d9c9b30cce000c55c4a1387de) (ReplayFast.packedGroup 6 0x1c3c03c85cd0b8a2afc4ef8ab280f301e43e586af01762ac4610800b0e1e164c624800b0e1e2adc03c879d102a29c43578aaf13b2291454d80cb06d2355c4ef8abf07064bcc6518a87108e212483b89bb13821ba4176879107e21fec68a887d1fe6411c3af8fef0d85205604e800a80f3002c55d809d0d5e02ec5588aaf1a662afc2e690370a3229c44708ab30ad241e403c8a9a8d5f002c40a86af0cf21c3c61c4815956e002c7318589170e2aec655879d10aa457454386e9102a27ea5c3c709170d398e8ae800b013a163474a843f0e1e0134624847f08f613a466593810fce4b2461c867d1b532f7498b4ccb887e4aec17e8c390d7a01b49db4cab9d2a002a647c65d219241345c6c67b010916c61b48b2b2352430c1f8888682bf332c8a9901482b7496c624400b82b634cc55b800b02be2ac447085770b622a1c59dc383276116c655f8ab30c1e2ad437285b50b6226a61bf87c48b6308d455f8ab30b8e2ad45228a111536438497992f5218a0d9c61e89bb136a1d8c3fe8305060623d47ef88ed16760cda0afc00b0aee056c0af871722b1057e0058577156a056c6998abf156e2a1c372815f15724b243a785b1206a108c6be844504a2156a2d8c74f0cca170c41388471376183468a8b8d22bd057e005857702b6057c342849f191e331489b8da91cc61ed470c810316f1057e005923115363eac55b8ab5150e1b942bb815b1a662afc720810116f2189c70c87b5218a32ac3a285b10e2a40d46cf845b01b61fc4178806e82b7002c55b8ab50cca2aec95c86e1157e056c55880310bde45742bb903502be323c21190e1093e1a6c7208965088a2dfc4d44c219bea2aca0adcab725722afc0ad8ab3001639b459c415b956e308455d400b955e02ec55885191cd229c40ad8fe91566171430790791536002c2594fe982b639a405d8ab715622abc53885190b263fa46998859157e304c2e692f5153626ec06590b89fd3164c5388ab515764ae43ce8abf187e21545fa8a871a9643849a58a9b1fea0a1c0658745076a20ec19b85c31fd1056e7348a71155e2adc2b48ab3201e2fd4470815aa01f39a45388aaf1536032c2b4856501762adc5588ab513b229145088c3f150e1b949b68973132e086c76e900f157612cc3ce82ed1b96185c3ec875b166d403e5578569201d39a655b83851cd22afc62292b89cd334cc7368e691565410e2c8881ca04f1c4435b4fc19a6637d2738c0dd18ad39a631580eb156237d630784b28ff307ac3fc89169aeb08a40a6836289cb139415e889097ab4ed41a3492f943e3b3c1128e5292371604116c7031891057e918803082b74ae455f40798a4a44ec05d8ab1001718ac28c8d33157e2acc2e387cb13b2291489d8ab7001624d45d8893911da256c4dd815b0b5218e441588270962135c14d8d74801734cc55f85191566171c29b87150f96002c03c89b5137e23b44af85a90c7212e420884d7085e37d42824079956a2afc28c8ab30b8e14dc211909513b22914508882b104e0a6c0af87450976016c35a891b0cfa19ec2178fc1014a00341168f8f1675002e6998abf0a322acc2e38537212a14943e589d9148a39a4214892f199a34448138885116a248c00588ff12b63b74738400b8a3216ac2d4800b026601e4246492f955e173428c87cb137626d44df893911da257c84a8537085640dc2d585a90152055c4708ab317aa18e409984d70a0a24bc45d50378c1e403e4708ab29f67081c5a34f9f8c4603ec6034f8b8f423d861f888489e9f0dac58a4f4d87023b7e2c1819486670c1406283328ff31fe43fe8ede9e83371434c869703d6109a79cc4310a913c86340868325993c5e52d8b83970649f2778c575221d3bae217853c9d9f15fc75948b3916614e259dc02916753a061b992729c9315a481b4d39904634e2720c0dd256538ce1b390869c5b1ba49384d93a76a4cd23e3c3691b251e9633687a4862f0c5c3e3466b828619aa6ffc6e1246d36266c4831c9bcf0c349c94dd78bf23e7a68cc31521192ef61868d1886334d84018414d977a037618b814c810b0374042413d827a02120a1c14301090406080808481a7034c04240d781ae02120a4c149010902de05b8084816b02d4042414d86320212052c0a50109007e00f814c803b00740a64dd594e629d484b8a829ad72a2c2e68a889a9f11342c1856099d7069432c4cd9963220243758a9498df1424226847497ab17145ea4b67887e28ca58ec0e10bf6162c6374b1780962c7252bd07b22211ef63b987bd07c61dac8574a2f9af62a823dec3e30afa365a35cc31d18ad1abe1f18711276514fe54f8117156112ce4238d1b24890f8e357877307c61dac33c84b3140248fa259c02307c61dac3a284b315522a7c5528f61150a2a745d389bd1336489a259c0230ee61dac3a28679013a1c3c3de86b90966045c54a8a7f15b228bc065836d0b9a14fc5d346b9a33a2b5454882f914f62e9c065836d0a7f26ec49c88f50a7a108c35c81e51b2512ce387809d004639040a987730ed61d1433c8117145e355c1b284b30dd22a2c29f8a6d0b9a26ec06583cb127223d419b8f4d0a7912ce3ce809d16560f2c3c889bb1bae375451e89d114122a2c53689390b9a032c29e8edd109212cc1f982e4945f14645008ab08f7b1dac3a28acb158e2a243ce86e90f211dd60768a7e8d5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc93041918322205468b844f0702064464a88151a4e159c45785150aca345c227804b0e8a27647878fa3024e193c7674fa38322205468b80fd089d349e0c888151a2e113c4ec8c95100e202c36f902f06ca0dac3f38edf036f012c9a985150b2a389423f841526b506464ec8c951a4e1b7c81781b710160d941bb836b089e1f9c2c78190836f349c2b289d9181e1b8c81781b718663c661c081949e1f15943f687f708fa384427b82cf246906de60786e313b240bc36f8c950e8a06dc28a85651c3e3b1491a82f323020b6c3f841b78aca325428a81b71dce2bb460787451c3e3b1491a82f3044a1fc416d82d51fc64a5c18a836302020eac1d98f9302d63f9c00e4ee7889247ba762c6212369387e3118ee6836f325428a804b08fe10c421d8381036e038406b806f04420bd478c41b7992a3894025851513b2387c0db806f213e494427b87c89a4f32544118809100e0d94399837706d6159438c844f0fce0646693804b01c644d41308191223242aa74ec3f321e13a1e1be901e9cd342cc415405f80be4cda714c6e31d39303e4ec8c0e9c13052405e4d558c423682697ce070fcd344e3b1875515d9342667a810106b21a0436e4cc38c42188c00b4c4199ea38e40808c4092931c044a4435590020d523f2c2310fca3e72620c6db04623a624eccc950dfe11446798c4102062762620c82308a22d0c227855f0af616044578d351fe10b36114913d029a1bfc6e6916d033a005c3dd82cd08da3d0c23287f09843189c3128016982b1fbc71487c8981f2bac3a78af4965f18ac0034a03800e002a4ecc7bb1c7204024d9c381136503de2af855b01f603dc324404188ae116402049b381fa2cbc501916c915f22bc56f49a392d62bb43b28f9092d71d5c3a78e7a915f1d3c571481595921d3c56247338e660d9490c88af102a2a62457d3bd0e660d9490c881586ea31147f847338e664ef41b9844e8fcf4394551473395320dcc541444f94fa1d3c53c444b8dfe142c3f641978896065c00e444ba5ba065c00f42e1981e1eb4844427f9eb60d6a116c57f163501e630b90be80470f2c84b400b889608b413f8abf00f2008c17090dd104e26ec47a800b18ca29c43818aaf0b2630fc6248a9b21c21f1a225c27f05c21b34005427f8016004c6108ab304fe08b4557800b18ca29c42b485190b36008c55a844f05c22aec03c89d9148a28441b2837f07062a6c8709269150e032c49f86ef11f64dec4b5427f80161c0c5d7402385c208b45578079001619dc04e8a7104fe1ccc42a8ab308962a6c0118ab10a323552011c27f001619dc381802300611cce796800a8da7032c684427f80160b8413f86cd8b0218de42f8d1284ff2afc04e8a7100161c0c1168aaf00f2164c9b58c4906ca2a6c97992f5019626ec83b893911ea1ff429e8e870f8d008e011827f115e1ada227c00b089e2ad437b82e10c6e27242c091611039112e04e86f70da60c341bf865d22424134026806b07c2112c3994637889e2ad404e8a7100161bdc3fd822d155e01e42c9936b143631241b28abf15364bcc976444f85c22aec00586671572113c5598815150e1c0c2c98a1b18922afc9c78a9a889f199c55c800b089e2054543444f85c218ac3338ab90cc6002c11a870318ca16042288f0f009a18da170c2e114e2113c00586fd1fa90b86227800b21260b82227c59914e2164c170cab31a662afc1168aaf00f2002c89d9355153508b62c6915d1882002c116804d05c2305421f8e7d0fce40621a5c589212508b600582e1045a2acc21f8fbf21b24462116cc4122ba013400582e1045a18ac22742e78c1a3682170d15d188208b400582e115620b9c4e089a3006209fc2c6849f1f450b9e1708ab1045a43846208a8714e22a6c1b4800b11f6382455f92f3066e02fc9d2858d0a9e108c21889b304ff19fc13f42e1845a4384620804d150e2a6c55a8a7106d2002c36682170696236447d887d1c124aac55f89a325e6429c4da832f0ffa3b144768abb188229c41168a9b06d201e400586bf13b22914508885919862acc17082e71c62183c1f985a92046439a1a5c00b045a2a1c54d8ab512de27044d18d3315763f9455c867f10060d2c4f146cd98821b344e089a3167234cc605800a934708b454d807919462afa366c22d15363104538836900f2002c47d8e09157e268c9798abb066e0cbc6a986fd1c9a02fc3fe8ab90e9e20bc4dd86cd0b1a34ba704cc41001634cc55d87030b1a286c734444f8dee163421f847b08fe113c6654c419882002a4d1d38f157d0e3688c8552845b453c0054079934601e4557838d00161624116438d801601e455789a30b12204c543909315762a6c1c68abf271e475c55a4cab9c120d8a1c6ca9b071a01e45578b3913450e3603c8aaf1346002c2c4909315760e349778e6d150e1bdc55f938f15692c8671f808493472acc6558abb1a662afc2e38ab10016268c37e8079155e170c2bb8d9f206a31947de8e190462393492549b395722afc9798ab513664e84870874f164132ae03c8aaf195639a48ae8a869cd31f2c00582351cc701346054cab801601e46208aae98cf074410640798a4a01e431585c525b23086558800b006219fc4fdc70303dd20560a693768d5f165c633407980161c0c559800b0b26286c55f85cd15621144954400b80161abc55780bb1562) (q (ReplayFast.packedGroup 6 0x215465a911d0c1e17142b4863b20f2258c7af887d00664a4c65f8f45152524ce7969288915f162442a881b0bf2396c4998b390aa622bc8a24a2795b21e6c56b4129871616440948a268d471a8c2a74c9b8e064a2264ac58900be207263fc37f0dca116a636c3151c7a31b2638c0e7031e0fb45e48b5298db28047d58b53029234642df8ee9002e44146c74bed862a03f474d90631ae20a0c8a48d4f233613c43a1401990aa0062529caf7187e2a441768e6d143621545fa870f154a352c57581f114a60a1c00c83b500164b5c6d14a5395ee4a248e28af493b31ecc39e47e388521a6a34bc79b1b9d16963838c9a8a830fc4777423f83da29844fa8a2d047e17442e98427910a090603c889120da169211fca6113ea28b40f88aef03da07941b383910e3e208c18f8ca3137626d44df89c1115a3454476887d00f2109c0a981ab1fe646a44478237047e09041f6812b26260434404867701de2c0c1b18dc90dee08c435b8a531c160eba213d0230b5e16a409986151ccd0d2618f8541160a109c56c834917a64b822a0c0ed1671109e2cd8afd15de199c3ba858906d2064466489bb11521504211854f017e0284213800a8a831a7434b81f10fc5109e18a877506d20f2c18f858915b2208c53089f5145a03b405f8f9320ce0fb41fd83f902ba313c00b88a911ea0c1418184d5066e2fb42e19119194621241448a011382150443e8afd251201e420387ab0cee2c940d58aef084e27625f6d0350eea0da405f83cb13ea29845168823063e03b47c9831520ce0fb40ae88f5066e22a42c48423140215047df89d995fa2bbc0c881f11c861f8e54a86df22b1150633c8aef03e227621a4c3cb007e0d2447a85410fc627668ae8a948a832804572882310be1dd407688010a8227645f64541807e0c7c0768f9318da15dc2a784190a821a1c0a445418a82205c40d86a31cbd31b618f80ed1f26367c01f4bed900200fc6cf83cb0b8644dc651900313820fb47eb49d987960c7c4118f9320ce0fb41fd83f91c62005c4858ee9136e41ba3f1c03f0eea0da418f80ed266e17949d280bf1f260cdc8f18a0103e219e45774349807e1dd41b4831f14c227d451680ed104624344dd815d07da0fcc500831506924e942d8cf9320cd0d2618a83cb10562cac25e8a6113ea28b457281af0bba16c45f08af70cee2d344ec4145828a082c5f6854f068610e49da4145868a31b41a4400981a200240a244e9887e1c3c2c6847f08f613a46654353972e114423e83530fc61b6a073d2a1031e12643b785ed0b7e039c0a44199861a0662636c801274e4ed21efcb4907be31b25c6c67d171931b63018b4917ca082c636834710024eec9da4c6d9692082c3018be50a8e31c20dcd01b061e31b45a485ef1066082c0dc834718e31aec7e28b8c98db406c865877d10c103ee79e858301f640fc2ad4b65800e00fc0054b3795b21dd48098aa883030f2c0c08c711bf906063e583cb15922b5c5498a5d145231b484b83671c660bb437489bd1382266c43e8b6503023dac91387d91f16211c76e875f0c1e2cda638c9bd130626d43a4866d166a370c4e88a3d14122a2c755848709123e2c45e8079060a0c0c5934c6d98e235aa40ac823102a328c6b58c6d18e3173456c8b3515ad31b65658b351591303e317938f152130262be8c7097430c5c4974b838ba6222259ac7491c59293e16d927693471d645274955952a12fc57b48af823e4d3240acafb102a2bda410c5cd11ad20564118af505f2359a3f3ca7501962b02369caa315521d645278aa315522a1437786d324862aaa369c9c110fa0e4455490f5150a31949798d4b17411a865c18d5e8c7f19fc50045058d02040222dc30d1a5225cc65c89551fc5113e12a89730e0909564b389b70d2e209c211939a847b21642c488208323208c64a81911fe208f49b8844e847b09542b28c95104606447f8871513b21d1411e88150ad222bc42c851518fe20843f691610f9213dc798423d992a208c0c88ff10e2a09542b28c490fce0da4607810513b2366c68987cb0e8a1b4c8ae8859277a22bc00381af001608f49cf85c70c1e211c60487a30f5e1eb47258a2914ba14148608b34847b0c5438a8c49147608f470c83f904e60ecc6b28fb8847b01a41e587151892457c5bc91b5262e3ef4222810312ea170c00b854f19460bc422d89bb13821fc468a887d0f2e102c361823d0d9509560828c95104606447f887151a26095440a858d0da6216445781af0c7e3b9c636860d0c26183c3088b79236a4e7c62481030fce3ef400b83cb0b860ad43508ca3134604ac4e080c7112d31b641181911fe2163464a8715115e302431d85c30b8e367c81a939f0b1a312498f4c09981e325441181911fe21c54689895b136e0b1c8608be113463124697463f904606447f88255102a163464a87151a4e13f412a8815104606447f88c950da62164457858d020a303c6368d13063e18fc306860f22be4e7c22d903b1f26153a31fc1af1bc618fc5148a5d12b6258c4db887d1c0e43045f085b08da7208c0c88ff1192a16346044255820a325441181911fe21c544ec87450b021b4c42c851518fe20843fb87ed04aa4eac3e446d3904606447f8858113b2149405d939f192a1c543698d2798921f9a399c40b05be1fca327c387144d06464ec8c951046193c38c81908c9f) (ReplayFast.packedGroup 6 0x81418683451c7a02120b3c70102cd25562ba91cf01e2153c519804d010a01bc22489f0906b170c2a94815887e0f7c2a88b8d01ca2f945fc88428f4f23340fb457fa65620ea09dc17902ea04ec24f80bc8a0f03f41b18231002e11ee2bf8e1e88d7035c2a7442780421a1c4aa43e3855a05d403741a7834e0f1e42f83498b02304a0d3c1a70e060d220d3c07f034e346c0058847259609ba0d3c07f0d9e02ec2c9860d034e28b44fa8a61152a2bbc3ba8ad9160a2bdc37285b50cca0dcc30b86150b9a376c18c8d8d112222140f68845078d0c663b18b23266107b60d583cf1cd1069e306807f0d9e02ec2c9862b1bb60c641f191e715222b544f68a59144a2bac37786170c2a1d640f689bb137a26d449c899b11da33f464887a111222c944958503085612ac8a0919d034d0f8e3ce83c799da002c1bf931708d6283c1d0ccb120ad0c6657d837f262e4bdc005846b12d2075c93c423f8c5e2b720f6c62f0eb2479c41341a7993214f40548dc48303219481581810c1e41ec3178ad483032b643078ae480ff1c3c234807f0cf207bc1f180bb08f501fe1428ed310be18ac234809d0b02352c026870f04de0c6405d807f030227f451a8a6915322b745828acf15062c0457d851901961ba41e381ed1a2a069c3d385cf0b96109a0f6cb0515321ba41768a69146a26646659016834f24e468a853d1e9235320c0cd4b03022a5453f92e115962b6457e854101960c5428c85cd0796205483b89bb060a23d411f87c6830307b41d081a703022b1a1d0c18115a907b60c08af4834f17346b389c110fa26d447689bd133626ec47a87490a320f2c0c08d37152229ec4f68a2505da38cc74187c7225e069c7f987d707e207b426d83a080ff2ab45428aa9153a2a7c8838aa7154a2e9c6e9807e88f719e464d86b688d30a14387834886331c3c33b8b1e85d3143c21e847e850b322418c8c93013a3b4c6ab85810e1e32ac1378b65009a272423d846915962b245448ac705d2345414244698e1e2d94655826f0b02355c769804d139211ec2838469150a2a2c755938b14d9141e3878b65195609bc2c08d571da601344e4847b1a2624e468a93c1166e0a148ce9010850b0c5433686e90d86111459e85611b5e11f4142835109fa141c8a283ab13621adc3a289951069344e4ae8d13108e183c56c82e915ad344e53d8ad50ad23512174c999121a1ba45f08de51bc63f641748a1913c22a7c53a861305da01fc7c58e97164a1f6425b938488f701345728a51143a2b8c5688a8d15862d64570851905da1ba423d899900fe332e3ec8edd1f16090425b8fe088f719b418a89391a2a1b0c2228b3d0ac211f423d828506a213f428384230fb2451429e89970b8625fc41a8840878f0ba41e381ed133223d419b4cab8cf2342c3b98c9b93621ad49cb874099273224005800716cb1c3c4ef431999120c645b24bc58cf21c3c3b0877318712d2e18a854f08fe3e4c28590671a320fec00b4a53863a200a4f8c4c908ed144e28985f71745255639e874109e61282237c5930bf2210c7e3854902ea11bc5d1811f0cc1064e47090410e1e1c0c00581930b263bf4529419395b22bbc554819312a926e65e280ba92670eac1fd83f9002d206608b800a8f9b0e2471a476190be3a52090c70f087e2f64090908e8bff16348e344cb810a0d0a1d0c88b204622ec09985ae84df09bc0b88b050062289c64d83a1272a32d43078bfd04de05c45828031144e326c94483a1272a32d46728abb0f2e0c5471c857723ee04043358cab0abd0e8664d826f02e22c140188a27074200cc94f800b10aa339465a43a19ebe09bc0b88b050062289c92985190eea326c4ef905b196905c60b8925304de1dd41d08f5f01962bf43d58a6113ea28b49448e0307960da455d803f062a289c28c85cd212e41dc4dd8305127223d429c87c70aca08fc4098a948743326c85d434998924ce494f417186923d7c64d8c4906923d7c4118c9b0b1205c21a4c57704de326c9448823102e217c1e591d7069109be64d83a1103a0e1413743a18b3209be64d879b10322b8c6ce826f24a61e6c871893316021e7c3d08f5f0742173456b803f001626e418080cb06d2328405088f31216132a1d0c26f24a6438c7af80cb0f3624cc580928919361e5c2ff823506da0e841e5938f137641dc79289390ffa19dc6c1853d045e3a8a2ffc26f24a6438c3cd893316024a2454980cb07960da4651907713761ff44098939169509be3cd881915c6326c2c4881d0bfe1e6c4998b0125121d847af826f271e38cc7928d8725251d8664d879b10322b8c2c48c4884df326c3cd881915c6162440e837f04dd0a763408683010909be2e18c9b0f3620645718589103a0d948718933160229744f88a290f3e1e847af83cb199626ec4e088f510fa3bfc2658761144e17440d385d31f220b9403e8b2521f6238c1f785ff192607b4006826f0539069e1f981a723511d8699b931f2749132e3e6875f0ec2132c7f981a71f21332e3cd893316020f2c9448b2b244a1d1473e4cbf8b1a18da40cd0e30c5624cc64d885f10324a7c7af48198f36206454989330c56217c580938f1d263c9474a9252903324cc315885f0f36326c11a85ff103124ce499915d193624cc94493951cc6326c4998963870a410a499d28918ca00c451392530a321e6c94490e31266))) (q (ReplayFast.packedGroup 6 0x3a411e88ef0a5602ac1fb8757052231841cc81850b4204d445c88a101a20dc41b68aff159a2b6c54b867902ce30e21fbc0ab0a5605842e184bd017e00a443888a301a20dc47858acc87eb040405e400991e60c041e08335136e20ac0b0802919ce002429580ab173626dc1e0882b14b612f411e88ef0602227c45188b510e20a44630839907ee168409a400991e60c041e08335136e20ac0b08a5b097a00a467380e9047a24140048371018228c45788669126100261808905136e296c0c8871f11e60f0419a882b02c212f41e1802919ce0714074823d11de0c7c0048af114423c4c1488c611cca3b541cc8aeb015219c4337886d10de22ec45188e307ea0be684b80d0801326dc1e0882b02c2296c25e8029047a23bc1808921122e21c444688bb1146238c00490010b9a0be21e1c1c511e603a465b8b02838b03a411e88ef11e626dc1e0882306020c7c1c887cb14b620ac6fe8f770e8a12f43ac83c30a4a27c42e981c519ce0cd40148871111a228c471800906e20db48db8af110422a5a0e2c9f111de26dc1e087cb1bfa3ddc4158a5b097a08f42e9802b111a238c38b85a1119a0c044828055038927c61e18525136e0f044158a5b097a3ddc11e88f3063e27c44fa802b148e08d41b780071c0218ac5eb4a4793e227d44db8a5b0eb20f044158f771bfa23bc52c49f187220c7c41189b701d21f2c52d87450eb20f0c8db8af1242a208633c8852878726dc11e80e914ba27e43e58acd0786236c45a8c5110420f044158a5b11de23cc1808055148e27c419a4a5d904226dc3e58a5b0eb23ddc1e08dfd105623bc4fa805514b3291c0ac911b0e2e070c84588de948f00ac4db8a5b0eb20f0441584bd1eee37f411e88ef060221c4446859f11762334471890503ee1c5c05781c325390be64db8c51078220ac52d88ef060214ac0628905026a061417c49f5936e0f044158a5b097a3ddc6fe823d11de23cc1808ce7066a0dc4014816110e2223445d88a311c600244f8c52b018a241417c83f587ea0fdc52392c685f349f490682f9148d20864db83c101d21f2c4158a5b097a3ddc6fe823d11de23cc180859b212e174c75c89dd142a21c444688891146238c02a867519ce0cd41b880088ceb26dc1e0882b0ba6296c25e823d11de0c04410867493a3288c93e471787820c041ca911b0582288a33ac59f1209162e4db8a5b0a4a1d5c1e08cc91056170c25e862b047a23cc1808b9917020cc47008bd7017e4c34756854d1196162c33a8005140a27c40fb4675897a08f447783c1060219d441089048ceb19d43ab871692a728c44fc8b268e2f23bc75687250e2d20862d08ec90386446a38bce730731167e14c9193038914b62c48b8685f301dc09a40e991de26dc1808b2b07de328c3a2927d241a098c2cf82f90d16064429687a701d22b1c05d8665163e2b02074c301136e328c595874511de0fbc93e82630b3e0be434581910a5a23cc4e5920d02b212f4630823d063e0e44074859b0e2e27445eb862b26f103a64db8ca316561d1447783ef24fa098c2cf82f90d1606443d3920d0e2e1a2c4798301063e0e440748b2317951c5e2cf871722b514b647989b707820c0429290911942425c29680bb0f4f19fc4ec452d91e626dc1e0882301d22b442968dd485f3167c3e589b7194623bc1f7920d02b22cac25e87450602318411e88f310461e9c5cc8b81111a07944c587670e3e064478488210a4a02ec7f182f8904326dc595859f0f960c0447783ef18c2328c25e823d241a056447987a7173222344c58767170249f439288cd038607dc11a805b12a6178e4db8ca311de0fbc9068159165612f41808003120a18ac2d085e28f4f167c18f836506ce1e9c4108a891a962a3c2c88d989043167c3d3836926ba29cc53c85771b2d1e9e1b488f3136e0f0418090910f4e20849968a7710b23762410c52d013a2b7a3d3c367063e352c5478a8d0b2e2e1a2cfc9b7194623bc1f7920d02b22cac25e927d0602318411e88f307821e9c01480a9111a222444288cd11c6228445a89f514b22cb42cf8ce706d20344410852b026a01dc52389048b3f070c2cf81f694b32b2c65087748b3f328c0ac831f072208d49708de9144601dc3d081350b3e21324fac9b71656328c25e88ef07de48340ac830118c208f41e088f324fa1e9c05f85c31b3d1e9e198833506ce0da401581c30eea223459687a6847b23cc4db83c1060227d45248a5914ca2cac651823d0e8a170c5308b2d1bd2295452e8d9f0cf202fc198833506ce07948138a3c847b27d45248a5914ca23cc4db83c110460c045958ca30e8a170c5978a3d0e2e367c05f833106ca0da411e8a39167b164459d4b2f87de01d4039807100a6013c02889cb06ce29545c081e51d0a3c247c88fe31cad296647983c10602296405f836b06612c8e3328b1f8b42241252cc9f5149226dc1e0882b0b86282e2ba854c93eb26dc6af852511e6175c2e68a51149a27d453280bb1416032c507cc651471282e29280bb00ea01cc0388053009e01441e0830106620cd41b28a0f1472165c6b48e7b03e2282a507c36d14172f4c51e49f58b9a358451c8a4d0bae019c52841c58d1a07124f8c36d07820c0419880bf1f863bfc5058cbd046a0c7c73b8a1514422cbc50e843f0b0e20d465149ed861a287c7688e9a939310c4030854e932b) (q (ReplayFast.packedGroup 6 0xdb453483cb22c634da1b6c249046a05640ea81670dea200475086b30d52215c0038311940229120b3c24914820564028807500a601cc027807100aa3e4411a8e7b09c629a40b381d5042109261868158838705640e1815904920db4532424986de070e1868a4082b309240ac8a6500a2014c038807300ea013c0e1415980aa0144029807100e601d402782491cf605640f28f9106220f0c3778a611a6629a44b58d3314d244ec1ce8a408787014403a805300e6013c0388f910132026c79b88d311aa259c4cc90b114d234cc530826f0e8e1f52188c36510ee0dcc51c424988a2056412486771c9e1e5c3dd810317ba3caa0f7c67703dd09260f282350622298437c86770de6026404a86d90daa085c3cb824923e63f620acc05100ea014c039804f00e201547c8815914820f0c532841f14d2138c2478a5489c70dbc0f886f10f32309c79b448f878629940ac8a4106de285c53086f5191a10fc5248ee114a2358451c8f9f08d31eec7d2441f82b229041e18a6507ef2c24530816786de014403a805300e6013c0388fb102cd0f0e1e18a691a66298402a81591482014403a805300e6013c0388f91073226644548fe514aa1bdc6468d33046a10fc03f43c380aa0564520805100ea014c039804f00e23e44122839c86db0db4507439d87960d9c17cd09b1a6d091603a807300e2014c027874512d619dc7aa415982b229941228a3900aa44ec5308399133e21f41b982f91a6d0e66028807500a601cc02780711f221f2c137809901361f5c7ec87450e8e1b7c7ac8a54848b05645be8a6482b305641ba880a82b30dd40ac41c3948639ea0acc80510121b7c3788a55225a0df4881405580aa29941ba8a1702b1015602a824514d219fc04c807500e601c4029804f013601440e1913b14c20e741cc8e7b0eb21f6c4cb89b7134649e452243998386091411a913b07310e76122913b14c208d43778a5507332df439c41c3848a070c11a850114c20e741cc86ef14aa123c234439d86ca0dcc40e859714710e66122850114c20154534867f078634dc1d183b507760fb45228de1061a16ea122c05514d2026403a807300e2014c027809b00a20914530839d1cf61d6437787db00aa29a4520824514c20144029807100e601d4027839d1cf61bbc3ac8398873b09145308a4100aa29a411a8099012e0f2c1b3840b07861bcc188ca650bfe01fa122c311048a3c1c52a42459482015453481c31c9a085c12283cb10f2243c1b38d36848b07c404c809506ce0912188ca410cfe08d403a807300e2014c027805113620c4473d8211042a0744157839d13b229821cec05514d2070c33f809901361d6437786d70f2e1f541cccff913310c4611a89b103ca01545348a41038619fc04c8095012e0f2c1b3831114c22c242058a65121a242c46a88f501d209141978a45042e0bfc36b8dc10db224cc6de900686231dac3d340558732295433f81c30ee61ad402a8f330622361202ac23503860e6452a83f70e6219fc3b986b51a16290465589b11c4e1cf43a087b30f7e130402a8861002e29142f4861f1b120e7470643f787ee19fc3b986b51a1600cc20f85b687ef1dcc6858cab13622cfc738439983860fdc532839906ca0dcc40e859914710e661fb8a65073229843778099012e138c0198a4507860fbc20443c3838619fc04c8095121a243c46a899b0785138e0e1839914c21bbc345867f046a026404d8a411fa2234c43c88d511e6243c4cc89cb1a6e1f6c7ec8a45076a1d143cb911f10821b5439d89eb22190fde1cc8a6106ea2c521e1cfd9178e09321cccd331486299219ac73d0fde1dc416482f68387070c1ba83348387070c19ac70314c90be61da8cce85470a8c5a3421990aa0a1a0fbc30d16990716081919683870144029807100e601d402786f902cf3b2c73d41618862153a0acc95714c1034691791f0815f3ca410c8c2f09c6111a055c27b076101de0379119180500262118552800b002405789b7078220ac479831f2386399400180ab0009002605789b7078220ac479823500120dac7004009936e296c1e0882b097a0024015823d0602167c48283ef136e0f04415800911de49f490681c30b4201da057c9b701d2296c1e0882b097a002414c802b038a08f4477830114620fbc93e920d038605644468871110a262c4a880af120a16847638077046a178a057c2990d1a1c943b34077801226dc52d8299078220ac25e823d005622344718889119621c445d88ef060207dc6649001015e04d403b818513a100167008301047a002401589b7078220ac52d84bd0b3e241414c888d11c618ac47788f3066214ac5eb80d10b42001450a858b200102ae00489b714b60a641e0882b097a00ac0e2823d11de23cc1808a6307de0dbc90683311c023c4c0b3852b0155034600489b714b60a641e0882b097a00ac11e8675170502ae2d08bd6801323cc18083c1066a00a467381c5047a23bc4db8a5b105612f40b080090d1602ac06888711e2622ec45183c306e2241439283930732061405482f902690f0e074823d038a26dc1e0882b14b612f44798301066a00a4004868b02c2034478987450786339c1b283ef06ce3f8c54b82cd15f1059e4db8a5b11de0c0448283ef0e4a49f2068c301136e23bc1f78c6081570024479830107820cd44db882b02c2296c3a283c319ce) (ReplayFast.packedGroup 6 0x28245d0914d19be28742b38a148497056c50680e71462092c50a836d0dc636cc1b2837706ea28145048ba11a7a28721b6c82302b628340738a3106da288412580e71462208c42e880902b6283418680e714621b7c3758a090af608241bd8ba1209a48f469d82251ca61572125c0e71046056c506839901ce28c46d9824b14410e66518836d86ca0ddc1ba8a0514122e8442e424b82b628340738a311012202c36f8565221e10fc5c6854e82b7039c518803b007a0dac6d98a2102b628741b68a2d10ae28d41258a29180a1e8c4b989b7000a328c508880b101221242e183150aca1bac1f68a09226228146b08b0d14290db60738b191461092e0738a3106d6216c0738a311b6628843b58679101620242b286df0dd63edc35b8a0903fa1454219916f0202387c2c2801682b7039c315886114620dac6d98a2102b62854125870d06da28a462b8fb7087203721b6c0e71462377c6f18f791409092e0738a311d5e28220adc0e7149628c2073c03b006e056451080e702b628b43708c2d12f623641258bd31411056e0738159144234cc42c803b006e00f40ad8c2f12f623641258581167628220adc6df0dca480450440e782b22884506836d145a216450e80e70f4628a435f83991422339450c858102b50e6618786bf1f52200c34283991432183c42583ed02022faa1ccc0bb18e2052404285ed1e0644da073cd33146a199435f803b007a1b2c4b98ced1092211c00583ed0c1a183c50c80bb2452039c514436d82b22884317879d146a00cc6768a1082b332245e98399141a282435f803b007a0d9c1b68a2d0e122edc003800b02b2301451487bd1f6e3a144d886790e82105c35c4159941a28d435f8973136e05621b6c03b006e00f43ce86e906d90e666448a0d17a6282401d8037007a34cc516879d0dd20d9c1b6c6c916c23402008c20900221af21a2cf73040e2d22188c36b14190be605d858910aa26e2126c24b141101561868054848b19f433d846a847b1be433b8451184611d4276917e827f04fc05e41c3861a08a48c7837b23123d6c790834282730a0c13d81430272125c0374195811a24ca0b3cad91a662b6a07dc75915bd009e0278027006e221a029c57d1025013e07d804f147a014c5e88a6481f7013c51e805307062992077c45101f5026e2ba8b6681330f7c2a88441087239545ea40978e2608241a0880119024ed203ac13d00dd014e029807510150256152894c80eb159404c80751482014c0278a3d012a025c0b38a390ad629247628e1f002e08940ca8a45062a0fe41b180ef0136243448588ad136e043405f803514d2328c2e190248137290469b809b076a29a495f8fc6832b026403a8a4100a60edc69b8301121a242c47a823d06623fb453441678132013c51e80fd08f63b3c3068621002e2ff49b14099809e28f452880990aca15b478c8a3880eb01d404cc053101502461bd8713191d01d6186804f147a0dec0298095012e159403a8a390ada15ac5288a491c3e3b1400b8c69230208941f6893d01de0e8c48688ad021a02fc2a68fc7068a449c1a140758aca013c51e837b17420652029c3771472014c1b2804f1dbe28f2039ce5101b901c6389865c80ab038c66d820522e5014e1b2804f147a0ddc1b58a3917422902028cf3901b9013e0488a6506ea0244532807100e6014403a804f00a601547578e56812302645288055012229a4699823502ce295403f858d11262f14526860f1e8d059e038807300a201d4027805300aa395c0488a691a6629843ce86e91fb2266468a88d5046a1a2c6168217074229041b38fd081330244534809917ea290204cc593012229a442a823516ca206c1b289df00aa26e4028805300e201cc03a804f1cf6395c6998a610dd20c7c0f883c3003208640c98eb708dd0246048816714c201c4039805100ea013c02980551cae18bc6ab8a54812302441bf8a40812316040b38a6103862954387807100e6014403a804f00a6015472b86e90122079404c899f10fa270c1b2809b879634da04cca610132026c3ed87d90e8a3d2c137409182ce29840e18a550e1e01c4039805100ea013c02980551cae1ba404c809b048a23544cc8090848b3cdc1b2881c838701c4039805100ea013c02980551cae1ba404c809b03e21d645ff8fdd0fb5059e0b3836506e6070a0b3c1671482015411a82451a6e0e8c1da83bb07da2914124c30f199e415c0e88233011e0b44499424582ce290448690bd11aa22b45208099012a025c79b824d03ca085c186837f17120d1407780bf021a070e6228a3882cf01c4039805100ea013c02980551cae08d418f8367079634dc48688d502ce39ec3728fd082cf0f2c1b38d37121626dc411805502b3328c2e188e11f7e02ec9c6405580ea01cc0388053009e014402a8f9102b20bfc0e182491482059c53282f91a6629a41e5839d1a6e091448681e51c350be602a816714ca092452081591002014403a805300e6013c0388f91046a298413791c505f229540ea86f71d421acc1888a6900621aa452688551af62942188c05504922904028807500a601cc02780711f221d241ce42f982ce299402a8a61049229040e1815910020e644cf887d1a6e0edc1884167849208d40b38a610de6490a0b3c2491482070c0b3836d07ee3c24534874507960be21b6c2491482070c0ac82ff03ca)))) (q (q (ReplayFast.packedGroup 6 0x1c463888a9f26ba29d44468add070645749b58ac11d262b42388c71107122eba446c12117a634cc03f83df1f7d04865e98d33024201fa444cdd9111a2b746998888911b376444487091cd64a7c53a8a9f111a2384568488d8e12205c4028e931afe2b02445c19b20b1222674a807e910f05dc1f08342843b125c5ce821c910b3d5c6d08b970dfe1ee49d64883a75e335243cc91f092d21de2c4885918251c164cc8d150e0913a606e810120c511ce1fc8f8287170e2c821843b08e6307201dc58d1a7e00ec8104121a2ba34cc5b284e9024201321a2c713068921ce3898ea7068b026c5f2834490e307ec932486f861a3a1a436c0850a9921ae41992d513ad1f4694290a28243048427447bd8d024782377cae70c1a183c67b8ada8c6718cc3778a068c672a543728af6851f01a497182a713cd048e9528122828b038c1be8579028908e6386837b191d058e3858f7280031b9c00081598f3a49ec42340018dce1e744358ce90002260c4bf89bd132e201c41387d10c660562000c6e70f7a2e940c68497173a11ac49484b50f3a370c9248001137626f468a899b197220243e981c704720872000c829104e058c14784af0b3a0e8c000848a90d71b9c3de879d1256211c247818d1fc51ef6336879d1c562fdc16087bd25c90226137808890d319ec33e804290cf1e5c867928883b30c540ec801681cf08241bd80e720a5218e610903b22bd04ee431813b19e2127c3428fa1226e09ec94182b11df1218e09d8021028e09d6045831503b30fec22a419f8322209a09dc14702763a2c18e83fb200504ee0ec831d0342067c2d9813b1f41076618e808d25d206842d98fa1094601ac0a383b30cd607648f18e13033e15442a48275067a0d8213ac58f12e902260448afe8277051c1d69003093209d409d806e8d7310e435c91e290730a0c901482181ba07fc102837d254a418a406c7570eaa0e623ded287132d1e9e27183988f3325cc4db8d1100f21dc624783988ecf2a443178a8e809f013c4a94037806e013c83e4241806e013c1204739809e00dc8114725809e00dc7a044e5809e00dc2724717809e00dc5d646f7806e013c49346dd809e20e236cc04f006e445236bc037009e4db2012c04f006e009236ac037009e40c2346c037009e313a33ac037009e3a020aac037009e055215bc037009e0ada172c037009e0b92334c037009e380a32fc04f006e43a230cc037009e220a2f1c037009e26ba2eac04f006e1862269c037009e134a2ddc04f006e4d0a2dbc04f006e303214bc04f006e0a5a0aec04f006e05722d0c037009e41b22cfc037009e439a2ccc0371d9100be01b804f005d165e0278fee8b1700dc7a84583806e3b1a2b0c04f0ba9154e01b8dc4884b00dc027842489ff00dc27f400f806e003a295c03710cd13b601b886a89c700dc43144b5806e013c5924497806e013c6b7448f809e00dc448446b806e013c4394465806e013c445407d806e013c03e441f809e21c21fbc04f1119016e027805a8787013c44443a3809e21a21ccc04f11090de665890d086db1c6423a43498d021a0c07f43118de6092e3758af682c34ed4021834282b312d4281403ba76a163c0718160806f00ec50e83110ae6387c01b8a2508a236845cb8ec50c1a005c11888470f2e1b745338504807700ec518824b14120dd40ac8f7f14090c5e5e18d08849700dc512870704520c445cb845104962e3a188c03b146228540ac8d171409092e679850482b300dc5128159007a28220acc24b007628c40ac86f1144200dc0778a24849700ec51881590dbe1bcc516824b046a00dc5128a05009a3dfc50e851508a215ec23e424d8f7645da125c03b06ea28c20acc03b146200dc512815906f22d0c502415980762024518403d8e0e26ca01dc581006e289422889fb2346157a01cc7971f4900de01e8039006e056451086e51212282201bc03d007200dc3328ed3144100de01d8037267625ec46c81591442092c1268bd30079092e01e8a0d00720d220acc159007b00f451841118c423b3a01ec03d0b0604441258db314423b3c306831082b70e0418b4111807a160c0888f1914110446088837502b5044601e856502220db450e8567142a350c21f84491f4e11aa1b6c03d0aca044479a83118072378c4238a290f2e1e7451685150e16402a088ca210dc6159401e8db306ca092c50e8d3d142a3ad46a18449089a037474d81a10221092e1b280fd0072161412581b50c46049c32f84650ac1092e07e801702222ef48d841118102287c188403d940a00f40888a0882b71bac406411186f23aba01eca05007600f40888a0d06e236cc6548a210aca15b42b58a1d142a1c4c04d8ec51f9a327c887843f161a387c8a589c9146a28a4400867d0b86005c1038c0502021af44b991b30f0226dc1fc92f08223341c2b58a15012228841bb8db281cf1dfc70a403981ce28c401c8a090dd6056c506824b146a0db45108399101100e61b68a2102b628341258a3504124b441ec8a110072287442b8efd145900e60ad8a0d06da28841258a3504124b441d08a0507b228441da90c9017e039c1cc8a31006e00e42b68111115a243466943a1a1920dec18b8043073b19ec68e439994620d941bb8375140a28245d083172192010c430867b18b50db61258a3502b628340738a311b660d941bb8375140a) (q (ReplayFast.packedGroup 6 0x457c5bc93171f7a11146628fab1fb603442a7897308464c523bfc4f507161bf41a9d15d009a0d4a3aec5a107310d4e2bb8b9306a62f623adc4db091e4d2227ac4f50aee204c27a838b0e7f01341a7cc0b1b423494381834e8d5f119446245fda586021227ad15d153208f45798afb09ea00ec77a86af0bfa4352357cafb1b1a2c1417686e11dea34544cc8a571dba01e46e587d9091e1d6c7f045fd8b1a3bd422292ce89eb13d42fe885f177517f611e86af247e17f409d8fa914021a14388c1491a322f9c00b46afa4b213d611e8ef522ba13d43c58c9506fe251a27ad15d266e10c42f293a5164231b491f438ba6ba39d41c585ff062a13d22ffd23f10b2483a27ac3850b223acc58d80fd1d3613d41af838d834202021c5c3850b2208f418680e3146e27fc0ff87c507160e321c1c6af159d08f63878ed30b0208f442f8383087e443c2a791af0cf619f49668b78870708f43878baf070601fa05cc0b9017508f63878baf176e2ba404e837f15062ab42ff8acf047a108c0f7938d20f639220f7c70f03de03aa11ec5ff0b021c3c5db8ae9047a4e0405d922f20f6211a2ffc5810e1e17fc64f8fa7245e36a2357c03f22e2002a327d0c920c519262958ebe83a3074411945fd84de251a20bc67b082e1ad229fc77f2689135e46e84b4895f05ac0cb448b818a03343d3442783d60cba1f2cda108a2189c32441518c022d242f7914502a2273a1c3c43f048a35e2153c601169217bc13c842684bf1c64288847e84bb012c1c38f110c9d08664528496836f21e4223418984ba0a9c12f416981fa165438c8e2524a22c5c0da844d002d059e38c81b6807700ec56884af07ca29d40b38169001600ec5688bd315161a9c5698a1306e638ac56b821903110f963e5816702d200ec5688bd30d4e2b4c5098e2b15ae086456e862f0a7e2df456a418995ba0eec1714167876a05a45e986a702ce0f94245818920ae0ab4535416782d2284c005803b15a22f4c54586a715a620140b38d3310aa39b41768a7506e61014486890f11ea266c4e58a9f0bfa2b5c1378df6891705a41fe83b5001600ec5688bd30d4e0f9490f830d06fe0624866818b055a27fc535802117121284527848b10b22fca245c6a715a62b745e98a8b15b21e546dd87590e7e09bc8c6418986fe2b740b48a1300762b445e98a8b0d4e2b4c63d818915b20b8c1b98a7501c6122a0c4c37f10b2140443b86af12d105a601d8ad111c22f4c545818915ba1a9c5698169153e4e3c56c42e38eb20bb484e416986fe1a9c01d8ad105c62b4c0c48add02d2162440d885915b218bc56a83d78cfe49e20b4c6a717a600ec56882e3061e062456e8a8b15a605a41da83d709ae27fc343828313b615f43cb881b103a216436f92fd15b1135e3538bd305c600ec568816907ae062456e8ad309164184529867f15aa18bc257c8e115b1122e01d8ad117a61abc42c81a682d30c3c1a18341219a4c040ca873502d2007400f804285c70b8c54f830f0d4e2b4c56b8189273e2b7401d8ad117a62a2c3888ad50a022b641378dbb1b96265c1bf8d2885c70624353939f15ae2b7401d8ad117a62a2c56982e315b2122c7cd932089172f4c54586a715a61b942808ad485c71a9c569818915ba0e445e98a8b13c236ec3cd8fe5194e25945a8896716d226f44cb8b710d2e359c6fe92e51e4612bc1e982e309ae0e6446d892304d200342454189872200ec568880502ce00cc00c875c807718ac5e9803b00161e7c003403b900a00ec0b38add0d4e2b4c0c48ac117a62a2c3cf8a9f03e20d9c1e5888b15ae4e7c3338cc9137622a447a8d7f0d3a352419b488b80762b640c48ac10c561f9e2c683151c7a255c7208fab089a4c5c080862901160fec445479f900a00ec0b38189158218ac4d4471197a62a2c3538c7f15a500ee3538ad300762b743178ad50f960624560862b197d15a63cf84b488b72f4c003403b97a60624560803b08b60e440198a9f0ad20134388875d0c7e13fa3aec7cb17a62a2c3538ad315ae09bc0f447118f960624560862b17a62a2c3538ad30c1a280498b8c0b0d0e2b5456b826f0e8e3fd22b4c189158218ac2c881ba89ff307c56a403b97a62a2c1b9836714ea00ec54f445b801613fc509800b17a62a2c17686a715a6116c70e8a9e88b706248a78ac0831318ac292818915ba1d7453a8569271a2f4c545871106e628fc54f800b06fe116c7cb83c688b70dfc5e98a8b0d4e2b4c56a86e508b64b2c56b475d8d4e2b4c632838518c62b54317871515b106260c48033001620140b3891b09ff3bf456a4189900a059c3538bd31b762b4c292862b1516278454f889314ea1f9c0c48b8515a90626176879d0dae3fd4455890b12e6265c3ae8bf11d2e3d1410d87d903120f2427f48939a6620140b38bd315161a9c5698c65070a2b543ce80070a7e07a45f68ad6912315dc81a8a330c0d22262c08bce8e23032c1b483cb20e624e447a85390ffa0cc2353c09d0e22222402686a7111b216403f870f0b1a10fc23f865520691a9e44885ff11222224446885f0e121c4456a8893000e002c18a927515ae3f8c1f688a30cfa1a9c7b989b120791a9e33d867d0f1a1a9c06d813d0aa201741d648a3911a222442f87091de1224e444888d10be1c244028d7f18912246444888d10be1c2453a8ad115ba2b0474990bb153d) (ReplayFast.packedGroup 6 0xe0c00583ff0b8649d4651817115ea26f43a4899b0f221f5c36f8f6d09fa10fc8b0847e87ff3efc0d3438381d24f1217cc5890bca4cdc35c8be3184a0522175c8e115950a2e03c8edd091d069e00c8823034e1a2c47086ce834f00645628593034d0926341868100864ac211ec2eb208d06d614083c4824f005c3108172819f06d407c81268033149400c8593019e069e5c38c3f00fd033e00c88e1019e002c0d38117242600620d3c0190a4a208c2c981a7019e002c369881321e9069e5e781a6819f006447080190b2630fc2928b851046149400c8065007e00ec2e6862b21ea328c4dd88f5019e03b453f8aef152a07c43e340cf994626f44cd876705da303c7198aeb25160fcc1f886e9244e3b7424787d90ebe3f82032c593179e23840d3401980ca208c00c82f9007608f41bf824905160c7c30785d71096211c16380790f2e0e0c4ad863b1cde0ffc24b90971142033a1c1c60f0a32175c4db88ff16ae209c0cf85a90cc61d147cc4249a2761c246248565063e175c3078d1b0016212c163807907da09241da9097137e033c4af889f1cde123a124c31524ae0922067c519137626d44df893911da257c29c85ab1a423ac405480ce847b00642eb82f90076183c68d851907061044345842f194626ec4da8847127223b416380790b5216ac26f849708ca246445d81ef047a14f2217c60f1a36002c18a884718ae43aa208c38300320be401d860f00ca175c20889d515462a942178d1119762eac1d1860f1af61eb4357442f937e257c690937114dd104600c82f90076183c68d800b062a04c21c1c01905f200ec3078d1b00160c5403c813107061afc00c85d705f200ec307851900ca1f2c55184111a42256c4ac89b7199a167a208cc6514dd0e0e00c82f90076183c64186771eae019217cc0650a4a02ec01f913b08b6002a145c5651ab904c630785190bae208c65189bb136a211c49c88ed10960b1c03c85a90b5641941f684df025631d424784b52006245445b891300de07bc0a9853d026610442568305085e04c424640658a4a01941bf8bd11046069a032c8230d9a01944dd89390032149405d803b166e1464307828b183e4042145c82305f101965e9806505150be642f8ed8851700642eb88230a4a01fc65190f4847b1044256842e83df02a40ab8132832704d40c2c8b7096903463ad863c8033034400c852500fe208c42f8dd881a3006441188650032019641186cc8033149438a8581175e458400c81ef017627ec2288e9e8033160438a882316762a345d7837f15420e145ac8a7722c2205c292803b1bf6146401189bb127223d429e87c7084607940f8901918762b7a009c0b91cda02e442a859310360d9450d871b0e1e1b7c00982f9007618ac6998bf5185200646cd826f00ca2a545428a93151e2a44536874702b2045c00588af15123aac06586e106060c1406886971c5626041f883f31a2a087465c40d18e8e056424484830a56247449684470a062cca032c59301722fd450d871b0e1e215440d801305f234cc0688aef15ee2aa40c2800b032601943a2846e830b34cc5fa80d11552164c0098af70eea006457e8a1b0e1e2bbc1378d9b10aa206c1b28c290dbe0be401d8391270622bc3a28acb1a1e1464065896512de2dfc5b488bd11f64c4c79487290e560c1419c8fff091213b446f40d19a660064137859317ea286c38d870f0026034457a8aed154e4b7c7fa8745270500662c98bf514361c6c42a801305f2006459c819281a321542c9881b06ca30a45fa8a1b0e361c3c36f801305f200ec3158d330e3e1e6c6cd818501a20c0c182830100164e0c3a2823d0c962bac3e9815919d226644cb86171a2a25fc01286c308261ca211ec79b1fca25944b38b69132e1a5c5b884870912120c29584ed125a237c281828b0fa906163cd871f1eba2a8c1f781e881a31e6c2c98a1b0e1e004c06891c515d503463cd88550b26206c1b28c2914361c6c36f801305f200ec69980d11032164c50d870f00261c7c6cd879b0dbe0be49c188af0e8a3d9444e8cfc81a31d1c7f28d7312ca147c2908b7f16d230c479487a50c9102e605c81850a0203445418c650309034657480b901a2061489d8aad159e0e0c01d938d20f6493a0c2c0b911c2034405d8ae920f64e34567803b0a321dfc0c2907926ba2a0a0c2ca990efe0c7c06880bb15d241ec9c68acf0076146411e8af315f61994907818524de378c5418b01070a2fb20c2c23d15e61dfc0f88afb0dca034405d8ae920f64e34567803b0a3227f431b893512762dfc4768b5117c2212c2d5881f030a10a4012477f8b0202e438a8c49155918de05c871501a24d5c9e140b981a2160405c8ae90c6e02ec52b40b98b0230fc05c46e18dc2199448288bd12e623c41708c2d1f1601e400a821c817303445c280d1034e2ab411e8af325222c146a38a99159e02e401d85190c5627f457d8ef50436259c48b92111bfe322c214848b0dad086e3328973132e0b8410d88470c2e123c6e582ed12564da2357c079058e12d22ffc221107113d6830891087171abc0d840d189ea03444708ae881a31dfc57d85770c5613d459d838b0e2a34c462485ff01a247a418a85770e2a312459d804d0fce2d2c71e8c6d1f56151c0808e0881a308f457985770c5613d459d871518924a443bf8afb15321b941c5860d20f6))) (q (ReplayFast.packedGroup 6 0x1f4e4118013006634cc5e9803f00761f4c1378d7b0f4d1f4e2c0811b007e28047d48685262e0404720844d0fa6022c1fd814320b11f4e41180130c511f0e76e86ae8f4f2b9456f8aa10f4e2b8a08dc70317a6046a3d3d1c515191e7e014802b066d1e566998f468eff002c55e46b3971a026234bc68102020d8a279cb490d2d11063a0873d09e624ca04cc5510132110435993468da71a1c863409f862a28045a686830d0219ac080918706c500ee3698a75013e2b4401d8d3515b51b4e01d8adb0efe2a2c1ba87950da620223cac03b15b61dfc5458375013e3b8c568478987b24b423bfc09f1e991de61868e551bce4e623bbc37d061a39546f38e7e8c5b0eec316884a8d572e34355923a8d9315d47b8464f8cfa19dc43492a506fa193a362c0e3245919be4e988330cdd1a8e420866f989a09ec5a4452d860a13b2257c6c50d9219bc223423fa1422ef20a8c60302a1027e01d823f013e2b6c68b8ecf14e9126e28a857b02e511fe0818562847f1dfc56a8ac100762b6c23f8ad90dce14b411f84af0bf23bf455882a590823bec8a2423f95a62b64152849b0ef608fa24dc2a515a62b6411f911900762b6c2c3877913ae1a5c24d91e515151a5e79c8696893700ec56d849b10e21e5224dc7c302ea03941d3849a854b2b642c3878b0bf201441528c030f1d0a9615882a50d46284c5d246a3933a0eaa296c77f15aa00ec56d847f15b22b0429687450d461e243bb8add00022b5a351c4ad158114b6256843f15aa161c01d83830a5a1e7c35d88010cfa19ec35192cd0dae418a3cfc03b15b6082c3cad133153d14b61c18a8b087e3dcc885820b15ae3f3454f8b3515b90e0e389838288ff2b042c385150a5a2b4c385843f08fe1e543698a8b161a012c88c85010f023dca3cac09f1bae12ba296c09f1582375c56e852d00762b6c3bf8db315a91dfe560809f1b411b5e06b8085071d193679c886c8383070410e44ff850219e45a2427d86fa2fec39a9098813f183404f8ad91a3633a44238ab115ae1e7418a8b4d15a905563f7864d0fe1027e30686d702aa330c04f831504fa00ec56d91b306c62a2c118877e84fb055436f86211986027c643803b15b615642ab81830f2a310413e8ad315aa04043758a8b0a2a10cc1b6415582aa12be56e852d0076202456d4183862a24cc25783b282ab060c0aa8be9153d05560c18155193a2ac20c1c60d0dae2b64661809f0c1a0c5427f836303060a04513884689ff08c427f479580762b6c37886e31516252456a449b953e0554558449380d611042a880611f2602dc1d641398a2a1c2c3f64075850209ec09c80170926126c03a46d380762b6c37586f115aa1ae456946cd8ec60e8a21ac43510d918d619f854c8a5b14b431a803b15b60ddc3668a748a5b00ec56d852d06ea2a2a296c6350da62b4c104803b15b62b443ca8ac10ace0d94186837714ea14b466e90848da718d41b2882300762b6c345879f0dbe1b8c7e48ad5061a1b4c166918f231208a480e819d06b244f479080170686448c63483e88f3f2b4401d8795158234f456d47958c6a00ec56d825d06ee29d212ec58f04ba474a31aca9f00760dac56d4197884620d20c9c713193d060e1d583b307ba065a0aac03b15b60e445098ced076e0dac68d8c010306101c0aa880a83070edc180890d121623d4477833107263e5416181870152055c0c9415580762b6c1c88a13180233b41db836b030618d40aa890b080a0af401b4155876e0c0447988ef06620e4c7ca8107058605523bfc6eb15a918d631a86d68e37239c17746d79a362ac2369c03b15b61bc43718a8b1daa2b52366c03b15b60d941ba8ba115151b2e18d8f6e8d731be433b8ef087c73e4c1f183b086b30d647ad44218df219dc2288103020210cc4d284208d4f19f493346978a92153421d80db00dd151604c8545171a1aea0f3c665185e079c10e465d885610a44b386d71bfe122a325c78d070d10be6518c37079630f44f783370ffa0c0c2d585a9108e055c26f842e870f163c1c3464986ca197498846378bbe0e8a2fdc57b0bf518be5de8a9c8bf7114437f8cf30b3f46ac962452d90d24752290cae10ada3d3453d451f8216004a280c70b087e161c28a84ad08fe081c02644ad8b0e4464586448d81be21a44f3446f831e2d4a22dd1451f0a3ecc68543a5874a2a42208c10b10460c7c20880070016212c1f68315034d10be65189b511da212c1f982c707961abc24b88b70b3216ac0f7842e834f16c42a681a70a9d10be83b830502651046085882316750e0e1038f72834f1334303816d16a905c62c48d97138e3a548b0888c821723840d381710706045c0058589063e3b147d483151c3e4c5c71e80170cb6390468c8f93204a30240854171834e4574208817103222cac4dd88a9063e238469c862f260d10460b88aeb0706303c4708af6870745740d34171834e16246cb81a7070614b408b800b24ea05c42c48b0c87ff0fcc7f142f9879626ec65188290516174c40641718a5a05c408b800b05f21a9c2c4831f0b8617ec88c8ca31092211c14489bb137a27041f983f10c1a185446a8d151336260c43e828b096a23741ff80ed16f23f6c7b843ff87fe2a4c2ad87490cda49242228fff0d950ffe1e5836718ba0bb459a922708161d7c75a8399035629f21c1c1a70a5a162457b8a9105da) (q (ReplayFast.packedGroup 6 0x257c54084b922622ef429b8a971556073c2c5417980160b1c860817913f20e641e6882b137e257c3ad863880eb002c5f08e6f15f2256c33f89b71946209c4158aab0e8a0ed403a8d0c830f4304163848e830716a42d7818721e506064058cdf06d62a8a0bcc3cf035a356a0b8c76306a63c044ad84ab0c71050e0058f4d20b904a6817924280bf017c8e9411b80162c1c57f8af10886338a085c00b160e2bfc5b58af081f730cc371852080eb1cf403a873a81a7034c05e40eb88d6264a074c6850f0a33e205dc1a1033a170429180bc817330845f3824f0d0a0522059c28107f237ca04bc54f068e10640eb810080cb0f54139930080bf473c26686c519b64534828912680a7144494740338452053433b827e80632a6c657877e8033280418a8019017a05240a1801707f20d741b191b305a224cc44d800b0c5215cc95e838e80330c540ee914906c5004e1ef883e8017014c074891b002600641bf89c70176017c005401980261c3c48d8389188e341404b8209017648240054013923602cc01980130076019400c8fc10171004e07d891b002603ac01889a880cb166c44480650b1a312438a891b016600cc6fa406586fe03ec0598ac914e62b14544800b1a6609bc56587471b96360403240fb92360dfc5e88d572461002e0098033001602e49c680190776235c4e0887d17a22ebc38a87ce81d300cc00987ea81c7200412440b381660dfc029c01317a6014a059cd570066002c00980b301c63b9467640e3802634cc2c08d5c8167004c56f803300160fbc0598bd3151a0dcc48d8f1515420edc0f8916505da2b9469986fd01722f6400c8ac28167004c53b935d0026014c0098a7716fa004c019800b016634cc3ba8efd15c102ce059801314ee02e400c8b3d158502ce0098a7701720064561838512c602cc36f801314ee1c546df877501f6046a059c9630b22004c019812901c628dc0cc912718bd0196019800b07de3d12029c0331405004e0098019021601940298a9d0166164c00980191046331c3e686ce80a70194029851e80cb004c00c810b0066002c5448065153a03a44858e8305d50196085801310460192085c8e122ba042c0b885890066002c0bc89e3103a0fbc424906b10961e5c30690ef16f2376c31884491b2640d434391190bee07fc13c904b0e7905e61bf810b82e2004c019800b25e64b8408589e306ca20645428aa307de0b8a085c0131046042c87a413b83a64932090c4d704d10356561809d9fee35ea02fcd33050901168758a2e807f134406a4033862a00fc019813b008a38f47d58710808b017c1c2837f006600c418a803f1006163451d80691392011433e8f71029216c41fc8862808b00fc019858d147601a402f838506fe04844ba854f008a05e438a8e5e808b00cc01880b900be00fc1bf83850b1a28ec034812112ea4e9418a88030a9a170c0cf89bd1306153c21181e103ba486c0df819105120274331813b072216cc1d5855b055246d41a7844524da01143cb82b5108e184c30884b511ba09a43958af515da2a4c3728d7c82f3017c01f858d024245848a483511cc21572090c05f06fe0e1401f858d006628ec03489c922c20c54401813b0d120524381900307f20d4402280bd1dd2151c407405f806600c401f89c70b1a207438a878b00be1f1203fc17907d500ce03f803f062a060440180330d0218fc009857702022de42af91671d7900ce03f80b900260604090803f062a200c0198d3322ba163410884f300d2060c34481bb1391060e1ed877b04f60acc3e882fa824301fc09080b883030c545ad921b007e45740c1803f062a01fc05c8151006634cc009803b034e09bc3d3860f0301069e0d38c7d042a01a47e9418180fe06020d3c6870d95060e18a81dd100506069b98795017103b618a8e3d1f52040203fc03f062a01fc076818310460d2c0c0885f1cea0e7c71e85771c823ea4609844d262e069c1fd8628873f15dc1cf434b8306208c03f80ed007600fc1a593710aee2cec1a7860f073f208c4238411135243aa1a9c9b71bd90d3e6cd819115be2b8c5708a8d0dca113a1a5c03f00fe1f9a12ac39f0179060e411807f007e1d84411807f007e1c2421f89c722c23c7c288889081db03b437e803f12c60d4a08dcaa115be431454640ed807e208c65f807f807e162403f811b0696060c8a78aef10262a3c17680ed007e2a8c59589bd133618fc576826f069e4b948b08f6c83071ae401f411b807e05c401f810b00fe16245518aeb10ee31249458aef0dbe4574547811b19fa1c149188aec823748c40c840ed8c7e064204ed15d007d01fe345803f0b12208c18a8e1f1402198c470809d22ba3b1403f865b0e7e18ca04ec03f0b12387c076915d1d8a0134022834f07f2147c87a905712f20b440c1407f8b12387c3458823100a1f2c3ac825522ba3b144cb865b009a0d3c3b3851f1b9643d49188088807f1f4c05c8019007e019454e811b0a3d00fe3e980b900fe2f4c00c8a8913ba00fc01d938d23d60f1c54e8367194626d44e088ed10fa10bc04e81e507522b2c7428ac4878f1f4c03f8bd3062a0f1c89d8c572461027600c8ac315124e3c1e58ac5013a48ca03fcbd30fa602e400c803f0faa15f43ec807f02361b3a3ecc01910b2424c609810b15391f5605c801923d6006408d8e888fa71f4c090c0330241) (ReplayFast.packedGroup 6 0xea0a5cef31b16052c2de464b8bde21042a8854d0c960d2c314464b9de6130496085bd268e39740b58da48c6717bc15246318d061a0406b45c98b1e300a20cca01013e1a0c1c286810b6605240ec436d9402157c08084191c760db402640d181a217220d6cde3017506a60d681a90ee117266bd81a68b5b469450040d1834e183c0c787530ea21d1c318884b0e421eac0d3860f03420fcc2d083990b9206b42d688ff12b60342318c18f0e421eac00587a90f2e1a2c13c86310efe069c30786270ea61d443a381a1025618cc1f683f317f6168424b80e90426239c1cc85c9035a0f240ab864b0b52252c4a788f510fa340c15d464b862a06842cc8a01037e0e1422a4633979a069a109c0e906ca0d9c10981ba8c6333940d346299a361dfa27ac37b061a21049688343110e07ec1028b4909e9189e0c781790e8e02e2312c9371a41038e3418681061a0df4952916d01c514060c7874902f1125624a8b1d0c95125628084ad0f02058a1f0c519205a425a071c67701c50b3637f830d092a0d7c1ad913d06ae067433b86811e42005c6c9834307f20b341f08783243d1256341822f04fd0f861bd8ed500660b34891806f0f260f840e14227844e125230fc57b1986187687e801685af287c16b8bbc8c37330c767402d805a19722d7c5af0f81181e1bd8994815f1b9405741838ffa060a1abc35106ad00063a4800080ab015412e457d8cf615f22cdc59b0c0d18262cd86288c0b166c30445bf8b36181200ec59b0039007e2cd801e894f166c25344a58b361292250c59b0941053e2cd814e807716fc01d45b98b7200ea2dec5bd007505260a4803a8bdb17b401d45f18be200ea2fac5f5007505060a0803a828f051c01d45ef8bde00ea2f9c5f300751806313803a8bff187c01d45f78c3a00ea2f5c61b007517a62f5803a8bcf17a401d45e58bce00ea2e0c5e50075127624e803a8b67189401d449f893e00ea24cc499007516be3419112815f003405745a58d3e1c920f4c79b03d10f961f28ea48a2701ac28940778b0e01da1acc70d251d02661ef809886af0d5c1ac448b8052122a073c70b01cd164e1be89ec83730f640dc416786fa059a2c8c02d0da916360368f028b13330c91c458186fa1de22bed3b50c9d0c6e18d85fe80e30dec0384577862a24ca291c5751dcd112e3dc844a8a43056c497451f8af631ba26bc6f926dd12e633e91508923180477d415186360542111c683044511c682a817888df3504098417f8cee05fa236d1c901d111ae956877e889f48ac05d4443a382069a217d155031d104661980b8878f2c3c09843c59cca06ea067c04b0b2a033c1c743a98f76084a1c7c22900960e7a0c4c04b0e0e06221c6d131071a0e3a1cbc36b072d0e7e0a6870722da06242369032872f0ddc5378f4d1cc90d861b5837714de03e41b2836106d60fec78242d38b8200ea0c4c229029a16940c487e91b99019e07e8ecf045a330c1129363071e0b4c16d880101ba106c3a1404586ee29bc0228ecf0c1a11c2022c067008a00ea033c37714de39940338f4c84271c0411491cd185620041094395955a0dac09f438f81fa0e041af43898176378c0c7438590021a0c118869686ff19ec33e810086f303f49b140d3a54a034a1a9c80910161b8c63c92988017002c7bd434f80161b5a1a6c00b0ce50d2e00586ee809f002c02742fb80163eba0dcc00b03710bae00592b485c7002c5ae42c380164172159c00b16810a1600593328507002c8fc427980163fc2137c00b242d09b60058442849f002c91142498016490210ac00b26110846005921483bb002c8fa40838016020a089c00b0225075e005838e839f002c42d41bb80162a5a0d3c00b15cd068600589f88333002c430418f80162bfa0bcc00b160505c6005885c827f002c583413180162b32074c00b155503660058a808177002c57c40b980162bc203fc00b0e3901d60058b0a80bb002c02e856520ba01d455e8f351a3501d60058acd00ba41742b28b0700ea002c573803b0c1e0e4442583ed062a2ef40988aaa80eb3acc3068c2110224dcc425828102920c741e2405d80162b9c58380750c1a183c01d805d0f2e1ed41bc92b480bb002c5738b07159a01d4307803b0c26184430685d713f202e44dd89b5138224e447e887d00ba2af495a83ef077601fc06c812b17ce17045df85bd017612649da8e47037e01bc0a980e9096a0ad43d782bd002e2be42028365020631ca074c8b70b1604d4054853881b3002c55e8395072e1ff41848307058614dc93f804f08522bc205dc5c1177e16f424c93b51c8e01bc06c8101027d01fe0058b07157a2b9c555800720723d34540405d82e201745a980e90176391c03f8bbf063a0eb202ec6870da636c4141831b092205041d8805d1e7d02ee5a980e91c8e01fc5df831d017505c6187846f031e391c07485c109324a8482880ba81d30504074814881772f9c5ba8bbf0176005a05cc00b15ce183c01d860d160e2b342eb89f91946235c4158aab0efe0f34187846f031e0d347238af1197616ec15a80b9002e43440a38cf1017501d60058acd0bae1c7c3e58d1b0efe4304423884b058e4dcc3cb83ed062a01d403e8187096a238c4c887b102f20164254826d03320ed4221933f177a225401d91170a3205c20ccc00b0bae27e44158d5b137626d44df81af1272))))) (q (q (q (ReplayFast.packedGroup 6 0x41e430782958bea0732133c0e9026203640d38267228a210441e85c31bde066483c870d0c1e1af435b84330cfa0dfc148c1490179099e0d3826720f2183430785f314022d6c2de867b0291099e2e185c503ba1c3435e86b7086e130433e81490075091e006813f01721d140bf820900161e24175423f86fe35c2119c2330262003405c8745070e163c21f85010332091409f901b10a620541084233801a02e4119856501de002c162423385fe003405c81a7031e08fc2e28d8501763f8c1f683ef22621dfc07e8a011f4e0d8c33d823305a205241d9423f801a08fc09f82ff0172069c0c787450792099c144829505320a443a68179048e3f8c6c280ba848f1ff43fd82ff031e0fb41f883f31d3644c407e8bbd06ca06ec1b180e9042e319c18183051f6202ec0058425126a234429b9303048d10965bf8b6917c230143978413009d0f263fe87fb05fe003405c818f095212c425d8537126a2da46c280bb00163f8c676872f07da1dfc13191450755099e09f80b9034e1d141e4813701d2099c3e58199083f25c4278877e84cf1da41338988826f069c1808305026e38ac0bc43c9827e0bfc05c81a703421d141f683ef07e20fcc898877f01fa2ef41b180e907921f2c0cc81dd107a0f6c8a28c67099a17cc35d860f0cee06b21e4c30506061ff43fd876900b6262495188db09c61684247893504d212145b4872e847f1ff400681a7031e068428087570eaa175c1e48391047e0c0c1828ca3137626fc49c895f2546430409b8e6f07e2109211fc0b9031e03a4077823f01750f2605c82eb0f2e3e94005405b80b626343b4439d827e35e4280439b82da003405c81a7027e166c28088c906bf002c6bd42319a3e0e7427441d38aa22e346bc41c78aca2c3416141858c1a0e22068c72f016b12042dc400f9dda0522006c00d001e03440c7868b0c4e09e43a98751034e1d1405a8185060a04da0b2cf4d06ce06ea09bc31f03423f8c42490c11802212c13381c701761eac0d4860f073222dc2b0839b019a0f2409b8165121506160c280e8838f21243d581c6839b17cc0374185801e1a2c13c8745031e1d443a980d1001a02d40c2413ba6022dd409d41c7a182300425a418585fe3f8c42585fd0175043e045813b032902d617f877f0d16063c1f68185021e03a486583d906fa41a45fd816d06820d0c866813b03a6160404580b5003e17ca087c3f307e20fb417f81a706060c1407e91311d360d8c0dd8365042e043c0f88105091e013c4408429008e2d0c6ca80ba830b0fcc1f883ed0a4a1ff417f877f0d16069c0d080d9058601940748305004e158425a810f8f522f7a013c3f307e241e4013860f0c22061409b402781960da40d783f307e241e465688b30c2224fc01383c9112d01961ec906917f61cd41a1834706f64332006c68b04f2003c3bf80d10a4a063c3a987510cce069c0d0874500ca02ec005800d0a3a071c1f683f107e60c540e680d90586043c07483d920d213d4866821984fa25a2087c1af04620da406588ab021e2f8410c80f2839b03f48988bbd1d360d8c0dd80e906ca085c37281f121f242b20e3c06506bd04ce7f1818e801b019405d800f031e1d4c7f181a7031e02ec0058de30c22184c333890512e622fc4c080a907e212d424b88dd123e04cc13481c7001a111c6024133896a244c3338b63198200342098ba9180a1b9410e40a99bca069a032c00f01a214940c78065025a069c28c8667039a171428c860f0ea61d4433381a10a7222fc4a583bd02ae107c45d8519117e252c2d483bd0e4202a4903813284931d7442340658d1609e4007877f0e8a019412483bf87da1062032d0cb061e4b0c40185f50be61a0403781490b1a019479086731e550926345862701a2063c3a98751034e03a4124890d073508c65d888f304610e6e07481a11092300413387970f5606a41cc8213264d099e86082658b422122124c1350ea61d440d0893911ea2d0c06c823181960da47488cfb002a0e6434a85830a7504d6292812d96860b0a007c68b01a2063c31382790ea61d4433381a70342155c68d860d0c1e184c308869f01d2115c1f7812d11ea092413384b504ca22fc333851d0a36003c02d841f125222ec66081350462261a007c51b0a3a199c1df8f67072607ac481800f130624a4660426791ea15841d1865b1ece07ac2c5424991ea199c3d588bf1e3a1474362412d81d2063c0d08901130204b41c9839b077e1d72096c0e90722069c0c781a104ca099c25a858b0ac20e8c06683bf049204ac09685bd05a6013c2f9840d094645ac22c8b4f04263faa1cdc39b0e5e04ac24082d28d8b068425a804f074607ac7b3469f831e0fbc1aa8697861a17f2339c6010b66005a331c5190b8a241c690465d81b200f40dd465b819a24e447a853d0d2a3d9a325c03d01b1155e0c78457060203a418383090aad17f630688032586155634085548aaf0fbc0d38d1b19da4304600860d0f56013c20692c30aab040479544f1860203a40d3883d1caa20ec67285f2846323941cd414f8336053a068c68b04f204c40c786270e8a0344319877f07de08c41aa445787de0d7e0c783559fc602ea118c5ef1082192c0ba864f0296152411885bd21b615e42b18f9308ae17f2118c4f10c021eec00b85790aae15543f282311f3a25241aa835f053a075a327c5b9254e) (q (ReplayFast.packedGroup 6 0x68c168c4451c41099615a813103421d1438581a305aa434a0d1cced0cda1d543ab81a3180a211c0d9c7570c2a185c03e848f11c620347ff83cf1a2203240d589bd137e223c4c185a70e5d068e28c89730f3218549df416d86c60b64165855d0ca619443f94153801a1d1414d8273054a04fc2e1818f0116040c0b681530c0a133405d813f031e002c175831504de0d8c1ae8217034620ac4dd8d15189630120d1c3b504da37c41bd81d10d75054e0be81a102a505b6081817d053600343a2813f031e0684168815382a606cc0b6880d03460fb413242d18dea19dc13982a50a7e1812139c5c30c5601b403486051d9e036413982c58af6387a139c06d027e04c40c78017056a11a405d800b0cda0bac18a826f04e60eac1da82ad20a2211c424882b01d20fcc4dd80cb06d2175449c88f51a2a0cc43fe84e10d864c0c29e429b85360032152c5e50bd201ba14dc5f9001a125413c4299828e17fc2de42678bee1962124c5e72195091e64e800c8487106c7dd423f8bce20ea11dc5131ca908ce06e834f261d062e420818b0aa1083669081a680a716a47c7863a804f0df48268592801b0034029830d01d1003600680271b0a02e20ecc0ef0585075618783d9219604ec29f816d0b7d014e013800d0172014c0e9cd870efd06e635b86b513621aa426688370b7e01a40b6820d03aa0ec209bc2d30b7a130c9ba405380a6000a06dcce50efd016e114900880a7003405c802700a60fb432b40539eea02e2013c05b0262009c00680b9034e063c0d087450176002c0e981370372076409f81710a021d5c3aa85d70e1a036c15a82f30fee1fbc02984fd05b60ed4423882b0c2226fc0d4837912be0b0c32040db834e04c4005818f017602e409b81d9027e08cc2eb884907da0c54898845501b20b0c39a90c901b508ce05c870d02fd014e38687f7182a1fbc16d82d5075e0eac0a0880100a5076610c819904a21c340bf81d90282052433d84170d6a0d6426685b883b31c342de82d30bea17cc20b84a322d601bc27382f525c504de09b818e83a702ec02d818f001a02e40d384570efe379418a8a01184a19ec1bf84e90292074c2de85b30ce609bc8dc41d3984a280433d8149062a0dfc05e800f067a074c717400f862a2804612800f16ea0764339844d1b5d08668a1883d03a717cc8a241c7842e27941b141b980160baa0bfc67d1b5504861608120826f02a405d405b831e016c0bf8137017505fe00686b90171016e02d813f001a02e40c781c701d206e40bf41c7838e1dfc00680b900b604fc3a281a7031e1ae405d8de50c65071e0c7800d0172016c09f81c702f2069c01387451f5a0fbc1db890b1fc623bc05d83930cee232437a87230d6a31dc427843909460d2a0e3c7cb0332406c0bf405b801a02e401381a7031e06843a285010e921d5c3aa805b0b8620942e385dd07ee23ac10c81c701d210fc0e941c7820a071c7b48369034e06bc0c7833111ee23e447989771162242c08a8f871c620aec205823b04861dfc1f68cb9083202ea10cc2190171016e280800d01721d1402d8219870e036209bc1131bc5016e280800d0172009c3a2805a81b706bc0d080e904da0da46ad8e6920ee184c30883f1018e1dc202dc6c91af202fc5c680e904da0da483b4027801a02e40c787450466036401380db026e016c0e386c907be2e341ce405b834e06bc3fe80b9034208641f783f107e61dfc0dc805b027e1d243ab823f12b626dc41585bb079e092211fc1af0eb6190210cc0b903bb3f8c68f80ba82ff1dfc1f78fe302fd04de00680b90b86036c09b802682ff1ae405d41379a3a2e3450540db8466009c06d800d0172001c3bf81d70d7208fc500405b8e8a12a425b84bd09621d5409f9145108217bc307863d1f1e16a2013c23301b2036c0dd8373034e06bc006818f02620b0c0bf80e9000e032c02d8027096e12f425d8c1680b70a6414d90c318220cda013c1370f96069c74983050ffa068402d85d9004d04de0d38e93027e0c143fe874502f207743a6874b0b86009e013813682ff003405c874502fe14040cc841f027d05fe00680b91a3e05fa0e6c6250a6d05fe0c780bb1fc6002c05d800d01720864105820304660b0c09880db034e1ff417f818f03421d141f683ef0efe073409f817102fe108c38586ad0d6a144433d8de520a2052409d41cda1962fec0b68d7b0399086600680b904660b0c06d81a70ffa063c3a28f090e1602ec09881a10e8a1af4211817f027e3f8c1f683ef04321dfa0bfc7570eaa175c13340db846603643fe800d0172069c0c781a10e8a091c28087570eaa1c3406d813105863a4c2eb80e902fe082405d86bd0846099e29b8bb11272256c4dd8e6f040f134c7f140db801a02e412385010e1a1d1413380db0412316435586bc81b7003405c82470a02099c411823305fe063c3a280e906060c140b181fd040e036c1f5806f119202ec7f183ed075a124c1cd800e81b706840a9880d09c6103406d813d07e9099e3bf8301047203a2123c00d01721d1409f824704ce1dfc18080e904120f7c968854522fa3952133d01b0332058c1038b490549091e006813f034e08cc06c81af0ffa0bfc05c81a10e8a04c4161824701d20c041b480cb0efe099c0f28207058a077442087cb076a451419b84a911f223cc43d890b2546430c02d42c58b86) (ReplayFast.packedGroup 6 0x5ec259406380c6156a0bdc45104461a0c4188cf4812b2e5c04a855c823f0ddc8ef411d8702062204ac60d096501fe2fc85870a9210c421d8fc71f9a01448a288410336099c07080d704e207fc1aa8095032a0abc15585090bee16e432c8243023e047423e817b00fd066e2a484310876066c7c981fe84ef05045f242718c62280204ac841012a15da133c9d30b9221ac8a3416f8a2a2e8c330816f0a9907fe8a2831d06aa401442041c78a9a066e7c9819b02ea0f6c4ba84f283373f4c1d3806909e5057e7c9809682a338ac0c7414f82422dc20a5c3ef1565004e19f801281cb052c2a6401390de0394009815f1066053a072c0131fa60394420876d02be00d40cc401390de004c01a81510bde2d242ba854f08624ed41a381ff02022e2c2ae80bd089a066c30441518026282a04bc03b1de616f2009c09700260394248806f2332099c2a3804d038e09c418685ef100605440f141c78aea071c03f8f8084e30a7444241c78aea11440e3829d0e0e0afa133c09701ca02620f1c3af2249026641f83791081025e072849100de15d42fc888301e2193421881ff276a0d042d78099032a387c7628017045609c40f1809710820aac16e8351138a15720cac277139e065400e40998bf21244037857504ce052a009c01301320662150c3932195052e327814b0a91099e13b89cf032a15dc992801d0a12099a0a8c543061a180c2f78151054202141a0841d0ab6157c8b38351003e34321d7c60f0d610a9e26284a6829f0a9c2f7860300330c342ba8e3d16423904080844d003202f40a7855c873b379405d439b886a01ba19fc4911ca9025e2ba8b97053a025a04cc77d07be4d1c04c86b3108201ac036833f1b710e4e41f837993e606621abc30d1b9a45b414e870706ad0dbe677818e86ab1e3c0378b490a9a05d4420434b8aea10fc36487130326026c25c8ef10f1a19ec7b98383259a01bc2ae851104be183412990b685fb0bf42fd80ba85ff0444137850685fb215c3d18515193a1dfc426860d0af6387c759817285ef10c43de42b1907620fc15885b90b7a2d7c7b142f3893a16e2178c70d255d0afe9b2855a836f01ec0c780bb0016378c336920b17520b8439492490c260afc20981b684b31c6412c42d590021a1c34284ca837b17340de42d182820b246d881488593127c342873a85531a0c46741938326061214fc5991d1a13b214dc7a10ad10a3e70385dd1ab103de39d849900dd010607b80410ab909e633b8c7684e701bc132c1410b79091e24c85b883b7050401d41c78aea03c48e784511b42013423b84c909d60bf20dfc2e719d106ce37486e7037506b62e08c6a83470c7c1b783c4830b1ae42ba86a70d921c4c778867b259a47f42ae408f8af6022a03dc00d00f611343108e2080f701ec313800d030a023a0bfc94302fd06160bc818f08a215ec05d818506fe33842ae41859fc60fbc500877e811f01ec313808f0cee469a047c07b0f8201ec313800d0af6157c1bf8a010efe0fbc047417fa1ae0d72068c20906f648f2047c07b031e189c7d2835481171c4c0bf855f06fe3774080407b801a076c24a8131011e002c3a2800d0116076c0d6818f027e1d5c0c28ecf01b21d5405d81b300f634540d180d105a23012068c1a1037e260c67680d0837f26f4269884881a316e4240866d01a21cbc47182bf07fe01f20d1c18f0116023c05d81db0e8a00340d6813f030a3b3c06c800b036601ec68a81a281a33ffc06841a3831e33b442488470efe0fb42708315038e301203dc7550eae19b40d089811376068c6888ced1092211c26a807b09ba20343bf85970e5e236c1318fff04d216f42bb8c05037e072c1da8973029223cc33d8ca124f203a20d9cecf01b206cc2bd8e1f0c3906ce09f85cd19da1d543ab866d03420ad46f186170c2a06cc0d18799091e301449c880d088a03242ad8565212908ee0a485bc83b7003413c8745011606b642b883a82db215c4218573006a15240ba816d00ee145422f91d082db00d40ba857310ae157c116823b1fb5054e37a867713ee4b6c8e59254811f17ec006408b801a1d14045808f10ae112c006808f10ae022c046818f017619b4005800d011e179c2fc81310a322d1c42b808b0b861d1430681db02a60a7c15482ff10a20fb41f783ab0efd023e006808b0a1a1d1413c808f035a190c0b6408f811e1ee433b86f5219e1fc414782f6835b022c006808d0ca605b60c780bb0cda002c09f87550eae09e4006808b0a1a135431581a10e8a125409881a302da211c42483f309aa15042ea416d8b860bac098870b09aa023c0b68519117e06b407382f70fe213dc23e8475009a10f4103c37d24c506b609f8ced01d2328c1828303108e21244de861707e2260c090804f09121cba046c08d0b0a03f424d41a39376081a045c00d01161914323860d0e8a330c31181ad168e0bc43f98797034506b60c7827908d206b20d1c247109a1dfa0b6c06d00d218120a9c8bf129616ac2d4812b0e4221441f683ef131e1dfa045c00d011609e41628ecf10ae126a045c00d0e8a054c04585fb10ae1f2409c408b801a15ec0458ecf10ae14540b94153853604c42e1800d031e1d1409f8273054a054c00b8469056a02ec00582eb062a09bc0b680fd01b2068c16a82c905e6156c222870b04ca19543f742f38ca619448ee41a38342))) (q (ReplayFast.packedGroup 6 0x53c035cd0b011e01ac4b68449089a36dc250412580b604920bdc5eb1d9d049605b817b024502de2bd8365023e03f40ad804b045a3b3c0928585089202dc1c6417b963246f2091d2892441043e0258122803f007493a801d021e05ec00f8e6482f7043c00e83151b0a05ec0e2cb19142e2a420bdccd915ed043e00e83151b0a004c016813b023e043c58c931c82c3358453d410f95fa043c57b413b862a44c41fc861a821f378c3068ecf01bf11c4405409f8bd628041bf855c80d721047d986b680231c4c864820926a205d49048be5002100ce1b286f90cee00cc73293111e661ddc035935e803f0c541b283d9005a0d0c1a0931101be04ec101810f02c2007c04f41118cf21dcc3898dd108b500b61ec9350803b004c00e817b02f200b40e280bb0f3a03ac074827d05d503ae1b4836701b2019c0dd402d82f6004c0bc801d038a02ec3ce82eb0172071405d8665026205e40d0820f0c5603ac28c827d01d200b445f8c1f117a266430a861712ca23c47c58e91022100b6332879d0c560c0c0f0821b005a07c443a41e1860a0c0c28c81a10c5606ec03380d90196078461689731a2a259c5d8899900f23b747c58111009e173c13f41e1860601e476e8f8b043905ee13b81e1003a004c1ba8377053a0714141879d02f633b4543806714e10a7608f80671cc90a0e1418a7a83ff17ac2ad41c583fe07143df8cc2838b07fc0e28c068507019c54841ff8cfe07fa13fc4290a7909f603283fb07f2187a0ffc4511f3a07fa0f0c27706d60dd41bb81e1155109de00e8809041f15ec36f807508a219fc8cf418980ea06241a64111891e083c02c811084e319fc3838229029a09fa133d04f0699092608f811d1cc9071e1b48367038e0362107c4b5091e0e8c36e842b173d071e08e81ba822f06844b388f3122e0ccc2a987e3009d0076009801d022e06520cdc451041d045e0cd81c715de2b1494b8ab51546045c6b08ba514f200f457541c7838e11bc2368075069a1bb401e8d6114fd071e0e3824923b64b9a124c79725121e6c22892df041f3d0c0ffccc31651066e2bd819b0dbe01d41a691ab08a2088c962419b838e07fc55c92931a36066c83541ff8f3633b471583ed177a20241bb8a70838f2aec0e38cec83c329fc2908a94838f4a2455d8d1b03371834594419581120baa0b6cced023a29c200ec01d032a01d40b6807b23b6358a0b6c01d032a01d46cd857b072206340cd81c7017203a40b6836506d20364634861a82db004c098818f017605640d08235251218ac4248ce91f160fcc30685d5092e3b3c28c80d902da032c4b986e105660c0c10e41c780ea3d1c30688091d66047a0cdc17915de2aa457b836b1b6506561c88189031b0d34141818ba486063c05c81e903750626228857b04461c1c2cf401d80260074944801302f505be7158119802603861f68064803b0f64187816f1b8e007484c8341006a046479e401d82de371c1ec830f02760abc087806f26b2143c26780e11c460074383820e830b1074344417b99620196187806482df432c9be8647165105b64b389051c8610a404c416382423f8a0afd069231e433413e8340822324ac088414f81c2127c73841118dba140c17287da81ef275c07b40eb8bd6179c07085bd093205048a28fd281cb03ac3d8405b8cee1bec867865705b6016a070c5eb0bce16e2032cbbd00c9027e13b824880a333a4715879b09b206340a740359f961cd47fe401380a200d40098773192e19e46bc81988027004c02886b90016027c175406987de0edc180916505be2e443f8401380a200d400980690efa027c21f838702c6062c1a28007156634d4538409f80a201a43be80131af20e1c0b188010d92124443989b107c50266181852c80d301a4009803500a2066464b901b030a4a2404c81171566211c6bd860d1d760ac204ccaa9154a3bf454d40698d720146034803501321dfc0d383ef179a014204cc013006a01a40288099072e212c4238d1b252e1e5c04f8db3156d027e5cb8da108a22d0c8d2810319ea32cc3048101009a468204cc3970c1a183c6d0815f15bd014604f80690ce618342f780f1086215d42a680e510960fb4720805101323eac2ac91b30465027e2f785750a9a004c2de8eb31f2502665a680dd093e0bda034c03500d2069c24891450132274c04f81990c1e1db4425884707da1e5c3514099806a01a40d3818f0132183c6f185ad017502662ba80130bde02640704069822205b43078491228a15d401a8013179a211c1f6879700d219bc04c81c680d312448a2857500260c5450083ab03c213cc034816f0d12310c4e4416f8a0a2e5a0b6c11102da183424891450aea00d4425884707da0c5450083ab1c26078430484f3089a13ac13d8d4306da32d20b6c03515be004c1cb8da102bf36cc5704111806a004c2f7809f013215d4070c0f102be153204cc58f0b9215348a280e10131035e0a083ac813f17bc4e981990eda210403f914480e73eac0398802812b28043418a01013e1a041fc83fb0202462c2b1407f893200ec031c2d1028e1ed201ac063006a17e403f816d01c227ca03fc8570bf2161c0b7406380c603f42fc85730a922c6c20a80dd1c3e044400b803501ae08ac97583f90129018e7e680350ae6387c88480130bf2152403f8ec500a210c400b80630c1a02547ed810100d2) (q (ReplayFast.packedGroup 6 0xe14339416f803e004c68d884b077e2aba0afc31507b2057a0a5c01d003e212c1f684190295056e1b28041072d038656f8ae119be290c01a40d79a2e290c53b803d151901961149174803f035c00f801d002601941cb8ee1072e048c562406581ae007c009816f02b60194676884901c22ad2032c01f01ae004c0b7815b0ace21241f683ef00ca061666f8ab682b7159c3069205061a200c0ad8cdf15e9056e3d18ee106ee0dd453d931b01fa056c0c2856282df2b245638fe307da0fbc0328aae81af007c306801d0026006c1cb8ee11a6a3b5a020c2290599007e00e801315c62b7c00f8ae10dc63f8c1f6814b00ca012200fc01d00262b0c30680030d2e0e5c68b880b101229dc2b286df0081006e961830d0aaa200a001c01b108e000c00d801d034e007c306860f19da1dfc05480d70bea099206bd145003e00740cc8e0e815317cc123401b815200740cc801f000603a400981310036007c0018179003a1e7405d867f0f2e004c09881a710960fb41f7877f062a035c2e2851901ef41e40b640d7a23e03dc1ee80d682db2d0c06c401b81d205e43ce80bb034e183c422801b0efe084408acf1b0c9502a600f800302f21e740fb80ba800700740cc801f00061cc436f8ffb0091000e001816c80930e5c404401b8afe17d42f991451c1d000e00f801d0332000c37c87308007000c00f801d009202a4676801b156a0f5c1cb8ee08037000c0248d2d003502a60018049003e19fc3cb82671a79016e80a85f50be63954707404980262b1400f867f14864e44544401b80062d0c69a8a7e8007007c00e819900921dcc7fd8b950e6220ec55086fb00062acc00d9144809300740098adf1586345c5218a77023a2a3200fc01d0332007c0c7808900b602ec02480a919da00943bf40498026007400f805b02f204c40c781a7011202e405d807b00ea05640d0906b19da3e2c860877f091e046444080e903d2062c0248f4d01b20b0c0d782b706d2032c4c081151db606da02dc16f003e022403d817900b606ec176818d0fae13f45a18d85009a135c06e418d933e21f40e9884d1d0606320b7c01f002604c400e81a7011205bc3bf83ef109a2d0c06c8f1b031b1a5c074416f803e05e40c7839103c205bc0c641e188a21c1c111939104521a0436d809502021f841fc8d74803f004c00e801f0432083c10d81e1078e1b9c3798ee1152200441cb41e18026007400f820f100e202416183970022078210dc013003a08645658af71dc204341cb8011152908665728ae11626043401a420f803e05b600e8013011b01d4404880706ea00d469e8143151100d60a18a8c803f007c33b801d002600d468b808d1dc234f41cb86df01de1922046cb4314ed00d65618d3501de29ca00fc013003a007c1898035011a159c0a5932e829f00f453c408d8026007c01a8313100e345c1a686ed1e4a05b201ac3131a2e2d0c53f401f803a066400f9143006a20f48a284cd1aed00d600e8199003e25c48a1801317ca17d401a80930ace0b0c01e8443248500d656192531af5007e00e81990026007c046814e803f00740098dc7029e0f64187801f09a201bc89592c3100600d43408042829f0e440c68093007a0b0a049c397101502361ec883c804b450c10c85f517c9007e00e83d905410076009801d10ae0234098814f0eda00945f480b901d2024c05d8665003e1dfc18083b7047e146425f87ff037623ec0338ca101b1053e046818f05fa007209cc31505fd03e64b38bb1120a334434e408d803a023407c820f027215ac0128be9025201ac11a836b10120a0c03386e314f101ae035814e841f00740468139004a2fa40884203a5ae2adc552829710920af47974139803a024c04640f9804a2fa40098a9d06d62b1407c81239b662b1a07cc013004a2b145f48a9d1daa4a32012c76d10ae009411f40b7860a1644668869a811b007442b80f90efa083c09180b70dbe145409c87f71c220b3c00b8cc3011902de40480b7248504361ba8eae81f3007c07c801d0026048c086814f205e04442b581510dc6060e0b48a7882a305a453d414f825202dc404412397d20072088c80b0302113a086cff725fd03e62fd801c811f0d9408f8e6522da03e41d4402597d21db442b8c9d0cf22e5441d808f1b6e00945a340938eda1ecc33f873d011f215c04982a3050d01ae87f8aa2804b0ab497d87412752128200fcc9d003b004c00e801f02f2009433c8d1d00d62804108406b8ee619e468e814f0e2604440354025841e02ec3ce8131034215ec03d818f0cda023c074836f0efe027c0868519037606cc67e815919d226644cb86171a2a22fc4bf80250912370a086c235031e01ec3ce8131034218ac1c8809f027603640a883f307e2048c1f883f30f3a3b741458465092e220449588bb114e0124086412386d2146433688bf0ffe260447d92491b863a4467d828d0e7104360658369060a026407984891b8626044c2897f115a231c4cb810d080606ac3eb81830b96140a047c18f00f61e7400881bb036633f44cb897f24922124676826307da41a43bf401f803a007c047820f024619e468e8e6519b24f1a091c01d041e023c00f82031cca048a107c57b0df246ac06e8d848407023c00f801d061a36140f093110247336409141e18eee164c3c3843d16ed023e00f801d0e26004409287730cf2) (ReplayFast.packedGroup 6 0xa2c1cc40398bd61572019c00315e6064459540258dca221405d401f807235ea00ec2d703a2287a00dc67305e616f40a38016802729fc2b68ae480231c1c33f83e4801b17ac594400380260074001800d0eda004400d8025034e04c4074860f0a32171483c80d901fa255c7a680bb000e06ec3bf8367062a00cc00f80b880671b940f88d8d0a3201e44258edd0f860a2c1f6811711020d8c46980471909009600d8011000600343b6801d002600940a18957000e11ac019801f8cf21c2c0dc801e8067050c094402580360074049401f9f0a19e49c491448037004400e8013003e069c307802500360b0a012c011003e00740d380db0022004c00f81310a3200740d385c50c1e0c341ec89a7126a256429c820d017e465406c401f803a004c0128375003e050c9408a88803f0094008800d0e3e000c3e5801d0026007c0198ce50b8a183c28c8079179a0b1c42380e10802039426f805280670074012837506ee2a347a68a76804b0c3400e801310160b0c0a1837d01fa2d0c6b88802803f0c7c5618bcd07da34d43178a728023000c006801f18ae004433c876d01ba0b2424f87b70e8225b40ef8d0b0fbe2e5200fc00d0006007c020801f003a069c001800d00221dfc1f78013026200940748f1b1e760362012c003001a1db40fb803306ca016c18680251caa4d1c4018e3f0bea1a14037919909d100ce00f8003001a00443bf83ef003a00cc425405b803e000c0068041802218a2019c1f701760c34008877f07de069c3b6860d0c22184c0128e55268e200c71f85f50d0a040403780a50aba158c23185652332164c06c81af08ce21243cb87af08ca229c07987f105be4c2c9a08408804b1834054401f80060034008801d0026007c1f7929708d6024c00883ef08d607dc0c2401f804a007c2b3804103020104012801f0ace000c0068ee100d20d94186800d00b61afc001876d109618346768797059200cc2fa85f3106e01bc1a0820510424c42034c01119be2ad2020c025003e159c00e8093004a007c2b38003001a07dc405837506ee2a4453d8581179217cc3b68032803f000c0068011003a004c56f8ab3003e0b0c0a1800700823e2200fc01d000600340088ab3003e337c570403381524d1a012c003001a004400e8013158a2abc00f8ac719be0b0c0a180071c7e164a00fced503ee001a008c76d00c600442f9807e8023346418a9145075a0ec41fd827b002e01bc24e85f503b5003600e8013001a00440d3818f004a076405d8de5003d0096008818f003a069c00f839d002200740d380130262007c2e285190c1e000c006877d004a03a483c80d91f621bd46b681e5084614dc5d8895b0c7213f401e81bb06ce01a40e94025834e063c1ce81a70efa3ec437a867703aa036a00fc011003a004c09881a7001a00943bf83ef003e03a478d80d91e9a001a00fc77f07de07740c74011801a00740098011003e0b0c0a180ef01aa159c016ca8d021a2b8200fc01f00220034016880b00660eba016c01d003e2acc008800d03c600e4676401f8722004400f809d005a03dc57a80e18b8a183c5e687c300f222dc070895b0c76100440540e18a322ec407040f78c1e052a016c09d001a0074570801d01260074016810d151902760088003001a1df400e80131f621bd433b81d50125007e008801d00262b0c04e80110c1e0c54001800d0efa1bd433b8d6d179a211c1f6879721da054a008c003001a0074009801105861c2c0778143004e007c003846a81af2b242b38ae2804b007c0064011803a0044049401f9f4e0c54500867b06fe052400f823b0ce60fe48dc401f804a20dc00740118006003400f80d7138a34741bf8fa70efa158c2ae870b0022117411886bd0676082c14a884081af0f64007401f9b0a11a406e860102062f6a00dcbfd1779003600e801f034e003400d835e812b069c09885c50a3206bc331820d039a014c05f895b0846120447f87bd0dfe11441de8cf302560fd200dc013003a069c09885c50a32183c00d80f701d1006e00e81a70026183c06b400d803e063c00e8013003602ec00682c304a23e22006c01f003602ec05c818f003a004c09881a7001a146c28e809501d204549c38de30c22184c065836908ca013c453801501e6306a006c01f003602ec05c82fb031e0074009800d0262069c04a80e901f2045606c82511e4d03e60d0811501f2378a08ac905117a22ac4b2893511e2343c30c40f98c2618449c38303060a125c02788a5085203cc07c88ab17e1025600f801b001633b442481190efd006e00f801d002604c400d81110efe02542d9826f0831044607481a707de0454003401b8006006c0c585b30c0202043dd86ff08a21b6a06bcd1b10961dfc1f6815e80830b5c339401f8082007c00e801301ae2b7c562816f15d9035e00f8003003a004c08880d715c6085467f8ee102b62bd206bc01d0026000c00f80410222035c0b7c56702973b842e28519108e212c03c8d1b0f521004357863b116e25744ad893901c323fc29c81ef0779035e00e80130006007c08880e1003a035a088ca4315863a245448d3514e60e040a18229071e202c16683608083010400f801d00263a2468b80e10ace34f4088902f1c52000c53d85810f0617cc86586b0808305bc0a58003003a3b841b28397061a200c07180412621062e186801b1006)))) (q (q (ReplayFast.packedGroup 6 0xc2b983151c3e3b143da80171a320fe414083ab01da38f463a816b007212843fa403d8026498201ac3011781004e01780350026031401e8011014900f60098035005e161c0628707007a02967a781bf15d900f633f8d5508a245fa009c0c5014a00f4009880a807b00f400640a5818a00f4052802e818b03141a68808818b015c01740a58e0222146d08451172e0d241138672814319ac8c54057a34a221201ec02f10121b7c01e8047a34a0f9201ec8090312011c0624015965600544dd88a911ea002200acb2b00f20f2c4dd88f50f3e270443e89bd1306199c05288c311ce032c15d8057090606c45b7872d020e1eac3d480a1002a0bbc0909082802700f40094047805e1c042c38515248e088c023819a818b00bc062880b019e3b0420840cf8bf62bba062c035005e20241a686f10bf60312004c28903e60ce488c8d53017e002434e40cb91ce25041cc82bb035615ba052c079014903165468d7b0f2e377c8148a6c814b16847b08240808f2e5c07f87ba806b2a8c58a8aa90bf62a8469a8b4314dd00be001802f006a093c0018035026204fc05c802f02f2011c0d380e91d264e3c32e4047808e00d401781c701d1011e017803502f2011c1a6813101d202e405289bb001a000c47a8939027e031408e80d8818b173428c80cb0f8e1a4c29e40a580062cb409f4047800600d405c813f005e05e43ac813101d20684023890b132e09b4596900d137607ac0f988a912720294034cf8b1d3a01a2052c58b014a178406680d50a7a0c14214852a814b18dc1d185a50856031429e409d87a207cc7474069896a0a6c26d8f22808f000c01a80b9027e00bc0bc80e9136e2cb201ac003005e011c367802f008e00d41cb80031016159c432404780d200d40238aa3013a068c1b8814e813b3b8456f4047806a0e5c0178035013a202c1618567007a011a04ecaa11a5a2aa201ac03500d32b1454e802f1e9e2b2a01ac02f006a2a8c1b5806900d701d4404406990120d346b0814e806b00bc01a800300ea476c87a4035805e00d41b591db069a047437680de806b00d41b2811f019e399201ac02f162a2aa2017c003006a00bc0d3813f01d204c42eb8ca3137624e481c80d91152017403d80b900d202ec6878f4d037501a601a802f01d2000c0d3813f0262175c65189bb127240e40b64035805e0e5c0178035158a202c0968122806b00bc4e6803514962b7a01ac02f139a202c2b38ecd0069011e7668a8c805f00bc02380e906ce01aa031c003027e3df434e402f8bf6018c02380b901761994098802f000603a409f826d00d20cc483b88f10a4e22f2034c5310a5240b4651402f8006018c2fd8047026203a405c813f03420c140178069085210ac299868f0d2609b44148c370db101a602385fb017602e4031802f0dca06ec07483010efe1ff4034813b000604c4074813f01b2032c1368829137624e4052406981761b940dd807b0d22019c00187fd026204fc06c809d01961f1c5d9853c805f03a418283030262068431580690852138c4a0802f020a15c2017c0030176036c0d0813108520264474852f0a660c1409f87cb01b203840f881f3064e00bc41789c1035621f415d40e1860a0c0c5bd896f11f60cdc85383d10b21036e0018303060a04c42978533027e1d9434a859107a641d419b40a5813a14f2034c0e9026201a400187fd026204fc04e853d127241ca034c003027e14c419583291fbe4202031c5fb008e02ec09880e90172018c03480a50a3215ec2f58eb3016f0da406c40a5826203a405280030cca22f44da813f0dca06ec05b88c10d1e2caa052c003027e04c433288bd11e226d44b280e9014a230413691bb105102960018665027e0cb434d8535194501a605d80690dca01ae0dd8369014901a60018321064a0c8c18283030ffa1994098813f176a01a42c887651efa197a034c0030ffa0c94035813e80c701a402385fb017204c4031800301761b940dd813101d204fc13680b7013a41da05bc0cb014b05a406c40698006011c2fd80bb017204c403186e503761b7c28a866501d204fc034876507a207cc49089bb115223d434e83370846032c06c85951bd501a6001804701d20c1418187fd0bf602ec05c813100c61b940dd813f034201a42c8826d02d20364065853b127e24e447d89bb066e1a44414406986061ff402b8c510bc2033403480a480c702ec05c8063000603a409f80b7000604fc33280dd01d203540d0826d01b6147428d83c309da1fe40f58973065e0b8447a85e281bb177c18c40db8cca241445e88bf12e625944da815d05c24cc426940d587a61784066907680d30f4c2f080690a71018e00180e9017204fc03180b78eca02a61e881f32019018e00180b90176199409f80e90ffa018c4b982e1060a0c0c0d080a9085210ac2c8848b0bc617849b340a9800602e407480bb0cca0c0c09f81a1013a0c6465180a5986a16da04ec5c30b9a024e2f58f2700b501ae62885e1194901a649f893911f626ec19b8695105d018e4b38bb1136e1fe4482892118a202da023c047158a17ec5638db306d62a72029c1411662018a023c0530bf6011c8ed902f00d215ac0c14069995e011a02dc5eb0af6145432c93250b79014e2fd8053020a016c81786e302a1016e8ed804680a7011c2fd80530dc60582029c11f1011011e2fd806a8083) (q (ReplayFast.packedGroup 6 0x80a02cc6eb15123b3c6b08a6c806f2adc0868a86805b002400f800680433a7401b401f8a2a1c2c3b5916f0cf215ec0458e1f0f6a01ca008c007092a0022003c009000e00b40d3801f005a001c0048011026204443bf86f50cee01642348601004100b60038011025a202a010c14704ea008409b401180121ae4003c01100d2001c01680f901d2069c05d81310efe175c02e8ca3031e01ec00589bd062a19b44248d7b108e260c1f6860d24921ca41318481075604542dc402d80d200b400880691dc201f202cc0531a3201ac02c407d958e04345444069802201a407c80e9034e04c402e8e930016036442482eb07da056a034c01100a1016618a8d190036005c08a83fb075901460a1880a802b069c1a580070efe0c540238c5706bd004600a80110011011e18a8a01184a19ec1bf82330521004621f870b0aea1b247788011146625d433d8232804b17c4037401581fe0024386843f0aea3a9c04d878d07063dcc037825f04a64d3a008c579048a28cc263400980121f2c009801101d202e407c81a1005e09b400a80470efd0026008802f002600f405c80bb0b0e1b9407480f900a209b4012807b031e002c0858b2b16da26ec4e088a911ea21f40048e9d108e3f8c26e81210606109a012c0e903760144012877e80a31f2c07c81a10782005201ec013007a047c00980f901d205e405c8759015209b480681eb165a270443e89bd133601a446e80590efe260c028863f031d01667c583ef1e2e38ac135403d802600bc00881a101f202e4074826d0f9600543bf803d008f0c542b98d550272387c137817f002e0e1460c81d6807b004c0d080f9017203a413687cb002a1dfc008802f007a06ec86280a500f500f60d080f901721f2c00a877f007a02ec012807b031e002c054900d07fe2db408581eb090e058a012c5731c3e1ed40598cc308a6005c2ad84ef16e50056180800507de242c425908310921c5c74e84e5057a07c40f9871a8023004c05c8015023e00bc00886df008d004607c826d01d205e407c8759201a07ac59689bb013a069c4de898313364e3c0dd811300a200440c74015805e004c05c80ff002a01640d380e902261dfc01282e70142054a012c6bf0dbe19fc7268025010501660d390c101762f8437286650dbe03e413680e90a4a044c03e8b2b137622a402c818f001637947f18b6d16d60fc421684b50d3a23740f981eb04d1016607481a702261dfc0dd87cb00b21834307807f00a616f416985f1093e2cc4037831d20060bd41f6854a80b303a407c8b2b138221f44df895f137622a40d381130efe15d486081bb04da212c163818707da239c18a8f4d01b2052c0d782bb00b207cc3ad869d032e18f203ec1130efe03e40d0807d00f5005600981a701fe005407480b901f200bc089877f12ae01ec86281bb05ce0286380884b108e0fb43cb89f712920aa471c83850141044e07c800507de346c4858ec30225005600980f904da03a405c802f0a4a02ec00a839102ae01ec0c7800b02362cac8068ca716da2dac4dd81eb1a2a1b4437b8de282af03e413680e90f9603e45f090c102ae4314595900d037626ec4e081f31a2a21f4368848f11ce0bbc15d9083035e0fb406c815b862a44c20abc0f9034201f603e860d0c1e01fc02985bd05a617c424f849d00de0c74137900280fb1d8c3b2874521822f843528847030e06a425a8797073201f414789c109fa21f4399407d924232ec70383a2802b03a407c877f002a1d3c03e4153837646940124003800618120a7c00307290176001805c8237000c08d410b8006042a0a5c0030b6105060019126827f000c87b4129800643d2091c00322ad047e001824e8233000c94a41178006487a08ac0031c5d041e00181ce8207000c58040ff800605c207cc003027d03de0018aac81e7000c54140ef80062b3a072c003160903860018afa819f000c30540cb80060fa2063c0030f2503160018a988183000c55f407d8cca0c0400283c1135a25cc80682e119721b4470281eb04390056001866501d204fc0d0877f060200141e0897305c21b44702849700fa12d445088e3002a03044148285201a26ec4da8a23117e23f488d8157227103061e083010eca00cc70385dd136a41dc61e88fd02ae34aa00ac003027e03a43bf83c1034200540198829050a40344dd80c103e622a42d240338eca1b3200ac3c1060217740639076802700540098aeb00662c64577403380060054579921d018a18ac0098aeb154627a406592051b362bb40c88033137a26d44e0898310fa1ca46c68de31d3a137424b85d50912168c04c88bc8197000c017801515e64874062862b00262bac55185250196242c4058d8d1d3a033c14589410ade02940018af313d22ad494b830101b71a3408391a8819f18ac2e085eb006e16f402992968197000c0178015018a2a8c5798005014a2ad2062c01500262024817880b1e9a104200ac015002620248178f4d06a501fe2f6876f00fd01ae339849d05a50056009806b1b660052059c7b50165024e14c80530b7a00ec30685f7093e212c00b831d036900560178015007b1704049401580260314065890b154a0f2c74e880b0f9600f411a802f002a1c7c0528202802b15941e5862b0a4a064400a8af48197004c55283cb136e332457a8005156e029401740c58006004c6d98afa814b) (ReplayFast.packedGroup 6 0xa401081bb000a074a014c009000600bc1a691a527210016001801302f203a407c80052789008e01e8003002600841088d870011008600a80088027002400182490025005633b939080270024025801280130054074802106d2036407c826d001203ac015817a8043005400180bb023e03a4004862b020e016409880210efe0c54098800302f21e7407c826d01d2008c4dd89c1127223d468a887d108e212474e860d07da00a40d991310af6036470f87c702e6079428480172366156c1bf844923da0402014c00302f21e744238f8b01f209b407481a1047a00a42e685191dba12d424b806107463a4406687fb0132103c29e4061892e247c3af8791038212ba014c62b02f6175406c82e10ff63282011c13101f209b407480031052328c01185010b8617ac014849f0b71016600a800302f202ec3ce811f01f209b4074800919da1dfc93a802b0359012693a8500805319e42f58059003608ec88082011cb10056004802900c2071403080150012000c4048b19078e0124033cd1714f5018600a800900062bdc405847119b2012601780030276019c0924015800600540a780e11632039200ac003002a04a45548aa500022a9c5d283ef24ea2a6a00ac36b002600540348060802b00241b5801300060112004c003001205e405d879d034e047c07c80e9002a04c4749825701b10026024839700120b0c4054009872e004c024800900c33a9c364817700c225d41194009872e004c001800880933d341cb8069000601ac188804880d7000c5488a95151a348c54440698af2004c21f824520923bc202cc5eb054a091c139404b9f4a321c22886f919e610842b140458ae6064a018c565032611c2004c5750325000e00180090d7e00c4074821306ce0da43cb87bb0376020c06c91ad07f60baa018c0030012023c0a68e648013000c004803101f203a413680eb06d200ac0bd80d8806300240018029853a0dac02240098006002407480b7001203a40b2800280130e5c00140078892385a001c003000e00243118b2880230fec852400988d20022001c0110012000c01480f901d209b493a802b8176068407c818f00f6002c3368b2b137a260c92487a50e5201e46f18fe3058212242ce8497013225f2014c007058a00a4552802b021a2a12015c007001212540148a9d0056345c537402b82d2001a014c0070af6002424a870b0a2a000c0088029263200ac0eb804d08fa11342248031002d00d63758a6c806311cc274402b892a00ac0778d1701e500ae01582350af600c443f8a7d0796008c3d189bb109223d468a83f107e600d2018c4950af60f2c0158ac907fe277411a8031056a0be447a8d15006b3b746f184970c1a2e742ad844513423012018c57b0e16145400b8cc3024e113428f808b08661f7415384fa805715ec38585150cf21dac02c87b522de1cec3f8801709de094c23e4029800e15ec00484950e16000c008802901c22b1c2e68519004626d4476831501fa161400b83f90abe0d8c759844905b208ac165860d02aa16ac3c6812b01a500a6004800702d215ec00188090dd60c5407e8585002e0fe41b18eb305b2183427f83a48007001c3158009000603a405d802b0efd000e01480f70006001c004849501de358423d80f2805300c4008800725e600a41f780090a2a1c2c24a8a9d212e33b44e0879721d621f43b59071080900a6018800302fa0044003880b25e618ac00487cb092a01ac014800512160c049798ac725ae080c2e683e119da1c9c350402990160c0494d8edd08ca25142b785cd212e41dc4dd89bf005201a2018c031000d00b63c6870d06b219e460a400380061dfc004800701d202ec315802b892a00840984003800e15ec00484950e1600b4008802b01ee038406080ef0602146408c83b700e6101c2028d61034a0b7c07988090dd603144b0804b089a11241748017000605dc087821f03fa096a015c0070012125401685c3002200ac5528a9d10121bac5428d1702d229ba015c009092a18ac018830110160f046af89ef20ee26ec4da89bf03ca00ac47e80590d62185c035861500d22b1c57a92d707c233b4393803480d34a6c034849680d704142b5809a80d3249445283c10602029c2b780b107c219c414f40598e16314a018c009092a0164018402d800e002424a8515002215ec03480f715362a7497985cd07de346c0168e6880d3001c2bd801100d2002424a8031060201f4979931d1012202c04d806b07c1026e002890b0602277453983ef01b500c65578a710ad600c203ec301092a1c2c28a80e1023203bc1db851900e63cbc20382df034a19643068de302061dac3da815480e7243445f880900d71b046764069800e016477b8ece80b32adc40486eb02d22a1a016c60d19d50046003800d0021007e4db897f104e1ca42e180b48023001c00480110af6027a008c011000e18ac00f80e9017604c43bf802181f2001448583c10602068406a866907de33b474e840718021ebc1c5401f8022001c00f85eb01ee03bc6b08ecf01e5007e0108aa51536007c8758cec803f001c00f8eaf1509007e00f800880434bcc00385eb002218ac0168069101200dc002805912162bd496b8541004101a601680070af617ac0b4805b03fe15742f285e90486436c169402da5e6001c2f580110f961c7c404802d006e001448580591d3a))) (q (q (ReplayFast.packedGroup 6 0xdfc0a480bd01aa03ac04f800e80371dac33c8dad01d2014c0328079003619cc16984c30151023603680930149019603280970132014c055806480bf017c041c043232203ca02fc08300be004c04c808f016602c4634801107da005c22c83168107010c988880880b7170402d405f80be010c988926080c3010c0304081808645a200ccfab003101fe05e813d0031009604c807f00a602a45ba80cb003609ec012405f80be201c009808f18d2026400880430c3e0b0a02fc0510102023c02f408180860ae202fc04300260264404842f010e02dc7e74055a2320202028c013004702640478023140203b434280f506ba038c12a402d805a0142021c0551686017c02180130132020c74d83ed17da41aa02fc0e700be010c046405f8026026402f802080072ddc00140198032000a07ac2d5000503be9a8800281d708c400140e998aa000a073c3a10005038e590800281bf2c4400140db9f6a000a06bcf0d00050356073800280e301c400140d392aa000a068cb8d000502160428002819f2ef400140cda252000a065d301000503068648002816f34a400140b59772000a059d189000502c68c780028153414400140a79a76000a052d0530005001600288988147001418540a1861a000a04fc33d0005027600281f481370d1c0014099861e000a04bc3d50005024e105800281230824001408f86f6000a041c37d000501e600180ff061e19e40298dad00f21104339873705a501ce54486eb158d019615280928087004c02180030afa4e24103404380860156009803780060df41878a1f1d3603f400880368087010c001801300ca01cc37f80e300a901ce817880700060df4009830f1d362fb41f680d7109249843d1808e80cb000c1be80f50025015612683fb1b21010e00181671e99008e00181fb0635004e03980030026010c02a808306ca08241868d3b004601c433c8e7910ce32c202ac0030026010c0118055231e46241fe8a4f00c9020e00180910026010c011808300ab0ddc09f40438046047400183a10006148402180230119010e02a8002805b1b9c8c2402380060c34011801306ca01a49888e9b05ae0ff46da80fd17b6010a011c013005a008c0379310811f0dd4548406f80060b5c30d4023800600b4009802306ee059c07940238006008c016830d00260d94290808f0e1a00749a882092192297c068837f022e048c0ba82251d3201bc178846104c1023e0018013005a1484043808f0006004c0168521010e008c04b8807002608d42b2837714e229e453983ef077619942e6884910560f8468d87ad13760c1c30686171a2a37e40f340978006004c2908087100e000c29085651c3e00a430f842f21424602047c6e301170ddc53c4023802600b41b28022810f0ddc53d40818006161c3269129044207ec03b82f504b1008e001830d0ae6387c89480230682032c17a8259044208942c4402d805a01ce001801326220b5c5de8db51e4d00b600180ff061a004c1b28073010200749a890c90afa034408b8175044a032c17a802c8103004c7a68377010229da039c00300e60c34009805f06ee29c46728a7680e7021c0a180131e9a01cc1bb8a7b19be29e2039c00318aa1c64039408780060c34009800900be10bc1bb8a7b215229c202fc05f0005020653d8a7919fe29ca033c4510c0211fa021c003177a287c11780810086497201cc11d0071004e033806b0025020e001830d06f61c1c1ab8dcd24ca4624114827103860ff4051819d073e0504043863480fb07dc001406b80060c348d2880280d3000c114837b0599019e0098b4300730b8c405402f825e173c1dc8bee804f0514001401da3b2000a009c01d0232004c0708fe30056040a00ec003003a004c0138af700d2202c0e283a1008a0182013c003003a004c01383ef174a202471b86eb152a0e8406f402796322aea00ec003002600740348495158e202440586df0ad6019c0138a7a803b004c00e8039005e2024405810d0dbe01f4033c0030aca0c34104837b26a243240a18175091a41840688d3b1456387c01bc585010100be001801300722abc01b820921921c34246802f101500e60018039002608e401b8ce5021a1254546401d8006004c33c876b18aa019c404810d0dbe2a2435b8d17003a29b2033cea900250186563856b14f500e6035806100722b1c0bd8066807301ac00988090dd6000c015857b00720dfc0388a8700fb4c6c67640798e160cd2035c06900c2004c01588090dbe1bac03580730006009c5368a89151a175c51f4073800608249a890c90742048c35e811702ea1cd4067809680d711ac4054069956e4b5c3168ae080c3004c404803d8dbe00f2015c679005501660018209039101461258a94807b000c7788b8d0d9100be2b58a7080573474001402982f600ac02d85e91661004e0018029002600bc5628809205e148443f8a78805f00a40098db3158e202403a902f10fe0542015c57b1c3e07fc01c87b5089a112495b810080534984028801380264982011c003040a07ec88c839a8027000c00985732252387c1bd88090dbe01d403b85151d8a0814291801724ca07e4042401380264982010c003003a28da009c00304ba202407d880a8013000c1bd830d1c7a200c7d58b2105aa040430380bd02d6032a002c31f0007000c004801301d2071c00980230012) (ReplayFast.packedGroup 6 0x2ec3ce8003000e04c40058ced0efe007c0dd9227132e26dc0d98013002a002400080bb0f3a212482f800f047a134c0ac802b031d002e000800901761e74007800500260004280927505d5001e00280090026000400180bb0f3a003c02281ad087e06ec0059227132e03c425689b70b86035c41680070efd002e0008005002610fc2c3850101ae033403b40038012000405d879d001e028400180110366023c0058cb106b900460048013000202ec3ce81a702620bac007801119ae26ec4de8d15130600ac0db4011800a00040098049001d000e00480130002069c05d879d001e0d2c01381bb0366036417681af06e6000c6bd937f0776011c3bf4003800a0004009843f0e8a140400180d701a5003e0028001023d002e05080910696039c0534009800a00040bc4005801217ec00240098026000400280090dea002c02e807b0262069c2eb8827137e257c13c867708a244fc5a1806701b2183c69040098002001437f80a10012002c5a185fb08a203641718cf3012a183479589ab02010026002800d002600040d380050016017409885d7033e26fc4af8135001e03640d7864109fa348430686ff08a2002402689ab08f20f9c28b85b8801f2d0c002400b80ae0012004c069000b0004009800f001204c42e68519002e0e44002868b017600440c7807b001619b44238ba7109206f430b8615137626f41f683f11272260c067849708ca1cac39480d91232072c24184890146030c77540098002002400780051af612540d3400980020024002400f800a005c00d800e802f00043bf802d002300ac00240099d52002a002c00100120e4405d80b90042036400b80250376004409880150026199437285190b9a3b7406e83731b1a16d400280230081001600a80130b6a19941f984d3096a125c4dd89c10746247c68a88bf079e06ac0648897015a02bc00240118026000405c80bb004a06ec6c685b50dca005c00880210ae6033400080bb0032063c00e80290c2e378a00ec0010026063c05d819f003a26ec3068d1525f100a600980150ba617441d184b50c2a378a012c011003e0022011c1ed0025007e2bd808f1c3e31a430f401780260004008862b0012026405d80b90cca17ac0328029031e01ec00583ed07e60fc400f89731bc6175427082e1180a1b9410b81bb011e0d6a008c001034e0044307801d00ba0024010809901da38f47d5808500fd00460098001002206ec05c80bb1b1a16d437281a70012005c00080bb031e0ffc0008013001601ec0c780bb01721994011819f003a26ec4de86111152260c25a8e450e52244c6d34023802600542ee85db074612d43088de2802300040d380090022183c00e802300b9005e012805c802300040098009004203640d381af013202ec05c86650f96023c0088c69002e19cc8da813100ba0b0c2eb818f00f6002c0cf801d1092007c4de861307e2256c4c186410e5212ac3ad4021801200dc0104029800202ec0328132804300047a6802100ba3cec00e40098002004c00a803101b202e405d802f037616d437280090efe0fbc1dd8665006604c406e8029212e0bac68d89c10f5a185c43e86748053000401440338002004c00a80d906e602e46c686e50efe0fbc1dd86650ae6016c01a82eb1a36235c73487ad0c1a185c4dd89c10356156c25a88a91a2a21f40198445080a1a6411b86c6806b00540098d8d0b6a174c2e88040806301bc004402f800200d401880bb017208d406c802f005300243bf8029005900be0098015000204c43bf83ef077619941f085cd0a32425c184830705d6346c4dd89c10f5a1ebc30b893910fa00bc24b84b5009e232c019842900c614dc29e809d02120a4a01ac169001100c6000877f005a00242b980cd1662000428a871900ee0bd43f8879705d50026000801500261dfc01683ef077602ec05c8665034e017400481bb0dca16d46c6802101b23e3468d81af06e624344858e69115226dc7a985ba805b000422b401d80020e2200ac0010341004e07c80018002014c0094001802a004c021800105c64c444054001802a00041a680570025005600a801d002600b401c80010086022c37680a4805b01ac0094015802a004a00ec069002700740008013005a038437386eb01ca0354062402d803a000401e8035005a0f1c018803b007e26ec84b83b501dd00fe49c9095017e030201dc035003a00040168013007e00ec2f280508077004c01d8051815203ba01dc01300021b7c21e80df0972016433d8149098a00ea018c001005a007402180610dce00c201fc01d007a010c16180ab101500d601e8043007e4c44405800100e6010c030856b006900fe00e80d5002500f600e803d0001007600e803f1015007600e800101021b8c030403f8002010c04586e3010d007600e8001205e01d42ba80010dbe004c04c808f002202d402a8c69002e03fc28591b509f21fb401f80c6803b0004028902e800300040414007813212b404b8093013603442b98e1f011a01b476284a523da001c1a7400180be010c009809910120d9404f80791012010c0439311003a000402f867900e1007602f83650026026402193110122029c00e80e91cf2428421740ab80864c44009808701aa49d4000c42f000202961bb8a7e813f036c98840799012017c021834b2621014e6c38012801f02645008c250cf6)) (q (ReplayFast.packedGroup 2 0x40028013002a002c00480b9011206ec1a682ed1bee38ac6a8899707e20fcc1e683cf12fe1ce46e7400d800a001c001800100d604c4044800d037632c4058400d800a001c00180090026002c00080b9011237dc4cb89b7001a42d40d3400f800e000400281948017001c000818e800f01f4001c0010012) (ReplayFast.packedGroup 1 0x30096001400380030002003c044800d001202c41f6884f0c1e007c0d34009800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472388 : (runProg 6 (evenMask 217) (s2472388,get4 s2472388 0) p2472388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h58 h59 h61 h63 h64 h91 h96 h100 h105 h107 h122 h125 h127 h188 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472388 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2943 121),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z3940,Z878,Z878⟩,(R u32 Z1593 32),Z2372⟩,⟨⟨(R u71 Z302 71),Z3351,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4029,Z1045,Z1045⟩,Z1852,(R u121 Z2528 121)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3593,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨(R u57 Z1223 57),Z4160,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2025,Z2680⟩,⟨⟨(R u7 Z694 7),Z3805,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1409 91),(R u107 (R u100 Z2257 100) 107),Z2792⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3104 u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z926 91),Z3965,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1687 u105 105),(R u107 Z2413 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3415,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4055,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),Z2568⟩,⟨⟨Z567,Z3651,Z567,Z567⟩,Z1270,(R u57 Z2083 57),Z2703⟩,⟨⟨(R u71 Z732 71),Z3833,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2283,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z3983,Z964,Z964⟩,Z1736,(R Z2461 u64 64)⟩,⟨⟨Z424,Z3458,Z424,Z424⟩,⟨(R u7 Z1124 7),Z4114,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1938 70),Z2595⟩,⟨⟨Z616,Z3725,Z616,Z616⟩,(R Z1317 u122 122),Z2154,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3879,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R (R Z2328 u105 105) u125 125),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3315 u96 96) u127 127),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4007,Z1003,Z1003⟩,(R u100 Z1829 100),Z2487⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,⟨(R u32 Z1168 32),Z4141,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1976 7),Z2648⟩,⟨⟨(R u6 Z651 6),Z3763,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1373 91) u123 123),(R (R u107 Z2221 107) u123 123),Z2768⟩,⟨⟨(R u65 Z837 65),Z3921,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,Z2348,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3945,Z886,Z886⟩,(R (R u32 Z1612 32) u64 64),Z2380⟩,⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,Z1869,Z2537⟩,⟨⟨Z543,Z3614,Z543,Z543⟩,(R u57 Z1235 57),(R u100 Z2042 100),Z2684⟩,⟨⟨(R u7 Z703 7),Z3810,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,Z2261,Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z933 91),Z3969,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1701,(R Z2432 u127 127)⟩,⟨⟨(R u1 Z373 1),Z3432,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4059,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1905,Z2574⟩,⟨⟨Z579,Z3670,Z579,Z579⟩,Z1275,Z2121,(R Z2721 u61 61)⟩,⟨⟨(R u32 Z749 32),Z3840,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1471,(R Z2297 u61 61),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z974,Z3993,Z974,Z974⟩,(R u107 (R u100 Z1774 100) 107),Z2466⟩,⟨⟨Z434,Z3489,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨Z625,Z3735,Z625,Z625⟩,(R Z1321 u122 122),(R (R Z2164 u105 105) u122 122),Z2755⟩,⟨⟨(R u1 Z806 1),Z3901,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1493 32),Z2333,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4011,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1834 100),(R u57 Z2496 57)⟩,⟨⟨Z469,Z3547,Z469,Z469⟩,⟨Z1176,Z4145,Z1176,Z1176⟩,(R u71 Z1991 71),Z2654⟩,⟨⟨(R u70 Z664 70),Z3778,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1387 32),Z2236,Z2779⟩,⟨⟨Z849,Z3925,Z849,Z849⟩,(R Z1531 u96 96),Z2358,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3095,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3951,Z895,Z895⟩,(R u1 Z1647 1),(R u63 Z2390 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1067 6),Z4042,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1880,Z2554⟩,⟨⟨Z551,Z3619,Z551,Z551⟩,(R u121 Z1251 121),(R u100 Z2049 100),Z2688⟩,⟨⟨(R u71 Z717 71),Z3824,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2265,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z942 91),Z3973,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u100 Z1721 100),Z2439⟩,⟨⟨Z391,Z3437,Z391,Z391⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1915 6),Z2583⟩,⟨⟨Z599,Z3696,Z599,Z599⟩,(R Z1292 u58 58),Z2130,Z2733⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,(R Z1479 u125 125),Z2304,Z2829⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z3999,Z986,Z986⟩,(R u107 (R u100 Z1780 100) 107),Z2472⟩,⟨⟨Z443,Z3508,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4132,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1951 70),Z2632⟩,⟨⟨(R Z631 u69 69),Z3746,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1354 91),(R (R Z2168 u105 105) u122 122),Z2759⟩,⟨⟨(R u65 Z821 65),Z3905,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2337,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1031,Z4018,Z1031,Z1031⟩,(R u100 Z1839 100),(R u57 Z2503 57)⟩,⟨⟨(R Z495 u27 27),Z3563,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1193,Z4150,Z1193,Z1193⟩,(R u71 Z1999 71),Z2662⟩,⟨⟨(R u70 Z673 70),Z3784,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R (R Z2248 u36 36) u43 43),Z2783⟩,⟨⟨Z860,Z3929,Z860,Z860⟩,(R u63 (R u32 Z1543 32) 63),Z2362,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3100 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3961,Z902,Z902⟩,(R u65 Z1676 65),(R Z2404 u43 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1886,(R Z2563 u58 58)⟩,⟨⟨Z556,Z3635,Z556,Z556⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2070 57),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z726 71),Z3828,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1453 u61 61),(R u100 Z2269 100),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z3979,Z956,Z956⟩,Z1727,(R Z2456 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1923 6),(R Z2591 u122 122)⟩,⟨⟨Z609,Z3710,Z609,Z609⟩,Z1296,(R Z2140 u58 58),Z2745⟩,⟨⟨(R Z786 u96 96),Z3875,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1484 32),(R (R Z2323 u105 105) u125 125),Z2838⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3307,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,Z4003,Z999,Z999⟩,(R u107 Z1789 107),Z2483⟩,⟨⟨Z453,Z3515,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1967 7),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z642 6),Z3758,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1365 91),(R u107 Z2214 107),Z2764⟩,⟨⟨(R u65 Z830 65),Z3911,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2342,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3335,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,(R u100 Z1848 100),(R u121 Z2519 121)⟩,⟨⟨(R u91 Z506 91),Z3569,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1213 u96 96),Z4155,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z2004 71),(R u100 Z2676 100)⟩,⟨⟨(R u70 Z679 70),Z3791,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R u107 Z2253 107),Z2787⟩,⟨⟨Z872,Z3933,Z872,Z872⟩,(R u91 Z1571 91),Z2367,(R u57 Z2926 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,Z3942,Z880,Z880⟩,(R u32 Z1595 32),Z2374⟩,⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4030,Z1048,Z1048⟩,Z1860,(R u121 Z2529 121)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3594,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨(R u57 Z1225 57),Z4162,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z2033 u36 36),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z695 7),Z3806,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1410 91),(R u107 (R u100 Z2258 100) 107),Z2793⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3966,Z928,Z928⟩,Z1693,(R u107 Z2415 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3417,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4056,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1901 u69 69),Z2570⟩,⟨⟨Z575,Z3661,Z575,Z575⟩,Z1271,(R Z2086 u43 43),Z2704⟩,⟨⟨Z735,Z3835,Z735,Z735⟩,Z1460,Z2287,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z3984,Z970,Z970⟩,Z1744,Z2462⟩,⟨⟨Z425,Z3469,Z425,Z425⟩,⟨(R u7 Z1126 7),Z4115,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1940 70),(R Z2615 u59 59)⟩,⟨⟨Z618,Z3727,Z618,Z618⟩,(R Z1318 u122 122),Z2156,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3881,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2329,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4008,Z1004,Z1004⟩,(R u100 Z1830 100),Z2488⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨Z1170,Z4142,Z1170,Z1170⟩,(R u7 Z1977 7),Z2649⟩,⟨⟨(R u6 Z653 6),Z3764,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1374 91) u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2770⟩,⟨⟨Z840,Z3922,Z840,Z840⟩,(R Z1528 u96 96),Z2351,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3946,Z889,Z889⟩,(R (R u32 Z1613 32) u64 64),Z2381⟩,⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z4039,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨Z545,Z3615,Z545,Z545⟩,(R Z1237 u27 27),(R u100 Z2043 100),(R u100 Z2685 100)⟩,⟨⟨(R u7 Z704 7),Z3816,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,Z2262,Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z935 91),Z3970,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1710,Z2435⟩,⟨⟨(R u1 Z377 1),Z3433,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4060,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1909 6),Z2577⟩,⟨⟨Z580,Z3689,Z580,Z580⟩,Z1277,Z2124,(R Z2722 u61 61)⟩,⟨⟨(R u32 Z751 32),Z3841,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1476 u125 125),(R Z2299 u61 61),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z975,Z3994,Z975,Z975⟩,(R u100 Z1775 100),Z2467⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4119,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3737,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1350 91),(R Z2165 u105 105),Z2756⟩,⟨⟨(R u1 Z809 1),Z3902,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1494 32),Z2334,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4012,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1835 100),(R u57 Z2497 57)⟩,⟨⟨Z472,Z3550,Z472,Z472⟩,⟨(R u32 Z1178 32),Z4147,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1993 71),Z2656⟩,⟨⟨(R u70 Z667 70),Z3780,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1388 32),Z2239,Z2780⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,(R Z1533 u96 96),Z2359,Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3096,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3952,Z896,Z896⟩,(R u1 Z1653 1),(R u63 Z2392 63)⟩,⟨⟨Z315,Z3384,Z315,Z315⟩,⟨(R u6 Z1069 6),Z4043,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1881,Z2557⟩,⟨⟨Z552,Z3620,Z552,Z552⟩,(R u121 Z1252 121),Z2051,(R u100 Z2689 100)⟩,⟨⟨(R u71 Z720 71),Z3825,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R u100 Z2266 100),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3198,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z3974,Z947,Z947⟩,(R u100 Z1722 100),Z2440⟩,⟨⟨(R u65 Z396 65),Z3439,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R Z601 u5 5),Z3701,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1293 u58 58),Z2132,Z2736⟩,⟨⟨Z769,Z3868,Z769,Z769⟩,(R Z1480 u125 125),Z2306,Z2833⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3301,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,Z4000,Z989,Z989⟩,(R u107 Z1783 107),Z2473⟩,⟨⟨Z448,Z3509,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1952,Z2639⟩,⟨⟨Z633,Z3749,Z633,Z633⟩,(R u91 Z1356 91),(R Z2169 u122 122),Z2760⟩,⟨⟨(R u65 Z824 65),Z3906,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2339,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4021,Z1032,Z1032⟩,(R u100 Z1841 100),(R u57 Z2505 57)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3564,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨Z1196,Z4151,Z1196,Z1196⟩,(R u71 Z2000 71),Z2665⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1392 32),(R u107 Z2250 107),Z2784⟩,⟨⟨Z863,Z3930,Z863,Z863⟩,(R u63 (R u32 Z1544 32) 63),Z2363,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3101 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3962,Z905,Z905⟩,(R u65 Z1679 65),(R u107 Z2409 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1890,(R Z2565 u58 58)⟩,⟨⟨Z561,Z3641,Z561,Z561⟩,(R u121 Z1260 121),(R u57 Z2072 57),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z727 71),Z3829,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1454 u61 61),Z2276,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z957,Z3980,Z957,Z957⟩,(R u100 Z1730 100),(R Z2458 u64 64)⟩,⟨⟨(R u65 Z408 65),Z3446,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4086,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1924 6),(R Z2592 u122 122)⟩,⟨⟨Z610,Z3712,Z610,Z610⟩,Z1306,(R Z2141 u58 58),(R Z2747 u125 125)⟩,⟨⟨(R Z789 u96 96),Z3876,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1485 32),(R Z2324 u105 105),Z2839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3312 u96 96) u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4004,Z1000,Z1000⟩,(R u100 Z1826 100),Z2484⟩,⟨⟨Z454,Z3517,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1968 7),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1370 91) u123 123),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2765⟩,⟨⟨(R u65 Z832 65),Z3912,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2343,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3337,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,(R u100 Z1849 100),(R u121 Z2522 121)⟩,⟨⟨(R u107 Z507 107),Z3570,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R Z1214 u96 96),Z4156,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2005,Z2677⟩,⟨⟨Z682,Z3792,Z682,Z682⟩,(R u91 Z1403 91),(R u107 (R u100 Z2254 100) 107),Z2788⟩,⟨⟨Z873,Z3934,Z873,Z873⟩,(R u91 Z1572 91),Z2368,(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3052,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z3943,Z882,Z882⟩,(R (R u32 Z1609 32) u64 64),Z2377⟩,⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4032,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1864,(R u121 Z2531 121)⟩,⟨⟨Z527,Z3596,Z527,Z527⟩,⟨(R u57 Z1226 57),Z4163,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z2034 u36 36),Z2682⟩,⟨⟨(R u7 Z700 7),Z3808,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1411 91),(R u107 Z2259 107),Z2794⟩⟩,⟨⟨⟨Z35,Z3178,Z35,Z35⟩,⟨(R u91 Z929 91),Z3967,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1698,(R u107 Z2419 107)⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4057,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1902 u69 69),Z2571⟩,⟨⟨Z577,Z3663,Z577,Z577⟩,Z1272,Z2117,Z2707⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,Z1462,Z2289,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u63 Z3231 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3987,Z972,Z972⟩,Z1746,Z2463⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1941 70),(R Z2616 u59 59)⟩,⟨⟨Z619,Z3729,Z619,Z619⟩,(R Z1319 u122 122),Z2158,Z2753⟩,⟨⟨(R u1 Z802 1),Z3897,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2330,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1019,Z4009,Z1019,Z1019⟩,(R u100 Z1832 100),(R u57 Z2490 57)⟩,⟨⟨Z466,Z3534,Z466,Z466⟩,⟨(R u32 Z1172 32),Z4143,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1978 7),Z2651⟩,⟨⟨Z656,Z3775,Z656,Z656⟩,Z1375,Z2223,Z2771⟩,⟨⟨Z845,Z3923,Z845,Z845⟩,(R Z1529 u96 96),Z2356,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3947,Z892,Z892⟩,Z1640,Z2382⟩,⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z4040,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1875 u5 5),Z2548⟩,⟨⟨Z548,Z3616,Z548,Z548⟩,(R u121 (R u91 Z1246 91) 121),Z2045,Z2686⟩,⟨⟨(R u7 Z706 7),Z3817,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R u100 Z2263 100),Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3182 u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3971,Z937,Z937⟩,(R Z1715 u36 36),Z2436⟩,⟨⟨(R u1 Z385 1),Z3434,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1912 6),Z2579⟩,⟨⟨Z586,Z3690,Z586,Z586⟩,Z1283,Z2126,(R Z2725 u61 61)⟩,⟨⟨(R u32 Z755 32),Z3854,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1477 u125 125),(R Z2300 u61 61),(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z188,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z188,Z188⟩,⟨Z976,Z3997,Z976,Z976⟩,(R u107 (R u100 Z1777 100) 107),Z2469⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4120,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1949 70),Z2623⟩,⟨⟨(R Z628 u69 69),Z3739,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1351 91),(R (R Z2166 u105 105) u122 122),Z2757⟩,⟨⟨(R u1 Z811 1),Z3903,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1496 32),Z2335,Z2863⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1028 u5 5),Z4015,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1836 100),(R u57 Z2499 57)⟩,⟨⟨Z473,Z3557,Z473,Z473⟩,⟨(R u32 Z1181 32),Z4148,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u71 Z1994 71),Z2658⟩,⟨⟨(R u70 Z668 70),Z3782,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z2242,Z2781⟩,⟨⟨Z856,Z3927,Z856,Z856⟩,Z1534,Z2360,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3097,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z3957,Z897,Z897⟩,(R u65 Z1670 65),(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4044,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1883,Z2560⟩,⟨⟨Z553,Z3632,Z553,Z553⟩,(R u121 (R u91 Z1255 91) 121),(R u100 Z2054 100),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z721 71),Z3826,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1451 u61 61),(R u100 Z2267 100),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3199,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3975,Z951,Z951⟩,Z1724,Z2442⟩,⟨⟨(R u65 Z399 65),Z3441,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,(R u6 Z1920 6),(R Z2588 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1294 u58 58),Z2135,Z2738⟩,⟨⟨Z772,Z3873,Z772,Z772⟩,Z1481,Z2311,Z2835⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3302,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z4001,Z994,Z994⟩,Z1784,Z2475⟩,⟨⟨Z450,Z3510,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1958,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3756,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1359 91),(R u107 Z2201 107),Z2761⟩,⟨⟨(R u65 Z826 65),Z3907,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2340,Z2882⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3331,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,(R u100 Z1846 100),(R u57 Z2506 57)⟩,⟨⟨(R u91 Z503 91),Z3566,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1202,Z4153,Z1202,Z1202⟩,(R u71 Z2002 71),Z2674⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1393 32),(R u107 (R u100 Z2251 100) 107),Z2785⟩,⟨⟨Z866,Z3931,Z866,Z866⟩,(R u63 Z1549 63),Z2365,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3102 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z919 u27 27),Z3963,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1682 65),Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3408,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4052,Z1079,Z1079⟩,Z1892,(R Z2566 u58 58)⟩,⟨⟨Z564,Z3644,Z564,Z564⟩,(R u121 Z1261 121),(R u57 Z2074 57),Z2695⟩,⟨⟨(R u71 Z729 71),Z3830,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,Z2278,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z3981,Z958,Z958⟩,(R u100 Z1731 100),(R Z2459 u64 64)⟩,⟨⟨(R Z417 u105 105),Z3452,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1120 7),Z4087,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨Z612,Z3713,Z612,Z612⟩,Z1307,(R Z2142 u58 58),(R Z2748 u125 125)⟩,⟨⟨(R Z790 u96 96),Z3877,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1486,(R (R Z2325 u105 105) u125 125),Z2844⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3313 u96 96) u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4005,Z1001,Z1001⟩,(R u100 Z1827 100),Z2485⟩,⟨⟨Z457,Z3519,Z457,Z457⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,(R u7 Z1973 7),(R Z2646 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3760,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1371 91) u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2766⟩,⟨⟨(R u65 Z834 65),Z3917,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2345,Z2887⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3339,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,(R u100 Z1850 100),(R u121 Z2523 121)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3589,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨(R Z1215 u96 96),Z4158,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2011,Z2678⟩,⟨⟨Z686,Z3801,Z686,Z686⟩,(R u91 Z1404 91),(R u107 Z2255 107),Z2790⟩,⟨⟨Z875,Z3935,Z875,Z875⟩,(R (R Z1584 u96 96) u127 127),Z2369,(R u57 Z2928 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z3944,Z884,Z884⟩,(R (R u32 Z1610 32) u64 64),Z2379⟩,⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4034,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1866,(R u121 Z2532 121)⟩,⟨⟨Z540,Z3613,Z540,Z540⟩,⟨(R u57 Z1234 57),Z4165,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z2038 100),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z701 7),Z3809,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R u100 Z2260 100),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z3968,Z931,Z931⟩,Z1699,(R u107 Z2421 107)⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4058,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1903 u69 69),Z2573⟩,⟨⟨Z578,Z3668,Z578,Z578⟩,Z1274,Z2118,Z2713⟩,⟨⟨(R u32 Z745 32),Z3839,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1468,Z2291,Z2819⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,Z3988,Z973,Z973⟩,(R (R Z1768 u36 36) u43 43),Z2464⟩,⟨⟨Z433,Z3477,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4117,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1944 70),(R Z2618 u59 59)⟩,⟨⟨Z622,Z3733,Z622,Z622⟩,(R Z1320 u122 122),Z2161,Z2754⟩,⟨⟨(R u1 Z804 1),Z3898,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1492 32),Z2332,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1022,Z4010,Z1022,Z1022⟩,(R u100 Z1833 100),(R u57 Z2493 57)⟩,⟨⟨Z468,Z3545,Z468,Z468⟩,⟨(R u32 Z1174 32),Z4144,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1988 71),Z2652⟩,⟨⟨(R u70 Z661 70),Z3776,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1386 32),Z2235,Z2776⟩,⟨⟨Z847,Z3924,Z847,Z847⟩,(R Z1530 u96 96),Z2357,Z2899⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3078 u58 58) u64 64) u188 188),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3948,Z894,Z894⟩,(R u1 Z1644 1),(R u63 Z2385 63)⟩,⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z4041,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1879,Z2553⟩,⟨⟨Z550,Z3617,Z550,Z550⟩,(R u121 Z1249 121),(R u100 Z2048 100),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z714 71),Z3823,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u96 96),(R u100 Z2264 100),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z939 91),Z3972,(R u91 Z939 91),(R u91 Z939 91)⟩,(R Z1716 u36 36),Z2437⟩,⟨⟨(R u1 Z386 1),Z3436,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1914 6),Z2580⟩,⟨⟨Z590,Z3692,Z590,Z590⟩,(R Z1291 u58 58),Z2128,(R Z2726 u61 61)⟩,⟨⟨(R u32 Z758 32),Z3861,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1478 u125 125),(R Z2301 u61 61),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z977,Z3998,Z977,Z977⟩,(R u100 Z1778 100),Z2471⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4121,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1950 70),Z2624⟩,⟨⟨(R Z630 u69 69),Z3741,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1353 91),(R (R Z2167 u105 105) u122 122),Z2758⟩,⟨⟨Z814,Z3904,Z814,Z814⟩,(R u32 Z1497 32),Z2336,Z2875⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1030 u5 5),Z4016,(R Z1030 u5 5),(R Z1030 u5 5)⟩,(R u100 Z1837 100),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3559,Z474,Z474⟩,⟨Z1186,Z4149,Z1186,Z1186⟩,(R u71 Z1997 71),Z2660⟩,⟨⟨(R u70 Z670 70),Z3783,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,(R (R Z2245 u36 36) u43 43),Z2782⟩,⟨⟨Z858,Z3928,Z858,Z858⟩,(R u63 (R u32 Z1538 32) 63),Z2361,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3099 u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3958,Z898,Z898⟩,(R u65 Z1673 65),(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1884,(R Z2562 u58 58)⟩,⟨⟨Z554,Z3633,Z554,Z554⟩,(R u121 (R u91 Z1257 91) 121),Z2061,Z2691⟩,⟨⟨(R u71 Z723 71),Z3827,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1452 u61 61),Z2268,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z3976,Z952,Z952⟩,Z1725,Z2450⟩,⟨⟨(R u65 Z402 65),Z3443,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1921 6),(R Z2589 u122 122)⟩,⟨⟨(R Z606 u5 5),Z3708,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1295 u58 58),(R Z2138 u58 58),Z2742⟩,⟨⟨Z778,Z3874,Z778,Z778⟩,(R u32 Z1482 32),Z2317,Z2836⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3304,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z4002,Z998,Z998⟩,(R u107 Z1786 107),Z2482⟩,⟨⟨Z451,Z3512,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4135,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1962 7),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1360 91),(R u107 Z2203 107),Z2762⟩,⟨⟨(R u65 Z828 65),Z3908,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2341,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3333,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4024,Z1035,Z1035⟩,(R u100 Z1847 100),(R u121 Z2516 121)⟩,⟨⟨(R u107 Z504 107),Z3568,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R Z1210 u96 96),Z4154,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z2003 71),Z2675⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1394 32),(R u107 Z2252 107),Z2786⟩,⟨⟨Z868,Z3932,Z868,Z868⟩,(R u63 Z1550 63),Z2366,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3103 u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3964,Z925,Z925⟩,(R u65 Z1685 65),Z2412⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3412,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4054,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,(R Z2567 u58 58)⟩,⟨⟨Z565,Z3645,Z565,Z565⟩,Z1269,(R u57 Z2081 57),Z2700⟩,⟨⟨(R u71 Z730 71),Z3832,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2280,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z3982,Z963,Z963⟩,(R u100 Z1733 100),(R Z2460 u64 64)⟩,⟨⟨Z421,Z3456,Z421,Z421⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨Z613,Z3715,Z613,Z613⟩,Z1312,(R Z2143 u58 58),(R Z2750 u125 125)⟩,⟨⟨Z792,Z3878,Z792,Z792⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z2845⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3314 u96 96) u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4006,Z1002,Z1002⟩,(R u100 Z1828 100),Z2486⟩,⟨⟨Z459,Z3521,Z459,Z459⟩,⟨Z1163,Z4140,Z1163,Z1163⟩,(R u7 Z1974 7),Z2647⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1372 91) u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2767⟩,⟨⟨(R u65 Z835 65),Z3918,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,Z2346,Z2890⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3341,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4028,Z1043,Z1043⟩,(R u100 Z1851 100),(R u121 Z2525 121)⟩,⟨⟨(R u107 Z513 107),Z3591,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1216,Z4159,Z1216,Z1216⟩,Z2019,(R u100 Z2679 100)⟩,⟨⟨(R u7 Z688 7),Z3803,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1405 91),(R u107 Z2256 107),Z2791⟩,⟨⟨Z876,Z3936,Z876,Z876⟩,(R u32 Z1590 32),Z2371,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472388 ok2472388)
