import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140203773452463) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 3473779) (lf 55528894308389) (lf 55528894308389)) (lf 12819325103) (lf 68725718605901)) (node (node (lf 1302673) (lf 140754468831420) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 12482723847) (lf 96218878664867) (lf 96218878664867)) (lf 125908377247941) (lf 12986944728738600452128)) (node (node (lf 1677910035) (lf 3162383) (lf 1677910035) (lf 1677910035)) (node (lf 11879686313) (lf 126455112319016) (lf 11879686313) (lf 11879686313)) (lf 14027432133) (lf 1892455)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 12544200348022960848916) (lf 13355929156955920744490))) (node (node (node (lf 873787397950718084) (lf 17248886961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3408255) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17248542897) (lf 139103053766869)) (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 16912449543) (lf 4094009387) (lf 4094009387)) (lf 15638143175) (lf 9445746396616225063072)) (node (node (lf 10330428900450345598984) (lf 3195163) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (lf 7449731143) (lf 131407143526599)) (node (node (lf 4228112407) (lf 3424597) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 5570617367) (lf 59930565189709))) (node (node (node (lf 1237127) (lf 1728691) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 12080021509) (lf 127005338427555) (lf 127005338427555)) (lf 4765294659) (lf 9298167940976408625308)) (node (node (lf 10403111059) (lf 17249050873) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 15033171985) (lf 15906349229) (lf 15906349229)) (lf 58829979639883) (lf 15504007363)) (node (node (lf 7969822190145161576584) (lf 3522857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 123159932829786) (lf 103916265447573) (lf 103916265447573)) (lf 14027448525) (lf 1621361843598311524)) (node (node (lf 53328528777241) (lf 3318163) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504365) (lf 16711884953) (lf 16980484325))) (node (node (node (lf 1286277) (lf 136904835801273) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 16643981317) (lf 128104984289445) (lf 128104984289445)) (lf 1613893) (lf 123710025195727)) (node (node (lf 86321931657363) (lf 3326211) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 102264782405656) (lf 11745452199) (lf 11745452199)) (lf 1053962173398221003) (lf 13134568226422340206660)) (node (node (lf 120409073868947) (lf 3359031) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 6107586627) (lf 136904835899561)) (node (node (lf 87650737709102135901454371) (lf 3539303) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021037) (lf 121510733373595) (lf 13503516619794991923246)))) (node (node (node (node (lf 548883) (lf 16040960209) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 3449251) (lf 95119098552483) (lf 95119098552483)) (lf 17114325151) (lf 53332555767837)) (node (node (lf 1433735) (lf 2089087) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 14630469639) (lf 129204227498147) (lf 129204227498147)) (lf 6912860231) (lf 141302345490653)) (node (node (lf 188435) (lf 3293455) (lf 188435) (lf 188435)) (node (lf 434227) (lf 139649252048936) (lf 434227) (lf 434227)) (lf 15906480325) (lf 61029808365639)) (node (node (lf 12684861589) (lf 3342663) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 121510599237829) (lf 130307900137643))) (node (node (node (lf 303109) (lf 1153052362329948336) (lf 303109) (lf 303109)) (node (lf 25841275035683) (lf 3539327) (lf 25841275035683) (lf 25841275035683)) (lf 17248526521) (lf 123709890928845)) (node (node (lf 1543675923) (lf 1153061708313116862) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 10200743953) (lf 4094009381) (lf 4094009381)) (lf 15638143173) (lf 6778806339)) (node (node (lf 119307817394327) (lf 3178785) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638579221) (lf 128655343566906) (lf 31339638579221) (lf 31339638579221)) (lf 14966989007) (lf 135805189808295)) (node (node (lf 10805829783) (lf 3359063) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 188021991850006) (lf 68726792429645))) (node (node (node (lf 9739988966106397196292) (lf 17114783975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 14227767301) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 6510338127)) (node (node (lf 14161240211) (lf 2105597) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 15435874321) (lf 7449485359) (lf 7449485359)) (lf 113813212455107) (lf 8634112179769926238370)) (node (node (lf 50031738740763) (lf 3260715) (lf 50031738740763) (lf 50031738740763)) (node (lf 828761849185206420) (lf 136354072559706) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101206733) (lf 15638257893)) (node (node (lf 10805829785) (lf 3490145) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 51133398278219) (lf 16980484269))) (node (node (node (lf 1679517) (lf 1121531562716496056) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 17046683653) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 125354526933016) (lf 16040452263) (lf 16040452263)) (lf 6241755211) (lf 13134568226422339960868)) (node (node (lf 2214830107) (lf 3506487) (lf 2214830107) (lf 2214830107)) (node (lf 3825541145) (lf 138553901154406) (lf 3825541145) (lf 3825541145)) (lf 14295916691) (lf 1908905)) (node (node (lf 15235063971) (lf 3391851) (lf 15235063971) (lf 15235063971)) (lf 16980091061) (lf 999920078253867162) (lf 16040943791)))) (node (node (node (node (lf 1335429) (lf 16040927409) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 3391869) (lf 125905692565667) (lf 125905692565667)) (lf 12819341497) (lf 68725718556701)) (node (node (lf 1695919) (lf 210015244501054) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 15301640199) (lf 129205167055019) (lf 129205167055019)) (lf 15503843527) (lf 141302345474265)) (node (node (lf 86871620378758) (lf 3277077) (lf 86871620378758) (lf 86871620378758)) (node (lf 483379) (lf 123157382692916) (lf 483379) (lf 483379)) (lf 5436465227) (lf 13208364209916567371846)) (node (node (lf 1302559) (lf 3260747) (lf 1302559) (lf 1302559)) (lf 34638710399003) (lf 990910679573217476) (lf 129207851638955))) (node (node (node (lf 1351813) (lf 811059) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 1106053) (lf 56628003282983) (lf 56628003282983)) (lf 12416589985) (lf 139103322218653)) (node (node (lf 1812127763) (lf 141304359002337) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 12080021521) (lf 11879686315) (lf 11879686315)) (lf 972891882010476680) (lf 6913024035)) (node (node (lf 101715094446217) (lf 3457315) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538930286613) (lf 119860995244116) (lf 33538930286613) (lf 33538930286613)) (lf 16040714443) (lf 9076843046387410583718)) (node (node (lf 12819095707) (lf 3490135) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 136904298930389) (lf 16980484331))) (node (node (node (lf 237585) (lf 8121024568) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 15033171973) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 46730922074131) (lf 17249018081) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 16643981329) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 57731139264549)) (node (node (lf 102815008792731) (lf 3178801) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228325399) (lf 126458870415456) (lf 4228325399) (lf 4228325399)) (lf 1728595) (lf 15638257833)) (node (node (lf 15100813465) (lf 3424613) (lf 15100813465) (lf 15100813465)) (lf 11658900734477227884572) (lf 12765570287955625001034) (lf 1957999))) (node (node (node (lf 385041) (lf 208915598770268) (lf 385041) (lf 385041)) (node (lf 58826892337187) (lf 1105937) (lf 58826892337187) (lf 58826892337187)) (lf 14295802051) (lf 1008928926708908190)) (node (node (lf 117110136316053) (lf 3178761) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941189365801) (lf 138548666662936) (lf 26941189365801) (lf 26941189365801)) (lf 7315529805) (lf 130307766132933)) (node (node (lf 2214830101) (lf 3391803) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 139653681234026) (lf 66524279119913) (lf 66524279119913)) (lf 1744981) (lf 61030211084363)) (node (node (lf 15235113123) (lf 3342701) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 1810525) (lf 17114718415)))) (node (node (node (node (lf 1597575) (lf 15906709681) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 3506557) (lf 125906229469349) (lf 125906229469349)) (lf 12819308721) (lf 123709890977997)) (node (node (lf 270353) (lf 141304358953151) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 15704342535) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14564253893) (lf 8302034753247350751392)) (node (node (lf 13745439023113) (lf 3424537) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840787) (lf 136351522422836) (lf 3959840787) (lf 3959840787)) (lf 5302214727) (lf 13208364209366475784230)) (node (node (lf 6375612447) (lf 3260753) (lf 6375612447) (lf 6375612447)) (lf 32439015923739) (lf 990909030104334484) (lf 1062978719843958954))) (node (node (node (lf 188423) (lf 2023635) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 10200743941) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1153025970829394080) (lf 8265136760400524181660)) (node (node (lf 10134659219) (lf 17249067257) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 14227767313) (lf 11879686309) (lf 11879686309)) (lf 1044953874766004360) (lf 15772459235)) (node (node (lf 6789122479188201341064) (lf 3227941) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464594523139899412) (lf 128657088397396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 66527500755045)) (node (node (lf 14966841503) (lf 3440987) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 136903762026649) (lf 130307900350669))) (node (node (node (lf 9887797121271134814212) (lf 136905775456441) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678565896) (lf 15435874309) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161600707) (lf 69825364451407)) (node (node (lf 46732801155093) (lf 3195139) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 17046683665) (lf 11879702699) (lf 11879702699)) (lf 129207314800843) (lf 59930430971973)) (node (node (lf 120409073885339) (lf 3424565) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149973103820822) (lf 139653010145376) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 5704933395) (lf 16712016101)) (node (node (lf 2885984291) (lf 3359079) (lf 2885984291) (lf 2885984291)) (lf 16980091067) (lf 122610379350227) (lf 69826438324303))) (node (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 11274616839) (lf 58827831861283) (lf 58827831861283)) (lf 125908377182403) (lf 1843297)) (node (node (lf 7822230220957683957892) (lf 3244301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 116559507521576) (lf 11879702697) (lf 11879702697)) (lf 14027432139) (lf 1062977070778040484)) (node (node (lf 6241624093) (lf 3277117) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 51132995510293) (lf 61030076801099)) (node (node (lf 55528088969251) (lf 3482023) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 53332555816989) (lf 131407411994799))))) (node (node (node (node (node (lf 286727) (lf 9372022478413690945710) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 3506547) (lf 55528894341157) (lf 55528894341157)) (lf 12819325087) (lf 68725718605853)) (node (node (lf 1433745) (lf 140754468700348) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 12483354682) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172895966150788) (lf 1585320401457250336)) (node (node (lf 2080579607) (lf 3211535) (lf 2080579607) (lf 2080579607)) (node (lf 1450157) (lf 128654135607336) (lf 1450157) (lf 1450157)) (lf 14832771277) (lf 57731273482311)) (node (node (lf 10805813397) (lf 3342661) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 1531274456545656852) (lf 13355938164155175485482))) (node (node (node (lf 1089541) (lf 1153052362330144976) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248542881) (lf 121510733455517)) (node (node (lf 1450129) (lf 1153061708850118878) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 16912539772) (lf 7315234859) (lf 7315234859)) (lf 14564335813) (lf 1859683)) (node (node (lf 10330428900450345582600) (lf 3244315) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550824083) (lf 123157785346106) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 131407143526567)) (node (node (lf 6375596055) (lf 3473749) (lf 6375596055) (lf 6375596055)) (lf 105016045559987) (lf 6375923735) (lf 59930565189677))) (node (node (node (lf 1368199) (lf 135255098540210) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 12080685108) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033730115) (lf 1826911)) (node (node (lf 12013723795) (lf 141304224751841) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 15033573472) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979607107) (lf 15504007331)) (node (node (lf 7969822190145161560200) (lf 3162411) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 125358956118106) (lf 103915996881045) (lf 103915996881045)) (lf 15101206735) (lf 1621361843598295080)) (node (node (lf 10625473221738958618640) (lf 3375457) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504349) (lf 1117015867454554264) (lf 15906676941))) (node (node (node (lf 1417349) (lf 1153058410315186392) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 116558433779736) (lf 12819226795) (lf 12819226795)) (lf 1053962173263995074) (lf 13134568226422340206628)) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 139653278580836) (lf 3825639465) (lf 3825639465)) (lf 6107586579) (lf 15638241449)) (node (node (lf 11208532131) (lf 3211625) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 122610245066907) (lf 16040943847)))) (node (node (node (node (lf 548899) (lf 16040960177) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 3187075) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 68725987057741)) (node (node (lf 1695879) (lf 69826438225983) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 14630838362) (lf 129205167038635) (lf 129205167038635)) (lf 12027736546106338197510) (lf 123710025212065)) (node (node (lf 253975) (lf 3326223) (lf 253975) (lf 253975)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (lf 15906611405) (lf 61029808365607)) (node (node (lf 14832345237) (lf 3162443) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 121510599237781) (lf 131407411962059))) (node (node (node (lf 565253) (lf 1153052362061512880) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 57349) (lf 2751782947) (lf 2751782947)) (lf 12685025441) (lf 139103322218709)) (node (node (lf 1812111379) (lf 1148553160883421374) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 10201735192) (lf 7315234853) (lf 7315234853)) (lf 15637979273) (lf 6778806307)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538661834789) (lf 136351925076026) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 9076870068535266394310)) (node (node (lf 12819112095) (lf 3408215) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 188022797156374) (lf 68726792429613))) (node (node (node (lf 9740061023700435124228) (lf 139654621749478) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 6644359235) (lf 8523620447)) (node (node (lf 7748434236364146507923) (lf 17249050849) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 15436226662) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 1876069)) (node (node (lf 50031738707987) (lf 3309867) (lf 50031738707987) (lf 50031738707987)) (node (lf 846776247694688404) (lf 138553095848026) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712333) (lf 128108608659625)) (node (node (lf 15100813471) (lf 3514795) (lf 15100813471) (lf 15100813471)) (lf 68723570810925) (lf 51133398278171) (lf 139104127590605))) (node (node (node (lf 1679533) (lf 1153058409375531192) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 17046741118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953868503918561476612) (lf 140202699612367)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 126454038577176) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 128108474425541)) (node (node (lf 1946378261) (lf 3522871) (lf 1946378261) (lf 1946378261)) (node (lf 8120639529) (lf 139653412798566) (lf 8120639529) (lf 8120639529)) (lf 14698569923) (lf 16712016041)) (node (node (lf 11476983971) (lf 3441003) (lf 11476983971) (lf 11476983971)) (lf 16980091053) (lf 999920078253801626) (lf 17114718439)))) (node (node (node (node (lf 1597573) (lf 17248936145) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 3416479) (lf 125906229436579) (lf 125906229436579)) (lf 12819341489) (lf 105180088500219139439820828)) (node (node (lf 927837191354318982) (lf 1720444884026638398) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 15301927012) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 86871553228934) (lf 3326229) (lf 86871553228934) (lf 86871553228934)) (node (lf 417827) (lf 125356405981236) (lf 417827) (lf 417827)) (lf 5436465223) (lf 13208364209916567371814)) (node (node (lf 2214846491) (lf 3342667) (lf 2214846491) (lf 2214846491)) (lf 33539064487963) (lf 8117540287063797563540) (lf 1071986469458690250))) (node (node (node (lf 1613957) (lf 679987) (lf 1613957) (lf 1613957)) (node (lf 6912548903) (lf 1187845) (lf 6912548903) (lf 6912548903)) (lf 855787295642878112) (lf 139103053717709)) (node (node (lf 3422740499) (lf 17249067261) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 1044949476048404616) (lf 7181459523)) (node (node (lf 119307280490633) (lf 3522851) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464596172608782372) (lf 123159530176596) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 9076870068535266164902)) (node (node (lf 14966579355) (lf 3539287) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 123709622493337) (lf 15906726093))) (node (node (node (lf 368657) (lf 991288) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 15033475168) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161584323) (lf 6376087631)) (node (node (lf 46732801122323) (lf 2105569) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 16644186232) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3211569) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228276247) (lf 128657893703776) (lf 4228276247) (lf 4228276247)) (lf 696403) (lf 16712016103)) (node (node (lf 8264866511433774596240) (lf 3457381) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107381) (lf 12765570287955625000986) (lf 69826438324327))) (node (node (node (lf 647185) (lf 208915598770236) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 1187975) (lf 58827831877675) (lf 58827831877675)) (lf 15369543875) (lf 1144037465621479582)) (node (node (lf 117110136348821) (lf 3227913) (lf 117110136348821) (lf 117110136348821)) (node (lf 1369121227842879504) (lf 139648178307096) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6241755205) (lf 128108474179749)) (node (node (lf 4093911069) (lf 3440955) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 138555109113976) (lf 66524279119897) (lf 66524279119897)) (lf 51132995625029) (lf 61030211084331)) (node (node (lf 8338730055520019054755) (lf 3211631) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298010295745849426076) (lf 53332555817045) (lf 17114718383)))) (node (node (node (node (lf 1335443) (lf 17248919761) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 3539325) (lf 125906229502117) (lf 125906229502117)) (lf 12819308705) (lf 139103322218715)) (node (node (lf 401425) (lf 141304358756543) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 15704580202) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15637995717) (lf 9445746397716005191840)) (node (node (lf 10330320810210796666888) (lf 3490073) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550840499) (lf 138550545711156) (lf 12550840499) (lf 12550840499)) (lf 6375989323) (lf 131407277777123)) (node (node (lf 2080595991) (lf 3342673) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 1071985919098699946))) (node (node (node (lf 319495) (lf 2023603) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 1153025970560958624) (lf 9298167940976811344028)) (node (node (lf 10403094675) (lf 17249067233) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 14228267092) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 15369789635)) (node (node (lf 7969714099905612644488) (lf 3227943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 136353669906516) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 57731273498665)) (node (node (lf 8191210140627843104918) (lf 3490139) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 16711950553) (lf 130307900350637))) (node (node (node (lf 1286289) (lf 136905775325369) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 15436128358) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 69825364451359)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 17046839422) (lf 11879702695) (lf 11879702695)) (lf 129207314768067) (lf 59930430971941)) (node (node (lf 102815008776339) (lf 3473717) (lf 102815008776339) (lf 102815008776339)) (node (lf 1396146674166186006) (lf 126459138850916) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 745555) (lf 1908965)) (node (node (lf 6644080675) (lf 3408231) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 122610379350219) (lf 69826438324271))) (node (node (node (lf 647199) (lf 141304224653533) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 11275395112) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14295867589) (lf 1585320401457348688)) (node (node (lf 7822230220957885309060) (lf 3260685) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702697) (lf 119858042454056) (lf 11879702697) (lf 11879702697)) (lf 13758980293) (lf 1044961022799544484)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 1531274456545771588) (lf 61030076801067)) (node (node (lf 55528894275619) (lf 3359091) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 51133398294605) (lf 140203773485263))))) (node (node (node (node (node (lf 548871) (lf 16040960233) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 3539315) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325179) (lf 53332555767885)) (node (node (lf 1695889) (lf 139104060407996) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 14227767303) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 1585320401323032608)) (node (node (lf 2080579607) (lf 3244303) (lf 2080579607) (lf 2080579607)) (node (lf 1450153) (lf 136350717116456) (lf 1450153) (lf 1450153)) (lf 15906513101) (lf 61029942616103)) (node (node (lf 12684894365) (lf 3162439) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 121510599237843) (lf 131407546245323))) (node (node (node (lf 73733) (lf 1153052362330144944) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 3473791) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685090993) (lf 139103053766861)) (node (node (lf 1712273) (lf 1153061708850118846) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 17046683655) (lf 4094042157) (lf 4094042157)) (lf 15638077637) (lf 6913040483)) (node (node (lf 119307280507029) (lf 3277083) (lf 119307280507029) (lf 119307280507029)) (node (lf 837768498751226002) (lf 125356808634426) (lf 837768498751226002) (lf 837768498751226002)) (lf 14027448523) (lf 135805726941351)) (node (node (lf 6375858207) (lf 3490133) (lf 6375858207) (lf 6375858207)) (lf 105016045559979) (lf 188022797254726) (lf 68726792478797))) (node (node (node (lf 1630343) (lf 17114800375) (lf 1630343) (lf 1630343)) (node (lf 1035920284480454790) (lf 12482723845) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5570601027) (lf 6510338139)) (node (node (lf 14161207443) (lf 17249050873) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 15301640209) (lf 1433647) (lf 1433647)) (lf 12175256455500821782594) (lf 15772442819)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 126458467762266) (lf 846777897163571364) (lf 846777897163571364)) (lf 1712335) (lf 15638257893)) (node (node (lf 10625756950164884652048) (lf 3408225) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860085) (lf 1794139) (lf 15906676909))) (node (node (node (lf 1679493) (lf 1153058410315186360) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 16912449541) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 117108257235091) (lf 3416479) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 13134550210374361710628)) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 128658296356966) (lf 3825639449) (lf 3825639449)) (lf 14698586323) (lf 2040041)) (node (node (lf 11476967587) (lf 3228009) (lf 11476967587) (lf 11476967587)) (lf 12685058221) (lf 122610245001371) (lf 17114718443)))) (node (node (node (node (lf 9518817198302440767492) (lf 17248936169) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3219847) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 68725987057693)) (node (node (lf 1433759) (lf 210015244632158) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 15033171975) (lf 102816082649251) (lf 102816082649251)) (lf 13893165251) (lf 123710025113761)) (node (node (lf 87421443301523) (lf 3178773) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 116560312827956) (lf 3557187619) (lf 3557187619)) (lf 8707854109071898132676) (lf 56631493189671)) (node (node (lf 14832607389) (lf 3195211) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 119311307415701) (lf 131407411962027))) (node (node (node (lf 1122437) (lf 1153051262549885104) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 1105925) (lf 56627600613411) (lf 56627600613411)) (lf 17248526513) (lf 123709890928797)) (node (node (lf 3422724115) (lf 141304359002361) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 11274616849) (lf 7315365933) (lf 7315365933)) (lf 15638143185) (lf 7181492323)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661834773) (lf 138550948364346) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 9076870068535266394278)) (node (node (lf 14966595743) (lf 3424599) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 1540282755110715414) (lf 13429720636300764741676))) (node (node (node (lf 11342651529) (lf 2039929) (lf 11342651529) (lf 11342651529)) (node (lf 31338833174565) (lf 14630469637) (lf 31338833174565) (lf 31338833174565)) (lf 6644392003) (lf 6510338079)) (node (node (lf 1220629) (lf 17249018081) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 15704342545) (lf 4228243499) (lf 4228243499)) (lf 129206509478091) (lf 59930430972003)) (node (node (lf 10404224882845128286226) (lf 3457325) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 139652607492186) (lf 846777897163456660) (lf 846777897163456660)) (lf 15101206733) (lf 16712016103)) (node (node (lf 10805813401) (lf 3375461) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 52232909905995) (lf 139104127590573))) (node (node (node (lf 918828892453732484) (lf 2072701) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512599404548) (lf 140202699612319)) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 128653061865496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448837) (lf 130307497681093)) (node (node (lf 4093878299) (lf 3309881) (lf 4093878299) (lf 4093878299)) (node (lf 8120639513) (lf 136355146301546) (lf 8120639513) (lf 8120639513)) (lf 14698569875) (lf 1925227)) (node (node (lf 12013854883) (lf 3457387) (lf 12013854883) (lf 12013854883)) (lf 16980091037) (lf 990912328639266970) (lf 16040911055)))) (node (node (node (node (lf 1204359) (lf 16040730801) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3441021) (lf 99517413531813) (lf 99517413531813)) (lf 12819341473) (lf 105181121531399715726917660)) (node (node (lf 1187857) (lf 1720444884026638398) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 15435874311) (lf 837765199746654370) (lf 837765199746654370)) (lf 1035941177349128326) (lf 123709890896033)) (node (node (lf 1253401) (lf 3375385) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 126455917625396) (lf 417811) (lf 417811)) (lf 6376005711) (lf 13208337187768711561254)) (node (node (lf 2214846487) (lf 3178833) (lf 2214846487) (lf 2214846487)) (lf 34638576115755) (lf 990910679573217428) (lf 1071986469458690218))) (node (node (node (lf 1105927) (lf 203416228479026) (lf 1105927) (lf 1105927)) (node (lf 6912532515) (lf 1089553) (lf 6912532515) (lf 6912532515)) (lf 1153025970829459632) (lf 139103053717661)) (node (node (lf 3422773267) (lf 17249067257) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 1044953874094915720) (lf 7181459491)) (node (node (lf 119309428007061) (lf 3178789) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608782356) (lf 125358553464916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 9076870067985174806694)) (node (node (lf 12819095703) (lf 3359067) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 16711885013) (lf 15906726061))) (node (node (node (lf 630801) (lf 8121024568) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 15301640197) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235326147) (lf 8523604059)) (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 16912449553) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 59930162520101)) (node (node (lf 102814874558611) (lf 3375413) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228177943) (lf 136354475212896) (lf 4228177943) (lf 4228177943)) (lf 6107603027) (lf 136904835915945)) (node (node (lf 1335331) (lf 3506533) (lf 1335331) (lf 1335331)) (lf 12685107373) (lf 12765561280206010400794) (lf 61030076833871))) (node (node (node (lf 253959) (lf 208915598639164) (lf 253959) (lf 253959)) (node (lf 58827026554915) (lf 10200743943) (lf 58827026554915) (lf 58827026554915)) (lf 117111747289283) (lf 1144037465621381278)) (node (node (lf 6641530511650192507012) (lf 3178765) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 98967321215016) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3522875) (lf 4093878293) (lf 4093878293)) (node (lf 66524279021593) (lf 139654620758136) (lf 66524279021593) (lf 66524279021593)) (lf 51132995624981) (lf 59930565173323)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 53332555817037) (lf 140203773485287)))) (node (node (node (node (lf 1597587) (lf 17248919729) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3359103) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248542905) (lf 123709890977949)) (node (node (lf 663569) (lf 140204310388927) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 16643981319) (lf 1417261) (lf 1417261)) (lf 14564335815) (lf 9445746397716005126304)) (node (node (lf 10330428900450345598996) (lf 3522841) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12148170915) (lf 139650057355316) (lf 12148170915) (lf 12148170915)) (lf 7449731147) (lf 131407277777063)) (node (node (lf 4228112411) (lf 3375445) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 6376022087) (lf 1941613))) (node (node (node (lf 581639) (lf 1859795) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 11274616837) (lf 127004935774371) (lf 127004935774371)) (lf 1153024871049330848) (lf 9298167940976811278492)) (node (node (lf 12013707411) (lf 2105599) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 14630469649) (lf 12684992677) (lf 12684992677)) (lf 58829979623499) (lf 15369789603)) (node (node (lf 7969822190145161576596) (lf 3408169) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 138552693194836) (lf 103915996995733) (lf 103915996995733)) (lf 1513254010252525584) (lf 66527500754985)) (node (node (lf 1318945) (lf 3277149) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 15101272217) (lf 139104127639757))) (node (node (node (lf 1417361) (lf 141303956185305) (lf 1417361) (lf 1417361)) (node (lf 101716168335525) (lf 15704342533) (lf 101716168335525) (lf 101716168335525)) (lf 14161633475) (lf 8523604047)) (node (node (lf 83417800140907063963435012) (lf 3227907) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 92369177608216) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 57731139018789)) (node (node (lf 120407194820755) (lf 3506485) (lf 120407194820755) (lf 120407194820755)) (node (lf 1396149973103722518) (lf 128658162139236) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 680003) (lf 15638241449)) (node (node (lf 2886000675) (lf 3424615) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 122610379350171) (lf 69826438291535))) (node (node (node (lf 647215) (lf 139104127525053) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 12080021511) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369609413) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (node (lf 1450159) (lf 123156577386536) (lf 1450159) (lf 1450159)) (lf 14832738507) (lf 1062975421309026468)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 1531274456545771540) (lf 13355938164705535475786)) (node (node (lf 29140078370853) (lf 3391859) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 68725718605909) (lf 140203773485231))))) (node (node (node (node (node (lf 286739) (lf 17248936173) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 68725987057749)) (node (node (lf 1302663) (lf 1153060608667254972) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 14228185172) (lf 102815948431523) (lf 102815948431523)) (lf 6912794691) (lf 123710025212121)) (node (node (lf 204823) (lf 3260687) (lf 204823) (lf 204823)) (node (lf 1466419) (lf 138549740404776) (lf 1466419) (lf 1466419)) (lf 14832738501) (lf 57731273252903)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 119311307530389) (lf 131407546245291))) (node (node (node (lf 172037) (lf 1071986469257216176) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 12685090977) (lf 139103053766813)) (node (node (lf 1204243) (lf 1153061708849987774) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 17046757502) (lf 7315267629) (lf 7315267629)) (lf 14027366537) (lf 7181475939)) (node (node (lf 101715631349911) (lf 3326235) (lf 101715631349911) (lf 101715631349911)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 131407143297191)) (node (node (lf 10805829787) (lf 3539285) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 188022797254678) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 16712130791) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 12483338298) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 12013756563) (lf 17249050849) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 15302008932) (lf 3288719399) (lf 3288719399)) (lf 12175328513094859710530) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 128657491050586) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101206735) (lf 136904835916005)) (node (node (lf 10805829789) (lf 3440993) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 52233044189211) (lf 16980484301))) (node (node (node (lf 1417373) (lf 1153058410315055288) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 140202833862863)) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 123155503644696) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 13134568224772871192612)) (node (node (lf 1286173) (lf 3473719) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 136354877866086) (lf 8120639541) (lf 8120639541)) (lf 14295916739) (lf 16712016041)) (node (node (lf 12013838499) (lf 3359083) (lf 12013838499) (lf 12013838499)) (lf 12685058205) (lf 999920078253867210) (lf 16040943823)))) (node (node (node (node (lf 1204357) (lf 16040927441) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 3375485) (lf 99517413499043) (lf 99517413499043)) (lf 1144019321196232862) (lf 68725718556749)) (node (node (lf 1695903) (lf 210015244632126) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 15033491552) (lf 129204361715875) (lf 129204361715875)) (lf 15503777987) (lf 141302345490593)) (node (node (lf 83573018345606) (lf 3227925) (lf 83573018345606) (lf 83573018345606)) (node (lf 3557187603) (lf 119858847760436) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 61029808136231)) (node (node (lf 8117414157133615939732) (lf 3244363) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 121510330671253) (lf 131407411765419))) (node (node (node (lf 1220741) (lf 811091) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 1089543) (lf 3154452519) (lf 3154452519)) (lf 17248526497) (lf 139103322218701)) (node (node (lf 5570207763) (lf 17249067261) (lf 5570207763) (lf 5570207763)) (node (lf 90673421238059478307651620) (lf 11275477032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044953874766020804) (lf 6913024067)) (node (node (lf 119307817394325) (lf 3391779) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140480991253) (lf 139650460008506) (lf 29140480991253) (lf 29140480991253)) (lf 14966972619) (lf 8781695141208057757862)) (node (node (lf 10671579287) (lf 3473751) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 15101272277) (lf 15906726117))) (node (node (node (lf 6198790635083801870468) (lf 991336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 14630821978) (lf 57727112241161) (lf 57727112241161)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 29138736029715) (lf 2105593) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 15704662122) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 57731139264581)) (node (node (lf 10404368998033204142098) (lf 3440943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228325427) (lf 125359358771296) (lf 4228325427) (lf 4228325427)) (lf 1843409) (lf 1908967)) (node (node (lf 15100813469) (lf 3391845) (lf 15100813469) (lf 15100813469)) (lf 11658617006051033448476) (lf 52232909905947) (lf 9298226494919463764140))) (node (node (node (lf 253969) (lf 68726792364093) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 1144037465621479630)) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 136349643374616) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 125909316706469)) (node (node (lf 6241361947) (lf 3359035) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 138554169589866) (lf 31339638497305) (lf 31339638497305)) (lf 981901281160872082) (lf 61030211084387)) (node (node (lf 15235080355) (lf 3309933) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 999919527894007962) (lf 16040911023)))) (node (node (node (node (lf 1335431) (lf 17248919785) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (lf 17248542909) (lf 123709890978005)) (node (node (lf 139273) (lf 141304358953183) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 15436144742) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14027382981) (lf 9445746397716005191888)) (node (node (lf 18143619768341) (lf 3408153) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 128654940913716) (lf 3959840803) (lf 3959840803)) (lf 7449747535) (lf 13208364209916567142438)) (node (node (lf 4228128799) (lf 3211601) (lf 4228128799) (lf 4228128799)) (lf 34638576115739) (lf 972894631594852500) (lf 1071986469458493610))) (node (node (node (lf 73735) (lf 2023651) (lf 73735) (lf 73735)) (node (lf 6912598055) (lf 1187973) (lf 6912598055) (lf 6912598055)) (lf 1153025970829459616) (lf 9298167940976811344076)) (node (node (lf 5570256915) (lf 141304358969569) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 12483436602) (lf 15906218155) (lf 15906218155)) (lf 1044953874766020744) (lf 15504023779)) (node (node (lf 119309428072601) (lf 3195173) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363446580124630417428) (lf 126458065109076) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 1908841)) (node (node (lf 14966579351) (lf 3391835) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 14564368537) (lf 139104127639781))) (node (node (node (lf 630813) (lf 141303956300009) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 15301910628) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624729795) (lf 6376087583)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 16912621692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129206509461699) (lf 55531981545509)) (node (node (lf 120407060603027) (lf 3391797) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103820838) (lf 138553498501216) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5704933443) (lf 15638257833)) (node (node (lf 2617548835) (lf 3539301) (lf 2617548835) (lf 2617548835)) (lf 12685107357) (lf 12765570287405265141786) (lf 61030076833839))) (node (node (node (lf 647175) (lf 1711436585126035516) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 10201653272) (lf 58827831894059) (lf 58827831894059)) (lf 125907840311491) (lf 1144036915530023070)) (node (node (lf 7822122132367603810436) (lf 3195149) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 102265856147496) (lf 11879702701) (lf 11879702701)) (lf 7315628109) (lf 1062977070778040516)) (node (node (lf 6241361941) (lf 3178813) (lf 6241361941) (lf 6241361941)) (node (lf 11511308765289616048152) (lf 139654889193596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 46734814781461) (lf 59930565173291)) (node (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (lf 8523341883) (lf 68725987057755) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 15906513073) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 3383707) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819243169) (lf 121510733455565)) (node (node (lf 1187977) (lf 140204310257855) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 16644104312) (lf 3020251173) (lf 3020251173)) (lf 14027382921) (lf 9445746397715736690848)) (node (node (lf 10330428896601853558792) (lf 3162395) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (lf 6375989319) (lf 135805324288167)) (node (node (lf 6375596059) (lf 3391829) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 6376022039) (lf 68726792478821))) (node (node (node (lf 1122439) (lf 1859763) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 11275378728) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 9298154428528259072156)) (node (node (lf 14161191059) (lf 17249067233) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 14630920282) (lf 15906218149) (lf 15906218149)) (lf 58829174300739) (lf 15772475619)) (node (node (lf 7969822186296669536392) (lf 3457321) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447589) (lf 139652204838996) (lf 103916265447589) (lf 103916265447589)) (lf 14027448525) (lf 66527500738601)) (node (node (lf 53328528793625) (lf 3342685) (lf 53328528793625) (lf 53328528793625)) (lf 1548349) (lf 136904298930329) (lf 139104127639725))) (node (node (node (lf 1679505) (lf 141303956054201) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 15704563818) (lf 92919941079177) (lf 92919941079177)) (lf 8338874188302428700867) (lf 8523603999)) (node (node (lf 83418980732527781374738436) (lf 3260675) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 98966247473176) (lf 16040468655) (lf 16040468655)) (lf 1053955576194228418) (lf 59930162274341)) (node (node (lf 120409073901723) (lf 3522869) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149972701069334) (lf 136354743648356) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 679955) (lf 16712016101)) (node (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (lf 139100906021045) (lf 121510733439179) (lf 69826438291503))) (node (node (node (lf 9961593105864873607174) (lf 140754468831452) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 12080701492) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15369674949) (lf 1585320401457348640)) (node (node (lf 1677910035) (lf 3326221) (lf 1677910035) (lf 1677910035)) (node (lf 11879686313) (lf 125355600674856) (lf 11879686313) (lf 11879686313)) (lf 15906480331) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 1531270608053633044) (lf 13355938164705535475754)) (node (node (lf 55528357437477) (lf 3424627) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 51133398294557) (lf 140203773452495))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17440a3814b098612f45c7498b9416262a685c45109f6120a684c5650bd131364648d07186e1f1c6264d079106220431a8c8e9a0b1a943538b670fc62db2648c54d192130de1f68c369a07141428086f69a031fbc120872c99fb33f467fc62f0f9621fa67ecc5510fe22043188c3699f72f2c26e4cf98a1601b431887ce99ef141c2414cf58fde20aa679c05d00be02943e7882c99db33a43e587cd19d933c635b86fa99df33a43e487c719db279c0368ceb87da220a674c87f11020fac4f34b9d835206d421c49e78c4e2e72292c5310a4a20aa2e6c879141e23bc4f389fb0efa173441a4ce78fe233962a2882a99c716f434f4ce187d20d1a66fc4910e55337641e859699b70efc41f834697c31fbc5f04cd98e9e1cb263ac1870a1631d266bc3050869334e23986fa99a31e7437b4ccf88fe166a665c3f7190932ee15e806c98c71a8c113872c983f0e0c4334bef94c2307c665836119a2334c5f78a4106c6318a5f7c1071472333c015802717de29242a98cbb0afd33564778a1d1129334e0838a3919a2333c1b0886699a30d840838cc31471321e4388c5d9846283a60fca61199631745208107147200a4013838919a2211c52c8309066e256c4ae88e911d6274c4d28c8710d61cdc60f875f14a933460838a39071221944338ccf9976321e2dc8c86999b1f945e94ccb919e2982664ca1510e1331e4778a1d1909331650f89cc98db30342d24c65941226b262ec10714720e0c0148025119e330c39b8c6518f2211c5f78a59149231744cf89a311ca23a449e89d3183e29543b08a3d04660952632c10714720e0c66185b90b7e29245288c6518d9330e2e0886a99832eac2d24cbf943e26a2632c99f11ca319265dc9a311d2274c65d4bef907628cc01180f117de0d1c15e8348997b2fc44e64cbb8e6e1d343ac8a59183e295265cc7c9196f0fbc4404cb58d72210a659c6b90f5e1be228bc5150a2d32c61bc8c5e995f0de46204c538056009c6294cad86360f4c1a2490b86f20c1421948e380fe238c4854cab878a0e72654c55b0c8a174a653c83f0f2931b6519802b0052009c01185830be2181c532888310fe0efc1f483ed07d61e74520806d06761f2c2bf895b14aa20bc47489d30dcd319649e8029004a1cdc6368c64994b1f744464ca38c862242650c3df1109327e0b083bc993b1f0c036494187d2220a476c8ed1281326e61189cc9933323443a4c9792aa0cda60fc02b0052307a64ac47f0ded324e3e3882c99231f0c4164c8f8f8e31d2646cb7d12b1322e5be89a099131a9438a4c8798ba2922642c64b1121320e3ff88a29903223463fcc23138531f61738092973f2e7c50e4c7b8e9a218a28bc517111925de4bb83d098f30df443349579426255a63bca13139d31d63e4806c9237272c48d4c0b9816223a639c76510c531c63e9871898df11ec2c8491f9416247a636c74d0ece29641198a3c98d72244291888e98d30c6c1db4c6780fe053c4818921941a2482632c25518c71d9c51e44c98992117a630c5a50a42223262fc30508753176015802718b7154c2bf493f91d224fa62cc83512aa287c4fd4c5788ea164262ac7cd00d9314e303858298a30e1c4324c4f8fd62292626c63310fd312e5098a10980700ac0138c0298932e2c4aa4c47880a2e12622c8e513b5310e1ef888098830c1421e4c3f89b617ba4afc8ed12bd30f61c38c3b860a09aa61cc7c1105930de1f5806c986b23ac4d24c3393a627e44d14c31866e30be4d28c2d93962572615ca13133d30a65d9895a984f1f044404c2586f208641324c23943e2872610c5f710e9307e35286e49277281c49d4c1d873625be477896e983722cc43f4c198052009c19b4c1788fe12e260ac74710c5304e3db8880982316d44314c0f891216942918710981b26b4605ca09144530261be8c07919e21924c3ca07130d301635688348ca7156c32984890b49300e2aa857e98031fac4154bff87d210f25fec8cd10c52fee4598bf987d222024a4c9f512912fde18583c506652fd6184836304660cdc38a8bf392aa2fc650f89d897df20ec41c85950b2e0d1c0c68bed8a0e01b25f5c6a50dc51636240858d06960f9c1f2806c97d3155441a4bcb89fa2f2a5f3c98b141625fa5f2c6fb0df214243e2806c97ab14d45ea4be385261e6a5f0c7ed01252f7e3f1879a97bb267c4e7857f0dca03340fa834a97b71a9c3cf877c97b3283c5ebca1f13cd2f56175809297a7211445a88a297a31b0c0104bcf89fe0adc0364bcd8b4e041c5734bcb89fe21fa5e4c841075217a25e3c7f1115e228a5e2c10b02122ef25e1cae701b22c425e0c3570e262efe4b389df93f2277a5dec235046e2e065c0800c977703342be4bb9876e06e42f44bb782c217a25dac403076d2ece47489d29763041c1ac4baf84660d5a5d6c5a70afa2eae5cf89a89753142c3c94ba7876e20ec4524ba591ca255c19a4ba390921afc4214ba1906e1e4a5cfc8ef13392e36006820317192e76312806c97370f8c5c44b9986420c8c0104b978f2a1e6c16084ff00d92e5648188db80b2236c47b4b9391aa00325c8c6c509b61e625c7c00d171b016446a8a0b11e92e2e50f896097131efc3de806c970f136433585e6970b0c6c1e983b697070fdc4474b8180fe2364506890296ff240c03f4b7d91ce28525bdc45508a21e4a5bcc0f10b2d) (q (ReplayFast.packedGroup 6 0x32141a888529b0f0d9c42a4d7d8b7a2b0a43bc6cb014a028c02f805d1afa21dc3e78d8115a6358439b88cf1059360e1c088649ac32b3c35380a70b762b0c56b86e313a2239c50a88710c0e35826a6c1bf0d0521de6c188af0d96045443b8d831a9a2b4c02d8a371106162c07d80f70036007405f831f1b0e210c4248acb1b1b0db46c5c73910a9361e364874f1a7d353602d8a37108a22b4441858b01f603dc00d801d017e0c7c4218d4d0d91360e56780a71afa2324353811510ee361c6c58d8311053616052809f1b09360e02f805b1b05362e56786a7014e045443b8d7d1192361c042808100be016c51b88830b1603dc00e80bf0176137c33a85ee9b0f361c55f8d898c36220a6c3c0a50142021404085c51b0e162c33b869c9b0f171456d80cd0d960294050809f010a020402f805b146e2aec07b8555003a120c33b86550d3a17c42be899d134623bc47489a913a6169437184851b0b1cdc2594d838b1618e26c0c36d10a535f643b8115159e1e743cf8ad71afa230446388850b16170a6bfc4df0bdd35f643b879d159e1e7c4408ad69a8322bc4404877959e21dc3cf8ad707d235026aac5530af9350643b8d5515a62acc1b98855159e1cdc6a048779aaa2b4c05388771a422aca43bc3bf159e1a9c1a183411af61b8c4e888e7142a21da6bdc0a3013e1cdc39f826d155d35e62dd8ac29aeb137c2f64d55877e355408a88c10eca35d26bbc233155d35d636580a5013e0214539805f00b628dc2da80fb01ee0d0400e88650906211c24a84b29adb1f4c3884d55819a2b3c56b879f0b762b0c6aa8d609ac7192c4464d558aa6181c2be8d47991621e24cfc99d11de27ec6a540a7933e2b4c053838706fa2abc1008ab2814f267c56981f51a8e2abc1008ab3195a029c39b8d54814f07d44cf8ad31a8e2abc1008ab3195a029c6aac8cf10bb028c05080830102219421d8845081d029e0fa899f15a6351c557820115661b2c05180a100be017442e843d07d21f3c3a6899f15a6217455780a711ca276c56786a7014a028c56588291aa71f446a7c2330e25351e051809f0ece09b25becb7d13a134be39c884e9a570fd41fb843907b22ada5eec737109d273e3e98712933f07d4051809f11ea2abc42787371a8d23d639f885f86d62152053c85f15a634bc557873f1a56029a46ac55d1725029e053885f15a634bc557873f04022acc0fa88d515560dd442a48d7820e047a43bc3e910ed2356050809f010229cc078834902720c7c08948779ada2b3a053c85f15a634bc557873f04022acc0fc81ff142227f44e7899f03ea2b3c3538abb0aa6358c6a48877014e35d41a240a7959e267c4fe8a111a5e2abc0ff81f904022acc42f89cf15a61cfc55d8d6310ee1a9c2a98d4903ea29bc5198095010a017c02d8a371aa62b5c6a78aab1aa217c46bb834b17ba03dc233801d014e02fc05d800d09be235446b88f500b217fc2f68abe9aa3358c6aa857d08ce35426bbcacf03ea267c4e78a111a5e2abc0ff81f904022acc42f8ad30e7e1a9c4fe8abb0aa635246b188771aeb354c1f48ad69aaf231c43f4d5395862aec6b185530d4e29bc519809500b628dc3cf86e108ce16f45558d510afa184402c88f511ae235400680a701ee0d2c1df8d6a90ef1a9c55d85531a9207d433c85c31aa615ec2be86df019a0d241a58d4f077e21dc56b4d538d4e154c6a48a6f14660254303860915ae016447a88d711aa353c6ab84671aa5353e09a8d4f069535ce30388709ae3231c4434d6f9192221a6b6cad71ad71e7c4394d6984661c526b3c0ff023d35962ab8559171d358e35387a108d21b826aac6a70dc2160c2bd87a11ac9217e6978aaf04022acc4fe899f03ea355442f8d629acb155c6a84d63959e355c6b0c5b51575357e3a68d5d918221926adc1211ab3258450f89149aaf1a9c2a98d490afe03341a4485f90be21842da8abb0aa6355a688c0a5014634426abcacf0d4e1b2c051857f1a9203341a58d4b156e0f7c6794d559a5e2abc0fc81ff13fa267c56786a714de28cc04a85b50b76170455d8ac3155611a423385531aa215f4304805911ea235c46a8d53801a0c5441a4d5194de28cc04a80d101ae2e3a6a7c3df1a962ada6a6c74d1a7d352e18888349a930c1c41a4d2f83ea028c04f8d2f159635245698755070e09b2605c357181625926a4cd2f159607d4051809f0ea2351e1368d4586c2214a6a1c1071555350605280a30f3a1e7c41688c915ad236650688d8972b2e5403f4d3f814a028c02f805d0fd6300469cc7cf104d34c6083835a9a5f267c0fa8d311a5e34e442f8d3d909e2b4a69dc7830efe13ac2624d398146027c3b4826c9a6f0e041364d2f933e02940518d311a5e1e7469ac769105934ce06a83349a6307d4051809f0e6e1ce436e826d15a60e042da85c115662aec5558c5b81b2316a697c9cf03ea2b3c35386e108c21c0405280a3013e02140418a730ed2099c2598249003e1252600c0a5014622bc6004d2d91ea0162695c36110a934a639b882c9a4f190c34e4d2586ce214a691c8c9087134861b988529a3f101421c4d1d8b822aac68dc5531a3303642be4d178b4a15fc68ac48508c212ca5c9c8d71725344e1b688549a231e744164d0f81b20cd267dcc330af5177e03f87e1121227044fb445d9086117467d85df10fd343613982790ba6) (ReplayFast.packedGroup 6 0x1e743704dad81b20cda6d5c309188b08cc41a8713188a27f26d4ca2312cb28244b24da78eb22b1a6d2ca231b4728244ee4d9d87ee22525f4c7b110050cfe05180a106c22ffa062c0850102031419f8674818b017c02d80c50c82198c31f40c5818a211444b889f15a6028c0508d4508750316040833f17d2190c53980c51b3a2b4c2e18da3063e044c42980a30142027c1b08139067a22cc21e4da3956634945694d9d8be204ac4568d1d8eca2192095c5c102551c6e3e086f88d0f017451b81e7043904ae55d8aab175a154c6c88d1c81f726c44e58968818b031442186a30102021419f86710bba2fa432180a3014229cc51b88b30d0e2b2c38d86bb0d7a008407d8ad30b8604ac21e83e915660d9c6ce412b826a04ac06540fb9576154c0408a7300b628dc6d1838906fa044407d80ca9b4722cc05180a1087610f443283f5080a0fa43b08ab715662abc1198363061636666a5835713fa284c4b1471b9b321c6c6d0c76515a51c6e19f88b317d221342e18d49158e22cc050809f10ee1b2438d813906c236725d1c30913f723bc4fd88348e37020453981128d93006c00e86c88d0f22cc42186a31576154c5d186b70d0e2b1c43b80cb01fa34fc38d88a5080a2adc2d38d4b1b3f26ac50989fc9b33029404f8bd108b611542594bd1814a027c0428a7300be28dc24a8483096523a645687370e7621945578d4907160e044748aab01b22aca343ca73146e1b045e8433f8d0e0cfa22ec82b105a1fac3e08acb0e722b1a19fcabb08ba2b4c19f86430be236646c08aaa97d32fa455d845d15a60cfc32185f1010a020402f805b0cea19046cc8aab06da367605280a30142215439b882b105a228443e84389b33154c05280a1013e050409d8361019a35544ce88ef1352169442a84850e6e12da5f4c0850102017c02d86890cea22cc320445d810a020402f805b08ba1a2433a88ad0c81117655d809f067e02845f481411556219c2a986430be20214040883b108a19d433b8d8f0c3626a456b88ef133a283c6aa845d1afb0efc43a4d5187a6103a5f4cabb0c8617c45f48389155523ae19b895d11d626946aa4cc1998235525f4c37d11ca2aca5d6c37d156523962a985d981b2239219fc0fd1576190c2f880a1013e17645598bad15a60cfc06680d9155635140a14bad957617c432185d9156603f42a98be9155603645d64be98142027c0408a73022602e41c481428bb3028404f808114e617645f48ad302220e0c0a14be981fa154c05280a1013e020453985a7135223bc4ce857b08c204440a1836110aa1cdc25c45d981fa033419fc553175903162f88085010229cc02f805b0bb218fc33b86391afa22c43438d99067e031405280a1013e29cc51b8be9155604ec05f802108b2114c2584be9957621045f480a3014210e41b088410c86020c02e83f51aa226c44758969020e0d646a48311052e0eec55b4d9791de26a46cd4d519b362aea5f4c5530c86028404f814115561174472cd911aa9117606680d9068e2aca19fc5d900be016c31c86870c7e02040428677116235f455f8841107a20e455d86430be2028c050887d1b3a365c555843b114a1f44042845d1b3626a4477899d067e346c559433f935623944db855314de28cc04a808300ba0f7c19f8ab7052a1e645678d0d135623944fe89e9135223bc4e6899d0af6118437e8ac70d4e2fa43bf83170db21e8c6a84d9b8aa6363a6ccc08100b603240b24d979576028404f808114e6365c6cc8d9a9b2f028404f808114e6366c2a980a1013e03346cb4d9d814a028c45088289b2f35541a0899d028223bc07e8d969b3704ec062c0c50225366602d8a37017e03e26c8cd911339365e4d485a69a2f345c19a4d7d803e006c2ec856e9af310444334d49814a028c3f287b11051276656786a7014e1d946be86e3139a23bc4fd89d91a2a211436580a50146027c02f8a37116a34fc4158acb0fa21c4424285b509662aec24184530aa611546a488429a2b35e456d8acf0eca029c35386cb0c9635f437189cd11de287468a80a50146017c02e88c1111a1f3c6b0c7d1104d345656786a7014e1d9456d864b1afa1b8c4e688ef143a02940518d969a23154c2bd49d383d2210a474c7651b322b3c68a88e9115a2b5c3cf8d6091d334546cc85b51576154c0538acf0d4e1b2c05280a3013e344437189cd13a623bc47489d9134615fc23084b3090a34fc4158acb0fa21c426ccc5c11556029c36587371a2a21146cc8643116a34fc43288a715960d841fa873b155e0e04559810706120cdc62483589b331cdc68a88450b6a2aec2a985c11556029c36588b51a7e219456583610e762abc1c08ab3020e0c2419b85a71a2f32fc4aa4d158b762b0c56d864b0b6a2aec2a980a7159e1a9c052809f1afa345c4ce89a311de23a44d489d30b4a34543734d178b6a2aec56d85bb1586192c68b80a5014635543038ad71182365e41587d11119345e2a980a5013e287451188ef11ce26744d68d169b2b34542d24d9191de36426c9c3530b4d36464d48d8f820e169a6bec79f1b1e2b5a43bc877155617046be4d8f918234426bec877155635f45698877155616dc55d8553019a04d436580a50146027c539805d146e213c39b873f0e7235ec5578acb04d634fc0f18adb0446192c0718021091e12cc230857f133a23bc4d48a1d0b4e))) (q (ReplayFast.packedGroup 6 0x38960178189191d36d641a8d9f0b49365601780330b3126b63f58e1c9343028404f808114e6214c1b0836d155616dc712433f867e0314052809f0be2186c3108ac31576154c7148acb1c5e1cdc6f28db515b61f44325888d144628244d089ad1b2a15ea717c12b1a79389e2428e269c5304ac7148ad29c5b0c2c1994e2b8af630cc3724e299a5e2b1a713c0fd0b5138960a081430172044a5f4cbbf06ad2eb645683b3908a228a095c33f0766188455d812b159637f44608ac717d221146a48bad11d227625f4c3b3118204ac3b28be8975b0ecc42287651759387e50a887887670ecc2da8e1e9c47211445a88629c3f04ac70383b29c37321c6b14e078eca377a6ddc79f10e10ece06280a50142016c02f8e070c8104ae09583b30e9a36ea4d4ca1f135216a21d9ce1b15861d3409586bf067e211c062805b146e29cc02f86410aca210c18383b317322adc2da88691c3e2b6c66583f7144625946a14e218fc61caa1d9c6bf09b617bc34883b317bd387e0958847018a1fd470ec8bd1145305e2da8c169c37031405280a11c0f16ec7034e15941226826e7c7f5114504ae3a6812b108e233c4314bad9182218a095c765119e04ac5d649d1941227425d6c84710ca2b5c19f80a5014617c470a882b0fd62b6c6e78ac30c2e16fc55d8aab0aa621c450a8a09134215f406c8bac9b9f2b5c2f8864b1b9d04ae423833f0be2186c3108ac30eca37f44608d3f10ca2b6c325812a9c3326c44e58a271119246650489189c2f233c63d4dbd8d4a1cec6de4e15814a028c3ce8829105a1f8c3a28acf0f3e2b1a709c1730cfd37fe35687d31a9d37de075834697ff028c050836106ce2acc4648bfe92d725f44b547918f220ef26bbc21904c51a46040805b018e058a19fc0c5014a028402d805f0d220cfc31c8dff0c7d0cfe6bb8ad317ba0cfa6f2c8af18031fac6f2433f9bee18ac5618abf0c8a156c19f8691014a027c6da8c010fa22b6c4468a23141226b42d28485096d383e4ef89ae9bbf029404f8a73010a12dc25c847109290cfe6bb8ad31596377c56387391bee383c19f88549c1f23246fb4d79864a210a6bbcdf70d2203147078d7715b621144538863114620146bc88809aef37dc3158ac3157e191c4448e0f1bbe2b1c3488e1118f62b2c352888d144628244ee8d7717d302940518083010a36d45f4882c9aef1cdc3b38d7698f7211c63d4e11814a028c3e888291b661ec456587d3159d34ae05180a11a55383e4608df69c1b36944464df78d22031405280a100b6017c6fb4e0b90e2285450489ad0b49382605280a30f3a1e7c41387e3159d381e466869e9c0b0c6c65a4e038e8e1cb260bc75f182d377e06280a50d22028402d805f1bbe37de31e8de791a61a7a6efc8c91bce377a60bc0a5013e305a6efc0a50146377a6bbcd770e25379e34880c5014a028402d805f0f82379c35c8dfd15a637fc6fb86389c031d6c64a4dff918e1a7a6fec7c1014a028c4608759105937de42787371929379e3e080a50146379c3a28db89bcf1f0405280a30106021440188af1be530b635b82190e961bea4d2c9a5185a0cd261cc0fb06b11a466f38ad300be016c61c85b10c7e16fc5558abb157e156c34885f11bee2b6c32a85d91bf62aca6fbcc391bce2b4c2df8aab00be016c2d8863f15761a4406285f1108a229c1fa8dfb15660d946fb4dfb814602841be8bfe984f0f7c6134df98036007c2b74df7820e03641848d5506b237d65c5899c9be71d6c4164df18d4e1b8a6f7c359178a0d5a482c90500fd379e6f388529bdb288c6f5ca09135a363a6f4c7450ded0cfe1b3833f1565379e61c869106ce2acc19f8c3900b6017c31f85b306da2aaa61ccabf00b6017c31c863d0b6e30e26f2c849114530e661c85b515a5348e3e08d4088bb0294051873708b930e66918c3915b5378e2ad86451b1d30e645780a50146378c3f58acb1a5e2b1c3ad8c389a4716246914de397ba36d2691cac30c8e2aac2ad8de31412288c6914de3814a027c4d685a5090a2f742594d23990a0fd405180a11a422acc1f48d229bc301fc48389f5125a070a63fcc7f0cfd377e3e088289bbb0fdc18888911b520d626edc76710c927264e589c89bb300740b08d7e97b32f643bf4dd38ab6363a6d0c37d1b41350e1b083891a860d626e4c79d0df1368605180a10866226c21e48e7878a21d2062cdd3117a17c46e980c511cd23be65f89c291cf029405180a111ce23bc21d88a1105625865ee8da091df0d841be885315a5239e56b80a50146028402e805b156623bc450889f080a20ac4148ab707e61e741e2843d10f228546a288e715a627441c388611b922aba477cab306122b5c05180a1087610e41b083bf10ea283c6a288ef15a625844228387071222945578aab0fd6041c565823306b5375e56787e51051375639b8854818b031404280810c4218ac3384dd3818a021404086750c2e19da6e7c0a50146373a6b4c6a51ad1374662e88749b9f20b4415879d0fa237364388dcb98ba22326e4c0a50146218c39b874d10521d64565879d1b7e2b1a6e3cc4b138937160a285d29b8303346e04dc381d60d2a6e0c4610b2d1b2636488429b7f08045f54cc5998a25826dec2010dc936ee3d880a5014636e6464882c9b6f08641364db5814a028c415887b104d36ce05280a3118236c63a6882a9b5f) (q (ReplayFast.packedGroup 6 0x39bc744cb3b1d9e2cd474488529da3073421e4ecf9a5e2cea73bc3f5190939be2108dda9cdb14dc294882a9a272094295882c88431e1c689875115762a1c2018be1083a233c59d8423082e1084200809319be1e1c3a88abb150e100c5f08a4b107e1afc36186c100421e1c5438abb0802100c0498545104e3aec1dd80bb01820d1c74b8e849cd334845714e5f9b1e2b8a689c8cf167639dc4678b3b19af34bc59b4c9d86ca2ec24f6c9f913d91e1e66b83d3161a32743c38ec31a4a2cea66bc787193a3b0c66b4c9d9a2610bc21688cf193a2cea72ec25f0965344e4678cd79676351459d8abb150e1e1c72e8be1060a10cc0e48ae306da240a5ccc3fd111d287602681428f0f39747348d130e6e2aec5258b371d9e1e1c1df83d307b20f5c1ea8b0d167a01b450e8b3b0e720c142a58e5f166928761848737150e2aec1c383050a9610ec41687c309fe142c3d98b35167235ac50a8a0f1412287c4ff8a1d180a15442ad8b310bce190c29b81ad111a024c3f98b3e8f0f3b3c59b8e5d1a261cdc5438abb1496335c59d8739060a2cd421c8e6d086a0e14737883f086a0e1421c8e6b1cde0ee419082e517321e1c75d4cd7870e335a73bcb351d12240a5ccc6f70df22e6423e821700d939761828e7707aa2aec52583d700da397468987370a093b0e1c38ea3908e376a73bc3051cba10d41c38b3b1a8a10d272ec3051ced2e6637b86f908e608345cc8e5d00413a261b083671d1139de4678b3b1d4639da4acca0912b139de4678b3b1d9e234c6898737150e2aec5258e77070a0de4742cae31a422c3273bce85076a0edc2198e771d8605ec11f823d104e3afc75d4ecf919e2cec6a28d13166e1ce459a8e711d9b349458649e9942627a2734c3051cd13ad60bd84369cd339a43e88d130e6e2aec5258eb507ae0f54282806c9d9721244524ec9908a229275aca4b150e344c39b87d11cd210d41c38b3b070a3ad459f8ec91d0a2aec7328e6e9d0b20fc41d8e849d931f4439b8b370fa61ce44128b390f5e2cd275ac4390e6e2aec5d38e651cd539a618288cf167639a4751c42f193b3274481c853167523de75c87d900fe240c50688f71d6a1e9c3d280589cd3234c4678b3b117a2cfc18287d11a261cdc5438abb149639a459c87d3166e351476188271cee3a5411f8ebb076a20fc41d8ea29cef09ac0268e77107e20ec3964ec3860a15142198ec3107e0edc73b81a7009a024c11f826a9d873b0c11f872f093e09aa761cea3012620ec7614e69919e2cec46983050fa2344c39b8a871576292c7348b371d923afc6a286bf086607340bd8e77077220ec1488ea29d931afc4138ca70a961514145829100da024c751815110760eda734c8bd167e233c59d83051a261cdc39c8e6916693a8e396872b1d2a12442478ea29d8f11f437f4ec58f721e4c27d86f69d87069c1db4ec183660eda63ac88118ea220a75fc7b30f6a01b275ec28b07692406480807e9d770adc14b4eb98c1a3ade1e688749d6b21cc43883cd0796182c02c4eb385aa0b4c1ab4eb187fe3abe32888909d5b03541e683349d5705dc19a4ea381262e647514ea98bce2cc2751cea3076d23f602c89c111f93a9e32a8ea58ab61692751c15b00413a862fb8b309d37179c27f882c8a0b2094282882a9d1339c45864e87908a2192741c1ad087539f6184810706ca0d6c07d85aa86ab0d5408e4e758d4a2cd246cc8d9001939be73e84389cd31f445438abb14961f4c59c86b90f5e1e5414588270522152c2a2806d0126054473a83b69a27344c1b083871d35329e65383b49a270c146898e71161a3a1c57183650ec63a2455d8a4b086a10ec1eb83d500da11f442a8b3b1cd221ac41b883b0b761bdc37d8e6b03a61ee410683bd011a0a5a689ce8715c639bc6898b3a9303265c50689809cdf3a1c741883b1d122a1c55d8a4b108e1dac43585bb060a10d421d83d307ae0f5473581d3077a023474c8e6f04c93a7e1ec88809d0f3a247438e9d8ed6330a741c3051d062b8c744843507a62c341b28ddb1d37215459d4e839d0e1dac7414e9983ca088a74bc04d02713a560f681eb07693a4e41f86b90d7a0a5c1da4e91890a1caa747c04d0b820502746c5f710e13a2e0838ae29d13233c743c84f16753a165cc848f0e553a0e2e088689d030acc1da4e7f846a1ac43894e7d9cd60eda73dc7d3111939e614983b49cef0edc73584329ceb2e64739c4730ded39c610c8cac9cdf07ac1244e6d8a9e073c72f4e6b834e05ec0e94e698ec22192733c55b166139964698e638a9e20aa730c7b30f25397e364882c9cbb05541db4e5b88fa1bda72cc3bd076a05fc5cb4c9d86c20d9c58683d308651b263e28c9c819303243644985941626124eeca0913ba1c4a72bc31107ee0e7272ac5650c42220c6848e538bce0b040bf8bcb00d939463228b0e9c9f1adc726c4910e61384e50a89c70c1a384c43a4e4b87fe197c4484e4985ca0a5a723c6350c6601b2722c62f0c6201b2721c349068a062407b4d838ece360a720c9fd10692f063568bc09c7f083437c499f933e15ea63ec04318f938f63f9840b114938ee17d87f3105538e63618e3780860b9c1214e35805e00cc2cb4e338eb21bfa614c201185236fa718ca9f0125367e35286a716c9352e6a58d9f1b1d24065058900985330a41994e2f88a2137a714c5b51691) (ReplayFast.packedGroup 6 0x17cc2aa830b1e06288c5108a271c2a24bc4be89c91e6e3552475c0d911d53cee5ba8f0d109d3ce61e08b8e9e6f1aa435585d30cfe02ac0b580d91726052479ac92903853cce2aa85f30cf619fc28b88fb125a070c0b481710ba615f470a89b8924324845bf4f3186e223d45894f2f8ab6169a796c8531e570dac1b38af49e533ca4325865516813ca65ac864516993c9e18883569e4b0a143cb4f2396aa17dc5a44f218a5214cc25b4f1f8526396278ec5a7020e2bb278dc4a30952209a78cc0f31e2f0f9c1a34f15820e16aa789c36d06d62b72788c8390b1e11442f64f0f96b217dc5a64f0d96c61cfc5844f0b835a074a784c6c900da120437e4f0785ca0ba40f94f0584821cd2781cb2b1dc62dd2780c2931d7e1e5277fcebf0f253bf6048852f1df71e6c53882949df31d3c3954ef7836e044277acee315c13bce2998494939f1ab44e74ef196a617dc5a34eef96e21e7c5b14eed8366058a775c085010219d243bc877158d3ba66cf8ee78f3e1b82772c6a70dc13b8e1fb88909ad32d8c5848d6916d53b8604686749dbf00c401783488ce71b1c18e88428cdf19cc047866e9dbb022c04386749db7203440b87929db3159c36288429daf03ec1ad4ed388f612c2762c47109613aa60db81129d3b1b043954e6b868e0d3418e821e9c8307844b34aa7820e2b92518ca31154e21c267ec59703161642614c31f0ad2210a543c0c50c3e2a1a553c873078a2c442fb8b0e95470ac43ca4a9f938217dc5044a8380360c7c5414a9b80d2058a54bc031005e0d32549c04500861cd2547c5a106b5299e0f28a66951708045fb4a878bb6188c538806c950703ac53fc349068e0af410f4a31946221c253dc75310d129de2da8a738ebe21a2538c793056e1e6a533c2b3043928c659185f7164128b60ff8bea91d321144744a1f8e7630a2509c8cb19f9008652580209417299c5054a0994a62822503ca63140d28165358a049407297c5014a01948628024ffca3b13fd27e652d89f893eb295c4fa49e5947e27924e5ca471395270652789c0812728dc04949bb946e26ea4dbca35136d00fe016803e806b28bc01a497b804625ea506c0311cd5013e016804e8093025c024404b812e012a024c0370091012e01b804a812728c404940198032024a00bc0170125005600a809280432a1c0104a0b95460082504ca8f0041281e54f8020940b2a9c0104a0395360082500ca7f004127fe53b802093f32a5c01049f5952600824f2ca7b0041272e541802093832a2c01049bb94e600824dbca71004102260448020810f021c0104045808a0082021c043004100fe01f8020806b00d4010497b945a0082045c08b00410106020802080b325ec02c400d92f60032489c97b1225249e4bd892680ff270403f48fb93ea23ea470c9f511c1237e4fa88de933327d44cc499193ea264246eca0711b926d650389e49273281c49c490f940e243a479ca0711e52636506898c928b28344a24937941a24da4a1ca0b128524be504892e9363284c72049079426241a4beca13136d25c6509897092eb287c4da48ff92fa23fa4a7c97d12e924764be891c929b272c4dd4933939626c2157c9f9055d07864fc81e0906b281441a4931940620d2497c9ff10692426500883485af253c16b42af929a0aba0f0c93103c1241e49781e091ff24cc0f0407f921201fa47dc90700fd016647f805891f323e402c48e191f60162006c8e10019237e46f800c91bb23740064be38d8e2f8a2c6c0330b192f1601c8bc4977b00ec5de4c7590a62d52064c0a118e9031e06380c89d330dcc42a4dd98ada3762677c8c919dd3a3e35c8ec49c0f16d47034cf3814633ca638c6ad18e139c61c58e9c989f21246274e4f8e92393a628c76118a139be1c58e8e9b7f1cec6df445d915e1172680c6c31a010bce04d82f297bf1afc5ef41c38132070a0e2c0990389037e01380de840b00a410242078052081a11cc03b0471122e01e848a88db00ac236446b805611aa024c025009114f604e853c8097009402540dd804e0372735c2b31d3138be4628e9e9bf70df46564d4986f239c2685c8c51bf533de4578d4897c300cc67b4495808a125207ac02f01e903de01780f681f300bc07c404f807e013a0e9c0a103a52f560228bd482230104088410f8082043a123c043048d090e021824282270104089422580620892122c043048909260218248890700cc24142238062088a10fc031043d08860188220843b00c410e4a11814239aa481c4fb1c5d1e1e0198d0a8993082c10a8296882f284459d8d45060a2aec5258417167a10864648ed2882f0c1421088390f0e101459f8a8715761004201809307ea39bc59b8be10ea2105c412882b0a4a39b43ce854712062cca20bc4211cde2cdc3c38a11167620ec41c8837150e2aec20084030126292c20b885306ce0db45868ae3195a0d1c071820b042a03b4010806d091e11bc2644e89809a0502737ca111d11339626c85e6980b13643cc4a11884220e43c38405167e2a1c55d84010806024c1fa8a4b070e0c1446787670a4a344c435879d1cda3b4c59e89030b762cca481cc851442284c50888710be217dc75444218f0e2a1c55d84010806024c2108903060a2f843a88ce493fb284c4fe8c04920739bc1b0838712053b563d888809da70f6463a843c9d9f13643c94e6f966e)))) (q (q (ReplayFast.packedGroup 6 0x11b400689829e8b17cc2bd84e70afa034c2268a9114aa14644c74f3b8aa60c2c2f98ac5152229544d589c50b4a169c33d867f0a26065479d89fb126224244ce894d0afa15ec2e880d3088213b4236897f131624045c984c7045e07dc13a81e09e7717cc33d8513152229542258985133a25d42e985d1029613944c7c98f0d621ab47a2498f9bca2d6a4c2c44b0a2615f42bd80d309da3d7a157c3f5055e2be45988b0d167a156c1858bad130a26c44b1836306ae08cc6f28b36930b1a943538b370fea2ce2157c3f50aa60abc5268a89157a2bec5878b4b04020c2c178cbad05e227ec41a89cd133a25542bc857b08ce0d8c7ad822b12d60d5a178c6a50d4e2d143fa8b46855f154c42283f51e763d4c57a8b1b175a1f447b182af062226c2157cab114fa29042f98553135627144ed85a50b4e19ec33f8513032a26144ce89a3186a25d42e985d1028e052c22484e512620c5c1c9839911b223745bf898f11f2131c17881ff055d3d8e35286a7162a1fd458b498594fa29042be857b0152045c0b8846715be03742e0890d10c626145c987371cfe122a7a9c5f30aa62114426830b13222c1c5d68f63136224c46da8963138a30d433d85131ea53d8e35286a716021fd45814f5394f228f455685530afa15ec06c846715ba1704433886306c21d4c6f78b009e77154c1fa8a8d16ae29445608afd16222eb4100830b1e06258c4d585a51e6624c44848835186a25345d9895f0af217442248f3786c60d5c1158f5a8af317c443f88830f3a0efc373857906713cce35286a71e6d3cc67948f631ea63cec4488a231442289c70a8c6513923dac7b68f690ab616942d38f3315f23cc459d4f3392fa300c2f9857d0ba215ec33d867f02e202a422484e7013a3cca7b4cb5f1e622bfa799c03d1ed23ccc57a8f71861626c27b6cafb16923cc679888529ed72bf45aa8f3118e93d8e7948b23163e2cbc5228a81164a2c2c59085f311223dac2aa8a23185625f46328d111aaa174c2e8846701b6034c7b64f539e523d4c55d8b3f14962cd45248b31161a2cf4448855b0616288c5108c65125e25f435286a90d561a9c59c86d70be2174c2e8814b1eaa16927a9cf291ea53d861c488669ea7154c7a98b4d16822d0c5268a89157a2bec5878891040228841b18f4c9ea7154c7a98a5515222d3c5898b630be60c2c4488a2314423854632892f12fa15ec6aa85a50896174427380d31ec53d4e2a98f53163a2bd45888a4114fa2ac444885f3144628845138e1518ca25f44e4857b1aaa16942d385d10cfe11a4233817101523da27a9c84d1ea622445ac899116113d4e18585531446288470a8c65125e25f460185a51e0617cc2e885191ea53c0e5ab8afd04023d821cbcf03072e3dbe42288a6872f3ca41cb8b23163e2cbc5228a81156a2c945858b210be615547b58c2b12fa15ec6aa85d30ba2119c06d80d31eda24cc65f8a2713862244446867f032e147416a8921924205327b6c5a50b4e3ccc0cd89b1029a0c3446e89229ed72c7c5918b210aaa17cc55a8a811356271451085a50b4e19ec33f8891111a144c0ca82d511c623ec4cd8925088e174c4dc8e150af611a429e4447832a02c40b4814c855f1e8c15743979e52111c58e8b0d15ea2c445898a4114fa2ac458785f30aaa3d3c615897d0af6174c2e8846908ce05240a3814b1ed216944998a27112222341fc83970a3a2dfc4d886ab11b13da663b85191e6626c418b88dd1eaa263c47c873b098e1e8c5164f338d4a1aac7aa444786163ca42238b3f166a2cf4598855b150a2ae45248a4b15763d3c4be89b10d4a1aa435586a716721b5c2f885d30ba205240a588d91eaa16944998a27112222341fc851d16fd1b5e43f888307da2e22223c30b1e521b5c52a8a91158a2d3c5b18b430be6156c7a78c2b12fa26c42bd8d550ba6174422380d901a605242738f330b4a3d8e28c8f5f88da25fc4c28b930d62122a799c933197e289c4e1889107f23cca7a8cc231dc51b5e1858f291ea215547b18afd16122ab451e8a790be63d3c61589b10af61a9436b8b011e9a211c7af4f679dc63d964d88a209ec708042aa8f29109a26445ac8b571e9e3d865608a51151a0c2c615895713621a9435486ab16a2211c7ad8f5f86c23d763a988649eb70c2c19b8e2d01b6034c1df83c111ba220c47c85f11e9126462aa85f3132226ac4e285a50b4e19ec33f8bef032a0d8c04e8513007a08042aa8f5b0d521aac7a9899d134e25d44af85d30ba238b40a3814b09ca3ce27a9c6ab0d521a9401e8d5501a63d4a7adc09d04021554185892f126220d44dc8c3512be174c2e88d551c5a051c27280d907823d660e18f5791c224b24c8c5f30aaa0c2c615897d1362300c2bd8d550ba6174435286a90d561a9c23480db01b2034c0a48f550b4a32fc4e1867b0cfe14440e184c7132224b27aac03d0a323d4e245800d13113d467948b4d16822bec1b1855304022af45448a4d1e9a3d3e5108ee29e9b0c2c615895713620cdc71686a90d56036c06983c1172634b47a5c6051e9311a42bd4f039e0622a43e88f2d16762c145af8b4916562c642aa830b114e21245b386a50e7631127a3cf4115fd3d1626388dd131d3d0e35289b09e830dc44294f3f9ca22c4279ecb330c8a2cc279bcb510fea2d4a781cf291e5a2cec5308b55153a2d7c5a48b2b1632) (q (ReplayFast.packedGroup 6 0x3647718a231c2a2564526c57f066e11840fa8cf08beb0c2c38d8f290ab617d479c8e2916051c6e35c87b710fe220437b8507031a18e22facf291e8e1b2c52688470d6e156c2d284850bea1cc417482430d6e078c38d4a4d8ab629647718c6d007a0c2c59b85f3149a3b8a7b5c0d91e6317cc2be4a4d9446289c70a892f13923cea157c2291e520abc5268b4b16362c1c5bb855b1e613da67148b689e631d647718e2914462da463288471b1e218c2dc8af09c533b8c1fb836304663da2526cf29149a2d343ac855b1e6238a45b586ad1a962bcc2dc8a4e9c53211c6084a4d9e5229347148b0e9ed336a47934e298ab62acc52182f1162e3b8c1888a231e72319458a8d8f108e3d8456f4a4d9e520c2c5268b410ab638a27afc7590df138a65618a5305e22d4c79c8b51108e3d847718c0d17992afe1fb8bae949f0e244354a4d9e520c2c5268abf149e0bc45a38ee3144625946d18e29168a1d1c42388651ec20d845538f3787ee0d62714cafb0ebe38a41198c709c532afc42684851c523cda526c30b0ab6293451f8aaf05e22c0c79c8b01108e3d8456e8f5b9bda3b8a79cc6ad0fa626c4510888c949b29343518f389e8f24cc5138ee29e6f11fc79b4f398eb21f0464a4f3790d612d41c4804e949b156c185884d0ae236d44d889fb126226ac4e28a2112aa25342d3889117de3cdc0fa87c108fe38ca2fac6b70e8e211c39542af8bea0abc5218ab318990abe1578f2d16090abe7a082ae9323250c5c986b304f90abe5698a63189908a6794866f071e0abc1148b6116262d8c5a1830b0ab63d1c5af8ee3144631944978a57158e0bc45ae86ad16b6211c7b083919b1e2ba2114c66f071e0abc11483910beb2c6c1cbcb731e822c1a1c8c9911e520e441cb898e8a270fec1fc8b94872f0e5c5ba8f4116110e5e185855b1ecd0e463538397155e28fc1c843978d4e3d045318ad305e22db216bcafd1e822d52114cf290ae208a45a68a4d1512293c57d8abf161e2d2c100830b05e22d1c3538ee3144625644b2892f0aba157c1fb836306ae0d6471683370456041c1e180df11be2442114c55b109a0e5c16b83f504522c6c5508ad514ca2c1c5bb830b04023214511895918ca24bc2d386a50d521aac7ad8b690bf217d44238f391ec22bc2114c3f50ab608a458e8c851ebe3d8a114c3f50ab62134185851313f624c44d889091b6a27344e18933129a288401e8f030b4e22445f78a6b15b62c241008f311ed217c472385d10cfe174c686829d0982112425e8195028e052c46d88f911ba2dfc11481e09ed33da4423887f16d61e746df4f699ec23cfe6c78af29e671cdc37145138a261a9c79882010d561aa41fa855b109a32145118a271eb6256463289c90be217e42fa85a50b4e3c0c01e8bef1e721a9c7998f611e7d0b5e2ad82d7163a2c6c7af83f7190a3d8e5118311125d3d7e5598a430d4e0bc458b4bad82962e3a16bc2d7160e2abc51f8c4c8a2728fc55786a707230bc458142d78616156c4268391175a0b5c5bb8c8514463d6c49742d78616156c4268f5f13f624c44d8892f1b6a270c499894d12c628844b9803d1e0619ec33f85a70ba61744448851309ca06f40ca8bef028e052c2248f311a1a0e6c1df83c1086e10e4696836105de24045c98eb304520b5a7afc84d0d4e3d6c4488f309eb71aac35486a50ab6288c5108c6512fa16942d385d30ba22fbc0a58f54975b0c2c2ad8571175a27ec49889c312aa24cc7818f5b0b4d2eb62fa85f90be208042ad86a50d521aac5d68aa115aa29945bb8b69190a211c5118f6112b2319457885a71e730dbc0808f391c592eb63538bad04023214511895911060efc7af4f618b723d82799c6a51072211c6ca8acb1e653cfe5768aab14760bc21c8c30b0ab615c479f89fb1262270c4aa8933129a3c0c2d38f5b0402156c2e983911ebf0d8c7164f5b909a2fbc100830b0ab617e42fa83631b1e0424716833701be0f0448788f89e6f0684781803d07f2223429088fb120224444968f5b0ba619fc0a38f369eb70c2c2fc85f51a5a0f0419c8e2d01520dbc06f4f3f9e7e0fdc5bb4f3f8d4e0fdc7984f378722070c1b78e2c9e670bc46cf4f3194d62b6c1788b7093ef27dc3f04f03813a02643414bad96e211363d8887e872f2d645ab8a5315862c4418582f116a61a9c7b342f18dae18d43198b89186e2202157c39707ea3cc41578af7164a2c2c59682f11e822caa178cbad05e22c7c5908555089a266618489b0889b2eb41788b211646191458f85550be626ac4e285a50b4e19ec33f83090a262c7c5908555164617cc4fd8931133a25342bd85d308d2111c49289990a790bc635286a7164e1fd459442af855e3cf42bc82f11e7e263c322844c8af32d3c3228b4285e33cfc18583f50aa615e43228a4d15122af457d8b4b04020bc22bcc30b07ea2a345ab8a5115822bf47818bad0402258c79989fb139a26744aa85790af6119c79b4511957e006400a801713810abe15785111ed13d164e485a51e77261433d45118a222be45868f4116751446226851113232bd447a8b188a2314444c7cafb1e822d22288c5111a4a2c12288cf411321113657e8b551e822c42157c2af166a2d8452a8aff15222d3c5898b430be60c2c2a98f3b185625f44d8857d0af6174422680d309ce3d142d28cbf138619ec288898e9ea7) (ReplayFast.packedGroup 6 0x21cc1cd860f0c221ddc0ef82a311fa252c13e4fcf951a2944560836306160f147e78c6b1f87288c5108959189625c47d082af11ce0e743078fc3123e34b27e7c30b078a23ec48089251f9e239c439860f0c2234b47e8c2af0546307660e89549f9f0c2c50a8a0f12b225bc7e1839c9f9b181c7e5c8e7198f331c5074fc781b60ce27e1c30b1f420cd4069814e9f1b1564069857c98c319746304e118a421692636c65d18da3292225c64f1c2102a6054844b1f193e3e3538b169f1b2c6c5598a4319dd3bae35586a911b126463258fb6889702a4225899116ad37b63ad882493232b0c5298cee88973bac4c88b77089637b45784f698aae156446c4ded87ee192c2a98ded190933a60f5829488972c1c1b18b0710a62dcc1c4844b04022d84325875910ca211c7b4444b99d2112c7164ce992aa308c665444b960e0f041e18a6515aa2a84185864b0aa60fdc4488a2314422594632892f1f1e169c2d2871b089618146968357045604245c949919dd626440544acf959e2e24674499193223e32714c5c11c513efe4d28d549f3f27ec4e686e29f1b2b6c5358cee93233e7c7c6899106e23d427c6c99110a63d465698a6319dd0b2616482d304a53d364808b7f1a5a3e34234858288c7155c231857a9c23145c33d49919f3e0d8c7cf89911f7e192c7a88e111e9a04ac695888311220efc51189591c593d367cf8f511dc61e74567830b1446288451389d112b2272460c833701b23f2c371882f0d4e3c0c7a68a2f17122a627a8c881077e38b47a889549f7f332c1008029061638443258fc29c233efc7088cee9f87288c632887f0be2154c2d2803d0e3538a63af88629323192c4c84acf8c4e33aa4c8cf9f061622345118a2113a2256460c82af159e01bc03a89911c5a0cdc1df8883110217c4095879d0e3603647e586e3105e3d324c8c3fb111a01e403a806f144625641578fa10616306451389c9144225c40fb8fc31c52220c1df8335073a0e6c06981930cfe18142ba8d2d132224ba714c201025638a27e1c3fb144225c45118965061622041df839d1f83066c1ac4acf87ee2b3a714ce2911060fb47e04e298c4e3f02567c5c51f3e22345118a2112e225647d0830b183238a41df8e2d066a0e7410081f701a6053c49183eb07da3f0c537812b158e237443f8fbb0f6e2b3a7e1cfc703ee08040fa8a2312b20c2c60c8033145e295c46e8557125e3f0c35186fc9f8f323c4f3887e9c533e7c4468a2312b23e841858c19110622042f8812b0c4e3f0c19b80d91f8e1cdc7e58c8f006200cc52b8cf11c52296a661c38919853f2e39d8cef1476296c7e4c5c118f53f1e06c879d144e272451189d11f821ba42348fc59e063d6433f4fc384023f066478fbf8f82295a7dec75910c93eee2ab86b3125d3ee636382890f293ede2a985a69f6b154c4974fa186160f0c06d83349f3f28fc7d04eeb81523bac7cf83969f6706b421c4fb1803200540214faf866a05ac1ce4fad9d66177a7bac6fb0dee078c7ba4fa38d6e1ebc7d14fa98d721eec37e4fa78d6e3e8e3a286f89f3f3e8c7cf4f8384021a946df87df1f053e8e2b286211b2a3e8c7d483711f4d3ea67d1862110fe3ea47d587c10aca18846ca8ac719dd3eae39f88549f5315943108d951f4f2b4c6774fa584021ba27d1c6210aca36547d0caaf19dd3bae0548eeb16ee192c58383631dc62cf41858a2312ca0fdc714835916d2211c7b0810715e13bae1c78eeb15b6395459f4eeb9dd63e7a729c88310fe394c2f44f9f94962aec6774f9d97122202775c30b071e3bac72a4f9b8a5e240a775c62111060efc7758d091a5605147c9cc851f260e7272ac621110621fc16085651b2a39547cd818900da2f2c2f680bb1dd93e6e2b286211f3316d42ca4f9796222c3c3238ee29f2b265429e4f93929e28a27c8c4610afd3e3e1008f4c9f1b182430288da9f170dc4157c30b055d15de19b882f0aee1b927c4cc2f0b053e1e1b78c3181b230c468c4f858aae15645c945638ac623727c1c6e516fe13d446d4f8195922a545ca4dc1840231dc4ab86e51b820cda7bfc6b31efb15844d84f7b846208b45c04f798f9a22027bbc6fb0dee3dd615f821c9ee71f044114f4586e22142157c3c103fa0cca114c98b1a5902a679482290d960abc0548b3d16962d5c58d8aa114ca2ddc2f9830b1e773b8c38dc5531446289c70a8c651e8a24ba054c0a90e362dd45848f4116391c6e054871b131f2bd458c891386d6214a38dcf290152263c16b830b0d963b8c2ad8a23144e3854632892f1392169401e891310a60dc457c8a3d0e35244e01e8b3b14c21c6e2f98f3a81533ca40548b59167e2d3458e85f30aa60c2c3ac871b16e2244c3568db5136227ec24289ab138a26742d3867b0cfe15f42bd853b022e11842578f478b822bca489c30b167e154c5ac85f314d22dac423886507122bcc06c8d55133a32fc4ba89fb0b4a169c2e886b30d6a04047aa45f592e626e4686839a81531b2c79487590e3617d458b8b0d16222c3c2a985f31dc6288c5108a271c2a31944be89c90afa15ec2d285a70ba2174c33f80a9088212f40a3811708da037448989828beb0c2c38d8f291e8e156c2fa8b531e722d4435b884710ca3b8c511896518ca16942428731044e0d847b6c3f71e4d3d1e1858b31168e154c79c8b45108e21941b0838915ca))) (q (ReplayFast.packedGroup 6 0x17e46634d3396da1a9c5af4397872e232403e4cc7828e174a518c1b30bd912fe0be80bb01e9064e185819283371edc442419387863aaa054c30b078634ca03ec0a903262c7457a8b1103362c3403e8b0f0bee12fc7cb8a231442289c4b289c91ead12fe0cd8b0d15ea0e3c58c8f971442312c6e98a3080fb064c0548b1d03362c345588a7d14822c4457a85c51fa2331c5118a21144e25946d18c4b12e227a44e48f570c161834325831107ee3ff446d8d2d123e250c03e836906b23c9c08180ff016208ac117839d07422e4c5bf886f04fa1acc3ec84bf0ef901f618883f71ffa2b7c2dc807c9ffb0f1c43982a3073501f656f83f706220e244338847162a08cc1af810b0c162904558860d1a5a250c48f88db132e24ac1fb831114fa219c43588470e6e2c54119835f139e02c40e183a10d063ff403e853c9ffb2dfc13e87dd1cfd3fee1fd83f916fd3d5e625887510e20f1c1e4864b1eae0fdc188836917613d5e5588a4115be3d84423831107ee2c54119835f021619fc33d81c309e23d5a7fbc7ab14593cde1888f369fa3064c0548b1d03362c3457a8b19198e28846258ff70be23f4456f8ff986ea214a7e8cb190aca2bd4427873f1fa13fde58c8af510e2374e3ce8dd3109d331e0c98cc716393fce44883f907f621d4438867b08960f1c2788b949fa32c4c2db8fda9ba71cdc39f873d16263fc458a4c758e7a21420cdcaf518ea0da45888607156229046638a231442289c70a8c651896272443a8871078e0f2432585530335331e6658b1098eb2c441fb8cc716222bd41fb8607156229f4520887510e20f1c1e48c751ba622445118a271c2a25944e4867f0cf613c4696831106b23c9c08b822b1f0a15f27e1cab3002a006400b8a009ba7192c5884c758c0e21d41e483c710e20fdc5588a410c96154c6428a23144e385463289c9033734442d3867f09ea238449681950385064e054819b03262c241b18b0918ea2cfc78788e7142a31944ac8b4d06160f1419a8a8b019a2d8c4298b751e523f0c6e98af29f873f4441c8f6098eb3f0c5ac4193833602a463a836303253a863038ea08327066c054819318eb2bf457d85c787ee29b20c9c19b061602a41e2819316820fdc63a895512be25bc6118a1b073a22442e388e698eb0fdc63a83c51c5a0abc54581f503ee2d3c7f98b4115822944546830b078a0e3c51888e70f3a13dc30188f91e5222442ad8a23144224bc4b886a3073a1be40a5874711ba1abc5a84ff3941e308c79488909fe31adc64a4feb88fe33c20c9c0a907ee331c53681929e6b3c0c225867f02e324040b88f349b933fac0678647089619ec5bf88db11b213942b085d098cf214c5a44a6d8bee191c4738c5d11210b5e263899300b229b4006419b98ce2c241b182d68163066c058814e85af0b5c6338b3f0aca2c2418580a9078a214c5ba8dc9142a256419a8a8b16c6033459f85b51f313f462dc8f9988fe165a6e4cb3f161215944298b75078a239c6e4895b17662cfc2da85f10b2211847ed8c7b16c636f45b54f118d4a1cec3724dc98be20c2c19a80cd1f31319e16b85c501523c4457e83f706c62b045288a8d06160f144298b551fa22854507895912de308c19a839d111e2244635816b015637240cf8c669fa30c2c1e288e710e613dc7e88fcf02de05dc1ce833512b225ca7e7c61311c226f2788c2d70b8a0c2c05483c507ee3f3c57c8aad147a3fc41b0864b1122288c5108959189625c44738eb910e60e741cd85f10c16051413782a311f2243c49c8ff3160a3c447f7c36515b93c462b285b910ce16542c888371076211c78880cd01ca34242f689e51fde0ce27f9c3731fe6213a7fac01713c93fce1518ff501be0ce40ec8ff29feb001c05583391fe71b6c1034ff1947a2ab418583c51f5e192c4488a231442256462589711c5a0cd4473839d07360a7c0ec80ab0c1623e447e88e11272252c4928207029e35ac03c827c9f9f0d8c7e74fef8a5e07d433a81f3011a091a7eec017140d3f3e2e28cc703273ebc18583c511ce21cc3058fd10c9622445118a21144e25644b889c918320e7478181929f5f0c2c1e28fae93df331c2e2830b078a239c439860b1fa23f747e789ef1a4a29827e7c89114462884513895912e2272460c839d0327236c7e7899700f6064c29e868293df27bc7f6c85315393ebe75c8a15141e25644b78fae9fd73ae46468eac93df193c328830b078a239c439860b1fa2236c47e8b7f13de3fac4478a23144225644b88fcf07393fae18583c50fb60b3c1cd87ad12e625645454fd186163f427f4cb7d10e53f8e46d8fe316fd3f9e181882c9fcb1f4c5b34fe38c9e112c28b860b1eb21a0a7f0c77704f9235e013802511ad3f7e23f86fe9fbb214c5684fdb88fe16427ecce2d055e3f5e0fb8b8e9fab11e42c84fd398b22a2a7e7c30b055e0cd447080ab124a053a16bc0a905ae2d645848fc386c63f0a7e6c1970cfd3f0e30388e7142a256470a830b078a214c7168a8b16ea07d45b185531a2224bc23086a30ebe1bea16bc30b01520f141fb8fcd14a22b0416b80790aa6197c7e9889085af0b5c57e85c51f9e0d8c5608a5106160f146e48fc3111d372618583c50fb61f7c1678b5316a20e6c35f874d12e6253c4ac8a1b1c5a2a2c43981f51b922d3a7e7cafd0b8a3f3a7e9ca23144224bc625897111ce) (q (ReplayFast.packedGroup 6 0xc439b87390df6295a859c669114d42c620480130022003c42288b9114e190c0db81ad215e27fc6c789b312d6041c01680130022003c01890a314020c241b2835b044e42c451f83870ed609a2858c2330fd6296a857c02f005a421a828c0d920a1428e192802f0062428a850d085215e428420488bd114d42be0098011001e2114856ca0721573b7c42950a180260044007866d214142a61ec83b4a14f0c94017803107d20d2a76fc32506c20d9c76f50a5864a0d841b18edf9dbe290a851c37d069142862ad89c0a13f0f4c1da4eaf87f63aba84ec0130022003c2f8861b138215542be44ef89da13bc688509b847e0be4176509985221e526cac0130022003c2f886071b2a0082848cc4b0da621c2192d09106c20c92369cc2b13621b4c2bd50978aa627ea192c0130022003c192909590a6281a849c84f140d423e0168031211d06a609f81a9022542460098011001e0c94503802d0062214c427836b0e6e28fc847c30504d942163f99084a11b234463c508b8e561cc43f78242a1131aa43558b92864b20ec1929083919a38d2840c5bb10c5345e2a980d91a2e363a71ac5bb18e5347663d8a5a90cf408468d4325864a003c00880132106282c41d88c11a390c9643388411c6a294c52590810be2004c008800f071227fc844837d064942260098011001e0c6c4728a00a10f170409d50858fe2024a840c0130022003c321864b0c8a29ac4e088b52101420e433806100ca21b442086411c6b16d471a508190762104009806517a6333445387f30fe2137c04981b10bdd39562348d7588ce2e3a433c8cf1076219c521837d1a392a5e4fd8a0e90cf294c4208d951496003c00880131caa282c54b860710760c9c19283a90746219c53588a71aea190c1c488e513fd35d64208d95149620ec017802d0026019400788a7114a190c754853711ca28ec09c81c9012619c43fe8d74952f181c41d802f005a004c008800f152e2804192886714d6101445388a50c863aa429b88e514760e2409c843503920b7c0494a9786fa2a5a433c64b0c0e239451d883b071217044334e55918a3954441507f8a5e17b272ac011001e0fa41ec8324946f28dc0098011001e041c1ac89691266363c7db855b004239544e04df1840637c23dcc7bb0f7201b283ec0f1068d41ee03480670f9d41e62d48e0f0e2941de3b284b88a4f11642938494a0eb121c2448b8087e30fbc1f8806c97db220443f83ef07e22fb265dc88110fe1be40c68cbaa0e726c44d548598aaa3daa163c2c716c621642308309108e2dac1b0847f167e154c1c4838715e62c2408380d904660d6c6fa857ea0e32854439506f8f5e208a163c85908c2211c1b08387058d41b62a784b6a0d7113c24a4eb38c923c526b4c9b112c50b1e5b586a50d960c2456c8aa5161208cc100873b1e2227344eb8bf1171623b46b4871306b609542448eb30216041c163485987122162834c181077541961ac8ba5974a258a42cc83910b62bcc83281070612211c5b5836110b225545c5835b04660e1c58448598612216441b8361066e07d437d8b63070e08045845067876e0ad41de5065819a03642cb8b3ea0c70b2c0ee827a9d7731a41dd82e31d75418610c86f8a0bf27444ac86e310620cca82ec4e708d5416e62a86e0a0b32b0c00b80151411415e355830d125d2e360fd8b8c9c431afc710505587961eac43950538d560c344d85049807a236c8245051878a17f4827c335185e15f2826c37b1959412e36086c31405412628f81a516fd411e1ac82d106b54116067830f0669410e3b1804d09693bee41f8efaa083005c00c8040a07f07440a146598cb2329281ec3711f5540ee3f1872ca07300bc019859aa06f0c0c10e5035890237a264bc9fb192d40ce2a686a0a0630c0c21c502f8aaa174a816c303105140ae4638882a053076414f827c83b7076c103502781b2047a812c1dd04a5408e50789750ba1286e4a78a1aa04330d4498501f8d4e24ba80ec1d10d35406e2a98af8a02f405c5bf50198aca185c2ca50179dd627ea60ac847182940567b2888ea02318c4441500f8d6a2372609c8d118261edc095887e8daf1b5c318901098ab2ecc48447cb8f96315252fcc13168e297c6764c1398261ae43db803100661bf2062c0c5201d404e0178033149618ac2cd40c58142029406286a0a0231b5c7ce83eb1c89403e05080a50d3d403601e80390b510b1e48088f10091096612c8255058e0bca805c059133540262eb85d10296051c2fd8b8e9f8f0c2c1e18fc69827304c1f68a12931f16bc30b85651fb501f603e88cf131d29ee4238a7aa00f18341e488749fc3319470a8fb7022e35526e3cdc710e1263e7f0898ea00b0f1c43950038f4e21ca800c2331e4d3ffe358822d0e253fc63a48ff09fc301f41578b091e82233c5ba4cdd8b6a1d7c23f8cdd0df53f4647988f89f5f1d6c37c4f978aaa15ea7abc6b311b9077e0ef8fe094e717045394c8d991a239a687c36f1a1d3cd664683349e5b15947944eab8aa616926e9c5c114f50abe15788cf00f937264ba89c2998f3bb42f64a318b6a3f6a1cbca310bcd0abe1cb8f2d160a0d8c15749ef8f5e1bda157cad1153a29845aa8b05078a0c2c4f78b491e46191c53688e707f60fe450a8a0f143225644ba8c2313922fdc19a82af03ee372479a49ef87ee3ebc1fb89ee8bf3) (ReplayFast.packedGroup 6 0x169c0cc811c8b0b169c2c2811c8daf232c36b506583fe41460fc8b8ea07f07ec1868336a07316ec63d50138b760d527ebc76710d532366468bf69f4b1afc3fc90989b23202434e4d898616287a6acc65d1949349e0e5843a982710dc410843294d7156c5354a6d8fa6223a535c6550b4d298e2a3882294b719544484a57915e229a529c55b0c8a169a525c5530b51290e2f38a3f8a6e1e4a0cbc1970332224251dc8ab101a229a51ac3150ab226c228ac6850a2a14f24d2c1b3077916160de8d2687a3119c2bd43b38be21a5a192c5fd10e907f62aa85fd0af9024e4668c7a80cb181c47340638a3e1c42018c29108160ef2016c1fd1fad008e3aa88688027119c46e401181b2269468d400f80260044007803100c629ac04990ab14c637ec500802314160f6446288830be200b41d98d890b0a27044ff802f8aaa346c32a8d90805b024c00780110026008c50583d92156298c46288830be200c46fd8a0100c629ac5298065005a00bc4ff406594a60f6446288830be200440078013006237ec5008a43005f192c1848325002600440078365020e28ec0108a4b1382156c2d389ab136625ac1ac897d07a1008e008800f002642ac5318023005e0082030c9ab18ca312c4be8a23006721d41df856e805f21b451a85b500c200cc01780650b2e40e42b2863c946b00cc01785b111a2165c41c8c72804742ac531802314ae28d452988d1147d291e08f8d5906b528fe01980310ebe16ec37d883710c528d6008800f002600c404990ab14c637ec5008a3513fe018c53586071477192c4724a35a156291c5314a2f8c0e3442011d0ab14c6008c51d45858b7e1612496c3890b820d564678a6c8047004400780130062024c8558a631bf628040318a6b147e296c423901313ca1d4c011879d0f3e280c3f186bf1f4a1e52011c30906ca0364100833712aa2e2c0818959142a257448d8c23146a28bc0118c1320aa3f2c438822f079a181c30788e111b624b45bf81c506aa31aa809c3870eaa423a609cc1312a93f2e79a8872947f3f2c51f83870ece423a7e5c6a501b20d941848201066e425c4aa4fa585221f8c76fc2430e593b262f888749d531f644804e1f919222020d1c3ff06b2068c4484d958f523e9427988709a3b02ac0a6410387fe040c1ac4c13971634c254fc931106a30d44af857f066e1b7442a4a4b806600bc31089798aca16622b7c64711220f462e983f5028a0eda0d4c3d111c225e2049c0930352004c008800f140e282c008800f0026429c6928a008353003c00880130126282c0318a6b118a429c500856f14a628ec1b281a8947728ec523c5c1005928de3528db48353291c1fb83110c9628da016c02f005a003c1c481a90285290e2e08a3a8adf00440078013214e28044628a4707ee0c442b783b314862a7c2df8a4b13fe270408380d91b120d641df8ba4953f00440078013214e28041d9856f118a16144ff80d9153e24c44fd8c3512aa0cd41df909d11052a7e008800f0026231454f8a031826295c3528d1c953f1a9c3568a57182a296a525ca4707ee0c440098011001e16fc4ff8655146d16161c485849487154c1d9c0130022003c01085b12025024e52380630766292c0498a429497004c008800f0ade42542b783c514d60fdc18880130022003c54f85b10b7e292c4ff810701b2419254fc8d114d60fdc53680130022003c1c3838913fe1d940098011001e2794468856f064e0c440198863106e041c7bb835914ae258c4ab8a8a94db1d944354585805e00b481f456f805e00b41b0836506ce28ec53185bf207d0ece0318a6b148e0fdc0098011001e294c0498a0114da27047e580130022003c3038d950aca0082049c325005e004c008800f0062428c1a48d45140d018e1928063005e004c008800f006242141d9856f141616141fa889b080a101c204889f052a024c54f8a4308230d24208834a953f003c00980110cd627042ad8667153e14bc2998a470622190c85883c51d52280c77e87970d461e744978e1e9d530c4451a8a2f004617d44b2892f06ae1a8c35682270e6a296a383c51d098b110c2624585917a003c0088013210a16145038edf20a1161642288b9114915be84288b30ade3b7c5318ec90766003c754856f1dbe298c0088013214e28041b28a3b215e22cc8528a3f1d860d840168031080e092420f82628adf42141d9800f1d5222cc32180130022429c5008309216a281c3838551107222941fa84070812024c335856f0b0a27fc61cc1071872363a2c2c02f005a42e44418585027e106c09d50b9805e00b420a8411027142d6008800f0026429c50083091166190c0308065108a22941fa8405080e1024049866b0cce28dc51d8f61215e18e420a88828e0f22cc1d990850e0e0fd4828d05111491c1e008800f0026429c50083091166190c19290511086229435184070812024c299866b1382156c41a8db512d60d5c42a82270e6e1c1c3998a5a876742141d95051a16a2152214c55520a10ece45e8011001e004c2148a0121620eca85bc839114542c61b0836706c6298c51f90ad908a376a1d9c8bd10a60ecc5314fcd8c9a3f32850c10b0b4d10a6192802f00620d241a58429082222a2842d0852142004c008800f216242b21e7c8e112f20f3a214c325005e00c41a48429069542d60098011001e20dc42489f90066))))) (q (q (q (ReplayFast.packedGroup 6 0x342c56b809515a6031456186071a562884625884f1a5e21c439b8e09159534ae04a8ad30146028469583d31a8635142194d43818a39dc5614d2b818a2b0c6658ab69a171b2c6c24c9d8146028404180810876354421e4c79861232725f9cf6118f203d25f4c01d01e9025604a8abb1c0e025455d81718b6a385a04ac0c5158629bc04a8be915962fcc56b911b0c0e21c450a8a0f1432385461189c90c9632146b18d550cfe112c7e682d51fc205c25f9cbe91596211c0418081010a23146858d2b1d863f0c557874d10ca08041b0838915560c246d689551716350a5f4c085010602045f98ad71a163f0c4628d2b224a222405180a117d210ec21e83d9081d2fa61b08387155e43f4184873b17d2447a5f9d125018a2b0c0418081010a181c467912706c20df41c383891f862abc5558309040243f439d8dad17e6447a893c0a3014210ec21e83f5077e37444475125814a028c3e888cf0eca20aa53dc5b914f5382e32585530c0e382a891d1150445448610f8344a23f1a94389511d8aca144288dc74d1c1144664498107222f288c6328fb693bb08cc4ee51158146027c13681e304d5442e136826b03c6088a169c2d316fd031688585bd0189444e44891118342169a69fc61110e903160628d3ea21f028404f805b0286050405c80f8a21b174443884bb0f3a1e4a6d8c0a501461fac6d8510b955603146c08ad2818b234c06251098e8e2192879d09108d93846082865f0b4d148e2918e1098c332fc6118c60976f15b45db500b84260d2a6feca23144238546258cd10af536ce64581fc8d23017c2f4884306361a4222dc4db0bcd114e2298842818b16ec062405f88b62b4c02f885297ff06fc33f405f88b62b4c02f8bff15ad361619f88c9128135de24a84b29a7305841dd47238f3e1b8a02fc05f0d7a116c56986b710a6028c04f808304920dac1b38aaf1aee2aca133c7a910e1017e4368d39158e116c56980a50146027c02e87370e721cfc5658aaf0d86017c413872304d6099c1bc82229a7f43cc569405f80ba017c35f86b70f9d34e622d8d3c9a2b402c29e4721932e14f2376cd2f1595116e052809f010a116c56386b70d721aec3af849509661bb43904bd18bfa21c2390c0a50146020c0428827105a22d4401445b9bfa16d439086cb014a027c02f91070eca116a390c7210d9637f435f874d1a7e3452390cdfd0b6a1cdc36580a5013e017c883845b0e6e1b2c35f8bd10e4236125e8c0a50146017402f8db31a71116e5e8845b096537f64678dfca20f11542414e1b8c0e386a882c1610bd937f641b8c729baf0294051879d0f3e375a68fc0a30142347a4ecc363143d23a68828acb1bfa2b1c47489d8a20b1fac6d9510386160dbc50f51019362258c5d850ff887610141f950fd8146027c1138233155e0e1c3b3826aa1f726ac6c750f98ab63d9452d50f79d2a090a878c0a1013e02048784fd58ace3f5287ac4610ded33462308cd110e11cce41b8732a1e7214c050809f01020d841b68aab21e305040a180b9022543be0788594a1db12dc83584b8a1d70c144124a8f90662a3a874c2930f31438e1a483450312438a873c31b068a0f761ed83dd00d9439618e86bd06920d1437c86fb03121424871c2c100d9438639b8cb2a1bf20dc3ca50dd90760edc1de818d056a01b286dc04f0965436635e86fc8ac7142c0c6806c8ac315842b148fb92fa174481788910a3a0674055816b05aa23ec4828b7f124a2374775814d062e26c286ad0d50c62391464790d787c22202490c5d70ba206740b78920a1ab220c43f83e3191d434e2a785af0d2d43463a8823f0e59433e46790cf086e071c03650cf919e0c0c21a50cd8812229a865c8b31002101c45250c991723b0a863c8c9060a20b2862c54f11a61a82374c02b00521ba2861ca3506262372860c05913e21eb283fc56520fe342285fcaab002e006400a89fe946f0c2451b45278972149c25a50bd86ae0d64119810715d542ee1a480bf1c852fb61138263155d003e0078bec87e3003c1f85041801e41023e5c00f0f951ee600787b89f3b003c7ce42f1801e0bc265dc00f1975394e0078e52959f003c5674fb1801e3ec2784c00f1e113c060078f009e3f003c78f4089801e022276ec00f1db93bfe0078efe950f003c5434087801e021a020c00f0081022e007808a8087003c0214045801e0112549c00f1525108600784209c8f003c72346c9801e1b22722c00f1c8939660078e589d7f003c75f4e43801e390a683c00f1a0d33e60078cf8991f003c6474c4d801e3132676c00f19d9284e0078a12986f003c61b4cef801e33ba4f3c00f13cd2f3e0078bce97cb003c5f2406d801e01b25cbc00f172d2e260078b889737003c5cd50b9831a06041dc50b58caa2232858c5b701e942be2db813aa15713ec26e50a782fe058a852c62b1aad428e1598294a13b0fa40c38882a12f060c21c40c981920df4503837913ca0d8446483e911021f047d589f4a12b061c0e9508f83020592064c9bb11920fa40648305060622040078c8f0f8239ac0c588828193003c46483e9019210f26bbc3791aed42161a3834b0702087a36bc00f0dad4146325867a916322c443f4b8d88d2119c5c642a78d4a41941648199054d28b62d4851f0b4d0b265f58a2d20a10a9e7bd8b7f04a60a9c46d419984620b24389411d820a) (q (ReplayFast.packedGroup 6 0x2b1c0528ad3182e2aec3af80c51586017c02d838915560c2406c896115ae02f4303879d0df21bdc0fa84611f1236b202ec3d91105016e04f8095158e0294569875f0146028402d8ad7118a21741ec843c80b702140418081115a3f0c1848095158e305c55d875f00be017405e8d370f3a269c37c895f03ea08746d6801b00b62aaa04fc095158e02945698c1715760e1c2a980a30ebe027c13681f5010a020c04088ad1f860314561832906123b0c42388c514e62b5c555813b8c0e30c2052c095158e36845578763014a2aec09d8d8c814b02545638da1155e1d8c0528ab715ad28ce0fa84610dfd0ca604a8ac70ec6028c04f80831aa1029605e879d018a2b0c3038095158e1d8c0428083010222b47e18a6f014a028c51988530aa620b441388bd0fa22b6c6b1864b14461c6c70a83290af936860428083010222b47a08fc29b1b0254563805f192925864b08ab7814a028c09d8db88c9319242d248ad956e22b45694d8586220d6a69bc0bd0f3a0254563805f0dee34dc23f8aba9a6f025456380c51586017c05e86070f3a43d46884cc98642210a64ec3e91c3d2b2e32385f70cf526863e88d6282770254563879d0f822b5c05ec0bd15a6031456189a11576154c30380a50142027c4388a151c2a3194688857d10a6213c23080cd06c20db439b813b155502f605e8ab7812a2b1c1be88cf0dda211464e48619bfa358a376c759181102f605e886106c2021404180811f8626841b286ed15552186042808301023f0c1b38ad2827704e471384b2817b02f44d08abb018a2b0c3038e15199102f64d08abb018a2b0c3038cc910a62b4c042808301023f0c05e89a1157603145618607012a017c5378a3318ca154c68d8d551a222aac0668461027621844218847108a2b2c56d83090c96382c497871b15671c246b148618ada2aca09dc095158e0314561805f0142027c0418081010a144452980fd027204ec1c5886110b63ddc6fc8842817b020c0408085017a2b4c4568d251f8522b604a8ac70146027c429884f06c20dac39b8db7155d1a1e1e28fca817b0c1c4d08abb018a2b0c30380830102021434380bd0646030c18f8ab71f860f1443c8a1512b222b455589bb81b20d9419a48ad8142027c8434687812a2b1c3ac868710763022343c8ad018a2b0c4d08abb0c0e0254563805f010602040428fc30d0e34dc55580d91b0a1bec2308f8900be22b43438095158e2abc69b8aab13422aec042808301023f0c6c286fb060e343c1e28ab7064211cc4dd4d85812a369a69bc9a115670e2402dc05b01f22aca456c9a1157603145618607012a2b1c051809f0106020404287611a6e3f0c1c3826d03ea21c450a89591b0a22b45554d85860e35ee1b28dac915b016c69b80f90142027c040838b115933de23c85989343025456389a119ed35461359115049134de04a8ac70ec2028c04f8d369a87193c6524d37843234da69ec3c510e533de60b8ad299e71d1439641ed83da090a60fc1ed10852fb65478d8e867f078c121424d8e8e211c43440a7919e293a04ac24d012a2b6c19f8845014e2aac5f688b5183d2fb60538aab0b820cfa559c0a1013e0204456c1130271093604a8adb067e21140538aab049a22b47b083890ddb1704887424d867e025456d88b5067e029c555809515b60e24126469183ca087a22ec2930f290cfe3768ad3012a2b6c69e873708ba33ca126c0a30142017402d90ff087904ae1bf85b701e22872053cab3067e2b5c67b80c51586350c56580a7176634bc5698a17012a2b6c0418081010a35441df88710bee0934288812b1f860f145f6412b908a04ac6d086909aa32acc19f8ad719ee3fa40534cf7812a375c56d433f9a862b2c19f8d8d15a50cfe04a8adb15661b2c19f887f110635ec1df879d1a862b2c0418081010a0fa47e18309143e2abc1c390ac9567350c565809515b634bc45a8ad2849b031456180830102021430385f7223a2aea053cd4315961a9404a8adb014e093445e8ad7012a2b6c6eb8f3319e50936053809515b6020c0408085117a33cc1268fc304022abc3b38d2115a509360538ad7012a2b6c45e8dd719e61cdc1268d3c91d31f9445e8877880a2292376c095117a2b6a053c6ed1a86025456d88af0d960cfc43f879d19ee2b2c43b80a70b6a2b4c39c8bea90ef377c365833f012a2b6c67b8877115e21fc3ce8acb0d4a029404f80850e6e2fac37080a708c2125425846ed8d961bb419f8abb012a2b6c3768d4315961a944748ad30e7233dc052809f1b0a2fac37080a708c212e43b48aaf1b7e35445594d85812a2b6c3ce8c1a91d3025456d8cf711d2347e3b28e228ddb025456d86ed116a1d94679c09515b61b2c05280a310561f9467946ed95a6350c3764bed9a3e2ada126c1f50146028404f837d1bf610ec21e8ab707ea0c441df8873020e28544b2835906be09345f64d7b8106020404283e906ca3f0a6a8c8b3128121de2b3847110ed350e6a88ad3012a2b6c6a188529adf0c241ad4d51812a354456d48778b2221dc2cc4d51916a36c26a1c36906da2abc8648ad299b321243f58cd89a570f646b74d0b8fbe223c168911e812b021404180811a163f0c04a8ad31a422aac4278d0b012a2b4c365805d0e6e1cfc5578385224635ea685c09515a6028404f8d0b1576214c1b0836d155603c42db81429a17) (ReplayFast.packedGroup 6 0x1fac45e88a8a317136c8944f819f020ed28c4c8f10095461e0c580f6a30b013c25b51838d861b0402051819c8603dc033821ea2ff312c74650e98cca43a2640cc810d0145f618f831d140906a64728dad15a6181c3048605040606a28bdc5531b6942e628588c5217210e421a8187071201b415b83b9076a28440d383230c36059285cc50b057601b40c090b9076e0b6419087b1052d45e63cb879303e20a52754c7db1d5145de3a890c6a2eb1024452517381da0d1a8b8c5fd0ba920864108817058545be1f383e500d945ae8b585e8a2db1594684916b8bce0564269806c9bdf259449786af1bdd45a653880bc9d7b0f8475e51678b6a347a14cc2b50531459610686fa9c1b1f4c70689cea2c718b475f516184160d128afc2130df942ce45e883922be1fcc3f88017081242ca147c28f002d457e41c90b7114a06e43338407002d457640088a4a2b70f5c1ea806ca2b31d2404a515787c645561f0806ca2a712f45ca5151915e017286ac8c721a92f663538d6b0f3e2f628a7c7e70fd200528a6d14d0d8a1b1c4f2514d8f261e6417287e712ed452e8678aff0e7a2d6a867c7390e7e2c0202dc05b219d158e02d8562a1bb016c86e50e380b6438a873c05b21cd436e02d90daa1ab016c86a50e580b6439236bc05b0dad003e02d800e87e3016c1f847cb80b61f2a52fc05b14bd1ee602d87b89f3b016c7ce42f180b60bc265dc05b1975394e02d8e529e13016c7844f0180b63c0278fc05b1e3d3bfe02d8efe802f016c00b401580b6005200cc05b0031108602d84209c8f016c72346c980b61b22722c05b1c89396602d8e589d7f016c75f4e2580b63892683c05b1a0d33e602d8cf8991f016c6474c4d80b63132676c05b19d9284e02d8a12986f016c61b4cef80b633ba4f3c05b13cd163602d858c979f016c5e74be580b62f92027c05b009d2f5602d8bd480db016c0364b9780b62e5a5c4c05b17112e6e02d8b9aa2930ab41e7508f87760ed40d8908ea28f155c2ac8bbca28b1d3c3f684910c75450e02d8081002a006400b80450c75450635287390dc144fe02d86230c3e01b2391c6a70e4544f615e8222a277016c1f88881057e0d2a7eec05b00323f72718c05b0cd619b4718513980b6086483086fb0a12438a89bc23316a144d641b883921fd0f7602d83dc9cd703b41bd8e6a9feb181c6dd4ec180b62e243ca4d91900e36424bbc05b00323fd2290c1b91d810a961b182330e761a9410086e5139a275c5f88b8b11da257c88f871506ae0d6c0cc825306660cdc29081a1054a05d448089769d3b20ec41f87311d3a0ba41215133803a006c241806b044544c62d78594a25f016c314862d00d944b6449912b9b4a447a894c7990f260b9414a5127821e06ea892c05b002e005400c89caa23b1e4c88e8796913b20dc44e8792a247016c3f28eff0f2e229488ec6c722370b8c14a511583160d1a567c05b118a2b3a277ca23138e192c6b186071d6235643ef867b1c2621d44388b7f09de0ab446d510f80b61f0472d8cbaa1ff016c23f8fdb0dee1bec67e850b057e01b2011c847004543f61c388cf1fad43c6296845709b9135e00f84d7052d43a602d84d300da18740a985e89bc306bc6f050d182b20eea861c739162942b63e98b169a6f1da469b50a391a643aa843c1d10d3d41de4a18d2c98fb31f44d84d1d8baa17440cf8d1ca0eb1fc445150658812101c7e1505d860610f2825c05b104a208c181854d1c8a30dc44350419c2a344281ac1b501953456303864b0aa6288c5108a271c2a319462589c91a2235542d2887110ea4144234817509121eac68a50099056209429d879d1b8e19ea7fbc38b14393fa65108b829fc30fdc188835e9f63016c34681cf1d7e20a27c4c4e50a7902d605a814c9f0309bc3bf4f7b847a09a27aac3f71e6726c4782ca211129372e6e58dba8bbf14cc041451d984625d4448888d0ba20b5428e85de9dcf1a9c7734efd80b61d942a785bb06aa1a5c1c48387009e41dc25b844f17c13ba61888b0a9d8713f426f4ea18c8a19ea713c5531c2f2a5c4384e09964a080457b4e078bde179c0c081629be3019c3204de18182058a6efc05b002a41026ebcea1166617f45a04dd38f0e17bc2f381811b73141c3204db78aa636d441a8489090e25ac6f74db18ffa22922c2c3090aa6041c06c83651762258c4b48c2b123624cc2be85f10b092e965d28bb09b4f016c00b8019002a282a6d0c4951b1b12d425b8501090535b61008c309aa301341364d37809a09aa68bc2e90103016c0404985905e2612157c327055d2b4e1848ad299d31db477447338f4637c2397c05b02fa01b231dc7330e5d18de31b80690c75337e2aa900898fb20c48614c17805241925c6c02917192b6e01e9074855f22241574ad780763dea214c30b08512b4e1b28d16958f02646f04ac394b23e0255dc7c320692ade2248f54955f14dc77e4aab8d5a35b2537c73b1fed25863f790d0915b211c6e9485d8d863c12194c6c721d10b1e221905c83bf211416340c58546077a05ec2e119d102960f290a281471afc82540a188c212ba04fc05b002e005400c89f8812b337c042c05b002a006400b8a928107016c63e4081802e3ec202fc91d134d016e0428083010222b47e1805b00be0d94555405f80b60d840528ad30b8243c202dc085010602044568fc3012a))) (q (ReplayFast.packedGroup 6 0x441c035911c95371e1c54d80190bda120c41e806b225148ae1758f25223948a65db92250bcd47fe00a852f220b15b48824dc3a2de0c7c6e151a1861646821d3c75b074d3d96816806c9dcf45bc1a54cd58d5a2fce8108d1091af2cac58c830b0739215e46b8a388e3f47b46c78ae088eb1ab47b28a6c874f178c1fa84610e6e1c7c2b2920d23fe46d40b083a702b20ebc44292250bce190c20084051dce11d433085b111a2465400c8da70b2a2fcc50189f5108e33a404f89cd0fa6335223ac6751dba14dc294847508aa01b442b902c9dcf190c77352278fa62252773c4611dcd48964818451011538267048b0aa15b42b458a522396de2c6c5b48af10fa631e4910cda91129487e1b38b1c9dcf477c4488a2313a23b9a90acb6f0fa62da28ffc71f236a06c483f856523e91c7e38f88c910fd274e11082c28e3f178c38f91ff0eca48543c391f907ea118439b921f0c86486c00a8fdd13a61da41b58976a43f1e1c39b8bb70bce15ac84952158f0e47e439b921d002a484e42787651fb947fe200871e93a747fc42889d290af215c421471f8f0e47e42f192130e3e103c3c391f9243a2a6c90a85ea8e3f1e1c8fc849b0e6e103c3c3921d08c22a6c38f521d8cd6179c67dc56b0ada022a38fc71f0bda17ac00c80150106369c41e855110722284331802120b2280c4fa87350c0e33ec6744a9b8032005454d8482a437190c33091df11222884625884f16762d7c5b68b731fea2d5290cc8c91051485e8538884a42b226c43f52138f0e178c90792130bcd481620e9204a0ff02ec83f5213811a0b741758091094a20a444d9211a40219d2907c56b0ada0222902c41b0d4147de4e886e0998f083c16145e3a3ee331c2f1920d240947de2f18cc7241a47dc00b520d837206c4684520b839e01b28fbd1f70d8e47f28fbc08d198e159400d91f72369331e3ad8cc6a4130a340f951c78816103400b4cc7998e178c23087870936471c0dc92058802005a8e3c32907ea471c2f585e702be20e400b82eb081621743b292049aaf29b46d28dfe998f007c00d8d57107a1bac241878700d2331c2f34d578eb6355a903c07d23e22caa8fec2eb05c61e528f0cb0916ea2c741b88b0916d631d45ba4d578bc6129424d84a9003e1184241878723f201a48f0806b0036005c0b182eb0bd61e4c8fe85ed1072217433a8d570ed642341124d579aae0fd4902c7372407213c8ee520191a620a28eed1dd16e947fe4e68c23112221445ba51fd8036058c2f5801723f70b74175889b105147868f091f9837206c42f551e18036005c041816305c617b442081f2a0ff05f40b145e3a3c215942f1808f003641fc8fbc16302fa47d6254859499570c2c6554c1f9092307c39a51e18eb647828f9cb390d5a2cda89bd13715f947b62a98b1ea3d3213c5b651e18bc60244047801f0036120c3c3806902c61c7c20751c9a3922cd238fc66b0bd5178e04883210bc641fc1d8871f0d7a1bcc3ae874523a11c7e3b2871ea0fb367c3728ce9162e0804581471f8bc641fc1d3888507ea118439b840523c214bc19491df0e3e1d4442791dc8e3f178c83f83a7110a478429783290e6e101433091df0a5214dc0ac83b106420fd48f7871f03ea47a48f6907d23e33cac4284ee7909e274e5b68b5f1dce2dca38fc5650e3e11ec4e9471f8d861c7a8f7c41d083220a28f6d1e323d147ae1bd907ca3d32db45af8b7316aa1c8c64d8c84a3c73c4c42a51e18bc641fc1d3840502b20ec42b285e709961d3c4e9c06d06420c0c42589d3058547765b68b5f16ce2dcc5368c9b19d13f967f28b6ca3b32d743e98b5aa38b22ec34b45e38eca1d6c190801f08c21cdc241878700d201ac194874f0ed2477441e91e1238a178c8ec822503ca0f4c1dd51d98c860c841c7809100360fd48f1888523ae47628f1c321074a47428e2c01f0f0e478439b8461090601a43a7876923ba20f41948d9f07ea17ac8e283b10fa2478c0fa91df111e288c4e891e78dca47964278b5ea3c70c8404891d0a3c319ac3f891c4a3bb0ca42f685e7074e190c33591dca3bf213c5ba51dd86420e3c00d83f5110a476442589d323ad476615291d91122288c4e891db909e2db46748b5ea3b32dd45848b63207a2c728ebc34b209a03da152cb6115422b545b48b0716360c2415251d596ee192c5ab51d38c962d428e8c24703e5367e6cf8b5d0d5a2d6a38fc321108617b438f83b103e5473e3258b54a39b192c5a751cb9096210a8e4c607169d471e2f583a71109320e4248c82a38b179c2b284830a02126c29c51c387c601b28e0c61711a6434a8dfc2331a6146f600c801503160634429883b06c20d9c1a38a00a1a301b42698efe835f0c6c3ca87b31d7e0f7486840c1835e030408951bb96d217f45a251b991a6421a22dc56b08b5404610c83790699284e46590111425465600b9194a067234c81951b7860a1d441354bed9356258c5f651b58aca41fc48185eca36711bc25984f908bd46c6036916f22e546be1058f7aa35b0f2443c4ce38a9e338a8d5c5af234546a63fa88aaa34f20fc1a451a5842a0d325d6c1471759456635b9158a3471adc3a490fea3430f1469e8a1b0739467e60d888307da1f2a8cec2f904c5466e68b8730a3333c2c21c519785ba20a28cac015003228128c9c7ed0fde377a8c8c53b1055463e49c88f8a31b) (q (ReplayFast.packedGroup 6 0x473c6828311249d217e8008a228f1f030406384610e6e480c3c7850717c2163c89f91e90ed20c0c3a7920722de217c63a880d08722e740d3923f247931d69038fb9010e370c0fa82b30f2a1a8c64d91df109e473a42fc50722de1d3c5f0913f06061da48f480c1018e217c4068439086a0dec84a485f8a0e45bc5f0913f0b1e1cdc7dc885f09b2178463a8795107e47ac08880cb212531d68b782850566005404f834d140e27941b08c7490bf3c943cb8efb014a3b9a3c7d20301821cdc42f839709a61e1c3b484a923ba20443c7920b240e331c2ca520b83964312663c0f301d645bc0368cc7010d4776060885f072e12a426987690f0e480c39b92531a121654332920701e603ac8ee485f8ed2217a8a7c3c5073d326e8ef884f16562d7c3728c9b1dc5217e060873724161fa48a787e7002e279442f8a06a417030425284a92406484423d922f0b2a492c26c867511a64314816920aa4ab1b1c1478794a423120c3c3806b0bce1e4c3cb86c7052a024417e9210a4a7054c0ae91dda3ba01b2925c5e7249617b2901c0c10fca494c5f0913f094a480a929c0c10fca031c5c384a5117a22a4452902d105219b441b82fd0f2a005c14a51dd9f72021a774c3091dd10306230873701821d3c67791dca4a3192c70651dda3ba477a927c3f71b6d492e0d9907ea493369444a521b96562d7c5b68b730f3e3b8c64d8ee4a3ff0fdc59651dd909e47728f0c4a9094a1a5a8eecb2b07ee4772060c0c70e6e030441c8a3b24761fcc45e88a4a15f080458d40c18182306c3108be0818312a425291ff018e1cdc45e80c124761fcc255c2fd1051030645e87690956374c51d88a908f620ec3f987f11022478448186230b1e17bc060921b248e069c21d90af0719491e00a8162a43745bc8f58a11087147fe33188bb0d2e47a630b8be0a3c3179c917808f1205472e4e8878b99d247a2227c37d068d0e8e1d883a2818f1d9406343b18636492a063c0c708e61e2a0a1c45508a215ac3cc91fd16f60ec42f781b90285031e3c58471018d0ebe1b38b12874f0a2c3cc40c799de1d3c063878b08a2113c25291e108aa15ac1d383af0bdd32f665e8dfe8d1314e400c43af875e472a1d3c0c70f16114422784a523c20e9c22a81b90d1247f45bd87e700311a260dc83f50e6e486c3448018a3c3102c20680190cd61fc429c478b8ed21e2a6abc1b923fd1e2e1d39247249244fc2c780c70a0e0fd439b878b0de61d142f183d506060b0c14591e123e22db45828d5716cd1e2e1d392470c42492489f858f018e141c1fa84610e6e1d3c200840307aa0c0c3c5831b0bc60acc10783bb249b0584849478ba49a0a2c3c589d2a49b47c48ee524b8642088291fc83f0d8e48fa924c405018d178e18d85e2a48f0e9c1d6c75b17c10e8e1d683a30585491603e9124a47b212c91e52439656239c58c524186d631d291ec8430ce60c7c0434ced918a33b291cc61d00d948ae2a98b3ca427213c5b9520d9c2a484a8f7c37b0689408659d8b2b16da2d9c58c85531a221ab41859020a10f421c43a8b73163634845785087941e308c427888f16e940460c5818d069530160479238955f041c570441da2de4042063c75b018d106e20d841d0d3d2a0e4598cec914322fc843489b96762c642c28aee828714dc00c40c7818e0e9c0a185db245606e4541913f094a06e4207889b114240b2541c50717c2441c00f8aaf0031050e06383a7095212ac252920d0b1e11c491e81428f170a2400b86c71809050e30b85650e6e1d943a787691096050c3f4840f036217bc3c59241240d050e30b913f0aca3ee481691ef0846050c92180871506481a921c40f23fa48ac0448111107e17840655241985219cc043523f8196021a91ec3a7018e129428387e516f6120c89f9203917a40b2800c96510a22cac582900116cd465e8b783469af30bac8cb40c7874e35e4063862108c21d9439b83f50e9e480a063c737018e12943b288a11136465c91dc84f1c61031e6bc8565074e44fc25280c7247622f43f8902ca47747fc481801523f217ba8ffc08f0362240c2f740c7874e35e425286230aca024404682eb05ba240c2f7816323fe1d3c06351ff913220a26bcc3a70a0e1e1c5f09107003a15ac8fc91ff0c3617bc0dc8d790cea48e6048840ea4330c0c90c4d798ad6007c00e889b113e22041f88d78a46b275461a9213909e344459d51ff874e2f84252878707ea1cdc8ff921303721a2400c876524351a2616e82eb012206e433a86891051484e1d3920d8f0e2f8400e91f90ad617ba8ffc01d23f215ac2f781b9113622843359197003147e60c081b102c52a6e40882c2874f1d6c1d345e387ba0d2a1d3d1f9241a2a6c1d3921323fe178c39b84712471484e2008a9a874f47e49068a9b074e178c22d8bb70112022c39b9212a4631f943ca51f995360e9c2f1878723f244149199235246e14dc00c9230a4731d9484952378f261e5c41e83b10bd948d61758b7b011148ce2f385eb107a0ec43cc4a9b8eb62a6a672c56d19ca00528fdc1b1010e15b42f44a9ba3f6178c1d38a9b241a103c2f183a7153648348fd8565170e006400a923197ba1d94503522f8aca17a483f91f4a3f7178c1d38a9b241a159404884a9094a165483f8d0923f619d416e82eb240148b61b68ae895371e1c8fc922b153633ec2f38aaf0a6e) (ReplayFast.packedGroup 6 0x8cc57c40c18eca0302344c5e306360acc500428385061a22060c47103e244fc28380c70e6e03048ad8f45076e0ed40b092249e8b0c847a24221a2b60a2c73c82211b0f0c0c8ad82c28f17456c1dc44558eca33bc0f890a708aa361c2f884610e6e484c23991e5246a1d3c3c54a3f96fa1c8a22acd8708aa07c42ed84610e6e2dec51f8e430fa20064853914ca2ab3b6c440514d8cda190c2f891df111a483451150a788e2361e0f880c71b0e03027a2c3232125361e2838d870eb6120a6c3c5dd227e185c74a906706461cdc6c34e9586420a1c1de4d87811248ec76e4c138cc2199400c4a9ba4fa2d4a44bc31b07a60df416cc3b505b210d21d4c2fd087107c63b281f108a215ac2f381f108a215ac00e83a9112e17b41cb9216948721248ae49d59a622b8a44bc8970cd612940f8856b08a20e5c9438018912f031c0f883a908a2115437584730ad617b400e8eed02f60e5c85384610c86304c39b836123be214490d43a983e211bc1d444fb961a080457c43a983e211442b585ed02b20ea48aa8884875307c42b584510bda056422a86eb13aa198c1cb866b003212943a783a887630ec441043a989f6115423087371b3e11c493c81f508de1fcc036828305ee20a416188970752210a27dc47700da0a0c37987f305ee20a41618897075213ea500c3dd07690ec61d883b493ab07c422884550dd615ac1cb85ed13aa1d3c0ac8a0108de456a500c0c70e6e28048ef831b076a09bc2398d9f08c21cdc5ee8b7316da2d9c5af8ce90f3e1f4c4e68bd70efd28063b484731b3e007c2308737044211bc238806d10420a0c00c8661239527560f884510ad617b41cb8159018e280418d846f00da0f741da82830562275400c4a0183e211442b585ed072e11cc0ac84a508de1da4036915b003e0884500801905064962500c53720592756294853710511bae2b583971486390c00c42a585f20a9227dc6eb10850eb642288b51c7907c63b287691402031c06081f1153617944ea83ad0e6e13ea2f2c3290bca3a0227dc4fb1b0e1e4641f85e50f2113ee74a84fb1d2a179490383bd05160f5c0364a0183e203040638e790ed2280273cc3211cf1280606080c70e6e280441f924d076d28062548a9b03e2275406083ad018e1cdc50087e50f26179445e8ba69403280427d85e5076e0ee4191828b1dba01b40e790c4940344141cb914d140e3d145005207864647c45034e958bda0eae1d587989d030c847404a9b8ed23a540f880c113aa45ac14580c707aa0ed465383b115353a5606081f113aa45ac14586eb0f2a1bcc54d81f1018227541ea916a854b08ec17641f183e234ac06041f18ed21d6c1d680c113aa49dc7cd85ed02b20e5c3a792290642367c06384610e6e0a941da8e9514ce0a1c0f8920900da198423d91cba4f2479485791cb109e28545b68b551fea2cea152c38f08c20efc152920724f6479293bc0c124520c844ea80c724ee0a1c1ea83b4a513154c79c52878fe622f4255528596da2dcc93d8b5ea453275406083ad0e6e48a47cd8d87a20a281c6c38a00a4ef179c2f484fb24cb0564036526382be0ef2903cb6d1b0e2c5a39ac5330a6e1cd283ec3210d86482412080169e0f0a1c0f949d58eca030469585650eb61e1c2b680c10e6e2754194909293ab03043ad874f0aca120c03583ad0ed208942548787094a15442308737250a275493b8f0693ab367c8f29279215e41f44e689d513f630d49319207065649ea857d0af160d3c1e420883d11a6499478352858ada1cdc849527f93d21dfa740c29307790eb606080c706360eb493f85070b1e44fc1ee8e810bc549fe3b284a924fd4a0e18d83d323d54a0624085e2a4ff03041d68565018e1cdc2ca80f301d60c6c23d83dd00da0ed4912c28721250eb61d69224a4fb181c59c527b99d22df46b54f07802e482478382db105149e68f286e5109e48d459d8b730c0e2d52912c75b090601ac03480c1018e4894882876923ae0c6c10f81e5213d49de0af86650bd548269048016a3af0c6c1e991d6a38b198c8e250d18fca4342912c31b09f61e1c1ee86f3076a31a42f181610e5e0a2c14392249dc3024477052758aca492c2ca52738aca492c8da8903011e41fa938c5bf211903063b280c0a4df2cdc77dcefb16d149b61a58345070603da935cdc31dce0c745035269820e3cda933cda5170549963308696a4c317ac9308162a4c72dbc5a98a2f167149862b685e6a4bf0d24212834aa4bb2cb45918607163d473e8e78b74a4b7154c59f4a4389b2290a92cc2f5058528fe26c8a3ea4af192c591524f89b219842f3523f833a053a91ecd8f15d548465998b1118b62b9a13ec39f073a0b3413e5207961a28bc58852038fca22a28f4cc1914813ad60bf8eb4a3c30c446da50978312425a8eecf03158146a621a8439070a2842800c9030f1e19ac45440c18eb6030242ec08510ba2a4a7dccb3f1b362bca05cc0b900813bee3038b509c871e4c17287989a0b3b8c5934cc786ce0cd264dcb3d1636316c57842858ffa0a143ca4c75909246a25cec21506891e3e29889028183030406387370f1e20f442085650ada2f84241878700d61d3c3b487930f323b6c89487e510221f9c0f2828f173a19948f04b9da40e477c5ce843b0392390a5cec361173a2cac5928d8b164d2e764278a61153a2b445af8b671676)))) (q (q (ReplayFast.packedGroup 6 0x298439b864323ce2cec1d18b550c9e19446b9923322da285446d8da304622dfa1d1c159204245740c29206834333bc5ee8b050eb62d7c39b8b7303420a0e16485650b8a08a43218b6716da1f4c1f889db1bfd08a65b38b6d0fa62b445308229111a369414142c996761d6c5af8b73160a1cdc5308a9d15a22d9c5b6879f0d4a37fc4ed8c77189628d4674923b1b76119c30882c883432f745b9875b01822c145af84ab163208040d0856504420e8c595807d078a0c2c2d786170bca164c51180cd12b20ce21d1c75b17ba12ac5828b5f16320684110857116e62d9c3528ad114c21cdc94a8b550746288c51089d118960ec45378eb91b2a01644c1846b088a35d6184892e93bb429c0af906723cd088632191c1239d06865ee84ab16322dcc3ad8b5f16ce1a945828ad1153a298439b8b3b044227745aa8607246645b46ba8e1518ca368c11885531a2a26442d28f8d20ae22440d08ada9b5f1b1c1908f1e9aeb271c50a8a231d723294446805911b61f7c4cd8ce396fe14f40cbc1970d012776255875b17ba2d9c1108b3b16e62d7c3528b050e6e154c2f28a2313a229bc91d89dc8bcb22442f283f71655277658c8b5f16ce1a945688a9d14c2288c51089d120ae24bc62583b1061e34fc6ba45e58a9e447c8ad888d11221f441fa920124f6179492c82fd18264532110c221239d26561948e7909a6456a34dc323236108863218b1916e61cdc2a7911f11a649ec93c87d10fce1fa411090a71656072c1e283f70d36338c2f8908684433f7411044ab97ba2dcc3ad80c116be2d9c3528b0515a22a74530873709562de46d78aef16aa277459589951dc6288c5108a2713a2368c62589c914de08c480391df04ce353602c88db133635328efc7dd09121c426a6cb7f0a7a35324eed29306360f7493b8fdd09b21f9c9479236932b36bc8e744ab97ba2dcc3ad8b5f16ce1a945828737167612ac8ef8b2b24ce1a944ca87dd194a2774511499596aa45b435292330c0e2b4453089951442289c62589c9200e01644cd9296932b1a945aa92330c0e2b4454e8a61111a22443ef928d142a28644e889c913294a5e5aa853d0cf5499e5ee8b670eb62d7c58286a50956473a8b6ca6f0f5645b28efc31b07a6473c8ef9277170a0ed4269929702be0a4436290030031477e5aa8b3b16e62b4453083f51a2a22427eec4010806429a255c54f1fba234c59591df0cca198485387e90955477e2a7911f0e6e49ec3e892671a9d3f762a7911f07ba49dc7ee86650cc2429c8ef82910d8e1b1469c8a06a52f0ca40b08a06a4671ea491d916d96fa35ca7eec3dd24ee0c6c8b68bb708b648cc50384d90d8e0a4c84c83bb02be3f728b6d02105162e4469c83bb140e1784194509382b2424a76ed13f0aca476c07991f48747223444887d107ea4a4c8ad92590746088473c883f064645b43c984db1db94a560608daea5271ecc269854b08f6187c28643a3a2b644fc947822106060e8a947d13f05164a3c3cb5291802a25da947c5e10775265633f867b032e24044ca853d08d213c437051c3a4b23af48e147098e121692946d0070a254a2e3f482fd08023ec421c527787ba0c6c92cc3b7076a056493b511f8f66030492c423184621f7c88f527d89ee1b8293dc54f11a649e43da902ca4f301b40e7915ca4ef0a2c03652598f66134c926c6190a19379e4f3916a9a7f0f3469f42678c16099a6d7c5650b5e379a007c73708c236bc007469185661a4291dc4690f521b8228cc51b098908a64468a2113d2312c51189d11b961c8c6748d6b17b613cc15481790a3208a4262523991a648d60e88ce2a453260c23552258c2e434a7c1c7dd1f05472e100872287e327a46258dbb23962f6a0cdc3f10436279c0cd43f1857a1edc35c821307e2134c894521b93da28925bcc5b70aca2de290bc3671619476e2b280f323b5484e1e2830b07350dd61b8837515bd483632f8894a4130dac57b46f18de2003a849d15b21261e2426d83bb1a720c842525093a20a17b4420856b07760a4c8495207a2d617ac4208789077547f61ea82b70769479e89f8d0885db1fcc17e82eca0eb19ac83a51e58fe220a269cc3231a71477e8fe81b9214d321e643888ea3b744fc2cc51cb8be212ec2f351b182c22edc83383b70bde44fc810818d09fa19028aed0210d371a74256869a88ab299c22a821ca2ab0dec8d8514d8646281a853c0151fb942663f49098a043186491c500389b21f9c3c94df188020ea26f3c6170b2136f61e5900293f30f2c43a4951a0ce44fa179c90112a20bca410c4d5003120360358df0895331a41dd82e3052d12964fc8a072482279222ac2bd07710a0e5b38aab16d907c61be8a7e818f15ac00c815f0bdd03063a7800f8eca03043ad878703e2141c241856b08aa12a42f7801d0c4e031c0b1808d13ce441c2f8800f17220ad48aa400f8906007c23087371b3e0a6c91a8283001e0fc441081f523cd0a0e4279020818f03043ad878703e2141c241856b08aa12a42f7815f13ce0f84252849b018e1da4141888087632d9c5828b5f1b7a2c62141c80d05060ec2254c76503e2141c060875b090615ac22a8dd30c3a1e1c2f7801d095212948538163034e379a853c1f10a0e03043ad91070f0e120c2b584551ba6187403683a70be2118439b9213246a476a818d03100d93d1634a84389403) (q (ReplayFast.packedGroup 6 0x10ec21b830307e51e462f4869d0e0f069c0bd9246895b132c036449b89fa17ba208cb37140227520cacfc3078a4492059cd0912f206c483f400f8342003c4c580b281eb279c3e490d68167003c5ee8b6716be1a9456881a10e6e17145b984110c86198c71882c508161c1c5b688bd05fa38f441d849b016625448fa80f507a64a0c8cc40f597ba06842088e3105fa22f45b38b5f16e6190c33182c5001e1c1c5b685c50e6e2b44352840b1c7a20ec24d80b312a247d441c819523fa1f3c28484ff12f2164488280f5025e04d421d41958342003c2088bdd1c62102c45e8e3d10762d9c5af8b730c86198c162870716da171439b8ad10d4a126c05989511072030425640b3938a26ac3cf8b550d4a2b4453087371676154c3038ff51f6e169433f8e17142a02cc0ca89d10ed22b6c39181f916091c1e38388171d7e0564951470785221fcc20590990f221e5a208cbdd16e6003c5af8b67034222f42028410893731dc62589e90e0d003e677800e850b22bc3f287b11d82228a007cbdd16562d9c5af86a503421cdc5b988bd001e2cec2a982850822190c71882c50622198c59d8553136226ac49789c7153a2d543038db51c26122433f8fb71b1e06545634411947620e45e74285917a2cac5b98409080e429c71883110fe241d449789fb216e20dc41d8a15139a0a142a392a925722db43cf8dbb0e4634f42f881f5163217a483f8410850b2dcc4978a1516762d543038ff51c2e2db43ce92b4801f2f740d088bd16e62d7c5b3856509362f3c3318bdd165606845b38b5f16e622f42b2849b179e38c43f98311114a20ec17e86430d4a1cdc1428b6d0f3e003c4b189db0ed22c1411989d90e2a2c6454383bf086a47ac1b08bed15dd2a1e5b3823316da2dcc5af86a5250a35ac2308a1516f224bc5778369151d003e5ee8b5f0f3e06847188b670d4a31dc625800f1ad621c41df85f1255d0a160d088bd0fe6229441b82fd150e47d475f828521a12f3e35288a925661f9495889da89371da45ee8b7316be06842048407214e22f4718922f20ea20dc95c8b6d0f3e2cac5b386a50e6e2c1411989d916322f3c242849b0e2a4ab44ed4bcfa14e15140d088bd20ea20dc95c883b0fe238c429c91151042132c41487cf179e0afc8e88dc30115276618883c513b14ae675f9002a5634ac45b652b783624a7295ac68109b233ec88e880d0bcd4ace39b88a90fa21c4c119876916094ac61f887d111514abe0d088bd080e0bf48fa843508723c2c0968978a55b312c6dd85f10aca0fc43e8929b25394aae1b88a8aa2a3005c00c89f4931745444f387c907c23502383cdbb19d235ac3cf8723005613cc1df817905520ed4696826f13161dfc383878092a317744a84a9b95362dba6bfd247003235fa954c6630c3a4a9e0e7869ca3eb159484b91f512f14a961c2843aa37b005c8de522f8c4648ba951c031107638f2950c40b1b5e0222917c5650bd2054c917929c895b4a1c2568590a53b15942f4907f0b313b06760929c8dd71b1426d86eaa53f19ec2c9529d93ce306a760c0670fca20dc76082b51a811e4641b87911475476e03391daa24720ec1a342ed880e0bb2868d0d1224601b294dc4090cda22a294cc40d238e006400a8020a24720dc2699122a52f034c5c6524ba49625e294ac6a525292e6e5c486271736220a94acbeb171a1b82947c4bf23694a363028582a4f718948ab8880a4f30b840f58248a4cf058404549cf9b46273a8cec5b70b21283626584cf092926fe11d919c8c2b01644df861484c728341315255830606141a352378c32152434b5207815e037a8f3c8c9110e10f40e68c8ea1df16dc87751c186da2bca1d1c7b3074506860d08bdd16e93c1e1908f06a3631a048ca8a05052234e28c5c32107753ece0dc8fb29fbb3f741db515d86121a9410083631bfe15dc4ed514d85c60eda88fc30b13f53ec617e87e91f61445640882fd0606429c03684cb0a7138966198dbe9a0f1884683844d10fe323c712817f236a25e2881c4bf12f1416600c90589e4b3afc3f48f24a127456c20084388aef31dc4ab85771361421e00d80f6a0af2c8c1858b10a06b027404c8684a00b07ec13e432f865e15fa0d0c76903413c7e3998b7d20a935962c1857b01b6359276ec3db042a0c6c1a24da58f5640126cac8711a7a4972671d0551a591a0636390030d02005a42fc01f0d8a462a340c7e924a917964698cae8b272c8c4738b1089571f445c14445870a074421e43b18d8a136c53843a389a60ca2164c0210c0e2822141c323236240d400a4229a22a01b2110c1590bdd06866778bdd0eb62d7c39b85c516e606841148221059106865ee828316562dcc3ad81a1100a206440b879d160a2d7c5b38ad114c21cdc3da8ebf0f66059c1d1844516aa01f41d881bd09563b7459d44ab8d4a35cc303923322da283c50c88db184627244cb8681194a14f2222cb2b160a2d9c81081cf218a16f457783b116320f1488143b196560f9c21e843906c20fd442f8ee28747473c321927a85072f745b9875b160a2d7c39b828317ba068440b87370f6a3afc3d983a3227e424a1d1c75b16ce2d7c5828b730746059c3ce86a515a22a74530873716760ec45aa8d730c0e48cc8b68a15141e286446d8da3184627244cb8231194a338a1d8c7372042424a1d1c15902ce1e743528ad1153a) (ReplayFast.packedGroup 6 0x7d40fd820104062c1446d8d2d060a2e4c6a8848715de1c5438885a9020a0b4a6a8c3851aa1070e2a98d190cf61a1432681c2a1cb192c73d49518f5e254285ec0ab04f941fe35c87b703361be282bcd9f13613fde5888adf020e2642721c335223e25520e2ccef038934ee48f814e92ef37d410c8268859309e469d41c5a5460b241be81c511a225da46ac55f11a937d610990e48e1b1c341af40a1890a0282684c21922721bec239917c838b4a8c0e282c906fa164c604907f106e4afc36486410a0e1bda64dd26f15d618564738c8b1a350ece573905715d90b260e292a30b8a3ba41648679149e0ecc5968a6515aa2cf458d8af106ca041c6848b7723fe3cdc5d2896307820f0c6158d1b193613cc30a43b3a5460ecc52786b90f5e254437b85bb0a9e41ac962918487674a8c7218a4f11a23ba41d98df5156a2c9c58f8a8123da2c2c5948ae113fa03641b28107122e258c4d5811f0206411c6b78a2d120208cc8c44df591a24a8c5278e4307663ba46fa8ff7162a2bac1e283f717493fde9518a4f1c8623441d98df50aa63ba47fb8b1715be0fdc4fe810712c60d641b089769fef0f142a992a3149e23441fb8ba515da27f44b185bb10d643f41b090bd15b92e9606c8365174937d67748b3714922ae45428b0d24fa2ce49178ae3078a31e41b2896312ca255c4b889fd144641145fb92130aba22540ec82770cba197c5c043b39dd22cbc59f8b1d15e60f142dd854f06ca0ecc00842c985922c6c0e292a31a122ddc8ea91ff1fee1ae43d786f71f2611845788c9b1bea31e27fbd1ff1f26488a684c8cf108a3dbc83a8d089e7717047fb4efda5822cfa164cee9038a1b2c95182c9259a3bf45938a59152a2cdc9378b51162a2dac3258f3aa59b3ba435c87af0dee1be40fa8f93258a01f45708b1f24ba47b4585836518614b1646790fd060a4b0e251882ca5832ccc586927d15c6332c6d48c789dfb4a8c77482c91dfa2c8c8f68b2f1652415e3258f389dfb4a8c0e28ee905923bf47c9c5c1014d3bf60bf807c9d83258c63c417f919e31441828387106e20e496485e70bd214945088903087a1bdc0bf86c88593233c4228f6f150e219483a840906c20e240ca801920ca005c00a90bf05920044010426984da09a417d82489d0f1f1437b4e438b76388a6e9ce43014a1e62527c8d10b7e293a624c4850a7612ba0e2c1c5180f233477e49a18d4a44024bbc5bb10d524ae352896312ce25944d889df144615742af91df1912392c5de459391723a1a0f8c5c115d507160e28845254622d45e98f6f20ea1fcc432836106fa0e1c684840920ca3b0400a8019224a005c4aa8977151627d20e2c1f120fe07141b0838707124af42c98b57169e2c8c5ac8b1115fa44dc54583f718923c9a2c9cdd32582181c96241c583e241fc46792a310d626845ab8a51151a2b045a78b3316462d445ac8b1120ae0f1435285531ee224bc4fd8917135628544ce89550b26184430785c115ce484406c8e111a1e0ce457e81f504062e34182826d11b60404023892b038a046a4d0c1f12546233c83f8c07164e2da459b8b6b16b649bc58a92bd23a60c2c2a983052122402451089a0980f4a8c467886b03e241fc60388390bd2179c7748145258617045088f9314ca2a8456a8b3d16c22ddc8ea8b1b15e247fc3528db786ca36da7c9c6071f262c32961c8cf10d64b0c2e083051422149421e843b02fe06c41f98083057a0992603d2a3180d3e4e92e830b0c0e0f1459f8dd3060a10ec1fa8f92a0ff233c9518c0906fa20e443585e90bce4b3c966907ea59f03dc89192cda2de134c27f854b0996208c41682df100503de05d817d01ed41fe891812f20fe06c421b41f1919e07c2965c73b0e452eee183883317760d1a5fac6a50e762fd2963c311152d07c62f881f106c20df41c392c6a2bb1cec8ae41f1a54607c418292c990be4b34320485f8a164b220f8d2a30be24b0c9518865107620e442f92bf0c82142c27e85030bde208c41682df1006023c83f8163003607c242fd2a310be0c141c392cb259b06340c3843ca5973afc32092c98a0620b242fd2a310be17c49618361258f0e24962cee91ba601f48f68b0b1c1230c457052c1a5822dda961c86b0b823ba46e9807d23da2bdc5858e091f0e2b82960d1ff1dd229945508ad516c22c1c8ea8b1b0d4a0d8c6db4dd380fa2c7a42fd2a3101a30241be8837107221ac6e985c1009e4afc75f86412572217c2a58d76a57f0f9c0c59122a57b01f459352bb918232e44f38940a56b0fd463c52b385ce09225fac20101b22fd2958c5650c2e16c42c852afa2de4ab692a8436a4c301a403584d30c32400c9305151802a4542951c765001d4a5e0f18042a50b28846654b7d9fea2df4772527d87ee2c7a8ecd1d916c548be59c87d3167d47d615c82bd08711e468108790a3330d8c58c519795de4456083836906b543a606d92969c4f101c20490a68f9b181c71342118f9a084437e50d797622bb2868c4f324f9433658986a5162942de45f90cc9d9f1fec7675003a04243a42f34a7189b229c2760c2eb0812449404f8019002e005401089f50622154c35289fa828306ac0da81409b870de48cb4ba989a62ea2684c4070812369a683c2ff0865003e3ad800e979f22bc6834a878fe6101c454498b881a021c34dc56d0d35254635c9002902f))) (q (q (ReplayFast.packedGroup 6 0xefc1e49123019a15f44ce8c2b1c2a32fc4e28a15201a3cfc7db8bef1a990e465b18b4f07ee32145118c65125a0e4277acdef0d4a0df435181c523e62cd41afc7af12a21d6437b867508fa06e48b7805a835b071432181ad166e154c7378b6b164e3d8c68241ad959e37bc95d81c50c8606b48f68b23165a4974597835f1cbf2c7c467837d0eb21bb443588371bfa43946b1889116521f441fa87af1cbe31f625186f686bf2cbc58f8b23165a47b46368ab5148a2a043218b251a2a1d944968d631c96297c57087df120a2bdc0838d8f04661cec83c89ab090e31f20d6d2bb038a0d7c3218553035a3fca72fc759119e0df4604882310761f0c95786c8835b1d941af81ad038a37bc770840f0cea14dc2948533119e0df43218c0914be39b4411883b060624b486d8e5f0a120efc956806c835b0d7c4678def25760df40e281b9035a10dc1df81c50c86154c77a8ff39a963f5e4968af09deb0714321892d1cbf154c08b8d4b15cd045e2a9860710ea28545078a191c2a319461189c91aaa3edc79f867f022e3bd21afcdef038a2cfc7eb8675167e0714321927d1122288c632835f125a397a1afc1c50c862cfc93e88911446368c4b283111fe62cd43ac895114be2ce45008c710b420d7a7f9c643167e49f44488a231b462594188876514be2be4500873b06be168438a4fd7919e0df432181b9035a10ec93e830511220c445008a2312ca0d7c4968e8a9bdf0df43b285929b3b17045744acf838a2c2c567866b0cda25fc7e14d7d9bde288a0e1c9ab036f30ac62589b11afa2eea023c047036e2cec5b38b2b038619943308663214e06846ce86a50d5a2d7c5b68efd91a60bf43d787e91049367633181a10cc62dd43328661214e190c2a98f7114420bf473287d11b39070e0db8b2b16ce2cec0e18efc9bdb1ff445e82fd0f5e37b277ec1b71fe53b261c38fd69b6316ec3af81df83be218a0dbc047036e326e330892d0eca27fe2dd854f21fa0b4e02790ec83bf077c43541b7808e0b4c51989ff166e2c9c1938b691cde4af40db8c9a93ff0c9c35286ad13fe28cc6d88b2516521d649664db193fe0c9c567c76500fa297e4678387060a39b433a81b91d0527fe35288450cd619b445c89ff1b6128ce6768acf1b3d27fe336866b0c8633bc4bf8a33002a006400b8da71d92297c4ff4db1a3e636c42894ec9916a211400a8019002e38a44fa42d3808e190c1698a9516a22cdc52c8b270aa60c2c7378b6b1ee224bc49889c51442285461a910f19de3bec6a68b689cdf19ac336897f013d0b4e16980469b63101c6d842d399de190c1698b1f24ba23944968ae0933326644d54a338cd619b44bf912485a724b41938cef0c8628cc1698efc9b6f346c5794d5998ba3b8a169c2d315ce2d5c52fc3c515a50b4e18582d314ca2b545508b7715e247fc6db42d38aa60b4a519c6430cd619b44bf90bf0a262b4c1e28cef1b4d25fe422840712fd144e00a80190a2525fe45a89298fe622920dbc5c1009a1dac7908675036e06b47374513802e0082253c7650b82388a082c55d090e36d2023c1c525462d9c49480470d4a2d7c3568b6d0d462cec46987af020a257461a923515de43d462d410596da2d7c3d788d31656171452f8b73078a0c2c59d923515de0364687833506722c141b081f5060a1bfc13684a71059011e49481c5008e2d7c50981c5020a2dca08dc2ff042e3542082c1c516762cac185855313f625544ce83c5008e2d7c49492a311a604143d7811b01b2316c5198338823748d45774105838a2cec595830b0aa624bc51189fb141e2d9c54e8ad114c22db40828b75078a21cc69f8a6d1ab21e9c3d28512820b24a40e28b3b16560c2c2a989fb12aa283c1e289bb15de3b244bf40479252071459592a31ea2011a080c9ed1211011e1858b6716e60f1459d8553136226ac48489df13f624544aa899d11a648d42a78aef01b2343c62d8d1b066a0ce458284690be218441b081f50dba0414182869d020209b40de8047023545f623e806ca2e31ebc45d87e52277153c411497f8a9e16f48e24929838a2cec5958b672276070e6778b55153a29845b98607078a1ac435786a50aa621d450a8a191c2a2724517910f1f1a2e4c494897f038613b4236513b838a3fce59d8ff31655324e2a58c92a21f036c304857ca1c3072421d4ff396aa154c1698f5116e523ee2aa88fa9f071cec7c148f78fb623da5d2c309174921f643e8e2e9e071d6c8874e6b87ce39aa67fc55522e132e64638cb91c8a2502509c8cb142633fc61b42a78e760a9a6a6cf031fe523ee01388fa98a73c0c6a641a986ca06a2277cc5309dd0a0e0b08282930b00f44c250b984324382636c48918d90bce04d82f285b3100416c44a9863612a260fc6c3183d21f643e90b89f6301ac89d4e6b80ce39aa75dc31b1d751a3e3478fb0912f100444b42318e7608c26c3c06b1b0d1a260358688a29f163c93950cb837247ea74ec01f1d393a862f98ea0a097234c825468786161a1a85bc8bf25513c960338f24a1571ff4950509d8cd242da780c7c9243133ce185914e981f1adc67944238846427252fc8cb14bd2aee3638f00950f22f454342118d7a084228cc4e70a31135e04884d6898b139c2624a979092432a388c6b71575114622890aa8ac70b042b142d38616181c54b88e6820b303c5688a9d14c2) (ReplayFast.packedGroup 6 0x2cdc5a88b1516b62dac5b4926f0aa60c2484889631356271451089910896358c7588c8506a23eb2104c14319de213408b820914922ae4542841716662c3459a8b3d15f22cfc352873b06c6192c184892d0822258c4b3896518ee277c5118e1314de353c7588f828413050c677884d022e154c1e48b11151a2d3c5ac8b570d4a0c244d889fb127a258c4ed89cd04122bf489b82010e760d8c1188a6f04a60d5c8ef83ff05e5082667788cf060a1d9c1c38a5f259221945db845b107228248b5829304121ed46c343c98aa6050c677884d022e0e3c11486070a261a041e4864b163a2c241008363061230c44968af28793181c35285130aa624b44a883c9061223944fd892f155229d44ce8a0f09dd25465588a7d163a3fdc4d58c651856312c27743c986120f22449cd631aea288a340c60716262d8c32588e5125a2ba2289ccef119e0c143b3838714be21949648bb708b620dc41c883b044245ac2f4806b0f6a0f540af92590d02209484c91b122a20fd44db897b0fa2192c68a889284532c6c5b08a6523aa24b456a817f15e106a65848d6d15e505fe18485531b1e26ac4ab81a88287213408b8ced02fe37ec1e9837d0426086c3ac86ed119e164c41b8897028612a476b81610f86340c37b882308ee022c40141438eb221ac10d821312a234c43d784610286128c41187d1132a2a3c5cf8d631446385451780210452144a5cfca0904524162547ca05045246c24caca0b0452369a1d9c6070c9622445cf8d5482ff33b442681170eb2233c0bf8845080a27bc4bf8d050b2641d44538cd10712190c6d39059217e181c472417f99da213408b899502fe0ecc59b8b33161a2ce457c8b3f14020c2487283630c96288c79c89651b462a3c63843b38eb2154c1d98b5116222d4c57e9137061227f41b189631ade041c7c98ae68767154c3658f670c0e0ecc52c8a9515922c545b58b6523a60c2438d8d631c961f643ed88f7120a285470a892f1f763e3480743b39ece1d6449683b3163a2c5c56f864b020e3d421d9c6070aa60c247c386a313f6267468d83b315e53e1e18486070aa624a46fe896313563e1c3258b0915e60d8c8df4f879e3a439479f417f8eb233b452f8f9302fd3d9e2a98b69163647545b783090d5a24c44998d8f1fad26563ac8ced0d72254469887af08c2426437c8f6714ce24b472d847322b634e47f9907f1f0e144c4ca8020a0ff41644ca8a089f0f154c35c87af0df2299c3ca87d103ea181c517899d1846358c58e8b0915e60c247c34ff39b4e282c4cac40313293d9e3ac92c49ec723945764f51a22e39ea539c38914e5004e70a892f0af60c541898012828711dc0a192769def0b1c3734d83908a22d46c143a3862a23720d7c31b0d8e0a4c7a881af0fce005c0af83bb07460f72660c10b1f6d0a0e2a98cc0845305842b6831b011e3d8c14183431a721484114428382c215b40658ef705053d8e071810d01953d463f48291035d08a60b0856d063645ac34d85ef074a134c1144e5b8f86396a77ac06704362f9276bc3dd00da05642544e9b8a9612ca737c31b07ba439c1a3821b01da01b272fc5e1077137b683382969afb21141d688b520ea334485f4d05908a3412698c759035934161d688b520ea3f0c668c66d1937103445349ef908a0eb445a907513de144c3368f6e838318240e0867e959f49ec43f4a33881a2b3a018ca33064605840184acf82be3a04046866d13162a0e26d80c694671ff414890ab0d8a136c3cd49ef88164a6207ac8c101ea01723dbc891111a0fd43e88dae8e1343a4199422189b2088495c435f967e2d6492d8b771dde181c0e2c3091c2d06862dd875f10d5066e64d81c4822f011c08b8b3b16ce2c645aa855306be2dd40d091cf0f6e1a8c35286ad16be2db40cd8b730c0e24a46fe89ab0e1222323dbc11706be2dd459591cf1676154c378c3111ecd0d7e08b804716322cac1af8b670de21ab43db8b6c9253181c6158c4b19a228ba3dbc8bd0fca254494d8ded214d1bc659d8b5516560d7c5418b730c0e154c18889fb17e62674230857d019a2cac59d8553062226c44b18b67072220dc41d92a30df61bdc10c821b0f862c148b7915504660d1c57783611a610d7e5b38f5106222d7c3528b3b0aa62d545b98607136227ec4b189db139a26742be80cd117a0e4441c883b06be2c1439d82330e261f448cb8b05107620dc5af837b1cd60d2489181f50d224b2c5cb8b6c86bf2cec5aa8b730c0e154c18889fb133a15f406683790ed20c146e1835f2592152c3218e9a872322f41c890751c62389c4944391917a229c83a8e2686bf154c18889fb133a15f40668bf308c226c44e289ab1b6a352c7db848515de03f40268e97096606f429d867c83371edc0cd907f0de21bf20d6c6b913dd045e02381c50c8606b4351882f106228cc08b8b51166e3bec5b48e6f16d60d7c6158c4b212228bc6b98b5b08c21e743ac86f686bf28846824117808e2b3c0d68a330d46071435286ad1bde045c5b08b6f06fa0d7a08bc047035a2b3c6f786a5146620bc0e28643022e2c8c92e8b2f1cbe2c9208bc047035a2b3c77a8def0d4a20c441786a3038a190c1c8875914be0714321811687932c245798f3f04660da40838ed6822f0df43ac86ed125a045c5468a5115822d645738afd18da0fdc77183691af9045e30381171bfa)) (q (ReplayFast.packedGroup 6 0x1adc7434ff78a5a115c2644e89870a3a220b1c069099e021c0b14f358aca467479a4ff3842643627d6c837114d04462db801b02212f9e206815f20cd0b1e1638be709893ea61ee828c9f27115c7794f8789e613b433d4b6f96de1a9c5b0445f891e117a7c1c6c10d8602227b3c5650b2242c44bc47fd880e1ff44544a339466429a0a9c45b0bce17a426981531d7e494a7b1c21b1f513cd62b291030bd1041635781049e2b48fc1cf4edf8b66407276bc21b0f8a1bfa4eed167072220ec45e8a87080a22a43f889dc9d870c0410a826c9ac314ec6b04eb396ca36ec5ad4135a56e22f45e785650bd222a43f88707253a25e42c88153097e04d440b4e9d81e20d3272fc30104da0afc413428d8642005c14691c7076937b61bf913882bb05742644085881202126edc2ff086609741614d6d917a290a5dbcb6d16be1e7c5b9498b908a22d47ae458b8fd62f4a088c565003a0c8c0b0898b02222edc2c580ca99db19ac3368018977b041c7598bbd1add332600a8019007d3046072859695a728546258c6517da3c5252fc66b1905290e2038a42940b1d7c60847f98e9a03d2346cb9b08ae2ec22f5d18114fd14863fc879a875b066c4238095075a22d466843ad812a066c423874d116a0eb483a80f58fd6450a04ac19b012a03d436086c30d7e14840af81b91bb514860cd80f50d86025442383bd12fe19d4770824322890ef6249819a81eb0254321819b108e1d3407a88cf1b6e3024346866502be06e452f8841140a219429083bd1d0217ac1c48425077e456c13781eb0fa22a0c5698e5b0e62152c242882d0f3a33b46e88bd92391297e04a868d0cca066c3a68a5f0372057c046884719921f8c7408ede9993066c346808d012a19940af81b90e9a297c6b688471992376a569cad31679376e0468087064635f26b6c74d108e007c121848f0e611a360cd8847012a1d346db88cf0d1a19d2680cd01002d1a366db868d002e35b2346c7ef05fa33d4282868d212537466e8888c9bb3090c39a4db78a6614dc3954d83899e17b26becded077935b63328c13002a30fa16dc2df05b61cb269cc2e105ca1cb25eacb1318f22ba2505cb1d18f22bca265ca4f11a216ec25b8ec9009d126e6db8b3e812b066c04a8493919a40e2051c28b0f6a1e5204ac19b0e9a03d404a883d0d861afc0518161176e031c2f7880d0122132c50540c782c2126c5db409583361d3442384931a02031c047809495271c9c413449383361d344238a05018e1fb45cd872b0bde124c93340c7818e066c423874d080621721afcb1d16e22d8c353835e9417190414b818d1a7128261c488ac8937126c6ec4a058ad615b461f485d9762020c5ea872c884f1df490d888e818f03d434d819b0e9a211c05180c7011e024404ac7ed0129028e36086c30d6e028c5028a090042010c0228a0b13ea181c325863b0fa2372a063c0f50d36066c3a68847119e031c1908d01002e057c1db88650712109c89340c781ea1a6c0cd874d108e217461f856b15262034063848f176130fe02180450e612a4e2f385e902be2ec422b804490bb1a6c528885d0fc63afc0428a9302b2483c61f4d0593762b9a569d1d515e22b4c58d4ced96722d4c7058b6e9793231402e4b8986122c4a42ec69b14a23e9400c8017008a466c42e47bf891e3a722f5c72d048207ac9319142844318948ab89e70c4e2e24145822087571efc42091c30f7a134c44283ab0bd51efe4218de717921efc4424c9f966a2d8c8e68eaa97631cc468b872a973714c4296872a93ff14b4257419b8286066c0a185bb06aa24b43b2854f06fa27fc3308c0708362e6a5cfc0f707750b4e46885bb1d92293c1694b9b8b7623443af8863107620dc764923722b62a3c1da815914ce01b48fe8f5e972b1ab43bf4acf8646327a54dc89118ba21ca547c83921ba17a2541cb3f163a2b4c57942f585ea424a3dcc6b905161ee43cc49bb861226ea52ad02122d52946500815f0d363a040434a01811a023c54149ef880a229a4dbd22f166d265652e8a99159a2e524c8ca5515222b145ca497f870e233c6ed4967849209aa063c08f011a057c04380c7052e13f43c5487d918a21f402e49518d7a332244bd14d0775224e3cf8b168d0321d44398a9b0f3e4722289c2fb04d513262f78ec30bd1104610b86f887932e6c56742219cbe0e9a104cf3510e9050e42681170286082418d8dfb07a608842028d830d220ed2110c20906fa213408b831b07a60d1c46788971bf6050c1108229077624b407b422989921a42110c37d06360f4c1a38dfb125a1d9407b8c09077620dc41c82210d21082667788cf109a045c1048845080a27bc4bf9075114e34146688da70c86416430388e5125a35f2104c14319de08246cf8229166e2d4458a8b5b16ca2da43cf83090f9908a61048cef0286213408b838f0452105c5998b3516722be459f8a010e764942114cd9f0aa608a45888a5115822d3c5ac8b5316ae1f4c18489fd121220d44fd8963135627b44af899d125a2f6c9088ae709ce0d940838d8f13762ec475690470b520f2c82442298aa6367c114860707922c7418489fb133a24b46db43c98c0e154c325892d12a2224c3e98f628413050c677876d04120f22110ccef119e0c143b3838714be4b24110916b0bd2019c3da83d502be426421e80811a6e074a1e4ca951592) (ReplayFast.packedGroup 6 0x240e05989030bde179c0ac8db89043057c54784c9099e17ba3fcc91315f11e3e09a8707909226b2336cb511a5e2d3a335c6c314fd193615982968c93057c20688ab10722a3c31285e88bbb00f401c8a4a818f005400c8017224a45447e18553018e280a252cb7316da1ab42a9860715a22a745308b5f176e3fd43e68a15062a0c4c6328013054a241456d864888b71ebc35c90f487e70c4484843f18d921f0c0ac8a8e81eb03d45b44341826a2a1a17bcbe5042e01b2152c64d21410a660f4822282a71a9c6da4135816619ac336813502a61fe40cd42418e8e1adc5d841538cda19ac09a8e3102a6027c040800f1a5e454442788530e7a0d9c9488fc3060a30920d3c84f10a61cf41b392911a923f0a0a9c1350cda19ac6768081002e00540228240826b02cc09a819b1172290a09ac4070cd602cc6b68135022e1fcc45e82fd001e0e4428288251076456c8fe92651fb904d66b6840719de1fcc45e82fd001e14144128d45025b10d421d915b22de0b040c283f281eb3bec75940cb9a962bba063c6a7223d02ce059866311764892059c0b30fca459c1a080c70c4644fc75f88bd01e9031e06580c722ce0d0405992930fca15945c385e902a6450c853809f025a43bc50888bd22de32bc9209290825b15940598b8722ce032c06387e502a62f3c6d380170bd205141a0914319ca116c7e188bd11520fd420284a5224a43ac3ce91a081972a1c063d167068202cc3f2866b0cda22f40638e310196188c89f8ebf01eb0c0c41240cba2ce0d0406385651a4a3f0c8778d81217d031e45e92930fca159417e8407018e20ac311909712f2128c2ca40c79d7e01b417b882481672f3c8b385650682032c0638a87117a02cc23f847108f603d48b781350bce17bc311913f0606339c093870723f210e2059c0cb117a2a1c063916706822f3c2b291db16f202cc2f8913f0c3e0c0c1f28ce7053204b46bf87d10812229c21c8435106e06f40d3836106f23a1c2f7804f1fee12cc29d885316da2d545af8b730d0a0fc44e2429987ca0c6c2028be7212a10e2059c0cb117a031c5bc91db150e459c1a085650bce17a45088299025a02cc3f582a522de40c2152c54b09fe283441684b3060a013a14ccb79117a2a1c20283d302be242c8c688a90872208402787f1102a35da146d14b10a107ce15c8826818f032c8b38341179e1594063847f08e211ec54388bd01ea04d42f385ef0c4644fc1818ce7248e1c1c0938d572536021c21d918d114e10e43e88361106e20ec14c82bd23a207cc1c2822702ba2db458c8b5f16e62bbc1f88107026f258c6b74135917a1e3c481854519ce208c18187ce81eb22f4543847b08fe15948ad89dd080a463445490010fe2179c2f7913f02be0c0c8a8884f2352433a063c0cb22ce0d045e7856501ea031c45e812d0fa21fac3f881350be2188c89f861f060635fc20488a7106e3a1c0c88ee90aca367c09b815d14c22b445b68b5516322cac5af8b73176e2bbc5b383f1078a385c083836512c626ac5ec855d0abe411c5de827915b50576429884f075e0d9c86141379dd216dc0e48597087610e40668361070a0efc74a8fca826b159409a85e8825b22f42b2929b253a188c89f861f0606339c6bf412782ba35fa088cd2f1a422ba2063c0f50196459c1a088bd080a031c45488a70fe220ec79a8623227e0c0c1ea8be708720a3421a80191992074c02281370969031e5e785650222031c0b085ef0a8a27fa07aca8701970a94335866d01ea00543f99167068215940968623227e17742c782f7117a101c41288a50ac620ec21c84350196049c78545db892e209a096c2a51f3611ec335866d01ea00543f99167068246d4096815700da0bdc45e882b094649d21a0c74f001d0a96335866d01ea00543f991670aca0a94311913f05ee35b445e8407001e20942b1843918223c2a152c66b0cda03d400a87f3003a459c2b2812d1ada22f417e800f0a0a137c925412d803a441426f854b09fe4a1a07ac66d0cd6459c096847f08e203d47188081002e213c8a880450e72090404f40f5825a11ec23880f50cda19ac044831d1f52453c152913f041e3b9a152c66b0cda11ec23880891f523e6c23f8bcf236a3bb493a907b09464a1a096c0f50cda19ac8b391db025a33b40408017008a3324120800f0966152c0368ed70cd619b404f91671c620a06697915084831fac3a7863a825b03d48ed866d16f2074c096913f05ee22f420383e5087104b607a91db0cda2de40e98979117a0bf4203843b068210e207ac66d0cd6459c096847f048238c442791510e6e1ce407a809e848304b4238847f22ce2f3c3f98089048244fc2ee82f70502176c6b688bd080e0a9400788250f3a3a5458c8b2b16be2dcc58289d916cd3a568a591f08bb7102c74a42418fe604b47cd847b08fe2f3c8b38d6d117a0bf4203800f1056229441284a310761f3c8fe9274825b19b43359167025a38c467680171f86011466485db22a21d6c12045db802e33240228fc3207a27943b48241896a16dc69090be825b1fcc8b385651ece188c89f85db05ee090400788bd080e20942b1843508723c2c09b812d0b2d09067c182409f972c645b98bb71f95090622f8cd9048202227b3cf6712f222f417e8407212d30462db8c10a0ff023c26c8e06a0931d8c8b2501d86ce0db456f500f8e92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e2092c04d070a1e443ab8513024a16dc6ef89d90eae144c6ef8491083a044c00e84830a8a12ca4ecc7910eae0134020853e8a2708fc2894979821a021c2478e9a825304943c88757082a0e1402691af02520d344068ddf021a06d404391830866123c4b3c25b0e6114fe248853f0965010609287910eae0e1402691af08de14240208733060a464c78d441d883a11f4616490389662266284882690f72da45b08d2f16e520563b189768f2304a41c2804d060a1da469b8d5103c620548b78385009a1da42a58791041612cc2848305104e09ac17482489043375c2f98b4a902b259c406c091011a0be4135808308651ff61c2804d143a12dc25a81cd0a021fe68b791a500d91e461c2804d060a09ac6a881e30e4b0924048808d0ff910561c2804d18760e1441d83490416448c6e188371072013412d8415143a1fe411f87250e5246cc3c88733010214fc25985091e351fe61c2883b0692082c3fc808d049110561c2883b0692082c89181d1039210542178e71101a092404882e9109600c433888a8901b0e1441d8dc30692096c891842f0e4a1412400c2e90a091ff624a87fb803a044a3fcc3851e7628742de884b049200c40488671150d129659d8b67094a2d523c8c385009a010494b8e97085609aa399c10d03923a5a34dcc770e4607ec3998c4b0d4e36ec6b590d106560f344d888f90ac23f3a343c6b71bd114ae29585370d3d198e3af85b52269162e96186f6876315545a642b187d223144404295870e008c0cd42858ed60e04684428190660c5418985a9054a2b6a0b1c19b108e357a059cb2b0d0e2c62042c2270c75011e35b874b06fe44e441d8bb0806302cc018819b010a198c2c54031810a198c0b1803101221fec1d882851176228a018c69b010a198c0b1828107e202cc3c882950062011c58c883924c220ec41b8e270ffa0ac485347918502021433181630fca228a018c69b02c600c4519469b82c6021433182810d3602443fd83b1050a228a34dc1630502021433183f10ffa1f94007929b013e45c448146498f6a2a8c41242b1810a198c80181cb0ffa0fc4059916f087210dc17f82b905620aec92f837b23a22e4405c80f7037512b610d86f887e321246e743b189b21fec042866317c633ec52a85ef0762499a1c8c14f04f9069e3a5906082c7021433181630502069a0b1c16307e2429c140869b16560c440598b6d167602142a9864925462d9c02386ad13fa2c644ed83911c4e072c94d883719621f445828d4f0e762d7c2a78e5b1dea42dc0364163810a198c1408163034f297c95184ac82c7069c32483f10502058a3c7c21717c9058e042866325461e3c41c81630812072c94d885306c210ec40a83030f21058e04286630032005c0b1478fa13a020400b809f1992214c920836118764a42324c2810c91069e14086490f1e0fc414086490d36027c00781a712051e3e0428663001e12b62a390750fe2208c41588390576408434e85e70bd205ec256478d8f4a1e9c47c47098032005400b8a028d370214331840d02be334454788390c3217a2324c0850cc63002264c9b118c60d5a1f8c0850cc60a041a092a30fe622a416e8e628683212440088a2852b20e404286630c36394a140c8bb010904d60e492a4810b02cc042819b026a162a110d01124d9058e00a84c91c0e00540b184de822f1f1441340f58d6e1d143954085826a02cc07a82210502045c42487f511460a5407a8221026a02cc14081170d7e0d0404243c99856255c384857a852b136435f8bdf14e23b6c05e872c85030a0407a8135068208843fd8e1d050b136441b883914e21e6c83f801b05290a0609a834101ea0a0435c808525460a141e48409002e3324692924120ca4a441bc8976850b349458a8853109e0dac85c8b00810b212463a87f501090a061a0828507921024140809e879304d407a83ab917a480a142c0f5068204d44248c750fea1afc042422983d6090a110c0f5068204d40598285044228cc3fd84d917c633ec90e85ef101a05640b0806d0756281a110c3c90452429c500840d044219221d5c6c517510a1620280f5075620dc41c883b050a1fec7678b870ac62ea492c428587560a1409a80f501660d043f28a51107620e441b8e59051645ac8de8ba90c810eae09a80f50fca22aa114c3c90ff608a4451422182be3a0411080870f1a2b3a110c22107550f2641c883b0792379c44c8ebc850b0a1407a422989b22f8c67d8228850b04d41424229a43a379c43d828b0f2d03d6059813501ea08a43838116845303d41a08135080a0e4445e883911521fc441090a681eb1e3c11492a319de0d041f885530ff203d44bc8d25162e1a6c4898b0292f3214c42789790e7a25e435683610aa6276434d920915fa0c4430389fb0f9a2fcc4ce8a0f0f3a11846aa88750dee033466d49d986da0d9c1b08f2b15be0c144d6cd371aa2078c12449799a4a0dac58a869b160103d607a8903917a214c427836122960c1439c8ce706da4544574840921c103d66cf8b27258e03d23fccb6910a60dac1b38d2f160e2c6c34d8b6087e34a8c1a080b3166e34bc59a83f10ff21a6e1828379184a37d412443f181663b32114c13519de1e3c202869b0682003c45e88a7115220dc41c87f1120608a41f886f68453101445e88a7107602cc0ae83d3170a0ed40ac822923ad) (q (ReplayFast.packedGroup 6 0x240c49685b520b242fc01085eb033609a43258d8f125226aa04fc767187900d601a9195013e02542888017003200540108045007e240c4969059217e17cc017409fa5220d8c00b8019002a011401f80c7108e027c1198765125a16d425a8663217e11844fa82010e76046478840c78b6a049a01ad29106c60c241939195119e005c00c801513960fdc01a80c71ec242fc63c810712c625a44ab893314d627046778da7032a0cd406684a52489031e00c8015002e272c1fb836306120c9c4238c4d013e369c119819506ae258c4ab8bf715160cd40fa9151019a337201ad1950032005400b89cb07ee4a441b1830912f600d401080c7108e027c0cd82330a22154c32a8357135a04144b18c2b12fa3dc46888f8d0ba21a9435884e71ea5031e00b8019002a00844e5929106c60c2419388cf008a26fc0da874d1c4227d44328201071242fc6d680c712a926fe00b8019002a00848ca83f725220d8c1848327119e027c0cd82330a220d5c2aa89631ee21a8c35286ad22a21c243ac87af10c61be481b858a935b066c2888017003200540108045007e17cc82c89038b76240a4bcc66314ed240e3b2906c91f7152476948ed8a9e12c240ac853109e1cdc1b08019002e005401f8081102a027c39e8c3b13c920561b08019002e005401f808106d62052455c7d10c75226652788d1097e0df4435487b91923b52410c55d0d6626c240ad1b713c920060c6863e8a031404283869c8ffb2cfc3038b768f5b23ec4464791809e12e2399c3e90f82387a0d0c8cd06fa0682393c535096d1c9626087d50ef919d646886718b763b22320c56708f216642b186fc81f30de476e40dd957a00c456c4009989630ac2aa832510e215ec156817509ea34b447080591222260c4f8800901ba0cb432080f91361002600480ad21e51906615857b09ea3e340768b928a3700240558cff205e146c26344dfa0be41c2252c5b1203111663ce8e8c885f0efc6e8442b96ee191c5a5441d9372285451185d10ba6353409c44159e1e2dda1f0c3ad02490d7e2a98b3285ff192c6428c0d1d550be692d803104d10ace7778b7684d72d0c5a5879f168d09a62a98e6684ab0b6c67a42418e9a211c6044223a082271a0dac84701ea1fb412041418cc2150c34b413990e221d4275816d229104ae5ce806c82330c244e689d7171623b44af8d6f04aa046419b4127919e31ca092cdd716962d5c2f98b3c8227220443f83e11c8903e684486b30f5903b6829830d0f5a038635a89b0817f115c5cd84de808f123c23984b2808701341c2851300820c148db8d51047a02040e48043008e019c15f82b3057a085c6ed843d028206d420184091192234c2db8139019a03e405f913301c21c9c24e8e5e81c300743208ee903720fd4259853b102603b477c8e210d460d7c0938f291122288c5108a27125e312c4e4855301c22cf2076c3f5106e1e54865835f1e5222445118a21144e385462589c901c22cf40868b5681c3375c94f4047809a01041828385236e354411e8043039201b41118047252e123c23984b301c204d421e81b5031204e2070c81b0d0d011e1c280e10e65010e034806b0a96088c23e86c9152612ca020c385009a010407680430eae144c8d7812500da0c148db8d51008e02040e4813901c6044c2479296808f152c29f87ed1131010e02183e901da011c2db85bd070a0c143b48cef191e479c86385030c71010e1c2812b019a010c18f8769060a34dc135834680871da41c2812b019a0134134820b1876010c02385c10b7a01041c2812b019a3a5c0e4841504d2096c17c81bd01da1fe402688150b6e04fc16282e91dc2044c2a5882708b2115c3ce87b30a16179c2528f2910f6375c4388a19139219fc33642f9808e16f409f809105d20b9c09488aa84d704ac066826904b601041c28e9701da1fe42178801027d09a602083851d2e0d342158d508257011c2db85bd0b820e14026812b090a128424e8815060a09a445e8e3b027d09a61348b3b16e62d548e78607050509a61348cd7166909a6427866d0aa609a44d58c2b0afa49bc303873916c109a664f8eab1a5e192c5b5412b81da09ac095809104d103b6020838501da073474b426b811a09a63b48305027f0e144d6412b870a013409580e3002a1fe417c876904d6345c2a5890282571da402683850256044e1c2804d1d8601b41c2804d060a152c69b84b308de010a023c385009a044c17f8269083a09a417f80411d1207240268385027e03c43ab80470a2600646c6441d8ed243b425a85011d8601b2134c76900823a240268385027e038c08982ff039204ac022848f21da09a410a83438a9601b217fc041009a0e1409f80e30ed20e1402683050a8a09ac6a884b703c61234021412b841626fc00b41298ce200c433a4125842a0bfc3b48d5082270e1407681cd143901063b48040821b154c410857c808304340208385009a044c04781c912ee04ac092801f1b41049602083850226072450e810d009a06d413483431215044e0868385009a049409481130036092461d412980821ff40868385009a0be46a8826b04161c92086c041070a01343ab8513021a377c24887fd024b038c089410d8eae0e1402691af008204340da81c9010e287424780ed096e12d4280916f1a0e01b2020c385009a1e443ab91af024a023c094916f0082) (ReplayFast.packedGroup 6 0x7c027885b092a12d266ac269108a3ca4423883b150631061db889714ed2b26423830916292a0e6cf8ee9125e24c45118933125a1c7c91e8f1d18be217e1fb922687933104738809507923ba44978931144624cc38f923d07ee489c78e43c987020d1a171c26919f2211479488471b3e20ec0c381810ac617c42308be10a8a007c2f58439125a0b8c1dd8ee919aa2fcc6bb42b1918221fc44082b10a0e30da158cd71118221fc4408d8d10be18bc31286330a060ac446088230fa209a44228f29077e17c440a8e2f060a0f244968a8287933ba44238d99162a2cdc5ad8ac9152a2c0459383631f7e0fdc1e48f049b3336645898aff164a0d8c11983f724423c9a6cccee90d4a24c44d889331442225493e8eab090a24b486d4d8d918235fe61b88809af719545a14d71918221fc4408c3711822194212885e902b23043ac87c11ae2205441b8865084a220240ac7c10eb2230440a4d77963e47cc6a54cd595c62bb466a8aea9ae31f043ac88c1105a35c43e08759118220b441b886310fe220442f818d00da128c15e8e329ae3340c65d4877908a22e443b4d6d83a2234c21e4d5f8eb6396a6abc2fd080e10ea6a7c7331cd6323a216c827085a208a6a3cb030f3e2bfa684c4790df930ee2858563187533b66768e4499f7407c5814ced87d64172672c1d111920dec1f48caf087a39ac1818c8f1c8a1c72350c1d10b7a1a8238ec3e91ae1162e728864b00622c7207dc10706d2363c07d8f3684c31d6442386b71f4e1a1c63d84a30932162c411873104c20ae438e821c99bb1af410e431f863a0c7c04348b19c8a22c2073c0e7010d33463338cd099b714dc09448c5918a314245bc845116e218a1c1c38322e5335e35c87af1ebd3346334801486470c8c0434cc9871629ea662c5b1119a077a38ec01f00364a5c38e86f899631f9c3f48014993f408c4384c75908e3d725d7c363175d119646c846511b52ebe1848dbf198a2eba639c31b0775318e1888d9891871e54298879889ff1e543cd84ff09b90a1645188a51c7a06e400a40a78b72029a0b1c5f31699025604a8b1d02c62cfc3b585b51182077a0b1c3870ae2058c2b8876b012a2c744618b59169a3ca42f988c51ce2292a04ac76b0702025459788c11d4639c4435886516d62bcc2da85bb106e0be40cd82851e522d8c3528d4a9187230c2dd81de8bb32c442ec8ae698830eb431b838707b238bc462850b0c72061c6204c5f94962c7261fc6471b9930f6311819a98770edc8fe818100d903a607480869793066c59b8b45005e17c45e491ba984f0c246bd4c2595f22cd459b86a50e761b8a608cdb317a1303635b8cf10df214248714c01a4aa074a5f3c29323152f662fb90231d192f3e46992a6977f1abc7be4bbd8812101c00a4bb18ad2159c043883d175311fc8244b9f8df21bdc10d848100d92e760798b9b8c5a16525c3cdd900292de62aa86f095af0afc10f408b8e96022a567c84121751e1635f84ff21e21e12551c64716652a4e0fe85fd1a8d259e41d834484c309844b34a8f88060ed2171d11b05c629de20180148adb15b41f48379060a23246478caf030e479a2b6c3e906f223242b688c907d20de453b89410a161fe40c38cae94ef23240449187128115b618f8ce1068a039c15f806d0a1625022b5c56d0ad6021a132d22d10a5022e35b91388113022c09585090a1629dc1bc8089047b08f41058751060a099253bc0eb0ad21662044ca77010f021c0444a778116159c095850909fe1a36360845e82570de478c916f0255022e41f883b063a0c7c3a88c3f08e21d4441d831f063a20fc61f884114ee31343a8830510760c7c18e883f187e21041bc916f091e117c395868d100e2a3a044c08b01120052547c43d035604b253fcb7515de2d2459586550ab63d6a3c2c7850e5529de27f845e94e32dd4429836d243e01045794a5f8fc61afc3d9882709f21e4a52ac7b30a9a208a528d15b080610e2525c2f909362eac79f4a43967617f45a44a338fde1fb400a4a0d8a9e1a72503cffb241a2dfa1f8c6bf0fda22f442483f111d214bc39a916917bd280e2488ef894031afc81d49ff917e290a4fac0f300d9167e6118b8b1dc6167c79b40358b7a013401a49e58aaa385a4eeca5b181a29aa4ecd13f21dd06566ff8bbf032925de1bf804d0ec608646f68df512ee33c441d831f08e630fa4e5c5f7105e312c4be887113831dd42e849bf807200ec6b742d5911a0b5444849ad870a317a4bdc7610b2525a63b18c9491070df4468886a902b21fc37b8507197518862848590812b230404a4221868e1a445cf40bb8b221654284872e812b0f7c44180bb044200c4310809481770f7c44088830a16309c18d801b0bd63e740368ebb01763ec22f5c06703164212110c3df1102220c2858c270636423c15b8e4700da08840c581e52109147e3d288708a233e1c2bd419586d608cc7b64119994a1f7428f8716819320c4186830f11ba2b5c48287df0e25027e3a586b70e610116225803f958e19fa01ac54f0ed212da010c3050ed2399200ac015102a429a00cca6b0caa386200bce1510b1005601a88450eca30247e180310a22005c00c8015008a00fc4819167125a416401090bf010317cc32288e4806b1d940408019002e005401f809f006a3f0c604883b106e0df4467886b232a03246d38241008a))) (q (ReplayFast.packedGroup 6 0x10740cd8b21163e06a459685fd03821d7c2dd8e23165e00bc0d08b0a89971d645fe441d8382233c140c663140908c635d8086838308c48b381c0846307041188b230b6243f41188b23038216c45938b2f164a2bdc466876510d60d842a782330e76291455a892d0996220c557848516163ba44958d6e84632c940e08be115ee08c40e08b2f17c22bdc2da81a9165a2c9c5928a81142a031c1aa883906c20df45858ee91c12068c82a811884632c9c597896518ca368c118892d0466291455a8ae1155e0da4140835a8383066c59089e7165e24b45928b1f15c2070432c8b270aaa1a944c0841c96533824613465986fa404a20ecb8f1615070659185f30c8e2c9c2aa86a5148a2ad454081c11d62196416a89050352004c59689c7142a384c594841d171f3ba443341c18c8e17cc2aa8a231442289c009897d146a2724491902f03822e3c0a649e7964e2c9435281a91a3e17044f385bb1645279e4228b1f0cf21d946048ee913cd26062fe81a916591b862dc88688a7b07ec37090528a37308c75844c782ea0cc48a4446d88da260429e407b8aaa174c2e8851b029a01ec2634da78eca191459185bb1c46369a594c5fd0aaa0c9c5228ab510ea21c46dd87a9165245240ba816d0afa26744ba902f0c8633346d3c655165d3686182854f0ed2008441687b10f821f246478cf917ff2f3c0e785371f6610e41758014971f19445ff4009985600240fe46e3861e034c19b46e1905e20cc2bb44659dd61b8c37081fb08c9286e0cf81a511ad276689785908e4b34f450d92128ad3009c5c7410d8ae204320cac73d0329159e356872482cb15944ec40eb8ace0592043c0eb010d05560aa808682b7056c04340e581ca021a071c0e3010d05860b080868187030c04341658ad2021a00ec01d02c9043e00e810e8037006c0b24ccf95f617f457c4cc181de18b466746578cae33020c2cb4b0c8a2d5a0bdc18502f62f9a40ac815166d36762fe802e985330a476c80869b3346ec59b4d8d96ee2cb458380fb15e135de1fa84368ffb1ff45ac4d718c0e346266acd2115d5055e0ab8086993337d407383469907154c630432386420c8a63ac2ad1eb130fe2fb8c3e83470c2435283630e76370208cc73b046624f44b189db1442094c0d1823102320bca5c7c5d30ba205ac2218b8e807f192c4ce8c2b1c2a308c63089c51c26392c16a803e98bf0c241008f9e9863101421b4c25908e4422566cc99066521760dc885c8e5f1a945d1438b8aca44fc2c88595236a11ec39743818ece2a8c2d888cd10d62a8c1c5838115992f862da90fc918320fc6fb88c080472a8c2da802297ab28cc31d4bd38a8a12da011c38700452b3625292b10c2e4a3a564c38b0b7e008a551c19b1507211c4bf49e795c22c2c92e91ed10cd23be21e843503564252460c6c10d86021a1a0cf6f19060d04206801490fb1a0c4778d8e85cf0eec44b8296848f0b9c1234865861230c215ac303056a3eca431caf11a322cf240fcb53103e2ce20b1c163167d216e3238e7a903f2bb45a38859162d20565758b4516a23dac58a44e38982454a090c919024113263178c36893b2a8c59843c9968a155459b43b19686155459a42e395f6155457c41a98eca06a2158c9ab1bc507c6047808d100506a61588c8f118233ac15888c105c6202c0d48845114a106443241a985c60c1440a82b10f621f2467c89e71c8e0b8c40f880b191e062c0c085630f8e1e7446081a903e2302441d844e83e33ca413485f1076207c443183c9150507c66cf8269093a07c458e449d9b3e09a44d889db03e22c4c58b8af5162a1cec6ff41f183e22cd44338d9c83e324245d981f109f630920f8c931186a24245d98d1b093a36fc0f8449d8b822b721e4cd9f0cde3ca4134883b21ba225c1dd8403052e005400f84e30a7212146da43b1860e3ba45c4838f076e0eec1fa841904de21944358ac90b8212741e48a5d159a2c5c5a98aed02fe2ce20d4c81505621ec43e48cf913ce391c171880b0be2230463a824106c2211c794826908320e2443e8ee907622d8c0d48b3e87633ba41d88d8f135626cc61589b112d6114c68d927d0991114e7c78b1287632b845748aed07ee1a9c0a98c63010b121404241ef8c761cac0f7824285c70b8c4bf82e31182205415887b10f9233e41d8845310b62f2600a81290fe62f4a42dcc8f030e158c2f5c4090871114e7368bc687630ac41d882e318121ec440a8d9f1182218c3e48e47191e061c4f38cf90ac617c43e3879d0b8209a4794849d009e2a0c21c909314a20fd400a854510561f4429a8f3309660c1c883845317c1127658e8b0916c62dac712849a835306a458e43b185c63024460886506c2218c1588c8f030e1f2472389e7102a1ec467c85630be23f2421c83b11056127477c8e390c750ec613483f50fa21fac5198f2908063ba462f88951e66288c4b28bd50d4e435a1c1c3b1167d0b8e1588c8f0316158c41d844f11820b8c41582b10f92391c4f38269102a1ec467c88451e52211c41d8c8f030e06042b185f10f8e335454180910a6a0eec14b843d003e216c24184ae85c70ac43e48e4713ce20543d88c8f11820b8c1c144b597922baa1e4c7d3112a486c5ca438385621f2472389e704d220543d88cf9108a3ca44238d9f1076323c0c581810ac617c44608545079233542f58383068e) (q (ReplayFast.packedGroup 6 0x24b41be8b6316d61a94584873b17ea2bcc1b482330af2041c5ac837d16d62cfc17c819b02c641e47948bed185626c46a58bbb07a6068271cc309159936c63ce8878836f06dc4ed4cc5839629425fac76517e906c60d8801a97eb124c5b585bb1106293c58e8af3009e2c243b288cd198a240c6d88b3f090a2fd45b14e338f2a1e6429884dc9c6316ec7908e2f8b7640e48764e23908e388c6074e2583522dda711c5b5234611fc07581e319e11b861c486e09c3f15544fe459386fa164a70ec99d197e29aa70cc6c10d86021a704c65501f537de2d8908c9bdb19146a54bb9878a26ea3e5c7e30f291bae37588970bd217b429780148dd7057c5dc43ef86920fbc1a6464181be001c85e46358aca49dc0d784d30f66187c2f686eb02c10fbe41f8641063d084672383ef042108c635e8230842318d472387cb043608441a5883f1a120c7a108ce47043618d43e5858f0dfa084411849f98bee27e26f3c6c31085326e6688c9b0029377e1d681a08df7121448142e78df61bfc35e86bb0d921f141eb815505cd351e30188f891630fac4584ca58ab6440245bc5bb0eca22da62ccb15168a2cdc2148aea96470d8c1b48ade91272bd457d8af908522b72435cb4716722bb458b8b0306de10a21d8ca1514463ac447b42b38bee156c5ec87791c2d09ae46685b110d5030606092b080473294449886d1bce2edc13583b118b2008c4969167018e16d459182b3107243f46a38b29020e08cc6b7896312ca068c51191d911193296135886d1bce2edc5a9c37d0af316d41aa426b90da379c5db857906fa3294011819b04d615542fe83b11b3e24b459181b721f515e64368de7176e224c6528023033609ac2fe83b111ca24b459143b190da379c5db80231bda0acc1d8819b1bbd0ec64368ded0566379c5db8c590046367c6fb8b53076216c43cf87ab21fa2a646a38b290af2381e1848201023226c42a881a29bef21b46f6864b056537b66f6886d1bce459c5db4ded90da379c5db86431bda301c5a94ded90da00c4322826a9a6b234c69a4dd1a25e434a6dcc8d30f3a34d6182854f1a6931ee3018eb698b3008c6e84bfd99a22e3e2a792868da700542dcc5471b9d15e632c8892850b0c2462c89ba804721b46f38bb70e9a1b4c46780231646293c2dc8db8804721b46f38bb7108e1d34604889306120a1451189590da6008c5948d47171e32942bc82011b592e3e4368de702e22eda142c6d310da0a143f582b30fa2379c5db8b83111a06841d6809317f91b4e43682850fd60acc3e8826b0da62c8c5c78a2321692e3e4368de7176e31945c780931bc62d4a5c7c9591c2a21b46f38bb7108e1d34604889306ca0c24652857901b217f42aa8dad0dbe1602369c86d1bce2edc423874d04d630244498309119e0a143f582b30fa2293c2dc8ca5024a15e42a986d30683288485a428590da379c5db88cf050a37b41a0886d1bce3f245db45b98b7231ea1a0c86d0566379c5db8341164621b46f38bb709de32946dc812517fa23921a0c24111250a164368de7176e1d343ce88b5104637b45a98285171e0682142c8b5108e0d042948284971f21b46f38bb70e9a211c5c78c09112537b64368de709262eda6f4c8bb1c7a334445146698cd237026f3c86d1a4a214c4498b2906da01045914ddf8caa09aa6edc2dd0029020e51980830c75373e45e91e49b5320946898802971f21b46d48b29064e19e46e78031108a2e3c1354dd196b61e7c5b24dcf9b520c9c33c807c9b5321b46e78da90565373e422897e9b531d9c33c8bfd1b52181c65283f71dc6288c4b28c79014e2c8a6d4c767078a1e746e887d1119e43aa5c7cb530bee224c1e2830b125a031c591801119492e269348da9199515e61d891c9194a211c3a68c0911262d4c436892d164615e447243b1892621b46cf8b8f1646373c652819b04d60ec432c889301b22e246ecc9fb133a07f26e7cb8f0b6243f402788cf0f3a1d942a7890305a614d44114b8f909a2e3a004c5fd00112e3e4368b8e9b7300c4551c19b04820eb4551807d034115e6325857900620aca531c8d31466298c6dc4dc1881246326dcca33002a0bf441240e1862603826d3ca33104d2d4e5a98b4e9b2b1e9c3cf899097fb192c6ca4b2997fa2ca46a34d95a39a2d4e3cf8b529a3316f4862465f8cbe444a652cb390f3e2cd25fecb0716532ca41b58b8f925a2eda086cc2b0219224e4498b1296532ca4583836915e12ca66a3836916472bb43cf8ae896430c0c0364b1f99a222a2557c74f0a8a208a522c8bd0fd6101476545eb839617aa502d1b9250e3342031cca50fba018a4aec74b001d24ae5008649017909860e888d31359070613f81e0834309840d0874d12562c7c0e088471812233c87e8b0b10d63054704838915c2309c4ae8c351a350986130892b23da07042e08ae1163e06843a6884718122c2c68c89a712be25fc5944261925647b40e085c115c216ec58f81a10e9a211c6048b0b1a32385450a88cf03522cb4130879d1b29279e2d88bfc930319cc04340938b62024a0e0c1c1163e24ae0b881a089df16d463d441d83c608720e0c571038219e40d4925c80bf15fc02f811e83832c8c24981a1925a107458f8ae103422c8c0cd8b2103522cb42fe81c11b4e1d7c5938ab515021c7c47289ab18ca2c2c6158c4b181213bc4228b2e8343) (ReplayFast.packedGroup 6 0x33422c4c5bf0062077c126897112ae312c1e2830b0b12203c5b68023168e2a6452e8b5d0e124aac43c8bf716061804301820311f2105482b8751102319a4531480f8b7e22ec4b887e5101e2e3c58f480f87ea101c9098cd104de437c45145898b7e22ec0ef8957078a0c9c2c481f51c5a21a438448018d7248c2384c36716d916262df88bb0b12102420380150a8e1fc437ec75b104516262df88bb10da296454383ab11521fc438486fd0b123eb437c45899176072c28080311022203c2f5869d0d3e162440046fd8dfa1bfc41b8a3a94b32ff42df48e788fe2ec42cc48698d721f943ca8a6710bb1d748754295852a2d9a3b0c52f08a21bf22e7c75d1fbd16fe01881df18960f1443a8d251e450b3e4b88f7f0eee0b3a20ac5cb0ac2076467942cf975a0e7a14ac55b13f9077e14a81df189634f401189710f3a0b3a0edc2ab231e076a167c845116e22d466687e5114a0fd40dc921304de1e5c2978bc8852b0b3c032c29500ca312c1e28415169a0c9459f4415852a312c43688b714b10a560328957078a00c408e8415052a2cfc01889bb1e8d105601882cf80ca396a0efc06503be00c408e82cf07932f840cd42cf83be00c40328a82859736dc42e41df878a01940ef82cb116e21b416785b502490b3e62588e68597312c615886d169a10542d885bf167e17f424d41df80ca255c62583c510da0c2c165875903be21a41b08d3d10ea2fdc19a879d0be207d406686f9107a1adc2ca819b119a0492165c06512ae312c1e2886d061620dc41c8845023a1d840ef8d3d10ea1e742f886f903ea0ce4066859511a21ff2032c3c900ca024c2d8824d12e2255c1e2830b21fa24b45648bf7066a07d4066901916462a2c2e78b43059e2a4472b83f70596484a2e7c5b10eb2132c41b883917362f92167cbbf1efe2d6c66b8b648597255c2d890fd125a2b2419a80ab02d607dc06681f51832312c01688dd0c02251c43c879d0f4a40a416582cf06ae259451188950b9e26c43518f5f0b6240646bd4b2392ae0f141858ac9066a2fdc60c824d12e2312c56e8a7916022bec72b83f7019e2efc909829f03b22eb45c98601126a21e43d4820695930c9c5918fee92570804340cbe115f90f260328be1055d0ef61b28ddc871301e40a7406592ae312c1e283c903360ef4564868100ca233c5a78c2507123412340c8cf18960ef436583c903360f14436892b0d7e1a02495c3c90336312c3a686cb077a211c1e2886d071e34f4340879d0fc624aa564c3bd0792066c4238c4b078a21b41c78d3d0f3a2b2436586810d7e1f8c467874d125724ac3ca4ac998960f1469e879d0336255c59a87470d6e1be40fa8e2d06c2233c61243bd877a0f266258ac909260f2236ac74d149d0f264ab8c4b07921b545988b431592331c5dc8ae4998f1d645274ac990da296609288e68dab0f244ab830b0daa2cd459b87590b8e2ccc5278ae304d20d944fe8bf7167207d466b46d598960f1419243c998960f144368ac914b22cdc54a8b451b320f2443c879f0f521eac126897112ae0f141858f7120a61aa436a8bad04fa3f1c83b4ac986161a9413489b092bb1afc3e5424d849a2ae46928ad1012e02644ab895d17ee2f845568201158a1d640538aa91592041c6ad92689593459c56c495d925a0d9455449498ea243aa126cc4b11ce15c44ab86070bfa2b0455e894915a2066c423824d01b22aa42df895d09962b124aec95715922ab41b18a8a849b15c40cd807300e201bc02a805100a60f14185833506720d845dc8aa90b7e09344c8820115922ab24a4c957078a0c2c4a48575198d25264a48aad06160f142fe8c4b1a7a1e744268abd12ae30ac4d88e6301a60ce40fa86d5158a25747c886fe9cc70c2c4d88c4b1a7a01c4037805112e2398c4918947029e03146794e63861626c40298957078a24e40ed83671c59076e36a81da9293312c2fe80dd1a7a01c4037805112e2255c1e2830b06e20fdc19a92131956034c2ba814f136224944a480c49b6311fc2d785970b3620f42f88db10df902a61b783c506162fdc0fa8d0f208a2a2c0548fd9150a2a4442a87370e7a3fac54a4e5f80622a2221dc2fd11a607446b6843b0ac635e272dcbe1023935be6ad8d6e95072a0c08e478fa27e188c3c74e59823a2c241b88b74976b057c5da4e53989634fa1cbc3970252179a728c749001d389647088f9124a23742218d1c882b105443a8b769bbf03942cb4c5d803e1b1c7194c49857a06240364bf59af6366c5744bd18b76220a4d1c75f0bb31ebc2ec493f98ba2f422ecc6b90df2176437b491d814a024422845d994ce11f42398e3287073444230867b18923aaa0b1c5d91665047608e8163163a2fd4086c24103521d7c5ac837d181224b44bc883710762bcc59f819b1abe041c5a6916f14a6113c4d580cd0219058e0d48b7717ea2c240b1892d0b6a0d8c5798b3f0ffa0c2406c88e51f7e3ca41e28dde823b394458e811d0b6a058e3b288cf03bd04767298bf516c62c247288b1d1c4a2a945348ad916d61cec59f8b590336058c1c18b4d0d4a08044968af306de04ec06c88591c563ca41878283133a268c4d38e1508d2119c709848917e232fc5d9893f123a04741534e53925a211c5848b631ca22c741008bf516b22bcc1b781a9018e2ddc59f82f9061204ea728c2411ca11efe3df831e9ca3)))) (q (q (ReplayFast.packedGroup 6 0x3b405781f501522dd403c8b091cb201f4955833516c603340588fa11b622cfa058c1df064e03b40548b7500f201f433c8957078a0c2c72c8335015e2c240fb8f8b25562a94014824d189634f443a84f711c243044de82950c26034c151407984fa053c12580ed015202bc014824d12e2312c1e2830b16b2308469e8875055613dc47081db124a26c40588079000e076478a427d81da02a40ef8b75064e487c07680a903be2dd405781f512ae312c63b83c506160cd406683051a6a1da4010879d1aa221e457985f101b22cfc6d885af16c6166c9058461146645045b541778b5e43120a7c0ed0152077c5ba895718960f141938875243e064a058cc4b078a21d40578971242632ac0ec85cb00f102a60ef80a9153a02c40578029049a25c462583c51a7a21d415584f7029e0fdc90981d902ee092c10090c10eee02bc0148c4b1a7a0f1443a84f70556093469680ed06160c9c14a89b100fa3e141c44177989634f41e2887509ee02bc1558029049a23e40ef8a9d0616076c16780791361053e0ef897112ae0f14436830b064e0e3c0b3860d02de064c5aa839d06c2234c0e883f5102d02a64ab8c4b078a21d40548367032502a66258d3d078a21d427b80af055600a412689710616238447c88fd124a24e44a580a9055e092c0ed89b102ee105403c800703b20e6c1cf83fb029d01e60578c4b1a7a0aac1e2887509ee093401488fd129623e449c88e1124a25c418582071ad609f405b814f00f206742c44177800201d40018a8d040e30846b58390815302bc0148c4b1a7a0f1443a84f70556093447089251a5a02c44b8830b064e19e446981d102ee076c05489b11e5626b41fa92131956076405b85cb1f9e053c03a8f8481630a7c05882af18960f1443a8d3d0f3a02bc0fa85750b7e173c73445758162312c1e2829f10ea15d473485bf8c0e34845734575989634f4011876d01620f1443a84f7015e0aac014824d12e2255c185857106ce0cd40c988e111fa24444a58d210c8102c662581df053e34f41e2887509ee02bc01480ed049a0c2c5778f2316aa171475c857503b626c40578029189634f41e2887509ee0aac12688e1124a077c4b88327071e395c05b814f0162286c1de4575864e092c03e429f83be15d4577829f03be0f1462580af03ea08045af89570616343c59d836f066a03346d8429f83be15d457783650aea077c5778957078a0c2c19a80d9208a3ab454e8679015e00a412689711896395c1fb921303b20a7c2df887913e223e47e7893911ba172c10386a9136127c662583c50616077c2ba895715de0cd406c8b3b0b7e21e42f880cd0c022d242b291308b7f36e458245758cf2255c62583c510ea05dc1b3819301530c2c12680af0052312c1e288751a7a13dc0ed89b10aa20aac47e894b0cf225c44ab83350aea3f3c20a85cb00062a14054827c82ef02bc6258d3d05560f1443a84f7005209344b8895706164aac1fb837119560cd40c990c113e215d40bb4415815e312c69e82ab078a21d427b8029049a0b3c6a342a3804e183c2ba8a5911f103160e880c51ad905de2e58fce818b151c689882b1cda158c6c840af92ae0c2c1e28339004e38b41268971189634f443a84f702ee031436580af054623848608925122216fc1b989b10eee0e6c1cf819d015610540a745bf849a312c1e288751a7a13dc4ab830b0672009c06286cb02ee0a8c86080af01da077c4b885bf16e927c66258d3d12e20c2c2dfc9b107ee1ddc90942a392ae0f1471683671896077c18589711ffa03b41fb8b74815f255c18583c50672312c43a81771a7a38b412689710aea02bc2df82a31ffa0e7c0ce85cb029e248c48789f08b7f02bc2ba817709ee009c470891113e103164ab830b078a0ce4625887502ee009c71680c50aea02bc2df89f186ca037a2dfcc4b078a21d469e84f701da09344b8830b121a244448f88e120aa0a8c7fe8b63073e0fec2e5814e818b255c18583c50672312c43a81771a7a13dc0138e2d03be09344d880c506e6033c54e8b5f2112338a062c30b189634f4011876d12ae0f1419c8e2d03be0c9c06283af16bd105619280de818b312c1e2887502ee34f427b8027049a25c4185905520a6238447e89251222252c320827d0bfa03121c4c6791f9d03166258d3f078a21d469e8971061615d406989b1029e06749098cab07120312167cc4b078a21d43018d3d09ee09344b8830b082a0b3a2c4d02924250b3e0ed89b0852b093462583c51a7a21d430182cf0f1903b62df8031049a255c62583c5061634f443a879d09ee16243b687a700460a5451d8c1917ee0cd40c9878d00b227c452180ed14ba2a241928a8494bb0c2c1678b310aea034c52ccf57136103b63d384f7000603b416785751661290e2df8c4b1a7a1e742c4876d00460a5451d8869015128ee45d832706c23cac182875d0b7220943f980150812349a054cc4b1a7a15c43d383c51ad621d42f884f70cf209344ab830b18322fdc19a81931f9e03343c68f7f0b2a24e42d982cf000629d40548206859f13dc1268971078a0c2c167841513610a566258d3d0f3a16243b68023078a21d42f885bf0062077c4ab830b14860a5445d836106ca2bbc0e88edf1aae334214acbf703ea3e9c14a42cf8d6a1e9c1674869a16603aa14ac2951691203e54e8a6117011c2645288a3080e) (q (ReplayFast.packedGroup 6 0x1cf439c89af14f22a444ef8c7115321ebc69a426b823e2a744c78d2f1521047e007870105e2293c0cd826b06c21294066803b006e00e401e8a75148e047c41989a912290506466819b0c2e16c42a7814105a50bc6380819b00622a94007803b007a2a3432582f1135e26cc63289df12d6288c6388a99014e29d464283f500622a9401d8039007a39f47f08a7d0c6a0682178c031154a2a343258039007a16aa007c00f0eca2a72007c701109a003c544855b0e6e00ec01c803d20f221543528a910eba0dac53c42dd8d7a1aec6ef42cf86260e8a155c74f19ea0b7462742a380a232fc7db81091846320c44882d506a6405a0efc58b16210486149828b02b60544268806c812f1ec40d488c917f22c644408c3711921ec40d4854b013a2d7c04b8b050ed2431a04ec6b91e05025e1008097035223241788b3b19de01542aa83d916560c2c1df89fb12aa0d8c19940998ed243aa04bc8c903521a943538b6716da1d3c151406f9f1a042470e405583522d22025c60f1e91009602880251fa2012a028c05515a2025c0378abd033601445f08aac80df077c04c809d0ab60484560806f10f9048602a8ad10b7601540908ad083bf01541c8412180a243f4556409780aa2b4404b82411561025e167888900a22ab402a8ad10eaa211c04b809903be33244f38aa90556041c1b28121138d077e1cb8ad5059e0144556805515a21d5455c839d157a0eb455a81df078a0fdc5108ba519962aa45278ac0873b154c184839715aa0b3c0288aad00aa2b443aa8847013202742fe8655005e2aa45278ac11d4232044e387d118ca24bc75386a31d210e5e02a8396859f2b6402a8ad100a24324556413b909204ea0f9c8d3087220ac0e58547002906d6314903282ab1da42a78e3b19a2008469a83050fe200540e585eb0ac61a7209dc8bb1bd238f43f88c9a82472ec47ed4073860a01ca06ec76304320d1441f8cd3063d026e69a8da10f8e30da039c3851a6d01761ec883b00ba30ec440407182aa01b202ac05510a501be322864b01b9015602a83671561015602a836d1551015602880411559014e3ae8c9080a30e7c0918ab100de01c4029807300a2015404d8ac3012e02644968aa906c6041c1198d6e8247026c1be8099013a1d945e8892d06aa164c5608aa90b6a2b64325819b04d221f204dc09b15a207cc20a409b836a07cc55881a915aa048c5608a091552026c41d8307018e0e7455c855303ea04ea126cd4f11010896238859083e7090456881f3036a21420f9c09b04961cdc3df41b586d607cc568409b836a026c568805300aa01bc038807300a2089204dc09b00a60154037807100e601440da8995092606a45608ad51b2a09320f9c361115a0da455441b5859e092c0f981b5073d12b677c87310fde0cfa24dd1f5043906d63a486b7108e06d4398808d067d07ce0f98847073f244c56841f38e920b3c35b824b073e2b4424981a904822b0456a84571572126c3968f7503c61bd424b81f30439126e30385530d6e1f443f5886115b1115e3a484ef1c46201c7f8439f8d6e0b3c6af848f1e822ac410d821300da039c42983611e2d0b3e1cf8ad1059e10567a08ab0873f0e7c0d48ad4873f0b3c1cec09b1562014c039805500e201440378995073a0e7c560824d849a05c455c439f80a601cc02a807100a201bc04d8995073a048c1b0836f15520e7c36a8ac0873f093453d8ab8849b181c6e3903482471d3404b8099149e024c5548ab901b2048c48b8c2b049a07f455a83ad15790e76039807100de0154028879d1b2a1adc3a386f8872f06a456842cf859e090456842cf80a60154037807100e6014411287451a8a3032112c8f51321026e04d82250482213c56842ab95822b6432591dc844b0aac1128ad085571d3c04d86bf04961cfc56287af0f7e357c13e91551ff22aa2112c2410137089404d8fa31589026e04d8ab1073e1d3c35f824b140234e4114409b8fc62ac41558ad50e9e1afc039807100de01540288053071226441cb82cf073a026c1138a01073f211c81e8ad0873b24f41268ab507ae2e5a1cbc05300aa01bc038807300a21d3c1c4899105562b5441d8e2114022f7c22b82270646026c55a807912790b3e029805500de01c403980510e9e0e244c887e315620aac56a86bf059e089c04d893d12fa093455a83bb17be051425d87951d7e0e5c0ac8849157a2b642ad86550bad0e5e75f81590f09026e100809b012e09441b8836f07232b444968aa8859f014c02a806f00e201cc028874f071226441258a01108e2b447958faa844b1afc1258a67059e089415f87ca87131ebc4ae42cf8496299c3a781ad0dea2572155c74f11920a8e35f87e30f621e4c41184f9186e21ea14fc4710b2d0a5685a8a8884fb1ae425641f7863e04aa0edc5150cfd07660e58695196248020a7c37b1ad9047614583ba821b0de465640b1a2b60eea057d13f072d02a6036912f18dd025604a85bb21fa047204ac11d21fa16d408e809516ee170457982f9167e2d640548b63015e2c746b8899d15060be43978b6a815f04741c380950ffa2bcc17c8b3f16b22a0c5b5819b0d4a2d347948de31a9626ac5978c2b13620f4c5dd40a9823a02545bb80a9021a2c72054c86d0b6a170459f87fd05f22bcc30a849b165e26741d68cbf1e523cfa03cc3c506160c9c625895703be) (ReplayFast.packedGroup 6 0x192c17f86f1109e1cdc38187bf160104f61838607109e1cdc0b287bf0f3a2c048a5813d1c2d024e020803700762bf403a8af901262c240188afb05c604cc583814f109e059618f883f0e6e1efc739914a829f17cc183879d1d1a385c50a8e150af6213c367873715fe1efc580813d8d5a1ebc581413387d222cc1264093808201d457c831f107e024c5108c4b109e1cdc3df914b08e61bdc3ce8d4f1ae62c1a049c31b19962bda01dc31f06362104020837b03a216f403a8af900760efc8b783e707d20cf4583813d1bc2024c584813315f618646c1413386362bdc1928a0f1846047e32a8ee2812720ec84e87fa8077153c18d837b007616f40e888d3218a46e421d843719a230140dc867680eb0c7c42080f1053d00ee0a7831e806f010401d80750266024c583800106f60d1410780411cd601b467080cd15fe00dc57c8a3d20361f1c6728cef1a82047c57e8f291612267428d82a2812704cc0208075007600dc14a816513562884427809305e22bea049c04115f2024c0d742f180821b0c8f781e319b22c2416bca6b06a2296a0d7c04115fe00c458481af10e2283c0008af9147a406c32f82a30c86192c91c8afc835f2bfc57c80230db21b340d7901b133e2bda0b2c04115fe2be408a8c4b02ca0b5c4388023035e406c1f98af685af024c57c429580822bfc6978b0082cb01440008af9147a002457d413380760dec0998346829f16f40a7854f23720bf4609413381c60334020807515fe00ec01b8af906f60d14348821f15ae0ae40998b010d82123c0b2803117222c2458186a7029e33bc57e8b0716521f341a783b282cb000457f8af9147a2bec171811f133a32fc4278737211621240a78f291e1a195c151411f85c62bec57c811f03fa15f457e8b070be21c72099cd2f15fd047e57c8afb05c63cc203ac03b06f60d141a382130436038c03a9154813b12bc09984b280eb1aec6af403b808200dc1e98af7062200ec8b7804107d22c1c1e98af707ce0efc4268075142a283c61186c9109e1cdc23e83110dee1a8c49782e30a9600c421684ab161101d623e8af910e621d43ce85f10c0e333c3438afd1ca207442a485bd249a1a647c984ae807701041f48b0722de0efc01d8b0300ea213a049c5f10c0e2bf403bc1d11a3101d639b914b0fc6152c3d9842c80772bfc6b586a7142a406c497403780820dec2db80f1250647ac670834915ee0efc15e916f160e0c440b2847b15f6165c2cd855b107a03ac2f8850b09fa084c43a8dd315fe33ec50a400180022a7401d803706d60db453c804114e900de01d8001006e2a7201ecfb30d3d00ee0008fec80730c7c64c403786ce29f2007c6b70f7e357c77a915480030004546800f197e01da000c001152a024c0078cbf0bba2a12007c001152a1d4c423803700722454007867517a2279c5278a7914fa2a1453a8363204d003e4ce8001152a1d4c546800f0062164c45c8a8914fa13bc54288591f9229d2007c001152a1d4c423800f181229f2007ca8d154a192c0008a950ea6211c01e803b150a3aac4d9896b00ea003c6ae407580a22a144ce8553221e2a9432589c3141e01d4515803d1542181c5178e0b1ae2414443a867f09da31d201dca8d154a192c0008a950ea6211c01d803d0dc239f453a4077807200f42d58a530c96397c552400f86c226fa002c54f0eb641ba001c37901ba1d7410c916f0f863b1a000c11f1512156c01c803d00060d4c2d689ab1856000455288b7151a003c253916714ea2a1442c859314f9000e08f8a890ab640341788a9d0e722a4408f8a8900022a9439e8a79117a000c3d78a990f86156c4d589fd060e00141848a7c800b2a7410c8d4521c5000e0018aa105e21ce4548873d14f20004552811f1512003c0028a85192a3f7c351821914fa01dc2ad900c80ef047c544855b133100162ee85fd135630ac68884610dfe086453e8d1b00f229d454090eb060a101403987f1026a345a001c2f10e722a4439e8a7900022a94007803b007a22bc3e0887f1e061a8c41b8003150a17744d789df0e321f444518f73114a20948ba85291bb5000e7ef82171c8d0006178811f1512156c007803b007200f432a85ad135626bc6158c4b13be31c454c8001153a1cf439c8a7915221ae43d790611c0229f454280031542232404e40038bfa214c0fe833110e9000601e803b023e2a242ad80390caa16b44d789df18e226ac4be8c4b00ee0014001800114560a5454681a9154217dc2e885d307223a3443a87ab0f5205b416b4391823e2a242ad8039007a19542d689af13be0a5454681a9154200ec63889ab12fa312c51582ac852b00f408f8a890ab600e432a85ad18ca288c14a803d0076047c544855b007219542d689af13be31c454c82f1001e1f44466839115221cec3388a788723233435c87af1a62208c2a384510f250bc608f8a890ab6003c01d8039145600f44278a9d05e22a841a985ad135626bc625897d13be322438a871715221ab43e88a990f5e0ab454688cd22750ab602885f71d1a21d42e885d3055a13ac0b690c086a719543228095116e2a32178c84f03522a72135c45b1a21047e08f8a9d109e047c54e826b151a00c4552803d0072192c2d58d2f152200ec4d789df18e22a643d786b9001e1cf453c90611a4a29f2135c11f153a00c4552803b007a09ac542884f0bba))) (q (q (ReplayFast.packedGroup 6 0x211405381371e520254423883b16a217dc2e381a1096a01846c744b5908e24b45754045938e0112135c137014e06a409281c30546156c1848327108a3ca404a88470eca24b40b185c7034212d479c83550d4a09ac4728b351672105c2ec426b826e029c0d48125108a025401f8ae315da09ac57443558ab643e44d8892f07fe26ac4e28a211bc60112151c1c3108a029c0d481371e520a8c0928b31056323944968ae48547070c0d480a7169604dc4228095108e2d1479485b50cc62d0c352892d21fa2b245728afb0c5208cc56990548387029c1588b0f06fa15e409b80a705622cc40d4812504d22c3c1be88451696211c5a28f29125a0a8c5728b431b361a940e142b18d360df442280a7026e3ca404a884d125a0d542da86af0562223400c8a2117de041c0048e8a8d5f04dc05381a906fa0d542da8125125a156c422809510762d5c57881071bc627744d58c6523fe25f451183d30add0ac609b80a703520df41aa85b5024a2114794809505620efc1e988751ab20682158c6af0fa20df41aa85b5119e2114423883b106e113c1a280cd0d9a0ac4608879d01321166348879485630df41aa85b5125a156c09b8b3315c6116415846cd804630444db46af826e029c0d4837d06aa16d4092892d0eca233c2ad88451e520254423883b106e357c6fa8ef522de01b4227925501ce10dc23983f5035a277490a82a31d1511662fb8845014e04dc7948837189625f42e884bb08b21e4a34dc845014e06a409b8f29012a211c58d8b11162a17dc2ad892d15be041c6f189ab18ca00644ee8c6d12fa271c3ef83ff067a1744565899b1f111a6663289650d621abc1c081090c671c342d644ab9cea2cda169c6331c8e30dc7bc4137835224b409b824b108e013c2dd88d10eca153c809890309560b4c29984310d3d04de09b86990cea2be234cc0a70d3219d457d46998cb204dc0538845012a19d457a8b07199e00bc4968adc827326e450a8a230ba6174477181388d2b0e041234671869e091a09bc663026e16c43b28882826f24b409b912f0b6243f4181804f095723343b2854f1206399429a8e2e826f24b441c85b10b2a12fc4238845012a033409b855b119a068c87e804f0ce22c5452090cd16262b7c57a810706d208cc39d869512d60d6c1ae8313062a0ffc1fe84ab20f119c62ad8845012a211c564869915d6041c33889b314d51a665648309009e1a640838add15d208043528c968d3319c434ac9b30df616b2338c309108a025441d895f12d60cd41ac8f37077e0fd41db81a0826f16c4053884710722d0c5a28b0f125a43f45648aa715f608cc09b41a38c86434a09bc1a3026d0b3e083836906b9000600082ce80a30144407465780a24302320c0511eb118d600080511c4900260008051001118a60008e068763000402883b089c7014400084e2898f0144263446580a200042324119800204622b4c00100a215a201fc001007d18560288001140d00b602880010059184e00080510f59032602880010191183e00080511ca904e602881388beb0144000869a8bd701443c6417f80a205fa2eec00111a9175e0008f528027000400945cf80a2000494a43cf80a20f3a179c00105e5172e0008c528b8301440008d648b7f00040288bac8b2f0004844458b80020144754458980a234522bac0512291158602891468a3b0004028851c8a37000402889208a2b00042b044f98002014460b44ef800201445c642a780a2000415344d18002014466f44ab80a22b6a252c0011ed1116e0008f8488a301440008fd8885b01440008f4c882b00040288ffa87e701447e743c9800201447f143a380022b1a1cfc0011a990036000800c873b000446f4397800223621c8c051000217d21c5c00111b90e060008b9286a700040288b7e86a300040288904869f01440008900867b000402888e280ff0004028807e85ff014447042f180a223f202cc05100b10b8e02888f8853f014446d424780a234b20e9c0010e350506028800111ed030600080511a1902ee0288bc4814f211c0cd883b107220dc053829f094a4ac42d88141236a453c06080bb05820afc15b83b525620e041238f0708e20582060c8470336029c958829f028246d42d884a5018222620a0c0a7108e074c3b3814083a724b4423819b25620a7c41c924f20d6013c48140a7908e066c2da82f1108a20ec41c82e305fe01f40d0915b03a6165437584bf0eca029a0e9c1d3108e066c2da82f105c6211417f807d0342456c41d8bb524b2100400a8837187a4ae217fc84707910bc641c861f18dd0b8e4238b530335074e423819b0b6a0b8c4968765108e066c2da838b00ce01ac422883b0606233c87e804f00fa06848ad8bb503a60bd400a85450e4e20aa171c37d06a90a8e467876506fa211404a883b106e357c77a8dfd22de01b4448844f030635da14fc61703350a561e98a8e849b16f486d420f8ab638220f4c311165507263b484ae835f2dd45958b6716be1a943784165917a355a0a7c31f068904ce18f8132827b45cc036409383d2038c35d821e803722f4018837b07a60c6c623840501263ad40e4801d003604ce071834681270f4c61840759066192c6c98c84808b000416a8e13008900de01b8852807716dc03a91ea806f0dac020803706362bdc01d8afd012616dc57c901b027a2c1c0998b0907ee) (ReplayFast.packedGroup 6 0x9040d08b1100ca26ac309c92d179910ae01988cf1f790e563238c7f1dc50a0e18c8395072e225432d8352844326744aa8a4c830b06a406441318716251a064c1850e0603241208b1b167a04c45b08b7714ca24b4578922b09262d5c8ea86eb160e03ee07d817e819300cc8418765006603246048b1a81931c0c59e819b030a2d5c2158125044215540988b6116d21a945bb83270dd62c1c857873b1c56119c4968b3d14ca2bc443180d910ce26741418bf1197e122470880c88a2f26ac6328c2b144634442be84670c25029e51180a7144d056e0ad83b6899728844be8a231c2a17fc2be816b0ba50f8628b86ae826300cc265813104822c6c393922b167a06148ea86eb125a2bc46c683e111c91c9e22b8131806629cc3af818500662bc42dd91d5024e16d40cd8b3d026223943768b1a824f00cc09345bb8066234484044cb8b76132a098c5f1024a16d40984185916e00c42538af11a3e16d40c281250e4e2cf2170c0310d7e1fd4396872b0922123c27f822985c208a2393c76511ca164c58d4717811a10346be431d863a402a385c7030e2e2224385471b919e00cc628807c8e2f02540198643119e0b72386c7030c863334385caa31e511b864a283528cb3034c06d86948b630d3c1aa42dd914e228c3f88bbc826b102409a42b18fca0eac44e88a285030dec74e425388fe380441e82dc8493092493c87e90f2903b62488bd280ab1bec58781a91696088445a8033125a2b9402a8b4711d21f940d088a501da0fd476040558df62c3c3758afb125a2b941b78281168608040d48b4b0442015435391cb139a275c5f8895f17ee068452288771aa62d1202ac6eb15f60a045a1873b168a01541208b0e80ab0a04375822115f62d0c39d8b45094e2b944c5836122ce09a445b884d00aa0494598820110c908861588b410cb20ac45a0870b04420684426805516960f143758afb05022d0c1be8094844308848ad82b116821b84129842520250df6100830906c60ccc50f89570f560462129c7b30a9a23443b2882c8443088458782b116821bac57d828116860df43ce825307ea2ebc385425385622d0446686e106fa3afc0e78df10f6a1bac01990f708720bbc40c825314022d121bec2210dc21bac140837d0e1a16c42008291194d1c361588b41119a1b8465887e30806072c5a2843905de094a2d8c2810dd61b84110837d05622d04466870f05de094c5a2874d2275094e1108b0f0dd62bec1b1830905622d04386828116860804352823304a624f463b857713623c44598855108c216c44ec470fa402151c2a68cc500290df60358303051631744e9422185021bac1588b41063600cc1be83d31bf649c46fb82208dc30ac45a086e10cb3196458746e1968e0a045a186e116961bac57d82b116821c348e589cd17e202542498dff16891c363758afb05022d0c39d870b89262d12158c2b116621c0e01980c68563213402a86791e5215c409286fb05622c3a37dc0330eca3022053ce1518ca029a37ad12b111d1bae019897e8503233c14046e1909a0152140c6e10066314442682811c521d7c5728593161e2b2402a8309166222dc0198b4b024a004447283c50c8627bc0d046e18066213402a875918122c3c71a8033050238a4598812515ca3ca447246d58636427a367c091011a04a2366c5d312fa26aa358c27704e6138a2efc38712f5149e0dc85de826311fc4bc8a310ebe149c2cd8bb102611abe1a78f948c830c746f343c7810e165215cc3c70c8104c6098804e822f019c08b82b917c91a6e41e915f01d51a663ad8fde8d0303bc0c74663863e1632319c6bb0d7a038a314c20b021917661ee889682f305e41f942659a5e09922e3c83b107e123c77c45ad96da0d9c58b4579804621c2275cb731ad62d7a25ac1d311210e0e0f489fa86ab1e9c3d2824685472d548e7864500622d22135cf2b23322c120e1c213209904de69d824680bb22cc202805c814f27241c1406183220532019c1a900660a8c0e18fd7026e06a45ab884716d2156c1848de3135630ac42c8b3d0cc63d0c5b0403384d616d442280a700c20a8c2ad809518da070c18481371e52041479c84b5109a15e40198bef0216042427582d506a20e2c3588355125a2b9a275ca23144224bc625897d177e1ac443888750ba20e2c1e683cb09d60b8a019c1c3108a029c09b8f2900c20c2404a82a30ab63ce42bc826b0bb20d8c340855b0612211404a883b0b8e06842d689b1126224bc510894d142a00ca2d6c55b108a029c09b8f29012a18a44d58a21156616b2314c55b108a029c09b8f29012a20ec625897d10ea174c1df81450ade0edc51183f512ca319431945d98386211405381371e52018418480950546156c79c8579064e20ec2ec85c7034218a4625895712fa26c475c8e8d10ea27e48f485d30ba213ac1df8247028a15bc1db8a2307ea1a62314c963135628841ad85ad0e1e358a2ecc1c3026e018418482a30ab609ac42385d90d4a26c487e8963226e0d6a2ecc1370cc62d3a2bcc4b500c209ac0e182a30ab60c240538137107220dc2f88ef10bee16542c88ae701de11842bc8b4f0f5e3f542408e3301ca0a26144806c8af31a944fd90fd125627347888afc896b01840e182a30612211405381371e52025408383650ab6169c00c89ab136626c44b5870b06b501860e182a30ab6)) (q (ReplayFast.packedGroup 6 0x16dc8d5900f19e2210c4b0809f03c6124424780bf01d20c8c05788e7030e0b2c3f581e685971adc607825b04ba10cc1658dc103cf29fc80e8852813f03bc3a4847f19e21adc64a80f5013e202472e41e3946645620c4c1890ac6239a077c7490d6e02c487f85b70b6a46ac23f8cf1192a1c4436480ef042607940f181e719b2115c25fc4bf0b32158c83444bf897e31241dd445780fa1aba077c7490d6e32543d786c90e2202c487f85b70b6a46ac23f8f770f7e03cc8ed85990ac6060427f8ebb0ade29fa058c0ef10722ec423f900f0e9233c433a841d181e1f447278a6701d6210435b8c950f821c44364845719b2340434f859b0b5e16dc03e86af02a202c2357cb2b16163484570469f90821e742f8912f0ac60604796807d07762cbc6e68b2c8b0f214c7918b19191a2caa077c839176211fc807874919e219d420e8c0f0d6e32542c3847f0d92202407787908ceb11fc075821319e119be35e8ba8841b08343a58f7a878f03ac1e3465b860a1f8c52f812b0b8e07da0d5c305086a32bc87581ab1465184e18f8c288bf72124607439f938e28545118e130cf621c443a839f09e215d22efcb731b022bc22b7c85302563c4a29cc82f0d46147e625897d221913fe42487eb181e38dc12186cf2319094e2db8252894f1b24816440d925e0e42205c40d081600543f887b109fe2f1c29784a70f2d13fe3d888370f2a129e1d288808943387c59d44459cda005220ccebf1962208c81684a100da133429c44138c66469a0c5c8bb116e2d9c2038409031600540e8841f0fe2151c575882b06da1cdc45b885516cd062e2028b270622101c20480150a8e1fc40188b4519a20fd445d88b716ce1a7434f8413031644bc31685b3205a1b2475f8aeb1b3e0db46524413880e102400a84130ac6373a0c5c407081200543f885471176334434e82a716d2101459388b716ce00c40c58b01195e0c142228b1506ce31620c5c031080e102400a85471176334434e87f1054e1a7c20c8405116e2d9c27f850b0315106641d870883170dac5938b690c7e129c0c58b15068e10646ea882a89ff22dc5b3836b080e102400a854711761fc46ea8822894f0c9c2de8c5889330c0c52844698612411a229c54f0b5e4a1c6688dd10d3e0c0c0e586d2842f1d6c23f85af0a9e048c25c8217009d048e3ad847f0b5e153c89781230f2110ae25e85fb0ba110961c28ed085c3153c86282a79e023912138c3050889063e219881d086d058e305851e824f1b0c36080e30cd5035e49f8a5a81a3283c61190b48027004c061c033210501963b288cd0a9e24b433a8c07009e38c2009c0651bde004a03ac3630185019603284a70025019603a870b002600c402a855500ca181c0938163162a29046cd8107135626cc615897d12d615f42bd85d101a2110c27380d70d96177c57a83690466175c189835a81af004c018805500ca181c3858555024e058c6cd89ab12fa1744615857b09ce15f406b80d118ee290403a8b150066433458989b11a960c4c31a897f14de2bd20b1c1270e16004c018805500ca21646cb899c824f004c01981270ed622d4182838719ce0b745de8e830251049e56f8a3900ea2bac3858013006201542aa80650c0e2b7456480c315d2049c35682e115d9049e01880550aaa2bac51c8adf15ba2b240618ae904660c2408289b1106a24bc4fd8bf3135626e44ce82a50ba23e3488782e109ce175c0168aed11fe09d413884e281870c2408286a5146e08044d88909106a27ec5f98489127a26ac4ed8bb312be267423482a50dc6443c15340758e9a090409380c300ea15c43858013006201542aa8163131629141b081a11dd221ac449818f15d22b7c3538fd2831f155421484531a95049e12086b70e8e030c0098033117230543f58498818743240094075802622d47e4405b815605ac0a64013824e15c403a819b0cde01943758765012a0154323860700663024467892d00fa06840c7888d11221f441fa900906060bf40098871064a1e741df88230186152c2a2843100b60052009c64705aa15c42aa8a151432385463289c9102a300c5fa844b0d4a3ac40098350818721c42bc879d1cf2208c2a5854500da00540a881bb076e043c061418f8c8e15543038a231442132c70a8c651896300c2be8bf510e20c941338424824f019403a8765012a15c40cd80550c8e155443686370c0e00cc0938c09119e1c6c21581a1031e288c51084cb1c2a312c6888c030afa21c419284f5084b15d406c8008831f191c2aa8607111a22443e883f520120c0c17e8431084a3a4c6af806d09fe1e747468c11141e03344ba8dc5031d13fe63e8822885f308c4ba856e864326c408c41eb8d7e422c3958731064207ac3e887f71a2e10bc54740758e16184c3a986eb00ca02542b8860700660904496807d03420eb402a84ff1c42008c2bc8a15141e38546328c23103e223403a82b289ff1214248848f1c161e740118fa514021f8c12186bf03d613fa309c7530dd6019404a85710c0e00cc35b812704821c2c38d81a1075a09a46fe888d0fa21266395872d09323dd21afd0911441037606e8c2d08fa45ba170c0311345058e01990c905c1019649680650ae2066c6eb870b0eca0d7c0198c0902c501962b8806500aa0d7c3858765006624b46048bc303fa267465f861280cb15c41af870b075a) (ReplayFast.packedGroup 6 0x6860388165025219b4094807103422c9c6978b24834300c402a855b025201c4018805503d619140d041eb96d234bc5b041a182521f9445e8071006201542fb81a1109e271439b914b0cf60c148c841a192fa174c625853918420e4c4d84129917a05943f288490e0e0fc48ba812883171da402685bd21d9032e00980cb1655059645d87e50e120594204889f177a07ac0c5916308a5062e45d81650fca1c2444f8175031648e40aa840507ea01c444482f90342452c8f141eb8a8e1a5c5e784188343004c0f48b0516be2bbc1b489a082cb22ec3f28709106e0eac58f868f05fa059421c81a10f263bfc2b183e70026055403b838c82ab22ec0aa41a191761f9458f83ab0cce05d40188b8f0f661e2426e82ed003e0554122407183d606843f287af08ba1ae43c980710062101445e885d188e0eac22a876083d71ae43f287af0f260684018875b0df224740d641a9802600c402a855b05462dcc79185d083431ebc400419b989615e20c2c5490965056e18784bc82870c8c0ad41218f2a01c43c940dd917a10141eb8305024246a45d340c98fe6005204ac01314c22cac5b6814b028e12f2032c73908be2c4a019c369171100664778886802700cc38187651172330c45b859311120be40c280190342004c3858ae3161a07946c740338e0600640d08033012a01943af85bb01921bb403e40c9803206841fb875f0b7600cc5398387118a0324009870b15c63a2c4ee83bd00aa2c3406e814280cb1c0c03281a90192124c3818013012a00640d08b331996288403c8241161901960cd8269012a00640d081a900ca0324794801309561bc20f2c079135506c60188054824f31941cf40c78efe1ac43be40c3907e049a00cc1a90192004c37580330032031c57c40198352032400980c3006600640638b3682e3288c1d88d62803305c41b181a90192004c18480c3003208cc38183ad04d247cc4d88963125a27520b8c1a90192004c01986fb018e2c32097c1e50c9904960978c0082331b8413d40c382e2138400c8b39075a01541348241161a0c240d48493125a03245998f3d15c63a2c6c782c7139626aa00cc0c30e060eb402a8033035203240098a491666105c57c8019024a2cd40d88b0d09f60c241b188e9012a0df41e683cb023231dc6258bbf1e22099c02c9228824b06a406480130e06105c01986b90f5e07ac04a81250fa21e5422e828b0dda087466b41eb806623a2092c1a90192004c38183ad0eda12744468a21189625f4009849d0d962ccc524805504d20ab200cc1a90192004c3818417075a04940198b37089e025424e80190e8e07ac3f187470d7e00cc7018e8f045243c43cd40198e060eb40d480c900262cdc2278095093a2ccc02a87e3003211743db879d22fe288200cc703035203240098b370032113e3fa887680331c0c0d480c900262cdc59a8417089e023412183ad15f206c45868363061213ec35f8b3300aa04941c78033012a2b341e5875314121cb43e88018889f06a406480130e061afc20b83ad00aa0494134870d089e0a447d285210f3a12ec64f444f8d7e00cc00a82430e9a39320d8c1a90192004c3818417075a0c6c1e98dfb089e1a4463983b5052a03dc0be801d0362038a223c50b0c410b1e2ad90730b4d05a616386e68033191c2ad90b5144e25342e885d31392288c48c801910ae19fc33d8169088e139448f824689c3004c0c24339804e00a419d40df81be0ce226bc1a11655133604a8b74897b130c25e869486030c0416144bf853e1c82248c7af0d72380222ec6c708b911a611886ef2501117e2db8f9888af1aec684440b914a2f2c5d043e38fca22bc3d88d41081622948ab83e3106e2f2c77f4413861e0e2a1ecc0791e9d0dae758835280bb23241ec840500ba295c4528cdb1f66202c74f42d391660b4c1adc8b3233d0b761e9831b06960d1c1bc821e8597162c5c1425d917a0b72127c3e910f508e64578c4e844b02947d3422181d608941e342198a9e1d6c41541e79012202c46987c7191e30dc3188bfe80a70c1402941898a9e1bf2090c8d311524a2c58f407185220a2c0908015099a135c0384187880229da0c1c30506f210d202fc7a9053d015602a805e82eb212445f89ff213a1c243ff801481df0de406e40e981d6315c1e340bf83a216cc0da916f0075015602a8b49017e0dac57d40bf80aa2d2405f804106da2b9205fcb0f00aa0d9c5a440b1860a35b2057c219082625da04fc175079d017e02a8c668017020c3a48b3f05f22bcc0838b1d01b202545ba8309203a1c041108b8b197e282c1ad84691e7e28b42d481a506a224ec4c3848b0016110411c805f049e213a041c7490d6e32543d780ef08fe30b43a486b7016243fc2db85b5235633c40fa8c950f821b240c4809f1076212404180bf1e52060c1db86af01d202ba0c1c18102fa239a074ca7f203a161a05fc0830e921adc64a80ef0d92062423f866f19e21e3c47380e90306123c0c7830508720974403863a815f2c6c5788b77020e0ef2041c7490d6e32543e0809f109220ec364871101de19bc23f8c2d016243fc2db85b52356403c678879d07ea02bc47380e9091e117c05f808309c206e479a40bf980a135c25f40af8be2188c79485df10e22854507896518462244505409f8e921adc64a80ef0d92062405890ff0b6a11fc61687110cde))))) (q (q (q (ReplayFast.packedGroup 6 0x22543e887d90fb6140c1be826b040213fc1e18c1d1f8d13fe14f824706a6116c497883512e625ac7e083a0826f288c5108fbb12e228d41c0839b0786091a003c1a107ee1a9c176800704f207ec3788555026e13fc281c8c9129113fe1be826b0456390479341378fa228cc44a8191144628844ac89711f8e04dc1d044878f3a3272222c79d05621b2c1d880ad01760754266812900263274353885f144625641fb8f3314521e8c3d082ed034245741be844508b6091c1e18fc713761b6c0b2912d044e01ca222c6a704f207ec11a88fe83ab0e3c0f440bb8d9602ec1d841b983d23d520c6c149028e19c2056c6cb076202b405dcc4d048102b636583b1015a0a8c457879d0176228c8ba86cf002a14a441184ff034206e409487690a3e0df205dc363036217cc2aa8571115e0bb43ce884918363504094818d0c1e140c411876909fe0df403a81a0815b0d8c0d885f305621e8c3d086a705461fcc3f88015017606c42ad82b105da30ac4be89b1088a35542bd902f060e135c0568569028a075438b40bb8d960d8c0d885f30ab60ac41d887a30d4e0a8c05d86d91a222fcc4ce89750ba240bc02e84d7062e025205dc7eb025206c415189ab1d4a121c2ad85a70ca6276c3e886a705da02ec389451f83620a8c1b185f30ab60bb403a41b9915e379411c86cf037214e400a44ff8f3a2fea222c97d088a130c2e8444592fa26c481783170b7d0e6611482430f2a1e6c00f87bd0a5e137214dc9e912fa20cc41887810732175210bc2e50535048e09185210d92094a091c21702461f1434c40b592fa03844fe8315097a02d220fc5fd0aaa147a15ec6b50d6630ac4be8d551a2210ac81780ab0a9109760d0885304ba22f40d08361203a09ac182804d0ed2339c6a8910b20ca0af421a425d883e06843ad84ff106e0974222885289ff1d6c0d084ff10a64074135861d060a1fcc09f461d8eb622f41b0826b060a217467385050f82419409644ff8eb622f420f81a110921fac27f906510a61114454441f883e055457a441f8342107c2a1861d117e1cf458a854f055633448c64543a03a0984135441f8342150c80e861d0e6e101c6689065081222fc0d080310fe2151c4158823083e0c14181869d15ea33e439e8b151092078a2a1c40719a241942a185bd1141187642a81a0888b068436788bd203a09ac1828135088911be1858e42813b11bc2a5809c81871adc06144518caa114207dc55301f502d641980b483571d440d5400f8e92003a2b7c83f0add186e03387b88b8b171433b46198b8a18f230bc5c50c7d183e2e28638803b171400e45fb8b8a18da2f6c5c51bf113762e284dc80ab17b402a45e98bd201520b0c16100a9055e0ab805489ab135402a45ef8c3e01522f3c62300a9178631380548bbf178402a415982b201520afc15f00a9133e26780548baf189402a45c38cca01522ddc66100a916d630e80548b5b186c02a45a98c3201522b5c61700a9136626c805489b7136c02a44d389a601522b2c56b00a9145e2b28054804f009c31a407b8bfa01ea228c55b0a2d03ee32580fa86730ce422841ab86f206aa173c1ad05cd11963748464843f0c7c10f44cb8aaa132a062c7690cb502be46980c4801f02bc00744ed8f3e2df2054c5af01510bde3ae82f688db13b4236442b8aaa10aa2c9c0270cb1093612684ae898f009c263402d8c8e272a014c0290059161e4658cec80871d5c021402b8056183a2b7c6b70cd5152601585d680bb435402e40ed8e9e03b214ac31b052914e63f68aae8a4316dc660409b9196026a27fc7ed1405046e3b1811a89fb0de43fc40478e92011a27dc5af11f50bd603582f486ff1afc29040af86fe02ba275c7eb0bf509f63dd827c877b00c41de41a78d6e069a1d7c3af0241139690b824089c3487c26644ab9e560df2250c473208512762f38054892717bc02a445f84a611fc2db8bb119fa1b22132c26510a611561b68aea843f01b40738ee71b86087a227c31f07b20682009c0131fc9113600985de8833004c250440b802616b2135c01304d50a8e00982a287e3004c275438380260e0a0f4c01303d101460098050835f004c0d743e3802634ca1dec01314e102ce00980b28763004c5db43ad8026389a1d5c01324d50e4e00988d6871b004c44d43878026490a1bec01316090d8e0098b5485db004c53042b58026170a158c01316d909ee009838c848b004c5b9424180262cea0d0c013163105960098aee82bb004c425412980262d9a090c01316bd02d62e885d5033e02d206ecb1b0bee2c42038c55b1c2d00c60098071034205943f2803100aa05745b98b5f02522d9c2ad86a504821e7475f82450242037458c8b0504d31cec62f424580263c8c0f48e168483004c03881a102ba2d7c0948b670d4a00c402a855b02ca1f9445e824503d20904498902d129a06a425d85451e4a0ac43cb82b5002909160098071034205745af812916ce1a9401880550ab6059415187e516e63c8c4748121106e2c643c98309097624c44a685d08483004c03881a102ba2d7c0948b670d4a00c402a855b0fca22f40b281e9126225340d484bb05621b3c8bc41a18fca0f8c45787b1089a35041f58c37081613f488e415d834201c4094812102b907ae5898d2f162905f625f867a82431f944748837014610146d78071188e0b74090817d1d7d) (q (ReplayFast.packedGroup 6 0x4ec0948241080a05f4130800302ca346c0d04093803a090400382b105da1e7426b81e9059a0ec412280ab0362024c2fe855502521ab420c89fb1262276c4aa894d028e05f418280030b7206841d68bb904c205920bec241036215541be8233188a1c6439b84850a9e029c12641478faa1f5c3b8814719fd02ae26682cd048a0ec40f484d7003a001c158879d05b60bdc3a28a63055e1acc35a876f0eee1adc3a283f701562e0a0b6c24102fa1602055c24105da1e745118a211c2a25c41d0839b02da21bc37b835508c20e040558580855f06441768835125e253c51182af07ee0e841cd816d05960d5217bc2db09ae13341fb82b103d211d409442db803a154c12042d383aa0df2166c00711a607a426b801d04820ac43ce82cd02420f8c09b879d05b6155416942db87ee13344588d4085a724bc5118835129e1e8c3d082ed0f3a0b4c1d0839b02da05241df82471a820b2c26642d3906a25ac3ce82af099a32e40d08c7902ca153c2de8a04855f24bc51182ae859b284c00342af8ee62e0a12dc6b50b2505f62308686823f0fd421c843503a209ea049c745102100a603c8a21023d0076003879d003a42941d8401d8246001e01484cd02fa0ac4003801d012606c409486ad022d05f61518029099a06c42ad817c828f051c0a485b082fb00a4266800702420b4c12282b10f4a1e9c00e809303620d8c12285f702521ab417689fb1262283c4e1894d10ea06a42e9816d098205f20e1c5d11b9219fa08bc363048217cc2aa812905463ed45f98105138e36d4750848908d9029e2308bf28127001c09086b700521334424879d01261d147d384eb0fd61bdc07a8497022e209c12d841c8127001c0908029099a1e740d386b710921d147d384eb0fd61bdc109824301ea0b6c2ed4029800e007415880290482070c04981a1014e1e7409086b70e8a1bdc23082a30aa63444157899c814f0d8c3ce85f10c0e09141f488848127001c158801d0052029c26b824106c60bb4151855301260abc4e182cd0592074c33d8fcd05aa0f82166c79d0be2181c6958244855f308c4fd876f1119029e1578007038600a4120801d05620a8c2a981210f3a069c0d0874b0d6e0d8c17686f708c2029c122860703a60b345f940a78e961adc37b850322ee23243e884a3026e22342f980a6859b1dbc6b142c986c60bb415184b4847f1d2c35b87ef047e0bec31d8827092e1bda13ac75d105a36a441282eb05ca0ee41da8159107e340c17b41c3803a00a4158812903860902129c33d00a2264c16441c385464a22071c37d06c20da4135816507a60c6c73783470c66357a04ec37d025208cc00982b114da302c511836106d209ac6d1816507a60c6c6ff8c71038639bc1a38737090a02740714029803a001c090879d189a00a426b8275002604a4122825300060684143c0791fd1094e1be83f70466302c1b4825302c909d626b824506c61c443a281b704ea07dc0d08079250909d63a281b70e221adc26b824511120d8c151844f00fa2e7c77a8f1922aa0d845c481648053001c0908083189a09140038121003a0d8c158812900260a8c8728a2312ca00a49418d4902ca0df4116c233222900a68728a211896288c6d187a50f4e0484176879d03423ae44108f3906aa17ac2ee89b500521d0c73f40298abe439451389c91446368c51086ad05da00a4116890718e2094c13a84890b960592111c6bd1c7d04661668118836f1aec23c86f682671adc3a58410824f1784243409389e213dc27a822320a100760f48127060e001c090879d0612068482683d306f6070c737813300d2024c44280bb003a1112049c3090342001c0908127209a086c1bd83d3060e0d1c6a480930f3a070c0998e6f08ee1bdc1be8287048220cc418836305620914303801b099a06dc0ea428783d2049c941821186120682093c833060e001c09083630f3a05940f4830903420f4c09383150be20a1c10885a7088908463ce8007024207a418481a1024e0c541088287060e404430c879d000e04840f483090342049c18a82870be20f4c0b2883306c601ac2838ff30b4e12a2143c5ef0bce01b410d8d87050e178c22b8086862b049c003812103d20c240d083d3062a0c4c0b2830706c60ac4176879d1942091429481b10a2e133415184ff0c1a0d541c0843f0b7e0edc02a85e90a5e061a2dfc15902c21af41098f09050e361a27fc30910660d8c17684fe8a530c240d081e90f3a3284122816510660d8c2fb8529188e169e1518569828a1b346f1452983d20c240d0879d194209141b185f702ca20cc17684cd0c8e13fe6f5839e83ab1cdc3a281d4824f09041b18309034207a43ce84ff1942091430383d302ca20cc183852904820d8c18481a10f3a32841228607024e0592294c52906960a8c2228d9b028a1b32294c24106c6091430381a110660bb406680f70afa311c70a84cd0a43191c1cf451fa10e0c7227fc30903421e7427f8c9d048913fe2f8824102ca21b42fd812783621334184836305da0a8c0938d9a800f1e7436583b1000e02b426b44878bae01b2222cc73112e04ba0eacdff025102ee046812f151d007600e85d6815b232474f400785460ac436583b1015a02ec0ea8007088904de440887f0bae30da003c4cd0f461e84353879d07ee121c00387730aa63cca003c00703420fdc35382ed026e) (ReplayFast.packedGroup 6 0xc14096419f87fa0ffc1e4418f860a323c464827a825b01343b4910b057e09b206fc015051e0dfa05bc7af016d02e60268a1d1d12083405c848f094102de135825b016e40741b3825d01be2c7402190ac81bf02dc80e826b01be117c27240df81be02dc1b3825d163a0d8480e83f507ee2c2c36481cd07ae063a06fc26b016e0d9c80e836104ba2c743ce83050f822c6c4478c871442181c6258b1110e60efc6b640b784b61b2c135836103420c241b28165025a138418287c10d921f0c3d78245039a0b2c205816702ca0bb43ce824b050a061c26b8079078a34f48d0872514422a6c50a819f04e609e413b888f18d625641a783530ef6243449a892f040e129405b80de850b0734182879d086609841df82a3153504b63e0825b075a09ac1b083050f8622f4096427b87da109212dc79d04d60d84182875d0f821b243e187af04b609ec14281a106c60d940578164850b09ac1828361203a0d9c0578b1084f71384205826b060a09ec80e8367163607342708091011e0d841428a21189621c44398d730be20efc27286810866103c8bf8158850b321466583f51616456c219427b86c20684122830906ca05940e6827b050a0b2e1fa83f70866456c26b42858cf20a8c4488a9b14420efc19883c518960ecc26b8871048205642f8868084f7191c1598c3e84b722f467340c9917a0c148758d130191095e26c8792845f03f42b281d789b207562dd849c834f01cc3b4830505d204fc3f68042830b1da418280910a8a369c09f417da03a09ac2a19239006a149c039416d864e0dc42554151a03a06841b28164828f0dbc38e81a0826305842f4411fa1aa135a033c06b00ce185a07fc8bb115103f62d485b500d9024e25b853521d9014e0e58a32805f151c29b8822803b234c0294007800e1e74049802f015600741e9875b01fa02762d485b51642027207ec75b11a6038c2a78189105a0b7c00a85bb016a14c4218849d1bea159200ec007012600bc0558a13048a234c0d884cd02fa0ac43ce81a10612053400e85a90b6a456c0368303013a1cdc3a2875d02520df4119811f178102764698d13105a061c7a2401d834200bc0d884cd000e02ac158801d04821e7404e807702ca26ec4ad89df01c603f453181290d5a154c14240fd8eba0b4a071c8d30b86072c50640b58a8e16ec34e409d805e06c4266809d07fe0ff41fa81a1000e024c0558a13048a234c15882ed0f3a0efc1e68355069e143c05a81d11be200540af85c3076e21042f440b591a602d400a8147039609ec21b40b583620bf421a827b047e09d204ec79d000e024c055802f142609140a681a1061206c4266817d05621e9c00e824105da02d409883bf079a223c6058355144625946d18fbb06b203f404e8165184e03fc0eb8380813b234c0d884cd05620744138837d013a0754531815f0b86038a0a6c1a111a609ac1b2875d060a0594689818704c104c61848a13048a1e943d381b1099a1e7405a83350262154c184901482631acc12d40b5836213341c782ed12b625544f68c23171622541ab83590c8603f405a89fb0d5a04a43a28a6302be072c071c403037502d62a8882f0ab2155c24e84bb0f06418c0ee8130815700bc04980070f3a0ec42d68d2a805f024c017824521aa001a023cdf1002900be00e82410aaa024c1c7800705620bb43ce80230f4e17f405584cd005e0df4469818506aa247c0d38047039e072c5318129046602d44ed8c71090a153c416824d060645f2023c2b1003a024c1c782410aaa008c3d385fd01561334017837d030a0bb41aa891f034e001c3ce82cb14c60644023897d0caa174c2e8814d0eea28d2023c93d008d02361fe834e808f001c158801d01260e3c120855500461e9c2fe80ab099a00bc1be818505da0d5448f81a70f3a0b2c53181910e0217ac4da88f311a61e7c2a780e30e8220b4177804702ca0124007923904ae0684321822f0612138c0b685d0808f234c2a7882d0606298c08a804f008e0c8c046840322b601b40a883b685970ac41c785550bfa13341be81a711a60bb409482cd046602d48ad89db1be231c40718189100614dc91c81650caa2fb20d3c2ed0e8a075409480b513b506160558007005e008c3ce8167034e0b2c03681850eb60b362a688d3105a208c17e81f1002a14dc29a8501049906162a688d303960744027875b08fa0624416818505fa14d400a42cb91a60c0c157c54f1be5069e0b3800711a6008c049879d0e8a298c0e581a7093201b20d3c00700461e74049808d8e8a298c20181cb011a234c7d38687025e11dc2808323134905f600388d300460ac4176879d0fa2004c3a28a63104a208c0c883030a9a162c036816706a9051e3ae88d3060a072c6488a50805f008c05584cd003a09041588093000e19540a381a702521ab40178d49034100be32a85fd0aaa0c240178f3302fa05920d3c4cd0caa09042fe85550f3a069c0d08309005e05940b685d10eea3ccc0bec3f504c105b612085fd0f4a1e9c2aa879d137238547dd892f0d6a164c0b641478156133400e82410bfa008c2aa82b10f3a004c3b78771034e17440d08d75137102ae01180070f3a22ec05587d1031102ae0498007003a008c158879d01560c240d088bb080a2e141e9801b0daa03dc18e86891c920622055c13b02521ab412085fd0aaa10644fd89db133a))) (q (ReplayFast.packedGroup 6 0x46218bc655058d0aa618480d91856255c4dd8337207e0aa436e845b251a091a18ac73916a204dc5754147828e0ac209bc0d9061224c441a8867186a246c4af86050c1215fc613820309de00946b34127919204dc3e48c8f024e33aa183c18708710bee42481b1002a336c5c385330bda307a17bc8491bca2a5c45981b10fea1afc8ba83990e6a0052175c44b0cf619fc1f08057074505f635c817d09b2186a174c48511550b9619191fc85bf15542f9842e85b7495c38f42d78abe0e5a169c375095502e61c280b8859b1de43bd84d107820e6a080c1010efd009e2aa8c2b0afa15ec7c6897d059a118c01342cd8aaa30ac4be8f8d0afa0e2c25e89231a390b2e11a827f120d0b16242824c847f25041ef831b1886323c8088181088902961c4823f0149000641983d100010b0e3028510855b0c3c015832f0dc90a6e0af85c30bd10a662e18014851f0a4c0a14285a10e03dc75d41318aca04c2141cc2321c909b6186841284d714b426e4263861236d2130c07f13ed096e2698055005b00b40af8cb0849301547cd85e883ab13540ea41d99db226041a541b9899e021a0dac1d10b6606d20d2c1a52221031e12085550eda001c1768909125e3ccc4f689b907f61dfc06385ff018106460dc84d6822709240948e450f9218bc46381130d6e1d1465d41138226092409485ad0c5639143e488c703b209042aa81e90eda0f8c4fd8955125e27ac09084d7000e0bb4193825b00523e8413087d11466064406342618f92412a089ce450f92231c089425b8e6e1d4412bcc5f06f90926380814683b332dc0d04147825207643b68007049205940a38c8f07da40aa0a3c09b06fa231c38e88871a56284c0a381a1077e135c6c4812083b304a4124809b009e0df42a788c70fa622243b680070d5a0bb42f885ad0c56391426482a704820a7418187c90aaa20b4509873702420764349825710060b1417582e5058607d45f589cd18462fc45eb89fb15563ffc3be8b950ace0c1c22482832152135a12bc1210eda001c29a84b108c232f477241d9848215543b6800705da10e41fa81d90caa135c44a8f3306320c5c51084cb097a0a6a124c8c70fa61ab41248c3704e20df403b854f1c8a095c18187c91a51095e626824103a216b42c3855506f636ac0d04249918e153431786a0846f00a442941df88e21a320ecc1650a9e234c1fa8187080a0e3426683d30bca041c1be8a6b06d226cc4b5835d044e08cc8a2812882f7151c00f832315762f8c149817b07ae14bc834869c82e3007c55d8be300d213720a8c02306c604841588a3f1ae5053635c86c7224104d62d480fd22de0c0c3da81d90879045e18f9161010d02de420916101d502be269879880cb0c741a380eb19ee0c7a022c5fd13c900b60ac822f15760582014c065005a0a8c1b18029036213841358305034202dc0a88361009a010c3b481a700e604fc6a88099104e49e411d92b3119214ec2a58245008a004c12486b9053244f46838ca7037a135c3418079138901164468287144e135c4e4915b0d0606f4406402d816e34d4135402984d6019405b8151005209144648098805309ac03281a1016e054408a80c909c200a426b80af022e0d8c2fb86550ab60bb40228c65054a0b5c5108a27189625f4016917f13923ae44fc82ad0f523f1208bc6a300ca02dc0a8826b06c202c4130814d074a061c46183e2815f019401484d704d6054405b81a106120324270855b060a04541b0892f022e04a43a8804504c202bc0c34045944619541b185f71d62011208bc0650052135c1358151016e06841848701026a1b2c0a6845f022d04d6380806503420c242ad892f14462854014826b02a202dc06484e1060a0bb41b083af009a1da469a813f04da442c1b182c503ea0a740b88eb904ce350c0ef402980ca09ac0a880b70342032401484e081930c1445e81350ed20322117c4db0d8a1e4a106c3fd0fbe08dc37a41df85e20b8c14f894b06a609fc7588a23144224bc28a81cd846a241a0c2c83f0d8a05841dd40dfa4f2098a06ec0dd09a644a402a849d0366037a0bec28b074e061c2ef878a82af13640c3413389b2186c194822e82373e9435f845d0f26136426d84d3030e0054072d15b0285037635f87f704ad01961358065016e010c0a840b983a216f405c40438086023c0c2406586ce2c5403283bf016e05441358361060a213c39b8739075e01340d3811b027e203441381cd0685028e3c980a309a601b2032c84f01ba1f440ef826b06ce02dc0a88737026606dc11180eb01ca01940418b1482671cdc1b380b702a209ac1d78739060a209c58a8545008503760be884f0e6e077c1358367016e054412d8b1b041a312c43a85f101ba145c14281b7044603942cc806509022c5409986b700da1be40e681570bd2015434086cf1f36456c052895c850b0d9c0a8826b075e34bc58a804d0b6e09ee0768042841b0d9c12e8b1d1442083212dcc4d03bd08366b18b108133069c04c41df89ca09ac1b3825d163a02dc0a88361060a08346b68b1104b6077c58d425b860a35b4588825d163a23248f3843d0be206f42108137072a2c2a106c367041a2c6c61b8bdd119209ac1828c92841b13941b3817d162209ac12e8b1d060a02dc0efc60710ea283c50c8c231392213c39b81df040f22346b0867a816f05441358361016e) (q (ReplayFast.packedGroup 6 0xbb47da855318da288c4d889fb122e26ac4ed899d0cbe012c14f802506a61f7c16a888f0c860b4491c871902ca168c813408580de084202bc30d1066015c69f861101b6021404b407b834201ec09040c98ab2116c01582470b0630cc91d40c7879a184406d8208810b0f3430880850af902c61e5820309bd025e64585c081270f3430880db209d02164d38e1512be285419d86df10f101ee00c8553099a04a4352824505da31b403d89ab13b6288432f8d0b069e0c247da89fb142a273482a8d3f2476091a03dcc771856312c29e89b120aa34fc156402d82b23afc016406f806a01bc03d884f22961cdc2a78b5b022216f4049407b80de01ec04285bd0a9e00d442887372296024e0268093004102161b0816d016201dc2b18d3480f701bc01a802910a21ce466a406f83d600d604b80c7019208dc0d08121012e00d4014806f06f900d62a7803480df00642668241048a0bb400c82010612153c2de874f0fc61db408a88d300ee48e402e8e6514aa17c4321806f05de185c0b380a10d561aa42cb800d073a23c44c98925009201ec49e89ab04a20214753407b8aa630ac4be8079009601ec6aa40a18aa645ec0508bf2819308dc1f180070482068409080970b7a0324026827a8193153c3a7855306fa08041848909176648e4373864308c20b146da40c791761fac018874f0b7a153c155882b1046334415d8cf90d2d00d62de874f0fc61afc02680350972123c3c38e61090502b62f88076812f006404b81b104ba00c409d80ad048a09040b2800709ae17f406c83c51b6621e2056c0971d0a06c43f5813b006209740108555015a0b4c0638ae9207a2b72063c4291d322c9439f8af6815b00645b08b6f15e22cb41b980d906162a7a04bc029046e04840d0824102ca133404b87e3015a00841be40c187ae0c1a056c0190612091410088eb0bfa017204bc3090482154c0b28121000e0ac41f183191362440444590fa80bb234c3f186bf0e9e153c7328a550c920bf403680fd039e2f3c05a829880b7057c071906701f9006602d8a1300b632e4626805b0dae017409083e3024e0ac40038241034200641be805b0aaa02b42668113012e0dbc03a40ad80320df402d817504d204a204bc2b10aaa00641be805b0226047c100830b223e25546d6807580ee059202ec12700b6006402e807502da030404b80ad1611030600c805d00ea05b402d80ad16c5025e02e809700e902b60ba828c812f00640b68faa80eb097458e405d80b6232c00c8889005201d457f8b0315ea2be435383090aaa153c04b8add03a201dc2de805d099218c472282a7191e0c0c29588031af210e204bc0d9153d01d602d807516262d7459a809721aa2c9204dc187002a072c21b409780b60fdc0ca8b5b012e01762de805c812f016c4658ae90a9e161203ac0291f5501760e888cb00ee153c3a782e11c8a079c7f3405b989a0174399805a80bb026c04b809b0482016c00c83e300ea06c45fd805d0aaa323c1518e6b019501d604d83e305620484266809b04820d8c00c837d05da016c09380750be6155432381e909ae064449789090fb61f644dc842b0bf203042e885d30986052c0a4805109f208ac0f0409b80b60fa400c8127049e01d404d888917f6348c64782f91cd602b457f8afd16062bdc56e86a71bd902b600c805b00ea026c1f48d2311120be45fd8c8f1cd63c4c0568311051a2a5c6f2823907ea102417d88f50d46440457440ad9f562c9204dc05b0e66016c03a824f024e00644898aff15fa2c245818af915ee191c3538b7880eb093c464823e80b7313403a805b06b600643e0809a80eb08dc00c807500fa135a040c081056101d602d88c90f823a7a02dc237048206841b1801906fa0bb4090805b036217cc2aa80ad05ee04a41518074815b08dc09081a1061200641be800705620f8c62f87370e7604a41518a970fd621240a9848503dd016e11b8097046e1334090824103420d8c00c837d05da00a415883e300b6135c09383f7061217cc2aa864717e624c44978c63072230d411583c307823e34015405b846e048415883e306c6049c1c78241034200641be915d061217cc2aa864717e624c42338c35126625342be85d10ba6130413182a50916016c49389888137348c61b83eb0a0e1d6c37b8cdd0dfd020609480130d5a031a00bc0171371006600c87c10eba23241828c931afd006604d8019015a049c0a3818f04ba313406480290ab60c14464824b0ed2324c6738c3702fe020418a8a971bca3ecc00a43159b3e0c52040cb4f166a0204574431590aa362c18a8b3682ff23240bf418f815a049c0a3855b11922d8c5ac8b71163a191418486a7126224cc79f817f831e0262064c0ad024e051c2ad84cd05460f8c02e80cb031e03220a3c8c9189a093c01887b1167e2c745ac85f30c8a026452540ad813602b400cc8c907d20de465781830846323c00c40ad846e02b200cc30511921da46498099186e0062056c09702420f8c626809b015a04a4120855305da23241b182a3028e1f444a4818f0ada05940d08d4b02fd051e15180ad025209042a980970562001c4648191047e0ca40c78042815b09042a980970562001c46487010fa6051c1518191015a08fc0c78329834200a418cc165020e0c2412080d90aa626c441a9101020226ac4af81a507ee28b481f83350542) (ReplayFast.packedGroup 6 0xacc0cd8351067a01fc2ae855f121a264c4a5838b03f640fc3738333098a0f2c1e68781240e418c56940c9899a0a8c446802502ae0d8c380814909ae068402f806705620bb4725814081670a8c26683630242055c176857102521a9405980070562004c8728dcb14462884305860d13a2312c4f4817f20aa2f6c123805901b6260c77b40b38166135c35282a3099a0d8c0ab82ed0ae206a43d587a90db603245118a2112b225946258eb905fe244418489b1066e15442ad9207256a04fa064c89107ea033c1e6860d1c7102ce266819902ad023642982a3099a0d8c0d0812102ae0bb401280b30e02052426b805f00ce0ac41f1808d142a283c4e88c230e460b5444681fb0fb20c2472589fb06a6157416b408d824206840ab80250e02017c03382b11e3e0f8c176817f04ce3ae4123808d144628844e880c90e4502360ab812104ce0684012870100be019c1588f1f05da3ae4046824680cf1db40cf8a0f184622443db83f501d604fc2fb855b00cd017e380812102ae0bb43ce80070f3e037c35f87e30bee156c3c984bb0ba226e44be894d18ca288450c82d5111a3ae402f89f30a461f820a4c4cd024f065c0d040b38342055c176857102521a94059838f024e06a4158801321ca30fc5108517189605220d4c19f141e308c44887b707ea03ac09f85f7034f156c0e2419f90e23a342f88142824f1a94003819f141e308c44887b707ea03ac093813e833f055c3d487ab0f3e0e3c35282ed1d72091c4a18309041a09fc0cf8a23144224bc2ee81fb0399067e6a18e4b069d033e3db80eb019e04fa059c1a102ae135c05987d3050d066e2c58b99069d02367588141111a223c327808c833301e44b182870e0a3db20cbc3d902ad033e02f86470bee1ea43d58d4305aa12fc06783531386065a033c9750a3a06742e940198032019a0cac0190351063e00c844c82ff00641f8416d803241ea0abc0190489054e00c8af082a300645bb414b80321f3a0a4cc3f1e3e1a941338dbb1d7217c4178829f12960354321864f0ca212741a984bb084e2f6c16889cf13d5035673d8e0d1442418c93f40cf9846017c1b540b380321a940d0824505da135c1858079078a276c51080631a163abc1a8807f06a6243c4a580cf01aa21cc05984df142a283c814892f12de33cc0b5920681ab0f1418587ab00be3ae43068a0f04122b344b7816b2009033e00c82450342135c1e282ed01aa017c43980b309be2854067820313a2119202fc7ab00bd03561e2830b0c1a035410441478046312c4f48c7b0af236f43be860105c6130c2e4826d1361050e28b802d027e055c02a413f826e00b48ad878b076e0a2c191806d09b6179c02a413b86121a9417182f10a2a252c0fd82ca819307ec06441378bde1ecc12d412d91a609c40da915a806b006401285af0a9e008469a80350392166c29a907b17d21252093c55b1745047e2d78021241632c2089c7d1004101264698cb1104620942a380488223234c28b856b0536434c0bb85bb0d1e0052042c55b0aba157c2b5839721a61054651403d8b5e00f2025c107062d00f63a7854f0096021489782c1057620ac51981cb007903ee3f588bd129101ce012856b00e5037e3ce806f0045036e0fd86d101930cac2ee89b0814f32fc611855b0caa42d4630865f05aa098204cc7510f3a008c3f190a2812f050c00a408591a61d3c025854f1fce44ba03dcb830efe0a841e7407382ee014c01040578a8e073c060404d91a600aa025c74f0b5e01dc905804f146603b4732804985fa0052015c54f0e9e208a012c029046e09040128019048a0d8c30381a1024201ec09486a5005606c401888bd0aaa001c184886713f605944e68dbf06fa012c04c402b803201ec094824506c6181c0d0812105da1334015837d0ed20c140248165034e012c0268073070a04fc6a888272216037c11d92b303ea44f429d8d07191a06f426b8685194e066c4e240498032091418480c7099a048435283630c0e0bb406c8137041215642ab83cb00920aa44b189c51442040c225856106ae0ff4028842d185e40fa024c019048a0d8c303830904120f2c1e280c7099a048435282ed2466083404280c9048e1db40fd903f046a250c0e0895a80571a94303916d04021cec919802b018e15dc171829f127a27144ed8a2111e6254c4cb8199089609640ed8353037e0122015c833061a0c3c02b802b1c5501ee00c824506c6181c0d0812100f606c40188a45000e135c1e2842910f2059450a804312b22a2c1be407b834201ec1be804302ca006412283630c0e0a8c47240438096010a042c019048a0d8c3038121000e0ac41f1815109da385c2ac84ee80f7006412283630c0e04841008309018e2b341e580190612133412283630c0e0bb4151855301f600fc8488f4b138a28840cf889080df1f8c08d4035809634d2012c06f024200d412081a1004a00a400c80310612001c12281b10bfa15542a781290d4a024c04280d900f6059439b873b0b7a0df402680a70971021600c8309036215546ec824480f706c42aa81290d4a034c62a85ce804b00a400c803500de048409486a5048206841228085004a1eac1e582030666256c4aa8959176627ec50a86e70ae621e2012c08500de00d40908241004a01ea025c305070a04b2012c1290e7609040d08019048a031c26681290d4a)))) (q (q (ReplayFast.packedGroup 6 0xb4099818700b23a046588565053616a40be80fc806b00743ae803522b616d4364809c80c70124004802510a6068412084d702ae0f14185812900a20ac400385530d5a3ed42378a1501b221e4056816480a3234c3ad854f0f5e005c15781cb0b860c0c07e869c809300240918024806b0c1400e88d322b609d436481cf016a030200bc7af009100260318853006a09042aa8363099a191c0ab85f70342005c012800900fa0ac400380851ae630fc8bf8bd9061a0c3c50787d90fb62884261805112ea22440ce902e8013214c01a824100c60d8c26681a105da055c01280170e8a1adc1828309010a1ebc00440858aaa191c0ab82b1000e30fc022877917b1018e429815706c600d41208607099a0684012801700c601f400382a31ae6154c50a8a0f143238546328c231392346c32f82d505d5018e0ab83630482181c0d082ed004a1b2c03180071ae6285450c8e1513920c243e68e0b130a414203ec38914ce3e8a031c7e30f5e046c0528fa2806b00940418017804a00d4042807d10a60684266824106c6055c09480170562001c6b98283141d005e1b181570c0e135c17686cb002e288c5108a271c2a312c72989c91ae621d41df83cb00c5005e26b87af0d720d8c0ab860702521b2c6a183091d62031c00b82c9011a358a00bc5550c8e223416a87d10f2612ec0e185d1002e0e8a042c03510a61334120836302ae068401280850122001c0098e1a81230c141b181570c0e0bb43ae86cb0d721ebc184800905460b240e9888d011b0fd43e88058801302345118a211c2a2164004408d8c8e181c44682070fa2107c4e2408586c6055c3038129034200943ae84d7070e0c2c1e28079191a285450b8209144207d44f680d31d5e350c65982b100261ab442d8a6d1f760fe412940638eda195c27884f50cf615ec32185510aaa015a02cc02d1d021e543c980a3045e0a4426c83d7012d015e016849309b613641918c40806b214c01281a1006a01f426b8363099a055c2488007002630fc02c4035849604a41b184cd05da055c3658063071e0a8c02b82b1000e004c87286ad1442312c75c81631b7a00d414f894313c61d0c06a405782ba015a01aceb902c600d2031c12906c6055c26b80791442439415886b90f5e25a202cc15d00b1017e184822c80b31d6c23f851712a23ddc41f86bb05ce0584533821d07aa0eea02bc75d0f5e015c0db832280af1d743d78cb5044603aa025c1590bce0922021c5e70bde01b201acdbd048d0096429802500b200d40ba8128806b214c012803101560f8c0d08121008600d41be4043861206c4100873b0ab63e7a01ac02502aa0162012c03510a6133402c88530342009402f83090086135c02b812d07c6018c025816480bf234c01e403590a6055c0d084cd00be04a40cc84d70612016401281210e760df435282ed11a600843e88085056200d40a38340810b34d43ce81570222047c2f880708087214c0ab81a100f2258c934804302c901fe2d7854f02ee482c03b90d3039e013c2e285331d7e3b1403f407381221f9c387406380e6016201ac0250ad605dc8698d35006a073c2dd847108f601b40c382e480bf214c266805f004a15c442981a105da016433c812102ae0ac42fa8a2112c6001c05883e300c619542ad8a5b216a0b543e880130fb2049c26b808d06fa08048e584df1f3e27341e6830d061e25d425e851a80c7016446980250ae2214c0d082ed0cf204840ab82b10bea28844b1893d000e02c41f185170ad6018c04284d7053628cc046837d0402472c26f89cd17662f5c50b8dbb02f213a43be87810fb61f6462f8e4b0aba157c179902500a1023602c88d310a60684012812d060a1d444a481650a0a052c63c915b056e0fd484d81f2810b06840ab830b1a7a2854507859f125d018e1588129034639ea02fc853099a214c02c802511a6017c0318655024e135c01e80578fc6234c1828751129220ac02b8ebe80c7017402c405f80b2234c42981a10242055c01281290d4a018c04284d7022219542ad805f0c0221c464f8a1509ce47da02fc853004a016409081a111a604a4031808509ae04442ad86a504ae214c0128059024206843b688d30252018c04284d70222055c05882ed025a02340b28ebf02ce017a042c1570d4a0bb41858079078a34f44ed8a2109be28548ef81fb010a24ba031c853024204a435281a102ae1e743d580630ab602341be820106120c82046cd3500b101fe46985af21a6153c0bb920b00ee3bcc0e78cb1009e13ec7b2406390a6055c09087a90f561a9402c8679034200942b8856b0286135c185807913b628848ef8d0b00fe0df41008a8b07ee32344aa889100c627ec2ce871480ff36e402c406382ae068426b83c506160bb41f9819302de25544b789fb19e60e4c2ae855f03ba0fec028405f848e083418486a500c604ec4b189db00bd018e41a8909136225ac4ef805f9442040c031834e80b3214c1b1815700b206c42fb81a10062001c1f181a680b3023442982a3099a0d8c0d0812102ae0bb4012857101661c040a484d700be019c15883e300fe288c51089d1189605fc82a82671d720164123898301b61b9c184882108d501fe429802502ae0d8c26682a30342023405987010292135c02f806707c60ac409082ed0ae20b5444687d90192285450b89d112b227b41848e4b125e) (q (ReplayFast.packedGroup 6 0x214c01a80791e2500d600480030012214c01b922d006a06c40698041016a17f401888bd060a15e44278a150e6e1ce470a845503fa03ec3f580cd02da141427e40418012000c01a808710a600dc06340358012214c024806510a600d401b91c101a60024058809900a634d401083bf22de142c3e88a3310e6034407140378082002201ac00900ca02c44298361006e470406980c100460ad404687e30069023642980c101a602d430391c10af228545078c6518460b6c1b6808c806b0024182875114be45bc01a80a3091e388431d825f12cd028e00483050ea2297c8b786bf01aa02c40518ef91402127c12f8827069a039c75f40a3801245bc0518966806b0024182875114be45bc35f80b1236e144c76180ed017a005403681c7195e00d424787950906206c25c4035896e206c4ae40238012035418280b10ea202240628023006a45bc09581f7118206ac41d848f0b8e11c440987310966085c12f830113ea0d3201ac00901d6152c23d88270fa230fc2f7803481b31fb42a0882681ab08f400440d386da054a067ccb11d7e20a2064c5bb0531031e22a8d2f2459007e2b58517001216bc69a802f088e007c0fb40b586da2b8a032c00910a6031c024c0371e25010e004851701e20fbc10d8043001202d403283e70091031e0048003006e0992060c36d15cd02e63ad8e72811700241bc808a807b234c01e40b5801216642ca86f308f2198a059c3f511223ee2058c0ef001102b630191ac810f002404480fa80d7002435f806b0f2a08bc348831f1dce03cc1448086814b147c00440a3842a087a04fc0090aca082c567406b8a2e1afc03585ef01b9025e004874f0d6e3bd46af806d0b6a00243a786b71dea357c03681cf11a6038c05a8a33002a024e17e8218811f1d3c5198a631cca05b417e830300da0054284853e80a7002401080530bc900f6004803d011234d2046caf319962b9a03ec00908fe03c42db8f990b3603ac34d8563063901e601b800880e300244348b9d01520f9445e8453057e153c4768071080e2ef4668848d0836053a038c00910d22e7405483e5117a114c15d84390a9e164425c868b100a03fa02fc0090f5e1ae4117831f108615941098fae809300243648b9f036e20fc35e8231078e1664377858c806b14340dc8598804f0094013402f801216bc1104029804a0c9404f81fc804f17dc2904025864e0022008c29b03ae0052004c029001209740128853002205d40d8855b00620ac4184812913fa258c00e816500be05541be401182ae06c415180270fd6212452280f509ae121400840278362055c1b185f70062001c158830902521ab4038401d83a222f42a785bd00ee48e450285630cce33445de83a8802f0af44d5401183ca3a92005c107058d00260088025005e002c0178b1d006a01242ad8b3f002e0e3c01280110e8a1c04004801d00fa2dc401386432471009e0a88309012617f4534802713563cbc7528109090a153c12684611a222fcc4ce86b512ea2adc2e840278bfa0c244be89b11382009a017c049006a00bc4298157034205946ce8240805f005c01a80490ab600440048025003a01f442981a10482001c01782b0804f17f462580e1004e0f2c43c402f82ae0c2432a85fd193e01143bc8dcc802f012401a802f10a6005a017c0250012004402c8ee9006a01242ad8745005e02340a88b1d167e2c245978b71078a17f403c8fbf012626ac069854f2472190c7528485049a11846888bf3133a269c359897512be10ac19c408d9dd2156c91c80770c8617c4429815705da068426b8241000e0ac41e2807907ee21e41c88a21081a283c7dd88950d6a25bc4ba82cc805f009400480b90021005e0d0809709ad00464298011006a0024012804902ae09042fe84cd0caa234c0d0875b005e059406c8d1b011a26743d7801712ea34d40e5902f028a023a017c75b0a9e156c4698129099a068403b923903a2007401784030366023c1588007002607c435688230ac6028a047c4030eb61ebc740849b0dfe11f423980e4805f48e403b85bd0eb6153c2ad84cd0caa234c09480170b8a0ac40038013005e14cc35686c90ac612bc0c08461011e288444a83f501470ee413783090201023e0ab82410bfa30ac62584190b020cb443c408d82ae07f44ce8bd70aaa04a417682b1000e004c3568a9313f61df41e583cd061a056a031c44118e1004642984cd00c600d400484d702ae068403c8963078a0c2c094808f004a048c12085fd0022059404680a280c7214c03184d681472afc1be40978482055c214816480c7009400480350342055c1e2830b025213343ad8123048217f400b82b1000e004c04086ad0b9900d60048025006a025c42981a1004a00d4004815709ae01e44b184cd24d2018c0b24097810a025c0e585c30806057c02d81bb021e0c8a04bc8d30e8a28cc05181cf012d028e46987451466011c04bc6c9104620942a68b20808f234c2da83d7016a011a00ec8d3003a456c13840638a9e234c91c80770b8616d407e8a33094d01663a283890f5e3bf411240358092214c09484cd0342018c004802500b2004c01a824106fa016415880070d9602140b2809712c6017a04bc5530d5a30ac4f489fd18b6346c3be830d061e13cc048c4430a9102362a7818a810b234c91c81d100ee16ec2e180fd05ea005202cc6b90f5e) (ReplayFast.packedGroup 6 0x37fc62289db13c20c4c63b89e912d629bc3bf8567059e0ffc08c402d8a9e02d4469807f1db244bc31680b30606033a013c035015e234c2668073023e09c40be8013039e05941fa80270482195488c4027811a02bc07c80b6804b00d402b8065001a04a409086a5099a135c01282410bfa1554013837d0e7619540f4838303223ed44e687dd0fbe26e4537923b031a40ba013c035001a0094120801f0252133432a80350aaa048435281130321009601a800d099a19542ad801f017e04a409086a50195007e02b8065006a003409084cd06c601e41c780b5015e007c12082df133a283c6b982670f5600a200fc03500ae01941b1810f02ca00466f18c65004d003601a805700ca04a409086a5099a009400f8241005a00441588007002600bc1be873b1bfe276c4ef8c7713d228d451292cb19d21df43bf81f908ce09bc006815913260fd428c8894805f004405780b511a60234182811f04e205f416c81cf013e061c06487691a6a14940cb849d0b5204ea016c035003e090401288d30252048435284cd09ae07a41fb802d06fa1cec1198553188a318c009836106d204d403a402d806a133426b83f703d2007c120812902421a94125802d0562001c0098fb50aa627ac511838302023ccc3be89cd04e609e413b865d0c2a24dc4c680d3098a1b9a016c08d004a234c09a80e31962008200fc035004a234c09084cd025202fc0b2801f0022057c158800700260df439d82331bfe276c4f089e912d62e54167826f07ea056200fc035004a02fc0b2856b11a6133409484d703d200b415881a310be288c4b2822d003e0df2016c02502ba15ac28b80fb005d0096032803500ae0484266812906c601e401282410c0e1624057807b005a39dc06e407b806a015c05a81290562001c009857914da285c1fa89ed076a09bc5ca4025806a01e41b18121099a04a4044837d0e7601ec1588dff1b46288c01a806500ae048450a826713d604a435282b1000e004c2bc817f0c1a0092044c03500f2145c2b880af016a04a409086a5099a02340b6810d025603140fa85ef026e03a408b82b1000e004c05d8125016203b432183f5030e2244213850f144627440b44079806a135c1b18121099a04a403c837d0e7608cc1518ccb035e288c4b28da31fc21684644407980ae019401a81e909ae0d8c09084cd0252092c1518ccb020a06bc5118a210abe259462582671b4a401c12382f1070225b411a8f6d1fc2041c06a4065806a0bb202bc157006b00d403c818e806b00d403c811c806b00d40798065006a291401a80650112105c0578079016a014c02b85fd01de15e44298a0f23820b7c06040ef8bfa155403c8035016a0e3c1de885301820b7c323899d141e270c16181fd064a131c4384057806a02bc0328053011a022406f816110e228545078c651846015c01a80af00f202d407780c501ee064a0b0c079006a105c30380c110a502260448064811728440454047839e011a0a4c6bb017104767898852811702bc05a84391be20c0c749812f01a2039c784406f816a022c35b83890e8a1ebc3f18229035a01bc3c9863b1d1e2dec13540b18bde133c24e40998a2e05740a68181029202642cc4011802202c408e407391a60664057808d00e5047605a802d023a004205bc0b70151057e05785170ad6057c0b6817d02c207540c3405b8806016a0b8c17b02e1057e05a8897019217a2084c517016a02bc046816d0256061408b84cf03bd03660af874f228a2f5483e848f02c1022601a80af00f202d43a8812b060a022406c8177030e234c08483b6829f02d40578143080a03dc0ac869101a103ae2c7920502b101ee28b80b5015e05740a6818b0d2201ea059c0af029e100c1474057806a01e404680af013e00b402b80dd0c8602ca039c0eb060a026c0e78ebf00e50666200829102b1061607c81788213284407640998bde179c084809900d9053605a8517108501ee3638184804b009403d4009829a00220cbc285001102de05b8008832711140044135826a00220c5c1d90011045e08b80088187030c00441838c260022092c12500110606234800881d303a4004417d830600220bcc2dd001105de0d5800882df00941cf40bf817e002209cc025027105b6314800882cf3d8c00441639c3200220adc6410011056636a800882a70c7400441518502002209ec13d001100e601c80088007000c004403b80760022007c00f001104360868008829f0a54004401b803600220a5c27d001105261188008828f1efc0044143988e00220a0c31f001104fe5ce800881130224004412b8256002207cc0f9001104ee27e8008826715bc004412d804a0f3a093d1230011047e2f2800882371a24004411187560022087d283001104262f18008820745bc00440ffa2aa002207ec0250ae903ee339800881e7352400440f198d20022077ccad001103b6485800881d732bc00440e781e60022072c0f1001103765c2800881b70d1400440d5804a0dda069c025040903461a58008818f0d3400440c5868e002205ec349001102d618d800881630f6c00440af87a60022051c3e50011026610d8008811b0de4004405586f60022024c15d001201242b28e04802303f4004831b005a01242b280550022134c2ec4049801200b41498be70d8e0f743d980ae8083002418283d3188e101445e91a8806b))) (q (q (ReplayFast.packedGroup 6 0x2432a800711a6001412085fd0aaa1f8c0108e6506fa0bf400581651b36083c4d584d712fa05c42e98243028a45140c380dc8017234c00187e300561ed43a78021028e295407f400780ae00d4003800504820024001800b006229141f181e90089002e01a8057000a0a8c1b18007048200242fe85550242133406b845122fe06941fe8d9b138a28841754007806a000c05587e30f3a013401a805700ca02ac01884cd02421ea43d5879f000a090400485fd0aaa000c38083630c8e04e470a8007014e0e3c5078028801300d40058165000a09042a9800903621334001874f00ba0f8c006837d009e051c1b4808f00b6135c0f483f722010036004800300ba014c0108d35014628cc67c80e28017002402a854f247201dc21d80c8801300d402b8065000a09041b1860703621334090800902ca0a8c6cd8c6502dd002601a806500ae000c3a7800504820d8c30381b1099a045402a803701860a8c2a9816f007e31946aa85a5019a121400380af024e12b40634007806a015c2a9860709ae07a41af8cca800b000c0418007000605d401a8007000a06c401883e3000629140f4803502ca0a8c0054007801200d402b806506c613340028165002200d400281650006001c084837d06d2041c1518363099a1d3c0068a15141e2b4c6328c23044e16ac1748d62801b00d402b80650006001c084870105460d8c26680df00ce0ac428b838f0242099c438817f0be21834096829d001a004c03680e700961662009c0030e9e001402780af016a11ec2a5853f0966061c39480f1076a1a4406c400d8a2e05340ad816302f1001e0038009807a000a003c035000e0df41b184d7099a00140198164800f00d402b800306c613340468022800b00d40728121000602fc0878055000a21243f58031010e0f8c1be81330026003439b872d03da0cfc05e4005806a015c08784d7017e0d8c02a80e5000613340028133000e17dc3238ee31442312c8bf88750af21e741df87e308b20542003c03500ae001408784d7099a0fdc05f800705462a6c1df803a800f00d4001879d01561f8c0354005806a015c00180bf06c6133402a810f0045000e01a8005006222f400480070246000c0f4801b015e050c202815901ee054c08d8e4901260a5a001c03502520024001837d000e00140d8812300620ac420c801d12c60052003c03500121b2c0028031000e0ac40d88013003e009405a801b015e050c202815901ee04bc0684025806a015c03282410ab60a8c1b185f702521ab426b81e90706352c8f08bf3125e0b1c0828a0f1386122423689b9021602b443c867d08560ae200fc035000a0024001837d117a00c41588129003e07a400d8143080a022c0ac401f836200d42ad89fd12c601f400ac22d02c9004e3678a86801300d4094800500620ac435681b10ab60024009801d02aa05941be810704660da40a7803509ae07a46b48d84802700d400280090362156c09088bd025200c415886ad000e21a405f801306fa013c39d85af0a9e114c09f8071088e02a4230847102060adc15f905b0282044406d80eb03d1004e00281550013015c01a800503620d8c2fb82a30ab60484094803105621ab4004837d0e76003400d81430ad20592006c057006a06c41b185f70ab6001c0f4892f1f3e26e40ff81f9195202540ca4009806a0a8c00281b10ab604a401882b10d5a010401b80ca800b015c01a800d099a1954002812905621ab4004800306fa007c12085fd0aaa009405a86cb0466004c3e187c501fe05946cd89ab135e30ac4be80e1146a277c2bd842b00c61522009c057006a13340068005000e004c61f83630012153c3ad865511a6000c00f82410bfa062415781f105fa005429b8535247209340b284611b362eac7cb4005804a007c00680090d721ebc0138005196202e4059400591a60012013c03500ae019405782410bfa155405a838f099a0d8c32382df133a283c4e182c31ae60c9433f817301f9009601a801f09ae00342668655004a07a40404025806a0024006801f0f5e1ae426686550482155426b875b1abe05240a581e9020601b40a083f7007203fc1b08c3902c9007e02b8035004a003400484cd003e001c61f812306c5009601a84cd0026007e2488008801b00d4012801f001213340948027005a0ac400380350d5a02bc0068363006a02bc12080b50eb602140b2805b020e011c7a886c9014a190c0a4809d026100b600f80490011009e01a801f001213340248012804b002404c801f806a009412085530252007c15884cd09ae07a41fb8474804b00d4266801f00260024001837d09ae04a40f483f70466302c01a836106d2010c0b2401f806a00943e8801f00121ae4266805100ae00d4120855306c6181c6b1875b1bf90096004815d00bd007e00487af0d72145c0ae80fb030611e426d81672251003601a8057016a09043038d73190e285c1fa89ed1f01002601a8121099a04a4006801f11a60094013837d0e7600b4120865500120ac4009802f02ca37fc7078d9a805f00d41be80af00aa074421b83f5249237fa004c03500ae195412085fd024200240b284511b3500260cc854f015e02d446980550d4248e404d80190a6e14bc0048eff00d204f2016c03500ae04a4090800d003e0094013837d0e760e3c35284cd017e05942ad815d046600b415880070026) (ReplayFast.packedGroup 3 0xc0378058800f015c01a800300021b2c002824106c6181c00381b110921fac0188a450aaa03d415881e9054612146da80171d49001e01a806500ae001412083630c0e000c00087450d6e13341518553125205bc6fe89ab138a385416a865f20a20b0c1f04001806a000c003800102ea1332000c03500ca015c0048655000e001412085fd0aaa0484001800b07c600340b280cb1b36041c6a580af13560c5c0298c2b12fa28d402781fd0002174c047816b12460182006c057006a002c1f180070a9e000c3a780090caa234c00282410bfa015403b85bd003210ec0508cf903d214e4057809a8017015c01a80030e9e)) (q (ReplayFast.packedGroup 1 0x2c32a8005048217f400482b10aa600043658003001e05946cd89ab185625f415e80e1146a344421580910ba1002e0038001012e000a004c0070002) (ReplayFast.packedGroup 0 0xc00087450d6e001c4698005109219a42a7825503c5001602b8035099a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2850,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3839,Z860,Z860⟩,(R u96 Z1562 96),Z2337⟩,⟨⟨(R u71 Z301 71),(R (R Z3206 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z3951,Z1031,Z1031⟩,Z1736,(R Z2459 u64 64)⟩,⟨⟨(R u43 Z478 43),Z3382,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u120 Z1202 120),Z4042,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R Z2142 u58 58),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2903 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3882,Z895,Z895⟩,(R u96 Z1622 96),Z2361⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3975,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1833 100),Z2487⟩,⟨⟨(R Z552 u44 44),Z3443,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 Z1260 121),Z4081,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1977 7),Z2632⟩,⟨⟨(R u7 Z703 7),Z3710,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R u43 Z2185 43),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z937,Z3907,Z937,Z937⟩,(R u1 Z1644 1),Z2381⟩,⟨⟨(R u65 Z405 65),(R u120 Z3301 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3999,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1866,(R u121 Z2528 121)⟩,⟨⟨Z578,Z3515,Z578,Z578⟩,⟨Z1307,Z4132,Z1307,Z1307⟩,(R u120 Z2040 120),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨Z752,Z3756,Z752,Z752⟩,Z1486,(R u100 Z2269 100),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3098,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z3933,Z990,Z990⟩,Z1693,Z2410⟩,⟨⟨Z448,Z3327,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4018,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1902 u69 69),(R Z2562 u58 58)⟩,⟨⟨Z625,Z3572,Z625,Z625⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,(R u57 Z2081 57),Z2688⟩,⟨⟨Z814,Z3792,Z814,Z814⟩,Z1516,Z2311,(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2888 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3861,Z872,Z872⟩,(R u96 Z1570 96),Z2342⟩,⟨⟨(R u71 Z309 71),Z3211,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3961,Z1037,Z1037⟩,(R u43 Z1763 43),Z2464⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3388,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4047,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1950 70),Z2606⟩,⟨⟨(R u70 Z676 70),Z3651,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1420 96),Z2154,Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2909 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z899,Z3886,Z899,Z899⟩,(R u96 Z1626 96),Z2366⟩,⟨⟨(R u1 Z370 1),(R Z3261 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3979,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1839 100),(R u57 Z2496 57)⟩,⟨⟨Z560,Z3469,Z560,Z560⟩,⟨Z1272,Z4085,Z1272,Z1272⟩,(R u71 Z1993 71),Z2640⟩,⟨⟨(R u71 Z717 71),Z3716,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R (R (R u43 Z2194 43) u44 44) u59 59),Z2770⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z3036 121),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z950 u91 91),Z3917,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1653 1),(R u43 Z2387 43)⟩,⟨⟨(R u65 Z412 65),(R u120 (R u96 Z3305 96) 120),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z4003,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1879,Z2537⟩,⟨⟨Z596,Z3522,Z596,Z596⟩,⟨(R Z1319 u122 122),Z4137,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u100 Z2048 100),(R u100 Z2676 100)⟩,⟨⟨(R u96 Z771 96),Z3762,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1491,Z2281,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3102 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3937,Z1001,Z1001⟩,Z1710,Z2418⟩,⟨⟨Z454,Z3335,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4025,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1914 6),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3578,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1383 27),Z4156,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u121 Z2100 121),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u65 Z828 65),Z3803,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1520 96),(R Z2325 u125 125),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2892 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3874,Z878,Z878⟩,(R u96 Z1614 96),Z2348⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3965,Z1045,Z1045⟩,(R u100 Z1778 100),Z2473⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3417,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4055,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1962 7),(R Z2615 u59 59)⟩,⟨⟨Z686,Z3666,Z686,Z686⟩,Z1431,(R Z2164 u122 122),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3898,Z905,Z905⟩,(R u96 Z1630 96),Z2371⟩,⟨⟨(R u1 Z379 1),Z3293,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3983,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1847 100),(R u57 Z2503 57)⟩,⟨⟨Z567,Z3483,Z567,Z567⟩,⟨Z1281,Z4114,Z1281,Z1281⟩,(R u71 Z2000 71),Z2644⟩,⟨⟨(R u71 Z726 71),Z3722,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2261,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3923,Z972,Z972⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨Z425,(R u96 Z3309 96),Z425,Z425⟩,⟨(R u7 Z1127 7),Z4009,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,Z2545⟩,⟨⟨Z609,Z3545,Z609,Z609⟩,⟨(R u27 Z1328 27),Z4141,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2064,(R u120 Z2680 120)⟩,⟨⟨(R u96 Z784 96),Z3778,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1505 u32 32),(R Z2297 u61 61),Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1011,Z3941,Z1011,Z1011⟩,(R u100 Z1721 100),(R Z2430 u107 107)⟩,⟨⟨Z463,Z3351,Z463,Z463⟩,⟨Z1164,Z4030,Z1164,Z1164⟩,(R u6 Z1921 6),Z2579⟩,⟨⟨(R u6 Z644 6),Z3591,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4161,Z1390,Z1390⟩,Z2117,Z2703⟩,⟨⟨(R u65 Z837 65),Z3817,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,Z2329,(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2898 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3878,Z886,Z886⟩,(R u96 Z1618 96),Z2357⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3244,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),Z3969,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1827 100),Z2483⟩,⟨⟨Z529,Z3434,Z529,Z529⟩,⟨(R u57 Z1235 57),Z4060,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1971 7),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3692,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1445,(R Z2168 u122 122),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z2937 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3903,Z921,Z921⟩,(R u96 Z1637 96),Z2377⟩,⟨⟨(R u65 Z396 65),(R u96 Z3297 96),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3993,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1851 100),(R u121 Z2519 121)⟩,⟨⟨Z574,Z3491,Z574,Z574⟩,⟨(R Z1294 u58 58),Z4118,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,Z2649⟩,⟨⟨(R u71 Z732 71),Z3737,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2265,Z2785⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3087,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z977,Z3927,Z977,Z977⟩,(R u65 Z1681 65),Z2396⟩,⟨⟨Z437,Z3319,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4013,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1892,Z2553⟩,⟨⟨Z616,Z3566,Z616,Z616⟩,⟨(R (R u27 Z1345 27) u59 59),Z4146,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u57 Z2074 57),(R u120 Z2684 120)⟩,⟨⟨(R u1 Z798 1),Z3784,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1511 96),Z2303,Z2820⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3183 u58 58) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z3945,Z1022,Z1022⟩,Z1727,Z2435⟩,⟨⟨Z472,Z3375,Z472,Z472⟩,⟨(R u96 Z1194 96),Z4037,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1935 70),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3602,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1412 96),Z2135,Z2712⟩,⟨⟨Z849,Z3830,Z849,Z849⟩,Z1549,Z2333,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2858,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3840,Z863,Z863⟩,(R u96 Z1563 96),Z2339⟩,⟨⟨(R u71 Z302 71),(R (R Z3207 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z3952,Z1032,Z1032⟩,Z1744,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u27 Z480 27),Z3384,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4043,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u70 Z1946 70),Z2597⟩,⟨⟨(R u70 Z670 70),Z3641,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R (R Z2143 u44 44) u58 58),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z35,(R u120 Z2906 120),Z35,Z35⟩,⟨Z896,Z3883,Z896,Z896⟩,(R u96 Z1623 96),Z2362⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3258 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3976,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1836 100),Z2488⟩,⟨⟨(R Z553 u44 44),Z3445,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1261 121),Z4082,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),Z2633⟩,⟨⟨(R u7 Z704 7),Z3712,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1455,(R u43 Z2188 43),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z3908,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨(R u65 Z408 65),Z3302,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z4000,Z1105,Z1105⟩,Z1869,(R u121 Z2529 121)⟩,⟨⟨Z579,Z3517,Z579,Z579⟩,⟨Z1312,Z4133,Z1312,Z1312⟩,(R u100 Z2042 100),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R Z760 u32 32),Z3758,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1487,(R Z2272 u107 107),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3099 u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z3934,Z998,Z998⟩,Z1698,Z2411⟩,⟨⟨Z450,Z3328,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4021,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1903 u69 69),(R Z2563 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3574,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1377 27),Z4152,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2083 57),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z821 65),Z3794,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,Z2315,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2889 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3866,Z873,Z873⟩,Z1575,Z2343⟩,⟨⟨(R u71 Z310 71),Z3231,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3962,Z1039,Z1039⟩,(R Z1769 u36 36),Z2465⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3390,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,⟨(R u57 Z1223 57),Z4049,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1951 70),Z2607⟩,⟨⟨(R u70 Z677 70),Z3661,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2156,Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2910 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),Z3895,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1627 96),Z2367⟩,⟨⟨(R u1 Z373 1),(R Z3263 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3980,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1841 100),(R u57 Z2497 57)⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,⟨Z1274,Z4087,Z1274,Z1274⟩,(R u71 Z1994 71),Z2641⟩,⟨⟨(R u71 Z720 71),Z3718,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R (R (R u43 Z2195 43) u44 44) u59 59),Z2771⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3050 u91 91) u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z951,Z3918,Z951,Z951⟩,(R u1 Z1656 1),(R u43 Z2388 43)⟩,⟨⟨Z417,(R u96 Z3306 96),Z417,Z417⟩,⟨(R u7 Z1122 7),Z4004,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,Z2541⟩,⟨⟨Z599,Z3524,Z599,Z599⟩,⟨(R Z1320 u122 122),Z4138,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u120 (R u100 Z2049 100) 120),Z2677⟩,⟨⟨(R u96 Z775 96),Z3763,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1499,Z2283,Z2796⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3104 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3938,Z1002,Z1002⟩,(R Z1715 u36 36),Z2422⟩,⟨⟨Z457,Z3337,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4026,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),Z2570⟩,⟨⟨(R u6 Z638 6),Z3579,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1384 27),Z4157,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u121 Z2107 121),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z830 65),Z3805,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1522 96),(R Z2326 u125 125),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2893 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3875,Z880,Z880⟩,(R u96 Z1615 96),Z2351⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3966,Z1048,Z1048⟩,Z1784,Z2474⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3420,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4056,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1965 7),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3670,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1434,Z2165,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z907 27),Z3900,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1634 96),Z2372⟩,⟨⟨(R u1 Z382 1),(R u96 Z3294 96),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1848 100),(R u57 Z2505 57)⟩,⟨⟨Z568,Z3486,Z568,Z568⟩,⟨(R Z1291 u58 58),Z4115,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2645⟩,⟨⟨(R u71 Z727 71),Z3724,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2262,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3924,Z973,Z973⟩,(R u65 Z1675 65),(R u43 Z2393 43)⟩,⟨⟨Z431,(R u120 (R u96 Z3310 96) 120),Z431,Z431⟩,⟨(R u7 Z1129 7),Z4010,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,Z2547⟩,⟨⟨Z610,Z3546,Z610,Z610⟩,⟨(R u27 Z1334 27),Z4142,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u57 (R u43 Z2067 43) 57),(R u100 Z2681 100)⟩,⟨⟨Z787,Z3780,Z787,Z787⟩,(R u96 Z1508 96),(R Z2299 u61 61),Z2817⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z3942,Z1013,Z1013⟩,(R u100 Z1722 100),(R Z2431 u107 107)⟩,⟨⟨Z466,Z3353,Z466,Z466⟩,⟨(R (R Z1187 u32 32) u56 56),Z4031,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u6 Z1923 6),Z2583⟩,⟨⟨(R u6 Z647 6),Z3593,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,Z4165,Z1391,Z1391⟩,Z2122,Z2704⟩,⟨⟨Z840,Z3820,Z840,Z840⟩,Z1532,Z2330,(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2899 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3879,Z889,Z889⟩,(R u96 Z1619 96),Z2358⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3247,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z3970,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1828 100),Z2484⟩,⟨⟨(R Z549 u44 44),Z3437,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1249 121),Z4061,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1973 7),Z2621⟩,⟨⟨(R u7 Z697 7),Z3696,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z2938 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,Z3904,Z925,Z925⟩,(R u96 Z1638 96),Z2378⟩,⟨⟨(R u65 Z399 65),(R u120 Z3298 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z3994,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,(R u121 Z2522 121)⟩,⟨⟨Z575,Z3501,Z575,Z575⟩,⟨(R Z1295 u58 58),Z4120,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,Z2651⟩,⟨⟨Z735,Z3739,Z735,Z735⟩,(R Z1479 u125 125),(R u100 Z2266 100),Z2786⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3088,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3928,Z978,Z978⟩,(R u65 Z1682 65),Z2398⟩,⟨⟨Z440,Z3320,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4014,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1895,Z2554⟩,⟨⟨Z618,Z3568,Z618,Z618⟩,⟨(R (R u27 Z1346 27) u59 59),Z4147,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u57 (R u43 Z2076 43) 57),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u1 Z802 1),Z3786,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2304,Z2821⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3198,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z3946,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1730 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z473,Z3376,Z473,Z473⟩,⟨(R u120 Z1196 120),Z4039,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1938 70),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1413 96),(R (R Z2138 u44 44) u58 58),Z2713⟩,⟨⟨Z854,Z3833,Z854,Z854⟩,Z1550,Z2334,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2886 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3841,Z866,Z866⟩,(R u96 Z1564 96),Z2340⟩,⟨⟨(R u71 Z303 71),(R (R Z3209 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z3957,Z1034,Z1034⟩,Z1746,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u43 Z481 43),Z3385,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4045,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u70 Z1947 70),Z2601⟩,⟨⟨(R u70 Z673 70),Z3642,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1418 96),Z2144,Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2907 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3884,Z897,Z897⟩,(R u96 Z1624 96),Z2363⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3259 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3977,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1837 100),(R u57 Z2490 57)⟩,⟨⟨Z557,Z3446,Z557,Z557⟩,⟨(R Z1263 u91 91),Z4083,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1988 71),Z2638⟩,⟨⟨(R u7 Z706 7),Z3713,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1456,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3026 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z948 u91 91),Z3911,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1649 1),(R u43 Z2383 43)⟩,⟨⟨(R u65 Z409 65),(R u96 Z3303 96),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z4001,Z1110,Z1110⟩,(R Z1874 u5 5),(R u121 Z2531 121)⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4134,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u120 (R u100 Z2043 100) 120),(R u120 Z2674 120)⟩,⟨⟨(R Z763 u32 32),Z3759,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1488,Z2276,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3100 u122 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z3935,Z999,Z999⟩,Z1699,Z2412⟩,⟨⟨Z451,Z3331,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),(R Z2565 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3575,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1378 27),Z4153,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u121 Z2096 121),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u65 Z824 65),Z3795,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1518 96),Z2317,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2890 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3868,Z875,Z875⟩,Z1576,Z2345⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3963,Z1041,Z1041⟩,(R u100 Z1773 100),Z2470⟩,⟨⟨Z501,Z3412,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4052,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1952,Z2610⟩,⟨⟨(R u70 Z679 70),Z3663,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),Z2158,Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2911 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3896,Z902,Z902⟩,(R u96 Z1628 96),Z2368⟩,⟨⟨(R u1 Z376 1),Z3291,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z3981,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1842 100),(R u57 Z2499 57)⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨Z1275,Z4088,Z1275,Z1275⟩,(R u71 Z1997 71),Z2642⟩,⟨⟨(R u71 Z721 71),Z3719,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,(R (R u43 Z2196 43) u59 59),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3052,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z953,Z3921,Z953,Z953⟩,(R u1 Z1659 1),(R u43 Z2389 43)⟩,⟨⟨Z421,(R u120 Z3307 120),Z421,Z421⟩,⟨(R u7 Z1124 7),Z4005,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1881,Z2542⟩,⟨⟨(R Z601 u5 5),Z3531,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1321 u122 122),Z4139,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u120 Z2051 120),(R u120 Z2678 120)⟩,⟨⟨(R u96 Z777 96),Z3775,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1500,Z2287,Z2797⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3158,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,(R Z1716 u36 36),Z2424⟩,⟨⟨Z459,Z3339,Z459,Z459⟩,⟨Z1158,Z4027,Z1158,Z1158⟩,(R u6 Z1918 6),Z2573⟩,⟨⟨(R u6 Z641 6),Z3586,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1385 27),Z4159,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u121 Z2109 121),Z2700⟩,⟨⟨(R u65 Z832 65),Z3806,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1523 96),(R Z2327 u125 125),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2895 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3876,Z882,Z882⟩,(R u96 Z1616 96),Z2353⟩,⟨⟨Z315,(R (R Z3237 u59 59) u61 61),Z315,Z315⟩,⟨(R Z1051 u69 69),Z3967,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1798 u107 107),Z2476⟩,⟨⟨Z527,Z3432,Z527,Z527⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4057,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1967 7),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3689,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1439,(R Z2166 u122 122),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z88,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z88,Z88⟩,⟨(R u27 Z913 27),Z3901,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1635 96),Z2374⟩,⟨⟨(R u1 Z385 1),(R u120 Z3295 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1849 100),(R u57 Z2506 57)⟩,⟨⟨Z569,Z3488,Z569,Z569⟩,⟨(R Z1292 u58 58),Z4116,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),Z2646⟩,⟨⟨(R u71 Z729 71),Z3733,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R u100 Z2263 100),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3925,Z975,Z975⟩,(R u65 Z1676 65),(R u43 Z2394 43)⟩,⟨⟨Z433,Z3317,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4011,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,Z2548⟩,⟨⟨Z612,Z3563,Z612,Z612⟩,⟨(R u27 Z1339 27),Z4144,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u57 Z2070 57),Z2682⟩,⟨⟨Z792,Z3782,Z792,Z792⟩,(R u96 Z1509 96),(R Z2301 u61 61),Z2818⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1017,Z3943,Z1017,Z1017⟩,Z1724,(R Z2433 u107 107)⟩,⟨⟨Z468,Z3372,Z468,Z468⟩,⟨(R u96 Z1191 96),Z4032,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1924 6),Z2586⟩,⟨⟨(R u6 Z650 6),Z3596,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1395,Z4166,Z1395,Z1395⟩,Z2124,Z2706⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,Z1534,Z2331,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2900 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3880,Z892,Z892⟩,(R u96 Z1620 96),Z2359⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3255,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3973,Z1057,Z1057⟩,(R u100 Z1830 100),Z2485⟩,⟨⟨(R Z550 u44 44),Z3439,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1251 121),Z4062,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1974 7),Z2627⟩,⟨⟨(R u7 Z700 7),Z3707,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),(R u43 Z2181 43),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3905,Z928,Z928⟩,(R u96 Z1639 96),Z2379⟩,⟨⟨(R u65 Z402 65),(R u120 (R u96 Z3299 96) 120),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z3997,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1860,(R u121 Z2523 121)⟩,⟨⟨Z576,Z3509,Z576,Z576⟩,⟨Z1301,Z4121,Z1301,Z1301⟩,(R (R Z2034 u36 36) u56 56),Z2656⟩,⟨⟨Z739,Z3746,Z739,Z739⟩,(R Z1480 u125 125),(R u100 Z2267 100),Z2787⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3095,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z979,Z3929,Z979,Z979⟩,(R u65 Z1684 65),(R u43 Z2399 43)⟩,⟨⟨Z442,Z3321,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4015,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2557⟩,⟨⟨Z619,Z3569,Z619,Z619⟩,⟨(R (R u27 Z1347 27) u59 59),Z4148,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u57 (R u43 Z2078 43) 57),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z804 1),Z3787,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2306,Z2823⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3204,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z3947,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1731 100),(R Z2457 u44 44)⟩,⟨⟨Z474,Z3378,Z474,Z474⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4040,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u70 Z1940 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1414 96),(R (R Z2140 u44 44) u58 58),(R Z2721 u61 61)⟩,⟨⟨Z856,Z3835,Z856,Z856⟩,(R u27 Z1552 27),Z2335,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2887 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3854,Z868,Z868⟩,(R u96 Z1569 96),Z2341⟩,⟨⟨(R u71 Z308 71),(R Z3210 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3958,Z1035,Z1035⟩,(R u43 Z1760 43),Z2462⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3386,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,⟨Z1216,Z4046,Z1216,Z1216⟩,(R u70 Z1949 70),Z2604⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1419 96),Z2147,Z2730⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2908 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3885,Z898,Z898⟩,(R u96 Z1625 96),Z2365⟩,⟨⟨Z368,(R Z3260 u125 125),Z368,Z368⟩,⟨(R u6 Z1073 6),Z3978,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1838 100),(R u57 Z2493 57)⟩,⟨⟨Z559,Z3449,Z559,Z559⟩,⟨Z1269,Z4084,Z1269,Z1269⟩,(R u71 Z1991 71),Z2639⟩,⟨⟨(R u71 Z714 71),Z3715,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2762⟩⟩,⟨⟨⟨Z141,(R u121 Z3027 121),Z141,Z141⟩,⟨(R Z949 u91 91),Z3912,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨(R u65 Z411 65),(R u120 Z3304 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1116 7),Z4002,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1875 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,⟨(R Z1318 u122 122),Z4135,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u120 Z2045 120),Z2675⟩,⟨⟨(R u96 Z768 96),Z3760,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1490,Z2280,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3101 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1701,Z2416⟩,⟨⟨Z453,Z3333,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4024,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),(R Z2566 u58 58)⟩,⟨⟨Z633,Z3577,Z633,Z633⟩,⟨(R u27 Z1379 27),Z4155,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u121 Z2098 121),(R u120 Z2691 120)⟩,⟨⟨(R u65 Z826 65),Z3801,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1519 96),(R Z2323 u125 125),(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2891 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3873,Z876,Z876⟩,(R Z1586 u91 91),Z2346⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3964,Z1043,Z1043⟩,(R u100 Z1775 100),Z2471⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3415,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R u57 Z1226 57),Z4054,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,Z2613⟩,⟨⟨Z682,Z3665,Z682,Z682⟩,Z1428,Z2161,Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z903 27),Z3897,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1629 96),Z2369⟩,⟨⟨(R u1 Z377 1),(R u120 Z3292 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1079,Z3982,Z1079,Z1079⟩,(R u100 Z1846 100),(R u57 Z2502 57)⟩,⟨⟨Z566,Z3479,Z566,Z566⟩,⟨Z1277,Z4089,Z1277,Z1277⟩,(R u71 Z1999 71),Z2643⟩,⟨⟨(R u71 Z723 71),Z3721,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u100 Z2260 100),(R u120 Z2780 120)⟩⟩,⟨⟨⟨Z188,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z188,Z188⟩,⟨Z961,Z3922,Z961,Z961⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨Z424,(R u120 (R u96 Z3308 96) 120),Z424,Z424⟩,⟨(R u7 Z1126 7),Z4006,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,Z2544⟩,⟨⟨(R Z602 u5 5),Z3539,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1323 27),Z4140,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u96 Z781 96),Z3776,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1502 u32 32),Z2289,Z2804⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3178,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,(R u100 Z1720 100),(R Z2429 u107 107)⟩,⟨⟨Z460,Z3341,Z460,Z460⟩,⟨Z1163,Z4029,Z1163,Z1163⟩,(R u6 Z1920 6),Z2577⟩,⟨⟨(R u6 Z642 6),Z3589,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4160,Z1389,Z1389⟩,(R Z2112 u107 107),Z2701⟩,⟨⟨(R u65 Z834 65),Z3816,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,(R Z2328 u125 125),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2896 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3877,Z884,Z884⟩,(R u96 Z1617 96),Z2356⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3243,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3968,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1826 100),Z2482⟩,⟨⟨Z528,Z3433,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4058,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1968 7),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3690,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1440,(R Z2167 u122 122),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z2936 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z916 27),Z3902,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1636 96),Z2376⟩,⟨⟨(R u1 Z386 1),Z3296,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z3988,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1850 100),(R u121 Z2516 121)⟩,⟨⟨Z572,Z3489,Z572,Z572⟩,⟨(R Z1293 u58 58),Z4117,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),Z2647⟩,⟨⟨(R u71 Z730 71),Z3735,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R u100 Z2264 100),Z2784⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3083,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,Z3926,Z976,Z976⟩,(R u65 Z1679 65),(R u43 Z2395 43)⟩,⟨⟨Z434,Z3318,Z434,Z434⟩,⟨Z1132,Z4012,Z1132,Z1132⟩,Z1890,Z2551⟩,⟨⟨Z613,Z3564,Z613,Z613⟩,⟨(R (R u27 Z1344 27) u59 59),Z4145,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u57 Z2072 57),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z795 1),Z3783,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1510 96),(R Z2302 u61 61),Z2819⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3182 u61 61) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,Z3944,Z1019,Z1019⟩,Z1725,(R Z2434 u107 107)⟩,⟨⟨Z469,Z3373,Z469,Z469⟩,⟨(R u120 Z1193 120),Z4034,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1925 6),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3598,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1401 u32 32),Z4167,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2126,Z2707⟩,⟨⟨Z847,Z3824,Z847,Z847⟩,(R u27 Z1547 27),Z2332,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2901 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3881,Z894,Z894⟩,(R u96 Z1621 96),Z2360⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3256,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3974,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1832 100),Z2486⟩,⟨⟨(R Z551 u44 44),Z3441,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1252 121),Z4079,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1976 7),Z2629⟩,⟨⟨(R u7 Z701 7),Z3708,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R u43 Z2183 43),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3906,Z931,Z931⟩,Z1640,Z2380⟩,⟨⟨(R u65 Z403 65),(R u96 Z3300 96),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z3998,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1864,(R u121 Z2525 121)⟩,⟨⟨Z577,Z3512,Z577,Z577⟩,⟨Z1306,Z4122,Z1306,Z1306⟩,(R u100 Z2038 100),Z2662⟩,⟨⟨Z746,Z3749,Z746,Z746⟩,Z1481,Z2268,Z2788⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3097,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z3930,Z980,Z980⟩,Z1687,(R u43 Z2401 43)⟩,⟨⟨Z443,Z3323,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4016,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1901 u69 69),Z2560⟩,⟨⟨Z622,Z3570,Z622,Z622⟩,⟨(R (R u27 Z1348 27) u59 59),Z4150,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u57 (R u43 Z2080 43) 57),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1514,Z2307,Z2824⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z3948,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1733 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u27 Z477 27),Z3380,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u96 Z1200 96),Z4041,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1941 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R (R Z2141 u44 44) u58 58),(R Z2722 u61 61)⟩,⟨⟨Z858,Z3837,Z858,Z858⟩,(R u27 Z1553 27),Z2336,Z2849⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
