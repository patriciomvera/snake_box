import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030211084387) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 3309935) (lf 10805813401) (lf 10805813401)) (lf 105016045559963) (lf 14430134419)) (node (node (lf 253969) (lf 16040943847) (lf 253969) (lf 253969)) (node (lf 15503515811) (lf 15436144742) (lf 15503515811) (lf 15503515811)) (lf 4094042145) (lf 16711885001)) (node (node (lf 99516339626131) (lf 140754468831452) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 69825364451359)) (node (node (lf 87421711769747) (lf 3244315) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524986900) (lf 6241787981) (lf 59930162274341))) (node (node (node (lf 873787397950718084) (lf 130307900137643) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235063971) (lf 11275378728) (lf 15235063971) (lf 15235063971)) (lf 4094124061) (lf 121510330785989)) (node (node (lf 1695903) (lf 9372022478413690945710) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 12483436602) (lf 128104447402149) (lf 128104447402149)) (lf 14161584323) (lf 122610379350227)) (node (node (lf 10268893331) (lf 140754603065566) (lf 10268893331) (lf 10268893331)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (lf 43985364631620) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3260715) (lf 6241361947) (lf 6241361947)) (lf 12819308723) (lf 1695823) (lf 1062977070778040484))) (node (node (node (lf 1237127) (lf 68726792429645) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 15436128358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 51682885648406)) (node (node (lf 5570207763) (lf 1153052362330144976) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 16644186232) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 51133398294605)) (node (node (lf 18143619751945) (lf 3195139) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715651750) (lf 128657088397396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769540) (lf 17248755921)) (node (node (lf 14832607389) (lf 3195205) (lf 14832607389) (lf 14832607389)) (lf 3825639465) (lf 14966972619) (lf 131407277777063))) (node (node (node (lf 368645) (lf 15906676909) (lf 368645) (lf 368645)) (node (lf 8412526040113556504708) (lf 11275395112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 14564384981)) (node (node (lf 7748434236364146507923) (lf 141303956054201) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837765199746654370) (lf 138548666662936) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670170696942895236) (lf 121510733455517)) (node (node (lf 119309428007061) (lf 3326221) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482931) (lf 139652607492186) (lf 1482931) (lf 1482931)) (lf 120410282221763) (lf 7181459523)) (node (node (lf 12819112095) (lf 3244381) (lf 12819112095) (lf 12819112095)) (lf 101716973658265) (lf 1728595) (lf 15638257833)))) (node (node (node (node (lf 548883) (lf 59930565173291) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 3219847) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 1744981)) (node (node (lf 647175) (lf 17114718439) (lf 647175) (lf 647175)) (node (lf 26940786663461) (lf 16644104312) (lf 26940786663461) (lf 26940786663461)) (lf 34088618950688) (lf 9150562459341049888920)) (node (node (lf 117108525703317) (lf 1153060608667254972) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 12913288357382577569822)) (node (node (lf 120407060603027) (lf 3277089) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447603) (lf 7315628109) (lf 486444291670442020))) (node (node (node (lf 303109) (lf 129207851638955) (lf 303109) (lf 303109)) (node (lf 12013887651) (lf 12483338298) (lf 12013887651) (lf 12013887651)) (lf 68723570860085) (lf 990910679573217476)) (node (node (lf 139273) (lf 17248936169) (lf 139273) (lf 139273)) (node (lf 101716705222821) (lf 14228267092) (lf 101716705222821) (lf 101716705222821)) (lf 15235342531) (lf 121510733373595)) (node (node (lf 14429659287) (lf 140203706269886) (lf 14429659287) (lf 14429659287)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 43985364615176) (lf 140202699579551)) (node (node (lf 6241361941) (lf 3309873) (lf 6241361941) (lf 6241361941)) (lf 12819308695) (lf 5302214727) (lf 1892455))) (node (node (node (lf 40134926082057) (lf 13429788191944442740780) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517145063587) (lf 16644087928) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 122610110882003)) (node (node (lf 3422773267) (lf 1153052362061512880) (lf 3422773267) (lf 3422773267)) (node (lf 10994520702001000833058) (lf 17046839422) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681115943859833552900) (lf 68725718605853)) (node (node (lf 252219172996677640) (lf 3260675) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 11215841098488869093392) (lf 119861129461846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8560262142083443769480) (lf 1153043565163249824)) (node (node (lf 2214846487) (lf 3211591) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 16040845519) (lf 131407143297191))) (node (node (node (lf 630829) (lf 139104127590573) (lf 630829) (lf 630829)) (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 12819325103) (lf 14564384969)) (node (node (lf 46731190509587) (lf 140754200232120) (lf 46731190509587) (lf 46731190509587)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 16980353237)) (node (node (lf 7969822190145161576596) (lf 3260687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1532083) (lf 138553766936676) (lf 1532083) (lf 1532083)) (lf 129206509461699) (lf 15369789635)) (node (node (lf 14966579355) (lf 3244383) (lf 14966579355) (lf 14966579355)) (lf 1116994424494424216) (lf 5704933395) (lf 16712016101)))) (node (node (node (node (lf 1335429) (lf 495455339820105802) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 1106053) (lf 3422871587) (lf 3422871587)) (lf 855787295844221098) (lf 51132995510293)) (node (node (lf 9961593105864873607174) (lf 17114718383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786647049) (lf 17046757502) (lf 26940786647049) (lf 26940786647049)) (lf 5033730115) (lf 52233044189211)) (node (node (lf 7822122132367603810436) (lf 8523726910) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 14967070879)) (node (node (lf 120409073901723) (lf 3227941) (lf 120409073901723) (lf 120409073901723)) (lf 103916265447573) (lf 15906480331) (lf 128108474425509))) (node (node (node (lf 1351813) (lf 1062978719843958954) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 14228168788) (lf 29139809902627) (lf 29139809902627)) (lf 4094074909) (lf 990909030104334484)) (node (node (lf 1187977) (lf 17248919785) (lf 1187977) (lf 1187977)) (node (lf 101716705222793) (lf 14630920282) (lf 101716705222793) (lf 101716705222793)) (lf 1613893) (lf 120410684874907)) (node (node (lf 14429708439) (lf 17249067257) (lf 14429708439) (lf 14429708439)) (node (lf 12819243183) (lf 128656283091016) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 17248805085)) (node (node (lf 10537361557) (lf 3277107) (lf 10537361557) (lf 10537361557)) (lf 12819161239) (lf 7449731143) (lf 60480052543558))) (node (node (node (lf 110512261243017) (lf 15906726061) (lf 110512261243017) (lf 110512261243017)) (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 122609976631447)) (node (node (lf 10403094675) (lf 679987) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 109961363914776) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 12839492372788972978204)) (node (node (lf 101715631349911) (lf 3178761) (lf 101715631349911) (lf 101715631349911)) (node (lf 797232803100295312) (lf 136353804124246) (lf 797232803100295312) (lf 797232803100295312)) (lf 50033081278531) (lf 1859683)) (node (node (lf 4228112411) (lf 3195211) (lf 4228112411) (lf 4228112411)) (lf 8120639513) (lf 114912858317001) (lf 1071984270166769830))) (node (node (node (lf 1679505) (lf 61030076833871) (lf 1679505) (lf 1679505)) (node (lf 96218610196643) (lf 14228185172) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 119311441666201)) (node (node (lf 46732801155093) (lf 2072701) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 56630687899719) (lf 139103053717709)) (node (node (lf 1269787) (lf 3195157) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 138553901154406) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 15504007331)) (node (node (lf 8191210140627843104918) (lf 3178861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 6107586627) (lf 136904835899561)))) (node (node (node (node (lf 1597575) (lf 495454789460115498) (lf 1597575) (lf 1597575)) (node (lf 3615787041520735256611) (lf 1187973) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855786745484361882) (lf 414377900465750036)) (node (node (lf 1302663) (lf 140203773485263) (lf 1302663) (lf 1302663)) (node (lf 252227970163589128) (lf 11275477032) (lf 252227970163589128) (lf 252227970163589128)) (lf 5570617411) (lf 423388948615282762)) (node (node (lf 47830433718291) (lf 141304358887647) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (lf 8486466157489704943750) (lf 17114587343)) (node (node (lf 981886983952629915) (lf 3309863) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163571348) (lf 14832738501) (lf 130307766132901))) (node (node (node (lf 188423) (lf 59930565189709) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 14630821978) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 52232641470487)) (node (node (lf 1204243) (lf 15906513073) (lf 1204243) (lf 1204243)) (node (lf 8560081976655523119240) (lf 15436226662) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 999920078253801626)) (node (node (lf 13745439023113) (lf 2105597) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452267) (lf 117661971955796) (lf 16040452267) (lf 16040452267)) (lf 119311039013061) (lf 17248805073)) (node (node (lf 12684894365) (lf 3309885) (lf 12684894365) (lf 12684894365)) (lf 101167016493206) (lf 14027448519) (lf 60480052314150))) (node (node (node (lf 237585) (lf 139104127639757) (lf 237585) (lf 237585)) (node (lf 125906229502117) (lf 1187975) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 999917878962176150)) (node (node (lf 12013723795) (lf 1728691) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 16980353243)) (node (node (lf 88520954912905) (lf 3195149) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187603) (lf 126458467762266) (lf 3557187603) (lf 3557187603)) (lf 12175328513094859710530) (lf 6778806307)) (node (node (lf 6375858207) (lf 3211601) (lf 6375858207) (lf 6375858207)) (lf 16711622837) (lf 14027432137) (lf 128108608659657))) (node (node (node (lf 1417373) (lf 69826438291535) (lf 1417373) (lf 1417373)) (node (lf 127005338443943) (lf 14630838362) (lf 127005338443943) (lf 127005338443943)) (lf 4228358201) (lf 14564368537)) (node (node (lf 83418980840616371454885892) (lf 8389361724) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 52232909938767)) (node (node (lf 10404224882845128286226) (lf 3227927) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 139653681234026) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 1876069)) (node (node (lf 10625473221738958618640) (lf 3342701) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279256166205571098) (lf 14295916739) (lf 15638012073))))) (node (node (node (node (node (lf 286725) (lf 61030211084363) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 3342703) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399648923) (lf 14698569923)) (node (node (lf 385041) (lf 17114718443) (lf 385041) (lf 385041)) (node (lf 15503581351) (lf 15704342535) (lf 15503581351) (lf 15503581351)) (lf 34088887451696) (lf 14564270233)) (node (node (lf 117108525670547) (lf 140754468831420) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 117659824472116) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 69825364418639)) (node (node (lf 102815008792731) (lf 3277083) (lf 102815008792731) (lf 102815008792731)) (lf 252230719546621972) (lf 7315529805) (lf 59380406698052))) (node (node (node (lf 1089541) (lf 131407411962059) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 12080021509) (lf 11476983971) (lf 11476983971)) (lf 8389107771) (lf 121510599237781)) (node (node (lf 1695919) (lf 16040960233) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 13422362641) (lf 97318121824393) (lf 97318121824393)) (lf 15235326147) (lf 122610379350219)) (node (node (lf 118207768879251) (lf 140754603065534) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 360328107062231048) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3309867) (lf 2214830101) (lf 2214830101)) (lf 12416606375) (lf 5436465223) (lf 1044961022799544484))) (node (node (node (lf 1368199) (lf 68726792429613) (lf 1368199) (lf 1368199)) (node (lf 88255274414894044026257412) (lf 15704342533) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021045) (lf 47834259308566)) (node (node (lf 1812127763) (lf 1153052362330144944) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 16912449553) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 68725718605909)) (node (node (lf 252219172996694036) (lf 3219847) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 17248755873)) (node (node (lf 8117414157133615939732) (lf 3227973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825639449) (lf 16040714443) (lf 128108608413863))) (node (node (node (lf 630789) (lf 16980484301) (lf 630789) (lf 630789)) (node (lf 8412526040113757855876) (lf 12080021511) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 119311441764553)) (node (node (lf 1220629) (lf 136904835801273) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 139648178307096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 139103053766861)) (node (node (lf 101715631349897) (lf 3162383) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (lf 129206375243971) (lf 7181459491)) (node (node (lf 14966595743) (lf 3277149) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 5839167571) (lf 136904835915977)))) (node (node (node (node (lf 548899) (lf 59930564976683) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 57349) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 51132995625029)) (node (node (lf 385055) (lf 16040911055) (lf 385055) (lf 385055)) (node (lf 31338833174565) (lf 16912449543) (lf 31338833174565) (lf 31338833174565)) (lf 32989107322912) (lf 1794139)) (node (node (lf 117110136316053) (lf 2089087) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 128654940913716) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 14967070935)) (node (node (lf 120409073885339) (lf 3326241) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995749) (lf 14027432139) (lf 59380406452260))) (node (node (node (lf 565253) (lf 1071986469458690250) (lf 565253) (lf 565253)) (node (lf 15235113123) (lf 13422362629) (lf 15235113123) (lf 15235113123)) (lf 68723570860077) (lf 8117540287063797563540)) (node (node (lf 270353) (lf 16040927441) (lf 270353) (lf 270353)) (node (lf 97318121808009) (lf 14362001425) (lf 97318121808009) (lf 97318121808009)) (lf 14161633475) (lf 122610245066955)) (node (node (lf 10671546515) (lf 17249067261) (lf 10671546515) (lf 10671546515)) (node (lf 7449600047) (lf 119860189937736) (lf 7449600047) (lf 7449600047)) (lf 114912455614661) (lf 9371950412022486253726)) (node (node (lf 6241624093) (lf 3162419) (lf 6241624093) (lf 6241624093)) (lf 12416508055) (lf 6375989323) (lf 61029808365639))) (node (node (node (lf 79790579942186610048679940) (lf 15906726117) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 16912449541) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 119311441748167)) (node (node (lf 5570256915) (lf 1153051262549885104) (lf 5570256915) (lf 5570256915)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 68725718556749)) (node (node (lf 88520954929301) (lf 3293443) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702701) (lf 125358687682646) (lf 11879702701) (lf 11879702701)) (lf 8560262142083443753096) (lf 1153043565163184288)) (node (node (lf 4228128799) (lf 3227975) (lf 4228128799) (lf 4228128799)) (lf 66524279119897) (lf 8781650092566125297862) (lf 1071984270166999238))) (node (node (node (lf 9887797121271134814212) (lf 9298226494919463764140) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 12819325087) (lf 16711885015)) (node (node (lf 46732801122323) (lf 136904768684216) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703019) (lf 116559507521576) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 14832803997)) (node (node (lf 7969822186296669536392) (lf 3293455) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466531) (lf 139653278580836) (lf 1466531) (lf 1466531)) (lf 129207314800843) (lf 15369789603)) (node (node (lf 12819095703) (lf 3277151) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 6107619411) (lf 15638241481)))) (node (node (node (node (lf 1597573) (lf 495455339820105770) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 139269) (lf 6644097059) (lf 6644097059)) (lf 855787295844221082) (lf 50583239802948)) (node (node (lf 1302673) (lf 140203773485287) (lf 1302673) (lf 1302673)) (node (lf 2066251531580122365960) (lf 10200743953) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570601027) (lf 51133398278219)) (node (node (lf 7822230220957683957892) (lf 8523595838) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 109963645616186) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 14967038159)) (node (node (lf 120409073868947) (lf 3309861) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 14027432133) (lf 130307497681093))) (node (node (node (lf 1613957) (lf 1071985919098699946) (lf 1613957) (lf 1613957)) (node (lf 55528088969251) (lf 14362001413) (lf 55528088969251) (lf 55528088969251)) (lf 8389107765) (lf 990910679573102740)) (node (node (lf 1319057) (lf 15906709713) (lf 1319057) (lf 1319057)) (node (lf 128105521225897) (lf 15301640209) (lf 128105521225897) (lf 128105521225897)) (lf 46734143692867) (lf 999920078253867210)) (node (node (lf 7895918115861830975622) (lf 2105599) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (lf 114912455614601) (lf 14967054545)) (node (node (lf 12684861595) (lf 3309875) (lf 12684861595) (lf 12684861595)) (lf 855785096216887446) (lf 7449862223) (lf 60480052543526))) (node (node (node (lf 6198790635083801870468) (lf 139104127639781) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517413531813) (lf 139271) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429847708) (lf 118211661586583)) (node (node (lf 12013707411) (lf 6577340466) (lf 12013707411) (lf 12013707411)) (node (lf 102815948431523) (lf 116558433779736) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 12839492372788570325020)) (node (node (lf 119307817394327) (lf 3211529) (lf 119307817394327) (lf 119307817394327)) (node (lf 1466419) (lf 138552827412566) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 6913040483)) (node (node (lf 6375596059) (lf 3293515) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 14027448521) (lf 1071983720075411622))) (node (node (node (lf 1286277) (lf 61030076833839) (lf 1286277) (lf 1286277)) (node (lf 11342766243) (lf 14362001415) (lf 11342766243) (lf 11342766243)) (lf 17114325167) (lf 136903762043033)) (node (node (lf 46732801187861) (lf 68726792364093) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 56630151012419) (lf 139103053717661)) (node (node (lf 50031738724379) (lf 3227925) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 15772442819)) (node (node (lf 1318945) (lf 3195245) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 6107586579) (lf 128108474212521)))) (node (node (node (node (lf 1335443) (lf 131407546245347) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 10200743941) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 50583239688212)) (node (node (lf 1433735) (lf 140203773485231) (lf 1433735) (lf 1433735)) (node (lf 252227970163572744) (lf 12080021521) (lf 252227970163572744) (lf 252227970163572744)) (lf 3615931174303144902723) (lf 423388948615282714)) (node (node (lf 47830836387863) (lf 141304358887615) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 17114587295)) (node (node (lf 1286173) (lf 3162411) (lf 1286173) (lf 1286173)) (lf 828761849185206420) (lf 15906480325) (lf 128108474179749))) (node (node (node (lf 319495) (lf 59930565189677) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 15301640197) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 47834326425623)) (node (node (lf 1543675923) (lf 17248886993) (lf 1543675923) (lf 1543675923)) (node (lf 8560118005452542083208) (lf 15704342545) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 990912328639266970)) (node (node (lf 31337759301653) (lf 2105593) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 14832836817)) (node (node (lf 14832378013) (lf 3309887) (lf 14832378013) (lf 14832378013)) (lf 104465954029718) (lf 14966989007) (lf 495452590436827174))) (node (node (node (lf 368657) (lf 139104127639725) (lf 368657) (lf 368657)) (node (lf 6641602578041397330052) (lf 10200743943) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 972895731106496662)) (node (node (lf 14161207443) (lf 15168323762) (lf 14161207443) (lf 14161207443)) (node (lf 129204361715875) (lf 126454038577176) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 14832853149)) (node (node (lf 101715631349909) (lf 3244301) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840803) (lf 128657491050586) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 7181492323)) (node (node (lf 3468267126628559306774) (lf 3342673) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12416524441) (lf 14027432137) (lf 128108608659625))) (node (node (node (lf 1679517) (lf 69826438291503) (lf 1679517) (lf 1679517)) (node (lf 15503532199) (lf 15301640199) (lf 15503532199) (lf 15503532199)) (lf 4228358193) (lf 136903762026697)) (node (node (lf 86321931657363) (lf 68726725247036) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3277079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (lf 6241755211) (lf 59930162520133)) (node (node (lf 88521357631641) (lf 3162479) (lf 88521357631641) (lf 88521357631641)) (lf 270248416591036442) (lf 14295916691) (lf 136904835670185))))) (node (node (node (node (node (lf 286727) (lf 61030211084331) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 3252619) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 14698569875)) (node (node (lf 647185) (lf 16040943823) (lf 647185) (lf 647185)) (node (lf 8486285992611741450374) (lf 15704580202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34088887451680) (lf 16711884953)) (node (node (lf 117110136283283) (lf 140754468700348) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 69825364418591)) (node (node (lf 120407194837147) (lf 3178785) (lf 120407194837147) (lf 120407194837147)) (lf 270245118056103956) (lf 6241755205) (lf 59380406698020))) (node (node (node (lf 73733) (lf 131407411962027) (lf 73733) (lf 73733)) (node (lf 12013854883) (lf 12080685108) (lf 12013854883) (lf 12013854883)) (lf 33539064504365) (lf 119311307415701)) (node (node (lf 927837191354318982) (lf 17248936173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 13422960712) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 122610379350171)) (node (node (lf 10671562903) (lf 140754602934462) (lf 10671562903) (lf 10671562903)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 40136872591368) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3178801) (lf 6241394717) (lf 6241394717)) (lf 12416606359) (lf 6376005711) (lf 1062975421309026468))) (node (node (node (lf 1630343) (lf 13429720636300764741676) (lf 1630343) (lf 1630343)) (node (lf 88255274414894044227608580) (lf 15704563818) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 139100906021037) (lf 51682885550102)) (node (node (lf 3422740499) (lf 1071986469257216176) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 16912621692) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 51133398294557)) (node (node (lf 252215324504653832) (lf 3227907) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 3288719401) (lf 138552693194836) (lf 3288719401) (lf 3288719401)) (lf 8560226109437932765320) (lf 1153043565163249872)) (node (node (lf 1302559) (lf 3342661) (lf 1302559) (lf 1302559)) (lf 8120639541) (lf 14966972615) (lf 131407143526599))) (node (node (node (lf 368669) (lf 16980484269) (lf 368669) (lf 368669)) (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 136903762043093)) (node (node (lf 29138736029715) (lf 140754200363224) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064430763) (lf 98967321215016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412670172896167501956) (lf 139103053766813)) (node (node (lf 6789122479188201341064) (lf 3211535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12148170915) (lf 128658162139236) (lf 12148170915) (lf 12148170915)) (lf 129207314784459) (lf 15504023779)) (node (node (lf 10671579287) (lf 3342685) (lf 10671579287) (lf 10671579287)) (lf 136901614280857) (lf 6107603027) (lf 136904835915945)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030076801099) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 1105925) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 51132995624981)) (node (node (lf 647199) (lf 16040911023) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 16912539772) (lf 22542605918217) (lf 22542605918217)) (lf 1597507) (lf 52233044189267)) (node (node (lf 117110136348821) (lf 69826438225983) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 136351522422836) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 14967070927)) (node (node (lf 102815008776339) (lf 3178789) (lf 102815008776339) (lf 102815008776339)) (lf 103915996995733) (lf 13758980293) (lf 130307766132963))) (node (node (node (lf 1122437) (lf 1071986469458690218) (lf 1122437) (lf 1122437)) (node (lf 8338730055520019054755) (lf 13422862408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 990910679573217428)) (node (node (lf 401425) (lf 16040927409) (lf 401425) (lf 401425)) (node (lf 128104984289445) (lf 14362484822) (lf 128104984289445) (lf 128104984289445)) (lf 15235375299) (lf 122610245066907)) (node (node (lf 118208171532435) (lf 17249067261) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 125357748158536) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 14967087321)) (node (node (lf 3394471143134332141588) (lf 3195187) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 12819259559) (lf 7449731147) (lf 56631493189671))) (node (node (node (lf 79791760533807327459983364) (lf 16980484331) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 122610110881943)) (node (node (lf 3025491222364862709779) (lf 811091) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 10994736881380318609451) (lf 98966247473176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907571876035) (lf 68725718556701)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702697) (lf 126458199326806) (lf 11879702697) (lf 11879702697)) (lf 1663051) (lf 1153043564894748832)) (node (node (lf 6375612447) (lf 3342663) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 1712209) (lf 1071984270166999206))) (node (node (node (lf 1286289) (lf 1957999) (lf 1286289) (lf 1286289)) (node (lf 10846892702916925472774) (lf 13422878792) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325179) (lf 14564384921)) (node (node (lf 29139004497941) (lf 1153058409375531192) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 16980353229)) (node (node (lf 7969822190145161576584) (lf 3326223) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1466515) (lf 128658296356966) (lf 1466515) (lf 1466515)) (lf 129207314768067) (lf 15772475619)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (lf 34638710399027) (lf 5839151171) (lf 15638241449)))) (node (node (node (node (lf 1204359) (lf 495455339819909162) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 1187845) (lf 3422904355) (lf 3422904355)) (lf 855787295844155546) (lf 50583239802900)) (node (node (lf 1433745) (lf 131407411994831) (lf 1433745) (lf 1433745)) (node (lf 252227970163589156) (lf 10201735192) (lf 252227970163589156) (lf 252227970163589156)) (lf 6644342851) (lf 51133398278171)) (node (node (lf 7822230220957885309060) (lf 69826371108926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8707709976289488486564) (lf 116560715481146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 17114587351)) (node (node (lf 837756402579759250) (lf 3211559) (lf 837756402579759250) (lf 837756402579759250)) (lf 6936804533563976614036) (lf 14832771277) (lf 125909316706469))) (node (node (node (lf 1105927) (lf 1941613) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 14362386518) (lf 55528894275619) (lf 55528894275619)) (lf 8389107757) (lf 1761367)) (node (node (lf 1450129) (lf 17248919761) (lf 1450129) (lf 1450129)) (node (lf 6789194545579406164104) (lf 15302008932) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 8191345281055680184474)) (node (node (lf 1253401) (lf 17249050873) (lf 1253401) (lf 1253401)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (lf 128107668906183) (lf 17248805081)) (node (node (lf 14832345243) (lf 3326259) (lf 14832345243) (lf 14832345243)) (lf 104465954128038) (lf 4058707078566841499718) (lf 495452590436827174))) (node (node (node (lf 7379382255801213173892) (lf 130307900350669) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692598437) (lf 1187847) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022027194524) (lf 122609976533143)) (node (node (lf 14161191059) (lf 1859795) (lf 14161191059) (lf 14161191059)) (node (lf 129204227498147) (lf 117657945423896) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 14832853205)) (node (node (lf 101715094462601) (lf 3227913) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959857203) (lf 139652339056726) (lf 3959857203) (lf 3959857203)) (lf 58829979607107) (lf 7181475939)) (node (node (lf 4228112407) (lf 3342667) (lf 4228112407) (lf 4228112407)) (lf 12416622761) (lf 14027448521) (lf 15638257893))) (node (node (node (lf 1417349) (lf 69826438324303) (lf 1417349) (lf 1417349)) (node (lf 127004935774371) (lf 14362402902) (lf 127004935774371) (lf 127004935774371)) (lf 17114325151) (lf 14564368585)) (node (node (lf 83417800140907063963435012) (lf 8389492828) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094042157) (lf 128654135607336) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 9298154428528259072156)) (node (node (lf 50031738740763) (lf 3277077) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579237) (lf 136355146301546) (lf 31339638579237) (lf 31339638579237)) (lf 1053962173263995074) (lf 15772442787)) (node (node (lf 2214846489) (lf 3244397) (lf 2214846489) (lf 2214846489)) (lf 279256166205636650) (lf 14430150867) (lf 16712016073)))) (node (node (node (node (lf 1597587) (lf 131407546245291) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 10201636888) (lf 11476967587) (lf 11476967587)) (lf 4094124085) (lf 119311307530437)) (node (node (lf 1695879) (lf 140203773452495) (lf 1695879) (lf 1695879)) (node (lf 97318121824421) (lf 12080783412) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 414381199000682522)) (node (node (lf 10256524826167014998022) (lf 141304358756543) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 122610245099727)) (node (node (lf 1946378261) (lf 3195179) (lf 1946378261) (lf 1946378261)) (lf 846776247694688404) (lf 15906611405) (lf 130307497435301))) (node (node (node (lf 581639) (lf 68726792478797) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 15301910628) (lf 55528894341157) (lf 55528894341157)) (lf 95509714816837451367415836) (lf 52232641372183)) (node (node (lf 1812111379) (lf 17248886961) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123400) (lf 15704662122) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412161093) (lf 999919527894007962)) (node (node (lf 18143619768329) (lf 3162371) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 125358553464916) (lf 16040452263) (lf 16040452263)) (lf 128107668906181) (lf 17248788697)) (node (node (lf 12684861589) (lf 3350935) (lf 12684861589) (lf 12684861589)) (lf 104465551376534) (lf 16040730831) (lf 128108608643271))) (node (node (node (lf 630801) (lf 16980484325) (lf 630801) (lf 630801)) (node (lf 8412490009117514285188) (lf 10201653272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341883) (lf 999917878962077846)) (node (node (lf 12013756563) (lf 2039929) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 128653061865496) (lf 129205167055019) (lf 129205167055019)) (lf 7822338331541218279556) (lf 121510733455565)) (node (node (lf 119307817394325) (lf 3260685) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840787) (lf 136354072559706) (lf 3959840787) (lf 3959840787)) (lf 120410416455883) (lf 6913024067)) (node (node (lf 10805829787) (lf 3178845) (lf 10805829787) (lf 10805829787)) (lf 16711622825) (lf 1712333) (lf 16712016103))) (node (node (node (lf 1679533) (lf 13503516619794991923246) (lf 1679533) (lf 1679533)) (node (lf 11745419427) (lf 15301927012) (lf 11745419427) (lf 11745419427)) (lf 4228358177) (lf 119311307448473)) (node (node (lf 99516071190675) (lf 68726725247036) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 98531217821735768159698950) (lf 52232909938719)) (node (node (lf 10404369013426501156891) (lf 3162395) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661720085) (lf 139654620758136) (lf 33538661720085) (lf 33538661720085)) (lf 7315497035) (lf 59930162520101)) (node (node (lf 10805829789) (lf 3211631) (lf 10805829789) (lf 10805829789)) (lf 279255615845777434) (lf 14698602707) (lf 9150634525732254580904))))) (node (node (node (node (node (lf 286739) (lf 59930565173323) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 3187075) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 8043744303020015894674)) (node (node (lf 253959) (lf 16040943791) (lf 253959) (lf 253959)) (node (lf 1384489) (lf 16643981319) (lf 1384489) (lf 1384489)) (lf 34088887386144) (lf 136903761928345)) (node (node (lf 99516339658901) (lf 139104060407996) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 125356405981236) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 12913148743045081579550)) (node (node (lf 102814874558611) (lf 3211553) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524872212) (lf 7315497029) (lf 55531914428452))) (node (node (node (lf 172037) (lf 131407411765419) (lf 172037) (lf 172037)) (node (lf 15235080355) (lf 12482723845) (lf 15235080355) (lf 15235080355)) (lf 33539064504349) (lf 121510330671253)) (node (node (lf 1187857) (lf 16040960209) (lf 1187857) (lf 1187857)) (node (lf 128105521160359) (lf 14227767313) (lf 128105521160359) (lf 128105521160359)) (lf 14161600707) (lf 121510733439131)) (node (node (lf 118208171548823) (lf 1153061708313116862) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 116561655005256) (lf 4228243495) (lf 4228243495)) (lf 43985364631560) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3211569) (lf 4093878293) (lf 4093878293)) (lf 12819308711) (lf 7449747535) (lf 1062977070777794724))) (node (node (node (lf 1122313) (lf 13429788191944845393964) (lf 1122313) (lf 1122313)) (node (lf 95119098552483) (lf 16643981317) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 423386199232135190)) (node (node (lf 5570224147) (lf 1153052362329948336) (lf 5570224147) (lf 5570224147)) (node (lf 58827831861283) (lf 17046683665) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 68725718605901)) (node (node (lf 252219172996694024) (lf 3252619) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 3288703017) (lf 139652204838996) (lf 3288703017) (lf 3288703017)) (lf 8560262138234951729288) (lf 999920078052524192)) (node (node (lf 2214846491) (lf 3162439) (lf 2214846491) (lf 2214846491)) (lf 31339638497305) (lf 16040714439) (lf 127008828350631))) (node (node (node (lf 630813) (lf 139104127590605) (lf 630813) (lf 630813)) (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 11732696719070832476190) (lf 119311441764505)) (node (node (lf 46730922074131) (lf 140754200363192) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944578930204834) (lf 102265856147496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 14832804045)) (node (node (lf 7969714099905612644488) (lf 3244303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12148170899) (lf 136354743648356) (lf 12148170899) (lf 12148170899)) (lf 120410416439491) (lf 15772459235)) (node (node (lf 12819095707) (lf 3162463) (lf 12819095707) (lf 12819095707)) (lf 136901614182553) (lf 5704933443) (lf 128108608430249)))) (node (node (node (node (lf 1204357) (lf 61030076801067) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 1089543) (lf 2886000675) (lf 2886000675)) (lf 7010609527555859234970) (lf 46734814781461)) (node (node (lf 647215) (lf 17114718415) (lf 647215) (lf 647215)) (node (lf 26940786663433) (lf 17046683655) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 52233044189259)) (node (node (lf 6641530511650192507012) (lf 8523726942) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 17114587355)) (node (node (lf 120407194820755) (lf 3195173) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447589) (lf 14832738507) (lf 128108474425541))) (node (node (node (lf 1220741) (lf 1071986469458493610) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 14227767301) (lf 1351717) (lf 1351717)) (lf 4094074925) (lf 972894631594852500)) (node (node (lf 663569) (lf 17248936145) (lf 663569) (lf 663569)) (node (lf 128105521160357) (lf 14630469649) (lf 128105521160357) (lf 128105521160357)) (lf 8338874188302428700867) (lf 122610245001371)) (node (node (lf 14429642899) (lf 17249067257) (lf 14429642899) (lf 14429642899)) (node (lf 11879702695) (lf 126457259802696) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 14967087313)) (node (node (lf 10805813403) (lf 3227955) (lf 10805813403) (lf 10805813403)) (lf 12819259543) (lf 6375989319) (lf 61029808136231))) (node (node (node (lf 79791760605864921497911300) (lf 15906726093) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 17046683653) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 122609976631495)) (node (node (lf 10134659219) (lf 811059) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 12839352759550854397980)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879686313) (lf 128657222615126) (lf 11879686313) (lf 11879686313)) (lf 58829979623499) (lf 1153042465383121056)) (node (node (lf 2080595991) (lf 3162443) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 1513254010252525584) (lf 1044962122311188646))) (node (node (node (lf 1417361) (lf 69826438324327) (lf 1417361) (lf 1417361)) (node (lf 10847144907794593103878) (lf 14227767303) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200551866543) (lf 136903762043081)) (node (node (lf 46731190542357) (lf 1153058409375531192) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009387) (lf 119858042454056) (lf 4094009387) (lf 4094009387)) (lf 56630151028807) (lf 16980353181)) (node (node (lf 7969822190145161560200) (lf 3178773) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 15504007363)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 5839151123) (lf 136904835899593)))) (node (node (node (node (lf 1335431) (lf 486447590205374506) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 1089553) (lf 6644129827) (lf 6644129827)) (lf 846779546229620890) (lf 46734747664404)) (node (node (lf 1695889) (lf 131407411994799) (lf 1695889) (lf 1695889)) (node (lf 252224121671548936) (lf 11274616849) (lf 252224121671548936) (lf 252224121671548936)) (lf 5033746499) (lf 52232909905947)) (node (node (lf 1237015) (lf 69826371108926) (lf 1237015) (lf 1237015)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (lf 8486466157489772093574) (lf 14967038111)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163571364) (lf 15906513101) (lf 130307766132933))) (node (node (node (lf 73735) (lf 68726792478821) (lf 73735) (lf 73735)) (node (lf 29140078370853) (lf 14630469637) (lf 29140078370853) (lf 29140078370853)) (lf 8389107741) (lf 52232641470535)) (node (node (lf 1712273) (lf 17248919729) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123428) (lf 15435874321) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 999920078253867162)) (node (node (lf 18143619768341) (lf 17249050873) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226795) (lf 139651399532616) (lf 12819226795) (lf 12819226795)) (lf 119310502125705) (lf 14967054497)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (lf 104465954128022) (lf 14027448523) (lf 56631426072614))) (node (node (node (lf 7379454313395251101828) (lf 130307900350637) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229469349) (lf 1105937) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 999917878962176198)) (node (node (lf 10403111059) (lf 1859763) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 119856968712216) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 14832853197)) (node (node (lf 119309428007063) (lf 3178765) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187619) (lf 125358956118106) (lf 3557187619) (lf 3557187619)) (lf 12175256455500821782594) (lf 6778806339)) (node (node (lf 6375596055) (lf 3178833) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 1712335) (lf 136904835916005))) (node (node (node (lf 1679493) (lf 69826438324271) (lf 1679493) (lf 1679493)) (node (lf 11745435815) (lf 14630469639) (lf 11745435815) (lf 11745435815)) (lf 1144019321196232862) (lf 16711885013)) (node (node (lf 83418980732527781374738436) (lf 8389492796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 1826911)) (node (node (lf 50031738707987) (lf 3162391) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 138554169589866) (lf 33538661834789) (lf 33538661834789)) (lf 1679437) (lf 8634112179769926238370)) (node (node (lf 2214830105) (lf 3309933) (lf 2214830105) (lf 2214830105)) (lf 279256166205636634) (lf 14698586323) (lf 16712016041)))) (node (node (node (node (lf 1597603) (lf 130307900334251) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 11274616837) (lf 12013838499) (lf 12013838499)) (lf 4094124077) (lf 119311307530389)) (node (node (lf 1433759) (lf 140203773452463) (lf 1433759) (lf 1433759)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 423388398255423514)) (node (node (lf 10256777031044682629126) (lf 140203773386943) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 140202699612375)) (node (node (lf 4093878299) (lf 3244331) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 1062977070778040516))) (node (node (node (lf 1122439) (lf 68726792478765) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 15435874309) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 51682885648454)) (node (node (lf 3422724115) (lf 15638077617) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034107016) (lf 16643981329) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505183301) (lf 1810525)) (node (node (lf 31337759301641) (lf 3187075) (lf 31337759301641) (lf 31337759301641)) (node (lf 16040583343) (lf 126458065109076) (lf 16040583343) (lf 16040583343)) (lf 128107668971721) (lf 17248788689)) (node (node (lf 14832345237) (lf 3178821) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 13893198023) (lf 128108608643239))) (node (node (node (lf 237573) (lf 15906676941) (lf 237573) (lf 237573)) (node (lf 8412526037914533249156) (lf 11274616839) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341871) (lf 999917328870719638)) (node (node (lf 14161240211) (lf 141303956185305) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022243) (lf 136349643374616) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 139103053766869)) (node (node (lf 101715094446217) (lf 3293453) (lf 101715094446217) (lf 101715094446217)) (node (lf 11289668610479358230546) (lf 138553095848026) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206509478091) (lf 6913024035)) (node (node (lf 10805829783) (lf 3195229) (lf 10805829783) (lf 10805829783)) (lf 16711622809) (lf 1712329) (lf 15638257865))) (node (node (node (lf 918828892453732484) (lf 13503584176538449985582) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338427555) (lf 15435874311) (lf 127005338427555) (lf 127005338427555)) (lf 4228259873) (lf 136903762026649)) (node (node (lf 117108257235091) (lf 139104127525053) (lf 117108257235091) (lf 117108257235091)) (node (lf 3984766962290204688420) (lf 109963242962996) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 10404369013426366930962) (lf 3195163) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 270246767524986916) (lf 139654889193596) (lf 270246767524986916) (lf 270246767524986916)) (lf 5436448837) (lf 55531981545509)) (node (node (lf 10805829785) (lf 3285391) (lf 10805829785) (lf 10805829785)) (lf 105016045559979) (lf 14430134467) (lf 1925227))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c5f04bd797ae28fa000cc8b148e0f440004bd7994628ea291c2570fda1e82000c523022e00045eb8a4e985f2194224890297af00a4013802518d2052451781f3185e30fc5118383070e307c1a988cf083610cc5138a4b125a2f5a617ca15141a11d42368473144e029438c8933124216f43a586bf0dd23174525463989e21ec2000c029004e00041c18387183e0d4c467841b0866289c525893917ad00062918c69145e045c5118361000228fc61f845712261bec51b85f711b61d443b28c2f147500062918c69145e288c1b0811b022e30dc4b28943135a000461f8457122618e437d88d3146e1d442fb88da987f0d8461f400194460d840018001119e0d7c617845d1476244c48886fb10de28dc52185f718771d9c46d4523822e322c5238a330a460f2c0148027004a0e1c1c1814908fa30ea621c2570fda25de3b3884b0f41148e6458a4707a228cc08b8027004a148c4bb8a4f029207cc64e49778a46322c52383d114460d8451981170056009c0128001141605240f981c9023e25e44a38967186e28fc6218a2f0c36320c30b8c0f0d7e19a42f08a3714561c2c65845238a4624cc52745239916291c1e88a2306c228cc08b8063142600ac01380250002282c0a481c9023e25dc4bc893f128e275c4b38c37147e310c5178c830c2e19a439a85e11456197c27385230b9e311e2d28c84988717d4621866108ae19641de8713188d30de1b08c3708ae30fe1de83b704ca0f5461f4c9d988228bc38a802b004e00946598c9c93cf281c4f34cb38cd2185c30d8a2b0bc21afc658c65f0e96139c2e6852297132e2446d496d93de253e048894f12d932766208cb2991732c408b8c8b1276327265dc42907ed322e658893b191619dc64c4bd7942a00ac014802317ae240c48281b5106a167403f878910d228ea645cc8b190e288c014802511d20f7450f829b0052009c24083869973235c4164cb783261af2640c5fd190132c6519866b196132d646886169963045c519893b196232ce6418a2e996317d432d84e7005600942928c7d145532be24e8512995b21e44874c838056009c6414cab8dee244a654c443120d329e42f807e994b212c4624c47942a283401182830502311c0524ca3805600a46144ca189b21e7a63fc86318fd32761df83c3079a288c50f8c0b193a239a64fc7530f613276132827b0ff61fc451f8a2b147613c464dc7530f6d32666348a2e992f09ec3e64c9586d211b42094c938b8e2322648c727113a2482647c5070f95323619d80a49917009c0128148991319ac643c3d911d132162d3890e9907185c60785e1146e3206385865898ff219403f4c7d8fea239263dc49d0c511eee43787ba98f31354314497d940e25f263bc9130b66244263ac715124931ce1b1841298e302440bd896518df28244bf4c6d8c7e16c44874c6b8886104a634c02b004e31825ebca1500462f5a633c5d7118d319638c8bce98c7136c03f4c618bc6185a62fc36107b20eda62ec42311f1316e38e856b0d7931661b4841298af133c3144c5590d201fa629c88912453146286865e989f19944744c4d87b23122607c02b004e303a625c66b189324ec4744c4797121c5c32c4c458bea196a621c5f51226198437b8658988317d433087150cb130fe61f8a1e9877234461d4c3f8052009414b4c3d8e42197a61bca131416244c48885b3186d30ee01580270c2e28bc2fa86610cb21bdc38a8913149d30e62fb8c3887670d841ea83b298731b5435b4c3790f6024261ac66b180930ce444892098630d841ea83b8985f00ac0148786985b1c7c32f4c2b89de1ec2614c7530f0d2f5e482841712061bbc2ce8bd6984f0db41b58020984b28144cb4c23883a0fd2610c7df11121f4260fc355183b00a40138382981b141c6064c1b89b2152a60cc8531205305e27b863f0b661ec260ac5070f9d272e50289ca98271d6c4694c118bd61be427b863e981f179430b4c0d8bea198c32d4c03805600946014c0b86c20f641dc4c098cd6301e3ee8c0592762392601c5250b4614a2600c4f70eb621c43d84bff930626864ff89a097fb0d54214837e97f713043c34bf98ea61e125fbc9310d0a23a25fac5e511a52f562c78bd497e717d4332865897e30c641644bef8f461e842cd886100fd2fb63d187a10b3613725f1c5c717c52fae16f883297d322044194be78c2e1e1c071822f07392f963aa883710212f8e19f80a497c324bc4904bdf8ee200825eec56d05be00825edc75510312f662c88bd7860e01fa5eac5911201100e46c84030d6d2f4e495892497a31dac46d4bcf92562f364478920971f2e3c0064bcb81c618525e4c22f0f492f1e238872912512f1649589229787064c35b4bc189761e0a5dfc4c10c252ef63b688da9777003411e8b9a97731b8c03f4bb7888e21625dac36f06e200825d9c82d10660c4c2c8807e976324ac4814baf909a241a5d6c92b1201256603581f912b228244c34bab92ca2ea6035894312b12e9e49f80eb174b24f40064ba38ee615b44184ba18ee61dd40104b9f81e62e760068b9b80d624f450389569733258c50389d690b3216c42c807e972f15ac39186b2972b235c5c14b93886623da5c8c5070cad2e3e0488941141225925c6c96501212e2e251849f10552e262ff860100412e1e13a87ce970b04a432d4b8384f61f3a5c0c10b0735) (ReplayFast.packedGroup 6 0x2506117823b153a18d46998a9507a608cc3aa8a55142a029c0498a5908862a846988675154a01241b0839b01c604140a48145026607245cd84e909da00344a083b9128609944b28299068a02425cdc0490a4a149c2bf8b9a9a3f106c1538a9904762a741c48be71a562b0455e87550d7e347c2218aa11a62348c6a54d338216330a691c6bf04762a7411784b10b0a348c071810b17362a52698c5ef1a11348e1cd88d90c61347e55e8d4515892e6e1e982330472295450a80a70cea2a9402484b5029200340fb8b9a97cf34ac5608389054e2a6411d8a9d045e2af43aa806d14322aa42f18d3d1a462f9c698839b072e1304071841b154a18543418a9502220f4c05c8d3897cf2af41538a99047208cc11d8a9d07122aa469e87550bc6348c1178a55142a029c04b807100da28641eb8a951a661afc68f839d17ce044425d801d01720354068800d0ae224f449f895700d61b1435d8ab09a6734f46998615097634b268fcabd045e0a9c54c8239046608ec54e83890eaa2aa42f18d231a7a0efc68f8ac508862a84469835d08360f5c54a86bf1a72352e3c18d49906a34ee49c89009a7308cc11c8a55142a029c25d8611001a24f449f895700d607dc69c4d1f955234f42f1875514aa2854053806d143220dc3c18cfd09762a943418a951a5a1854366806b12ae24fc49e800d017204441ce841b1a8934261ae88d287130a9c54c823b153a2ab469d83d7155a2af43aa8d1f15520e24562883719fa19a45524389854e2a6411d823904662ab469d8d1f15522a5454e8abd0eaa0e241c88669154a33f426088351a661afc3e0c93912110e2669582a7153208bc11d823904662ab469d8d1f15522a7454a8abd0eaa1de405b80b5016602540498669154a33f426088351a661afc49c874b1a8e3424463864d0e2a0e2422187fd08ee1f041de4d4786c20e726a2c83711ed34ee1538a9904762a741178abd1a762b1441b88f7083634fa69dcd3b0cda2a526a1c5e70bd22e7269dc2a715322af43308d3a9a83038c6614d3f86c20e5a69dc23b153a08cc11c822f155234f469d8a591432038c696839b091a0d941b380209a7b1d5441c84c30f0534ee05b80b3127219a455284c10c36185c35f85e50e961c2c5584d3989160a440a44d3580da28641cb839f06ce0442699c7550f06186c30988391a6934ae1538a9904762a741198239045e2af43aa8d2b07b234cc55686730cca2a545548783106a20dc41c8ac51a4a1afc69bc61b0c2634d62f38d2c9a672af46988aa9157a1d543c18835106e2b1469286df0c462ac41cd85eb1a4534c63aa85e31a46185c071839a9a1302dc05a8d089a5734ac3408aa49a5f0f641cd4d2d94aa285405380e701de2e72695c4c11a5319dc5544d278ae212b446d4d25926a2402691c35311a534660fb80ed02852eae22b83bc932f28244a047b597560242153c22f054e2ae405a80b10fc209ec15c42a7845e2af43aa82a70f6a2a7411a8d19159221bc1438a55016a02c405387b30f62099415c87f9154a13bc4878911064e07644a3c09112ce251c4cb826c9a432064409857d0aad34664958ac518c320dc5c947b5957a0f543aa80b501620ad413287b310de343a153c7a9045e2af43aa80b7016a02c404b80950f6a20d441b883b10721e0446388cb158a21b445087f9120624041538d1905690a9e20d8aa5050e1d541df82a70f661ec410384f109d62ab463086df0cce2ac454a8d2111a6348c1ea8a9c9a470d4c1aa8aa108da0ef432689249a43295450a80a711a217cc006893d127e255c4c6806b047e3476076838098c31afc55486130bca1b645584b8181e231823dac22f157a1d5405a80b10f0612c43da8aa509822aa468e8ac11a420efc15a82650f662af4436886f15920efc49183ad078a0f4454e8b811529348655e8755045e12c43da8aa509822aa405a80b11a460ad41328d209a472af43aa822f09621ed455284c1155212d46918d251a4334843db4d2590de2b24439886d040e0a1c52a8a1507aa09b44918a9d132a115c2368943154225041aa841d07ee003405e83809a471ec4690c4f11a3f19845564d1d816a02c43fb83dd057d1ed605b80b501621fe446482b90a8a21b413284e70f69346e15c886d1a3309943d94d17878a0d5420e837e9a2b255c0354d138bc6344607886149a1f24cc5644d0d864a0b225d2c93f1749342e278863e9a1320d44654d07886623e2682c3551a0703c41c04d018eaa33fe41b8cfd89821e0a62dc5fd18b533ee048887d12d627b45004cf98cbe1964334851299ef281c4e74451893e1634271444f88a201e42274cf58bee1ada679c905120633c63798c7e99df09ec15e4ced8bfa17d437a4ceb911a09fc3e64ce997aa15ba65fc50f197d339e2ce807f0dde21aa672c59909b9338e2ff850d0f96197c446888b02620292670c66b1695337e2cc84e299bb22344644cdb90ba2ad266cc7650f45335e1e38cd580920522372c5fd0d7a1acc32f80d70dca06525dcc6e51771334e341874c99a314143e54c458cce3112667c7df0f9933362ef854899970d344644cc991960ccc4604cc784e60ee2662c8d9076d330e1b0839a99831c4c281865c997f222c3e54cbd906a1e7a659c363177932c626c8632993b290c41b8a3a99170c3c03f4c8587be23a2641c3e511d130fe13283b8986f)) (q (ReplayFast.packedGroup 6 0x30e558873d0d421afc06186fb0df21bf45648965124225fc341819f1549259e4b3809092ff21b455488dd0bd618d452a80b70162029c50a8a950d1222246d88ab91ab2184c5fa87b10f66039c258848f09ce08440068545128a1fe45028a9912ce09a404849659562030c37d8ac90e7a1afc33a86e9158a2a9405b80b5033e36f4463480d89e2190a0cfc86d111236c46ab40c3956217ac39e8a55014e1afc0cf8ac90d321a6c48789130c7e190419585b103aa125c061809112ca28244bf89d1101a2aa43748dad158920366ac8613033a15e40bc855907e6203446943f18faa1e7a0cfcab10bd601b4038819f07e21bd433c8dba87e30efc05980b10d7e1ba455483d1152a356432080e3022e05920cfcab10bd61cf435086bf033e1ba45548d590c2612c41f886831b862a921f8c6410c7e139c46e8635016e02c454a8689026e1514490892508ae121420d88a31205067e55885eb0c8218fc52a80a7142a1afc56288f511f21a6434d857d0836067c17e85a9092e05c4061806b12ae32545038aa1127a273c1f8800d0ab2371e3b188d29b8b02444b489ff12f604726e1c9211b8322246858ab89b7f1fb454c4db386c2236a6aac3d31aaa2a626d4c5f517212ed600e81930c4520962a18aa4881b296450c8825103a236c5da88d90ada2e8c20686bc8d431cc43504da7883623e2350c6a11b4e36a455686bf1b6536e633b88e49b672b1405b80b51b7221b444488831b622ae455e8db3119636f641a88f49b770f4454a4db991f2108c5508db788da248a6d9c7b111ea13c46d94db5957a220c4634db3906e2a943f58ab49b6322244418ab90eb62af26d7c7df0fd62ae43a98ab49b5b02dc05a890f11ea21b441a88c69b57042c0b74da98e2a369e3508ac515921bdc35f80b7016a243c47a886d106a369639888c69b47341c54e46a18dd21a826d0c75b0f61367e1b484109acf139c6b34d9d816602c41df83d1152a04a4333816c9b3704a46224d99896218ba47fc23b17f11a86350871511fd365e62c8aa09b2b104c5504d93906a1e0a6c8c0f10705363e11d837e91ff23fc5644d8d8d32234c487854d0ea220344368d8790562af247fc6a10e162ac455485e50e62361c37b86bf016e02d434d890f122605c4436845708ba2a841b4841311fe231a6c5c76d1055362607186189b0f1a84038806d0e161bd26c2c01b003a1dda6c1c5e31a1535ce05b80b1012e29640388a190a32138c2a24bdf94b228643b78bde8d431a845548aad0bc61bdc35f80b7016602c43968d730c7e356430984e701c612c40b38543152a2a9407884f109822a7455c8ab51b030d846bfc76511b535de11d83869aeb178c37b86409ae72aa437b81171af22ab2350caad0dee1afc04b809300e201b435086f50e5635cc496872d1aea35dc08b8aa91af3178c3204d77955202cc0588d77152a35e40b34d77955223646bb89031ab2038c0788a9d073a01bc50c83d510ba09726bbc0b3016205b454a8d5901c603c41cc8a9c9aeb1a84038806d0e5a1bd404980970e5624b46b988d915522ab437b86bf11fe35dc6ba8a951afa0edc491809514b2344c54e83bd07aa222414240df812601b406f81969afb024c52c80db026535d65548aad0bc602cc0588d7d1aea059c08b86409afb2ab405980b11af235ee1eb816e9af3038c6ac4d77816e02d448f88c69aeb01b450c80d5022535ce00f801b0d421c543034d71816e02d4441884d118d35be43688c49adb1c3c3a54d6b8bc6184a6b4c22111b5359e43687b09a531a046944d6590da243a694cd291549358e22b89129ac321b44904d29957a0a9c6ae8d289abf0f741dc4d5d8eaa2fea1c6cabd054e0e3454a867915521d543418bfb15492f9e1c3841b120d0e36153838d17cd356e1f188e69ab3178c30a4d578c722ae26aac0b501620efc6774d5385021f4a6a8c2810f9d353e36c8904871b2af441b8ac512720e32311c5710d790e361c68835157a20dc4818ac4871b04d40718abd0eaa02dc05a806d1432353441a8837158a0e342218aa11a9e2b244958bad118e1afc311886d11122aa40888ab90c2a035406787b10bc617942738aad185a2ac26a7c0b7016a1174488886d1a4b24e4463438d871a2b0420d80e3054e34926a6c2a717cd349654e83cb070d2f9e55e8b9b8eaa1e121c6c1350ef202dc05a806d14322f9c5cd8835126a232c69287dd0c460454088838d0036007406a8d3f8eee236a5cdc2a7157a1d545cd4d3190de1ec25f3c2a7157a1d54562883717371a0433b8aa5155213043c4494187b234fa49fc4f10f6d0e2643787b2854f2af41538a9907122f9c4a08b9b1a9a2a5411d8a9d08360efc11982390eaa35145628443154234c46a7875514aa285405381f70cea2a94024893e9a9f1214245845708ba0a24564892b124621b444487b31571353611d83d71539347e144848297370a9c54c894104762a745cd83d715292e6e1538a9904762a741178d4707120a9c54c8941077e2f9c1198239157a1d5452a8a15014e038c68f8119173605240fb8675154a24fe695800d127a24fc4ab806b1a7320e4699c4bf0f0534ae25a84e90a492e6e1538a9917362f9a691c5ed1749347e1df8145173701244a1c675154925061538a9904762a741178d3f17ce0e246958ac1054e2a6455e841b1a3e2504562883711f5) (ReplayFast.packedGroup 6 0x10ec47c4e7381da10ec1c04e7183520e024afc06b13da257a737c6fb1cdb17ac31f4e6b919a1e0a734c1bf0e8d399e46c84129ccb1d4c59e4997932e003265cccb90821270e50289c29cc7106c2084e6181c60e024e0ca09138139261178e489cbf03440d88112844b089411184109cbb235c3b3876b05c6104272dc4e70f95396618184109caf21b44944e55866a1062729c86f121d2e665cc80909ca30b7c2084e4f86c61042726c7fb11d5392e266879e81bf0dc406f4e4984ca0ad2723c5fd11b5390672087b09c8b1fc44734e438bd62cea720c8cd0c8538fe26b879e9c7b106420881b31765329e4308ca6938f281c4e34e3b8f0a1e2c3ab84c49c7309ec1da4e3785020ef271ac6b3062606cc5ea807e9c6713c43224e318e0a244a6a8c7711aa138be28885b90b8e2312716c46b17c538ae37986f100fd38a637686ef00fd389e03d807d089938960f784769c470e6c1cb81bd022138862118b1e97db2fb470fc0330f4538763a98cfc9ab71fdc6ad4e1b84961e82646c043191938662f286129c2f224423789229bef1fdc6fb4e15869a22444644e139122384623989229c1f00bc019862e9c1b17945df4e0b8cde31f2704c7e90f4d381e33588e49c0b17f435b4e038782363a700c5f50cca18b26ffc1eb0cbd37f623a89249bf71adc35c84ab0ae137e63a9875516d9258e50389629bef0f744734df5893e15c26f9c02f037a31fa6f8c02f006618c26f7cab90dca2b1455a840d01861afc36a8aa90bc6184c2608aa511ea1f7c1f949fb940e27ea6f6c35506fd37ae23683bc97bb030c36c80c30daa2f726f4c92f11c9379e55e8de5906e23d2412c0b70162139c278882497bb2b142068bdd0d4202dc05986bf155224ec3a686850d022a545528ab90bc62efc55a80b7016a1fa446588c9106a212c4368abd0eb6184c30a88fb1026234c25e84b3042a0bbc6964da986d20ef2652c0b7016a22046524bdd8fba2f746024d379542349e1b488da97bb1cf43728ac50d7e340447a440d955a1b9420646238cc636a2206cac50c461032115c09500de286452c822a97431f8454c46238c461afc47a88f905fa20d406185fd0d42286452c86d50e7a2aa432c8657025e04a462e8d07152a2a8454e8ba10a1a141c6c08021154a2ad410284c1108234da5d0c4e70bfa2ae46e68ac91432296469387b110de2af45d0882b17ba20b26e6c7511b65349e04a8a1914b2025c4508ba11b6510363118ac9158a030c2fe86a1016e02d404a80970d7e23d447c88351a02106c46388a110da244422b8c5d1b2e2a846ef840d0821340605b80b5106a231c46588810faa2af441b8ab4984f0e7454e46e58db2030a311c0c30bfa1a84049809700e2188c4958d711b9a24944908ab910da36c43d884e70cbe11b41d78d270dc9188e56280c30bfa1a8405b80b3012e01c436a893315521d3449289210cd221b44448db111062a9455c8abd1a022ad43d884e70cbe188c1d788db0ed2286452c8021184e2f42311c01d01ae188a6f1c829083108ae1158ba105c53786049806d1bb5309e50c8a59184d377e049806d06d2376e1b681949b9321b441640df81ae104a061c6a1016e02cc03680710186037c6e486f49bab08ec1c14dcd925630ca6d1c0b70162296404b85490a96132c28c4d9d88da113206fc6e901bd363655c886f1579255e0b38a9487e702dc05a8835106e23144408abc81bf1a8405b80c301661d345588ac50d7e037c5568933159223d447c883508360fca06fc5f501bd103e13a87cc81bf1a8406180df156a2b1435f80b701661d345588a55014e28544998ac91a0e23d447c8c5d153a210c4208837083610dc550806b157a0d8c4ab8a071b1a258c48889130b661c04048887b177a2ae206fc0c30d4202dc059874d1a1e030c6e6806d00e21bd456280df0d421afc6ed8da30d7e1a842078ac10bea2b1452c80970cae196408b8d9d1bbe37542894ddf8bea12a424e84ff0c5e2a94071810b152a23d40a28835009236fc3cf440f8bea2b1432b86590a1a341c54e87d50eca2b142fa80b7016a02540378a1914b2317447a88f9154220d420d8363187623143d0886d04a2244401082e308ae035c2074ddd809214926edc0b7016624ec3a64dd990da24426ebc3631875037e35080b7018602cc3a68d0f1b9a2b1435f88f90836037a6eac7eb1835037e5568ab10df6037a6e9c93b1581365e22b845d1b2d037e04a809300de01b4489845708ba2a841b484110826065c06f801b18760b8a6cac5eb1a150fce37d85eb07e5363622b809300da117455083690826065c06f80d70cb10fce6c6869b12260d4c0b8845707e6365260dc0b70162306a6e8c9370e99373e2b788309b9b030c35080b7016637226e5c7eb1941372649c874c9b87217405b80b5126a1fa44654cf989ce0e2e2fa865681872ac403680710d7e1cf40618aad0cc219a43368aa90dea2a942f28bbf07162ad25c4c76504ae1f6c3d1497f88ba24421c5ca950bca1afc30984b11a222a743508a1914b2025c1c588d50eca1da43b58cf9025e00821c5c85d1432296448187a5071609445c440c395621afc2f580c3158219dc3408aa9154a25fc6decbbf156936b62788c9e9aaf35943e5497f8e7a030c56086770d0a2a544bf8aa8939f006c00f860692ff1afc6ac80f1153a25961ec87e911cd))) (q (q (ReplayFast.packedGroup 6 0x8ec6f64f4b84761e2a638c32518e138d648289011c6a1ada42cc85912053d262e08df49e8f21dc4884f458d823baa7a1c8810f953d0625886169e7f0f24212c35508493cf61c1860f919a183c3c34f3b8bce17a45d24f398ce6321279bc5f312893cd6423806b13f13cce23289129e632adc53f87b49e5f17d43338f2d82521962795c7611e5317c44694f2784d2099c5c74f258f461e7c791c31104b53c8642e88c09e3f04a41db4425884a3c7611b837e84df0a6c14c820704dd3c664298f191c56240278dc5f30be205d45c74f1990d21d9c481830f060a1e94416883109a6170c6744f178702106c4844f158fd21e82789c21b1aa21f34788c5c70a213c3e3b287d70f953c3642e87a09e1704243194f098f0a2e3441c8ba89e0f119423187b49e0b235c1db42ff8472107c1a382c305fd3c0e33f8c849e03045c1db4eff82ee2e7277ec97312b53bee500887c9df319ec77bc7e311c93bd6426890095632ac400c8015002e277a006c4c7001a2712779c35511a53b9e77381789de312ec27d42ff90760bfa777c3df11cd3bb61b582849dd7130c3094ee991a61d4c5a64ee798de2e32772c5eb0c813b8e1e78ee1878a2b9276fc45d12253b7620e8a689db70b444174ed98e4e1ca400c4ed78b7617142a44ed585be38f2769c1e9032d3b461e9804905353b3e653807f09b61e92766c339067a08b2765c27f0fa53b2616f8e7f10593b1e73f882a9d8b028c2e08833060e0b82761c7df0f953b0602280410cb53afe2e2851887131d6c1c44eb99d723af65bc883716d53aee0f481949d732de47588b6a9d6f37e475ac8370f053ace50889ff1d631d543c14e1f8062387a757c031005e0e6a756c77506ca236a755c8a9116220aa754c5f90ee6236a753c1ed02653a9626585429d471dbc3e540578162015a750c62f037e18a2701c3670bf6236a671c12f076d2a46180882c94f3006c1b38a78951b01ec0ca4a89808a010c3e94a858f4a298610e8a60950308ec5fe4a7d87be2b6253cc10514eb0e6c1cc830f04b929c62fb856d0aca1a8c26f862894db1f8c4754a6986aa380a532c56d095d0c1e415830710652986181825a94bb08e45fc4a598ede338a010ca350041295e5188a64949b29345304a399492297250cca5114b128465228a56941b28b45064a09944a2822503ca1d140d28165208a0493ff28f44ff49f3944227ca4f6ca2913d9277e51c89de814b286405249d39432274a4e8ca1713a100fe016803e806b283c01a49bd804626f202bc02d00ad014e016805280ab00b402a404d81520132025c0a90095013e054804e809b00dc026404b806e012a027c037009d029650880a4803300640524017802e029200ac0150149008653a802094cb29c40104a61951a008252eca8900412966548802094af2a140104a0d94da0082504ca650041281e52e8020940b2a0401049ff94fa00824f9ca61004127b6534802093bf29e401049d394b200824e8ca570041026e04d8020813302640104045808a0082021c043004100fe01f8020806b00d401049bd941a008204ec09d00410106020802086bf26f41af406b937a01aa006c9bd0019262e4de898a812327b4048494b93da252a4dac9ed13a525764ff895c929b27fc4a6494993fe25224b4ca0512d125165028944932328144c84979940a25e24b9ca0512e525565028954935728244d549b3941227ca4d8ca0913bd26be50489d0933b28244ce498f9412263a4b8ca0912e125ae503896a9337281c4cd435f936a0d7a4d6c9b106bd26ae4d6835e92d726ac1af4969935e0d7a4b0c9b306bd02464b5809092bb25a4048406b92c201aa4adc95b00d525364ae806a801b2534006494b929600324a4c949001925164a2800c97d71dd45f54e9f8eaa2fd2671c01919c538be0228e2e976b18145da493d805224f268cc3c31a311eee3ad87ba9c5b01147164e3786d638da635c36318d533ae3b88cea97d31db45f44349815a0d220fcc0ab03f103de01380f681f3009c07c42438052090a11fc029047d09160148244848300a4120411f8072047a08ec039023909b601d826c84df00ec13744f9807a13e227ec03d09f913ee01e84fa898f00ac26344c580561312264c02b09910136012804c8097009402545cf815e173a027c025009d03d601380f4994b1f546524caf808a32ba6b8c92b1ae133960198ce499bf00cc66f4519808a1462288c0450a21145602285148a2f011428b4513808a144a270c03309c1015e01f8056821f00bc0874111805e0442089c02f02250d4605a8350840702cc1014053807e014a02ac03f00a92fc61758bf097c701145f14133808204ca26ec03309b90456017811484c700c4131428580860a12271c03309c5137e01984de89cb00cc27242618062098212ec03104b9097e018825e84b700c412d4e5f805e397a6fac58d1be9114601984509d3b092412982e2927b1d4c3ae875f001a090449e8a0713193a6e1b48e389d3301f422a4e978ad61aca74ac50f0fa53a4e46185bd11953a462b5876d112a20aa747c0510a913a362b585ca9d1701440b7481d903a1e82744c6fb16753a1e16783409d0b135c3d34e8383d2104a740c5eb167139fe427885100fd39f60d488f892c7258c0484e7b8abe20aa73cc30705c539062788e409b4313c46d04e778a4e14a424784c89ceb) (ReplayFast.packedGroup 6 0x437e1a98c4988660e023f8c353002600440078a35189243ec5188361141243fc50387f1147a24ec86f88e50d024416516910389822e0286fc0f10026004400787f71baa27ca3f8c011001e004c1b08a0921f628c487f8a0721be29341a988d7006600c43d187f113e6406c21490f0a2031d2c46f8746a1ff0044007801306c2282462490df149a0d4c34284331276239487ec7e921d228f287dc8d921d719dc7074c49a1e60efc1e18a1d0d0a312286fc07500e624dc87590dea1f31bec52850eb926e004c008800f21d6283487bc68118f943ae3748a31146a43ac51e85e30d7e2efa87ac3a1124943ce1b08a24a1e30da44f650ef86561ed2876c7b702363c9a875c8d7006600c43f487a2a1d3004c008800f0fee363c4f950e781e6439626190e389762e72870c5c10d75437e482836106d2113286ec8d90cca383a86dc2030e6e0784492504f8cc2413a5cdc23d1735436642b885500fd435e0858398a1ab01ec03c886aa1a7106c1ce50d18fea152a867c4f509ee2e3a866c449089601fa645c90312021e840e08c8aa197062c35d50c984021d3a863c84b118143160788616a187127428c50c18bbe1d3a85fc23b15f542f6209830508310c86190820f059142ee6398417066e39e285cc2570f41422e3a888d521161e0a85bc43703ee122a85ac7852167233c1bf4a718bee419436a8fed0d6e29c435d50b183c6080a857c46d08212eee11a8bba9e871db47a150ad8872210c47b50ab8eb20d5c46950a987b20ed2853c03d1752427a852c4290701428e393889d125142863b787711421427e2d781d9171942762f684e90c85426e13d83dd0575426607283590701318e316862f0382318a84bc01700320102802c4e909da401284ac6ff19593d361e48f4ca12722043e65091805e00cc319480190022112847c65b211b1714657508b896218a2844c4db07e1421e05780a90a522a8a842c85d1201420e37f890ea1031bec5a5507f90ba34ea83ec49d09b941ee2f2869aa0f324e448250778dd21b545af507587ea0bb610482ed059541ce1068240a0e303c40a2506f87ea2014488506d8d9a1b2c783506b8786340a834c5e315d5419e297849d09bd41962fb86d50c59418e0788f7c92db25b43835061894a16fc288505f8e2e1c4c7ae505d806e00ec53d823b052d416e07186790c59416605980b7081a1d2a62ac86718a9415e7bd823b1565414e25e8520a09b414c8265055805e00cc51886e90c65414e05980b70d421d3a828c6e9209f17d4316504d816602dc3a6504b807a00e4321504980d6276a5d3cba71a29323e3b28c8ea08f25745c689eb0e0e17945d49045897a1b0430950438cea1b542fb8fae972319a45c850418f62233431f503f885a23e27f7c36b1fdd40f618f8329053140ee17d88f6a07320fc47b503786ba0fda81ac5fd1f2d40ce3af82670f6540c6314902f893e40b62c684de9fa71f647e9502b89e21482814c95512b5409e2749018a04b038c3185023863a0a627dbc5f70dbe18b210bc2171f6d408635f8d06a03f1e843d287ef09b940763fa88eaa0370f1c68150198bda18fa80bc7d711d540564218ba8a02717ac46950118bc618fa807c049201d29b63438a6ca01f3d5429384b309f9403675d86baa01716fc2b84ff59fea1aca804c84b0f3d401e182882ca00b265c7ee500394c220c2800c6051fff0db446d4f0d8faa1d947864ffd96ea1d545b34ffb86d63fe63ba88da9fef0dac5e84ff583d21aea7edc0491fb53fce14187d29fe315344154fef84fa0ed27f6c1b101a2043a7f4c3551fd1323e3ec8c8e998b04a46628f2c9fd71d643ab8589173931c61aa838107ee0fd407581d318e13fa62138e709fcf16245d44fe589ce149a7f1c41d07ed3f8611883829a3b0d542138d1c9fbf10ac47b82f107e93f76232846317193f6e62385b10a4d3f664218a5c9faf0fd41fc835d02f53f5654e80150032005c5044fd38eca32827e8c5f50c5d3f3e10f88da9f9b07540e581469f9731bc0bd4fc98d9e25344f14fc78cfe23a27e2c019002a3f0e00b89f29f83005c51c4fbf9dfa03da7dec6450c7e031c08e4fbb817617bc3204fb990de2dba7dbc80905953ed60138025000205127d9c4d90f4d3ec6094816a9f5f13643144fad9bda10947d5c23117393ea626986289f4f17a4075861491db1fd44764c6d8e0631b27d2c70319593e4e4b18f9317193e8e26187b49f431d545854f9f81de05227cec905120621a45dc4f9b898214927ccc7df191d3e5e3388f2c9f2b03bc0738f939a2a12dc4cb4f918eb21d5c4cb4f8f8bce17a44cb4f8d8ece1e827c5c22305c13e262fe86731e593e1e07980eb1a2a256c5d2895504ce013414b4f858bc62d527c1c36b06da28627c0c1290ce2141c32d4f7f8502143c7ae4f7d8982185a7bdc0a9015a0a6a7bcc4c10c2623345fd4f77863e0ca414a4f75892a234a7b9c6150c363cec2618d14896f179c25b86129ee312c43d24f6f89821e2a5ffc17b17fe0b2a7b6c755169d3dae260861a9ed319cc50e4f6784ca0e2277bc6871ded3d963ba8f6385aa20b27b0c355084e3d7e07983809ebb006400a80429eb7012414c4f59902615f440c4f238f461e7c10d8f229ea31d944258f509eaf1d9c42b87a49eab01242944f538eca3d463ea87a09e9f1d5441c88129e131d5443b8f089e9b)) (q (ReplayFast.packedGroup 6 0x9941de4d1f80260044007857b006600bc0188d1f0f4a20d442e8a4d11ee2e4c20d839d1449347e3b38a4511aa1d443d480130022003c8a3857b142e283c019802f004600c468f8a25073a106c8d48a5110de24444878d3112fe118422f85af13da258c8cb8a4d11ee23e441f883d0d7e345431886cd146146a68d4912980ea01cc236847308ea114c63280a49a3f004c008800f228e27cc8948767148a1d443d48a17141e008c68f8a35235a29448d4845708da11cc23a8a29014a107468b835507ee16841fa8485090608c446980cb038e0c642f68b8ea35b1d9c522875100260044007914713e6285c507802310de24444878d310712118431b85af09ea3c9c8d5c35911a546a6499857b0022248c49290df112207b48d3c2850779347e0098011001e27cc8948d1f10da21bc52891a71266248a8d3c0130022003c22b846d08e611d451480a5083a0d5439383f5179e20145c98a4ca34715ec8d14d1f86e6004c008800f13e623742bd87b304ca347c8d1c3b5077a04a41f44d1f88ae2444528846d1452107468f8d16a25315ec1df83c92251451e009800f002215ec01780312346106c1ce8a090866293442e9146a347468c41a914686370c9c18d51a58422081c1bf431b8636120a8d1c0130022003c8a3885d11ee29328d0c5a30b9d467e512919d8af600bc01890d2a33712cc5ce50fb898243ec67e51998e3224828cbc57b005e00c48cac4430739464e38c80a4a32324bc492518f8d5e20ba6bac7191ae9463648086d913bd462e50b8a0f00461edc3d985b1171a2ea42618c290f0608cc2c48f8f0c25462636188f89dfb3bf407a51878bca1b0c30a51858f5e18fa78ec42f1e39460e217837f23030bcc24140cd81d603328bfc41b08253f463338fd0a2fb1f843e6517b85ba10628bcc5af0f6145de16e846f083145d62198482a2e70b8c20b4fab846e3eaa8b8c4311ebd45be4998920a2db1c0c276863ea2d726941a44feb942e283c0118d6b0f163fac3c351698ea628128b3c7e511d54596019802f0cc217d431551638e16320432f866909ce3e6c5165161942e283c8afc91318ee25b28aec997213d456e2198d02a0ab1b5431845bd8c1201d403986e920aa24b44828921089a436c492874b08de11c42de80a4a2b321d44b15157948245563ea8cd8a2a726fc4a8804d01e213128a8c8411e96453e2c288f4a29b02f40bc514b897e16042905149806600b42ef86690a95451e01980310fda1e9a8a2c033005e450e36f91418bee18c24dbc94d136d44fe2f286170efe234a89ec00f0026004452b867920a944ee3328e0f8bea383a882c0130022003c33586850d0228d48828a06a273004c008800f14ae19dc82a513798e23f2289ac4910aad44ce16e80a4a26317dc6f8512f8cbe198c289512d809e0512895c0f1214944a67578a24a24f0efc15a50fd822e04a487e51258026004400786bf0db2277c891c5e50c2944860248a2ca23f24b4490511d8afe16046b5511ba23212140d281a31ab144660d581a71ab143ce46c90f2a22f123c27d51158e1e2492888c42911ed441e21980eb070143ce3368658a1e32ea40eb8b8c9f2708f4217837e8af7003c008801321e2003c008801321e628c42bd8a5106c2282420e8f92a1e7441c87950f585ba20b22bdc9330af51fc636f86308af71fc487a857b222229422bdc0130022003c46b8a170066008c0189115147a1e8c3d287ed0faa20d4425885d13e628145228a4d07121d6c437881111ee23d421a890f04d234c448884370af6429a88ac7f10026004400783bf06a60d841b48a091452441c20e8edd1462288468183db143943d60098011001e43d4528886d12fe43c287ac7f1002600440078353111222444478883140a0294522875b21ea004c008800f0e521c9451a901313bd444e2a28a0ca2230e84491477b8ef623d2887c611070544364408f988ef7234c3bd86128fe3004c008800f06c228243f88a57220f004c008800f21e2004c008800f006600bc46c86310d7e107447c9107149943a62ef854a8fe3004c008800f06c2282487487f0a21708ec3c24fb183de07a420a4d758e3602923f8c011001e004c1b08a090fe228e41e283531aea340c5034d758022003c009836114123e4c52887f114720f147d88d750cda00826bacfb1005e00b48858165022e35d2885c1f3090a115c39b89249f6300bc016816b022e3ec451a8d75875e35d44924f9386d228a422e80130022003c3f88a39078a0d4c50b8a0f00460e041bf8f6107ea0fdc488891318ee120c075820905e60c940e98c710d223e4a884c1f302c9441e46c8033005e43fe3748630a1fb35e451a50df9122223c05247f18fe243ca86ecf3b131a08fa7b4c7cd065e0d4270fc7570eb22e923f8c0130022003c86f8a4d126a003c00880130fe2437451888d71ed2387c47288e7147a19cc1df8a0701e243f41ee8a20a1fb0d4c6ea4f69801e004400983531ed243f4874c41d21e13da63f883bf07863da447450df8866441c51e90ff21be0d4c87451078fd2437a87fd0ff077e1fc41e18a1d1f6300bc0168fb0a1ff437c3f880130022003c3398a07078e1fdc51050df8fe2004c008800f21be0efc47586730786281a87dc8cd0c2d437e46b8e1f147a1fc486e8a3106a6004c008800f21be03c450e867311d60f9c4f984331b1d) (ReplayFast.packedGroup 6 0x8c4698c290c2a0e1c2c384bb0d8a10bc8fb51d38022003c0098a0913e60e5452483e91226244437b886d1e5e28c42eb91d3118947ce68f8a3d142e283c00980110046003c8cb8a4d12262444380887b171a258c8f98843108234548fec43723eb1b2447c51f39a3e28f43a98a17004623dc52e878311ea10dc2c28ba8a2ff003c03987a923e2065c009801123e645fc50451f3801e004c00889df0af6465c52691f3082545fe0098011001e27cc1ca8a491a3e28f42bd8373047647d41ef913b140e28c4078917f070d47ee68f8a3d142e008c2c391f9897647de25b8d14a3eb1ea42bd80112346395414251f3883623e435f86c322ca295a8f8c57b0022027c09891a6a3df1c0448951ed82620ef28f2ca5723ca28328f5c11b23d3046486751e7887603b41c351e58cc6383a8f0c6c30c25477e2f591e6a39f08ec6ea88cf17f544264268a4ca20b21bc488451d9936147414b50f98b9a3abe1a188c49aeb12d43ab8786896f283c011835906ae2e921cac3951452004400780131d5e282420e83551a3e28f487c8a31149215ec8848a0d1aea12dc1db83b51dba0e0451080f104ee477c50e44b79452004400780131d5e282420e84b7220a28e468f8a3d149200b401884571e9a288415f91138686120a6bac4b70026004400790f9146200cc01685d50a8a139c2818505146a28142f19112872b12dc2bd802f0026004400780311aea0e5450491e1004244248a48a0ca37f11ac23480a4a21312dc0098011001e43e45188a491a3e28f401680310982473c51082bb04f60afc50283430ea633f45fd8235047a4754078837d143a44248df51e19aea00440078013006215ec0178395141212dc87c8a31149200b42f191e1145a473c51082bb04f628142789112a3c343e451885e3096e15ec8f084e70c86444c08b8a41076e0ee4141850508d602928f0c033005a177c2a251139a3e28f42bd8643193630fe08b8c3e9d27347c51e85cd0bbe28b4260902a9aeb106c2bd91e11d262944236892b1ae93a4e008800f0026465c50484b71a3e28f487c8a311492285c507802d004600c449c8e93109a479451691cf14420aec13d82bf148209941a187530f66444c43c8c9b09062fec43d8a0709d6118411a8967213225128f2c033005a004c2ef91490a8a23042e388810a313a4e008800f0026465c5048d1f147a43e451884b7006600b40188a450eaa3a4c41a8cfd2216283451085df057609ec2a28265140a46362738c9a9d2700440078013232e282449c90f91462292425b857b231a0edc22b846b08d2120c05283431d25463649c80130022003c8c681170bca479451a91e78df619028f2cd1f147a004c008800f229204a45169063140d478e41b8a44a3c315ec017803100ea01cc1cd8454a377311c2e744b78af600bc01884b72375477e09280a4a3bb117c85351d98c1a234c05f820b12d512de52480130022003c68f8a3d21f228c4507802323a628843fc87e1145a281426087530f062fec17d823523aa03ac07880f323b2160c2c484b70a522e948edc9510095476650b8a0f00462ea468a8953174a012c8ebc4eb0a49475650b8a0f0046185c30d88d11e7616248b88d14a3a7347c51e8a17141e004c0088023001e08ec8e78a0d0fbe281447f8c29098612ec8e8835906ae2e944a29153070e10bc218895aa2a7347c51e84bb098608ec50b8a0f004603c48a98f8705ee0a6a8e8cd1f147a08ec50b8a0f00460e0c78e80f11f0d473e68f8a3d0476285c507802309822fec7bc8f4b119a233c3ac87570b12185c8b88f1d174d47163418542a20b24ec88248ed8d0223b2882d0f91462004400780131d5e282468f8a3d220a23a26bac923076a249419e8d74a38724ec33b88e8a1f3004400780131d5e282487c916522631afc37491c2a1f3004c0078011238a281c68f8a3d1d5e28243048a49142e008c51a90f9149a10cc6a28a112262115c24281f7239e29446838b93239642b44208fc8a39f11d423980a51aea22648b75131801e28d42bd913114a20edc7538933124944c6008800f00263abc5048d1f147a341c5c990ad0d7e21048488675145a473489889dea39b285c50780230bd6472c364916d08be464e23087b4a1f3004c008800f1d5e28d48e2857b228a277c2f59193076e045c75386410b7a43e28c9c00f002600448a289df08ae472c52884750b7a11cc8c951cb8df6244a8e4c907116224128e3c46d13d9471633c8011001e004c7578a090c12424435f913d2387341c52651c1886646928dfc57b076e045c0948a35236b178c4064a498022003c00983bf1d5e282452483c113e529268da8a490fee0efc8de4eaf8af63aba8dec93b11cd426e3f2909aa36b0efc2bd802f006246f2899d1b5226546f61e291bb87362892889cd1f147a1d4c2bd8033005a004c008800f00620afc15d8343069a09943db84e722120edc0948125146a029427885d722254426017802d08ae0ec48848486a373178c32151b78d66172441551b591321c8c49451b38396073448951b1925222a449251af825219b46404d2f84061d3268fc0330062347c5248d2f10ba38228d6c33b050934be00780110026293468f8a491a5e282401980311c12455e41a8b929a5f15ec01780311a5d347e01980311a3e455a8d4c5e10af61f4c1de84e70ca6045c3218a34a28f)))) (q (q (q (ReplayFast.packedGroup 6 0x6b451a83950af600bc018813507d20e7420d8d3f03ea07dc7ca84e709e23fae50691490cea28c4749ce930c0d3e5614685e11a3e28f40098011001e27cc3a981ad146a305c524857b142e283c0118c9b0c860994134811702322e341de8f2708ae120c1a38289175212e46144d3f851a15ec0178031072a04d41f4839d0836347c51e85e1035a28d4524848508ae34fc64d864304ca045c1de4d3f9a3e28f40098011001e2924146857b005e00c41ca813507d20e7420d848503b2122c2f089f30ea606b451a8c1709ce13c431e8a0d028e452414786750f663fac518428d872a004c008800f1a7e277c1468a5721d63e5450483e922a744f433c8fa3949a40848484f9580260044007857b006600bc018839d0c62106c35f86e911f22932146cd1f147a06b451a85eb0026004400789f30ea6292450b8a0f004640545038fa3047608e41198a25182e44941468c9b0f6613d47ca8d59230e1b143608a4d175234548cb8b8d174a28a4195832521fe44861ae83f49f2b285c507802301ce433c1a2832b05320504244428d9a3e28f41198239142e283c0118269051a2e344b1912101de3e543608ba89f47347c51e80130022003c4f98c290976130c5fc88350ea6405450381ad146a17ac5248a17141e008c60b912522a61ecc8cf8fa31eee35645c686c51751454e0d68a351a3e28f489285eb0026004400789f30ea6305c50b8a0f00463c9c07381191ab2461c8ef86bf23ae2932892c11b22493e8e07380ef052e0a5409c8fa3224b1bf46bc50159a3e28f40098011001e27cc3a983951492405269fcd1f147a004c008800f13e61d4c1ca8a491a7e28c4749901587ae2824885823b224a30a45fd91529d2706b451a85e31a3e28f434580130022003c4f987531492281c60b9161202a1ecc436917f023604648c5916304662fe414b8295106a04e41a18fa31ab21b3474988c7127229328c5c86d10f62944387916ea2ff347c51e8a490026004400789f30d16281c80a919f035a28d43a987b310da45842f18c171af21bdc8bf8feb03ee462c43d916f14a1467e1a3823905293fae0d68a351a3e28f40098011001e27cc5248a17141e008c0a1814701de039c7d18489052a0cac11990ce9f47347c51e8a17141e008c1a3834505223e8c7f5517f8dee004c008800f03ea1c140ec8a51090a24a487f91c6a02b45840d68a350bc6347c51e80130022003c4f98753182e2924134826722c635e480a81f503b2051c1478488a02b09a413391630bc6347c51e8a17141e008c5c690cf1362039c6ac86172242050c261828d03ee1b4480a8bf8a2c7285c507802323d545860d68a350bc6347c51e80130022003c4f98753182e285c50780230c86326c3d8811b023209a47938b8d0976126c4d787830afa200c2ad5149806600b48f251219a3e28f42f1861709761d4c50b8a0f004605140a4811b023207dc7938297053208e41a2918aa1bf13c4707c4c11bb937c62ef90d09a7f1b546f841ad806600bc0098011001e06b42fe8d3f20aa295a69fcd1f147a004c008800f035a17f48d78a0713e634fc64091630cd2448269fcd1f147a004c008800f072a29240d685fd21be294438591af22c2383c8cb8a4d140e27cc3a987a9142e01cc011811707520eac0988d3f0406452451684c117f6012467e8f5505f6051442091bb01de41228a4cd1f147a1d4c0098011001e19a48a485df0cae1d342738503117a34c4052834105ba28428b0c013001e004450389f314120fa489d8a3101e244928a9c5870976454c25b91d0a24b347c51e823b11fe30a41c3838305fa10c48fd4d3fa3e217f468f857b0026004489288851a7d449668f857b0026004405288871a7d437e0d68e0f0f5211b438f90de9c1f06b434586350026004400789f3072a2924514917f144a0f5c50391251c1e2942892d0ff08ba25fc242887b03ea4582707c0130022003c1ca89f3035a45fc51283d7140e347c51e8e0f146217f4039871f224a19a4516804922c60ea40988925032a467639e86b6a1bf47c486f8928a2ff467451451258bfa347c51e87530e3e195c32c84e70752395c3d841ada2fe28a40d690ff883a467a0d6c0130022003c4f989df22fe28a487f88351a3e28f41ca8a49233a28941eb81ad140e210c17b82fb149a0a6c707848b090628c40a0845d224a475e5d68a50835b004c008800f13e6277c8bf81ad145243fc68f8a3d072a292450b8a0f006600b401183d7140e30a41198e0f1462179430b861301de039c2c48ba91a2a2e9428e8a0d0cd2475c27391e58bbe150a8ebcd1f147a1d4c50b8a0f1936126c13482890aa22e3422d84828a3b01248eb41ad945243fc68f8a3d0ea629240098011001e1e048ce8a25035a0d6c13388d30bca14748f2519d9a3e3b7451e41ad9452347c51e8753072a004c008800f07ae281c0d68a571c1f198470750ff9a3e28f43a988ff144a2fe452e87830466467468f8a3d00260044007839507ae281c3a98033005e23dc52681ad14ae17d487f51d388ae24920d6cd1f147a285c50780230bca130c25d88d306ba25144ad86c502e607dc07781aca2ff003c009801113be347c51e89f300ea45fc22b846d237e11a452885a106a247cc504823b17f200440078013141227cc1ca8a49106a474c1ef913b140e28c407885e51a3e28f411d8753142e) (ReplayFast.packedGroup 6 0x345c4f68125032207fc0f840239a3e28f411d8a17141e004c0088023001e2e4c3c2878b149a233c3ac8757228a3c741bf8383146210c42618ba68063003c00980111a3e28f41ca802d143a0f5c50483db13e608ec1ef8a391a2e27b40d68a410eda15ec03980770062104c0cb80a10ade220417f4031801e004c00889df072a00b450e83df006229445248d1f147a0f6c4f983d7141208ec03a8073083611541c3837f119e442c3c38a2d0df6008489e91a301e628a48fd4a2d9a3e28f40098011001e0e540168a1d07be28e41eb8a09006229441ed89f3149208ec1bf88cf221620d44688387017e277c68b81ad14821db450b8a0f00ee244c487846108be21b4415854d0ade1a6434f85a103523b9a512c00f0026004468f8a3d072a00b450e83d714120f6c4f9823b07be28e45248d1713da06b4520876d006229442bd807300ee1bdc5128ed30826243c20d886d06fe233c8858835105617042b74a258dee004c008800f072a00b450e83df1472347c51e83d714120f6c4f9823b1492345c4f681ad148215ec03a8073144a106c22a838706fe45144678a3122161e1c87e80f323f60ef4514c265233d28963b6857b00260044007841108260b740f486af014a225417fc82b106a2e4c8844031801e004c0088d1f147a0e540168a1d07ae28241ed89f304760f7c51c8d1713da06b4520857b00ea01cc236888918a624a44958a4d08aa10cc8578c951da607a401891e311ed00c62369132805f224c491402d805a28947b481f703ea28b48cb8a2921fe0bfc5248d1f147a06b450b8a0f004600c4528845d18ee2444241831f129e2e34501887d175234f40168a25145a465c51480130022003c0178a57228a1ba482789df146a333c80ac6fb1dbd3da60168a25145a465c51490ff1492121422e8ccf94a200c6516802d144a15ec0178031073a06b4520888922522f12516c02d144a15ec017803121a6003c0088013149a0bfc5248395005a289468f8a3d07aa27cc50b80231a8a28446679015216e23dc42087811ed22ea4516904993b23fae0248f55234214927b4c1ad14821db41ca802d144a0f5403a883511021f7c7b48feaa02b004c008800f149a347c51e8d45142206b45208343110223dc41a90151fd6283280ac1ad1482004c008800f149a0e540168a251a3e28f41ea89f31a8a28444408ccf05221db441a88410f023d5429285a309ce1f4c1d3904914ae405441550499a3e28f442082ff142e008c47c86cd2092173a80ac1ad1482004c008800f1a3e28f46a28a110eda0bfc2bd807711b617d42fb8a3513be15bc2e088f9125247345284ccf835a29040098011001e29341ca802d144a29241ec8a391a3e28f41ea89f31a8a28443b6857b00ea01cc017803111ee20d44408ccf06863fac5168049052e09941ce845311b620b41ff91a89fd706b452087df1f47177c4624ccf802600440078ed1052a28341328cce85ff004c008800f1a3e28f417f8a4d0fc7210c25bc43511ed0bfe0098011001e0e540168a2507aa27cc1a38a491a3e28f40d68a41232e28a487f82ff0906284422b845d14a2224c5e2403383ca04ca016c02d0836003c0088013026a12dc52b87e300662932146c1e5032d00ce1469078805b003c0098011096e295c09a87e3149a44e40078013002212dc52b81350fc629341b981ad14820e54524857b006600bc016803107d209ec3f082b90686122c24181f308ae0ef414689390c62413c46a8ea70f9a24047cac8a70e951f8e1b981ad14820e545c98d1f147a004c008800f106a20dc50888810eda1f8c7b9c7e1192d1f8e3b6888100ea004c1f4913b0fba3d0c3e6828306a223142ef8e2e896f03c468f8a3d14923a4c52480f1096e3dcc3f186169ee7347c51e823b11a20e0a3f1cd1f147a12dc1ca8373026a0a1c1f480130022003c2608a0d0d02347c51e84b7035a29041ca8373026a0a1c1f48013001e00442608a0d0fc600cc01690e894431a0447245bd9a3e28f450b802307060e1c46884310c2e130c8fc44b7835a29045248a2101e2347c51e8033005a004c008800f096e0e0c8b882350b7a130c26084bb141a3e543f380210a0e19a42a345bd9a3e28f430b91d51cd506b61ca8a491a3e28f40098011001e06b414383db07aa281c50485bd146203c474984b70706003c0098011072a06b41ea8a0907b6281c2de8a311a3e28f4524828701e23a4c25b917122b61d4c50b8a0f004608d47b98fa323aa1e0a7d1cd1f147a285c01184c3129a278c89f86d0896f03c468f8a3d142e008c46886170986130425d84b712a2345402781f702913e5650b8a0f004634545d48ba512a604648964e93885e08f41c34d3f8a26197a2decd1f147a004c008800f072a06b41ea8a0907b6281c14387531492285c5078023051a45948488a350cea28b42788c9b0f620ca42de89df228a29342199099234a09b44ca8999132e17b484e8c171a16075c04845bd8022003c0098a09142e283c2f58c111a161bdc37d86fd14a2259c2de8c25149a4704136428d802600440079130835b0e540098011001e34fc1ec8a09035a295c33b91391f4506b6009800f072a34fc1ef828d035a18247494d3f851a17840d68a35002600440078f95140e34fc31f8d0b09ce3faa7cac0130022003c1ca83d7202a28248a98a569a7f004c008800f051a)) (q (ReplayFast.packedGroup 6 0x12c4412861511ea23e40d3858705fa2ea45c6887b0f720c9c488422b956a08ac8264d7b8ef235ec54a8d7d23aa18b48ebc6d50185475652a80a7012a024c50a80970bc217ec2fb85f91562274c37d91cb23be081431f846108be47a26bec635012a024c04b8ab91bde18b42fd85f70bf235f455889d32396115c71b4d7b816602c46bd4a2d821618b217fc787119e0e0a115c939158a08ac3d4863514aa02dc05880a7142a025c35f80c311ea1b5441a883715522af42f186150c2628b425884c110da2a948ea8542845724e45628fa5121608ac54e87530c6a295405b80b3014e024c50a80970e8e1bdc3958913121e115c230845f10da21bc4ae8963157a25ec17f8aa509e238cc3db8fbd21da045c13283b315310bfe3d48635016e02c404b82ff239b1524861854a85ff1d4c3d486350ef2295405b80b1014e285404b80710ff222c454c83cf1fb247348ea854309622e2c3c3878309c621042fb862d1a2a038c0858a9505fe42da8eac51909524746252882aa39b1d4c11982670f0e326c2588824845718d41158939158908ae1b9890b016e02cc049806f00da025c47884331726341c6a28455106a1afc55e87470dee1cac487891310da115c22e8d971542377c3578411032608ac4154e4f8886393a816cb8b2059471e1dc91ad076d47060df8ce5237f007408851a985be20c28bfc39b072e06f48bf51a386c60e5c8cbc43f088201fa8c5c3650ed60e6c1cb87a10f4606f42cd917f862601fa876d0410c7e191443c88cd0bda17bc87643e587c60f94029516985f60dec0358d1511a627e43be820d108a1d845d25165896618441c3838105f6082c1ac8b9ca2c317d48b051638ed61e928b0c6650c5145762ce81c100fd3cde2f88f36a2a70d8c86b5149835e065a8a2c88b0e26172a89fc69920f6244c2d681d1017a0674195895d12ce2e344c189451f2205e489ec35b11a544ee89c86ef1c5231fc22289029dcf1a7c34c81d103423b9a89cc9051202111c63f51338bbe19d43a251318fc244b613c87cc9a67210469951298daa413a884c91118ee46cc18f8b8ca1ff23e47ef88f707ea0fdc63b8485090616245d48319038e2e32875c02b00521e2a874ca1b1526257a870c7cd0f9614041408044a1b301ac4fc8844a19b1df485950af820a04340cb4d9d8bee438467a4a0781b63a9a355ca95002e006400a8a068c9323641da83b903d604ca303c06f00da367206ac83311b612ac06a861f0d5619243035097873603546b64cf1925a33c280cc48f2031003e00790cca0bf003c82f4f9d801e425a62ac00f18a93dfe00790d890b3003c42c4c8b801e322a631c00f18c538d60078e349ebb003c7ce4f19801e3dfa76ac00f1eb93b3e0078ece9d93003c78c4ec7801e3b22760c00f1da9026e007809a9d23003c7634099801e0262020c00f00810276007809c8087003c0214e7f801e3b02022c00f00892a260078a889c57003c7154ca7801e329a714c00f1c5138f60078e3c9c47003c73f4d6d801e388a679c00f19e5339e0078ce698ff003c63f4bb9801e2ee25ecc00f17b12fbe0078bee80ff003c03f4bb3801e2eca5dbc00f176d33c605b80b31ad9290600788d9008a00fc4e98ba7106a33c484889ff215e43a45208e910c6215146f988b5120929060078cf121d6241446c8ba7212243f43188043008a235c87487cf140a27fc41a803f17f208bc520810d141223fc4f988b7057129060078a41174d43ae67890eaa1d342bc6788ba711b2274c874890521fe14f46f98630a1ff33c4874890521d742445d389d321d543f62cd84dea1d723644318df309be18c2874c8b1174d42be0078ba713a631fc0078ba711b233c4314859b2122137c3168045007e06f448290af11621522857c8b5174d424642e8ba69ed31bec4874e91801e235c0218045096214f43c187cf22d133c60078ba713a633c268fc58d0add333e0d98194977721b43e94ba78dd234ea528c91f0cbd292618182e0948b06d40cb4a4193a631fa51ec76d0fa524563828461122923f621988fc946b130c25d8bba9463233c05f890f12221ec43d9848f04220c9c8ae4a2d91ea23e44878911034e0bf4309858712be27dc422877b06f2076446780bf07da1ec43d985af04220c9c0488960944b305c27a8a1d8ab6126a307c753035a02942de860e942f177c3ef8544941f190c2d78640814b2fe452e80a48c1f3c9c5c6829505ee2ea22dec2691eee1eca2bdc11b0c8207340a1439583e61d2a17fc28905221edc3d98149028a0c7c0e491e8835b08e4052c233173901de2f18617047600c425d8383070e233c1ac91190f0a251417e895a80e7003c021804106a60d546f589ec806308d41ab8382805b03c48e7402382620eda009c3dd0fee23ba008c7f71809003e68f8a3d002600440078a49072a00b450e83d707b628244f9823b004629143aa910b106e20ec526913d1a3e28f43c385bd0c1e03cc8fd88d28047003c00980111a3e28f41ca802d143a0f5c50483db13e608ec1ef8a391a2e27b40d68a410eda008c1d391bf112a1f4c2df82fe8047003c00980111a3e28f41ca802d143a0f5c50483db13e608ec1ef8a391492345c4f681ad148228940188023106a3a4403a8073014901d63b6889721e901ce0168a1d0026003c008839507be28e468f8a3d07b627cc1eb8a090476) (ReplayFast.packedGroup 6 0x21bc55e881f1fc31cd4463481f88ae235c3a88a55014e285441a881f11ea23dc3c18785083606ac17c858508223c1c5504d8d95921bdc6c6890e91bf237c552881b15822094564813b155a1bdc46a8751012e243c4368dbf0c522aa46c68ab519fa20dc55e876d1fc136363b287671b1936fe05b80b500e231ec3c787931189237e46f8abd10362b044128ac902762ab437b88d5012a024c04b870b156236fc7d78ab5106e422a6dfcabd155235ee2f286c311ea200e34c8803121d237e40d8ac1104a2b2409d8aad0dee235c05b80b1012a01c43b687670eea1dcc4e988df1cb6150c2a586550ff20a146df48df904a2b2437b88f111aa01bc036862d01a2041422a8d971225209641288df11e247a455c8d7b154a20d447a91eb0cea2aa28f4c06f00e21db43b2886a9af724cc37b80950126025c3878bdf1b2a2ac246fcd7b11bd370662e8aa09af71bdc05b80b5012a024c04b87150e1e24cc5568ab1118e17ac6e048dfa3d2235455288df23d62aa433a862891bf237c55287eb156a24cc6bd88f4a3d7025404980970d861c3c55851e9894612c446a875100e247a455a8e5b09be237c3fc853d153218b43c18787106e08ec55e8a9d0eea04144e951e98f1e237a82cc1931541237e05b80b5118a2464465481b816e02c404b8db510362ad43b287670ed24164552866f0fde14642a2879311bd416640d8ab50eca2ae46da8bdd016e02cc33b893b0cd61d2c8f48aa89ae71b0c47a48df816e02d404a8097118a232c49788a0903736d433b90590ef236d405b80b100e22aa472d881b154a19bc3fa8d729037206c6da88df20b22ae45ee80b7016619ac3a591e9955a1bdc6c1481b9b6a02dc05a8d2923d2206c49d88caa3d302dc05a893b1191478e3358db4a0b336d43b68d289ae735cc2548544a00b106c1c34fe18eea1dcc4e98513025e196a72dc4a309c536d649d904c9afb064c35d4d7b816e02d441a88371b6931ee25184de9837128c87e4bdf955a1c5482c4ba18276209456449578d6e2ac2412c933209908ae05a80b104f60f6c15e413b84562ae441287d5027518ee1ab8fe082772e845ef863b0bda17bc46888cd0bc208ac55c8825156a37bc6be8c1b154a04ec5548913121e0cac0ea80950126025c4ab8fd518f6169c29084b10fc218ac54c80e31ba931ee52a80a7142a2e344b3899712f208d47de8787079612c401880e30c552f7e1158ab9156a37bc6be8c1b17be2a945d08913121e0cac43681d514aa029c04a8093142a025c8b6863f12ce139c27489570fa63f5413d90ab153225141e4823b01760d641c1495784562ae455a8def1afa306c5528ba102762aa44898457022e0d841de83b704ca09ec1df83d715322a546bd80490532038c23f81488277045c05980b10bc613048b686130c2e255c07181a9153a059c54a813b023604e4294858106c229540538a151226243c22b832b077a2e34132827b1752467c54c4bdf9742045c60d8aa504562ae452a80a7142a01c43a888d50eca1dbc5ef8ab51bde137c05c8d7d0c522aa42f184c10c7e234c4ab8787122613a4105900517cf25244d6482598362a941158ab9016e02d403888250ea223543b2876f156a37bc26f8d7d0c52243c554886d1b4633f2412cc1b154a08ac55c8ba1022e209431a809717ce2ad46f78d7d1cb62aa4487886d0f9614442fc8c7a9cb7045c52a80b30162029c50a85e3098218fc309861709ce13a407181a91f76059c54a81390a5216043e7826504f62a646aac1ad052d2f9e60d822b15722f9c6be890f10da355455485e31cb618fa6aacd551adf17e47d44d558c6a025c28887ca97cf2f9c56280b7016a1afc47a88351aaa35bc4874d5597ce2b145d086bf11ea20d4061863d0daa2aa46aa8d5789621e7a5f3c85d183608ac55c8ba1022e209431a80950126025c3cf87a1096208bc8f18fd512ae2aa426985111aae038c3138be69aaf025404980971f6e2ac437d8d5692af02cc05885e30c2e038c0788956a3c71e84117879f0962045c4128aa5016602c403890b904a22a648f18aa909ba178c30b849d01c6059c54a8049052e09943e751e389a6274c2fd81050c5a3edc0614825816602c44124ba1a3c62aa45d0822b0bc62ae404a8093012e19048ef8d7d15621afc6f786d90c261d9456284b1197a23d28f1d1d71742306c1158ab91afa190432285e1119a17bc273890f10da47a413d87cb15321d948f151e990da1f425d0c22b15721f5460d822b157237bc6be86450c8235e42f088cd0bde2aa45d091e3845637bc6be891323c618a26eac3c91ba9478e5528ab514aa029c50a80710962137c3c384a3047608cc54e9005154247561b188da983708ac55c87df183536fe6b183bc983708ac60d8def1afa2ad405b80b5016215242a584e7096218fc466890f10da1e0c6d1c835118935f605b80b30dee1d1a60dc22b157202dc05887d9183615242a58aa909ce12c46aac5e3016e02cc31f86f70e8e1afc3094825877e05b46aa8a94845702dc05888250456368c5528d7d1552178c31f84e70fd615226d1ca55016e02d40538a1509e2342c3229041119a17bc2f6886d10de21e448987b7157a07544258f271b7e23126bec7a90c6a1fac6d148258126025404b86fb156202cc37b80b70e8e1b5455485e30db22b1435f87030e0a29540538a150c26))) (q (q (ReplayFast.packedGroup 6 0x391c5584607884623da1d6ca95077e0f2c1e98a9d1532095c69a42a7886a120a017c939005d03562b686b2805f41346a488351a522b0401783d1152a1a0c33c8aa5155221744268ab5054e3dba017cd71016e02cc372874b005e241456486f701aa2a742218edf1541035655a86e5120a106c6a48835209a42d442682a6805f1b944828bdf0126025404b86e519e22ac42f580b701661d2c6a48835209a336c6b88ab50dee18fc2738d4d071a0254037802f112628f4303846d05020e9c1d6827b1f16097406a839a9ae321746a44b838fb62e0a66dcd4919b62ae46a48835209a2fe46b882a69a5341346a48dc3109a34a455a4d498dca240240acabd012a024c037891112fe115c6cb8aa11bbe064c20882c105c6204c40a82250eb6153455c8d490d65379e4e985111aa5352671b85fd076a055c0994825816e02cc3a3870b02762ab2350c2df13a50e363508ac5071a379a28cc913121e345422f846122b10e361c68ab90eda209455a82a70ea21e143508ac50dca35221c6c825156a0e345548efd0a321a8456286e50ea219a45528f879a9233f277ec6a1158a379e49c904c9b7f0e6c0678d6c996b0f2c68180f11969352e25485128a33209455a838d15521d4452a80a7142a2ab42f18c170a322a945fd8cfd098213c468582fb1ad6185c3d887b70c86452c0d4832921e1146604b87a90a3220941c680711cb602dc0588543104a2ad43508ac50dca24e44808835109a0a9c5fc45198952146268dc2f7090529e61ea82b4871b0e342588825156a1a8456286e50ea2352a4abc3e907710e364128ab50d422b1437288d50c6218a41c68943909a34ea412c7650ece1a845628825016e02d404a809710ba2314465892b114120963b28ab90ece2af43508ac50ea202dc05a878d0fd62a94412840d09e21ec4698886d159224ac46348258d4234ec562481b83ea1212350c8250ed61da44e9881b0d42030c03880970ece2ed455088df8d7e3172412c81b081a255c4a18aa90d7e178c55c8ab500e2184c2608aa51cb602dc0588635012e379455e87730a32150c3418a951a222a7430a80e3104a235c03788f911ea106c3c0839d11be09724abc7a90eca37ba4a1d1d71035207e0c984169037207c05980b710361d1a412c76b0eea379c55a481b903e235404a8093012e01c440d87670ed21dac2b889d30d662ac44a18aad104a2a5453c8aa901fe255c3184a798bd61da43b589d301721d9c55e87651572029c50a86c30c2a304c6b5918911ea161c88c8379107e3bf2412c093012a025c46a881f00e2206c3b387690ae21acc5588943155a17ac3b28ab90ed6274c03782e3157a23c446b806d104a2aa460989570c6203440828fd506aa2a8422a841692af1d9455c875109b22a9427887b110da36fa4a1c093012a025c46a881f00e2206c3b387690ae21acc55887650ed6274c8718a95104a198455448258bca1b0c3b28ab911ae1d4405b80b50c2a038c0788a9d0c26462447a858708360bf441a839d0f22095c4628a9910da40cc3d8848f1a59206e40f8095012601bc04b8ab5104a1db43ba87731572274c05c881b077e255c7ea82611a36250c55491691f0e2ab48718a9501e2461c5588a7915420d5485250e391aa19c40918d3e9f0f42b487180f11f0d45a6365884111e93e1e85690e301e6178c52a80a7142a45a426084bb146a237c7c38a98a2d303cc3a88a55014e28543c191690f0d438e2f18a55014e28540188d590c2e1b3436590e29b1b058408a4943812e025404989571faa01bc412877504c2346c3b68ab90ee6274c40f88d50ea218c406880cf19ea2ac46c68aad0bd6234c1aa8943154144be36388f49b1b1dcc3b688d5225d250e46b87510bd6250c3db863f04ca1bec1de846d1591250e27889429a372ad4412876d15721d4405b80b5016201c42588c7b0f061e1c29e883504762a6468d88c492af20943b9877513a6235403889571b1a18c433a8c7a9b1b1dcc3ba89d3156a1db455c8957103e23c446b8095012601bc036809700e22aa472d91f104ba36328f8c957103e23c446b8095012601bc036809711be08bc6c6c39d0836114c53c9189156129e646a8bc291bf1d4405b80b501621e145fd883514f1206e55a876d15721dcc3ba89d311ae23543a880b7016a02c440d88df12ae0e6c11787850f0e20d4258863115522fec53ccaa50ff215146b388c492af207c46a80950126025c07180d1020a1adc55491871561237e40f88d711aa0254049809714f229d455480e301a2461c4ab481b956a206c560876d15721dcc3ba89d301721ffc40f88d711aa1d4404a809300de025c7ea826111be21044218d8d15320a141e48a8104761e1c2de84b11cfa47c425d8aa90c62033c1dc51f1942a029c4ad8a5523e2099c4a24e7d887639f41c351f194aa029c50a895b1a2a25144cd8357059a08626c6cab913a623543a880b50162025c15f82b50ff2099455285130f6e13c4556812f0cbd237e3b68ab90ee61dd44e980b9103e23543a88a55016a02c405380950126285404b88f50f0a1e0c47f823d046a12c42c28a99056a09943db848f174a345436686c915522ac431880d10d6d209655a875123e1207e3a8882511be363455a881f0eda47c655e82a723d320dc3c2481f904a2b2446f8d8d156a1bdc05b80b51572243c4898cad10da) (ReplayFast.packedGroup 6 0x2a943368aad033e2b246138ac1146200bc5628135014e28544a8898513ae34540fc816f079e2a64025840d157208ae3f0822a881b13c48dd852682df10d447b82f7091501be36584bd0c2501b60cf8ac9184e2b040178ac50186182405b80b301620254049806f00da025c09d8aad081a20943a38ab10dee1b0c2f2816f122604a41eb816708aa397c6cb416f816602c45e5816e9463067c5648461184e2b045188912984f030c3428db497bf0f7c4754a31833e2b2406180950126025c3828701155a1034558866d1049067e499819e8dcb0edc77683ba833f309c5ef80c3209a1a0c55285e3033e1b9455c87d51b791b960cf8c27018641343418aa517be00bc56286e51461309e0178ac5016e02cc35f91eb0e9528c605a80b7118e20d42f18e1d156a212c3cc8abd1826185447d835301c60de420d8c268dcb030c8268683154a2f7c278886d1b621ec20cfcbdf018641343418aa5016e02d40cf88c884271f5c47340c3805e2b14061821315921b9437b80b7016628c25eec77b098d1b961098ac9018600bc56280b701661b94518c74b0d7e24942368dc08dcb084c564802f158a025404980970e1e47ac558907b231205c420d8c951b81084e061904d0426178c54a8635005e2b143048a55016e02d405980a7142a1b943a586f71226243c436832b118e232441a8a310d121f7c6d787f90fd62ae454c8ab511a631b43c28fd911fe23d46a48641046641b4048811912c128c61098a950d021fa43fb87dd154a2ad454c90df15711b9630480c3209a084c31a8bdd0d12178c0178ac50d7e295405b80b5014e285430a861311ea1b9441a8ab91196231c6d7886d1462234a372c7a9071a1afc6f788f50c261f6437240c38186374a5e1c60311b5030e54a83d101850fce4a781db93de1c22061c2130bc60fcc4998213005e2b1454a88dd0126025404b80c30d862ac435f85e30c6a18241c68a55014e2b2409d8d490e6a1a240ed8d2919b62e344888ab9063e21b43ef848321c2108c3028bc31541076e30488dd042618d4564813b0d12146c54a85e3005e2b146a481db01861b2c3668a55016e02d40538a1513822ea421a88f719e20bdc421883f09062ad455e845f0fd632944b388c5157221b46a64d7181e20e1a6a6c8cf0bc6295450a87b10f6613d410884c7128a02fc30b4d4982361c1432041db8426178c0ed83f398da343a0edc213152a00bc562915b153a178c46988dd0126025404b80c30d862ac436586cd0d7e18d4304838d014e28544998ac902761cd43448daf03b62a841f98435175234a4488891310da1c1466d8ab921c234d63028bc29a532954053845f08c22e321f9c60911ba084c31a813b0d1236bc0178ac5152a030c36586cd0bc60e3452a80b7016a029c50a88f719e223144368911122a117c4b38b8d1752210c41f8ab5157a42e4652879f15322ae425890330eba185c073894483b729540538a150846117487f417f84a20e72061c0c30426178c54a8635005e2b14304838d014e285449d893315822b2409d86890c2a039c077861311f223d462e84b10b0e0bf441a894d1752260c0bf81db19b62ae43ef83f30f3e2ad266dca55014e3e945c68cbd88be21ec48841db82361c148d9846103b5030e68782130df6178c0618ab514aa029c50a8cda818700bc562821301661a2c06180b70c6a025c049890b0e561d1c37d85e30c120e3449d86890fd635ec55e86131096355a109caad0426478c56046e5896232f2109ca9504262ad41e88aad005e2b1452a80a7012a024c50a80970dca1bdc38a870b15922ac436185e519b71854309890f097644fa372cd49081a2ab40178ac5016e02cc04a8093012e1d1c3348aa5098224cc56486e51082210c6a68cdb17f634a45588d2d8d863862694c02f158a2ab4059840d016e1d1c3348aa5098221044218cdb106e2af452a80a7142a17f435b86b302e215b46948f6b0c2e1b3447988d10bce17a44ad8945040a08244e983fb20b134a60178ac5014e2854077806b12be276c4c991bb1eaa08fc102820b13a6234c0c9860d1b81336e46687570eb234b430b46e5898233f487d88f711ea1e2c3ab87590d960be46964213952a1034556802f158a295405b80b3014e02540498a15012e084c33487470dee1c543858ac915621b0c2f2861501de184c8c488f520f61a6448789130af234a2109c21315491a8603589ee875b15b43504213952a182466d83ad0126025404b86e5155a34d41098ab10bfa10340178ac51a9a2a741c686b711b60d8c6f04d4d94aa029c50a8433196a341c5c984bd0d9a4592109c02f158a1794361838d0c2a03c454e8613231223d425884bd09660bf43d28d2d045e095c54c8049052e084c10888d29a6b00bc5628a55014e02540498a15012e1bdc38a870b1a6a2b226a4c40d155a00bc5628a55016e02cc05380950126285404b904d0e962f7c33486f70e162b245528d3595621b0c2f2861501de184c8c488f520f61a644878913097a34a617e81d10b5a43ba66dc41b152a1034556802f158a0e3405b80b3012a024c037806d012e36ec66d918911f22ac436686cb0e1617f43a38669154a34a454e91d508a534a652a80a7142a459465a4cdb8836336a678c83519b700bc47b8ac48dcb20d4556802f158a0e3404a8093012e23dc211843315422a741b188f50d86)) (q (ReplayFast.packedGroup 6 0x248c4908c9103de11cc7e2523d8ac21aca7cac8a51f293f0e01780191f8541b601783b90f9e41b43e6523b836a438a91cc46f08220ce44944e8383de3a0a91bc62d0c6219d426f5235805e1b9c375807ea46720c4415833905c148c60178017002a00644f6522f905620bc3ba922d866e0b822cec02f09b23ebc3cf87a31d421674188807ea45716fc252856ea453007c2b482e2a44f00bc2b2807f0db6061435b52258fca1f3260ac7e71829488e09783bca443092c766521f813e028c90ec511243700740995219913e24a2871c1e521c522d63a488b50e8d451628785d72289485e0a59215836e080a905c1ef2415484e3ea87cca4231304290520f8eaa351441b8de510ee1e1469981ab05f225345d489e3171a1c04367520d8fb21f32905c1e70d6d48260c58416a40f0cc446252058a06195a901c86f1615480623a84731fa9453634e869903a645328ffc719179947ee3fc88caa3f30d2c46351f78eaa234a8f9c7130e2e3f52096c12d013147c641a85cd11810e361c691eb805e0ac402951e386020d428ebc0c902f146a61608812a2cb19ac32b515b85061f328a5c215059544fe382891303aa191a898c913121e1a6419585ad19f53ad63aa8eb4a25715ac2b68510a1ff163c2b850f1963608ec57350ef8d7a1acc0da8194a1c7035c0ca50e1805e24948368920a19f00bc00a8f9c973f179c11a8b9ea18709dc1da50a9837a1152852c3dd0832088c142509f88e6427a850c8991241427e44d8922a11300bc00b8019002a2932836c1eb17c5416619e8daea0a304c432c4daf805e36ba826c83711062d3a7c5c02f0e523b6400b80151e63010c02083bc9e4f0f2c6814eb78ffe3ada5cdc83b1735338e1b68ce29e3b00bc0d8807e835b00a40d64a35805228d277ec03d219d3bb601d8f269dab0d548954ecb87a2456a762ca3f1e613a961e08f1c9cd7217c8444e5f8b923b12698c75b1a6137be44691309bcf00f484f4de18ee23b2a6efc7752351224e4498a3c9ba71984828421785e2085a60dc3351f1501b62df806c8f271e4c60d4a49843a29226e1c76d214137062a385b90a9536f60178017002a00645024cd199a236d26ddc0d7006536d601780150032005c5444db195ee09ec5b74c8d805e32326d7c0171da9365e25887a69b0f115c4884d7b803609446b64d55894217d426e4d4d86de236a69bcdf50d6534a641f883d0f69343e02483cd053534061b0812907ae0ee2678c01b021d30b61b08d6d1b7e006c8e34c2782162e861f0839a95930f541cb4ac587ce23aa560c37111b50bd617c82f505292af63f488ea9573087412e49b7936e10f255ac67d0c592ab616f882c955317f46164aa584e60ed2550c01b02252956242848b063a0d22518c01b043635b250ace6b0c25274e4b1882590f6244419380b2902b0074087438da1a2430c2a4413b85ee0bf424540b785ea0d2205ac3d7072d02ce3a987b281630d8485440a7906e1d546a280978f0a106c1178396812b086c12e409386d2391a036c4a50a2500be05a8dd300da2aa404a8aa50cea28c405980b70e8e295404b80931592209439585f51f5e2ad437b802f09ce19542838ab91936099476f8913154201c622b8da8805f02d40368aa9012a2a9433a8a31016602dc3a38a55012e024c56488250e5617d47d78ab5005e2b141c680b100e2150c7528549096215bc6d788b111521e0c41b8d86812b025452a8ac8812b274c5608815005e2b1404a8aa1084601b455480a7142a117455e813b15592af60368aa9012a2a8451880b7016619843a38a9d8dee3b7a54ac1a50909295649980b493a724ec05a413b827619e424288f7152a07dc62e91cb0906162417b8fc8812b02d404a8d0e902b01b455480b301620efc1e883c5152a2a7433c8daa812b02d46e989d3146201b455480b70166025455686610e8e0eb637b890e812b02d40178ac513a628c40368aa914aa029c04a8093012e04ec33c8735152a0f444878911122a0da438186fb08ae117c6948963156226c44d285f70d66309c40a83ad11f216243678065216e06a40d28cd506910eb60538a15083610dc21a8411175220f41d68abc902b01b45548a31016a1cd461385f70d6600bc562891108ae23dc20d8815075a10424e9c0b51ba6274c5d08aad00da2aa42fa8cf093a702d4687806d155219844e98abd10da146c1c6809710de0da455c88db0bf617e46f349d380da2aa443689d319e30e346934cdb8bd6329637d8d0a984f064c67a49d3812e01c42fb85fb0bf215bc5f589d2953306a47e440b5816e02cc518874b016a1c3c564806d155217dc37b838d1226117469b40b580da2aa48268661155a024c04a8097156217ac0178ac5016e02cc518874b0e5619dc5608675154a19e454a86f7071a295405a80a7142a1904685863f204e046455c84e707a2222468088c90fa623d447b87e10faa09940d586c715322ad40248d54946301b48eb8aa8833f244c061c1d50c8101b60178ac5018601b43368683155a2a942f1840d00de067a206c43704571b3447c419f818601b43368aad0bc6067c564802f158a309c5608c6d146204d452a80a7142a1034652894d1752258c4c48d2919b607e44888ab9063e12241e7822b1531329621a8a55014e31b447b8963108620fc22f8ab5157a2444652887b15711036061806d0d06) (q (ReplayFast.packedGroup 6 0x1bca715c8cf07e9255e0f681ef1c6d1bce2fa85fb0bf20084379892512420cfc4478475002d1bce38c871b1c26005a16dc2db002d0a362fa8ba710c631fc379828d1606003c83c428d8bea0a345a58ba7109a219401985fb0bf2008458b841d0bc2255c715822f1a2d38ae58b841d06aa236446a822d05820b947668337178a2d5422e83f492af0d547a68aed04ea3ba2146c5f50bf617e4010828d049e38ac83f428d851a217446a89070c421e92146c28d038241fa1ffc89f12450a3646a8c550f4a188469d403391ba17d42fb8b49155629cc51988d500662d2c1468b5512ae106c72b845707fe244463b8913227621b43808b5311ee23e441a85890d9220b45a7883f10ee1ed272bc8dd0bea00cc5a5828d16aa255c20d85fb0bf200845558a3311b2235472b819b088e06cc5a9841911ee23e416f821d106a16245a787a11ea620fc3f68b4d17522bb443783891a62441448782691bcd395e46e85f500662d2c1468957083617dc2fd85f90042236482684192276065c7698b5303ca077447c86bf1cae086c1de4e57994e23545f787a51cae1874857c8bb0e91413646a90ae92af17d45aa85fb0bf200842fb88d911aa255c8268411215f08741698ecea09b115c488886d209a105c0f3819692af17d45aa85fb0bf2008446c88d500f242bc22b8911122621b437b9235209a105c0f381af2292086c125825112ae4666234801692af17d42fd88d90bae1d1c33c813312ad452646c88d5045a0cec8a48016a09b0b7c1118b4f220a4132857c5f50bf617e401088d911aa1044209822505b20b7c10e81b5030606bc5a780172292172485751498bae395a857c6f70b8a243c3e9886f1699395e46a87470e9618743d288b10f450a362fa8033169617ec2fc80210bee23641468e57215e01fc236841108260b640c18017111e1c64494504da4262d3272bc46d083617d40198b4b051a17ec2fc80210bee236446a8e57088e07040d981b916a6106447b821d106a1e943d0861d1266248c455874e9caf0084653807f209a093c1828b4f1ea608b420c8b4d04ca3b4c3ad8e570f650a362fa85fb0bf200842fb88d911aa01ec03e8ecf0436087423683bd051a1062857c07905a6104420b8471032d413616f882d1bbe22642b74e63931207e2522c90713a7111c222807e85df153c3da40338bea398c5aa85f7169242bc5558a73146617ec46c88d522762d4c4e9841b148a105c20881e708ae065c8a4891118ee244c03d819b10da1bdc3808033169e1d5441b8de510ee1b1c3478963102e0bbc68a40338bea17ec2fc80210bee23545f5882d245615bc45a85d70e9622c43e580331699274e5558a731466351447b88f9169e20d442188410d9220b468a886d110224444878b4d03b21bfc4e94e638bea398c5a9892b24da33cc2228e2a9cc742bc2fa85fb0bf200842fb88d92332223c448904d002e23dc2388e62a333236446a9199169e20b44278beb0ade17048b751999a8a106c20b841103ce11bc4999199002d42be2fa85fb0bf2008416082d905be2d3c3aa90af16aa49bc5a98837102621b44998923124211c438c8016a4df17d48578b550bf617e401082d31c5649b64959138a15f17d4937926d11aa21b42fa85fb0bf2008411182df169e21bc5a687d30f9a1f7c28880a116521f8457688750bee08745558a731466236430491e91a8a483c11d841b12262c0c22b8c73215e0e72937c5f50bf617e401082df169e1d541608813106e49b65a9913b927244ea92ac5f524aa0f145815255877e17d42fd85f90042236493683b90c92042c92a926aa4db09cc935c3cf15d900ce2fa85fb0bf2008416f861f11b2178446a926b0cf202cc488826508ae106401983bca4d71d4c436882d106a21345a98785045e234c47b841b06ee0e74581526989e21bec5954cfb922231dc67d4d1b85fa346a8c0c2f92301499e44288870029499693287730eea27ca932c82b10620ce44428fc2a2bb23545c84ab581fe2ad2017c02f22b90f9601783e4a2ff00bc8bf51a3805e468a89dc02f227544e60179138a31700bc8c5400f805e003a82fc02f20bd3e760178f9c98ab00bc62a4f7f805e3dfa42cc02f10b1322e0178c8a98c700bc6314e35805e38d27aec02f1eb93c660178f189d9f00bc7674ec9805e3b22763c02f1d8d3b060178ec09d2300bc7484017805e005a00ac02f0029006601780189db300bc76c4e2b805e38aa653c02f194d38b60178e2c9c5300bc7144e3d805e38f2711c02f1c4537ce0178df294b300bc52c4cf3805e33ca673c02f19cd31fe0178c7e977300bc5dc4bd9805e2f625f7c02f17dd014e017805280ab00bc02a4be3805e2f8a03fc02f00fd2ece0178bb2976f00bc5db4a45882e10440f38a44a4c7178c4695261847a2fe417e837ea4bf1f7c445925d8a0a1f4292dc02f1b5e005400c8017008a1f4292cc7530f05495e01786e10dba01fa92ac8d90bf217ec1cd8249008147a63aa91e8a47317d41b48c410e2a198409781311252195c2e390cf24720ce420c92538366065a928c3db1e3d493e1e19098a49b24cc63a524b8ed21dac51c524986220e727e0c02f00323f02923c99717520d5c7525245924641641de50b9805e095c85c87a30b3645fa921c93b1c15465e0179196a4830c3c0e08452a47f0c4c188839e92e325c44c34fc5805e) (ReplayFast.packedGroup 6 0x4d949b4c1ef03ce1ae29b2c01b002e32340ca83370d7623641164bd188ea11cc00b4a45948a2f449b2853d014217dc00d8d9d0c5a4d9e0d88194a6cb2f449b285f71fed4d960508a4517a2007c00d84df00f606546ce493f96aa2dcc49f8b36a6c72dfc5bb838916e14a0e29e862c99770d5465d4bd1803e2f44941855d268d4d860b5816d036e044a9afc75b0f654d765a0875b167d4d6e2fe8656a6b32c5c2f18b148d6b007c00d85fd0d6a065403d84dd0a7a14bc32b528381422914051847717a22914050801f00364a0c0ca807b268f1fac26e4bd1948a007c5e852838e461ae25e8c451014602849a38476948b0dbc52285f717a24a0a9abc91326914d566fc934ea6a72d945a58b63165a4d462788d30a69f1e1c75b8b0b04762bd2941c70d148a3674200890708da062c20585f7003e115c25886b30aba15ac2db84df00fe14f43ef87f90e8a4a0c117824d1bf24ce499e534d96ea44145b753499d722dfa99ccdf912221e1c9954fb99f722dd2995cb6510de2d8a994c9330e89291600f8a450fea1fa42704a458e1a4ca49a4801f0fd613742c6859300f61fb43cd836f0036115c52293390d724cac200886d11524cec3a581f312224d2e5be8b7f16223b8c96b53498fd61c8c447933926554ca63869328a6834d045885329803e1144271859309c214f499488a90e894cf699e8b7ea68f1c8c4479328a68b1c34359534387122d929a0cafb16d64cfe11d8786a67b2bec5b58ebd22162c4299dc397073a0f5c0884df99bf22d943ad8b62a6731dac04953378ee2236a99ac27304594cce1cb839d07c20442998c7550f0d4cbe3b88d4c948b4cb42ae8a44a65b1ae42008906a6571e6c3b5836f003e13742c685930d72172c20585150f8608b2994c6b30bee138c27085930a5e172a29cc539264f164c26e53258b023f22991c6d50cea177c83292150e8d4c8652b8f270d554c7e03f85651d214c761b1882d109e388c904d19724114c6e0f581e508314c665b886c316b14c5e1b8841881ab180c06a531591aa1d94989c65b0cb217146a5531183ae051a987c269261b21cc3d952cb802e4b2a5cfc4c11a7a2fec7d3861b173e184a8cac36323294c2e2fb8d9d1bea1aea984ce610c614c1e36f85f71eba24044298c55036606f46ce86bb1bea18c2982c885110e433a981c8c711820cb418087ed06a1334e2ef8cd2a6031fb485c52ff91ae0e6a97ec7650fb6092c5f652fb84a60e7a4ddc6570cb2143c09390ce88cf26ec2334fd182163f4297cc7650fb61f3277fc1731dfd4a662839298a5c304841f452db88ea1c6c4944fc58eca1f642ce4ed99db21ca43938fc5123a246496c8f8b11ae36d296cc7290e4e4b8414192d911ae0dac96d87d2a5b30a0c1de92d90caa3782970c36d002a0a0c9114fc59db21c9c3948fc5025e0db400a847324893f1676c87270e5222244918fc508da11cc90092eb24624acc6da87651dba27fa76cd2e11db230ca970c01b258a4b84239847525694b86962836d12521f249114ed9a5c224a490c928f1c6e4b6c32f8ed911b24bde02183bca5c311cc23a891b25664ad497b809d0ede4b841d887d2a5ef3e743de52f586d60262979c0e3209d4bc6094866d0cba31d4490847517c52f164488bc4a40b198c90252ef93522952976c27707794bae239847500314ba63178ea1021d4b9e13b83baa5c71cd497152e58fce14045ca52e38e6218a2970c0190a123b6292ec89d24b929463f3827b0a0e30546a88b950fa2235496c928f14a14b7e09283baa2fb22248be52dd8ada20aa96dc50d00894a3e098928ea5b347b41de9223251e4a8c9688040a3db11d48f652d78866121296ac3db00ae059a969c50f1c5a11a423587bc97071d945c152d18a1a1f4a967cc0d025e4a8a966c331118d4b2e00a801914314b262e481ef067e005a963d181068e0a6a7cfc1f71f3d4b1609786010cbd4b0e07381aca583222c44690cea57f2324460830d06a14af64c8895aa5771ca40988475013e38dc3e48ed90cbe180404c52b98ada48ca8d4d1a908214ade1b083d51c714ad6286850f002a0112959c2810ee2005c44e8e94a563006400a801700414abe1b083d5250d1ef692d8db50f7a235432f52ad85063c6432f52ab837e04428d0c525234214a2954c0530a914a9e1b083d521854a9603f84db0c514a8e3b8876f00814a866b6811100f2097294fc3d30092051294ec3d300920a5a94dc7cd0506334294cc7e70fa14a5e2dc8510a52b0d4471752938cf248d4316529184a20e6a947c89d113e433a76cced90bfe197a3a1c05702d61d0c0b2528d88da24a2913c711244d4a2e443834d118945661b383651431447643b9158a0a7447482952899c2e248c44790cea50f09ec1dc52858d861a72941c07f250322f44588314a4fb49f435b527f8bee33d493ec6b30316159403f4fe7886645d42428b931a0e0bdc88481a51fcd49ee46a8833060e306a93cc3df07ba014a93bc92d18e949d61ea836122fd49ce1e88adca1631d3c8588744a4e333cc379890312021bc4007526f860a0b9292ac4732431452612587a2a09b09241cb4f11920a2404379c863001d0a363e68f110f9d00ce92a85f50de62d541468b5300662c5c2fb8b49155629cc5198ee98846117462e8607090a120c36386c91da7346c5d491089caf1b243da46f39266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b3605184769b4b0cfc9664d258cba438c35e4a45a112006400b80152711247e3a887d31bf1101e24f84070d791fee6b58b3c8813100466f9377081207bc3fd870d00311fee198833f1b491026200845119be007420386030d79101e0da81e70329100622b8a451a4a1fec200878f26da4cb42699373080e10249d9809d2459101e2fb8409123e20b420388da881317dc67a840918754cb669284010f1e4db43fd8a4508ae4e1c9bd81ef27664cb426693b6a65b4dec0f787fb1a4a10043c7936d270e291422b8fff26594dee69284010ff634dc72f4e97a32e0e72200d3a31d2e4dcc3fd840126f64ecc6928a4508ae4ebc26593b6a75f4dcc22b902f265b4cb42e4801924594e8e3878400a6f711a43fd44019d2e17dc3fd8d25148a12c406a8d3524fe33d435989ff05ae10048179387274620b43a8937b22654e8e50c939388ae37629c3c46d0ff54dee3c3822f25013a5e3fd8d25148a115c22893691afa397c74b932d123e172400c93b6a65b20ac41788d508161aea74bc33f1716026a72fc6b30d72235420588308ff71fec72f93731a4a1e3c9b68e9708ed48b600a93b69d2f397c9b98d250ff61e3c522870f1d2d073e0e787b49d2f4db467a8e97032a01e4916882d110611da72fcd250ff61e3c9b68a4526f607bc72f801926594e162fe9392a6f734943fd878f148a0354996c7eb20593a5e3028e97002948be0f380990c0a1ada816cfff265a137269bc7eb1ffd1fee3fd8a451a4a48bc9b98477148a349491793730e1e2ad62fb86b30d6e40bc9c092828ff72914692922f0bee0cfc19b833126da34dc5c5902d11ae159404d853d0a762ad4316810502064dec3fd825f216224dc9d1537b8bee18b469d80cf020a0cc419b833b07724e8c15783e8a45f11449b48d37151a4e143598e5f0b92396c03e922e951b114454680190d76138c46a932d80fa48ca69bc33f1db648ba692ca451a4a34dc9bd890708021114223930b00fe163426b84d1265a1bdc9d7537b9a4a34dc3c7937b0bee4e1c98553b7995628629bdca451a4a4dec69b53b5922628629d8cd3527321aca9bdc79b08da4dec3f593b0a76700542e08d7ca7631e3c1b486f717864ebe3c780931ffe35f43ea93a0a75b0da45e14d7d8c0a35f29d0ca57004228346c18a04a6f74e8422b84b11a6a4e6435986b90bc22364301937b270a10045268a190086295c4de89d1006a01041dc8617077e038c7f3839d1fa94e9e59b8afb16e62d549d38ae2a7572cc457a8b6d169e4e9c56e538fa20a2c741aa842920de44427ffc58d093e137269bd3a11a6e11dc522937b1a4a1e3c9c784d31ffe026a9d1c1050206113c18a807ea71f4e8c37b93a11a6e11dc19d833f014634943c7845727564eb49c787d312264e729d6c70b27454eae69b8a451a4a1e3c9d0847727534dec6d953a789e237729d2c3611b7e0ee29d1d3a11a6e11dc0518df5148a4dec359501f9f6a286a69bcd250f1e291480f85f70e1e34da80fc70f203d4e860508df526d14e7e9ce891124063f8c5138a67153e3f9c5914fe386aa3f8a9cecb47164a2de45aa8b7316220d543ad9262983f307c513539b968e2c945888ae316fa0d54765501f9a4a1e6c3c78a4508ea34dc46c86030c0a010c01f804127320ee435c9381032a01ec0d981af09ba407c1ce853d0fe6059c1f44d3791b61adc35980dd2731349669285f71a6e2914985819327321acc9b986f708ae11a4236870d12264b2a9cccdf5093e0272878d0f115f94e5e3309390a407480c584539596d62d5459b8dad16e54e4e38e8019002a39fa9c8c6590716433c097850900894e3e297938aa6734e343164d379a4a4dcc99c8477067e0cc469b8fe126164e048324fe18e663f829c6d381261534de69285f7014634da9c5c49d0a214e0e06b8132a6df2ddc4378b70a67334942fb930b03ce4e0499c872308e6006400a936f03294df61f08398a673349498581e7270217dc359858d093e4ce245ec8bd0ff2097c22783149a4b34ec52293831a4a4df29c3c40911b54df69c3845709624df422884b11a6a1acc30184e1149a28444ff87df1d6d4e1e228936909624e1c00c801521124e2650889ff106e3aca9c1ca451a4a11449b4847708a24e1c5469382a70f1c8c35993858c06181404e53838e1e1ae2546c019002a2a34271537f999e241a692d37f06620cfc9bb8d24a6ff1144522937b26fe1aca9c0c0d126cd4dfe198833f26ee12c44638457123a4df637b9356a6f7180c302809aa6f33b7457c53778a76164c272536580f601f4229500d8a5e12742704a45a6ca2914806937323314dd62198b06a6e3093418a5365948a40349b98017066e32349b8876b0f364d929b9c1ef03ce33d29b8d3710eea4db29b8c09f201a17dc00f801b261606549b3936f80f64ce694184dea01b291400f900d26721dac3cd936f002e06440f786b91bea15949a3536f86de0cec9b5c2d904594ce68068a4508a24ce40f79198a6731ae40c89198a01b007c00d933911aa1e3c271845100f640343595339948a4dac3f59338a6db0cfc19b882ca6cb0dac1165339948a4dac29d852f003e12c4271845126d201ec9b28017067e20ac9b68de1045e115c99c534da69a2df299ccdf90f0e4ce45b5536d8036065435c801706620cfc48e88c6a6d7007c27084dd0ed61e6c03d858d26cb) (ReplayFast.packedGroup 6 0x507e35c941f0c0a1acaa1ac35518250b9e17380e327021ae4a1c9434a87736bc86783baa8731bdc1b09365072e0f5c48793ab122650de437922ca86b2d1c170861685cf0d8417354338cb24e362e28512a2534e348945431963a444458445818b023d52a14d01f2851508658f83891639504e3029422a73f035c0204f8584fa36ba089c22927de056c3cd878f014237d43f587d50fda3e140894c3d9eaa2b6a3a1cb7916e61d6c49f4113814237d4767851305ca13742c9811285cb17f461e4113a5ea027c03e82e500f63b3c9b2871128621ae40b8818f03ba026499d8747045a044c9ce868904ca1d0c1df939f27e20e24916c45d16393e162fb8ff49d9f07b40f286b885c33e145a3422982b61e3c11493ef0f3650842fb91b7286a20b46c5943705c233d4767862d282648c422e922c9d9f1cd4399943285c30b8476782d127cd50de2fb91b71b1620b49658a1928260cb4168862d1fc23b3c0c48cf4a86b21b4443923112fe4b2aa10c15b0f1e08a42fb9420a8674c0c416542d8e2233d454681dd205b22a444cc8ab0e9508a60ad87eb0f1e10047ff902d105620c4111888505b608a444c942d077950c638886b903ba1d2aa17c109252546de2b591b6a85b07b435c542b878a2c42564c361159150a67f48fc8a68b15ac9a254278d6e1aec3918df4a84b0fec1fa81d102f5508e46c83bd1b5e5074021432387f60fdc19182caa8434bd446d541f832a01ec0d784dd0a7a14ec3a3541d91b209f41de42e180f2062404d82e0a8374af411f54198c2e06a43094a899b6a37845445417819e0102a09d4150aca362c41682d128255056415833910615046138822ca81f09dc1a0540d96a62d145878b8115c14ffe123822ca7d3063c04c52f586da4bd29c1d3ff04ee0ed41de83db27054b8649488bd0d65499e1b29336917b170c6fa42e7a6ca0e720adc2e702b64fa44a1415b85ce056c46a85f719be138c270845100fa20ac4188eab2466221445e82da9d7710a41fd4e7f8cb6033c73f4d8b8eea2e5e16d882c82b74f8c173815b27a61fe403d807d0b1a13849fc86bb27963fd475d801b24ce20bc170862d069a3f8255acff50aca2a343888cf4951b06140c78a8d00fd22660f2818f077a088c04c452f877a0ed4970804082b70b9c6c5853d0802226426a862d02b614bc45488bd8e224ff2297c711172d056e1738d8b0a7a14bc3ef88bd0802226431693cb0ad6135429d8ab50dee5054a08940d089e1dd4414940f04be01fc94083150e9e42c41a5814b02b61b92a0ac88725963b7c918540d905a504416d941305a25034844541380fe0b84081809aa8230434082807f1eca286476f89eca80b196c46d812f0eea01029e5c6b3280a1aea6c5d02f0ffa22046c5489989c6114403d807d0d661aec0f48ebb1bb6438c933882f18360ef2297c2e70a5e166483384df0a7622642008cdf24ae4f4c9e5540d802a3f0c9188fc11faa27fca05c4231e994f2e44188bd23621c943518edb27fd2e5e35b8ab51e3a0344546cf65013114bea0687f90a5e22f61b0836b06da282452689f313fe27b42118f4d147114be20082e723621c944418923281a14f429793cb0ff22e5c46d8775281e2a3426a862d00fe4e0435d940b105222f2a05ca2d020a3a9c97b4a8d88a22a3441786bb066a502aa07c07b09c618b4084810d02060fa4a04540d88020b9c441902f09be20ac41786bb00f601f446b8c1b2817438c1de535796a62dc46858b3485cf12c49f782e70bee181466f84e309c24ddc228853d0fbe34ec9ab540791b20ef41da83d7140d4d5e03d9357280d50261db83b5008209f486754078d7206540ee874685cf0b9c9f48d3aa80b07a49c053fb8f7e1ff41ea93b905420eea3dfc8db0f7e0ef2173d3ef27f60b9c3ef940389624d5e9a486f726ad0b9e9f793fb27c6100426f807b00fa1c2c3868df50e221bdca0187fd0d763aec9f3801b069a09dc173834110da243c9ca54038d76438c6ed93e705060ef29ffc0151f3a36bc1de5357a7fe4d5aa00c6170bc62d2c5a98eb7169d4ffe48793f127be21bc75b8b70a7fb14f429d8744a7f74f8c9f0c6b327c211429efc45d16354c8e51686b327be4c8a9fcd02f09be166435953f788ba2c8a9fac86f12fd4fce590845d26994fc622e8b1ea7df10049f6c70f23614fae11d8b0ea7d31b7c66f4a458e461c9452253e7802a06529f2c70f12661d149f1c6d519bd4f863598ab527bf02846fa53dd84764cc29edd32d11f2379471053d98e1a172a9ebc5f71a4d4f361b193cca2e711a41b49172880f0b5c4184401880e10049d6c4a327594f562e58018a7a71fb43fc84dea7a3236c1b8836f1cfd3db67b68b4aa79f1e3c46d53c9a20a20f443b8ec48803100436a93c8a79b0dbc12f537391ae1dd49b94e8d8e3e4f2c5f1892091331c8c44c8e8ca7971c7c9ad4e9786c63a5a9e4c40127474e8c66f53c788161af29e2c1eb219d102636a93a2880f1024203840103de1c34398872f1b4a00629e1c6db00fd4f065a285e316a5101e2008409003a180c20353bd96824ef45a353bf968a35ac5a953bda20a2cfa9ddc1bf03820e729dcc3d51985102620086d508114ebe19f89208813102420093a38fd633929c4cb1526b2184a9c3c3d719854dee0f581e701320db4070537381c20262996cc5d1635102620086d50811)) (q (ReplayFast.packedGroup 6 0x4b84456c8ad06294b860a6811302a6100c61d414d822644ec0a651159bf2243ca0392030f0e08ec29dcaf310de2bd20a6c153022605347a48ff5222a0dbc200853b0822291616c870d002d14ee29d93d300fa053c0898153029a3d2435d818b08a914ee522932f029e053472c8df9267a1bdc25892e0829b044c88a836f265e054c20093f90d661adc29e853b08a206440c58747029a080a970cdf9280e4d3c9e78786829b236c3168227029929160898153222a4cbc0a7840125c22eb4a13818b06de12c4522889105b2104422a834b0682089c46d52e182a61004970532f82a6044c3c78d4d222947661b79450a22b39640a9811327621bdc7a48d7d140a28443878e531431403622289069cb3054c72c81131d571db46934e5982a6164c08987df205e053c3f08d7d265e12c427046ad86de1dc49b5827f84fe005a2c9c11302a61e3c69341538bee054c88a87e902a7044c89d815289c328244ff89f327ba28420a9c5f702a6138429e845126ee181446a81131cb2164c6ef882b1d5651322c9c4010226054c2c985f709c601f40a784e10ff2098c29e807b201a11449bb8df90d5a47629e7d3eb15f147662fb84e10ff218142588a0913fe4cfc4f94e598bee138429e937727c9164e2fb81530fbe13820a9c7d50c0a23642008f310226053c3cd85930a7a17dc29c8fff0bfa44ec28a945309ba01f403d88d911aa10048ec85fd0bee514c34488d911aa1154112936b27b222a43a581530779164e3ea879b0c0a236420087eb1cb23cc408985f71ffe13742c9807d00f617f428a814f08021ab622a945311b2235420982250d5a4dac3a288a927b1396689d81128f7f0b7c20c414f822610041b1814f0f7e16643139257232e396474b47bf829e17dc08983630f7e4f3c9fd853d0c4a238c26f839b11b601f411087f704b94fee0a785f70c5a041408987bf279e0d8c20087f5205e4fe49fd871d289d4fee3df8113029e17dc9e78a2d080218b43fa902f020a512462f53cf86c64f3a9d1c90f14311efe0a785f70f7e14f40898625274640bc6be8363080250fc330944927f54e8e3cd8f8589b63a5a3dfc14f0bee18b40828a2d02260d8c2008f8527461f7c817822928921efa9d1c5f70c5a3e140828a2d274640bc3fe805527f23fd4386945701360f54a1d545786c6092400b82d904e20d34208839105694e8e2fb862d020a04341b1853b09aa4ca48cb807f08220b5c1698a112762281450c93998dee394a7c2c105021a17dc1b184db232e01fc20882d705a628449d886f70e1e2864487886f0faa28120a7d3a31f0a14f4270879b022610049cc8d7d06c6053c47186851ad9053e200811327323e1429e84e10f36053a9d0cb7f16e22d4c5bb935116694766386873523b1053e114868906c64e1c1eb814f076d3e169d084e10fbe3e12a2ace5316e1501e995890ea3b3005c9b58ecd065e231a7c2d3a109c615dc03e81131952138420093991afa0d8c1b984b10452514c3fc91d9280e3e1446a87770d66089c3869409077a0f5ca24540786c6097404a821d08220e3c1da4f858962044c1b98401273232a46be93a109c615dc114945309c21fe49bb91d900f640349949453045235f41b194551f0a1acc386945114223adc5264f859afa0d8c99d8f3104520d8ca0394530d721d1420288a9045a4f647c254559bf228ec5598b63167a2bc45b589ff16962d94a00932b040a243c9318705017e4c3c77e8d30a3b30fac6ef926514ae28144ff89bd13a2293401087531ad6178c3c386cd0c2e08e48ec8d14a8a7064438886b8a803500459e544f98be0f647679408a7431e6c7a993a0a80f1ab420c8223280d4dae9b58016a743044c1b18401273235f43cd87eb09ba01ec2c9878f0452513c37b870d0e224e84a28c01705b209f4116544f8452145435986b90e8e1d140c8820311524f649c3814b282551364368745075a2862994c70f2651512e441931ea7330d8c2c68451232e1e6c2088c731d2e064c78e82d705a64e62a24cecf0265511e2fb93cb0c594ce614183b48227044c99c867720ca10249f185f70fea510681793caa87b505c8e353ef8bee4f2c9858df501424e029d3cb6315e63b745844cc386c20f6466188db044229d299cc113081244563fa84e088131fa4089415b92624452089c1130812056a894c4e71a61416e47c84231a0e2bf26edc42308662bf235ac125219d044e69d811285cf3bb43db42298bfa1c2c359411382b61f543f687eb022608a420082e722521c2c26e807b1ffe17f435a86b921c6376c32f83bd0a26028c14242e7a7de056c089822905ce1a2c25887eb0faa1fb42fb943d20b64fcc25887eb0faa1fb42fb868b287a416c30487ed0faa1fac258868b288217dc33c9338829b0ed40a683bca0b72c945be8b7f15f62c44214835507920e0482d93a6a87b1824a1e93f3287e5102a22c86f0c71510684393ab288234c41c4886f220a00f4193944309de243c0ec895d09e227ac383544388ba2c4aa20ca3f163a2bcc9168adb079e2dc4211860718ba121468d883d03ee3f22a1fc679145950f65638a4f164a2df45bc8b7f16e62bec59b8b5509e2108c1e7874311ee20f441f88f90a4a3f24147941f834a122a173c15b0fd613747ff93ef0faa1fb408982290f3612c4173939d1ffe507ca1cc6f7286f243c489943727e1) (ReplayFast.packedGroup 6 0x4ef463b891325c22dc45798b2f16da2d3420683cf10ee178c382806f1d8a46041a38294a5c30e2443d8abb1506290c5bb8b31169e2bd420684f10e0a0f3c8dc905312c6045c68a83b723020f5c970415782ae2dc45978b6d167e2d342f1840d08c2117c636806f27f73b149f5c43520714f961da83bd07ae1a2409981df199d4f5676293a3886a4cf668d88f682a334a422b836902a134a69a68ee3208e4ef45638a4f151e2dcc5bc8afb0e862cdc5bf8b5516220b849a5840d0eb6305c1348b9300de342c0e689631a3634520a8c151267a291c5438abf16de2d0c5bd8b75161a4d345a8846108be3e942068d29172505463a1826502a14cf6771904702a209940ab8b7116da2cfc5848b4d172620fc41e840d0bc6118422f8c6d1d89055e1c48b4f0b2624349ea4151876a0ef41f4815702a2333a823c911240622b48828ab714fe28fc7f38b70915b2aec5418a431fce2dda2ddc0e90bfa1fac114806d1a6a4cf432f4509a3664f22074c6d70db601fc17486bf0fd61fb42848a4b15162b0c5a28b7116ee2be45bf8b350eb621bca2a93a10c6a34c49879033220a13ac2778de708c2265c7c7904701d21852284c1130fda1fac36b86db00fe1afc28488ad0b7614541b486030952236a456d19706c609641ce87a501c61da43b59417115a4e8c22b93bd1ab22d545a69105169d4e8e1b183bc8b771afc47c93dd08360da42dd88bf217a1044354830327461da425753a388220b4c456852e8a131fac36b86db00fe17f4284919706c6096446d839d0ed21daca0b865f196f01b465b80448a131fac36b86db00fe1afc9d1806d11f24f7428485bb88ae16ea284c50911f2106c6cf45098bfa1af40c982d3059e01142848d24a74717f432f812f267b3a1c0495281861e1052743c7690ed601022ddc5bb1a0e2c422ddc5bb12213496301801903221af2089c401022634942cc86d50fbe1392692c7d5080114f659f8d6b1699100608986d90801102644889268803044c2cc93a30812138c301933d0db61144272853d20ce1afc25884011a4a4a02200d3a30226166420484e50ff23a1c72d845109c61b6c03f8407003a1afc20084b126aa465c1b1841106064cea9aad355277d4f362198b0ca6ab4d546838b069d0f044c2cc93a30812396c04948ad915a0a12204c1130db210223c7c8f9277d10263c78409093e180c99e811327461274743538998ba2c82743c6bd0d7e12c47439281a77e31749c44e87836a438c32f48bf91b21a9c85e479b86963a1a3c7c79b27464cf408985990fd63ffc26e801d0c06127435e81b5032201fc45f878f088a3d7445d88a9279a4a0245fc79b232e0d8c99d478f8f1e024c45f53dd9a0e2c2a45fd3a30f1e1fac7ff81130b324cf426e86030d7a06d403f84070f361afc25893bf117e21b49f293dd1ad62cfa9f2cd0716054f769ec8da11ad62c9a9eccd6b16814f569af87b909e22cc245fc1130b324cf430186bd036a01fc0c8849d0d7e22fc9e98019059e369c18a53d38bae4f6245fc8bf06964f52414ce9706c60c0c41453cd859e4f529d9c045008219729d6c7e90fea13929cec305106122b619a88aca6ff0d84723533d82261b6499e5347912247e299ec1130b321b6c03f872f0e624d1c99e937f09620d2c463886d273a1c3c37b890f26914e769a3933d02261cc439785990db601fc1a588c7111a4dfc387870b27461bdc2668f310226166436d807f0d4a10049ce53a38daa044a9cec36921794dfe9a384a302261a8ca0a933ca68f044c2cc86d5268e138a9b5c677199d4cfe38e872100314cf63868711003110165988af516162d040168adc8227044c24f8603080a1aca75ad3df1d6a4fda970cb3115ea4a7456e50af95e22cb47aa8ad8999f42bc3a344058226127c301801d080a333c35d8ff526fd49965a185e316a146de2c488f69e6350dc59b8b5516e63b361708d0a999f1c3c6674d47869a503a667c113080a180c24f8ff50946053c667849d28061c3400c888d1fe5333e269879b003a127c30186bb1fea333c9e587d504521bdca1b8d4727393966580823b15d52ad6612826c915b0cbc18a4829a32e10421a0c283068116ee901886f08662dc22c9cb3116822db46c18b4e880b4eb408941538b761724463414f8c063fd48db9415003105364978e1682271004089814d115a3b3437b81531052053c9e9858d1afa1aec202882f10da220c9d1414f90521004089814d115a3b342c98e5902a6053c55a4ecd9bbe1abc3df4ab5956a235c6f18d7d1e61378e46b86af1bc52ad62588ecd08a23b34357836908320b74413933d156a4eca414c8ad0dee05340a98113080232e441493d300f601f42c68d7d1fea010c020809b013a39448bbc8d707793946a25931f1aca4b2a65cc36f1ca120a62c988ad029a044c0a78401096232e43a888d70822104c741882903264994504933f13fd32e672c8593115a0534089814f080212c48bb8cb9267945de37b84b122ee1abc2098371267945de6be882b1aca2862766c6bb080a20c23dfc36f0f7d32e63928371032645dc9d948ad82a61acc2c693d325c2053c0a6811302a649f416b86b703221acc2b58e59080212c4766841119724f344564ecd9a6a100c187933d0eea3b047668016a67b28244ff8a0513e64cbe11d8c28a5c3044c0a6815324fa0b5c3c7882d0f36))) (q (q (ReplayFast.packedGroup 6 0x2a0c5218b311da62d3c2788fa5208e1c1421188f911ee16244bf887b121a253c4ed89e513f246ec422852100ca3f7c36788cf06ba12cc1734ed394862a0c55d83610bfa36cc3b4876b142204bc8e383bf07ae38849f88add11ee23e4241848503ee162476951738d1621bc3ad8d3107124414987890f007a139c2d784650dee34a48b98da10c6e13d45158aa318260d74776517388ca2aac4b6513796262c7458f886f1a62368448784e7162e1bdc694c5fd03b636ca3cbc79708011e6607487ed0fd61a2c3cc8ac7149e2dcc5be8b2516fe2de457d8b1106aa10a41e483811826341c8888f3f0c1a3fa42c48fc88f3329149f9879915fa480c4bf47998d1634a468391110b121e6489b93f515e944de214835508ba3cfc1e491051222244c63b8c1d1fd22aec54191369a53289c54f8b13163a2b9c58f942110de4e3c698890f1b42139c2d784eb0dee076458b8eed0bfa0d6432f8c13022e04a4060929f159d1e663cc8b6c948b2dc459193f516ed208635f905a8f3311749c7478d882e20846be86bb11b2180c20b841305be115c9da4593a4fa1ae446c8821082d03a607487990f2e1e3442587ed0fd6218442f8ca70316500c2c98363232e05447418a45082d164e37b818b06d2024c2c984131d0645cc22b94511a52495c6ce4593906a106c01781bd2282164c47b8b7ea80722cc458940306c63a5c9dd81b70e95500e0c5940f2806115c0498d28a81f495c67a5403831622cc4588369082600bc9fdc1b90e954f96257809aa7ab1c8c5e653c9966a13c45a9519988d64662074d13b01d1207e1b8881ea7870da420b53b7a6da07bc4f9531fa4ae18c2940c603227f1adc359818b0ac201fa728c6bf0a9a1aca5ccc1931a6a42f49a54581a69614fe3a5853f0e9103a608987ed01d216043b38e5521ea4b2c5cc87671caa43d4965819108d61efc3d28a612502096a2c0c58101d21d9c87a87ed022644fc1b187a504b209441428e5103de07b4741838f0775394637b876721ea395400c8015276e115c728818b088231ca89fc767150a20b41d6c86d07592e661b187a504a244fa4f9c0151f81160607487670fd61fb408985810f4a09641288363173227cc89fcc3b0c06181404c49f38ece43d414283631caa36f400c90cf002a4ac44e889f3141a00d42788fa5187617842fb913f1756295c436887b20a620ac98f894f26961ac422089db2376149c02486ab0402041c0e1458181d21d9c87a8e550fda044c3b385810f494e8e4368f6497572eac488458194c220b4418886d1222115c9d185810322236420c458194c216049d1ca61002e096c1878d9ea1eb221c87a534b8dae4f0a5ccc5fd1731492e036865e9a7f00648678d3e9cab15ac442882a8b030644940922681d316043f58b370fda2bec5be8b7916e6293c56380e90dee3b3472a8b550e8613c47199041204e342c43885ef1dda072408d81d515c64d2c1e7848522a70f5c20d91529cab1c7439092cb06d2024c23487690ed628640c98e5524453b365b986f70e163b345aa458181d21fac3f6811324964e8c9e486f727aa411c5b88af3165e2d3437b89130bee182434586d5287e18c456d80e307a601247e6858102914f561b986f70e1a1c448238ab714fe2dc45798b2f16da2cfc5a68dbd0bc60c5c636806f121e244c6bc81d5223a25bc9ea813527ca1b349fd53e59ab223e40d380bb01e94f5653f8ab7169a35e40ea8967184a2b6c1e9804904de3e7c1a38ec4a747492c07487eb0fda4e8c9e4cb6f16662dd49a88b50a747044c37b85932742411c5798b2f16122d3437b8913079217dc304868b0daa18a4318867901c62b6c0248cd71f9a1602970c6d50c51411e4878913195a21bc55d8a4316622d3c57a902709e238cc8238d0a8b274b8448789130b262dc45978b3f16122d3419588750bc635e403781d527461b347629039887240e29d1cd5911f203cc21c8ec4a5c3243c4378592a4971c2c074504783aa23342f782e6996f096474b4b9981261da43b58cb703b74b140ed4495a17a495a074c0e90bee18243f587ed02261a2c36a8c391a6a1acc31486310322153433c866101c604cc7f69047092a2b1c5478b7316f22bec59b8b5515c61d6c27883d30092149c29287b1261e05142d3857f02362e642e75047a4961e9412c82511e3a158451c44958fd61fb43bc80e3274212545798b2f169a2b6c1e98049028a052408d858180920f4c5b68a7f156e07dc82392e1223a277436785850b014b86488890f08be11fc3818967184a09ba823c8f911ea0bf423e891118ee4f2224ac0e3208e2aec5418a4316622d3c57a93ab15ba3e94278804921da149c2bf91bb13ae27644e084c907a605140eb8963092a21ec3d8504786c61d6c4378389220a2064132845705820eec1c884108b77159c00c435fa7764cea0edce870cbd055e771904682a331cc20b833705c503a60748d350fd61fb41f5868b0b7605441b9836302ae2dcc5bc8afb0e862cdc5aa82e10eb6305c1338d0b18262034062835f03ae076a0abc7ed0fd6044c970815708ae24449de8c7712264e8c5b88af3165e2db45a6840d079e21dc2f1870500de4f529d1c91318ee2444882887b15762a0c5218b7716622d3c57a840d09e21c141e7905312c64e8c68a52e1a496236c3d2860304a228e20abc7ed0fd64f9413281571222) (ReplayFast.packedGroup 6 0x21bc6fc890f1a624c3c81991050b5e379c0ec89c11f1e259c46989cb200a3bf44b65005967a2da400480bf09f218d46ac94010c571b2c263415781d237e40ab88f10c562aec5418a4316ca2db45858af5221608ec1e48835022640145a0860f84760f243c384bb2216161c2de942910f2183c230944a8c1f0f244b189f1108e019493083590c1d512e68d884713e227dc4b1895f236610c4242542984760f243c384bb0b7a509e81987b10f66243c48885af03b2379c7768f8f235518ae07481570c564e9c89d8b1ca00b1b7c8a0890701c64012a10c1dd281306bc1014e518bbe19a43a2462b90de055c07487fd121e1bdc31585f70dbe38d435b88b1022618a48a0867d1fd918ae1c49105064e21bc4878d310b5e00ec7718df90d163944651862b15362b945808de72066117469e899d135e3e3c4699403935600242ab8811103220ec190462b864e07642d7803b173618ac54b8aeb12c6024469e8d15133203cc018826c8c572e6c19385af20ae1174885823b0c55394688284571a62139c1c4826510de243c37b8df91ca24f7c9ad8369076a19c41f453558daa44ca9a7c90f0f6224446f3848f138213128e2d34b0e89445648787b112223ad62d781d912d939464378a3b15662bc45838b3d1696498c2f1890f06b231b438283891a6213d47764159847647a20abc0e91bf21a2c0ab815915862dc45b48b7727ee2be4a2a936f161e0e2469893cf07d6117c5cd910b0b5e18ae6f38787107226744d7848f0642155c5ed415981d2055c7718df90ffa3ad42fb815915762a0c5218b6516da2c2c57a93dd269e209423090ad22a210cc11d86bf09620e1c07181a90c562ea43318b8d1f4a2d3a0acceb501d21ff49aa886f1a62243c27386f702b1150e6f28e5117c905662fb8c390bbe19d436a9133199e22c40ee81af0226080c2a181590c553ad60748ee328064d54437897f01d23b8ca01935502ae44541a9836918264f6c75a860b162944560748ee328064d540ab84570ffa177ca049115071234c413284e7076a0ef41f48155238950262fe86690e1646bc46d8c810cae0fa46c284a90262140ca0454039bf22d945858af516824f749a7843304764ff63088386a6ab2c246308b62a22b03a43fe84b108024d5488a88b10d7e1bdc9fe53f38cc218a29dac117028d4ea609784ff00894d7e93a936515914c7e1e783d115954c4658e886f163d4b160829140a2e725fc58a513792fe2bf284ec0a10e2237ea074c0e9208f217436c8d3aa04704840204bc98eba1ec229ac65f0a6a19623a1d11117fa20d45e441cf8852444441a879881d303a43cb87eb039e1d9c425874316e62cdc81187a504b2094491985650ada01fc8ac8a191c8218140c48101168e038408b937f236a2d52811cb7f164a1fb442587670f2e2c441aa84290f4a2df457d8b11079208bc1bf47438f2e1d0c0e7884b0ece1e9412c80e904a248cc2b2807f1c8215b43f5836126fe408c3b3884b04a21174488886d105a4ea4524502396262c744f68b15162e18140c4810109e2408c0704e418bee043498f4dc983121ada3a1c0e9039e212c3a18dc916f50b9e4a789db05cd37265868b2106aa10a43b3845d0f330fd448882c11b911d0e07481cf10961d9c72a87eb0fda1e5c3a144c983ae13223a1c7990e8639024a3c4f1122218e43dc846308ca1d7c4a347438ece1d0c4bf5023822e46e2769c42906aa0fd2720c767144e2a7c5918b13163a2b9c57e8b170e860f247d284f10c72390448787b9119e1d740eb8eed017631223ccc68b0c6a1e645458ac316e22c8c57c8b35161e11741e491af15c20124488891318ee21ec4b691b326211e663458799156e2bcc5848b1d08520d541e491af15b63c9c6839111084a1624a1447998bfa1d9c3cc870b12fe21b4415856d00da4b1432f81311b160102542c3c907a62b323ccc7670e862bf457383c91626243c48881d9153e299c31a868b235e2b3c024879112da311c27785268f2309a4811474390da2a14416457f87a6012408d8645099307340a342e78a4a149c2bf85ce839f1e6407487eb0fda0b9c5638a4f151e2dcc5928b7f16f22bec59b84c90e862d541348da110e21e4421188f911ee162441f880507ea0fe446881a1039e20323c8cb5504d209945928a8f149e2b1c22b842311f223dc2c4883f0f22045c0ea83bb171a0efc1eb8ba915c629160d481a519a91e462788643213a38cc2f781d91dd913261b08b730eb61fac59b87ed15f62c945478a4f158e1de42fe87911b660efc1eb87690ed62b8c50c8423009202e409788f711f24c3c2c4883f148a21c4264848503ea34a60fb87b48993115c22d9223171a253c13289c11752276c3db840d234213ac2644a458eb64d7c3d8826509de13ac1de8eed08ae206a173c0e905ce291261ec5f70daa50fa173c79901d20b9a284cb2116de4fd45ba42e78fd61fb41738af315ea2ba44378d31121e368427386f71a522bb2173c7eb226e1fb43bc82e7165e2db42848791169a25fc43a8877084623e447b8589107e201461e891307f21c140d08ec4987b1afc43a8a3f14fe2adc232890d1fba3c1c88e902713821b344eb8b3f099246ec2fb943f18791e461b085fd1b661da43b58791287a4bfa284c3bf07ae48b456d897f0846181c24281f71a3631dc28442e7a26e1de434591731576)) (q (ReplayFast.packedGroup 6 0x196428184ff025e362c9d9428b81d21ff42ef80cd0ea61bdc0ab8c6b07da0dcc7ce933b05164dfc9a783cf08854dfe134887b01654d3e22b93f706c6465c2088cb908260b5c12e8f1d0739110e3a992e1194646a42218b530e062d145a9934f0e0a446c3da534f968a130c9df90058b121e0a221cc7725c21bdc34586350cd246bc9ad896d15c2139c8d987b708861222145d00505154cee1e7878f86c202b4055878f091140168a788251fb21d4c9708ca30d16393c63b91150c5646cc1e79004a6470b5c03f50059fb21d4c9708ca30a36103424484851752345421189c9200a3cec469896b017e002427c87b705121e148d5c8f30c293e7642785650dae167a3c7c0ad0156115c22e848b153e106c2088cb908260b5c0c9934b01aa2742145d14f104a3f6465187530a361a2c14583cf18ee2a9c970878f16721c145c68ba9152b10dc54a88f88f1f31dc55392e10dee1a2c31a866912da07148d9848526b6106c2118c810a0613fc58a812f00823e742348cb885172a9c3a992e1121a076405987b10b5e379c4b689c10c6a13d42628c2905161e3a8a7c841229e49623c7caa71fb2328c85384c5086e30a43c78289283d0fb63a992e119461ffc4a183ed161e183c5a243ed8ea64b848d583eca5c300f401d87b6a3571a2c7ec8e4f18ee1d4c7ac882519461bdc28d862b222a46cc0eb91ab16063b8c97051ab8ea63d647ec8ca3047608ac3c38ba91a2a256c25d89c9200a3cec8d58944a5c3328c3a9866925c21edc273935aa5c33f9c244828f235e051c5664e4f8ea63d644128ca3121a076405987b1007616bc315494395360f2482b462ba22a25b21f6c82519461d4c28d8b0114de396455383c922a21e1c9a7890d1fcd033607481570ffa2d8c57880cd02fb1b644a140cd96d203340be8751197a1d7c3ae88cd0d1618ac72783eca20f117c4884e4f9f4a4dfc5a5462b8ea21bdc0e291b303b21c144888b4b10da19a41e7848526b6108c640850309fe2c6c097804105b64c721f6cb3d14f62acc51d851b12da259c4ae83ed138625144c4806500d2131c30b80e703f20f3c0b7417d879e1a2c28d8a3b156629ec59e817d122221ec63b862b054e0fb23fdc5650b3d0a9e1a382a68c57244443d8c7714f62acc37b868b169625b433491b3091246bc9ad8ad909ce1edc221c28f09910fb659e8a7b156628ec88a86cb0ff60d7e2c388f482fb24340ec90330f661ec413485af1bce25b44e08f8f1dfa13d446980bf1ab218ac30b40cd96d22cf4583835f04561d7c3ae88cf119a1d441e48a7b156628ec28d868b0886243422e81d91636393c1f68269063a1e443dc8295012608dc5a5863d019a254468a804d0d96344a066c97d174a05f4066422b887608aa727cfa501262d2a221c3c914f62acc51d8fe687db1d7c3ae88cf03b2259c883894486bf2cf453d8ab314761a2c1e48fe7121a117c0ec87b1284e16bc27a896c82af03a43fe8df902ae0d7c5b283ed088631ac6c9c5f70cea4b82635c4b11b261002221caf516da2d946fc93231dbe2c7c48983630886115c7278c6b0316064c99d8ab986062ae2991cb4116ee244c487887b195a290c5418abb1fb23d648c9c40d23250fb61af8b6d01d22d940ab8df90ffa3d3c1f651a99a3629721f6cb770dee2bd41f690358bee4c8a1f6c8251fb21bdc5218a8315760dcc5a08f5907da0efc1e98add06c246a463b9115206a2d3a8d4ca4315062aec22b890d1e3e1ec45a785af22290fb628d83eca22b1c145c68ba913731b3488c88f887db2d047ac88251fb2290c5418abb0d1610341f6806b175231dc4e68b8d0e0a2d3c4dc90058016099c27c87b69eb3130c4208782937331dc2068a4315062aec4a68ba91a2a2e3479d91b303ae234c2428423235e26b456e80bf02850fb65a08a4315062aec48687b1222a429c26186cb27b10d7e0ab80e907da2bcc5b189b91eb22dc41af89129eb328fc53f8ab723d23adc6f28d450472161428cc1ab0a3126e65b18df90d1626e45b88f4f8db224e4788435f88ae48b41b084431c9e31ac0c9818b18fe32a45dc86df06060d7a4dcc837147e2adc8f48eb71bca351417c82330b0a06ac4af806b1346275424c8be5102e21dc21182c8893316ac89a43ed82ae03a43fe886f1eb20fb4487849910de25fc89d8ae689332a5c50f8af9087b47a475b8de51a8a34c4412910505f216140d590a687db37e428d83cf10de0dcc34580b3121e34c41f688f10932016c02c80ab00ba02a40568f7b09160d844bf822f083610f454f9195072e26e407183d7029243a224cd10503b216bc1338269007621bc6f38967133a272c4bf84991e9e234a1f6d1051a6221bc059826704d2243c1b991a9200a17dc37b868b07da150c56143ed83b216bc01d8de712ce26744e5849911a60fb47a7d40100d20b247a744998b5e18dc24c84f8a35344140ec85af1946099c134886f1a7a115c01d83730d16500c5c680ab015a2b0c245836112fe20dc20d91a9153d500e01d8f8f11a650041f6c3eb07da35149fb5401935e2674a01500590de2d145538eb71bca16149a74f5990de055c0748df90d162acc5789005280e34c498791050b5e115c6f393df135e393c16088191eb2125c2ab500581d22bc443781570ffa1a2c80285f7121e1bdc991c6750daa4c8c31450058a362cf453d8ab31476) (ReplayFast.packedGroup 6 0x2cd470e8b449413062c9a593fb0b251ac60748a09019a1bdc08982ad0d622c1a7cec5651bbd1ac65b4920905661ac49a5807f1a6a49f40c58f9d13fd1ac690482d70d62341c35f8d350d6e4d144ff819125b90ab637b82ac974706fc03f4a09819a2e8c2fb86090dee48243fc868b0daa30e49a28d3524fa0644174858125ba281401a89bd141228344e88a4d266b1d4c5c983c51a0e21047e48a95121a076422f87b10c7216bc4b646b191b22354416883110da1ac44888457083148263b9856d1caa43d46924c5b86c6482403f4ba382261bdc06687f90566316c5d1934b00fe035469a927d031628147cec8d527252e8e59f8b2f16e2130416b834f17463e7469a933514093e7616b8ba30d7e184c4668f9c98b7044c15986f7019a1fe43a982ad18b64d2c03f80d51a6a49f40c588d50bc217f465192e1272628244e88a4d14ae0084856914f104a31b488a539385be1efc9c9882c98b71d4c37b82870d160b5c1a78ba318b634d472f93358eea091c1b79334a5bb1dd487a801698b70b5c5d186bf25ba0ba41438a4b15162b0c59a8b45161e2fec2608c5b078a08d4309841b11a23cec50a91711e4e254468a93b38096160c29452dd9f3a4a0e6838b009f3b369c62dc315103e08bc1238bfb14190ab608982ad056717747ce42ad98b60ab415991a28b0310fc1a785809cbf282401a89bd13a2293452b83c514c9316e1b191970b0201fc9a5818b01aa34d420b82df0082010c618458185ae094c18a4509801e2412066c58118b621945dc884d1162033489c85088b0303342c08b2116f6316c47fc8350c0d16060668e5f019a316c458883515ee03a45b38b6f0ffa2144711884f0b024a0c47f8b0c8b0303a43fe8b6f16ce2bdc2c0818b26961e3458693b316f51e361b191970f19160637b818b269616040dc859298b7033496e85092276316a96ec17d18b7033462d8e5f9cbe2dbc7298b749cbf2bdc5ba8b6f10de25fc59080e916ce2dec37b83eb25ba397c5a8534d81de050a96ecb6f16ce2dd44378b7b1fb21d4c55f8a870e061c149a6845f171a267496e903305914b7641b88129cbf2dbc5ba886f0bfa150a62dc0e90ffa397c62d51a986d217dc8d4937125ba221444389f3032242f4a0752dd9d8228e43b992dca35311ac23489f30ad622149e3882e9cbf044c6c94c5b819a397c0748b6f0ffa46a49db4b9983260dc45cc8c5b08321c8416e80149d831dd41b78ec0a76f03a40668af716ce2c345bd8b6f27670f047ec8b4316f61d4c55f8a87148e3d646569366a6e30dc45cc51a995ee2d9c5a18b0d16f61d4c55f8a87148e0f048d48b510e063d647ec93679fce4d6e22f91929cbf03a408987fd1b26397a982c87909ee1ec272fc0cd01d22d9c5b78e5f0ff93f0613283b49cbf2bdc7e08e5f24ff3b7c59051a98e160fb2778c46b08d227ca72fc5df1de2465c99d8e5f0e221c344f993b705ba1dd43b9881f14713f068d48b7b16861bdc7ec8abf148e397c59093890d9a1b2c5d4845d0dee2afc5438c77122221ec5c6870507da2d4272fd19726760d8c93f8d3501aa397c51c856b0eea0b7c87a841703223f0293fd34b05ae2e8c40f841714721aa46ef41b7a4ae49fa0abc2d526e1033607487fd02ae03349828851116222cc7119257036d4a0e92b85f71c82043494141b78cea1d3c0db9064a60b4c14066534f9c8201fa982c11301d2364c3fe518f909e15942ed84d50dba167a546c0ab015a1222307ccf501aa4b148a08a8d26cd03360ab80e90ffa03343078af316c605f48c791a98bb63bc28c7cb71167e0f3c76f8b1d1226115c1b489430836465c47b88f91612433411d93fd0f0d183e0ab817d0c1d3f0e00a8fc28c1f033407481570ffa183c59e8b6915e2177c7788a7b15661ffc1e78edf121e2c6c43c887b081a244c22b846106d22e344b189b3130a250c20d919711ee23e458386cb108a08dc09d838701e207e2307c0cd0c1e2be45758a9714be287c487887910f61f8c29e8912a30b32b478389128f1f03441ce460f879e055c07487fd0bbe3bc4066878f0e16183c05480ad154e2aac14c85e3230a243a307cedf26fe1d4c9708ca30c1e2d1459c8b15229e3f647d2890f122621b422b8461171a0da45d4819b1c4601fc16b918f2179183e3a992e119461ffc48993051fb2183a3c7c0e902ae1ff4066878f23514cee8cb83631287104c208818b26451e3e3c78942a3533b7c9bf875325c2328c2ef8ef123522d1458a914f1fb2243c656891310da115c2308b8d06d22ea40cd8e2300fe3d9485e82d703262e8c52b51a98ea64b8465185df1de21ffc99d8fd90c1e46a299dc5df1de24c169bf875325c2328c3ff8cad122614f4307d34f0c1e2c3a29ed14f232503360ab817d01990a2e0628142819b033407481570ffa0a2c579853d16e147167bb8911063a0c9c14a453d879e14f2778c84f02263e7229ec6f70a360fb43f18b3f081a28fc53f8ab7169a1c0c38285e30a7a2ea488a898713920d1422f8489122207e41948299028204f430b8ef1237114f659f84c30d9614f2145c0cd01d2055c3fe828b15f22bac412914f152e297c50f86f70d161f8c72783ed18ee44545764a65904a453c20687e31c9e257c5d48c7713522e341a481cd09110fb62ef8669190204c498283ed10a222c48e244438ee629921f6c5fd26b6)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c55d82e90c121a2c99a46b1887e094c56441cf804203a406687f90d16073c5598a7b16c64cac5968b65071234c46d08e5e839f03a40108df9019a1fe434586b1039e251c5258a8b15862dc45bb8b35168a2c8c96e83891a6244145fd84c11a7a20ec75a49479bf20a1c999894706e64ccc6fc828714ca47a46a28de505f24ae2532d3331bf22cc45fd8cfd05f64e8a0e7c02101d237e406687f9050e073c5258a8b15862dc45bb8b35168a4b741c48d31220a2fec2608d3d1076489a0e7d333039e251e4a38e4f16622c2c67e90ad1c09073e99983730d16073c3668a651c9f20dc8758cfd154610f45974a659eb21bdc9a58d350d162aec5418a4316da2cc44128bfb19fa0bec4ad8e4f132231dc11f9115040a2d3c50885fd227d073e6f288f91662106c5fd822f039d1ac66fc82e90d6229945258a8b15862dc45bb8b35168a2c8c5fd84c11a7a0e2469891051d6b0c9c10385af214e3ad47ee4a6585d237e4143868b14ca0ba434593a386e637e414393db25724cce59f8b41154e28bc21e52b9a57243ac67e8aa3165e10f459852b98d9a3d6441b88f31576290c5b68b31163e34544ad8e4f104a2fec4cd899105da08fc1ad83f4a44f0c9c10390a71bce3ad67c794188d631a2c3588a8b15862dc45bb93a10c6a0e246988e5fa20a0c9c75a46b185d237e4143868b0d6229964a38a651c0a23dc3c290eb0f0606ac1bb858511a6182c5538fc89c0b20dc42088f31576290c5988b4109821b3465a8ba912a7254c4ec804b234129965848b0b16022a6c7279104928f379447c8b3116822c2c5fd84c106fa186a358c0790dee0a1c3458363087e094c0e786bf1a6a4cca0e7cde515762a0c5218b6d16622d04260861b01c60e7c1df8a64804300847118851116622c437b80e9019a1fe40e785f724ae503c35981b1205e45020e7c6f701bb4d2c3a2874b040206bc702868880431ac437b80e901ba0b4401081cf0bee495c913940e839f1ac4074802116362da406687f9165a2d8c53d8ab301ba044c37b8287167a397c58383550852341c79386bf15b20acc03f8201199e19b45a587030bc6234c3a881cf121a251a72fc0210d62037437b8e5ea44f1acc2b2807f030a06246e489fe9cbf033407482d102260acc9a5807f142a08544ff4a158ff209241b28dc903fa061466786b70bfa2852010c0dd02261ac43ff86f7019a1fe414382cb0042292c5458b71166a2d14591875317f64b7417d8e5f06e63c761aa82350f1e234c79d858913e2211a72fd2dd168a2cd45b8875317f60bec5618a4b0ffe1a2c15993c700fe16240cd8f34859717dc92b940f0d66159478e914080431ac406e80cd0ff20a1c01082ca9cab42b468a42cb85a2044c37b82b3269601fc10a819b0dee1a2c72a8e5f0eea37240c286b70bc217f4165835511a6073c3a9922c85972c2457f8b011536288c53182cb160539563458b1515fa289c5338a9f163a27b4856914f104a372468a8e4f038a31dc4b1402181ba1ac401080cc9b931dd472a862b8c56005a5d0d41912bd0b4600f8773257100861b981130dee1fe414382b3269601fc06a82d1004208563028dc880431bdc9a580d502260acc03f87f9042a00845d088a911561d143a58d6784021a225d0c7751caa0d9412487f91b1607f46678a158d12041c5d0402194ae281401a8a0d13a226f401082cb89821d4c8a788250e061e1c92c82fb222908560cd934b01aa1ffc2fe8229268a1adc913817108ba181c21187e312fe21041fc83f710da0c9410a82cb1b16268c4e889bd12bd18ae4438d8a85a3066c37b868b16262c545138a67153e2c742608753229e20943c3925905f6393c4af8c771326445411f8b17040a17f46e489ec81bb1ac437b80e9019a03745b48b1b156628ec17487ff031e2cf41688b071a0e444411586cb21b10b4658d82d101aa449c4bf93a313fd0b4635f932c81bb1ac437b80e9031e0372157c7730ada12bc6b38e90831f17dc03e86d518720354a169381246d037635886f7019a18ac06e82e90ffe1fe41438a4b15162dc459a8b4516461d4c5fd92dd031e1e3c587858906aa08d442388d31e7627c20c7cb2301aa449c4bf93a31499037631586b1019a28541a780790dee4ecc30286b7268a438c0c780dd27ce0b44227831505420abc1dc53b38dee03541a7868b050e113c1238e5f9cbe2812123c24705aa0c5250ac2530dee03541a7868b224e28543ba82d506ca3d949ff886d04ca2444059922ca24f094c30286b701a24ee250ac287007e281452b803513a226f4021912714c918ae17486b10ffe03343fc82870d7e18ac410878f94962a2c5b88b35168a2c3c3a984c117f6184c11a85e90bce251479d8a1513ea254430d884701e24eca315c68b019a0a1c3fc86b105d20dcc9e38253069e369c3c783150ee60b4472a862b00314f1e5258a8b15862dc459a8b4516461d4c2608bfb1ad6184c46890dd040e0824059890d0b6621ec1fe81d312d91e3e129834f05d21bdc3458da7062a0b5416893930c0a1e3c35e856b002a18ae0e2862b277f317458e462b8c564ede62e8b148c574edc3a992e1104a328c47a88410982421c3158e4f18ed4ede62e8b128f1f0d9c3c7539398ba27b2358c6f701d203343fc86b1106a214471181b70316164c96e8b688b2720d447a88f70d7e106c2c952dd96e2) (ReplayFast.packedGroup 6 0x1a2c3a98ca325c2164c635853d229e32b4487891306563ad43c6cedf15f914f636a85f70c5245040868e2300fe183c205c34f1fc10abe36a8229205e102a063c247042a008407480cd039e0acc3fc85f70daa100415780c716e1102e36a85f727e5031e5878ac31516292c36a890f122632b443d855d0cc219e45a98ae109e238cc1e584610c7e0b9c0638967204e04e40188944855f1fe42fb86d508021824143868b121e244c195855d0cc219e41578ab714fe28fc5848b4d15b642b41e58d07172616247e4853d1ce6234463642af921e244c19581cf0ea632b48a78ca30b26102c85682ae8b2702bc0548aab09e2149a157c4570daa17dc9a281cf0c121a2c1b48943083623dc47c88351f92066c03f82af217a50b49c1440b8ea64b8422b828715362c0c56684f11c66075404882e706d226a409f813d12861f8c20d8a548803100481790cb1c450ace2c082b2848f00840668247019a0854010840b0ff22bfc59a8b2f0ea6453c63590ad0daa2bfc59a8aa314d628ac30482870d1632b4487891310f6157433c8ad1079614f62198e5e881716040e782b3a4ae4cec62d807f081639043c68400842b008407480cd042a2dbc5b38b4316f61fe45998753195a13045fd8f590f060bec55f8a87148e243c489887b232508563ff802101d203343fc8287042a14f41598593165a2da459e8b1b160e10a41aa8f2715b2360c8d78b4a8b271ffc29e87530b26292c5458b35168a4b745918b0f17f60bec78e45938ffe164c656878f14de2a9c5178b1516020d54214914f1a0e29e44898fdd1e0e26740d481a1070a08d4191478f8ea632b42608bfb0052453c67e908725c2244c4218e0514ca2bf22c9ca2b14d62a8c5898b2715fe453c53c822b230914f655b8a3f165e2d8c59f8b71161242b4115890f12260cac1838d1513f621f42d885a724210c1e69988cd00dd0ace3fc82b3165a2da459e890f122621b422b8ec11b062d2c5cc89ff0ee615b41838e91105620cc0c582dd267e164a159c7ff0ff20a1c3a982b314962a2c5618b35168a4b7458784c117f608f411a878f0b12211c4f889f71e762e82159c7530ff20a1c345914f104a32b448982b319464b8429e8aa716023ad68568433078a397e68384611f92393e04881a525dd14f6651875309822fec67e908705f614f2702c22b046a345479d88d31a870dec30b42b3964e2bfc5518a6b145642b429e42158042085415993f712250ace10a802101d2251c159922d1225251e76f8b1a81bb037467e42b38566085401080cd0ff2073c6a1807f033632b4487891310f6251c76f8b14928f1d4c2608bfb0052453c67e908725c2210c78389469a870ba4656890f122621ec76f894694cb3c1c51cc6cd207d251e58a8a2714ce2a7c29e42b3842a008406682478ff23b7c58942158042244c22b933b039f213c08982b281bb210c29e402181d203343fc802116ce2ccc5bd80dd039e2d0c5328b74839f2dd45b38b7b036f130475b40dd80422dec37b80dd0bee073c58681b71642085492b940f01aa1acc2b2807f030a062451c8dc9106a444210ac0e90dee08520dbc6f7036e21448d441cf81ba17dc37b80cd0ff203a40e7925701aa1acc9fc8565269d073e06686f701ba073c074821590a2063a0e7c581036d03760108b7b01d22d9c5b780cd0ff22ccc5a1824701ba2c348568b21085213043a988f90d961e1c55f8a470ffe2a1c34581ce81bb03343fc86f701ba008406682470dee251c1688113269608524a3c021048e2dec06686f71642237c06a912714723d94156c86d12fd091e0108b7b019a1fe437b82ad048e037645888b310a203747114247848e482408982b3269601fc93e8d350316235451c87bf05be37240f0902d1059091e9048b0d019a0d3c12389471a0d285630d861301e6350a4a3d2090d7e34d42018a391eca372445488ab03221d2c0f090bc855b033437b8581055a22c445986b19412388a156c2ad019916064288580848f0b5c40f824714710856159807f142a085451c41cf89821d4c11582351a2a3cec67b88d306b22e94275849b0b56156a010c0e9019a1fe4143868b004237e40e78ab314f62d8c9958b2d062a2d920e7c02101d237e406687f9050e1a2c0e78a8b15862dc45bb8b3526de0c561c48d31220a0c9c2d78de709d607644b389af184a3484107826c839f073c01080e9062a03322aec5f70c5110f621f825306c60e5a18ac5f71bf21bdc3fc8315106a23d435f843d10d61644359443d906a1e14117843d14ca251a21ec07d24e90c5663587f90d16157418a86b11c0a20dca18883721d63514437843d220a204c1f78a9e9c0b1fe458f8a791c091ac692b87f91c8201fc532914102161ac41a193f124e638842414a79908610ae21588f68d634b142fb86f70ff21ac4124923d14210c563fc8c6b0aba1a2c174834f14f2381441b91e91a8a08bc20d83150582204c901890d271d38165b68b311c9e2c2a53cc25314ca1ac65988b6d0bee30f436a80550c5219845a784f11936099453c455d8bee1bdc3458a6516da2cc43589257281e34d4359913f03160644508807f0aba005c1a682711c0a2c2c8568e4f94862a0c55d86092669381612491410216015453c46b194ca1ac44a34a658bee182437b88370a8643ac4378875156e29fc9078b2e928f2db45988b0b1486)) (q (ReplayFast.packedGroup 6 0x1c3c490490781d628d2413d3cb22811fee3a98bf9146a1e0a3cccfed26151ac637189d312051abe08490648a330f14584417d88ba10741aa8798821f17f41b08f2d1a023c7c38e8721191903a603589e50da1029616f822c80ef1dd41164021804202943fc8b3700ee05f437b80e916fa2dcc35785f70dbe472420d8519116222ec08986b1162250ac98488d106aa342c5928b5513a61fec08746b19e9e01da28cc6df0a311abe01080a50ff22cdc766817c814b0084074807715f602945b5460f9be62402052cf4f162224e476e8907164901de03b802102fa1c3438892cb069a1fe459b8b730e162d542788b7d16fe1bdc0748b6b0ea6209c8208c6b1a1621b42f088d105c20294588942b08664c22052d43f0c5201547f0883507aa1ac203bc02100ee2c945bf80e90ffa05f45b58b730ea6108c47c88f7108631ac3858d9316aa2c945b98a8f149e2b1c3458b4705c2183a03bc0e90ffa00840be8b6b16e61d4c6358b7f1b261c3438892cb0e162d5457d86f716d61d4c5a382e11af218fc27a80a5039e01dc8cb86ae80ef2dac7ac8afb16fa0f3c5478a4f158e2c449a08d070c2201da052cb6b0ea63d645478a4f158e3af420688d3018a0292357c363039e0b7420b8c5b0d5e062c20048278e1a1c4496586bf0d461b6c9a584011549208e33e8a2c8d632dcc3a987851c9224fa307c75311a60d6c1ae8f590d9a345467b86b1174a3adc51244039e7634245d2418f909e3e720bec02101d22dac5b98753031e100c30786d9164a106c5be8823162250ac1aa8f4d07022bec0718c6b24c2450458887f9166e2d1c0be8b2506aa2a3c5278ac716f2234c3068b9e90473d3c0c746b18976182c469835d06b62e92307d13b031d100e0c7823f9272353a0c7c02101d22dac5b98b7f031e106c6a28b7908064d9411f844f11f223dc2fb86bf106a0354359811322b2183c8a092c510da209c4118393143208b413280b288072dfc20d8d4516f228ac20188b111660c4c358440396fe106c6a28b7901aa34d450c82df080637240c88ac188d61062515cb7f07db106c165c6bf11f1063e0108b7f01d228ac5928607106a3af411f8113031e0b2a11fc0e900422dac5bf8b250c0e210c4208ebd084635145b98753151e293c563868b168e103468a895b12fa26441f687fd166e0a1c2608bfb1582381411f4ac1800e0d6c104942487db33dc5a38753151e293c34583ed16aa0b849318c1706ba0d6c2ad8ba5097613d424d4a2b81d200845158ac101d200845528b7f1d7a23dc0d5843517262c445b98b990c1203a40108b6b16e61d4c5278ac70d1640d47e48d33166d2e665528b7f07d62dac3a98a4f158e1a2c5a386cb1a2a266c67b8ba116f22dac3a98afb261e2e625d0cb4716fe3af45b587f919fa2cda5cccb7f0d962de475e8b6b0ea64d2425d860b18261e1410582c91026205c4388556958334d406a8a1905be0dbc65c841703ce062c7118dc894572dfc35f8aa518ba28ac5924aa596fe3af447a4a2b8db64d2c7118a2b05ae48244428887103e4b2c50c819114cb0dbc20b4a2b85ae48247b2881f1431250e36c890111664fec63f49078db244e23c7c337082514f636f8cf30a333bd44808c7f1be606cc98591408803388c4438eda862b3cf446942af81e2186a087c6df0bee44e44588113120e32a43149141088e199c08780cd9b0a2b02063c99b064100861578021018e44eca1c40c7855e008406687f901d21b64063831516ca2d8c9ef9104862b0fac5b28b2d26562d8c5598df90d160e2469893531ca6441419385af09d6379c2fe899d135e1acc690854d06420bc440840c781d203343fc8021055e1b642008315018e2db45978df9167e33f441a8b1d12723d3c4848b0908360d54916906e862b0abc20080e9019a1fe401086d91bf20a1c345853d0f1e21bc28c85f719ea4f8471a9141116206c49c0890721c6482c20d92e10712394c1328315077602ac05683bf09151466345886f25c21464729478f8a7a0abc07480210db21e3c063c5f7018d1e3e6fc8f87168114f606687f9055e2cc420094432209100601086d90801146618a8aa7081713048434401927244e2157c17d0041091e20e83c50905037658b83551605031e49c8e34804303a406687f90042031c06e93a126a637e41238ab714fe28fc5978b6d1a6608546f285191a89091e6fc8287048e32b415784f11c66045c01c914f2082328c10a8593104a34c464d891304ca115c0ea83bb01222e341df83d513522ea490193dd08660ace0d28a54855f394c5a742479ca62cc206ec0c7004203343fc80e901ba03a4157421590861e1409fc2f911ed0376a03813f1bf203745978b6d19fe2cfa09fd36f121d03766fc890f122632b4437887b15762a0c5218b3101ba2d0209cc36b1549031e063802124fe03343fc80c716662dbc07482150daa17dc0e7802116ce10041598b0d0daa1d4c6568abf150e243c489886d10f61574230895d13c62dec304868b1a66341c5c986cf106a066c8d4840b00fd031e07480c7004203343fc8215165a2d8c53d8ab314760abc5a584f11c66045c8208913195a342c813887b08ae075417388cd11a217bc4ae89670f6e25144bd8265040e3ef409c813f07760e0c1ea8b06818f031c0108913048e085407480cd0ff20abc91693f7039e243c4368609050e) (ReplayFast.packedGroup 6 0x40145804e4187ce23ba71ac45d1d6d286e5668ae31436296c5498fe6944324ec5104e078612232a5f0c93b036e056c5f08de927aa2244342847517a248049758e350d56005452b807320d52e063b3884b0f3e1e847ff8255049648ca524c25117d91c7e7ff9415149220c20b1c163071b19ac0db8c0482c72e045a281b70e3e2d4c5b48b711276058c8158b3482c724ec34088ef02c60e3238fcb81126224849ea871e9be30f644734d03a30a2c4a61bcb0915e62b6c8c28b2e970324ec0db8e0722b2464c49d81b707b20f741ef8b8116362bf45738acf230a28845894b81a2b249e41ef83dd07b2464c61b8b63169a2c245798adb230a2e0459784b10d0237c261bd15907b2108c1ee9193186e29f45838af119a70d5480d4c37927606dc472915907b2108c1ee8a6922b20f7434083d907be464c1df8c371a062b3457f90df15c930de49d815b186e39020b1c93b0bbe334c3a2816321a2152424e93e2871b24ec2ef874d0e8a06ec9a582030142027c1c691a99196232442888a0a3272c5459e83d907ba44528c2c3c7005945660db91bc9a070d542118c1d06aa340c5718a5b1526401622e8fe69d6f0f0c7f34d6d82220e641cd93651d6d19261b086050c0619248028d6ca0571d4c2608dad20561e0c43691f09797232c19988a0822303440d88110958b19cc562494386a623445e583988b6f06cc0dc8dfb0d7216dc3a5423f825e471a0dbc1b702ba24d44a1823ea27f2cdc1708bbea1c724d46178bb91e211bce37989048e471c8c57050db8bee1b5433b86289af70d946bd50cba82e29d27b2c4c1166d3506184830b073934fe00a8d3e83bb08bc6a041b782ba07740db90e302ba1fa43fb8b99a74e2c720dbc15d03ba05743f481b7186e2e645b58753164a1fd43fb893b1eca0b8481a8ef316212e660ae81dd17322d140ae87e916d21d4c3fa8b23036e1fdc49d8f6516a6178c81a8ef3161d2e660ae81dd02ba1fd40db8f650fd21fdc5cc8a3b14f62acc57890cb160e4f7c1e08fe6a1971fa486d4b9982ba1fd47b287f721c62e645138a9f162e2b9c58a935914ce2c4c57e84c11fb20f043098fa50d964d9a5ccc7530fea2e643fb91150846432c534caed14d22c0a865c4c10ea624ec3fb85e3224e432c86f8b8115c9449e3428c84a22b2bac76e8b00a1c706dc0ae87e90fea3d9486dc93b0fee40d664383d90a6a1a143028603206a30b2865cef3159941a61cb822f17f540d632490058436010a661d06915d914d61ec8ead06c2330c46d91c70ee6505a0dbc15d127605740db85f70daa19dc3a286291166044a0dbc15d0fd21fd429a8b6316da2cfc59781b716e114d60ae87e90a6a1fdc3fa8f65200a2d4c5bf8b3516d213c49b78c9ea00b401459b903516254016802903fa6a62daa802d03f098206dc5bc8a4315062aec57a8b4f1c423f648028fa511ee21048658c870d0a4eaa865cfdd07824d9a81fcb15168e219c4bf50359f3a25fa0eec5f70daa30e433b936b03ba18b27b2c66b0bfa320432b806d1ec940b65aa886f169d40166fc86389fbb480c5884f9d966221bc59b4f87a6562daa433cb4110de2d1a29ac15d125e2484448886d27aa14d449287e90fea11d45e892eb1b7a4ac400a8a0d1b5a27fa371c8670dc624027b2c6b324761af2483c0f3120d3cf612c87a49e3b095c9dc4edb88e624a2766c3d115993ade1878bff836601fa18ccfd51a2e48c20e3c483090a0c640e38bfe9d6b04c48674e8d8b0a401272fcb070ea62c22702c3d7026531ae10087468e3f1c7c4924c5b88462c6a48ecbb3060a114a3cbc1e103d605b2391cb4516a6344c587415d804205743cb87230e4a3584010891d27d91e5e62d815d80421c3c010815d236107760ee938082bb00840ae8c6b0f2e14d43f58e051c8311d42398e409c93163c35e4e41a7aa248495880151b7a005c00c886d142236845064e359faa10a49184e059106212c6e44cf599ea45040f393809b931d9c9b6882d14921e926c9c891124535861b48d609acf2adc2c98aa29ac311b494492449a7f005c00c89fe8d4b49b45dc8865088a2ec20aec0210e1e00845d0815c8a7f20ec52e44958d4a12520aec02118d6057438786d90a7d2e665938b2915fe28ae2f18ef291332c7458b8b1326b2342a29fc92111462eb20aecc6b14560084387815d0a7e1afc9ed93d51b2514fe2ef870f0a7e4ca434193d521b601ec0d78dfa82bb008463585350e1e05745b88b69166a2d4c6b08dac82bb22640108c6b0a6a1ff43878a2b1bf24f6c35f8b991a7e1adc35c88d90c0624849ea857111564d94994874b0d1205749be4d3f804228ac63588990a6a4f6c35f870f27aa24848d888ab1122079c994874b002a359c0ca4b99a7b61afc5cc86b70bc2180c30288d327aa46c49008bd100e52e660b893d5124246c4448845703ce3f5465d92308a6b1c3c2fe8c75173214d474693d5112219a469f489980421c3c63585f70daa30e49aa86b3205e18c49c081e703ba22644934d93924246c438fc89108ea422229ac71f03d6079c29a86bc9a13132402483488a6b14d49254b9f802a00645cf4cff8db23bd2654c8831241053e3b9856d029d328e41688d7083131ae499802098b700845d0c46d23612e7e9c98a4c97331c7c49044438c06110a552cc5d162d28b609180409457008450cc9331106))) (q (q (ReplayFast.packedGroup 6 0x64c6a78d7c94fb29f493044a39276391489387e922762e049d980a30bae4afc2e18a1b0dae1b6c9a58ca711960c247048bef094613729d9d13b17021fa449d8e451be2400c89393b308ae11a48cc8019002a284496591051b794ece9b88e870266480253ed2b1141a360c6de417d82fa29f27bfc76705ae3dfc41853ab986e2d8a9d1c36907ba429464683b69a9f15c485e8d4ea5ef4e5c3cf859100fd49f69a5927c9d0f35341b48d270ed23a1c97b53a1a36612129cbc7a306221e7a9c8d00903224dc43df8098a013027c0509008a71f09641ce4b818322027c1b4846b185e106485e9371082604949a59281289202645c08223213a02c46a7c07b08a91ac649b86d91a9e1ac422389d30b2e2f543a5874528a61a14101538588da24926c2ca7511b6361495053838ed236ca9bec867167d36361b88193002a03843c781bd1b194dce5218a8315761ed29b6ca3b14f62acc3da536b808a010432f4e4d8cde39329aac47728754d3e1a6827705794d265b88b69268b1d4c5fd4d4d8ed635323c7c78f082d4d0e46588c106660d429a0c83716154cfe1a682bc9ff30dbc7fc5335883a41aa999cc0b191a317a722c3dd1c8943fe35e90ff0d6d4c769da865ea61f4d0c5b1522f8e3a1c8400b922ea1870da423490c2a60f17f432b806d0d654bf61898454998f04a466352f18b36139296ec04100860ee27c4c6730bfa3e2409480930e3a352c32d50698ea641a20c7c3630eea0b7c96e931d110a005c0c88417031e465a96ec88705ba4c7271fc85f1c7d4b6603c825917dd4b561b1919723460e6412c810700fd4b169ea90889bd736bc86783691bd54ae685e82e2979313d45e452918962149293ac7e9128d43063a88d26a14b0da46af46b18d622402804c56d1a493cc627a84c4941f283c27d4c2f86d20edc85283bc9787244c487845710da3b025dcc77317851a1e1ef868720392e062b682df013129f653e8b81127625925c0ca7d02c61c3c37b893b1be237dc3fa90351e6129f60b1870f16221bdc3c646f3925630bc5dc86f31759251e3b390089287250c469438d87b64b9a0bec17d0dee1c44386870f21820e3458e92310ea61d6c58d8b1f06e64a444a3438d94fa1b6449b838d1dea37e253ec70f0dee49d437b870f06e61d4c3ad8a7d128f4ae44a387e917024fc448952b996d62de43f48b8094fb1c3c38687110d021d6c3a9875106e624ec3fa88ef257229f496288351096181c5bb52c58d0224ec3fa88ef0bbe332446587a1002e0c24154825a94fb1d4c5b48ab314f628ec71a8a7ca5734b2c5b58b792523212c66450c182fa1c3c37b90c124eb2c7476f8b72a18305f4387870d0e221bdc93a8b1724622c9458a837325221b6449b8901120a0c4c22681b921822c4c1c6884d16364c446d650c1926e4302948d2911b062c4a948cb2322ae3322944c45d122d430634090c0a4eb05f438786f724ea28ac76f8b54a50b41ac5714cc992761fd42ef8cc8a4ff0ccc4655279a0d62b6293acedf168d364e2398d92a4c3005400c92609b2724bc6c94a0d802a006400b8a0ca4c3005c52b524b926a37da534c41d14d1491620e835520d63b745655239925e37da6e4c30b118d0e3649a87e9071a23920dbcfa70ff505f60b18b6f24721d6c5ba875316ce1d4459081b7109637240be8b7c9d1f1a0c2ef8e8ea47b34544ad8ba5132203ac1c08385078209026e4c84b1266220c49388c1105637242ef8ffea477116c7f1523982c62c845a18a2b16a148ce07986148c9317f4324423f803608fa917c72127094836239920ca40b1dcc90252298bca4a12911c36d24453b269838ec8a44f24e46178e291e2131c62d98c709e1321d47845109815a442271dd0eb1c75282603c8a08847f0db411f50dd805243720a8c36302a148862fa9390a41f17d49cb520d913e4b623ded0cf0f793e2e3938f8aa1770d8c85d482980fa20a2905c62727dd48260f7922ea40b23549b952018c06504a8f8c01f25f947263ad930ea3834b540b451bd88da48e2357c6790d5d043e1eb810e880301e420041db91aa076a75dc3551d75354e3b88d52a33b17d490251938eca48328c5c71525e145663b592208c770f2431d4f1985063c62763c7751d8d447e387911e8abb1b7c2ae44998af2126289ac3652521438e0519228a1bf15e489a4f8d8c4e4702735c7651cd5281e3288a069a3f127c68f402f862600ba7aec0ab015a122a67fc8531f191c7e05e83228dc71e7c38f87a08b6f37e4469416382c624d467f81630a73438c49a86d91a9e240471385b718fd0e3649a8f5d10ba0e34480876917720c3c1858e090a72232a1c6c6e310ba322a0b1c38d02c540ae1d288da9287369c4a14eb784ae2b22691c5ef1a453906128918a9adb16643cf4163836e058c5f0c93b1be1058e0b18b23161e10741aa8b45036e24ec6fb8ab715f2406c5704b819702400a5efc6851c81058e0db816307b20d846f88ab70c9223ac6b6919c956f1a145ef4a1b8e96502435c416382c606dc49d8be114423bbc6fb88e7077e400c75b8a1b163a28fc53f8ab716122dcc71a8ada9d6f2c5c5198aab14e62c0c5aa8e3515a9286e50d8b2516264d4458f4a1b94363ada801c76710961e7c3d08fff2005286e2118a1b200a2bfc5858fdd1b4140161aa906a94372b8c22e8a1a9d6f28bc5538a6f168e) (ReplayFast.packedGroup 6 0x4b9c77153d38c0e2c529d1c7d527454f2e5a08b3d1a8a2d12534ca691605357658990f11ab94eb676e8aeaa7471d948ad53978eaa3bca845c7e721151a8e92b86a3080122de45b832d10594e560a38a92a72309cc1de525d84f649729bbc1e7262f4c5c35e537187b601449a7536b9536415c54b533780a247322ddcc2916d1065603f85bb032949260179248a6532da464f8b70a2931fcc8a4531d8fb21d949cb53178b7e129487f456180f6158404c8194a2c709448b1530f8ee21f3297ecb770eaa2da295cc0530a8940363f382b6881328642044cf584b23d5a2ddc6df10b64032237c3d7076d10262fb870f0daa1acc20489332572175c6fa8cf5124910263878c39032217dc36a86b312664ae42ee85d70ae216ec2378408a57324cc61c86d526521d2c33c94208a3f139c28f931c857f0d3c12982bea54323cc241527da2022c3a92dc76b049e1e82900c34f057e0c44462516596d22c3c8858af8a27f4a3c32f512d9dc60e02880cfe3164543565ba8b67106e2dea852c5010a81422e13c87d0a06b0d8c74b843f0606105a801c36b266d28163a8875b200228127cec3c115953e268458ea78d7e37923c9c7930225225e44b912c9d332fb4792825b00fa137273cc27b07ba41b471c4d7d926e23924abc443094a1922251d2a114e90f9644b88328087056c02189570ede1dc43b683e5032207bc72443e582b61f744ab87650ede010c385870d12762adc2518df107ca037c288888d0a870a0c3e843e582b6010c4ab87330a861c343b2876d0ee21dbc46b868111ca23ac49b8e790f8a011492d81931afa1e3c7a485710a960f945ec4e798a92150401f84511af9392604f809906e230ba6c2cceb002d255e021815b0fba367c6c28ceb12ae005a6e1c8351ea5367e2e285c90f9530be95c8418976b0ccc19787cc8e671ccc39c88e48d630cd419c87cc8a871cb439888e48087056c617893b0fba2394340866b11ce1ac43b687650ee21dbc46a8d9f176a14446e18043149a27fc3e8886d0a85367e49d87dd0146027444585d726e24afc1d383a9214930be0ad8c2f0fba24ec44585d708862324460830d26961d2c3a286b90d0a50826c6c50f22c930be0ad87dd127630bc6c2801f19d6005c0c890ff0bfa239434085111aa136160ad87dd1702349a651c73b11c930be49d87dd11023d0c61b927d1b1a17f46174c3785ae21444164c2f91ca1a04288481fa3d2207a5dac193176a34d25efc7c911892f6603d8e9885a70b4c20b4bb59c922ed25c0c6030c0a282250dc649191a2f8c3e64a09808601143e7493f8b8616fc6a948bf8032005c9b5481f9ede2cc23bbcb47166e2c4457d8ae3230a2daa324c7cf20b21f2a221c5c30b7e1f2a0b1c7cd0b8e1f3a0adc4430e1e058c236815a8947128c32446a99f3a2cba324d0cf2745145e49d87f717bd128e1ee90c28887033438581630e1617f48b2924300da1af449d866b01263e246a59421080b175c3a643ed9c4620ba066c0cd044b1a0449d8c7c844307843a6417d8eb6204a066c8dd019a05f20e7c40516c9037e38687112771033649d80df1d0e0884112893b019a0ce419f833d09450336112846907da0894051851701be24ec221873311ca073c06f8df9044a027c0518e8712760da489388e927660efc0668ea7077a099449f930f080a0e2461b8b3e88870fb411280a30a2e44ec06f893b0eee073c04f80a3227624ec1b491272766033475383bd066a0cbc20884190c92231a0e7c2dd039e1aa49d68ca30326110a3bbc8c911820cb41a586a921aa21ac97e85910b36104440f88d711b20dbc9f246a9909e388c272818b262e110a251c369224e0ef46dd841887db089423486a9044a028c28b80df26e2128c9bb84432276037c9b88225013e028c743893b06d2449c9e3813324020ef4693833504fa1ddc256841107da1aca251c09f1276128c9a582cf0696231c0178d9e8d531aa411244439d82110c04d46a9813e44ec49d8369224e11a49b88133077a0cd419784110832230c324c18b25f9089674380df12760894110c363224e40d41ec8649185a349c1108d84844b44ec06f8e87272230bc35488ab10da089422b893b224e2e049dc85c314361afc4888b47227e2daa354c0df1d0e4e44617913b12760da48938b812772175c45f88c706a20c2c03c83010d5122fe2eb913b170224ec8938369141243545ec92fd0d53080c20b91010d521a9c9e98d2709521452112ce87272230bc49d9371044a22ac80184a3269622fc1b491271a4e04cc1de82270509089606f8e8727220892251c4a30d0a1d125ecce7917b2007c00b851527a528265048e22844b44ec9b8893b06d2449c5c09281277204cc2eb83bd0946231c142802f04494e4637b870d0e2229f2617c93b1be244ec06f8e87272224ec5c08c2f08ae4ee42eb92bf10da24449ca53c7968a2da459a8b0f15f2461457053b98d563f0c69f8a0d24c246147ea4c2f97020da449d937102660ef461782851b5e062c11285d725fa115418588caa72324ec893528186a20c041858410a00702849c888a09d0f24ec6fb4e67862209826c6d34b2501353e00f8f2489471d2ca1082030d6e06e473340df8fd244ec49d91271c8a37c447288e72006128c37b870d0e221cb453e846927663a1c6a780df1b194ece50392009a9f0da46938e870ed2)) (q (ReplayFast.packedGroup 6 0x1cc53e89f328ea293422b90cf1b5e10741dd83bd07b64c865209320a8eb33a49658229156217ac22b828714fa27cc00c8017002a00d48678daf28ea27b42118607077630c42b083bf07b60c6403986ab05f6234c84c8bb728ef24f46de547599d237ac965547393a226f4683807308662e4c36486c706fe0bec68a4ce98032005c00a90cf1b5e382c67449dd93ba162468a86cf05f635c2a34c5eb0df63b9c31f84970ab133a600c8017002a00d44de89d114fa27cc674908925ba4f761438560a5bb0f147f34e0b88ae36a622e8da913d933a600c8017002a382c674886d25b9382e22e946899d324e400c8a7d13e6242c7058dbd220a1bcc42692271faa0f149ee8ab12396244c95886f7117e235467453dd92721b6401089091186106c88952dd8032005c00a897f28d1382e00b8019002a01146d787e11bb21f42622c0170032005402290cf0bd617949588c4514ad35862ef87f90a912ede3a88017003200540228daf11261f3c37987db0eaa27fa42dcbb710b529f68678daf18163f5400b8019002a27444de803528ea1aac1e18a7d127619dc6fb88e51f861fa44ff8d612596382c1b4913b077a422422b8fe69c17006400b80151c15358600c8017002a3584705cedd13d929f649d80170032005452b947725ba0f748678daf18163f54a3a86ab01e20f0c53e92b11c16005c00c801514ae3f0c8678daf18163f5450691cf1a7e4ee63f48c3494fb005c00c801514ae51dc96e83dd28ea433c6d78c0b008a00fc53e93dd28e64ee253ec6352596056c55886fb002e006400a8045007e29f4a39c68128e551de8678daf18163f54a3a86ab0032005c00a892f1ac201cc99a89eca8eb0f7c5fb92dca6ab1ba477a52dd8032005c00a92dd06d24d52a39c7f5199951c6084820102cd51be374862ca8db0f142b0546b8cea1ba47d74ce999d220aaa34d13b13d9519e2f6876111a5519633485070cb93ea633c8fa8a84f0d8485c5403824e048c6c28040a44719540f68648a2b3014c2a543a791a20f2c1c043a1874e0e8422b8d17083a0d5411783f507020b04071937b0ee208b2504cb830a1a09ec3ed876502c64fe49118a0906d638dc8ac8eb4a73b47340508ed724171d143a681bb04053ede2e385488abb00cc316449f96c23edc905855c805f00bc0e08773093d48a601781c10ee61e9424fc599093e4e7403f4bdd8bf2134c318802f0f49201e5578229158d0de62f2918911ea184c17e81a70b0e34544a6806b12ea27144fc880717ba03d41bc9403284e234a5eec009017e2f72403c5e50c26161c26084b3108a500c07a80bf017a234c4039228a807184c2c38fa728062e92a31c009017a48a483d94618b561562a2fc67720c94f8621093e0a8bb48ac415545ba4be433aa2cc21b28ad2e0646a860317020a04146545794ea033c25142e185c208a4721ce43275e2ce2a2acb1b1646351458f4ebd9d7a2dfaa28cb5716be20dc5ad544fa30e185ca26cb3509822da2721d3af1c852f863ee8be0a8972ed466e53dda80e222c9ee54498e2e19ac32c41fb824a07ec0838164a71b1c543a250a9a17a42a420942d386de0b4a847c6650bea423c5f952e98bea18bc97480cf003a2fcc9c6865a90b7241442d8e28a88742cc5fd536182524d82a1dc27b182950e642e8dcaa86313ac2778b8ea85b123c27c4445920624042228e28a8532e942188d14a84f387c3b08844a80742ac1ab8dc710894fbe3f288e6a7cf1db49ecc7e51cf107760ee86168c4b14b426e85110c4a413a221c4430ae134a62418485068a34a29eac501099a15126d1c0b317f221b46d153af8bca178c5a45369849209cc15d52c587960d640728382a4c347a411a8b9b0eaa37946a28e8d06ee10ec469895b1e6e3f2288fc0bf034e2e7284ec351065a0cc42084f658dda003a51aca350c2d31d63618d1298672c848888b0c955324e48994a918592205a50ccb471eca2daa502d3e7168508a650c82288e4b214454888c28e1f09643d04561a19e36bc9ec44098d962ea2114c93327aa24cc9d7870f045217f463a9403117d08a649993af04521c94379422984522aa44998409275e1c3c6198725124224949189261003236bc8678015002e4ac46de886d08ae108c4e889bd006a158450288d907720efc93188f7152a0d741ad8a1117922512619c9330e1e30ca554c9330e1e4e12508c83d107e256a379c019002a005c50846a583f21222114d3af126608a439292c484534ebc387911f0db2249484e8be30d4a2aa411485c3219d1a9684e93af08121a9463290470de64fbc930509d8e1e249436c81e726d22f5484e5425883a3d8491e53af8e1e24cc2398924a1ff4ebc63a4dfd913e2482392c7251bf943be25285108ac3005487f90ef002a15842b852bba57647b2a09c19121fd502643088c4a80f1d943ea87caa2fb09d48be54038bfa07ac0f39317155122fe00a88bea80305ec1fd53ff8bc2234a975c47525d6005496e53fd8ee229d29fdc2570f4d0c0e18182e288df0d8423753f984f64be2237c12508dd4fce01e8039237229ca9f7d2b1002a006400b92311a7e3f542f1939714214fb63b8827502c54f9e59984c116cd484e3b29212a7cb212c3b38d56a7c72fbc12a807e9c0b0d841da8e0507794f8620f8ba8a7bb1f5c3b28648a7b33f546188fc29b8b00e46e252e7877e) (q (ReplayFast.packedGroup 6 0x1140108dbd18422834444940713fe36d446b88d51126247c3e8822915621bcc4e889bd006a06546f291e9106e34cc6a28fd50d7e06ac361822f047208cc759841b1a2a256c52b84b5073a2e9479b943f01c6234c3558071818a4a7a01fc0211b7a005c00c8015008a433c6d7803f10da01c451e86f280e329f44f98071211200546d780170032433c0108dbd1c16244c37b803f10da1ef49588705008a1f442b08fc3079e2a5415389d1137a00d488e8d150faa1f7c4ff8a0d0eaa34ca0cac7d502b227fa08ec6cb107a23d2038c071004236f44408071004236f400a8daf002e00640228a3c80e300546d780170032433c0108dbd1c161584022803f10da1f443ea87df13fe283448986f70f7a4ac48e589df12723d3c29e84e10982295a01fc97f122201c44f640218032005400b8daf0042115c86783191b524b2a010c019002a005c53e831925961ea4022803f1226244463b811d08124ac48e589df004206543d584f124c628344298a56832b1ea418c8a7d002a005c00c92cb1226244463b811d08124ac48e589df004221ec4e880350e0a2e34022803f137a065450685df10a6473452b868324c646e4355875f0eba04644cb419586324b2c53e89f30ac23f0c1e7891110f631dc00c8017002a00d44e88913023a1024958870512ba262488286f32396277c4b186f7007e26f48678a410d5622fc52b8c390daa17dc61e86790d663f54a3885651fce065452648bf879e446c82981f91a2a0d1c244440986324b2c43d86f70032005400b85611f8601144e88035219e197445f86690cda17842fe8a0d0d56234c55880490f561c04173411d86324b2c00c8015002e15847e1891110f6244c37b8c77008a274401a90cf08121ebc08e92b10cba22fc334866d0bfa28343558ab10e02290208ec017003200545cf8a5714fa15847e183192596244420487af11a2233c43d886d18ee244c88287a9008a274401f89bd006a472c38291b913be2e344ae80c5004226bc4bd8eed023a290450685df0a8a4afc25889391ad6126c84486cb0ab52e7e53e85611f860c64965891108121ebc4688019002a005c43d89130dee31dc3d4804513a200fc01a920f2562472c382864313be2574062802112f604744298a0d148301241734409919e29f418c92cb0032005400b89130dee1ea4022803f0f6e102452b920f2562472c27889df141a0084429440994fa27cc46785611f860f3c18c92cb0f6e006400a8017122221ec63b89130f5201144e8803f137a00d452092b12236472c27884f50e0a277c50687b3171a00842ef8fd50a8a489c25890891ad60a9c2044a4194fa27cc46785611f860f3c18c92cb0f6e23441a98019002a005c48986f7008a27444de8035219e36bc32e88bf077a19a433685fd08ee2834355913b156213ac024929d2112461c8c492c7041601bc88f493d995a21e42d787b88f67233c1ab8359128a3bb44b3887b0f65214e33a8ccc8633433c1148ab10032005c00a83190bd64ac42f28c4114ad10962b08fc314fa0f3c4f943198032005c00a822915620c648448deb176e295c3618b9e8633006400b8015063227fc3a984251faa01cc46944258032005c00a831913fe109441a884d17f21bcc1178c1306a624ac78893bb18fd10964968bad1eca240a18cc319002e006400a8a412276293218cc017003200545208a4d14fa27cc2b08fc3127a295c1148ab10bca1de44e889bd006a27b41e792271faa0c644298073084a08c425888d30c261d74360942490a7005c00c8015127a295c53e89f3148229341148ab10bca3f5418c8073045e234c3a8875b0f4a214c3794a41802e006400a893d14ae08a455886c31bd6290249ec93d21122ede6f58a7d13e608a455885611f86006400b801513a226f401a90cf1b5e27b462092b10bd6304452086c70d920f3c2118bb71c0a0d8422b92eb0906121415383d7068a345435581f512c52ede00c8015002e27b42118a7d13e615847e183cf04522ac44e889bd006a3f5418c807328e610941188c1311a6266c3ae8eff0645290600c8015002e4e4a49ec5610032005c00a8a4104522ac43d490cf1bd627b48e3892d0ac229f476486f30eb649c47ea83e9188a3bca2b0c017003200540228daf0ac234fca368dbd27ba4c849368ce92596006400b801500e629f44f9918306e608a45588287006a2edc2f58deb13da0c6420e8fe311a60e0405e893c976f005c00c8015176e295c6749479259551b63ed87650f9d49b61438a7d28da27ca2b0d32119d24b2c1148ab1050e29f44f98019002e005493690890ac227444de8035078a01cc8c18d0708662e4c54a86c706fe43344ad82351e6e234a936c017003200545db8a570dd233a49658019002e00545db8a57125649c47ea8cf324da3bd45d689ed1c4e1bcc6f987550ef2006491b85e11de52ede67492cb04522ac42f28a7d13e64c841438019002e005401a90cf1b5e37ac4f6856118620f14039841d11a60c641c09183176e03aca3b532199d24b2c1148ab10032005c00a9321211251d452b86c31bd64e4aa3acce9259651d4a3cd2b1219e3102990cce9259637ac53e845719d24b2c14389f3219e006400b8daf002a27b41dd8561077a0f6c039841d264151d6143856119d24b2c00b8019002a51d46f589ec90b7216c222547599d24b2c00c8017002a) (ReplayFast.packedGroup 6 0x1fc2cc85951c120aa49a144ad895a240290fc85d0fd224d446588e50e7624024dac5ab0592268c4da80910e02126271fc7eb1c7d481647c869b083605c420a51f395ea20dc57851a989a61e928cdc75f11a608443db517b80623a4ca1483868f831ba43e051499d823b22524c01f0ed62922806c4d100fd3e0e1848350819f4aac00e80cf286639fa1f8c76507e13c561a888c486cf0d941b380989927041c6494e67927238a49a189090bba003a649c3d7073131864fc884890d3240c48288691c51040608080988e3314ac99345378e3214da562c9cf1a991fc608b91de8e6b1d9c4258f148e371f9456245378e3600521b8c3710131127e288929719250ae62e281ed0029035e3f08a7d04f61fc47c1917b162231841de81171cce2354951812f0256035c5aa92c10fa2139c15c8b25083a452432182e10bd62d8424f93170e6a14f215cc27b0fc21fc47c18c61077a29f48bd812107b6399c951812b25821f44273812f16aa035c067877111aa045c61790bd069a487c13082b90a6e14c431782e10c85399e7c183bd022e1f3c3e684e7141a04c40f281ed16aa190c2f085eb1ccd31863f88f8322f604841ee8b7d16d62c4453e8b790eaa09ec3f08c610f9e1f340b18a1b1c5a0e845924e67a62e2d821d0c355077e4ffc1d04c618fe23e0c8bd8121077e2c4413d87e111aa1dc4630925f1cce283400a834d08d22c942ef8cdd118a24e441a911116fd399e9bd846b01c62c941aa841d0701318646a87f11f0645ec09083dd16fa0efc5888c6108d60e845924c6196d645ec58887f11f0604841ed8a7d16f231845bf80550ee209ec3f08a0d1cce0ae41a6913b08ed399e3f08e67055224e4461412184f61f8471c928703d641b496092a30ee21f440978121201a4a5c02a920104c20aea806c27b0fc21f4492f8015069a4d3c80685331cce23128bdc7f11f0609ec53e87e107aa4abc95b906d2546033c1cc841b244e45265bf8ebd11ed1fc613d87e10ede1fc41ea836120da4ada3f8cb6b16221f8413d876f0f9e14343e68a0d093a129c6f7801f14fa3a1c3f88b7ca1ff0f6c96f47f196aa2de43aa83c518c22dfc87f8b2506aa3bcc20e82e10bd60e045b080e30fe143fe1b48e2d077a079461750fd803e1dc414650cf8cee301285cc9632143269452a40f9828e052405d80f89a9f058c3e7828d2716353a84bc8ab11521d3c0f18744a12722144438014a1133a4c1c18031070e0d6421890e49fab3b246bf4fc383c2077c1de44b9932e12e45d44fbf86c6105a7b2c8d51e9f20b42e188309d2b225474a4f2991aa17fc2fe8591905a20cc2c8856e9d9318042ff80989ae310cc6b84eb391aa465c1c8862d0b3218ba705c46922f51bc64e989350de244e2702c0a125992e565ca928687ff324449283ff1bff1ca400a4ce19c3a338269ac6e102b5040e081809881ab035469a80989bd70d841ec91c7013e07ac14280b09ba31d9466c87a10b3645fa6e7c5e5230e184c03780ef01ce466a532c2df14c936f643d8463122136d6915882e9b5f1d747944da9926647fa6bec5fb0bf2026446a84d9229134fe28084cb0a8134be9c48b7a99d31dbc2868ccd8cae1c4c32d92230cad328e91a92a498ab077c3a34c458f421e7c12c84db00fd308608686eb0c592fd66cf864881371f6c04d4be391b2425a302d0eb1475180e3028603013102760f78dfe81371d9485c40998132027404d8014976f22043b6884f118a162c4154bad830a1aea5cfc6c3168d2ac642785dd118129f613d87e112f5295e3428c06949b2d0c3618b5c941b2234445801493ff1d2c3a485df0d1127ce82f865e93db1bec5af49df8cc2195a4e8c5051d8526f65c6894f1752280c8a7887c92f71db4849493795aa2bb45948b39230a2d2a495c90f16f9247e1eb8f1e91c74e3462087150dd604c469748bf8cea3eba449c9330e2a249a441c68300a2358242dc67928dd21660ff8746904f08d4003803106fe069c7df47bd88e611d492e80148de74fe4504827b17062f8c0f583b90a1a4bd2377d257104d1aae487832b1225158600a87192141138611d946f01c60e0a223c44518aa1bbc2238904895b166464544098cd635f218cc4750029065648286ef10b101ce1b9841d06fe06549228e58807f2bbc76e8b56806b24dc77a884d0dda1bbc71486d912060c2c1828045110e221400a8409063201cc913803f162224dc42d8afd1dea1b6458286e91602213437686ef120638a41858305008a22045848885110e46a447187e90fea1fdc5838aff006a29a4212c6fb1b0500d600a91f31ba207fca1081df022a481401a8dce88131b6437485e11c8619ac38b944900e6077c6e84319926e213477a86ed0dde1b644818e2906160c140228885110e220401f86e910b6234c1aa83df07ba2c545678ae700e646a43f487f51a062c6a0cad279167901ce49b88ab194501164178bb3118e12b42eb856e807f24dc77a8e29109a240c18286d9110631945d6882d105e1bb43b9856e806b17fc32c4021a1fa18ca00cc28d094e1f3a00bc71521fd005601f92cb04522ac400b8019002a01140108dbd1b5e224c21285611f8630844448a0d280e247c4ff8035149a24ac0398fd51e2249c435f8e0d14ad01ce495807317ea08ec1bf8a57083633ca01aca7d13e615847e18daf007e4b2c00b8019002a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x357e498889b924a248c44d853699e7380c754809891c31d1c470874a99df4c6459f46ef8dde338e8008ffb013104e66718139013106260c4809899cf376c47b4c6584965042377c5f70ada134c3774bd186e230ea5e2c5e318d92a26365843326ce258c09d898513ba07e21b8c36f06e129b626690a494d3005444a8cd0943719a46604a07919a23d43058782926f235c1dc8227238d24d608593869237178469347998116023443e412382464a8a399ca1b02c6367c1d892ac8de307bc50d43e78cf640721f1c7f70b7219dc49d88ef0b720f9c1f186f08e3728343e842618fca0f7413046f1a8be436c36a87988b73056c39983e714da1ccc1f3815b0fca08a4021891b0e3616e464b84770de11c6e3f280a304f248943e8876f0e36144248cc3e71231246e399815b0086223450685b987ce1f94114827b0b72049487f8b951c4a4dda48cc68522cd1cce0ad86730e6617f43f283dd1c9a400c02a8261a136098467747338ce6056c3f2873300aa0f7413d909b19de43f4130c30904c11cce0ad87298d02301a378c8d71c7119ce5f0815a8c9f09ec3e846018a1a3a8a202c1bd061e0e4c22643ff88e20052016c02d1d9223641ef83ff198e015a1ffc6730bea18041ef936084e32c545678b1315ce461458d402d986a10143898717002a281c76488d9005a09c46af402d880a1c4c38b8a0707fe17d42fe86010bfe3b2429e80350fd2508c8cc802c85b717f43008ec905b64b243df92531971101660484048b73236446a93d8880b24ec202453d8a7a3e74566453d87860f345724405806a0ffc2fa866b11d20f7447285ff0a7a197409884050fd20efc2fe8ec911aa193c03c826323b200b649b8bc50de200b439485b918b91ca65878af9230a2da2378c6f1159d193e1018ccf0e9a177437a44058cd610142eb87448b731b0c51b8a77155e2c145b08e351631101633585b9040610122dcc1bb080914f628985b90142482a1ffcec907fe24bc5e8851d8e4e2f3216dcec905b63ca21ffc6010bfe46443948727140e508a177cec911b20bbc1ff90a30a3a486400a828123d9147630085ff11aa193c394891915110f960c1841885df3b24177891b074b2f442878d5285df3b246488bd08553038c78e423f84ea305206fc55305dd01ce3b683371fe643bc1f24035926a01cc644913b126a01cc79c803501be1fd43ee87f7055224dc33285f511d20e949744073a27608fc29e80df0fba1fdc154893500e6147458c8b1d162e1ccc65281cf18c91cce49a803524e22c5228ec03501be1fdc154851d244e24da28ec53d01be1fdc154851d0e662d5c5778edd16091cce28e80df0fba1fdc15493a7126a073c15480df0fee08fc039851d14d2329463246f195b22b2c76e8acc8a3b24d493844e1a0c62b2a01ac03501be24d470984e123622f3c18c44e1806a24d4251ce130a6d01ce06f87f50fee0aa4039403581be1fd401a87f7055244ec039d227178900d6913860901be1fd43fb82a9126a128c79c8035160e2bc456c83c1227601cc0164035926a128c79c80df0fba1fdc01a8b0915e6461456d403581be08fc3fb893509463ce4260803515ca43145654035926a128c79c84e1159a24d411f934514c62a6c3a9866b11d200d45858d3d079a012426086171f3e147496144e189824cba251c6090a7a037c3fa87dd0fee0aa449a84e109462c445b58afb16e6286499744e196ae2bbc5829185224e2b5a251d13b01be1f7411f87f50fee0aa449a8a690df6449c68593aa80e70d541e18072847f037c3ee853d09c20aa43fb8e430bc224d479c86f10e660f641b08c2d047e35a425146f18a7a138406f87f51b1e0aa467987f719ce233411d8bfb01be1fdc29e84e119ce24d47218f390de20f1c15488d1227601cc58a4d8f965617945934cf396ae179459e4ce795de179457546f195a6179456b44e189c219942f089350552037c3ee87f51e06321c97486f111d20e9684783a519e6236c7138c7a89c324d49388677126a23442f0853d01be1fdc15488e9077e339c2f58b5715de13845824ce791a217845a58aed09c22c0a632cb1116d62c9476e8afa94d32d2c5348b16978b2cb457f8b131dba2ba249bcb3d222a2c5229ec0df0fba24d429e815a8c1f33cc374860f28dd1bc649a86f119e51cce58285e51601165649b8b02805b2bf458a8b1b15ce00b458940df926a43dc06f45398142027c45041cf98ca2f14709831881bf24d4472866b126a239c1ef893511ce0efc673890508363c449258595109a0aa46dc9139106a073c06f8539160e2c6c1aa80728a730efc29c8aff164e49145894539a102363c88140df9b7224d49258ce71e22165489c884d055214e40ad926d01be1ccc1988cdc9b1f363c5828e9f160142063aa9297210233f4580529795ce0d54572510395962bac576910315c949b649a8eef1b72492c2ca8c7f19ce24140d98f112272218c42682a90a721c440ad80df0e661c349d9944b0d761dbc2b849578ede255a6dcc9351b71497622e8b18a43f2bd4574935115d903860708098999728346658014978b2f1429b8bd29f433e845834ce78b2a2134154886519cd42061aa8b15230a2b3a095cb2506aa2c42020c12b008138268408b568b2b24d4480890303822394376807f06161cec46542a9926a1fa442e921f11ce240448181c10616) (ReplayFast.packedGroup 6 0x283476187d11d460a0c811801500a617542a288c506a201f44298e5a97eb1f7c2838d511c7204c45fa4e398fbe141c6a88ec90cd2196a1d0c83504f60db471c83a1256204c4a1d8507077a235404e43a1874222244788ebd10da20d471c81c51bf60f5493883db24b6341c2c48911121e115c22f870323624b0c08b8d18874323c441a8e391bf60f54938843307ba43541b6827b1ee61d443b8876f00820ef423583a128a938e613d925f0fbe0054506834d1f4537ee13d925f06da1f7c71c928703d600545068331269e422c29988c49873146c46e8911121e115c37b8e0927be162e1b48191217a30bc61c934b1c6e514c6fd812503be162c34487469f8f4b2441b8a8315762db47e38b1ea59329ec5598b6316363f1e6de896c998b2d8c41b8b6c97ef1a141ef8fc702b633141ef8bf6998b23c475e8f87121e244437b8e0908ae33127e3c93b1f8d334e8f9842919a52fd65068601025d2e06286850f17012e561ed8b9482472e1c32d8657024e048c5fa4b8791aa2e1c76452c78a1a143ca014b9582522e54943850d02094b0e9618b6510864dca961c83f106e4db2960c83710862aec8818b6c833f1c140cf52b1969e20dc5a552ab968220dc59e52a5966220dc596526da4da4a9457c83cf078243549518b0ea54b47cc93683cf0782435495192709e0724ec78152a392761022936d26d23e60f3492d5271a6822c1a936caf9079a2b8292dcadd106e2b62925c537124d49163ef85d5118148c691881e5003548c69cf81e5003948be90993daa31f19842878656a2f30d3c8fd51618b32137a887ccad10f245e2727c8251c9d43f649c9354a1cf41b41da4fa7898223343c38cfd047608f411a8f3b12a234542c485830c3614a4078804a9cf31f6c0ae4e578cda2e12700c8791855364e380846112252fce21991888eff1dfc88747e59ab2184c7d390e685a3115c50442618fca39e45f98ab706d60d8402a826080230b44603801085a31a146c98b1505a200445678be10cd62bf46898b168b3b35f42ce4d93990200426c6c1f5091134d680188db0ede0262671c1eb0265320e756809885a300441688b15190319dc6034c058436096a5f9c36d27cd0b460088be105a11ca6073861688131a1464142d180221f74008872905a22c5c33584090bfe00b459186c316321c2c6408d8d00222e0609781311b090b4660286850e5248c45678afd0786178c0088a27153e299c36186cb163208a45928b811fce0b44636935a85a32e4c41a82e90fc640e458d8b1f0eca0b4467147298e5200465f9815b16322c5400880350fd22c8c361893b186a2adc6f88b17159e344c57e4647822e191a5f9c011173b19dc538c7e9180923b6a138f1d1c821a8e3b48098802300444988d930a6e249487e892088031d4c6998d751fb2479c84c8b9c802323b433b8011162e2c9458e88ed127600d45918b1b144e2a7c5338c871e0637dc4728afd0a7a2b9c3fa8b931fb2210441b8b1f1fce341c7d28e3108be2e345d486c914e22c62008c03516462c7459288ed1636289c54f8a670cca004458c893b190e3c0c6fb8afd0a7a2b9c5c98fd91fce2104683909508c2117c72b401191da199400888ed163600d45918b1d0ea6100458f88371d4e458425887828a6b1afc47a440191da199429a87730ada511c69a92571d221004849922f02622fca29ac8ed0bea14d457e8ffb0cca00d45919001025e2fcc38e8721245e144c8498b93231e20d435187f522c238042958103118a0d2c03f48ed82b623b45928b1d16322c549258b13084a2c5c3359244a4971a04922c03512762c8c643924a990b24ec64248eda48a496c49788eca4b700d41ec8b2302b62c64929cb1524971b0c82d52459636056c58c8b15006a2c8c3618e0d162548c601a8b22a44b08d418a90aaa3db1fe470a41cf925a073a8dece8d1dd546c613d836d077946462d9831f12c5459e7648d01210209dc82f51398bca1a6c34c946302f202342ac512d8e2e049ca32511f8d9a03bc30a435f8d960d7c6b55115881a047468a935b223a2442727ce4f220542860d290a0a207453c41287b49c63118471850fd88ea223c9184bbb8dee19545dd890e86f30de48c3489b86b203ac1c14315919a234418a45618ac2226a877c537124912e67c887850f0608d425c50cb8ede1dc4a0b50a59946496c07f509f80820604070509b8cf218b46b780fea10319b47964d29879a34a2638cf6118e1033e76480ce8a5f04142974db9832e36e2822c027223d40761b9912ca0030414a0249f39d9227ca7cec367219535c61e18d70970317f45c048b7866622da663c36b198d39260c68e489cff3b2473f4d698c064ec2674c3651ad1324e1b08c928bff17fc6744aa98dd22aa2066c2290199382e11491bc923f0da470545fb86c2247a1b6d2e50209065e2fc836c820b0dac0cb4099820a02620c3c187013106060c08098831b063404c412f825e026207dc0fb013103fe07f809881fb03f404c419383260262069c0d30131036606c809886db17ec04c40d181a202620cbc36d0131036e06d8098817302e404c401d803a065a00dc01b032d04ce00d81329e532be494e8b349e232b4c56b918915c13a7e0f987469c9b17948224cb182121bac6584e03837206bc5324db99d3212847924d8f83061efa2b0d09f08ea15826b4c2510459)) (q (ReplayFast.packedGroup 6 0x4b0c3e3c43711f10e8647884ed074238e23e1c841107a2d922a1ce3111e216242a1945107424b0c20681a503524aac61e8cd524b50e862768bc5188e149c9558049187a496a02fce311a0e415c2c483a108be150c02f8bc522da300c4688c491d4a2a6202fcd070b12415c82e843312c64b0c4df89d700be103473e81a5237608ec24582911ced150e2c485eb0d9231b496143a19a0e16244788a95115a31dc4888877258509c6172809d256209c409b851b106a1f847b9858b11ae1dbc717851107422f841ee812085cb0274958827111e208a4a2882e508ae11d4239846d002a16842a1858b0b8a45ba2a1c5eb11e247cc93685430dfa19049ed81c911e61212172c93318a5027613888f1013a143408282e50f863af4494920d1f151f0e04e850d020a0b945c08131077a09ec8f987c31c6e1f1c2738271026e041409883bd04ca0edc1df883511e230e492d85fb24e210cc22e8e4928a930e6024829921f2149a5c0c7c705ca027428681050a1e139c09b88f11e3200541de83b5062e045c5c08129077e1f743f0925b21aa47cc024929f0a4e051c7e68583188e30e23e3c2e5013a1434082850f09ce04dc47887c71e3200541de83b5062e045c5c08129077e1f743f0925b21aa47cc024929f0a4e31dc48981470b06132461cc1a325851f1e04e850d020a0b9409883bd04f647cc71b80b91d9204dc48986f70f8e063461c47c7813a143408282e502620ef413d91f3076e0efc63b81c50a874f6c54a88f30b121f1a172c09d0a1e09c4478845705ca005423a846b1d7a150c3f087c323e649b46698345254248ba2a1c09d11e2143c172801508ea3af40f381ef0262115c2868105026e150c13d828123e63b2405c8c3981c2038c0988659038a18d447890812892198492d90d525564a7c08f8979230e31dc48989e90e0d150e04e88f10a1e0b9400a81e703de04c428682710f9a23543b893170cb24deca2880e30cc2150a172c09d08ae09c441a88f1013e0c5c141847308d20cc475e82e51872334e3f088f124da09c454a922f18ee23cc2c493a1258530e628787cd1702396c46188d50e821962172c8f108e63af422b8caa813b20d41388d531d920b9404e864f9aa604bc1d8876f0fa5027604e865f0cb61c4c7f0833100290b961388d531d92193c32f82e517571c4c38b80148c9f09c42c591f3026e23c49368d531d92395c92d8049022e04c409781470ede1f4c7f9826520be005414c920f228a12049558567231251422c5c7e10c9d0b9614191771fe509c6172827125621434082858a85cb283413892b10e2e23c409882e50cbe51442fa8ec9255638dc361846b27b5162e47888891d7a283413892b1026221b43e48baa84e3162c5f0927111e2222475e8635141a21b409b893b190209c41ee93ee84e3146c02b8271024a1a141ef81ff02d9162e47888891d7a18d4506888d111621b409b851b21aa30e441b89111ed2243c22b94510dee162c9f84271a55647cc28d925b230a334c13880431c12243a2a1d18725550e8647890d50742222c0518ebd1c6234947b981630f9647cc140850b19be04142a14e399cde5142692c8f121aa0e841a180a311ae1dc43b78e391a4a47ca71cc76f0ee2235c46a888b11e209ec3e885c51c72045c9cf91df262e514271cc27b255e0ef4938845722e90e8644588f124da0f441e293ed1ee6496c938876f20464aba09bc835254a1f7c1d08bf5256204dc051888b248a274428285d51aa63a8c462893311e23af446b926d23e638c4692ccdf0a870d4418583012502105c22b81932396514209bd2a5026e23c428087df0ede19245fa92b10a86496c2ef86831c72150469f84b11bea4aac6b586bf0d86514ca28454391e214043ef8ea311123af45fa92b1111a21b43b78649074204d47b4805328a2243c37b8a171bea349471c4137a54a1f7c09b8ecf141a150c00a4ecf9c721f7c6a8846b1c9138e60e28bf5256223c41d0926d23e6337c75e888925b5337e9ed858911e623c4a2a8edf08ba1c0c54a87c789060d149614451941a32343e84137820a4a9422888f1074249b48f987df106a04dc2ef8cdf21aa1f1c1eb92711c7238dc1de82830f92005446088c512660d4475e830106163b3c0c684149d9f10cc76788371def3d3458f4ecf94f628ec55993df1fcd38e634185df0fbe20d471c8e5b941a481c00a4e39a4e210cc0ff81ef05961d1a3e3c1050d06177c22887df076e0ee414087c7191a1bc40ff846b0e8e05a435f80fd20b5337e49d8ef6826f4a9408281370dee177c273845117ea4ac447887df106a38e446089331d7a244c31f84570bd60ef4a2882830e22005209bc5df0742014c92d84e7020a11445fa92b111e249b43ef883519be38e446088c512660d0c75e8137255619d472d84571c6e0edc1de83e9050602646a083509cb7472c244945103e61b543a341378bc6190c808911f02361c0c1af92c308be12242418137235538e622888f110da22243e48bab1d79337e2ef86811276320466f445197ea4ac422884e70a0a140471c4cdfa1a2337c3a24e39822e190c32286f70bbe1f7c47885e30bd64aaca2886750daa1d1c0ef8d85282e4192228cbf507421f7c6a88e39024a01040298ea3111223c475e811725621f7c4298a17255611442588d6b23be1afc76794509c731f7c6a883a1106a) (ReplayFast.packedGroup 6 0x17c6fc8a9911e24b842da8ebd0452514400b92a5193a496c1bc92ab0cfa0ac21bcc6c306f111c63e180810106021496142b191e20a8c93685b51d7a005c95288350bbe24cc23892710866341c35f87450e9e14dc0f988910562122a238c8f10b6a3af44998017254a177c41a84710d7e1d1429b88911b4a248a238c8f922a64f6a158c343118d0a8e00b92a50ff223c42da8ebd0452514402f8df9106a177c4998e1522f2230429b888f1872005495586c30bca341c93882a30cd24ac430a926301c60d4c47c93db083611c42088e9d07390a8e47885b51d7a005c95287f91266177c70a8537106a2304447801522f2300c3a681fd03fe07840ef807f1b2a152c15182b107751a8647885b51d7a08a48fe94508b6b237400b92a51532017c6fc88f10b6a05743fc910f28a247cc6c991fd187916d600b92a50bbe2a6402f8df9106a23c42da91f324da1a848878c3d08c246cc488848910da3aba350c05f0b6a23c49368017254a177c54c8df9106a10dc20688f925561afc36481a50cea51442fb848b06862314436890f0f621bdc27386b3117a15022dac6a107a216d492d46a1850e2a6465e805f1bf21f0c970910f0d4211844aa92c324b6019402c843703ee42e2350ca99197a32743e18a8d152a346c5d492c3134e46cc350495587b60a1c4aa9271002e1394952495580be37e454c910f25c232f464e87c30866341c7ae92dd08c24b0c4b18065214116d600b92a5077e0f1493884e580a24da42ef86831d1e152c24e80fd204605aa09bc7132339043e38b9050802f043c00b88f11d7a04dc23089130e02514427291af24b5164e479861289cb005c02f88f11d7a00b486a813708c224447c38843153244141e88a9509c904de54c88f1002e3af465e805f1bf23804970810f0c6a1f0c9618059086e103447c92ab0d9217d4a28896d0e1619847968b851a12496a087c01711e23af4087851b00be2a646fc8c9d0f864ac4278904b11a63e942c9919b0d1a4d4c6988e31101a39bc5c680c5135e265c2ad84b50935005e087805f11e200b486a8a991bf21f0c11494511266005c95884f111a6164c31c8c170d1a20346858cd310da031437e89272586371422b843703ee0f4424240179266493400b851d0631043e4788137021e16d475e822928a2179433092aa8d1b1edc19487b08b6b017c6fc8a99026e178464e87c31c0232f42da88f905fa10dc961808108c2331448984e50dee420492d45b591e200b486a8a9900be37e409b8e011a4a51444798cbd25c218d48d7925b07a234247ae896d08b311849d0413780be23c401690d5153237e464e92b109e217ac2f685ef28a208a42c992e10c721edc75e83291f0e380471888431dda440c4b382e7086e255447c804b07a2393a087c10f11e618d4478802d21aa04dc95585e528a208a48d7870b1d7a496c1e88c851c1104de08788f30d7e18d446885e111e21f0c5c28dff026e382475e822928a21b2434686930d2a0fdc38a893308ae116422d86570e8a224c96184e70b9a21b42da4e09826e017c7ae8df915324b8464e8e011dd250dc22e93a11f8d37fe28d805f11e2043c35f8a991bf2382c75e8e011a4a514438593069a4b1f0c364868d0d56244c23092c29a1323cc02f8f5d1bf22a649708c9d1c02243c437932b1226210c23084e5148a393a642c8f100be043c2f08a991bf2195c32c84e7022e1ec4436928d1d7a3e1c698884309ca07dc0d48142821f178402f88f1153237e43e1810f28a2179495588f908360bf421b8423086604dc938836917ee496c64286f70cae139c3db87b110da0ca42d9928d25861c0475e4c8591e22a647058ebd1ca613925fbc3d721ad2e16478802d21aa146c02f83d1078a496c9388f2d170a3f42087c8f911e208a475e8a99193a1f0c17e8437086649c4087925b09ca20dc69891051ca62acc8ee44e59532017c478802d21aa37e41e88e0125c232743e18abb16ca2ea48818825134e11840fa89131a121222016cbf72562146c02f8d25189a321401684e51e5a2e168468b8489cb34946268bf72562146c0168c8500be24ec6ca8c7b09ca423c81588e89b2b01ec2ee8599216134965fb866b256132166428c4d24e223c4692945117ee4ac428d805f25d22fcc9554d2597ee4ac402f88351a4a056a332c66507be0f649744d25986a044e08990da97ef2fdc9388a9909e2017c6fc87c311e224ec2048df7190e496c8f9926d0cee0124955815b28a23e7c69286f90dfa4b0c13487b69a4b360c54c4bf79d0e2a6402f8df911e247cc9368d250076099c5fb925b1b2a2d9449d93511d7a08a4a2885eb11a60d54008814d1b6f14dc9c24d9588662a6464e883704762aec2004bf780be18d45fb8f0300be23c4955815b1c862efc36194509a4b017c54c84f11bf21eda66fc0ff02d5335e3938dfe99a71bdc54c88f104521c54a288d952561331641f8e53220a429c6984c3d80be37e454c92e1193a1f0c96192c123922d9261cd2352265300e2ef91fa97031b2473a4a9980be33124accdf124e122b64998db68d430d242444543a2ba3e621d0c6a10e0d0b962f284c123c104de58f8837163502760d28cd680bf027495888f105ca3af409b87c304e247cc9368e3100be49c41d08083068a117c2448a9512220a9c19488770532290c024895887430e8471887c30a86))) (q (q (ReplayFast.packedGroup 6 0x20402e805900b60d541c0874301c61d443b28767209e3b149b9944515550f8e1f185eb15560984553842906aa0f1468383810d7e4bca48cd021209d0f8e888835511a61d4441a8d070d7e0f8a3a1c261154e1d0c25884d9210d0f8e1e28261154e372c55180a9010a020c040805d00b2016c214835517fa0e043a1822f01c612c47a9904f1d8a2aac278852484c3341c30486c3155e267c55f815b04c203c4549868507c629c455943e392323b7454b42618c12056c04280830102017402c805b08520d541c08385077e0f8c5498685202e4db411d8261152d0f8e214900484c30f8c3b68260933f1b0c557842906aa3c9c549899f0bc646bc555499f93422a5c1aa84290d86444441a88dd155e234c4cf80eb070a08bc3be8ab31cf23d043d3499f86aa234c88880830102016468e8981133e05ec10b8eba9a3b0d54469805b1322345c540c77d20e5268636188072222020c040805908520d541e4845d07023b4c65d80eb0c1a05ec46989831342085a1e3c3c708520d541c080e3203642645408d1d1f5a29bc53d803d0a4a29ac26c86751c133824683449389263dd2727c3611a0246b478f4e3984a60d841cd8ea90131084e74382129c5f0f5c0884e1584262bec1e48b7c9c170f445714d698c0635a47a486ba941f0be4a0d8d15035a271c08c8a0f0c85382635f86329bff1da407e45a989f216a42d786989bd31d6489e4de3929a256c4c18945092245325d6c603038206f45d6856d01c1373e09483bd1c6e0a0c6e780148d6b4ce435a83b69b9f19b4764810e9b7303fc3174db7803e1dd46424cc5907a33126afc10511b534963618c5c9a132d6c3618b4099c3176426b854a99a73a2459c4c7586e2236a3bbc9231059093e127807e8803042c38f42139276084c33b8c87044a2cdc57d821312762c44200912715c510066408b73219e1fa45b5823b006a2dfc5638a4f151e0f1c219837f06ae10021d1d2e9096230a2109c3a3042624ec1128a71224e1dda1d1cc4d04272d1c01a8b7f12760894335868516aa0b84571821302b62d8436183a3162237c43f48a190c250e8e01a8c7516fd084e11286850cd624ec3ee8be10eee1d941098d4f05020e8c6dc88da999321b47514c7d9a4e0da4754819705be32147b28c7c993b0d8c3ba8eb301320e72642c82d1062170c2b74c7d97b2318e208846b18bf11a400a4c3f8146027c3954c3d823604645c74c039382131a33dc67b23251ef63de92b68cf719ec7e284d9032e086c66c4bdd81320e6213fc8d51d921f2c3e6850f04fd2f363b7877101312ee623081f525ad2e162738e6e9597115c8e541dd83ba1e1a158c3d9056103561b48bb901a914ae295863281ab17dc6938ffb01aa064c48f86bb1b3a00549048de29533220441649fb89761e1a4acc439207642ca4aac8d90c5124c622f8f46925f364c4b1911d2105239e7f690a88e3f1c7c12c8c630c5e0e6426983668e3f0e6c473839e831f03dc003871e829f17dc99d818f0aca213c36e86bb029e064a491c6b123c62312473c8d717ba0d9a45ed29f187e4a72351c76b0d4522ae29b82a28feb0d9c46d4687998e459a110c6c912b500b6343802d126237a43fa8925067e223c455822100291fd634387c3912214da350c33f27891a1e498866f9242384429b402d805a11cc23a80150a6e24c45e6402d829a00b2238d15b24950f763618dce805b00446af86810d0a19dc498803508e200b45bb8b6d16622d0456e83dd0fd2239c1df8ed51be22c2a1eec68716c900b61ee8471126219dc342802d002208a45ac866f161200d46778b711abe108c4b28a9911f519be01a8b71167e31d456d43dd806a0044485866b0cee0b84340868504521d6c1ee83d91de6298c5118a9b160a2c3c5808acd15fe1b0c6ed8c1311f60d6c41f8dce87bb1ea43ad866b0cee1a143408d5f07ba0a1c01a801112160b8433787e9286a1a84058836118be516461646a1a78e2c0457f8b070d0f005c70e466f9262239a1eec035002200b4342890b0cd619dc170893104520f7491c8ef315ca239c61680b106c2317c3f4945887bb0f641ee8ae515f22bbc5758c75159500b66af866b0cee1a04342893116522ce456a8471169a19bc01687e911ce0efc0a680111daa37c4581414d92620534877466f8cd600d45a944719262314a016c02d19c10ffe3b7812e85630d8405342a387fe249200bc8f1002e4a9415190d505621a1c92d42b191e20a8c86a82b1255624ec47882a321aa005c952867b18f90ac609a8017254a23c415190d50fea017c41a82b108e219bc49d85df199223bc46588c123d63edc450447191e20a8c86a893b11e20a8c86a805f026a005c95288350fea177c34088cb11de47ac9ce42b191e20a8c86a805f0c12056ca2886c31a0e23c415190d5125e005c95287f512b10a8e00b8a9900be37e464e87c311e216d475e822928a21a8415191f324da4b8423882b125561b0c2f2918918ba184c30a88d305fa3454035897d13f627148a68491208a131c1059033106e16f42d6887e85630ac447886a10b6a3af41149451002e4a9454c87c30bbe24cc33a88bd0d7e1d149c6853725620c5c6088641258522f600b92a5056219d447885b51d7a24cc2ef81350d4208a4a288a990f864f6c47192b11822190496183171b6d19062f586fd02361902158c6a108e2) (ReplayFast.packedGroup 6 0x201c0bd86cf0ec248f2002c471007e032c5be8373050e063ca158004834312c4319418f88e2032c01f8b7d08520dcc47c942b1fd1032e06581a1085223e41b98ee3031e085a065c1a1085223e414380cb078a3fa2065d111085223e42c480e5005209841aa87f711a6117421488f901ca3b4c65d82090d2a032a0d0c03f222210a447c858901ca0bec014826106aa2a1c22e8ed3197608240d0895f129a34544fb89e30442234c79d867e84430bec3be88091089074633c866d24c905ee0728029222210a447c858905f6098468a8355100e234c79d8fc88197039488882fb085223e42c482610052257c4d1895b132225344c183550482351419180cb02f6022c0e882ec842f3fa4002c35504c20394014842911f244442c487f711a6178417d895f13460e043068fc9042e1a540028a6f078e0c8a0c7c0e522220bec21488f90b1200a41308355281611741e48cbb07023fa486c82f10c1a063a10bc0e522220bec21488f90b1200a413089a10441008600f802082cb05940b4868300ad063e34a8fc881cb0d542148385004e37b4130911111f216240d480e50ef2063c10b894d21b2260c4ba828d0796234c40483f507f6074405e83e302f50a36238803f16fa2a1c130842911f244442c48355070a009c07287790352085c86c8d15106a37b41df845d07823b4c65d910515ee0b1c05e8b6f1b621fb45d28dfb0de61d94246828c85e344441aa88d308ba202476942179a2e0d547ef8471007e11745be418f81ca0d54214838511f206a48888ded007e09841f585e10c1a03040c782e9107e0bc47ef83fb03a21a540bd898112e603dc1e58b7516862d743b386ee831f030430681a90b12009c4a68975042d03961aa8429070a23e40d480271bda039430680c1031e085e1e180f6831f10a447c91110b1211c4130835512de25d44be894d215a0bc47ef8b6b07f6119434a817a81cb0d54214838511f206a48888589004e37b401f826111a6063c1e580e5150e2d9c70f8e54831f0d544699111002e1ffc214838511f206a42c480271bda11c401f826106e6063c5b38a7b16d643641e482f11fbe3b8453e83fb16c602f43af875d1292252c4c189751346085c1f1d18901ed063e21488f9035244442c4802704c20d5485690ab129a257c4c189751346063c19186c3045610a447c911106aa183407588d302f607441f1421788c6119410b940087c73b4c65d83e3042d268621488f90d9244442c4826106aa268452642ed85da3b4a526c7f711a5201e1308429222223e436488071421267e8c48a6e878f4444304883f0852351447c86bf0b1209841aa8c1d17fa0e047f493091f92038c50884b11e5618b44c88679100e001401b8a5b078e0902403c58904c210a41aa899f1342234a238c933045200fc1aa84710ac22dd440383c315022b7c4448d08900f10a447c8229007e11c452691110ac2005c5ba86bf106a0d545fe8381045e038c7a9904f100d34268c588068ac324cc2b044719a1210a447c91110b1224cc1308355078a345c4698c1d07023fa44ac90cd041a1d444ad90d90ffe304c3b08809002e0fd41fd8457017a251453f88890faa11c24cfc763107e267a684c42911f244442c48229007e09841aa8d09149a0f1468b8c1d07023fa417d860d1f92256c53789a09a1310a447c86bf1266182468487150cc231043a481df242e413a684c229007e342421488f9222216241308355078a345c60e8fe905f63f244ad85eb14e62682684cb5d0bd62d42677c75b0ea634244258b3d0d862d5a403c80716b92e3e5438a47171d2af633c8ad8950324cc337480796a2201c5b7499f9e5620244cf49a18d2a3cdc1048eba933f3bfc1fd48078bd6304a01fc02d007d1fde17d92bd15011abe8c48b46807f00fc10944879b3e1bc21f1c08b02f500fe1aa8b9308ba341c41a8ed319760b042438779002e201c48c803f167e056c3a983e3167500fe1aa8d07172620d422e8ed30582121c3bc8017100e3b7465d81a10b123f7c130803f0d161abc50f8fc88d5f00fc1aa85f71a0e1afc21487f70cee23ac31683bf1cc100fe6838b93106a117476982c1090e1de400b89191976267c3bc835506e60fac01f86af1731267e3fb90ce900f10a41aa860920d64624403815b12331db454c4807885223c401f85171e21121e683845d197606845c98589106a0d547ef826111e2121c60e8bfd12be08bc4fb88450ffe005c7a988070c12056c8828cee900f2e4c1aa845d1fbe341c2c48261197606842438c1d12be27dc4228ed3101201ac4f2867f9a0e117465d81a1172616241aa88d30d2a1b3a243c373077e0f04243880715d614f4578867f1579201e6838b930786117465d81a10b120d547ef84290a2e43a44fb906f1089121e2148355090e145c93c874392763912243c3c106e614f4578868514e109861308abf090e00b45634487815a02ac214845d090d0986214835504c2038c1e283808d5f1d4c1f1c69511a509861e286af155e017402c8083010a016c04083e326da0984553835517fa1d0c46985eb12322aaa3a1c77d22211abe1308aa7085217dc47c86bf0c5a45042588675210d0f8e21483e311f21afc888883504c22a9c55785f711ba1d0c1e483cb152e2a4c73c86791f521abc85290648e87098455383e3155e410c5518429100e23e435f80850106)) (q (ReplayFast.packedGroup 6 0x17ac825439b8ed61da46dc42a18fbe33741988c5280e7381423b833f00e50a761b0827b256e0f54957906d21960e62149c2df05ae06340c1856300fd097e0508c62843f00d45ae414f93da2d4a056c7a3093a2fb2055ccd71375013e3658eea804b01640129029009d02a602c8025006e1ed202cc059157e02b47438a96810b2354764821b0f41006646a8018810724cc4568e17111e22aa040cd7d1f5d01760c3807e80b71b0c6b5405980b22a6c10f8f5d083a2a7c33f913b158501660568a9707aa053c1b080ad152e0f5404280830102017402c805b05262a9c15080ab26da02a45518669053a04c412f8713015f140c6df865704923b22054c0a9015e130429440ab952602b454b821f015202ac1cd42a1952602b454b821f015202ac1508ab307373c74071814885430f1c549821f015202ac9da829d952602b454b83d5043e02a4042808301020174055805900b64abc762814901c60e6c1cf822f1862099414e82a10bbe368a1cdc21f07c50a4e5498361015a2a5c1ea821f01520214041808100ba02ac02c805b05260f1c33a83fb26da102c9578ec50ea60524071839b045e09243c381971b31102e10f80a901564ed21fdc3d50fe623b21e3ca93043e02b454b80a90156359c9da92ae852702a405786610bea043c12f8713026e0f1c1c5425f843e02b454b8015254e115c54640b5879a02d210fc21f07a22a4a10fc3bf029e0f1454d414f815a2a5c343836104be23541e6821f029e1a0c3fc805126d203f425084a70a8d053e0568a97029e2acc1499426879b309c124819684bf02b454b868706c202d410f825f029e2acc1498a491bfe509a149c0ad152e1f6c6b3425f815a2a5c3fc80ad09ca2a5a10fcaa7015a2a5c3438aab010a020c040805d00b2016c78e936d029e1a0c028816b022e02b454b91b909ce35820a7caa708162a8a05dc4e7237102d60858c2704a64a4a056c21f157e0f3c14980810106016c042805900ba02d476280ad015202ac12f8ac30532099405d886d10de2aec7ae84890cfe106c211845715362a7c1b08c731d82053c5558ec9077a4e7c3b991d4829f097c56182930102020c02d808500b2017405a8ec51eba108c54f867f153602ec05580ad0912243422b886f157602a414c87af202239bc553814f155d0df62b48014817702b4054829304be2b0c14c8265122202ec549845708ba19fc54f8a9b06c60f5c1da40bb8102020c02d808500b2017405a8ec5043e2afc149825f15860f345e4890f015a02a414c82671ef6294c0558a1307f6051c05d863d174a1ec4698898d13e21d4c422824306fa23da1e6c29304be2b0c4888457015a02a414c826515560f34553847908c62a4a23ccd010cfe2a6a231c0ad0152087c55f829904ca02ac1fd814701e2045c54d836107790f36054821f157e0a4c555890f0dee02ac79780331526051c08b83118cc2196212fc25f050e02b4054837305323dec9b5822f1272087c55f82930102020c02d808500b2017405a8ec5208e44ec5578a9f079a2aac1888a9307f6038c0788dd3154d0c4642e8293121602d433681290622421c98a8f70879b17ac73787ad1de50c4642e85df0fd633047908cff17950a4e188821f157e0f3c563829315860a1c9b5885d07c62ec2188c293244e2b0a149c21f157e0f3c2d8825f953602b405480ab053209941b0848908ae0ed41de83d7022e4e5210fc695016a16c454d825f079a2a4c7818aa702b62abc8c483cd15260efc05a8287083611e42118941153e087c2368ac723962aac727821b1a01097e2d88a9b016a0a1c7ae8a8d0836108c22b8a9f043f0d8c4a080b104360a14051833518c502d62318a9b016a2afc01a85b1158502d62318a9b062202d4377821e816b118c54d8311016a087e33f8ac2816b118c14380b5043e097c3ea88d71e4a1e7449c84ac84bf118c54d80b500b6021402e808300b202041499373050e4db40ac8ac30dde087c12f470f899618a2231c36101690c4605a83c11536118c1e48361153502d605a8abf006a2f845618a9b062219fe2198f5c86232f841e08a9a816b0f3c18880b48cf71f6477c867b114a3f4a05ac05b010a0174041805901020a4c9b980b5153619fc5618159156602d454d867f1586455c7a9467f816a2a6c33f8abf0ddf0f2402d808500ba020c02c80811e1a4db411d8f7a8cff19fc34ac035158519fe05a8a9b0b6310cc1e08f5c816b02d4231cbe1157d0fee05480ab07a6052205ac3cf07f6038c05480ab02922a4c1f180b487f70f3c8698f5c87c7106c7ae4311845e3dea149c3fb17c20c441498f5115650a4e54d83e312f6099411d80ad01520f0414943118eda0a1c530846304c60c4454c447190962462231c28714c20f8c4a3879d12310fee55f83cf07c602b4054829904ca25ea1f1c3e30fba0f3c55f4305860a38a21f1c0ad01520a64132876d015202bc44087df0fa60f1e7f28aa2870b244448781d905da0bc45c68aaf1ed22aaa178ca771ed229ca176c7030dfe2d22146cb7f26de4ca2130c7670e1d08868198267193616c427c42178eda44320c7c18f0d921b1c4af418f91f223d421b884112bd05ee03f923518f103964d483488197329c430942e800b00fc23880cb16fa001421483551c2a0e040728afb04623cfca058a8f0052098488888f90b1206a44a690d913c6) (ReplayFast.packedGroup 6 0x17843ea8ea117dd0a660438679012629fc01c803d1f8a17843214163807600dc14b414b810e00ec01b905d052e298c1178934815702ac0a58635012629fc9fc886d0eca021c4bf82f127ae299a0a5c2a9150e024c53f876504f61f6c0b1808714e600cc3798a0907521bc418840ab812629fc0438299015629cc6cd8a5b05e6298c95792b708ae376432740ab815629ac043809314fe00dc01e85251cde12c453b86d507c6296c1ed814b0cf2255494343e3807a02ac53582a9150e39bc53b80870daa00e432185e1006e149425883d1204a051214cc2a9150e021c0498a7f05324abc53183c505e6296c1ed928711b20d4c1b4810514ce143424e841d000a3b7c539930915161bec36f8a7685e70aa454380ab14d60f14043809314fe00dc01c803d0a4a051425880e305e629cc7378a7722862a2c1d0cb9314fa09c2179c0870cc2374c319902115150a661548a87015629ac0498a7f006e00e401e814b14b60f4429281450962038c14c850d0a1e04c409780150ee237ba14cc087007a29cc8258e6f0bc2415453b414b810e00dc01c803d025229cc29285270c8a39bc25885cd0dee29dc33c86d50e8e052c31940ab812629fc13d87e706da02ac14c85050a020bcc1d08a5b07b61ad4811877120d90e8653982a9150e021c01b8039007a0f4433a8e6f028a29dc071906485e702ac539809314fe0db40438037007200f48d8928708ae0efc1ed8a5b239629dc33a86d50c8a05140a386f701c607cc29587468533024c53f87e704f61f3c6a887d10ede21b414c8d8723610a660498a7f00822832055c09314fe1f9c13d8087181a141c1798c14810f0aa4543809314fe00dc01c8a6f010e297c14c8a5b07a24fcc0a283e301c6298c13d8f1d255e29ec09880ab14d6283494c42f39aa20ffa14cc08714be29bc0498a7f27e616c453580ab14f61f6c5ca40ab806e00f47cd4089941a4a6a043ca6f27e60aa454383cf14de024c53f803b006e0a5c117808714c641741f18a5b1e1a2a2c5f991af14ed021e0558a8f010e299c01b803b052e08bc0498a7f14de00f422e8911122621b437b854314d614942608a7b0eca501c3ea80ac810f016401b803b052e08bc14c82f30c6a02ac5478a6f0112021c01c8a0b081617ec52d8145028e03bc0719195151611fc240891311ee23e48c485890741102e0498a7f08ae11a423580150a1e28346a9864f1d9232ac32f40ab881629cc0558a6b0126165c53f40ab881629cc0558a5f08ea298c3388a6f0a1208a453b85e5012629fc01d8037052e08bc3098e0d0962455453d467185520f3c54345978e2a2e44a3292551d9204c495944758156102c539809314fe0dcc76c40ab812629fc3f08a6f012629fc2058a730b2e298c05588d522fa3b22055c09314fe19c428687150c7a29ac055847514b502ae38a866d0cb202ac516889f04f24c3a23ac22914ee17940498a7f01e2185c2608a7b0eca282423a87328ce3024c53f87150c7a29ac1148a770bca2e1c32b866d14b603c430b84c1170629ea31ec5070fce2e1c5c845b18fce141c33881228b2f102c539809314fe2944537840b14e614241148a770bca29ac2d886128a1308a453b809314fe1afc3618a8b0e2a24b493b89011bfa324428480150b2e07843a545b1812629fc25884c1171229ea154c2a90126320453f42a9855229cc205c40b14dd0f8e01b803920e10aa60498c0914fd024e1f18a7301264b843a993b914f5024e2d88a5b150e0f8c53982a9151e024c8c545b187c629cc54382a9151e4934543809305522a3c09a822914ee0f8c539847508da11cc5338cd7002a2f3c54584230bae482c330899e88f31c4c84042a98d2a0aa45358093007600dc01e85270f76326c3dc85cd150629ec436884b0fda2302154c3e314e60aa433884790b6218f452f8a7b0dde3b2484086f70cfd1a5634a8a5e8ddf0f6c6634695879e16c233fc09300760e244878a8310da177c3f590c688f30efc1f18a730252024c50d847903fe1c5c0b6874d0a66197223cc3e314e604a400a84790bf64b9a23ccc8d1a0211e231ec03d0076326a154ca5b0552297c1e985b1812600ec01b803d05321eec64d87b906862a0c53d886d1096230c46387eb14d6173429342a994b60aa453183cb007600dc01c803d193629ec3dd8145150603c43f68767109629bc6e58a6b2522251a154c3d1007600dc01c803d193605141548a7a85b7217c7424093812624e45454093807600f464d809314c624ec54383e314e616c431e8a6f0126298c1f18a73007600f433f822914ee1b0c47c842325c21ee453387510eb621b49468bc723aa2a0c39382da8cff01640498a6314f60d841f18a730c7a29bc01d8037141600f4547840d25c21eec3a888cd1506212c723852314ee297c36191891ae60a5c17a841b21b208bc1ce85871b1118f649d8a8707c600cc0498a631b9a4b822d8c3bf07a20f3c52d868714bd024e0498933151d024e01d803d1272024c3dd8a82812700f401d8c9b14f61d9c1f18a73151610cc0028a670126349c53b85f5133d151e26981048a532ecc16f891c88c724ec3b3884b24ea23042eb8d1f10550f8e1f18039007a14a45358463237229ba294c03b007200f43db88cd1019118e01d803d2086118a23cc3c514c5118e64d8a7a881718d49f943fb86c202d21f1ca77078f)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7c1e08433172620d40f2845708d611a484980150bae444c46341e586d224ec65c841108260b5c16e909d03620a141de81e52126319c00a41b18fba2204461401d87b2470c1768e8705620d8c00e8a751d5a312c4e7401d85da3a1c158801b08820e4c95191bf17c631d43b68c2c80370d8c1cc839715723efc12f81110362006c00e80fc85632b145828b5b185e0ac45af4ac5985e0bb45ad8b5f1d0e2bbc0ac8b5685630bb41588b56926f1dac3b2893692932e1c6af42ed927623741768c268e6b036c5e842ed805a084c7228a370fd23bbc6f88ad7160a2e7461a8b491c622524008802d04262cec5828a371726341c20685890e6a24c453f8c3105da11d239ac779146e2d6c507873505d22b1412d4c3194fe22444874c2f91ba087a613c21f16bd307607381ac982b2ad42844c098eca3c4c3d04be794220bc2311cf990c4630343ef888b24450b0e431890881bf0b1416180de979719dc626414586d605125e3c105025e471a5d9c4691fdd2ec6104824297132e242ac4bad832e18c249bc769204624da5d4c36117ed2e961f092fa972b02643164b8f8eda2e32200c10b080244d40cb4b8d912a20ca1e6c8d907992e264d78524970f065c2fa8ac785020062549c4db1525039604880e4875704141d580e08e3f01e4a04830917dd199e2fa810b07ae199c38f4ac389ce501a476c7ed07aa23b218cc4730631238e33088e2957f17742cf4abb821a1a8c79e807e956732fc5068aafa2b60052555c7eb1f652a9e08283b88f1b1e345884aa38cfa18ca54fc77510612a6e3308b529533064c6b44a978ed21dac07e4a8786d22a1c00a42db84ae0f5416d91a29527217c3d34a8fa32e1e3a546c585080d2a2e17c8407835617320b0ca8b02c217dc804856d0ee63fd492b82d7080e0c4c7d84a8b82c2007c0c88a89813e0da4543c46b185d2a0e00b88f482c306440b0940f06e22a0623590bc892b2dac0598b7282c305841b885f703de07b424a8a811fe905862fb83710142504c0f784951fea15c403d8191083239241118e830bee0644985863103da07bc0b08391077505862fb8191261618a431881ed03de33c40b083ba9503064420990bd0aca1efc5d6807e80ef0b7c03b4a7f907e20f41784a7b945a196253bc7e3081a0bc2539c5910a1129be5ac8d0b165529ae58185eb1609299e7328b3e94c714ac1784a5f88ea0bc20c7cb03160a336c57f405980b2063a52dc059171d283e02c90d8806f00dc02c8a0e94a700dc02c8de294a300dc02c8fa6949b01649924379806e01641bc4a41806e016461e4a3580b2331250ac03700b2457a497c03700b224ba3f2c059006e1f92509c059006e2a2206fc059006e037a25cc059006e12e2508c059006e4642505c059006e440a4fbc03700b244524dac03700b226d24f6c05927c106de01b8059036d209e02c882693bb016401b917a937b016401b8faa937700dc02c9430936f016401b9088934300dc02c89bc87bb00dc02c83dc933f00dc02c90448f67016401b87b2932f016401b92dc9323016401b9468931b00dc02c90e492db016401b8a3492cf01644ee4963806e0164694495f80b200dc930495d806e0164520495b80b2506a1f9c03700b20fca4aac0591421253e02c8dc4929b00dc691400d806e00324a5c0591e69252601b80591c69100e01b8402920f016401b890681d3016407447fb80b200dc3fd4945806e01649b34941806e4372496c059006e25b248cc03700b24d6a173c059006e0b9a456c059006e2852455c059006e33ea452c03700b23bfa44fc059006e3f9a449c0371c3d224601b80592239202601b80592261201e02c89b68fef016401b92468f6b00dc02c8ee68f5b00dc79b479d80b200dc8764761806e44220d6c03700b206b2399c0591bcd1c9e02c8efc8de7016485346f1806e3e3a36fc0371e751a5602c80371e1119fe01b8f908ce3016401b8c708c8b016401b8f068b9b01647e445b1806e265a2cbc03700b23c6a2c8c037128914ae01b8ba48a4b00dc02c8b8c8a1300dc02c896688eb016401b8962881700dc02c894e87ff00dc02c895c812300dc02c809087c701644a643c780b2257a035c05900d50c4602c895a85e701645d442f180b23452154c0591dd9033636a80cc853300dc5f3405f80be23d20c0c8911125058e4638da506a1052e34192b8828b0ee467183b4815702ac31440b1a46a413a055cd9509bd024e60580b1224e338a043c8330b82164201ed14923a900ee5a98d59168900e60818181038500de01b82a9150e1784043904b006500de01b8a8f045229dc01c83c714e500e601b8a8f012629fc04387151882463c94781311db6005201bc08705522a1c01b8039007a02ac52f83cf007629cc0198661028a296c0a58a6b253e038c6cc85248297021c330810f012629fc2838623181a04dc37b80150506243c43687d31bc20ffa0a2c0870cc2043c52f809314fe366c0a581290a1a3c643b28105077a1f54399403b85522a1c0558a5f079e021c01b8039007a00ec0a58a5b209617842f5814514ee038c36a90650c6219d4258852514d500ee043803902c6296c01d8a6b2086477c53b403b812629fc3b282a9150e00ec01b803d253a08bc29284b10faa1e8a0b1c087012629fc3b282a9150e0f3c01b8039007a19e414c8a6b02c608bc29286430962) (ReplayFast.packedGroup 6 0x38c45e28d6b08ea246447986ab1222284424147e98a9e1b0434c40d58dde3b22055c8cd26ba184c30a8493097a176c3b1875f16d9021e68d918117f101a60348348808b42b4178401393121fa4009867706e623c449d822511ca23a406a803f00220da4754804511aa065c63e82df1c46228c45980870dd6380c470404586d23aa406a893b224e19dc69380ab0dce1bac91a8c7b1c460b5c3178fed0832105c235830b2126011206ac6d521b6517c2fb80d5288126263f48965802e2e4a48dc4331a0e23dc3a188ef8d9229fa3f4cb9d0027024c0ad8b3f00261fa40498b3b005a084c61a82250d032ce466d8b268027024c59f815b11de24ec016821300261a043358b271672390c6698d0a91df024c0168b3d02b62cec68386c70d92084c59f8a2f15d64dfc7ec87d785e21d0e6c9909508e914f658580f115b9102637d87530f3a4dfc9828d490d3213d45c441b18ee21dbc07e93fc812714f449d8965012504ce46a9312812704cc29e893b0812356c5f086090e8619ac0d8836107b20d94605809328ad1d0e626853c826714f449d8c89013e028c29e893b0812356c304836107b24ccc09994568ce720b48f188c68c9f07fc092816c8a7b14f432786728a7b193c04a86c30bca14f41128b07177e2bfa327c93b0a7a0894304815b0086301c3ee80110cd6193c392c0170c0d1a162608eb08c9f1db4440897b1e861c9460d912b17d114f63f48c35156e1d0c32780950d861794112802d042614f43398aff15ca2c0c56680491c623e7c62e8d5901ce1bec63680cd0d3631bc0bc467397e60252327c2250c1200b4109815b00861f5c3b280111d0e193c6a782811e463a6424e82ad1e1d193e304815b0fae30d228ec02b004e1862151ce170a3a335c151450fa41a335a1d2c3a50a1e3b24327865e8b730c644924517817a06740bc44e189c22ba2231c035003b089400e414f831a104a066cd930d56149200ec5b908c603345b493cf166a053c5a2801d07be0334342893b11de1f749a444638a2e00760a78b45005a118c00e85e5019a513457085b9218a2c3a03bc27300ed16e633985b916a519ce0a78b45005a118c00e85e5166a2dfc6528be116e116e63358c4c88c703345b4814f0b722be4231804300223b7458745b982b629f42dc4463829e19ca1d1c46303f1053e0668b6919022dc40168f0315c22dfc525893b179643dc6fb93cf15f20e8c5a993c9185212c486d814f0f390e8e49d8df7019a2da464090f717964f3c33b8f0307462dc23f7c8930f0d118e1ff8988819b2e740668a5717c224ec3f793b90eca1f5c7228d4f1e4612c4a0640cd973a00b45bf80cd27ee4ee45a9815b23960072066d3b9005a03345bf814f08c503360ad90db019a17dc26980d51fee2a62231cb71005a2dfc7298b77173a056c487886d0fd2118a3f7c7ef1441237678e91c686cb086c142417f86ca05fa443c85f1ad920064ce85248c1b06cc91845db81d603cc53145d5923e00521cdc4d91b9623541cd45d191aa18b22bbc7f90bb6152a2a1c3db20460ee2294c3c7135110164bc8508859b14142ea8548857b10cc1c390b301c61e1c2588e08843301441ed821900fe370426582bb04e6408c66f42bb85760c2415e421989aa17442a5408d880a006e04a8b5d079e2d8423082a7146e1034718808d04321b2c1f1897505e627248d9848508462c641e3841b09120d0c488886d1226075c37b889f160a23cc5a48609050e0b3400d8ad70992050c02482910c2215dc595878b11a6177c2a18b5716b21fac67788c480370d8c33681290bf60f5c680865d25a60e5c8d6825100350b362f0860d2102050c56b4219812a2d741e78461054e28dc2068b49113e244c8d9848508462c6429482f113361bdc2448911011623d440085e1119a234436f908115ae1324148828f043220141664801946e0f8c4ba806b13f20bcc4e483c710da18542bb877b1002234a2bbc6f7169202545ae88cf017e258407a800b0422082c94e8b2b09f21edc2a18b588a5304743658b5b11ea21042c38b5709cb184c3b3891a880b02545ae83cf081a2d845a48a37007a1bdc383892d13de27a41a28cbd08be262c4e58b59054e2444244806b10da07e4365854311ea2cac2c1900e807b02545ae83cf081a2d8451b8edf1226243c3558b1908ae21b423a82ed160a00f40348577023a465c5ad89a119722d5c7648dd6807b115c5b08a37123229dc21a8b5711ee20fc5ad876700790bb62068d0714262e4a158ce31081a178c6368d07132e2e4c22f8a1285431fe4272421f8fbe222415092be83cb1dd42944095805a007600e82131d0e2bbc46e8a37043e2d7c92e8095160a0f0444f4095812a2f2c59d409597c22d641128b2b012a0bb45ab836107b241a204acc2f003a3a1c176844f06c20f640f28405061e29d404a893b190e19ac04941e59d0e06c61ec893b17c22f2c2048c2c803b3a1c6178b5f0562007458281e512762e4c41a81b108d611a484980150bae37240b141b1985e2d7c00e8b051d0e2e4c41a893b06d207945ec82b1158a06c45e8807f05ae42f40228db72462221c8d34bd1985e2d7c1588e8715de0bb45ab801d160a24ec5c9883503ca2b140d88b591082210c1128b2b047628dc0cd8d07268a1732562c36906164a0422a81b3123d079649d8e8715de007458282b1185e)) (q (ReplayFast.packedGroup 6 0x2d645378e3309e232b446685ef022e1edc13282a907760f54577473996be196c5b086f71dbe1f0a32dc9330a6e0eb4708465585ba1d9c71e465187f62c12326c8c30e72231201ec9e916be1c545b08713175611cc37b890f1226118492e803d160a341c5c986bf0ca2193430682dd05b22d6c00b812f112235bc477460d86d2318c30684188ca31c545b089e9012a2d7c5828b93106a11cc5d586f7122649741b48713075a4bb41de83b707d20994141833504fa19b45ac8c631d92196c1c48bd91b6a2d6a01ec47317561c545b089e916be1bdc487891324ba0da42308713254e2bbc32883bd076e0a0c19a8b5918c621e421f8391016200f459d465197561c545b089e916be1bdc487891324ba0eb432a864d0ca227ac8ea8773200127ae5ad886f16b23fcc5fa8d810ea21c1c59549e9a44e2c1412187c3a2762c62239c7c308e627a2464c5df0fd623224f4c6f716c227a476f8b1893d311a43e1c4570a6e32ac5b043ad875a1f0a4c9c5ef11a5254e9918c848f871f0c5b04791867e07bc2e480148ec724440ec87531b5a2094887892c8abf0764193892c8527177c3f588c080bb0b7416b8293002a157c871805c8e0f2d5c6998a3716b6005c5418d450e0e47a22c9c04909e2257443d8791122100de51b87630466164c01b8757178122ce42082f28e0f33f454546878e0e1a1c1fd8b3a9147065c62b8b9487f702545ae83cf07a22bbc1fd8ad68d0f1c1c1df809516ba22cc3438b5704ae0f4456b89e90fda509a343c09516ba228c09a870711660a1c30483bf146e1a1c5a48e4305422cac2608d6b28321b2c3f182f312a522ce04a8b5d079e2bba451c3d115ad1df63a9910f14151c1e04a8b5d078a2c12305c67d0ff222ca2ced2d926850a8e5b0893305450dde7468406848b1fcc3b3859c848710741f5809516ba0f141218b6124ba25fc76f8c77090a120c8d9831f07fe27ac1bb870684870fac12286f7000a090c5af455b8cc21c5462090e10cad0dde58c800516be091437b8243012a2d741e28b1906aa10741c08b6124ba1c1424184851fc6068c3b080bd1f95091658c800516be3b7c0e78b6084872f4c5e78318841b02545ae8ad70c1208bc106837708662e4c5958cb5106a1fac6cb420d8ef2139431a8ad7081a18241178a37160a156c20d82f908460bc41e38b1913260d8c122824317620e74102820d02223b2464a8c3b16c2023400d8b5b1122243c2d588188ab71de41178a3711f223dc41a82fb1ea60bc417983c7141e2d644e389d913261d6c12282430016082c10390330f6e234c438860b1fd613e2271ca3705f60f8c4ba82f313b20bc467b87810ef223c4a28877d106e18244ad86df050e184c2c9861711a61afc05f8763185e14ac5a481351fd612340298b2b0cd2177c10b8b590ab6139c27991e509c601ec85889330119156e24d8c9f0b5a156a3b1c09516ba23dc17d8a3707c625d417989d905e233dc41a88f10bc61d8c6268779106e1df430b945111a6082c05f895b0a5630bc5128b5911023fac59587df0bbe230449988a316c11d8e17d83c71326283c121820b0ec6498a626ca3711ee0bec3c083c7141e264c121820b1b8d312e3af859089cb1b2c62e8b1922d223d408e8b570b0e13945ad48fd8d9635ac2c388fc8b271e042c94c3d96ae08a45b54c2f8c2e506407a4a5f98da0d7c52f40a586de029230fcd0716890dae3b2836b0c3e0db446d436b8fb21d9426c8c2f06c20dac7924c2f8eca187c46d4c27941a484a33dc6b105c5187e30f8d7d09b24c743ec8c2711b230bc33d8c3d246a18ca61ec67d07d1187e6be84d9263a1f6466c8c27180a464c3b28ca10c3e136465388a702124562617c7d90eca439c26c931d0fb2336413d8281180a30b60cb8d8087630ec48364c2789b2065c1288cd8981722044624be983da31525cac1971729119e048846697a31d548094baf8ea6326c3468c149733099494e4b8986c22ef21cdc67d07352b1642e8f0d0faa09647334ab78b0e283a4dec9bd0d8e1b0c51782f2937b28dc59d86cb05e5072e24181cb09150dde59d80f1012a2d744de86150c2e12cc1bb88cf1d950dde59d86cd012a2d741e58a3711a6082c1bb83590a56259c47b49bd946e2cec04a8b5d01e22adc5ab83cb119a23442f385e9074e39cc1c18439158a12f45c489bd0fda2bba5c4c22f146e12c425e87a7062201ac41a884b0b2227545ad82091026205c2d690de958b02545ae8b3b01e2185c4688eca956f130430b8f6b0d9a2942477c8ef0d861b3451b8a7e91df28bc4778b3a95331d942388881124528861538347086a117c1d1848a8d4b246417882f3122228444c386a4942710dca0f49ef87a63d6a4f4ca9725fd2386470898916dd238614389e916c60dcc5cc88e122762dc2470c589078208ec51f843310860dfc859838706ae0d643c381a9131a0c4459f89730b2203dc25a88e1165d27a635f8b6313d208ec1e090b3221527a65b1841b08662dc48858baf1bf12626009846291c319d44708b6304760f2c15e48e1931223848108b7091c3238445f88d51b95262647087eb19422354a3548e98fd6136433a85df0102152c12a805291c3136465388e111aa19d475048e1906a1364653886128722dc404081090cfa14d431940818fd6136433a85df246a02048ac48b384324dc400a48a387a2) (ReplayFast.packedGroup 6 0x2bbc4768b0504862c6489d8b5f086609145958a371a0e23dc15c858908be11840f189670b9a1b3c23a813b05f627846238387138609060a08e7683c710cc03281f723ce39cc52a8357134e263c12041cd80d22d5c1228b2b16760a1c0e68b05043e2b5c1448b5f03c610dc52288f8851344ec56290fd24ba2d648828b5a843f19e41eb840083c7091459581cd160a0d840348b3b146e078c47c88f5083610d45fb8ad70092087c188806b1386276c8dd8e76843f160c2c38f5483c702545ae824516560d8459d8a3703c623dc20d8435080e2fdc52685851eaa2b5a0f1c8f30b120ae42e686cf08c204ec1a382fb03c5073604a8b5d048a2cac0348b57146e090c58c913b16be341c5c9889f106a162422f8461039a1734367823702760d1c0f1c9e51da2262c0fc41cd886602545ae8a37142606a462483870c76233c1ac822f05123d4c5ac89bb0f6d01a618681cd0d0e091459587e30ef2087c0348b19146e2d643a9914f1c02209418e841b11f20ae42e684610352149423a89b1134a078c6bb8b05087e0ddc5e1890d0ec50dde59d8197039a2d643438245165620943a98e01146e0c7420d88f90572118423a89a50a4a26c40f187e3229e17340cd86bf11e201fc22a88a3287e198456b859316910c760e68b59012a1a1c1228b2b104a1d4c700914f0fc601a458c8779043e0da459d8a37063a23e447b86bf0572173441a845708c2066c5098cb908261044292847506860b5c02e89b1134a01fc0f185dd050e167c3fe84cf118a0634849431d8d0e20943a98e01229e1f8c59d8a37086e10cc5058311078e2c1423091b312e626a45fb848915ae0d2402480f8861b01a458c81cd0ef2087c1b48b3b0eda2ef40cb82df05020c3420d8c63127e2e32186c069163207343bc821f1676065c16f868706d228dc47c88f7057220d422b8f650c1a0ef20e6c069163244ec5af4069848a2cac59d8a3704862c141fd83611dbe0c34034841b0846107c5fb8b5f20ee2b5c18e81cd05e212fc3e090fd106a3ac45ad431d9c6246cc0eb8b4925e6050a0e6c97f112243f45ad406988ba31dc76f897f090a120c0e68761063e11d450a8985134a07e418e806905e2460468d82eb1c561e12034c31f00d10c7663b8593068e22ac17987551a710c361218b0506c22cec1fd845d048a108424281f303ee2b5c33c83d7016a015c6d542b9a67a2a548db85cc848b09145ac8b3b05722d5c3f584d9128e2d6c3ad85df0cea1504273803d0f6234c44368b6112662324149830d18710ae601e8b3b15522d7c343824516b219d428d8a370ea60ae41bb88f711f2210c42086bf0b9a44cc54a81a5142624cc18e8b61221e118492e845d0a1202444e189a914aa0eac11d8289160a02cc138890d17850eae15e8787098a0024005896109250dde01e8b3b15522d7c1228b590ea60ae428d8a370836108c21b843508662c64582837711ea20d442082f100d627141d58787098a0024005896b09250eae1b48bf715ae1ffc01e8aa916be1a1c3a985df0cea28dc117839715920e745778053021a0eac2a591e51742139c5b08c9f0f6e1a348878289134211846c643ab8996135464e895285731de451b8b5b150647a46a28e8d1515091659d803d06d62d5c55487df16be091453e8b5b28a235145c9841b053a2c1210fcb570fc6087a122c03d16762aa45af87df0cea177c69f836b16ae029c5b087e3043e22043b6897b0502065c12288350eed09163038c751631087e04a8b5d16ae28dc5ad85b5150635145468eb0814f177c499821e807b1bdc1d6803d0cb62d8439c80a7048a2d643e18b570fbe177c04a8c3f169211cc3f18edf1c621aac58c836910fa2cec33a8d3f11de171415c80151c6e0ef41db91b103d227ac0cb83aa93d703fc04c83e891df2d5c3ef809516ba3d0c7618b5b0b6a3e2243ecb49146e4ebc2068a5e8f872d241b58b3b15864042122c0a70cb62d8401e8c3f169211cc1d686f71dbe38c47298cad16321aac5ad8369048a0a1c94087c316ae1fac425864c8f871bdc39c865b16c200f46568b491c621aac1228edf16320eb42398e5316b63b0423a890f014e1a1c51b914f0fc629dc4d08b3b086e19d447c86bf04e22c14387c23b057909c60cb870f1729091620589e5012226a41228b05014e2bbc3fc87390d0e196c5b086f7146e0f541508ad71dbe2c6416d8b570fc60d2485b8a0a848b2bbc05387390d0e02545ae865b16c200f45a486f7146e10cc1588b3b0cea078c5ab82451ca62d6a0f1c8f9229e1f8c36783491425029e39c86870cb62d8401e8b490dee28dc5958e310d56409c0538b050866078c5ac8a6f09e232b446685ef0f6e0aa48d28c1483c71ce459580a7160a2e4c1d681e311de2bbc53e93f904e1078e32d8b610dee02545ae87390d0e00f45a48a37014e2c141588b3b17263b7c58c8369121e1aac71888f1187e11cc1d68ad70cf21f0c2d0801503c607a40f690a923811f0e3d48509081625e45018fbd10fa139c3ff94070b69029e32d8b610dee1ce401e8b4916563b7c58c8369121e1aac7188473075a1f0c3d492b715de23bc56b83d70d6a16842e2840b280e280c5ab80a710f923be32d8b610dee1ce4343803d16921ea448786ab1c62244c1d680491fb60b9c284840b09ce3094501940704de21f45ab847b1a891f0e5959027146e))) (q (q (ReplayFast.packedGroup 6 0x19ac6408c3524862e7449d8c4f0cca3ce46ca9067153a0e2a063c21d0605010e06387ba806b20ac5c585631d4201fa00ec043006a0da400e81c107be0f640b088e728bd05860e083d900860f7c00e816108d200541f38fed28bd0f9e36a8d9c838300741f3801d00860da42fb88db0cee436c3c988ea829b070422a4043829a010c23140a58eea029212ec77504c60292112c5f506d23aa47fc812e831f1d946934043803a320400e867714e20074009804317962c1a021c01d1902010c109898904ba2c24112818e84bb2f2c00e40438ef200742fa8d270cee2f2c640893b044a449c9748d9518f5007601a801d0126196c021867f1601010e32d825d008611b431d860d1d0e0da41ec8deb083e486c39a94568cff004c00e465b806a0074021846d01263a1c3b68be1110230dc3ee8b0122b61f2c1a88bb72456455c415425d94ae0f7c01a801d008611b431d860d01263a1c1b491c7024a408c3b988db095612848498c3724ea20ac12e8835109e2e4c8bf8b008c7700d4328801c88db18ec0a6c46d029918ee01a801d0c76194633580931276301c6438013160118ee01a801d01262ce4328863b160119460218035003a084c0498cd30ca22ce45a08043003600d400e80931276449c56991df0086006c00e86c9012628bc08d8c31172519460498b39250618ee49d90f7164e2d045f08b3f26fa3682118c2310b6118364e78ffa8b6b39ec03f4593a12a03322a7c02700520e1a272c0111641138e1098b7c892715542a78a6288e720c441685c318c510ae1e28f92883f0d841dc8a31238d100676083631c7a212c0f1882b00ba31ca1fdc77515590fce393835913250eb62c3894a875709b4107800b1a410e5614383e91f820e2208fc4311a32493c08f439386d2349c5de87710ede392409792ad07790bae22e8761090231bc17982eb1fad0e161408a751d92314407e437d8d461e547c242ed8ed61d9454b902307ae2372158cc030a490a8e188898d12e630ba142c7692351090e1ac8590841b20fc21541cd9d920b7c7b2408d86c21db46598ec905020b7c74a8c6280d314241ae8590807b075c1f9402583aa07646bc401b8546006c5b080831632108c4998687007a317435f802508ae0c6424285d70729009600d8b61126600f4492401b804a2d6c0e6863500362cac5fa8b590eb632f48828e53221e00de230892c8037006c57782a3006e0da40e68635004a2d6c4858069011a168463b8c4710ea115c48785af1a62149c5ac80491b9e2b5a00dc2a30d0e00dc1b48069081a073400d8b570c1200f43f6809515ae08346b88b0507aa095c56494271b7e106c7828457048507360128b5b054601a451b8b49178a38c406ad3eb13ed025606a9080804b006c5ab802516b2212c3b387ff05461a1c0348a37081a02542918b051a0e2e4c3658a0f17260bdc2198959197a072c88782ec812b0a8c343801b16ae00945ac8aef006e0da465e8069081a28dc0e6845708c202544369093121e40cc14286350bc60d7c5e28bc910fa0e1451089c10b62164c2638728850b2d244968131228e24f204ac36900362d5c012884b0ece20b44158ec10caa01741428413077a045c04a8b49025e04c41be4095812a2d74151868700362d5c0128b590ece01a451b82b1237235e458292691c7e465a0e6c09516ba0a8c343801b16ae00945ac8037197a212c3b38069146e265c48882a7160a21b46d9882d05be3b245a48e3110f900de1518069081a1a1c3048b1924ba108c121402590961d9c44087d514fa501c54c85dd28b9006e1518687012a2d740348a37081a009431a85e3009e07345b087e314ee2f147188919006e21f44fb891312222d641948b5b14221a9453e8aef13de006a0e6c2a30ef200f4499808319521c9458c40379c62282a00dcaef16560a8c3438069004a178c0278635081a0e4c51b87a9014e2d8400d87e3178a21f435591c5006e1a92012c2a300d228dc5a484e507562b5c0128b5917ea2cac26081cd119a1d5430b8b5b01ce29f433f904915dd07365a4802516b22fd459582a300d2139420683930ef22fec67e870709c629f41198aee804b2d241d582a300d213942068393160a0d84304803d0ea60eb4273802516562fec67e822f09c608141198ec915de197c1ea8dbe804b1d4c5a483ab15ae0a8c03484e50d0e103451b851b039a242c3f18a77221e32f401243ad8ea62d241d58ad7054601a42728687081a0e4c51b8c9b0d1a0eb459581cd12161f8c53b910f004b246423a808d1226009426443ad97f633f410384e287570e4c582803d1a024204094866d04ca3b2432e8281231a2d621c9c2a308661a1c0348a371a0e23dc36686cb10860bc4866922506ef1b7c4698359131a0ae630b837b0f0d0a8e4f48b5e848b177c334920a8487121447b848311f2346c4de8760839b177c5b089330cd20a8c9c688df163101a601e8b3b039a01a45b08245160a090c58c89332709091659d81cd00d22d84499803d048a4e1458c4245967607340348b61244e2d7c499803d146e108c62e91d30571078e8cb84db0f4a09441c98bac839b02545ae83c50ca101a659d806916ae073457788ed160a090c58c913b16be0914595803d146e078c56b8f2f07b62d24718889f08ae117c74d8b59063b3e94186c4f1051311d48ed82e683c72cec0348b57039a) (ReplayFast.packedGroup 6 0x2276073898c874b0c6444e850f0749004e3b8876f06c20f5c8119287002521c628790a31252486495d80148c7f2784570439b96a640445a240a981520636499818c815315840548b070106073c5858b0f1bb63512054cb090cb6288c01687790ac22c2c0418afd1266073c587815d1bb628c4580808115fe23e436386c90c0e20fc4aa82f31386269c4ec839b159a21842e78e770636012431f80a886371d6c18d930c90c31d6c4388c2a8737269c4c38135073629540fc808b0c7f0d240e5439b8eb600b48e4918b160617ac278863910e218fc37e85248103020449e8ca707350206474808110c22aaa518cb0f15fa3494016486b886a0bca431cc8d184d004e3b2801282b71f7c1b0844b07720ed492f83a903d61d943b790cb002a3e741cc84691bf6056c431936488971dc414090e682b70f5453e815b1bf648fc03f886b08960a72057c669175602bc00a433b9a020cec2fd4a2584021b6c3a34a218cf217dc3074a058f6e1a3460a8007129d02565d58094806b1dcc01a44018ece1002501c3d51c71000e1ab800288db234423649eb8faa27aa4c5c77319391dfe467877e91c7462c47143af8bca513a02ec3fb00b90ea61d483ae83f70f5c0fd42ed8ed20bb2395c71313151bd603c8f7e8d171a2c39546bb8d161bd22bac68b0ae915ce34585728adf1a2c2b741998d16066200dc6bb00351ade35b801a93ff4fa400d41938326006a0c4c1890035159e2b3801a8dbb1b7400d46e18dc2006a0c2c1850035062e0c5801a8323064400d46a78d4e006a390c72100351c46388801a8e1b1c3400d470b8e16006a36dc6db00351b6636c801a8daf1b5c00d46d58daa006a2b5c56b00351c7638e801a8adb15b400d45658aca006a301c603003517f62fe801a8bef17dc00d4967804e294a413c6c3227117e62a78966806b17e401a422180160882001c003104d27ae4258a9893d3007c60444b9a1d612e24dbc02b136d086633e821893cb0f0c5dc47298bd21ca24f0cf290cfd183e49c860e8c4b1274312417b8cea05ea3f4c7ed27c50ec62f287e8875f0ebc1d849d187a633522edc0270bb5150e082854285b71fac16d49cf820a427a4e0c3d71c9d052e0a585408003000452042a187ae0a824dec76d14d12636015898c92b700a44ad47e780fa40d2006c02b00190dbe5d5920e85db0d9c176407786de01da166c7df05991ef63f387bc93271dbc968498f86d2318a4c5c5f5231d2626445924492a70f549b446ef8dde459a49ec67d196124ee3ec8a6c91d71dac632489791162742439c7d927a9215e3fc937090671db444b438d87b60e32130c85704c11e463b58ce8847f1dc411f45198a3218ea38cd42b09c51af693986868d73127438c464f9dc21a921b6c0510d06193c1b646b3941a04821b6c27b00a20db21c6c1290dde3b241c644a98d66006a202c6b900350db61b687e7250e4d3ca2d438d84f64a1c1dd88d7020a143496887910cbd0cfe35e801a866f13c48208fbd10f221ec202422984e60eea0d8c1290dde3b248408e57175609dc1c688eb066e0cfc46b8105094a20ca0aec3d1159a3b8c0ae86ef1d92420437b871528563f74487415d82ba29ac581801b0a322c2c3ad83d1159a3b8c14382291fba21cc438808315fa06c457f84f111a60d6c3db8d0b0dfa3052114cb030a323b8c00d83d1159a3da45888b0b1b422bfc0d8c7f926e224cc0d8415d961624ac1e88acd0a323b8c1df82291fba46bc581815d1b422bfa0aec15d00a23a3c2ef8683239a152c38685bf0b8e12c4900934b0d721d1c0d7807f09ae005c92c8b0682431f8413d858b25f2325c25488d7024124ae58783c50cfd23be2e3905911420cfc1de48eb82520f6c1dc439591ae1dc4141876f0729239e3b4876b025d0e5609783bc86630cc41de401180220e52472c0111f71237600889ea9193004452d41d18022074243fc0111ff921f60088d2e8ffb00444ff47dd802224aa3e1c01118651e560088a048f27004486a476380223bc20aec01102b91ce600893cc8e6b00449cd452f802214ba383c0111b610fa600883e88d4b004457b46898022291a343c01116e919fe0088b7a8cef0044599466f80222d42335c0110d1119960088b428cb70044586465180222b7a31dc01116dd18360088b668c172c7464d8b1a8ad300ac5178d6b146511b634c869d03a6475a1efc4f507be2f22231c19701322e548b0862e883f2c8c9bc8b6887cf172c2b4812e87bf1a3443f43d98ff24cda19ac7f900a21a0c8e643039bf2204c57a8b6522162c2a113c01711ed08763b484a10f49053e1b8814e80bb20b402e882a84270b742348d46838347fc18c41b180a21fe41ed82290bbe1a0c29b864f0e9a1d142a581bb0b32182c37a418d911219ba0b0c011148e2c845ba817702e6124a0adc27b06da1d948734113878a3b3206fcafd1a0e2c8a049c5f51a4e0da404980e1031a005423483b7077a4bb419a8c630022198475983e881270da41139199077900fe5858edd15e900b6114801a803b204c06f88108027235c0d8401188c6024c009801d002200b401f8b00805b004c231865117c2004c2318093167200b400e8011042611740ad91cb0035004e5e58463003a0044303801d002200b410984631902004c22e893b0cee239441a811302c2006c8e58b0282c30074008802d0426)) (q (ReplayFast.packedGroup 6 0x28347b9940722b633449c5850b2529058e3ea8765010229dc4a44153802a28347f9407d906a34ec007c8350d7e003c2eb857512721ba436c86650bca01f42e589890c1a2efc33b407d8aea1b6437486650bca38a4343863b0eb644ec272807d08923bcc32d407d801e15d40a9807d09c61b6435f86e90cca239418086fb0cde24e40b185e5076221a430643b18cee2efc3324301a51244ec27241538d0e18ec3ad85750db21ba433285e51c520ba449c800f0d7e20d437b81530e26234c180830b07620d4c30688390bca1a24474907b09ca05c420b4575801e175c41a87930aea172e051888b0eca1f549fc88c50e3e0d422bac07d0f26138c00780a3014223942ba86d50dd61b9c0678ced1fee0dba2bac687001e01f431d84e30cfe20f441f85a10d12091228ac08104890c261eb92d4848b29b433241818bfa349a0b1c0a1143604a412240cf9ed219ba03ec00f0bae028c41a802d1266073c29b888f0f26492c46388c105261f543f6816300fa0d0418488e3050a14542ba85ca801f20d40c087310e5e003c37492350f26020433b80cf0e7a1cb49a385368e5b1cb4337473d8faa381c7a9472d89c61a1c31d82cf91ca3682067c6f70d0e1c5438b887f09c5003e0c0872f0e5a1cc437b86bf0d0e1a2441a8665059e1c2c38a8bab0e2e17946d288871c521bb4174834b118e232c5068339067a18ec3ad88d306a60ef41da8129001e1cf4306400f8fda1fac47583e9019e003a443c4e30d0e1e4c43fc927102b394c31d42cf8302205416781cf0a6e22249d18792859f1a1c0c086f7059e199433785e30d7e1a2427188491c520ec4174860d10fe1cf641c873c90931a1c424867e859f1afc167481583021cbc39886f70d7e2054167c02d0db22b7c16784e2902b1a1c31d875b0cca19bc2f186f70d1220d42dc84e30d1614e446084250cee1fac3c9860d107220ec39e45b98d0e1d6c33285e30dee1a240e780830cfe139441f883d11d106060c085b909c5201689e8402868301f403c86ba830320540c08805076219fc33786bf0d0e212436b8adf1a0e23e462e865b08360d8427282590ec63a5c1cb8e2f21790b3e33f890b18ba13941b48763217a064400a82cf06961f74436834111c9212634486fb11f210dc405ca7f088f1aac49743b18ef2199433786870d1223c40e789390db238a422384e305d2139437d845d244e196c1aa83b11015201640a8665030219bc2f186bf0d0e1a243c9860d10fe073c36c88391076138c37d873da27623a427241818d0e1a2441a81810f2618340e789390db220e441d84e32276489c48184e50cb6106c22e835510091cee33286d90bca1afc5fa87950c2512be00f876f0a1a3b242574181902a20d40c0873d0e761f545fa83f114b2339239dc015026238a449c81cf11420a4c42488c70e76043c253c65d094e144a424c30b10d11cf60e784e3013e249c47281cf062e138c71486d90d7e24e422384e508ba0ba433285e511e21de448b86ff0e02102c4fc88490b0e184a007c00f271d060640a86650d0e20d433f873d15be221c00a8927062e060427188e5160923ae3c888eb07d12c16344890f0dfe1c0423a840d14fd221e41a88150e7a2b7c33f86bf013e04c44438b050d76166433f887d06d21d8c1de83b711f2106c39c8e5d07aa0d943d24b058d7e07f40da81f10ec6317427248878262071440a88350cfe1a1c3448887033607f40da8a7f03e2115c1d28a3109c5221e3ea87650e7a2b7c44386ba8e7b1afc03e807919da1aec5828131021e197c39e873b0cd22c343ea850d1196339418487a6961b00b429c9303118e21f4185836904bd2c1633f801510fa0da43b182cf1b4e1042493c7651609205641a86d50dd21bac37392350f2602044938f2f19da198432c89df021e239c40a8b058faa2aca40ac513195e0a1431782591029060618c8180924f0204493866f0b723da427145b9926616e2493c86d15ee23942718319124d2bde1f8938b280d249e499892693bf1b9c37586e919da277a577d2270cb52b7e36b86db00fd2b5e2a485c723992b169c086b6955b3ffc97b4aab8bae1c343a54a9d83221c4420988d90d6d2a660c58a57a01a064a0c1c183082506160c28404894b1294805480b8bca295c362817307fa202c34e4a978db22402402c3f707ea05d40b98805058a0bc448b86ff08e9298e25883f091bb041446e943c90e30e94438458f867e1adc2c784428d630dc400a8d850d62298a390ca590e422aca329cfd51afe35443298e36951b1c7435b488d8fb61d944468279069a1f4446286b90f3d2a1e3f68a8a8d4f17f41b48d271a9a1a9c3c78a870e3a076c19f850300d909ae3ad8389260a09ac1d54a8b8ed6386a53bc76909a61e7a1bec7ed06f929c62fb8d2694df180c6c04a6d923244121bec2570a460df43d34a6b83260382534c1930035298e0c9841894b7020c2724a5780d63182529cd8127062f1a526c54d09511a9e0c986a70ed2236a523cfbf0f1e031a522c09f018e097a520c525135e1d545ed8d21092e34c251bc3691bde11a414183e9076928c644889108d434adc95787e104f6381409886a11b0a264c097471d8e421c7400a438586c20f5c2fd833b1a0204a47128384833307a40cc49e18ee24f4249ec65b077e0f0409086a491d323a42aa869891d3234c83d835b1149) (q (ReplayFast.packedGroup 6 0x1a1433b42c78ffe111423c8445058e139400e863b1c52219437486d912722304436873b059e19ba23cc6e90bbe0b12222c01d0c7638a443286ed12721d943ea8c8a858f38a44328939088905f623c87631b9d0076437875b0db238a417487ff001e20440be85552276139422e9289058e1c0400e40dd81ba0fdc58b455387c6278a189c901120a0c4c25486b717aa2ffa210c56b09510b1600786870cee1834342866482c3007c7638beb00f615ba00ec4e50d0e003c40982c510221a2400e855302c2108481b88c88f271fb49fd42b7902e204c43a8556856b0ad415b87f900a91cb61b3904d01311c4e46b87750ee62f7237ac565106119ae0c5861d1d8e064a30ec56d0ee620aa207c771081d092e1258275014912763368bab1d92127453d45cba82a377c00a86030e2212a22e1c56b0dea377c28a45398eda225429c45b9905630dc2b2807e8b3b17dc53b8a8b03dd048e09192c70cb103ee0c58a650386180c07d856d003515d602887f30ba61a0c7458ed71cd114e62b5882a8a5b1d9465f452380fe062c35b451595be180c289c56b09ef1c3425444a399460424058449d8cda17fa227c565095111260c5801a88331b542fb88be87cb0dcc1e4864e869b19bc1e58ad48673020c59142cf8df64a220f1c76517061f6c9c5879e83833c048ef40c78d7e448c36c408fa6723ad41db403984ae0f549d2400f801e00e4063807d03c60b3c1998665011e24cc0e04333a1020204330904f021e35bc32b92150a26175c3a3408f8072138c4728835001e34ec343867f0c7620f441f875b0d1229b4206897f1222243c04785ab008729fc379804310310b3e31d86870dee1c5472984e2848b1c4c0408661209e18a46b78caf1fee39fa0f1c03900fa078c1228665059e138c49984a2865b1fb41a688c2859f19bc31d80810cee0b3c3434245865a0914271432d8c12078c01c866f106a003c69d867f0c7600b436185b8848b00e40f186f7043b205434341e380721a1c41a800f00fa34ec31d821d1266138c472824503c61992122c66f01020912185c6390ced078e33f84e30cde20f441f863b0d12078c27b8a6c83c7078c31d421d807220d4007807d043a139416c81c109c50b66472897e843b19bc343863b0106138c472821d0cde09166d08676843b138c47285df0fd60a4c3a58745119614e43418333284200542e18f69080907be0c986b68383070449241e39a62138a0b1c5230bbe1fac2ce41558bbe231c460830b0ff20d4203ec07d0f25036e41a8ba6818f003c41a8d3b0f2620d400783190d0e34ec33f883d107e00e427188e50c76036c06385a1063234ec33f84e30d12055428a867682ab1d6c16c86890bea0912063c31909c6236401c863b0d0e055406340db8632138c31d80a3093a036a0aac01503de07b47b383bc818f00e418c84e311ca1a1c46c863b001e1a2441a844f127219fc0aa8015093a0cb445d87eb12fe13940b1865b1262031c20c891b0321031e46c88d5018e08743d28e4904460ef409281e282c7236446a846f02c6031c10e87a503c6088c72441e391b23f0c1de874702621874335416384be106420d81e302c60642196c31909c6236446a87a1018e25fc2728a4526360c3c22483e482ab0c64271815508d209f64bf84e482ab0c64271863b01b71d6c06d827d0ced036e46c88d50bbe1fac3cf84a106722314196832f077a0ed406d88eb0d0604a40aa91cc8673236419c833d077a0ed406d88eb0d0604a40aa8ad6889f00e418c84e311ca18ec3438835089e127429686770bbe1fac93f82928a5b1d6c13ec97f09ca09f416cc6390cdd09f646c8ec905b2507413e8fef025223aa24ec3191b0e138a227c31909c6239400a88a1052619dc6c3831909c6236431d86871ece0ef409893510cdd0c664998da91c260c648774163a312199201cc83500fa1e4c3ea872d0eca1cf401c92d904aa19fc0b1809f018e0284352865b078208bc4c78bfd09c900e6396883500fa1e4c3b287d50e7a058c00783f1089e02047358b8700fe12740fe8d510071113e41a807d0f261d943ea872d0e7a1d0444483f1089e138c050800f109223642e587c91f86192c9c58e3f0a5a15d424387468c971c5c32587468b97199441a807d0f261d943ea867f0f9e354404285cb0c05212641a807d0f261d943ea872d07e212745c187cf1b02301224ec49d1abd113e03e88350f261cb43b287d50e7a058c00785dd00fe07f4227827b28da092c01c87fd8d720fc2227c83500fa1e4c3b287d50e5a1cf42ee807f03fa1d0445785df1112138c0b1867f001e0fc4312866f13d2096c64980390cca1ff42278710807329dc01c4625814204c438b8d550cbe18943a447418eca1f5439e809f01423dcc1a888c3118a177c2ee874107e22bdc6aa810e8e7b28347b9915b002a175c7c188c48e5b01f46e187928b97113c337416380fa1e4c41a81631ea515d624e86b90f9213741de852d17d111563ea8765141a501c8ad8cd120f9058e03e8793106a0c3c2ba816306020fc20b1c83500fa1e4c2ba866f061e058c332867f013e031c1f28d8104a2063430184e3089f1b0c42443e58142113c22a836907c915d60b187d50eca2fd465f89270e2e15d41f843e58ec60f922bac1310aea13746aa8c508aeb4d945ec84d10ec629247244449871e0eda180c7d50eca) (ReplayFast.packedGroup 6 0xfc256913b0042203a01fd13b01ea00fc010922708f2203a36ccb4d15b6025642b809488f317946fc88d317ae1b6423c8b0b06aa2c7a23cc86f220a44dc23c93de8db32db428c86d8901f4df48b946d997ae2d8c91688a71639165ea1b86fb169e2c5c9fa8b4c88f3364c23c85971122441a2cbc92f08f30c4c464835b97360bc2189c5e50d8a48ca063c6bf1c52031c30982e90976176a07ad13b007e24e436c9227058650dc37b83130c0634ec83c801f18fe06cc0dc8405155615c201fc02122760d6c23c922717ea165c2f288b9007e2d9458d8b0727be25fc20e83551de6203c1fa403f8bca24044bf803f0eaa21dc77980f49203357458f48b9871a044c45c8b1b160e2b6420e8d049173364c60785e5119222e422e891110da3dcc3a88ef310622c2a45ccafd1626418c5674597945e2d0459e8b1516021d5422e917310ea21dc7798d171fc608d42cb48a78bca364c46488319bd231dc488875510ee224446985090a4a0d742c889ed0976120ca0c8eb105ee0bc223cd22706b644ec3d4883111723b8c45393df08ba11e457e48b984f6229c22b93f127be11743aa8b170df635e4931811706a60ef2453c5e523962c0c7b68ef3162d20c6010874a8fa313047f5474b962a405459c435b92721b64558913b093e20c49138ee30db224e44809079106a106c1ad93df08ba1d2c57e435b86b61d2c2ec8b1a8e971d2c3aa8ef715e91d2e8858aed252e498a1adcb0716162c0c5118afd0bc60d6a24fc27b0fc21b6449c89010e96177c45388b91ee61f443b7849e9063489c49c8021167a2c54580841d1dbe3d348b986f715d621b455440f58bca2c1c5858fa115ca2bfc69e892f11a613047be896f13ae506405f8feb01e911e622f84610bca11e45a786fb18da172448744798eaa11e411d910b107620e491287870976176c4db44798eaa117c2f28aed143e498c37d8359178a11e406646b3877e044c7719287024a1aca0cac9010db2489c426893922761d9c60c8901032a389c4188e28860b2134440876d105a065649c8ef5060a0652149c86d05261aa2558c5fd0e160c4a161ce27058520c61878f4f106248a42b749d392721b6477a46738eda2204426893900ea30dc714890913a6177455887e10ce512b642e89390faa1d9425683f0920b2d043aa8b3c8e9724e436c8905120231fc0dc8aab0e961c446654af783221c4435b4aa98fc21b64189840f0c052a8e59f8b091e4e2b6a545c36924a211a404a4a7b921e1bfc3808c1306ae0e2465e8c14948b17f43858d2711ce1962338c7d90a0e35447ea45d9922619c44bf459f8bb2135c2cf4a2d87860f0432881b10d49288608981b11dc5278e2fe870b0cad27864648846931307e409d40b7891202dc24245438ee6150a4a4c5870b1235aa2cfc5650b3d24fe108826c925317f45c849258a0e422c5d5863c921712ec539435b8eaa244c46987050e060d6c1ae878312fe12ec43b8a72888f0bc407486fb088d240e25d8359048626342848025223523ae862865091d3234c6a18bfa91c71c4400a48d9879e0f4457881b115b1053e235814e91971b140d18614919317947a248bba56e4abc0f5807291472bac0d88ad2911f243c62385af242121c638586d910cb17f4254485b8966090a0f7c60303dd090e1ab82428a1f17d4693417582ea48ea279c4f30aa2126a1d2c8710a1e0e9408289290a1a44fa3e0d06117d51ba611a87868cd7139c5d7460f826a0fa223cd0ab08f21ed224bc009092e1ed22e4c0911df5125619384948727349c3b883928aab195c32c850d13c228b21c9cd2707261dbc234846b025e4ad432f44798aaa16c20aac5650036037633581912125036e3f986288043073c01086610bea183a010c0dd01b6424401040db944219e449c86e91552177c3a7820103fe31fc34587c1014617240aa402181ba19e437480db032e34ec451802081b7037442d810918fe1f0420d80e32276489c06d8b110e3204ac1c040db81ba288437486790c5212c406d40dd88f2424406e447992721ba433a888e81bb44ec06e85f708f2138c337901509c911e687e80dd0bee065c10285e1244e44ec01986f910ca11e4588486598da036c37d91df20321aac00040dda44e44ec87e88bb096240bc43280db16aa2dac0958bd116f1036e913913b21fa22fc06e891327be4fc406d8eb081bb1bec58b8f6d083a1174779869701b922fe58186fb0f19219689d86e9244e006c83c8ba70366219422648bb8dd218c4451c6e920f237cc5d341f188d607c223cc47916f1156e2fa855a91431c2c44ac5f7206212a2447c5df21621d3c0dc9078910f17dc0de81b310ff1fcc31848698bee1adc3f992e290930d742d848158416256a37ccad5159e405457144ed89da1be473645d39c06263c2e98ed70e8d204e49f8b8e8fe7006c7a486b68e77234434e4573895e14342b985c1071513de2b384f68cc72dac92c8b728333042c39d409386c2198c7548c83200204bc281809301c2066432c47db914601fa3e4cea919060e723d2c3d115a11e7e1e78afa8e77135455141458bea065c1e6827302891bb64728dad0c7511e65b587550bc2234c3ff844506e644ec09544459d7a2e4c5bf42cf86e60e041c38d77025608bc03b8afa8187076406142c78502051200ec7ff001e1ba4332801d0c76111430682c70fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c2c5838a23178a067c3f189f6829f06340a783150cca19441c982170cee196c3068a7d230a1a921c9c315001e0c543288665029e2fd432d80f1003a19fc1d787c30e1617f41c9484d803a22e2394c4a90ada07ba257c56d095d0ae600e8b0f002e0ae46b98aff09fb1c2c4944315803a053c18a84fd145e2cf45a2895f000a2d044078b1489fb2fd427e8a7d101e00743948b1b000a2da2394c729000a2b9c6818ace901f22043b68a7d1d5630dc764877f84c60a040524729803a2b8459a918515f113f600e8bf509fa2da42d1c0170a7b4dd447b44fd89fa005c29e8add0d0a2b4229ec017079623dc21c843b0a7a0474541901f02b3056417844fd803a292c5bb8ae1289a0f2c07882931646185c1d785e10e160e4a18ac01d029e2fd431a87a9161e2c1c5808acd15fe130418382b914fa1db44408ae5093e3d547f584e70b46275c51e8ff31aa6271c4f984fd091a04ba15cc01d160e2c3c00b8fa119f9056607880310dbe185c3bf880e829f00740a7867f0c1a196c332865108660f0c0788b93001e29f46bb86a4829f0074089901f02b229f41f4814f05722cf45a38ad3168a396421987e3172621348f392c506fe21045938357062235d42c842b982b2053c53e81130e5208ac18a8b6b05c22b8c21982b8862b044c53e872904560fa43ff901f109a0c545788ad916962e4c6b888fd046e283a426c8810eda1f7c761897b22b6140414089bd020a01041db8457132d1ca600e885716d1053e00e88810eda29f4089901f161e2c1c5888b01159a2c0c24a8ae50e521f8c2068e31178a0d7c52f87df1d86246418b897b0a02258c4de82810836053c6ed4159803a21340ac887111732d1421993ca82b3035c0ac487192ca0074089885d203e2d4c5bb92fd15c24f04391940d178a234c07890ab1d26130c481844708be446a42ec01d12ca2da242bc01d15c24f3ca0680f1136d213600e8113203e2c3c5838b0b16222c0458185958fc613867188bc513ed0c5600e93c7045612b480f831509c242b4027859504760bc40cf8c6d238a11d2394c01d278e2c1c5808acd16062bfc572849f060e26e426084e709d21ca451e81ad1731056600e8b7f16d62bec0ac8b78901f234c88f835706b22632149c755244a0a4c7794315998608ec18a480790ea243a3d9c6750a951d062fe8f968ce71294224436586760d94680464f8bfa1c7421046258bea34d22cbc6bf0d6d108621086b70322005229ecb65166214f487d458d96362c5467e8b12895b2a14327449f959a2b947078afe892b2c042f18b0288f3179474043a58b1a15ba177c2ef074906561898c0f0329073e6d78c4b11a500760e7801c88ab0d841ea809a889b220490943f98ea61b7c4a089f117f21e1c2618846844308841198bfa877709dc1dc435b90da2b0a0cac19517361d5491286df11a60d644c6861706f64cc2182c5e90bce0bc40d689c70dbe2fec11042c3900e0f1c9774239863611d20dbc755107606da0e3c3d7077506de11c8784832b34f41ad417d8e660244520899d135e2664190853f075504ae41d91810f09009e015802700520bfc511403f98d228ca010c61d020a2ef200ec021007e199400e8195244e183432d8305227613941aa841d02563b7435281b120d61942095d2270cb6139431d8753145619ba00ec03f09c61a1c00e800f0042199449c913b09ca04ac31d88e502fa4a2437b86fb0cde394433b8e1d20fe18320bec6870c761d6c472800f244e196c0be88710a9a20420bec3550c761d6c931866e825700fc89d84e509c61a1c00e80210cca24e409585e502fa0dcc16181b717ea071c306885d1e1a0fc422a8909061e18940fe844c838f2fd433b8edd09821a941c688ea836f00fc01086650bca138c22e801d127219bc37d93970c1a21747868909061e1d04436891682fb00fc577412b807e13942718687003a24e4558803f1272138c343801d210a1834913865b093e3b74352408786d205f201fc03f010e06545b5922716221c640108b47149e21343ff893911e244ec592812b083a3d8476e928508562bec06b81b116e62d540db8949129506de3a987850f061fec0db890706b21afc78b40c78186119c1958494818327ec3d94087807e071c89d80c1032a489c3ff89d31b2611e465e90950e8614944ce80c708ba05cc45f8a21010d05ce1aa841d20ea345a043c99d181e17945838e5f1192021c46989ed22960bc40b983f8818f1794913893916362bf477a90ab1192031a23cd22d163a2c244558911063e091a1fac0c513210ae6078924f12da0e1a0e3c305007d03060ca92270ffe008458083c5167a071c533913b162a11741aa841d1a2e3bcc76f8fe3230203020e3c021032a2cf49138b010ce629f49d68b14832b213449c819481830fd41c0823501821a5c0ce81c6807f008401f8b4712720ae442e8a970bca44ec5bc9227025611e46098b7288f312b415c435383ae0a2215cc021007e2d1c5bc8b6b2276489c5928755149e1c640958b1111a64894149cd3d17363d8436f82f081eb0d644c682b8815708ec2f2875523ee0d5c1ac8b9b0f0e0c4c4c6403f927200fc42e8a97095a44ec01080f5244e165c2f28c0f286e0d4c22e897f1fba0a4c1e283551de63f8c8c1869101550d4e58f8b1d15fa4c448828c130712115c1a9826514f60ef4094801081eb) (ReplayFast.packedGroup 6 0x3cc09f8007008a2daa0acc22f1ae101160228b4b003a2da451d8159026a0de40ca4159803a2da41158a3b15b203c48c380eb0d7e2b7c47a8a830c360ba43ff8ab681d717f438586690bbe1d1ca1086b6808b007428d8b6916c628ec2f1822b008a1d743af83c506be256403585db138a131c30b40458bc6067c5b18fa51476011465e80c18bc6234c1ac835707e6253c8dc4045803a178c5b488d306b20d5c0cf8005163608ac5b18fa501e23444862835f230e1afc006848d091e40645e4868d0f6e1bdc995936d04ca30540f782e9050e0972003c0f3027e03040ac80eb0ea601145eb828b0456001c91290ab0ff60f941e58a51002e06c456840eb947e2cbc26080eb119a1d643ab8f7d060e42b42ed4159803a292c59a944d16e21d4c075cbfb047608d411e88e911a2294436f806712a2275c45691a103563c9c025404582b201143a9822b17ae0a2c85585e314a22ca2022cb4d147e2cbc2f184c104562efc7be86cb01d623a4449804482b300749e08b35289a2dc40a7c75311d10306079813f029e056406083c505262dcc3a98a4f000a48947ac90ad04562c9417886df11a60d644c68a8b217e1e1a149c3c501e62f5c8568293069a1d4c8a7910f12890d3631a81350db22bca060c01d16fe2dc43a983c5244a030446985e5032b1c2c3a040c18ea6443c34180c10252364c2aa4159827e0f140798159032a293c5b98753244a0a2a0cad22517ae42b40ca8753051506565a6835f178a25120acc01d125600740798b710ea62d4c9e08b7f029e04fc91288d3260a067c060c0c1050e19ac44140c1803a1d4c5258af9279e03020a7c13f01e6053c00e834d032a044c5eb8158832b0074570801d16e20f2c3a986690c6a146c88781950ffe150400e83cb244a1d4c0788a4b11a646f430b83590976090c2d889f5132a2724a168c9b0d1a24fc8858d7705fa211a0cac01d051a2ddc273819513c5053e00e814f069b2dfc5278ae3079605620a7c14f04562f5c856815907960d3456d85e31f4a067c5054159a15a08ac912828b119a233c3a9804f0ef6056456d428ba15a08ac7ac837705e1053e00e8a4b15c24f045b88b530ea6234ca0693051a9212ec1218cbd0a1104fe00e80f3161e288c5838b11161204fc0a7828b026a0f761bc851085172c2457f8e5f1c022c1c5fd8113003a2c3c57f88250982496442082fb14460a2c1438919081a0bcc50589a7236602da145c01d159a2c3c57f84c114462b9424f82331eaa3fac1ee89d70e1617f423a91b30a3d053e5838b1101e62c2409f801d0cd22c2472f8b11160e288c587814f0252155436188f51086443c6c9840d1415053e3348b110516053c2a0c5e10bca278c2aa84ff0efd053e00e8b11159a19a42ef8b091cbe2c1c587814f050e1fe408988d3221e20948a7911f095a12c42a58541008e139c64d919b182a13247e68912895b1e1c92c82fb10290a2e00e8b0716122c3c412914f1cbe288c00b920315062fe447b8911121e1ec436682f90de5053e00e8acd1cbe2c3c4698b09221e2c1c8a786690a3618d451184ad15ca447c7ec82f11416271c0e291b30442053c84987c3113a0a2c4c647c3a4b2184c41a86c30c3a17f42aa877f9ff604ba0a7c01d1cbe2c3c584910f160e005c9018783285a1ec209fc01d161e288c58184951f4a26e40cf8a0b108604fc5fc40f3803a03cc33f865b0cca053c016856101061b0c00784e5085223ea0a7c0f30cca196c0a7877f003a19b433f812917e615523bfc0f30cca196c3bf87c31102007433f8b931a0e20d436182b88f871dfc079866f0f86138a3bfc0f30727003c32d801d172619fa079c18d003a03cc5a28b4716022cf40a7884d000a2c541c9880f16710e4e58083c514fa04d43e18b27003a2d1458090ad145e2bac72c91511cfa471400182f1129a45b40cf8474852708ec91290ad0456454444d82f1131a1fba079c393078a0a4c0a780f304fe1f943bf80051066203c58d483387260f140a780f304fe0a4c3f2877f000a09fc3f2880f162643c46ed94428eff00745b48b35289a48943bf47e591021f84419840f09391dfe00e8af9279e473c7a58bfb1ef235d4859858905fa176a07dc19f14bd03ce0798393052622043b6814f026a29f4002803f01f62c6c7558c3706f21dfc30140fb872603cc3f28293000a053c53e803f110204d41bc82b9106a388c47b82010db6106c07d8b1321e23dba3f2c0f307260a4c5f9838c81e700741c983c505262dfc5a9801d16d2292c3ff8a7d15f24f3c3e18b35239e2fec7b780f3219a252417e894a8f8722043b6838d170a3b0a1c9c01d161e2c1c5118293029e04d41bc83930a231c2c2fe90808727125400e8b0f144604d41bc801d161e22041c68aff177e1afc15c88351c4623dc100841b01f6376a15cc5390c3a14440828d5305710e36440876d0fbe3b0c4bd85010502041415cc60317790a4e0a782b9078a0e4c4b2801d16ee0e3414945558e1617f432c4293803a2da4525866d15f20a4c0558b230e1617f42aa43938726259415c4393803a0ae40a78b5316ee4bf49e0801d125600745b480e9062a0db6a2688e916690c561ed836c81d300745b48a4b15f24f3c055910b23ee20e441d83570fca1e1c0748611035635da15cc2b9162109fe89687df1f02283413f42b985722c0c24a801d161e)) (q (ReplayFast.packedGroup 6 0x8fc59a828b0dee195c091865909ce2b8408b8d1906ee161c2c1852085171f84487891310da115c2c58f73081e043c1ca92b480cf1624033423f8fc219d42ef8d3f047e0abc49242638bd61bec4018808847b007441d8a7d16ed019e00e828706ee10c40d2848514aa117c4d28a7d125e2dda013c01d0042009c5b48b6b00ce14f207bc065046e0d1c752838709160d640fc897101ed07462f5828b0186472a033c01d16d2005c440876d0ffe20d45788a3b0006001458d805d170220b441593751a0e227c35f86c708ae283c1b4813b046e0d1c0e890a905360e1c817863302822af2013c01d0042000c0138b7f172600745bf8afb215a293c8a88b81062208ec21982bd219a0dfc3c38243096a19d459b40278042009c5c9806683430ba411e8e93246a42cc07181a10f1102f66c9837480cf00740138021000618245258af9279e45943c58751119a233c97e87550962375444090b501c6069c05e841f085630dc18889c31c76146c02b8066817b00742c28579097e1a6459a86fb042e2d4a033c01d0f5248d41b68633166a001c54d40278042019c4208843000a2e0401383c705e60bc44d4898712fa10cc44f8d9308ae117c29285a10dfe243c2d680bd15ce29541b481f9026a42641f48179011e1a7c2f58aec817b08ec6bb837f0a2e234434f4067803a0084001860914962be49e7841f07d6019c0d1819c80cf019c2c385890afa1e1c17f88cd0eb21d5c8a6869d130202f42c841a3803a2be441a82e91076346c8cf826316ee115c13280a50eda220451e91d10a5d067600e8d9314960cac1bb8431219a35dc1bf8787017e06740d188d106ae1cec242869b0922117c37f8a7286ef00746c98a4b12960bc41bac891220e24ba195c01d14960d34195436d8fbe177c3d9434d835206ac1c3432b8aa61b4a157cc0d025a28320ddc2c1131d008600e8b11160e288c58787e300420a1c53e8b0b1f42005c54191e91a8a3a340d582f112b633dc005820b0412234c15b8693102d008600e8b11160e288c58780030c12008447a88f71bb606ec2fb90c101e506ee00e81ab161e376c3f18a230f521b1c6c982f305e206ec57f828b160600cc330872b021e283400a8317050611a449789930a5e0584585428b800e22447b441bb97ea2c0c2f586fb18da0332010c01d161e2c1c0018835002e20dc44081bb0bee00820e8c5df0fbe248a0ddcb110f52364c0ca8aff000e2c0c01986610e56043c00a831700ea22ac22e8afc832b22043b6814f8bbe1f7c3bb40f383561e1474682f90b99001e2f591cb1ed2067c8b6832b0b91000e001860d01e6199432d80070cee1e5400e863b0ea619fc344814f0bd2179c0ca8bfb046a16440dd823d05161b2c18841bb8d9a186a0cac14f0bca178c337870b0bc203c432881d11e59001e07980030c76199432d860d000e06540dd85e10bc6179433786690e163cb4149c3c30ca1065631d801d06ea0d641ab87530cca19fc3c38195131a210c3fd4195803a08ac33f4007800603cc332863b0c1a001c0ca428b8bd2263430d4195803a196c33f90ad003a19fc3a98f590cb6065434481bb0bd2179c18892250b2106ee3a988d2832b10ec7af4007803a183431d87530cfe196c468800681eb1afc361870b0e8203aa060cd31071244141938726800f489446990ad045603d2001c0f3000e2c0459e8a670182065458083c5003a28bc5808b45167e2c9c0258b39000a2c544af8b41221e42b48a781d5141609742f08d271ff21dcc05c81bb13ca000a12ec8d321560d640dd41d583362e0421d8e230e1617f447c80dd0b2d06ee03582f113b614ac2e784b509d61482025c825221e42b427880450bda17bc64d88d1027e282c23a82e7055203a44a883cb009504fe382891303aa38ca060c007167a03cc59f8a67160204fc0608195968e158442640c1803a2d1428d8a2f000a257c8a790ad162a2d040ca85e111a203a40d88b390cd2349c7fc8773017204bc06085f10aa906c62f685ef0181065600e8b45145e257c5a08005162a011459c8669032a17f44f185551ff24ea20cac01d168a209451790ad229e2e043eb413f878a2c02074c43b1ce223e2060c06b05e2271429584c50dd10116412910f215a234c855819f06b21c9c5058643175e253c11d83c923cd001e00e8007005a02a42b0804516d21b0c00b88fb0852020c58d404581e6001c022802d015215845f9801d1bf200b42f2836c808b001c02280a917e600b2055c6c30ad20de2022c01d0bbe001c01685e5126615840548b77008a1c543348e510e9a1afc0dd8d110d7602ac570859915f201442bb4045803a001c022856116ee177c0798df9005a179449980a916a603a48f68ef30a6e4e145914045803a24aa003c01d01e604fc0038a3b16d22dac02280c1032a0f7456c4195803a2da45968005163608ac5b18a3b01e20ebc38585fd032a06c4688806f0d7e37e4103c6b7040b062c71180dc8363007407883cb16d228ec46883a71b2210e417886df040a081c1c48b65141e23d435f8728832b1b2c25e82ae80df0f2c115806f1a22431446984b306ae0d64121852b062210e42fc88f6818300745b48b2d16c628ec5a585e309e23e940cf806f2336065406083c512b22512060c68d018106562f1806f236a13c411583cb218a0464259852b00020bc44ac868c808b) (ReplayFast.packedGroup 6 0x4b144c841a780622c1c42e801d00622da458380051636341c5c98589106a1afc3ff80030cc217d49ba8a3b03aa283c17d8387021e0a2c07190930ba218cc817882a82f3243c47a868f1021009e00e93f7220a009a06ec8d3182e0f7c12140db8dba213c0aa40d78e3a01162b5833e806300c42b080db006224cc0018021015201142ad801d0ea600b45a985eb01ad011600e8b710ac22592018c01d00620114010800301ba2f5c0bc8b11000a11146838b250d7e069c2fb820515ee1adc849870d042600520d3cb931082001459284330ea608541438b8100b20c444cc81a716aa00cc33082bd046a1eb4469837b059e043c1b781b1a126084a0d3c7530bd642ac469824309ea326c346826c82f30a1c0b9c825229e1d4c10a81732366118454a8529016d05ce3a9910f104a1df4048843713520acc47c40dd806200845b98021161210cc51f80030c1200146a290ad1726341c58e8b6d106a210435f80dd0bee173457b820502aa066c84986b70b7201fc38688d718be42f206ec0211612000c0b98b4d0cc242b451f8b9310822e041f1898300b2280418882f3086643346a28005057a08d44cb87ad08b2117c4698ec506b2090c37f80dc82e710cc6a2812281bb243c3cc8179019a154434f404b809601d621691f4809729e43a9910f229e282c32291ee806300740108b710ea62dfc5878045050e000c412804b003a1ffc5878a4b006201d45a9803301ba1b5438582070385037600e87ff0ea6443c4128b0f1496364c28480910f5a268c469802706b22ebc4dd828b166901d63a9910f104a38c403a4031803a1d4c5258357046a00c4215837f17f21e1c0d383ac80eb1d4c1f98bae809700745b88b7f14964dbc5bb828d121e244427386f703b21ccc4d7804b16a62a6c1c5404ba21e14246128f6904d60fca022c0dd00ea0084001860917ae42b40228b7315f61d4c11d91510866341c15e837f069a198433a88d10b9a2d5459b8c1104b9011603a80dd02e600848568bd7000a000c131804500962b9c0ea843308b21df2025c6610e1d01168a78753221e2094856860905ba08ec38786791cfa1df402289e515a901163a9804b0362011216ed0ad15da38c46838a0b08ea45ac509426395e6238468340dd82e601d4010800314462c4472f8b0915ca453c7ec882504c62bf406e8b030066198414582af0daa2282157c74323fa0bc2145c01d0cc20da408781372126005448f846905ba10441128ea917b206cc2aa856f07d9037657e8b11221e2b947ec8a231c62282c0cd8437152a388c47c84570d7e1b241b485f701ba055485e807e84c701d458880211cbe2c24887882515ca3f6451181730ffe0fac6ed913708ba116454a89a0833b23441ae819f0e4e102c2928e6f13aa28742d8417380ea00840018609033a05ca11ec2f10926266c548419d802e37e48858a1f12be2bd20b9c01700422c445848b0b15ca480c059890f060609a4133925914ba23dc5f2891107de26d203ac01d00422dc43a98b7f279e2be458780030c1245940b9801d0ffe2dc457c93cf1852161c3a9910f104a20d4587860900ea2c8c0ce8e311b262d4c01986d50e16037435b419d881627e4423842f068e04ec74980f702820a6a03ac01d149601d479f894a82e700745b88c290b0e1d4c5bf910f104a292c9b7828d16ee243c48890330a7e07641f9819d1259057e2f58b4a81db0d5461140d7803a03b2010c02101ae158406dc08301b5035e00e80210152158497e80d681db3bcc19c40d7803a0ce400e802d1de617ac1778b5280eb109c7a64027803a2c8c9fb81728043007406b8a4f16d62dfc01380210006182436a800512be42b45928b7900ea29f441a8afb11ee057c47a40db802e339a06bc0d700420e84010802701ae0a1c0e180030bee1b5457b8a0d01b603b40d140db94fa1f8433a85df1a7e17dc36a8af7141a103c0c980da8387007459193f706aa10744bf8edf048e116418f8a11134a460c1a441a38fc23dcc2c5840f0ede418453440d7803a009c010800301ae2da49ba88f7003a2da400b88350daa01d40028b1a81af009c00180d709fa03b638586610daa225206bc02101da035c5c9415fa2a2101a076c01d00061b542fb802115f24f3c5a9841f01da459485a878b119e4bf420d84b11baa01d40718e230c66062c0e187370d6d03b600e8e310042107c00186d5106a068c03a801d106a107c9e7800306d2057c0764075910214e430e807507f6238c0f740ed803a4f3c59a8d75083e0da4525800325fa2ddc3c38839096203b433c863301c60e0c1ac89dc81db007459a93cf15f2292c1f48ae10c7e22f407682650d2a361c1da415f803a057c25887870ea24bf4440814e82bf1f7c33a85df1a7e0db4319805302be112c07f41a1a59e188a06bc0030bee20d400b876d110218746af406791020ae2013c021004e019c53e885c80cf009c06b8067004e0e8401041238bd61bec7b48c6d033e1aac2e44067804e00840018067003a08f45a98033003a364c3f086610e5617fc14586f70dfe048c32c8ae1022e34640d082630a4a12e41ac85f3258a426405c88d3045e107413a92fd014a2c8a131c3171d69068621781a0847b00742f586fb1ed2472c436845727ee0da413d858b077a139c3234067804e0084001801d0fc21ea46c9823d00ce098c5a980331536))) (q (q (ReplayFast.packedGroup 6 0x1d6c2108263121e1ec42778cbd006e4412210c4210041010e00081cb07d602740108779093e17f438590810456407c6838b93197a265c35f86cb0952153425e875b10de40e40218e52897b2b7450782fb1ae1127e31a937d26ba10cc2108b27121e380465e8459125910863348a448003072c0108767109608142e190f5002a000451f826d1a0e1afc4cb8af708ae0ce63df86028003008442581cb0b861d9c87a8015038a114c102809d08420acc12e83ed1f4a32f420589db0672098c21491b52336414c2e78521096600040f882bc8673008442585c30ece08143f581f11aae0ce2210c7790ffe212c24f876721ea108224fca2f00ca2ce2210c84b0b860054388842083e3247c00a871103fe04940f84421840a00fc4cb8d0708ae1afc3df860308410cd62ef833488a7212c10287670e1617f435b833f0db62b7c2b685b905ae0dc456090928397072c1f9c26b09722c420e5c0c307e6027406f82cf0566081c195841d0bb1037e6ed80df14462c045848afd1606125422e8a9511ee36f468d80fa81bf00146ed8b1d144e2c5c58a835f01be3e9447b86cd128a0bec17b816f1ae2072c65e83a287e70274010877908a6376c1f98a2316022c2457e845d152a317447b86cb0927346c8828a0e87e7027422983f3092600146ed8b1d144e2c4c58a9311163e037c47b875b0d9620fc3d884ef1289124e04e845307e60084425800501be119e35f806c88a717f438582cf0566081c1aa841d1e4e420415e43f3813a0fcc5808afd01ea31721f9c09d07e510ee22c8a1487e70a9407a905a80db17f43858513095201b42b6865f026218ac09740e990961d9c371409d813a0b7439c80c30926114a061c2dd0cb60014272409d80420204304809d16e609ac5278b11166e10cc47c800517262c942c4843b09262d545bc831b10c220fc2e680e9152a23440618466813b0084040849f0876124c196809d16122c0c57f92031b422c2a196c26d04c609741a68da105dd02762498081065a10ec36a85f70c121de425f901f013a0fcc28b409d965e2db456d8af32072341c5c985890b9a06a404e43f3a43e12f4134826700ca1d6c4378d31122a0fca28bd01f169a2ca45a78aed15aa40b42198cbd08b234c49279033137512fe6a6909a897b0e24032432d8daa17dc57b8493065a329c0c588870d6e1c3400a83690f1d0cb63f686d50bee2bdc2ce8a8714ee1bdc3868193121e0054434886d0659127e01080810c121de425e849f14460b3c57e8b031bb6416c47b8e3108ba12142c48a9505d70bac241449f8a2e127c3ff84be8a2f09b4131825d040e0cac0e184291b7a38c41238fa51a2e0a4417344bf983e001458e8065162d12f636a80210bee1c2c19944b9800a2c9224fc005163a2c4c58b93111b422c7a208ca2306f22c021ecca7f225e0bc21cac1911512007c2c7439388e229847a842cb8d8617946888378854b0acc0028b14844b1b0c689837883d30da42fa8d271a9a1da447388dd14d5021e370807e804300840438a5b00420b74002865a810f07a43d4802105ba183432d84e3000a139400180870cde2e4c00788370246124a047c00f1725021e1b485f50cc21cac043810f0ec6023c00a83951bde0fa20f4c02109c61a2416e860d0cb61ce40028393044a19bc31d84e50006124c37d8b9311f21b24018859283630b2c16e405da2ae0f6c1b48003036211ac09281ff1e0a470420881e900ba075645787468363424c0d883fb002a075441582a5205e3c2a0eac77303a90a9661b85b48373177c3fc805107b2086476b8c6a835f19bc24985eb09c61bec31d82a5035e19d40dc42a5a46a1b9c3ee834f10a20b5c43688c7105e20b42eb87730add06be33784930bd61bec1b4863b054a06bc0dccd0b0ced06be2ef90b10e9e06bc0dc8d6308250a9624f84b90362005415285d72192388a25cc36908d604940ff91c10e9207a420842a5a12600541fd85d70e9e231c3a288c104020a942e085431d21127e2ef8883226617141ec44938bee1b54145439380420e4a145caf7040a144c2ea422580420b7432d800509ca000c2fa86611726003c1458d27044a04ca229c00f11ed111633085f5021e424c0d88bab244200541c585bf17d510ee33085f50daa1c2c4f19081095203ac036434199b619da00ec01d068110e600e863e873700741cd415d803a057206fc01d01bd053600e814c8863007430f41e5803a0792215c01d153510a600e93c8851b0074146403b803a00ea213c01d2481107e00e887c875f00741d74411803a42a21f7c01d28990fb600e93c087cb007497e43dd803a16ea1e5c01d26c50f2600e9348875b007488043a1803a49f21c1c01d0e450dee00e891c86eb00749af434d803a4dba1a4c01d26ad0ce600e940c865700749fb4317803a4d92181c01d19d90bfe00e8a4a85df00745bb42dd803a19fa167c01d161d0af600e8ae0856700745a2426d803a2dc2135c01d16fd098e00e8b3484bb00745a9423b803a114a11ac01d16d1084e00e8af8840f00745914031908622ca010c01d00622da401085610b4500860188b07004221720d3c5f70daa12a2010c01d0ffe00c40d38b4b16d22dac0108b63160e28ec001860900c9075607f85d080cb341c5c98589000a265c7d28e31197a149423a89af136226cc4c2884500ca04ec17d86cf03f2) (ReplayFast.packedGroup 6 0x2560108027012a0da40948a1b002a11a41de8265067a19541e540958042000404a8135010205de5f980f7945e2bac21988f90d8e32f46c980f7055d04264ae804904d240f43dc40ed94660b2c59c40c3947e2cfc1128b4c804f030c1f98027038a0004084824b05fe0b3c136832b06aa36bc68b80ed075a36f484a820902ee29ca125c109000200843bc82b11446092c58442b1800a04220acc0a10e2e043c09884a68213009c000820715fa04240ac824f01bf17d4330810e804f030c00080df04d60b3c13682071b7a42540138d9310010a963758bee84633e9427a82b081bf208406f41758fd625da06fc00101be05d4118827596222c2457f8cdb160508c6118827504f309b412e8cdb04c509d6002824f963a2c5c66d8b1282eb0004010877902ea288c58882cf16122bf4125c45d18ba2a5436381cf8926181a0bac2310002092c17f826d040e0cac1aa83a102ea42546de8edf0d2e05dc0e78508849700040e58021048b17d41228332839700140acca2705962c5206fc0210ef202040e580df16220b3c57e8ddb02b1037e0e580210102000411880df048f097419591ca846312e413541cb8042020400081cb059e2bf46928b0084571cd413541cb8042020400081cb04d62c94106cd25168d072e010866900020424002835501021fac2ef826d06560acc20e85e5048e12141a181f30e8e304c177884b21261932084c0210102027692982068003008400087650faa027411881cb02120284388819106d2010c3b18395217a08ac56f820c8463027406140e98dee3a7a04ec02100021f543b2809d039603a40848711032208c41158af7067e1b541c0423183221c4405080210396177c1b5820d0d7e1b5c36d8adf070623e4653841b05a6180c19f823100a60654439857084631f541a78255181637d43d3420d83221c443ea876515ee101430184ab1c7e110c425824b0329042607481cb0faa2834084822b041a1b5436d8adf194e093c1a5801484571f54115420d8212283410682a4841f09e499f420d8faa1d942eb870d041e1adc735818b0e3e01fa084ca0d0faa1d942ef820d04620422106c897067104262ef8a0d0faa1d94084805310e638fc1c9871f00fe062c224820d0d6d04261b58a0d02120054446908b1096329c42f86728213497c38684f704ea07ba074c1cb0faa1d9408480e90e2206441bf822b15ee0cfc1c0c6db15590dfe0ff81910e22177c341893b0e8e0dc45408ade81d3042450680e9049e0a921a5c34b11861cfc46243399b0a180a152ca0d0eca1f54557424f83961f543b285d70e1a08ac10782318e3e2b7a115cac70c05083e3b286b70952062c55640e98bbe1a0c49d80e8841b1c342b840e98eca225c074418f8bee063a0e5c7d50eca1c2c2fe8cbf0e4203a40c88af70b1e1b6c440884b0b7103a63ea876510c61ac204ec3f3000200843bc809d14460b3c57e80e91bb611740ac860911ee2a5482d8d1b038716242e6415988ba2c0c1678a2316020d7c47b8a9502b2346c5074159859e08345818a23160212541af8bc51372067c52f86451e8d03a61678afd004218d449381c51bb644dc22e8483063e285204ec0010f52008404e80e905fe0974103832b0386107476f897f1c620d541238485068a28443b088ab130a056415e94671bda42641184159826a04240fc9171056503a604e80010042376c074815911ee20d4002905b183e2c5c5898acf132e3d4c718845f045e39f41bf85f911a245b423a41599bb600841b58005071a0562074c7d50396042400280e902b1042673585f70daa19e4065862d1ea6426c084824e83971f542ef836b0d06072c4258539032a302c446834f002a2b7c3888858839700140acca27162a2c5c1158b1e813b000401087d50eca17f404e8159057a081c0e1841d06aa0a1c793901d0566038c36a86610c59056600080210eca1f5404e85fd0e1613f4493810f0262198432f82a50a1a0014567815917d902762fe866d199a4b1c2aa40018042072c00082dd0cb6023c021c3690ece212c10285c321ea1d8c00a90bd0f7e2b7c3018af6806f23d440886bf149900060e5809d004200045b98b4704d6293c5888433006e2d5417088fd1a0e23dc35f86cd00862de43ad895514fe304c4f3824300df13d4808864303ae305c3844043906a1de43ff87670b86172c87a8a0f0aca15b400a82e91a361c4403f84571b1e07ba01bc5fd0e1609ac5888433149e341c35f86b7040a2de43ad908101ea2b8c59b80f1074e01ba000c1cb013a00045118b01059e2c2401b8b03092a26e40cf8cbd14be0ba421a8adf11ee20fc68d8b0b08ae081419c828a806f0004584809d1602072c010845324062c2c3ad85fd0e1618d41678a23081a32f4488890f08ae11841b49081125a00442d585af102220643dd8955041e2ad2000c09d0042000401b8043147e09b45b68b3f169a10cc115c35f11ee20fc5e28919132d010e02182ff05660974177875b24c60d5c1ac8e310181010e3bc8043086600fc1158b931a0e32f422c8589146a2d3c50784bd178a05bc09a83a2808728bc59c8b4108662e4c68390391c6216242e681a907020d5c1ac80c0806f000404e870b0bfa00dc51f826d16da2cfc2198043165e341c47b86cd12aa420456d8aa310b632d2021c26d01ea341a01bc6350002072c021834d05de)) (q (ReplayFast.packedGroup 6 0x38b41de84e7022e190a04ec47904ba2c0c56a8b390d86344203cc00d0082009c000813500f200461358011162101e63d4802100f2021612e8f6906b639ba03cc411086603b45c98b810a9e1bec405812280cb0104013800107e622fc0e5824680830084013800d0faa1d9403c806506d20214235809d07d2112c1db8f2509a6010204ec0a106d639ac3ea87650fd2325c13d81e30dd607f41de81ed1f290216010800d0eca009c03c8065146e1f541b58b871d560da47358001141a00543e693f9280e175c140850b0e3e3c9433d807f0602061c081883501c2045c1d484150836021447b826a810b23dc03dd1df04b90196010800d06d6009c3ea8e6b0eca01943f48c970dd621b44458a0d03c607f441a8f950dee1e344878b9304d501e63ea836b170e1d9433c80cb14ee3d4c4f490230e7a03fc0ff91c080cb1f541b58765170e3fdc46d85471e49009e010800d0faa009c0328717015a01e403d8a5907d20dc4011c46b004501ee03c8021001a009c032846b141101e6010800d0002009c03280ad0faa1c5c058809d018629641f4807b00f220d467382cf05660af41aa933480f704c4553407981860fa40428131050204141db937b022a01ec03c84dd04b61e9a061c22b0eca325c43682d1122102c62ef86690a0e18f495440ad8e2e027c3ea876504fe19b40ff8127093a19748f880ad00ae086c0b39213154206fc0ea874880cb00843ea852d0eca283400a86491b0a323c3008def176a00843ea876500ca217c26e8f2480cb00843ea87fd1189009e3ea87650bea19842ff80270e2e19640ef812d1f9e1f543b28f53054a22d2013c7d50a5a36147ea87d50a5a361450686610bfe17d43b280d301b202c482786590e5e1c7a006c0010042009c00682dd0cb618ec02880c300ca138c33780810681030e3b382dd0a1e01965f9866480a3023c16e40358eb623d4408868f1ca5003600080210ef2003401a80dd04ea019468386c3018601445a340dd84f209aa032c77900ca2dcc5278b55166e10cc2f584f111f223dc36386c91822342c37e80df0a121494048847505e6280453f895901b9037e219831b0d1a256450740658866019451f8b4d165e341c47b86c90246074453f40658c121de4028c4331a0e23dc02886c70d923ed484a8cbd0e86246c4df89d705e201942e782fb027605d4594405188662e046838b930a9e364c65e87430d8e26144c482f0806b003400080210ef2146c040803516220b3c5848b0116061b0c37d835f239635ac808845f08c208c201ac081006a00441354035810200d417f826d04ba0acc37d91cb1f4a0e6c487845f08c213d43d585090486498a01ac08104962fcc0408779167228bc7b4886f00c900763f585df0d060cd4441805107b6171c670920100fe08042ba400d800200840068717003a09ac588843311f21afc3618b470bea0cca00ec001003a037c01a8a23059e2c2457f8b010d86393447c8435048100d606f800104d2037c00e800d038a009c000803505fe098c15985e51c9a0c4c84a8cbd0e861424178842f01ee0af4336815881ef431442d906a806b05345f980f70c1e00d20a6c09f014200843f68369026211ac5c983b7077a20d4139829f13e632bc3d340df81be0032099c587086a283a00ec021001a009c0008133003a0fa401ac09f026211ac372401d8cd202043f585df0e2e027c0ff812721e61d1c32e801d029a00d412f853114c2251c3d1876b05c504ce33480f186d2043c098846b27223b2201acce11746059a006c001004200341358b11086623e435f86c3048a2d1a008cbf3168d00360138001001a004451182cf16122bfc65e8035160246247268435055d00d658480210bea00d47ee8b0b121e34c437b84e713be0cca008c00100420044136843311f21afc3618245167d0046078800d004e0004010817705fe098c1098cbd1b261d0c4c280110566393418982f1085e0d1c11b848b1da207e2008c369026600d41a682ef1222115c008417782ee2e0484a82ab203e0b2c57580f7164e10c42198cbd1b262574363924f0a4a13ac3fb42ab9a0e07ce35f8244806b19842fa884b212607cc1fd80b1194600d40814177826a04cc0bb4241997a0aba0f9c767212630da099c66d0bea128c06583691b363cbc0948245187623bc5d5811f8e5e1cc48fc40f1801a0004010811f01e209a208fc00d0c6a009c000802102660bfc1319095197a364c3a1850912f22a2c15e80f1023e0acc2f28e4d218a0bc4259842f04863c9a099c0210ef22a2c0999095203e0b2c5698b27086227942198b93197a1b1c23a82af137e275c0b782fb0b9e05d6120838682670084078c661048a1b9c37587e911ce04ca006c02707d600040108081001a288c1678b091602025636185e511f223d421a8437197a42546c982af0a4a161c2be8c6f229a1862006c669004202043f585df004e000404a8269001a0fa402985490a0613fc00a8bb3178d00360ba82870102146c3bc81f305660af417785e501e21d6c68888d30d820d5c1ac8617197a42546c9800d182a123c3dd41f397e6177c3f580810cd207ca0bac6690fd6177c3b3884b02ea424c945882b118a00542df82ab0a9107ce5178b811a0e2e4c65e87430d7e1b1c41a8a7f05e22d0409d928b03e62eac3a3409580420204000809504d309b4125cbf3167d) (ReplayFast.packedGroup 6 0x45cc5e48327081604744dc89d5146a155c40840218002177c3f58767109601744a3826102c61e84266807f04a204043018515139e005445b8020825b011c31a80ff024f011c3bc943701da1d6c1c49105221e157a076d3f1163e290c07641218002011c2fb84190daa50fc058812116e62cdc5718b5509e223b457d80490afe149c08485a70b4a4102090c0010bee1b54a1f8047083202c430488ed203e011c3bc8113163a48b457993bf0c0e037c15381c28227407c089811588ba03b2089cae7159e2c4c58b8e31197a012427881039f4a0b9a07fc5fd0ece01a207bc03f145d02b600085fd05da01a66d98000808f01a402382ff04da081c135823504ba1d4c76f897f048e1bdc1a6804b05660fb40569262809700042fb86d5034e15b42b28c83246d011e034804b16e6293c5aa8b2516d61d4c2118c5d1d1a181c6a28215008e0b845a38de90d9a305c01882f113fa0f7c201404780962dac5b98753042a2c942118d450e4a3174746806916aa293c02380590bd630443648a0111a637a41ef82f101cb0d742954047800218245928607106a2dcc3a982151d1a1afc5aa8a4f0bee1734a1f851303362a540d481a514262b8c22b814902860d0c023811701ca2cdc278804919362bec13283b281cb0004a1f80a90bbe19d40bd877502ae42c48e688a906f5012e0258b6327be28ec58d80df01ca4cb2076cc5d01be039630391050187346c050c589141d012e0258a3f163a48b4211848511ee037c01887610905012e034875317ae085441280a100962c5c9ac8b15081a03ea050c753104a08545eb80a10097012c06180050efa037e22e8a948187108c22e843a814300043048753221e209410a8bd7229e01a458b80a11c620abc284877d0bee270c21b88f90d7e06a450981a5287e2b3c0a489d105220a3c3c38f310c1502b66f48753260a0d740cf91bd1b7a0304485819c8153000433a827080d302b411a826d0ea602a4159826b040e0bfc6de910f065625fc1a680c324b212ec1f780d90bca010c6f4806911a5036628880df01d61b6c71140c3846a09b44bf834d220a3b7c3a9910f1b7a0acc68d80c30e8627c44f040c3813a08d41368d1b106a0acc17f86350a2224b406f806d057a07d40e981d704c61afc0a383c9177e012446883f904120ff2056c0a9015a2d8c5b58b1b14764f7c59e8c5d152a1b2c0e740ad815202b45b98b47149e2c940618c5d106a005c35f86c30a2203ac03640ad815202b451f8b1d245a2cfc2118c5d152a1b2c53c8edf12fe11645f38482815b453c5eb80d9009602b400b804b229e02b441a80df11be01b206fc5fd0cd2043c4f185552126140c27f8d8b025d036604e8753221e209410a8bd7229e02a431a8b1501420abc48c840d0a22244c50a8311078e0c1456781f503ae272c4698143044202fc4b040c38ea63d6447a86c3015b1d4c10a88f511ee4964216840709760bc45038804815302a406182350426081c05680b100020af433085f504da1d4c13582ff1842209488780430a123b7c4bf86f710da0d3432b86591c46139c3db82670f5a234c1ae82a9091a04bc06c895d04c503663ba8f6302f5030e00080a917ae17d43308c210c6a043c05680b101862dcc5928b6b15f62b8c3a98fd918ba181c39286bf0d921b1c41a90930aba18a4188806b0962276c61482330f5a234c1ae81ad091a026427985cf1eaa2cdc0bd84d5026e0b542b7882e818702c40548bd701b2108c0618c5c81b32f5c58e8ae71636453c069c8251fb20aba054c0a904da09ac00082350ea6443c1038dbd0cc217d461080cb050e2b2420d832b0476116424182e901c9032e0008253049248d43ed40c38c0e117424184850d921b1c68d82f30ec102c62fa86610c6a1b542ae870b021e2b12056c00106ca24d2054c2870142108c113800107aa0d842fa8ea911b63fec6418713025e280c07081b30475028658e8a27164a05cc58d409d86e6000203cc6c70d920bc44528078811f142c811407993360c8a032c6d70ece21542b285c30b95017636b88550b3d000e2fe870b15be000c29140518dee00da021c46523dd009ea308826803b2bdc2898014800b1c1479940038bfa113a000c00100061ea4002865b127a0f041e1886d1112283435287070ca2138c87f846b04f900160008003077e0f143598ee301520da40908719055a2bf2001c001000600b42b080a9010624cc1e285190d0e13941e1875b0ca2462c33785eb1de5000e000801d0cb60a4c013801d0cde196c16e800107821a940018051011e199434482dd000a089402184e480a301443f6884b0ece29dc54387a1032e03fc12a92928007007432d800107821a94013866f09c6000c30680790cee1bb400e80270002196c1e086a5000601e433c82dd0e72001427281af0362017200ec00102260194588802716062c2400081351dc60f3c04e801d15fe13c409f80410e0632f4144409d80020f3c771813500ca2c440138b031612000c583807915fe13c409f80410e06209414440798cf20cd43fc82190dd606e2032c3c50001010609f8336804f0004013865b145a0142013c00114420f140ae40219096424c46240118eca1f54006c9331112314c243892080030c640208027001a0004010806506d201e404e80a107d200448e58457038102861b484790faa1d9464b827b1706)))) (q (q (q (ReplayFast.packedGroup 6 0x69c3ea8a490eca0d840348fd50bc2028a0aec001000e029c0d3815d006506c63b28068835f115400041a78002001c01987d5029a39ac03f810d034e000447b841b02fe30b20d3c0010066001c41a8f5304a230b20cec5e301f5061e00085f719ea2aec043863082ef00040aec7d5149229ba096c7d5029a11c460d844c800f00cc0c68007014e04b409bc01711ee38842118b1b0eaa1632096c12d000e005c47a86c90c0a23dc7108607164a02f421a83d8825b001c00b88f71c422a0c3028c5b0c121d5407940e594323ae206fc0010bea499c330862908c61b9c2b940798836037a003c12d0ffe029c01987a90ac205dc003813700b5001e0bb8561025a1ffc0538007149e2c945b58b3716aa317421186070bd6210c6f480790eae12d427490270d1e126a03cc6c90d8e0bc40728078800f1584053812d02ee05743ff80330f52001c62e80430d7e1b1c06186f9203e048c5a58aed08ba108c0c340079626001c58b41778ac204b405381770332083409680a702ee066430387ff00661ea462e80430d8623cc8b9845d1dbe120c2d9831f0b9106665898b1505ca2c6a0c4c0010bea22043b686610e5630840878e2302a614345cb8462830f31dc3f1896280b72d1c50c805b16a906165938b47000e2ce20bbc033000217d45c4416791760002096c0a702ba059c09688351c4623dc000841b0336108c5898b15163616345738c93060e43ec7b78757183a2b3a096c033110204b405382b8825b000401980a702ce22043b685fd025a4bc425787f4825b0004096803282eb00042fd8d010502323407e937a82cf00cc0b1c5f702ad057653e8032825b1db430e87f4814704b4051415b80021f643b281570c060a041289193103a1e420abcb890001053e443823a824f0004301824917c5029e0008033024e1ef4053414d80021d9496c40a38c264eda04fc0a3013e1a2a0a3c1890fe504ee36193d2826f048c0968aa4825f000491a819900fd049e00085df00661f7c5fa811f01ea049c029812f0eca27ac96c8e3f10e6022444b807f0ae2027c1a8813108f204b447a883507e22314258886d0c2645cc5a3413195be1c440c2412f806603d45fa812f002e23dc71081310c0e2c92098c0f70c0e2c5458b8595163504be07a811f17ea1db4440838d025a23d441a814e825b1b0c3a58b46824f000401983610bbe1f7c009868307ae0224225809f03fe11bc0928e2502d21d1c07e86bf0a0224ec7a18a8281eb000408f83610bbe1f7c33a80f500a60db442982cd024248d431086271a82492446d87c511890486000867506c2177c3ef80a90ee20a046c28fc317d21d1c2438e36823f000413d83d502b5026600085df0fbe19d469f83610eda25ec04482810152065c04c89cf246a388c6a08c0a81eb00041b583610fbe0c5407a411590da501a07ac10b07ae112c53a40df853a0002061c0010cf2042c5d4943f0c660c5c25084de80670c64019409585661794609405d89e2304402e4061a602000202ec6410211011e1bc8ad28067018402e826b0656081c023803304d60acc8e5825d0bca09b417f80950426425488280431b7a25fc17784750a4a21b442580c304c639344f6848509060d1c46582f0818700043b383610fd6177c4a382610f422314266825106a20cbc09783308067018402e826b040e09b4023800111da084c80a825d0066199c15e9095008636f476f86f70856020432b826309ce2572030c05d04d60cac103804700c20004159826b04da025410991051b7a25fc63b82ef10da212c3b380ff0c3a20ac12e8565000a0084131842909ba46d44ae91630172253a04ac00118860d344bf406180ba09ac1958207008e0004135826d11da084c8828dbd18ee0bbc425876701fe372c12e82630852001410f895d0579017602e804700c22dcc59284230d5e00042118a4f0ef223b457d8c5d0d8e1b24303821f01022b8c59b8049025a018c50782f3063621842924063868e0bec14d406180ba011c0308b1d0846018c8c48b3e80c7405462e81f31699018602e8061012a018a037ca1b1919018e031800100c2017402388ed00de025622e80df0c0e317484a9105008636f468d858926e501be02e8a2726222c7c5738035107e20f48e482ae80c3017402387790ffe0184031845d0846037c8c4860718ba28bc061406380ba289c04a8b1480c3011c3ff805d0ef242546c98cbd081627e403781150c0e0184031884480df000442587671b96310c1278ae7162617d43338acf00920b9c2738661021e0e2c610824521262eac08f8ca280bb011c090805d164a108c5a38a4f16e6049c5bc875b01ea0b845aa88f7147229fc4f3806f100903d65bc8423149e144457188f71472317453f80f5166e04b44308238825b116c40d41278002108c5a38a4f16e61de43ff80ff188600841708b5515f62cdc47b8c5d101a16243668117141e346c1a382fb08ae0a546878265038e2b8a089c00110961d9c30e882b06ce236c301825122c634dc3d0405d8242011c02e8a3f163a48b459f842302262d341af848501be00141754113884628fc07f8b6d11ee037c53f891108b2224202ec001025a0484023877901ee01746218021022604d408a8899162e4d6458a8e31197a10343818a5f01db0ffc731816e80bb04840238779024e03b4a1b8fa510de1d6c1c491050e0a) (ReplayFast.packedGroup 6 0x5d63028b3d120a03ca00ec5dd0e8d006e00083630b0208140aa8adf0c06006c00e8565151d0576385886482b700040028363016a0a1c28882a102b605a40ae80e482d300041f087e11d364abc00983a882cf2bdc50681a282bb027400b88f7150606ac6fc935301463d643c2821519fa281c4ad8b31165e082c609415b8002160410280770a2a07c20aac001040a055203bc001049201da0aac2df14ca1dd48cb884f0de9053e0008005040a31cc22b846b1226005437b8044826f1afc0aa400586320012061c61300560de204bcda7072d023e000809711ed01d62fa86611945001e09b8000800b00040028007077e0d840618147263e004c03a87d5029a39040a78057011e1ad443183a903fe07ec0b28ca700fe03f426883f0811f00043ea8e4106c2222c7029407011e0eda0a7c0010faa390400985df0d06022449d81ff026f049407e816880eb000400383bf000a030c0a3931f00b6045400981350f3e0d840a7805700ea04dc44080430d6a01cc0ff812503f60ee40b28e230502187407e404380020d84702870d0ad60ed493d8042829f00040098361077e1f7c34188970112112c35a81ff024a115c0b480fd0a0237643e5414780020d843f0811f04f64adc9578e0520da07ac22880132439030e0008361000a001c1df809f263e3c7c19d8d011c0a38941408ec9025231440ba409f8d42000203ac0050f52066407b807506f22ce45938b3d030a074453c83d88043084c1e982bc800b001c1df8005263e1e7c01c926b00b6045400383bf263e027c49b80c3026a32647d283cf197a2bac0ad837915d200043f585df0d0638fc01092d9286e01fc37b8a24813f001c0618c99013d030e1e78af2813f001c7d283cf1c6232f45738aeb15e2149430389b90061016e000836102162ea449a8679043e29d418b830f084e086c949807f018617dc10085df076a1d1c04f8e24807300041b08365067617ec094866d270e0e5c5d5847703c21e5c32c865d020e0c5c0ac85330606192a002c00106c2001c1df8287000a09b413583d1057a02d415086ef029e0acc131825d085208d47d2813f23721d4c5024005800e001401c805b028a382c0008007077e051c62182570d7a3d9c9d24147800e0f4407b8acf15aa2b645698a79028d016e0008039000a0a1c00383bf026a0a8402d814f80020d8409cc2ed00c1016e0a781390162016a0a7c09d01ee2c745b98b63165e2cfc5a6922d084625fc53c83070bc62f144dc8e311d8a37a41518325224104e609c8b5516d62cdc1708b4709e246d43a98d0b182e1a341a94139997a04e459e8b4b165a2f140ad4139813a32f400383bf0ea6453c887813908ba108c76f814f02b62ce450a840d0982074c25683f682b738c4186414f8fc603dc5938b29028f26e4718877c8273000458a9359162613040ee4039800200141b08007077e1bbc0a387ed00c23adc12b8f1d1af600e43b488e7062e0dd40de8277027227cc03f87931c0a352c29882be828f000400386ef1c1600140a38bd707a2011a0a3c001013a001c37781450c6a0a1c0a387a5026e0f4446c8cbd159e228c3a984c1060e3b7c22e8423081a3804256892d03a60fda0a3c0d90cd21af489489e2800b00040038361016a382c0a283bf025a00141e886f8800b000400383bf025a0d8405a82870daa04ec00287a4828b0f4456d4005800e0f4465e8acf15aa001418e413b800205141b080b50cea09c46108273049205ec1a782b4825b00040a28361016a19840878c2101960e5c11d834f056a09cc13b836e822b0f3c10940b181ee0de43408b3e8157244c05586fb167102be57d83d315c5028e5eb8a6701e5022e00080af1435010e19f84a9036a3a42019c7eb1c95001e019818d000d0046045832913de07e2003c00704d600cc00887d50086028c000800700661d946d98b8714923b2412340a3806600440218177000204b43ea814d1cd617dc03f810d0dc218c42698147050205fc675926f0f21010e00080330022001c135832b0086472c12e83610ce1010e0038011006609ac10387d5029a1d9471f807f02b60224098897f094a0452008c00704d6081c17f80330f5208d4195801104c625fc76f886d01460acc1f780b11c9a010c2f288a7177e506417788ab0d221db4194831f064a3dcc24183fd04260bd4467837719f902c60198007040e09ac19582350022098c05182b31dbe25fc17f80b104ba0fb47188f7d01c604ec1778d3d106104ee000800704d60974718820712fe098c19580330f521ffc0b388ab04260d147bb903d090608bc024841b057a0f5c1cf40b1800221b413186350a220af402a80a704261f841ea858b256e4abc107895303d64ad2053c049099240f450a40a38002001c103826b00223b7c37b80330146091c2fa8661071614349338462814700040038207046a098c76f86f70bee012c36a83e5287e015400080070bee1b54a1f82bd040e25fc1778877065631dc76f82ff006602c412e8e310a4a028c109804912ba34ac31b8de91092234a051c0010fc20a741ea82bf029d0046003826b065600cc00891cb17ea0972008c00704d60cac103803300220acc27e83ed09fa0974718823505fe0e3417783e5237a20c2008c0f50065001e01980070022069c0ae80a3027623d2051c033000e20d41f884b1000200cc053800702ba)) (q (ReplayFast.packedGroup 6 0x211ccc43000108de13880008137026c0004231979a0002115cba5000105fe0bf8000844f0b6c00040b5816a0002112c9c10001088e1e68000843f1a8c000421b9316000210ccba900010856377800082030404000420f926a000207ec0fd000108362fd8000840f308400040f9813a03e20fecc45000107ee524800083f307ec00041f3813a256a0f8cf1d000107b6237800083d71f9c00041e3928600020f0c5810001077e21e800083bb20a400041d5a87e00020e9ce970001074695b8000839f465c00041cb9b7e00020e3d1a3000106e604e89aa836b02744b441a7813a25aa0d2c09d1359043608680008217042c00041a386c200020ccc397000106161c8800082f70e74000416b873e00020adc399000104561b18000820f10fc00040ed88820002056c38f000102ae12c8000812f0944000407b84ae0002032c249000101361ea8000807b0f5c000403b800a00ec083804d007a09ac04b8279000200f40028363007603b40588097056601342f2866d00ae09ac184807b1382217c0718f4122c50136000803b000a017c03287650faa013496c80ac80cb000401e826b000a00ec0228511065a0194184403d800200ec09a80ab149e00f41bc821f168d00f600080ab012e00ec002805f007a2dcc3ea814d015b2924056403d800200141b1803b01da025c0558b3715f6000402f8b47000a0c24288806516aa2de46c191b52392218401e40ad815a2b7c30183f1037a2a643f940ab800a00ec055810780021f543b2836307ae0c246e8885f03461cf2058c0010cda042c7e885f50946136c65b40ab800202ac04b800506c600ec076813507ae0bb4184821f10be02c44e083651a023c7c01191d90446115c7a781a7277902ae0008097000a00ec05587650faa4b640568f5307e2094402f8adf0c063ffc0de87f30892295a056c0011096329c220818b020e05fc85d40ab8002025c0028363007603b405680aa81ef045400040ab8002017c07b8135000a0c2403280ab12224ef429d840d079e0a9c0ad8169969a03542f1819e82b721ec0ce902c815703dc23080d5243e0f3c05540d5969a2cfc5b685e318da0352055c46108be03dc09c840d01560546594902d169e243c430892c82732c9c59c886726ba18e208ac1550c06375a056c0ad007503b600083e10271030e000884b0ece43d41308f14809b1fac3b2814d009a2b7c0de40ab978a03b40ce409780760114002404d80021fac71f92d9232e01fc0c5810702fe0542022c00105da38fc184403b82b60114109826b012e00ec02b82b304c60fbc11a8135009a364c1d780e300f619b412e8bc523961bec8ef845f1f76253a026c2b30a220fb412e8bbf2832013201dc045012e08d40ad8115042600ec135404d85fe001435f81bd05de34f40db84468077146c1598135000a0fac0d9806f04da0fb412e8cbd0ea631b40cf84750a1246f44698951009a00ec05591df018a253a01dc09d04ba0acc17f803b1ad602fc25d82a912d2082c14b40ab84da32f429289b1133a00141f586bf0da206f40d581a505de0d34245903317e2290204bc001008a056c135810b012e015c33c805f00f700041eb816b022e04a403d4097809e0012046cb3f1b2606d202fc0010daa17dca1f4045808a056c0b4817b00be2dac59b82e5168d017e000817b026a00140cc80970f52030c47c8b3d0836017c6f2808d0309025e000817b07ae00141b180ab06ca025a0ccc00102f60f5c00283630d861b2436380d3145e2cf43d487e305e202f40c28d0102520cec01182811e3227ca0bdc00107ae00141b1810b0cf224d45d48a7515720c3c20d9197246a18cc817859b153e089a0b4c00107ae056c02280050a2206e40978a19168e0b8407286130d7e06f2097c0f7000a04bc35f81bd002e23dc0ba817b0002106c503881f045e0be41cf80e321f62ca45988bc5033e27da051c12f01460712097c1c70009028e00286bf037a005c9a98df911ee33f40514045808a056c09a80050366013c0378199015704d4069856906f223e40558b3d167e10d423081b480df00041eb83631a023c7c094802300dd034e36186c7145e2bac59e80d3167d013e000893517520c3c220812e808b00140b4851b02b614440d98bd7038a2dac57d8b4705c22d545b9840d009e1d4c7ec806b078e305c4ea89a3039608140aa81f10c061c3402241cb96d63f643a9800507d6005c5bc8eb90f0a472486f82331521071600281c5038f23e4541841b040a055448f8603029d07165eb80050d7e06f400b88f7035605d436581c5038337e45b18b65086a07020e2c09d002e37e45eb800507d61e145038783042a16dc25d83110416272c14c80c503862f1471891b90efa13ea0e1cb4f169a07068878a6c837f20d40ca8016836706cc00041bd82aa180c14541b98002042c002836307ae2ea453a841b02aa089a0dac4370ef906ce3ef80130112068e235846e82d3000408585f70cfa208c31786e10dba132c03f8e97049a064c3f3415b800a056c0d1826b031a00041b180b505661794377816904ba1bec1a441a38002056c09a800506c602d40c681a30331069e36180c2834700040028363016a04d43778169016106665278379168d030e2f280c282b7056c135818d000a006c288816906590636150800082f72d945968b4b1c6210d42f1916d13ed) (ReplayFast.packedGroup 6 0xbcc4ec86bf09fa0574072854d00e22b645788b65165a3fac308929f13a2072423e8a3080e300ec00283eb103e01443aa881717ca0824686405195ba2bd43e88b30804f0044001804715061afc002802701ca0144026812e80a31f842fe870b02ba2bdc4ab8a0d081e07ba023c011002e000c3d4803b008e23d430288f703560234363808f01a610d4178805115f62dac5718b3716aa2de475c85eb23d212d48fb8233035a267c03840d38022005c47a86bf0006001408a80d184c2413a057d04f046219842fa82070e5600ec002810f02a62acc00a82030a1a3c64667846904862eec71b408f8022005c01d804711ea1afc02980030cea0b34090408d8022005c47a86bf0006001403cc5f700d2400c118876f032621fa028c0bd02462d3a023c0030fc2004400b807911ed009e08f80028023000c3d4803b0ffe023c028931f203e02340138047168e2cf457581230fc6364c59c8217164e01248fe80af11ea23dc36382f30622261c4b980f908fa12044888011115502be420804900620c444ec89731fd603e43c08d0f08fe1d82047c0050006220401d801b00a2014c04780a3822a00a43b682410f82354a047c76d110230dc91a867501520b340b0405194fa000a00dc005003601aa015c1910fbe497c38d86ad0a02064a014c76d0bea400c120400384ea000c00b802b00a200a406888f4805301440018df9002e00ac01d8005022a0fac304817911ea23dc3c286c70d92106c21a822f00520bc4188817b0f06270c071808f15f62dcc5718b79046647243d6823d0b6e0024062929f0989023e04780bd16d901460018df9002e00ac01d80af263e23d447b843503562f5c02880a3168e2bec5b98ae30cc62de41708b550d9647243088c1705e615ec29240a380a202bc0e2851b014501460018017015e00ec2fe805111ea1afc47b8df90e1603ac0ba8cfd16621aa401b40af800637e400b86090bee23d447b8bd701e601466fc801716c62dac5b2932b00a2394a020c0eb1141000e3ff802b00760104001808d08f202bc0138a2f15a62cf459f8aeb1672453c0688408815f00ec0158b4715f62dac5278b7315c602bc5aa86c31ad635643a984c3097603bc07381ad0f0a16f48928c1100621492046c005010f08140de808715bd000e02087ff00562f5c00180d111ea23e417e8027168e023459e40d181a62e7a001c005040a000c043c10705ae4f0a020c005008200ac03587ff00764c7c0638bd700a6045406b88f511f220d417e841b086e035433a8087246a0b5c239898f082e1d4446a87730eea094410d888502e20344117882f0c5e1534258869d0f0e057a06ac03b00ba035404785870b0642ba06bc005008200ac03587ff00764c7c0638bd700a61afc36380d50cea177c11b808705be213c71181cf1c06174c458874e81ab017465e82af0fc62d2c66d8b2c81270bdc17d8d0e80bb00ec57d8ae316aa017459b408f9b261df2043c6750bbe08dc1fd9093212e2b5a035c1150bee036c10281cf27862ae41294041800a17d402080658cc2081c2fa80050076016608a8ffb01263aa412140418bea045406d8205039e1e3c9e1864f05ae021a015c00501060102013c5e50d8600141f588f90c2610dc21a802b230e23d42c3806b07c627544c1914d0922009a020c08f1bf2005c02082870076019447b8bd7150601640d586c30d9610d403589d501ae070406a878309761e1435e82b7041207ca06bc2e101ae2daa06ac08f002e010403288f7050e2f5c02c843515061b2c6fc81c1038605cc71880d481af1e1413988d280cb023c00b8041050e00ec0028115009a008c861801511ee106c5eb8a8300b21afc36185fd0e3a12a435b85670222064c032816a811f01040478bd70ffe0a1c02c801b00762f5c00283eb08f21b0c8c39189018e011c20684350c2623d4073858712ce283c03583e30016466c3bd89d51306209c2d780d680b300ec02c8ad2811f023c02082870076001408a804d17ae011c02c91872312038c20d815a80b32d1c59e8059167d035e2ac846c811f001410285fd022a0134011891f01ae0052020c275049637e41348041000a045402681df04fe023c81f424b800a07840208115009a48d447b841b02b604341258e2300fe133c2b18abe84d309a413ac083000909a602082771bf209a40bc804d04e905e66fc8b6b16ca4cac0bc4275800a04540474269800a37e42fa8041022a0134861871d011e30f45b2932b006d010600b8561008101661e88172808309d400b803b000a078402c83bf04ee382c0a283d115aa1bec020827f0f49016613a80170ffe09f402c80c7969a048c5b9405984ea09f45eb8017000a07843ff8609050e00ec1f5828916aa2dac57185eb108621043a98059182219044698a01018e0f7c54a8031062209a429289c3098a13c43464289809a0a1c0b98b4b19b62cb413fd235027509f600b8277888a001213ac0170037006c0024273841607ca138c6dd0dc2074c055807e83db11ac0f6403b800a020c01d400186ca000204ec09d058509a604e84ac84c31894000425f948e000212dd163000109661be800084af1e4c000425595760002049c0930001094e3e4800084a31c4c000424f9d6e0002126ca530001092e396800084930e14000424786760002009c0130001090e2318000848333cc000423b8802))) (q (q (ReplayFast.packedGroup 6 0x6d44e38afb0016082c8cd8211253a16a2013c6090006001401a80030ef21b0c2f291891ae6147417e840d1c32161c0138a0e806b04542fe81811a9a1da4473819301c204046538035049a0614353878f151900d6113825719ca1fca00dc84b0035008e001803b000a04540118047006a2cfc5a38a2f16724df49ae8b41027232f41c48d311f4a38c47b48bc90fd6089c13284e70bbe102c0298aeb0a8a275415484cd1a4202e4160876b012e08b201ac0050006014402380230076023403b808100e2407c8fe8d93006a2bcc5b68b4d165e24c42768049010500d665e921f00ea21bc01a408d800a000c0288047004600ec5b98ae315f62de45aa8c0101022cdc278857f021101de2fb800500060144023802300760204038807715e62db45a68b2f126238c4024808310ea1c0c48740838076407c04883ff08ea26644ba826f01062a5407c8a7f090223da041c47b08fe23e40a481a901f101de00283eb197a487c03a8e530eb60e24698910510de1bdc887826708c21ccc01b8151133a26bc41f84f50592348203acb31169e0124278813f020501c656d8add15aa4d4456840658bea1984103807480a301ec3f682591526329c08681d2808f008c0018005008e2cfc5a38a2f26fa4d745a0890f0f621bdc27381db030247f401a4047800600ec00285f5010200a63308028806b32f451a80348053081c1228ca700ea1b9c05581d31f1a0952011c003004600a43b3884b0076001459f8b4715a62ce465e8fa5008e021a014c02300061d9c42582390ffe1de401d80051b96407c07b91fd018e017484a8d93197a0ffc4ba8029008e2bb45948049021203e4028891108fa23dc47c8093014101460288cbd0f5e24344f782a709020abc36388f880a3243c48987af08fe27ba023c00507d63da48e591df0bd61bec43681191fe21ed2014c03b15aa336c56840238006007e425800500371d9c07f8d271d92073400f825b074a377a00bc2710c61000e0028083000608d400b82b300760af400d82ef1a7a0bfc0238213036e014417880ef00461794014405180ca0144001826b002e0acc00d82ef126208d44488475121e1c0c447825d17ea098a011c03b008e014c001821300a2006c1f2801705660af41e88235000a04547cf81f701de01240a18263022e1f7c27e85df04ba0fb4011911b28320d0c148845709621e1450b883517be0ef2032c003008e084c028803b057a0f441358d9308c238c4488891304ba029c27e8262808f0144001826b002e0acc01d82bd00360bbc49882351a7a0f941e882ff000a0fac143804718ee244c095806508ea269417881f7016d019617f81f503ae4d3404e4051800609ac00b82b300760af400d82ef126208d469e83e505fe00141f5826d051a0d341c4910f1ca6441439981d9133a01440db90330de60c8437880ef14822f6c347861480a3000c00b801b07ca09ac136910f05de24c4729910503b202444cc828d0e6626bc1c4834d127e02541d540298d8a1852011c1f72232122a00dc7ff0006005c159803b057a0f44135823505fe001404385e51192006c091826d04ba1db4440821704c60fbca0c8023042637747f584e713b21f4c51482f28047000c00d8a7d04d9006e0018017056600ec15e8235000a021c46485e504d6364c3ff83d107d61d4c412910f0122102c29288d3133227344ea802304ba006c10982210372179400480bf018a03242ac8615075e050c34f86bf0cd2177c0744023800a0fac8e583f523bd006e1438005022a01348618077127e008c5d58ec91936424c00a84e70bae0f9c32f4017800a020c01d8003002e00a43d4801b05de08d4002811507d609ac6c980510426019412e85eb0df6472c7728e6d23ee31b435580cd08ae045c062840b092e0ef40dc89cd09f60994119851b08710196001826b00521cac33085f5000a068408780af141a005491a828308d21e6a028c26b0fc2011c8e5891104ba10ac4368601047e103c121404788ae074200bc0290036005c0024029803600140148083000609ac1a6890f0dee1bec12e842b19f20a32014c00304da006c1f282ef046a00141f5802d04d60d3448780b3104a0a34887910503b205f200dc0110036000c2b0826b0ffe08d400283eb04da1d4c412910f1b2614941ff89af0052084c023825d0bd61bec8e591df11a603140d289910f6a08cc2bc83dc808f17d403240298ac2006c135800503c248d413b825d01ba1bec5e180a8800709d400140178daa01e2008c005022a00a43b6803b04820b7c14082c710260294056898e8007004400b804711ee181454181ab00061b1c3618435168e2d04013c0bd05e1000e0088017008e23dc54181ab0c0a009c0ba86cb086a0bcc17889d9133633dc046800301ca034c01d805100e23ac486f8499100d000e0468011002e00ec00180470c0a2a0c47b81750d9606ac00283eb004e10d4178931f00a6023c5b58b5516f23ae417091f723d212c410581a7142e031405d408f802e23dc21a8a830d9606ac3028003011e034e5b284e11695023e28d88f7086a0bc467b82f3139200ec029800508361ea4503808f0eaa3ac425884bb142e0adc28281ba811f00ec56e8af5169e06745e2845f068a2444244903d027a05048dc91170c2d023600880170076000c0238605150623dc0ba86cb0356009c21a82f11336) (ReplayFast.packedGroup 6 0x1942002c0010096021c01a8001009601440f4400180060004002863b000619bc2718f690006183427180170fc621e443d801d11ea23e421b8020803b005c00f86c90d8e0bcc001801d0cdd00860018017003e19bc018801d9c621492002c0030c76138c0008005005e021c343866f1c623e94010801d0a49008600180170cca00845418017003e1b2c36682f28043005c00187e30c19007622f9104800b000c017863b0c1a138c002806b0d0e4e6400b800311ca003c34385f70c761d4c01b400580060004337802f0c76183427180870daa2394001804d027636b433b4001800618ec30684e30066001435280010cca007c00b87530d863d649bf8fd900721f5a000c01700061834271863b000a1a949bf8fd90066000401786610bea081c001863b09c60074343803b00421c04729403b9506005a010c017003e1b2436382f30a4a1bfc729401d8bea0162002c033000200bc00286610bea081c065804d01e2077c86181c7040648d45d5801c800b001401040398f8e005a002c669022a013407890c30009008600180170cca1b0c2f280210c1900ce00b8003005e18ec306875309c61c2c2fe80870d0e003c47280368003000c01784e3042a000c33681150c7601bc01e824702520834112800100ae2eac0b6865d1c5a066410084e703ca34c4343402f8006138c272845d005e19bc8e58003005e00ec35284e500461834271803f00661992017c003002e00e431d803b0d4a1394211802f0cca4624025c00309ca008c06c8049106a018403640498c0e005a017c0030c1a138c017841f003e005c9bf8fd90d921b1c3eb4039800600ec352860d007a00e402d8665007f000c272841f0006005c00f863b0ea6138c7ac866f26fe3f6436682f300c61c143818524807300f401c403b800600ec01f804909ca008c02580630dee000c030804d024e068c28984a90d6e15b46dd807107760052038c04d03ce08a44ff406380063b7c27140618d7e107a025c003002e00ec02484e5004603643038c5d106a119a024c0170006011e3328d2509c900fe001803b0cca138c272863b042a19bc00185e3026a0a1c0c6867709e23e9476f8705000618343a98a050c8500ee00184e509c6117401d803f0083472c337403f809a04b201dc00309ca008c27180339dbe1bdc025402f8daa198402040258216088c05a867903aa4a4c082862f005e08aa011c00305b2138a010c0030761007e0018688802f000c16e40118ed200ca005c5f7002d0026086821f194e07f2002c08b0029000e13a800900160044001826b000a011c04287d5022a249c23586528013002c136826b00060044159803b057a32f400283eb003e0bbc1a6875b071234c4882910f08c2024420585091332273401085e51ed2304c10881b5127e002407380c5253e13e2010c00b04d6000c00882b300760af4136801f05de44142308cbd0eb6443c04889991ca634c439989af09ce0e241a682ff000a00d41d5825d07da0cb414390330fd6177c060814b01ce3d0200fc26b000a08e400f825d010e3da413c886d0fd6177c06140118016008c00882ef0076000c0d78021000a063c1358931125e25bc1b58263057a084c0248609022a1f54735814d039e01fc0cd810d01f205ec11780650536097423f91ca8047008c005826d04d6000c01282ef069a1d6c040826319b609743d8890f048a139c37b89de804b008c005800500060144109826d04d600ec15e82ff0ece212c00f8dcb04ba10a437d879c804700140018051001609ac07b81e901020cb2005c0030076001408a800b077e008c04d931e8047008c005803b1c16051400183bf000a045401d931f00f6072c03082391e0a1af422b91048047002c001803b000a014498f400b80c600fc012803b0006002c80f877923fa008c5a386c311ea386441a8a62804701c40118b4080c700fc012803b0006002c80f836b0eca00ec00281150faa0144735814d039e01fc086817b045e018c5718afb166e4a7413292130f9e2834716818280c71f540a68e6b00fe066c3d4806300e302f41ec8a7f096d018e0918065169d01760fd8fd4807f002c001803f00060014023c7d50eca04540d88603012e0a040fd8d5117de00ac3e680ed1c5a104a01fc18f00090096001800b004a009e0d787650faa22044f589470d721f2a012c0110015008e36191891ae604cc70c400b808e008c01d800b007e1824001805d16e62b8c5bc8b5505c210346008063004e44940124063a3920c6c57d841b049d0096002803b15c6000c08a81f5023600942bd8485237246d4071841b09ce2cdc0f8817f02f61fac2ef825f029613340c9405d807e182402e8169126210343ad9105221e1184013405d881a00ec01f860900061de456e8b6d169e32f47d285e306be067c07d8475086a05bc4df88f71a36115c02e8af50126018c0a0813d0c2e46e427a84c680bb00ec002811500f601340e583b6808f011c00182390046002c0028b73010e017436187eb27ca3862023c7ff0046002c01f840d008e1b0c8c48d73018e42546c98e1905fa32f423a858705e1011e001884b000a1d9c87a81550c06053c20d81cf026e23e2013c4750a4a29fc47a88f70d9621aa005c0230006007c013803b15c610345bc8b730eb618245278635000a0fac01a86c30bca461c47a81e31826039c53f8955009a)) (q (ReplayFast.packedGroup 5 0x29f40df87950006005c00286651a5a0026001800500320b140018005005a138c009866f0cca38c400c86870c1a00245188017003e1f8c206811d05e100260018017003e115c002802d09c6000400580130cca002400c801109ca003c343860d0fc623dc541811d1232106c35f85a1131e316454e8ab900560a0c00a40198006005c0098001010e0e3427288ff00ce0002004c02d00021f8408f827b0012013400c805505762b7c0b340138006001400084fd0cee17f4306866500261a1c00786848027055c000400b80061444002800b058a0004009803d034600b44408a7d010e010c02b86b500e604940ff81f902ca0ee471182810c3a03f2005c003005a138c003c00300021f7c0d18683007a004c0d9844b011213940ff800712fe14046644005800200143b287d506d62e1c03440058632000c00d84e300020014337800b15961fc471b400b8016065c6938003002e002c00081971d56003c343860d04623a9c00181970c1a18c42588eb0800b0014000801b001604540c4801c800b000c00b80050c1a000408f86750132014c16686871d4e048200ec5f501be034446d86e718f5006e000800b0bee058c538900300f208c43b786dd0dc2064c0f5807e8017000c27184e500021ea4005866f00221ffc091816280231c9400b400b8006000407a84e50312003c02440098002013404f8146800b0c64001860d000a000c33c810b0002013c10c820f03da073c1178a0d0dce028c319800f09621e2a002c005000200f4124805a800b000c00b8223004a0754007853480030c64001863b09c60004002800b00121994008866f0df60874001801b084a19da00dc2390fd6177c061886d1ed100460018017000a00243328011001e35ca008c00b00360002004c003000a138c00488e5019e0004040800b016217d401440098006002c000800509c6002433786fb1aca000c3378767186e48d4565823a8017000c00b8005008e000c27284e3001625fa004c0010ece212c6e5866100120564849400b8006139400284e308ba010400184e311ca21b4004c001109601940558285020a3d5c3b382450c4e401c0bd40058006138c31d80050cde0084043868711ca1d6c1858003000200140108009010e138c4728227008a002c6c381cf18b2062c08881dd00fd002e2ef87eb10be1b5c26b801104b6052c75f81ee8013000c01080050cde000431d801d00461a1c3ad830b0fd61364004800a8047000407b80218006138c27282ad00061394010802302260002010c00309c613944bf801d8006138c002866f000218ec43688e50ece212c11c882b1b961a942b28677030e13c4258805f1bba) (q (ReplayFast.packedGroup 2 0xc0038011001e004a003c005000e00240bb800080230024000884b04720652003c003001200043ea814d0eca38fc03f84e3000a06bc0138089112e04c400384a51bea014c50b400b800a000400487d50022068c02e400980160024009c017000600146b9866480232fd4000400b802e000c002800100fa) (ReplayFast.packedGroup 1 0x80090eca1f540068003002e002400087d5029a1d94002866509c6002c33785e3000e1b0c37d8c5d09ca003c0fd891308ae009c33d9204801f))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2701,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z778 112),Z3824,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1457,(R u121 Z2106 121)⟩,⟨⟨(R u7 Z285 7),(R u120 Z2833 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u91 Z939 91),Z3968,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u32 Z1601 32),(R u112 Z2266 112)⟩,⟨⟨Z453,(R (R Z3205 u122 122) u125 125),Z453,Z453⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2398⟩,⟨⟨Z607,Z3445,Z607,Z607⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1920 6),Z2560⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2736,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z828 65),Z3906,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1484 32),Z2148⟩,⟨⟨(R u71 Z312 71),Z2858,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z3988,Z981,Z981⟩,(R u65 Z1675 65),Z2303⟩,⟨⟨(R u91 Z503 91),(R (R Z3258 u123 123) u125 125),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1122 7),Z4087,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2421⟩,⟨⟨(R u6 Z642 6),Z3522,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1349 91),Z1958,(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2770,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z868,Z3928,Z868,Z868⟩,Z1513,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R u120 Z2906 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z4010,Z1004,Z1004⟩,Z1707,Z2334⟩,⟨⟨Z538,Z3319,Z538,Z538⟩,⟨Z1158,Z4118,Z1158,Z1158⟩,Z1846,(R u112 Z2478 112)⟩,⟨⟨(R u70 Z679 70),Z3633,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1386 32),(R u71 Z1999 71),Z2627⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u120 Z2792 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z896,Z3946,Z896,Z896⟩,(R u32 Z1544 32),(R u112 Z2250 112)⟩,⟨⟨Z417,Z3097,Z417,Z417⟩,⟨(R Z1051 u69 69),Z4030,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1743,Z2362⟩,⟨⟨Z569,Z3380,Z569,Z569⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4139,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1883,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z720 71),Z3745,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1415,Z2064,(R u120 Z2680 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z3868,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2117⟩,⟨⟨(R u7 Z294 7),(R u120 Z2837 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z952,Z3974,Z952,Z952⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2273⟩,⟨⟨Z460,(R Z3210 u122 122),Z460,Z460⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R Z2406 u48 48)⟩,⟨⟨Z613,Z3472,Z613,Z613⟩,Z1296,(R u6 Z1925 6),(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2745,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z835 65),Z3912,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1488,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z2890 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z988,Z3994,Z988,Z988⟩,(R u65 Z1682 65),Z2311⟩,⟨⟨(R u91 Z510 91),(R (R Z3263 u123 123) u125 125),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u7 Z1129 7),Z4103,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2427⟩,⟨⟨(R u6 Z651 6),Z3550,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1354 91),(R u7 Z1971 7),Z2594⟩⟩,⟨⟨⟨Z161,(R Z2779 u56 56),Z161,Z161⟩,⟨Z873,Z3934,Z873,Z873⟩,Z1525,Z2197⟩,⟨⟨(R u1 Z385 1),(R u120 Z2910 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1025 u5 5),Z4014,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1718,Z2339⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3323,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨(R Z1186 u56 56),Z4123,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1850,(R u112 Z2484 112)⟩,⟨⟨(R u7 Z691 7),Z3644,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,(R u71 Z2004 71),Z2639⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2797,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z905,Z3952,Z905,Z905⟩,(R u91 Z1571 91),(R u112 Z2254 112)⟩,⟨⟨Z428,(R (R Z3101 u122 122) u123 123),Z428,Z428⟩,⟨Z1057,Z4036,Z1057,Z1057⟩,Z1748,(R u112 Z2367 112)⟩,⟨⟨Z576,Z3386,Z576,Z576⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4151,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1890,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z727 71),Z3753,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u96 96),(R u57 Z2074 57),(R u120 Z2684 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2721 u61 61) u181 181),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3898,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1476 u125 125),Z2135⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z2841 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z963,Z3978,Z963,Z963⟩,(R u1 Z1647 1),Z2280⟩,⟨⟨Z469,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z469,Z469⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,(R u112 Z2412 112)⟩,⟨⟨Z622,Z3491,Z622,Z622⟩,Z1307,(R u70 Z1941 70),Z2571⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2751 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3918,Z847,Z847⟩,(R u32 Z1493 32),(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z2896 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z994,Z3998,Z994,Z994⟩,Z1693,Z2320⟩,⟨⟨(R u91 Z519 91),(R u112 Z3296 112),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u71 Z1144 71),Z4108,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,(R u112 Z2464 112)⟩,⟨⟨(R u70 Z664 70),Z3559,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1365 91),(R u7 Z1977 7),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z187,(R u120 Z2783 120),Z187,Z187⟩,⟨Z880,Z3938,Z880,Z880⟩,(R Z1530 u96 96),Z2209⟩,⟨⟨(R u65 Z399 65),(R u57 Z2928 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z4020,Z1034,Z1034⟩,Z1725,(R Z2353 u48 48)⟩,⟨⟨Z559,Z3351,Z559,Z559⟩,⟨(R Z1210 u96 96),Z4129,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1863,Z2488⟩,⟨⟨(R u7 Z700 7),Z3663,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1394 32),Z2038,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2818,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z925,Z3958,Z925,Z925⟩,Z1576,Z2258⟩,⟨⟨Z437,Z3158,Z437,Z437⟩,⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1754,Z2372⟩,⟨⟨Z580,Z3413,Z580,Z580⟩,⟨(R u121 Z1261 121),Z4156,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),(R u121 Z2529 121)⟩,⟨⟨Z735,Z3810,Z735,Z735⟩,Z1434,(R u57 Z2081 57),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2726 u61 61) u181 181),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z814 u145 145),Z3902,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1480 u125 125),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z2846,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z3982,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1655 1),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z478,Z3245,Z478,Z478⟩,⟨(R u7 Z1113 7),Z4081,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1798,(R u112 Z2416 112)⟩,⟨⟨(R Z630 u69 69),Z3505,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1318 u122 122),(R u70 Z1949 70),Z2580⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z858,Z3922,Z858,Z858⟩,Z1499,Z2183⟩,⟨⟨Z368,(R u120 Z2901 120),Z368,Z368⟩,⟨Z1000,Z4004,Z1000,Z1000⟩,Z1699,(R Z2326 u125 125)⟩,⟨⟨Z529,(R u120 (R u112 Z3304 112) 120),Z529,Z529⟩,⟨(R u71 Z1152 71),Z4113,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1836,(R u112 Z2469 112)⟩,⟨⟨(R u70 Z673 70),Z3603,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R u91 Z1372 91) u123 123),(R u71 Z1991 71),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2787,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z889,Z3942,Z889,Z889⟩,(R u32 Z1536 32),(R Z2219 u123 123)⟩,⟨⟨(R u65 Z408 65),(R u121 Z2944 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,Z1733,(R u112 Z2358 112)⟩,⟨⟨Z564,Z3373,Z564,Z564⟩,⟨(R u57 Z1226 57),Z4134,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1875 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z706 7),Z3690,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1405 91),(R u112 Z2048 112),Z2676⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2823,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z931,Z3962,Z931,Z931⟩,(R u32 Z1588 32),(R u112 Z2262 112)⟩,⟨⟨Z446,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z446,Z446⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2393⟩,⟨⟨(R Z601 u5 5),Z3425,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4161,Z1275,Z1275⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨(R Z761 u48 48),Z3817,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1452 u61 61) u157 157),(R u121 Z2098 121),(R u120 Z2692 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2703,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z786 u96 96),Z3825,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1460,(R u121 Z2107 121)⟩,⟨⟨(R u7 Z286 7),(R u120 Z2834 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u91 Z942 91),Z3969,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u112 Z2267 112)⟩,⟨⟨Z454,(R (R Z3206 u122 122) u125 125),Z454,Z454⟩,⟨(R u70 Z1089 70),Z4053,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2399⟩,⟨⟨Z609,Z3446,Z609,Z609⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1921 6),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨Z35,Z2738,Z35,Z35⟩,⟨(R u65 Z830 65),Z3907,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1485 32),Z2156⟩,⟨⟨(R u71 Z313 71),(R u120 Z2886 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z983,Z3991,Z983,Z983⟩,(R u65 Z1676 65),Z2304⟩,⟨⟨Z504,(R (R Z3259 u123 123) u125 125),Z504,Z504⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1821 u44 44) u164 164),Z2422⟩,⟨⟨(R u6 Z644 6),Z3524,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1350 91),(R u7 Z1965 7),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2771,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z870,Z3929,Z870,Z870⟩,Z1514,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R u120 Z2907 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z4011,Z1013,Z1013⟩,Z1710,Z2335⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3320,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1163,Z4120,Z1163,Z1163⟩,Z1847,(R u112 Z2480 112)⟩,⟨⟨Z682,Z3635,Z682,Z682⟩,(R u32 Z1387 32),(R u71 Z2000 71),Z2630⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u120 Z2793 120),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z897,Z3947,Z897,Z897⟩,Z1549,Z2251⟩,⟨⟨Z421,Z3098,Z421,Z421⟩,⟨(R Z1053 u69 69),Z4031,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2363⟩,⟨⟨Z570,Z3382,Z570,Z570⟩,⟨(R u121 Z1249 121),Z4147,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1884,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z721 71),Z3746,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u57 Z2067 57),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z800 1),Z3895,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,Z2122⟩,⟨⟨(R u7 Z295 7),(R u120 Z2838 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z953,Z3975,Z953,Z953⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2276⟩,⟨⟨Z463,Z3211,Z463,Z463⟩,⟨(R u70 Z1097 70),Z4058,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R u112 Z2409 112)⟩,⟨⟨Z616,Z3475,Z616,Z616⟩,Z1300,(R u70 Z1935 70),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2747 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z837 65),Z3915,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1490,Z2165⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z2891 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z989,Z3995,Z989,Z989⟩,(R u65 Z1684 65),Z2313⟩,⟨⟨(R u91 Z512 91),(R u120 Z3292 120),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u7 Z1130 7),Z4104,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1826,Z2434⟩,⟨⟨(R u6 Z653 6),Z3553,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1356 91),(R u7 Z1973 7),Z2606⟩⟩,⟨⟨⟨Z162,(R u120 Z2780 120),Z162,Z162⟩,⟨Z875,Z3935,Z875,Z875⟩,Z1526,Z2198⟩,⟨⟨(R u1 Z386 1),(R u120 Z2911 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,Z2346⟩,⟨⟨Z554,Z3325,Z554,Z554⟩,⟨(R u120 Z1193 120),Z4125,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1851,(R u112 Z2485 112)⟩,⟨⟨(R u7 Z694 7),Z3645,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1391,Z2005,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2804,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z911,Z3955,Z911,Z911⟩,(R u91 Z1572 91),(R u112 Z2255 112)⟩,⟨⟨Z431,(R (R Z3102 u122 122) u123 123),Z431,Z431⟩,⟨(R u6 Z1060 6),Z4037,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,(R u112 Z2368 112)⟩,⟨⟨Z577,Z3388,Z577,Z577⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4152,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1892,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z729 71),Z3754,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R u57 Z2076 57),(R u120 Z2685 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2722 u61 61) u181 181),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3899,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1477 u125 125),(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z301 71),Z2843,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z972 u148 148),Z3979,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1649 1),Z2281⟩,⟨⟨Z472,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z472,Z472⟩,⟨(R u70 Z1103 70),Z4078,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,(R u112 Z2413 112)⟩,⟨⟨Z625,Z3495,Z625,Z625⟩,Z1312,(R u70 Z1944 70),Z2573⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2752 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z849,Z3919,Z849,Z849⟩,(R u32 Z1494 32),(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z2897 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z995,Z4001,Z995,Z995⟩,Z1695,(R Z2323 u125 125)⟩,⟨⟨Z522,(R u120 (R u112 Z3298 112) 120),Z522,Z522⟩,⟨(R u71 Z1146 71),Z4110,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1832,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z667 70),Z3560,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1369 91),(R u7 Z1978 7),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z188,Z2784,Z188,Z188⟩,⟨Z882,Z3939,Z882,Z882⟩,(R Z1531 u96 96),Z2211⟩,⟨⟨(R u65 Z402 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1035,Z4021,Z1035,Z1035⟩,Z1727,(R Z2355 u48 48)⟩,⟨⟨Z560,Z3352,Z560,Z560⟩,⟨Z1216,Z4130,Z1216,Z1216⟩,Z1866,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z701 7),Z3668,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,(R u112 Z2042 112),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2819,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u91 Z926 91),Z3959,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1578 91),Z2259⟩,⟨⟨Z440,Z3178,Z440,Z440⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1758,Z2374⟩,⟨⟨Z590,Z3415,Z590,Z590⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,(R Z1902 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z739,Z3811,Z739,Z739⟩,Z1440,(R u57 Z2083 57),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2727,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z3903,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z2847,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z3983,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1661 u161 161),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z481,Z3246,Z481,Z481⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,(R u112 Z2418 112)⟩,⟨⟨Z633,Z3517,Z633,Z633⟩,(R Z1319 u122 122),(R u70 Z1950 70),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z860,Z3925,Z860,Z860⟩,Z1500,Z2185⟩,⟨⟨(R u1 Z370 1),(R u120 Z2902 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1001,Z4005,Z1001,Z1001⟩,Z1701,(R Z2327 u125 125)⟩,⟨⟨Z530,(R u120 (R u112 Z3307 112) 120),Z530,Z530⟩,⟨(R u71 Z1153 71),Z4114,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,(R u112 Z2472 112)⟩,⟨⟨(R u70 Z674 70),Z3611,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R u91 Z1373 91) u123 123),(R u71 Z1993 71),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2788,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z892,Z3943,Z892,Z892⟩,(R u32 Z1537 32),(R Z2220 u123 123)⟩,⟨⟨(R u65 Z409 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1043,Z4026,Z1043,Z1043⟩,Z1736,(R u112 Z2359 112)⟩,⟨⟨Z565,Z3375,Z565,Z565⟩,⟨(R u57 Z1234 57),Z4135,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),(R u57 Z2499 57)⟩,⟨⟨(R Z709 u143 143),Z3696,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u91 Z1409 91),(R u120 Z2049 120),Z2677⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2824,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u91 Z933 91),Z3965,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u32 Z1589 32),Z2263⟩,⟨⟨Z448,(R (R (R Z3183 u58 58) u61 61) u190 190),Z448,Z448⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2394⟩,⟨⟨(R Z602 u5 5),Z3427,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4165,Z1277,Z1277⟩,(R u6 Z1914 6),Z2547⟩,⟨⟨Z766,Z3818,Z766,Z766⟩,(R (R Z1453 u61 61) u157 157),(R u121 Z2100 121),Z2693⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2704,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z3854,Z792,Z792⟩,Z1462,(R u121 Z2109 121)⟩,⟨⟨(R u7 Z287 7),(R u120 Z2835 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z947,Z3970,Z947,Z947⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u112 Z2268 112)⟩,⟨⟨Z457,(R (R Z3207 u122 122) u125 125),Z457,Z457⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2401⟩,⟨⟨Z610,Z3469,Z610,Z610⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1923 6),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2739,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z832 65),Z3908,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1486,Z2158⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z2887 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,Z3992,Z984,Z984⟩,(R u65 Z1679 65),Z2306⟩,⟨⟨(R u91 Z506 91),(R (R Z3260 u123 123) u125 125),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2424⟩,⟨⟨(R u6 Z648 6),Z3545,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1351 91),(R u7 Z1967 7),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2776 u56 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z871,Z3930,Z871,Z871⟩,Z1516,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R u120 Z2908 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,Z4012,Z1019,Z1019⟩,Z1715,Z2336⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3321,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨(R u32 Z1168 32),Z4121,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1848,(R u112 Z2482 112)⟩,⟨⟨Z686,Z3641,Z686,Z686⟩,(R u32 Z1388 32),(R u71 Z2002 71),Z2632⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2794 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z898,Z3948,Z898,Z898⟩,Z1550,Z2252⟩,⟨⟨Z424,(R (R Z3099 u122 122) u123 123),Z424,Z424⟩,⟨(R Z1054 u69 69),Z4032,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1745,Z2365⟩,⟨⟨Z574,Z3384,Z574,Z574⟩,⟨(R u121 Z1251 121),Z4148,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1886,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z723 71),Z3749,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1417,(R u57 Z2070 57),Z2682⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2712,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3896,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,Z2124⟩,⟨⟨(R u7 Z296 7),(R u120 Z2839 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z954,Z3976,Z954,Z954⟩,Z1640,Z2277⟩,⟨⟨Z466,Z3231,Z466,Z466⟩,⟨(R u70 Z1099 70),Z4060,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R u112 Z2410 112)⟩,⟨⟨Z618,Z3488,Z618,Z618⟩,Z1301,(R u70 Z1938 70),Z2568⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2748 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z840,Z3916,Z840,Z840⟩,Z1491,(R Z2166 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 Z2892 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z990,Z3996,Z990,Z990⟩,(R u65 Z1685 65),Z2315⟩,⟨⟨Z513,(R u112 Z3293 112),Z513,Z513⟩,⟨(R u71 Z1139 71),Z4106,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,(R u112 Z2462 112)⟩,⟨⟨(R Z656 u142 142),Z3555,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u91 Z1359 91),(R u7 Z1974 7),Z2610⟩⟩,⟨⟨⟨Z163,(R u120 Z2781 120),Z163,Z163⟩,⟨Z876,Z3936,Z876,Z876⟩,(R Z1528 u96 96),Z2203⟩,⟨⟨(R Z391 u137 137),(R u57 Z2926 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1028 u5 5),Z4016,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1722,Z2348⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨(R u120 Z1196 120),Z4126,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1852,(R u112 Z2486 112)⟩,⟨⟨(R u7 Z695 7),Z3651,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1392 32),Z2011,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2806,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z919 u27 27),Z3956,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1573 91),(R u112 Z2256 112)⟩,⟨⟨Z433,(R Z3103 u123 123),Z433,Z433⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,(R u112 Z2369 112)⟩,⟨⟨Z578,Z3390,Z578,Z578⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4153,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1895,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1429,(R u57 Z2078 57),(R u120 Z2686 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2724 u61 61) u181 181),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z3900,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1478 u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),Z2844,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z973 u52 52) u148 148),Z3980,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1650 1),Z2283⟩,⟨⟨Z473,(R (R (R Z3236 u59 59) u64 64) u191 191),Z473,Z473⟩,⟨Z1105,Z4079,Z1105,Z1105⟩,Z1796,(R u112 Z2414 112)⟩,⟨⟨(R Z627 u69 69),Z3500,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1316,(R u70 Z1946 70),Z2577⟩⟩,⟨⟨⟨Z88,Z2753,Z88,Z88⟩,⟨Z854,Z3920,Z854,Z854⟩,(R u32 Z1496 32),Z2170⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z2899 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z998,Z4002,Z998,Z998⟩,Z1696,Z2324⟩,⟨⟨Z527,(R u120 Z3301 120),Z527,Z527⟩,⟨(R u71 Z1148 71),Z4111,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1833,(R u112 Z2467 112)⟩,⟨⟨(R u70 Z668 70),Z3561,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u91 Z1370 91) u123 123),(R Z1979 u167 167),(R (R Z2617 u52 52) u179 179)⟩⟩,⟨⟨⟨Z189,Z2785,Z189,Z189⟩,⟨Z884,Z3940,Z884,Z884⟩,(R Z1533 u96 96),Z2214⟩,⟨⟨(R u65 Z403 65),(R u121 Z2942 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1037,Z4022,Z1037,Z1037⟩,Z1730,(R u112 Z2356 112)⟩,⟨⟨Z561,Z3353,Z561,Z561⟩,⟨(R u57 Z1223 57),Z4131,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1869,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z703 7),Z3670,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1403 91),(R u120 Z2043 120),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2820,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z928,Z3960,Z928,Z928⟩,(R u91 Z1579 91),(R u112 Z2260 112)⟩,⟨⟨Z442,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z442,Z442⟩,⟨(R u6 Z1071 6),Z4043,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2380⟩,⟨⟨Z596,Z3417,Z596,Z596⟩,⟨Z1271,Z4159,Z1271,Z1271⟩,(R Z1903 u69 69),(R u121 Z2532 121)⟩,⟨⟨(R u32 Z745 32),Z3813,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1450 u61 61) u157 157),(R u121 Z2093 121),(R u120 Z2690 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z3904,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1482 32),Z2145⟩,⟨⟨(R u71 Z310 71),Z2849,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z978,Z3984,Z978,Z978⟩,(R u65 Z1670 65),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z495 u27 27),Z3247,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2419⟩,⟨⟨(R u6 Z638 6),Z3519,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1320 u122 122),(R u70 Z1951 70),Z2586⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2761,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z863,Z3926,Z863,Z863⟩,Z1506,Z2188⟩,⟨⟨(R u1 Z373 1),(R u120 Z2903 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1002,Z4006,Z1002,Z1002⟩,Z1704,(R Z2328 u125 125)⟩,⟨⟨Z532,Z3317,Z532,Z532⟩,⟨(R u71 Z1155 71),Z4116,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1839,(R u112 Z2473 112)⟩,⟨⟨(R u70 Z676 70),Z3613,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u91 Z1374 91) u123 123),(R u71 Z1994 71),Z2623⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2790 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z894,Z3944,Z894,Z894⟩,(R u32 Z1538 32),(R Z2221 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3052,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z4027,Z1045,Z1045⟩,Z1741,Z2360⟩,⟨⟨Z566,Z3376,Z566,Z566⟩,⟨(R u57 Z1235 57),Z4137,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1880,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z714 71),Z3742,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1410 91),(R u120 (R u112 Z2051 112) 120),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2829 u56 56),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u91 Z935 91),Z3966,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u32 Z1590 32),Z2264⟩,⟨⟨Z450,(R (R (R Z3184 u58 58) u64 64) u190 190),Z450,Z450⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1772,Z2395⟩,⟨⟨(R Z604 u5 5),Z3441,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1286,Z4166,Z1286,Z1286⟩,(R u6 Z1915 6),Z2548⟩,⟨⟨(R u112 Z769 112),Z3820,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1454 u61 61) u157 157),(R u121 Z2102 121),Z2697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2706,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z3866,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,Z2112⟩,⟨⟨(R u7 Z292 7),(R u120 Z2836 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z951,Z3973,Z951,Z951⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2269⟩,⟨⟨Z459,(R (R Z3209 u122 122) u125 125),Z459,Z459⟩,⟨(R u70 Z1093 70),Z4056,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R Z2404 u48 48)⟩,⟨⟨Z612,Z3470,Z612,Z612⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1924 6),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2742,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z834 65),Z3911,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1487,Z2161⟩,⟨⟨Z315,(R u120 Z2888 120),Z315,Z315⟩,⟨Z986,Z3993,Z986,Z986⟩,(R u65 Z1681 65),Z2309⟩,⟨⟨Z507,(R Z3261 u125 125),Z507,Z507⟩,⟨(R u7 Z1127 7),Z4102,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2425⟩,⟨⟨(R u6 Z650 6),Z3546,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1353 91),(R u7 Z1968 7),(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z141,(R Z2777 u56 56),Z141,Z141⟩,⟨Z872,Z3933,Z872,Z872⟩,Z1517,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),(R u120 Z2909 120),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1022,Z4013,Z1022,Z1022⟩,Z1716,Z2337⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3322,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨(R u32 Z1174 32),Z4122,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1849,(R u112 Z2483 112)⟩,⟨⟨(R u7 Z688 7),Z3642,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1389,(R u71 Z2003 71),Z2636⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2796,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z902,Z3951,Z902,Z902⟩,(R Z1560 u27 27),Z2253⟩,⟨⟨Z425,(R (R Z3100 u122 122) u123 123),Z425,Z425⟩,⟨(R Z1055 u69 69),Z4034,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,(R u112 Z2366 112)⟩,⟨⟨Z575,Z3385,Z575,Z575⟩,⟨(R u121 Z1252 121),Z4150,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1889,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z726 71),Z3750,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1421,(R u57 Z2072 57),Z2683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3897,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1475,Z2126⟩,⟨⟨(R u7 Z297 7),(R u120 Z2840 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z957,Z3977,Z957,Z957⟩,(R u1 Z1644 1),Z2278⟩,⟨⟨Z468,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z468,Z468⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R u112 Z2411 112)⟩,⟨⟨Z619,Z3489,Z619,Z619⟩,Z1306,(R u70 Z1940 70),Z2570⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2750 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z845,Z3917,Z845,Z845⟩,(R u32 Z1492 32),(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z2893 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z992,Z3997,Z992,Z992⟩,Z1687,Z2317⟩,⟨⟨(R u91 Z516 91),(R u120 Z3295 120),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u71 Z1142 71),Z4107,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,(R u112 Z2463 112)⟩,⟨⟨(R u70 Z661 70),Z3557,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1360 91),(R u7 Z1976 7),Z2613⟩⟩,⟨⟨⟨Z164,(R u120 Z2782 120),Z164,Z164⟩,⟨Z878,Z3937,Z878,Z878⟩,(R Z1529 u96 96),Z2207⟩,⟨⟨(R u65 Z396 65),(R u57 Z2927 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,Z1724,(R Z2351 u48 48)⟩,⟨⟨Z557,Z3328,Z557,Z557⟩,⟨(R u120 Z1202 120),Z4127,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1860,(R u112 Z2487 112)⟩,⟨⟨(R u7 Z697 7),Z3661,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1393 32),(R (R Z2035 u48 48) u56 56),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2817,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z924 u27 27),Z3957,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1575,Z2257⟩,⟨⟨Z434,(R Z3104 u122 122),Z434,Z434⟩,⟨(R u6 Z1065 6),Z4039,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1752,(R u112 Z2371 112)⟩,⟨⟨Z579,Z3412,Z579,Z579⟩,⟨(R u121 Z1260 121),Z4155,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R u57 Z2080 57),Z2687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2725 u61 61) u181 181),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z3901,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1479 u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z2845,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z975 u52 52) u148 148),Z3981,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1653 1),Z2289⟩,⟨⟨Z474,(R (R (R Z3237 u59 59) u61 61) u191 191),Z474,Z474⟩,⟨Z1110,Z4080,Z1110,Z1110⟩,Z1797,(R u112 Z2415 112)⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z856,Z3921,Z856,Z856⟩,(R u32 Z1497 32),Z2181⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u120 Z2900 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z999,Z4003,Z999,Z999⟩,Z1698,(R Z2325 u125 125)⟩,⟨⟨Z528,(R u112 Z3302 112),Z528,Z528⟩,⟨(R u71 Z1150 71),Z4112,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1834,(R u112 Z2468 112)⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R u91 Z1371 91) u123 123),(R u71 Z1988 71),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩⟩,⟨⟨⟨Z190,Z2786,Z190,Z190⟩,⟨Z886,Z3941,Z886,Z886⟩,Z1534,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z405 65),(R u121 Z2943 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z4023,Z1039,Z1039⟩,Z1731,(R u112 Z2357 112)⟩,⟨⟨Z563,Z3372,Z563,Z563⟩,⟨(R u57 Z1225 57),Z4133,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1874 u5 5),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z704 7),Z3689,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1404 91),(R u120 (R u112 Z2045 112) 120),Z2675⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2821,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u91 Z929 91),Z3961,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1584 u96 96),(R u112 Z2261 112)⟩,⟨⟨Z443,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z443,Z443⟩,⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2382⟩,⟨⟨Z599,Z3422,Z599,Z599⟩,⟨Z1274,Z4160,Z1274,Z1274⟩,Z1905,Z2537⟩,⟨⟨(R u32 Z751 32),Z3816,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1451 u61 61) u157 157),(R u121 Z2096 121),(R u120 Z2691 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2733,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z826 65),Z3905,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1483 32),Z2147⟩,⟨⟨(R u71 Z311 71),Z2850,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z979,Z3987,Z979,Z979⟩,(R u65 Z1673 65),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z500 u27 27),Z3257,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,Z2420⟩,⟨⟨(R u6 Z641 6),Z3521,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1321 u122 122),Z1952,(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z866,Z3927,Z866,Z866⟩,Z1512,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),(R u120 Z2904 120),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1003,Z4009,Z1003,Z1003⟩,Z1705,Z2329⟩,⟨⟨Z535,Z3318,Z535,Z535⟩,⟨(R u71 Z1156 71),Z4117,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1842,(R u112 Z2475 112)⟩,⟨⟨(R u70 Z677 70),Z3632,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u71 Z1997 71),Z2624⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u120 Z2791 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z895,Z3945,Z895,Z895⟩,(R u32 Z1543 32),(R Z2222 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3095,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1048,Z4029,Z1048,Z1048⟩,Z1742,Z2361⟩,⟨⟨Z567,Z3378,Z567,Z567⟩,⟨(R Z1237 u27 27),Z4138,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1881,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z717 71),Z3743,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1411 91),(R u120 (R u112 Z2054 112) 120),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2830 u56 56),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z937,Z3967,Z937,Z937⟩,(R u32 Z1595 32),Z2265⟩,⟨⟨Z451,Z3204,Z451,Z451⟩,⟨(R Z1079 u150 150),Z4051,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1774,Z2396⟩,⟨⟨(R Z605 u5 5),Z3443,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4167,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u6 Z1918 6),Z2551⟩,⟨⟨(R u112 Z772 112),Z3823,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1456,(R u121 Z2104 121),Z2700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
